module

public import Bridges.PostSigning.Memory

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2

def stackInstrument {d : ℕ} (I : MAC.Instrument d) :
    EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin I.outcomes × Fin d) where
  toFun v := (WithLp.equiv 2 _).symm (fun ij => I.op ij.1 (fun j => v j) ij.2)
  map_add' v w := by
    ext ij
    change I.op ij.1 ((fun j => v j) + (fun j => w j)) ij.2 = _
    rw [map_add]
    rfl
  map_smul' c v := by
    ext ij
    change I.op ij.1 (c • (fun j => v j)) ij.2 = _
    rw [map_smul]
    rfl

theorem stackInstrument_norm {d : ℕ} (I : MAC.Instrument d) (v : EuclideanSpace ℂ (Fin d)) :
    ‖stackInstrument I v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type]
  simpa only [MAC.energy,Complex.normSq_eq_norm_sq,stackInstrument,
    LinearMap.coe_mk,AddHom.coe_mk,WithLp.equiv_symm_apply,PiLp.toLp_apply] using I.complete (fun j => v j)

def instrumentMatrix {d : ℕ} (I : MAC.Instrument d) (i : Fin I.outcomes) :
    Matrix (Fin d) (Fin d) ℂ := fun a b => I.op i (Pi.single b 1) a

theorem instrumentMatrix_apply {d : ℕ} (I : MAC.Instrument d) (i : Fin I.outcomes) (v : Fin d → ℂ) :
    instrumentMatrix I i *ᵥ v = I.op i v := by
  have hv : v = ∑ j, v j • Pi.single j (1 : ℂ) := by ext a; simp [Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [map_sum,map_smul]
  ext a
  simp [instrumentMatrix,Matrix.mulVec,dotProduct,mul_comm]

theorem instrumentMatrix_complete {d : ℕ} (I : MAC.Instrument d) :
    ∑ i, (instrumentMatrix I i).conjTranspose * instrumentMatrix I i = 1 := by
  have hi := (LinearMap.norm_map_iff_inner_map_map (stackInstrument I)).mp (stackInstrument_norm I)
  ext a b
  have hab := hi (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  have hs (j : Fin d) : Pi.single j (1:ℂ) = (fun k => if j=k then (1:ℂ) else 0) := by
    ext k
    simp [Pi.single_apply,eq_comm]
  simpa [PiLp.inner_apply,Fintype.sum_prod_type,stackInstrument,
    instrumentMatrix,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    PiLp.single_apply,Matrix.one_apply,eq_comm,Pi.single_apply,mul_comm,hs] using hab

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def raiseBudget {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N)
    (M : ℕ) (h : N ≤ M) : ChallengeMAC2.VerifyTree X Y d M :=
  match T with
  | .stop d _ => .stop d M
  | .instrument k dims K complete next =>
      .instrument k dims K complete (fun i => raiseBudget (next i) M h)
  | .query p reject accept =>
      match M with
      | 0 => False.elim (by omega)
      | m+1 => .query p (raiseBudget reject m (by omega)) (raiseBudget accept m (by omega))

theorem raiseBudget_run {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N)
    (M : ℕ) (h : N ≤ M) (q : ℕ) (F : X → Y) (A : Finset (X × Y))
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ChallengeMAC2.winMass q (raiseBudget T M h) F A ρ = ChallengeMAC2.winMass q T F A ρ := by
  induction T generalizing M A with
  | stop d N => rfl
  | instrument k dims K complete next ih =>
      simp only [raiseBudget,ChallengeMAC2.winMass]
      apply Finset.sum_congr rfl
      intro i _
      exact ih i _ _ _ _
  | query p reject accept ihr iha =>
      cases M with
      | zero => omega
      | succ m =>
          simp only [raiseBudget,ChallengeMAC2.winMass]
          split_ifs
          · exact iha _ _ _ _
          · exact ihr _ _ _ _

def reverseTree {d : ℕ} (s : MAC.Tree X Y d) (N : ℕ) (h : MAC.budget s ≤ N) :
    ChallengeMAC2.VerifyTree X Y d N :=
  match s with
  | .stop => .stop d N
  | .instrument I next =>
      .instrument I.outcomes (fun _ => d) (instrumentMatrix I) (instrumentMatrix_complete I)
        (fun i => reverseTree (next i) N ((Finset.le_sup (Finset.mem_univ i)).trans h))
  | .query p next =>
      match N with
      | 0 => False.elim (by simp only [MAC.budget] at h; omega)
      | n+1 => .query p
          (reverseTree (next false) n (by simp only [MAC.budget] at h; omega))
          (reverseTree (next true) n (by simp only [MAC.budget] at h; omega))

theorem reverseTree_run {d : ℕ} (s : MAC.Tree X Y d) (N : ℕ) (h : MAC.budget s ≤ N) (q : ℕ)
    (F : X → Y) (A : Finset (X × Y)) (v : Fin d → ℂ) :
    ChallengeMAC2.winMass q (reverseTree s N h) F A (ChallengeMAC2.pureDensity v) =
      MAC.run s F v (MAC.wins q) A := by
  induction s generalizing N A v with
  | stop => simp [reverseTree,ChallengeMAC2.winMass,MAC.run,MAC.wins,trace_pure]
  | instrument I next ih =>
      simp only [reverseTree,ChallengeMAC2.winMass,pure_kraus,
        instrumentMatrix_apply,MAC.run]
      apply Finset.sum_congr rfl
      intro i _
      exact ih i _ _ _ _
  | query p next ih =>
      cases N with
      | zero => simp only [MAC.budget] at h; omega
      | succ n =>
          by_cases hb : F p.1 = p.2
          · simp [reverseTree,ChallengeMAC2.winMass,MAC.run,MAC.answer,MAC.record,hb,ih]
          · simp [reverseTree,ChallengeMAC2.winMass,MAC.run,MAC.answer,MAC.record,hb,ih]

end BridgeMAC2
end
