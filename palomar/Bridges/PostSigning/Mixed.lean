module

public import Bridges.PostSigning.Signing

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem winMass_sum {d N : ℕ} (q : ℕ) (T : ChallengeMAC2.VerifyTree X Y d N)
    (F : X → Y) (A : Finset (X × Y)) {ι : Type} [Fintype ι]
    (ρ : ι → Matrix (Fin d) (Fin d) ℂ) :
    ChallengeMAC2.winMass q T F A (∑ i, ρ i) =
      ∑ i, ChallengeMAC2.winMass q T F A (ρ i) := by
  induction T generalizing A with
  | stop d N =>
      by_cases h : q+1 ≤ A.card
      · simp [ChallengeMAC2.winMass,h,Matrix.trace_sum]
      · simp [ChallengeMAC2.winMass,h]
  | instrument k dims K complete next ih =>
      simp only [ChallengeMAC2.winMass,Matrix.mul_sum,Matrix.sum_mul]
      simp_rw [ih]
      exact Finset.sum_comm
  | query pair reject accept ihr iha =>
      by_cases h : F pair.1 = pair.2
      · simpa only [ChallengeMAC2.winMass,if_pos h] using iha (A:=insert pair A) ρ
      · simpa only [ChallengeMAC2.winMass,if_neg h] using ihr (A:=A) ρ

theorem pure_win_bound {d N : ℕ} (q : ℕ) (T : ChallengeMAC2.VerifyTree X Y d N)
    (F : X → Y) (v : Fin d → ℂ) :
    0 ≤ ChallengeMAC2.winMass q T F ∅ (ChallengeMAC2.pureDensity v) ∧
      ChallengeMAC2.winMass q T F ∅ (ChallengeMAC2.pureDensity v) ≤ MAC.energy v := by
  have hb := MAC.run_win_bounds (translate T (le_refl _)) q F
    (embed (root_le_width T) v) ∅
  simpa only [translate_run,energy_embed] using hb

variable [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem lowInput_of_vq (p : ChallengeMAC2.KeyDistribution X Y) {q d : ℕ}
    (Ψ : ChallengeMAC2.Input X Y d) (h : ∀i, (fun F => Ψ F i) ∈ MAC.Fourier.Vq q) :
    ChallengeMAC2.lowInput X Y p q d Ψ := by
  intro i
  rw [lowDegree_map]
  exact Submodule.mem_map.mpr ⟨_,h i,rfl⟩

def signingColumn {q n : ℕ} (S : ChallengeMAC2.Signing X Y q n)
    (j : MAC.Signing.Register X Y n) :
    (X → Y) → Fin (Fintype.card (MAC.Signing.Register X Y n)) → ℂ :=
  fun F i => MAC.Signing.vectorMatrix (signingModel S) F q le_rfl
    ((Fintype.equivFin (MAC.Signing.Register X Y n)).symm i) j

theorem signingColumn_degree {q n : ℕ} (S : ChallengeMAC2.Signing X Y q n)
    (j : MAC.Signing.Register X Y n) (i : Fin (Fintype.card (MAC.Signing.Register X Y n))) :
    (fun F => signingColumn S j F i) ∈ MAC.Fourier.Vq q := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  let a := (Fintype.equivFin (MAC.Signing.Register X Y n)).symm i
  have h := MAC.Signing.postState_degree (signingModel S)
    ((Fintype.equivFin (MAC.Signing.PurifiedRegister X Y n)) (a,j))
  simpa only [MAC.Signing.postState,Equiv.symm_apply_apply,signingColumn,a] using h

theorem signingColumn_density {q n : ℕ} (S : ChallengeMAC2.Signing X Y q n) (F : X → Y) :
    ∑ j, ChallengeMAC2.pureDensity (signingColumn S j F) = ChallengeMAC2.signingDensity X Y S F := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  ext i i'
  simp only [Matrix.sum_apply,ChallengeMAC2.pureDensity,signingColumn,
    MAC.Signing.postState_density,MAC.Signing.finalState,signing_state_eq,
    ChallengeMAC2.signingDensity]

theorem signingColumn_unit {q n : ℕ} (S : ChallengeMAC2.Signing X Y q n) (F : X → Y) :
    ∑ j, MAC.energy (signingColumn S j F) = 1 := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  have hu := MAC.Signing.postState_unit (signingModel S) F
  unfold MAC.energy MAC.Signing.postState at hu
  have he : (∑ k : Fin (MAC.Signing.privateDimension X Y n),
      Complex.normSq (MAC.Signing.vectorMatrix (signingModel S) F q le_rfl
        ((Fintype.equivFin (MAC.Signing.PurifiedRegister X Y n)).symm k).1
        ((Fintype.equivFin (MAC.Signing.PurifiedRegister X Y n)).symm k).2)) =
      ∑ ij : MAC.Signing.PurifiedRegister X Y n,
        Complex.normSq (MAC.Signing.vectorMatrix (signingModel S) F q le_rfl ij.1 ij.2) := by
    apply Fintype.sum_equiv (Fintype.equivFin (MAC.Signing.PurifiedRegister X Y n)).symm
    intro k
    rfl
  rw [he,Fintype.sum_prod_type] at hu
  rw [←hu,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold MAC.energy signingColumn
  apply Fintype.sum_equiv (Fintype.equivFin (MAC.Signing.Register X Y n)).symm
  intro i
  rfl

end BridgeMAC2
end
