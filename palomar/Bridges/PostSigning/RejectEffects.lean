module

public import Proofs.PostSigning.SanityValues

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2

def pullback {d e : ℕ} (K : Matrix (Fin e) (Fin d) ℂ) :
    Matrix (Fin e) (Fin e) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun A := K.conjTranspose * A * K
  map_add' A B := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A := by simp [Matrix.mul_smul,Matrix.smul_mul]

theorem psd_finset_sum {ι : Type} (s : Finset ι) {d : ℕ}
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (h : ∀i∈s, (A i).PosSemidef) :
    (∑i∈s, A i).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero (n:=Fin d) (R:=ℂ))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def rejectEffect {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (l : ℕ) :=
  ((ChallengeMAC2.rejectEvents T l).map (fun e => e.effect)).sum

theorem rejectEffect_instrument {d N k : ℕ} (dims : Fin k → ℕ)
    (K : (i : Fin k) → Matrix (Fin (dims i)) (Fin d) ℂ)
    (complete : ∑i,(K i).conjTranspose*K i=1)
    (next : (i : Fin k) → ChallengeMAC2.VerifyTree X Y (dims i) N) (l : ℕ) :
    rejectEffect (.instrument k dims K complete next) l =
      ∑i, pullback (K i) (rejectEffect (next i) l) := by
  simp only [rejectEffect,ChallengeMAC2.rejectEvents,List.map_flatMap,List.map_map,
    Function.comp_def,List.flatMap,List.map_flatten,List.sum_flatten]
  rw [←Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [List.map_map,Function.comp_def,pullback,LinearMap.coe_mk,AddHom.coe_mk] using
    (map_list_sum (pullback (K i)) ((ChallengeMAC2.rejectEvents (next i) l).map (fun e => e.effect))).symm

theorem rejectEffect_bound {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (l : ℕ) :
    (1 - rejectEffect T l).PosSemidef := by
  induction T generalizing l with
  | stop d N => simpa [rejectEffect,ChallengeMAC2.rejectEvents] using (Matrix.PosSemidef.one (n:=Fin d) (R:=ℂ))
  | instrument k dims K complete next ih =>
      have he : 1 - rejectEffect (.instrument k dims K complete next) l =
          ∑i, pullback (K i) (1-rejectEffect (next i) l) := by
        rw [rejectEffect_instrument,←complete]
        simp [pullback,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
      rw [he]
      apply psd_finset_sum
      intro i _
      exact (ih i l).conjTranspose_mul_mul_same (K i)
  | @query d N pair reject accept ihr iha =>
      cases l with
      | zero => simpa [rejectEffect,ChallengeMAC2.rejectEvents] using (Matrix.PosSemidef.one (n:=Fin d) (R:=ℂ))
      | succ l =>
          cases l with
          | zero => simpa [rejectEffect,ChallengeMAC2.rejectEvents] using (Matrix.PosSemidef.zero (n:=Fin d) (R:=ℂ))
          | succ l => exact ihr (l+1)

end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2

theorem sanity_reject_effect_bound (X Y : Type) [DecidableEq X] [DecidableEq Y]
    (d N l : ℕ) (T : VerifyTree X Y d N) :
    (1 - ((rejectEvents T l).map (fun e => e.effect)).sum).PosSemidef :=
  BridgeMAC2.rejectEffect_bound T l

end SolutionMAC2
end
