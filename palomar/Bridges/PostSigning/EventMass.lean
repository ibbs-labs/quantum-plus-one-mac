module

public import Bridges.PostSigning.NormaliseSeeds

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2

theorem quad_pullback {d e : ℕ} (K : Matrix (Fin e) (Fin d) ℂ)
    (A : Matrix (Fin e) (Fin e) ℂ) (v : Fin d → ℂ) :
    ChallengeMAC2.quad (K.conjTranspose*A*K) v = ChallengeMAC2.quad A (K *ᵥ v) := by
  change (star v ⬝ᵥ ((K.conjTranspose*A*K) *ᵥ v)).re =
    (star (K *ᵥ v) ⬝ᵥ (A *ᵥ (K *ᵥ v))).re
  rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec]
  simp only [←Matrix.mulVec_mulVec]

theorem quad_one {d : ℕ} (v : Fin d → ℂ) : ChallengeMAC2.quad 1 v = MAC.energy v := by
  change (star v ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ v)).re = _
  rw [Matrix.one_mulVec,←energy_cast]
  rfl

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def eventAt {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (l : ℕ) (F : X → Y)
    (U : X → Fin d → ℂ) : ℝ :=
  ((ChallengeMAC2.rejectEvents T l).map (fun e =>
    if F e.pair.1 = e.pair.2 then ChallengeMAC2.quad e.effect (U e.pair.1) else 0)).sum

def eventPrefix {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (R : ℕ) (F : X → Y)
    (U : X → Fin d → ℂ) : ℝ := ∑l∈Finset.range R, eventAt T (l+1) F U

theorem eventAt_instrument {d N k : ℕ} (dims : Fin k → ℕ)
    (K : (i : Fin k) → Matrix (Fin (dims i)) (Fin d) ℂ)
    (complete : ∑i,(K i).conjTranspose*K i=1)
    (next : (i : Fin k) → ChallengeMAC2.VerifyTree X Y (dims i) N)
    (l : ℕ) (F : X → Y) (U : X → Fin d → ℂ) :
    eventAt (.instrument k dims K complete next) l F U =
      ∑i, eventAt (next i) l F (fun a => K i *ᵥ U a) := by
  simp only [eventAt,ChallengeMAC2.rejectEvents,List.map_flatMap,List.map_map,
    List.flatMap,List.map_flatten,List.sum_flatten,Function.comp_def,quad_pullback]
  rw [←Fin.sum_univ_def]

theorem eventPrefix_instrument {d N k : ℕ} (dims : Fin k → ℕ)
    (K : (i : Fin k) → Matrix (Fin (dims i)) (Fin d) ℂ)
    (complete : ∑i,(K i).conjTranspose*K i=1)
    (next : (i : Fin k) → ChallengeMAC2.VerifyTree X Y (dims i) N)
    (R : ℕ) (F : X → Y) (U : X → Fin d → ℂ) :
    eventPrefix (.instrument k dims K complete next) R F U =
      ∑i, eventPrefix (next i) R F (fun a => K i *ᵥ U a) := by
  simp only [eventPrefix,eventAt_instrument]
  exact Finset.sum_comm

theorem eventPrefix_query {d N : ℕ} (pair : X × Y) (reject accept : ChallengeMAC2.VerifyTree X Y d N)
    (R : ℕ) (F : X → Y) (U : X → Fin d → ℂ) :
    eventPrefix (.query pair reject accept) (R+1) F U =
      (if F pair.1 = pair.2 then MAC.energy (U pair.1) else 0) + eventPrefix reject R F U := by
  rw [eventPrefix,Finset.sum_range_succ']
  simp only [eventAt,ChallengeMAC2.rejectEvents,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,quad_one,eventPrefix]
  exact add_comm _ _

theorem prefixMass_translate {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) {D : ℕ}
    (h : treeWidth T ≤ D) (R : ℕ) (F : X → Y) (U : X → Fin d → ℂ) :
    MAC.RejectTree.prefixMass (MAC.RejectTree.truncate (translate T h) R) F
      (fun a => embed ((root_le_width T).trans h) (U a)) = eventPrefix T R F U := by
  induction T generalizing D R with
  | stop d N => simp [translate,MAC.RejectTree.truncate,MAC.RejectTree.prefixMass,eventPrefix,eventAt,ChallengeMAC2.rejectEvents]
  | instrument k dims K complete next ih =>
      simp only [translate,MAC.RejectTree.truncate,MAC.RejectTree.prefixMass,Fin.sum_univ_succ,
        paddedInstrument,Fin.cases_zero,Fin.cases_succ,LinearMap.comp_apply,restrict_embed,
        eventPrefix_instrument,zero_add]
      apply Finset.sum_congr rfl
      intro i _
      exact ih i _ R (fun a => K i *ᵥ U a)
  | query pair reject accept ihr iha =>
      cases R with
      | zero => simp [translate,MAC.RejectTree.truncate,MAC.RejectTree.prefixMass,eventPrefix]
      | succ R =>
          simp only [translate,MAC.RejectTree.truncate,MAC.RejectTree.prefixMass,
            Bool.false_eq_true,↓reduceIte,energy_embed,eventPrefix_query]
          rw [ihr]

end BridgeMAC2
end
