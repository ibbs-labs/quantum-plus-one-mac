module

public import Proofs.MAC.Conditioning
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Boundary
open MAC.Moments

theorem probability_zero_wise {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (p : (X → Y) → ℝ) (hp : probabilityWeight p) : KWiseUniform 0 p := by
  intro S hs b
  have he : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  subst S
  have hF (F : X → Y) : restrictAssignment ∅ F = b := by
    funext x
    exact False.elim (Finset.notMem_empty x.val x.property)
  simpa only [marginal,hF,if_true,Finset.card_empty,pow_zero] using hp.2

def delta {A : Type} [DecidableEq A] (a x : A) : ℝ := if x = a then 1 else 0

theorem delta_probability {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    probabilityWeight (delta a) := by
  constructor
  · intro x; simp only [delta]; split_ifs <;> norm_num
  · simp [delta]

theorem delta_sum {A : Type} [Fintype A] [DecidableEq A] (a : A) (f : A → ℝ) :
    (∑ x, delta a x * f x) = f a := by simp [delta]

def zeroKey : Fin 1 → ZMod 2 := fun _ => 0
def keyLaw : (Fin 1 → ZMod 2) → ℝ := delta zeroKey
def posterior : ({x : Fin 1 // x ≠ 0} → ZMod 2) → ℝ := delta (outside 0 zeroKey)

theorem key_law_probability : probabilityWeight keyLaw := delta_probability zeroKey
theorem key_law_zero_wise : KWiseUniform 0 keyLaw := probability_zero_wise keyLaw key_law_probability
theorem posterior_probability : probabilityWeight posterior := delta_probability (outside 0 zeroKey)

theorem accepted_event_mass : eventMass keyLaw 0 0 = 1 := by
  have H := delta_sum zeroKey (fun F => if F 0 = 0 then (1 : ℝ) else 0)
  simpa [keyLaw,eventMass,zeroKey,mul_ite,delta] using H

theorem posterior_is_conditional (g : {x : Fin 1 // x ≠ 0} → ZMod 2) :
    posterior g =
      (∑ F, if F 0 = 0 ∧ outside 0 F = g then keyLaw F else 0) /
        eventMass keyLaw 0 0 := by
  rw [accepted_event_mass,div_one]
  have H := delta_sum zeroKey
    (fun F => if F 0 = 0 ∧ outside 0 F = g then (1 : ℝ) else 0)
  simpa [posterior,keyLaw,delta,zeroKey,mul_ite,eq_comm] using H.symm

theorem lemma53_zero_order_counterexample :
    probabilityWeight keyLaw ∧ KWiseUniform 0 keyLaw ∧ probabilityWeight posterior ∧
    eventMass keyLaw 0 0 = 1 ∧
    eventMass keyLaw 0 0 ≠
      (1 / (Fintype.card (ZMod 2) : ℝ)) * ∑ g, posterior g * (1 : ℝ) := by
  refine ⟨key_law_probability,key_law_zero_wise,posterior_probability,accepted_event_mass,?_⟩
  rw [accepted_event_mass]
  simp only [mul_one,posterior_probability.2]
  norm_num

end MAC.Boundary
