module

public import Proofs.MAC.InterleavedBoundModel

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem conditional_transport {n : ℕ} (q : ℕ) (read : A → Y ⊕ X) (a : X) (y : Y)
    (t : Circuit A Y n) (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (G : {b : X // b≠a} → Y) :
    run read t (fill a y G) (Ψ (fill a y G)) (wins (q+1)) {(a,y)} =
      run (freeze read a y) t G (Conditional.input Ψ a y G) (wins q) ∅ := by
  rw [Conditional.input_apply]
  simpa only [Continuation.liftPairs,Finset.image_empty,Finset.insert_empty] using
    conditioned_run read a y t q G (Ψ (fill a y G)) ∅

theorem containing_continuation {n : ℕ} (q s R : ℕ) (hs : s≤q) (C : ℝ) (IH : Bound q C)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*(q+1)+1) p)
    (read : A → Y ⊕ X) (a : X) (y : Y) (t : Circuit A Y n)
    (htQ : quantumBudget t ≤ q-s) (htV : verificationBudget t ≤ R+q)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ containing (s+1) a) :
    eventPayoff (q+1) p read a y t Ψ ≤
      (C*R/(Fintype.card Y : ℝ))*Bounds.eventMass p a y Ψ := by
  have hprob := Conditional.law_probability p hp (2*(q+1)+1) hk (by omega) a y
  have hkw := KeySpace.uniform_mono (Conditional.law p a y)
    (Conditional.law_uniform p (2*(q+1)) hk a y) (show 2*q+1≤2*(q+1) by omega)
  have hb := IH A {b : X // b≠a} Y n s (R+q) (freeze read a y) t hs htQ htV
    (Conditional.law p a y) hprob hkw (Conditional.input Ψ a y)
    (Conditional.input_degree s Ψ a y hΨ)
  simp only [Nat.add_sub_cancel] at hb
  have he : eventPayoff (q+1) p read a y t Ψ =
      (1/(Fintype.card Y : ℝ))*KeySpace.average (Conditional.law p a y)
        (fun G => run (freeze read a y) t G (Conditional.input Ψ a y G) (wins q) ∅) := by
    unfold eventPayoff
    rw [Conditional.event_average]
    congr 1
    exact KeySpace.average_congr _ _ _ (conditional_transport q read a y t Ψ)
  have hm : Bounds.eventMass p a y Ψ = (1/(Fintype.card Y : ℝ))*
      KeySpace.average (Conditional.law p a y) (fun G => energy (Conditional.input Ψ a y G)) := by
    unfold Bounds.eventMass
    rw [Conditional.event_average]
    simp only [Conditional.input_apply]
  rw [he,hm]
  calc
    _ ≤ (1/(Fintype.card Y : ℝ))*((C*R/(Fintype.card Y : ℝ))*
        KeySpace.average (Conditional.law p a y) (fun G => energy (Conditional.input Ψ a y G))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end MAC.Interleaved
