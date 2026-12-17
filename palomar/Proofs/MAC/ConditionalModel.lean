module

public import Proofs.MAC.StableLaw

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Conditional
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

@[irreducible] def law (p : (X → Y) → ℝ) (a : X) (y : Y) :
    ({x : X // x ≠ a} → Y) → ℝ := conditioned p a y

theorem law_apply (p : (X → Y) → ℝ) (a : X) (y : Y) (G : {x : X // x ≠ a} → Y) :
    law p a y G = conditioned p a y G := by unfold law; rfl

@[irreducible] def input {d : ℕ} (Ψ : (X → Y) → Fin d → ℂ) (a : X) (y : Y) :
    ({x : X // x ≠ a} → Y) → Fin d → ℂ := fun G => Ψ (fill a y G)

theorem input_apply {d : ℕ} (Ψ : (X → Y) → Fin d → ℂ) (a : X) (y : Y)
    (G : {x : X // x ≠ a} → Y) : input Ψ a y G = Ψ (fill a y G) := by unfold input; rfl

theorem law_probability (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (k : ℕ) (hk : Fourier.KWise k p) (hk1 : 1 ≤ k) (a : X) (y : Y) :
    KeySpace.probability (law p a y) := by
  unfold law
  exact KeySpace.probability_from _ _ (conditioned_probability p hp k hk hk1 a y)

theorem law_uniform (p : (X → Y) → ℝ) (k : ℕ) (hk : Fourier.KWise (k+1) p)
    (a : X) (y : Y) : KeySpace.uniformMarginals k (law p a y) := by
  unfold law
  exact KeySpace.uniform_from_moments k _ (conditioned_kwise p k hk a y)

theorem input_degree {d : ℕ} (q : ℕ) (Ψ : (X → Y) → Fin d → ℂ) (a : X) (y : Y)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ containing (q+1) a) :
    ∀ i, (fun G => input Ψ a y G i) ∈ Fourier.Vq q := by
  intro i
  have h := Reduction.containing_reduces (q+1) a y (fun F => Ψ F i) (hΨ i)
  have he : Reduction.restrictState a y (fun F => Ψ F i) = fun G => input Ψ a y G i := by
    funext G
    simp [Reduction.restrictState,input_apply]
  rw [he, Nat.add_sub_cancel] at h
  exact h

theorem event_average (p : (X → Y) → ℝ) (a : X) (y : Y) (f : (X → Y) → ℝ) :
    (∑ F, p F * (if F a=y then f F else 0)) =
      (1/(Fintype.card Y : ℝ)) * KeySpace.average (law p a y) (fun G => f (fill a y G)) := by
  rw [KeySpace.average_eq_sum _ _ inferInstance]
  simp only [law_apply]
  exact Bounds.event_expectation p a y f

theorem run_transport {d : ℕ} (q : ℕ) (a : X) (y : Y) (s : Tree X Y d)
    (Ψ : (X → Y) → Fin d → ℂ) (G : {x : X // x ≠ a} → Y) :
    run s (fill a y G) (Ψ (fill a y G)) (wins (q+1)) {(a,y)} =
      run (Continuation.erase a y s) G (input Ψ a y G) (wins q) ∅ := by
  rw [input_apply]
  simpa only [Continuation.liftPairs,Finset.image_empty,Finset.insert_empty] using
    Continuation.erase_run a y s q G (Ψ (fill a y G)) ∅

theorem run_instances {O V : Type} {d : ℕ}
    (dx ex : DecidableEq O) (dy ey : DecidableEq V)
    (s : Tree O V d) (F : O → V) (v : Fin d → ℂ)
    (f : Finset (O × V) → ℝ) (A : Finset (O × V)) :
    @run O V dx dy d s F v f A = @run O V ex ey d s F v f A := by
  cases Subsingleton.elim dx ex
  cases Subsingleton.elim dy ey
  rfl

end MAC.Conditional

namespace MAC.Bounds
variable {O Y : Type} [Fintype O] [Fintype Y] [AddCommGroup Y]

theorem abstract_continuation {d : ℕ} (q R : ℕ) (C : ℝ) (IH : DegreeBound q C)
    (p : (O → Y) → ℝ) (hp : KeySpace.probability p) (hk : KeySpace.uniformMarginals (2*q+1) p)
    (s : Tree O Y d) (hs : budget s ≤ R+q) (Φ : (O → Y) → Fin d → ℂ)
    (hΦ : ∀ i, (fun F => Φ F i) ∈ Fourier.Vq q) :
    KeySpace.average p (fun F => run s F (Φ F) (wins q) ∅) ≤
      (C*R/(Fintype.card Y : ℝ))*KeySpace.average p (fun F => energy (Φ F)) := by
  have h := IH O Y d (R+q) s hs p (KeySpace.probability_to _ p hp)
    (KeySpace.uniform_to (2*q+1) p hk) Φ hΦ
  simp only [Nat.add_sub_cancel,Coefficients.jointEnergy_eq] at h
  rw [KeySpace.average_eq_sum p _ inferInstance,KeySpace.average_eq_sum p _ inferInstance]
  exact h

end MAC.Bounds
