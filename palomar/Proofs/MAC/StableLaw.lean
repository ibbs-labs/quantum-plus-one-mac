module

public import Proofs.MAC.FiniteKeySpace

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.KeySpace
variable {O Y : Type} [Fintype O] [Fintype Y]

@[irreducible] def probability (p : (O → Y) → ℝ) : Prop :=
  (∀ F, 0 ≤ p F) ∧ average p (fun _ => 1) = 1

theorem probability_from (inst : Fintype (O → Y)) (p : (O → Y) → ℝ)
    (hp : @Fourier.probability (O → Y) inst p) : probability p := by
  unfold probability
  refine ⟨hp.1, ?_⟩
  rw [average_eq_sum p (fun _ => 1) inst]
  simpa only [mul_one] using hp.2

theorem probability_to (inst : Fintype (O → Y)) (p : (O → Y) → ℝ)
    (hp : probability p) : @Fourier.probability (O → Y) inst p := by
  unfold probability at hp
  refine ⟨hp.1, ?_⟩
  rw [average_eq_sum p (fun _ => 1) inst] at hp
  simpa only [mul_one] using hp.2

@[irreducible] def uniformMarginals (k : ℕ) (p : (O → Y) → ℝ) : Prop :=
  ∀ S : Finset O, S.card ≤ k → ∀ v : S → Y,
    average p (fun F => if (fun x : S => F x) = v then 1 else 0) =
      (1/(Fintype.card Y : ℝ))^S.card

theorem uniform_to (k : ℕ) (p : (O → Y) → ℝ) (hk : uniformMarginals k p) :
    Fourier.KWise k p := by
  unfold uniformMarginals at hk
  intro S hS v
  have h := hk S hS v
  rw [average_eq_sum p _ inferInstance] at h
  unfold Fourier.marginal Fourier.restrict
  simpa only [mul_ite,mul_one,mul_zero] using h

theorem uniform_from (k : ℕ) (p : (O → Y) → ℝ) (hk : Fourier.KWise k p) :
    uniformMarginals k p := by
  unfold uniformMarginals
  intro S hS v
  rw [average_eq_sum p _ inferInstance]
  have h := hk S hS v
  unfold Fourier.marginal Fourier.restrict at h
  simpa only [mul_ite,mul_one,mul_zero] using h

theorem uniform_from_moments [DecidableEq O] (k : ℕ) (p : (O → Y) → ℝ)
    (hk : Moments.KWiseUniform k p) : uniformMarginals k p := by
  unfold uniformMarginals
  intro S hS v
  rw [average_eq_sum p _ inferInstance]
  have h := hk S hS v
  unfold Moments.marginal Moments.restrictAssignment at h
  simpa only [mul_ite,mul_one,mul_zero] using h

theorem uniform_mono {j k : ℕ} (p : (O → Y) → ℝ)
    (hk : uniformMarginals k p) (hj : j ≤ k) : uniformMarginals j p := by
  unfold uniformMarginals at *
  exact fun S hS v => hk S (hS.trans hj) v

end MAC.KeySpace
