module

public import Proofs.MAC.Prefix
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace MAC
variable {A : Type} [Fintype A]

def weightedPair (w f g : A → ℂ) : ℂ := ∑ a, w a * (star (f a) * g a)

theorem weightedPair_add_left (w f g h : A → ℂ) :
    weightedPair w (f+g) h = weightedPair w f h + weightedPair w g h := by
  simp [weightedPair,star_add,add_mul,mul_add,Finset.sum_add_distrib]

theorem weightedPair_add_right (w f g h : A → ℂ) :
    weightedPair w f (g+h) = weightedPair w f g + weightedPair w f h := by
  simp [weightedPair,star_add,add_mul,mul_add,Finset.sum_add_distrib]

theorem weightedPair_smul_left (w f g : A → ℂ) (c : ℂ) :
    weightedPair w (c • f) g = star c * weightedPair w f g := by
  unfold weightedPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.smul_apply,smul_eq_mul,star_mul]
  ring

theorem weightedPair_smul_right (w f g : A → ℂ) (c : ℂ) :
    weightedPair w f (c • g) = c * weightedPair w f g := by
  unfold weightedPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem weightedPair_span (w : A → ℂ) (S T : Set (A → ℂ))
    (h : ∀ f ∈ S, ∀ g ∈ T, weightedPair w f g = 0)
    (f g : A → ℂ) (hf : f ∈ Submodule.span ℂ S) (hg : g ∈ Submodule.span ℂ T) :
    weightedPair w f g = 0 := by
  refine Submodule.span_induction₂ (p:=fun f g _ _ => weightedPair w f g = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · intro f g hf hg; exact h f hf g hg
  · intro g _; simp [weightedPair]
  · intro f _; simp [weightedPair]
  · intro f g h _ _ _ hf hg; simp only [weightedPair_add_left,hf,hg,add_zero]
  · intro f g h _ _ _ hg hh; simp only [weightedPair_add_right,hg,hh,add_zero]
  · intro c f g _ _ h; simp only [weightedPair_smul_left,h,mul_zero]
  · intro c f g _ _ h; simp only [weightedPair_smul_right,h,mul_zero]

end MAC
