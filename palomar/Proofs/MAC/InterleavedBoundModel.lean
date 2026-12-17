module

public import Proofs.MAC.InterleavedConditioning
public import Proofs.MAC.ConditionalModel

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved

def Bound (q : ℕ) (C : ℝ) : Prop :=
  ∀ (A X Y : Type) [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]
    (n s N : ℕ) (read : A → Y ⊕ X) (t : Circuit A Y n),
    s ≤ q → quantumBudget t ≤ q-s → verificationBudget t ≤ N →
    ∀ (p : (X → Y) → ℝ), KeySpace.probability p → KeySpace.uniformMarginals (2*q+1) p →
    ∀ (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ),
    (∀ i, (fun F => Ψ F i) ∈ Fourier.Vq s) →
    KeySpace.average p (fun F => run read t F (Ψ F) (wins q) ∅) ≤
      (C*(N-q : ℕ)/(Fintype.card Y : ℝ))*KeySpace.average p (fun F => energy (Ψ F))

variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

def eventPayoff {n : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (read : A → Y ⊕ X)
    (a : X) (y : Y) (t : Circuit A Y n) (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ) : ℝ :=
  ∑ F, p F * (if F a=y then run read t F (Ψ F) (wins q) {(a,y)} else 0)

theorem event_le_energy {n : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (read : A → Y ⊕ X) (a : X) (y : Y) (t : Circuit A Y n)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ) :
    eventPayoff q p read a y t Ψ ≤ Bounds.eventMass p a y Ψ := by
  apply Finset.sum_le_sum
  intro F _
  apply mul_le_mul_of_nonneg_left _ (hp.1 F)
  split_ifs
  · exact (run_win_bounds read t q F (Ψ F) _).2
  · exact le_rfl

theorem event_young {n : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (read : A → Y ⊕ X) (a : X) (y : Y) (t : Circuit A Y n) (z : ℝ) (hz : 0<z)
    (U V : (X → Y) → Fin (queryDimension A Y n) → ℂ) :
    eventPayoff q p read a y t (U+V) ≤
      (1+1/z)*eventPayoff q p read a y t U+(1+z)*eventPayoff q p read a y t V := by
  unfold eventPayoff
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro F _
  by_cases he : F a=y
  · simp only [if_pos he]
    have h := mul_le_mul_of_nonneg_left (run_young read t F z hz (U F) (V F) (wins q)
      (by intro B; simp only [wins]; split_ifs <;> norm_num) {(a,y)}) (hp.1 F)
    convert h using 1 <;> ring
  · simp only [if_neg he,mul_zero,add_zero,le_refl]

end MAC.Interleaved
