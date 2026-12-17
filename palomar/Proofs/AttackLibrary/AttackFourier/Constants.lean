module

public import Proofs.AttackLibrary.AttackFourier.Binomial

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AttackFourier

theorem u_eq_count (q m : ℕ) (hm : 2 ≤ m) :
    u q m = (count q m:ℝ)/(m:ℝ)^(q+1) := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold u count
  push_cast
  rw [show (1:ℝ)-1/m=(m-1)/m by field_simp, div_pow]
  field_simp

theorem weighted_constants (q m : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m)
    (A : ℕ → ℝ) (hA : ∀ r ≤ q, 0 ≤ A r) :
    (∑ r ∈ Finset.range (q+1), A r / ((m:ℝ)*(weightPrime q r m:ℝ))) ≤
      u q m * ∑ r ∈ Finset.range (q+1), A r / (weight q r m:ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hrq : r ≤ q := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hr
  have hl : (1:ℝ)/((m:ℝ)*(weightPrime q r m:ℝ)) ≤
      (count q m:ℝ)/((m:ℝ)^(q+1)*(weight q r m:ℝ)) := by
    exact_mod_cast (lemma1_reciprocal q m r hq hm hrq).1
  have ha := mul_le_mul_of_nonneg_left hl (hA r hrq)
  rw [u_eq_count q m hm]
  convert ha using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

end AttackFourier
