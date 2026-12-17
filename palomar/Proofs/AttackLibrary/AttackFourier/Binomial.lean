module

public import Proofs.AttackLibrary.AttackFourier.Definitions
public import Proofs.AttackLibrary.AttackMoments.Threshold

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AttackFourier

theorem lemma1 (q m r : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m) (hr : r ≤ q) :
    (m:ℚ)^q * weight q r m ≤ count q m * weightPrime q r m ∧
    ((m:ℚ)^q * weight q r m = count q m * weightPrime q r m ↔ r = 0) := by
  have hm' : (1:ℚ) < m := by exact_mod_cast (show 1 < m by omega)
  simpa only [weight, weightPrime, count, AttackMoments.weight,
    AttackMoments.weightPrime, AttackMoments.thresholdCount, AttackMoments.partialBinomial]
    using AttackMoments.threshold_lemma q r (m:ℚ) hr hm'

theorem weight_positive (q r m : ℕ) (hm : 2 ≤ m) :
    0 < weight q r m ∧ 0 < weightPrime q r m := by
  have ht : (0:ℚ) ≤ m-1 := by
    have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have aux (n : ℕ) : (0:ℚ) < ∑ j ∈ Finset.range (q-r+1), (n.choose j:ℚ)*((m:ℚ)-1)^j := by
    apply lt_of_lt_of_le (show (0:ℚ) < (n.choose 0:ℚ)*((m:ℚ)-1)^0 by simp)
    exact Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)) (by simp)
  exact ⟨aux (q+1), aux q⟩

theorem lemma1_reciprocal (q m r : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m) (hr : r ≤ q) :
    1 / ((m:ℚ) * weightPrime q r m) ≤ count q m / ((m:ℚ)^(q+1) * weight q r m) ∧
    (1 / ((m:ℚ) * weightPrime q r m) = count q m / ((m:ℚ)^(q+1) * weight q r m) ↔ r = 0) := by
  have mp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨wp,wpp⟩ := weight_positive q r m hm
  obtain ⟨hl,he⟩ := lemma1 q m r hq hm hr
  have d1 : (0:ℚ) < (m:ℚ)*weightPrime q r m := mul_pos mp wpp
  have d2 : (0:ℚ) < (m:ℚ)^(q+1)*weight q r m := mul_pos (pow_pos mp _) wp
  constructor
  · apply (div_le_div_iff₀ d1 d2).2
    nlinarith [mul_le_mul_of_nonneg_left hl (le_of_lt mp), pow_succ (m:ℚ) q]
  · rw [div_eq_div_iff (ne_of_gt d1) (ne_of_gt d2)]
    have hx : (1:ℚ)*((m:ℚ)^(q+1)*weight q r m)=count q m*((m:ℚ)*weightPrime q r m) ↔
        (m:ℚ)^q*weight q r m=count q m*weightPrime q r m := by
      rw [one_mul, pow_succ]
      constructor <;> intro h <;> nlinarith
    exact hx.trans he

theorem uRat_eq_count (q m : ℕ) (hm : 2 ≤ m) :
    uRat q m = count q m / (m:ℚ)^(q+1) := by
  have hm0 : (m:ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold uRat count
  rw [show (1:ℚ)-1/m=(m-1)/m by field_simp, div_pow]
  field_simp

end AttackFourier
