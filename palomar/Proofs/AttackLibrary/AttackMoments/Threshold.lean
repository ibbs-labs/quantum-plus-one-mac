module

public import Proofs.AttackLibrary.AttackMoments.Binomial

@[expose] public section

open scoped BigOperators
namespace AttackMoments

def descendingBinomial (q k : ℕ) (t : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), (q.choose i:ℚ)*t^(q-i)

def mixedBinomial (q k : ℕ) (t : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), (q.choose (k-i):ℚ)*t^(q-i)

theorem descending_full (q : ℕ) (t : ℚ) : descendingBinomial q q t=(1+t)^q := by
  simpa [descendingBinomial,mul_comm] using (add_pow (1:ℚ) t q).symm

theorem descending_partial_lt (q k : ℕ) (t : ℚ) (hkq : k < q) (ht : 0 ≤ t) :
    descendingBinomial q k t < (1+t)^q := by
  have hle : descendingBinomial q k t ≤
      ∑ i ∈ Finset.range q, (q.choose i:ℚ)*t^(q-i) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i hi hni
    positivity
  have hfull := descending_full q t
  unfold descendingBinomial at hfull
  rw [Finset.sum_range_succ] at hfull
  simp only [Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,mul_one] at hfull
  linarith

theorem mixed_bound (q k : ℕ) (t : ℚ) (hkq : k ≤ q) (ht : 0 ≤ t) :
    mixedBinomial q k t ≤ (q.choose k:ℚ)*descendingBinomial q k t := by
  unfold mixedBinomial descendingBinomial
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
  have hb := binomial_step q k i hik hkq
  have hb' : (q.choose (k-i):ℚ) ≤ (q.choose k:ℚ)*(q.choose i:ℚ) := by
    exact_mod_cast hb.1.trans hb.2
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hb' (pow_nonneg ht (q-i))

theorem mixed_strict (q k : ℕ) (t : ℚ) (hkq : k < q) (ht : 0 ≤ t) :
    mixedBinomial q k t < (q.choose k:ℚ)*(1+t)^q := by
  have hp : (0:ℚ) < q.choose k := by exact_mod_cast Nat.choose_pos (le_of_lt hkq)
  exact lt_of_le_of_lt (mixed_bound q k t (le_of_lt hkq) ht)
    (mul_lt_mul_of_pos_left (descending_partial_lt q k t hkq ht) hp)

theorem mixed_scaled (q k : ℕ) (t : ℚ) (hkq : k ≤ q) :
    mixedBinomial q k t=t^(q-k)*partialBinomial q k t := by
  unfold mixedBinomial partialBinomial
  rw [← Finset.sum_range_reflect (fun j => (q.choose j:ℚ)*t^j) (k+1)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
  simp only [Nat.add_sub_cancel]
  rw [show q-i=(q-k)+(k-i) by omega,pow_add]
  ring

theorem gap_identity (q k : ℕ) (t : ℚ) (hkq : k ≤ q) :
    countValue q t*partialBinomial q k t-(1+t)^q*partialBinomial (q+1) k t =
      t^(k+1)*((q.choose k:ℚ)*(1+t)^q-mixedBinomial q k t) := by
  have hp : t^(k+1)*t^(q-k)=t^(q+1) := by
    rw [←pow_add]
    congr 1
    omega
  rw [mixed_scaled q k t hkq,partial_pascal]
  unfold countValue
  rw [show (1+t)^(q+1)=(1+t)^q*(1+t) from pow_succ _ _]
  rw [←hp]
  ring

theorem threshold_strict_at_k (q k : ℕ) (t : ℚ) (hkq : k < q) (ht : 0 < t) :
    (1+t)^q*partialBinomial (q+1) k t < countValue q t*partialBinomial q k t := by
  have h := mul_pos (pow_pos ht (k+1))
    (sub_pos.mpr (mixed_strict q k t hkq (le_of_lt ht)))
  rw [←gap_identity q k t (le_of_lt hkq)] at h
  linarith

theorem threshold_at_k (q k : ℕ) (t : ℚ) (hkq : k ≤ q) (ht : 0 < t) :
    (1+t)^q*partialBinomial (q+1) k t ≤ countValue q t*partialBinomial q k t ∧
    ((1+t)^q*partialBinomial (q+1) k t=countValue q t*partialBinomial q k t ↔ k=q) := by
  by_cases h : k=q
  · subst k
    rw [count_identity,full_binomial]
    constructor
    · exact le_of_eq (mul_comm _ _)
    · simp [mul_comm]
  · have hs := threshold_strict_at_k q k t (lt_of_le_of_ne hkq h) ht
    exact ⟨le_of_lt hs,iff_of_false (ne_of_lt hs) h⟩

def weight (q r : ℕ) (m : ℚ) : ℚ := partialBinomial (q+1) (q-r) (m-1)
def weightPrime (q r : ℕ) (m : ℚ) : ℚ := partialBinomial q (q-r) (m-1)
def thresholdCount (q : ℕ) (m : ℚ) : ℚ := m^(q+1)-(m-1)^(q+1)

theorem threshold_lemma (q r : ℕ) (m : ℚ) (hrq : r ≤ q) (hm : 1 < m) :
    m^q*weight q r m ≤ thresholdCount q m*weightPrime q r m ∧
    (m^q*weight q r m=thresholdCount q m*weightPrime q r m ↔ r=0) := by
  have h := threshold_at_k q (q-r) (m-1) (Nat.sub_le _ _) (by linarith)
  have hm' : 1+(m-1)=m := by ring
  have he : q-r=q ↔ r=0 := by omega
  simpa only [weight,weightPrime,thresholdCount,countValue,hm',he] using h

theorem count_at_m (q : ℕ) (m : ℚ) :
    ∑ j ∈ Finset.range (q+1), ((q+1).choose j:ℚ)*(m-1)^j=thresholdCount q m := by
  have h := count_identity q (m-1)
  have hm' : 1+(m-1)=m := by ring
  simpa only [partialBinomial,thresholdCount,countValue,hm'] using h

end AttackMoments
