module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega

@[expose] public section

open scoped BigOperators
namespace AttackMoments

theorem binomial_step (q k i : ℕ) (hik : i ≤ k) (hkq : k ≤ q) :
    q.choose (k-i) ≤ q.choose k*k.choose i ∧
      q.choose k*k.choose i ≤ q.choose k*q.choose i := by
  constructor
  · have he := Nat.choose_mul (n := q) (Nat.sub_le k i)
    rw [Nat.choose_symm hik,Nat.sub_sub_self hik] at he
    have hp : 1 ≤ (q-(k-i)).choose i := Nat.succ_le_of_lt (Nat.choose_pos (by omega))
    calc
      q.choose (k-i) ≤ q.choose (k-i)*(q-(k-i)).choose i :=
        le_mul_of_one_le_right (Nat.zero_le _) hp
      _ = q.choose k*k.choose i := he.symm
  · exact Nat.mul_le_mul_left _ (Nat.choose_le_choose i hkq)

def partialBinomial (n k : ℕ) (t : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (k+1), (n.choose j:ℚ)*t^j

theorem partial_zero (n : ℕ) (t : ℚ) : partialBinomial n 0 t=1 := by
  simp [partialBinomial]

theorem partial_succ (n k : ℕ) (t : ℚ) :
    partialBinomial n (k+1) t=partialBinomial n k t+(n.choose (k+1):ℚ)*t^(k+1) := by
  exact Finset.sum_range_succ _ _

theorem partial_pascal (n k : ℕ) (t : ℚ) :
    partialBinomial (n+1) k t = (1+t)*partialBinomial n k t-(n.choose k:ℚ)*t^(k+1) := by
  induction k with
  | zero => simp [partial_zero]
  | succ k ih =>
    rw [partial_succ,partial_succ,ih,Nat.choose_succ_succ',Nat.cast_add,pow_succ,pow_succ]
    ring

theorem full_binomial (n : ℕ) (t : ℚ) : partialBinomial n n t=(1+t)^n := by
  simpa [partialBinomial,add_comm,mul_comm] using (add_pow t (1:ℚ) n).symm

def countValue (q : ℕ) (t : ℚ) : ℚ := (1+t)^(q+1)-t^(q+1)

theorem count_identity (q : ℕ) (t : ℚ) : partialBinomial (q+1) q t=countValue q t := by
  have h := partial_succ (q+1) q t
  rw [full_binomial,Nat.choose_self,Nat.cast_one,one_mul] at h
  unfold countValue
  linarith

end AttackMoments
