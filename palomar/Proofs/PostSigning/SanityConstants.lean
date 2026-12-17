module

public import Proofs.PostSigning.Crossings

@[expose] public section

noncomputable section
namespace SolutionMAC2
open ChallengeMAC2

theorem sanity_K_values : K 0=1 ∧ K 1=4 ∧ K 2=18 ∧ K 3=110 := by norm_num [K]

theorem sanity_Kstar_values : Kstar 0=1 ∧ Kstar 1=4 ∧ Kstar 2=9+4*Real.sqrt 2 := by
  have h8 : Real.sqrt 8 = 2*Real.sqrt 2 := by
    calc
      _ = Real.sqrt ((4:ℝ)*2) := by norm_num
      _ = Real.sqrt 4 * Real.sqrt 2 := Real.sqrt_mul (by norm_num) _
      _ = _ := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Kstar,h8]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem sanity_q0_bound (N m : ℕ) : K 0 * (N-0:ℕ)/(m:ℝ) = (N:ℝ)/(m:ℝ) := by simp [K]

theorem sanity_rho_7_1 : rho 7 1=6/7 ∧ K 1/7=4/7 ∧ K 1/7 < rho 7 1 := by
  norm_num [rho,K,Nat.choose]

theorem sanity_rho_crossing_equal_q1 : rho 5 1=K 1/5 := by norm_num [rho,K,Nat.choose]

end SolutionMAC2
end
