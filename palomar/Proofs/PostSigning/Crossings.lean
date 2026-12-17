module

public import Bridges.PostSigning.Sharpness
public import Proofs.PostSigning.PrimeCrossings

@[expose] public section

noncomputable section
namespace SolutionMAC2
open ChallengeMAC2

theorem theoremS_crossings (p : ℕ) (hp : p.Prime) :
    (K 1/(p:ℝ) < rho p 1 ↔ 7 ≤ p) ∧
    (K 2/(p:ℝ) < rho p 2 ↔ 41 ≤ p) ∧
    (K 3/(p:ℝ) < rho p 3 ↔ 673 ≤ p) := by
  have h1 : K 1 = 4 := by norm_num [K]
  have h2 : K 2 = 18 := by norm_num [K]
  have h3 : K 3 = 110 := by norm_num [K]
  simpa only [h1,h2,h3,rho,BlockCounting.attackRatio] using
    And.intro (BlockCounting.crossing_one_prime p hp)
      (And.intro (BlockCounting.crossing_two_prime p hp) (BlockCounting.crossing_three_prime p hp))

end SolutionMAC2
end
