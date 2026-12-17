module

public import Proofs.Equality.QueryInequalities
public import Proofs.Equality.Optimality
public import Proofs.Equality.Parity
public import Proofs.Equality.Subgroups

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
namespace ChallengeMAC
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]
end ChallengeMAC
open scoped BigOperators
noncomputable section
namespace ChallengeMAC
end ChallengeMAC
namespace ChallengeMAC
open scoped BigOperators
attribute [local instance] Classical.propDecidable
section Model
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end Model
section Targets
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem theoremV (hY : 2 ≤ Fintype.card Y) : TheoremV X Y := by
  exact @SolutionMAC.theoremV X Y _ _ _ _ _ hY


theorem lemmaL_per_key (q : ℕ) (hq : 1 ≤ q) (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) :
    ∃ n : ℕ, ∃ s : Strategy X Y q n, ∀ F : Key X Y, perKeySuccess X Y s F = u q (Fintype.card Y) := by
  exact @SolutionMAC.lemmaL_per_key X Y _ _ _ _ _ q hq hX hY


theorem lemmaL (p : KeyDistribution X Y) (q : ℕ) (hq : 1 ≤ q)
    (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) : u q (Fintype.card Y) ≤ OPT X Y p q := by
  exact @SolutionMAC.lemmaL X Y _ _ _ _ _ p q hq hX hY


theorem theoremW_eq (p : KeyDistribution X Y) (q : ℕ) (hq : 1 ≤ q)
    (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q+1) p.mass) :
    OPT X Y p q = u q (Fintype.card Y) := by
  exact @SolutionMAC.theoremW_eq X Y _ _ _ _ _ p q hq hX hY hp


theorem theoremW_full (p : KeyDistribution X Y) (q : ℕ) (hq : 1 ≤ q)
    (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q+1) p.mass) :
    (∀ S : Finset X, S.card = q+1 → ∀ y : S → Y, ∀ g ∈ Vq (X:=X) (Y:=Y) q,
      eventEnergy p.mass S y g ≤ u q (Fintype.card Y) * energy p.mass g) ∧
    OPT X Y p q = u q (Fintype.card Y) := by
  exact @SolutionMAC.theoremW_full X Y _ _ _ _ _ p q hq hX hY hp


theorem corollary36 (p : KeyDistribution X Y) (hX : 2 ≤ Fintype.card X)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise 3 p.mass) :
    OPT X Y p 1 = (2*(Fintype.card Y:ℝ)-1)/(Fintype.card Y:ℝ)^2 := by
  exact @SolutionMAC.corollary36 X Y _ _ _ _ _ p hX hY hp


theorem corollary37 (p : KeyDistribution X Y) (hX : 3 ≤ Fintype.card X)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise 5 p.mass) :
    OPT X Y p 2 = (3*(Fintype.card Y:ℝ)^2-3*(Fintype.card Y:ℝ)+1)/(Fintype.card Y:ℝ)^3 := by
  exact @SolutionMAC.corollary37 X Y _ _ _ _ _ p hX hY hp


theorem corollary37_impossible (p : KeyDistribution X Y) (hX : Fintype.card X < 3) : OPT X Y p 2 = 0 := by
  exact @SolutionMAC.corollary37_impossible X Y _ _ _ _ _ p hX


theorem dual_distance (C : AddSubgroup (Key X Y)) (t : ℕ) :
    KWise t (subgroupLaw X Y C).mass ↔
      ∀ χ ∈ annihilator X Y C, χ ≠ 1 → t+1 ≤ characterWeight X Y χ := by
  exact @SolutionMAC.dual_distance X Y _ _ _ _ _ C t


theorem coset_dual_distance (C : AddSubgroup (Key X Y)) (a : Key X Y) (t : ℕ) :
    KWise t (cosetLaw X Y C a).mass ↔
      ∀ χ ∈ annihilator X Y C, χ ≠ 1 → t+1 ≤ characterWeight X Y χ := by
  exact @SolutionMAC.coset_dual_distance X Y _ _ _ _ _ C a t


theorem coset_optimum (C : AddSubgroup (Key X Y)) (a : Key X Y) (q : ℕ) :
    OPT X Y (cosetLaw X Y C a) q = OPT X Y (subgroupLaw X Y C) q := by
  exact @SolutionMAC.coset_optimum X Y _ _ _ _ _ C a q


theorem correctness_only_optimum (C : AddSubgroup (Key X Y)) (a : Key X Y) (q : ℕ)
    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) :
    correctnessOPT X Y (cosetLaw X Y C a) q rule = correctnessOPT X Y (subgroupLaw X Y C) q rule := by
  exact @SolutionMAC.correctness_only_optimum X Y _ _ _ _ _ C a q rule


theorem reachable_character_attack (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise (q+1) (subgroupLaw X Y C).mass) (a : Key X Y) :
    reachableBound X Y C q ≤ OPT X Y (cosetLaw X Y C a) q := by
  exact @SolutionMAC.reachable_character_attack X Y _ _ _ _ _ C q hY hp a


theorem reachable_character_strategy_at_least (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise (q+1) (subgroupLaw X Y C).mass)
    (S : Finset X) (hS : S.card = q+1) (ξ₀ : AddChar C ℂ) (a : Key X Y) :
    ∃ n : ℕ, ∃ s : Strategy X Y q n,
      (blockReachCount X Y C S q ξ₀:ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤ success X Y (cosetLaw X Y C a) s := by
  exact @SolutionMAC.reachable_character_strategy_at_least X Y _ _ _ _ _ C q hY hp S hS ξ₀ a


theorem trivial_block_alternative (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q) (subgroupLaw X Y C).mass)
    (S : Finset X) (hS : S.card = q+1) :
    nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q ≤ blockReachCount X Y C S q 1 := by
  exact @SolutionMAC.trivial_block_alternative X Y _ _ _ _ _ C q hq hY hp S hS


theorem strict_bound_exists (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)
    (hY : 2 ≤ Fintype.card Y) (hp : ExactlyKWise X Y (2*q) (subgroupLaw X Y C)) :
    ∃ S : Finset X, S.card = q+1 ∧ 1 ≤ projectedWeightCount X Y C S q ∧
      u q (Fintype.card Y) < ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1) ∧
      ∀ a : Key X Y, ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1)
        ≤ OPT X Y (cosetLaw X Y C a) q := by
  exact @SolutionMAC.strict_bound_exists X Y _ _ _ _ _ C q hq hY hp


theorem strict_bound_forall (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)
    (hY : 2 ≤ Fintype.card Y) (hp : ExactlyKWise X Y (2*q) (subgroupLaw X Y C))
    (d : Characters X Y) (hd : d ∈ annihilator X Y C) (hwt : characterWeight X Y d = 2*q+1)
    (S : Finset X) (hS : S.card = q+1) (hsub : S ⊆ support d) :
    1 ≤ projectedWeightCount X Y C S q ∧
      u q (Fintype.card Y) < ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1) ∧
      ∀ a : Key X Y, ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1)
        ≤ OPT X Y (cosetLaw X Y C a) q := by
  exact @SolutionMAC.strict_bound_forall X Y _ _ _ _ _ C q hq hY hp d hd hwt S hS hsub


theorem sanity_threewise_two_points : ∃ p : KeyDistribution (Fin 2) (ZMod 2), KWise 3 p.mass := by
  exact @SolutionMAC.sanity_threewise_two_points


theorem sanity_kwise_small_domain (p : KeyDistribution X Y) (k : ℕ) (hk : Fintype.card X < k)
    (hp : KWise k p.mass) : p.mass = uniform := by
  exact @SolutionMAC.sanity_kwise_small_domain X Y _ _ _ _ _ p k hk hp


theorem sanity_zero_query (p : KeyDistribution X Y) (hX : 1 ≤ Fintype.card X)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise 1 p.mass) : OPT X Y p 0 = 1/(Fintype.card Y:ℝ) := by
  exact @SolutionMAC.sanity_zero_query X Y _ _ _ _ _ p hX hY hp


theorem sanity_OPT_bounds (p : KeyDistribution X Y) (q : ℕ) : 0 ≤ OPT X Y p q ∧ OPT X Y p q ≤ 1 := by
  exact @SolutionMAC.sanity_OPT_bounds X Y _ _ _ _ _ p q


attribute [-instance] ZMod.instField in
theorem sanity_uniform_binary_q0 : OPT (Fin 1) (ZMod 2) (uniformLaw (Fin 1) (ZMod 2)) 0 = 1/2 := by
  exact @SolutionMAC.sanity_uniform_binary_q0


attribute [-instance] ZMod.instField in
theorem sanity_uniform_binary_q1 : OPT (Fin 2) (ZMod 2) (uniformLaw (Fin 2) (ZMod 2)) 1 = 3/4 := by
  exact @SolutionMAC.sanity_uniform_binary_q1


attribute [-instance] ZMod.instField in
theorem sanity_uniform_binary_q2 : OPT (Fin 3) (ZMod 2) (uniformLaw (Fin 3) (ZMod 2)) 2 = 7/8 := by
  exact @SolutionMAC.sanity_uniform_binary_q2


attribute [-instance] ZMod.instField in
theorem sanity_W_hypotheses (q : ℕ) :
    KWise (2*q+1) (uniformLaw (Fin (q+1)) (ZMod 2)).mass ∧
    ∃ n : ℕ, Nonempty (Strategy (Fin (q+1)) (ZMod 2) q n) := by
  exact @SolutionMAC.sanity_W_hypotheses q


theorem sanity_weighted_span (p : KeyDistribution X Y) (q : ℕ) :
    (∀ g ∈ Vq (X:=X) (Y:=Y) q, weighted X Y p g ∈ lowDegree X Y p q) ∧
    (∀ v ∈ lowDegree X Y p q, ∃ g ∈ Vq (X:=X) (Y:=Y) q, weighted X Y p g = v) := by
  exact @SolutionMAC.sanity_weighted_span X Y _ _ _ _ _ p q


theorem sanity_block_bound (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hp : KWise (q+1) (subgroupLaw X Y C).mass) (S : Finset X) (hS : S.card = q+1) (ξ₀ : AddChar C ℂ) :
    (blockReachCount X Y C S q ξ₀:ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤ 1 := by
  exact @SolutionMAC.sanity_block_bound X Y _ _ _ _ _ C q hp S hS ξ₀


theorem sanity_character_finite (C : AddSubgroup (Key X Y)) :
    (Set.univ : Set (AddChar C ℂ)).Finite := by
  exact @SolutionMAC.sanity_character_finite X Y _ _ _ _ _ C


theorem sanity_projected_bound (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)
    (hY : 2 ≤ Fintype.card Y) (hp : ExactlyKWise X Y (2*q) (subgroupLaw X Y C))
    (S : Finset X) (hS : S.card = q+1) :
    ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤ 1 := by
  exact @SolutionMAC.sanity_projected_bound X Y _ _ _ _ _ C q hq hY hp S hS

end Targets

attribute [-instance] ZMod.instField in
theorem even_parity (q : ℕ) (hq : 1 ≤ q) :
    ExactlyKWise (Fin (2*q+1)) (ZMod 2) (2*q) (subgroupLaw _ _ (evenParityCode (2*q+1))) ∧
    OPT _ _ (subgroupLaw _ _ (evenParityCode (2*q+1))) q = 1 ∧ u q 2 < 1 := by
  exact @SolutionMAC.even_parity q hq


theorem zero_sum (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (q : ℕ) (hq : 1 ≤ q) (hY : 2 ≤ Fintype.card Y) :
    ExactlyKWise (Fin (2*q+1)) Y (2*q) (subgroupLaw _ _ (zeroSumCode (2*q+1) Y)) ∧
    ∀ a : Fin (2*q+1) → Y, u q (Fintype.card Y) + ((Fintype.card Y:ℝ)-1)/(Fintype.card Y:ℝ)^(q+1)
      ≤ OPT _ _ (cosetLaw _ _ (zeroSumCode (2*q+1) Y) a) q := by
  exact @SolutionMAC.zero_sum Y _ _ _ q hq hY


theorem zero_sum_one_query (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (hY : 2 ≤ Fintype.card Y) : OPT (Fin 3) Y (subgroupLaw _ _ (zeroSumCode 3 Y)) 1 =
      oneQueryZeroSumValue (Fintype.card Y) := by
  exact @SolutionMAC.zero_sum_one_query Y _ _ _ hY


attribute [-instance] ZMod.instField in
theorem sanity_parity_independence : KWise 2 (subgroupLaw _ _ (evenParityCode 3)).mass := by
  exact @SolutionMAC.sanity_parity_independence


attribute [-instance] ZMod.instField in
theorem sanity_ternary_exact : ExactlyKWise (Fin 3) (ZMod 3) 2 (subgroupLaw _ _ (zeroSumCode 3 (ZMod 3))) := by
  exact @SolutionMAC.sanity_ternary_exact


attribute [-instance] ZMod.instField in
theorem sanity_full_binary_count : blockReachCount (Fin 2) (ZMod 2) ⊤ Finset.univ 1 1 = 3 := by
  exact @SolutionMAC.sanity_full_binary_count


theorem sanity_full_count (q : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y] :
    blockReachCount (Fin (q+1)) Y ⊤ Finset.univ q 1 = (Fintype.card Y)^(q+1)-(Fintype.card Y-1)^(q+1) := by
  exact @SolutionMAC.sanity_full_count q Y _ _ _


attribute [-instance] ZMod.instField in
theorem sanity_parity_count : blockReachCount (Fin 3) (ZMod 2) (evenParityCode 3) firstTwo 1 1 = 4 := by
  exact @SolutionMAC.sanity_parity_count


attribute [-instance] ZMod.instField in
theorem sanity_ternary_count : blockReachCount (Fin 3) (ZMod 3) (zeroSumCode 3 (ZMod 3)) firstTwo 1 1 = 7 := by
  exact @SolutionMAC.sanity_ternary_count


theorem sanity_binary_remark : oneQueryZeroSumValue 2 = 1 := by
  exact @SolutionMAC.sanity_binary_remark

end ChallengeMAC
namespace ChallengeMAC
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
section CountingChecks
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem sanity_oracle_basis (n : ℕ) (F : Key X Y) (x : X) (z : Y) (a : Fin n) :
    oracle X Y n F (EuclideanSpace.single (x,z,a) 1) =
      EuclideanSpace.single (x,z + F x,a) 1 := by
  exact @SolutionMAC.sanity_oracle_basis X Y _ _ _ _ _ n F x z a


theorem lemma44_block_formula (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q) (subgroupLaw X Y C).mass)
    (S : Finset X) (hS : S.card = q+1) (ξ₀ : AddChar C ℂ) :
    blockReachCount X Y C S q ξ₀ = blockFormulaSum C S q ξ₀ := by
  exact @SolutionMAC.lemma44_block_formula X Y _ _ _ _ _ C q hY hp S hS ξ₀

end CountingChecks

theorem lemma_binomial (q m r : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m) (hr : r ≤ q) :
    (m:ℚ)^q * weight q r m ≤ count q m * weightPrime q r m ∧
    ((m:ℚ)^q * weight q r m = count q m * weightPrime q r m ↔ r = 0) := by
  exact @SolutionMAC.lemma_binomial q m r hq hm hr


theorem sanity_count_u (q m : ℕ) (hm : 1 ≤ m) :
    count q m / (m:ℚ)^(q+1) = uRat q m := by
  exact @SolutionMAC.sanity_count_u q m hm


theorem zero_sum_one_query_all_cosets (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (hY : 2 ≤ Fintype.card Y) (a : Fin 3 → Y) :
    OPT (Fin 3) Y (cosetLaw _ _ (zeroSumCode 3 Y) a) 1 = oneQueryZeroSumValue (Fintype.card Y) := by
  exact @SolutionMAC.zero_sum_one_query_all_cosets Y _ _ _ hY a

end
end ChallengeMAC
