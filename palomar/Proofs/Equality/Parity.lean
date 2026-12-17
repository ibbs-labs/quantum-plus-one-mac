module

public import Bridges.Equality.Independence

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC
open ChallengeMAC
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem dual_distance (C : AddSubgroup (Key X Y)) (t : ℕ) :

    KWise t (subgroupLaw X Y C).mass ↔

      ∀ χ ∈ annihilator X Y C, χ ≠ 1 → t+1 ≤ characterWeight X Y χ := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeCore.kwise_eq, BridgeC.subgroup_mass]
  simpa only [BridgeC.annihilator_iff, BridgeC.weight_eq] using MacSubgroup.dual_distance C t

theorem coset_dual_distance (C : AddSubgroup (Key X Y)) (a : Key X Y) (t : ℕ) :

    KWise t (cosetLaw X Y C a).mass ↔

      ∀ χ ∈ annihilator X Y C, χ ≠ 1 → t+1 ≤ characterWeight X Y χ := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeCore.kwise_eq, BridgeC.coset_mass]
  simpa only [BridgeC.annihilator_iff, BridgeC.weight_eq] using MacSubgroup.coset_dual_distance C a t

theorem coset_optimum (C : AddSubgroup (Key X Y)) (a : Key X Y) (q : ℕ) :

    OPT X Y (cosetLaw X Y C a) q = OPT X Y (subgroupLaw X Y C) q := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  simp only [BridgeCore.optimum_eq, BridgeC.coset_law, BridgeC.subgroup_law]
  exact MacSubgroup.coset_optimum C a q

theorem correctness_only_optimum (C : AddSubgroup (Key X Y)) (a : Key X Y) (q : ℕ)

    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) :

    correctnessOPT X Y (cosetLaw X Y C a) q rule = correctnessOPT X Y (subgroupLaw X Y C) q rule := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  simp only [BridgeC.correctness_optimum, BridgeC.coset_law, BridgeC.subgroup_law]
  exact MacSubgroup.coset_payoff_optimum C a q (BridgeC.rulePayoff q rule) (BridgeC.rule_invariant q rule)

theorem reachable_character_attack (C : AddSubgroup (Key X Y)) (q : ℕ)

    (hY : 2 ≤ Fintype.card Y) (hp : KWise (q+1) (subgroupLaw X Y C).mass) (a : Key X Y) :

    reachableBound X Y C q ≤ OPT X Y (cosetLaw X Y C a) q := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeCore.kwise_eq, BridgeC.subgroup_mass] at hp
  simp only [BridgeCore.optimum_eq, BridgeC.coset_law]
  unfold reachableBound
  apply csSup_le
  · exact ⟨0,Set.mem_insert _ _⟩
  · rintro v (rfl | ⟨S,hS,ξ,rfl⟩)
    · exact (MacCircuit.OPT_bounds (MacSubgroup.cosetDistribution C a) q).1
    · rw [BridgeC.block_count]
      exact MacSubgroup.reachable_character_attack C q S hS hp ξ a

theorem reachable_character_strategy_at_least (C : AddSubgroup (Key X Y)) (q : ℕ)

    (hY : 2 ≤ Fintype.card Y) (hp : KWise (q+1) (subgroupLaw X Y C).mass)

    (S : Finset X) (hS : S.card = q+1) (ξ₀ : AddChar C ℂ) (a : Key X Y) :

    ∃ n : ℕ, ∃ s : Strategy X Y q n,

      (blockReachCount X Y C S q ξ₀:ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤ success X Y (cosetLaw X Y C a) s := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeCore.kwise_eq, BridgeC.subgroup_mass] at hp
  obtain ⟨n,s,hs⟩ := MacSubgroup.reachable_character_strategy_at_least C q S hS hY hp ξ₀ a
  refine ⟨n,BridgeCore.strategyBack s,?_⟩
  simpa only [BridgeC.block_count, BridgeCore.success_eq, BridgeC.coset_law,
    BridgeCore.strategyBack_roundtrip] using hs

end SolutionMAC
