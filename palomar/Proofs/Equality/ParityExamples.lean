module

public import Proofs.Equality.Parity
public import Proofs.Equality.ParityCounting

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC
open ChallengeMAC
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem sanity_block_bound (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hp : KWise (q+1) (subgroupLaw X Y C).mass) (S : Finset X) (hS : S.card = q+1) (ξ₀ : AddChar C ℂ) :
    (blockReachCount X Y C S q ξ₀:ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤ 1 := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeCore.kwise_eq, BridgeC.subgroup_mass] at hp
  rw [BridgeC.block_count]
  exact (MacSubgroup.reachable_character_attack C q S hS hp ξ₀ 0).trans
    (MacCircuit.OPT_bounds (MacSubgroup.cosetDistribution C 0) q).2

theorem sanity_character_finite (C : AddSubgroup (Key X Y)) :
    (Set.univ : Set (AddChar C ℂ)).Finite := Set.toFinite _

theorem sanity_full_count (q : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y] :
    blockReachCount (Fin (q+1)) Y ⊤ Finset.univ q 1 = (Fintype.card Y)^(q+1)-(Fintype.card Y-1)^(q+1) := by
  rw [BridgeC.block_count, BridgeC.full_block_card]
  exact BridgeC.low_card_nat q

attribute [-instance] ZMod.instField in
theorem sanity_full_binary_count : blockReachCount (Fin 2) (ZMod 2) ⊤ Finset.univ 1 1 = 3 := by
  have h := sanity_full_count 1 (ZMod 2)
  norm_num at h ⊢
  exact h
end SolutionMAC
