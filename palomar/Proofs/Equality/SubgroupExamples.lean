module

public import Proofs.Equality.Subgroups
public import Proofs.Equality.SubgroupCounting

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC
open ChallengeMAC
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem sanity_projected_bound (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)
    (hY : 2 ≤ Fintype.card Y) (hp : ExactlyKWise X Y (2*q) (subgroupLaw X Y C))
    (S : Finset X) (hS : S.card = q+1) :
    ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤ 1 := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeD.exact_kwise] at hp
  rw [BridgeD.nu_eq, BridgeD.projected_count]
  exact (BlockCounting.subgroup_attack_lower C q hq hp.1 S hS 0).trans
    (BlockCounting.codeOpt_bounds C 0 q).2

attribute [-instance] ZMod.instField in
theorem sanity_parity_independence : KWise 2 (subgroupLaw _ _ (evenParityCode 3)).mass := by
  exact (even_parity 1 (by omega)).1.1

attribute [-instance] ZMod.instField in
theorem sanity_ternary_exact : ExactlyKWise (Fin 3) (ZMod 3) 2 (subgroupLaw _ _ (zeroSumCode 3 (ZMod 3))) := by
  exact (zero_sum (ZMod 3) 1 (by omega) (by norm_num)).1

attribute [-instance] ZMod.instField in
theorem sanity_parity_count : blockReachCount (Fin 3) (ZMod 2) (evenParityCode 3) firstTwo 1 1 = 4 := by
  rw [evenParityCode, BridgeC.block_count, BridgeD.zero_sum_eq]
  have h := BridgeD.short_count (Y:=ZMod 2) firstTwo (by norm_num [firstTwo]) (by norm_num)
  norm_num at h
  exact_mod_cast h

attribute [-instance] ZMod.instField in
theorem sanity_ternary_count : blockReachCount (Fin 3) (ZMod 3) (zeroSumCode 3 (ZMod 3)) firstTwo 1 1 = 7 := by
  rw [BridgeC.block_count, BridgeD.zero_sum_eq]
  have h := BridgeD.short_count (Y:=ZMod 3) firstTwo (by norm_num [firstTwo]) (by norm_num)
  norm_num at h
  exact_mod_cast h

theorem sanity_binary_remark : oneQueryZeroSumValue 2 = 1 := by
  norm_num [oneQueryZeroSumValue]

end SolutionMAC
