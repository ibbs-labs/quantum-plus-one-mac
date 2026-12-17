module

public import Bridges.Equality.CharacterBlocks

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC
open ChallengeMAC

section Generic
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem trivial_block_alternative (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)

    (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q) (subgroupLaw X Y C).mass)

    (S : Finset X) (hS : S.card = q+1) :

    nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q ≤ blockReachCount X Y C S q 1 := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeCore.kwise_eq, BridgeC.subgroup_mass] at hp
  rw [BridgeD.nu_eq, BridgeD.projected_count, BridgeC.block_count]
  simpa only [hS] using BlockCounting.trivial_block_injection_lower_bound C S q hq hp

theorem strict_bound_exists (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)

    (hY : 2 ≤ Fintype.card Y) (hp : ExactlyKWise X Y (2*q) (subgroupLaw X Y C)) :

    ∃ S : Finset X, S.card = q+1 ∧ 1 ≤ projectedWeightCount X Y C S q ∧

      u q (Fintype.card Y) < ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1) ∧

      ∀ a : Key X Y, ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1)

        ≤ OPT X Y (cosetLaw X Y C a) q := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeD.exact_kwise] at hp
  obtain ⟨δ,S,ha,hw,hsub,hS,hA,hbound⟩ := BlockCounting.strict_bound C q hq hY hp.1 hp.2
  refine ⟨S,hS,?_,?_,?_⟩
  · simpa only [BridgeD.projected_count] using hA
  · rw [BridgeD.nu_eq, BridgeD.projected_count, BridgeCore.uniformTarget_eq,
      MacBounds.u_eq_count q _ hY, ← BlockCounting.ball_count_cast q _ (by omega)]
    have hd : (0:ℝ) < (Fintype.card Y:ℝ)^(q+1) := pow_pos (by exact_mod_cast (show 0<Fintype.card Y by omega)) _
    apply (div_lt_div_iff_of_pos_right hd).mpr
    rw [Nat.cast_add]
    have hh : (0:ℝ) < ((BlockCounting.projectionLevel C S q).card:ℝ) := by exact_mod_cast (show 0<(BlockCounting.projectionLevel C S q).card by omega)
    linarith
  · intro a
    simpa only [BridgeD.nu_eq, BridgeD.projected_count, BridgeD.coset_opt] using (hbound a).1

end Generic

attribute [-instance] ZMod.instField in
theorem even_parity (q : ℕ) (hq : 1 ≤ q) :

    ExactlyKWise (Fin (2*q+1)) (ZMod 2) (2*q) (subgroupLaw _ _ (evenParityCode (2*q+1))) ∧

    OPT _ _ (subgroupLaw _ _ (evenParityCode (2*q+1))) q = 1 ∧ u q 2 < 1 := by
  have he := BlockCounting.even_parity_optimum q hq
  refine ⟨?_,?_,?_⟩
  · rw [BridgeD.exact_kwise]
    simpa only [evenParityCode, BridgeD.zero_sum_eq] using And.intro he.1 he.2.1
  · rw [BridgeD.subgroup_opt]
    simpa only [evenParityCode, BridgeD.zero_sum_eq] using he.2.2
  · rw [BridgeCore.uniformTarget_eq, MacBounds.u_eq_count q 2 (by omega)]
    have hh : (MacBounds.count q 2:ℝ)=(2:ℝ)^(q+1)-1 := by norm_num [MacBounds.count]
    rw [hh]
    apply (div_lt_one (by positivity : (0:ℝ)<2^(q+1))).mpr
    linarith

theorem zero_sum (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

    (q : ℕ) (hq : 1 ≤ q) (hY : 2 ≤ Fintype.card Y) :

    ExactlyKWise (Fin (2*q+1)) Y (2*q) (subgroupLaw _ _ (zeroSumCode (2*q+1) Y)) ∧

    ∀ a : Fin (2*q+1) → Y, u q (Fintype.card Y) + ((Fintype.card Y:ℝ)-1)/(Fintype.card Y:ℝ)^(q+1)

      ≤ OPT _ _ (cosetLaw _ _ (zeroSumCode (2*q+1) Y) a) q := by
  refine ⟨?_,?_⟩
  · rw [BridgeD.exact_kwise, BridgeD.zero_sum_eq]
    exact BlockCounting.zeroSum_exact q hY
  · intro a
    rw [BridgeCore.uniformTarget_eq, BridgeD.coset_opt, BridgeD.zero_sum_eq]
    exact (BlockCounting.zeroSum_optimum_lower q hq hY a).2.2

theorem zero_sum_one_query (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

    (hY : 2 ≤ Fintype.card Y) : OPT (Fin 3) Y (subgroupLaw _ _ (zeroSumCode 3 Y)) 1 =

      oneQueryZeroSumValue (Fintype.card Y) := by
  rw [BridgeD.subgroup_opt, BridgeD.zero_sum_eq]
  exact BlockCounting.zeroSum_one_exact hY

end SolutionMAC
