module

public import Bridges.Equality.StrictBounds
public import Proofs.Equality.ZeroQuery
public import Proofs.Equality.ParityExamples
public import Proofs.Equality.SubgroupExamples

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC
open ChallengeMAC
section Generic
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem strict_bound_forall (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)

    (hY : 2 ≤ Fintype.card Y) (hp : ExactlyKWise X Y (2*q) (subgroupLaw X Y C))

    (d : Characters X Y) (hd : d ∈ annihilator X Y C) (hwt : characterWeight X Y d = 2*q+1)

    (S : Finset X) (hS : S.card = q+1) (hsub : S ⊆ support d) :

    1 ≤ projectedWeightCount X Y C S q ∧

      u q (Fintype.card Y) < ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1) ∧

      ∀ a : Key X Y, ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1)

        ≤ OPT X Y (cosetLaw X Y C a) q := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeD.exact_kwise] at hp
  rw [BridgeC.annihilator_iff] at hd
  rw [BridgeC.weight_eq] at hwt
  change S ⊆ MacBounds.support d at hsub
  obtain ⟨hA,hbound⟩ := BlockCounting.strict_bound_forall C q hq hY hp.1 d hd hwt S hsub hS
  refine ⟨?_,?_,?_⟩
  · simpa only [BridgeD.projected_count] using hA
  · rw [BridgeD.nu_eq,BridgeD.projected_count,BridgeCore.uniformTarget_eq,
      MacBounds.u_eq_count q _ hY,← BlockCounting.ball_count_cast q _ (by omega)]
    have hpos : (0:ℝ)<(Fintype.card Y:ℝ)^(q+1) := pow_pos (by exact_mod_cast (show 0<Fintype.card Y by omega)) _
    apply (div_lt_div_iff_of_pos_right hpos).mpr
    rw [Nat.cast_add]
    have hh : (0:ℝ)<((BlockCounting.projectionLevel C S q).card:ℝ) := by exact_mod_cast (show 0<(BlockCounting.projectionLevel C S q).card by omega)
    linarith
  · intro a
    simpa only [BridgeD.nu_eq,BridgeD.projected_count,BridgeD.coset_opt] using (hbound a).1

theorem lemma44_block_formula (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q) (subgroupLaw X Y C).mass)
    (S : Finset X) (hS : S.card = q+1) (ξ₀ : AddChar C ℂ) :
    blockReachCount X Y C S q ξ₀ = blockFormulaSum C S q ξ₀ := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeCore.kwise_eq,BridgeC.subgroup_mass] at hp
  rw [BridgeC.block_count]
  obtain ⟨ρ,hρ⟩ := BlockCounting.character_restriction_onto C ξ₀
  rw [BridgeA.formula_sum C S q ξ₀ ρ hρ,← hρ]
  exact BridgeA.block_formula_all C q hp S hS ρ

end Generic

theorem zero_sum_one_query_all_cosets (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (hY : 2 ≤ Fintype.card Y) (a : Fin 3 → Y) :
    OPT (Fin 3) Y (cosetLaw _ _ (zeroSumCode 3 Y) a) 1 = oneQueryZeroSumValue (Fintype.card Y) := by
  rw [BridgeD.coset_opt,BridgeD.zero_sum_eq]
  exact BlockCounting.zeroSum_one_exact_coset hY a

end SolutionMAC
end
