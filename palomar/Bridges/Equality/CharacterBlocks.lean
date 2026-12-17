module

public import Bridges.Equality.Independence
public import Proofs.Equality.ExactIdentities

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeD
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem nu_eq (k m j : ℕ) : ChallengeMAC.nu k m j = BlockCounting.ball k j m := rfl

theorem projected_count (C : AddSubgroup (X → Y)) (S : Finset X) (q : ℕ) :
    ChallengeMAC.projectedWeightCount X Y C S q = (BlockCounting.projectionLevel C S q).card := by
  have hs : ChallengeMAC.projectedDual X Y C S ∩
      {χ | ChallengeMAC.outsideWeight X Y χ = q} =
      (↑(BlockCounting.projectionLevel C S q) : Set (ChallengeMAC.Outside X S → AddChar Y ℂ)) := by
    ext χ
    simp only [ChallengeMAC.projectedDual, Set.mem_inter_iff, Set.mem_image,
      Set.mem_setOf_eq, Finset.mem_coe, BlockCounting.projectionLevel,
      BlockCounting.projectedAnnihilator, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [BridgeC.annihilator_iff]
    rfl
  unfold ChallengeMAC.projectedWeightCount
  rw [hs, Set.ncard_coe_finset]

theorem zero_sum_eq (n : ℕ) : ChallengeMAC.zeroSumCode n Y = BlockCounting.zeroSum (I:=Fin n) (Y:=Y) := by
  ext F
  rfl

section GeneralInstances
variable [DecidableEq X] [DecidableEq Y]

theorem exact_kwise (C : AddSubgroup (X → Y)) (k : ℕ) :
    ChallengeMAC.ExactlyKWise X Y k (ChallengeMAC.subgroupLaw X Y C) ↔
    MacBounds.KWise k (MacSubgroup.cosetMass C 0) ∧
      ¬ MacBounds.KWise (k+1) (MacSubgroup.cosetMass C 0) := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  simp only [ChallengeMAC.ExactlyKWise, BridgeCore.kwise_eq, BridgeC.subgroup_mass]

theorem subgroup_opt (C : AddSubgroup (X → Y)) (q : ℕ) :
    ChallengeMAC.OPT X Y (ChallengeMAC.subgroupLaw X Y C) q = BlockCounting.codeOpt C 0 q := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeCore.optimum_eq, BridgeC.subgroup_law]

theorem coset_opt (C : AddSubgroup (X → Y)) (a : X → Y) (q : ℕ) :
    ChallengeMAC.OPT X Y (ChallengeMAC.cosetLaw X Y C a) q = BlockCounting.codeOpt C a q := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hy
  rw [BridgeCore.optimum_eq, BridgeC.coset_law]
end GeneralInstances
end BridgeD
