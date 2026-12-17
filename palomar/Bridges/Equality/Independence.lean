module

public import Bridges.Equality.KeySpaces
public import Proofs.Equality.MacSubgroupTargets

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeC
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem law_ext (p r : MacCircuit.KeyDistribution X Y) (h : p.mass = r.mass) : p = r := by
  cases p
  cases r
  cases h
  rfl

theorem coset_mass (C : AddSubgroup (X → Y)) (a : X → Y) :
    (ChallengeMAC.cosetLaw X Y C a).mass = MacSubgroup.cosetMass C a := by
  funext F
  unfold ChallengeMAC.cosetLaw ChallengeMAC.lawOfMap MacSubgroup.cosetMass
  simp only [Finset.sum_div]
  congr 1
  · ext c
    simp
  · funext c
    split_ifs <;> simp
    congr 1
    exact Subsingleton.elim _ _

theorem subgroup_mass (C : AddSubgroup (X → Y)) :
    (ChallengeMAC.subgroupLaw X Y C).mass = MacSubgroup.cosetMass C 0 := by
  have h := coset_mass C (0 : X → Y)
  simpa only [ChallengeMAC.subgroupLaw, ChallengeMAC.cosetLaw, ChallengeMAC.lawOfMap, zero_add] using h

theorem coset_law (C : AddSubgroup (X → Y)) (a : X → Y) :
    BridgeCore.law (ChallengeMAC.cosetLaw X Y C a) = MacSubgroup.cosetDistribution C a := by
  apply law_ext
  exact coset_mass C a

theorem subgroup_law (C : AddSubgroup (X → Y)) :
    BridgeCore.law (ChallengeMAC.subgroupLaw X Y C) = MacSubgroup.cosetDistribution C 0 := by
  apply law_ext
  exact subgroup_mass C

theorem weight_eq (χ : ChallengeMAC.Characters X Y) :
    ChallengeMAC.characterWeight X Y χ = MacBounds.charWeight χ := rfl

theorem annihilator_iff (C : AddSubgroup (X → Y)) (χ : ChallengeMAC.Characters X Y) :
    χ ∈ ChallengeMAC.annihilator X Y C ↔ MacSubgroup.annihilates C χ := Iff.rfl

theorem restricted_character_eq (C : AddSubgroup (X → Y)) (χ : ChallengeMAC.Characters X Y) :
    ChallengeMAC.restrictCharacter X Y C χ = MacSubgroup.restrictedCharacter C χ := by
  ext c
  rfl

theorem block_iff (C : AddSubgroup (X → Y)) (S : Finset X) (ξ χ : AddChar C ℂ) :
    χ ∈ ChallengeMAC.block X Y C S ξ ↔ MacSubgroup.InBlock C S ξ χ := by
  change (∀ c : C, (∀ x : S, c.val x = 0) → (χ * ξ⁻¹) c = 1) ↔ _
  simp only [MacSubgroup.InBlock, div_eq_mul_inv]
  have hzero (c : C) : MacSubgroup.restrictionMap C S c = 0 ↔ ∀ x : S, c.val x = 0 := by
    change (fun x : S => c.val x) = (fun _ => 0) ↔ _
    exact funext_iff
  simp only [hzero]

theorem reach_iff (C : AddSubgroup (X → Y)) (q : ℕ) (χ : AddChar C ℂ) :
    χ ∈ ChallengeMAC.reach X Y C q ↔ MacSubgroup.Reachable C q χ := by
  change (∃ ψ, ChallengeMAC.characterWeight X Y ψ ≤ q ∧ ChallengeMAC.restrictCharacter X Y C ψ = χ) ↔ _
  simp only [weight_eq, restricted_character_eq, MacSubgroup.Reachable]

theorem block_count (C : AddSubgroup (X → Y)) (S : Finset X) (q : ℕ) (ξ : AddChar C ℂ) :
    ChallengeMAC.blockReachCount X Y C S q ξ = (MacSubgroup.blockReach C q S ξ).card := by
  have he : ChallengeMAC.block X Y C S ξ ∩ ChallengeMAC.reach X Y C q =
      (MacSubgroup.blockReach C q S ξ : Set (AddChar C ℂ)) := by
    ext χ
    simp only [Set.mem_inter_iff, Finset.mem_coe, MacSubgroup.blockReach, Finset.mem_filter,
      Finset.mem_univ, true_and, block_iff, reach_iff]
  rw [ChallengeMAC.blockReachCount, he, Set.ncard_coe_finset]

def rulePayoff (q : ℕ) (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool)
    (F : X → Y) (o : ChallengeMAC.Output X Y q) : ℝ :=
  if rule (fun i => (o i).1) (fun i => decide (F (o i).1 = (o i).2)) then 1 else 0

theorem correctness_payoff {q n : ℕ} (p : ChallengeMAC.KeyDistribution X Y)
    (s : ChallengeMAC.Strategy X Y q n)
    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) :
    ChallengeMAC.correctnessSuccess X Y p s rule =
      MacSubgroup.payoff (BridgeCore.law p) (BridgeCore.strategy s) (rulePayoff q rule) := by
  unfold ChallengeMAC.correctnessSuccess MacSubgroup.payoff rulePayoff
  simp only [BridgeCore.outcome_eq, ite_mul, one_mul, zero_mul]
  rfl

theorem correctness_values (p : ChallengeMAC.KeyDistribution X Y) (q : ℕ)
    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) :
    insert 0 {r | ∃ n : ℕ, ∃ s : ChallengeMAC.Strategy X Y q n,
      r = ChallengeMAC.correctnessSuccess X Y p s rule} =
      MacSubgroup.payoffValues (BridgeCore.law p) q (rulePayoff q rule) := by
  ext r
  change (r = 0 ∨ ∃ n, ∃ s : ChallengeMAC.Strategy X Y q n,
    r = ChallengeMAC.correctnessSuccess X Y p s rule) ↔ _
  constructor
  · rintro (h | ⟨n,s,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨n,BridgeCore.strategy s,h.trans (correctness_payoff p s rule)⟩
  · rintro (h | ⟨n,s,h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨n,BridgeCore.strategyBack s,?_⟩
      simpa only [correctness_payoff, BridgeCore.strategyBack_roundtrip] using h

theorem correctness_optimum (p : ChallengeMAC.KeyDistribution X Y) (q : ℕ)
    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) :
    ChallengeMAC.correctnessOPT X Y p q rule =
      sSup (MacSubgroup.payoffValues (BridgeCore.law p) q (rulePayoff q rule)) := by
  unfold ChallengeMAC.correctnessOPT
  rw [correctness_values]

theorem rule_invariant (q : ℕ) (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool)
    (b F : X → Y) (o : ChallengeMAC.Output X Y q) :
    rulePayoff q rule (b+F) (MacSubgroup.outputShift b q o) = rulePayoff q rule F o := by
  have hloc : (fun i => ((MacSubgroup.outputShift b q o) i).1) = (fun i => (o i).1) := rfl
  have hflags : (fun i => decide ((b+F) ((MacSubgroup.outputShift b q o) i).1 = ((MacSubgroup.outputShift b q o) i).2)) =
      (fun i => decide (F (o i).1 = (o i).2)) := by
    funext i
    change decide (b (o i).1 + F (o i).1 = (o i).2 + b (o i).1) = _
    simp only [add_comm ((o i).2) (b (o i).1), add_left_cancel_iff]
  unfold rulePayoff
  rw [hloc, hflags]
end BridgeC
