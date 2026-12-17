module

public import Bridges.Equality.KeySpaces
public import Proofs.MacExact.Equality
public import Proofs.MacCircuit.TheoremV
public import Proofs.MacBinomial.Threshold

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC
open ChallengeMAC
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem theoremV (hY : 2 ≤ Fintype.card Y) : TheoremV X Y := by
  intro p q hq
  have h := MacCircuit.theoremV (X:=X) (Y:=Y) hY (BridgeCore.law p) q hq
  simpa only [BridgeCore.optimum_eq, BridgeCore.operatorBound_eq] using h

theorem lemmaL_per_key (q : ℕ) (hq : 1 ≤ q) (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) :

    ∃ n : ℕ, ∃ s : Strategy X Y q n, ∀ F : Key X Y, perKeySuccess X Y s F = u q (Fintype.card Y) := by
  obtain ⟨n,s,hs⟩ := MacExact.lemmaL_per_key (X:=X) (Y:=Y) q hX hY
  refine ⟨n,BridgeCore.strategyBack s,?_⟩
  intro F
  rw [BridgeCore.perKey_eq, BridgeCore.strategyBack_roundtrip]
  exact hs F

theorem lemmaL (p : KeyDistribution X Y) (q : ℕ) (hq : 1 ≤ q)

    (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) : u q (Fintype.card Y) ≤ OPT X Y p q := by
  rw [BridgeCore.optimum_eq]
  exact MacExact.lemmaL (BridgeCore.law p) q hX hY

theorem theoremW_eq (p : KeyDistribution X Y) (q : ℕ) (hq : 1 ≤ q)

    (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q+1) p.mass) :

    OPT X Y p q = u q (Fintype.card Y) := by
  rw [BridgeCore.optimum_eq]
  exact MacExact.theoremW_eq (BridgeCore.law p) q hq hX hY hp

theorem theoremW_full (p : KeyDistribution X Y) (q : ℕ) (hq : 1 ≤ q)

    (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q+1) p.mass) :

    (∀ S : Finset X, S.card = q+1 → ∀ y : S → Y, ∀ g ∈ Vq (X:=X) (Y:=Y) q,

      eventEnergy p.mass S y g ≤ u q (Fintype.card Y) * energy p.mass g) ∧

    OPT X Y p q = u q (Fintype.card Y) := by
  have h := MacExact.theoremW_full (BridgeCore.law p) q hq hX hY hp
  constructor
  · exact h.1
  · rw [BridgeCore.optimum_eq]
    exact h.2

theorem corollary36 (p : KeyDistribution X Y) (hX : 2 ≤ Fintype.card X)

    (hY : 2 ≤ Fintype.card Y) (hp : KWise 3 p.mass) :

    OPT X Y p 1 = (2*(Fintype.card Y:ℝ)-1)/(Fintype.card Y:ℝ)^2 := by
  rw [BridgeCore.optimum_eq]
  exact MacExact.corollary36 (BridgeCore.law p) hX hY hp

theorem corollary37 (p : KeyDistribution X Y) (hX : 3 ≤ Fintype.card X)

    (hY : 2 ≤ Fintype.card Y) (hp : KWise 5 p.mass) :

    OPT X Y p 2 = (3*(Fintype.card Y:ℝ)^2-3*(Fintype.card Y:ℝ)+1)/(Fintype.card Y:ℝ)^3 := by
  rw [BridgeCore.optimum_eq]
  exact MacExact.corollary37 (BridgeCore.law p) hX hY hp

theorem corollary37_impossible (p : KeyDistribution X Y) (hX : Fintype.card X < 3) : OPT X Y p 2 = 0 := by
  rw [BridgeCore.optimum_eq]
  exact MacCircuit.OPT_eq_zero_of_card (BridgeCore.law p) 2 hX

theorem lemma_binomial (q m r : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m) (hr : r ≤ q) :
    (m:ℚ)^q * weight q r m ≤ count q m * weightPrime q r m ∧
    ((m:ℚ)^q * weight q r m = count q m * weightPrime q r m ↔ r = 0) := by
  have hm' : (1:ℚ) < m := by exact_mod_cast (by omega : 1 < m)
  exact MacBinomial.threshold_lemma q r (m:ℚ) hr hm'

end SolutionMAC
