module

public import Definitions.MAC
public import Proofs.MacCircuit.Game
public import Proofs.MacBounds.Definitions

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeCore
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

def law (p : ChallengeMAC.KeyDistribution X Y) : MacCircuit.KeyDistribution X Y :=
  ⟨p.mass, p.nonneg, p.total⟩
def lawBack (p : MacCircuit.KeyDistribution X Y) : ChallengeMAC.KeyDistribution X Y :=
  ⟨p.mass, p.nonneg, p.total⟩
def strategy {q n : ℕ} (s : ChallengeMAC.Strategy X Y q n) : MacCircuit.Strategy X Y q n :=
  ⟨⟨s.initial.matrix, s.initial.positive, s.initial.trace_one⟩,
    s.gates, s.measurement, s.measurement_positive, s.measurement_complete⟩
def strategyBack {q n : ℕ} (s : MacCircuit.Strategy X Y q n) : ChallengeMAC.Strategy X Y q n :=
  ⟨⟨s.initial.matrix, s.initial.positive, s.initial.trace_one⟩,
    s.gates, s.measurement, s.measurement_positive, s.measurement_complete⟩

@[simp] theorem law_roundtrip (p : ChallengeMAC.KeyDistribution X Y) : lawBack (law p) = p := rfl
@[simp] theorem lawBack_roundtrip (p : MacCircuit.KeyDistribution X Y) : law (lawBack p) = p := rfl
@[simp] theorem strategy_roundtrip {q n} (s : ChallengeMAC.Strategy X Y q n) :
    strategyBack (strategy s) = s := rfl
@[simp] theorem strategyBack_roundtrip {q n} (s : MacCircuit.Strategy X Y q n) :
    strategy (strategyBack s) = s := rfl

theorem runState_eq {q n} (s : ChallengeMAC.Strategy X Y q n) (F : X → Y)
    (k : ℕ) (hk : k ≤ q) :
    ChallengeMAC.runState X Y s F k hk = MacCircuit.runState X Y (strategy s) F k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ChallengeMAC.runState, MacCircuit.runState]
    rw [ih]
    rfl

theorem finalState_eq {q n} (s : ChallengeMAC.Strategy X Y q n) (F : X → Y) :
    ChallengeMAC.finalState X Y s F = MacCircuit.finalState X Y (strategy s) F :=
  runState_eq s F q le_rfl

theorem outcome_eq {q n} (s : ChallengeMAC.Strategy X Y q n) (F : X → Y)
    (o : ChallengeMAC.Output X Y q) :
    ChallengeMAC.outcomeProbability X Y s F o = MacCircuit.outcomeProbability X Y (strategy s) F o := by
  unfold ChallengeMAC.outcomeProbability MacCircuit.outcomeProbability
  rw [finalState_eq]
  rfl

theorem perKey_eq {q n} (s : ChallengeMAC.Strategy X Y q n) (F : X → Y) :
    ChallengeMAC.perKeySuccess X Y s F =
      ∑ o, if MacCircuit.wins X Y q F o then MacCircuit.outcomeProbability X Y (strategy s) F o else 0 := by
  unfold ChallengeMAC.perKeySuccess
  simp only [outcome_eq]
  rfl

theorem success_eq {q n} (p : ChallengeMAC.KeyDistribution X Y) (s : ChallengeMAC.Strategy X Y q n) :
    ChallengeMAC.success X Y p s = MacCircuit.success X Y (law p) (strategy s) := by
  unfold ChallengeMAC.success MacCircuit.success
  simp only [outcome_eq]
  rfl

theorem achievable_eq (p : ChallengeMAC.KeyDistribution X Y) (q : ℕ) :
    ChallengeMAC.achievable X Y p q = MacCircuit.achievable X Y (law p) q := by
  ext r
  constructor
  · rintro (h | ⟨n,s,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨n,strategy s,h.trans (success_eq p s)⟩
  · rintro (h | ⟨n,s,h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨n,strategyBack s,?_⟩
      simpa only [success_eq, strategyBack_roundtrip] using h

theorem optimum_eq (p : ChallengeMAC.KeyDistribution X Y) (q : ℕ) :
    ChallengeMAC.OPT X Y p q = MacCircuit.OPT X Y (law p) q := by
  unfold ChallengeMAC.OPT MacCircuit.OPT
  rw [achievable_eq]

theorem operatorBound_eq (p : ChallengeMAC.KeyDistribution X Y) (q : ℕ) :
    ChallengeMAC.operatorBound X Y p q = MacCircuit.operatorBound X Y (law p) q := rfl

theorem oracle_eq (n : ℕ) (F : X → Y) :
    ChallengeMAC.oracle X Y n F = MacCircuit.oracle X Y n F := rfl
theorem weighted_eq (p : ChallengeMAC.KeyDistribution X Y) (g : (X → Y) → ℂ) :
    ChallengeMAC.weighted X Y p g = MacCircuit.weighted X Y (law p) g := rfl
theorem lowDegree_eq (p : ChallengeMAC.KeyDistribution X Y) (q : ℕ) :
    ChallengeMAC.lowDegree X Y p q = MacCircuit.lowDegree X Y (law p) q := rfl
theorem kwise_eq (k : ℕ) (p : (X → Y) → ℝ) : ChallengeMAC.KWise k p = MacBounds.KWise k p := rfl
theorem uniform_eq : ChallengeMAC.uniform (A:=X → Y) = MacBounds.uniform := rfl
theorem polynomial_eq (q : ℕ) : ChallengeMAC.Vq (X:=X) (Y:=Y) q = MacBounds.Vq q := rfl
theorem energy_eq (p : (X → Y) → ℝ) (g : (X → Y) → ℂ) :
    ChallengeMAC.energy p g = MacBounds.energy p g := rfl
theorem eventEnergy_eq (p : (X → Y) → ℝ) (S : Finset X) (y : S → Y) (g : (X → Y) → ℂ) :
    ChallengeMAC.eventEnergy p S y g = MacBounds.eventEnergy p S y g := rfl
theorem uniformTarget_eq (q m : ℕ) : ChallengeMAC.u q m = MacBounds.u q m := rfl
end BridgeCore
