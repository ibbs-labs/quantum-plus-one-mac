module

public import Proofs.MAC.MeasurementSubmission
public import Proofs.AttackLibrary.PolynomialAttack

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Signing
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def fromAttack {q n : ℕ} (s : AttackSigning.Strategy X Y q n) : Strategy X Y q n where
  initial := ⟨s.initial.matrix,s.initial.positive,s.initial.trace_one⟩
  gates := s.gates
  measurement := s.measurement
  measurement_positive := s.measurement_positive
  measurement_complete := s.measurement_complete

theorem fromAttack_runState {q n : ℕ} (s : AttackSigning.Strategy X Y q n)
    (F : X → Y) (k : ℕ) (hk : k ≤ q) :
    runState X Y (fromAttack s) F k hk = AttackSigning.runState X Y s F k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runState,AttackSigning.runState,ih (Nat.le_of_succ_le hk)]
    rfl

theorem fromAttack_probability {q n : ℕ} (s : AttackSigning.Strategy X Y q n)
    (F : X → Y) (o : Output X Y q) :
    outcomeProbability (fromAttack s) F o = AttackSigning.outcomeProbability X Y s F o := by
  unfold outcomeProbability AttackSigning.outcomeProbability finalState AttackSigning.finalState
  rw [fromAttack_runState]
  rfl

theorem fromAttack_submission {q n : ℕ} (s : AttackSigning.Strategy X Y q n) (F : X → Y) :
    (∑ o, if AttackSigning.wins X Y q F o then AttackSigning.outcomeProbability X Y s F o else 0) ≤
      MAC.run (measurementStrategy (fromAttack s)).tree F (postState (fromAttack s) F) (MAC.wins q) ∅ := by
  have h := measurement_submission_lower (fromAttack s) F
  have he : (∑ o, if AttackSigning.wins X Y q F o then AttackSigning.outcomeProbability X Y s F o else 0) =
      (∑ o, if plusOneWins q F o then outcomeProbability (fromAttack s) F o else 0) := by
    apply Finset.sum_congr rfl
    intro o _
    by_cases ho : AttackSigning.wins X Y q F o
    · have hn : plusOneWins q F o := ho
      simp only [ho,hn,if_true,fromAttack_probability]
    · have hn : ¬plusOneWins q F o := ho
      simp only [ho,hn,if_false]
  rw [he]
  exact h

theorem theorem_s_linked (p q : ℕ) [Fact p.Prime] (hsize : 2*q+1 ≤ p) :
    letI : DecidableEq (ZMod p) := fun a b => Classical.propDecidable (a=b)
    ∃ n : ℕ, ∃ s : Strategy (ZMod p) (ZMod p) q n,
      ∃ v : MAC.Strategy (ZMod p) (ZMod p) (privateDimension (ZMod p) (ZMod p) n) (q+1),
        ∀ F : BlockCounting.polynomialCode (ZMod p) (2*q),
          ((p.choose q : ℝ)*((p : ℝ)-1)^q/(p : ℝ)^(2*q)) ≤
            MAC.run v.tree F.val (postState s F.val) (MAC.wins q) ∅ := by
  letI : DecidableEq (ZMod p) := fun a b => Classical.propDecidable (a=b)
  have hs : q+1 ≤ Fintype.card (ZMod p) := by simpa using (show q+1 ≤ p by omega)
  obtain ⟨n,s,hs⟩ := BlockCounting.polynomial_attack_pointwise (F := ZMod p) q hs
  refine ⟨n,fromAttack s,measurementStrategy (fromAttack s),?_⟩
  intro F
  have h := (hs F).trans (fromAttack_submission s F.val)
  simpa only [BlockCounting.attackRatio,ZMod.card] using h

end MAC.Signing
