module

public import Proofs.MAC.POVMInstrument

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Signing
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def plusOneWins (q : ℕ) (F : X → Y) (o : Output X Y q) : Prop :=
  Function.Injective (fun i => (o i).1) ∧ ∀ i, F (o i).1=(o i).2

def outcomeProbability {q n : ℕ} (s : Strategy X Y q n) (F : X → Y)
    (o : Output X Y q) : ℝ := (Matrix.trace (finalState X Y s F * s.measurement o)).re

def measurementStrategy {q n : ℕ} (s : Strategy X Y q n) :
    MAC.Strategy X Y (privateDimension X Y n) (q+1) where
  tree := .instrument (Measurement.instrument s.measurement s.measurement_positive s.measurement_complete)
    (fun k => Submission.tests (List.ofFn ((Fintype.equivFin (Output X Y q)).symm k)))
  bound := by
    apply Finset.sup_le
    intro k _
    rw [Submission.tests_budget,List.length_ofFn]

theorem measured_energy {q n : ℕ} (s : Strategy X Y q n) (F : X → Y)
    (o : Output X Y q) :
    MAC.energy (Measurement.leftAction (MacProofs.psdSqrt (s.measurement_positive o)) (postState s F)) =
      outcomeProbability s F o := by
  unfold postState
  change MAC.energy (Measurement.leftAction (MacProofs.psdSqrt (s.measurement_positive o))
    (Measurement.flatten (vectorMatrix s F q le_rfl))) = _
  rw [Measurement.leftAction_flatten,Measurement.root_trace]
  rw [outcomeProbability,finalState,runState_factor]

theorem measurement_submission_lower {q n : ℕ} (s : Strategy X Y q n) (F : X → Y) :
    (∑ o, if plusOneWins q F o then outcomeProbability s F o else 0) ≤
      MAC.run (measurementStrategy s).tree F (postState s F) (MAC.wins q) ∅ := by
  change _ ≤ ∑ k, MAC.run
    (Submission.tests (List.ofFn ((Fintype.equivFin (Output X Y q)).symm k))) F
    (Measurement.leftAction (MacProofs.psdSqrt (s.measurement_positive ((Fintype.equivFin (Output X Y q)).symm k)))
      (postState s F)) (MAC.wins q) ∅
  calc
    _ = ∑ k : Fin (Fintype.card (Output X Y q)),
        if plusOneWins q F ((Fintype.equivFin (Output X Y q)).symm k)
        then outcomeProbability s F ((Fintype.equivFin (Output X Y q)).symm k) else 0 := by
      symm
      apply Fintype.sum_equiv (Fintype.equivFin (Output X Y q)).symm
      intro k; rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs with h
      · have hw := Submission.output_wins ((Fintype.equivFin (Output X Y q)).symm k) F h.1 h.2
          (Measurement.leftAction (MacProofs.psdSqrt (s.measurement_positive ((Fintype.equivFin (Output X Y q)).symm k)))
            (postState s F))
        change MAC.run (Submission.tests _) _ _ _ _ = _ at hw
        rw [hw,measured_energy]
      · exact (MAC.run_win_bounds _ q F _ ∅).1

end MAC.Signing
