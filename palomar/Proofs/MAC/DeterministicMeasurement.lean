module

public import Proofs.MAC.MeasurementSubmission

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Signing
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem deterministic_measurement_run {q n : ℕ} (s : Strategy X Y q n) (F : X → Y)
    (o₀ : Output X Y q) (hp : ∀ o, outcomeProbability s F o = if o₀=o then 1 else 0)
    (next : Output X Y q → Tree X Y (privateDimension X Y n)) :
    run (.instrument (Measurement.instrument s.measurement s.measurement_positive s.measurement_complete)
      (fun k => next ((Fintype.equivFin (Output X Y q)).symm k))) F (postState s F) (wins q) ∅ =
    run (next o₀) F (Measurement.leftAction (MacProofs.psdSqrt (s.measurement_positive o₀)) (postState s F)) (wins q) ∅ := by
  change (∑ k,run (next ((Fintype.equivFin (Output X Y q)).symm k)) F
    (Measurement.leftAction (MacProofs.psdSqrt (s.measurement_positive ((Fintype.equivFin (Output X Y q)).symm k)))
      (postState s F)) (wins q) ∅) = _
  calc
    _ = ∑ o,run (next o) F
        (Measurement.leftAction (MacProofs.psdSqrt (s.measurement_positive o)) (postState s F)) (wins q) ∅ := by
      apply Fintype.sum_equiv (Fintype.equivFin (Output X Y q)).symm
      intro k; rfl
    _ = _ := ?_
  apply Finset.sum_eq_single o₀
  · intro o _ ho
    have he := measured_energy s F o
    rw [hp,if_neg (Ne.symm ho)] at he
    have hb := run_win_bounds (next o) q F
      (Measurement.leftAction (MacProofs.psdSqrt (s.measurement_positive o)) (postState s F)) ∅
    linarith [hb.1,hb.2]
  · simp

end MAC.Signing
