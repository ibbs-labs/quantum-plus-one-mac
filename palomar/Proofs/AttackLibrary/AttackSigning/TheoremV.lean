module

public import Proofs.AttackLibrary.AttackSigning.DensityBridge
public import Proofs.AttackLibrary.AttackSigning.EventBridge

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackSigning
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem reorder_four {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    (∑ a,∑ b,∑ c,∑ d,f a b c d) = ∑ b,∑ c,∑ d,∑ a,f a b c d := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.sum_comm

theorem success_expansion {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n) :
    success X Y p s = ∑ o,∑ i,∑ j,∑ F,p.mass F *
      (if wins X Y q F o then ‖measuredAmplitude s F o i j‖^2 else 0) := by
  unfold success
  rw [← reorder_four]
  apply Finset.sum_congr rfl
  intro F _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : wins X Y q F o
  · simp only [h,if_true,densityPOVMExpansion,Finset.mul_sum]
  · simp [h]

theorem total_amplitude_energy {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n) :
    (∑ o,∑ i,∑ j,∑ F,p.mass F * ‖measuredAmplitude s F o i j‖^2) = 1 := by
  rw [← reorder_four]
  simp only [← Finset.mul_sum,← densityPOVMExpansion,outcomeProbability_total,mul_one,p.total]

theorem strategy_operator_bound {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n)
    (hq : q+1 ≤ Fintype.card X) : success X Y p s ≤ operatorBound X Y p q := by
  rw [success_expansion]
  calc
    _ ≤ ∑ o,∑ i,∑ j,operatorBound X Y p q *
        ∑ F,p.mass F * ‖measuredAmplitude s F o i j‖^2 := by
      apply Finset.sum_le_sum
      intro o _
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact output_energy_bound p q hq o _ (measuredAmplitude_lowDegree p s o i j)
    _ = operatorBound X Y p q := by
      simp only [← Finset.mul_sum,total_amplitude_energy,mul_one]

theorem OPT_operator_bound (p : KeyDistribution X Y) (q : ℕ)
    (hq : q+1 ≤ Fintype.card X) : OPT X Y p q ≤ operatorBound X Y p q := by
  change sSup (achievable X Y p q) ≤ operatorBound X Y p q
  refine csSup_le (s := achievable X Y p q) (a := operatorBound X Y p q) ⟨0,Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨n,s,rfl⟩)
  · exact operatorBound_nonneg p q hq
  · exact strategy_operator_bound p s hq

theorem theoremV (hY : 2 ≤ Fintype.card Y) : TheoremV X Y := by
  intro p q _
  exact ⟨OPT_eq_zero_of_card p q, OPT_operator_bound p q⟩

end AttackSigning
