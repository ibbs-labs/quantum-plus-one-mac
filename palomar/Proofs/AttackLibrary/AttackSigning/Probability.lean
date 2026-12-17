module

public import Proofs.AttackLibrary.AttackSigning.Basic
public import Proofs.MatrixSquareRoot

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
namespace AttackSigning
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem unitaryMatrix_star_mul {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n) :
    (unitaryMatrix X Y U).conjTranspose * unitaryMatrix X Y U = 1 := by
  ext i j
  calc
    _ = ⟪U (EuclideanSpace.single i 1), U (EuclideanSpace.single j 1)⟫_ℂ := by
      simp only [unitaryMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    _ = ⟪EuclideanSpace.single i (1:ℂ), EuclideanSpace.single j (1:ℂ)⟫_ℂ := U.inner_map_map _ _
    _ = _ := by simp [EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]

theorem conjugate_trace {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (ρ : Matrix (Register X Y n) (Register X Y n) ℂ) :
    Matrix.trace (conjugate X Y U ρ) = Matrix.trace ρ := by
  rw [conjugate, Matrix.trace_mul_cycle, unitaryMatrix_star_mul, Matrix.one_mul]

theorem runState_trace {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y)
    (k : ℕ) (hk : k ≤ q) : Matrix.trace (runState X Y s F k hk) = 1 := by
  induction k with
  | zero => simpa [runState, conjugate_trace] using s.initial.trace_one
  | succ k ih => simpa only [runState, conjugate_trace] using ih (Nat.le_of_succ_le hk)

theorem finalState_trace {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) :
    Matrix.trace (finalState X Y s F) = 1 := runState_trace s F q le_rfl

theorem psd_trace_nonneg {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M.PosSemidef) : 0 ≤ (Matrix.trace M).re := by
  have hd : ∀ i, 0 ≤ (M i i).re := by
    intro i
    simpa [dotProduct, Pi.single_apply] using hM.re_dotProduct_nonneg (Pi.single i 1)
  simpa [Matrix.trace] using Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hd i)

theorem psd_trace_mul_nonneg {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  have hs : (MacProofs.psdSqrt hA).conjTranspose = MacProofs.psdSqrt hA := (MacProofs.psdSqrt_posSemidef hA).isHermitian
  have hp := hB.mul_mul_conjTranspose_same (MacProofs.psdSqrt hA)
  rw [hs] at hp
  have ht := psd_trace_nonneg _ hp
  rw [Matrix.trace_mul_cycle, MacProofs.psdSqrt_mul_self hA] at ht
  exact ht

theorem outcomeProbability_nonneg {q n : ℕ} (s : Strategy X Y q n)
    (F : Key X Y) (o : Output X Y q) : 0 ≤ outcomeProbability X Y s F o := by
  exact psd_trace_mul_nonneg _ _ (finalState_positive s F) (s.measurement_positive o)

theorem outcomeProbability_total {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) :
    ∑ o, outcomeProbability X Y s F o = 1 := by
  simp only [outcomeProbability, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    s.measurement_complete, Matrix.mul_one, finalState_trace, Complex.one_re]

theorem success_nonneg {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n) :
    0 ≤ success X Y p s := by
  classical
  apply Finset.sum_nonneg
  intro F _
  apply mul_nonneg (p.nonneg F)
  apply Finset.sum_nonneg
  intro o _
  split_ifs
  · exact outcomeProbability_nonneg s F o
  · exact le_rfl

theorem success_le_one {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n) :
    success X Y p s ≤ 1 := by
  classical
  calc
    success X Y p s ≤ ∑ F, p.mass F * ∑ o, outcomeProbability X Y s F o := by
      apply Finset.sum_le_sum
      intro F _
      apply mul_le_mul_of_nonneg_left _ (p.nonneg F)
      apply Finset.sum_le_sum
      intro o _
      split_ifs
      · exact le_rfl
      · exact outcomeProbability_nonneg s F o
    _ = 1 := by simp [outcomeProbability_total, p.total]

theorem achievable_bddAbove (p : KeyDistribution X Y) (q : ℕ) :
    BddAbove (achievable X Y p q) := by
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨n,s,rfl⟩)
  · exact zero_le_one
  · exact success_le_one p s

theorem success_le_OPT {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n) :
    success X Y p s ≤ OPT X Y p q :=
  le_csSup (achievable_bddAbove p q) (Or.inr ⟨n,s,rfl⟩)

theorem OPT_bounds (p : KeyDistribution X Y) (q : ℕ) :
    0 ≤ OPT X Y p q ∧ OPT X Y p q ≤ 1 := by
  constructor
  · exact le_csSup (achievable_bddAbove p q) (Or.inl rfl)
  · change sSup (achievable X Y p q) ≤ 1
    refine csSup_le (s := achievable X Y p q) (a := (1:ℝ)) ⟨0,Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨n,s,rfl⟩)
    · exact zero_le_one
    · exact success_le_one p s

end AttackSigning
