module

public import Proofs.MAC.SigningModel

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
namespace MAC.Signing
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

end MAC.Signing
