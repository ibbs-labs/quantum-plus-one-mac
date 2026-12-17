module

public import Proofs.AttackLibrary.AttackSigning.Assembly

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
namespace AttackSigning
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

def vectorMatrix {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) (k : ℕ) (hk : k ≤ q) :
    Matrix (Register X Y n) (Register X Y n) ℂ :=
  fun i j => runVector s F (initialColumn s j) k hk i

theorem vectorMatrix_zero {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) :
    vectorMatrix s F 0 (Nat.zero_le q) =
      unitaryMatrix X Y (s.gates ⟨0,Nat.zero_lt_succ q⟩) * MacProofs.psdSqrt s.initial.positive := by
  ext i j
  simpa [vectorMatrix,runVector,initialColumn,Matrix.mul_apply] using
    unitary_coordinates (s.gates ⟨0,Nat.zero_lt_succ q⟩) (initialColumn s j) i

theorem vectorMatrix_succ {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y)
    (k : ℕ) (hk : k+1 ≤ q) :
    vectorMatrix s F (k+1) hk = unitaryMatrix X Y (s.gates ⟨k+1,Nat.lt_succ_of_le hk⟩) *
      (unitaryMatrix X Y (oracle X Y n F) * vectorMatrix s F k (Nat.le_of_succ_le hk)) := by
  ext i j
  simp only [vectorMatrix,runVector,unitary_coordinates,Matrix.mul_apply]

theorem conjugate_factor {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (A : Matrix (Register X Y n) (Register X Y n) ℂ) :
    conjugate X Y U (A*A.conjTranspose) =
      (unitaryMatrix X Y U * A) * (unitaryMatrix X Y U * A).conjTranspose := by
  simp [conjugate,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem runState_factor {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y)
    (k : ℕ) (hk : k ≤ q) :
    runState X Y s F k hk = vectorMatrix s F k hk * (vectorMatrix s F k hk).conjTranspose := by
  induction k with
  | zero =>
    have hρ : s.initial.matrix = MacProofs.psdSqrt s.initial.positive * (MacProofs.psdSqrt s.initial.positive).conjTranspose := by
      rw [(MacProofs.psdSqrt_posSemidef s.initial.positive).isHermitian, MacProofs.psdSqrt_mul_self s.initial.positive]
    rw [runState,hρ,conjugate_factor,vectorMatrix_zero]
  | succ k ih =>
    rw [runState,ih (Nat.le_of_succ_le hk),conjugate_factor,conjugate_factor,vectorMatrix_succ]

theorem factor_trace {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    (Matrix.trace (A*A.conjTranspose)).re = ∑ i,∑ j,‖A i j‖^2 := by
  simp [Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_pow]

theorem densityPOVMExpansion {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y)
    (o : Output X Y q) :
    outcomeProbability X Y s F o = ∑ i,∑ j,‖measuredAmplitude s F o i j‖^2 := by
  let A := vectorMatrix s F q le_rfl
  let B := MacProofs.psdSqrt (s.measurement_positive o)
  have hM : s.measurement o = B*B := (MacProofs.psdSqrt_mul_self (s.measurement_positive o)).symm
  have hB : B.conjTranspose = B := (MacProofs.psdSqrt_posSemidef (s.measurement_positive o)).isHermitian
  have htr : Matrix.trace (A*A.conjTranspose*(B*B)) = Matrix.trace ((B*A)*(B*A).conjTranspose) := by
    rw [Matrix.conjTranspose_mul,hB]
    calc
      _ = Matrix.trace (B * (A*A.conjTranspose*B)) := by rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  calc
    outcomeProbability X Y s F o = (Matrix.trace (A*A.conjTranspose*(B*B))).re := by
      rw [outcomeProbability,finalState,runState_factor,hM]
    _ = (Matrix.trace ((B*A)*(B*A).conjTranspose)).re := congrArg Complex.re htr
    _ = ∑ i,∑ j,‖(B*A) i j‖^2 := factor_trace _
    _ = _ := rfl

end AttackSigning
