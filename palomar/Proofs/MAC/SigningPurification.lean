module

public import Proofs.MAC.SigningExpansion
public import Proofs.MAC.SigningTrace
public import Proofs.MatrixSquareRoot

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
namespace MAC.Signing
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

def initialColumn {q n : ℕ} (s : Strategy X Y q n) (j : Register X Y n) : Hilbert X Y n :=
  (WithLp.equiv 2 _).symm (fun i => MacProofs.psdSqrt s.initial.positive i j)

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

end MAC.Signing
