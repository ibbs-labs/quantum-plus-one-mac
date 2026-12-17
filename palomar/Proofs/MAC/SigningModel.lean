module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
namespace MAC.Signing

variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

abbrev Key := X → Y
abbrev Register (n : ℕ) := X × Y × Fin n
abbrev Hilbert (n : ℕ) := EuclideanSpace ℂ (Register X Y n)
abbrev Output (q : ℕ) := Fin (q + 1) → X × Y

structure KeyDistribution where
  mass : Key X Y → ℝ
  nonneg : ∀ F, 0 ≤ mass F
  total : ∑ F, mass F = 1

structure Density (n : ℕ) where
  matrix : Matrix (Register X Y n) (Register X Y n) ℂ
  positive : matrix.PosSemidef
  trace_one : Matrix.trace matrix = 1

def oraclePermutation (n : ℕ) (F : Key X Y) : Register X Y n ≃ Register X Y n where
  toFun i := (i.1, i.2.1 + F i.1, i.2.2)
  invFun i := (i.1, i.2.1 - F i.1, i.2.2)
  left_inv i := by simp
  right_inv i := by simp

def oracle (n : ℕ) (F : Key X Y) : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (oraclePermutation X Y n F)

def unitaryMatrix {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n) :
    Matrix (Register X Y n) (Register X Y n) ℂ :=
  fun i j => U (EuclideanSpace.single j 1) i

def conjugate {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (ρ : Matrix (Register X Y n) (Register X Y n) ℂ) :=
  unitaryMatrix X Y U * ρ * (unitaryMatrix X Y U).conjTranspose

structure Strategy (q n : ℕ) where
  initial : Density X Y n
  gates : Fin (q + 1) → (Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
  measurement : Output X Y q → Matrix (Register X Y n) (Register X Y n) ℂ
  measurement_positive : ∀ o, (measurement o).PosSemidef
  measurement_complete : ∑ o, measurement o = 1

def runState {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) :
    (k : ℕ) → k ≤ q → Matrix (Register X Y n) (Register X Y n) ℂ
  | 0, _ => conjugate X Y (s.gates ⟨0, Nat.zero_lt_succ q⟩) s.initial.matrix
  | k + 1, h => conjugate X Y (s.gates ⟨k+1, Nat.lt_succ_of_le h⟩)
      (conjugate X Y (oracle X Y n F) (runState s F k (Nat.le_of_succ_le h)))

def finalState {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) :=
  runState X Y s F q le_rfl

end MAC.Signing
