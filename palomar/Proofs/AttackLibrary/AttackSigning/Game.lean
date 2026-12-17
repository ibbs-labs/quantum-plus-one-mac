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
namespace AttackSigning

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

def wins (q : ℕ) (F : Key X Y) (o : Output X Y q) : Prop :=
  Function.Injective (fun i => (o i).1) ∧ ∀ i, F (o i).1 = (o i).2

def outcomeProbability {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y)
    (o : Output X Y q) : ℝ :=
  (Matrix.trace (finalState X Y s F * s.measurement o)).re

def success {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n) : ℝ := by
  classical
  exact ∑ F, p.mass F * ∑ o, if wins X Y q F o then outcomeProbability X Y s F o else 0

def achievable (p : KeyDistribution X Y) (q : ℕ) : Set ℝ :=
  {r | r = 0 ∨ ∃ n : ℕ, ∃ s : Strategy X Y q n, r = success X Y p s}

def OPT (p : KeyDistribution X Y) (q : ℕ) : ℝ := sSup (achievable X Y p q)

abbrev KeySupport (p : KeyDistribution X Y) := {F : Key X Y // 0 < p.mass F}

instance supportFintype (p : KeyDistribution X Y) : Fintype (KeySupport X Y p) :=
  Fintype.ofFinite _

abbrev KeyHilbert (p : KeyDistribution X Y) := EuclideanSpace ℂ (KeySupport X Y p)

def weighted (p : KeyDistribution X Y) (f : Key X Y → ℂ) : KeyHilbert X Y p :=
  (WithLp.equiv 2 _).symm (fun F => (Real.sqrt (p.mass F.val) : ℂ) * f F.val)

abbrev Characters := X → AddChar Y ℂ

def characterWeight (χ : Characters X Y) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => χ x ≠ 1)).card

def characterValue (χ : Characters X Y) (F : Key X Y) : ℂ := ∏ x, χ x (F x)

def lowDegree (p : KeyDistribution X Y) (q : ℕ) : Submodule ℂ (KeyHilbert X Y p) :=
  Submodule.span ℂ {v | ∃ χ : Characters X Y,
    characterWeight X Y χ ≤ q ∧ v = weighted X Y p (characterValue X Y χ)}

def P (p : KeyDistribution X Y) (q : ℕ) : KeyHilbert X Y p →L[ℂ] KeyHilbert X Y p :=
  (lowDegree X Y p q).subtypeL.comp (lowDegree X Y p q).orthogonalProjectionOnto

def keyEvent (S : Finset X) (y : ↥S → Y) (F : Key X Y) : Prop :=
  ∀ x : ↥S, F x = y x

def Pi (p : KeyDistribution X Y) (S : Finset X) (y : ↥S → Y) :
    KeyHilbert X Y p →L[ℂ] KeyHilbert X Y p := by
  classical
  exact (Matrix.toEuclideanLin (Matrix.diagonal
    (fun F : KeySupport X Y p => if keyEvent X Y S y F.val then (1 : ℂ) else 0))).toContinuousLinearMap

abbrev Assignment (q : ℕ) := (S : {S : Finset X // S.card = q+1}) × (↥S.val → Y)

def compression (p : KeyDistribution X Y) (q : ℕ) (a : Assignment X Y q) :=
  (P X Y p q).comp ((Pi X Y p a.1.val a.2).comp (P X Y p q))

def operatorBound (p : KeyDistribution X Y) (q : ℕ) : ℝ :=
  sSup (Set.range (fun a : Assignment X Y q => ‖compression X Y p q a‖))

def TheoremV : Prop := ∀ (p : KeyDistribution X Y) (q : ℕ), 1 ≤ q →
  (Fintype.card X < q+1 → OPT X Y p q = 0) ∧
  (q+1 ≤ Fintype.card X → OPT X Y p q ≤ operatorBound X Y p q)

end AttackSigning
