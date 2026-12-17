module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
namespace ChallengeMAC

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

end ChallengeMAC

open scoped BigOperators
noncomputable section
namespace ChallengeMAC

def weight (q r m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (q-r+1), ((q+1).choose j : ℚ) * ((m:ℚ)-1)^j

def weightPrime (q r m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (q-r+1), (q.choose j : ℚ) * ((m:ℚ)-1)^j

def count (q m : ℕ) : ℚ := (m:ℚ)^(q+1)-((m:ℚ)-1)^(q+1)

def uRat (q m : ℕ) : ℚ := 1-(1-1/(m:ℚ))^(q+1)

def u (q m : ℕ) : ℝ := 1-(1-1/(m:ℝ))^(q+1)

def probability {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def uniform {A : Type*} [Fintype A] : A → ℝ := fun _ => 1/(Fintype.card A:ℝ)

def restrict {X Y : Type*} (S : Finset X) (F : X → Y) : ↥S → Y := fun x => F x

def marginal {X Y : Type*} [Fintype X] [Fintype Y]
    (S : Finset X) (p : (X → Y) → ℝ) (a : ↥S → Y) : ℝ := by
  classical
  exact ∑ F, if restrict S F = a then p F else 0

def KWise {X Y : Type*} [Fintype X] [Fintype Y]
    (k : ℕ) (p : (X → Y) → ℝ) : Prop :=
  ∀ S : Finset X, S.card ≤ k → ∀ a : ↥S → Y,
    marginal S p a = (1/(Fintype.card Y:ℝ))^S.card

def expectation {A V : Type*} [Fintype A] [AddCommMonoid V] [Module ℝ V]
    (p : A → ℝ) (f : A → V) : V := ∑ a, p a • f a

def DependsOn {X Y V : Type*} (S : Finset X) (f : (X → Y) → V) : Prop :=
  ∀ F G, (∀ x ∈ S, F x = G x) → f F = f G

abbrev CharacterFamily (X Y : Type*) [AddCommGroup Y] := X → AddChar Y ℂ

def support {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => ψ x ≠ 1)

def charWeight {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) : ℕ := (support ψ).card

def eval {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) (F : X → Y) : ℂ := ∏ x, ψ x (F x)

def Vq {X Y : Type*} [Fintype X] [AddCommGroup Y] (q : ℕ) : Submodule ℂ ((X → Y) → ℂ) :=
  Submodule.span ℂ {g | ∃ ψ : CharacterFamily X Y, charWeight ψ ≤ q ∧ g = eval ψ}

def energy {X Y : Type*} [Fintype X] [Fintype Y]
    (p : (X → Y) → ℝ) (g : (X → Y) → ℂ) : ℝ := by
  classical
  exact expectation p (fun F => ‖g F‖^2)

def eventEnergy {X Y : Type*} [Fintype X] [Fintype Y]
    (p : (X → Y) → ℝ) (S : Finset X) (y0 : ↥S → Y) (g : (X → Y) → ℂ) : ℝ := by
  classical
  exact expectation p (fun F => if restrict S F = y0 then ‖g F‖^2 else 0)

end ChallengeMAC

namespace ChallengeMAC
open scoped BigOperators
attribute [local instance] Classical.propDecidable

section Model
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

def perKeySuccess {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) : ℝ :=
  ∑ o, if wins X Y q F o then outcomeProbability X Y s F o else 0

def lawOfMap {I : Type} [Fintype I] [Nonempty I] (f : I → Key X Y) : KeyDistribution X Y where
  mass F := (∑ i, if f i = F then (1:ℝ) else 0) / Fintype.card I
  nonneg F := by
    exact div_nonneg (Finset.sum_nonneg fun i _ => by split <;> simp) (Nat.cast_nonneg _)
  total := by
    rw [← Finset.sum_div, Finset.sum_comm]
    simp

def uniformLaw : KeyDistribution X Y := lawOfMap X Y (id : Key X Y → Key X Y)
def subgroupLaw (C : AddSubgroup (Key X Y)) : KeyDistribution X Y := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  exact lawOfMap X Y (fun F : C => F.val)
def cosetLaw (C : AddSubgroup (Key X Y)) (a : Key X Y) : KeyDistribution X Y := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  exact lawOfMap X Y (fun F : C => a + F.val)

def correctnessSuccess {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n)
    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) : ℝ :=
  ∑ F, p.mass F * ∑ o,
    if rule (fun i => (o i).1) (fun i => decide (F (o i).1 = (o i).2))
    then outcomeProbability X Y s F o else 0
def correctnessOPT (p : KeyDistribution X Y) (q : ℕ)
    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) : ℝ :=
  sSup (insert 0 {r | ∃ n : ℕ, ∃ s : Strategy X Y q n, r = correctnessSuccess X Y p s rule})

def annihilator (C : AddSubgroup (Key X Y)) : Set (Characters X Y) :=
  {χ | ∀ F : C, characterValue X Y χ F.val = 1}
def restrictCharacter (C : AddSubgroup (Key X Y)) (χ : Characters X Y) : AddChar C ℂ where
  toFun F := characterValue X Y χ F.val
  map_zero_eq_one' := by simp [characterValue]
  map_add_eq_mul' F G := by simp [characterValue, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
def restrictionKernel (C : AddSubgroup (Key X Y)) (S : Finset X) : AddSubgroup C where
  carrier := {F | ∀ x : S, F.val x = 0}
  zero_mem' := by simp
  add_mem' := by intro F G hF hG x; simp [hF x, hG x]
  neg_mem' := by intro F hF x; simp [hF x]

def block (C : AddSubgroup (Key X Y)) (S : Finset X) (ξ₀ : AddChar C ℂ) : Set (AddChar C ℂ) :=
  {ξ | ∀ F : C, F ∈ restrictionKernel X Y C S → (ξ * ξ₀⁻¹) F = 1}

def reach (C : AddSubgroup (Key X Y)) (q : ℕ) : Set (AddChar C ℂ) :=
  {ξ | ∃ χ : Characters X Y, characterWeight X Y χ ≤ q ∧ restrictCharacter X Y C χ = ξ}
def blockReachCount (C : AddSubgroup (Key X Y)) (S : Finset X) (q : ℕ)
    (ξ₀ : AddChar C ℂ) : ℕ := (block X Y C S ξ₀ ∩ reach X Y C q).ncard

def reachableBound (C : AddSubgroup (Key X Y)) (q : ℕ) : ℝ :=
  sSup (insert 0 {v | ∃ S : Finset X, S.card = q+1 ∧ ∃ ξ₀ : AddChar C ℂ,
    v = (blockReachCount X Y C S q ξ₀ : ℝ) / (Fintype.card Y : ℝ)^(q+1)})

abbrev Outside (S : Finset X) := {x : X // x ∉ S}
def projection (S : Finset X) (χ : Characters X Y) : Outside X S → AddChar Y ℂ :=
  fun x => χ x.val
def projectedDual (C : AddSubgroup (Key X Y)) (S : Finset X) : Set (Outside X S → AddChar Y ℂ) :=
  projection X Y S '' annihilator X Y C
def outsideWeight {S : Finset X} (χ : Outside X S → AddChar Y ℂ) : ℕ :=
  (Finset.univ.filter (fun x => χ x ≠ 1)).card
def projectedWeightCount (C : AddSubgroup (Key X Y)) (S : Finset X) (q : ℕ) : ℕ :=
  (projectedDual X Y C S ∩ {χ | outsideWeight X Y χ = q}).ncard

def ExactlyKWise (k : ℕ) (p : KeyDistribution X Y) : Prop := KWise k p.mass ∧ ¬ KWise (k+1) p.mass
end Model

def nu (k m j : ℕ) : ℕ := ∑ i ∈ Finset.range (j+1), k.choose i * (m-1)^i

def sumHom (n : ℕ) (Y : Type) [AddCommGroup Y] : (Fin n → Y) →+ Y where
  toFun f := ∑ i, f i
  map_zero' := by simp
  map_add' := by intro f g; simp [Finset.sum_add_distrib]
def zeroSumCode (n : ℕ) (Y : Type) [AddCommGroup Y] : AddSubgroup (Fin n → Y) := (sumHom n Y).ker
def evenParityCode (n : ℕ) : AddSubgroup (Fin n → ZMod 2) := zeroSumCode n (ZMod 2)

def oneQueryZeroSumValue (m : ℕ) : ℝ := (3*(m:ℝ)-2)/(m:ℝ)^2

section Targets
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

end Targets

def firstTwo : Finset (Fin 3) := {0,1}

end ChallengeMAC

namespace ChallengeMAC
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

section CountingChecks
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

def supportedCharacters (S : Finset X) : Set (Characters X Y) :=
  {χ | ∀ x : X, x ∉ S → χ x = 1}
def ambientBlockCoset (C : AddSubgroup (Key X Y)) (S : Finset X)
    (ξ₀ : AddChar C ℂ) : Set (Characters X Y) :=
  {r | ∃ r₀ : Characters X Y, restrictCharacter X Y C r₀ = ξ₀ ∧
    ∃ s ∈ supportedCharacters (Y:=Y) S, ∃ d ∈ annihilator X Y C, r = r₀ * s * d}

def matchingCoset (C : AddSubgroup (Key X Y)) (S : Finset X)
    (ξ₀ : AddChar C ℂ) : Set (Outside X S → AddChar Y ℂ) :=
  projection X Y S '' ambientBlockCoset C S ξ₀

def blockFormulaSum (C : AddSubgroup (Key X Y)) (S : Finset X)
    (q : ℕ) (ξ₀ : AddChar C ℂ) : ℕ :=
  ∑ᶠ u : Outside X S → AddChar Y ℂ,
    if u ∈ matchingCoset C S ξ₀ ∧ outsideWeight X Y u ≤ q
    then nu (q+1) (Fintype.card Y) (q - outsideWeight X Y u) else 0

end CountingChecks

end
end ChallengeMAC
