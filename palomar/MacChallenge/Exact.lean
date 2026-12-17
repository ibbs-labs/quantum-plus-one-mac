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
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
namespace ChallengeMAC

variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

/-- A key assigns a tag to each message. -/
abbrev Key := X → Y

/-- Basis labels for a message, a tag and an n-dimensional work register. -/
abbrev Register (n : ℕ) := X × Y × Fin n

/-- The complex Hilbert space spanned by the register basis. -/
abbrev Hilbert (n : ℕ) := EuclideanSpace ℂ (Register X Y n)

/-- An ordered tuple of q + 1 message–tag pairs. -/
abbrev Output (q : ℕ) := Fin (q + 1) → X × Y

/-- A probability distribution on keys, given by nonnegative masses summing to one. -/
structure KeyDistribution where
  mass : Key X Y → ℝ
  nonneg : ∀ F, 0 ≤ mass F
  total : ∑ F, mass F = 1

/-- A positive semidefinite matrix of trace one on the register space. -/
structure Density (n : ℕ) where
  matrix : Matrix (Register X Y n) (Register X Y n) ℂ
  positive : matrix.PosSemidef
  trace_one : Matrix.trace matrix = 1

/-- The basis permutation that adds the tag of the current message to the tag register. -/
def oraclePermutation (n : ℕ) (F : Key X Y) : Register X Y n ≃ Register X Y n where
  toFun i := (i.1, i.2.1 + F i.1, i.2.2)
  invFun i := (i.1, i.2.1 - F i.1, i.2.2)
  left_inv i := by simp
  right_inv i := by simp

/-- The unitary induced by the signing oracle's permutation of basis states. -/
def oracle (n : ℕ) (F : Key X Y) : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (oraclePermutation X Y n F)

/-- The matrix of a unitary in the register basis. -/
def unitaryMatrix {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n) :
    Matrix (Register X Y n) (Register X Y n) ℂ :=
  fun i j => U (EuclideanSpace.single j 1) i

/-- The state obtained by conjugating a matrix by a unitary. -/
def conjugate {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (ρ : Matrix (Register X Y n) (Register X Y n) ℂ) :=
  unitaryMatrix X Y U * ρ * (unitaryMatrix X Y U).conjTranspose

/-- An initial density matrix, gates surrounding q oracle calls and a final measurement on outputs. -/
structure Strategy (q n : ℕ) where
  initial : Density X Y n
  gates : Fin (q + 1) → (Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
  measurement : Output X Y q → Matrix (Register X Y n) (Register X Y n) ℂ
  measurement_positive : ∀ o, (measurement o).PosSemidef
  measurement_complete : ∑ o, measurement o = 1

/-- The density matrix after k oracle calls and the gate indexed by k, starting with gate zero. -/
def runState {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) :
    (k : ℕ) → k ≤ q → Matrix (Register X Y n) (Register X Y n) ℂ
  | 0, _ => conjugate X Y (s.gates ⟨0, Nat.zero_lt_succ q⟩) s.initial.matrix
  | k + 1, h => conjugate X Y (s.gates ⟨k+1, Nat.lt_succ_of_le h⟩)
      (conjugate X Y (oracle X Y n F) (runState s F k (Nat.le_of_succ_le h)))

/-- The density matrix immediately before measurement. -/
def finalState {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) :=
  runState X Y s F q le_rfl

/-- All output messages are distinct and all their tags are correct. -/
def wins (q : ℕ) (F : Key X Y) (o : Output X Y q) : Prop :=
  Function.Injective (fun i => (o i).1) ∧ ∀ i, F (o i).1 = (o i).2

/-- The trace of the final state times the measurement effect gives the probability of this output. -/
def outcomeProbability {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y)
    (o : Output X Y q) : ℝ :=
  (Matrix.trace (finalState X Y s F * s.measurement o)).re

/-- The probability of a winning output averaged over keys. -/
def success {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n) : ℝ := by
  classical
  exact ∑ F, p.mass F * ∑ o, if wins X Y q F o then outcomeProbability X Y s F o else 0

/-- The success probabilities attainable with any work register size, together with zero. -/
def achievable (p : KeyDistribution X Y) (q : ℕ) : Set ℝ :=
  {r | r = 0 ∨ ∃ n : ℕ, ∃ s : Strategy X Y q n, r = success X Y p s}

/-- The supremum of the achievable success probabilities. -/
def OPT (p : KeyDistribution X Y) (q : ℕ) : ℝ := sSup (achievable X Y p q)

/-- The keys of strictly positive probability. -/
abbrev KeySupport (p : KeyDistribution X Y) := {F : Key X Y // 0 < p.mass F}

/-- A finite enumeration of the keys in the support. -/
instance supportFintype (p : KeyDistribution X Y) : Fintype (KeySupport X Y p) :=
  Fintype.ofFinite _

/-- The complex Euclidean space with one coordinate per key in the support. -/
abbrev KeyHilbert (p : KeyDistribution X Y) := EuclideanSpace ℂ (KeySupport X Y p)

/-- The values of a function on the support, scaled by the square roots of the key probabilities. -/
def weighted (p : KeyDistribution X Y) (f : Key X Y → ℂ) : KeyHilbert X Y p :=
  (WithLp.equiv 2 _).symm (fun F => (Real.sqrt (p.mass F.val) : ℂ) * f F.val)

/-- A choice of one complex additive character of the tag group per message. -/
abbrev Characters := X → AddChar Y ℂ

/-- The number of messages with a nontrivial character. -/
def characterWeight (χ : Characters X Y) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => χ x ≠ 1)).card

/-- The product of the characters evaluated at the corresponding tags of the key. -/
def characterValue (χ : Characters X Y) (F : Key X Y) : ℂ := ∏ x, χ x (F x)

/-- The span of weighted product characters of weight at most q. -/
def lowDegree (p : KeyDistribution X Y) (q : ℕ) : Submodule ℂ (KeyHilbert X Y p) :=
  Submodule.span ℂ {v | ∃ χ : Characters X Y,
    characterWeight X Y χ ≤ q ∧ v = weighted X Y p (characterValue X Y χ)}

/-- The orthogonal projection onto the weighted low-degree subspace. -/
def P (p : KeyDistribution X Y) (q : ℕ) : KeyHilbert X Y p →L[ℂ] KeyHilbert X Y p :=
  (lowDegree X Y p q).subtypeL.comp (lowDegree X Y p q).orthogonalProjectionOnto

/-- The key agrees with a specified tag assignment on S. -/
def keyEvent (S : Finset X) (y : ↥S → Y) (F : Key X Y) : Prop :=
  ∀ x : ↥S, F x = y x

/-- The diagonal projector onto the keys that satisfy the specified assignment on S. -/
def Pi (p : KeyDistribution X Y) (S : Finset X) (y : ↥S → Y) :
    KeyHilbert X Y p →L[ℂ] KeyHilbert X Y p := by
  classical
  exact (Matrix.toEuclideanLin (Matrix.diagonal
    (fun F : KeySupport X Y p => if keyEvent X Y S y F.val then (1 : ℂ) else 0))).toContinuousLinearMap

/-- A set of q + 1 distinct messages with a tag assigned to each. -/
abbrev Assignment (q : ℕ) := (S : {S : Finset X // S.card = q+1}) × (↥S.val → Y)

/-- The assignment projector composed on both sides with the low-degree projector. -/
def compression (p : KeyDistribution X Y) (q : ℕ) (a : Assignment X Y q) :=
  (P X Y p q).comp ((Pi X Y p a.1.val a.2).comp (P X Y p q))

/-- The supremum of the operator norms of the compressions over all assignments. -/
def operatorBound (p : KeyDistribution X Y) (q : ℕ) : ℝ :=
  sSup (Set.range (fun a : Assignment X Y q => ‖compression X Y p q a‖))

/-- For positive query counts the optimum vanishes for too few messages and otherwise satisfies the operator bound. -/
def TheoremV : Prop := ∀ (p : KeyDistribution X Y) (q : ℕ), 1 ≤ q →
  (Fintype.card X < q+1 → OPT X Y p q = 0) ∧
  (q+1 ≤ Fintype.card X → OPT X Y p q ≤ operatorBound X Y p q)

end ChallengeMAC

open scoped BigOperators
noncomputable section
namespace ChallengeMAC

/-- The truncated binomial sum counting words of length q + 1 over m symbols with at most q − r nonzero positions. -/
def weight (q r m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (q-r+1), ((q+1).choose j : ℚ) * ((m:ℚ)-1)^j

/-- The analogous truncated binomial sum for words of length q with at most q − r nonzero positions. -/
def weightPrime (q r m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (q-r+1), (q.choose j : ℚ) * ((m:ℚ)-1)^j

/-- The number of words of length q + 1 over m symbols containing at least one zero. -/
def count (q m : ℕ) : ℚ := (m:ℚ)^(q+1)-((m:ℚ)-1)^(q+1)

/-- The rational probability of at least one success in q + 1 independent trials of success probability 1/m. -/
def uRat (q m : ℕ) : ℚ := 1-(1-1/(m:ℚ))^(q+1)

/-- The real probability of at least one success in q + 1 independent trials of success probability 1/m. -/
def u (q m : ℕ) : ℝ := 1-(1-1/(m:ℝ))^(q+1)

/-- The weights are nonnegative and sum to one. -/
def probability {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- The constant weight equal to the reciprocal of the size of the finite space. -/
def uniform {A : Type*} [Fintype A] : A → ℝ := fun _ => 1/(Fintype.card A:ℝ)

/-- The restriction of a function to S. -/
def restrict {X Y : Type*} (S : Finset X) (F : X → Y) : ↥S → Y := fun x => F x

/-- The total weight of functions agreeing with a prescribed assignment on S. -/
def marginal {X Y : Type*} [Fintype X] [Fintype Y]
    (S : Finset X) (p : (X → Y) → ℝ) (a : ↥S → Y) : ℝ := by
  classical
  exact ∑ F, if restrict S F = a then p F else 0

/-- The joint distribution of the tags on any set of at most k messages is uniform. -/
def KWise {X Y : Type*} [Fintype X] [Fintype Y]
    (k : ℕ) (p : (X → Y) → ℝ) : Prop :=
  ∀ S : Finset X, S.card ≤ k → ∀ a : ↥S → Y,
    marginal S p a = (1/(Fintype.card Y:ℝ))^S.card

/-- The finite sum of the values of a function scaled by their weights. -/
def expectation {A V : Type*} [Fintype A] [AddCommMonoid V] [Module ℝ V]
    (p : A → ℝ) (f : A → V) : V := ∑ a, p a • f a

/-- Functions agreeing on S give the same value of the observable. -/
def DependsOn {X Y V : Type*} (S : Finset X) (f : (X → Y) → V) : Prop :=
  ∀ F G, (∀ x ∈ S, F x = G x) → f F = f G

/-- One additive character of the tag group for each coordinate. -/
abbrev CharacterFamily (X Y : Type*) [AddCommGroup Y] := X → AddChar Y ℂ

/-- The set of coordinates carrying nontrivial characters. -/
def support {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => ψ x ≠ 1)

/-- The cardinality of the character family’s support. -/
def charWeight {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) : ℕ := (support ψ).card

/-- The value of the product character on a given key. -/
def eval {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) (F : X → Y) : ℂ := ∏ x, ψ x (F x)

/-- The complex linear span of product characters of weight at most q. -/
def Vq {X Y : Type*} [Fintype X] [AddCommGroup Y] (q : ℕ) : Submodule ℂ ((X → Y) → ℂ) :=
  Submodule.span ℂ {g | ∃ ψ : CharacterFamily X Y, charWeight ψ ≤ q ∧ g = eval ψ}

/-- The expected squared modulus of a complex function of the key. -/
def energy {X Y : Type*} [Fintype X] [Fintype Y]
    (p : (X → Y) → ℝ) (g : (X → Y) → ℂ) : ℝ := by
  classical
  exact expectation p (fun F => ‖g F‖^2)

/-- The contribution to the energy from keys agreeing with the prescribed tags on S. -/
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

/-- The probability of a winning output for a fixed key. -/
def perKeySuccess {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) : ℝ :=
  ∑ o, if wins X Y q F o then outcomeProbability X Y s F o else 0

/-- The distribution of the key obtained by applying a map to a uniformly sampled index. -/
def lawOfMap {I : Type} [Fintype I] [Nonempty I] (f : I → Key X Y) : KeyDistribution X Y where
  mass F := (∑ i, if f i = F then (1:ℝ) else 0) / Fintype.card I
  nonneg F := by
    exact div_nonneg (Finset.sum_nonneg fun i _ => by split <;> simp) (Nat.cast_nonneg _)
  total := by
    rw [← Finset.sum_div, Finset.sum_comm]
    simp

/-- The law giving equal probability to every key. -/
def uniformLaw : KeyDistribution X Y := lawOfMap X Y (id : Key X Y → Key X Y)
/-- The uniform distribution on an additive subgroup of keys. -/
def subgroupLaw (C : AddSubgroup (Key X Y)) : KeyDistribution X Y := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  exact lawOfMap X Y (fun F : C => F.val)
/-- The uniform distribution on the translate of a key subgroup by a fixed key. -/
def cosetLaw (C : AddSubgroup (Key X Y)) (a : Key X Y) : KeyDistribution X Y := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  exact lawOfMap X Y (fun F : C => a + F.val)

/-- The success probability for a rule that sees only messages and the correctness of their tags. -/
def correctnessSuccess {q n : ℕ} (p : KeyDistribution X Y) (s : Strategy X Y q n)
    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) : ℝ :=
  ∑ F, p.mass F * ∑ o,
    if rule (fun i => (o i).1) (fun i => decide (F (o i).1 = (o i).2))
    then outcomeProbability X Y s F o else 0
/-- The supremum of success probabilities for a given correctness rule, with zero included. -/
def correctnessOPT (p : KeyDistribution X Y) (q : ℕ)
    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) : ℝ :=
  sSup (insert 0 {r | ∃ n : ℕ, ∃ s : Strategy X Y q n, r = correctnessSuccess X Y p s rule})

/-- The product characters that are trivial on the subgroup C. -/
def annihilator (C : AddSubgroup (Key X Y)) : Set (Characters X Y) :=
  {χ | ∀ F : C, characterValue X Y χ F.val = 1}
/-- A product character restricted to the key subgroup C. -/
def restrictCharacter (C : AddSubgroup (Key X Y)) (χ : Characters X Y) : AddChar C ℂ where
  toFun F := characterValue X Y χ F.val
  map_zero_eq_one' := by simp [characterValue]
  map_add_eq_mul' F G := by simp [characterValue, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
/-- The subgroup of keys in C that vanish on S. -/
def restrictionKernel (C : AddSubgroup (Key X Y)) (S : Finset X) : AddSubgroup C where
  carrier := {F | ∀ x : S, F.val x = 0}
  zero_mem' := by simp
  add_mem' := by intro F G hF hG x; simp [hF x, hG x]
  neg_mem' := by intro F hF x; simp [hF x]

/-- The characters of C that agree with the reference character on the restriction kernel. -/
def block (C : AddSubgroup (Key X Y)) (S : Finset X) (ξ₀ : AddChar C ℂ) : Set (AddChar C ℂ) :=
  {ξ | ∀ F : C, F ∈ restrictionKernel X Y C S → (ξ * ξ₀⁻¹) F = 1}

/-- The characters of C obtained by restricting product characters of weight at most q. -/
def reach (C : AddSubgroup (Key X Y)) (q : ℕ) : Set (AddChar C ℂ) :=
  {ξ | ∃ χ : Characters X Y, characterWeight X Y χ ≤ q ∧ restrictCharacter X Y C χ = ξ}
/-- The number of reachable characters in a given block. -/
def blockReachCount (C : AddSubgroup (Key X Y)) (S : Finset X) (q : ℕ)
    (ξ₀ : AddChar C ℂ) : ℕ := (block X Y C S ξ₀ ∩ reach X Y C q).ncard

/-- The supremum of reachable block counts divided by the number of tag assignments, with zero included. -/
def reachableBound (C : AddSubgroup (Key X Y)) (q : ℕ) : ℝ :=
  sSup (insert 0 {v | ∃ S : Finset X, S.card = q+1 ∧ ∃ ξ₀ : AddChar C ℂ,
    v = (blockReachCount X Y C S q ξ₀ : ℝ) / (Fintype.card Y : ℝ)^(q+1)})

/-- The messages outside S. -/
abbrev Outside (S : Finset X) := {x : X // x ∉ S}
/-- The character family obtained by discarding all coordinates in S. -/
def projection (S : Finset X) (χ : Characters X Y) : Outside X S → AddChar Y ℂ :=
  fun x => χ x.val
/-- The projections of the characters in the annihilator onto the coordinates outside S. -/
def projectedDual (C : AddSubgroup (Key X Y)) (S : Finset X) : Set (Outside X S → AddChar Y ℂ) :=
  projection X Y S '' annihilator X Y C
/-- The number of nontrivial character coordinates outside S. -/
def outsideWeight {S : Finset X} (χ : Outside X S → AddChar Y ℂ) : ℕ :=
  (Finset.univ.filter (fun x => χ x ≠ 1)).card
/-- The number of distinct projected dual characters of weight exactly q. -/
def projectedWeightCount (C : AddSubgroup (Key X Y)) (S : Finset X) (q : ℕ) : ℕ :=
  (projectedDual X Y C S ∩ {χ | outsideWeight X Y χ = q}).ncard

/-- The tags have uniform marginals through size k, with some failure at size k + 1. -/
def ExactlyKWise (k : ℕ) (p : KeyDistribution X Y) : Prop := KWise k p.mass ∧ ¬ KWise (k+1) p.mass
end Model

/-- The number of length-k words over m symbols with at most j nonzero positions. -/
def nu (k m j : ℕ) : ℕ := ∑ i ∈ Finset.range (j+1), k.choose i * (m-1)^i

/-- The additive homomorphism taking a word to the sum of its coordinates. -/
def sumHom (n : ℕ) (Y : Type) [AddCommGroup Y] : (Fin n → Y) →+ Y where
  toFun f := ∑ i, f i
  map_zero' := by simp
  map_add' := by intro f g; simp [Finset.sum_add_distrib]
/-- The subgroup of words whose coordinates sum to zero. -/
def zeroSumCode (n : ℕ) (Y : Type) [AddCommGroup Y] : AddSubgroup (Fin n → Y) := (sumHom n Y).ker
attribute [-instance] ZMod.instField in
/-- The binary words with an even number of ones. -/
def evenParityCode (n : ℕ) : AddSubgroup (Fin n → ZMod 2) := zeroSumCode n (ZMod 2)

/-- The one-query value (3m − 2)/m² for the length-three zero-sum code. -/
def oneQueryZeroSumValue (m : ℕ) : ℝ := (3*(m:ℝ)-2)/(m:ℝ)^2

section Targets
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

end Targets

/-- The first two positions of a word of length three. -/
def firstTwo : Finset (Fin 3) := {0,1}

end ChallengeMAC

namespace ChallengeMAC
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

section CountingChecks
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

/-- The product characters trivial at every coordinate outside S. -/
def supportedCharacters (S : Finset X) : Set (Characters X Y) :=
  {χ | ∀ x : X, x ∉ S → χ x = 1}
/-- Lifts of the reference character multiplied by characters supported on S and by annihilator characters. -/
def ambientBlockCoset (C : AddSubgroup (Key X Y)) (S : Finset X)
    (ξ₀ : AddChar C ℂ) : Set (Characters X Y) :=
  {r | ∃ r₀ : Characters X Y, restrictCharacter X Y C r₀ = ξ₀ ∧
    ∃ s ∈ supportedCharacters (Y:=Y) S, ∃ d ∈ annihilator X Y C, r = r₀ * s * d}

/-- The projection of the ambient block coset onto the coordinates outside S. -/
def matchingCoset (C : AddSubgroup (Key X Y)) (S : Finset X)
    (ξ₀ : AddChar C ℂ) : Set (Outside X S → AddChar Y ℂ) :=
  projection X Y S '' ambientBlockCoset C S ξ₀

/-- The sum over matching projections of the counts of words on S that fit the remaining weight budget. -/
def blockFormulaSum (C : AddSubgroup (Key X Y)) (S : Finset X)
    (q : ℕ) (ξ₀ : AddChar C ℂ) : ℕ :=
  ∑ᶠ u : Outside X S → AddChar Y ℂ,
    if u ∈ matchingCoset C S ξ₀ ∧ outsideWeight X Y u ≤ q
    then nu (q+1) (Fintype.card Y) (q - outsideWeight X Y u) else 0

end CountingChecks

end
end ChallengeMAC

open scoped BigOperators ComplexOrder
noncomputable section
namespace ChallengeMAC
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]
end ChallengeMAC
open scoped BigOperators
noncomputable section
namespace ChallengeMAC
end ChallengeMAC
namespace ChallengeMAC
open scoped BigOperators
attribute [local instance] Classical.propDecidable
section Model
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end Model
section Targets
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

/-- Theorem 3.1. Operator bound, including impossible output. -/
theorem theoremV (hY : 2 ≤ Fintype.card Y) : TheoremV X Y := by
  sorry


/-- Lemma 3.2. Attack at a fixed key. -/
theorem lemmaL_per_key (q : ℕ) (hq : 1 ≤ q) (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) :
    ∃ n : ℕ, ∃ s : Strategy X Y q n, ∀ F : Key X Y, perKeySuccess X Y s F = u q (Fintype.card Y) := by
  sorry


/-- Lemma 3.2. Distributional lower bound. -/
theorem lemmaL (p : KeyDistribution X Y) (q : ℕ) (hq : 1 ≤ q)
    (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) : u q (Fintype.card Y) ≤ OPT X Y p q := by
  sorry


/-- Theorem 3.4. Exact optimum. -/
theorem theoremW_eq (p : KeyDistribution X Y) (q : ℕ) (hq : 1 ≤ q)
    (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q+1) p.mass) :
    OPT X Y p q = u q (Fintype.card Y) := by
  sorry


/-- Theorem 3.4. Energy inequality and optimum. -/
theorem theoremW_full (p : KeyDistribution X Y) (q : ℕ) (hq : 1 ≤ q)
    (hX : q+1 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q+1) p.mass) :
    (∀ S : Finset X, S.card = q+1 → ∀ y : S → Y, ∀ g ∈ Vq (X:=X) (Y:=Y) q,
      eventEnergy p.mass S y g ≤ u q (Fintype.card Y) * energy p.mass g) ∧
    OPT X Y p q = u q (Fintype.card Y) := by
  sorry


/-- Corollary 3.6. One query. -/
theorem corollary36 (p : KeyDistribution X Y) (hX : 2 ≤ Fintype.card X)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise 3 p.mass) :
    OPT X Y p 1 = (2*(Fintype.card Y:ℝ)-1)/(Fintype.card Y:ℝ)^2 := by
  sorry


/-- Corollary 3.7. Two queries. -/
theorem corollary37 (p : KeyDistribution X Y) (hX : 3 ≤ Fintype.card X)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise 5 p.mass) :
    OPT X Y p 2 = (3*(Fintype.card Y:ℝ)^2-3*(Fintype.card Y:ℝ)+1)/(Fintype.card Y:ℝ)^3 := by
  sorry


/-- Corollary 3.7. Impossible output. -/
theorem corollary37_impossible (p : KeyDistribution X Y) (hX : Fintype.card X < 3) : OPT X Y p 2 = 0 := by
  sorry


/-- Lemma 4.1. Dual distance. -/
theorem dual_distance (C : AddSubgroup (Key X Y)) (t : ℕ) :
    KWise t (subgroupLaw X Y C).mass ↔
      ∀ χ ∈ annihilator X Y C, χ ≠ 1 → t+1 ≤ characterWeight X Y χ := by
  sorry


/-- Lemma 4.1 / Lemma 4.2. Dual distance for cosets. -/
theorem coset_dual_distance (C : AddSubgroup (Key X Y)) (a : Key X Y) (t : ℕ) :
    KWise t (cosetLaw X Y C a).mass ↔
      ∀ χ ∈ annihilator X Y C, χ ≠ 1 → t+1 ≤ characterWeight X Y χ := by
  sorry


/-- Lemma 4.2. Translation of the optimum. -/
theorem coset_optimum (C : AddSubgroup (Key X Y)) (a : Key X Y) (q : ℕ) :
    OPT X Y (cosetLaw X Y C a) q = OPT X Y (subgroupLaw X Y C) q := by
  sorry


/-- Lemma 4.2. Correctness predicates. -/
theorem correctness_only_optimum (C : AddSubgroup (Key X Y)) (a : Key X Y) (q : ℕ)
    (rule : (Fin (q+1) → X) → (Fin (q+1) → Bool) → Bool) :
    correctnessOPT X Y (cosetLaw X Y C a) q rule = correctnessOPT X Y (subgroupLaw X Y C) q rule := by
  sorry


/-- Proposition 4.3. Reachable character attack. -/
theorem reachable_character_attack (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise (q+1) (subgroupLaw X Y C).mass) (a : Key X Y) :
    reachableBound X Y C q ≤ OPT X Y (cosetLaw X Y C a) q := by
  sorry


/-- Proposition 4.3. Strategy witness. -/
theorem reachable_character_strategy_at_least (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise (q+1) (subgroupLaw X Y C).mass)
    (S : Finset X) (hS : S.card = q+1) (ξ₀ : AddChar C ℂ) (a : Key X Y) :
    ∃ n : ℕ, ∃ s : Strategy X Y q n,
      (blockReachCount X Y C S q ξ₀:ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤ success X Y (cosetLaw X Y C a) s := by
  sorry


/-- Lemma 4.4 / Theorem 4.5. Trivial block lower bound. -/
theorem trivial_block_alternative (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q) (subgroupLaw X Y C).mass)
    (S : Finset X) (hS : S.card = q+1) :
    nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q ≤ blockReachCount X Y C S q 1 := by
  sorry


/-- Theorem 4.5. Existence of a strict gap. -/
theorem strict_bound_exists (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)
    (hY : 2 ≤ Fintype.card Y) (hp : ExactlyKWise X Y (2*q) (subgroupLaw X Y C)) :
    ∃ S : Finset X, S.card = q+1 ∧ 1 ≤ projectedWeightCount X Y C S q ∧
      u q (Fintype.card Y) < ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1) ∧
      ∀ a : Key X Y, ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1)
        ≤ OPT X Y (cosetLaw X Y C a) q := by
  sorry


/-- Theorem 4.5. Gap for every admissible support. -/
theorem strict_bound_forall (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)
    (hY : 2 ≤ Fintype.card Y) (hp : ExactlyKWise X Y (2*q) (subgroupLaw X Y C))
    (d : Characters X Y) (hd : d ∈ annihilator X Y C) (hwt : characterWeight X Y d = 2*q+1)
    (S : Finset X) (hS : S.card = q+1) (hsub : S ⊆ support d) :
    1 ≤ projectedWeightCount X Y C S q ∧
      u q (Fintype.card Y) < ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1) ∧
      ∀ a : Key X Y, ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1)
        ≤ OPT X Y (cosetLaw X Y C a) q := by
  sorry


/-- Definition 1.1. Check · Three-wise law on two points. -/
theorem sanity_threewise_two_points : ∃ p : KeyDistribution (Fin 2) (ZMod 2), KWise 3 p.mass := by
  sorry


/-- Definition 1.1. Check · Small domain. -/
theorem sanity_kwise_small_domain (p : KeyDistribution X Y) (k : ℕ) (hk : Fintype.card X < k)
    (hp : KWise k p.mass) : p.mass = uniform := by
  sorry


/-- Definition 1.2. Check · Zero queries. -/
theorem sanity_zero_query (p : KeyDistribution X Y) (hX : 1 ≤ Fintype.card X)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise 1 p.mass) : OPT X Y p 0 = 1/(Fintype.card Y:ℝ) := by
  sorry


/-- Definition 1.2. Check · Probability bounds. -/
theorem sanity_OPT_bounds (p : KeyDistribution X Y) (q : ℕ) : 0 ≤ OPT X Y p q ∧ OPT X Y p q ≤ 1 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Definition 1.2. Check · Binary zero-query value. -/
theorem sanity_uniform_binary_q0 : OPT (Fin 1) (ZMod 2) (uniformLaw (Fin 1) (ZMod 2)) 0 = 1/2 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Corollary 3.6. Check · Binary one-query value. -/
theorem sanity_uniform_binary_q1 : OPT (Fin 2) (ZMod 2) (uniformLaw (Fin 2) (ZMod 2)) 1 = 3/4 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Corollary 3.7. Check · Binary two-query value. -/
theorem sanity_uniform_binary_q2 : OPT (Fin 3) (ZMod 2) (uniformLaw (Fin 3) (ZMod 2)) 2 = 7/8 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Theorem 3.4. Check · Nonvacuity. -/
theorem sanity_W_hypotheses (q : ℕ) :
    KWise (2*q+1) (uniformLaw (Fin (q+1)) (ZMod 2)).mass ∧
    ∃ n : ℕ, Nonempty (Strategy (Fin (q+1)) (ZMod 2) q n) := by
  sorry


/-- Theorem 3.1. Check · Weighted span. -/
theorem sanity_weighted_span (p : KeyDistribution X Y) (q : ℕ) :
    (∀ g ∈ Vq (X:=X) (Y:=Y) q, weighted X Y p g ∈ lowDegree X Y p q) ∧
    (∀ v ∈ lowDegree X Y p q, ∃ g ∈ Vq (X:=X) (Y:=Y) q, weighted X Y p g = v) := by
  sorry


/-- Proposition 4.3. Check · Block bound. -/
theorem sanity_block_bound (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hp : KWise (q+1) (subgroupLaw X Y C).mass) (S : Finset X) (hS : S.card = q+1) (ξ₀ : AddChar C ℂ) :
    (blockReachCount X Y C S q ξ₀:ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤ 1 := by
  sorry


/-- Lemma 4.1. Check · Finiteness of characters. -/
theorem sanity_character_finite (C : AddSubgroup (Key X Y)) :
    (Set.univ : Set (AddChar C ℂ)).Finite := by
  sorry


/-- Theorem 4.5. Check · Projected bound. -/
theorem sanity_projected_bound (C : AddSubgroup (Key X Y)) (q : ℕ) (hq : 1 ≤ q)
    (hY : 2 ≤ Fintype.card Y) (hp : ExactlyKWise X Y (2*q) (subgroupLaw X Y C))
    (S : Finset X) (hS : S.card = q+1) :
    ((nu (q+1) (Fintype.card Y) q + projectedWeightCount X Y C S q:ℕ):ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤ 1 := by
  sorry

end Targets

attribute [-instance] ZMod.instField in
/-- Corollary 4.6. Even parity. -/
theorem even_parity (q : ℕ) (hq : 1 ≤ q) :
    ExactlyKWise (Fin (2*q+1)) (ZMod 2) (2*q) (subgroupLaw _ _ (evenParityCode (2*q+1))) ∧
    OPT _ _ (subgroupLaw _ _ (evenParityCode (2*q+1))) q = 1 ∧ u q 2 < 1 := by
  sorry


/-- Corollary 4.7. Zero sum. -/
theorem zero_sum (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (q : ℕ) (hq : 1 ≤ q) (hY : 2 ≤ Fintype.card Y) :
    ExactlyKWise (Fin (2*q+1)) Y (2*q) (subgroupLaw _ _ (zeroSumCode (2*q+1) Y)) ∧
    ∀ a : Fin (2*q+1) → Y, u q (Fintype.card Y) + ((Fintype.card Y:ℝ)-1)/(Fintype.card Y:ℝ)^(q+1)
      ≤ OPT _ _ (cosetLaw _ _ (zeroSumCode (2*q+1) Y) a) q := by
  sorry


/-- Remark 4.8. One-query value. -/
theorem zero_sum_one_query (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (hY : 2 ≤ Fintype.card Y) : OPT (Fin 3) Y (subgroupLaw _ _ (zeroSumCode 3 Y)) 1 =
      oneQueryZeroSumValue (Fintype.card Y) := by
  sorry


attribute [-instance] ZMod.instField in
/-- Corollary 4.6. Check · Three-bit independence. -/
theorem sanity_parity_independence : KWise 2 (subgroupLaw _ _ (evenParityCode 3)).mass := by
  sorry


attribute [-instance] ZMod.instField in
/-- Corollary 4.7. Check · Ternary independence. -/
theorem sanity_ternary_exact : ExactlyKWise (Fin 3) (ZMod 3) 2 (subgroupLaw _ _ (zeroSumCode 3 (ZMod 3))) := by
  sorry


attribute [-instance] ZMod.instField in
/-- Lemma 4.4. Check · Binary full-space count. -/
theorem sanity_full_binary_count : blockReachCount (Fin 2) (ZMod 2) ⊤ Finset.univ 1 1 = 3 := by
  sorry


/-- Lemma 4.4. Check · General full-space count. -/
theorem sanity_full_count (q : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y] :
    blockReachCount (Fin (q+1)) Y ⊤ Finset.univ q 1 = (Fintype.card Y)^(q+1)-(Fintype.card Y-1)^(q+1) := by
  sorry


attribute [-instance] ZMod.instField in
/-- Corollary 4.6. Check · Parity block count. -/
theorem sanity_parity_count : blockReachCount (Fin 3) (ZMod 2) (evenParityCode 3) firstTwo 1 1 = 4 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Corollary 4.7. Check · Ternary block count. -/
theorem sanity_ternary_count : blockReachCount (Fin 3) (ZMod 3) (zeroSumCode 3 (ZMod 3)) firstTwo 1 1 = 7 := by
  sorry


/-- Remark 4.8. Check · Binary value. -/
theorem sanity_binary_remark : oneQueryZeroSumValue 2 = 1 := by
  sorry

end ChallengeMAC
namespace ChallengeMAC
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
section CountingChecks
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

/-- Definition 1.2. Check · Oracle action on basis states. -/
theorem sanity_oracle_basis (n : ℕ) (F : Key X Y) (x : X) (z : Y) (a : Fin n) :
    oracle X Y n F (EuclideanSpace.single (x,z,a) 1) =
      EuclideanSpace.single (x,z + F x,a) 1 := by
  sorry


/-- Lemma 4.4. Block formula. -/
theorem lemma44_block_formula (C : AddSubgroup (Key X Y)) (q : ℕ)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise (2*q) (subgroupLaw X Y C).mass)
    (S : Finset X) (hS : S.card = q+1) (ξ₀ : AddChar C ℂ) :
    blockReachCount X Y C S q ξ₀ = blockFormulaSum C S q ξ₀ := by
  sorry

end CountingChecks

/-- Lemma 3.3. Binomial inequality and equality. -/
theorem lemma_binomial (q m r : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m) (hr : r ≤ q) :
    (m:ℚ)^q * weight q r m ≤ count q m * weightPrime q r m ∧
    ((m:ℚ)^q * weight q r m = count q m * weightPrime q r m ↔ r = 0) := by
  sorry


/-- Lemma 3.2 / Lemma 3.3. Check · Uniform count. -/
theorem sanity_count_u (q m : ℕ) (hm : 1 ≤ m) :
    count q m / (m:ℚ)^(q+1) = uRat q m := by
  sorry


/-- Lemma 4.2 / Remark 4.8. One-query value for every coset. -/
theorem zero_sum_one_query_all_cosets (Y : Type) [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (hY : 2 ≤ Fintype.card Y) (a : Fin 3 → Y) :
    OPT (Fin 3) Y (cosetLaw _ _ (zeroSumCode 3 Y) a) 1 = oneQueryZeroSumValue (Fintype.card Y) := by
  sorry

end
end ChallengeMAC
