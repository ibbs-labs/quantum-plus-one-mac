module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ChallengeMAC3

section Keys
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

/-- A key assigns a tag to each message. -/
abbrev Key := X → Y
/-- A probability distribution on keys, given by nonnegative masses summing to one. -/
structure KeyDistribution where
  mass : Key X Y → ℝ
  nonneg : ∀ F, 0 ≤ mass F
  total : ∑ F, mass F = 1

/-- The law giving equal probability to every key. -/
def uniformLaw : KeyDistribution X Y where
  mass := fun _ => (Fintype.card (Key X Y):ℝ)⁻¹
  nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The distribution concentrated on a single key. -/
def pointLaw (F₀ : Key X Y) : KeyDistribution X Y where
  mass := fun F => if F=F₀ then 1 else 0
  nonneg := by intro F; split <;> simp
  total := by simp

/-- The joint distribution of the tags on any set of at most k messages is uniform. -/
def KWise (k : ℕ) (p : Key X Y → ℝ) : Prop :=
  ∀ (S : Finset X), S.card ≤ k → ∀ y : S → Y,
    (∑ F, if ∀ x : S, F x = y x then p F else 0) =
      1 / (Fintype.card Y : ℝ)^S.card

/-- The tags have uniform marginals through size k, with some failure at size k + 1. -/
def ExactlyKWise (k : ℕ) (p : KeyDistribution X Y) : Prop :=
  KWise X Y k p.mass ∧ ¬ KWise X Y (k+1) p.mass

/-- The keys of strictly positive probability. -/
abbrev KeySupport (p : KeyDistribution X Y) := {F : Key X Y // 0 < p.mass F}
/-- A finite enumeration of the keys in the support. -/
instance supportFintype (p : KeyDistribution X Y) : Fintype (KeySupport X Y p) := Fintype.ofFinite _
/-- The complex Euclidean space with one coordinate per key in the support. -/
abbrev KeyHilbert (p : KeyDistribution X Y) := EuclideanSpace ℂ (KeySupport X Y p)
/-- The values of a function on the support, scaled by the square roots of the key probabilities. -/
def weighted (p : KeyDistribution X Y) (f : Key X Y → ℂ) : KeyHilbert X Y p :=
  (WithLp.equiv 2 _).symm (fun F => (Real.sqrt (p.mass F.val) : ℂ) * f F.val)

/-- A choice of one complex additive character of the tag group per message. -/
abbrev Characters := X → AddChar Y ℂ
/-- The number of messages with a nontrivial character. -/
def characterWeight (χ : Characters X Y) : ℕ := (Finset.univ.filter (fun x => χ x ≠ 1)).card
/-- The product of the characters evaluated at the corresponding tags of the key. -/
def characterValue (χ : Characters X Y) (F : Key X Y) : ℂ := ∏ x, χ x (F x)
/-- The span of weighted product characters of weight at most q. -/
def lowDegree (p : KeyDistribution X Y) (q : ℕ) : Submodule ℂ (KeyHilbert X Y p) :=
  Submodule.span ℂ {v | ∃ χ : Characters X Y,
    characterWeight X Y χ ≤ q ∧ v = weighted X Y p (characterValue X Y χ)}

/-- A vector of d complex amplitudes for the memory register. -/
abbrev Memory (d : ℕ) := Fin d → ℂ
/-- A memory vector for each possible key. -/
abbrev Input (d : ℕ) := Key X Y → Memory d
/-- Each weighted memory coordinate belongs to the degree-at-most-q subspace. -/
def lowInput (p : KeyDistribution X Y) (q d : ℕ) (Ψ : Input X Y d) : Prop :=
  ∀ i, weighted X Y p (fun F => Ψ F i) ∈ lowDegree X Y p q
/-- The squared Euclidean norm of a memory vector. -/
def normSq {d : ℕ} (v : Memory d) : ℝ := ∑ i, Complex.normSq (v i)
/-- The mean squared norm of the input vector over keys. -/
def inputNormSq {d : ℕ} (p : KeyDistribution X Y) (Ψ : Input X Y d) : ℝ :=
  ∑ F, p.mass F * normSq (Ψ F)
/-- The real part of the quadratic form of a matrix at a memory vector. -/
def quad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : Memory d) : ℝ :=
  (∑ i, star (v i) * (∑ j, M i j * v j)).re
/-- The outer product of a vector with its conjugate transpose, without normalisation. -/
def pureDensity {d : ℕ} (v : Memory d) : Matrix (Fin d) (Fin d) ℂ := fun i j => v i * star (v j)

/-- The span of weighted characters of weight at most q that are nontrivial at a. -/
def explainedSpace (p : KeyDistribution X Y) (q : ℕ) (a : X) : Submodule ℂ (KeyHilbert X Y p) :=
  Submodule.span ℂ {v | ∃ χ : Characters X Y,
    characterWeight X Y χ ≤ q ∧ χ a ≠ 1 ∧ v = weighted X Y p (characterValue X Y χ)}
/-- The orthogonal projection onto the explained subspace for message a. -/
def explainedProjector (p : KeyDistribution X Y) (q : ℕ) (a : X) :
    KeyHilbert X Y p →L[ℂ] KeyHilbert X Y p :=
  (explainedSpace X Y p q a).subtypeL.comp (explainedSpace X Y p q a).orthogonalProjectionOnto
/-- The input obtained by projecting each weighted coordinate and undoing the weights, with zero off the support. -/
def explained {d : ℕ} (p : KeyDistribution X Y) (q : ℕ) (a : X) (Ψ : Input X Y d) : Input X Y d :=
  fun F i => if h : 0 < p.mass F then
    (explainedProjector X Y p q a (weighted X Y p (fun G => Ψ G i))) ⟨F,h⟩ /
      (Real.sqrt (p.mass F) : ℂ) else 0
/-- The input remaining after subtracting its explained component. -/
def unexplained {d : ℕ} (p : KeyDistribution X Y) (q : ℕ) (a : X) (Ψ : Input X Y d) : Input X Y d :=
  fun F i => Ψ F i - explained X Y p q a Ψ F i

/-- A finitely supported family of memory vectors indexed by product characters. -/
abbrev Coefficients (d : ℕ) := Characters X Y →₀ Memory d
/-- All nonzero coefficients belong to characters of weight at most q. -/
def coefficientDegree {d : ℕ} (c : Coefficients X Y d) (q : ℕ) : Prop :=
  ∀ χ ∈ c.support, characterWeight X Y χ ≤ q
/-- The vector-valued sum of product characters times their coefficients. -/
def polynomialInput {d : ℕ} (c : Coefficients X Y d) : Input X Y d :=
  fun F i => ∑ χ ∈ c.support, characterValue X Y χ F * c χ i
/-- The part of the character expansion supported on characters nontrivial at a. -/
def explainedPolynomial {d : ℕ} (c : Coefficients X Y d) (a : X) : Input X Y d :=
  fun F i => ∑ χ ∈ c.support, if χ a ≠ 1 then characterValue X Y χ F * c χ i else 0
/-- The messages other than a. -/
abbrev Outside (a : X) := {x : X // x ≠ a}
/-- The key restricted to messages other than a. -/
def restrictOutside (a : X) (F : Key X Y) : Outside X a → Y := fun x => F x
/-- The probability that message a has tag y. -/
def eventMass (p : KeyDistribution X Y) (a : X) (y : Y) : ℝ :=
  ∑ F, if F a = y then p.mass F else 0
/-- The mass of the remaining tags conditional on tag y at a, taken as zero for a null event. -/
def conditionalMass (p : KeyDistribution X Y) (a : X) (y : Y) (g : Outside X a → Y) : ℝ :=
  (∑ F, if F a = y ∧ restrictOutside X Y a F = g then p.mass F else 0) / eventMass X Y p a y
end Keys

/-- An adaptive tree of quantum instruments and classical tag tests with at most N tests on each path. -/
inductive VerifyTree (X Y : Type) : ℕ → ℕ → Type
  | stop (d N : ℕ) : VerifyTree X Y d N
  | instrument {d N : ℕ} (k : ℕ) (dims : Fin k → ℕ)
      (kraus : (i : Fin k) → Matrix (Fin (dims i)) (Fin d) ℂ)
      (complete : ∑ i, (kraus i).conjTranspose * kraus i = 1)
      (next : (i : Fin k) → VerifyTree X Y (dims i) N) : VerifyTree X Y d N
  | query {d N : ℕ} (pair : X × Y)
      (reject accept : VerifyTree X Y d N) : VerifyTree X Y d (N+1)

section Verification
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

/-- The sum of the traces at leaves with at least q + 1 distinct accepted pairs. -/
def winMass (q : ℕ) {d N : ℕ} (T : VerifyTree X Y d N) (F : X → Y)
    (accepted : Finset (X × Y)) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  match T with
  | .stop _ _ => if q+1 ≤ accepted.card then (Matrix.trace ρ).re else 0
  | .instrument k dims K h next =>
      ∑ i, winMass q (next i) F accepted (K i * ρ * (K i).conjTranspose)
  | .query pair reject accept =>
      if F pair.1 = pair.2 then winMass q accept F (insert pair accepted) ρ
      else winMass q reject F accepted ρ

/-- The number of tests for a key and a sequence of instrument outcomes, undefined for missing or invalid outcomes. -/
def queriesUsed {d N : ℕ} (T : VerifyTree X Y d N) (F : X → Y) (seed : List ℕ) : Option ℕ :=
  match T with
  | .stop _ _ => some 0
  | .instrument k dims K h next =>
      match seed with
      | [] => none
      | i :: rest => if hi : i < k then queriesUsed (next ⟨i,hi⟩) F rest else none
  | .query pair reject accept =>
      if F pair.1 = pair.2 then (queriesUsed accept F seed).map (fun n => n+1)
      else (queriesUsed reject F seed).map (fun n => n+1)

/-- The reduced tree uses at most as many tests for every valid original path with the same key and outcomes. -/
def noMoreQueries {d N : ℕ} (original reduced : VerifyTree X Y d N) : Prop :=
  ∀ F seed n, queriesUsed original F seed = some n →
    ∃ n', queriesUsed reduced F seed = some n' ∧ n' ≤ n

/-- No path repeats a tested pair or tests a message again after accepting a tag for it. -/
def Normalised {d N : ℕ} (T : VerifyTree X Y d N) (history : List ((X × Y) × Bool)) : Prop :=
  match T with
  | .stop _ _ => True
  | .instrument k dims K h next => ∀ i, Normalised (next i) history
  | .query pair reject accept =>
      (∀ entry ∈ history, entry.1 ≠ pair ∧ (entry.2 = true → entry.1.1 ≠ pair.1)) ∧
      Normalised reject ((pair,false)::history) ∧ Normalised accept ((pair,true)::history)

/-- On paths where every test rejects, no tested pair is repeated. -/
def RejectDistinct {d N : ℕ} (T : VerifyTree X Y d N) (seen : Finset (X × Y)) : Prop :=
  match T with
  | .stop _ _ => True
  | .instrument k dims K h next => ∀ i, RejectDistinct (next i) seen
  | .query pair reject accept => pair ∉ seen ∧ RejectDistinct reject (insert pair seen)

/-- A tested pair and the matrix representing its measurement effect. -/
structure RejectEvent (X Y : Type) (d : ℕ) where
  pair : X × Y
  effect : Matrix (Fin d) (Fin d) ℂ

/-- The pairs and effects at test number ℓ after all preceding tests have rejected, starting at one. -/
def rejectEvents {d N : ℕ} (T : VerifyTree X Y d N) (l : ℕ) : List (RejectEvent X Y d) :=
  match T with
  | .stop _ _ => []
  | .instrument k dims K h next =>
      (List.finRange k).flatMap (fun i => (rejectEvents (next i) l).map
        (fun e => ⟨e.pair,(K i).conjTranspose * e.effect * K i⟩))
  | .query pair reject accept =>
      match l with
      | 0 => []
      | 1 => [⟨pair,1⟩]
      | n+2 => rejectEvents reject (n+1)
end Verification

section Expectations
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
/-- The mean winning mass over keys from the given pure input with no prior accepted pairs. -/
def averageWinMass {d N : ℕ} (q : ℕ) (p : KeyDistribution X Y) (T : VerifyTree X Y d N) (Ψ : Input X Y d) : ℝ :=
  ∑ F, p.mass F * winMass q T F ∅ (pureDensity (Ψ F))
/-- The total explained contribution of correct pairs in the first N − q tests along paths of prior rejections. -/
def explainedMass {d N : ℕ} (q : ℕ) (p : KeyDistribution X Y) (T : VerifyTree X Y d N) (Ψ : Input X Y d) : ℝ :=
  ∑ l ∈ Finset.range (N-q), ((rejectEvents T (l+1)).map (fun e =>
    ∑ F, p.mass F * (if F e.pair.1 = e.pair.2 then
      quad e.effect (explained X Y p q e.pair.1 Ψ F) else 0))).sum
end Expectations

section Signing
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
/-- Basis labels for a message, a tag and an n-dimensional work register. -/
abbrev Register (n : ℕ) := X × Y × Fin n
/-- An initial density matrix and a sequence of unitary gates surrounding q signing queries. -/
structure Signing (q n : ℕ) where
  initial : Matrix (Register X Y n) (Register X Y n) ℂ
  positive : initial.PosSemidef
  trace_one : Matrix.trace initial = 1
  unitary : Fin (q+1) → Matrix (Register X Y n) (Register X Y n) ℂ
  left_unitary : ∀ i, (unitary i).conjTranspose * unitary i = 1
  right_unitary : ∀ i, unitary i * (unitary i).conjTranspose = 1

/-- The permutation matrix adding the current message’s tag to the tag register. -/
def oracle (n : ℕ) (F : X → Y) : Matrix (Register X Y n) (Register X Y n) ℂ :=
  fun i j => if i.1=j.1 ∧ i.2.1=j.2.1+F j.1 ∧ i.2.2=j.2.2 then 1 else 0
/-- The density matrix after k signing queries and the gate indexed by k. -/
def signingState {q n : ℕ} (S : Signing X Y q n) (F : X → Y) :
    (k : ℕ) → k ≤ q → Matrix (Register X Y n) (Register X Y n) ℂ
  | 0,h => S.unitary ⟨0,Nat.zero_lt_succ q⟩ * S.initial * (S.unitary ⟨0,Nat.zero_lt_succ q⟩).conjTranspose
  | k+1,h => S.unitary ⟨k+1,Nat.lt_succ_of_le h⟩ * oracle X Y n F *
      signingState S F k (Nat.le_of_succ_le h) * (oracle X Y n F).conjTranspose *
        (S.unitary ⟨k+1,Nat.lt_succ_of_le h⟩).conjTranspose

/-- The final signing state with the register basis numbered consecutively from zero. -/
def signingDensity {q n : ℕ} (S : Signing X Y q n) (F : X → Y) :
    Matrix (Fin (Fintype.card (Register X Y n))) (Fin (Fintype.card (Register X Y n))) ℂ :=
  fun i j => signingState X Y S F q le_rfl
    ((Fintype.equivFin (Register X Y n)).symm i) ((Fintype.equivFin (Register X Y n)).symm j)

/-- A signing circuit followed by a verification tree acting on its final state. -/
structure GameStrategy (q N : ℕ) where
  memory : ℕ
  signing : Signing X Y q memory
  verification : VerifyTree X Y (Fintype.card (Register X Y memory)) N
/-- The winning probability of the two-stage strategy at a fixed key. -/
def perKeyWin {q N : ℕ} (S : GameStrategy X Y q N) (F : X → Y) : ℝ :=
  winMass q S.verification F ∅ (signingDensity X Y S.signing F)
/-- The winning probability of the two-stage strategy averaged over keys. -/
def gameWin {q N : ℕ} (p : KeyDistribution X Y) (S : GameStrategy X Y q N) : ℝ :=
  ∑ F, p.mass F * perKeyWin X Y S F
end Signing

/-- The bound constant starting at one and increasing by the recurrence K(q + 1) = 2 + 2(q + 1)K(q). -/
def K : ℕ → ℝ | 0 => 1 | q+1 => 2 + 2*(q+1)*K q
/-- The sharper bound constant starting at one with each next term equal to (1 + √((q + 1)Kstar(q)))². -/
def Kstar : ℕ → ℝ | 0 => 1 | q+1 => (1+Real.sqrt ((q+1)*Kstar q))^2

section KnownValues
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
/-- The messages in the set K of known values. -/
abbrev Known (K : Finset X) := {x : X // x ∈ K}
/-- The messages outside the set K of known values. -/
abbrev Unknown (K : Finset X) := {x : X // x ∉ K}
/-- The key assembled from the known tags on K and a choice of tags on its complement. -/
def completeKey (K : Finset X) (fK : Known X K → Y) (g : Unknown X K → Y) : X → Y :=
  fun x => if hx : x ∈ K then fK ⟨x,hx⟩ else g ⟨x,hx⟩
/-- The signing oracle matrix in the basis given by a register factorisation. -/
def oracleOn {d : ℕ} (n : ℕ) (e : Fin d ≃ Register X Y n) (F : X → Y) :
    Matrix (Fin d) (Fin d) ℂ := fun i j => oracle X Y n F (e i) (e j)
/-- The permutation matrix translating the tag by y and leaving the work register fixed. -/
def pointShift (n : ℕ) (y : Y) : Matrix (Y × Fin n) (Y × Fin n) ℂ :=
  fun i j => if i.1=j.1+y ∧ i.2=j.2 then 1 else 0
/-- The translation of the tag register by the key value at a fixed message. -/
def pointOracle (n : ℕ) (F : X → Y) (x : X) : Matrix (Y × Fin n) (Y × Fin n) ℂ :=
  pointShift Y n (F x)
end KnownValues

/-- A tree mixing instruments, signing queries and tag tests with separate bounds on the two query counts. -/
inductive InterleavedTree (X Y : Type) [Fintype X] [Fintype Y] : ℕ → ℕ → ℕ → Type
  | stop (d q N : ℕ) : InterleavedTree X Y d q N
  | instrument {d q N : ℕ} (k : ℕ) (dims : Fin k → ℕ)
      (kraus : (i : Fin k) → Matrix (Fin (dims i)) (Fin d) ℂ)
      (complete : ∑ i, (kraus i).conjTranspose * kraus i = 1)
      (next : (i : Fin k) → InterleavedTree X Y (dims i) q N) : InterleavedTree X Y d q N
  | sign {d q N : ℕ} (n : ℕ) (factorisation : Fin d ≃ Register X Y n)
      (next : InterleavedTree X Y d q N) : InterleavedTree X Y d (q+1) N
  | verify {d q N : ℕ} (pair : X × Y)
      (reject accept : InterleavedTree X Y d q N) : InterleavedTree X Y d q (N+1)

section Interleaved
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

/-- The total trace at leaves with at least q + 1 distinct accepted pairs, counting new acceptances only outside K. -/
def newWinMass (q : ℕ) (K : Finset X) {d t N : ℕ} (T : InterleavedTree X Y d t N)
    (F : X → Y) (accepted : Finset (X × Y)) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  match T with
  | .stop _ _ _ => if q+1 ≤ accepted.card then (Matrix.trace ρ).re else 0
  | .instrument k dims A h next =>
      ∑ i, newWinMass q K (next i) F accepted (A i * ρ * (A i).conjTranspose)
  | .sign n e next => newWinMass q K next F accepted
      (oracleOn X Y n e F * ρ * (oracleOn X Y n e F).conjTranspose)
  | .verify pair reject accept =>
      if F pair.1 = pair.2 then
        newWinMass q K accept F (if pair.1 ∈ K then accepted else insert pair accepted) ρ
      else newWinMass q K reject F accepted ρ

/-- The mean winning mass of a continuation with the known tags fixed and the remaining tags sampled. -/
def continuationWinMass (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) {d t N : ℕ}
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) : ℝ :=
  ∑ g, p.mass g * newWinMass q K T (completeKey X Y K fK g) ∅ (pureDensity (Ψ g))

/-- On paths of successive rejections, every test uses a new pair and a message outside K. -/
def RejectAdmissible (K : Finset X) {d t N : ℕ} (T : InterleavedTree X Y d t N)
    (seen : Finset (X × Y)) : Prop :=
  match T with
  | .stop _ _ _ => True
  | .instrument _ _ _ _ next => ∀ i, RejectAdmissible K (next i) seen
  | .sign _ _ next => RejectAdmissible K next seen
  | .verify pair reject _ => pair.1 ∉ K ∧ pair ∉ seen ∧ RejectAdmissible K reject (insert pair seen)

/-- A tested pair and its incoming memory state for each completion of the known key values. -/
structure RejectNode (K : Finset X) where
  dim : ℕ
  pair : X × Y
  state : Input (Unknown X K) Y dim

/-- The verification nodes and incoming states reached by taking every rejection branch and all instrument outcomes. -/
def allRejectNodes (K : Finset X) (fK : Known X K → Y) {d t N : ℕ}
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) : List (RejectNode (Y:=Y) K) :=
  match T with
  | .stop _ _ _ => []
  | .instrument k dims A h next =>
      (Finset.univ : Finset (Fin k)).toList.flatMap (fun i =>
        allRejectNodes K fK (next i) (fun g => (A i).mulVec (Ψ g)))
  | .sign n e next => allRejectNodes K fK next
      (fun g => (oracleOn X Y n e (completeKey X Y K fK g)).mulVec (Ψ g))
  | .verify pair reject _ => ⟨_,pair,Ψ⟩ :: allRejectNodes K fK reject Ψ

/-- The expected squared norm of the explained component at a node on correct guesses outside K. -/
def nodeMass (q : ℕ) {K : Finset X} (p : KeyDistribution (Unknown X K) Y)
    (node : RejectNode (Y:=Y) K) : ℝ :=
  if hx : node.pair.1 ∉ K then
    ∑ g, p.mass g * (if g ⟨node.pair.1,hx⟩=node.pair.2 then
      normSq (explained (Unknown X K) Y p q ⟨node.pair.1,hx⟩ node.state g) else 0)
  else 0
/-- The sum of the explained masses of all nodes reached along paths of prior rejections. -/
def Mass (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) {d t N : ℕ}
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) : ℝ :=
  ((allRejectNodes K fK T Ψ).map (nodeMass q p)).sum
/-- The sum of the explained masses over a specified set of node indices. -/
def subsetMass (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) {d t N : ℕ}
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d)
    (nodes : Finset (Fin (allRejectNodes K fK T Ψ).length)) : ℝ :=
  ∑ i ∈ nodes, nodeMass q p ((allRejectNodes K fK T Ψ).get i)

/-- An initial density matrix and an adaptive tree with at most q signing queries and N tag tests. -/
structure InterleavedStrategy (q N : ℕ) where
  memory : ℕ
  initial : Matrix (Fin memory) (Fin memory) ℂ
  positive : initial.PosSemidef
  trace_one : Matrix.trace initial = 1
  tree : InterleavedTree X Y memory q N
/-- The winning probability of an interleaved strategy at a fixed key with no prior information. -/
def interleavedPerKeyWin {q N : ℕ} (S : InterleavedStrategy (X:=X) (Y:=Y) q N) (F : X → Y) : ℝ :=
  newWinMass q ∅ S.tree F ∅ S.initial
/-- The winning probability of an interleaved strategy averaged over keys. -/
def interleavedWin (p : KeyDistribution X Y) {q N : ℕ}
    (S : InterleavedStrategy (X:=X) (Y:=Y) q N) : ℝ :=
  ∑ F, p.mass F * interleavedPerKeyWin S F

end Interleaved

attribute [-instance] ZMod.instField in
/-- An interleaved tree that tests tag zero once for the unique message. -/
def guessOnceI : InterleavedTree (Fin 1) (ZMod 2) 1 0 1 :=
  .verify (0,0) (.stop 1 0 0) (.stop 1 0 0)
attribute [-instance] ZMod.instField in
/-- An interleaved tree that tests tag zero and tries tag one on rejection. -/
def guessTwiceI : InterleavedTree (Fin 1) (ZMod 2) 1 0 2 :=
  .verify (0,0) (.verify (0,1) (.stop 1 0 0) (.stop 1 0 0)) (.stop 1 0 1)
attribute [-instance] ZMod.instField in
/-- Two tests of the same pair regardless of the first result. -/
def repeatedGuessI : InterleavedTree (Fin 1) (ZMod 2) 1 0 2 :=
  .verify (0,0) (.verify (0,0) (.stop 1 0 0) (.stop 1 0 0))
    (.verify (0,0) (.stop 1 0 0) (.stop 1 0 0))
attribute [-instance] ZMod.instField in
/-- The winning mass of a verification-only tree with a uniform binary tag and a unit initial state. -/
def guessingMass {N : ℕ} (q : ℕ) (T : InterleavedTree (Fin 1) (ZMod 2) 1 0 N) : ℝ :=
  ∑ F, (uniformLaw (Fin 1) (ZMod 2)).mass F * newWinMass q ∅ T F ∅ (1 : Matrix (Fin 1) (Fin 1) ℂ)

/-- The unique assignment of binary tags to the empty set of known messages. -/
def emptyKnown : Known (Fin 1) ∅ → ZMod 2 :=
  fun x => False.elim (Finset.notMem_empty x.val x.property)
attribute [-instance] ZMod.instField in
/-- A single amplitude equal to one for tag zero and minus one for tag one. -/
def binaryPhaseInput : Input (Unknown (Fin 1) ∅) (ZMod 2) 1 :=
  fun g _ => if g ⟨0,by simp⟩=0 then 1 else -1

end ChallengeMAC3
end

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ChallengeMAC3
section Keys
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end Keys
section Verification
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
end Verification
section Expectations
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end Expectations
section Signing
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end Signing
section KnownValues
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end KnownValues
section Interleaved
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

/-- Lemma 6.1. Interleaved explained mass. -/
theorem lemmaM (K : Finset X) (fK : Known X K → Y) (p : KeyDistribution (Unknown X K) Y)
    (q s d N : ℕ) (hs : s ≤ q) (hp : KWise (Unknown X K) Y (2*q) p.mass)
    (Ψ : Input (Unknown X K) Y d) (hΨ : lowInput (Unknown X K) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) (hT : RejectAdmissible K T ∅) :
    Mass q K fK p T Ψ ≤ q * inputNormSq (Unknown X K) Y p Ψ ∧
    ∀ nodes, subsetMass q K fK p T Ψ nodes ≤ q * inputNormSq (Unknown X K) Y p Ψ := by
  sorry


/-- Theorem 6.2. Continuation bound with K. -/
theorem theoremC_K (known : Finset X) (fK : Known X known → Y)
    (p : KeyDistribution (Unknown X known) Y) (q s d N : ℕ) (hs : s ≤ q)
    (hp : KWise (Unknown X known) Y (2*q+1) p.mass)
    (Ψ : Input (Unknown X known) Y d) (hΨ : lowInput (Unknown X known) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) :
    continuationWinMass q known fK p T Ψ ≤
      min 1 (K q * (N-q:ℕ) / Fintype.card Y) * inputNormSq (Unknown X known) Y p Ψ := by
  sorry


/-- Theorem 6.2. Continuation with the sharper recurrence. -/
theorem theoremC_Kstar (known : Finset X) (fK : Known X known → Y)
    (p : KeyDistribution (Unknown X known) Y) (q s d N : ℕ) (hs : s ≤ q)
    (hp : KWise (Unknown X known) Y (2*q+1) p.mass)
    (Ψ : Input (Unknown X known) Y d) (hΨ : lowInput (Unknown X known) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) :
    continuationWinMass q known fK p T Ψ ≤
      min 1 (Kstar q * (N-q:ℕ) / Fintype.card Y) * inputNormSq (Unknown X known) Y p Ψ := by
  sorry


/-- Theorem 6.2. Strategy bound with K. -/
theorem theoremC_game (p : KeyDistribution X Y) (q N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    interleavedWin p S ≤ min 1 (K q * (N-q:ℕ) / Fintype.card Y) := by
  sorry


/-- Theorem 6.2. Strategy with the sharper recurrence. -/
theorem theoremC_game_Kstar (p : KeyDistribution X Y) (q N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    interleavedWin p S ≤ min 1 (Kstar q * (N-q:ℕ) / Fintype.card Y) := by
  sorry


/-- Definition 1.3 / Theorem 6.2. Embedding of post-signing strategies. -/
theorem interleaved_contains_postsigning (q N : ℕ) (S : GameStrategy X Y q N) :
    ∃ I : InterleavedStrategy (X:=X) (Y:=Y) q N,
      ∀ F, interleavedPerKeyWin I F = perKeyWin X Y S F := by
  sorry


/-- Definition 1.1. Check · Uniform independence. -/
theorem sanity_uniform_kwise (k : ℕ) : KWise X Y k (uniformLaw X Y).mass := by
  sorry


/-- Theorem 6.2. Check · Nonzero input. -/
theorem sanity_nonzero_low_input (p : KeyDistribution X Y) :
    ∃ Ψ : Input X Y 1, lowInput X Y p 0 1 Ψ ∧ inputNormSq X Y p Ψ=1 := by
  sorry


/-- Theorem 5.1 / Theorem 6.2. Check · Constants. -/
theorem sanity_constants : K 0=1 ∧ K 1=4 ∧ K 2=18 ∧ K 3=110 ∧ Kstar 0=1 ∧
    Kstar 1=4 ∧ Kstar 2=9+4*Real.sqrt 2 := by
  sorry


/-- Theorem 6.2. Check · Zero signing queries. -/
theorem sanity_zero_query_bound (N : ℕ) :
    min 1 (K 0 * (N-0:ℕ) / Fintype.card Y) = min 1 ((N:ℝ)/Fintype.card Y) := by
  sorry


/-- Definition 1.3. Check · Probability bounds. -/
theorem sanity_probability_direction (p : KeyDistribution X Y) (q N : ℕ)
    (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    0 ≤ interleavedWin p S ∧ interleavedWin p S ≤ 1 := by
  sorry


/-- Theorem 6.2. Check · Raw mass bounds. -/
theorem sanity_raw_mass_direction (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    0 ≤ continuationWinMass q K fK p T Ψ ∧
      continuationWinMass q K fK p T Ψ ≤ inputNormSq (Unknown X K) Y p Ψ := by
  sorry


/-- Theorem 6.2. Check · Too few verifications. -/
theorem sanity_too_few_verifications (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ) (hN : N ≤ q)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    continuationWinMass q K fK p T Ψ = 0 := by
  sorry


/-- Theorem 6.2. Check · Oracle at a known point. -/
theorem sanity_known_oracle (K : Finset X) (fK : Known X K → Y) (x : X) (hx : x ∈ K) (n : ℕ) :
    (∀ g : Unknown X K → Y,
      pointOracle X Y n (completeKey X Y K fK g) x = pointShift Y n (fK ⟨x,hx⟩)) ∧
    (pointShift Y n (fK ⟨x,hx⟩)).conjTranspose * pointShift Y n (fK ⟨x,hx⟩)=1 ∧
    pointShift Y n (fK ⟨x,hx⟩) * (pointShift Y n (fK ⟨x,hx⟩)).conjTranspose=1 := by
  sorry


/-- Lemma 6.1. Check · Full subset. -/
theorem sanity_subset_univ (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    subsetMass q K fK p T Ψ Finset.univ = Mass q K fK p T Ψ := by
  sorry


/-- Lemma 6.1. Check · Nonnegative mass. -/
theorem sanity_mass_nonnegative (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    0 ≤ Mass q K fK p T Ψ := by
  sorry


/-- Lemma 6.1. Check · Zero-degree mass. -/
theorem sanity_zero_degree_mass (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    Mass 0 K fK p T Ψ = 0 := by
  sorry

end Interleaved

/-- Definition 1.3. Check · One guess. -/
theorem sanity_guess_once : guessingMass 0 guessOnceI = 1/2 := by
  sorry


/-- Definition 1.3. Check · Two guesses. -/
theorem sanity_guess_twice : guessingMass 0 guessTwiceI = 1 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Theorem 6.2. Check · Initially known accept. -/
theorem sanity_known_accept_not_new :
    continuationWinMass (X:=Fin 1) (Y:=ZMod 2) 0 ({0} : Finset (Fin 1))
      (fun _ => 0) (uniformLaw (Unknown (Fin 1) ({0} : Finset (Fin 1))) (ZMod 2))
      (.verify (0,0) (.stop 1 0 0) (.stop 1 0 0)) (fun _ _ => 1) = 0 := by
  sorry


/-- Definition 1.3. Check · Repeated pair. -/
theorem sanity_repeated_pair : guessingMass 1 repeatedGuessI = 0 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Theorem 6.2. Check · One-query nonvacuity. -/
theorem sanity_nonvacuity_q1 :
    ∃ S : InterleavedStrategy (X:=Fin 2) (Y:=ZMod 2) 1 2,
      interleavedWin (uniformLaw (Fin 2) (ZMod 2)) S = 1/2 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Remark 6.3. Check · One-query tightness. -/
theorem sanity_mass_tight_q1 :
    let p := uniformLaw (Unknown (Fin 1) ∅) (ZMod 2)
    KWise (Unknown (Fin 1) ∅) (ZMod 2) 2 p.mass ∧
    lowInput (Unknown (Fin 1) ∅) (ZMod 2) p 1 1 binaryPhaseInput ∧
    inputNormSq (Unknown (Fin 1) ∅) (ZMod 2) p binaryPhaseInput=1 ∧
    RejectAdmissible ∅ guessTwiceI ∅ ∧
    Mass 1 ∅ emptyKnown p guessTwiceI binaryPhaseInput=1 := by
  sorry

end ChallengeMAC3
end
