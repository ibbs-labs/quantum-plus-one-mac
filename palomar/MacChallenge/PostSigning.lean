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
namespace ChallengeMAC2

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
/-- The binomial factor counting words of length p and weight q over p symbols, divided by p to the power 2q. -/
def rho (p q : ℕ) : ℝ := (p.choose q:ℝ)*(p-1:ℝ)^q/(p:ℝ)^(2*q)
/-- The function obtained by evaluating a polynomial with 2q coefficients modulo p. -/
def polynomialKey (p q : ℕ) (c : Fin (2*q) → ZMod p) : ZMod p → ZMod p :=
  fun x => ∑ i, c i * x^(i:ℕ)

section FiniteLaws
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty A]
/-- The distribution of the image of a uniformly sampled input. -/
def mapUniform (f : A → B) : B → ℝ := fun b =>
  (∑ a, if f a=b then (1:ℝ) else 0)/(Fintype.card A:ℝ)
end FiniteLaws

/-- The law of the polynomial key when all coefficient tuples are equally likely. -/
def polynomialMass (p q : ℕ) [NeZero p] : (ZMod p → ZMod p) → ℝ :=
  mapUniform (polynomialKey p q)

section Targets
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

end Targets

attribute [-instance] ZMod.instField in
/-- A single guess of tag zero for the unique message. -/
def guessOnce : VerifyTree (Fin 1) (ZMod 2) 1 1 :=
  .query (0,0) (.stop 1 0) (.stop 1 0)
attribute [-instance] ZMod.instField in
/-- A guess of tag zero followed on rejection by a guess of tag one. -/
def guessTwice : VerifyTree (Fin 1) (ZMod 2) 1 2 :=
  .query (0,0) (.query (0,1) (.stop 1 0) (.stop 1 0)) (.stop 1 1)

end ChallengeMAC2
end

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ChallengeMAC2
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
section FiniteLaws
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty A]
end FiniteLaws
section Targets
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

/-- Lemma 5.2. Unexplained component. -/
theorem lemma52 (p : KeyDistribution X Y) (q d : ℕ) (hp : KWise X Y (2*q+1) p.mass)
    (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ) (a : X) (y : Y)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
    (∑ F, p.mass F * (if F a=y then quad M (unexplained X Y p q a Ψ F) else 0)) =
      1/(Fintype.card Y:ℝ) * ∑ F, p.mass F * quad M (unexplained X Y p q a Ψ F) := by
  sorry


/-- Lemma 5.3(i). Restriction of a polynomial. -/
theorem lemma53_i (q d : ℕ) (c : Coefficients X Y d) (hc : coefficientDegree X Y c q) (a : X) (y : Y) :
    ∃ g : Coefficients (Outside X a) Y d,
      coefficientDegree (Outside X a) Y g (q-1) ∧ (q=0 → g=0) ∧
      ∀ F : X → Y, F a=y →
        explainedPolynomial X Y c a F = polynomialInput (Outside X a) Y g (restrictOutside X Y a F) := by
  sorry


/-- Lemma 5.3(ii). Conditional law with positive degree. -/
theorem lemma53_ii (p : KeyDistribution X Y) (k : ℕ) (hk : 1 ≤ k)
    (hp : KWise X Y k p.mass) (a : X) (y : Y) :
    (∀ g, 0 ≤ conditionalMass X Y p a y g) ∧
    (∑ g, conditionalMass X Y p a y g)=1 ∧
    KWise (Outside X a) Y (k-1) (conditionalMass X Y p a y) ∧
    ∀ h : (Outside X a → Y) → ℝ,
      (∑ F, p.mass F * (if F a=y then h (restrictOutside X Y a F) else 0)) =
        1/(Fintype.card Y:ℝ) * ∑ g, conditionalMass X Y p a y g * h g := by
  sorry


/-- Lemma 5.4. Explained mass. -/
theorem lemma54 (p : KeyDistribution X Y) (q d N : ℕ) (hp : KWise X Y (2*q) p.mass)
    (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ) (T : VerifyTree X Y d N)
    (hT : RejectDistinct T ∅) :
    explainedMass X Y q p T Ψ ≤ (q:ℝ)*inputNormSq X Y p Ψ := by
  sorry


/-- Theorem 5.1. Input bound with K. -/
theorem theoremLstar_K (p : KeyDistribution X Y) (q d N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ)
    (T : VerifyTree X Y d N) :
    averageWinMass X Y q p T Ψ ≤ K q * (N-q:ℕ)/(Fintype.card Y:ℝ) * inputNormSq X Y p Ψ := by
  sorry


/-- Theorem 5.1. Input bound with the sharper recurrence. -/
theorem theoremLstar_Kstar (p : KeyDistribution X Y) (q d N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ)
    (T : VerifyTree X Y d N) :
    averageWinMass X Y q p T Ψ ≤ Kstar q * (N-q:ℕ)/(Fintype.card Y:ℝ) * inputNormSq X Y p Ψ := by
  sorry


/-- Theorem 5.1. Strategy bound. -/
theorem theoremLstar_game (p : KeyDistribution X Y) (q N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (S : GameStrategy X Y q N) :
    gameWin X Y p S ≤ min 1 (K q * (N-q:ℕ)/(Fintype.card Y:ℝ)) := by
  sorry


/-- Definition 1.3 / Theorem 5.1. Normalisation without loss. -/
theorem normalisation_wlog (d N : ℕ) (T : VerifyTree X Y d N) :
    ∃ T' : VerifyTree X Y d N, Normalised T' [] ∧ RejectDistinct T' ∅ ∧ noMoreQueries T T' ∧
      ∀ q F (ρ : Matrix (Fin d) (Fin d) ℂ), ρ.PosSemidef → winMass q T' F ∅ ρ = winMass q T F ∅ ρ := by
  sorry


/-- Proposition 5.7. Learn and hunt. -/
theorem learn_and_hunt (p : KeyDistribution X Y) (q N : ℕ) (hN : q ≤ N)
    (hX : q+1 ≤ Fintype.card X) (hp : KWise X Y (q+1) p.mass) :
    ∃ S : GameStrategy X Y q N, gameWin X Y p S = min 1 ((N-q:ℕ)/(Fintype.card Y:ℝ)) := by
  sorry

end Targets

/-- Theorem 5.6. Polynomial family and per-key attack. -/
theorem theoremS_game (p q : ℕ) [NeZero p] (hp : p.Prime) (hsize : 2*q+1 ≤ p) :
    (∀ F, 0 ≤ polynomialMass p q F) ∧ (∑ F, polynomialMass p q F)=1 ∧
    KWise (ZMod p) (ZMod p) (2*q) (polynomialMass p q) ∧
    ¬ KWise (ZMod p) (ZMod p) (2*q+1) (polynomialMass p q) ∧
    ∃ S : GameStrategy (ZMod p) (ZMod p) q (q+1),
      ∀ c : Fin (2*q) → ZMod p, rho p q ≤ perKeyWin _ _ S (polynomialKey p q c) := by
  sorry


/-- Theorem 5.6. Crossing primes. -/
theorem theoremS_crossings (p : ℕ) (hp : p.Prime) :
    (K 1/(p:ℝ) < rho p 1 ↔ 7 ≤ p) ∧
    (K 2/(p:ℝ) < rho p 2 ↔ 41 ≤ p) ∧
    (K 3/(p:ℝ) < rho p 3 ↔ 673 ≤ p) := by
  sorry


attribute [-instance] ZMod.instField in
/-- Theorem 5.1. Check · One-query nonvacuity. -/
theorem sanity_nonvacuity_q1 :
    ∃ (p : KeyDistribution (Fin 2) (ZMod 2)) (Ψ : Input (Fin 2) (ZMod 2) 1)
      (T : VerifyTree (Fin 2) (ZMod 2) 1 2) (S : GameStrategy (Fin 2) (ZMod 2) 1 2),
      KWise _ _ 3 p.mass ∧ lowInput _ _ p 1 1 Ψ ∧ inputNormSq _ _ p Ψ=1 ∧ Normalised T [] ∧
      gameWin _ _ p S = 1/2 := by
  sorry


/-- Theorem 5.1. Check · Weighted span. -/
theorem sanity_weighted_span (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) (q d : ℕ) (Ψ : Input X Y d) :
    lowInput X Y p q d Ψ ↔ ∃ c : Coefficients X Y d, coefficientDegree X Y c q ∧
      ∀ F, 0 < p.mass F → Ψ F = polynomialInput X Y c F := by
  sorry


/-- Lemma 5.3(i). Check · Polynomial representation. -/
theorem sanity_explained_polynomial (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) (q d : ℕ) (hp : KWise X Y (2*q) p.mass)
    (c : Coefficients X Y d) (hc : coefficientDegree X Y c q) (a : X) :
    ∀ F, 0 < p.mass F → explained X Y p q a (polynomialInput X Y c) F = explainedPolynomial X Y c a F := by
  sorry


/-- Theorem 5.1. Check · Values of K. -/
theorem sanity_K_values : K 0=1 ∧ K 1=4 ∧ K 2=18 ∧ K 3=110 := by
  sorry


/-- Theorem 5.1. Check · Values of the sharper recurrence. -/
theorem sanity_Kstar_values : Kstar 0=1 ∧ Kstar 1=4 ∧ Kstar 2=9+4*Real.sqrt 2 := by
  sorry


/-- Theorem 5.1. Check · Zero signing queries. -/
theorem sanity_q0_bound (N m : ℕ) : K 0 * (N-0:ℕ)/(m:ℝ) = (N:ℝ)/(m:ℝ) := by
  sorry


/-- Theorem 5.6. Check · Strict crossing at seven. -/
theorem sanity_rho_7_1 : rho 7 1=6/7 ∧ K 1/7=4/7 ∧ K 1/7 < rho 7 1 := by
  sorry


/-- Theorem 5.6. Check · Equality at five. -/
theorem sanity_rho_crossing_equal_q1 : rho 5 1=K 1/5 := by
  sorry


/-- Definition 1.3. Check · Probability bounds. -/
theorem sanity_game_bounds (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (q N : ℕ) (p : KeyDistribution X Y) (S : GameStrategy X Y q N) :
    (∀ F, 0 ≤ perKeyWin X Y S F ∧ perKeyWin X Y S F ≤ 1) ∧
      0 ≤ gameWin X Y p S ∧ gameWin X Y p S ≤ 1 := by
  sorry


/-- Theorem 5.1. Check · Mass bounds. -/
theorem sanity_mass_bounds (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (q d N : ℕ) (p : KeyDistribution X Y) (T : VerifyTree X Y d N) (Ψ : Input X Y d) :
    0 ≤ averageWinMass X Y q p T Ψ ∧ averageWinMass X Y q p T Ψ ≤ inputNormSq X Y p Ψ := by
  sorry


/-- Theorem 5.1. Check · Too few verifications. -/
theorem sanity_too_few_queries (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (q N : ℕ) (hN : N ≤ q) (p : KeyDistribution X Y) (S : GameStrategy X Y q N) :
    gameWin X Y p S=0 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Lemma 5.3(ii). Check · Binary conditioning. -/
theorem sanity_conditioning_binary :
    eventMass (Fin 1) (ZMod 2) (uniformLaw _ _) 0 0=1/2 ∧
      (∑ g, conditionalMass (Fin 1) (ZMod 2) (uniformLaw _ _) 0 0 g)=1 := by
  sorry


attribute [-instance] ZMod.instField in
/-- Lemma 5.3(ii). Check · Ternary conditioning. -/
theorem sanity_conditioning_ternary :
    eventMass (Fin 1) (ZMod 3) (uniformLaw _ _) 0 0=1/3 ∧
      (∑ g, conditionalMass (Fin 1) (ZMod 3) (uniformLaw _ _) 0 0 g)=1 := by
  sorry


/-- Lemma 5.3(ii). Check · Failure at zero degree. -/
theorem sanity_kzero_counterexample :
    let p := pointLaw (Fin 1) (ZMod 2) (fun _ => 0)
    KWise (Fin 1) (ZMod 2) 0 p.mass ∧ eventMass _ _ p 0 0=1 ∧
      eventMass _ _ p 0 0 ≠ 1/(Fintype.card (ZMod 2):ℝ) := by
  sorry


attribute [-instance] ZMod.instField in
/-- Definition 1.3. Check · Classical guessing values. -/
theorem sanity_classical_values :
    averageWinMass (Fin 1) (ZMod 2) 0 (uniformLaw _ _) guessOnce (fun _ _ => 1)=1/2 ∧
    averageWinMass (Fin 1) (ZMod 2) 0 (uniformLaw _ _) guessTwice (fun _ _ => 1)=1 := by
  sorry


/-- Definition 1.3. Check · Repeated pair. -/
theorem sanity_repeated_pair (X Y : Type) [DecidableEq X] [DecidableEq Y]
    (pair : X × Y) (F : X → Y) (ρ : Matrix (Fin 1) (Fin 1) ℂ) :
    winMass 1 (.query pair (.query pair (.stop 1 0) (.stop 1 0))
      (.query pair (.stop 1 0) (.stop 1 0))) F ∅ ρ=0 := by
  sorry


/-- Lemma 5.4. Check · Reject effect bound. -/
theorem sanity_reject_effect_bound (X Y : Type) [DecidableEq X] [DecidableEq Y]
    (d N l : ℕ) (T : VerifyTree X Y d N) :
    (1 - ((rejectEvents T l).map (fun e => e.effect)).sum).PosSemidef := by
  sorry

end ChallengeMAC2
end
