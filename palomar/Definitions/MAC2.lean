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

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ChallengeMAC2

section Keys
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

abbrev Key := X → Y
structure KeyDistribution where
  mass : Key X Y → ℝ
  nonneg : ∀ F, 0 ≤ mass F
  total : ∑ F, mass F = 1

def uniformLaw : KeyDistribution X Y where
  mass := fun _ => (Fintype.card (Key X Y):ℝ)⁻¹
  nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def pointLaw (F₀ : Key X Y) : KeyDistribution X Y where
  mass := fun F => if F=F₀ then 1 else 0
  nonneg := by intro F; split <;> simp
  total := by simp

def KWise (k : ℕ) (p : Key X Y → ℝ) : Prop :=
  ∀ (S : Finset X), S.card ≤ k → ∀ y : S → Y,
    (∑ F, if ∀ x : S, F x = y x then p F else 0) =
      1 / (Fintype.card Y : ℝ)^S.card

def ExactlyKWise (k : ℕ) (p : KeyDistribution X Y) : Prop :=
  KWise X Y k p.mass ∧ ¬ KWise X Y (k+1) p.mass

abbrev KeySupport (p : KeyDistribution X Y) := {F : Key X Y // 0 < p.mass F}
instance supportFintype (p : KeyDistribution X Y) : Fintype (KeySupport X Y p) := Fintype.ofFinite _
abbrev KeyHilbert (p : KeyDistribution X Y) := EuclideanSpace ℂ (KeySupport X Y p)
def weighted (p : KeyDistribution X Y) (f : Key X Y → ℂ) : KeyHilbert X Y p :=
  (WithLp.equiv 2 _).symm (fun F => (Real.sqrt (p.mass F.val) : ℂ) * f F.val)

abbrev Characters := X → AddChar Y ℂ
def characterWeight (χ : Characters X Y) : ℕ := (Finset.univ.filter (fun x => χ x ≠ 1)).card
def characterValue (χ : Characters X Y) (F : Key X Y) : ℂ := ∏ x, χ x (F x)
def lowDegree (p : KeyDistribution X Y) (q : ℕ) : Submodule ℂ (KeyHilbert X Y p) :=
  Submodule.span ℂ {v | ∃ χ : Characters X Y,
    characterWeight X Y χ ≤ q ∧ v = weighted X Y p (characterValue X Y χ)}

abbrev Memory (d : ℕ) := Fin d → ℂ
abbrev Input (d : ℕ) := Key X Y → Memory d
def lowInput (p : KeyDistribution X Y) (q d : ℕ) (Ψ : Input X Y d) : Prop :=
  ∀ i, weighted X Y p (fun F => Ψ F i) ∈ lowDegree X Y p q
def normSq {d : ℕ} (v : Memory d) : ℝ := ∑ i, Complex.normSq (v i)
def inputNormSq {d : ℕ} (p : KeyDistribution X Y) (Ψ : Input X Y d) : ℝ :=
  ∑ F, p.mass F * normSq (Ψ F)
def quad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : Memory d) : ℝ :=
  (∑ i, star (v i) * (∑ j, M i j * v j)).re
def pureDensity {d : ℕ} (v : Memory d) : Matrix (Fin d) (Fin d) ℂ := fun i j => v i * star (v j)

def explainedSpace (p : KeyDistribution X Y) (q : ℕ) (a : X) : Submodule ℂ (KeyHilbert X Y p) :=
  Submodule.span ℂ {v | ∃ χ : Characters X Y,
    characterWeight X Y χ ≤ q ∧ χ a ≠ 1 ∧ v = weighted X Y p (characterValue X Y χ)}
def explainedProjector (p : KeyDistribution X Y) (q : ℕ) (a : X) :
    KeyHilbert X Y p →L[ℂ] KeyHilbert X Y p :=
  (explainedSpace X Y p q a).subtypeL.comp (explainedSpace X Y p q a).orthogonalProjectionOnto
def explained {d : ℕ} (p : KeyDistribution X Y) (q : ℕ) (a : X) (Ψ : Input X Y d) : Input X Y d :=
  fun F i => if h : 0 < p.mass F then
    (explainedProjector X Y p q a (weighted X Y p (fun G => Ψ G i))) ⟨F,h⟩ /
      (Real.sqrt (p.mass F) : ℂ) else 0
def unexplained {d : ℕ} (p : KeyDistribution X Y) (q : ℕ) (a : X) (Ψ : Input X Y d) : Input X Y d :=
  fun F i => Ψ F i - explained X Y p q a Ψ F i

abbrev Coefficients (d : ℕ) := Characters X Y →₀ Memory d
def coefficientDegree {d : ℕ} (c : Coefficients X Y d) (q : ℕ) : Prop :=
  ∀ χ ∈ c.support, characterWeight X Y χ ≤ q
def polynomialInput {d : ℕ} (c : Coefficients X Y d) : Input X Y d :=
  fun F i => ∑ χ ∈ c.support, characterValue X Y χ F * c χ i
def explainedPolynomial {d : ℕ} (c : Coefficients X Y d) (a : X) : Input X Y d :=
  fun F i => ∑ χ ∈ c.support, if χ a ≠ 1 then characterValue X Y χ F * c χ i else 0
abbrev Outside (a : X) := {x : X // x ≠ a}
def restrictOutside (a : X) (F : Key X Y) : Outside X a → Y := fun x => F x
def eventMass (p : KeyDistribution X Y) (a : X) (y : Y) : ℝ :=
  ∑ F, if F a = y then p.mass F else 0
def conditionalMass (p : KeyDistribution X Y) (a : X) (y : Y) (g : Outside X a → Y) : ℝ :=
  (∑ F, if F a = y ∧ restrictOutside X Y a F = g then p.mass F else 0) / eventMass X Y p a y
end Keys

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

def winMass (q : ℕ) {d N : ℕ} (T : VerifyTree X Y d N) (F : X → Y)
    (accepted : Finset (X × Y)) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  match T with
  | .stop _ _ => if q+1 ≤ accepted.card then (Matrix.trace ρ).re else 0
  | .instrument k dims K h next =>
      ∑ i, winMass q (next i) F accepted (K i * ρ * (K i).conjTranspose)
  | .query pair reject accept =>
      if F pair.1 = pair.2 then winMass q accept F (insert pair accepted) ρ
      else winMass q reject F accepted ρ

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

def noMoreQueries {d N : ℕ} (original reduced : VerifyTree X Y d N) : Prop :=
  ∀ F seed n, queriesUsed original F seed = some n →
    ∃ n', queriesUsed reduced F seed = some n' ∧ n' ≤ n

def Normalised {d N : ℕ} (T : VerifyTree X Y d N) (history : List ((X × Y) × Bool)) : Prop :=
  match T with
  | .stop _ _ => True
  | .instrument k dims K h next => ∀ i, Normalised (next i) history
  | .query pair reject accept =>
      (∀ entry ∈ history, entry.1 ≠ pair ∧ (entry.2 = true → entry.1.1 ≠ pair.1)) ∧
      Normalised reject ((pair,false)::history) ∧ Normalised accept ((pair,true)::history)

def RejectDistinct {d N : ℕ} (T : VerifyTree X Y d N) (seen : Finset (X × Y)) : Prop :=
  match T with
  | .stop _ _ => True
  | .instrument k dims K h next => ∀ i, RejectDistinct (next i) seen
  | .query pair reject accept => pair ∉ seen ∧ RejectDistinct reject (insert pair seen)

structure RejectEvent (X Y : Type) (d : ℕ) where
  pair : X × Y
  effect : Matrix (Fin d) (Fin d) ℂ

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
def averageWinMass {d N : ℕ} (q : ℕ) (p : KeyDistribution X Y) (T : VerifyTree X Y d N) (Ψ : Input X Y d) : ℝ :=
  ∑ F, p.mass F * winMass q T F ∅ (pureDensity (Ψ F))
def explainedMass {d N : ℕ} (q : ℕ) (p : KeyDistribution X Y) (T : VerifyTree X Y d N) (Ψ : Input X Y d) : ℝ :=
  ∑ l ∈ Finset.range (N-q), ((rejectEvents T (l+1)).map (fun e =>
    ∑ F, p.mass F * (if F e.pair.1 = e.pair.2 then
      quad e.effect (explained X Y p q e.pair.1 Ψ F) else 0))).sum
end Expectations

section Signing
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
abbrev Register (n : ℕ) := X × Y × Fin n
structure Signing (q n : ℕ) where
  initial : Matrix (Register X Y n) (Register X Y n) ℂ
  positive : initial.PosSemidef
  trace_one : Matrix.trace initial = 1
  unitary : Fin (q+1) → Matrix (Register X Y n) (Register X Y n) ℂ
  left_unitary : ∀ i, (unitary i).conjTranspose * unitary i = 1
  right_unitary : ∀ i, unitary i * (unitary i).conjTranspose = 1

def oracle (n : ℕ) (F : X → Y) : Matrix (Register X Y n) (Register X Y n) ℂ :=
  fun i j => if i.1=j.1 ∧ i.2.1=j.2.1+F j.1 ∧ i.2.2=j.2.2 then 1 else 0
def signingState {q n : ℕ} (S : Signing X Y q n) (F : X → Y) :
    (k : ℕ) → k ≤ q → Matrix (Register X Y n) (Register X Y n) ℂ
  | 0,h => S.unitary ⟨0,Nat.zero_lt_succ q⟩ * S.initial * (S.unitary ⟨0,Nat.zero_lt_succ q⟩).conjTranspose
  | k+1,h => S.unitary ⟨k+1,Nat.lt_succ_of_le h⟩ * oracle X Y n F *
      signingState S F k (Nat.le_of_succ_le h) * (oracle X Y n F).conjTranspose *
        (S.unitary ⟨k+1,Nat.lt_succ_of_le h⟩).conjTranspose

def signingDensity {q n : ℕ} (S : Signing X Y q n) (F : X → Y) :
    Matrix (Fin (Fintype.card (Register X Y n))) (Fin (Fintype.card (Register X Y n))) ℂ :=
  fun i j => signingState X Y S F q le_rfl
    ((Fintype.equivFin (Register X Y n)).symm i) ((Fintype.equivFin (Register X Y n)).symm j)

structure GameStrategy (q N : ℕ) where
  memory : ℕ
  signing : Signing X Y q memory
  verification : VerifyTree X Y (Fintype.card (Register X Y memory)) N
def perKeyWin {q N : ℕ} (S : GameStrategy X Y q N) (F : X → Y) : ℝ :=
  winMass q S.verification F ∅ (signingDensity X Y S.signing F)
def gameWin {q N : ℕ} (p : KeyDistribution X Y) (S : GameStrategy X Y q N) : ℝ :=
  ∑ F, p.mass F * perKeyWin X Y S F
end Signing

def K : ℕ → ℝ | 0 => 1 | q+1 => 2 + 2*(q+1)*K q
def Kstar : ℕ → ℝ | 0 => 1 | q+1 => (1+Real.sqrt ((q+1)*Kstar q))^2
def rho (p q : ℕ) : ℝ := (p.choose q:ℝ)*(p-1:ℝ)^q/(p:ℝ)^(2*q)
def polynomialKey (p q : ℕ) (c : Fin (2*q) → ZMod p) : ZMod p → ZMod p :=
  fun x => ∑ i, c i * x^(i:ℕ)

section FiniteLaws
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty A]
def mapUniform (f : A → B) : B → ℝ := fun b =>
  (∑ a, if f a=b then (1:ℝ) else 0)/(Fintype.card A:ℝ)
end FiniteLaws

def polynomialMass (p q : ℕ) [NeZero p] : (ZMod p → ZMod p) → ℝ :=
  mapUniform (polynomialKey p q)

section Targets
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

end Targets

def guessOnce : VerifyTree (Fin 1) (ZMod 2) 1 1 :=
  .query (0,0) (.stop 1 0) (.stop 1 0)
def guessTwice : VerifyTree (Fin 1) (ZMod 2) 1 2 :=
  .query (0,0) (.query (0,1) (.stop 1 0) (.stop 1 0)) (.stop 1 1)

end ChallengeMAC2
end
