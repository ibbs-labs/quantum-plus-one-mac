module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AttackFourier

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

end AttackFourier
