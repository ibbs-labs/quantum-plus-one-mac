module

public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators
noncomputable section
namespace MAC.Moments

def uniformWeight {A : Type*} [Fintype A] : A → ℝ := fun _ => 1/(Fintype.card A:ℝ)
def probabilityWeight {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a=1
def restrictAssignment {X Y : Type*} (S : Finset X) (f : X → Y) : (↥S → Y) := fun x => f x.val
def marginal {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (S : Finset X) (p : (X → Y) → ℝ) (a : ↥S → Y) : ℝ := by
  classical
  exact ∑ f, if restrictAssignment S f=a then p f else 0
def KWiseUniform {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (k : ℕ) (p : (X → Y) → ℝ) : Prop :=
  ∀ S : Finset X, S.card ≤ k → ∀ a : ↥S → Y,
    marginal S p a=(1/(Fintype.card Y:ℝ))^S.card
def DependsOn {X Y V : Type*} (S : Finset X) (Phi : (X → Y) → V) : Prop :=
  ∀ f g, (∀ x ∈ S, f x=g x) → Phi f=Phi g
def finiteExpectation {A V : Type*} [Fintype A] [AddCommMonoid V] [Module ℝ V]
    (p : A → ℝ) (Phi : A → V) : V := ∑ a, p a • Phi a

theorem probability_nonempty {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : probabilityWeight p) : Nonempty A := by
  classical
  by_contra h
  haveI : IsEmpty A := not_nonempty_iff.mp h
  have hs := hp.2
  simpa using hs

theorem uniform_probability {A : Type*} [Fintype A] [Nonempty A] :
    probabilityWeight (uniformWeight (A:=A)) := by
  have hn : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro a; unfold uniformWeight; positivity
  · simp [uniformWeight,Finset.sum_const,nsmul_eq_mul,hn]

theorem uniform_marginal {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [Nonempty (X → Y)] (S : Finset X) (a : ↥S → Y) :
    marginal S (uniformWeight (A:=X → Y)) a=(1/(Fintype.card Y:ℝ))^S.card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x : X => x ∈ S) (fun _ => Y)
  let f0 : X → Y := Classical.choice inferInstance
  letI : Nonempty (↥S → Y) := ⟨fun x => f0 x.val⟩
  letI : Nonempty ({x : X // x ∉ S} → Y) := ⟨fun x => f0 x.val⟩
  have ha : (Fintype.card (↥S → Y):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card ({x : X // x ∉ S} → Y):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (Fintype.card (X → Y):ℝ) =
      (Fintype.card (↥S → Y):ℝ)*(Fintype.card ({x : X // x ∉ S} → Y):ℝ) := by
    exact_mod_cast ((Fintype.card_congr e).trans (Fintype.card_prod _ _))
  unfold marginal uniformWeight
  calc
    (∑ f : X → Y, if restrictAssignment S f=a then 1/(Fintype.card (X → Y):ℝ) else 0) =
        ∑ z : (↥S → Y) × ({x : X // x ∉ S} → Y),
          if z.1=a then 1/(Fintype.card (X → Y):ℝ) else 0 := by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = (Fintype.card ({x : X // x ∉ S} → Y):ℝ)*(1/(Fintype.card (X → Y):ℝ)) := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_const,nsmul_eq_mul]
    _ = 1/(Fintype.card (↥S → Y):ℝ) := by
      simp only [hc,one_div,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ hb,one_mul]
    _ = (1/(Fintype.card Y:ℝ))^S.card := by
      simp [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,one_div_pow]

theorem fiber_expectation {A B V : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [AddCommMonoid V] [Module ℝ V] (f : A → B) (p : A → ℝ) (psi : B → V) :
    (∑ a, p a • psi (f a)) = ∑ b, (∑ a, if f a=b then p a else 0) • psi b := by
  classical
  simp only [Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm]
  simp

def extendAssignment {X Y : Type*} [DecidableEq X] (S : Finset X) (a : ↥S → Y)
    (f0 : X → Y) : X → Y := fun x => if h : x ∈ S then a ⟨x,h⟩ else f0 x

theorem depends_factorization {X Y V : Type*} [DecidableEq X] (S : Finset X)
    (Phi : (X → Y) → V) (hPhi : DependsOn S Phi) (f0 : X → Y) :
    ∃ psi : (↥S → Y) → V, ∀ f, Phi f=psi (restrictAssignment S f) := by
  refine ⟨fun a => Phi (extendAssignment S a f0),?_⟩
  intro f
  apply hPhi
  intro x hx
  simp [extendAssignment,restrictAssignment,hx]

theorem finite_expectation_transfer {X Y V : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommMonoid V] [Module ℝ V] (k : ℕ) (p : (X → Y) → ℝ)
    (hp : probabilityWeight p) (hk : KWiseUniform k p) (Phi : (X → Y) → V)
    (hPhi : ∃ S : Finset X, S.card ≤ k ∧ DependsOn S Phi) :
    finiteExpectation p Phi=finiteExpectation (uniformWeight (A:=X → Y)) Phi := by
  classical
  haveI : Nonempty (X → Y) := probability_nonempty p hp
  obtain ⟨S,hS,hdep⟩ := hPhi
  obtain ⟨psi,hpsi⟩ := depends_factorization S Phi hdep (Classical.choice inferInstance)
  unfold finiteExpectation
  simp_rw [hpsi]
  rw [fiber_expectation (restrictAssignment S),fiber_expectation (restrictAssignment S)]
  apply Finset.sum_congr rfl
  intro a ha
  change marginal S p a • psi a=marginal S uniformWeight a • psi a
  rw [hk S hS a,uniform_marginal]

theorem threshold_expectation_transfer {X Y V : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommMonoid V] [Module ℝ V] (q : ℕ) (p : (X → Y) → ℝ)
    (hp : probabilityWeight p) (hk : KWiseUniform (2*q+1) p) (Phi : (X → Y) → V)
    (hPhi : ∃ S : Finset X, S.card ≤ 2*q+1 ∧ DependsOn S Phi) :
    finiteExpectation p Phi=finiteExpectation (uniformWeight (A:=X → Y)) Phi :=
  finite_expectation_transfer (2*q+1) p hp hk Phi hPhi

end MAC.Moments
