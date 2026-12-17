module

public import Proofs.AttackLibrary.AttackFourier.Characters
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Sharpness
open AttackFourier

variable {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]

def cosetMass (C : AddSubgroup (X → Y)) (a : X → Y) (F : X → Y) : ℝ :=
  ∑ c : C, if a + c.val = F then (1 / (Fintype.card C : ℝ)) else 0

theorem coset_expectation (C : AddSubgroup (X → Y)) (a : X → Y)
    {V : Type*} [AddCommMonoid V] [Module ℝ V] (f : (X → Y) → V) :
    expectation (cosetMass C a) f = expectation uniform (fun c : C => f (a + c.val)) := by
  classical
  simp only [expectation, cosetMass, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  simp [ite_smul, uniform]

theorem coset_probability (C : AddSubgroup (X → Y)) (a : X → Y) :
    probability (cosetMass C a) := by
  classical
  constructor
  · intro F
    exact Finset.sum_nonneg (fun c _ => by split_ifs <;> positivity)
  · have h := coset_expectation C a (fun _ => (1 : ℝ))
    simpa [expectation, uniform, Fintype.card_ne_zero] using h

def annihilates (C : AddSubgroup (X → Y)) (ψ : CharacterFamily X Y) : Prop :=
  ∀ c : C, eval ψ c.val = 1

theorem subgroup_character (C : AddSubgroup (X → Y)) (ψ : CharacterFamily X Y) :
    expectation (cosetMass C 0) (eval ψ) = if annihilates C ψ then 1 else 0 := by
  rw [coset_expectation]
  let χ : AddChar C ℂ := (globalChar ψ).compAddMonoidHom C.subtype
  have he : (fun c : C => eval ψ (0 + c.val)) = fun c => χ c := by
    funext c
    simp [χ, globalChar]
  rw [he, uniform_character]
  have hi : χ = 1 ↔ annihilates C ψ := by
    constructor
    · intro h c
      have := congrArg (fun z : AddChar C ℂ => z c) h
      simpa [χ, globalChar] using this
    · intro h
      ext c
      exact h c
  simp only [hi]

theorem globalChar_bijective : Function.Bijective (globalChar (X:=X) (Y:=Y)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨globalChar_injective, ?_⟩
  simp [CharacterFamily, AddChar.card_eq]

theorem dual_distance_forward (C : AddSubgroup (X → Y)) (t : ℕ)
    (h : KWise t (cosetMass C 0)) (ψ : CharacterFamily X Y)
    (ha : annihilates C ψ) (hn : ψ ≠ 1) : t + 1 ≤ charWeight ψ := by
  classical
  by_contra ht
  have hw : charWeight ψ ≤ t := by omega
  have he := moment_transfer t (cosetMass C 0) (coset_probability C 0) h (eval ψ)
    ⟨support ψ, hw, eval_depends ψ⟩
  rw [subgroup_character, if_pos ha] at he
  have hg : globalChar ψ ≠ 1 := by
    intro heq
    apply hn
    apply globalChar_injective
    ext F
    have hh := congrArg (fun χ : AddChar (X → Y) ℂ => χ F) heq
    simpa [globalChar, eval] using hh
  have hu := uniform_character (globalChar ψ)
  change expectation uniform (eval ψ) = _ at hu
  rw [if_neg hg] at hu
  rw [hu] at he
  exact one_ne_zero he

def averageLinear {A : Type*} [Fintype A] (p : A → ℝ) : (A → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ a, (p a : ℂ) * f a
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

theorem averageLinear_apply {A : Type*} [Fintype A] (p : A → ℝ) (f : A → ℂ) :
    averageLinear p f = expectation p f := by
  simp [averageLinear, expectation, Complex.real_smul]

theorem distribution_eq_of_characters {A : Type*} [Fintype A] [AddCommGroup A]
    (p p' : A → ℝ)
    (h : ∀ χ : AddChar A ℂ, expectation p (fun a => χ a) =
      expectation p' (fun a => χ a)) : p = p' := by
  classical
  have he : averageLinear p = averageLinear p' := by
    apply (AddChar.complexBasis A).ext
    intro χ
    simpa only [AddChar.complexBasis_apply, averageLinear_apply] using h χ
  funext a
  have hh := congrArg (fun L : (A → ℂ) →ₗ[ℂ] ℂ => L (fun b => if b = a then 1 else 0)) he
  simpa [averageLinear] using hh

def restrictHom (S : Finset X) : (X → Y) →+ (↥S → Y) where
  toFun := restrict S
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrict_surjective (S : Finset X) : Function.Surjective (restrict (Y:=Y) S) := by
  classical
  intro a
  refine ⟨fun x => if h : x ∈ S then a ⟨x,h⟩ else 0, ?_⟩
  funext x
  simp [restrict, x.property]

theorem marginal_expectation (S : Finset X) (p : (X → Y) → ℝ)
    (f : (↥S → Y) → ℂ) :
    expectation (marginal S p) f = expectation p (fun F => f (restrict S F)) := by
  classical
  simp only [expectation, marginal, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F hF
  simp [ite_smul]

theorem dual_distance_reverse (C : AddSubgroup (X → Y)) (t : ℕ)
    (h : ∀ ψ : CharacterFamily X Y, annihilates C ψ → ψ ≠ 1 →
      t + 1 ≤ charWeight ψ) : KWise t (cosetMass C 0) := by
  classical
  intro S hS a
  have hm : marginal S (cosetMass C 0) = (uniform : (↥S → Y) → ℝ) := by
    apply distribution_eq_of_characters
    intro χ
    obtain ⟨ψ,hψ⟩ := globalChar_bijective.surjective (χ.compAddMonoidHom (restrictHom S))
    have he (F : X → Y) : eval ψ F = χ (restrict S F) :=
      congrArg (fun z : AddChar (X → Y) ℂ => z F) hψ
    have hs : support ψ ⊆ S := by
      intro x hx
      by_contra hxS
      have hz : ψ x = 1 := by
        ext y
        have hzv : restrict S (Pi.single x y) = (0 : ↥S → Y) := by
          funext z
          have hz : z.val ≠ x := by intro hz; exact hxS (hz ▸ z.property)
          simp [restrict, Pi.single_apply, hz]
        simpa [eval_single, hzv] using he (Pi.single x y)
      simpa [support, hz] using hx
    have hw : charWeight ψ ≤ t := (Finset.card_le_card hs).trans hS
    have hi : ψ = 1 ↔ χ = 1 := by
      constructor
      · intro hp
        ext y
        obtain ⟨F,hF⟩ := restrict_surjective (Y:=Y) S y
        have hh := he F
        simpa [hp, eval, hF] using hh.symm
      · intro hc
        apply globalChar_injective
        ext F
        simpa [globalChar, eval, hc] using he F
    rw [marginal_expectation]
    change expectation (cosetMass C 0) (fun F => χ (restrict S F)) = _
    rw [← funext he, subgroup_character, uniform_character]
    by_cases hc : χ = 1
    · have hp := hi.mpr hc
      have ha : annihilates C ψ := by intro c; simp [hp, eval]
      simp [ha, hc]
    · have hp : ψ ≠ 1 := fun hh => hc (hi.mp hh)
      have ha : ¬ annihilates C ψ := by
        intro hh
        have := h ψ hh hp
        omega
      simp [ha, hc]
  rw [hm]
  simp [uniform, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, one_div_pow]

theorem dual_distance (C : AddSubgroup (X → Y)) (t : ℕ) :
    KWise t (cosetMass C 0) ↔
      ∀ ψ : CharacterFamily X Y, annihilates C ψ → ψ ≠ 1 → t + 1 ≤ charWeight ψ :=
  ⟨fun h => dual_distance_forward C t h, dual_distance_reverse C t⟩

end Sharpness
