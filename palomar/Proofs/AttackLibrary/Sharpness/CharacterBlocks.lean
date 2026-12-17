module

public import Proofs.AttackLibrary.Sharpness.Cosets

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Sharpness
open AttackFourier
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def restrictionMap (C : AddSubgroup (X → Y)) (S : Finset X) : C →+ (↥S → Y) :=
  (restrictHom S).comp C.subtype

theorem restriction_onto (C : AddSubgroup (X → Y)) (t : ℕ) (S : Finset X)
    (hS : S.card ≤ t) (h : KWise t (cosetMass C 0)) :
    Function.Surjective (restrictionMap C S) := by
  classical
  intro y
  by_contra hn
  have hz : marginal S (cosetMass C 0) y = 0 := by
    rw [marginal_coset_sum]
    apply Finset.sum_eq_zero
    intro c hc
    have he : restrict S c.val ≠ y := fun he => hn ⟨c,he⟩
    simp only [zero_add,if_neg he]
  have hp : 0 < (1/(Fintype.card Y:ℝ))^S.card := by positivity
  rw [h S hS y] at hz
  exact (ne_of_gt hp) hz

theorem character_constant_fibers {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (χ : AddChar A ℂ) (hk : ∀ x, f x=0 → χ x=1)
    (x y : A) (hxy : f x=f y) : χ x = χ y := by
  have he : f (x-y)=0 := by simp [hxy]
  have hh := hk (x-y) he
  rw [AddChar.map_sub_eq_div] at hh
  exact (div_eq_one_iff_eq (χ.val_isUnit y).ne_zero).mp hh

theorem factor_character {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (χ : AddChar A ℂ)
    (hk : ∀ x, f x=0 → χ x=1) :
    ∃ φ : AddChar B ℂ, φ.compAddMonoidHom f = χ := by
  classical
  choose s hs using hf
  let φ : AddChar B ℂ :=
    { toFun := fun b => χ (s b)
      map_zero_eq_one' := by
        have hh := character_constant_fibers f χ hk (s 0) 0 (by simp [hs])
        simpa using hh
      map_add_eq_mul' := by
        intro b c
        have hh := character_constant_fibers f χ hk (s (b+c)) (s b+s c) (by simp [hs])
        simpa only [AddChar.map_add_eq_mul] using hh }
  refine ⟨φ,?_⟩
  ext x
  exact character_constant_fibers f χ hk (s (f x)) x (hs (f x))

def restrictedCharacter (C : AddSubgroup (X → Y)) (ψ : CharacterFamily X Y) : AddChar C ℂ :=
  (globalChar ψ).compAddMonoidHom C.subtype

def outputCharacter (C : AddSubgroup (X → Y)) (S : Finset X)
    (β : CharacterFamily ↥S Y) : AddChar C ℂ :=
  (globalChar β).compAddMonoidHom (restrictionMap C S)

def InBlock (C : AddSubgroup (X → Y)) (S : Finset X) (ξ χ : AddChar C ℂ) : Prop :=
  ∀ c : C, restrictionMap C S c=0 → (χ/ξ) c=1

def Reachable (C : AddSubgroup (X → Y)) (q : ℕ) (χ : AddChar C ℂ) : Prop :=
  ∃ ψ : CharacterFamily X Y, charWeight ψ ≤ q ∧ restrictedCharacter C ψ=χ

def blockReach (C : AddSubgroup (X → Y)) (q : ℕ) (S : Finset X) (ξ : AddChar C ℂ) :
    Finset (AddChar C ℂ) := Finset.univ.filter (fun χ => InBlock C S ξ χ ∧ Reachable C q χ)

theorem block_factor (C : AddSubgroup (X → Y)) (S : Finset X)
    (hs : Function.Surjective (restrictionMap C S)) (ξ χ : AddChar C ℂ) :
    InBlock C S ξ χ ↔ ∃ β : CharacterFamily ↥S Y, ξ * outputCharacter C S β=χ := by
  constructor
  · intro h
    obtain ⟨φ,hφ⟩ := factor_character (restrictionMap C S) hs (χ/ξ) h
    obtain ⟨β,hβ⟩ := globalChar_bijective.surjective φ
    refine ⟨β,?_⟩
    have he : outputCharacter C S β=χ/ξ := by
      unfold outputCharacter
      rw [hβ,hφ]
    rw [he]
    rw [mul_comm ξ,div_mul_cancel]
  · rintro ⟨β,rfl⟩ c hc
    simp only [mul_div_cancel_left, outputCharacter, AddChar.compAddMonoidHom_apply, hc,
      AddChar.map_zero_eq_one]

end Sharpness
