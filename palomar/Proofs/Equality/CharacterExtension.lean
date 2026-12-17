module

public import Proofs.Equality.BlockCosets

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open MacBounds MacSubgroup
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem character_restriction_onto (C : AddSubgroup (X → Y)) :
    Function.Surjective (restrictedCharacter C) := by
  intro χ
  by_contra hn
  have hne (ψ : CharacterFamily X Y) : restrictedCharacter C ψ / χ ≠ 1 := by
    intro he
    apply hn
    refine ⟨ψ,?_⟩
    simpa using (div_eq_one.mp he)
  have hz (ψ : CharacterFamily X Y) :
      ∑ c : C, (restrictedCharacter C ψ / χ) c = 0 :=
    AddChar.sum_eq_zero_of_ne_one (hne ψ)
  have hs (c : C) : ∑ ψ : CharacterFamily X Y, eval ψ c.val =
      if c = 0 then (Fintype.card (X → Y):ℂ) else 0 := by
    have he := Fintype.sum_equiv (Equiv.ofBijective globalChar
      (globalChar_bijective (X:=X) (Y:=Y)))
      (fun ψ => eval ψ c.val) (fun φ : AddChar (X → Y) ℂ => φ c.val) (by intro ψ; rfl)
    rw [he,AddChar.sum_apply_eq_ite]
    have hc : c.val=0 ↔ c=0 := by
      constructor
      · intro h; apply Subtype.ext; exact h
      · intro h; rw [h]; rfl
    simp only [hc]
  have hd : (∑ ψ : CharacterFamily X Y, ∑ c : C,
      (restrictedCharacter C ψ / χ) c) = 0 := by simp_rw [hz]; simp
  simp_rw [AddChar.div_apply'] at hd
  change (∑ ψ : CharacterFamily X Y, ∑ c : C, eval ψ c.val / χ c) = 0 at hd
  rw [Finset.sum_comm] at hd
  simp_rw [← Finset.sum_div,hs] at hd
  have hc : (Fintype.card (X → Y):ℂ)=0 := by simpa [ite_div] using hd
  have hp : 0 < Fintype.card (X → Y) := Fintype.card_pos
  exact (Nat.ne_of_gt hp) (by exact_mod_cast hc)

theorem every_block_represented (C : AddSubgroup (X → Y)) (S : Finset X)
    (ξ : AddChar C ℂ) : ∃ ρ : CharacterFamily X Y,
      restrictedCharacter C ρ = ξ ∧ ∀ χ : AddChar C ℂ,
        InBlock C S ξ χ ↔ InBlock C S (restrictedCharacter C ρ) χ := by
  obtain ⟨ρ,hρ⟩ := character_restriction_onto C ξ
  exact ⟨ρ,hρ,by intro χ; rw [hρ]⟩

end BlockCounting
