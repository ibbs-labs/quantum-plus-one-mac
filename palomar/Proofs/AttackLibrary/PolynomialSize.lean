module

public import Proofs.AttackLibrary.PolynomialCode
public import Proofs.AttackLibrary.AttackFourier.Counting

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open AttackFourier Sharpness
variable {F : Type} [Fintype F] [Field F]

def coefficientKey (F : Type) [Field F] (d : ℕ) (a : Fin d → F) : polynomialCode F d :=
  ⟨fun x => ((Polynomial.degreeLTEquiv F d).symm a).val.eval x,
    ⟨((Polynomial.degreeLTEquiv F d).symm a).val,
      Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F d).symm a).property,
      by intro x; rfl⟩⟩

theorem coefficientKey_surjective (d : ℕ) : Function.Surjective (coefficientKey F d) := by
  intro f
  obtain ⟨P,hP,eP⟩ := f.property
  refine ⟨Polynomial.degreeLTEquiv F d ⟨P,Polynomial.mem_degreeLT.mpr hP⟩,?_⟩
  apply Subtype.ext
  funext x
  simp only [coefficientKey,LinearEquiv.symm_apply_apply]
  exact eP x

theorem polynomial_card_le (d : ℕ) :
    Fintype.card (polynomialCode F d) ≤ (Fintype.card F)^d := by
  have h := Fintype.card_le_of_surjective _ (coefficientKey_surjective (F:=F) d)
  simpa only [Fintype.card_fun,Fintype.card_fin] using h

abbrev ExactCharacters (F : Type) [Fintype F] [AddCommGroup F] (q : ℕ) :=
  {ψ : CharacterFamily F F // charWeight ψ=q}

theorem exact_character_count (q : ℕ) :
    Fintype.card (ExactCharacters F q) =
      (Fintype.card F).choose q * (Fintype.card F-1)^q := by
  have h := exact_weight_count (I:=F) (A:=AddChar F ℂ) q
  simpa only [ExactCharacters,charWeight,support,wordSupport,character_count] using! h

theorem exact_character_count_pos (q : ℕ) (hq : q ≤ Fintype.card F) :
    0 < Fintype.card (ExactCharacters F q) := by
  rw [exact_character_count]
  apply Nat.mul_pos (Nat.choose_pos hq)
  apply pow_pos
  have h : 1 < Fintype.card F := Fintype.one_lt_card
  omega

end BlockCounting
