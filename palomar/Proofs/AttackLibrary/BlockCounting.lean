module

public import Proofs.AttackLibrary.Sharpness.CharacterBlocks
public import Proofs.AttackLibrary.AttackFourier.Counting

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open AttackFourier Sharpness
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def outside (S : Finset X) (ψ : CharacterFamily X Y) : CharacterFamily {x : X // x ∉ S} Y :=
  fun x => ψ x.val

def projectedAnnihilator (C : AddSubgroup (X → Y)) (S : Finset X) :
    Finset (CharacterFamily {x : X // x ∉ S} Y) :=
  Finset.univ.filter (fun u => ∃ ψ : CharacterFamily X Y, annihilates C ψ ∧ outside S ψ=u)

def projectionLevel (C : AddSubgroup (X → Y)) (S : Finset X) (q : ℕ) :
    Finset (CharacterFamily {x : X // x ∉ S} Y) :=
  (projectedAnnihilator C S).filter (fun u => charWeight u=q)

def ball (k j m : ℕ) : ℕ := ∑ i ∈ Finset.range (j+1), k.choose i * (m-1)^i

theorem quotient_weight_le (ψ φ : CharacterFamily X Y) :
    charWeight (ψ/φ) ≤ charWeight ψ + charWeight φ := by
  have hs : support (ψ/φ) ⊆ support ψ ∪ support φ := by
    intro x hx
    by_contra hn
    have hp : ψ x=1 := by simpa [support] using (Finset.notMem_union.mp hn).1
    have hf : φ x=1 := by simpa [support] using (Finset.notMem_union.mp hn).2
    simpa [support,hp,hf] using hx
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem eval_quotient (ψ φ : CharacterFamily X Y) (F : X → Y) :
    eval (ψ/φ) F = eval ψ F / eval φ F := by
  simp only [eval, Pi.div_apply, AddChar.div_apply', Finset.prod_div_distrib]

theorem low_restriction_injective (C : AddSubgroup (X → Y)) (q : ℕ)
    (h : KWise (2*q) (cosetMass C 0)) :
    Function.Injective (fun ψ : LowCharacter X Y q => restrictedCharacter C ψ.val) := by
  intro ψ φ he
  apply Subtype.ext
  by_contra hn
  have ha : annihilates C (ψ.val/φ.val) := by
    intro c
    rw [eval_quotient]
    have hc : eval ψ.val c.val = eval φ.val c.val :=
      congrArg (fun χ : AddChar C ℂ => χ c) he
    rw [hc]
    exact div_self ((globalChar φ.val).val_isUnit c.val).ne_zero
  have hne : ψ.val/φ.val ≠ 1 := by
    intro hz
    exact hn (div_eq_one.mp hz)
  have hd := dual_distance_forward C (2*q) h _ ha hne
  have hw := quotient_weight_le ψ.val φ.val
  have hp := ψ.property
  have hf := φ.property
  omega

end BlockCounting
