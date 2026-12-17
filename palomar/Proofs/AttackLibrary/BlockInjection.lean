module

public import Proofs.AttackLibrary.BlockCounting

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open AttackFourier Sharpness
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def extend (p : X → Prop) (ψ : CharacterFamily {x // p x} Y) : CharacterFamily X Y :=
  fun x => if h : p x then ψ ⟨x,h⟩ else 1

theorem weight_fintype_irrel {I : Type} (a b : Fintype I) (ψ : CharacterFamily I Y) :
    @charWeight I Y a _ ψ = @charWeight I Y b _ ψ := by
  cases Subsingleton.elim a b
  rfl

theorem card_as_nat (A : Type) (i : Fintype A) : @Fintype.card A i=Nat.card A :=
  (@Nat.card_eq_fintype_card A i).symm

theorem extend_weight (p : X → Prop) (ψ : CharacterFamily {x // p x} Y) :
    charWeight (extend p ψ) = charWeight ψ := by
  have he : support (extend p ψ) = (support ψ).image Subtype.val := by
    ext x
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      have hp : p x := by
        by_contra hn
        exact hx (by simp [extend, hn])
      exact ⟨⟨x,hp⟩, by simpa [extend,hp] using hx, rfl⟩
    · rintro ⟨y,hy,rfl⟩
      simpa [extend,y.property] using hy
  unfold charWeight
  rw [he, Finset.card_image_of_injective _ Subtype.val_injective]

theorem extend_injective (p : X → Prop) :
    Function.Injective (extend (Y:=Y) p) := by
  intro ψ φ h
  funext x
  have hx := congrFun h x.val
  simpa [extend,x.property] using hx

theorem inside_block (C : AddSubgroup (X → Y)) (S : Finset X)
    (ψ : CharacterFamily ↥S Y) :
    InBlock C S 1 (restrictedCharacter C (extend (fun x => x ∈ S) ψ)) := by
  intro c hc
  simp only [div_one]
  change eval (extend (fun x => x ∈ S) ψ) c.val = 1
  apply Finset.prod_eq_one
  intro x hx
  by_cases hs : x ∈ S
  · have hz : c.val x = 0 := congrFun hc ⟨x,hs⟩
    simp [extend,hs,hz]
  · simp [extend,hs]

theorem outside_block (C : AddSubgroup (X → Y)) (S : Finset X)
    (u : CharacterFamily {x // x ∉ S} Y) (hu : u ∈ projectedAnnihilator C S) :
    InBlock C S 1 (restrictedCharacter C (extend (fun x => x ∉ S) u)) := by
  obtain ⟨δ,ha,he⟩ := (Finset.mem_filter.mp hu).2
  intro c hc
  simp only [div_one]
  change eval (extend (fun x => x ∉ S) u) c.val = 1
  rw [← ha c]
  apply Finset.prod_congr rfl
  intro x hx
  by_cases hs : x ∈ S
  · have hz : c.val x=0 := congrFun hc ⟨x,hs⟩
    simp [extend,hs,hz]
  · have hh : δ x = u ⟨x,hs⟩ := congrFun he ⟨x,hs⟩
    simp [extend,hs,hh]

theorem low_character_card (S : Finset X) (q : ℕ) :
    Fintype.card (LowCharacter ↥S Y q) = ball S.card q (Fintype.card Y) := by
  have hh := bounded_weight_count (I:=↥S) (A:=AddChar Y ℂ) q
  rw [card_as_nat] at hh ⊢
  simpa only [LowCharacter,charWeight,support,wordSupport,ball,
    Fintype.card_coe,character_count] using hh

def lowUnion (C : AddSubgroup (X → Y)) (S : Finset X) (q : ℕ) :
    LowCharacter ↥S Y q ⊕ {u // u ∈ projectionLevel C S q} → LowCharacter X Y q
  | Sum.inl ψ => ⟨extend (fun x => x ∈ S) ψ.val, by
      rw [extend_weight]
      convert ψ.property using 1
      exact weight_fintype_irrel _ _ _⟩
  | Sum.inr u => ⟨extend (fun x => x ∉ S) u.val, by
      rw [extend_weight]
      have hh := (Finset.mem_filter.mp u.property).2
      convert le_of_eq hh using 1
      exact weight_fintype_irrel _ _ _⟩

theorem lowUnion_injective (C : AddSubgroup (X → Y)) (S : Finset X)
    (q : ℕ) (hq : 1 ≤ q) : Function.Injective (lowUnion C S q) := by
  have hd (ψ : LowCharacter ↥S Y q) (u : {u // u ∈ projectionLevel C S q}) :
      extend (fun x => x ∈ S) ψ.val ≠ extend (fun x => x ∉ S) u.val := by
    intro he
    have hu : u.val = 1 := by
      funext x
      have hh := congrFun he x.val
      simpa [extend,x.property] using hh.symm
    have hw := (Finset.mem_filter.mp u.property).2
    simp [hu,charWeight,support] at hw
    omega
  intro a b he
  cases a with
  | inl ψ =>
      cases b with
      | inl φ =>
          exact congrArg Sum.inl (Subtype.ext (extend_injective _ (congrArg Subtype.val he)))
      | inr u => exact (hd ψ u (congrArg Subtype.val he)).elim
  | inr u =>
      cases b with
      | inl ψ => exact (hd ψ u (congrArg Subtype.val he.symm)).elim
      | inr v =>
          exact congrArg Sum.inr (Subtype.ext (extend_injective _ (congrArg Subtype.val he)))

theorem trivial_block_injection_lower_bound (C : AddSubgroup (X → Y))
    (S : Finset X) (q : ℕ) (hq : 1 ≤ q) (h : KWise (2*q) (cosetMass C 0)) :
    ball S.card q (Fintype.card Y) + (projectionLevel C S q).card ≤
      (blockReach C q S 1).card := by
  let f : LowCharacter ↥S Y q ⊕ {u // u ∈ projectionLevel C S q} →
      {χ // χ ∈ blockReach C q S 1} := fun a =>
    ⟨restrictedCharacter C (lowUnion C S q a).val, by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · cases a with
        | inl ψ => exact inside_block C S ψ.val
        | inr u => exact outside_block C S u.val (Finset.mem_filter.mp u.property).1
      · exact ⟨(lowUnion C S q a).val,(lowUnion C S q a).property,rfl⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    exact lowUnion_injective C S q hq
      (low_restriction_injective C q h (congrArg Subtype.val he))
  have hh := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_sum, Fintype.card_coe, low_character_card] using hh

end BlockCounting
