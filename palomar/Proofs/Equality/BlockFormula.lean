module

public import Proofs.Equality.BlockCosets
public import Proofs.MacBounds.Split

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open MacBounds MacSubgroup
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def inside (S : Finset X) (ψ : CharacterFamily X Y) : CharacterFamily ↥S Y :=
  fun x => ψ x.val

def joinCharacter (S : Finset X) (v : CharacterFamily ↥S Y)
    (u : CharacterFamily {x : X // x ∉ S} Y) : CharacterFamily X Y :=
  extend (fun x => x ∈ S) v * extend (fun x => x ∉ S) u

theorem inside_join (S : Finset X) (v : CharacterFamily ↥S Y)
    (u : CharacterFamily {x : X // x ∉ S} Y) : inside S (joinCharacter S v u) = v := by
  funext x; simp [inside,joinCharacter,extend,x.property]

theorem outside_join (S : Finset X) (v : CharacterFamily ↥S Y)
    (u : CharacterFamily {x : X // x ∉ S} Y) : outside S (joinCharacter S v u) = u := by
  funext x; simp [outside,joinCharacter,extend,x.property]

theorem join_split (S : Finset X) (ψ : CharacterFamily X Y) :
    joinCharacter S (inside S ψ) (outside S ψ) = ψ := by
  funext x; by_cases h : x ∈ S <;> simp [inside,outside,joinCharacter,extend,h]

theorem weight_split (S : Finset X) (ψ : CharacterFamily X Y) :
    charWeight ψ = charWeight (inside S ψ) + charWeight (outside S ψ) := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun x : X => x ∈ S)
    (fun x => if ψ x ≠ 1 then (1:ℕ) else 0)
  simp only [MacBounds.charWeight_sum,inside,outside]
  have he : @Finset.univ ↥S (Finset.Subtype.fintype S) =
      @Finset.univ ↥S (Subtype.fintype (fun x => x ∈ S)) :=
    congrArg (fun i : Fintype ↥S => @Finset.univ ↥S i) (Subsingleton.elim _ _)
  rw [he]
  exact h.symm

theorem weight_join (S : Finset X) (v : CharacterFamily ↥S Y)
    (u : CharacterFamily {x : X // x ∉ S} Y) :
    charWeight (joinCharacter S v u) = charWeight v + charWeight u := by
  rw [weight_split S,inside_join,outside_join]

abbrev AmbientBlock (C : AddSubgroup (X → Y)) (S : Finset X) (q : ℕ)
    (ρ : CharacterFamily X Y) :=
  {ψ : CharacterFamily X Y // charWeight ψ ≤ q ∧ outside S ψ ∈ outsideCoset C S ρ}

abbrev SplitBlock (C : AddSubgroup (X → Y)) (S : Finset X) (q : ℕ)
    (ρ : CharacterFamily X Y) :=
  Σ u : {u : CharacterFamily {x : X // x ∉ S} Y //
    u ∈ outsideCoset C S ρ ∧ charWeight u ≤ q}, LowCharacter ↥S Y (q-charWeight u.val)

def blockSplitEquiv (C : AddSubgroup (X → Y)) (S : Finset X) (q : ℕ)
    (ρ : CharacterFamily X Y) : AmbientBlock C S q ρ ≃ SplitBlock C S q ρ where
  toFun ψ := ⟨⟨outside S ψ.val,ψ.property.2,by
      have hw := weight_split S ψ.val; have hp := ψ.property.1; omega⟩,
    ⟨inside S ψ.val,by
      change charWeight (inside S ψ.val) ≤ q-charWeight (outside S ψ.val)
      have hw := weight_split S ψ.val; have hp := ψ.property.1; omega⟩⟩
  invFun z := ⟨joinCharacter S z.2.val z.1.val,by
    constructor
    · rw [weight_join]; have h₁ := z.1.property.2; have h₂ := z.2.property; omega
    · rw [outside_join]; exact z.1.property.1⟩
  left_inv ψ := by apply Subtype.ext; exact join_split S ψ.val
  right_inv z := by
    rcases z with ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    simp only [outside_join,inside_join]
    apply Sigma.ext (Subtype.ext (outside_join S v u))
    apply (Subtype.heq_iff_coe_eq ?_).mpr
    · rfl
    · intro w; simp only [outside_join]

theorem block_restriction_bijective (C : AddSubgroup (X → Y)) (S : Finset X)
    (q : ℕ) (h : KWise (2*q) (cosetMass C 0))
    (hs : Function.Surjective (restrictionMap C S)) (ρ : CharacterFamily X Y) :
    Function.Bijective (fun ψ : AmbientBlock C S q ρ =>
      (⟨restrictedCharacter C ψ.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (inBlock_iff_outside_mem C S hs ρ ψ.val).mpr ψ.property.2,
        ψ.val,ψ.property.1,rfl⟩⟩ : ↥(blockReach C q S (restrictedCharacter C ρ)))) := by
  constructor
  · intro ψ φ he
    apply Subtype.ext
    have hh := low_restriction_injective C q h
      (a₁:=⟨ψ.val,ψ.property.1⟩) (a₂:=⟨φ.val,φ.property.1⟩) (congrArg Subtype.val he)
    exact congrArg (fun z : LowCharacter X Y q => z.val) hh
  · intro χ
    obtain ⟨hb,ψ,hw,he⟩ := (Finset.mem_filter.mp χ.property).2
    have hm : outside S ψ ∈ outsideCoset C S ρ := by
      apply (inBlock_iff_outside_mem C S hs ρ ψ).mp
      rw [he]; exact hb
    refine ⟨⟨ψ,hw,hm⟩,?_⟩
    apply Subtype.ext; exact he

theorem block_formula (C : AddSubgroup (X → Y)) (q : ℕ) (hq : 1 ≤ q)
    (h : KWise (2*q) (cosetMass C 0)) (S : Finset X) (hS : S.card=q+1)
    (ρ : CharacterFamily X Y) :
    (blockReach C q S (restrictedCharacter C ρ)).card =
      ∑ u ∈ (outsideCoset C S ρ).filter (fun u => charWeight u ≤ q),
        ball (q+1) (q-charWeight u) (Fintype.card Y) := by
  have hs := restriction_onto C (2*q) S (by omega) h
  have hb := Fintype.card_congr (Equiv.ofBijective _ (block_restriction_bijective C S q h hs ρ))
  have hc := Fintype.card_congr (blockSplitEquiv C S q ρ)
  rw [Fintype.card_coe] at hb
  rw [← hb,hc]
  change Fintype.card (Σ u : {u : CharacterFamily {x : X // x ∉ S} Y //
    u ∈ outsideCoset C S ρ ∧ charWeight u ≤ q}, LowCharacter ↥S Y (q-charWeight u.val)) = _
  rw [Fintype.card_sigma]
  simp_rw [low_character_card,hS]
  exact (Finset.sum_subtype
    (p:=fun u => u ∈ outsideCoset C S ρ ∧ charWeight u ≤ q)
    ((outsideCoset C S ρ).filter (fun u => charWeight u ≤ q))
    (fun _ => Finset.mem_filter)
    (fun u => ball (q+1) (q-charWeight u) (Fintype.card Y))).symm

end BlockCounting
