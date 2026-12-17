module

public import Proofs.MacExact.Attack

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix MacCircuit MacBounds
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MacExact
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem card_as_nat (A : Type) (i : Fintype A) : @Fintype.card A i=Nat.card A :=
  (@Nat.card_eq_fintype_card A i).symm

theorem low_count (q : ℕ) :
    (Fintype.card (LowCharacter (Fin (q+1)) Y q):ℚ)=count q (Fintype.card Y) := by
  have hc := low_character_count (I:=Fin (q+1)) (Y:=Y) q
  rw [card_as_nat] at hc
  rw [card_as_nat]
  trans ∑ r ∈ range (q+1), ((q+1).choose r:ℚ)*((Fintype.card Y:ℚ)-1)^r
  · simpa only [Fintype.card_fin] using hc
  have h := MacBinomial.count_identity q ((Fintype.card Y:ℚ)-1)
  have hm : (1:ℚ)+((Fintype.card Y:ℚ)-1)=Fintype.card Y := by ring
  simpa only [MacBinomial.partialBinomial,MacBinomial.countValue,hm,count,Fintype.card_fin] using h

theorem lemmaL_per_key (q : ℕ) (hX : q+1≤Fintype.card X) (hm : 2≤Fintype.card Y) :
    ∃ n : ℕ, ∃ s : Strategy X Y q n,
      ∀ F : Key X Y,
        (∑ o, if wins X Y q F o then outcomeProbability X Y s F o else 0)=
          u q (Fintype.card Y) := by
  classical
  obtain ⟨s⟩ : Nonempty (Fin (q+1) ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hX)
  let L := LowCharacter (Fin (q+1)) Y q
  let n := Fintype.card L
  let e : Fin n ≃ L := (Fintype.equivFin L).symm
  let β : Fin n → CharacterFamily (Fin (q+1)) Y := fun b => (e b).val
  have hβ : Function.Injective β := Subtype.val_injective.comp e.injective
  have hn : 0<n := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨fun _ => 1,by simp [charWeight,support]⟩⟩
  have hs : ∀ b : Fin n, ∃ xs : Fin q→X, ∃ cs : Fin q→AddChar Y ℂ,
      ∀ F : Key X Y, (∏ j,cs j (F (xs j)))=eval (β b) (F ∘ s) :=
    fun b => exists_query_schedule q s (β b) (e b).property
  choose xs cs hprod using hs
  refine ⟨n,attack hn s β hβ (fun j b => xs b j) (fun j b => cs b j),?_⟩
  intro F
  rw [attack_per_key hn s β hβ _ _ (fun F b => hprod b F) F,u_eq_count q _ hm]
  congr 1
  have hc := congrArg (fun z : ℚ => (z:ℝ)) (low_count (Y:=Y) q)
  simpa only [Rat.cast_natCast] using hc

theorem lemmaL (p : KeyDistribution X Y) (q : ℕ)
    (hX : q+1≤Fintype.card X) (hm : 2≤Fintype.card Y) :
    u q (Fintype.card Y)≤OPT X Y p q := by
  obtain ⟨n,s,hs⟩ := lemmaL_per_key (X:=X) (Y:=Y) q hX hm
  have he : success X Y p s=u q (Fintype.card Y) := by
    simp only [success,hs,← sum_mul,p.total,one_mul]
  rw [← he]
  exact success_le_OPT p s

end MacExact
