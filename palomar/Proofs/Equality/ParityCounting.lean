module

public import Bridges.Equality.Independence
public import Proofs.MacExact.Lower

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeC
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem full_in_block (χ : AddChar (⊤ : AddSubgroup (X → Y)) ℂ) :
    MacSubgroup.InBlock ⊤ Finset.univ 1 χ := by
  intro c hc
  have hz : c = 0 := by
    apply Subtype.ext
    funext x
    exact congrFun hc ⟨x,Finset.mem_univ x⟩
  simp [hz]

theorem full_restriction_injective :
    Function.Injective (MacSubgroup.restrictedCharacter (⊤ : AddSubgroup (X → Y))) := by
  intro ψ φ h
  apply MacBounds.globalChar_injective
  ext F
  exact congrArg (fun χ => χ ⟨F, by trivial⟩) h

def fullBlockMap (q : ℕ) (ψ : MacBounds.LowCharacter X Y q) :
    {χ // χ ∈ MacSubgroup.blockReach (⊤ : AddSubgroup (X → Y)) q Finset.univ 1} :=
  ⟨MacSubgroup.restrictedCharacter ⊤ ψ.val, by
    simp only [MacSubgroup.blockReach, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨full_in_block _, ⟨ψ.val,ψ.property,rfl⟩⟩⟩

theorem fullBlockMap_bijective (q : ℕ) : Function.Bijective (fullBlockMap (X:=X) (Y:=Y) q) := by
  constructor
  · intro ψ φ h
    apply Subtype.ext
    exact full_restriction_injective (congrArg Subtype.val h)
  · intro χ
    have h := χ.property
    simp only [MacSubgroup.blockReach, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨ψ,hψ,he⟩ := h.2
    refine ⟨⟨ψ,hψ⟩,?_⟩
    apply Subtype.ext
    exact he

theorem full_block_card (q : ℕ) :
    (MacSubgroup.blockReach (⊤ : AddSubgroup (X → Y)) q Finset.univ 1).card =
      Fintype.card (MacBounds.LowCharacter X Y q) := by
  have h := Fintype.card_congr (Equiv.ofBijective (fullBlockMap (X:=X) (Y:=Y) q) (fullBlockMap_bijective q))
  simpa only [Fintype.card_coe] using h.symm

theorem low_card_nat (q : ℕ) :
    Fintype.card (MacBounds.LowCharacter (Fin (q+1)) Y q) =
      Fintype.card Y ^ (q+1) - (Fintype.card Y - 1) ^ (q+1) := by
  have h := MacExact.low_count (Y:=Y) q
  have hm : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.mpr inferInstance
  have hs : (Fintype.card Y-1)^(q+1) ≤ Fintype.card Y^(q+1) := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  apply (Nat.cast_inj (R:=ℚ)).mp
  rw [Nat.cast_sub hs, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hm]
  simpa only [MacBounds.count, Nat.cast_one] using h
end BridgeC
