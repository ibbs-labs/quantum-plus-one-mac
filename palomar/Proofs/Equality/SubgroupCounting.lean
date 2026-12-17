module

public import Bridges.Equality.CharacterBlocks

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeD
variable {Y : Type} [Fintype Y] [AddCommGroup Y]

theorem short_in_block (S : Finset (Fin 3)) (hS : S.card=2)
    (χ : AddChar (BlockCounting.zeroSum (I:=Fin 3) (Y:=Y)) ℂ) :
    MacSubgroup.InBlock _ S 1 χ := by
  intro c hc
  have hz : c = 0 := by
    apply BlockCounting.two_coordinates_determine S hS
    simpa using hc
  simp [hz]

def shortBlockMap (S : Finset (Fin 3)) (hS : S.card=2) (ψ : MacBounds.LowCharacter (Fin 3) Y 1) :
    {χ // χ ∈ MacSubgroup.blockReach (BlockCounting.zeroSum (I:=Fin 3) (Y:=Y)) 1 S 1} :=
  ⟨MacSubgroup.restrictedCharacter _ ψ.val, by
    simp only [MacSubgroup.blockReach, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨short_in_block S hS _, ⟨ψ.val,ψ.property,rfl⟩⟩⟩

theorem shortBlockMap_bijective (S : Finset (Fin 3)) (hS : S.card=2) (hY : 2 ≤ Fintype.card Y) :
    Function.Bijective (shortBlockMap (Y:=Y) S hS) := by
  constructor
  · intro ψ φ h
    exact BlockCounting.low_restriction_injective _ 1 (BlockCounting.zeroSum_exact 1 hY).1 (congrArg Subtype.val h)
  · intro χ
    have h := χ.property
    simp only [MacSubgroup.blockReach, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨ψ,hψ,he⟩ := h.2
    refine ⟨⟨ψ,hψ⟩,?_⟩
    apply Subtype.ext
    exact he

theorem short_block_card (S : Finset (Fin 3)) (hS : S.card=2) (hY : 2 ≤ Fintype.card Y) :
    (MacSubgroup.blockReach (BlockCounting.zeroSum (I:=Fin 3) (Y:=Y)) 1 S 1).card =
      Fintype.card (MacBounds.LowCharacter (Fin 3) Y 1) := by
  have h := Fintype.card_congr (Equiv.ofBijective (shortBlockMap (Y:=Y) S hS) (shortBlockMap_bijective S hS hY))
  simpa only [Fintype.card_coe] using h.symm

theorem short_count (S : Finset (Fin 3)) (hS : S.card=2) (hY : 2 ≤ Fintype.card Y) :
    ((MacSubgroup.blockReach (BlockCounting.zeroSum (I:=Fin 3) (Y:=Y)) 1 S 1).card:ℚ) =
      3 * (Fintype.card Y:ℚ) - 2 := by
  rw [short_block_card S hS hY]
  have h := MacBounds.low_character_count (I:=Fin 3) (Y:=Y) 1
  norm_num [Finset.sum_range_succ] at h
  have hh : (Fintype.card (MacBounds.LowCharacter (Fin 3) Y 1):ℚ) =
      1 + 3 * ((Fintype.card Y:ℚ)-1) := by
    convert h using 2
    rw [BlockCounting.card_as_nat, BlockCounting.card_as_nat]
  rw [hh]
  ring
end BridgeD
