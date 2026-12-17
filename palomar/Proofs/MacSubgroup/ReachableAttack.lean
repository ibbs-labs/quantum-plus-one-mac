module

public import Proofs.MacSubgroup.BlockAttack
public import Proofs.MacSubgroup.CharacterBlocks
public import Proofs.MacExact.Lower

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MacSubgroup
open MacBounds MacCircuit
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem reachable_character_strategy (C : AddSubgroup (X → Y)) (q : ℕ) (S : Finset X)
    (hS : S.card=q+1) (h : KWise (q+1) (cosetMass C 0)) (ξ : AddChar C ℂ)
    (hn : 0 < (blockReach C q S ξ).card) (a : X → Y) :
    ∃ n : ℕ, ∃ A : Strategy X Y q n,
      success X Y (cosetDistribution C a) A =
        ((blockReach C q S ξ).card:ℝ)/(Fintype.card Y:ℝ)^(q+1) := by
  classical
  let I := ↥(blockReach C q S ξ)
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let χ (b : Fin n) : AddChar C ℂ := (e b).val
  have hχ : Function.Injective χ := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have hm (b : Fin n) : InBlock C S ξ (χ b) ∧ Reachable C q (χ b) :=
    (Finset.mem_filter.mp (e b).property).2
  have hs := restriction_onto C (q+1) S (le_of_eq hS) h
  choose β hβ using fun b => (block_factor C S hs ξ (χ b)).mp (hm b).1
  choose ψ hw hψ using fun b => (hm b).2
  have hβinj : Function.Injective β := by
    intro i j hij
    apply hχ
    rw [← hβ i,← hβ j,hij]
  let d : Fin (q+1) ≃ ↥S := Fintype.equivOfCardEq (by simp [hS])
  let s : Fin (q+1) ↪ X := d.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let β' (b : Fin n) : CharacterFamily (Fin (q+1)) Y := fun j => β b (d j)
  have hβ' : Function.Injective β' := by
    intro i j hij
    apply hβinj
    funext x
    obtain ⟨k,rfl⟩ := d.surjective x
    exact congrArg (fun v : CharacterFamily (Fin (q+1)) Y => v k) hij
  have heval (b : Fin n) (F : X → Y) : eval (β' b) (F ∘ s)=eval (β b) (restrict S F) := by
    exact Fintype.prod_equiv d _ _ (fun j => rfl)
  have hrep (c : C) (b : Fin n) : eval (ψ b) c.val = ξ c * eval (β' b) (c.val ∘ s) := by
    rw [heval]
    have hh := congrArg (fun z : AddChar C ℂ => z c) ((hψ b).trans (hβ b).symm)
    exact hh
  have hn' : 0<n := by simpa only [n,I,Fintype.card_coe] using hn
  obtain ⟨A,hA⟩ := block_attack_representatives C hn' s ξ β' hβ' ψ hw hrep
  refine ⟨n,shiftStrategy a A,?_⟩
  rw [coset_success_transport,hA]
  simp only [n,I,Fintype.card_coe]

theorem reachable_character_attack (C : AddSubgroup (X → Y)) (q : ℕ) (S : Finset X)
    (hS : S.card=q+1) (h : KWise (q+1) (cosetMass C 0)) (ξ : AddChar C ℂ) (a : X → Y) :
    ((blockReach C q S ξ).card:ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤
      OPT X Y (cosetDistribution C a) q := by
  by_cases hn : 0 < (blockReach C q S ξ).card
  · obtain ⟨n,A,hA⟩ := reachable_character_strategy C q S hS h ξ hn a
    rw [← hA]
    exact success_le_OPT _ _
  · have hz : (blockReach C q S ξ).card=0 := by omega
    simpa only [hz,Nat.cast_zero,zero_div] using (OPT_bounds (cosetDistribution C a) q).1

theorem reachable_character_strategy_at_least (C : AddSubgroup (X → Y)) (q : ℕ) (S : Finset X)
    (hS : S.card=q+1) (hm : 2≤Fintype.card Y) (h : KWise (q+1) (cosetMass C 0))
    (ξ : AddChar C ℂ) (a : X → Y) :
    ∃ n : ℕ, ∃ A : Strategy X Y q n,
      ((blockReach C q S ξ).card:ℝ)/(Fintype.card Y:ℝ)^(q+1) ≤
        success X Y (cosetDistribution C a) A := by
  by_cases hn : 0 < (blockReach C q S ξ).card
  · obtain ⟨n,A,hA⟩ := reachable_character_strategy C q S hS h ξ hn a
    exact ⟨n,A,le_of_eq hA.symm⟩
  · have hz : (blockReach C q S ξ).card=0 := by omega
    have hX : q+1≤Fintype.card X := hS.symm.le.trans (Finset.card_le_univ S)
    obtain ⟨n,A,_⟩ := MacExact.lemmaL_per_key (Y:=Y) q hX hm
    refine ⟨n,A,?_⟩
    simpa only [hz,Nat.cast_zero,zero_div] using success_nonneg (cosetDistribution C a) A

end MacSubgroup
