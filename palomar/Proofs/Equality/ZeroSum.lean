module

public import Proofs.Equality.StrictBound
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open MacBounds MacSubgroup MacCircuit
variable {I Y : Type} [Fintype I] [Fintype Y] [AddCommGroup Y]

abbrev codeOpt (C : AddSubgroup (I → Y)) (a : I → Y) (q : ℕ) : ℝ :=
  OPT I Y (cosetDistribution C a) q

theorem codeOpt_bounds (C : AddSubgroup (I → Y)) (a : I → Y) (q : ℕ) :
    0 ≤ codeOpt C a q ∧ codeOpt C a q ≤ 1 := OPT_bounds _ q

def zeroSum : AddSubgroup (I → Y) where
  carrier := {F | ∑ i, F i=0}
  zero_mem' := by simp
  add_mem' := by
    intro F G hF hG
    simp only [Set.mem_setOf_eq] at hF hG ⊢
    simp only [Pi.add_apply,Finset.sum_add_distrib,hF,hG,zero_add]
  neg_mem' := by
    intro F hF
    simp only [Set.mem_setOf_eq] at hF ⊢
    simp only [Pi.neg_apply,Finset.sum_neg_distrib,hF,neg_zero]

theorem character_sum (χ : AddChar Y ℂ) (F : I → Y) (s : Finset I) :
    χ (∑ i ∈ s,F i) = ∏ i ∈ s,χ (F i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,AddChar.map_add_eq_mul,ih]

theorem zeroSum_annihilator (δ : CharacterFamily I Y) :
    annihilates (zeroSum (I:=I) (Y:=Y)) δ ↔ ∀ i j, δ i=δ j := by
  constructor
  · intro ha i j
    apply AddChar.ext
    intro y
    let c : zeroSum (I:=I) (Y:=Y) := ⟨Pi.single i y-Pi.single j y, by
      change (∑ a, ((Pi.single i y : I → Y)-(Pi.single j y : I → Y)) a)=0
      simp [Finset.sum_sub_distrib]⟩
    have he := ha c
    change globalChar δ (Pi.single i y-Pi.single j y)=1 at he
    rw [AddChar.map_sub_eq_div] at he
    change eval δ (Pi.single i y)/eval δ (Pi.single j y)=1 at he
    rw [eval_single,eval_single] at he
    exact (div_eq_one_iff_eq ((δ j).val_isUnit y).ne_zero).mp he
  · intro h c
    by_cases hn : Nonempty I
    · let i : I := Classical.choice hn
      have he : eval δ c.val = eval (fun _ : I => δ i) c.val := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [h j i]
      rw [he]
      change (∏ j, δ i (c.val j))=1
      rw [← character_sum]
      have hz : (∑ j, c.val j)=0 := c.property
      simp [hz]
    · haveI : IsEmpty I := not_nonempty_iff.mp hn
      simp [eval]

theorem constant_weight (χ : AddChar Y ℂ) (hχ : χ ≠ 1) :
    charWeight (fun _ : I => χ) = Fintype.card I := by
  simp [charWeight,support,hχ]

theorem zeroSum_exact (q : ℕ) (hm : 2 ≤ Fintype.card Y) :
    KWise (2*q) (cosetMass (zeroSum (I:=Fin (2*q+1)) (Y:=Y)) 0) ∧
    ¬ KWise (2*q+1) (cosetMass (zeroSum (I:=Fin (2*q+1)) (Y:=Y)) 0) := by
  let C := zeroSum (I:=Fin (2*q+1)) (Y:=Y)
  have hi : (0:ℕ)<2*q+1 := by omega
  let i : Fin (2*q+1) := ⟨0,hi⟩
  constructor
  · apply dual_distance_reverse
    intro δ ha hne
    have hd := (zeroSum_annihilator δ).mp ha
    have he : δ=(fun _ => δ i) := funext (fun j => hd j i)
    have hχ : δ i ≠ 1 := by
      intro hh
      apply hne
      rw [he,hh]
      rfl
    rw [he,constant_weight _ hχ,Fintype.card_fin]
  · intro h
    haveI : Nontrivial (AddChar Y ℂ) := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [character_count]
      omega)
    obtain ⟨χ,hχ⟩ := exists_ne (1:AddChar Y ℂ)
    have ha : annihilates C (fun _ => χ) := (zeroSum_annihilator _).mpr (by intros; rfl)
    have hne : (fun _ : Fin (2*q+1) => χ) ≠ 1 := by
      intro he
      exact hχ (congrFun he i)
    have hh := dual_distance_forward C (2*q+1) h _ ha hne
    rw [constant_weight _ hχ,Fintype.card_fin] at hh
    omega

theorem even_parity_optimum (q : ℕ) (hq : 1 ≤ q) :
    KWise (2*q) (cosetMass (zeroSum (I:=Fin (2*q+1)) (Y:=ZMod 2)) 0) ∧
    ¬ KWise (2*q+1) (cosetMass (zeroSum (I:=Fin (2*q+1)) (Y:=ZMod 2)) 0) ∧
    codeOpt (zeroSum (I:=Fin (2*q+1)) (Y:=ZMod 2)) 0 q=1 := by
  have hm : 2 ≤ Fintype.card (ZMod 2) := by norm_num
  obtain ⟨h,hn⟩ := zeroSum_exact (Y:=ZMod 2) q hm
  refine ⟨h,hn,le_antisymm (codeOpt_bounds _ 0 q).2 ?_⟩
  obtain ⟨δ,S,ha,hw,hsub,hS,hA,hbound⟩ := strict_bound _ q hq hm h hn
  have hl := (hbound 0).1
  rw [Nat.cast_add,ball_count_cast q _ (by omega)] at hl
  have hm2 : Fintype.card (ZMod 2)=2 := by simp
  simp only [hm2,Nat.cast_ofNat] at hl
  have hp : (0:ℝ)<(2:ℝ)^(q+1) := by positivity
  have hnum := (Nat.cast_le (α:=ℝ)).mpr hA
  simp only [Nat.cast_one] at hnum
  have he : (count q 2:ℝ)=(2:ℝ)^(q+1)-1 := by norm_num [count]
  rw [he] at hl
  apply le_trans _ hl
  apply (le_div_iff₀ hp).mpr
  linarith

end BlockCounting
