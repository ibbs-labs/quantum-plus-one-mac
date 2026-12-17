module

public import Proofs.Equality.ZeroSum

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open MacBounds MacSubgroup MacCircuit
variable {I Y : Type} [Fintype I] [Fintype Y] [AddCommGroup Y]

theorem zeroSum_projection_lower (q : ℕ) (hq : 1 ≤ q) (hI : Fintype.card I=2*q+1)
    (S : Finset I) (hS : S.card=q+1) :
    Fintype.card Y-1 ≤ (projectionLevel (zeroSum (Y:=Y)) S q).card := by
  have hx : ∃ x : I, x ∉ S := by
    by_contra hn
    push_neg at hn
    have he : S=Finset.univ := Finset.eq_univ_of_forall hn
    have hc := congrArg Finset.card he
    simp only [Finset.card_univ,hI] at hc
    omega
  obtain ⟨x,hx⟩ := hx
  let f : {χ : AddChar Y ℂ // χ ≠ 1} →
      {u // u ∈ projectionLevel (zeroSum (Y:=Y)) S q} := fun χ =>
    ⟨outside S (fun _ => χ.val), by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, (fun _ => χ.val),
          (zeroSum_annihilator _).mpr (by intros; rfl),rfl⟩
      · have hs : S ⊆ support (fun _ : I => χ.val) := by
          intro a ha
          simp [support,χ.property]
        rw [outside_weight S _ hs,constant_weight _ χ.property,hI,hS]
        omega⟩
  have hi : Function.Injective f := by
    intro χ ψ he
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val he) ⟨x,hx⟩
  have hh := Fintype.card_le_of_injective f hi
  have hc : Fintype.card {χ : AddChar Y ℂ // χ ≠ 1}=Fintype.card Y-1 := by
    simpa [character_count] using Fintype.card_subtype_compl (fun χ : AddChar Y ℂ => χ=1)
  simpa only [hc,Fintype.card_coe] using hh

theorem zeroSum_optimum_lower (q : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ Fintype.card Y)
    (a : Fin (2*q+1) → Y) :
    KWise (2*q) (cosetMass (zeroSum (I:=Fin (2*q+1)) (Y:=Y)) 0) ∧
    ¬ KWise (2*q+1) (cosetMass (zeroSum (I:=Fin (2*q+1)) (Y:=Y)) 0) ∧
    u q (Fintype.card Y) + ((Fintype.card Y:ℝ)-1)/(Fintype.card Y:ℝ)^(q+1) ≤
      codeOpt (zeroSum (I:=Fin (2*q+1)) (Y:=Y)) a q := by
  obtain ⟨h,hn⟩ := zeroSum_exact (Y:=Y) q hm
  refine ⟨h,hn,?_⟩
  have hc : q+1 ≤ (Finset.univ : Finset (Fin (2*q+1))).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,hsub,hS⟩ := Finset.exists_subset_card_eq hc
  have hl := subgroup_attack_lower (zeroSum (Y:=Y)) q hq h S hS a
  have hA := zeroSum_projection_lower (Y:=Y) q hq (by simp) S hS
  have hAr := (Nat.cast_le (α:=ℝ)).mpr hA
  rw [Nat.cast_sub (show 1 ≤ Fintype.card Y by omega),Nat.cast_one] at hAr
  rw [Nat.cast_add,ball_count_cast q _ (by omega)] at hl
  rw [u_eq_count q _ hm,← add_div]
  exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans hl

end BlockCounting
