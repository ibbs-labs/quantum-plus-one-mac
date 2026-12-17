module

public import Proofs.AttackLibrary.AttackFourier.Representation

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

theorem weight_mul_le {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ φ : CharacterFamily X Y) : charWeight (ψ*φ) ≤ charWeight ψ + charWeight φ := by
  have hs : support (ψ*φ) ⊆ support ψ ∪ support φ := by
    intro x hx
    by_cases hψ : ψ x=1
    · have hφ : φ x ≠ 1 := by
        intro hφ
        simpa [support,Pi.mul_apply,hψ,hφ] using hx
      exact Finset.mem_union_right _ (by simp [support,hφ])
    · exact Finset.mem_union_left _ (by simp [support,hψ])
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem weight_inv {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) : charWeight ψ⁻¹ = charWeight ψ := by
  unfold charWeight
  congr 1
  ext x
  simp [support]

theorem eval_mul {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ φ : CharacterFamily X Y) (F : X → Y) : eval (ψ*φ) F = eval ψ F * eval φ F := by
  simp [eval,AddChar.mul_apply,Finset.prod_mul_distrib]

theorem eval_inv {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) (F : X → Y) : eval ψ⁻¹ F = star (eval ψ F) := by
  simp only [eval,Pi.inv_apply,AddChar.inv_apply,AddChar.map_neg_eq_inv,Finset.prod_inv_distrib]
  exact RCLike.inv_eq_conj (eval_norm ψ F)

theorem eval_mem {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (q : ℕ) (ψ : CharacterFamily X Y) (hw : charWeight ψ ≤ q) : eval ψ ∈ Vq q := by
  exact Submodule.subset_span ⟨ψ,hw,rfl⟩

theorem character_sum_mem {X Y I : Type*} [Fintype X] [Fintype I] [AddCommGroup Y]
    (q : ℕ) (c : I → ℂ) (ψ : I → CharacterFamily X Y) (hw : ∀ i, charWeight (ψ i) ≤ q) :
    (fun F => ∑ i, c i*eval (ψ i) F) ∈ Vq q := by
  have h : (∑ i, c i • eval (ψ i)) ∈ Vq q :=
    Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (eval_mem q (ψ i) (hw i)))
  convert h using 1
  funext F
  simp

theorem degree_mul {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (a b : ℕ) (g h : (X → Y) → ℂ) (hg : g ∈ Vq a) (hh : h ∈ Vq b) :
    (fun F => g F*h F) ∈ Vq (a+b) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨ψ,hw,rfl⟩ := hg
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨φ,hv,rfl⟩ := hh
      have hm := eval_mem (a+b) (ψ*φ) ((weight_mul_le ψ φ).trans (Nat.add_le_add hw hv))
      convert hm using 1
      funext F
      exact (eval_mul ψ φ F).symm
    | zero =>
      simp only [Pi.zero_apply,mul_zero]
      exact Submodule.zero_mem (Vq (X:=X) (Y:=Y) (a+b))
    | add g h hg hh ig ih =>
      simpa only [Pi.add_apply,mul_add] using! Submodule.add_mem (Vq (a+b)) ig ih
    | smul c g hg ih =>
      convert Submodule.smul_mem (Vq (a+b)) c ih using 1
      funext F
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
  | zero =>
    simp only [Pi.zero_apply,zero_mul]
    exact Submodule.zero_mem (Vq (X:=X) (Y:=Y) (a+b))
  | add g h hg hh ig ih =>
    simpa only [Pi.add_apply,add_mul] using! Submodule.add_mem (Vq (a+b)) ig ih
  | smul c g hg ih =>
    convert Submodule.smul_mem (Vq (a+b)) c ih using 1
    funext F
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem degree_star {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (g : (X → Y) → ℂ) (hg : g ∈ Vq q) : (fun F => star (g F)) ∈ Vq q := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨ψ,hw,rfl⟩ := hg
    have hm := eval_mem q ψ⁻¹ (by rw [weight_inv]; exact hw)
    convert hm using 1
    funext F
    exact (eval_inv ψ F).symm
  | zero =>
    simp only [Pi.zero_apply,star_zero]
    exact Submodule.zero_mem (Vq (X:=X) (Y:=Y) q)
  | add g h hg hh ig ih =>
    simpa only [Pi.add_apply,star_add] using! Submodule.add_mem (Vq q) ig ih
  | smul c g hg ih =>
    convert Submodule.smul_mem (Vq q) (star c) ih using 1
    funext F
    simp [star_mul,mul_comm]

def coordinateChar {X Y : Type*} [AddCommGroup Y] (x : X) (χ : AddChar Y ℂ) : CharacterFamily X Y :=
  fun i => if i=x then χ else 1

theorem coordinate_weight {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (x : X) (χ : AddChar Y ℂ) : charWeight (coordinateChar x χ) ≤ 1 := by
  have hs : support (coordinateChar x χ) ⊆ {x} := by
    intro i hi
    by_contra hn
    have hne : i ≠ x := by simpa using hn
    simpa [support,coordinateChar,hne] using hi
  simpa [charWeight] using Finset.card_le_card hs

theorem coordinate_eval {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (x : X) (χ : AddChar Y ℂ) (F : X → Y) : eval (coordinateChar x χ) F = χ (F x) := by
  unfold eval
  rw [Finset.prod_eq_single x]
  · simp [coordinateChar]
  · intro i hi hne
    simp [coordinateChar,hne]
  · intro hn
    exact False.elim (hn (Finset.mem_univ x))

def coordinateIndicator {X Y : Type*} (x : X) (y : Y) (F : X → Y) : ℂ := if F x=y then 1 else 0

theorem coordinate_indicator_mem {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (x : X) (y : Y) : coordinateIndicator x y ∈ Vq 1 := by
  let c : AddChar Y ℂ → ℂ := fun χ => (Fintype.card Y:ℂ)⁻¹ * χ (-y)
  have hm := character_sum_mem 1 c (coordinateChar x) (coordinate_weight x)
  have he (F : X → Y) : (∑ χ, c χ * eval (coordinateChar x χ) F) = coordinateIndicator x y F := by
    simp only [c,coordinate_eval,mul_assoc]
    rw [← Finset.mul_sum]
    have hs : (∑ χ : AddChar Y ℂ, χ (-y)*χ (F x)) = ∑ χ : AddChar Y ℂ, χ (F x-y) := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [← AddChar.map_add_eq_mul]
      congr 1
      abel
    rw [hs,AddChar.sum_apply_eq_ite]
    by_cases h : F x=y
    · simp [coordinateIndicator,h,Fintype.card_ne_zero]
    · simp [coordinateIndicator,h,sub_ne_zero.mpr h]
  convert hm using 1
  funext F
  exact (he F).symm

theorem event_square_mem {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (B : (X → Y) → ℂ) (hB : B ∈ Vq q) (x : X) (y : Y) :
    (fun F => ((if F x=y then ‖B F‖^2 else 0 : ℝ):ℂ)) ∈ Vq (2*q+1) := by
  have hb := degree_mul q q (fun F => star (B F)) B (degree_star q B hB) hB
  have hp := degree_mul 1 (q+q) (coordinateIndicator x y) (fun F => star (B F)*B F)
    (coordinate_indicator_mem x y) hb
  have hi : 1+(q+q)=2*q+1 := by omega
  rw [hi] at hp
  convert hp using 1
  funext F
  by_cases h : F x=y
  · simp only [coordinateIndicator,if_pos h,one_mul]
    exact (squared_norm (B F)).symm
  · simp only [coordinateIndicator,if_neg h,Complex.ofReal_zero,zero_mul]

end AttackFourier
