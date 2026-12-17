module

public import Proofs.MAC.SigningBudget
public import Proofs.MAC.InterleavedPotential

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Coordinate
open Fourier Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def average (b : X) (f : (X → Y) → ℂ) (F : X → Y) : ℂ :=
  (Fintype.card Y : ℂ)⁻¹ * ∑ y, f (Function.update F b y)

theorem eval_update (ψ : CharacterFamily X Y) (b : X) (F : X → Y) (y : Y) :
    eval ψ (Function.update F b y) = ψ b y * ∏ x ∈ Finset.univ.erase b, ψ x (F x) := by
  unfold eval
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]

theorem average_character (b : X) (ψ : CharacterFamily X Y) :
    average b (eval ψ) = if ψ b=1 then eval ψ else 0 := by
  funext F
  unfold average
  simp_rw [eval_update]
  rw [← Finset.sum_mul]
  by_cases h : ψ b=1
  · rw [AddChar.sum_eq_card_of_eq_one h]
    simp only [h,if_true]
    rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Y)),one_mul]
    have hh := eval_update ψ b F (F b)
    simpa [Function.update_eq_self,h] using hh.symm
  · rw [AddChar.sum_eq_zero_of_ne_one h]
    simp [h]

theorem average_sum {I : Type} [Fintype I] (b : X) (f : I → (X → Y) → ℂ) :
    average b (fun F => ∑ i,f i F) = fun F => ∑ i, average b (f i) F := by
  funext F
  unfold average
  rw [Finset.sum_comm,Finset.mul_sum]

theorem average_mul_const (b : X) (f : (X → Y) → ℂ) (c : ℂ) :
    average b (fun F => f F*c) = fun F => average b f F*c := by
  funext F
  simp [average,← Finset.sum_mul,mul_assoc]

theorem containing_is_centered (q : ℕ) (p : (X → Y) → ℝ)
    (hp : probability p) (hk : KWise (2*q) p) (b : X)
    (f : (X → Y) → ℂ) (hf : f∈Vq q) :
    project q p (containingSet q b) f = fun F => f F-average b f F := by
  obtain ⟨c,rfl⟩ := represented q f hf
  rw [project_expand q p hp hk]
  funext F
  unfold expand mask
  have he : expand q c = fun G => ∑ ψ, c ψ * eval ψ.val G := by
    funext G
    rw [expand]
  rw [he, average_sum]
  have hc (c : ℂ) (g : (X → Y) → ℂ) : average b (fun F => c*g F) = fun F => c*average b g F := by
    simpa only [mul_comm] using average_mul_const b g c
  simp_rw [hc,average_character]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ψ _
  by_cases h : ψ.val b=1 <;> simp [containingSet,h,Pi.zero_apply]

end MAC.Coordinate
