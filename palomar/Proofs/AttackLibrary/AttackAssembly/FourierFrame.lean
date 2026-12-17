module

public import Proofs.AttackLibrary.AttackAssembly.Memory
public import Proofs.AttackLibrary.AttackAssembly.Schedule

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix AttackSigning AttackFourier
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackAssembly

theorem queryScale_star (A : Type) [Fintype A] : star (queryScale A)=queryScale A := by
  simp [queryScale]

theorem queryScale_norm_sq (A : Type) [Fintype A] :
    ‖queryScale A‖^2=(Fintype.card A:ℝ)⁻¹ := by
  have h := congrArg norm (queryScale_sq A)
  simpa only [norm_pow,norm_inv,Complex.norm_natCast] using h

theorem uniform_memory_unit {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] (n : ℕ) (hn : 0<n) (x0 : X) :
    ‖memoryState (Y:=Y) x0 (fun _ : Fin n => queryScale (Fin n))‖=1 := by
  have hi : ⟪memoryState (Y:=Y) x0 (fun _ : Fin n => queryScale (Fin n)),
      memoryState (Y:=Y) x0 (fun _ : Fin n => queryScale (Fin n))⟫_ℂ=1 := by
    rw [memoryState_eq,block_inner,if_pos ⟨rfl,rfl⟩]
    simp only [queryScale_star,← pow_two,queryScale_sq,Fintype.card_fin,sum_const,
      card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hn))
  have hnrm : ‖memoryState (Y:=Y) x0 (fun _ : Fin n => queryScale (Fin n))‖^2=1 := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),hi]
    rfl
  nlinarith [norm_nonneg (memoryState (Y:=Y) x0 (fun _ : Fin n => queryScale (Fin n)))]

def frame {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [AddCommGroup Y] {n : ℕ}
    (β : Fin n → CharacterFamily I Y) (y : I → Y) (b : Fin n) : ℂ :=
  queryScale (I→Y) * eval (β b) y

theorem frame_complete {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [AddCommGroup Y] {n : ℕ}
    (β : Fin n → CharacterFamily I Y) (hβ : Function.Injective β) (b c : Fin n) :
    (∑ y, frame β y b * star (frame β y c))=if b=c then 1 else 0 := by
  classical
  have he (y : I→Y) : frame β y b * star (frame β y c)=
      (Fintype.card (I→Y):ℂ)⁻¹ * (star (eval (β c) y)*eval (β b) y) := by
    simp only [frame,StarMul.star_mul,queryScale_star]
    calc
      _ = queryScale (I→Y)^2*(star (eval (β c) y)*eval (β b) y) := by ring
      _ = _ := by rw [queryScale_sq]
  simp_rw [he]
  rw [← mul_sum]
  have hp := pair_uniform (β c) (β b)
  simp only [expectation,uniform,Complex.real_smul,one_div,Complex.ofReal_inv,
    Complex.ofReal_natCast] at hp
  rw [← mul_sum] at hp
  convert hp using 1
  · congr 5 <;> exact Subsingleton.elim _ _
  · simp [hβ.eq_iff,eq_comm]

theorem frame_success {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [AddCommGroup Y]
    {n : ℕ} (hn : 0<n) (β : Fin n → CharacterFamily I Y) (y : I → Y) :
    ‖∑ j, star (frame β y j) * (queryScale (Fin n)*eval (β j) y)‖^2 =
      (n:ℝ)/(Fintype.card (I→Y):ℝ) := by
  have he (j : Fin n) : star (frame β y j)*(queryScale (Fin n)*eval (β j) y)=
      queryScale (I→Y)*queryScale (Fin n) := by
    have hu : star (eval (β j) y)*eval (β j) y=1 := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj',eval_norm]
      norm_num
    simp only [frame,StarMul.star_mul,queryScale_star]
    calc
      _ = (queryScale (I→Y)*queryScale (Fin n))*(star (eval (β j) y)*eval (β j) y) := by ring
      _ = _ := by rw [hu,mul_one]
  simp_rw [he]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,norm_mul,
    Complex.norm_natCast,mul_pow,queryScale_norm_sq,Fintype.card_fin]
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp
  <;> ring

end AttackAssembly
