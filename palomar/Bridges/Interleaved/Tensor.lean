module

public import Bridges.Interleaved.Signing
public import Bridges.Interleaved.Reverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def pureOn (v : α → ℂ) : Matrix α α ℂ := fun i j => v i * star (v j)

theorem pureOn_positive (v : α → ℂ) : (pureOn v).PosSemidef := by
  let A : Matrix α (Fin 1) ℂ := fun i _ => v i
  have h := Matrix.posSemidef_self_mul_conjTranspose A
  have he : A * A.conjTranspose = pureOn v := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    rfl
  exact he ▸ h

theorem pureOn_mul (K : Matrix β α ℂ) (v : α → ℂ) :
    K * pureOn v * K.conjTranspose = pureOn (K *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply,pureOn,Matrix.conjTranspose_apply,
    Matrix.mulVec,dotProduct,star_sum,StarMul.star_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pureOn_trace (v : α → ℂ) : Matrix.trace (pureOn v) = (∑ i, Complex.normSq (v i) : ℝ) := by
  simp only [Matrix.trace,pureOn,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem tensor_conj (U : Matrix α α ℂ) (V : Matrix β β ℂ) :
    (U ⊗ₖ V).conjTranspose = U.conjTranspose ⊗ₖ V.conjTranspose := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Matrix.conjTranspose_apply,StarMul.star_mul,mul_comm]

def tensorLift (e : γ ≃ α × β) (U : Matrix α α ℂ) : Matrix γ γ ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ e.symm (U ⊗ₖ (1 : Matrix β β ℂ))

theorem reindex_conj (e : α ≃ β) (U : Matrix α α ℂ) :
    (Matrix.reindexAlgEquiv ℂ ℂ e U).conjTranspose =
      Matrix.reindexAlgEquiv ℂ ℂ e U.conjTranspose := by
  rfl

theorem tensorLift_left (e : γ ≃ α × β) (U : Matrix α α ℂ)
    (h : U.conjTranspose * U = 1) : (tensorLift e U).conjTranspose * tensorLift e U = 1 := by
  unfold tensorLift
  rw [reindex_conj,←map_mul,tensor_conj,Matrix.conjTranspose_one,
    ←Matrix.mul_kronecker_mul,h,Matrix.one_mul,Matrix.one_kronecker_one,map_one]

theorem tensorLift_right (e : γ ≃ α × β) (U : Matrix α α ℂ)
    (h : U.conjTranspose * U = 1) : tensorLift e U * (tensorLift e U).conjTranspose = 1 :=
  mul_eq_one_comm.mp (tensorLift_left e U h)

theorem tensor_action (U : Matrix α α ℂ) (A : Matrix α β ℂ) (ij : α × β) :
    ((U ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ (fun x => A x.1 x.2)) ij = (U*A) ij.1 ij.2 := by
  rcases ij with ⟨i,j⟩
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,Matrix.mul_apply]

theorem tensorLift_action (e : γ ≃ α × β) (U : Matrix α α ℂ)
    (A : Matrix α β ℂ) (i : γ) :
    (tensorLift e U *ᵥ (fun j => A (e j).1 (e j).2)) i = (U*A) (e i).1 (e i).2 := by
  calc
    _ = ((U ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ (fun j => A j.1 j.2)) (e i) := by
      unfold Matrix.mulVec dotProduct
      apply Fintype.sum_equiv e
      intro j
      rfl
    _ = _ := tensor_action U A (e i)

def equivMatrix (e : α ≃ β) : Matrix β α ℂ := fun i j => if i=e j then 1 else 0

theorem equivMatrix_apply (e : α ≃ β) (v : α → ℂ) (i : β) :
    (equivMatrix e *ᵥ v) i = v (e.symm i) := by
  simp [equivMatrix,Matrix.mulVec,dotProduct,←Equiv.symm_apply_eq]

theorem equivMatrix_complete (e : α ≃ β) : (equivMatrix e).conjTranspose * equivMatrix e = 1 := by
  ext i j
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,equivMatrix,Matrix.one_apply,eq_comm]

end BridgeMAC3
end
