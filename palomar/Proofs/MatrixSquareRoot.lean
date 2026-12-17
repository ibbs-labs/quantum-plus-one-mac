module

public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open scoped ComplexOrder
open Unitary Matrix
namespace MacProofs
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}

/-- The positive square root, obtained by taking square roots of the eigenvalues. -/
noncomputable def psdSqrt (hA : A.PosSemidef) : Matrix n n 𝕜 :=
  hA.1.eigenvectorUnitary.1 * diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hA.1.eigenvalues) *
  (star hA.1.eigenvectorUnitary : Matrix n n 𝕜)

theorem psdSqrt_posSemidef (hA : A.PosSemidef) : (psdSqrt hA).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply posSemidef_diagonal_iff.mpr
  intro i
  rw [Function.comp_apply, RCLike.nonneg_iff]
  simp only [RCLike.ofReal_re, RCLike.ofReal_im, and_true, Function.comp_apply, Real.sqrt_nonneg]

theorem psdSqrt_mul_self (hA : A.PosSemidef) : psdSqrt hA * psdSqrt hA = A := by
  let D := diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hA.1.eigenvalues : n → 𝕜)
  let U := conjStarAlgAut 𝕜 _ hA.1.eigenvectorUnitary
  change U D * U D = A
  rw [← map_mul, hA.1.spectral_theorem]
  apply congrArg U
  unfold D
  rw [diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  simp only [Function.comp_apply, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]

end MacProofs
