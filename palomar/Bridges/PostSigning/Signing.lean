module

public import Proofs.PostSigning.Bounds
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2

def matrixIsometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hl : U.conjTranspose * U = 1)
    (hr : U * U.conjTranspose = 1) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  let f := Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)
  let u : unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    ⟨f U, Unitary.map_mem f (Unitary.mem_iff.mpr ⟨hl,hr⟩)⟩
  Unitary.linearIsometryEquiv u

theorem matrixIsometry_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hl : U.conjTranspose * U = 1)
    (hr : U * U.conjTranspose = 1) (v : EuclideanSpace ℂ ι) (i : ι) :
    matrixIsometry U hl hr v i = (U *ᵥ (fun j => v j)) i := by
  rfl

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem matrixIsometry_matrix {n : ℕ}
    (U : Matrix (MAC.Signing.Register X Y n) (MAC.Signing.Register X Y n) ℂ)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    MAC.Signing.unitaryMatrix X Y (matrixIsometry U hl hr) = U := by
  ext i j
  simp [MAC.Signing.unitaryMatrix,matrixIsometry_apply,Matrix.mulVec,dotProduct,
    PiLp.single_apply]

theorem signing_register_nonempty {q n : ℕ} (S : ChallengeMAC2.Signing X Y q n) :
    Nonempty (ChallengeMAC2.Register X Y n) := by
  cases isEmpty_or_nonempty (ChallengeMAC2.Register X Y n) with
  | inl h =>
      have ht := S.trace_one
      simp only [Matrix.trace,Finset.univ_eq_empty,Finset.sum_empty] at ht
      exact False.elim (zero_ne_one ht)
  | inr h => exact h

def signingModel {q n : ℕ} (S : ChallengeMAC2.Signing X Y q n) :
    MAC.Signing.Strategy X Y q n :=
  let j := Classical.choice (signing_register_nonempty S)
  let o : MAC.Signing.Output X Y q := fun _ => (j.1,j.2.1)
  { initial := ⟨S.initial,S.positive,S.trace_one⟩
    gates := fun i => matrixIsometry (S.unitary i) (S.left_unitary i) (S.right_unitary i)
    measurement := fun a => if a=o then 1 else 0
    measurement_positive := by
      intro a
      split_ifs
      · exact Matrix.PosSemidef.one
      · exact Matrix.PosSemidef.zero
    measurement_complete := by simp }

theorem signingModel_initial {q n : ℕ} (S : ChallengeMAC2.Signing X Y q n) :
    (signingModel S).initial.matrix = S.initial := rfl

theorem signingModel_gates {q n : ℕ} (S : ChallengeMAC2.Signing X Y q n) (i : Fin (q+1)) :
    (signingModel S).gates i = matrixIsometry (S.unitary i) (S.left_unitary i) (S.right_unitary i) := rfl

theorem oracle_matrix {n : ℕ} (F : X → Y) :
    MAC.Signing.unitaryMatrix X Y (MAC.Signing.oracle X Y n F) =
      ChallengeMAC2.oracle X Y n F := by
  ext i j
  simp only [MAC.Signing.unitaryMatrix,MAC.Signing.oracle,
    LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft'_apply,PiLp.single_apply,
    Equiv.symm_apply_eq]
  simp only [ChallengeMAC2.oracle,MAC.Signing.oraclePermutation,Prod.mk.injEq]
  change (if i = (j.1,j.2.1+F j.1,j.2.2) then (1:ℂ) else 0) = _
  simp only [Prod.ext_iff]

theorem signing_state_eq {q n : ℕ} (S : ChallengeMAC2.Signing X Y q n)
    (F : X → Y) (k : ℕ) (hk : k ≤ q) :
    MAC.Signing.runState X Y (signingModel S) F k hk =
      ChallengeMAC2.signingState X Y S F k hk := by
  induction k with
  | zero =>
      simp only [MAC.Signing.runState,MAC.Signing.conjugate,signingModel_initial,signingModel_gates,
        matrixIsometry_matrix,ChallengeMAC2.signingState]
  | succ k ih =>
      simp only [MAC.Signing.runState,MAC.Signing.conjugate,signingModel_initial,signingModel_gates,
        matrixIsometry_matrix,oracle_matrix,ChallengeMAC2.signingState]
      rw [ih]
      simp only [Matrix.mul_assoc]

end BridgeMAC2
end
