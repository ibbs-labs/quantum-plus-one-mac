module

public import Proofs.MAC.OutputSubmission

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Measurement
variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq R]

abbrev dim (R : Type) [Fintype R] := Fintype.card (R × R)

def flatten (A : Matrix R R ℂ) : Fin (dim R) → ℂ := fun k =>
  let ij := (Fintype.equivFin (R × R)).symm k
  A ij.1 ij.2

def matrixOf (v : Fin (dim R) → ℂ) : Matrix R R ℂ := fun i j =>
  v (Fintype.equivFin (R × R) (i,j))

theorem flatten_matrix (A : Matrix R R ℂ) : matrixOf (flatten A) = A := by
  ext i j
  simp [flatten,matrixOf]

theorem matrix_flatten (v : Fin (dim R) → ℂ) : flatten (matrixOf v) = v := by
  funext k
  simp [flatten,matrixOf]

theorem energy_flatten (A : Matrix R R ℂ) :
    MAC.energy (flatten A) = (Matrix.trace (A*A.conjTranspose)).re := by
  unfold MAC.energy flatten
  calc
    _ = ∑ ij : R × R, Complex.normSq (A ij.1 ij.2) := by
      apply Fintype.sum_equiv (Fintype.equivFin (R × R)).symm
      intro k; rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,Signing.factor_trace]
      simp only [Complex.normSq_eq_norm_sq]

def leftAction (B : Matrix R R ℂ) : (Fin (dim R) → ℂ) →ₗ[ℂ] (Fin (dim R) → ℂ) where
  toFun v := flatten (B*matrixOf v)
  map_add' v w := by
    funext k
    simp [flatten,matrixOf,Matrix.mul_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext k
    simp [flatten,matrixOf,Matrix.mul_apply,Finset.mul_sum,mul_left_comm,mul_assoc]

theorem leftAction_flatten (B A : Matrix R R ℂ) : leftAction B (flatten A) = flatten (B*A) := by
  change flatten (B*matrixOf (flatten A)) = _
  rw [flatten_matrix]

theorem root_trace (M A : Matrix R R ℂ) (hM : M.PosSemidef) :
    MAC.energy (flatten (MacProofs.psdSqrt hM*A)) = (Matrix.trace (A*A.conjTranspose*M)).re := by
  rw [energy_flatten,Matrix.conjTranspose_mul,(MacProofs.psdSqrt_posSemidef hM).isHermitian]
  congr 1
  calc
    _ = Matrix.trace (MacProofs.psdSqrt hM * (A*A.conjTranspose*MacProofs.psdSqrt hM)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((A*A.conjTranspose*MacProofs.psdSqrt hM)*MacProofs.psdSqrt hM) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (A*A.conjTranspose*(MacProofs.psdSqrt hM*MacProofs.psdSqrt hM)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [MacProofs.psdSqrt_mul_self hM]

theorem measurement_complete (M : I → Matrix R R ℂ) (hpos : ∀ i, (M i).PosSemidef)
    (hcomplete : ∑ i, M i = 1) (v : Fin (dim R) → ℂ) :
    ∑ i, MAC.energy (leftAction (MacProofs.psdSqrt (hpos i)) v) = MAC.energy v := by
  rw [← matrix_flatten v]
  simp only [leftAction_flatten,root_trace]
  calc
    _ = (Matrix.trace (matrixOf v * (matrixOf v).conjTranspose * ∑ i, M i)).re := by
      rw [Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
    _ = _ := by rw [hcomplete,Matrix.mul_one,energy_flatten]

def instrument (M : I → Matrix R R ℂ) (hpos : ∀ i, (M i).PosSemidef)
    (hcomplete : ∑ i, M i = 1) : MAC.Instrument (dim R) where
  outcomes := Fintype.card I
  op k := leftAction (MacProofs.psdSqrt (hpos ((Fintype.equivFin I).symm k)))
  complete v := by
    calc
      _ = ∑ i : I, MAC.energy (leftAction (MacProofs.psdSqrt (hpos i)) v) := by
        apply Fintype.sum_equiv (Fintype.equivFin I).symm
        intro k; rfl
      _ = _ := measurement_complete M hpos hcomplete v

end MAC.Measurement
