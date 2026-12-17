module

public import Proofs.AttackLibrary.AttackAssembly.Linear

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix AttackSigning
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackAssembly

theorem outer_mulVec {A B : Type} [Fintype A] [Fintype B]
    (K : Matrix B A ℂ) (v : A → ℂ) : outer (K*ᵥv)=K*outer v*Kᴴ := by
  ext i j
  simp only [outer,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.conjTranspose_apply,
    star_sum,StarMul.star_mul,Finset.sum_mul,Finset.mul_sum,Complex.star_def]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem conjugate_outer {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (v : Hilbert X Y n) :
    conjugate X Y U (outer (fun i => v i))=outer (fun i => U v i) := by
  rw [conjugate,← outer_mulVec]
  apply congrArg outer
  funext i
  exact (unitary_coordinates U v i).symm

theorem runState_pure {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] {q n : ℕ} (s : Strategy X Y q n) (v : Hilbert X Y n)
    (hv : s.initial.matrix=outer (fun i => v i)) (F : Key X Y) (k : ℕ) (hk : k≤q) :
    runState X Y s F k hk=outer (fun i => runVector s F v k hk i) := by
  induction k with
  | zero => simp only [runState,runVector,hv,conjugate_outer]
  | succ k ih =>
    simp only [runState,runVector]
    rw [ih (Nat.le_of_succ_le hk),conjugate_outer,conjugate_outer]

theorem trace_outer_product {A : Type} [Fintype A] (v w : H A) :
    (outer (fun i => v i)*outer (fun i => w i)).trace.re=‖⟪w,v⟫_ℂ‖^2 := by
  have he : (outer (fun i => v i)*outer (fun i => w i)).trace=
      ⟪w,v⟫_ℂ*star ⟪w,v⟫_ℂ := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,outer,
      EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
      star_sum,StarMul.star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [he]
  rw [Complex.star_def,Complex.mul_conj']
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

def pureDensity {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] {n : ℕ} (v : Hilbert X Y n) (hv : ‖v‖=1) : Density X Y n where
  matrix := outer (fun i => v i)
  positive := outer_positive _
  trace_one := outer_trace_one v hv

end AttackAssembly
