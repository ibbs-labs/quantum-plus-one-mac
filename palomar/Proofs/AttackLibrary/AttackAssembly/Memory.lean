module

public import Proofs.AttackLibrary.AttackAssembly.Circuit

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix AttackSigning
noncomputable section
namespace AttackAssembly
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y] {n : ℕ}

def blockState (x : X) (z : Y) (a : Fin n → ℂ) : Hilbert X Y n :=
  (WithLp.equiv 2 _).symm (fun i => if i.1=x ∧ i.2.1=z then a i.2.2 else 0)

theorem memoryState_eq (x : X) (a : Fin n → ℂ) :
    memoryState (Y:=Y) x a = blockState x (0:Y) a := by
  ext i
  rcases i with ⟨y,z,b⟩
  simp [memoryState,blockState,memoryIndex,PiLp.single_apply,
    Prod.ext_iff,euclidean_sum_apply,PiLp.smul_apply,ite_and]

theorem block_inner (x x' : X) (z z' : Y) (a b : Fin n → ℂ) :
    ⟪blockState x z a,blockState x' z' b⟫_ℂ =
      if x=x' ∧ z=z' then ∑ i, star (a i)*b i else 0 := by
  classical
  simp only [blockState,WithLp.equiv_symm_apply,EuclideanSpace.inner_toLp_toLp,dotProduct,Pi.star_apply,
    Fintype.sum_prod_type]
  by_cases hx : x=x' <;> by_cases hz : z=z'
  · subst x';subst z';simp [apply_ite,ite_and,mul_comm]
  · simp [apply_ite,ite_and,hz]
  · simp [apply_ite,ite_and,hx]
  · simp [apply_ite,ite_and,hx,hz]

theorem psd_sum {I J : Type} [Fintype I] [DecidableEq I] (s : Finset J)
    (f : J → Matrix I I ℂ) (hf : ∀ j ∈ s, (f j).PosSemidef) :
    (∑ j ∈ s, f j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0:Matrix I I ℂ).PosSemidef)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j (mem_insert_self _ _)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

def blockEffect (a : Fin n → ℂ) : Matrix (Register X Y n) (Register X Y n) ℂ :=
  ∑ x, ∑ z, outer (fun i => blockState x z a i)

theorem blockEffect_positive (a : Fin n → ℂ) :
    (blockEffect (X:=X) (Y:=Y) a).PosSemidef := by
  apply psd_sum
  intro x _
  apply psd_sum
  intro z _
  exact outer_positive _

theorem blockEffect_apply (a : Fin n → ℂ) (i j : Register X Y n) :
    blockEffect a i j =
      if i.1=j.1 ∧ i.2.1=j.2.1 then a i.2.2*star (a j.2.2) else 0 := by
  classical
  rcases i with ⟨x,z,b⟩
  rcases j with ⟨x',z',c⟩
  simp only [blockEffect,Matrix.sum_apply,outer,blockState,WithLp.equiv_symm_apply,PiLp.toLp_apply]
  by_cases hx : x=x' <;> by_cases hz : z=z'
  · subst x';subst z';simp [apply_ite,ite_and]
  · simp [apply_ite,ite_and,hz]
  · simp [apply_ite,ite_and,hx]
  · simp [apply_ite,ite_and,hx,hz]

theorem blockEffect_complete {O : Type} [Fintype O] (a : O → Fin n → ℂ)
    (ha : ∀ b c, (∑ o, a o b*star (a o c))=if b=c then 1 else 0) :
    (∑ o, blockEffect (X:=X) (Y:=Y) (a o))=1 := by
  classical
  ext i j
  simp only [Matrix.sum_apply,blockEffect_apply]
  by_cases h : i.1=j.1 ∧ i.2.1=j.2.1
  · simp only [if_pos h,ha]
    simp [Matrix.one_apply,Prod.ext_iff,h.1,h.2]
  · have hij : i≠j := by intro e;subst j;exact h ⟨rfl,rfl⟩
    simp [h,Matrix.one_apply,hij]

theorem blockEffect_probability (x : X) (a b : Fin n → ℂ) :
    (outer (fun i => memoryState (Y:=Y) x a i)*blockEffect b).trace.re =
      ‖∑ j,star (b j)*a j‖^2 := by
  classical
  simp only [blockEffect,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,
    memoryState_eq,trace_outer_product,block_inner]
  simp [ite_and,apply_ite]

end AttackAssembly
