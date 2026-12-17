module

public import Proofs.AttackLibrary.AttackSigning.TheoremV
public import Proofs.AttackLibrary.AttackFourier.TheoremW
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix AttackSigning
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackAssembly

abbrev H (A : Type) := EuclideanSpace ℂ A

theorem unitary_match {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    (e : I ↪ A) (v : I → H A) (hv : Orthonormal ℂ v) :
    ∃ U : H A ≃ₗᵢ[ℂ] H A, ∀ i, U (EuclideanSpace.single (e i) 1)=v i := by
  let s : Set A := Set.range e
  let f : s → I := fun a => Classical.choose a.property
  have hf (a : s) : e (f a)=a.val := Classical.choose_spec a.property
  have hfi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rw [← hf a,← hf b,hab]
  let w : A → H A := fun a => if h : a ∈ s then v (f ⟨a,h⟩) else 0
  have hw (a : s) : w a.val=v (f a) := by simp [w]
  have hwv : Orthonormal ℂ (s.restrict w) := by
    have he : s.restrict w=v ∘ f := funext hw
    rw [he]
    exact hv.comp f hfi
  obtain ⟨b,hb⟩ := hwv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [H] : Module.finrank ℂ (H A)=Fintype.card A)
  refine ⟨b.repr.symm,?_⟩
  intro i
  have hi : e i ∈ s := ⟨i,rfl⟩
  have he : f ⟨e i,hi⟩=i := e.injective (hf ⟨e i,hi⟩)
  have hbase : b.repr.symm (EuclideanSpace.single (e i) 1)=b (e i) := by
    apply b.repr.injective
    simp
  rw [hbase,hb (e i) hi]
  simpa [he] using hw ⟨e i,hi⟩

def outer {A : Type} (v : A → ℂ) : Matrix A A ℂ := fun i j => v i*star (v j)

theorem outer_positive {A : Type} [Fintype A] (v : A → ℂ) : (outer v).PosSemidef := by
  let B : Matrix A Unit ℂ := fun i _ => v i
  have he : outer v=B*Bᴴ := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    rfl
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose B

theorem outer_trace {A : Type} [Fintype A] (v : H A) :
    (outer (fun i => v i)).trace=⟪v,v⟫_ℂ := by
  simp only [Matrix.trace,Matrix.diag,outer,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Pi.star_apply]

theorem outer_trace_one {A : Type} [Fintype A] (v : H A) (hv : ‖v‖=1) :
    (outer (fun i => v i)).trace=1 := by
  rw [outer_trace,inner_self_eq_norm_sq_to_K,hv]
  simp

end AttackAssembly
