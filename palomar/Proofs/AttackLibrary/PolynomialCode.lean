module

public import Proofs.AttackLibrary.BlockCounting
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open AttackFourier Sharpness
variable {F : Type} [Fintype F] [Field F]

def polynomialCode (F : Type) [Field F] (d : ℕ) : AddSubgroup (F → F) where
  carrier := {f | ∃ P : Polynomial F, P.degree < d ∧ ∀ x, P.eval x = f x}
  zero_mem' := ⟨0,by simpa only [Polynomial.degree_zero] using! WithBot.bot_lt_coe d,
    by intro x; simp⟩
  add_mem' := by
    rintro f g ⟨P,hP,eP⟩ ⟨Q,hQ,eQ⟩
    refine ⟨P+Q,lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hP hQ),?_⟩
    intro x; simp [eP,eQ]
  neg_mem' := by
    rintro f ⟨P,hP,eP⟩
    refine ⟨-P,by simpa using hP,?_⟩
    intro x; simp [eP]

theorem polynomial_restriction_onto (d : ℕ) (S : Finset F) (hS : S.card ≤ d) :
    Function.Surjective (restrictionMap (polynomialCode F d) S) := by
  intro y
  let r : F → F := fun x => if h : x ∈ S then y ⟨x,h⟩ else 0
  let P := Lagrange.interpolate S (fun x : F => x) r
  have hi : Set.InjOn (fun x : F => x) (S : Set F) := fun _ _ _ _ h => h
  have hd : P.degree < d := by
    apply lt_of_lt_of_le (Lagrange.degree_interpolate_lt r hi)
    exact_mod_cast hS
  refine ⟨⟨fun x => P.eval x,⟨P,hd,by intro x; rfl⟩⟩,?_⟩
  funext x
  change P.eval x.val = y x
  have he := Lagrange.eval_interpolate_at_node r hi x.property
  simpa [P,r,x.property] using he

theorem polynomial_kwise (d : ℕ) : KWise d (cosetMass (polynomialCode F d) 0) := by
  apply dual_distance_reverse
  intro ψ ha hn
  by_contra hlt
  have hw : charWeight ψ ≤ d := by omega
  apply hn
  funext x
  by_cases hx : x ∈ support ψ
  · ext y
    obtain ⟨f,hf⟩ := polynomial_restriction_onto d (support ψ) hw
      (fun z => if z.val=x then y else 0)
    have he : eval ψ f.val = ψ x y := by
      unfold eval
      rw [Finset.prod_eq_single x]
      · have hfx := congrFun hf ⟨x,hx⟩
        change f.val x = _ at hfx
        simpa using congrArg (fun t => ψ x t) hfx
      · intro z hz hzx
        by_cases hs : z ∈ support ψ
        · have hfz := congrFun hf ⟨z,hs⟩
          change f.val z = _ at hfz
          simp only [hzx,ite_false] at hfz
          simp [hfz]
        · have hzψ : ψ z=1 := by simpa [support] using hs
          simp [hzψ]
      · intro h; exact (h (Finset.mem_univ x)).elim
    exact he.symm.trans (ha f)
  · simpa [support] using hx

end BlockCounting
