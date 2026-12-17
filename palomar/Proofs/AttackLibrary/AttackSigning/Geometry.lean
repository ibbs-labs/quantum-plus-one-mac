module

public import Proofs.AttackLibrary.AttackSigning.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackSigning
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem weighted_inner (p : KeyDistribution X Y) (f g : Key X Y → ℂ) :
    ⟪weighted X Y p f, weighted X Y p g⟫_ℂ =
    ∑ F : KeySupport X Y p, (p.mass F.val : ℂ) * (star (f F.val) * g F.val) := by
  simp only [weighted, WithLp.equiv_symm_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply,
    star_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro F _
  have hs : (Real.sqrt (p.mass F.val) : ℂ) * (Real.sqrt (p.mass F.val) : ℂ) =
      (p.mass F.val : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg F.val)]
  calc
    _ = ((Real.sqrt (p.mass F.val) : ℂ) * (Real.sqrt (p.mass F.val) : ℂ)) *
      (star (f F.val) * g F.val) := by simp only [Complex.star_def]; ring
    _ = _ := by rw [hs]; rfl

theorem weighted_surjective (p : KeyDistribution X Y) :
    Function.Surjective (weighted X Y p) := by
  classical
  intro v
  refine ⟨fun F => if h : 0 < p.mass F then v ⟨F,h⟩ / (Real.sqrt (p.mass F) : ℂ) else 0, ?_⟩
  ext F
  have hn : (Real.sqrt (p.mass F.val) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr F.property)
  simp [weighted, F.property]
  field_simp [hn]

theorem Pi_apply (p : KeyDistribution X Y) (S : Finset X) (y : ↥S → Y)
    (v : KeyHilbert X Y p) (F : KeySupport X Y p) :
    Pi X Y p S y v F = if keyEvent X Y S y F.val then v F else 0 := by
  classical
  simp [Pi, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, ite_mul]

theorem Pi_idempotent (p : KeyDistribution X Y) (S : Finset X) (y : ↥S → Y)
    (v : KeyHilbert X Y p) : Pi X Y p S y (Pi X Y p S y v) = Pi X Y p S y v := by
  classical
  ext F
  by_cases h : keyEvent X Y S y F.val <;> simp [Pi_apply, h]

theorem inner_P_right (p : KeyDistribution X Y) (q : ℕ) (v w : KeyHilbert X Y p)
    (hv : v ∈ lowDegree X Y p q) : ⟪v, P X Y p q w⟫_ℂ = ⟪v,w⟫_ℂ := by
  exact (lowDegree X Y p q).inner_orthogonalProjectionOnto_eq_of_mem_left ⟨v,hv⟩ w

theorem compression_quadratic (p : KeyDistribution X Y) (q : ℕ)
    (a : Assignment X Y q) (v : KeyHilbert X Y p) (hv : v ∈ lowDegree X Y p q) :
    ⟪v, compression X Y p q a v⟫_ℂ = ⟪v, Pi X Y p a.1.val a.2 v⟫_ℂ := by
  simp only [compression, ContinuousLinearMap.comp_apply, P_eq_self p q v hv,
    inner_P_right p q v _ hv]

theorem compression_bound (p : KeyDistribution X Y) (q : ℕ)
    (a : Assignment X Y q) (v : KeyHilbert X Y p) (hv : v ∈ lowDegree X Y p q) :
    (⟪v, Pi X Y p a.1.val a.2 v⟫_ℂ).re ≤ ‖compression X Y p q a‖ * ‖v‖^2 := by
  rw [← compression_quadratic p q a v hv]
  calc
    _ ≤ ‖⟪v, compression X Y p q a v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖compression X Y p q a v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖compression X Y p q a‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((compression X Y p q a).le_opNorm v) (norm_nonneg v)
    _ = _ := by ring

theorem compression_norm_le_bound (p : KeyDistribution X Y) (q : ℕ)
    (a : Assignment X Y q) : ‖compression X Y p q a‖ ≤ operatorBound X Y p q := by
  exact le_csSup (Set.finite_range _).bddAbove ⟨a,rfl⟩

theorem assignment_nonempty (q : ℕ) (hq : q+1 ≤ Fintype.card X) :
    Nonempty (Assignment X Y q) := by
  classical
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset X)) (by simpa only [Finset.card_univ] using hq)
  exact ⟨⟨⟨S,hS⟩,fun _ => 0⟩⟩

theorem operatorBound_is_max (p : KeyDistribution X Y) (q : ℕ)
    (hq : q+1 ≤ Fintype.card X) :
    ∃ a : Assignment X Y q, ‖compression X Y p q a‖ = operatorBound X Y p q := by
  obtain ⟨a⟩ := assignment_nonempty (Y := Y) q hq
  have hne : (Set.range (fun a : Assignment X Y q => ‖compression X Y p q a‖)).Nonempty :=
    ⟨_,⟨a,rfl⟩⟩
  exact hne.csSup_mem (Set.finite_range _)

theorem event_bound (p : KeyDistribution X Y) (q : ℕ)
    (a : Assignment X Y q) (v : KeyHilbert X Y p) (hv : v ∈ lowDegree X Y p q) :
    (⟪v, Pi X Y p a.1.val a.2 v⟫_ℂ).re ≤ operatorBound X Y p q * ‖v‖^2 := by
  exact (compression_bound p q a v hv).trans
    (mul_le_mul_of_nonneg_right (compression_norm_le_bound p q a) (sq_nonneg _))

end AttackSigning
