module

public import Proofs.AttackLibrary.AttackSigning.Geometry

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackSigning
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem support_sum (p : KeyDistribution X Y) (f : Key X Y → ℝ) :
    (∑ F : KeySupport X Y p, p.mass F.val * f F.val) = ∑ F, p.mass F * f F := by
  have hz : ∑ F : {F : Key X Y // ¬0 < p.mass F}, p.mass F.val * f F.val = 0 := by
    apply Finset.sum_eq_zero
    intro F _
    have hp : p.mass F.val = 0 := le_antisymm (le_of_not_gt F.property) (p.nonneg F.val)
    simp [hp]
  have hi : Subtype.fintype (fun F : Key X Y => 0 < p.mass F) = supportFintype X Y p :=
    Subsingleton.elim _ _
  rw [← hi]
  simpa only [hz,add_zero] using! Fintype.sum_subtype_add_sum_subtype
    (fun F : Key X Y => 0 < p.mass F) (fun F => p.mass F * f F)

theorem weighted_norm (p : KeyDistribution X Y) (f : Key X Y → ℂ) :
    ‖weighted X Y p f‖^2 = ∑ F, p.mass F * ‖f F‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),weighted_inner]
  change (∑ F : KeySupport X Y p, (p.mass F.val : ℂ) * (star (f F.val) * f F.val)).re = _
  simpa only [Complex.star_def,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.re_sum,Complex.normSq_eq_norm_sq] using
    support_sum p (fun F => ‖f F‖^2)

theorem Pi_weighted (p : KeyDistribution X Y) (S : Finset X) (y : ↥S → Y)
    (f : Key X Y → ℂ) :
    Pi X Y p S y (weighted X Y p f) =
      weighted X Y p (fun F => if keyEvent X Y S y F then f F else 0) := by
  ext F
  by_cases h : keyEvent X Y S y F.val <;> simp [Pi_apply,weighted,h]

theorem weighted_event (p : KeyDistribution X Y) (S : Finset X) (y : ↥S → Y)
    (f : Key X Y → ℂ) :
    (⟪weighted X Y p f, Pi X Y p S y (weighted X Y p f)⟫_ℂ).re =
      ∑ F, p.mass F * (if keyEvent X Y S y F then ‖f F‖^2 else 0) := by
  rw [Pi_weighted,weighted_inner,Complex.re_sum]
  rw [← support_sum]
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : keyEvent X Y S y F.val
  · simp only [h,if_true,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  · simp [h]

theorem output_assignment (q : ℕ) (o : Output X Y q)
    (hi : Function.Injective (fun i => (o i).1)) :
    ∃ a : Assignment X Y q, ∀ F, wins X Y q F o ↔ keyEvent X Y a.1.val a.2 F := by
  classical
  let S : Finset X := Finset.univ.image (fun i => (o i).1)
  have hS : S.card = q+1 := by simp [S,Finset.card_image_of_injective _ hi]
  obtain ⟨g,hg⟩ := hi.hasLeftInverse
  let y : ↥S → Y := fun x => (o (g x.val)).2
  refine ⟨⟨⟨S,hS⟩,y⟩,fun F => ?_⟩
  constructor
  · intro hw x
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp x.property
    change F x.val = (o (g x.val)).2
    rw [← he,hg i]
    exact hw.2 i
  · intro h
    refine ⟨hi,fun i => ?_⟩
    have hm : (o i).1 ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hx := h ⟨(o i).1,hm⟩
    simpa [y,hg i] using hx

theorem operatorBound_nonneg (p : KeyDistribution X Y) (q : ℕ)
    (hq : q+1 ≤ Fintype.card X) : 0 ≤ operatorBound X Y p q := by
  obtain ⟨a⟩ := assignment_nonempty (Y := Y) q hq
  exact (norm_nonneg _).trans (compression_norm_le_bound p q a)

theorem output_energy_bound (p : KeyDistribution X Y) (q : ℕ)
    (hq : q+1 ≤ Fintype.card X) (o : Output X Y q) (f : Key X Y → ℂ)
    (hf : weighted X Y p f ∈ lowDegree X Y p q) :
    (∑ F, p.mass F * (if wins X Y q F o then ‖f F‖^2 else 0)) ≤
      operatorBound X Y p q * ∑ F, p.mass F * ‖f F‖^2 := by
  by_cases hi : Function.Injective (fun i => (o i).1)
  · obtain ⟨a,ha⟩ := output_assignment q o hi
    simpa only [ha,weighted_event,weighted_norm] using event_bound p q a (weighted X Y p f) hf
  · have hw : ∀ F, ¬ wins X Y q F o := fun F h => hi h.1
    simp only [hw,if_false,mul_zero,Finset.sum_const_zero]
    exact mul_nonneg (operatorBound_nonneg p q hq)
      (Finset.sum_nonneg (fun F _ => mul_nonneg (p.nonneg F) (sq_nonneg _)))

end AttackSigning
