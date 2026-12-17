module

public import Proofs.MAC.FiniteExpansion

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

@[irreducible] def coefficients (q : ℕ) (p : (X → Y) → ℝ) (f : (X → Y) → ℂ) : Index X Y q → ℂ :=
  fun ψ => Fourier.expectation p (fun F => star (Fourier.eval ψ.val F) * f F)

@[irreducible] def project (q : ℕ) (p : (X → Y) → ℝ) (S : Finset (Index X Y q))
    (f : (X → Y) → ℂ) : (X → Y) → ℂ := expand q (mask S (coefficients q p f))

theorem coefficients_expand (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (c : Index X Y q → ℂ) :
    coefficients q p (expand q c) = c := by
  funext ψ; unfold coefficients; exact coefficient_extract q p hp hk c ψ

theorem project_expand (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (S : Finset (Index X Y q)) (c : Index X Y q → ℂ) :
    project q p S (expand q c) = expand q (mask S c) := by
  unfold project; rw [coefficients_expand q p hp hk]

theorem project_idempotent (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (S : Finset (Index X Y q)) (f : (X → Y) → ℂ) :
    project q p S (project q p S f) = project q p S f := by
  unfold project
  rw [coefficients_expand q p hp hk,mask_idempotent]

theorem project_split (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (S : Finset (Index X Y q))
    (f : (X → Y) → ℂ) (hf : f ∈ Fourier.Vq q) :
    project q p S f + project q p Sᶜ f = f := by
  obtain ⟨c,rfl⟩ := represented q f hf
  rw [project_expand q p hp hk,project_expand q p hp hk,← expand_add,mask_split]

theorem project_orthogonal (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (S : Finset (Index X Y q)) (f g : (X → Y) → ℂ) :
    Fourier.expectation p (fun F => star (project q p S f F) * project q p Sᶜ g F) = 0 := by
  unfold project
  exact mask_orthogonal q p hp hk S _ _

theorem project_self_adjoint (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (S : Finset (Index X Y q))
    (f g : (X → Y) → ℂ) (hf : f ∈ Fourier.Vq q) (hg : g ∈ Fourier.Vq q) :
    Fourier.expectation p (fun F => star (project q p S f F) * g F) =
      Fourier.expectation p (fun F => star (f F) * project q p S g F) := by
  obtain ⟨c,rfl⟩ := represented q f hf
  obtain ⟨d,rfl⟩ := represented q g hg
  rw [project_expand q p hp hk,project_expand q p hp hk,
    expand_pair q p hp hk,expand_pair q p hp hk]
  apply Finset.sum_congr rfl
  intro ψ _; by_cases h : ψ ∈ S <;> simp [mask,h]

theorem expand_mask_mem (q : ℕ) (S : Finset (Index X Y q)) (c : Index X Y q → ℂ)
    (U : Submodule ℂ ((X → Y) → ℂ)) (hU : ∀ ψ ∈ S, Fourier.eval ψ.val ∈ U) :
    expand q (mask S c) ∈ U := by
  have he : expand q (mask S c) =
      ∑ ψ : Index X Y q, if ψ ∈ S then c ψ • Fourier.eval ψ.val else 0 := by
    funext F
    simp [expand,mask,Finset.sum_apply,ite_mul,ite_apply]
  rw [he]
  apply Submodule.sum_mem
  intro ψ _
  by_cases h : ψ ∈ S
  · simp only [h,if_true]; exact U.smul_mem _ (hU ψ h)
  · simp only [h,if_false]; exact U.zero_mem

theorem project_containing_mem (q : ℕ) (p : (X → Y) → ℝ) (a : X) (f : (X → Y) → ℂ) :
    project q p (containingSet q a) f ∈ MAC.containing q a := by
  unfold project
  apply expand_mask_mem
  intro ψ h
  have ha : ψ.val a ≠ 1 := by simpa [containingSet] using h
  exact Submodule.subset_span ⟨ψ.val,ψ.property,ha,rfl⟩

theorem project_avoiding_mem (q : ℕ) (p : (X → Y) → ℝ) (a : X) (f : (X → Y) → ℂ) :
    project q p (containingSet q a)ᶜ f ∈ MAC.avoiding q a := by
  unfold project
  apply expand_mask_mem
  intro ψ h
  have ha : ψ.val a = 1 := by simpa [containingSet] using h
  exact Submodule.subset_span ⟨ψ.val,ψ.property,ha,rfl⟩

theorem containing_energy_bound (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (f : (X → Y) → ℂ) (hf : f ∈ Fourier.Vq q) :
    (∑ a : X, Fourier.energy p (project q p (containingSet q a) f)) ≤
      (q : ℝ) * Fourier.energy p f := by
  obtain ⟨c,rfl⟩ := represented q f hf
  simp_rw [project_expand q p hp hk,expand_parseval q p hp hk]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ψ _
  have he : (∑ a : X, ‖mask (containingSet q a) c ψ‖^2) =
      (Fourier.charWeight ψ.val : ℝ) * ‖c ψ‖^2 := by
    simp only [mask,containingSet,Finset.mem_filter,Finset.mem_univ,true_and]
    simp_rw [apply_ite,ite_pow, norm_zero,zero_pow (by decide : 2 ≠ 0)]
    rw [← Finset.sum_filter]
    simp [Fourier.charWeight,Fourier.support,Finset.sum_const,nsmul_eq_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ψ.property) (sq_nonneg _)

end MAC.Coefficients
