module

public import Proofs.MAC.Projectors

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

@[irreducible] def jointEnergy {d : ℕ} (p : (X → Y) → ℝ) (Ψ : (X → Y) → Fin d → ℂ) : ℝ :=
  ∑ i, Fourier.energy p (fun F => Ψ F i)

@[irreducible] def part {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (S : Finset (Index X Y q)) (Ψ : (X → Y) → Fin d → ℂ) : (X → Y) → Fin d → ℂ :=
  fun F i => project q p S (fun G => Ψ G i) F

theorem jointEnergy_eq {d : ℕ} (p : (X → Y) → ℝ) (Ψ : (X → Y) → Fin d → ℂ) :
    jointEnergy p Ψ = ∑ F, p F * MAC.energy (Ψ F) := by
  unfold jointEnergy Fourier.energy Fourier.expectation MAC.energy
  simp only [smul_eq_mul,Finset.mul_sum,Complex.normSq_eq_norm_sq]
  exact Finset.sum_comm

theorem part_idempotent {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (S : Finset (Index X Y q)) (Ψ : (X → Y) → Fin d → ℂ) :
    part q p S (part q p S Ψ) = part q p S Ψ := by
  funext F i
  simp only [part]
  exact congrFun (project_idempotent q p hp hk S (fun G => Ψ G i)) F

theorem part_split {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (S : Finset (Index X Y q)) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) :
    part q p S Ψ + part q p Sᶜ Ψ = Ψ := by
  funext F i
  simp only [Pi.add_apply,part]
  exact congrFun (project_split q p hp hk S _ (hΨ i)) F

theorem parts_orthogonal {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (S : Finset (Index X Y q)) (Ψ Φ : (X → Y) → Fin d → ℂ)
    (i j : Fin d) :
    Fourier.expectation p (fun F => star (part q p S Ψ F i) * part q p Sᶜ Φ F j) = 0 := by
  simp only [part]
  exact project_orthogonal q p hp hk S _ _

theorem vector_containing_energy_bound {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) :
    (∑ a : X, jointEnergy p (part q p (containingSet q a) Ψ)) ≤ (q : ℝ) * jointEnergy p Ψ := by
  unfold jointEnergy
  simp only [part]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => containing_energy_bound q p hp hk _ (hΨ i)

theorem orthogonal_split {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise (2*q) p) (a : X) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) :
    Ψ = part q p (containingSet q a) Ψ + part q p (containingSet q a)ᶜ Ψ ∧
    (∀ i, (fun F => part q p (containingSet q a) Ψ F i) ∈ MAC.containing q a) ∧
    (∀ i, (fun F => part q p (containingSet q a)ᶜ Ψ F i) ∈ MAC.avoiding q a) ∧
    (∀ i j, Fourier.expectation p (fun F => star (part q p (containingSet q a) Ψ F i) *
      part q p (containingSet q a)ᶜ Ψ F j) = 0) ∧
    (∑ b : X, jointEnergy p (part q p (containingSet q b) Ψ)) ≤ (q : ℝ) * jointEnergy p Ψ := by
  refine ⟨(part_split q p hp hk _ Ψ hΨ).symm,?_,?_,?_,vector_containing_energy_bound q p hp hk Ψ hΨ⟩
  · intro i; simpa only [part] using project_containing_mem q p a (fun F => Ψ F i)
  · intro i; simpa only [part] using project_avoiding_mem q p a (fun F => Ψ F i)
  · intro i j; exact parts_orthogonal q p hp hk _ Ψ Ψ i j

end MAC.Coefficients
