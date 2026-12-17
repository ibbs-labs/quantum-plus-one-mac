module

public import Proofs.MAC.GeneralBound

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Bounds
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem joint_energy_one {d : ℕ} (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (Ψ : (X → Y) → Fin d → ℂ) (hunit : ∀ F, energy (Ψ F)=1) :
    Coefficients.jointEnergy p Ψ = 1 := by
  rw [Coefficients.jointEnergy_eq]
  simpa only [hunit,mul_one] using hp.2

theorem normalized_input_bound {d N : ℕ} (q : ℕ) (C : ℝ) (hC : DegreeBound q C)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q)
    (hunit : ∀ F, energy (Ψ F)=1) (s : Strategy X Y d N) :
    success q p Ψ s ≤ min 1 (C*(N-q : ℕ)/(Fintype.card Y : ℝ)) := by
  have he := joint_energy_one p hp Ψ hunit
  apply le_min
  · unfold success
    calc
      _ ≤ ∑ F, p F * energy (Ψ F) := by
        apply Finset.sum_le_sum
        intro F _
        exact mul_le_mul_of_nonneg_left (run_win_bounds s.tree q F (Ψ F) ∅).2 (hp.1 F)
      _ = 1 := by simpa only [hunit,mul_one] using hp.2
  · have h := hC X Y d N s.tree s.bound p hp hk Ψ hΨ
    rw [he,mul_one] at h
    exact h

theorem normalized_input_K {d N : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q)
    (hunit : ∀ F, energy (Ψ F)=1) (s : Strategy X Y d N) :
    success q p Ψ s ≤ min 1 (K q*(N-q : ℕ)/(Fintype.card Y : ℝ)) :=
  normalized_input_bound q (K q) (theorem51_K q) p hp hk Ψ hΨ hunit s

theorem normalized_input_Kstar {d N : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q)
    (hunit : ∀ F, energy (Ψ F)=1) (s : Strategy X Y d N) :
    success q p Ψ s ≤ min 1 (Kstar q*(N-q : ℕ)/(Fintype.card Y : ℝ)) :=
  normalized_input_bound q (Kstar q) (theorem51_Kstar q) p hp hk Ψ hΨ hunit s

end MAC.Bounds
