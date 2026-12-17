module

public import Proofs.MAC.KnownOracle

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem containing_degree_consistency {d s q : ℕ} (hs : s≤q) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq s) (b : X) :
    part q p (containingSet q b) Ψ = part s p (containingSet s b) Ψ := by
  funext F i
  unfold part
  rw [Coordinate.containing_is_centered q p hp hk b _ (Fourier.degree_mono hs (hΨ i)),
    Coordinate.containing_is_centered s p hp (Bounds.kwise_mono hk (by omega)) b _ (hΨ i)]

theorem root_degree_bound {d s q : ℕ} (hs : s≤q) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq s) :
    potential q p (fun _ => ∅) Ψ ≤ (s : ℝ)*jointEnergy p Ψ := by
  rw [potential_unmasked]
  simp_rw [containing_degree_consistency hs p hp hk Ψ hΨ]
  exact vector_containing_energy_bound s p hp (Bounds.kwise_mono hk (by omega)) Ψ hΨ

theorem potential_update_drop {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (U : X → Finset Y) (b : X) (y : Y) (hy : y∉U b) (Ψ : (X → Y) → Fin d → ℂ) :
    potential q p U Ψ-potential q p (Function.update U b (insert y (U b))) Ψ =
      ∑ F,if F b=y then p F*energy (part q p (containingSet q b) Ψ F) else 0 := by
  unfold potential
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single b]
  · simpa only [Function.update_self] using verification_drop q p b (U b) y hy Ψ
  · intro a _ hab
    simp [Function.update_of_ne hab]
  · simp

theorem joint_nonnegative {d : ℕ} (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (Ψ : (X → Y) → Fin d → ℂ) : 0≤jointEnergy p Ψ := by
  rw [jointEnergy_eq]
  exact Finset.sum_nonneg (fun F _ => mul_nonneg (hp F) (energy_nonneg _))

end MAC.Interleaved
