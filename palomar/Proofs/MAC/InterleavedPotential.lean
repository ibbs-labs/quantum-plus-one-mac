module

public import Proofs.MAC.LearnHuntProbability

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def coordinatePotential {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (b : X)
    (U : Finset Y) (Ψ : (X → Y) → Fin d → ℂ) : ℝ :=
  ∑ F, if F b ∉ U then p F*energy (part q p (containingSet q b) Ψ F) else 0

def potential {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (U : X → Finset Y) (Ψ : (X → Y) → Fin d → ℂ) : ℝ :=
  ∑ b, coordinatePotential q p b (U b) Ψ

theorem coordinate_nonneg {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (b : X) (U : Finset Y) (Ψ : (X → Y) → Fin d → ℂ) :
    0≤coordinatePotential q p b U Ψ := by
  apply Finset.sum_nonneg
  intro F _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hp F) (energy_nonneg _)

theorem potential_nonneg {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (U : X → Finset Y) (Ψ : (X → Y) → Fin d → ℂ) : 0≤potential q p U Ψ :=
  Finset.sum_nonneg (fun b _ => coordinate_nonneg q p hp b (U b) Ψ)

theorem verification_drop {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (b : X)
    (U : Finset Y) (z : Y) (hz : z∉U) (Ψ : (X → Y) → Fin d → ℂ) :
    coordinatePotential q p b U Ψ-coordinatePotential q p b (insert z U) Ψ =
      ∑ F,if F b=z then p F*energy (part q p (containingSet q b) Ψ F) else 0 := by
  unfold coordinatePotential
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : F b=z
  · simp [h,hz]
  · by_cases hU : F b∈U <;> simp [h,hU]

theorem instrument_conservation {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (U : X → Finset Y) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq q) (I : Instrument d) :
    ∑ i,potential q p U (fun F => I.op i (Ψ F)) = potential q p U Ψ := by
  unfold potential coordinatePotential
  simp_rw [part_memory_commute q p hp hk _ Ψ hΨ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : F b∉U b
  · simp [h,← Finset.mul_sum,I.complete]
  · simp [h]

theorem potential_unmasked {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (Ψ : (X → Y) → Fin d → ℂ) :
    potential q p (fun _ => ∅) Ψ = ∑ b,jointEnergy p (part q p (containingSet q b) Ψ) := by
  simp [potential,coordinatePotential,jointEnergy_eq]

theorem root_bound {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq q) :
    potential q p (fun _ => ∅) Ψ ≤ (q : ℝ)*jointEnergy p Ψ := by
  rw [potential_unmasked]
  exact vector_containing_energy_bound q p hp hk Ψ hΨ

end MAC.Interleaved
