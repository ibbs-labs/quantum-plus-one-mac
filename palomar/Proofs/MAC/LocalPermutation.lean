module

public import Proofs.MAC.CoordinateAverage

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def permuteInput {d : ℕ} (back : (X → Y) → Equiv (Fin d) (Fin d))
    (Ψ : (X → Y) → Fin d → ℂ) (F : X → Y) (i : Fin d) : ℂ := Ψ F (back F i)

theorem permute_energy {d : ℕ} (back : (X → Y) → Equiv (Fin d) (Fin d))
    (Ψ : (X → Y) → Fin d → ℂ) (F : X → Y) :
    energy (permuteInput back Ψ F) = energy (Ψ F) := by
  exact (back F).sum_comp (fun i => Complex.normSq (Ψ F i))

theorem off_address_commute {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (back : (X → Y) → Equiv (Fin d) (Fin d)) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq q)
    (hO : ∀ i,(fun F => permuteInput back Ψ F i)∈Fourier.Vq q)
    (b : X) (F : X → Y) (i : Fin d)
    (hlocal : ∀ y,back (Function.update F b y) i=back F i) :
    part q p (containingSet q b) (permuteInput back Ψ) F i =
      part q p (containingSet q b) Ψ F (back F i) := by
  unfold part
  rw [Coordinate.containing_is_centered q p hp hk b _ (hO i),
    Coordinate.containing_is_centered q p hp hk b _ (hΨ (back F i))]
  change Ψ F (back F i)-_ = Ψ F (back F i)-_
  congr 1
  unfold Coordinate.average permuteInput
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  dsimp only
  rw [hlocal]

theorem projected_energy_increment {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (address : Fin d → Option X) (back : (X → Y) → Equiv (Fin d) (Fin d))
    (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq q)
    (hO : ∀ i,(fun F => permuteInput back Ψ F i)∈Fourier.Vq q)
    (hlocal : ∀ b F i, address i≠some b → ∀ y,back (Function.update F b y) i=back F i)
    (b : X) (F : X → Y) :
    energy (part q p (containingSet q b) (permuteInput back Ψ) F) ≤
      energy (part q p (containingSet q b) Ψ F) +
        ∑ i,if address i=some b then Complex.normSq (part q p (containingSet q b) (permuteInput back Ψ) F i) else 0 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i∈Finset.univ) => show
      Complex.normSq (part q p (containingSet q b) (permuteInput back Ψ) F i) ≤
      Complex.normSq (part q p (containingSet q b) Ψ F (back F i)) +
        (if address i=some b then Complex.normSq (part q p (containingSet q b) (permuteInput back Ψ) F i) else 0) from by
    by_cases hi : address i=some b
    · simp only [hi,if_true]; exact le_add_of_nonneg_left (Complex.normSq_nonneg _)
    · rw [if_neg hi,add_zero,off_address_commute q p hp hk back Ψ hΨ hO b F i (hlocal b F i hi)])
  rw [Finset.sum_add_distrib,
    (back F).sum_comp (fun i => Complex.normSq (part q p (containingSet q b) Ψ F i))] at h
  exact h

end MAC.Interleaved
