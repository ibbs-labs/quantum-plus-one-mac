module

public import Proofs.MAC.LocalPermutation

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem scalar_energy_eq (p : (X → Y) → ℝ) (f : (X → Y) → ℂ) :
    Fourier.energy p f = ∑ F,p F*Complex.normSq (f F) := by
  simp [Fourier.energy,Fourier.expectation,Complex.normSq_eq_norm_sq,smul_eq_mul]

def addressCharge {d : ℕ} (p : (X → Y) → ℝ) (address : Fin d → Option X)
    (b : X) (Ψ : (X → Y) → Fin d → ℂ) : ℝ :=
  ∑ i,if address i=some b then Fourier.energy p (fun F => Ψ F i) else 0

theorem projected_charge_le {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (address : Fin d → Option X) (b : X) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq q) :
    (∑ F,p F * ∑ i,if address i=some b then Complex.normSq (part q p (containingSet q b) Ψ F i) else 0) ≤
      addressCharge p address b Ψ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : address i=some b
  · simpa only [hi,if_true,scalar_energy_eq,part] using
      project_energy_le q p hp hk (containingSet q b) (fun F => Ψ F i) (hΨ i)
  · simp [hi]

theorem total_charge_le {d : ℕ} (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (address : Fin d → Option X) (Ψ : (X → Y) → Fin d → ℂ) :
    (∑ b,addressCharge p address b Ψ) ≤ jointEnergy p Ψ := by
  unfold addressCharge jointEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  cases ha : address i with
  | none =>
    simp only [ha,reduceCtorEq,if_false,Finset.sum_const_zero]
    rw [scalar_energy_eq]
    exact Finset.sum_nonneg (fun F _ => mul_nonneg (hp F) (Complex.normSq_nonneg _))
  | some b => simp [ha,eq_comm]

theorem coordinate_increment {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (address : Fin d → Option X) (back : (X → Y) → Equiv (Fin d) (Fin d))
    (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq q)
    (hO : ∀ i,(fun F => permuteInput back Ψ F i)∈Fourier.Vq q)
    (hlocal : ∀ b F i, address i≠some b → ∀ y,back (Function.update F b y) i=back F i)
    (b : X) (U : Finset Y) :
    coordinatePotential q p b U (permuteInput back Ψ) ≤
      coordinatePotential q p b U Ψ + addressCharge p address b (permuteInput back Ψ) := by
  apply le_trans (b := coordinatePotential q p b U Ψ +
      ∑ F,p F*∑ i,if address i=some b then Complex.normSq (part q p (containingSet q b) (permuteInput back Ψ) F i) else 0)
  · unfold coordinatePotential
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro F _
    have hn : 0≤∑ i,if address i=some b then Complex.normSq (part q p (containingSet q b) (permuteInput back Ψ) F i) else 0 :=
      Finset.sum_nonneg (fun i _ => by split_ifs <;> first | exact Complex.normSq_nonneg _ | exact le_rfl)
    by_cases hu : F b∈U
    · simp only [hu,not_true_eq_false,if_false,zero_add]
      exact mul_nonneg (hp.1 F) hn
    · simp only [hu,not_false_eq_true,if_true]
      have h := mul_le_mul_of_nonneg_left
        (projected_energy_increment q p hp hk address back Ψ hΨ hO hlocal b F) (hp.1 F)
      simpa only [mul_add] using h
  · exact add_le_add_right (projected_charge_le q p hp hk address b _ hO) _

theorem permutation_potential_increment {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (address : Fin d → Option X) (back : (X → Y) → Equiv (Fin d) (Fin d))
    (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq q)
    (hO : ∀ i,(fun F => permuteInput back Ψ F i)∈Fourier.Vq q)
    (hlocal : ∀ b F i, address i≠some b → ∀ y,back (Function.update F b y) i=back F i)
    (U : X → Finset Y) :
    potential q p U (permuteInput back Ψ) ≤ potential q p U Ψ + jointEnergy p Ψ := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => coordinate_increment q p hp hk address back Ψ hΨ hO hlocal b (U b))
  rw [Finset.sum_add_distrib] at h
  have hc := total_charge_le p hp.1 address (permuteInput back Ψ)
  have he : jointEnergy p (permuteInput back Ψ)=jointEnergy p Ψ := by
    simp only [jointEnergy_eq,permute_energy]
  rw [he] at hc
  exact le_trans h (add_le_add_right hc _)

end MAC.Interleaved
