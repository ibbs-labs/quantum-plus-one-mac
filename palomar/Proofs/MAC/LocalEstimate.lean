module

public import Proofs.MAC.Unrolling

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Bounds
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem local_successor (q R : ℕ) (C : ℝ) (IH : DegreeBound q C)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*(q+1)+1) p)
    (t : ℝ) (ht : 0<t) :
    LocalBound (q+1) R (1+1/t) ((1+t)*C*R/(Fintype.card Y : ℝ)) p := by
  intro d s hs a y Ψ hΨ
  have hk₂ := kwise_mono hk (show 2*(q+1) ≤ 2*(q+1)+1 by omega)
  let U := Coefficients.part (q+1) p (Coefficients.containingSet (q+1) a)ᶜ Ψ
  let V := Coefficients.part (q+1) p (Coefficients.containingSet (q+1) a) Ψ
  have horth := Coefficients.orthogonal_split (q+1) p hp hk₂ a Ψ hΨ
  have hU : ∀ i, (fun F => U F i) ∈ avoiding (q+1) a :=
    horth.2.2.1
  have hV : ∀ i, (fun F => V F i) ∈ containing (q+1) a :=
    horth.2.1
  have hsplit : Ψ = U+V := by
    have h := Coefficients.part_split (q+1) p hp hk₂ (Coefficients.containingSet (q+1) a) Ψ hΨ
    exact h.symm.trans (add_comm _ _)
  have hu : eventPayoff (q+1) p a y s U ≤
      (1/(Fintype.card Y : ℝ))*Coefficients.jointEnergy p Ψ := by
    calc
      _ ≤ eventMass p a y U := event_le_energy (q+1) p hp a y s U
      _ = (1/(Fintype.card Y : ℝ))*Coefficients.jointEnergy p U :=
        avoiding_event_energy (q+1) p hp hk a y U hU
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Coefficients.part_energy_le (q+1) p hp hk₂ _ Ψ hΨ) (by positivity)
  have hv := containing_continuation q R C IH p hp hk a y s (by omega) V hV
  have hy := event_young (q+1) p hp a y s t ht U V
  rw [← hsplit] at hy
  have h1 : 0 ≤ 1+1/t := by positivity
  have h2 : 0 ≤ 1+t := by positivity
  have hu' := mul_le_mul_of_nonneg_left hu h1
  have hv' := mul_le_mul_of_nonneg_left hv h2
  change _ ≤ _ + _ * eventMass p a y V
  simp only [div_eq_mul_inv] at hy hu' hv' ⊢
  nlinarith [hy,hu',hv']

theorem containing_set_zero (a : X) : Coefficients.containingSet (Y := Y) 0 a = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ψ h
  have hh : ψ.val a ≠ 1 := by simpa [Coefficients.containingSet] using h
  have hc : 0 < Fourier.charWeight ψ.val := by
    apply Finset.card_pos.mpr
    exact ⟨a, by simp [Fourier.support,hh]⟩
  have hz := ψ.property
  omega

theorem part_empty {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (Ψ : (X → Y) → Fin d → ℂ) :
    Coefficients.part q p ∅ Ψ = 0 := by
  funext F i
  simp [Coefficients.part, Coefficients.project, Coefficients.expand, Coefficients.mask]

theorem local_zero (R : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise 1 p) : LocalBound 0 R 1 0 p := by
  intro d s hs a y Ψ hΨ
  have hk₀ := kwise_mono hk (show 2*0 ≤ 1 by omega)
  have hsplit := Coefficients.part_split 0 p hp hk₀ (Coefficients.containingSet 0 a) Ψ hΨ
  rw [containing_set_zero,part_empty,zero_add] at hsplit
  have ha : ∀ i, (fun F => Ψ F i) ∈ avoiding 0 a := by
    intro i
    have h := (Coefficients.orthogonal_split 0 p hp hk₀ a Ψ hΨ).2.2.1 i
    rw [containing_set_zero] at h
    rw [hsplit] at h
    exact h
  simp only [zero_mul,add_zero]
  exact (event_le_energy 0 p hp a y s Ψ).trans_eq (avoiding_event_energy 0 p hp hk a y Ψ ha)

end MAC.Bounds
