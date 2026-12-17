module

public import Proofs.MAC.InterleavedGeneral

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem claimH {n : ℕ} (q s N : ℕ) (C : ℝ) (hC : Bound q C)
    (read : A → Y ⊕ X) (t : Circuit A Y n) (hs : s≤q)
    (hQ : quantumBudget t≤q-s) (hV : verificationBudget t≤N)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq s) :
    (∑ F,p F*run read t F (Ψ F) (wins q) ∅) ≤
      min 1 (C*(N-q : ℕ)/(Fintype.card Y : ℝ))*Coefficients.jointEnergy p Ψ := by
  have h := hC A X Y n s N read t hs hQ hV p (KeySpace.probability_from inferInstance p hp)
    (KeySpace.uniform_from (2*q+1) p hk) Ψ hΨ
  rw [KeySpace.average_eq_sum p _ inferInstance,KeySpace.average_eq_sum p _ inferInstance] at h
  by_cases hc : C*(N-q : ℕ)/(Fintype.card Y : ℝ)≤1
  · rw [min_eq_right hc,Coefficients.jointEnergy_eq]
    exact h
  · rw [min_eq_left (le_of_not_ge hc),one_mul,Coefficients.jointEnergy_eq]
    exact Finset.sum_le_sum (fun F _ => mul_le_mul_of_nonneg_left
      (run_win_bounds read t q F (Ψ F) ∅).2 (hp.1 F))

theorem claimH_K {n : ℕ} (q s N : ℕ) (read : A → Y ⊕ X) (t : Circuit A Y n)
    (hs : s≤q) (hQ : quantumBudget t≤q-s) (hV : verificationBudget t≤N)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq s) :
    (∑ F,p F*run read t F (Ψ F) (wins q) ∅) ≤
      min 1 (Bounds.K q*(N-q : ℕ)/(Fintype.card Y : ℝ))*Coefficients.jointEnergy p Ψ :=
  claimH q s N _ (H_K q) read t hs hQ hV p hp hk Ψ hΨ

theorem claimH_Kstar {n : ℕ} (q s N : ℕ) (read : A → Y ⊕ X) (t : Circuit A Y n)
    (hs : s≤q) (hQ : quantumBudget t≤q-s) (hV : verificationBudget t≤N)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq s) :
    (∑ F,p F*run read t F (Ψ F) (wins q) ∅) ≤
      min 1 (Bounds.Kstar q*(N-q : ℕ)/(Fintype.card Y : ℝ))*Coefficients.jointEnergy p Ψ :=
  claimH q s N _ (H_Kstar q) read t hs hQ hV p hp hk Ψ hΨ

theorem normalized_input_bound {n : ℕ} (q s N : ℕ) (C : ℝ) (hC : Bound q C)
    (read : A → Y ⊕ X) (t : Circuit A Y n) (hs : s≤q)
    (hQ : quantumBudget t≤q-s) (hV : verificationBudget t≤N)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq s) (hunit : ∀ F,energy (Ψ F)=1) :
    (∑ F,p F*run read t F (Ψ F) (wins q) ∅) ≤ min 1 (C*(N-q : ℕ)/(Fintype.card Y : ℝ)) := by
  apply le_min
  · calc
      _ ≤ ∑ F,p F*energy (Ψ F) := Finset.sum_le_sum (fun F _ =>
        mul_le_mul_of_nonneg_left (run_win_bounds read t q F (Ψ F) ∅).2 (hp.1 F))
      _ = 1 := by simpa only [hunit,mul_one] using hp.2
  · have h := hC A X Y n s N read t hs hQ hV p (KeySpace.probability_from inferInstance p hp)
      (KeySpace.uniform_from (2*q+1) p hk) Ψ hΨ
    rw [KeySpace.average_eq_sum p _ inferInstance,KeySpace.average_eq_sum p _ inferInstance] at h
    simpa only [hunit,mul_one,hp.2] using h

structure Strategy (X Y : Type) [Fintype X] [Fintype Y] [AddCommGroup Y] (n q N : ℕ) where
  circuit : Circuit X Y n
  quantum_bound : quantumBudget circuit≤q
  verification_bound : verificationBudget circuit≤N
  initial : Matrix (Fin (queryDimension X Y n)) (Fin (queryDimension X Y n)) ℂ
  positive : initial.PosSemidef
  trace_one : Matrix.trace initial=1

def initialColumn {n q N : ℕ} (σ : Strategy X Y n q N) (j : Fin (queryDimension X Y n)) :
    Fin (queryDimension X Y n) → ℂ := fun i => MacProofs.psdSqrt σ.positive i j

theorem initial_factor {n q N : ℕ} (σ : Strategy X Y n q N) :
    MacProofs.psdSqrt σ.positive*(MacProofs.psdSqrt σ.positive).conjTranspose=σ.initial := by
  rw [(MacProofs.psdSqrt_posSemidef σ.positive).isHermitian,MacProofs.psdSqrt_mul_self σ.positive]

theorem initial_energy {n q N : ℕ} (σ : Strategy X Y n q N) :
    ∑ j,energy (initialColumn σ j)=1 := by
  simp only [energy,initialColumn,Complex.normSq_eq_norm_sq]
  rw [Finset.sum_comm,← Signing.factor_trace,initial_factor,σ.trace_one]
  rfl

def success {n q N : ℕ} (p : (X → Y) → ℝ) (σ : Strategy X Y n q N) : ℝ :=
  ∑ F,p F*∑ j,run Sum.inr σ.circuit F (initialColumn σ j) (wins q) ∅

theorem game_bound {n q N : ℕ} (C : ℝ) (hC : Bound q C)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (σ : Strategy X Y n q N) : success p σ≤min 1 (C*(N-q : ℕ)/(Fintype.card Y : ℝ)) := by
  apply le_min
  · calc
      _ ≤ ∑ F,p F*∑ j,energy (initialColumn σ j) := by
        apply Finset.sum_le_sum
        intro F _
        apply mul_le_mul_of_nonneg_left _ (hp.1 F)
        exact Finset.sum_le_sum (fun j _ => (run_win_bounds Sum.inr σ.circuit q F (initialColumn σ j) ∅).2)
      _ = 1 := by simpa only [initial_energy,mul_one] using hp.2
  · have h (j : Fin (queryDimension X Y n)) := hC X X Y n 0 N Sum.inr σ.circuit (Nat.zero_le q)
      (by simpa only [Nat.sub_zero] using σ.quantum_bound) σ.verification_bound p
      (KeySpace.probability_from inferInstance p hp) (KeySpace.uniform_from (2*q+1) p hk)
      (fun _ => initialColumn σ j) (fun i => Signing.constant_degree 0 _)
    have hj (j : Fin (queryDimension X Y n)) :
        (∑ F,p F*run Sum.inr σ.circuit F (initialColumn σ j) (wins q) ∅)≤
          (C*(N-q : ℕ)/(Fintype.card Y : ℝ))*energy (initialColumn σ j) := by
      have hh := h j
      rw [KeySpace.average_eq_sum p _ inferInstance,KeySpace.average_eq_sum p _ inferInstance] at hh
      simpa only [← Finset.sum_mul,hp.2,one_mul] using hh
    unfold success
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j,(C*(N-q : ℕ)/(Fintype.card Y : ℝ))*energy (initialColumn σ j) := Finset.sum_le_sum (fun j _ => hj j)
      _ = _ := by rw [← Finset.mul_sum,initial_energy,mul_one]

theorem theoremC_game_K {n q N : ℕ} (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p) (σ : Strategy X Y n q N) :
    success p σ≤min 1 (Bounds.K q*(N-q : ℕ)/(Fintype.card Y : ℝ)) := game_bound _ (H_K q) p hp hk σ

theorem theoremC_game_Kstar {n q N : ℕ} (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p) (σ : Strategy X Y n q N) :
    success p σ≤min 1 (Bounds.Kstar q*(N-q : ℕ)/(Fintype.card Y : ℝ)) := game_bound _ (H_Kstar q) p hp hk σ

end MAC.Interleaved
