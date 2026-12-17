module

public import Proofs.MAC.InterleavedUnroll
public import Proofs.MAC.GeneralBound

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem assembled_bound {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (q s N : ℕ)
    (hs : s≤q) (hQ : quantumBudget t≤q-s) (hV : verificationBudget t≤N) (hq : q≤N)
    (α β : ℝ) (hα : 0≤α) (hβ : 0≤β) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (hl : LocalBound (A:=A) q (N-q) α β p)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq s) :
    (∑ F,p F*run read t F (Ψ F) (wins q) ∅) ≤
      (α*(N-q : ℕ)/(Fintype.card Y : ℝ)+β*q)*jointEnergy p Ψ := by
  have hn : verificationBudget (normalise read t [])≤(N-q)+q := by
    have h := (normalise_verificationBudget read t []).trans hV
    omega
  have hnQ := (normalise_quantumBudget read t []).trans hQ
  have hstart : (∑ F,p F*run read t F (Ψ F) (wins q) ∅)≤
      meanRelax read (normalise read t []) (N-q) q p Ψ := by
    apply Finset.sum_le_sum
    intro F _
    apply mul_le_mul_of_nonneg_left _ (hp.1 F)
    have he := normalise_run read t F [] (by simp [Consistent]) (Ψ F) (wins q)
    simp only [accepted] at he
    rw [← he]
    exact first_accept_bound read _ (N-q) q F (Ψ F) hn
  have hu := unroll read (normalise read t []) q (N-q) α β hα hβ p hp hl s (N-q) Ψ hs hnQ hn le_rfl hΨ
  have hf : Fresh read (normalise read t []) (fun _ => ∅) := by
    have he : Interleaved.used ([] : Transcript X Y)=(fun _ => ∅) := by
      funext b
      simp [Interleaved.used]
    rw [← he]
    exact normalise_fresh read t []
  have hm := lemmaM hs p hp hk read (normalise read t []) hnQ hf Ψ hΨ
  have hmb := mul_le_mul_of_nonneg_left hm hβ
  nlinarith [hstart,hu,hmb]

theorem degree_zero : Bound 0 1 := by
  intro A X Y _ _ _ _ n s N read t hs hQ hV p hp hk Ψ hΨ
  have hp' := KeySpace.probability_to (inferInstance : Fintype (X → Y)) p hp
  have hk' := KeySpace.uniform_to 1 p hk
  have h := assembled_bound read t 0 s N hs hQ hV (by omega) 1 0 (by norm_num) (by norm_num)
    p hp' (Bounds.kwise_mono hk' (by omega)) (local_zero N p hp' hk') Ψ hΨ
  rw [KeySpace.average_eq_sum p _ inferInstance,KeySpace.average_eq_sum p _ inferInstance]
  simpa only [Nat.sub_zero,zero_mul,add_zero,one_mul,jointEnergy_eq] using h

theorem degree_step (q : ℕ) (C : ℝ) (hC : 0≤C) (IH : Bound q C)
    (z : ℝ) (hz : 0<z) : Bound (q+1) (1+1/z+(1+z)*(q+1)*C) := by
  intro A X Y _ _ _ _ n s N read t hs hQ hV p hp hk Ψ hΨ
  have hp' := KeySpace.probability_to (inferInstance : Fintype (X → Y)) p hp
  have hk' := KeySpace.uniform_to (2*(q+1)+1) p hk
  rw [KeySpace.average_eq_sum p _ inferInstance,KeySpace.average_eq_sum p _ inferInstance]
  by_cases hq : q+1≤N
  · have h := assembled_bound read t (q+1) s N hs hQ hV hq (1+1/z)
      ((1+z)*C*(N-(q+1) : ℕ)/(Fintype.card Y : ℝ)) (by positivity) (by positivity)
      p hp' (Bounds.kwise_mono hk' (by omega)) (local_successor q (N-(q+1)) C IH p hp' hk' z hz) Ψ hΨ
    rw [jointEnergy_eq] at h
    convert h using 1 <;> push_cast <;> ring
  · have he : ∀ F,run read t F (Ψ F) (wins (q+1)) ∅=0 := by
      intro F
      exact insufficient read t (q+1) F (Ψ F) ∅ (by simp; omega)
    simp only [he,mul_zero,Finset.sum_const_zero,Nat.sub_eq_zero_of_le (by omega : N≤q+1),
      Nat.cast_zero,zero_div,zero_mul,le_refl]

theorem H_K (q : ℕ) : Bound q (Bounds.K q) := by
  induction q with
  | zero => exact degree_zero
  | succ q ih =>
    have h := degree_step q (Bounds.K q) (Bounds.K_nonneg q) ih 1 (by norm_num)
    simpa only [Bounds.K,div_one,one_add_one_eq_two] using h

theorem H_Kstar (q : ℕ) : Bound q (Bounds.Kstar q) := by
  induction q with
  | zero => exact degree_zero
  | succ q ih =>
    have ha : 0<((q+1 : ℕ) : ℝ)*Bounds.Kstar q := mul_pos (by positivity) (Bounds.Kstar_pos q)
    have h := degree_step q (Bounds.Kstar q) (le_of_lt (Bounds.Kstar_pos q)) ih
      (1/Real.sqrt (((q+1 : ℕ) : ℝ)*Bounds.Kstar q)) (by positivity)
    have he := Bounds.optimized_coefficient (((q+1 : ℕ) : ℝ)*Bounds.Kstar q) ha
    have hc : 1+1/(1/Real.sqrt (((q+1 : ℕ) : ℝ)*Bounds.Kstar q))+
        (1+1/Real.sqrt (((q+1 : ℕ) : ℝ)*Bounds.Kstar q))*(q+1)*Bounds.Kstar q=Bounds.Kstar (q+1) := by
      simp only [Bounds.Kstar,Nat.cast_add,Nat.cast_one] at he ⊢
      nlinarith [he]
    rw [hc] at h
    exact h

end MAC.Interleaved
