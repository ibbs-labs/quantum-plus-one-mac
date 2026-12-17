module

public import Proofs.MAC.LocalEstimate

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Bounds
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem assembled_bound {d : ℕ} (s : Tree X Y d) (q N : ℕ) (hs : budget s ≤ N) (hq : q ≤ N)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (hl : LocalBound q (N-q) A B p) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) :
    (∑ F, p F * run s F (Ψ F) (wins q) ∅) ≤
      (A*(N-q : ℕ)/(Fintype.card Y : ℝ) + B*q)*Coefficients.jointEnergy p Ψ := by
  have hn : budget (normalise s []) ≤ (N-q)+q := by
    have h := (normalise_budget s []).trans hs
    omega
  have hstart : (∑ F, p F * run s F (Ψ F) (wins q) ∅) ≤
      meanRelax (normalise s []) (N-q) q p Ψ := by
    apply Finset.sum_le_sum
    intro F _
    apply mul_le_mul_of_nonneg_left _ (hp.1 F)
    have he := normalise_run s F [] (by simp [Consistent]) (Ψ F) (wins q)
    simp only [accepted] at he
    rw [← he]
    exact FirstAccept.first_accept_bound _ (N-q) q F (Ψ F) hn
  have hu := unroll (normalise s []) (N-q) q (N-q) A B hA hB p hp hk hl Ψ hΨ hn le_rfl
  have hm := RejectTree.lemma54 s q N p hp hk Ψ hΨ
  have hmb := mul_le_mul_of_nonneg_left hm hB
  nlinarith [hstart,hu,hmb]

theorem degree_zero : DegreeBound 0 1 := by
  intro X Y _ _ _ d N s hs p hp hk Ψ hΨ
  have h := assembled_bound s 0 N hs (by omega) 1 0 (by norm_num) (by norm_num) p hp
    (kwise_mono hk (by omega)) (local_zero N p hp hk) Ψ hΨ
  simpa using h

theorem degree_step (q : ℕ) (C : ℝ) (hC : 0 ≤ C) (IH : DegreeBound q C)
    (t : ℝ) (ht : 0<t) : DegreeBound (q+1) (1+1/t+(1+t)*(q+1)*C) := by
  intro X Y _ _ _ d N s hs p hp hk Ψ hΨ
  by_cases hq : q+1 ≤ N
  · have h := assembled_bound s (q+1) N hs hq (1+1/t)
        ((1+t)*C*(N-(q+1) : ℕ)/(Fintype.card Y : ℝ))
        (by positivity) (by positivity) p hp (kwise_mono hk (by omega))
        (local_successor q (N-(q+1)) C IH p hp hk t ht) Ψ hΨ
    convert h using 1 <;> push_cast <;> ring
  · have hz : ∀ F, run s F (Ψ F) (wins (q+1)) ∅ = 0 := by
      intro F
      exact FirstAccept.insufficient s (q+1) F (Ψ F) ∅ (by simp; omega)
    simp only [hz,mul_zero,Finset.sum_const_zero,Nat.sub_eq_zero_of_le (by omega : N ≤ q+1),
      Nat.cast_zero,mul_zero,zero_div,zero_mul]
    exact (le_refl (0 : ℝ))

def K : ℕ → ℝ
  | 0 => 1
  | q+1 => 2+2*(q+1)*K q

theorem K_nonneg (q : ℕ) : 0 ≤ K q := by
  induction q with
  | zero => norm_num [K]
  | succ q ih => simp only [K]; positivity

theorem theorem51_K (q : ℕ) : DegreeBound q (K q) := by
  induction q with
  | zero => exact degree_zero
  | succ q ih =>
    have h := degree_step q (K q) (K_nonneg q) ih 1 (by norm_num)
    simpa only [K,div_one,one_add_one_eq_two] using h

def Kstar : ℕ → ℝ
  | 0 => 1
  | q+1 => (1+Real.sqrt ((q+1)*Kstar q))^2

theorem Kstar_pos (q : ℕ) : 0 < Kstar q := by
  cases q with
  | zero => norm_num [Kstar]
  | succ q => simp only [Kstar]; positivity

theorem optimized_coefficient (a : ℝ) (ha : 0<a) :
    1+1/(1/Real.sqrt a)+(1+1/Real.sqrt a)*a = (1+Real.sqrt a)^2 := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have he := Real.sq_sqrt (le_of_lt ha)
  rw [one_div_one_div]
  field_simp
  nlinarith

theorem theorem51_Kstar (q : ℕ) : DegreeBound q (Kstar q) := by
  induction q with
  | zero => exact degree_zero
  | succ q ih =>
    have ha : 0 < ((q+1 : ℕ) : ℝ)*Kstar q := mul_pos (by positivity) (Kstar_pos q)
    have h := degree_step q (Kstar q) (le_of_lt (Kstar_pos q)) ih
      (1/Real.sqrt (((q+1 : ℕ) : ℝ)*Kstar q)) (by positivity)
    have he := optimized_coefficient (((q+1 : ℕ) : ℝ)*Kstar q) ha
    have hc : 1+1/(1/Real.sqrt (((q+1 : ℕ) : ℝ)*Kstar q))+
        (1+1/Real.sqrt (((q+1 : ℕ) : ℝ)*Kstar q))*(q+1)*Kstar q = Kstar (q+1) := by
      simp only [Kstar,Nat.cast_add,Nat.cast_one] at he ⊢
      nlinarith [he]
    rw [hc] at h
    exact h

end MAC.Bounds
