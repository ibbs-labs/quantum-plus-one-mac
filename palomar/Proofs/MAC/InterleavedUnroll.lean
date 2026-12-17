module

public import Proofs.MAC.InterleavedLocal

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

def meanRelax {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (R q : ℕ)
    (p : (X → Y) → ℝ) (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ) : ℝ :=
  ∑ F,p F*relaxed read t R q F (Ψ F)

theorem mass_nonneg {n : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (read : A → Y ⊕ X) (t : Circuit A Y n)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ) : 0≤mass true q p read t Ψ := by
  induction t generalizing Ψ with
  | stop => exact le_rfl
  | instrument I next ih => exact Finset.sum_nonneg (fun i _ => ih i _)
  | quantum next ih => exact ih _
  | check mark a y next ih =>
    cases hr : read a with
    | inl z => simpa only [mass,hr] using ih (decide (z=y)) Ψ
    | inr b => simpa only [mass,hr,Bool.true_or,if_true] using add_nonneg (nodeMass_nonneg q p hp b y Ψ) (ih false Ψ)

theorem meanRelax_instrument {n : ℕ} (read : A → Y ⊕ X) (I : Instrument (queryDimension A Y n))
    (next : Fin I.outcomes → Circuit A Y n) (R q : ℕ) (p : (X → Y) → ℝ)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ) :
    meanRelax read (.instrument I next) R q p Ψ =
      ∑ i,meanRelax read (next i) R q p (fun F => I.op i (Ψ F)) := by
  simp only [meanRelax,relaxed,Finset.mul_sum]
  exact Finset.sum_comm

theorem unroll {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (q R₀ : ℕ)
    (α β : ℝ) (hα : 0≤α) (hβ : 0≤β) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hl : LocalBound (A:=A) q R₀ α β p) :
    ∀ (s R : ℕ) (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ), s≤q →
      quantumBudget t≤q-s → verificationBudget t≤R+q → R≤R₀ →
      (∀ i,(fun F => Ψ F i)∈Fourier.Vq s) →
      meanRelax read t R q p Ψ ≤ (α*R/(Fintype.card Y : ℝ))*jointEnergy p Ψ+β*mass true q p read t Ψ := by
  induction t with
  | stop =>
    intro s R Ψ hs hQ hV hR hΨ
    simp only [meanRelax,relaxed,mul_zero,Finset.sum_const_zero,mass,add_zero]
    exact mul_nonneg (by positivity) (joint_nonnegative p hp.1 Ψ)
  | instrument I next ih =>
    intro s R Ψ hs hQ hV hR hΨ
    rw [meanRelax_instrument]
    calc
      _ ≤ ∑ i,((α*R/(Fintype.card Y : ℝ))*jointEnergy p (fun F => I.op i (Ψ F))+
          β*mass true q p read (next i) (fun F => I.op i (Ψ F))) := by
        apply Finset.sum_le_sum
        intro i _
        exact ih i s R _ hs
          ((Finset.le_sup (f:=fun i=>quantumBudget (next i)) (Finset.mem_univ i)).trans hQ)
          ((Finset.le_sup (f:=fun i=>verificationBudget (next i)) (Finset.mem_univ i)).trans hV)
          hR (memory_preserves_degree s Ψ hΨ (I.op i))
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,instrument_joint_energy]; rfl
  | quantum next ih =>
    intro s R Ψ hs hQ hV hR hΨ
    have hb : quantumBudget next+1≤q-s := hQ
    have h := ih (s+1) R (knownQuery n read Ψ) (by omega) (by omega) hV hR
      (known_query_degree n s read Ψ hΨ)
    rw [known_query_energy] at h
    exact h
  | check mark a y next ih =>
    intro s R Ψ hs hQ hV hR hΨ
    have hQb (b : Bool) : quantumBudget (next b)≤q-s :=
      (Finset.le_sup (f:=fun b=>quantumBudget (next b)) (Finset.mem_univ b)).trans hQ
    have hVb (b : Bool) : verificationBudget (next b)+1≤R+q := (check_budget mark a y next b).trans hV
    cases R with
    | zero =>
      simp only [meanRelax,relaxed,mul_zero,Finset.sum_const_zero,Nat.cast_zero,zero_div,zero_mul,zero_add]
      exact mul_nonneg hβ (mass_nonneg q p hp.1 read _ Ψ)
    | succ R =>
      cases hr : read a with
      | inl z =>
        have h := ih (decide (z=y)) s R Ψ hs (hQb _) (by have hb:=hVb (decide (z=y)); omega) (by omega) hΨ
        have hE := joint_nonnegative p hp.1 Ψ
        have hc : α*(R : ℝ)/(Fintype.card Y : ℝ) ≤ α*(R+1)/(Fintype.card Y : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
        simpa only [meanRelax,relaxed,hr,mass,Nat.cast_add,Nat.cast_one] using
          h.trans (add_le_add_left (mul_le_mul_of_nonneg_right hc hE) _)
      | inr b =>
        have h := ih false s R Ψ hs (hQb false) (by have hb:=hVb false; omega) (by omega) hΨ
        have he := hl n s read (next true) hs (hQb true)
          (by have hb:=hVb true; omega) b y Ψ hΨ
        have hm : meanRelax read (.check mark a y next) (R+1) q p Ψ =
            eventPayoff q p read b y (next true) Ψ+meanRelax read (next false) R q p Ψ := by
          simp only [meanRelax,relaxed,hr,mul_add,Finset.sum_add_distrib,eventPayoff]
        rw [hm]
        calc
          _ ≤ (α/(Fintype.card Y : ℝ))*jointEnergy p Ψ+β*nodeMass q p b y Ψ+
              ((α*R/(Fintype.card Y : ℝ))*jointEnergy p Ψ+β*mass true q p read (next false) Ψ) := add_le_add he h
          _ = _ := by simp only [mass,hr,Bool.true_or,if_true,Nat.cast_add,Nat.cast_one]; ring

end MAC.Interleaved
