module

public import Proofs.MAC.EventEnergy
public import Proofs.MAC.QuadraticSplit
public import Proofs.MAC.ExplainedMass

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Bounds

def DegreeBound (q : ℕ) (C : ℝ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [AddCommGroup Y]
    (d N : ℕ) (s : Tree X Y d), budget s ≤ N →
    ∀ (p : (X → Y) → ℝ), Fourier.probability p → Fourier.KWise (2*q+1) p →
    ∀ (Ψ : (X → Y) → Fin d → ℂ), (∀ i, (fun F => Ψ F i) ∈ Fourier.Vq q) →
    (∑ F, p F * run s F (Ψ F) (wins q) ∅) ≤
      (C * (N-q : ℕ) / (Fintype.card Y : ℝ)) * Coefficients.jointEnergy p Ψ

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def eventPayoff {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (a : X) (y : Y)
    (s : Tree X Y d) (Ψ : (X → Y) → Fin d → ℂ) : ℝ :=
  ∑ F, p F * (if F a=y then run s F (Ψ F) (wins q) {(a,y)} else 0)

def eventMass {d : ℕ} (p : (X → Y) → ℝ) (a : X) (y : Y)
    (Ψ : (X → Y) → Fin d → ℂ) : ℝ :=
  ∑ F, p F * (if F a=y then energy (Ψ F) else 0)

theorem event_le_energy {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (a : X) (y : Y) (s : Tree X Y d)
    (Ψ : (X → Y) → Fin d → ℂ) :
    eventPayoff q p a y s Ψ ≤ eventMass p a y Ψ := by
  apply Finset.sum_le_sum
  intro F _
  apply mul_le_mul_of_nonneg_left _ (hp.1 F)
  split_ifs
  · exact (run_win_bounds s q F (Ψ F) _).2
  · exact le_rfl

theorem event_young {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (a : X) (y : Y) (s : Tree X Y d)
    (t : ℝ) (ht : 0<t) (U V : (X → Y) → Fin d → ℂ) :
    eventPayoff q p a y s (U+V) ≤
      (1+1/t)*eventPayoff q p a y s U + (1+t)*eventPayoff q p a y s V := by
  simp only [eventPayoff,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro F _
  have h := run_young s F t ht (U F) (V F) (wins q)
    (fun A => by simp only [wins]; split_ifs <;> norm_num) {(a,y)}
  by_cases ha : F a=y
  · simp only [ha,if_true,Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left h (hp.1 F)]
  · simp only [ha,if_false,mul_zero,add_zero]
    exact le_rfl

end MAC.Bounds
