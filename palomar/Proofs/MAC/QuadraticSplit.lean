module

public import Proofs.MAC.Verification

@[expose] public section

open scoped BigOperators
noncomputable section
namespace MAC
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem scalar_young (t : ℝ) (ht : 0 < t) (u v : ℂ) :
    Complex.normSq (u+v) ≤ (1+1/t)*Complex.normSq u + (1+t)*Complex.normSq v := by
  simp only [Complex.normSq_eq_norm_sq]
  calc
    ‖u+v‖^2 ≤ (‖u‖+‖v‖)^2 := by gcongr; exact norm_add_le u v
    _ ≤ _ := by
      apply (mul_le_mul_iff_right₀ ht).mp
      field_simp
      nlinarith [sq_nonneg (‖u‖ - t*‖v‖)]

theorem energy_young {d : ℕ} (t : ℝ) (ht : 0 < t) (u v : Fin d → ℂ) :
    energy (u+v) ≤ (1+1/t)*energy u + (1+t)*energy v := by
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply]
  exact Finset.sum_le_sum fun i _ => scalar_young t ht (u i) (v i)

theorem run_young {d : ℕ} (s : Tree X Y d) (F : X → Y) (t : ℝ) (ht : 0 < t)
    (u v : Fin d → ℂ) (f : Finset (X × Y) → ℝ) (hf : ∀ A, 0 ≤ f A)
    (A : Finset (X × Y)) :
    run s F (u+v) f A ≤ (1+1/t)*run s F u f A + (1+t)*run s F v f A := by
  induction s generalizing u v A with
  | stop =>
    simpa only [run,add_mul,mul_assoc] using mul_le_mul_of_nonneg_right (energy_young t ht u v) (hf A)
  | instrument I next ih =>
    simp only [run,map_add,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ _ A
  | query p next ih => exact ih _ u v _

end MAC
