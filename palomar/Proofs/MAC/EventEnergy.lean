module

public import Proofs.MAC.MemoryAction
public import Proofs.MAC.KnownCoordinate

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Bounds
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem kwise_mono {p : (X → Y) → ℝ} {j k : ℕ} (hk : Fourier.KWise k p) (hj : j ≤ k) :
    Fourier.KWise j p := fun S hS a => hk S (hS.trans hj) a

theorem quadratic_identity {d : ℕ} (v : Fin d → ℂ) :
    quadratic (fun i j : Fin d => if i=j then 1 else 0) v = (energy v : ℂ) := by
  simp only [quadratic,energy,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul,mul_ite,← Complex.normSq_eq_conj_mul_self]

theorem avoiding_event_energy {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ)
    (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (a : X) (y : Y) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ avoiding q a) :
    (∑ F, p F * (if F a=y then energy (Ψ F) else 0)) =
      (1/(Fintype.card Y : ℝ)) * Coefficients.jointEnergy p Ψ := by
  have h := lemma52 q p hp hk a y (fun i j : Fin d => if i=j then 1 else 0) Ψ hΨ
  have hr := congrArg Complex.re h
  simp only [quadratic_identity,Moments.finiteExpectation,Complex.re_sum,Complex.smul_re,
    apply_ite,Complex.ofReal_re,Complex.zero_re,smul_eq_mul] at hr
  simpa only [Coefficients.jointEnergy_eq,mul_ite,mul_zero] using hr

theorem fill_on_event (a : X) (y : Y) (F : X → Y) (h : F a=y) :
    fill a y (outside a F) = F := by
  funext x
  by_cases hx : x=a <;> simp [fill,outside,hx,h]

theorem event_expectation (p : (X → Y) → ℝ) (a : X) (y : Y) (f : (X → Y) → ℝ) :
    (∑ F, p F * (if F a=y then f F else 0)) =
      (1/(Fintype.card Y : ℝ)) * ∑ G, conditioned p a y G * f (fill a y G) := by
  have h := conditioned_expectation p a y (fun G => f (fill a y G))
  have he : (fun F => if F a=y then f (fill a y (outside a F)) else 0) =
      (fun F => if F a=y then f F else 0) := by
    funext F
    by_cases ha : F a=y
    · simp only [ha,if_true,fill_on_event a y F ha]
    · simp only [ha,if_false]
  rw [he] at h
  simp only [Moments.finiteExpectation,smul_eq_mul] at h
  rw [h]
  have hm : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end MAC.Bounds
