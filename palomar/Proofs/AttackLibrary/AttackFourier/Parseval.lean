module

public import Proofs.AttackLibrary.AttackFourier.Characters

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

theorem expectation_sum {A I : Type*} [Fintype A] [Fintype I]
    (p : A → ℝ) (f : I → A → ℂ) :
    expectation p (fun a => ∑ i, f i a) = ∑ i, expectation p (f i) := by
  simp only [expectation, Finset.smul_sum]
  exact Finset.sum_comm

theorem expectation_mul {A : Type*} [Fintype A] (p : A → ℝ) (c : ℂ) (f : A → ℂ) :
    expectation p (fun a => c * f a) = c * expectation p f := by
  simp only [expectation, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem squared_norm (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact Complex.normSq_eq_conj_mul_self.symm

theorem expectation_norm_cast {A : Type*} [Fintype A] (p : A → ℝ) (g : A → ℂ) :
    ((expectation p (fun a => ‖g a‖^2) : ℝ) : ℂ) =
      expectation p (fun a => star (g a) * g a) := by
  simp only [expectation, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.real_smul, squared_norm]

theorem finite_parseval {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [AddCommGroup Y]
    (q : ℕ) (p : (X → Y) → ℝ) (hp : probability p) (hk : KWise (2*q) p)
    (ψ : I → CharacterFamily X Y) (hinj : Function.Injective ψ)
    (hw : ∀ i, charWeight (ψ i) ≤ q) (c : I → ℂ) :
    energy p (fun F => ∑ i, c i * eval (ψ i) F) = ∑ i, ‖c i‖^2 := by
  have hex (F : X → Y) :
      star (∑ i, c i * eval (ψ i) F) * (∑ i, c i * eval (ψ i) F) =
        ∑ i, ∑ j, (star (c i) * c j) * (star (eval (ψ i) F) * eval (ψ j) F) := by
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have horth (i j : I) :
      expectation p (fun F => star (eval (ψ i) F) * eval (ψ j) F) = if i=j then 1 else 0 := by
    rw [character_orthonormality q p hp hk (ψ i) (ψ j) (hw i) (hw j)]
    simp only [hinj.eq_iff]
  have hc : expectation p (fun F =>
      star (∑ i, c i * eval (ψ i) F) * (∑ i, c i * eval (ψ i) F)) =
        ∑ i, star (c i) * c i := by
    simp_rw [hex, expectation_sum, expectation_mul, horth]
    simp
  rw [← expectation_norm_cast] at hc
  simp_rw [squared_norm] at hc
  exact_mod_cast hc

theorem span_expectation_transfer {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (k : ℕ) (p : (X → Y) → ℝ) (hp : probability p) (hk : KWise k p)
    (g : (X → Y) → ℂ) (hg : g ∈ Vq k) : expectation p g = expectation uniform g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨ψ, hw, rfl⟩ := hg
    exact moment_transfer k p hp hk _ ⟨support ψ, hw, eval_depends ψ⟩
  | zero => simp [expectation]
  | add g h hg hh ig ih =>
    simp only [expectation, Pi.add_apply, smul_add, Finset.sum_add_distrib] at *
    rw [ig, ih]
  | smul c g hg ih =>
    change expectation p (fun F => c * g F) = expectation uniform (fun F => c * g F)
    rw [expectation_mul, expectation_mul, ih]

end AttackFourier
