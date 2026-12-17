module

public import Proofs.MAC.LocalExpectation
public import Proofs.MAC.Characters
public import Proofs.MAC.Sesquilinear

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC
open Moments
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def eventGapWeight (p : (X → Y) → ℝ) (a : X) (y : Y) (F : X → Y) : ℂ :=
  (if F a = y then (p F : ℂ) else 0) -
    ((1 / (Fintype.card Y : ℝ) : ℝ) : ℂ) * (p F : ℂ)

theorem event_gap_identity (p : (X → Y) → ℝ) (a : X) (y : Y) (f g : (X → Y) → ℂ) :
    weightedPair (eventGapWeight p a y) f g =
      finiteExpectation p (fun F => if F a = y then star (f F) * g F else 0) -
      (1 / (Fintype.card Y : ℝ)) • finiteExpectation p (fun F => star (f F) * g F) := by
  simp only [weightedPair,eventGapWeight,finiteExpectation,RCLike.real_smul_eq_coe_mul,
    sub_mul,Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro F _
    by_cases h : F a = y <;> simp [h]
  · apply Finset.sum_congr rfl
    intro F _
    exact mul_assoc _ _ _

variable [AddCommGroup Y]

def avoiding (q : ℕ) (a : X) : Submodule ℂ ((X → Y) → ℂ) :=
  Submodule.span ℂ {g | ∃ ψ : Fourier.CharacterFamily X Y,
    Fourier.charWeight ψ ≤ q ∧ ψ a = 1 ∧ g = Fourier.eval ψ}

theorem avoiding_generator_gap (q : ℕ) (p : (X → Y) → ℝ) (hp : probabilityWeight p)
    (hk : KWiseUniform (2*q+1) p) (a : X) (y : Y)
    (ψ φ : Fourier.CharacterFamily X Y) (hψ : Fourier.charWeight ψ ≤ q)
    (hφ : Fourier.charWeight φ ≤ q) (haψ : ψ a = 1) (haφ : φ a = 1) :
    weightedPair (eventGapWeight p a y) (Fourier.eval ψ) (Fourier.eval φ) = 0 := by
  have hs : (Fourier.support ψ ∪ Fourier.support φ).card ≤ 2*q :=
    (Finset.card_union_le _ _).trans (by change Fourier.charWeight ψ + Fourier.charWeight φ ≤ 2*q; omega)
  have ha : a ∉ Fourier.support ψ ∪ Fourier.support φ := by
    simp [Fourier.support,haψ,haφ]
  have hd : DependsOn (Fourier.support ψ ∪ Fourier.support φ)
      (fun F => star (Fourier.eval ψ F) * Fourier.eval φ F) := by
    intro F G h
    change star (Fourier.eval ψ F) * Fourier.eval φ F =
      star (Fourier.eval ψ G) * Fourier.eval φ G
    rw [Fourier.eval_depends ψ F G (fun x hx => h x (Finset.mem_union_left _ hx)),
      Fourier.eval_depends φ F G (fun x hx => h x (Finset.mem_union_right _ hx))]
  have H := coordinate_event_decoupling p hp (2*q) hk a y
    (fun F => star (Fourier.eval ψ F) * Fourier.eval φ F)
    (Fourier.support ψ ∪ Fourier.support φ) hs ha hd
  rw [event_gap_identity]
  exact sub_eq_zero.mpr H

theorem avoiding_pair_gap (q : ℕ) (p : (X → Y) → ℝ) (hp : probabilityWeight p)
    (hk : KWiseUniform (2*q+1) p) (a : X) (y : Y)
    (f g : (X → Y) → ℂ) (hf : f ∈ avoiding q a) (hg : g ∈ avoiding q a) :
    weightedPair (eventGapWeight p a y) f g = 0 := by
  apply weightedPair_span (eventGapWeight p a y) _ _ ?_ f g hf hg
  rintro f ⟨ψ,hψ,haψ,rfl⟩ g ⟨φ,hφ,haφ,rfl⟩
  exact avoiding_generator_gap q p hp hk a y ψ φ hψ hφ haψ haφ

def quadratic {d : ℕ} (M : Fin d → Fin d → ℂ) (v : Fin d → ℂ) : ℂ :=
  ∑ i, ∑ j, star (v i) * M i j * v j

theorem quadratic_weighted {d : ℕ} (w : (X → Y) → ℂ)
    (M : Fin d → Fin d → ℂ) (Ψ : (X → Y) → Fin d → ℂ) :
    (∑ F, w F * quadratic M (Ψ F)) =
      ∑ i, ∑ j, M i j * weightedPair w (fun F => Ψ F i) (fun F => Ψ F j) := by
  simp only [quadratic,weightedPair,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro F _; ring

theorem lemma52 {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : probabilityWeight p)
    (hk : KWiseUniform (2*q+1) p) (a : X) (y : Y)
    (M : Fin d → Fin d → ℂ) (Ψ : (X → Y) → Fin d → ℂ)
    (hΨ : ∀ i, (fun F => Ψ F i) ∈ avoiding q a) :
    finiteExpectation p (fun F => if F a = y then quadratic M (Ψ F) else 0) =
      (1 / (Fintype.card Y : ℝ)) • finiteExpectation p (fun F => quadratic M (Ψ F)) := by
  have hz : (∑ F, eventGapWeight p a y F * quadratic M (Ψ F)) = 0 := by
    rw [quadratic_weighted]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [avoiding_pair_gap q p hp hk a y _ _ (hΨ i) (hΨ j),mul_zero]
  have H := event_gap_identity p a y (fun _ => 1) (fun F => quadratic M (Ψ F))
  simp only [weightedPair,star_one,one_mul] at H
  rw [hz] at H
  exact sub_eq_zero.mp H.symm

end MAC
