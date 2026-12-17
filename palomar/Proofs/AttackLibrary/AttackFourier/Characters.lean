module

public import Proofs.AttackLibrary.AttackFourier.Definitions
public import Proofs.AttackLibrary.AttackMoments.Expectation
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.Normed.Ring.Lemmas

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

theorem moment_transfer {X Y V : Type*} [Fintype X] [Fintype Y]
    [AddCommMonoid V] [Module ℝ V] (k : ℕ) (p : (X → Y) → ℝ)
    (hp : probability p) (hk : KWise k p) (f : (X → Y) → V)
    (hf : ∃ S : Finset X, S.card ≤ k ∧ DependsOn S f) :
    expectation p f = expectation uniform f := by
  classical
  exact AttackMoments.finite_expectation_transfer k p hp hk f hf

def globalChar {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) : AddChar (X → Y) ℂ where
  toFun := eval ψ
  map_zero_eq_one' := by simp [eval]
  map_add_eq_mul' F G := by simp [eval, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem eval_single {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) (x : X) (y : Y) :
    eval ψ (Pi.single x y) = ψ x y := by
  classical
  unfold eval
  rw [Finset.prod_eq_single x]
  · simp [Pi.single_apply]
  · intro b hb hbx
    simp [Pi.single_apply, hbx]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

theorem globalChar_injective {X Y : Type*} [Fintype X] [AddCommGroup Y] :
    Function.Injective (globalChar (X:=X) (Y:=Y)) := by
  classical
  intro ψ φ h
  funext x
  apply AddChar.ext
  intro y
  have he := congrArg (fun χ : AddChar (X → Y) ℂ => χ (Pi.single x y)) h
  change eval ψ (Pi.single x y) = eval φ (Pi.single x y) at he
  simpa only [eval_single] using he

theorem eval_depends {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) : DependsOn (support ψ) (eval ψ) := by
  classical
  intro F G h
  apply Finset.prod_congr rfl
  intro x hx
  by_cases he : ψ x = 1
  · simp [he]
  · rw [h x (by simp [support, he])]

theorem pair_depends {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ φ : CharacterFamily X Y) :
    DependsOn (support ψ ∪ support φ) (fun F => star (eval ψ F) * eval φ F) := by
  classical
  intro F G h
  change star (eval ψ F) * eval φ F = star (eval ψ G) * eval φ G
  rw [eval_depends ψ F G (fun x hx => h x (Finset.mem_union_left _ hx)),
      eval_depends φ F G (fun x hx => h x (Finset.mem_union_right _ hx))]

theorem uniform_character {A : Type*} [AddCommGroup A] [Fintype A]
    (χ : AddChar A ℂ) : expectation uniform (fun a => χ a) = if χ = 1 then 1 else 0 := by
  classical
  unfold expectation uniform
  rw [← Finset.smul_sum]
  by_cases h : χ = 1
  · rw [if_pos h, AddChar.sum_eq_card_of_eq_one h]
    simp [Complex.real_smul, Fintype.card_ne_zero]
  · rw [if_neg h, AddChar.sum_eq_zero_of_ne_one h, smul_zero]

theorem pair_uniform {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (ψ φ : CharacterFamily X Y) :
    expectation uniform (fun F => star (eval ψ F) * eval φ F) = if ψ = φ then 1 else 0 := by
  classical
  have hf (F : X → Y) : star (eval ψ F) * eval φ F = ((globalChar ψ)⁻¹ * globalChar φ) F := by
    simp only [AddChar.mul_apply, AddChar.inv_apply, AddChar.map_neg_eq_inv]
    rw [RCLike.inv_eq_conj (AddChar.norm_apply (globalChar ψ) F)]
    rfl
  simp_rw [hf]
  rw [uniform_character]
  have he : (globalChar ψ)⁻¹ * globalChar φ = 1 ↔ ψ = φ := by
    rw [inv_mul_eq_one]
    exact globalChar_injective.eq_iff
  simp only [he]

theorem character_orthonormality {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (p : (X → Y) → ℝ) (hp : probability p) (hk : KWise (2*q) p)
    (ψ φ : CharacterFamily X Y) (hψ : charWeight ψ ≤ q) (hφ : charWeight φ ≤ q) :
    expectation p (fun F => star (eval ψ F) * eval φ F) = if ψ = φ then 1 else 0 := by
  classical
  have hs : (support ψ ∪ support φ).card ≤ 2*q :=
    (Finset.card_union_le _ _).trans (by change charWeight ψ + charWeight φ ≤ 2*q; omega)
  rw [moment_transfer (2*q) p hp hk _ ⟨_, hs, pair_depends ψ φ⟩]
  exact pair_uniform ψ φ

end AttackFourier
