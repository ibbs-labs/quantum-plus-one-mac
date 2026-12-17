module

public import Proofs.AttackLibrary.AttackFourier.Parseval
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

abbrev LowCharacter (X Y : Type*) [Fintype X] [AddCommGroup Y] (q : ℕ) :=
  {ψ : CharacterFamily X Y // charWeight ψ ≤ q}

theorem character_count {Y : Type*} [Fintype Y] [AddCommGroup Y] :
    Fintype.card (AddChar Y ℂ) = Fintype.card Y := by
  exact AddChar.card_eq

theorem eval_norm {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) (F : X → Y) : ‖eval ψ F‖ = 1 := by
  exact AddChar.norm_apply (globalChar ψ) F

theorem span_representation {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (g : (X → Y) → ℂ) (hg : g ∈ Vq q) :
    ∃ c : LowCharacter X Y q → ℂ, g = fun F => ∑ ψ, c ψ * eval ψ.val F := by
  have hs : {g | ∃ ψ : CharacterFamily X Y, charWeight ψ ≤ q ∧ g = eval ψ} =
      Set.range (fun ψ : LowCharacter X Y q => eval ψ.val) := by
    ext f
    constructor
    · rintro ⟨ψ,hw,rfl⟩
      exact ⟨⟨ψ,hw⟩,rfl⟩
    · rintro ⟨ψ,rfl⟩
      exact ⟨ψ.val,ψ.property,rfl⟩
  change g ∈ Submodule.span ℂ _ at hg
  rw [hs, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨c,hc⟩ := hg
  refine ⟨c, ?_⟩
  funext F
  have h := congrFun hc F
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm

theorem span_parseval {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (p : (X → Y) → ℝ) (hp : probability p) (hk : KWise (2*q) p)
    (g : (X → Y) → ℂ) (hg : g ∈ Vq q) :
    ∃ c : LowCharacter X Y q → ℂ,
      (g = fun F => ∑ ψ, c ψ * eval ψ.val F) ∧ energy p g = ∑ ψ, ‖c ψ‖^2 := by
  obtain ⟨c,rfl⟩ := span_representation q g hg
  refine ⟨c,rfl,?_⟩
  exact finite_parseval q p hp hk (fun ψ : LowCharacter X Y q => ψ.val)
    Subtype.val_injective (fun ψ => ψ.property) c

theorem coefficient_cauchy_schwarz {I : Type*} [Fintype I]
    (c phase : I → ℂ) (hphase : ∀ i, ‖phase i‖ = 1) :
    ‖∑ i, c i * phase i‖^2 ≤ (Fintype.card I:ℝ) * ∑ i, ‖c i‖^2 := by
  have hnorm : ‖∑ i, c i * phase i‖ ≤ ∑ i, ‖c i‖ := by
    simpa only [norm_mul, hphase, mul_one] using norm_sum_le (s:=Finset.univ) (fun i => c i * phase i)
  calc
    ‖∑ i, c i * phase i‖^2 ≤ (∑ i, ‖c i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (Fintype.card I:ℝ) * ∑ i, ‖c i‖^2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => ‖c i‖))

end AttackFourier
