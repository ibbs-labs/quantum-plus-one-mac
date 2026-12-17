module

public import Proofs.AttackLibrary.AttackSigning.Game

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
namespace AttackSigning
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y]

theorem oracle_basis (n : ℕ) (F : Key X Y) (i : Register X Y n) :
    oracle X Y n F (EuclideanSpace.single i 1) =
      EuclideanSpace.single (i.1, i.2.1 + F i.1, i.2.2) 1 := by
  exact EuclideanSpace.piLpCongrLeft_single _ _ _

theorem conjugate_positive {n : ℕ} (U : Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n)
    (ρ : Matrix (Register X Y n) (Register X Y n) ℂ) (hρ : ρ.PosSemidef) :
    (conjugate X Y U ρ).PosSemidef := by
  exact hρ.mul_mul_conjTranspose_same _

theorem runState_positive {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y)
    (k : ℕ) (hk : k ≤ q) : (runState X Y s F k hk).PosSemidef := by
  induction k with
  | zero => exact conjugate_positive _ _ s.initial.positive
  | succ k ih => exact conjugate_positive _ _ (conjugate_positive _ _ (ih _))

theorem finalState_positive {q n : ℕ} (s : Strategy X Y q n) (F : Key X Y) :
    (finalState X Y s F).PosSemidef := runState_positive s F q le_rfl

theorem no_win_of_card (q : ℕ) (h : Fintype.card X < q+1)
    (F : Key X Y) (o : Output X Y q) : ¬wins X Y q F o := by
  intro hw
  have hc := Fintype.card_le_of_injective _ hw.1
  simp only [Fintype.card_fin] at hc
  exact (Nat.not_le_of_lt h) hc

theorem success_eq_zero_of_card {q n : ℕ} (p : KeyDistribution X Y)
    (s : Strategy X Y q n) (h : Fintype.card X < q+1) : success X Y p s = 0 := by
  classical
  simp [success, no_win_of_card q h]

theorem OPT_eq_zero_of_card (p : KeyDistribution X Y) (q : ℕ)
    (h : Fintype.card X < q+1) : OPT X Y p q = 0 := by
  have he : achievable X Y p q = {0} := by
    ext r
    constructor
    · rintro (hr | ⟨n, s, hr⟩)
      · exact hr
      · simpa [success_eq_zero_of_card p s h] using hr
    · intro hr
      exact Or.inl hr
  simp [OPT, he]

theorem P_eq_self (p : KeyDistribution X Y) (q : ℕ) (v : KeyHilbert X Y p)
    (hv : v ∈ lowDegree X Y p q) : P X Y p q v = v := by
  exact (Submodule.starProjection_eq_self_iff).mpr hv

theorem P_idempotent (p : KeyDistribution X Y) (q : ℕ) (v : KeyHilbert X Y p) :
    P X Y p q (P X Y p q v) = P X Y p q v := by
  apply P_eq_self
  exact ((lowDegree X Y p q).orthogonalProjectionOnto v).property

theorem character_mem (p : KeyDistribution X Y) (q : ℕ) (χ : Characters X Y)
    (hχ : characterWeight X Y χ ≤ q) :
    weighted X Y p (characterValue X Y χ) ∈ lowDegree X Y p q := by
  exact Submodule.subset_span ⟨χ,hχ,rfl⟩

end AttackSigning
