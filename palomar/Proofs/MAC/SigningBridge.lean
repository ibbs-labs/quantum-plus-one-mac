module

public import Proofs.MAC.SigningPurification
public import Proofs.MAC.NormalizedBound

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Signing
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

abbrev PurifiedRegister (X Y : Type) [Fintype X] [Fintype Y] (n : ℕ) :=
  Register X Y n × Register X Y n

abbrev privateDimension (X Y : Type) [Fintype X] [Fintype Y] (n : ℕ) : ℕ :=
  Fintype.card (PurifiedRegister X Y n)

@[irreducible] def postState {q n : ℕ} (s : Strategy X Y q n) :
    (X → Y) → Fin (privateDimension X Y n) → ℂ := fun F k =>
  let ij := (Fintype.equivFin (PurifiedRegister X Y n)).symm k
  vectorMatrix s F q le_rfl ij.1 ij.2

theorem postState_degree {q n : ℕ} (s : Strategy X Y q n) :
    ∀ k, (fun F => postState s F k) ∈ Fourier.Vq q := by
  intro k
  unfold postState vectorMatrix
  exact runVector_degree s (initialColumn s ((Fintype.equivFin (PurifiedRegister X Y n)).symm k).2)
    q le_rfl ((Fintype.equivFin (PurifiedRegister X Y n)).symm k).1

theorem postState_density {q n : ℕ} (s : Strategy X Y q n) (F : X → Y)
    (i i' : Register X Y n) :
    (∑ j, vectorMatrix s F q le_rfl i j * star (vectorMatrix s F q le_rfl i' j)) =
      finalState X Y s F i i' := by
  rw [finalState,runState_factor]
  rfl

theorem postState_unit {q n : ℕ} (s : Strategy X Y q n) (F : X → Y) :
    MAC.energy (postState s F) = 1 := by
  unfold MAC.energy postState
  calc
    _ = ∑ ij : PurifiedRegister X Y n, Complex.normSq (vectorMatrix s F q le_rfl ij.1 ij.2) := by
      apply Fintype.sum_equiv (Fintype.equivFin (PurifiedRegister X Y n)).symm
      intro k; rfl
    _ = ∑ i, ∑ j, ‖vectorMatrix s F q le_rfl i j‖^2 := by
      rw [Fintype.sum_prod_type]
      simp only [Complex.normSq_eq_norm_sq]
    _ = (Matrix.trace (finalState X Y s F)).re := by
      rw [finalState,runState_factor]
      exact (factor_trace _).symm
    _ = 1 := by rw [finalState_trace]; rfl

theorem post_signing_game_K {q n N : ℕ} (s : Strategy X Y q n)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (v : MAC.Strategy X Y (privateDimension X Y n) N) :
    MAC.success q p (postState s) v ≤ min 1 (Bounds.K q*(N-q : ℕ)/(Fintype.card Y : ℝ)) :=
  Bounds.normalized_input_K q p hp hk (postState s) (postState_degree s) (postState_unit s) v

theorem post_signing_game_Kstar {q n N : ℕ} (s : Strategy X Y q n)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q+1) p)
    (v : MAC.Strategy X Y (privateDimension X Y n) N) :
    MAC.success q p (postState s) v ≤ min 1 (Bounds.Kstar q*(N-q : ℕ)/(Fintype.card Y : ℝ)) :=
  Bounds.normalized_input_Kstar q p hp hk (postState s) (postState_degree s) (postState_unit s) v

end MAC.Signing
