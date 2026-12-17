module

public import Proofs.PostSigning.SanityConstants

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem perKey_bounds {q N : ℕ} (S : ChallengeMAC2.GameStrategy X Y q N) (F : X → Y) :
    0 ≤ ChallengeMAC2.perKeyWin X Y S F ∧ ChallengeMAC2.perKeyWin X Y S F ≤ 1 := by
  unfold ChallengeMAC2.perKeyWin
  rw [←signingColumn_density,winMass_sum]
  constructor
  · exact Finset.sum_nonneg (fun j _ => (pure_win_bound q S.verification F (signingColumn S.signing j F)).1)
  · calc
      _ ≤ ∑ j, MAC.energy (signingColumn S.signing j F) :=
        Finset.sum_le_sum (fun j _ => (pure_win_bound q S.verification F (signingColumn S.signing j F)).2)
      _ = 1 := signingColumn_unit S.signing F

theorem pure_win_insufficient {q d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (hN : N ≤ q)
    (F : X → Y) (v : Fin d → ℂ) :
    ChallengeMAC2.winMass q T F ∅ (ChallengeMAC2.pureDensity v) = 0 := by
  have hb : MAC.budget (translate T (le_refl _)) + (∅ : Finset (X × Y)).card ≤ q := by
    simpa only [Finset.card_empty,Nat.add_zero] using (translate_budget T (le_refl _)).trans hN
  have hz := MAC.FirstAccept.insufficient (translate T (le_refl _)) q F
    (embed (root_le_width T) v) ∅ hb
  simpa only [translate_run] using hz

end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2

theorem sanity_game_bounds (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (q N : ℕ) (p : KeyDistribution X Y) (S : GameStrategy X Y q N) :
    (∀ F, 0 ≤ perKeyWin X Y S F ∧ perKeyWin X Y S F ≤ 1) ∧
      0 ≤ gameWin X Y p S ∧ gameWin X Y p S ≤ 1 := by
  refine ⟨BridgeMAC2.perKey_bounds S,?_,BridgeMAC2.game_le_one p S⟩
  exact Finset.sum_nonneg (fun F _ => mul_nonneg (p.nonneg F) (BridgeMAC2.perKey_bounds S F).1)

theorem sanity_mass_bounds (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (q d N : ℕ) (p : KeyDistribution X Y) (T : VerifyTree X Y d N) (Ψ : Input X Y d) :
    0 ≤ averageWinMass X Y q p T Ψ ∧ averageWinMass X Y q p T Ψ ≤ inputNormSq X Y p Ψ := by
  constructor
  · exact Finset.sum_nonneg (fun F _ => mul_nonneg (p.nonneg F) (BridgeMAC2.pure_win_bound q T F (Ψ F)).1)
  · apply Finset.sum_le_sum
    intro F _
    exact mul_le_mul_of_nonneg_left (BridgeMAC2.pure_win_bound q T F (Ψ F)).2 (p.nonneg F)

theorem sanity_too_few_queries (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (q N : ℕ) (hN : N ≤ q) (p : KeyDistribution X Y) (S : GameStrategy X Y q N) :
    gameWin X Y p S=0 := by
  rw [BridgeMAC2.game_columns]
  unfold averageWinMass
  simp only [BridgeMAC2.pure_win_insufficient _ hN,mul_zero,Finset.sum_const_zero]

end SolutionMAC2
end
