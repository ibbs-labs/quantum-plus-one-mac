module

public import Bridges.PostSigning.Mixed

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem game_columns (p : ChallengeMAC2.KeyDistribution X Y) {q N : ℕ}
    (S : ChallengeMAC2.GameStrategy X Y q N) :
    ChallengeMAC2.gameWin X Y p S = ∑ j,
      ChallengeMAC2.averageWinMass X Y q p S.verification (signingColumn S.signing j) := by
  unfold ChallengeMAC2.gameWin ChallengeMAC2.perKeyWin ChallengeMAC2.averageWinMass
  simp_rw [←signingColumn_density,winMass_sum,Finset.mul_sum]
  exact Finset.sum_comm

theorem column_input_total (p : ChallengeMAC2.KeyDistribution X Y) {q n : ℕ}
    (S : ChallengeMAC2.Signing X Y q n) :
    ∑ j, ChallengeMAC2.inputNormSq X Y p (signingColumn S j) = 1 := by
  unfold ChallengeMAC2.inputNormSq
  rw [Finset.sum_comm]
  calc
    _ = ∑ F, p.mass F * ∑ j, MAC.energy (signingColumn S j F) := by
      apply Finset.sum_congr rfl
      intro F _
      rw [Finset.mul_sum]
      rfl
    _ = 1 := by simp only [signingColumn_unit,mul_one]; exact p.total

theorem game_le_one (p : ChallengeMAC2.KeyDistribution X Y) {q N : ℕ}
    (S : ChallengeMAC2.GameStrategy X Y q N) : ChallengeMAC2.gameWin X Y p S ≤ 1 := by
  rw [game_columns,←column_input_total p S.signing]
  apply Finset.sum_le_sum
  intro j _
  unfold ChallengeMAC2.averageWinMass ChallengeMAC2.inputNormSq
  apply Finset.sum_le_sum
  intro F _
  exact mul_le_mul_of_nonneg_left (pure_win_bound q S.verification F (signingColumn S.signing j F)).2
    (p.nonneg F)

end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem theoremLstar_game (p : KeyDistribution X Y) (q N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (S : GameStrategy X Y q N) :
    gameWin X Y p S ≤ min 1 (K q * (N-q:ℕ)/(Fintype.card Y:ℝ)) := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  apply le_min (BridgeMAC2.game_le_one p S)
  rw [BridgeMAC2.game_columns]
  calc
    _ ≤ ∑ j, (K q * (N-q:ℕ)/(Fintype.card Y:ℝ)) *
        inputNormSq X Y p (BridgeMAC2.signingColumn S.signing j) := by
      apply Finset.sum_le_sum
      intro j _
      exact theoremLstar_K X Y p q _ N hp _
        (BridgeMAC2.lowInput_of_vq p _ (BridgeMAC2.signingColumn_degree S.signing j)) S.verification
    _ = _ := by rw [←Finset.mul_sum,BridgeMAC2.column_input_total,mul_one]

end SolutionMAC2
end
