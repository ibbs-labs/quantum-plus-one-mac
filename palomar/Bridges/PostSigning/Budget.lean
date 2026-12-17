module

public import Bridges.PostSigning.RejectEffects

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem raiseBudget_width {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (M : ℕ) (h : N ≤ M) :
    treeWidth (raiseBudget T M h) = treeWidth T := by
  induction T generalizing M with
  | stop d N => rfl
  | instrument k dims K complete next ih => simp only [raiseBudget,treeWidth,ih]
  | query pair reject accept ihr iha =>
      cases M with
      | zero => omega
      | succ m => simp only [raiseBudget,treeWidth,ihr,iha]

theorem raiseBudget_normalised {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (M : ℕ) (h : N ≤ M)
    (history : List ((X × Y) × Bool)) :
    ChallengeMAC2.Normalised (raiseBudget T M h) history ↔ ChallengeMAC2.Normalised T history := by
  induction T generalizing M history with
  | stop d N => rfl
  | instrument k dims K complete next ih => simp only [raiseBudget,ChallengeMAC2.Normalised,ih]
  | query pair reject accept ihr iha =>
      cases M with
      | zero => omega
      | succ m => simp only [raiseBudget,ChallengeMAC2.Normalised,ihr,iha]

theorem raiseBudget_queries {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (M : ℕ) (h : N ≤ M)
    (F : X → Y) (seed : List ℕ) :
    ChallengeMAC2.queriesUsed (raiseBudget T M h) F seed = ChallengeMAC2.queriesUsed T F seed := by
  induction T generalizing M seed with
  | stop d N => rfl
  | instrument k dims K complete next ih =>
      cases seed <;> simp only [raiseBudget,ChallengeMAC2.queriesUsed,ih]
  | query pair reject accept ihr iha =>
      cases M with
      | zero => omega
      | succ m => simp only [raiseBudget,ChallengeMAC2.queriesUsed,ihr,iha]

theorem translate_raiseBudget {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (M : ℕ) (h : N ≤ M)
    {D : ℕ} (hw : treeWidth (raiseBudget T M h) ≤ D) :
    translate (raiseBudget T M h) hw = translate T ((raiseBudget_width T M h).symm.trans_le hw) := by
  induction T generalizing M D with
  | stop d N => rfl
  | instrument k dims K complete next ih =>
      simp only [raiseBudget,translate]
      congr 1
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · exact ih i M h _
  | query pair reject accept ihr iha =>
      cases M with
      | zero => omega
      | succ m =>
          simp only [raiseBudget,translate]
          congr 1
          funext b
          cases b
          · exact ihr m _ _
          · exact iha m _ _

end BridgeMAC2
end
