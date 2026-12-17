module

public import Bridges.PostSigning.Budget

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def normalTree {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N)
    (history : MAC.Transcript X Y) : ChallengeMAC2.VerifyTree X Y d N :=
  match T with
  | .stop d N => .stop d N
  | .instrument k dims K complete next =>
      .instrument k dims K complete (fun i => normalTree (next i) history)
  | .query pair reject accept =>
      match MAC.lookup history pair with
      | none => .query pair (normalTree reject ((pair,false)::history))
          (normalTree accept ((pair,true)::history))
      | some false => raiseBudget (normalTree reject history) _ (Nat.le_succ _)
      | some true => raiseBudget (normalTree accept history) _ (Nat.le_succ _)

theorem normalTree_width {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (history : MAC.Transcript X Y) :
    treeWidth (normalTree T history) ≤ treeWidth T := by
  induction T generalizing history with
  | stop d N => exact le_rfl
  | instrument k dims K complete next ih =>
      simp only [normalTree,treeWidth]
      apply max_le_max le_rfl
      apply Finset.sup_le
      intro i hi
      exact (ih i history).trans (Finset.le_sup (f:=fun j => treeWidth (next j)) hi)
  | query pair reject accept ihr iha =>
      cases he : MAC.lookup history pair with
      | none =>
          simp only [normalTree,he,treeWidth]
          exact max_le_max le_rfl (max_le_max (ihr _) (iha _))
      | some b =>
          cases b
          · simp only [normalTree,he,raiseBudget_width,treeWidth]
            exact (ihr history).trans ((le_max_left _ _).trans (le_max_right _ _))
          · simp only [normalTree,he,raiseBudget_width,treeWidth]
            exact (iha history).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem translate_normalTree {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (history : MAC.Transcript X Y)
    {D : ℕ} (h : treeWidth T ≤ D) :
    translate (normalTree T history) ((normalTree_width T history).trans h) =
      MAC.normalise (translate T h) history := by
  induction T generalizing D history with
  | stop d N => rfl
  | instrument k dims K complete next ih =>
      simp only [normalTree,translate,MAC.normalise]
      congr 1
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · exact ih i history ((Finset.le_sup (f:=fun j => treeWidth (next j)) (Finset.mem_univ i)).trans
          ((le_max_right _ _).trans h))
  | query pair reject accept ihr iha =>
      have hr : treeWidth reject ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans h)
      have ha : treeWidth accept ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans h)
      cases he : MAC.lookup history pair with
      | none =>
          simp only [normalTree,he,translate,MAC.normalise,he]
          congr 1
          funext b
          cases b
          · exact ihr ((pair,false)::history) hr
          · exact iha ((pair,true)::history) ha
      | some b =>
          cases b
          · simp only [normalTree,he,translate_raiseBudget,translate,MAC.normalise,he,Bool.false_eq_true,↓reduceIte]
            exact ihr history hr
          · simp only [normalTree,he,translate_raiseBudget,translate,MAC.normalise,he,↓reduceIte]
            exact iha history ha

end BridgeMAC2
end
