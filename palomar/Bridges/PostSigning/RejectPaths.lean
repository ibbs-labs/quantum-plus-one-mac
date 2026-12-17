module

public import Bridges.PostSigning.EventMass

@[expose] public section

noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem translate_rejectPaths {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) {D : ℕ}
    (h : treeWidth T ≤ D) (seen : Finset (X × Y)) (hd : ChallengeMAC2.RejectDistinct T seen)
    (ps : List (X × Y)) (hp : MAC.RejectPath (translate T h) ps) :
    ps.Nodup ∧ ∀p∈ps, p∉seen := by
  induction T generalizing D seen ps with
  | stop d N => cases hp; simp
  | instrument k dims K complete next ih =>
      simp only [translate] at hp
      cases hp with
      | instrument _ _ j hp =>
          cases j using Fin.cases with
          | zero => cases hp; simp
          | succ i =>
              exact ih i ((Finset.le_sup (f:=fun j => treeWidth (next j)) (Finset.mem_univ i)).trans
                ((le_max_right _ _).trans h)) seen (hd i) ps hp
  | query pair reject accept ihr iha =>
      simp only [translate] at hp
      cases hp with
      | query _ _ hp =>
          obtain ⟨hn,ha⟩ := ihr ((le_max_left _ _).trans ((le_max_right _ _).trans h))
            (insert pair seen) hd.2 _ hp
          constructor
          · exact List.nodup_cons.mpr ⟨fun hm => ha pair hm (by simp),hn⟩
          · intro a hm
            rcases List.mem_cons.mp hm with rfl|hm
            · exact hd.1
            · exact fun hs => ha a hm (Finset.mem_insert_of_mem hs)

end BridgeMAC2
end
