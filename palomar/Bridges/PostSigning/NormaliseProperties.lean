module

public import Bridges.PostSigning.Normalise

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem lookup_none_fresh (history : MAC.Transcript X Y) (pair : X × Y)
    (hn : MAC.lookup history pair = none) :
    ∀ entry ∈ history, entry.1 ≠ pair ∧ (entry.2 = true → entry.1.1 ≠ pair.1) := by
  induction history with
  | nil => simp
  | cons entry history ih =>
      rcases entry with ⟨p,b⟩
      cases b
      · simp only [MAC.lookup] at hn
        by_cases he : pair = p
        · simp only [if_pos he,Option.some_ne_none] at hn
        · simp only [if_neg he] at hn
          intro entry hm
          rcases List.mem_cons.mp hm with rfl|hm
          · exact ⟨Ne.symm he,by simp⟩
          · exact ih hn entry hm
      · simp only [MAC.lookup] at hn
        by_cases he : pair.1 = p.1
        · simp only [if_pos he,Option.some_ne_none] at hn
        · simp only [if_neg he] at hn
          intro entry hm
          rcases List.mem_cons.mp hm with rfl|hm
          · refine ⟨?_,fun _ => Ne.symm he⟩
            intro hp
            exact he (congrArg Prod.fst hp.symm)
          · exact ih hn entry hm

theorem normalTree_normalised {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (history : MAC.Transcript X Y) :
    ChallengeMAC2.Normalised (normalTree T history) history := by
  induction T generalizing history with
  | stop d N => trivial
  | instrument k dims K complete next ih => exact fun i => ih i history
  | query pair reject accept ihr iha =>
      cases he : MAC.lookup history pair with
      | none =>
          simp only [normalTree,he,ChallengeMAC2.Normalised]
          exact ⟨lookup_none_fresh history pair he,ihr _,iha _⟩
      | some b =>
          cases b
          · simpa only [normalTree,he,raiseBudget_normalised] using ihr history
          · simpa only [normalTree,he,raiseBudget_normalised] using iha history

theorem normalised_rejectDistinct {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N)
    (history : MAC.Transcript X Y) (hn : ChallengeMAC2.Normalised T history) :
    ChallengeMAC2.RejectDistinct T (history.map Prod.fst).toFinset := by
  induction T generalizing history with
  | stop d N => trivial
  | instrument k dims K complete next ih => exact fun i => ih i history (hn i)
  | query pair reject accept ihr iha =>
      refine ⟨?_,?_⟩
      · simp only [List.mem_toFinset,List.mem_map]
        rintro ⟨entry,hm,he⟩
        exact (hn.1 entry hm).1 he
      · simpa using ihr ((pair,false)::history) hn.2.1

theorem normalTree_pure {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (q : ℕ)
    (F : X → Y) (v : Fin d → ℂ) :
    ChallengeMAC2.winMass q (normalTree T []) F ∅ (ChallengeMAC2.pureDensity v) =
      ChallengeMAC2.winMass q T F ∅ (ChallengeMAC2.pureDensity v) := by
  have hs := MAC.normalise_run (translate T (le_refl _)) F []
    (by intro p b hp; cases hp) (embed (root_le_width T) v) (MAC.wins q)
  rw [←translate_normalTree T [] (le_refl _)] at hs
  simpa only [MAC.accepted,translate_run] using hs

theorem psd_columns {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) :
    ∑j, ChallengeMAC2.pureDensity (fun i => MacProofs.psdSqrt hρ i j) = ρ := by
  have hm : MacProofs.psdSqrt hρ * (MacProofs.psdSqrt hρ).conjTranspose = ρ := by
    rw [(MacProofs.psdSqrt_posSemidef hρ).isHermitian,MacProofs.psdSqrt_mul_self hρ]
  ext i j
  simpa only [Matrix.sum_apply,ChallengeMAC2.pureDensity,Matrix.mul_apply,Matrix.conjTranspose_apply] using
    congrArg (fun A => A i j) hm

theorem normalTree_psd {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N) (q : ℕ)
    (F : X → Y) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) :
    ChallengeMAC2.winMass q (normalTree T []) F ∅ ρ = ChallengeMAC2.winMass q T F ∅ ρ := by
  have he := psd_columns ρ hρ
  calc
    _ = ChallengeMAC2.winMass q (normalTree T []) F ∅
        (∑j, ChallengeMAC2.pureDensity (fun i => MacProofs.psdSqrt hρ i j)) := congrArg _ he.symm
    _ = ∑j, ChallengeMAC2.winMass q (normalTree T []) F ∅
        (ChallengeMAC2.pureDensity (fun i => MacProofs.psdSqrt hρ i j)) := winMass_sum _ _ _ _ _
    _ = ∑j, ChallengeMAC2.winMass q T F ∅ (ChallengeMAC2.pureDensity (fun i => MacProofs.psdSqrt hρ i j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact normalTree_pure T q F _
    _ = ChallengeMAC2.winMass q T F ∅ (∑j, ChallengeMAC2.pureDensity (fun i => MacProofs.psdSqrt hρ i j)) :=
      (winMass_sum _ _ _ _ _).symm
    _ = _ := congrArg _ he

end BridgeMAC2
end
