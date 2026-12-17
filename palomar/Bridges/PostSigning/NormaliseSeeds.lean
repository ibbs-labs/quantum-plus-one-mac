module

public import Bridges.PostSigning.NormaliseProperties

@[expose] public section

open scoped ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem map_succ_some (o : Option ℕ) (n : ℕ) (h : o.map (fun m => m+1) = some n) :
    ∃m, o=some m ∧ n=m+1 := by
  cases o with
  | none => simp at h
  | some m =>
      exact ⟨m,rfl,(Option.some.inj h).symm⟩

theorem normalTree_queries {d N : ℕ} (T : ChallengeMAC2.VerifyTree X Y d N)
    (history : MAC.Transcript X Y) (F : X → Y) (hc : MAC.Consistent F history)
    (seed : List ℕ) (n : ℕ) (hn : ChallengeMAC2.queriesUsed T F seed = some n) :
    ∃n', ChallengeMAC2.queriesUsed (normalTree T history) F seed = some n' ∧ n' ≤ n := by
  induction T generalizing history seed n with
  | stop d N =>
      simp only [ChallengeMAC2.queriesUsed,Option.some.injEq] at hn
      exact ⟨0,rfl,by omega⟩
  | instrument k dims K complete next ih =>
      cases seed with
      | nil => simp [ChallengeMAC2.queriesUsed] at hn
      | cons i rest =>
          by_cases hi : i<k
          · have hh : ChallengeMAC2.queriesUsed (next ⟨i,hi⟩) F rest = some n := by
              simpa only [ChallengeMAC2.queriesUsed,dif_pos hi] using hn
            obtain ⟨n',hn',hle⟩ := ih ⟨i,hi⟩ history hc rest n hh
            refine ⟨n',?_,hle⟩
            simpa only [normalTree,ChallengeMAC2.queriesUsed,dif_pos hi] using hn'
          · simp [ChallengeMAC2.queriesUsed,hi] at hn
  | query pair reject accept ihr iha =>
      cases he : MAC.lookup history pair with
      | none =>
          by_cases hf : F pair.1 = pair.2
          · have hh : (ChallengeMAC2.queriesUsed accept F seed).map (fun m => m+1) = some n := by
              simpa only [ChallengeMAC2.queriesUsed,if_pos hf] using hn
            obtain ⟨m,hm,hmn⟩ := map_succ_some _ n hh
            have hc' : MAC.Consistent F ((pair,true)::history) := by
              simpa only [MAC.answer,hf,decide_true] using MAC.consistent_cons F history pair hc
            obtain ⟨m',hm',hle⟩ := iha ((pair,true)::history) hc' seed m hm
            refine ⟨m'+1,?_,by omega⟩
            simp only [normalTree,he,ChallengeMAC2.queriesUsed,if_pos hf,hm',Option.map_some]
          · have hh : (ChallengeMAC2.queriesUsed reject F seed).map (fun m => m+1) = some n := by
              simpa only [ChallengeMAC2.queriesUsed,if_neg hf] using hn
            obtain ⟨m,hm,hmn⟩ := map_succ_some _ n hh
            have hc' : MAC.Consistent F ((pair,false)::history) := by
              simpa only [MAC.answer,hf,decide_false] using MAC.consistent_cons F history pair hc
            obtain ⟨m',hm',hle⟩ := ihr ((pair,false)::history) hc' seed m hm
            refine ⟨m'+1,?_,by omega⟩
            simp only [normalTree,he,ChallengeMAC2.queriesUsed,if_neg hf,hm',Option.map_some]
      | some b =>
          have hb := MAC.lookup_sound F history hc pair b he
          cases b
          · have hf : F pair.1 ≠ pair.2 := by simpa only [MAC.answer,decide_eq_false_iff_not] using hb
            have hh : (ChallengeMAC2.queriesUsed reject F seed).map (fun m => m+1) = some n := by
              simpa only [ChallengeMAC2.queriesUsed,if_neg hf] using hn
            obtain ⟨m,hm,hmn⟩ := map_succ_some _ n hh
            obtain ⟨m',hm',hle⟩ := ihr history hc seed m hm
            refine ⟨m',?_,by omega⟩
            simpa only [normalTree,he,raiseBudget_queries] using hm'
          · have hf : F pair.1 = pair.2 := by simpa only [MAC.answer,decide_eq_true_eq] using hb
            have hh : (ChallengeMAC2.queriesUsed accept F seed).map (fun m => m+1) = some n := by
              simpa only [ChallengeMAC2.queriesUsed,if_pos hf] using hn
            obtain ⟨m,hm,hmn⟩ := map_succ_some _ n hh
            obtain ⟨m',hm',hle⟩ := iha history hc seed m hm
            refine ⟨m',?_,by omega⟩
            simpa only [normalTree,he,raiseBudget_queries] using hm'

end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem normalisation_wlog (d N : ℕ) (T : VerifyTree X Y d N) :
    ∃ T' : VerifyTree X Y d N, Normalised T' [] ∧ RejectDistinct T' ∅ ∧ noMoreQueries T T' ∧
      ∀ q F (ρ : Matrix (Fin d) (Fin d) ℂ), ρ.PosSemidef → winMass q T' F ∅ ρ = winMass q T F ∅ ρ := by
  refine ⟨BridgeMAC2.normalTree T [],BridgeMAC2.normalTree_normalised T [],?_,?_,?_⟩
  · simpa using BridgeMAC2.normalised_rejectDistinct (BridgeMAC2.normalTree T []) []
      (BridgeMAC2.normalTree_normalised T [])
  · intro F seed n hn
    exact BridgeMAC2.normalTree_queries T [] F (by intro p b hp; cases hp) seed n hn
  · intro q F ρ hρ
    exact BridgeMAC2.normalTree_psd T q F ρ hρ

end SolutionMAC2
end
