module

public import Proofs.MAC.Normalise

@[expose] public section

noncomputable section
namespace MAC
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

inductive Execution {d : ℕ} (F : X → Y) : Tree X Y d →
    ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) → Transcript X Y → Prop where
  | stop : Execution F .stop LinearMap.id []
  | instrument (I : Instrument d) (next : Fin I.outcomes → Tree X Y d)
      (i : Fin I.outcomes) {K h} : Execution F (next i) K h →
        Execution F (.instrument I next) (K.comp (I.op i)) h
  | query (p : X × Y) (next : Bool → Tree X Y d) {K h} :
      Execution F (next (answer F p)) K h →
        Execution F (.query p next) K ((p,answer F p)::h)

theorem accepted_cons_union (p : X × Y) (b : Bool) (t h : Transcript X Y) :
    accepted ((p,b)::t) ∪ accepted h = accepted t ∪ accepted ((p,b)::h) := by
  ext x
  cases b <;> simp [accepted,record,or_assoc,or_comm,or_left_comm]

theorem normalise_execution {d : ℕ} (F : X → Y) (s : Tree X Y d)
    (K : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (t : Transcript X Y)
    (he : Execution F s K t) (h : Transcript X Y) (hc : Consistent F h) :
    ∃ t', Execution F (normalise s h) K t' ∧
      accepted t' ∪ accepted h = accepted t ∪ accepted h ∧ t'.length ≤ t.length := by
  induction he generalizing h with
  | stop => exact ⟨[],.stop,rfl,le_rfl⟩
  | instrument I next i he ih =>
    obtain ⟨t',hex,hset,hlen⟩ := ih h hc
    exact ⟨t',.instrument I (fun j => normalise (next j) h) i hex,hset,hlen⟩
  | query p next he ih =>
    cases hl : lookup h p with
    | some b =>
      have hb : answer F p = b := lookup_sound F h hc p b hl
      obtain ⟨t',hex,hset,hlen⟩ := ih h hc
      refine ⟨t',?_,?_,Nat.le_trans hlen (Nat.le_succ _)⟩
      · simpa only [normalise,hl,← hb] using hex
      · rw [accepted_cons_union]
        have hr : accepted ((p,answer F p)::h) = accepted h := by
          exact record_forced h p _ (by simpa only [hb] using hl)
        simpa only [hr] using hset
    | none =>
      obtain ⟨t',hex,hset,hlen⟩ := ih ((p,answer F p)::h) (consistent_cons F h p hc)
      refine ⟨(p,answer F p)::t',?_,?_,Nat.succ_le_succ hlen⟩
      · simpa only [normalise,hl] using
          (Execution.query p (fun b => normalise (next b) ((p,b)::h)) hex)
      · simpa only [accepted_cons_union] using hset

theorem normalise_execution_empty {d : ℕ} (F : X → Y) (s : Tree X Y d)
    (K : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (t : Transcript X Y)
    (he : Execution F s K t) :
    ∃ t', Execution F (normalise s []) K t' ∧ accepted t' = accepted t ∧
      t'.length ≤ t.length := by
  simpa only [accepted,Finset.union_empty] using
    normalise_execution F s K t he [] (by intro p b h; simp at h)

end MAC
