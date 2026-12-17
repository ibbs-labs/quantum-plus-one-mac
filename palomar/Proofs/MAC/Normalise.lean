module

public import Proofs.MAC.Verification

@[expose] public section

open scoped BigOperators
noncomputable section
namespace MAC
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

abbrev Transcript (X Y : Type) := List ((X × Y) × Bool)

def accepted : Transcript X Y → Finset (X × Y)
  | [] => ∅
  | (p,b)::h => record (accepted h) p b

def lookup : Transcript X Y → (X × Y) → Option Bool
  | [], _ => none
  | (p,false)::h, a => if a = p then some false else lookup h a
  | (p,true)::h, a => if a.1 = p.1 then some (decide (a.2 = p.2)) else lookup h a

def Consistent (F : X → Y) (h : Transcript X Y) : Prop :=
  ∀ p b, (p,b) ∈ h → answer F p = b

theorem consistent_cons (F : X → Y) (h : Transcript X Y) (p : X × Y)
    (hc : Consistent F h) : Consistent F ((p,answer F p)::h) := by
  intro a b hab
  simp only [List.mem_cons, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl,rfl⟩ | hab
  · rfl
  · exact hc a b hab

theorem lookup_sound (F : X → Y) (h : Transcript X Y) (hc : Consistent F h)
    (p : X × Y) (b : Bool) (hb : lookup h p = some b) : answer F p = b := by
  induction h with
  | nil => simp [lookup] at hb
  | cons t h ih =>
    obtain ⟨a,c⟩ := t
    have ha := hc a c (by simp)
    have hh : Consistent F h := fun x y hm => hc x y (by simp [hm])
    cases c with
    | false =>
      by_cases he : p = a
      · subst p
        have hbf : b = false := by simpa [lookup] using hb.symm
        simpa [hbf] using ha
      · exact ih hh (by simpa [lookup,he] using hb)
    | true =>
      by_cases he : p.1 = a.1
      · have hb' : decide (p.2 = a.2) = b := by simpa [lookup,he] using hb
        rw [← hb']
        have ha' : F a.1 = a.2 := by simpa [answer] using ha
        simp [answer,he,ha',eq_comm]
      · exact ih hh (by simpa [lookup,he] using hb)

theorem lookup_true_mem (h : Transcript X Y) (p : X × Y)
    (hb : lookup h p = some true) : p ∈ accepted h := by
  induction h with
  | nil => simp [lookup] at hb
  | cons t h ih =>
    obtain ⟨a,c⟩ := t
    cases c with
    | false =>
      by_cases he : p = a
      · simp [lookup,he] at hb
      · simpa [accepted,record] using ih (by simpa [lookup,he] using hb)
    | true =>
      by_cases he : p.1 = a.1
      · have hy : p.2 = a.2 := by simpa [lookup,he] using hb
        have hp : p = a := Prod.ext he hy
        simp [accepted,record,hp]
      · have hm := ih (by simpa [lookup,he] using hb)
        simp [accepted,record,hm]

theorem record_forced (h : Transcript X Y) (p : X × Y) (b : Bool)
    (hb : lookup h p = some b) : record (accepted h) p b = accepted h := by
  cases b with
  | false => rfl
  | true => exact Finset.insert_eq_of_mem (lookup_true_mem h p hb)

theorem lookup_none_fresh (h : Transcript X Y) (p : X × Y)
    (hb : lookup h p = none) : p ∉ h.map Prod.fst := by
  induction h with
  | nil => simp
  | cons t h ih =>
    obtain ⟨a,c⟩ := t
    cases c with
    | false =>
      by_cases he : p = a
      · simp [lookup,he] at hb
      · have hm := ih (by simpa [lookup,he] using hb)
        simp [he,hm]
    | true =>
      by_cases he : p.1 = a.1
      · simp [lookup,he] at hb
      · have hm := ih (by simpa [lookup,he] using hb)
        have hp : p ≠ a := fun e => he (congrArg Prod.fst e)
        simp [hp,hm]

def normalise {d : ℕ} : Tree X Y d → Transcript X Y → Tree X Y d
  | .stop, _ => .stop
  | .instrument I next, h => .instrument I (fun i => normalise (next i) h)
  | .query p next, h => match lookup h p with
    | some b => normalise (next b) h
    | none => .query p (fun b => normalise (next b) ((p,b)::h))

theorem normalise_budget {d : ℕ} (s : Tree X Y d) (h : Transcript X Y) :
    budget (normalise s h) ≤ budget s := by
  induction s generalizing h with
  | stop => exact le_rfl
  | instrument I next ih =>
    exact Finset.sup_le fun i hi => (ih i h).trans (Finset.le_sup (f := fun i => budget (next i)) hi)
  | query p next ih =>
    simp only [normalise]
    cases he : lookup h p with
    | none => exact Nat.add_le_add_left (max_le_max (ih false _) (ih true _)) 1
    | some b =>
      cases b with
      | false => exact (ih false h).trans ((le_max_left _ _).trans (Nat.le_add_left _ _))
      | true => exact (ih true h).trans ((le_max_right _ _).trans (Nat.le_add_left _ _))

theorem normalise_run {d : ℕ} (s : Tree X Y d) (F : X → Y)
    (h : Transcript X Y) (hc : Consistent F h) (v : Fin d → ℂ)
    (f : Finset (X × Y) → ℝ) :
    run (normalise s h) F v f (accepted h) = run s F v f (accepted h) := by
  induction s generalizing h v with
  | stop => rfl
  | instrument I next ih =>
    simp only [normalise,run]
    exact Finset.sum_congr rfl fun i _ => ih i h hc (I.op i v)
  | query p next ih =>
    simp only [normalise]
    cases he : lookup h p with
    | none =>
      simp only [run]
      exact ih (answer F p) _ (consistent_cons F h p hc) v
    | some b =>
      have ha := lookup_sound F h hc p b he
      simp only [run,ha,record_forced h p b he]
      exact ih b h hc v

inductive RejectPath {d : ℕ} : Tree X Y d → List (X × Y) → Prop where
  | stop : RejectPath .stop []
  | instrument (I : Instrument d) (next : Fin I.outcomes → Tree X Y d)
      (i : Fin I.outcomes) {ps} : RejectPath (next i) ps → RejectPath (.instrument I next) ps
  | query (p : X × Y) (next : Bool → Tree X Y d) {ps} :
      RejectPath (next false) ps → RejectPath (.query p next) (p::ps)

theorem normalise_reject_distinct {d : ℕ} (s : Tree X Y d) (h : Transcript X Y)
    (ps : List (X × Y)) (hp : RejectPath (normalise s h) ps) :
    ps.Nodup ∧ ∀ p ∈ ps, p ∉ h.map Prod.fst := by
  induction s generalizing h ps with
  | stop => cases hp; simp
  | instrument I next ih =>
    cases hp with
    | instrument _ _ i hp => exact ih i h ps hp
  | query p next ih =>
    simp only [normalise] at hp
    cases he : lookup h p with
    | some b => rw [he] at hp; exact ih b h ps hp
    | none =>
      rw [he] at hp
      cases hp with
      | query _ _ hp =>
        obtain ⟨hn,hd⟩ := ih false ((p,false)::h) _ hp
        constructor
        · exact List.nodup_cons.mpr ⟨fun hm => hd p hm (by simp),hn⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact lookup_none_fresh h _ he
          · exact fun hm => hd a ha (by simp [hm])

def normalisedStrategy {d N : ℕ} (s : Strategy X Y d N) : Strategy X Y d N :=
  ⟨normalise s.tree [], (normalise_budget s.tree []).trans s.bound⟩

theorem normalised_success [Fintype X] [Fintype Y] {d N : ℕ} (q : ℕ)
    (p : (X → Y) → ℝ) (Ψ : (X → Y) → Fin d → ℂ) (s : Strategy X Y d N) :
    success q p Ψ (normalisedStrategy s) = success q p Ψ s := by
  apply Finset.sum_congr rfl
  intro F _
  congr 1
  exact normalise_run s.tree F [] (by intro a b hm; simp at hm) (Ψ F) (wins q)

end MAC
