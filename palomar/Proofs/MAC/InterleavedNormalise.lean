module

public import Proofs.MAC.InterleavedMass
public import Proofs.MAC.QueryAntichain

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

def normalise {n : ℕ} (read : A → Y ⊕ X) : Circuit A Y n → Transcript X Y → Circuit A Y n
  | .stop,_ => .stop
  | .instrument I next,h => .instrument I (fun i => normalise read (next i) h)
  | .quantum next,h => .quantum (normalise read next h)
  | .check mark a y next,h => match read a with
      | .inl z => normalise read (next (decide (z=y))) h
      | .inr b => match lookup h (b,y) with
          | some answer => normalise read (next answer) h
          | none => .check mark a y (fun answer => normalise read (next answer) (((b,y),answer)::h))

def used (h : Transcript X Y) (b : X) : Finset Y :=
  Finset.univ.filter (fun y => (b,y)∈h.map Prod.fst)

theorem used_cons (h : Transcript X Y) (b : X) (y : Y) (answer : Bool) :
    used (((b,y),answer)::h)=Function.update (used h) b (insert y (used h b)) := by
  funext a
  ext z
  by_cases ha : a=b
  · subst a; simp [used,eq_comm]
  · simp [used,Function.update_of_ne ha,ha]

theorem normalise_fresh {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (h : Transcript X Y) :
    Fresh read (normalise read t h) (used h) := by
  induction t generalizing h with
  | stop => trivial
  | instrument I next ih => exact fun i => ih i h
  | quantum next ih => exact ih h
  | check mark a y next ih =>
    cases hr : read a with
    | inl z => simpa only [normalise,hr] using ih (decide (z=y)) h
    | inr b =>
      cases hl : lookup h (b,y) with
      | some ans => simpa only [normalise,hr,hl] using ih ans h
      | none =>
        simp only [normalise,hr,hl,Fresh]
        constructor
        · simpa only [used,Finset.mem_filter,Finset.mem_univ,true_and] using lookup_none_fresh h (b,y) hl
        · simpa only [used_cons] using ih false (((b,y),false)::h)

theorem normalise_run {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (F : X → Y)
    (h : Transcript X Y) (hc : Consistent F h) (v : Fin (queryDimension A Y n) → ℂ)
    (f : Finset (X × Y) → ℝ) :
    run read (normalise read t h) F v f (accepted h)=run read t F v f (accepted h) := by
  induction t generalizing h v with
  | stop => rfl
  | instrument I next ih =>
    simp only [normalise,run]
    exact Finset.sum_congr rfl (fun i _ => ih i h hc _)
  | quantum next ih => exact ih h hc _
  | check mark a y next ih =>
    cases hr : read a with
    | inl z => simpa only [normalise,run,hr] using ih (decide (z=y)) h hc v
    | inr b =>
      simp only [normalise,hr]
      cases hl : lookup h (b,y) with
      | none =>
        simp only [run,hr]
        exact ih (answer F (b,y)) _ (consistent_cons F h (b,y) hc) v
      | some ans =>
        have ha := lookup_sound F h hc (b,y) ans hl
        simp only [run,hr,ha,record_forced h (b,y) ans hl]
        exact ih ans h hc v

theorem normalise_quantumBudget {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (h : Transcript X Y) :
    quantumBudget (normalise read t h)≤quantumBudget t := by
  induction t generalizing h with
  | stop => exact le_rfl
  | instrument I next ih =>
    apply Finset.sup_le
    intro i _
    exact le_trans (ih i h) (Finset.le_sup (f := fun i => quantumBudget (next i)) (Finset.mem_univ i))
  | quantum next ih => exact Nat.add_le_add_right (ih h) 1
  | check mark a y next ih =>
    have hb (b : Bool) : quantumBudget (next b)≤quantumBudget (.check mark a y next) :=
      Finset.le_sup (f := fun b => quantumBudget (next b)) (Finset.mem_univ b)
    cases hr : read a with
    | inl z => simpa only [normalise,hr] using le_trans (ih (decide (z=y)) h) (hb _)
    | inr b =>
      cases hl : lookup h (b,y) with
      | some ans => simpa only [normalise,hr,hl] using le_trans (ih ans h) (hb ans)
      | none =>
        simp only [normalise,hr,hl,quantumBudget]
        apply Finset.sup_le
        intro ans _
        exact le_trans (ih ans _) (hb ans)

theorem normalise_verificationBudget {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (h : Transcript X Y) :
    verificationBudget (normalise read t h)≤verificationBudget t := by
  induction t generalizing h with
  | stop => exact le_rfl
  | instrument I next ih =>
    apply Finset.sup_le
    intro i _
    exact le_trans (ih i h) (Finset.le_sup (f := fun i => verificationBudget (next i)) (Finset.mem_univ i))
  | quantum next ih => exact ih h
  | check mark a y next ih =>
    have hb (b : Bool) : verificationBudget (next b)≤Finset.univ.sup (fun b => verificationBudget (next b)) :=
      Finset.le_sup (f := fun b => verificationBudget (next b)) (Finset.mem_univ b)
    cases hr : read a with
    | inl z =>
      simpa only [normalise,hr,verificationBudget] using le_trans (ih (decide (z=y)) h) (le_trans (hb _) (Nat.le_succ _))
    | inr b =>
      cases hl : lookup h (b,y) with
      | some ans =>
        simpa only [normalise,hr,hl,verificationBudget] using le_trans (ih ans h) (le_trans (hb ans) (Nat.le_succ _))
      | none =>
        simp only [normalise,hr,hl,verificationBudget]
        apply Nat.add_le_add_right
        apply Finset.sup_le
        intro ans _
        exact le_trans (ih ans _) (hb ans)

end MAC.Interleaved
