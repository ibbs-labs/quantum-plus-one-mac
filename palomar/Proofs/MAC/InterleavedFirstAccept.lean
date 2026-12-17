module

public import Proofs.MAC.InterleavedRun

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem check_budget {n : ℕ} (mark : Bool) (a : A) (y : Y) (next : Bool → Circuit A Y n) (b : Bool) :
    verificationBudget (next b)+1≤verificationBudget (.check mark a y next) :=
  Nat.add_le_add_right (Finset.le_sup (f := fun b => verificationBudget (next b)) (Finset.mem_univ b)) 1

theorem insufficient {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (q : ℕ) (F : X → Y)
    (v : Fin (queryDimension A Y n) → ℂ) (B : Finset (X × Y))
    (h : verificationBudget t+B.card≤q) : run read t F v (wins q) B=0 := by
  induction t generalizing v B with
  | stop => simp [run,wins,show ¬q+1≤B.card by change 0+B.card≤q at h; omega]
  | instrument I next ih =>
    apply Finset.sum_eq_zero
    intro i _
    apply ih i
    have hb := Finset.le_sup (f := fun i => verificationBudget (next i)) (Finset.mem_univ i)

    change Finset.univ.sup (fun i => verificationBudget (next i))+B.card≤q at h
    omega
  | quantum next ih => exact ih _ B h
  | check mark a y next ih =>
    cases hr : read a with
    | inl z =>
      simp only [run,hr]
      apply ih (decide (z=y))
      have hb := check_budget mark a y next (decide (z=y)); omega
    | inr b =>
      simp only [run,hr]
      apply ih (answer F (b,y))
      have hb := check_budget mark a y next (answer F (b,y))
      have hc := MAC.FirstAccept.record_card B (b,y) (answer F (b,y)); omega

def relaxed {n : ℕ} (read : A → Y ⊕ X) : Circuit A Y n → ℕ → ℕ → (X → Y) →
    (Fin (queryDimension A Y n) → ℂ) → ℝ
  | .stop,_,_,_,_ => 0
  | .instrument I next,R,q,F,v => ∑ i,relaxed read (next i) R q F (I.op i v)
  | .quantum next,R,q,F,v => relaxed read next R q F (fun i => v (knownBack n read F i))
  | .check _ _ _ _,0,_,_,_ => 0
  | .check _ a y next,R+1,q,F,v => match read a with
      | .inl z => relaxed read (next (decide (z=y))) R q F v
      | .inr b => (if F b=y then run read (next true) F v (wins q) {(b,y)} else 0)+
          relaxed read (next false) R q F v

theorem relaxed_nonneg {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (R q : ℕ) (F : X → Y)
    (v : Fin (queryDimension A Y n) → ℂ) : 0≤relaxed read t R q F v := by
  induction t generalizing R v with
  | stop => exact le_rfl
  | instrument I next ih => exact Finset.sum_nonneg (fun i _ => ih i R _)
  | quantum next ih => exact ih R _
  | check mark a y next ih =>
    cases R with
    | zero => exact le_rfl
    | succ R =>
      cases hr : read a with
      | inl z => simpa only [relaxed,hr] using ih (decide (z=y)) R v
      | inr b =>
        simp only [relaxed,hr]
        apply add_nonneg _ (ih false R v)
        split_ifs
        · exact (run_win_bounds read (next true) q F v _).1
        · exact le_rfl

theorem first_accept_bound {n : ℕ} (read : A → Y ⊕ X) (t : Circuit A Y n) (R q : ℕ) (F : X → Y)
    (v : Fin (queryDimension A Y n) → ℂ) (h : verificationBudget t≤R+q) :
    run read t F v (wins q) ∅≤relaxed read t R q F v := by
  induction t generalizing R v with
  | stop => simp [run,wins,relaxed]
  | instrument I next ih =>
    apply Finset.sum_le_sum
    intro i _
    exact ih i R _ (le_trans (Finset.le_sup (f := fun i => verificationBudget (next i)) (Finset.mem_univ i)) h)
  | quantum next ih => exact ih R _ h
  | check mark a y next ih =>
    cases R with
    | zero =>
      rw [insufficient read _ q F v ∅ (by simpa using h)]
      exact le_rfl
    | succ R =>
      have hb (b : Bool) : verificationBudget (next b)≤R+q := by
        have hh := check_budget mark a y next b; omega
      cases hr : read a with
      | inl z => simpa only [run,relaxed,hr] using ih (decide (z=y)) R v (hb _)
      | inr b =>
        by_cases he : F b=y
        · simp only [run,relaxed,hr,answer,he,decide_true,record,if_true,Finset.insert_empty]
          exact le_add_of_nonneg_right (relaxed_nonneg read (next false) R q F v)
        · simpa only [run,relaxed,hr,answer,he,decide_false,record,Bool.false_eq_true,ite_false,zero_add] using ih false R v (hb false)

end MAC.Interleaved
