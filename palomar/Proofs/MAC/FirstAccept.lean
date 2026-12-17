module

public import Proofs.MAC.Verification

@[expose] public section

open scoped BigOperators
noncomputable section
namespace MAC.FirstAccept
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

theorem record_card (A : Finset (X × Y)) (p : X × Y) (b : Bool) :
    (record A p b).card ≤ A.card + 1 := by
  cases b <;> simp only [record, Bool.false_eq_true, if_false, if_true]
  · omega
  · exact Finset.card_insert_le _ _

theorem child_budget {d : ℕ} (p : X × Y) (next : Bool → Tree X Y d) (b : Bool) :
    budget (next b) + 1 ≤ budget (.query p next) := by
  cases b <;> simp only [budget]
  · omega
  · omega

theorem instrument_budget {d : ℕ} (I : Instrument d) (next : Fin I.outcomes → Tree X Y d)
    (i : Fin I.outcomes) : budget (next i) ≤ budget (.instrument I next) :=
  by simpa only [budget] using (Finset.le_sup (f := fun j => budget (next j)) (Finset.mem_univ i))

theorem insufficient {d : ℕ} (s : Tree X Y d) (q : ℕ) (F : X → Y)
    (v : Fin d → ℂ) (A : Finset (X × Y)) (h : budget s + A.card ≤ q) :
    run s F v (wins q) A = 0 := by
  induction s generalizing v A with
  | stop =>
    simp only [budget] at h
    simp [run, wins, show ¬ q+1 ≤ A.card by omega]
  | instrument I next ih =>
    apply Finset.sum_eq_zero
    intro i _
    apply ih i
    have hb := instrument_budget I next i
    omega
  | query p next ih =>
    apply ih (answer F p)
    have hc := child_budget p next (answer F p)
    have ha := record_card A p (answer F p)
    omega

def relaxed {d : ℕ} : Tree X Y d → ℕ → ℕ → (X → Y) → (Fin d → ℂ) → ℝ
  | .stop, _, _, _, _ => 0
  | .instrument I next, R, q, F, v => ∑ i, relaxed (next i) R q F (I.op i v)
  | .query p next, 0, _, _, _ => 0
  | .query p next, R+1, q, F, v =>
      (if F p.1 = p.2 then run (next true) F v (wins q) {p} else 0) +
      relaxed (next false) R q F v

theorem relaxed_nonneg {d : ℕ} (s : Tree X Y d) (R q : ℕ) (F : X → Y)
    (v : Fin d → ℂ) : 0 ≤ relaxed s R q F v := by
  induction s generalizing R v with
  | stop => exact le_rfl
  | instrument I next ih => exact Finset.sum_nonneg fun i _ => ih i R _
  | query p next ih =>
    cases R with
    | zero => exact le_rfl
    | succ R =>
      apply add_nonneg _ (ih false R v)
      split_ifs
      · exact (run_win_bounds _ q F v _).1
      · exact le_rfl

theorem first_accept_bound {d : ℕ} (s : Tree X Y d) (R q : ℕ)
    (F : X → Y) (v : Fin d → ℂ) (h : budget s ≤ R + q) :
    run s F v (wins q) ∅ ≤ relaxed s R q F v := by
  induction s generalizing R v with
  | stop => simp [run, wins, relaxed]
  | instrument I next ih =>
    apply Finset.sum_le_sum
    intro i _
    apply ih i
    exact (instrument_budget I next i).trans h
  | query p next ih =>
    cases R with
    | zero =>
      rw [insufficient _ q F v ∅ (by simpa using h)]
      exact le_rfl
    | succ R =>
      have hc := child_budget p next false
      have hn : budget (next false) ≤ R + q := by omega
      by_cases hp : F p.1 = p.2
      · simp only [run, answer, hp, decide_true, record, if_true, Finset.insert_empty,
          relaxed]
        exact le_add_of_nonneg_right (relaxed_nonneg _ R q F v)
      · simp only [run, answer, hp, decide_false, record, Bool.false_eq_true,
          if_false, relaxed, zero_add]
        exact ih false R v hn

end MAC.FirstAccept
