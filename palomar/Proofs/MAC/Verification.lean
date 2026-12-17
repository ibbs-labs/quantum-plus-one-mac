module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace MAC
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def energy {d : ℕ} (v : Fin d → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

structure Instrument (d : ℕ) where
  outcomes : ℕ
  op : Fin outcomes → (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)
  complete : ∀ v, ∑ i, energy (op i v) = energy v

inductive Tree (X Y : Type) (d : ℕ) where
  | stop : Tree X Y d
  | instrument (I : Instrument d) (next : Fin I.outcomes → Tree X Y d) : Tree X Y d
  | query (pair : X × Y) (next : Bool → Tree X Y d) : Tree X Y d

def answer (F : X → Y) (p : X × Y) : Bool := decide (F p.1 = p.2)

def record (A : Finset (X × Y)) (p : X × Y) (b : Bool) : Finset (X × Y) :=
  if b then insert p A else A

def wins (q : ℕ) (A : Finset (X × Y)) : ℝ := if q + 1 ≤ A.card then 1 else 0

def run {d : ℕ} : Tree X Y d → (X → Y) → (Fin d → ℂ) →
    (Finset (X × Y) → ℝ) → Finset (X × Y) → ℝ
  | .stop, _, v, f, A => energy v * f A
  | .instrument I next, F, v, f, A => ∑ i, run (next i) F (I.op i v) f A
  | .query p next, F, v, f, A => run (next (answer F p)) F v f (record A p (answer F p))

def budget {d : ℕ} : Tree X Y d → ℕ
  | .stop => 0
  | .instrument I next => Finset.univ.sup (fun i => budget (next i))
  | .query _ next => 1 + max (budget (next false)) (budget (next true))

structure Strategy (X Y : Type) (d N : ℕ) where
  tree : Tree X Y d
  bound : budget tree ≤ N

def success [Fintype X] [Fintype Y] {d N : ℕ} (q : ℕ)
    (p : (X → Y) → ℝ) (Ψ : (X → Y) → Fin d → ℂ) (s : Strategy X Y d N) : ℝ :=
  ∑ F, p F * run s.tree F (Ψ F) (wins q) ∅

theorem energy_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ energy v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem run_total {d : ℕ} (s : Tree X Y d) (F : X → Y)
    (v : Fin d → ℂ) (A : Finset (X × Y)) : run s F v (fun _ => 1) A = energy v := by
  induction s generalizing v A with
  | stop => simp [run]
  | instrument I next ih => simpa only [run, ih] using I.complete v
  | query p next ih => simpa only [run] using ih (answer F p) v _

theorem run_nonneg {d : ℕ} (s : Tree X Y d) (F : X → Y)
    (v : Fin d → ℂ) (f : Finset (X × Y) → ℝ) (hf : ∀ A, 0 ≤ f A) (A) :
    0 ≤ run s F v f A := by
  induction s generalizing v A with
  | stop => exact mul_nonneg (energy_nonneg v) (hf A)
  | instrument I next ih => exact Finset.sum_nonneg fun i _ => ih i _ _
  | query p next ih => exact ih (answer F p) _ _

theorem run_mono {d : ℕ} (s : Tree X Y d) (F : X → Y) (v : Fin d → ℂ)
    (f g : Finset (X × Y) → ℝ) (h : ∀ A, f A ≤ g A) (A) :
    run s F v f A ≤ run s F v g A := by
  induction s generalizing v A with
  | stop => exact mul_le_mul_of_nonneg_left (h A) (energy_nonneg v)
  | instrument I next ih => exact Finset.sum_le_sum fun i _ => ih i _ _
  | query p next ih => exact ih (answer F p) _ _

theorem run_win_bounds {d : ℕ} (s : Tree X Y d) (q : ℕ) (F : X → Y)
    (v : Fin d → ℂ) (A) : 0 ≤ run s F v (wins q) A ∧ run s F v (wins q) A ≤ energy v := by
  constructor
  · apply run_nonneg; intro A; simp only [wins]; split_ifs <;> norm_num
  · rw [← run_total s F v A]
    apply run_mono; intro A; simp only [wins]; split_ifs <;> norm_num

theorem stop_win_zero {d : ℕ} (q : ℕ) (F : X → Y) (v : Fin d → ℂ) :
    run .stop F v (wins q) ∅ = 0 := by simp [run, wins]

theorem one_query_win {d : ℕ} (F : X → Y) (v : Fin d → ℂ) (p : X × Y) :
    run (.query p (fun _ => .stop)) F v (wins 0) ∅ =
      if F p.1 = p.2 then energy v else 0 := by
  by_cases h : F p.1 = p.2 <;> simp [run, answer, record, wins, h]

end MAC
