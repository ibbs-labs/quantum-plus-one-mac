module

public import Proofs.MAC.BasisMeasurement

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Learning
variable {X Y : Type}

def hunt {d : ℕ} (b : X) : List Y → Tree X Y d
  | [] => .stop
  | y::ys => .query (b,y) (fun yes => if yes then .stop else hunt b ys)

theorem hunt_budget {d : ℕ} (b : X) (ys : List Y) : budget (hunt (d := d) b ys) = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [hunt,budget,ih,Nat.add_comm]

theorem hunt_run {d q : ℕ} (b : X) (ys : List Y) (F : X → Y) (v : Fin d → ℂ)
    (A : Finset (X × Y)) (ha : A.card=q) (hb : ∀ y, (b,y) ∉ A) :
    run (hunt b ys) F v (wins q) A = if F b ∈ ys then energy v else 0 := by
  induction ys with
  | nil => simp [hunt,run,wins,ha]
  | cons y ys ih =>
    by_cases hy : F b=y
    · simp [hunt,run,answer,hy,record,wins,Finset.card_insert_of_notMem (hb y),ha]
    · simp [hunt,run,answer,hy,record,ih]

def sendPrefix {d : ℕ} : List (X × Y) → Tree X Y d → Tree X Y d
  | [],t => t
  | p::ps,t => .query p (fun _ => sendPrefix ps t)

theorem prefix_budget {d : ℕ} (ps : List (X × Y)) (t : Tree X Y d) :
    budget (sendPrefix ps t) = ps.length+budget t := by
  induction ps with
  | nil => simp [sendPrefix]
  | cons p ps ih => simp [sendPrefix,budget,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem prefix_run {d : ℕ} (ps : List (X × Y)) (t : Tree X Y d) (F : X → Y)
    (hp : ∀ p ∈ ps, F p.1=p.2) (v : Fin d → ℂ) (f : Finset (X × Y) → ℝ) (A) :
    run (sendPrefix ps t) F v f A = run t F v f (A ∪ ps.toFinset) := by
  induction ps generalizing A with
  | nil => simp [sendPrefix]
  | cons p ps ih =>
    have h : F p.1=p.2 := hp p (by simp)
    simp only [sendPrefix,run,answer,h,decide_true,record,if_true]
    rw [ih (fun z hz => hp z (by simp [hz]))]
    congr 1
    ext z; simp

end MAC.Learning
