module

public import Proofs.MAC.SigningBridge

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Submission
variable {X Y : Type}

def tests {d : ℕ} : List (X × Y) → Tree X Y d
  | [] => .stop
  | p::ps => .query p (fun _ => tests ps)

theorem tests_budget {d : ℕ} (ps : List (X × Y)) : budget (tests (d := d) ps) = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [tests,budget,ih,Nat.add_comm]

theorem tests_accept {d : ℕ} (ps : List (X × Y)) (F : X → Y)
    (h : ∀ p ∈ ps, F p.1=p.2) (v : Fin d → ℂ) (f : Finset (X × Y) → ℝ)
    (A : Finset (X × Y)) : run (tests ps) F v f A = energy v * f (A ∪ ps.toFinset) := by
  induction ps generalizing A with
  | nil => simp [tests,run]
  | cons p ps ih =>
    have hp := h p (by simp)
    simp only [tests,run,answer,hp,decide_true,record,if_true]
    rw [ih (fun r hr => h r (by simp [hr]))]
    simp [Finset.insert_union]

theorem tests_win {d : ℕ} (q : ℕ) (ps : List (X × Y)) (hn : ps.Nodup)
    (hl : ps.length=q+1) (F : X → Y) (h : ∀ p ∈ ps, F p.1=p.2) (v : Fin d → ℂ) :
    run (tests ps) F v (wins q) ∅ = energy v := by
  rw [tests_accept ps F h v (wins q) ∅]
  simp only [Finset.empty_union,wins,List.toFinset_card_of_nodup hn,hl,le_refl,if_true,mul_one]

variable [Fintype X] [Fintype Y]

def outputStrategy {d q : ℕ} (o : Fin (q+1) → X × Y) : MAC.Strategy X Y d (q+1) where
  tree := tests (List.ofFn o)
  bound := by rw [tests_budget,List.length_ofFn]

theorem output_wins {d q : ℕ} (o : Fin (q+1) → X × Y) (F : X → Y)
    (hinj : Function.Injective (fun i => (o i).1)) (hc : ∀ i, F (o i).1=(o i).2)
    (v : Fin d → ℂ) : run (outputStrategy (d := d) o).tree F v (wins q) ∅ = energy v := by
  apply tests_win q (List.ofFn o)
  · apply List.nodup_ofFn.mpr
    intro i j hij
    apply hinj
    exact congrArg Prod.fst hij
  · exact List.length_ofFn
  · intro pair hpair
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hpair
    exact hc i

end MAC.Submission
