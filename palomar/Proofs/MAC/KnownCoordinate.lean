module

public import Proofs.MAC.ReducedState
public import Proofs.MAC.FirstAccept

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Continuation
variable {X Y : Type}

def embedPair (a : X) (p : {x : X // x ≠ a} × Y) : X × Y := (p.1.val,p.2)

theorem embed_injective (a : X) : Function.Injective (embedPair (Y := Y) a) := by
  intro p r h
  cases p; cases r
  simpa [embedPair, Prod.mk.injEq, Subtype.ext_iff] using h

def liftPairs (a : X) (y : Y) (B : Finset ({x : X // x ≠ a} × Y)) : Finset (X × Y) :=
  insert (a,y) (B.image (embedPair a))

theorem known_not_image (a : X) (y : Y) (B : Finset ({x : X // x ≠ a} × Y)) :
    (a,y) ∉ B.image (embedPair a) := by
  intro h
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
  exact p.1.property (congrArg Prod.fst hp)

theorem lift_card (a : X) (y : Y) (B : Finset ({x : X // x ≠ a} × Y)) :
    (liftPairs a y B).card = B.card + 1 := by
  rw [liftPairs,Finset.card_insert_of_notMem (known_not_image a y B),
    Finset.card_image_of_injective B (embed_injective a)]

theorem lift_record (a : X) (y : Y) (B : Finset ({x : X // x ≠ a} × Y))
    (p : {x : X // x ≠ a} × Y) (b : Bool) :
    liftPairs a y (record B p b) = record (liftPairs a y B) (embedPair a p) b := by
  cases b <;> simp [record,liftPairs,Finset.insert_comm]

theorem lift_known (a : X) (y t : Y) (B : Finset ({x : X // x ≠ a} × Y)) :
    record (liftPairs a y B) (a,t) (decide (y=t)) = liftPairs a y B := by
  by_cases h : y=t
  · subst t; simp [record,liftPairs]
  · simp [record,h]

def erase {d : ℕ} (a : X) (y : Y) : Tree X Y d → Tree {x : X // x ≠ a} Y d
  | .stop => .stop
  | .instrument I next => .instrument I (fun i => erase a y (next i))
  | .query p next => if hp : p.1=a then erase a y (next (decide (y=p.2)))
      else .query (⟨p.1,hp⟩,p.2) (fun b => erase a y (next b))

theorem erase_budget {d : ℕ} (a : X) (y : Y) (s : Tree X Y d) :
    budget (erase a y s) ≤ budget s := by
  induction s with
  | stop => exact le_rfl
  | instrument I next ih =>
    apply Finset.sup_le
    intro i _
    exact (ih i).trans (FirstAccept.instrument_budget I next i)
  | query p next ih =>
    simp only [erase]
    split_ifs with h
    · have hb := FirstAccept.child_budget p next (decide (y=p.2))
      exact (ih _).trans (by omega)
    · change 1 + max _ _ ≤ 1 + max _ _
      exact Nat.add_le_add_left (max_le_max (ih false) (ih true)) 1

theorem erase_run {d : ℕ} (a : X) (y : Y) (s : Tree X Y d) (q : ℕ)
    (G : {x : X // x ≠ a} → Y) (v : Fin d → ℂ)
    (B : Finset ({x : X // x ≠ a} × Y)) :
    run s (fill a y G) v (wins (q+1)) (liftPairs a y B) =
      run (erase a y s) G v (wins q) B := by
  induction s generalizing v B with
  | stop => simp [run,erase,wins,lift_card]
  | instrument I next ih =>
    exact Finset.sum_congr rfl fun i _ => ih i _ B
  | query p next ih =>
    by_cases hp : p.1=a
    · have ha : answer (fill a y G) p = decide (y=p.2) := by simp [answer,fill,hp]
      simp only [run,erase,hp,dif_pos,ha]
      have hr : record (liftPairs a y B) p (decide (y=p.2)) = liftPairs a y B := by
        cases p with
        | mk x t => simp only [Prod.fst] at hp; subst x; exact lift_known a y t B
      rw [hr]
      exact ih _ v B
    · have ha : answer (fill a y G) p = answer G (⟨p.1,hp⟩,p.2) := by simp [answer,fill,hp]
      simp only [run,erase,hp,dif_neg,ha]
      have hr := lift_record a y B (⟨p.1,hp⟩,p.2) (answer G (⟨p.1,hp⟩,p.2))
      simp only [embedPair,Prod.eta] at hr
      rw [← hr]
      exact ih _ v _

end MAC.Continuation
