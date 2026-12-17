module

public import Proofs.MAC.InterleavedFirstAccept

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open MAC.Continuation
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

def freeze (read : A → Y ⊕ X) (a : X) (y : Y) (x : A) : Y ⊕ {b : X // b≠a} :=
  match read x with
  | .inl z => .inl z
  | .inr b => if h : b=a then .inl y else .inr ⟨b,h⟩

theorem knownRead_freeze (read : A → Y ⊕ X) (a : X) (y : Y) (G : {b : X // b≠a} → Y) :
    knownRead (freeze read a y) G=knownRead read (fill a y G) := by
  funext x
  cases hr : read x with
  | inl z => simp only [knownRead,freeze,hr,Sum.elim_inl]
  | inr b =>
    by_cases hb : b=a <;> simp [knownRead,freeze,hr,fill,hb]

theorem knownBack_freeze (n : ℕ) (read : A → Y ⊕ X) (a : X) (y : Y) (G : {b : X // b≠a} → Y) :
    knownBack n (freeze read a y) G=knownBack n read (fill a y G) := by
  unfold knownBack
  rw [knownRead_freeze]

theorem conditioned_run {n : ℕ} (read : A → Y ⊕ X) (a : X) (y : Y)
    (t : Circuit A Y n) (q : ℕ) (G : {b : X // b≠a} → Y)
    (v : Fin (queryDimension A Y n) → ℂ) (B : Finset ({b : X // b≠a} × Y)) :
    run read t (fill a y G) v (wins (q+1)) (liftPairs a y B)=
      run (freeze read a y) t G v (wins q) B := by
  induction t generalizing v B with
  | stop => simp [run,wins,lift_card]
  | instrument I next ih => exact Finset.sum_congr rfl (fun i _ => ih i _ B)
  | quantum next ih =>
    simp only [run,knownBack_freeze]
    exact ih _ B
  | check mark x z next ih =>
    cases hr : read x with
    | inl w => simpa only [run,hr,freeze] using ih (decide (w=z)) v B
    | inr b =>
      by_cases hb : b=a
      · subst b
        have ha : answer (fill a y G) (a,z)=decide (y=z) := by simp [answer,fill]
        simp only [run,hr,freeze,dif_pos rfl,ha,lift_known]
        exact ih (decide (y=z)) v B
      · have ha : answer (fill a y G) (b,z)=answer G (⟨b,hb⟩,z) := by simp [answer,fill,hb]
        simp only [run,hr,freeze,dif_neg hb,ha]
        have hl := lift_record a y B (⟨b,hb⟩,z) (answer G (⟨b,hb⟩,z))
        change liftPairs a y (record B (⟨b,hb⟩,z) _) = record (liftPairs a y B) (b,z) _ at hl
        rw [← hl]
        convert ih (answer G (⟨b,hb⟩,z)) v
          (record B (⟨b,hb⟩,z) (answer G (⟨b,hb⟩,z))) using 1 <;> congr 2
        exact Subsingleton.elim _ _

end MAC.Interleaved
