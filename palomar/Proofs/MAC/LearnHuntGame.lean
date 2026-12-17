module

public import Proofs.MAC.HuntTree
public import Proofs.MAC.DeterministicMeasurement

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Learning
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def trueOutput {q : ℕ} (s : Fin (q+1) → X) (F : X → Y) : AttackSigning.Output X Y q :=
  readOutput s (basisIndex (s 0) 0 (fun j => F (s j.succ)))

theorem trueOutput_succ {q : ℕ} (s : Fin (q+1) → X) (F : X → Y) (j : Fin q) :
    trueOutput s F j.succ = (s j.succ,F (s j.succ)) := by
  simp [trueOutput,readOutput,basisIndex]

def huntAfter {q d : ℕ} (s : Fin (q+1) → X) (ys : List Y) (o : AttackSigning.Output X Y q) :
    Tree X Y d := sendPrefix (List.ofFn (fun j : Fin q => o j.succ)) (hunt (s 0) ys)

theorem huntAfter_budget {q d : ℕ} (s : Fin (q+1) → X) (ys : List Y) (o) :
    budget (huntAfter (d := d) s ys o) = q+ys.length := by
  simp [huntAfter,prefix_budget,hunt_budget]

theorem huntAfter_correct {q d : ℕ} (s : Fin (q+1) ↪ X) (ys : List Y) (F : X → Y)
    (v : Fin d → ℂ) :
    run (huntAfter s ys (trueOutput s F)) F v (wins q) ∅ =
      if F (s 0) ∈ ys then energy v else 0 := by
  unfold huntAfter
  rw [prefix_run _ _ _ (by intro p hp; rcases List.mem_ofFn.mp hp with ⟨j,rfl⟩; simp [trueOutput_succ])]
  simp only [Finset.empty_union]
  apply hunt_run
  · rw [List.toFinset_card_of_nodup]
    · simp
    · apply List.nodup_ofFn.mpr
      intro i j h
      have h' := congrArg Prod.fst h
      simp only [trueOutput_succ] at h'
      exact Fin.succ_injective q (s.injective h')
  · intro y hy
    rw [List.mem_toFinset,List.mem_ofFn] at hy
    obtain ⟨j,hj⟩ := hy
    have he := congrArg Prod.fst hj
    simp only [trueOutput_succ] at he
    have hf := s.injective he
    exact Fin.succ_ne_zero j hf

def huntStrategy {q : ℕ} (s : Fin (q+1) → X) (ys : List Y) :
    MAC.Strategy X Y (Signing.privateDimension X Y (memorySize q Y)) (q+ys.length) where
  tree := .instrument
    (Measurement.instrument (Signing.fromAttack (learningStrategy s)).measurement
      (Signing.fromAttack (learningStrategy s)).measurement_positive
      (Signing.fromAttack (learningStrategy s)).measurement_complete)
    (fun k => huntAfter s ys ((Fintype.equivFin (Signing.Output X Y q)).symm k))
  bound := by
    apply Finset.sup_le
    intro i _
    exact le_of_eq (huntAfter_budget s ys _)

theorem huntStrategy_pointwise {q : ℕ} (s : Fin (q+1) ↪ X) (ys : List Y) (F : X → Y) :
    run (huntStrategy s ys).tree F (Signing.postState (Signing.fromAttack (learningStrategy s)) F)
      (wins q) ∅ = if F (s 0) ∈ ys then 1 else 0 := by
  have hp : ∀ o, Signing.outcomeProbability (Signing.fromAttack (learningStrategy s)) F o =
      if trueOutput s F=o then 1 else 0 := by
    intro o
    rw [Signing.fromAttack_probability,learning_probability]
    rfl
  change run (.instrument _ _) _ _ _ _ = _
  rw [Signing.deterministic_measurement_run _ _ (trueOutput s F) hp (huntAfter s ys)]
  rw [huntAfter_correct,Signing.measured_energy,hp,if_pos rfl]

end MAC.Learning
