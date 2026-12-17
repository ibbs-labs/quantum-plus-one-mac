module

public import Proofs.AttackLibrary.AttackAssembly.Memory

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix AttackSigning
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackAssembly
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y] {q n : ℕ}

def tuple (s : Fin (q+1) ↪ X) (y : Fin (q+1) → Y) : Output X Y q :=
  fun i => (s i,y i)

theorem wins_tuple (s : Fin (q+1) ↪ X) (y : Fin (q+1) → Y) (F : Key X Y) :
    wins X Y q F (tuple s y) ↔ y=F ∘ s := by
  simp only [wins,tuple,Function.comp_def]
  constructor
  · intro h;funext i;exact (h.2 i).symm
  · intro h;exact ⟨s.injective,fun i => (congrFun h i).symm⟩

def outputEffects (s : Fin (q+1) ↪ X)
    (E : (Fin (q+1)→Y) → Matrix (Register X Y n) (Register X Y n) ℂ)
    (o : Output X Y q) := ∑ y, if tuple s y=o then E y else 0

theorem outputEffects_positive (s : Fin (q+1) ↪ X)
    (E : (Fin (q+1)→Y) → Matrix (Register X Y n) (Register X Y n) ℂ)
    (hE : ∀ y, (E y).PosSemidef) (o : Output X Y q) :
    (outputEffects s E o).PosSemidef := by
  apply psd_sum
  intro y _
  split_ifs
  · exact hE y
  · exact Matrix.PosSemidef.zero

theorem outputEffects_complete (s : Fin (q+1) ↪ X)
    (E : (Fin (q+1)→Y) → Matrix (Register X Y n) (Register X Y n) ℂ)
    (hE : ∑ y, E y=1) : ∑ o,outputEffects s E o=1 := by
  classical
  simp only [outputEffects]
  rw [sum_comm]
  simpa using hE

theorem winning_effect (s : Fin (q+1) ↪ X)
    (E : (Fin (q+1)→Y) → Matrix (Register X Y n) (Register X Y n) ℂ)
    (F : Key X Y) :
    (∑ o, if wins X Y q F o then outputEffects s E o else 0)=E (F ∘ s) := by
  classical
  have hex (o : Output X Y q) :
      (if wins X Y q F o then outputEffects s E o else 0)=
        ∑ y, if wins X Y q F o then (if tuple s y=o then E y else 0) else 0 := by
    by_cases h : wins X Y q F o <;> simp [h,outputEffects]
  simp_rw [hex]
  rw [sum_comm]
  have he (y : Fin (q+1)→Y) :
      (∑ o, if wins X Y q F o then (if tuple s y=o then E y else 0) else 0)=
        if y=F ∘ s then E y else 0 := by
    have hf (o : Output X Y q) :
        (if wins X Y q F o then (if tuple s y=o then E y else 0) else 0)=
        if tuple s y=o then (if wins X Y q F (tuple s y) then E y else 0) else 0 := by
      by_cases h : tuple s y=o
      · subst o;simp
      · simp [h]
    simp_rw [hf]
    simp [wins_tuple]
  simp_rw [he]
  simp

theorem winning_born (ρ : Matrix (Register X Y n) (Register X Y n) ℂ)
    (s : Fin (q+1) ↪ X)
    (E : (Fin (q+1)→Y) → Matrix (Register X Y n) (Register X Y n) ℂ)
    (F : Key X Y) :
    (∑ o, if wins X Y q F o then (ρ*outputEffects s E o).trace.re else 0)=
      (ρ*E (F ∘ s)).trace.re := by
  classical
  have he (o : Output X Y q) :
      (if wins X Y q F o then (ρ*outputEffects s E o).trace.re else 0)=
        (ρ*(if wins X Y q F o then outputEffects s E o else 0)).trace.re := by
    split_ifs <;> simp
  simp_rw [he]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,winning_effect]

end AttackAssembly
