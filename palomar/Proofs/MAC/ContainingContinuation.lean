module

public import Proofs.MAC.ConditionalModel

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Bounds
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem containing_continuation {d : ℕ} (q R : ℕ) (C : ℝ) (IH : DegreeBound q C)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*(q+1)+1) p)
    (a : X) (y : Y) (s : Tree X Y d) (hs : budget s ≤ R+q)
    (Ψ : (X → Y) → Fin d → ℂ) (hΨ : ∀ i, (fun F => Ψ F i) ∈ containing (q+1) a) :
    eventPayoff (q+1) p a y s Ψ ≤
      (C * R / (Fintype.card Y : ℝ)) * eventMass p a y Ψ := by
  have hprob := Conditional.law_probability p hp (2*(q+1)+1) hk (by omega) a y
  have hkw := KeySpace.uniform_mono (Conditional.law p a y)
    (Conditional.law_uniform p (2*(q+1)) hk a y) (show 2*q+1 ≤ 2*(q+1) by omega)
  have hb := abstract_continuation q R C IH (Conditional.law p a y) hprob hkw
    (Continuation.erase a y s) ((Continuation.erase_budget a y s).trans hs)
    (Conditional.input Ψ a y) (Conditional.input_degree q Ψ a y hΨ)
  have hb' : KeySpace.average (Conditional.law p a y)
      (fun G => run (Continuation.erase a y s) G (Conditional.input Ψ a y G) (wins q) ∅) ≤
      (C*R/(Fintype.card Y : ℝ))*KeySpace.average (Conditional.law p a y)
        (fun G => energy (Conditional.input Ψ a y G)) := by
    refine le_trans ?_ hb
    apply le_of_eq
    apply KeySpace.average_congr
    intro G
    exact Conditional.run_instances _ _ _ _ _ _ _ _ _
  have he : eventPayoff (q+1) p a y s Ψ =
      (1/(Fintype.card Y : ℝ)) * KeySpace.average (Conditional.law p a y)
        (fun G => run (Continuation.erase a y s) G (Conditional.input Ψ a y G) (wins q) ∅) := by
    unfold eventPayoff
    rw [Conditional.event_average]
    congr 1
    exact KeySpace.average_congr _ _ _ (Conditional.run_transport q a y s Ψ)
  have hm : eventMass p a y Ψ = (1/(Fintype.card Y : ℝ)) *
      KeySpace.average (Conditional.law p a y) (fun G => energy (Conditional.input Ψ a y G)) := by
    unfold eventMass
    rw [Conditional.event_average]
    simp only [Conditional.input_apply]
  rw [he,hm]
  calc
    _ ≤ (1/(Fintype.card Y : ℝ)) * ((C*R/(Fintype.card Y : ℝ))*
        KeySpace.average (Conditional.law p a y) (fun G => energy (Conditional.input Ψ a y G))) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

end MAC.Bounds
