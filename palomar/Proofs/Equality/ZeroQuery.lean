module

public import Proofs.Equality.OracleExamples

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC
open ChallengeMAC
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem onewise_event (p : KeyDistribution X Y) (hp : KWise 1 p.mass) (x : X) (y : Y) :
    (∑ F, if F x = y then p.mass F else 0) = 1/(Fintype.card Y:ℝ) := by
  have h := hp {x} (by simp) (fun _ => y)
  simp only [marginal, restrict, funext_iff, Finset.card_singleton, pow_one,
    Subtype.forall, Finset.mem_singleton, forall_eq] at h
  convert h using 2
  ext F
  simp

theorem zero_query_success (p : KeyDistribution X Y) (hp : KWise 1 p.mass)
    {n : ℕ} (s : MacCircuit.Strategy X Y 0 n) :
    MacCircuit.success X Y (BridgeCore.law p) s = 1/(Fintype.card Y:ℝ) := by
  let F₀ : X → Y := fun _ => 0
  have hw (F : X → Y) (o : MacCircuit.Output X Y 0) :
      MacCircuit.wins X Y 0 F o ↔ F (o 0).1 = (o 0).2 := by
    constructor
    · intro h
      exact h.2 0
    · intro h
      constructor
      · intro i j _
        apply Fin.ext
        have := i.isLt
        have := j.isLt
        omega
      · intro i
        have hi : i = 0 := by
          apply Fin.ext
          have := i.isLt
          omega
        simpa only [hi] using h
  have ho (F : X → Y) (o : MacCircuit.Output X Y 0) :
      MacCircuit.outcomeProbability X Y s F o = MacCircuit.outcomeProbability X Y s F₀ o := rfl
  calc
    MacCircuit.success X Y (BridgeCore.law p) s =
        ∑ o, (∑ F, if F (o 0).1 = (o 0).2 then p.mass F else 0) *
          MacCircuit.outcomeProbability X Y s F₀ o := by
      unfold MacCircuit.success
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro F _
      rw [if_congr (hw F o) rfl rfl, ho]
      split_ifs <;> simp [BridgeCore.law]
    _ = ∑ o, (1/(Fintype.card Y:ℝ)) * MacCircuit.outcomeProbability X Y s F₀ o := by
      simp_rw [onewise_event p hp]
    _ = 1/(Fintype.card Y:ℝ) := by
      rw [← Finset.mul_sum, MacCircuit.outcomeProbability_total, mul_one]

theorem sanity_zero_query (p : KeyDistribution X Y) (hX : 1 ≤ Fintype.card X)
    (hY : 2 ≤ Fintype.card Y) (hp : KWise 1 p.mass) : OPT X Y p 0 = 1/(Fintype.card Y:ℝ) := by
  rw [BridgeCore.optimum_eq]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, Or.inl rfl⟩
    · rintro v (rfl | ⟨n,s,rfl⟩)
      · positivity
      · exact le_of_eq (zero_query_success p hp s)
  · have h := MacExact.lemmaL (BridgeCore.law p) 0 hX hY
    simpa [MacBounds.u] using h

attribute [-instance] ZMod.instField in
theorem sanity_uniform_binary_q0 : OPT (Fin 1) (ZMod 2) (uniformLaw (Fin 1) (ZMod 2)) 0 = 1/2 := by
  rw [sanity_zero_query (uniformLaw _ _) (by decide) (by decide)
    (by rw [uniformLaw_mass]; exact MacBounds.uniform_kwise 1)]
  norm_num
end SolutionMAC
