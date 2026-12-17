module

public import Proofs.PostSigning.SanityBounds
public import Proofs.PostSigning.Laws

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
open ChallengeMAC2

theorem constant_lowInput (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) (q d : ℕ) :
    lowInput X Y p q d (fun _ _ => 1) := by
  intro i
  apply Submodule.subset_span
  refine ⟨fun _ => 1,?_,?_⟩
  · simp [characterWeight]
  · apply congrArg (weighted X Y p)
    funext F
    simp [characterValue]

theorem constant_norm_one (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) : inputNormSq X Y p (fun _ (_ : Fin 1) => 1) = 1 := by
  simpa only [inputNormSq,normSq,Complex.normSq_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Nat.cast_one,one_smul,mul_one] using p.total

end BridgeMAC2

namespace SolutionMAC2
open ChallengeMAC2

attribute [-instance] ZMod.instField in
theorem sanity_nonvacuity_q1 :
    ∃ (p : KeyDistribution (Fin 2) (ZMod 2)) (Ψ : Input (Fin 2) (ZMod 2) 1)
      (T : VerifyTree (Fin 2) (ZMod 2) 1 2) (S : GameStrategy (Fin 2) (ZMod 2) 1 2),
      KWise _ _ 3 p.mass ∧ lowInput _ _ p 1 1 Ψ ∧ inputNormSq _ _ p Ψ=1 ∧ Normalised T [] ∧
      gameWin _ _ p S = 1/2 := by
  let p := uniformLaw (Fin 2) (ZMod 2)
  have hp : KWise (Fin 2) (ZMod 2) 2 p.mass := BridgeMAC2.uniform_kwise 2
  obtain ⟨S,hS⟩ := learn_and_hunt (Fin 2) (ZMod 2) p 1 2 (by omega) (by simp) hp
  refine ⟨p,(fun _ _ => 1),.stop 1 2,S,BridgeMAC2.uniform_kwise 3,
    BridgeMAC2.constant_lowInput _ _ p 1 1,BridgeMAC2.constant_norm_one _ _ p,?_,?_⟩
  · trivial
  · norm_num at hS
    exact hS

attribute [-instance] ZMod.instField in
theorem sanity_classical_values :
    averageWinMass (Fin 1) (ZMod 2) 0 (uniformLaw _ _) guessOnce (fun _ _ => 1)=1/2 ∧
    averageWinMass (Fin 1) (ZMod 2) 0 (uniformLaw _ _) guessTwice (fun _ _ => 1)=1 := by
  constructor
  · have he : averageWinMass (Fin 1) (ZMod 2) 0 (uniformLaw _ _) guessOnce (fun _ _ => 1) =
        eventMass (Fin 1) (ZMod 2) (uniformLaw _ _) 0 0 := by
      unfold averageWinMass eventMass
      apply Finset.sum_congr rfl
      intro F _
      by_cases h : F 0 = 0
      · simp [guessOnce,winMass,h,pureDensity,Matrix.trace]
      · simp [guessOnce,winMass,h]
    rw [he]
    simpa using BridgeMAC2.uniform_event (X:=Fin 1) (Y:=ZMod 2) 0 0
  · have hw (F : Fin 1 → ZMod 2) :
        winMass 0 guessTwice F ∅ (pureDensity (fun (_ : Fin 1) => 1)) = 1 := by
      have hy : F 0=0 ∨ F 0=1 := by
        have h (y : ZMod 2) : y=0 ∨ y=1 := by fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
        exact h (F 0)
      rcases hy with h|h <;> simp [guessTwice,winMass,h,pureDensity,Matrix.trace]
    unfold averageWinMass
    simp only [hw,mul_one]
    exact (uniformLaw (Fin 1) (ZMod 2)).total

theorem sanity_repeated_pair (X Y : Type) [DecidableEq X] [DecidableEq Y]
    (pair : X × Y) (F : X → Y) (ρ : Matrix (Fin 1) (Fin 1) ℂ) :
    winMass 1 (.query pair (.query pair (.stop 1 0) (.stop 1 0))
      (.query pair (.stop 1 0) (.stop 1 0))) F ∅ ρ=0 := by
  by_cases h : F pair.1 = pair.2 <;> simp [winMass,h]

end SolutionMAC2
end
