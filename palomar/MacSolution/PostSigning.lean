module

public import Proofs.Collections.PostSigning
public import Proofs.Collections.PolynomialGame

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ChallengeMAC2
section Keys
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end Keys
section Verification
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
end Verification
section Expectations
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end Expectations
section Signing
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end Signing
section FiniteLaws
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty A]
end FiniteLaws
section Targets
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem lemma52 (p : KeyDistribution X Y) (q d : ℕ) (hp : KWise X Y (2*q+1) p.mass)
    (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ) (a : X) (y : Y)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
    (∑ F, p.mass F * (if F a=y then quad M (unexplained X Y p q a Ψ F) else 0)) =
      1/(Fintype.card Y:ℝ) * ∑ F, p.mass F * quad M (unexplained X Y p q a Ψ F) := by
  exact @SolutionMAC2.lemma52 X Y _ _ _ _ _ p q d hp Ψ hΨ a y M hM


theorem lemma53_i (q d : ℕ) (c : Coefficients X Y d) (hc : coefficientDegree X Y c q) (a : X) (y : Y) :
    ∃ g : Coefficients (Outside X a) Y d,
      coefficientDegree (Outside X a) Y g (q-1) ∧ (q=0 → g=0) ∧
      ∀ F : X → Y, F a=y →
        explainedPolynomial X Y c a F = polynomialInput (Outside X a) Y g (restrictOutside X Y a F) := by
  exact @SolutionMAC2.lemma53_i X Y _ _ _ _ _ q d c hc a y


theorem lemma53_ii (p : KeyDistribution X Y) (k : ℕ) (hk : 1 ≤ k)
    (hp : KWise X Y k p.mass) (a : X) (y : Y) :
    (∀ g, 0 ≤ conditionalMass X Y p a y g) ∧
    (∑ g, conditionalMass X Y p a y g)=1 ∧
    KWise (Outside X a) Y (k-1) (conditionalMass X Y p a y) ∧
    ∀ h : (Outside X a → Y) → ℝ,
      (∑ F, p.mass F * (if F a=y then h (restrictOutside X Y a F) else 0)) =
        1/(Fintype.card Y:ℝ) * ∑ g, conditionalMass X Y p a y g * h g := by
  exact @SolutionMAC2.lemma53_ii X Y _ _ _ _ _ p k hk hp a y


theorem lemma54 (p : KeyDistribution X Y) (q d N : ℕ) (hp : KWise X Y (2*q) p.mass)
    (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ) (T : VerifyTree X Y d N)
    (hT : RejectDistinct T ∅) :
    explainedMass X Y q p T Ψ ≤ (q:ℝ)*inputNormSq X Y p Ψ := by
  exact @SolutionMAC2.lemma54 X Y _ _ _ _ _ p q d N hp Ψ hΨ T hT


theorem theoremLstar_K (p : KeyDistribution X Y) (q d N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ)
    (T : VerifyTree X Y d N) :
    averageWinMass X Y q p T Ψ ≤ K q * (N-q:ℕ)/(Fintype.card Y:ℝ) * inputNormSq X Y p Ψ := by
  exact @SolutionMAC2.theoremLstar_K X Y _ _ _ _ _ p q d N hp Ψ hΨ T


theorem theoremLstar_Kstar (p : KeyDistribution X Y) (q d N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (Ψ : Input X Y d) (hΨ : lowInput X Y p q d Ψ)
    (T : VerifyTree X Y d N) :
    averageWinMass X Y q p T Ψ ≤ Kstar q * (N-q:ℕ)/(Fintype.card Y:ℝ) * inputNormSq X Y p Ψ := by
  exact @SolutionMAC2.theoremLstar_Kstar X Y _ _ _ _ _ p q d N hp Ψ hΨ T


theorem theoremLstar_game (p : KeyDistribution X Y) (q N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (S : GameStrategy X Y q N) :
    gameWin X Y p S ≤ min 1 (K q * (N-q:ℕ)/(Fintype.card Y:ℝ)) := by
  exact @SolutionMAC2.theoremLstar_game X Y _ _ _ _ _ p q N hp S


theorem normalisation_wlog (d N : ℕ) (T : VerifyTree X Y d N) :
    ∃ T' : VerifyTree X Y d N, Normalised T' [] ∧ RejectDistinct T' ∅ ∧ noMoreQueries T T' ∧
      ∀ q F (ρ : Matrix (Fin d) (Fin d) ℂ), ρ.PosSemidef → winMass q T' F ∅ ρ = winMass q T F ∅ ρ := by
  exact @SolutionMAC2.normalisation_wlog X Y _ _ _ _ _ d N T


theorem learn_and_hunt (p : KeyDistribution X Y) (q N : ℕ) (hN : q ≤ N)
    (hX : q+1 ≤ Fintype.card X) (hp : KWise X Y (q+1) p.mass) :
    ∃ S : GameStrategy X Y q N, gameWin X Y p S = min 1 ((N-q:ℕ)/(Fintype.card Y:ℝ)) := by
  exact @SolutionMAC2.learn_and_hunt X Y _ _ _ _ _ p q N hN hX hp

end Targets

theorem theoremS_game (p q : ℕ) [NeZero p] (hp : p.Prime) (hsize : 2*q+1 ≤ p) :
    (∀ F, 0 ≤ polynomialMass p q F) ∧ (∑ F, polynomialMass p q F)=1 ∧
    KWise (ZMod p) (ZMod p) (2*q) (polynomialMass p q) ∧
    ¬ KWise (ZMod p) (ZMod p) (2*q+1) (polynomialMass p q) ∧
    ∃ S : GameStrategy (ZMod p) (ZMod p) q (q+1),
      ∀ c : Fin (2*q) → ZMod p, rho p q ≤ perKeyWin _ _ S (polynomialKey p q c) := by
  exact @SolutionMAC2.theoremS_game p q _ hp hsize


theorem theoremS_crossings (p : ℕ) (hp : p.Prime) :
    (K 1/(p:ℝ) < rho p 1 ↔ 7 ≤ p) ∧
    (K 2/(p:ℝ) < rho p 2 ↔ 41 ≤ p) ∧
    (K 3/(p:ℝ) < rho p 3 ↔ 673 ≤ p) := by
  exact @SolutionMAC2.theoremS_crossings p hp


attribute [-instance] ZMod.instField in
theorem sanity_nonvacuity_q1 :
    ∃ (p : KeyDistribution (Fin 2) (ZMod 2)) (Ψ : Input (Fin 2) (ZMod 2) 1)
      (T : VerifyTree (Fin 2) (ZMod 2) 1 2) (S : GameStrategy (Fin 2) (ZMod 2) 1 2),
      KWise _ _ 3 p.mass ∧ lowInput _ _ p 1 1 Ψ ∧ inputNormSq _ _ p Ψ=1 ∧ Normalised T [] ∧
      gameWin _ _ p S = 1/2 := by
  exact @SolutionMAC2.sanity_nonvacuity_q1


theorem sanity_weighted_span (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) (q d : ℕ) (Ψ : Input X Y d) :
    lowInput X Y p q d Ψ ↔ ∃ c : Coefficients X Y d, coefficientDegree X Y c q ∧
      ∀ F, 0 < p.mass F → Ψ F = polynomialInput X Y c F := by
  exact @SolutionMAC2.sanity_weighted_span X Y _ _ _ _ _ p q d Ψ


theorem sanity_explained_polynomial (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (p : KeyDistribution X Y) (q d : ℕ) (hp : KWise X Y (2*q) p.mass)
    (c : Coefficients X Y d) (hc : coefficientDegree X Y c q) (a : X) :
    ∀ F, 0 < p.mass F → explained X Y p q a (polynomialInput X Y c) F = explainedPolynomial X Y c a F := by
  exact @SolutionMAC2.sanity_explained_polynomial X Y _ _ _ _ _ p q d hp c hc a


theorem sanity_K_values : K 0=1 ∧ K 1=4 ∧ K 2=18 ∧ K 3=110 := by
  exact @SolutionMAC2.sanity_K_values


theorem sanity_Kstar_values : Kstar 0=1 ∧ Kstar 1=4 ∧ Kstar 2=9+4*Real.sqrt 2 := by
  exact @SolutionMAC2.sanity_Kstar_values


theorem sanity_q0_bound (N m : ℕ) : K 0 * (N-0:ℕ)/(m:ℝ) = (N:ℝ)/(m:ℝ) := by
  exact @SolutionMAC2.sanity_q0_bound N m


theorem sanity_rho_7_1 : rho 7 1=6/7 ∧ K 1/7=4/7 ∧ K 1/7 < rho 7 1 := by
  exact @SolutionMAC2.sanity_rho_7_1


theorem sanity_rho_crossing_equal_q1 : rho 5 1=K 1/5 := by
  exact @SolutionMAC2.sanity_rho_crossing_equal_q1


theorem sanity_game_bounds (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (q N : ℕ) (p : KeyDistribution X Y) (S : GameStrategy X Y q N) :
    (∀ F, 0 ≤ perKeyWin X Y S F ∧ perKeyWin X Y S F ≤ 1) ∧
      0 ≤ gameWin X Y p S ∧ gameWin X Y p S ≤ 1 := by
  exact @SolutionMAC2.sanity_game_bounds X Y _ _ _ _ _ q N p S


theorem sanity_mass_bounds (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (q d N : ℕ) (p : KeyDistribution X Y) (T : VerifyTree X Y d N) (Ψ : Input X Y d) :
    0 ≤ averageWinMass X Y q p T Ψ ∧ averageWinMass X Y q p T Ψ ≤ inputNormSq X Y p Ψ := by
  exact @SolutionMAC2.sanity_mass_bounds X Y _ _ _ _ _ q d N p T Ψ


theorem sanity_too_few_queries (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [AddCommGroup Y] (q N : ℕ) (hN : N ≤ q) (p : KeyDistribution X Y) (S : GameStrategy X Y q N) :
    gameWin X Y p S=0 := by
  exact @SolutionMAC2.sanity_too_few_queries X Y _ _ _ _ _ q N hN p S


attribute [-instance] ZMod.instField in
theorem sanity_conditioning_binary :
    eventMass (Fin 1) (ZMod 2) (uniformLaw _ _) 0 0=1/2 ∧
      (∑ g, conditionalMass (Fin 1) (ZMod 2) (uniformLaw _ _) 0 0 g)=1 := by
  exact @SolutionMAC2.sanity_conditioning_binary


attribute [-instance] ZMod.instField in
theorem sanity_conditioning_ternary :
    eventMass (Fin 1) (ZMod 3) (uniformLaw _ _) 0 0=1/3 ∧
      (∑ g, conditionalMass (Fin 1) (ZMod 3) (uniformLaw _ _) 0 0 g)=1 := by
  exact @SolutionMAC2.sanity_conditioning_ternary


theorem sanity_kzero_counterexample :
    let p := pointLaw (Fin 1) (ZMod 2) (fun _ => 0)
    KWise (Fin 1) (ZMod 2) 0 p.mass ∧ eventMass _ _ p 0 0=1 ∧
      eventMass _ _ p 0 0 ≠ 1/(Fintype.card (ZMod 2):ℝ) := by
  exact @SolutionMAC2.sanity_kzero_counterexample


attribute [-instance] ZMod.instField in
theorem sanity_classical_values :
    averageWinMass (Fin 1) (ZMod 2) 0 (uniformLaw _ _) guessOnce (fun _ _ => 1)=1/2 ∧
    averageWinMass (Fin 1) (ZMod 2) 0 (uniformLaw _ _) guessTwice (fun _ _ => 1)=1 := by
  exact @SolutionMAC2.sanity_classical_values


theorem sanity_repeated_pair (X Y : Type) [DecidableEq X] [DecidableEq Y]
    (pair : X × Y) (F : X → Y) (ρ : Matrix (Fin 1) (Fin 1) ℂ) :
    winMass 1 (.query pair (.query pair (.stop 1 0) (.stop 1 0))
      (.query pair (.stop 1 0) (.stop 1 0))) F ∅ ρ=0 := by
  exact @SolutionMAC2.sanity_repeated_pair X Y _ _ pair F ρ


theorem sanity_reject_effect_bound (X Y : Type) [DecidableEq X] [DecidableEq Y]
    (d N l : ℕ) (T : VerifyTree X Y d N) :
    (1 - ((rejectEvents T l).map (fun e => e.effect)).sum).PosSemidef := by
  exact @SolutionMAC2.sanity_reject_effect_bound X Y _ _ d N l T

end ChallengeMAC2
end
