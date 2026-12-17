module

public import Proofs.Collections.Interleaving

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ChallengeMAC3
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
section KnownValues
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]
end KnownValues
section Interleaved
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem lemmaM (K : Finset X) (fK : Known X K → Y) (p : KeyDistribution (Unknown X K) Y)
    (q s d N : ℕ) (hs : s ≤ q) (hp : KWise (Unknown X K) Y (2*q) p.mass)
    (Ψ : Input (Unknown X K) Y d) (hΨ : lowInput (Unknown X K) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) (hT : RejectAdmissible K T ∅) :
    Mass q K fK p T Ψ ≤ q * inputNormSq (Unknown X K) Y p Ψ ∧
    ∀ nodes, subsetMass q K fK p T Ψ nodes ≤ q * inputNormSq (Unknown X K) Y p Ψ := by
  exact @SolutionMAC3.lemmaM X Y _ _ _ _ _ K fK p q s d N hs hp Ψ hΨ T hT


theorem theoremC_K (known : Finset X) (fK : Known X known → Y)
    (p : KeyDistribution (Unknown X known) Y) (q s d N : ℕ) (hs : s ≤ q)
    (hp : KWise (Unknown X known) Y (2*q+1) p.mass)
    (Ψ : Input (Unknown X known) Y d) (hΨ : lowInput (Unknown X known) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) :
    continuationWinMass q known fK p T Ψ ≤
      min 1 (K q * (N-q:ℕ) / Fintype.card Y) * inputNormSq (Unknown X known) Y p Ψ := by
  exact @SolutionMAC3.theoremC_K X Y _ _ _ _ _ known fK p q s d N hs hp Ψ hΨ T


theorem theoremC_Kstar (known : Finset X) (fK : Known X known → Y)
    (p : KeyDistribution (Unknown X known) Y) (q s d N : ℕ) (hs : s ≤ q)
    (hp : KWise (Unknown X known) Y (2*q+1) p.mass)
    (Ψ : Input (Unknown X known) Y d) (hΨ : lowInput (Unknown X known) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) :
    continuationWinMass q known fK p T Ψ ≤
      min 1 (Kstar q * (N-q:ℕ) / Fintype.card Y) * inputNormSq (Unknown X known) Y p Ψ := by
  exact @SolutionMAC3.theoremC_Kstar X Y _ _ _ _ _ known fK p q s d N hs hp Ψ hΨ T


theorem theoremC_game (p : KeyDistribution X Y) (q N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    interleavedWin p S ≤ min 1 (K q * (N-q:ℕ) / Fintype.card Y) := by
  exact @SolutionMAC3.theoremC_game X Y _ _ _ _ _ p q N hp S


theorem theoremC_game_Kstar (p : KeyDistribution X Y) (q N : ℕ)
    (hp : KWise X Y (2*q+1) p.mass) (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    interleavedWin p S ≤ min 1 (Kstar q * (N-q:ℕ) / Fintype.card Y) := by
  exact @SolutionMAC3.theoremC_game_Kstar X Y _ _ _ _ _ p q N hp S


theorem interleaved_contains_postsigning (q N : ℕ) (S : GameStrategy X Y q N) :
    ∃ I : InterleavedStrategy (X:=X) (Y:=Y) q N,
      ∀ F, interleavedPerKeyWin I F = perKeyWin X Y S F := by
  exact @SolutionMAC3.interleaved_contains_postsigning X Y _ _ _ _ _ q N S


theorem sanity_uniform_kwise (k : ℕ) : KWise X Y k (uniformLaw X Y).mass := by
  exact @SolutionMAC3.sanity_uniform_kwise X Y _ _ _ _ _ k


theorem sanity_nonzero_low_input (p : KeyDistribution X Y) :
    ∃ Ψ : Input X Y 1, lowInput X Y p 0 1 Ψ ∧ inputNormSq X Y p Ψ=1 := by
  exact @SolutionMAC3.sanity_nonzero_low_input X Y _ _ _ _ _ p


theorem sanity_constants : K 0=1 ∧ K 1=4 ∧ K 2=18 ∧ K 3=110 ∧ Kstar 0=1 ∧
    Kstar 1=4 ∧ Kstar 2=9+4*Real.sqrt 2 := by
  exact @SolutionMAC3.sanity_constants


theorem sanity_zero_query_bound (N : ℕ) :
    min 1 (K 0 * (N-0:ℕ) / Fintype.card Y) = min 1 ((N:ℝ)/Fintype.card Y) := by
  exact @SolutionMAC3.sanity_zero_query_bound Y _ _ _ N


theorem sanity_probability_direction (p : KeyDistribution X Y) (q N : ℕ)
    (S : InterleavedStrategy (X:=X) (Y:=Y) q N) :
    0 ≤ interleavedWin p S ∧ interleavedWin p S ≤ 1 := by
  exact @SolutionMAC3.sanity_probability_direction X Y _ _ _ _ _ p q N S


theorem sanity_raw_mass_direction (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    0 ≤ continuationWinMass q K fK p T Ψ ∧
      continuationWinMass q K fK p T Ψ ≤ inputNormSq (Unknown X K) Y p Ψ := by
  exact @SolutionMAC3.sanity_raw_mass_direction X Y _ _ _ _ _ q K fK p d t N T Ψ


theorem sanity_too_few_verifications (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ) (hN : N ≤ q)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    continuationWinMass q K fK p T Ψ = 0 := by
  exact @SolutionMAC3.sanity_too_few_verifications X Y _ _ _ _ _ q K fK p d t N hN T Ψ


theorem sanity_known_oracle (K : Finset X) (fK : Known X K → Y) (x : X) (hx : x ∈ K) (n : ℕ) :
    (∀ g : Unknown X K → Y,
      pointOracle X Y n (completeKey X Y K fK g) x = pointShift Y n (fK ⟨x,hx⟩)) ∧
    (pointShift Y n (fK ⟨x,hx⟩)).conjTranspose * pointShift Y n (fK ⟨x,hx⟩)=1 ∧
    pointShift Y n (fK ⟨x,hx⟩) * (pointShift Y n (fK ⟨x,hx⟩)).conjTranspose=1 := by
  exact @SolutionMAC3.sanity_known_oracle X Y _ _ _ _ _ K fK x hx n


theorem sanity_subset_univ (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    subsetMass q K fK p T Ψ Finset.univ = Mass q K fK p T Ψ := by
  exact @SolutionMAC3.sanity_subset_univ X Y _ _ _ _ _ q K fK p d t N T Ψ


theorem sanity_mass_nonnegative (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    0 ≤ Mass q K fK p T Ψ := by
  exact @SolutionMAC3.sanity_mass_nonnegative X Y _ _ _ _ _ q K fK p d t N T Ψ


theorem sanity_zero_degree_mass (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    Mass 0 K fK p T Ψ = 0 := by
  exact @SolutionMAC3.sanity_zero_degree_mass X Y _ _ _ _ _ K fK p d t N T Ψ

end Interleaved

theorem sanity_guess_once : guessingMass 0 guessOnceI = 1/2 := by
  exact @SolutionMAC3.sanity_guess_once


theorem sanity_guess_twice : guessingMass 0 guessTwiceI = 1 := by
  exact @SolutionMAC3.sanity_guess_twice


attribute [-instance] ZMod.instField in
theorem sanity_known_accept_not_new :
    continuationWinMass (X:=Fin 1) (Y:=ZMod 2) 0 ({0} : Finset (Fin 1))
      (fun _ => 0) (uniformLaw (Unknown (Fin 1) ({0} : Finset (Fin 1))) (ZMod 2))
      (.verify (0,0) (.stop 1 0 0) (.stop 1 0 0)) (fun _ _ => 1) = 0 := by
  exact @SolutionMAC3.sanity_known_accept_not_new


theorem sanity_repeated_pair : guessingMass 1 repeatedGuessI = 0 := by
  exact @SolutionMAC3.sanity_repeated_pair


attribute [-instance] ZMod.instField in
theorem sanity_nonvacuity_q1 :
    ∃ S : InterleavedStrategy (X:=Fin 2) (Y:=ZMod 2) 1 2,
      interleavedWin (uniformLaw (Fin 2) (ZMod 2)) S = 1/2 := by
  exact @SolutionMAC3.sanity_nonvacuity_q1


attribute [-instance] ZMod.instField in
theorem sanity_mass_tight_q1 :
    let p := uniformLaw (Unknown (Fin 1) ∅) (ZMod 2)
    KWise (Unknown (Fin 1) ∅) (ZMod 2) 2 p.mass ∧
    lowInput (Unknown (Fin 1) ∅) (ZMod 2) p 1 1 binaryPhaseInput ∧
    inputNormSq (Unknown (Fin 1) ∅) (ZMod 2) p binaryPhaseInput=1 ∧
    RejectAdmissible ∅ guessTwiceI ∅ ∧
    Mass 1 ∅ emptyKnown p guessTwiceI binaryPhaseInput=1 := by
  exact @SolutionMAC3.sanity_mass_tight_q1

end ChallengeMAC3
end
