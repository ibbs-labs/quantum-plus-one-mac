module

public import Proofs.Interleaved.Bounds

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC3
open ChallengeMAC3 BridgeMAC3
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem theoremC_K (known : Finset X) (fK : Known X known → Y)
    (p : KeyDistribution (Unknown X known) Y) (q s d N : ℕ) (hs : s ≤ q)
    (hp : KWise (Unknown X known) Y (2*q+1) p.mass)
    (Ψ : Input (Unknown X known) Y d) (hΨ : lowInput (Unknown X known) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) :
    continuationWinMass q known fK p T Ψ ≤
      min 1 (K q * (N-q:ℕ) / Fintype.card Y) * inputNormSq (Unknown X known) Y p Ψ := by
  have b := viaH known (inclusion known) (access known fK) (by intro x; by_cases h : x ∈ known <;> simp [access,h,inclusion]) p q s d N hs hp Ψ hΨ T _ (MAC.Interleaved.H_K q)
  simp only [read_eq,K_eq] at b
  exact b

theorem theoremC_Kstar (known : Finset X) (fK : Known X known → Y)
    (p : KeyDistribution (Unknown X known) Y) (q s d N : ℕ) (hs : s ≤ q)
    (hp : KWise (Unknown X known) Y (2*q+1) p.mass)
    (Ψ : Input (Unknown X known) Y d) (hΨ : lowInput (Unknown X known) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) :
    continuationWinMass q known fK p T Ψ ≤
      min 1 (Kstar q * (N-q:ℕ) / Fintype.card Y) * inputNormSq (Unknown X known) Y p Ψ := by
  have b := viaH known (inclusion known) (access known fK) (by intro x; by_cases h : x ∈ known <;> simp [access,h,inclusion]) p q s d N hs hp Ψ hΨ T _ (MAC.Interleaved.H_Kstar q)
  simp only [read_eq,Kstar_eq] at b
  exact b

theorem sanity_uniform_kwise (k : ℕ) : KWise X Y k (uniformLaw X Y).mass := by
  exact uniform_kwise k

theorem sanity_nonzero_low_input (p : KeyDistribution X Y) :
    ∃ Ψ : Input X Y 1, lowInput X Y p 0 1 Ψ ∧ inputNormSq X Y p Ψ=1 := by
  exact ⟨_,constant_lowInput X Y p 0 1,constant_norm_one X Y p⟩

theorem sanity_constants : K 0=1 ∧ K 1=4 ∧ K 2=18 ∧ K 3=110 ∧ Kstar 0=1 ∧
    Kstar 1=4 ∧ Kstar 2=9+4*Real.sqrt 2 := by
  have h8 : Real.sqrt 8 = 2*Real.sqrt 2 := by
    calc
      _ = Real.sqrt ((4:ℝ)*2) := by norm_num
      _ = Real.sqrt 4 * Real.sqrt 2 := Real.sqrt_mul (by norm_num) _
      _ = _ := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [K,Kstar,h8]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem sanity_zero_query_bound (N : ℕ) :
    min 1 (K 0 * (N-0:ℕ) / Fintype.card Y) = min 1 ((N:ℝ)/Fintype.card Y) := by
  simp [K]

theorem sanity_raw_mass_direction (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    0 ≤ continuationWinMass q K fK p T Ψ ∧
      continuationWinMass q K fK p T Ψ ≤ inputNormSq (Unknown X K) Y p Ψ := by
  have hh (g : Unknown X K → Y) := key_bounds K (inclusion K) (access K fK) (by intro x; by_cases h : x ∈ K <;> simp [access,h,inclusion]) q T g (Ψ g)
  simp only [read_eq] at hh
  exact ⟨Finset.sum_nonneg (fun g _ => mul_nonneg (p.nonneg g) (hh g).1),
    Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left (hh g).2.1 (p.nonneg g))⟩

theorem sanity_too_few_verifications (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ) (hN : N ≤ q)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    continuationWinMass q K fK p T Ψ = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  have h := (key_bounds K (inclusion K) (access K fK) (by intro x; by_cases h : x ∈ K <;> simp [access,h,inclusion]) q T g (Ψ g)).2.2 hN
  rw [read_eq] at h
  rw [h,mul_zero]

theorem sanity_subset_univ (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    subsetMass q K fK p T Ψ Finset.univ = Mass q K fK p T Ψ := by
  unfold subsetMass Mass
  let L := allRejectNodes K fK T Ψ
  rw [Fin.sum_univ_def]
  change ((List.finRange L.length).map ((ChallengeMAC3.nodeMass q p) ∘ L.get)).sum = _
  have hl : (List.finRange L.length).map L.get = L := by
    apply List.ext_getElem <;> simp
  rw [← List.map_map,hl]

theorem sanity_mass_nonnegative (q : ℕ) (K : Finset X) (fK : Known X K → Y)
    (p : KeyDistribution (Unknown X K) Y) (d t N : ℕ)
    (T : InterleavedTree X Y d t N) (Ψ : Input (Unknown X K) Y d) :
    0 ≤ Mass q K fK p T Ψ := by
  unfold Mass
  apply List.sum_nonneg
  intro a ha
  obtain ⟨node,_,rfl⟩ := List.mem_map.mp ha
  unfold nodeMass
  split
  · apply Finset.sum_nonneg
    intro g _
    apply mul_nonneg (p.nonneg g)
    split
    · exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
    · exact le_rfl
  · exact le_rfl

attribute [-instance] ZMod.instField in
theorem sanity_known_accept_not_new :
    continuationWinMass (X:=Fin 1) (Y:=ZMod 2) 0 ({0} : Finset (Fin 1))
      (fun _ => 0) (uniformLaw (Unknown (Fin 1) ({0} : Finset (Fin 1))) (ZMod 2))
      (.verify (0,0) (.stop 1 0 0) (.stop 1 0 0)) (fun _ _ => 1) = 0 := by
  simp [continuationWinMass,newWinMass,completeKey]

theorem sanity_repeated_pair : guessingMass 1 repeatedGuessI = 0 := by
  simp [guessingMass,repeatedGuessI,newWinMass,apply_ite,ite_apply]

end SolutionMAC3
