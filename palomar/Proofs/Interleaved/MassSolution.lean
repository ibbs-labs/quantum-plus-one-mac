module

public import Proofs.Interleaved.MassTransport

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC3
open ChallengeMAC3 BridgeMAC3
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem apply_mass {Z : Type} [Fintype Z] [DecidableEq Z] {s q d n : ℕ}
    (r : X → Y ⊕ Z) (p : KeyDistribution Z Y) (hs : s ≤ q) (hp : KWise Z Y (2*q) p.mass)
    (C : MAC.Interleaved.Circuit (Option X) Y n)
    (hb : MAC.Interleaved.quantumBudget C ≤ q-s)
    (ht : MAC.Interleaved.Fresh (rd r) C (fun _ => ∅))
    (h : d ≤ D X Y n) (Φ : Input Z Y d) (hf : ∀ i, (fun g => Φ g i) ∈ MAC.Fourier.Vq s) :
    MAC.Interleaved.mass true q p.mass (rd r) C (fun g => embed h (Φ g)) ≤
      (q:ℝ) * MAC.Coefficients.jointEnergy p.mass (fun g => embed h (Φ g)) :=
  by
    have hz : (inferInstance : DecidableEq Z) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
    cases hz
    have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
    cases hy
    have hk := (fourier_kwise (X:=Z) (Y:=Y) (2*q) p.mass).mp hp
    have hd := embed_vq h s Φ hf
    have h0 := MAC.Interleaved.lemmaM (A:=Option X) (X:=Z) (Y:=Y) (n:=n) (q:=q) (s:=s)
      hs p.mass (fourier_probability p)
    have h2 := h0 hk
    have h3 := h2 (rd r) C hb
    have h00 := h3 ht
    have h1 := h00 (fun g => embed h (Φ g)) hd
    exact h1

theorem full_mass (K : Finset X) (fK : Known X K → Y) (p : KeyDistribution (Unknown X K) Y)
    (q s d N : ℕ) (hs : s ≤ q) (hp : KWise (Unknown X K) Y (2*q) p.mass)
    (Ψ : Input (Unknown X K) Y d) (hΨ : lowInput (Unknown X K) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) (hT : RejectAdmissible K T ∅) :
    Mass q K fK p T Ψ ≤ q * inputNormSq (Unknown X K) Y p Ψ := by
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  obtain ⟨Φ,hf,he⟩ := raw_representative p s d Ψ hΨ
  let h := (dims_le T).trans (nD X Y (width T))
  have hfresh := convert_fresh K fK T le_rfl ∅ hT
  have hz : seenAt (Y:=Y) K ∅ = fun _ => ∅ := by funext a; simp [seenAt]
  rw [hz] at hfresh
  have b := apply_mass (access K fK) p hs hp (convertTree T le_rfl) (costs T le_rfl).1 hfresh h Φ hf
  have hm := convert_mass K fK p q hp T le_rfl ∅ hT s (Nat.add_sub_of_le hs).le Ψ Φ hf he
  have hen := representative_energy h p Ψ Φ he
  have hb : Mass q K fK p T Ψ ≤ q * inputNormSq (Unknown X K) Y p Ψ :=
    hm.symm.trans_le (b.trans_eq (congrArg (fun x => (q:ℝ) * x) hen))
  exact hb

theorem lemmaM (K : Finset X) (fK : Known X K → Y) (p : KeyDistribution (Unknown X K) Y)
    (q s d N : ℕ) (hs : s ≤ q) (hp : KWise (Unknown X K) Y (2*q) p.mass)
    (Ψ : Input (Unknown X K) Y d) (hΨ : lowInput (Unknown X K) Y p s d Ψ)
    (T : InterleavedTree X Y d (q-s) N) (hT : RejectAdmissible K T ∅) :
    Mass q K fK p T Ψ ≤ q * inputNormSq (Unknown X K) Y p Ψ ∧
    ∀ nodes, subsetMass q K fK p T Ψ nodes ≤ q * inputNormSq (Unknown X K) Y p Ψ := by
  have hb := full_mass K fK p q s d N hs hp Ψ hΨ T hT
  refine ⟨hb,fun nodes => le_trans ?_ hb⟩
  rw [← sanity_subset_univ q K fK p d (q-s) N T Ψ]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro i _ _
  unfold nodeMass
  split
  · apply Finset.sum_nonneg
    intro g _
    apply mul_nonneg (p.nonneg g)
    split
    · exact Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)
    · exact le_rfl
  · exact le_rfl

end SolutionMAC3
