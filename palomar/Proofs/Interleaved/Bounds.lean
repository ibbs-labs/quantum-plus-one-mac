module

public import Proofs.Interleaved.RunBridge

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix MAC.Interleaved
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
open ChallengeMAC3
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [AddCommGroup Y]

def access (K : Finset X) (f : Known X K → Y) (x : X) : Y ⊕ Unknown X K :=
  if h : x ∈ K then Sum.inl (f ⟨x,h⟩) else Sum.inr ⟨x,h⟩

def inclusion (K : Finset X) : Unknown X K ↪ X := ⟨Subtype.val,Subtype.val_injective⟩

theorem access_ok (K : Finset X) (f : Known X K → Y) (x : X) :
    match access K f x with
    | .inl _ => x ∈ K
    | .inr z => x ∉ K ∧ inclusion K z = x := by
  by_cases h : x ∈ K <;> simp [access,h,inclusion]

theorem read_eq (K : Finset X) (f : Known X K → Y) (g : Unknown X K → Y) :
    (fun x => knownRead (rd (access K f)) g (some x)) = completeKey X Y K f g := by
  funext x
  by_cases h : x ∈ K <;> simp [knownRead,rd,access,completeKey,h]

theorem viaH (K : Finset X) (j : Z ↪ X) (r : X → Y ⊕ Z)
    (hr : ∀ x, match r x with | .inl _ => x ∈ K | .inr a => x ∉ K ∧ j a = x)
    (p : KeyDistribution Z Y) (q s d N : ℕ) (hs : s ≤ q) (hp : KWise Z Y (2*q+1) p.mass)
    (Ψ : Input Z Y d) (hΨ : lowInput Z Y p s d Ψ) (T : InterleavedTree X Y d (q-s) N)
    (C : ℝ) (hc : Bound q C) :
    (∑ g,p.mass g * newWinMass q K T (fun x => knownRead (rd r) g (some x)) ∅ (pureDensity (Ψ g))) ≤
    min 1 (C * (N-q:ℕ) / Fintype.card Y) * inputNormSq Z Y p Ψ := by
  have hx : (inferInstance : DecidableEq Z) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  obtain ⟨Φ,hΦ,he⟩ := raw_representative p s d Ψ hΨ
  let h := (dims_le T).trans (nD X Y (width T))
  obtain ⟨hq,hv⟩ := costs T le_rfl
  have b := claimH q s N C hc (rd r) (convertTree T le_rfl) hs hq hv p.mass
    (fourier_probability p) ((fourier_kwise _ _).mp hp) (fun g => embed h (Φ g)) (embed_vq h s Φ hΦ)
  rw [representative_energy h p Ψ Φ he] at b
  refine le_trans (le_of_eq ?_) b
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : p.mass g = 0
  · simp [hg]
  rw [convert_run T le_rfl K j r hr q g ∅ (Φ g),Finset.map_empty,he g (lt_of_le_of_ne (p.nonneg g) (Ne.symm hg))]

theorem key_bounds (K : Finset X) (j : Z ↪ X) (r : X → Y ⊕ Z)
    (hr : ∀ x, match r x with | .inl _ => x ∈ K | .inr a => x ∉ K ∧ j a = x)
    {d t N : ℕ} (q : ℕ) (T : InterleavedTree X Y d t N) (g : Z → Y) (v : Fin d → ℂ) :
    let w := newWinMass q K T (fun x => knownRead (rd r) g (some x)) ∅ (pureDensity v)
    0 ≤ w ∧ w ≤ normSq v ∧ (N ≤ q → w = 0) := by
  let h := (dims_le T).trans (nD X Y (width T))
  have e := convert_run T le_rfl K j r hr q g ∅ v
  rw [Finset.map_empty] at e
  have b := run_win_bounds (rd r) (convertTree T le_rfl) q g (embed h v) ∅
  rw [e,energy_embed] at b
  refine ⟨b.1,b.2,fun hn => e.symm.trans ?_⟩
  apply insufficient
  simpa using (costs T le_rfl).2.trans hn

end BridgeMAC3
