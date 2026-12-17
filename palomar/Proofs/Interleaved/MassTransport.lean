module

public import Proofs.Interleaved.Freshness
public import Proofs.Interleaved.BasicSolutions

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix MAC.Interleaved
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
open ChallengeMAC3
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [AddCommGroup Y]

theorem rectangular {d e s : ℕ} (A : Matrix (Fin e) (Fin d) ℂ) (Φ : Input Z Y d)
    (hf : ∀ i, (fun g => Φ g i) ∈ MAC.Fourier.Vq s) (j : Fin e) :
    (fun g => (A *ᵥ Φ g) j) ∈ MAC.Fourier.Vq s := by
  have he : (fun g => (A *ᵥ Φ g) j) = ∑ i, A j i • (fun g => Φ g i) := by
    funext g
    simp [mulVec,dotProduct,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hf i))

theorem convert_mass (K : Finset X) (f : Known X K → Y) (p : KeyDistribution (Unknown X K) Y)
    (q : ℕ) (hp : KWise (Unknown X K) Y (2*q) p.mass) {d t N : ℕ}
    (T : InterleavedTree X Y d t N) {n : ℕ} (h : width T ≤ n)
    (S : Finset (X × Y)) (ht : RejectAdmissible K T S)
    (s : ℕ) (hs : s+t ≤ q) (Ψ Φ : Input (Unknown X K) Y d)
    (hf : ∀ i, (fun g => Φ g i) ∈ MAC.Fourier.Vq s) (he : ∀g,0<p.mass g → Φ g = Ψ g) :
    mass true q p.mass (rd (access K f)) (convertTree T h)
      (fun g => embed ((dims_le T).trans (h.trans (nD X Y n))) (Φ g)) = Mass q K f p T Ψ := by
  induction T generalizing S s with
  | stop => simp [mass,convertTree,Mass,allRejectNodes]
  | instrument k dims A c next ih =>
    simp only [convertTree,mass,Fin.sum_univ_succ,paddedInstrument,Fin.cases_zero,Fin.cases_succ,
      LinearMap.comp_apply,restrict_embed,zero_add,Mass,allRejectNodes,List.flatMap,List.map_flatten,
      List.sum_flatten,List.map_map,Function.comp_def]
    rw [Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro i _
    exact ih i _ S (ht i) s hs (fun g => A i *ᵥ Ψ g) (fun g => A i *ᵥ Φ g)
      (rectangular (A i) Φ hf)
      (fun g hg => by simp only [he g hg])
  | sign m e next ih =>
    have hm : m ≤ n := (le_max_left _ _).trans h
    have hn : width next ≤ n := (le_max_right _ _).trans h
    let r := access K f
    let V := fun g => oracleOn X Y m e (completeKey X Y K f g) *ᵥ Φ g
    have hv : ∀ i, (fun g => V g i) ∈ MAC.Fourier.Vq (s+1) := by
      intro i
      have b := degree_after e hm ((dims_le next).trans (hn.trans (nD X Y n))) r Φ hf i
      simp only [r,read_eq] at b
      exact b
    simp only [convertTree,mass,shuffle,Fin.sum_univ_one,LinearMap.coe_mk,AddHom.coe_mk,knownQuery,permuteInput]
    have hr := fun g => routed e hm ((dims_le next).trans (hn.trans (nD X Y n))) r g (Φ g)
    simp only [r,read_eq] at hr
    refine Eq.trans (congrArg (mass true q p.mass (rd r) (convertTree next hn)) (funext hr)) ?_
    exact ih hn S ht (s+1) (by omega) (fun g => oracleOn X Y m e (completeKey X Y K f g) *ᵥ Ψ g) V hv (fun g hg => by simp only [V,he g hg])
  | verify pair a b ia ib =>
    obtain ⟨x,y⟩ := pair
    rw [RejectAdmissible] at ht
    obtain ⟨hx,_,ha⟩ := ht
    simp only [convertTree,mass,rd,access,dif_neg hx,Bool.false_eq_true,if_false,Bool.true_or,if_true,
      Mass,allRejectNodes,List.map_cons,List.sum_cons]
    exact congrArg₂ (· + ·) (node_eq K _ p hp x hx y Ψ Φ (fun i => MAC.Fourier.degree_mono (by omega) (hf i)) he)
      (ia _ _ ha s hs Ψ Φ hf he)
end BridgeMAC3
open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
