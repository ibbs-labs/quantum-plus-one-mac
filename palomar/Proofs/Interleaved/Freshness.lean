module

public import Proofs.Interleaved.Bounds

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix MAC.Interleaved
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
open ChallengeMAC3
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [AddCommGroup Y]

def seenAt (K : Finset X) (S : Finset (X × Y)) (z : Unknown X K) : Finset Y :=
  Finset.univ.filter (fun y => (z.val,y) ∈ S)

theorem convert_fresh (K : Finset X) (f : Known X K → Y) {d t N : ℕ}
    (T : InterleavedTree X Y d t N) {n : ℕ} (h : width T ≤ n) (S : Finset (X × Y))
    (ht : RejectAdmissible K T S) :
    Fresh (rd (access K f)) (convertTree T h) (seenAt K S) := by
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  induction T generalizing S with
  | stop => trivial
  | instrument k dims A c next ih =>
    simp only [convertTree,Fresh]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · trivial
    · exact ih i _ S (ht i)
  | sign m e next ih =>
    simp only [convertTree,Fresh]
    exact fun _ _ => ih _ _ ht
  | verify pair a b ia ib =>
    obtain ⟨x,y⟩ := pair
    rw [RejectAdmissible] at ht
    obtain ⟨hx,hy,ha⟩ := ht
    let z : Unknown X K := ⟨x,hx⟩
    have hu : @Function.update (Unknown X K) (fun _ => Finset Y) (fun a b => Classical.propDecidable (a=b)) (seenAt K S) z (insert y (seenAt K S z)) =
        seenAt K (insert (x,y) S) := by
      funext w
      ext u
      by_cases hw : w = z
      · subst w
        simp [seenAt,z]
      · have hn : w.val ≠ x := fun H => hw (Subtype.ext H)
        simp [Function.update,hw,seenAt,hn]
    simp only [convertTree,Fresh,rd,access,dif_neg hx,Bool.false_eq_true,if_false]
    refine ⟨by simpa [seenAt] using hy,?_⟩
    exact hu.symm ▸ ia ((le_max_left _ _).trans h) _ ha

theorem degree_after {d m n s : ℕ} (e : Fin d ≃ Register X Y m) (hm : m ≤ n)
    (h : d ≤ D X Y n) (r : X → Y ⊕ Z) (Φ : Input Z Y d)
    (hf : ∀ i, (fun g => Φ g i) ∈ MAC.Fourier.Vq s) (i : Fin d) :
    (fun g => (oracleOn X Y m e (fun x => knownRead (rd r) g (some x)) *ᵥ Φ g) i) ∈ MAC.Fourier.Vq (s+1) := by
  let u := route h (slot e hm)
  let U := fun g j => embed h (Φ g) (u.symm j)
  have hd := known_query_degree n s (rd r) U (fun j => embed_vq h s Φ hf (u.symm j)) (u (front h i))
  have he (g : Z → Y) : knownQuery n (rd r) U g (u (front h i)) =
      (oracleOn X Y m e (fun x => knownRead (rd r) g (some x)) *ᵥ Φ g) i := by
    have he := congrFun (routed e hm h r g (Φ g)) (front h i)
    exact he.trans (by simp [front,embed])
  simp_rw [he] at hd
  exact hd

theorem node_eq (K : Finset X) {d L q : ℕ} (h : d ≤ L) (p : KeyDistribution (Unknown X K) Y)
    (hp : KWise (Unknown X K) Y (2*q) p.mass) (x : X) (hx : x ∉ K) (y : Y)
    (Ψ Φ : Input (Unknown X K) Y d)
    (hf : ∀ i, (fun g => Φ g i) ∈ MAC.Fourier.Vq q) (he : ∀g,0<p.mass g → Φ g = Ψ g) :
    MAC.Interleaved.nodeMass q p.mass ⟨x,hx⟩ y (fun g => embed h (Φ g)) =
      ChallengeMAC3.nodeMass q p ⟨d,(x,y),Ψ⟩ := by
  have hz : (inferInstance : DecidableEq (Unknown X K)) =
      (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  simp only [MAC.Interleaved.nodeMass,ChallengeMAC3.nodeMass,dif_pos hx,part_embed,energy_embed]
  refine Finset.sum_congr (by ext; simp) ?_
  intro g _
  by_cases hg : p.mass g = 0
  · simp [hg]
  rw [explained_representative p q d hp Ψ Φ hf he _ g (lt_of_le_of_ne (p.nonneg g) (Ne.symm hg))]
  split_ifs <;> simp [normSq,MAC.energy]
end BridgeMAC3
