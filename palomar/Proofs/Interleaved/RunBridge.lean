module

public import Proofs.Interleaved.Transport

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix MAC.Interleaved
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
open ChallengeMAC3
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [AddCommGroup Y]

def pairs (j : Z ↪ X) : (Z × Y) ↪ (X × Y) := j.prodMap (Function.Embedding.refl Y)

theorem convert_run {d t N : ℕ} (T : InterleavedTree X Y d t N) {n : ℕ} (h : width T ≤ n)
    (K : Finset X) (j : Z ↪ X) (r : X → Y ⊕ Z)
    (hr : ∀ x, match r x with | .inl _ => x ∈ K | .inr a => x ∉ K ∧ j a = x)
    (q : ℕ) (g : Z → Y) (B : Finset (Z × Y)) (v : Fin d → ℂ) :
    run (rd r) (convertTree T h) g (embed ((dims_le T).trans (h.trans (nD X Y n))) v) (MAC.wins q) B =
    newWinMass q K T (fun x => knownRead (rd r) g (some x)) (B.map (pairs j)) (pureDensity v) := by
  have hx : (inferInstance : DecidableEq Z) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  induction T generalizing B with
  | stop =>
    simp [convertTree,run,MAC.wins,newWinMass,energy_embed,trace_pure,mul_ite]
  | instrument k dims A c next ih =>
    simp only [convertTree,run,Fin.sum_univ_succ,paddedInstrument,Fin.cases_zero,Fin.cases_succ,
      complement_embed,LinearMap.comp_apply,restrict_embed,newWinMass]
    simp only [MAC.energy,Pi.zero_apply,Complex.normSq_zero,Finset.sum_const_zero,zero_mul,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih i,pure_kraus]
    rfl
  | sign m e next ih =>
    simp only [convertTree,run,shuffle,Fin.sum_univ_one,LinearMap.coe_mk,AddHom.coe_mk,newWinMass,pure_kraus]
    rw [routed]
    exact ih _ _ _
  | verify pair a b ia ib =>
    obtain ⟨x,y⟩ := pair
    have hx := hr x
    cases he : r x with
    | inl z =>
      simp only [convertTree,run,newWinMass,knownRead,rd,he]
      rw [he] at hx
      change x ∈ K at hx
      by_cases hz : z = y
      · simp only [Sum.elim_inl,id_eq,hz,decide_true,if_true,if_pos hx]
        exact ib _ _ _
      · simp only [Sum.elim_inl,id_eq,hz,decide_false,Bool.false_eq_true,if_false]
        exact ia _ _ _
    | inr z =>
      simp only [convertTree,run,newWinMass,knownRead,rd,he]
      rw [he] at hx
      change x ∉ K ∧ j z = x at hx
      by_cases hz : g z = y
      · simp only [Sum.elim_inr,MAC.answer,MAC.record,hz,decide_true,if_true,if_neg hx.1]
        have heq : pairs (Y:=Y) j (z,y) = (x,y) := Prod.ext hx.2 rfl
        simpa only [Finset.map_insert,heq,knownRead,rd] using
          ib ((le_max_right _ _).trans h) (insert (z,y) B) v
      · simp only [Sum.elim_inr,MAC.answer,MAC.record,hz,decide_false,Bool.false_eq_true,if_false]
        exact ia _ _ _
end BridgeMAC3
