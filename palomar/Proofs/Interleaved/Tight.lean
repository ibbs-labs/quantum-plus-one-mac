module

public import Proofs.Interleaved.Small

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC3
open ChallengeMAC3 BridgeMAC3
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem projected_char (p : KeyDistribution X Y) (q : ℕ) (a : X) (χ : Characters X Y)
    (hw : characterWeight X Y χ ≤ q) (hn : χ a ≠ 1) (v : Input X Y 1)
    (hv : ∀ i, (fun g => v g i) = characterValue X Y χ) :
    lowInput X Y p q 1 v ∧ ∀g, 0 < p.mass g → explained X Y p q a v g = v g := by
  constructor
  · intro i
    exact Submodule.subset_span ⟨χ,hw,congrArg (weighted X Y p) (hv i)⟩
  intro g hg
  funext i
  have h : weighted X Y p (fun F => v F i) ∈ explainedSpace X Y p q a :=
    Submodule.subset_span ⟨χ,hw,hn,congrArg (weighted X Y p) (hv i)⟩
  have he := weighted_explained p q 1 a v i
  have hp : explainedProjector X Y p q a (weightedMap p (fun F => v F i)) =
      weightedMap p (fun F => v F i) :=
    Submodule.starProjection_eq_self_iff.mpr h
  rw [hp] at he
  exact (weighted_eq_iff p (fun F => explained X Y p q a v F i) (fun F => v F i)).mp he g hg

attribute [-instance] ZMod.instField in
def signChar : AddChar (ZMod 2) ℂ where
  toFun y := if y=0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    have hz : (1:ZMod 2)+1=0 := by decide
    intro a b
    have cases₂ (y : ZMod 2) : y=0 ∨ y=1 := by
      fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;> simp [hz]

attribute [-instance] ZMod.instField in
theorem sanity_mass_tight_q1 :
    let p := uniformLaw (Unknown (Fin 1) ∅) (ZMod 2)
    KWise (Unknown (Fin 1) ∅) (ZMod 2) 2 p.mass ∧
    lowInput (Unknown (Fin 1) ∅) (ZMod 2) p 1 1 binaryPhaseInput ∧
    inputNormSq (Unknown (Fin 1) ∅) (ZMod 2) p binaryPhaseInput=1 ∧
    RejectAdmissible ∅ guessTwiceI ∅ ∧
    Mass 1 ∅ emptyKnown p guessTwiceI binaryPhaseInput=1 := by
  intro p
  let a : Unknown (Fin 1) ∅ := ⟨0,by simp⟩
  let χ : Characters (Unknown (Fin 1) ∅) (ZMod 2) := fun _ => signChar
  have hu (x : Unknown (Fin 1) ∅) : x = a := Subtype.ext (Subsingleton.elim _ _)
  have he : (Finset.univ : Finset (Unknown (Fin 1) ∅)) = {a} := by
    ext x
    simp [hu x]
  have hw : characterWeight _ _ χ ≤ 1 := by
    unfold characterWeight
    rw [he]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hn : χ a ≠ 1 := by
    intro h
    have hh := congrArg (fun c : AddChar (ZMod 2) ℂ => c 1) h
    change (if (1:ZMod 2)=0 then (1:ℂ) else -1) = 1 at hh
    norm_num at hh
  have hv (i : Fin 1) : (fun g => binaryPhaseInput g i) = characterValue _ _ χ := by
    funext g
    unfold characterValue
    rw [he,Finset.prod_singleton]
    rfl
  obtain ⟨hl,hp⟩ := projected_char p 1 a χ hw hn binaryPhaseInput hv
  have hnorm (g : Unknown (Fin 1) ∅ → ZMod 2) : normSq (binaryPhaseInput g) = 1 := by
    simp [normSq,binaryPhaseInput]
    split <;> simp
  refine ⟨uniform_kwise 2,hl,?_,?_,?_⟩
  · simp only [inputNormSq,hnorm,mul_one,p.total]
  · simp [guessTwiceI,RejectAdmissible]
  · simp only [Mass,allRejectNodes,guessTwiceI,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [nodeMass,Finset.notMem_empty,not_false_eq_true,dif_pos,← Finset.sum_add_distrib]
    refine Eq.trans ?_ p.total
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : p.mass g = 0
    · simp [hg]
    have heq := hp g (lt_of_le_of_ne (p.nonneg g) (Ne.symm hg))
    have hb (y : ZMod 2) : y=0 ∨ y=1 := by fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hb (g a) with hy|hy <;> simp [a] at heq hy <;> simp [heq,hy,hnorm]

end SolutionMAC3
