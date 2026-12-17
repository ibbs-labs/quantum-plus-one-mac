module

public import Proofs.AttackLibrary.AttackFourier.Representation
public import Proofs.AttackLibrary.AttackFourier.Outside

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

theorem restrict_assemble_left {X Y : Type*} [Fintype X] (S : Finset X)
    (a : ↥S → Y) (b : ↥(outside S) → Y) : restrict S (assemble S a b) = a := by
  funext x
  simp [restrict,assemble,x.property]

theorem restrict_assemble_right {X Y : Type*} [Fintype X] (S : Finset X)
    (a : ↥S → Y) (b : ↥(outside S) → Y) : restrict (outside S) (assemble S a b) = b := by
  funext x
  have hx : x.val ∉ S := (Finset.mem_sdiff.mp x.property).2
  simp [restrict,assemble,hx]

theorem charWeight_sum {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (ψ : CharacterFamily X Y) : charWeight ψ = ∑ x, if ψ x ≠ 1 then 1 else 0 := by
  exact Finset.natCast_card_filter (R:=ℕ) (fun x => ψ x ≠ 1) Finset.univ

theorem weight_split {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (ψ : CharacterFamily X Y) :
    charWeight ψ = charWeight (restrict S ψ) + charWeight (restrict (outside S) ψ) := by
  simp only [charWeight_sum,restrict]
  erw [Finset.sum_coe_sort S (fun x => if ψ x ≠ 1 then (1:ℕ) else 0),
    Finset.sum_coe_sort (outside S) (fun x => if ψ x ≠ 1 then (1:ℕ) else 0)]
  symm
  simpa [outside,Finset.compl_eq_univ_sdiff] using
    (Finset.sum_add_sum_compl S (fun x => if ψ x ≠ 1 then (1:ℕ) else 0))

theorem weight_assemble {X Y : Type*} [Fintype X] [AddCommGroup Y] (S : Finset X)
    (a : CharacterFamily ↥S Y) (b : CharacterFamily ↥(outside S) Y) :
    charWeight (assemble S a b) = charWeight a + charWeight b := by
  rw [weight_split S, restrict_assemble_left, restrict_assemble_right]

theorem eval_split {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (ψ : CharacterFamily X Y) (F : X → Y) :
    eval ψ F = eval (restrict S ψ) (restrict S F) *
      eval (restrict (outside S) ψ) (restrict (outside S) F) := by
  simp only [eval,restrict]
  rw [Finset.prod_coe_sort S (fun x => ψ x (F x)),
    Finset.prod_coe_sort (outside S) (fun x => ψ x (F x))]
  symm
  simpa [outside,Finset.compl_eq_univ_sdiff] using
    (Finset.prod_mul_prod_compl S (fun x => ψ x (F x)))

def lowSplitEquiv {X Y : Type*} [Fintype X] [AddCommGroup Y] (S : Finset X) (q : ℕ) :
    LowCharacter X Y q ≃
      Σ χ : LowCharacter ↥(outside S) Y q, LowCharacter ↥S Y (q-charWeight χ.val) where
  toFun ψ :=
    ⟨⟨restrict (outside S) ψ.val,by
      have h := weight_split S ψ.val
      have hp := ψ.property
      omega⟩,
    ⟨restrict S ψ.val,by
      change charWeight (restrict S ψ.val) ≤ q-charWeight (restrict (outside S) ψ.val)
      have h := weight_split S ψ.val
      have hp := ψ.property
      omega⟩⟩
  invFun p := ⟨assemble S p.2.val p.1.val,by
    rw [weight_assemble]
    have ho := p.1.property
    have hi := p.2.property
    omega⟩
  left_inv ψ := by
    apply Subtype.ext
    exact assemble_restrictions S ψ.val
  right_inv p := by
    rcases p with ⟨χ,ψ⟩
    dsimp
    apply Sigma.ext
    · exact Subtype.ext (restrict_assemble_right S ψ.val χ.val)
    · apply (Subtype.heq_iff_coe_eq (by
        intro a
        dsimp
        rw [restrict_assemble_right])).2
      exact restrict_assemble_left S ψ.val χ.val

theorem lowSplit_join_eval {X Y : Type*} [Fintype X] [AddCommGroup Y]
    (S : Finset X) (q : ℕ)
    (χ : LowCharacter ↥(outside S) Y q) (ψ : LowCharacter ↥S Y (q-charWeight χ.val))
    (F : X → Y) :
    eval ((lowSplitEquiv (Y:=Y) S q).symm ⟨χ,ψ⟩).val F =
      eval ψ.val (restrict S F) * eval χ.val (restrict (outside S) F) := by
  change eval (assemble S ψ.val χ.val) F = _
  rw [eval_split S,restrict_assemble_left,restrict_assemble_right]

end AttackFourier
