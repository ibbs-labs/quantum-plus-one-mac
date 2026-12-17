module

public import Proofs.AttackLibrary.Sharpness.Cosets
public import Proofs.AttackLibrary.AttackAssembly.Attack
public import Proofs.AttackLibrary.AttackSigning.Probability

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Sharpness
open AttackFourier AttackSigning AttackAssembly
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem sparse_query_schedule (q : ℕ) (x0 : X) (ψ : CharacterFamily X Y)
    (hw : charWeight ψ ≤ q) :
    ∃ xs : Fin q → X, ∃ cs : Fin q → AddChar Y ℂ,
      ∀ F : X → Y, (∏ j, cs j (F (xs j))) = eval ψ F := by
  classical
  have hw' : Fintype.card ↥(support ψ) ≤ q := by simpa only [Fintype.card_coe] using! hw
  let e : ↥(support ψ) ↪ Fin q := (Fintype.equivFin ↥(support ψ)).toEmbedding.trans
    (Fin.castLEEmb hw')
  let z (j : Fin q) : X × AddChar Y ℂ :=
    if h : ∃ x, e x = j then ((Classical.choose h).val, ψ (Classical.choose h).val) else (x0,1)
  have hz (x : ↥(support ψ)) : z (e x) = (x.val, ψ x.val) := by
    have h : ∃ y, e y = e x := ⟨x,rfl⟩
    have hc : Classical.choose h = x := e.injective (Classical.choose_spec h)
    simp only [z, dif_pos h, hc]
  refine ⟨fun j => (z j).1,fun j => (z j).2,fun F => ?_⟩
  calc
    (∏ j, (z j).2 (F (z j).1)) = ∏ x : ↥(support ψ), ψ x.val (F x.val) := by
      symm
      apply Fintype.prod_of_injective e e.injective
      · intro j hj
        have hn : ¬∃ x, e x = j := hj
        simp only [z, dif_neg hn, AddChar.one_apply]
      · intro x
        rw [hz]
    _ = eval ψ F := by
      apply Fintype.prod_of_injective Subtype.val Subtype.val_injective
      · intro x hx
        have hn : x ∉ support ψ := by intro h; exact hx ⟨⟨x,h⟩,rfl⟩
        have hψ : ψ x=1 := by simpa [support] using hn
        simp [hψ]
      · intro x
        rfl

theorem outer_unit_phase {A : Type} [Fintype A] (c : ℂ) (hc : ‖c‖=1)
    (v : EuclideanSpace ℂ A) : outer (fun i => (c • v) i) = outer (fun i => v i) := by
  have hcs : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj',hc]
    norm_num
  ext i j
  simp only [outer, PiLp.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = (c * star c) * (v i * star (v j)) := by ring
    _ = _ := by rw [hcs,one_mul]

theorem attack_vector_phase {q n : ℕ} (hn : 0<n) (s : Fin (q+1) ↪ X)
    (β : Fin n → CharacterFamily (Fin (q+1)) Y) (hβ : Function.Injective β)
    (xs : Fin q → Fin n → X) (cs : Fin q → Fin n → AddChar Y ℂ)
    (F : Key X Y) (c : ℂ)
    (hprod : ∀ b, (∏ j, cs j b (F (xs j b))) = c * eval (β b) (F ∘ s)) :
    runVector (attack hn s β hβ xs cs) F
      (memoryState (Y:=Y) (s 0) (fun _ : Fin n => queryScale (Fin n))) q le_rfl =
      c • memoryState (Y:=Y) (s 0) (fun b => queryScale (Fin n)*eval (β b) (F ∘ s)) := by
  let phase : ℕ → Fin n → ℂ := fun k b =>
    if hk : k<q then cs ⟨k,hk⟩ b (F (xs ⟨k,hk⟩ b)) else 1
  have he : ∀ k, k<q → ∀ b,
      oracle X Y n F (prepareAt (s 0) xs cs k (EuclideanSpace.single (memoryIndex (Y:=Y) (s 0) b) 1))=
        phase k b • prepareAt (s 0) xs cs k (EuclideanSpace.single (memoryIndex (Y:=Y) (s 0) b) 1) := by
    intro k hk b
    simpa [phase,hk] using prepareAt_eigen (s 0) xs cs F k hk b
  rw [finalVector_circuit _ (s 0) _ (prepareAt (s 0) xs cs) rfl F phase he
    (by simp [prepareAt])]
  have hp (b : Fin n) : (∏ k ∈ Finset.range q, phase k b) = c * eval (β b) (F ∘ s) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k => phase k b) q]
    have hj (j : Fin q) : phase j b = cs j b (F (xs j b)) := by
      simp only [phase,dif_pos j.isLt]
    simp_rw [hj]
    exact hprod b
  simp_rw [hp]
  simp [memoryState, Finset.smul_sum, smul_smul, mul_assoc, mul_left_comm]

theorem attack_per_key_phase {q n : ℕ} (hn : 0<n) (s : Fin (q+1) ↪ X)
    (β : Fin n → CharacterFamily (Fin (q+1)) Y) (hβ : Function.Injective β)
    (xs : Fin q → Fin n → X) (cs : Fin q → Fin n → AddChar Y ℂ)
    (F : Key X Y) (c : ℂ) (hc : ‖c‖=1)
    (hprod : ∀ b, (∏ j, cs j b (F (xs j b))) = c * eval (β b) (F ∘ s)) :
    (∑ o, if wins X Y q F o then outcomeProbability X Y (attack hn s β hβ xs cs) F o else 0)=
      (n:ℝ)/(Fintype.card Y:ℝ)^(q+1) := by
  have hstate : finalState X Y (attack hn s β hβ xs cs) F=
      outer (fun i => memoryState (Y:=Y) (s 0)
        (fun b => queryScale (Fin n)*eval (β b) (F ∘ s)) i) := by
    unfold finalState
    rw [runState_pure _ (memoryState (Y:=Y) (s 0) (fun _ : Fin n => queryScale (Fin n))) rfl,
      attack_vector_phase hn s β hβ xs cs F c hprod, outer_unit_phase c hc]
  simp only [outcomeProbability,hstate]
  simp only [attack]
  rw [winning_born,blockEffect_probability,frame_success hn]
  simp [Fintype.card_fun]

theorem block_attack_representatives {q n : ℕ} (C : AddSubgroup (X → Y))
    (hn : 0<n) (s : Fin (q+1) ↪ X) (ξ : AddChar C ℂ)
    (β : Fin n → CharacterFamily (Fin (q+1)) Y) (hβ : Function.Injective β)
    (ψ : Fin n → CharacterFamily X Y) (hw : ∀ b, charWeight (ψ b) ≤ q)
    (hrep : ∀ c : C, ∀ b, eval (ψ b) c.val = ξ c * eval (β b) (c.val ∘ s)) :
    ∃ A : Strategy X Y q n,
      success X Y (cosetDistribution C 0) A = (n:ℝ)/(Fintype.card Y:ℝ)^(q+1) := by
  classical
  choose xs cs hprod using fun b => sparse_query_schedule q (s 0) (ψ b) (hw b)
  let A := attack hn s β hβ (fun j b => xs b j) (fun j b => cs b j)
  refine ⟨A,?_⟩
  have hkey (c : C) :
      (∑ o, if wins X Y q c.val o then outcomeProbability X Y A c.val o else 0) =
        (n:ℝ)/(Fintype.card Y:ℝ)^(q+1) := by
    apply attack_per_key_phase hn s β hβ _ _ c.val (ξ c) (AddChar.norm_apply ξ c)
    intro b
    rw [hprod b c.val, hrep c b]
  change AttackFourier.expectation (cosetMass C 0)
    (fun F => ∑ o, if wins X Y q F o then outcomeProbability X Y A F o else 0) = _
  rw [coset_expectation]
  simp only [zero_add,hkey,AttackFourier.expectation,AttackFourier.uniform,smul_eq_mul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hnC : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  <;> ring

end Sharpness
