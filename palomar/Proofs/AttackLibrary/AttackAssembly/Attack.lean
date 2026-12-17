module

public import Proofs.AttackLibrary.AttackAssembly.FourierFrame
public import Proofs.AttackLibrary.AttackAssembly.Outputs

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
open Finset Matrix AttackSigning AttackFourier
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackAssembly
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y] {q n : ℕ}

def prepareAt (x0 : X) (xs : Fin q → Fin n → X)
    (cs : Fin q → Fin n → AddChar Y ℂ) (k : ℕ) :
    Hilbert X Y n ≃ₗᵢ[ℂ] Hilbert X Y n :=
  if hk : k<q then Classical.choose (preparation_exists x0 (xs ⟨k,hk⟩) (cs ⟨k,hk⟩))
  else LinearIsometryEquiv.refl ℂ _

theorem prepareAt_eigen (x0 : X) (xs : Fin q → Fin n → X)
    (cs : Fin q → Fin n → AddChar Y ℂ) (F : Key X Y) (k : ℕ) (hk : k<q) (b : Fin n) :
    oracle X Y n F (prepareAt x0 xs cs k (EuclideanSpace.single (memoryIndex (Y:=Y) x0 b) 1))=
      cs ⟨k,hk⟩ b (F (xs ⟨k,hk⟩ b)) •
        prepareAt x0 xs cs k (EuclideanSpace.single (memoryIndex (Y:=Y) x0 b) 1) := by
  simp only [prepareAt,dif_pos hk]
  rw [Classical.choose_spec (preparation_exists x0 (xs ⟨k,hk⟩) (cs ⟨k,hk⟩)) b]
  exact queryEigen_oracle F _ _ b

def attack (hn : 0<n) (s : Fin (q+1) ↪ X)
    (β : Fin n → CharacterFamily (Fin (q+1)) Y) (hβ : Function.Injective β)
    (xs : Fin q → Fin n → X) (cs : Fin q → Fin n → AddChar Y ℂ) : Strategy X Y q n where
  initial := pureDensity (memoryState (Y:=Y) (s 0) (fun _ : Fin n => queryScale (Fin n)))
    (uniform_memory_unit n hn (s 0))
  gates := circuitGates (prepareAt (s 0) xs cs)
  measurement := outputEffects s (fun y => blockEffect (frame β y))
  measurement_positive := outputEffects_positive s _ (fun y => blockEffect_positive _)
  measurement_complete := outputEffects_complete s _ (blockEffect_complete _ (frame_complete β hβ))

theorem attack_vector (hn : 0<n) (s : Fin (q+1) ↪ X)
    (β : Fin n → CharacterFamily (Fin (q+1)) Y) (hβ : Function.Injective β)
    (xs : Fin q → Fin n → X) (cs : Fin q → Fin n → AddChar Y ℂ)
    (hprod : ∀ F : Key X Y, ∀ b, (∏ j, cs j b (F (xs j b)))=eval (β b) (F ∘ s))
    (F : Key X Y) :
    runVector (attack hn s β hβ xs cs) F
      (memoryState (Y:=Y) (s 0) (fun _ : Fin n => queryScale (Fin n))) q (le_refl q)=
        memoryState (s 0) (fun b => queryScale (Fin n)*eval (β b) (F ∘ s)) := by
  let phase : ℕ → Fin n → ℂ := fun k b =>
    if hk : k<q then cs ⟨k,hk⟩ b (F (xs ⟨k,hk⟩ b)) else 1
  have he : ∀ k, k<q → ∀ b,
      oracle X Y n F (prepareAt (s 0) xs cs k (EuclideanSpace.single (memoryIndex (Y:=Y) (s 0) b) 1))=
        phase k b • prepareAt (s 0) xs cs k (EuclideanSpace.single (memoryIndex (Y:=Y) (s 0) b) 1) := by
    intro k hk b
    simpa [phase,hk] using prepareAt_eigen (s 0) xs cs F k hk b
  rw [finalVector_circuit _ (s 0) _ (prepareAt (s 0) xs cs) rfl F phase he
    (by simp [prepareAt])]
  apply congrArg (memoryState (Y:=Y) (s 0))
  funext b
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun k => phase k b) q]
  have hephase (j : Fin q) : phase j b=cs j b (F (xs j b)) := by
    simp only [phase,dif_pos j.isLt]
  simp_rw [hephase]
  exact hprod F b

theorem attack_per_key (hn : 0<n) (s : Fin (q+1) ↪ X)
    (β : Fin n → CharacterFamily (Fin (q+1)) Y) (hβ : Function.Injective β)
    (xs : Fin q → Fin n → X) (cs : Fin q → Fin n → AddChar Y ℂ)
    (hprod : ∀ F : Key X Y, ∀ b, (∏ j, cs j b (F (xs j b)))=eval (β b) (F ∘ s))
    (F : Key X Y) :
    (∑ o, if wins X Y q F o then outcomeProbability X Y (attack hn s β hβ xs cs) F o else 0)=
      (n:ℝ)/(Fintype.card Y:ℝ)^(q+1) := by
  have hstate : finalState X Y (attack hn s β hβ xs cs) F=
      outer (fun i => memoryState (Y:=Y) (s 0)
        (fun b => queryScale (Fin n)*eval (β b) (F ∘ s)) i) := by
    unfold finalState
    rw [runState_pure _ (memoryState (Y:=Y) (s 0) (fun _ : Fin n => queryScale (Fin n))) rfl,
      attack_vector hn s β hβ xs cs hprod F]
  simp only [outcomeProbability,hstate]
  simp only [attack]
  rw [winning_born,blockEffect_probability,frame_success hn]
  simp [Fintype.card_fun]

end AttackAssembly
