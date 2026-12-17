module

public import Proofs.AttackLibrary.BlockCosets
public import Proofs.AttackLibrary.Sharpness.BlockAttack

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open Finset Matrix AttackFourier Sharpness AttackSigning AttackAssembly
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [AddCommGroup Y] {q n : ℕ}

def keyCharacters (C : AddSubgroup (X → Y)) (ψ : Fin n → CharacterFamily X Y) :
    Fin n → CharacterFamily (Fin 1) C := fun b _ => restrictedCharacter C (ψ b)

theorem keyCharacters_injective (C : AddSubgroup (X → Y))
    (ψ : Fin n → CharacterFamily X Y)
    (hi : Function.Injective (fun b => restrictedCharacter C (ψ b))) :
    Function.Injective (keyCharacters C ψ) := by
  intro b c h; apply hi; exact congrFun h 0

theorem keyCharacters_eval (C : AddSubgroup (X → Y)) (ψ : Fin n → CharacterFamily X Y)
    (c : C) (b : Fin n) : eval (keyCharacters C ψ b) (fun _ => c) = eval (ψ b) c.val := by
  simp [eval,keyCharacters,Fin.prod_univ_one,restrictedCharacter,globalChar]

def keyEffects (C : AddSubgroup (X → Y)) (s : Fin (q+1) ↪ X)
    (ψ : Fin n → CharacterFamily X Y) (o : Output X Y q) :
    Matrix (Register X Y n) (Register X Y n) ℂ :=
  ∑ y : Fin 1 → C, if tuple s ((y 0).val ∘ s)=o then
    blockEffect (frame (keyCharacters C ψ) y) else 0

theorem keyEffects_positive (C : AddSubgroup (X → Y)) (s : Fin (q+1) ↪ X)
    (ψ : Fin n → CharacterFamily X Y) (o : Output X Y q) : (keyEffects C s ψ o).PosSemidef := by
  apply psd_sum; intro y hy
  split_ifs
  · exact blockEffect_positive _
  · exact Matrix.PosSemidef.zero

theorem keyEffects_complete (C : AddSubgroup (X → Y)) (s : Fin (q+1) ↪ X)
    (ψ : Fin n → CharacterFamily X Y)
    (hi : Function.Injective (fun b => restrictedCharacter C (ψ b))) :
    ∑ o, keyEffects C s ψ o = 1 := by
  simp only [keyEffects]
  rw [sum_comm]
  simpa using blockEffect_complete (X:=X) (Y:=Y) (frame (keyCharacters C ψ))
    (frame_complete _ (keyCharacters_injective C ψ hi))

def keyAttack (C : AddSubgroup (X → Y)) (hn : 0<n) (s : Fin (q+1) ↪ X)
    (ψ : Fin n → CharacterFamily X Y)
    (hi : Function.Injective (fun b => restrictedCharacter C (ψ b)))
    (xs : Fin q → Fin n → X) (cs : Fin q → Fin n → AddChar Y ℂ) : Strategy X Y q n where
  initial := pureDensity (memoryState (Y:=Y) (s 0) (fun _ : Fin n => queryScale (Fin n)))
    (uniform_memory_unit n hn (s 0))
  gates := circuitGates (prepareAt (s 0) xs cs)
  measurement := keyEffects C s ψ
  measurement_positive := keyEffects_positive C s ψ
  measurement_complete := keyEffects_complete C s ψ hi

theorem keyAttack_vector (C : AddSubgroup (X → Y)) (hn : 0<n) (s : Fin (q+1) ↪ X)
    (ψ : Fin n → CharacterFamily X Y)
    (hi : Function.Injective (fun b => restrictedCharacter C (ψ b)))
    (xs : Fin q → Fin n → X) (cs : Fin q → Fin n → AddChar Y ℂ)
    (hprod : ∀ F : Key X Y, ∀ b, (∏ j, cs j b (F (xs j b)))=eval (ψ b) F)
    (F : Key X Y) :
    runVector (keyAttack C hn s ψ hi xs cs) F
      (memoryState (Y:=Y) (s 0) (fun _ : Fin n => queryScale (Fin n))) q (le_refl q)=
        memoryState (s 0) (fun b => queryScale (Fin n)*eval (ψ b) F) := by
  let phase : ℕ → Fin n → ℂ := fun k b =>
    if hk : k<q then cs ⟨k,hk⟩ b (F (xs ⟨k,hk⟩ b)) else 1
  have he : ∀ k, k<q → ∀ b,
      oracle X Y n F (prepareAt (s 0) xs cs k (EuclideanSpace.single (memoryIndex (Y:=Y) (s 0) b) 1))=
        phase k b • prepareAt (s 0) xs cs k (EuclideanSpace.single (memoryIndex (Y:=Y) (s 0) b) 1) := by
    intro k hk b; simpa [phase,hk] using prepareAt_eigen (s 0) xs cs F k hk b
  rw [finalVector_circuit _ (s 0) _ (prepareAt (s 0) xs cs) rfl F phase he (by simp [prepareAt])]
  apply congrArg (memoryState (Y:=Y) (s 0))
  funext b
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun k => phase k b) q]
  have hp (j : Fin q) : phase j b=cs j b (F (xs j b)) := by simp only [phase,dif_pos j.isLt]
  simp_rw [hp]; exact hprod F b

theorem key_winning_born (C : AddSubgroup (X → Y))
    (ρ : Matrix (Register X Y n) (Register X Y n) ℂ)
    (s : Fin (q+1) ↪ X) (ψ : Fin n → CharacterFamily X Y) (F : Key X Y) :
    (∑ o, if wins X Y q F o then (ρ*keyEffects C s ψ o).trace.re else 0) =
      ∑ y : Fin 1 → C, if wins X Y q F (tuple s ((y 0).val ∘ s)) then
        (ρ*blockEffect (frame (keyCharacters C ψ) y)).trace.re else 0 := by
  have he (o : Output X Y q) :
      (if wins X Y q F o then (ρ*keyEffects C s ψ o).trace.re else 0) =
        ∑ y : Fin 1 → C, if tuple s ((y 0).val ∘ s)=o then
          (if wins X Y q F o then (ρ*blockEffect (frame (keyCharacters C ψ) y)).trace.re else 0)
          else 0 := by
    by_cases h : wins X Y q F o
    · simp only [h,ite_true,keyEffects,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
      apply sum_congr rfl; intro y hy; split_ifs <;> simp
    · simp [h]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  simp

theorem full_key_attack (C : AddSubgroup (X → Y)) (hn : 0<n) (s : Fin (q+1) ↪ X)
    (ψ : Fin n → CharacterFamily X Y) (hw : ∀ b, charWeight (ψ b) ≤ q)
    (hi : Function.Injective (fun b => restrictedCharacter C (ψ b))) :
    ∃ A : Strategy X Y q n, ∀ c : C,
      (n:ℝ)/(Fintype.card C:ℝ) ≤
        ∑ o, if wins X Y q c.val o then outcomeProbability X Y A c.val o else 0 := by
  choose xs cs hprod using fun b => sparse_query_schedule q (s 0) (ψ b) (hw b)
  let A := keyAttack C hn s ψ hi (fun j b => xs b j) (fun j b => cs b j)
  refine ⟨A,?_⟩
  intro c
  have hstate : finalState X Y A c.val =
      outer (fun i => memoryState (Y:=Y) (s 0)
        (fun b => queryScale (Fin n)*eval (ψ b) c.val) i) := by
    unfold finalState
    rw [runState_pure _ (memoryState (Y:=Y) (s 0) (fun _ : Fin n => queryScale (Fin n))) rfl]
    rw [keyAttack_vector C hn s ψ hi _ _ (by intro F b; exact hprod b F)]
  change _ ≤ ∑ o, if wins X Y q c.val o then
    ((finalState X Y A c.val)*keyEffects C s ψ o).trace.re else 0
  rw [key_winning_born]
  have hnterm (y : Fin 1 → C) : 0 ≤
      if wins X Y q c.val (tuple s ((y 0).val ∘ s)) then
        ((finalState X Y A c.val)*blockEffect (frame (keyCharacters C ψ) y)).trace.re else 0 := by
    split_ifs
    · exact psd_trace_mul_nonneg _ _ (finalState_positive A c.val) (blockEffect_positive _)
    · rfl
  have hle := Finset.single_le_sum (fun y _ => hnterm y) (Finset.mem_univ (fun _ : Fin 1 => c))
  have hwins : wins X Y q c.val (tuple s (c.val ∘ s)) := (wins_tuple s _ c.val).mpr rfl
  simp only [hwins,ite_true] at hle
  rw [hstate,blockEffect_probability] at hle
  simp_rw [← keyCharacters_eval C ψ c] at hle
  rw [frame_success hn] at hle
  simpa only [Fintype.card_fun,Fintype.card_fin,pow_one,hstate,
    ← keyCharacters_eval C ψ c] using hle

end BlockCounting
