module

public import Proofs.MAC.QueryPotential

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

def knownRead (read : A → Y ⊕ X) (F : X → Y) (a : A) : Y :=
  Sum.elim id F (read a)

def knownBack (n : ℕ) (read : A → Y ⊕ X) (F : X → Y) :
    Equiv (Fin (queryDimension A Y n)) (Fin (queryDimension A Y n)) :=
  queryBack n (knownRead read F)

def knownAddress (n : ℕ) (read : A → Y ⊕ X) (i : Fin (queryDimension A Y n)) : Option X :=
  Sum.elim (fun _ => none) some (read (((Fintype.equivFin (Signing.Register A Y n)).symm i).1))

def knownQuery (n : ℕ) (read : A → Y ⊕ X)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ) := permuteInput (knownBack n read) Ψ

theorem known_query_local (n : ℕ) (read : A → Y ⊕ X) (b : X) (F : X → Y)
    (i : Fin (queryDimension A Y n)) (hi : knownAddress n read i≠some b) (y : Y) :
    knownBack n read (Function.update F b y) i=knownBack n read F i := by
  let r := (Fintype.equivFin (Signing.Register A Y n)).symm i
  have hh : knownRead read (Function.update F b y) r.1=knownRead read F r.1 := by
    change Sum.elim (fun _ => none) some (read r.1)≠some b at hi
    cases ha : read r.1 with
    | inl z => simp only [knownRead,ha,Sum.elim_inl]
    | inr x =>
      have hx : x≠b := by simpa only [ha,Sum.elim_inr,ne_eq,Option.some.injEq] using hi
      simp only [knownRead,ha,Sum.elim_inr,Function.update_of_ne hx]
  change Fintype.equivFin (Signing.Register A Y n)
      (r.1,r.2.1-knownRead read (Function.update F b y) r.1,r.2.2) =
    Fintype.equivFin (Signing.Register A Y n) (r.1,r.2.1-knownRead read F r.1,r.2.2)
  rw [hh]

theorem known_query_degree (n k : ℕ) (read : A → Y ⊕ X)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq k) :
    ∀ i,(fun F => knownQuery n read Ψ F i)∈Fourier.Vq (k+1) := by
  intro i
  let r := (Fintype.equivFin (Signing.Register A Y n)).symm i
  change (fun F => Ψ F (Fintype.equivFin (Signing.Register A Y n)
    (r.1,r.2.1-knownRead read F r.1,r.2.2)))∈Fourier.Vq (k+1)
  cases ha : read r.1 with
  | inl z =>
    have h := Fourier.degree_mono (Nat.le_succ k)
      (hΨ (Fintype.equivFin (Signing.Register A Y n) (r.1,r.2.1-z,r.2.2)))
    simpa only [knownRead,ha,Sum.elim_inl,id_eq] using h
  | inr b =>
    have hm : (∑ y : Y, fun F => Fourier.coordinateIndicator b y F *
        Ψ F (Fintype.equivFin (Signing.Register A Y n) (r.1,r.2.1-y,r.2.2)))∈Fourier.Vq (k+1) := by
      apply Submodule.sum_mem
      intro y _
      simpa [Nat.add_comm] using Fourier.degree_mul 1 k _ _
        (Fourier.coordinate_indicator_mem b y)
        (hΨ (Fintype.equivFin (Signing.Register A Y n) (r.1,r.2.1-y,r.2.2)))
    have he : (∑ y : Y, fun F => Fourier.coordinateIndicator b y F *
        Ψ F (Fintype.equivFin (Signing.Register A Y n) (r.1,r.2.1-y,r.2.2))) =
        fun F => Ψ F (Fintype.equivFin (Signing.Register A Y n)
          (r.1,r.2.1-knownRead read F r.1,r.2.2)) := by
      funext F
      simp [Fourier.coordinateIndicator,knownRead,ha,eq_comm]
    rw [he] at hm
    exact hm

theorem known_query_energy (n : ℕ) (read : A → Y ⊕ X) (p : (X → Y) → ℝ)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ) :
    jointEnergy p (knownQuery n read Ψ)=jointEnergy p Ψ := by
  simp only [knownQuery,jointEnergy_eq,permute_energy]

theorem known_query_potential_increment (n q : ℕ) (read : A → Y ⊕ X)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*q) p)
    (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ)
    (hΨ : ∀ i,(fun F => Ψ F i)∈Fourier.Vq (q-1)) (U : X → Finset Y) :
    potential q p U (knownQuery n read Ψ) ≤ potential q p U Ψ+jointEnergy p Ψ := by
  by_cases hq : q=0
  · subst q
    rw [potential_zero,potential_zero,zero_add,jointEnergy_eq]
    exact Finset.sum_nonneg (fun F _ => mul_nonneg (hp.1 F) (energy_nonneg _))
  · have hq1 : 1≤q := by omega
    apply permutation_potential_increment q p hp hk (knownAddress n read) (knownBack n read) Ψ
    · intro i; exact Fourier.degree_mono (Nat.sub_le q 1) (hΨ i)
    · simpa only [Nat.sub_add_cancel hq1] using! known_query_degree n (q-1) read Ψ hΨ
    · exact known_query_local n read

end MAC.Interleaved
