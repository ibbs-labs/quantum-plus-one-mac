module

public import Proofs.MAC.InterleavedContinuation
public import Proofs.MAC.LocalEstimate

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved
open Coefficients
variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

def LocalBound (q R : ℕ) (α β : ℝ) (p : (X → Y) → ℝ) : Prop :=
  ∀ (n s : ℕ) (read : A → Y ⊕ X) (t : Circuit A Y n), s≤q →
    quantumBudget t≤q-s → verificationBudget t≤R+q-1 →
    ∀ (a : X) (y : Y) (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ),
    (∀ i,(fun F => Ψ F i)∈Fourier.Vq s) →
    eventPayoff q p read a y t Ψ ≤ (α/(Fintype.card Y : ℝ))*jointEnergy p Ψ+β*nodeMass q p a y Ψ

theorem nodeMass_eq {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (a : X) (y : Y)
    (Ψ : (X → Y) → Fin d → ℂ) :
    nodeMass q p a y Ψ=Bounds.eventMass p a y (part q p (containingSet q a) Ψ) := by
  unfold nodeMass Bounds.eventMass
  apply Finset.sum_congr rfl
  intro F _
  split_ifs <;> simp

theorem local_successor (q R : ℕ) (C : ℝ) (IH : Bound q C)
    (p : (X → Y) → ℝ) (hp : Fourier.probability p) (hk : Fourier.KWise (2*(q+1)+1) p)
    (z : ℝ) (hz : 0<z) : LocalBound (A:=A) (q+1) R (1+1/z) ((1+z)*C*R/(Fintype.card Y : ℝ)) p := by
  intro n s read t hs htQ htV a y Ψ hΨ
  have hk₂ := Bounds.kwise_mono hk (show 2*(q+1)≤2*(q+1)+1 by omega)
  have hΨq i := Fourier.degree_mono hs (hΨ i)
  let U := part (q+1) p (containingSet (q+1) a)ᶜ Ψ
  let V := part (q+1) p (containingSet (q+1) a) Ψ
  have horth := orthogonal_split (q+1) p hp hk₂ a Ψ hΨq
  have hsplit : Ψ=U+V := (part_split (q+1) p hp hk₂ (containingSet (q+1) a) Ψ hΨq).symm.trans (add_comm _ _)
  have hu : eventPayoff (q+1) p read a y t U ≤ (1/(Fintype.card Y : ℝ))*jointEnergy p Ψ := by
    calc
      _ ≤ Bounds.eventMass p a y U := event_le_energy _ p hp read a y t U
      _ = _ := Bounds.avoiding_event_energy (q+1) p hp hk a y U horth.2.2.1
      _ ≤ _ := mul_le_mul_of_nonneg_left (part_energy_le (q+1) p hp hk₂ _ Ψ hΨq) (by positivity)
  have hv : eventPayoff (q+1) p read a y t V ≤ (C*R/(Fintype.card Y : ℝ))*Bounds.eventMass p a y V := by
    have hc : V=part s p (containingSet s a) Ψ := containing_degree_consistency hs p hp hk₂ Ψ hΨ a
    cases s with
    | zero =>
      rw [Bounds.containing_set_zero,Bounds.part_empty] at hc
      rw [hc]
      have he := event_le_energy (q+1) p hp read a y t (0 : (X → Y) → Fin (queryDimension A Y n) → ℂ)
      have hm : Bounds.eventMass p a y (0 : (X → Y) → Fin (queryDimension A Y n) → ℂ)=0 := by
        simp [Bounds.eventMass,energy]
      rw [hm] at he ⊢
      simpa only [mul_zero] using he
    | succ s =>
      have hVs := (orthogonal_split (s+1) p hp (Bounds.kwise_mono hk₂ (by omega)) a Ψ hΨ).2.1
      rw [← hc] at hVs
      exact containing_continuation q s R (by omega) C IH p hp hk read a y t (by omega) (by omega) V hVs
  have hy := event_young (q+1) p hp read a y t z hz U V
  rw [← hsplit] at hy
  rw [nodeMass_eq]
  calc
    _ ≤ (1+1/z)*eventPayoff (q+1) p read a y t U+(1+z)*eventPayoff (q+1) p read a y t V := hy
    _ ≤ (1+1/z)*((1/(Fintype.card Y : ℝ))*jointEnergy p Ψ)+
        (1+z)*((C*R/(Fintype.card Y : ℝ))*Bounds.eventMass p a y V) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by dsimp only [V]; ring

theorem local_zero (R : ℕ) (p : (X → Y) → ℝ) (hp : Fourier.probability p)
    (hk : Fourier.KWise 1 p) : LocalBound (A:=A) 0 R 1 0 p := by
  intro n s read t hs htQ htV a y Ψ hΨ
  have hs0 : s=0 := by omega
  subst s
  have hk₀ := Bounds.kwise_mono hk (show 2*0≤1 by omega)
  have hsplit := part_split 0 p hp hk₀ (containingSet 0 a) Ψ hΨ
  rw [Bounds.containing_set_zero,Bounds.part_empty,zero_add] at hsplit
  have ha : ∀ i,(fun F => Ψ F i)∈avoiding 0 a := by
    intro i
    have h := (orthogonal_split 0 p hp hk₀ a Ψ hΨ).2.2.1 i
    rw [Bounds.containing_set_zero,hsplit] at h
    exact h
  simp only [zero_mul,add_zero]
  exact (event_le_energy 0 p hp read a y t Ψ).trans_eq (Bounds.avoiding_event_energy 0 p hp hk a y Ψ ha)

end MAC.Interleaved
