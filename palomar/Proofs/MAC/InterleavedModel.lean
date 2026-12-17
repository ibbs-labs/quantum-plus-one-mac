module

public import Proofs.MAC.RootPotential

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace MAC.Interleaved

inductive Circuit (A Y : Type) [Fintype A] [Fintype Y] (n : ℕ) where
  | stop
  | instrument (I : Instrument (queryDimension A Y n)) (next : Fin I.outcomes → Circuit A Y n)
  | quantum (next : Circuit A Y n)
  | check (marked : Bool) (a : A) (y : Y) (next : Bool → Circuit A Y n)

variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [AddCommGroup Y]

def quantumBudget {n : ℕ} : Circuit A Y n → ℕ
  | .stop => 0
  | .instrument I next => Finset.univ.sup (fun i => quantumBudget (next i))
  | .quantum next => quantumBudget next+1
  | .check _ _ _ next => Finset.univ.sup (fun b => quantumBudget (next b))

def verificationBudget {n : ℕ} : Circuit A Y n → ℕ
  | .stop => 0
  | .instrument I next => Finset.univ.sup (fun i => verificationBudget (next i))
  | .quantum next => verificationBudget next
  | .check _ _ _ next => Finset.univ.sup (fun b => verificationBudget (next b))+1

def Fresh {n : ℕ} (read : A → Y ⊕ X) : Circuit A Y n → (X → Finset Y) → Prop
  | .stop,_ => True
  | .instrument I next,U => ∀ i,Fresh read (next i) U
  | .quantum next,U => Fresh read next U
  | .check _ a y next,U => match read a with
      | .inl z => Fresh read (next (decide (z=y))) U
      | .inr b => y∉U b ∧ Fresh read (next false) (Function.update U b (insert y (U b)))

def nodeMass {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (b : X) (y : Y)
    (Ψ : (X → Y) → Fin d → ℂ) : ℝ :=
  ∑ F,if F b=y then p F*energy (Coefficients.part q p (Coefficients.containingSet q b) Ψ F) else 0

def mass {n : ℕ} (all : Bool) (q : ℕ) (p : (X → Y) → ℝ) (read : A → Y ⊕ X) :
    Circuit A Y n → ((X → Y) → Fin (queryDimension A Y n) → ℂ) → ℝ
  | .stop,_ => 0
  | .instrument I next,Ψ => ∑ i,mass all q p read (next i) (fun F => I.op i (Ψ F))
  | .quantum next,Ψ => mass all q p read next (knownQuery n read Ψ)
  | .check marked a y next,Ψ => match read a with
      | .inl z => mass all q p read (next (decide (z=y))) Ψ
      | .inr b => (if all || marked then nodeMass q p b y Ψ else 0)+mass all q p read (next false) Ψ

def run {n : ℕ} (read : A → Y ⊕ X) : Circuit A Y n → (X → Y) →
    (Fin (queryDimension A Y n) → ℂ) → (Finset (X × Y) → ℝ) → Finset (X × Y) → ℝ
  | .stop,_,v,f,B => energy v*f B
  | .instrument I next,F,v,f,B => ∑ i,run read (next i) F (I.op i v) f B
  | .quantum next,F,v,f,B => run read next F (fun i => v (knownBack n read F i)) f B
  | .check _ a y next,F,v,f,B => match read a with
      | .inl z => run read (next (decide (z=y))) F v f B
      | .inr b => run read (next (answer F (b,y))) F v f (record B (b,y) (answer F (b,y)))

theorem nodeMass_nonneg {d : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (b : X) (y : Y) (Ψ : (X → Y) → Fin d → ℂ) : 0≤nodeMass q p b y Ψ := by
  apply Finset.sum_nonneg
  intro F _
  split_ifs
  · exact mul_nonneg (hp F) (energy_nonneg _)
  · exact le_rfl

theorem subset_mass_le {n : ℕ} (q : ℕ) (p : (X → Y) → ℝ) (hp : ∀ F,0≤p F)
    (read : A → Y ⊕ X) (t : Circuit A Y n) (Ψ : (X → Y) → Fin (queryDimension A Y n) → ℂ) :
    mass false q p read t Ψ ≤ mass true q p read t Ψ := by
  induction t generalizing Ψ with
  | stop => exact le_rfl
  | instrument I next ih => exact Finset.sum_le_sum (fun i _ => ih i _)
  | quantum next ih => exact ih _
  | check mark a y next ih =>
    cases hr : read a with
    | inl z => simpa only [mass,hr] using ih (decide (z=y)) Ψ
    | inr b =>
      simp only [mass,hr,Bool.false_or,Bool.true_or,if_true]
      apply add_le_add _ (ih false Ψ)
      cases mark <;> simp [nodeMass_nonneg q p hp]

end MAC.Interleaved
