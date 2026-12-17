module

public import Proofs.Interleaved.Routing

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix MAC.Interleaved
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
open ChallengeMAC3
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [AddCommGroup Y]

def width {d t N : ℕ} : InterleavedTree X Y d t N → ℕ
  | .stop d _ _ => d
  | .instrument _ _ _ _ next => max d (Finset.univ.sup (fun i => width (next i)))
  | .sign m _ next => max m (width next)
  | .verify _ a b => max (width a) (width b)

theorem dims_le {d t N : ℕ} (T : InterleavedTree X Y d t N) : d ≤ width T := by
  induction T with
  | stop => exact le_rfl
  | instrument => exact le_max_left _ _
  | sign _ _ _ ih => exact ih.trans (le_max_right _ _)
  | verify _ _ _ ih _ => exact ih.trans (le_max_left _ _)

theorem nD (X Y : Type) [Fintype X] [Fintype Y] [AddCommGroup Y] (n : ℕ) : n ≤ D X Y n := by
  simpa [D,queryDimension,MAC.Signing.Register] using
    (Fintype.card_le_of_injective (fun i : Fin n => ((none : Option X),(0 : Y),i))
      (by intro a b h; exact congrArg (fun p : Option X × Y × Fin n => p.2.2) h))

def convertTree {d t N : ℕ} (T : InterleavedTree X Y d t N) {n : ℕ}
    (h : width T ≤ n) : Circuit (Option X) Y n :=
  match T with
  | .stop _ _ _ => .stop
  | .instrument k dims A c next =>
    let h' := h.trans (nD X Y n)
    let hn : ∀ i, width (next i) ≤ n := fun i =>
      (Finset.le_sup (f:=fun j => width (next j)) (Finset.mem_univ i)).trans ((le_max_right _ _).trans h)
    let ho : ∀ i, dims i ≤ D X Y n := fun i => (dims_le (next i)).trans ((hn i).trans (nD X Y n))
    .instrument (paddedInstrument ((le_max_left _ _).trans h') dims ho A c)
      (Fin.cases .stop (fun i => convertTree (next i) (hn i)))
  | .sign m e next =>
    let hn := (le_max_right _ _).trans h
    let u := route ((dims_le next).trans (hn.trans (nD X Y n))) (slot e ((le_max_left _ _).trans h))
    .instrument (shuffle u.symm) (fun _ => .quantum (.instrument (shuffle u) (fun _ => convertTree next hn)))
  | .verify pair a b =>
    .check true (some pair.1) pair.2 (fun bit =>
      if bit then convertTree b ((le_max_right _ _).trans h) else convertTree a ((le_max_left _ _).trans h))

theorem costs {d t N : ℕ} (T : InterleavedTree X Y d t N) {n : ℕ} (h : width T ≤ n) :
    quantumBudget (convertTree T h) ≤ t ∧ verificationBudget (convertTree T h) ≤ N := by
  induction T with
  | stop => simp [convertTree,quantumBudget,verificationBudget]
  | instrument k dims A c next ih =>
    simp only [convertTree,quantumBudget,verificationBudget]
    constructor
    · apply Finset.sup_le
      intro j _
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [quantumBudget]
      · exact (ih i _).1
    · apply Finset.sup_le
      intro j _
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [verificationBudget]
      · exact (ih i _).2
  | sign m e next ih =>
    have z := ih ((le_max_right _ _).trans h)
    simp only [convertTree,quantumBudget,verificationBudget,Finset.sup_le_iff]
    exact ⟨fun _ _ => Nat.add_le_add_right (Finset.sup_le (fun _ _ => z.1)) 1,fun _ _ _ _ => z.2⟩
  | verify pair a b ia ib =>
    have u := ia ((le_max_left _ _).trans h)
    have v := ib ((le_max_right _ _).trans h)
    simp only [convertTree,quantumBudget,verificationBudget]
    constructor
    · apply Finset.sup_le
      intro j _
      cases j
      · exact u.1
      · exact v.1
    · apply Nat.add_le_add_right
      apply Finset.sup_le
      intro j _
      cases j
      · exact u.2
      · exact v.2
end BridgeMAC3
