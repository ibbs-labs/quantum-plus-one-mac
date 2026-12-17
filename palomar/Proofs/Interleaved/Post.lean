module

public import Proofs.Interleaved.Learn

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix MAC.Interleaved
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
open ChallengeMAC3
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [AddCommGroup Y]

def tailTree {d N : ℕ} : VerifyTree X Y d N → InterleavedTree X Y d 0 N
  | .stop _ _ => .stop _ _ _
  | .instrument k dims A c next => .instrument k dims A c (fun i => tailTree (next i))
  | .query p a b => .verify p (tailTree a) (tailTree b)

theorem tail_win {d N : ℕ} (T : VerifyTree X Y d N) (F : X → Y) (q : ℕ) (A : Finset (X × Y))
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    newWinMass q ∅ (tailTree T) F A ρ = winMass q T F A ρ := by
  induction T generalizing A with
  | stop => rfl
  | instrument _ _ _ _ _ ih => simp [tailTree,newWinMass,winMass,ih]
  | query _ _ _ ia ib => simp [tailTree,newWinMass,winMass,ia,ib]

abbrev Rg (X Y : Type) [Fintype X] [Fintype Y] (n : ℕ) := Fintype.card (Register X Y n)
def gate {d t N : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (h : U.conjTranspose * U = 1)
    (T : InterleavedTree X Y d t N) : InterleavedTree X Y d t N :=
  .instrument 1 (fun _ => d) (fun _ => U) (by simpa using h) (fun _ => T)

theorem gate_run {d t N : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (h : U.conjTranspose * U = 1)
    (T : InterleavedTree X Y d t N) (q : ℕ) (F : X → Y) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    newWinMass q ∅ (gate U h T) F ∅ ρ = newWinMass q ∅ T F ∅ (U * ρ * U.conjTranspose) := by
  simp [gate,newWinMass]

theorem prepend {q n N : ℕ} (S : Signing X Y q n) (k : ℕ) (hk : k ≤ q) (l : ℕ)
    (T : InterleavedTree X Y (Rg X Y n) l N) :
    let e := Fintype.equivFin (Register X Y n)
    let R := Matrix.reindexAlgEquiv ℂ ℂ e
    ∃ U : InterleavedTree X Y (Rg X Y n) (l+k) N, ∀ F,
      newWinMass q ∅ U F ∅ (R S.initial) =
      newWinMass q ∅ T F ∅ (R (signingState X Y S F k hk)) := by
  let e := Fintype.equivFin (Register X Y n)
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have hu (i : Fin (q+1)) : (R (S.unitary i)).conjTranspose * R (S.unitary i) = 1 := by
    unfold R
    rw [reindex_conj,←map_mul,S.left_unitary,map_one]
  induction k generalizing l with
  | zero =>
    refine ⟨gate _ (hu 0) T, fun F => ?_⟩
    rw [gate_run,reindex_conj,signingState,map_mul,map_mul]
    rfl
  | succ k ih =>
    let i : Fin (q+1) := ⟨k+1,Nat.lt_succ_of_le hk⟩
    let V := InterleavedTree.sign n e.symm (gate _ (hu i) T)
    rw [show l+(k+1) = l+1+k by omega]
    obtain ⟨U,hU⟩ := ih (by omega) (l+1) V
    refine ⟨U,fun F => ?_⟩
    rw [hU]
    have he : oracleOn X Y n e.symm F = R (oracle X Y n F) := rfl
    simp only [V,newWinMass,gate,Fin.sum_univ_one,he,signingState,map_mul,reindex_conj,
      Matrix.mul_assoc,R,e,i]

end BridgeMAC3
open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace SolutionMAC3
open ChallengeMAC3 BridgeMAC3
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem interleaved_contains_postsigning (q N : ℕ) (S : GameStrategy X Y q N) :
    ∃ I : InterleavedStrategy (X:=X) (Y:=Y) q N,
      ∀ F, interleavedPerKeyWin I F = perKeyWin X Y S F := by
  let e := Fintype.equivFin (Register X Y S.memory)
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have hp : (R S.signing.initial).PosSemidef := S.signing.positive.submatrix e.symm
  have ht : Matrix.trace (R S.signing.initial) = 1 := by
    exact (Equiv.sum_comp e.symm (fun i => S.signing.initial i i)).trans S.signing.trace_one
  have h := prepend S.signing q le_rfl 0 (tailTree S.verification)
  rw [zero_add] at h
  obtain ⟨U,hU⟩ := h
  refine ⟨⟨_,R S.signing.initial,hp,ht,U⟩,fun F => ?_⟩
  exact (hU F).trans (tail_win _ _ _ _ _)

attribute [-instance] ZMod.instField in
theorem sanity_nonvacuity_q1 :
    ∃ S : InterleavedStrategy (X:=Fin 2) (Y:=ZMod 2) 1 2,
      interleavedWin (uniformLaw (Fin 2) (ZMod 2)) S = 1/2 := by
  let p := uniformLaw (Fin 2) (ZMod 2)
  have hp : KWise (Fin 2) (ZMod 2) 2 p.mass := uniform_kwise 2
  obtain ⟨S,hS⟩ := learn_and_hunt (Fin 2) (ZMod 2) p 1 2 (by omega) (by simp) hp
  obtain ⟨I,hI⟩ := interleaved_contains_postsigning 1 2 S
  refine ⟨I,?_⟩
  unfold interleavedWin
  simp_rw [hI]
  norm_num at hS
  exact hS

end SolutionMAC3
