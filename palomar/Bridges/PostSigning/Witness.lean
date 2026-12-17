module

public import Bridges.PostSigning.Purification

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC2
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

def purifiedCoordinates (n : ℕ) :
    Fin (Fintype.card (MAC.Signing.Register X Y (enlargedMemory (X:=X) (Y:=Y) n))) ≃
      Fin (MAC.Signing.privateDimension X Y n) :=
  ((Fintype.equivFin (MAC.Signing.Register X Y (enlargedMemory (X:=X) (Y:=Y) n))).symm.trans
    (purificationIndex n)).trans (Fintype.equivFin (MAC.Signing.PurifiedRegister X Y n))

theorem purifiedCoordinates_apply_symm (n : ℕ) (i : Fin (MAC.Signing.privateDimension X Y n)) :
    purificationIndex n ((Fintype.equivFin (MAC.Signing.Register X Y
      (enlargedMemory (X:=X) (Y:=Y) n))).symm ((purifiedCoordinates n).symm i)) =
        (Fintype.equivFin (MAC.Signing.PurifiedRegister X Y n)).symm i := by
  apply (Fintype.equivFin (MAC.Signing.PurifiedRegister X Y n)).injective
  change purifiedCoordinates n ((purifiedCoordinates n).symm i) = _
  simp only [Equiv.apply_symm_apply]

theorem purified_density_reindex {q n : ℕ} (s : MAC.Signing.Strategy X Y q n) (F : X → Y) :
    equivMatrix (purifiedCoordinates n) * ChallengeMAC2.signingDensity X Y (purifiedSigning s) F *
      (equivMatrix (purifiedCoordinates n)).conjTranspose =
        ChallengeMAC2.pureDensity (MAC.Signing.postState s F) := by
  unfold ChallengeMAC2.signingDensity
  rw [purifiedSigning_state]
  change equivMatrix (purifiedCoordinates n) * pureOn _ *
    (equivMatrix (purifiedCoordinates n)).conjTranspose = pureOn (MAC.Signing.postState s F)
  rw [pureOn_mul]
  apply congrArg pureOn
  funext i
  rw [equivMatrix_apply]
  simp only [pureOn,MAC.Signing.postState,purifiedCoordinates_apply_symm]

def witnessGame {q n N : ℕ} (s : MAC.Signing.Strategy X Y q n)
    (v : MAC.Strategy X Y (MAC.Signing.privateDimension X Y n) N) :
      ChallengeMAC2.GameStrategy X Y q N where
  memory := enlargedMemory (X:=X) (Y:=Y) n
  signing := purifiedSigning s
  verification := .instrument 1 (fun _ => MAC.Signing.privateDimension X Y n)
    (fun _ => equivMatrix (purifiedCoordinates n))
    (by simpa using equivMatrix_complete (purifiedCoordinates (X:=X) (Y:=Y) n))
    (fun _ => reverseTree v.tree N v.bound)

theorem witnessGame_perKey {q n N : ℕ} (s : MAC.Signing.Strategy X Y q n)
    (v : MAC.Strategy X Y (MAC.Signing.privateDimension X Y n) N) (F : X → Y) :
    ChallengeMAC2.perKeyWin X Y (witnessGame s v) F =
      MAC.run v.tree F (MAC.Signing.postState s F) (MAC.wins q) ∅ := by
  simp only [ChallengeMAC2.perKeyWin,witnessGame,ChallengeMAC2.winMass,
    Finset.univ_unique,Finset.sum_singleton]
  erw [purified_density_reindex s F, reverseTree_run]

theorem witnessGame_success (p : ChallengeMAC2.KeyDistribution X Y) {q n N : ℕ}
    (s : MAC.Signing.Strategy X Y q n) (v : MAC.Strategy X Y (MAC.Signing.privateDimension X Y n) N) :
    ChallengeMAC2.gameWin X Y p (witnessGame s v) = MAC.success q p.mass (MAC.Signing.postState s) v := by
  simp only [ChallengeMAC2.gameWin,MAC.success,witnessGame_perKey]

abbrev CanonicalSigning (X Y : Type) [Fintype X] [Fintype Y] [AddCommGroup Y] (q n : ℕ) :=
  MAC.Signing.Strategy X Y q n

def witnessGameFor [DecidableEq X] [DecidableEq Y] {q n N : ℕ} (s : CanonicalSigning X Y q n)
    (v : MAC.Strategy X Y (MAC.Signing.privateDimension X Y n) N) :
    ChallengeMAC2.GameStrategy X Y q N := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  exact witnessGame s v

theorem witnessGameFor_perKey [DecidableEq X] [DecidableEq Y] {q n N : ℕ}
    (s : CanonicalSigning X Y q n) (v : MAC.Strategy X Y (MAC.Signing.privateDimension X Y n) N) (F : X → Y) :
    ChallengeMAC2.perKeyWin X Y (witnessGameFor s v) F =
      (letI : DecidableEq X := fun a b => Classical.propDecidable (a=b)
       letI : DecidableEq Y := fun a b => Classical.propDecidable (a=b)
       MAC.run v.tree F (MAC.Signing.postState s F) (MAC.wins q) ∅) := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  exact witnessGame_perKey s v F

end BridgeMAC2
end
