module

public import Bridges.Interleaved.Witness

@[expose] public section

open scoped BigOperators ComplexOrder
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BridgeMAC3
open ChallengeMAC3
variable (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

theorem learn_and_hunt (p : KeyDistribution X Y) (q N : ℕ) (hN : q ≤ N)
    (hX : q+1 ≤ Fintype.card X) (hp : KWise X Y (q+1) p.mass) :
    ∃ S : GameStrategy X Y q N, gameWin X Y p S = min 1 ((N-q:ℕ)/(Fintype.card Y:ℝ)) := by
  have hx : (inferInstance : DecidableEq X) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hx
  have hy : (inferInstance : DecidableEq Y) = (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  cases hy
  let e : Fin (q+1) ↪ X := (Fin.castLEEmb hX).trans (Fintype.equivFin X).symm.toEmbedding
  obtain ⟨n,a,v,hv⟩ := MAC.Learning.learn_and_hunt hN e p.mass
    (BridgeMAC3.probability p) ((BridgeMAC3.moments_kwise (q+1) p.mass).mp hp)
  exact ⟨BridgeMAC3.witnessGame a v,(BridgeMAC3.witnessGame_success p a v).trans hv⟩

end BridgeMAC3
end
