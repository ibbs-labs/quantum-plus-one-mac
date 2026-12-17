module

public import Proofs.Equality.ZeroSum

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace BlockCounting
open MacSubgroup
variable {Y : Type} [Fintype Y] [AddCommGroup Y]

theorem two_coordinates_determine (S : Finset (Fin 3)) (hS : S.card=2) :
    Function.Injective (restrictionMap (zeroSum (I:=Fin 3) (Y:=Y)) S) := by
  intro c d he
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ S
  · exact congrFun he ⟨x,hx⟩
  · have hu : insert x S=Finset.univ := by
      apply (Finset.card_eq_iff_eq_univ (insert x S)).mp
      simp [Finset.card_insert_of_notMem hx,hS]
    have herase : Finset.univ.erase x=S := by
      rw [← hu,Finset.erase_insert hx]
    have hsum : (∑ y ∈ S, c.val y)=(∑ y ∈ S, d.val y) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact congrFun he ⟨y,hy⟩
    have hc := Finset.sum_erase_add (s:=Finset.univ) (f:=c.val) (Finset.mem_univ x)
    have hd := Finset.sum_erase_add (s:=Finset.univ) (f:=d.val) (Finset.mem_univ x)
    rw [herase] at hc hd
    have hcz : (∑ y, c.val y)=0 := c.property
    have hdz : (∑ y, d.val y)=0 := d.property
    rw [hcz,hsum] at hc
    rw [hdz] at hd
    exact add_left_cancel (hc.trans hd.symm)

end BlockCounting
