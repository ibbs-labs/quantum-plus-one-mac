module

public import Proofs.AttackLibrary.AttackFourier.TestCharacters
public import Proofs.AttackLibrary.AttackFourier.Degree
public import Proofs.AttackLibrary.AttackFourier.Uniform

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace AttackFourier

theorem kernel_count_real {J Y : Type*} [Fintype J] [Fintype Y] [AddCommGroup Y]
    (q r : ℕ) (hJ : Fintype.card J=q) (inst : Fintype (LowCharacter J Y (q-r))) :
    (@Fintype.card _ inst:ℝ) = (weightPrime q r (Fintype.card Y):ℝ) := by
  have h := congrArg (fun z : ℚ => (z:ℝ)) (paper_weightPrime_count (I:=J) (Y:=Y) q r hJ)
  simp only [Rat.cast_natCast] at h
  refine Eq.trans ?_ h
  apply congrArg (fun n : ℕ => (n:ℝ))
  exact congrArg (fun i : Fintype (LowCharacter J Y (q-r)) => @Fintype.card _ i) (Subsingleton.elim _ _)

def innerKernel {J Y : Type*} [Fintype J] [Fintype Y] [AddCommGroup Y]
    (q r : ℕ) (y z : J → Y) : ℂ :=
  ((1/(weightPrime q r (Fintype.card Y):ℝ)):ℂ) *
    ∑ β : LowCharacter J Y (q-r), eval β.val (z-y)

def lowInverseEquiv {J Y : Type*} [Fintype J] [AddCommGroup Y] (k : ℕ) :
    LowCharacter J Y k ≃ LowCharacter J Y k where
  toFun β := ⟨β.val⁻¹,by rw [weight_inv]; exact β.property⟩
  invFun β := ⟨β.val⁻¹,by rw [weight_inv]; exact β.property⟩
  left_inv β := by apply Subtype.ext; simp
  right_inv β := by apply Subtype.ext; simp

theorem innerKernel_star {J Y : Type*} [Fintype J] [Fintype Y] [AddCommGroup Y]
    (q r : ℕ) (y z : J → Y) : star (innerKernel q r y z) = innerKernel q r y z := by
  have hs : (∑ β : LowCharacter J Y (q-r), star (eval β.val (z-y))) =
      ∑ β : LowCharacter J Y (q-r), eval β.val (z-y) := by
    exact Fintype.sum_equiv (lowInverseEquiv (J:=J) (Y:=Y) (q-r))
      (fun β => star (eval β.val (z-y))) (fun β => eval β.val (z-y))
      (fun β => (eval_inv β.val (z-y)).symm)
  simp only [innerKernel,star_mul,star_sum]
  rw [hs]
  simp [mul_comm]

theorem innerKernel_im_zero {J Y : Type*} [Fintype J] [Fintype Y] [AddCommGroup Y]
    (q r : ℕ) (y z : J → Y) : (innerKernel q r y z).im = 0 := by
  have h := congrArg Complex.im (innerKernel_star q r y z)
  change -(innerKernel q r y z).im=(innerKernel q r y z).im at h
  linarith

theorem innerKernel_expand {J Y : Type*} [Fintype J] [Fintype Y] [AddCommGroup Y]
    (q r : ℕ) (y z : J → Y) :
    innerKernel q r y z = ∑ β : LowCharacter J Y (q-r),
      (((1/(weightPrime q r (Fintype.card Y):ℝ)):ℂ)*eval β.val (-y))*eval β.val z := by
  unfold innerKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β hβ
  have he : eval β.val (z-y) = eval β.val z * eval β.val (-y) := by
    simpa only [sub_eq_add_neg] using! (globalChar β.val).map_add_eq_mul z (-y)
  rw [he]
  ring

theorem innerKernel_at_target {J Y : Type*} [Fintype J] [Fintype Y] [AddCommGroup Y]
    (q r : ℕ) (hJ : Fintype.card J=q) (hm : 2 ≤ Fintype.card Y) (y : J → Y) :
    innerKernel q r y y = 1 := by
  have hw : (0:ℝ) < (weightPrime q r (Fintype.card Y):ℝ) := by
    exact_mod_cast (weight_positive q r (Fintype.card Y) hm).2
  have hn := kernel_count_real (J:=J) (Y:=Y) q r hJ inferInstance
  simp only [innerKernel,sub_self,eval,Pi.zero_apply,AddChar.map_zero_eq_one,
    Finset.prod_const_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have hc : (Fintype.card (LowCharacter J Y (q-r)):ℂ) = ((weightPrime q r (Fintype.card Y):ℝ):ℂ) := by
    exact_mod_cast hn
  rw [hc]
  apply one_div_mul_cancel
  exact_mod_cast (ne_of_gt hw)

theorem innerKernel_mem {J Y : Type*} [Fintype J] [Fintype Y] [AddCommGroup Y]
    (q r : ℕ) (y : J → Y) : innerKernel q r y ∈ Vq (q-r) := by
  have h := character_sum_mem (q-r)
    (fun β : LowCharacter J Y (q-r) => ((1/(weightPrime q r (Fintype.card Y):ℝ)):ℂ)*eval β.val (-y))
    (fun β => β.val) (fun β => β.property)
  convert h using 1
  funext z
  exact innerKernel_expand q r y z

def testCoefficient {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ)
    (i : TestIndex (Y:=Y) S s q) : ℂ :=
  outsideCoeff S q y0 c i.1 * ((1/(weightPrime q (charWeight i.1.val) (Fintype.card Y):ℝ)):ℂ) *
    eval i.2.val (-(restrict (outside ({s}:Finset ↥S)) y0))

def testAmplitude {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ)
    (F : X → Y) : ℂ :=
  ∑ χ : LowCharacter ↥(outside S) Y q,
    outsideCoeff S q y0 c χ * innerKernel q (charWeight χ.val)
      (restrict (outside ({s}:Finset ↥S)) y0)
      (restrict (outside ({s}:Finset ↥S)) (restrict S F)) * eval χ.val (restrict (outside S) F)

theorem testAmplitude_expand {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ)
    (F : X → Y) :
    testAmplitude S s q y0 c F =
      ∑ i : TestIndex (Y:=Y) S s q, testCoefficient S s q y0 c i * eval (testChar S s q i).val F := by
  unfold testAmplitude
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [innerKernel_expand,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr ?_ ?_
  · ext β
    simp only [Finset.mem_univ]
  · intro β hβ
    simp only [testCoefficient,testChar_eval]
    ring

theorem testAmplitude_mem {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) :
    testAmplitude S s q y0 c ∈ Vq q := by
  have h := character_sum_mem q (testCoefficient S s q y0 c)
    (fun i : TestIndex (Y:=Y) S s q => (testChar S s q i).val) (fun i => (testChar S s q i).property)
  convert h using 1
  funext F
  exact testAmplitude_expand S s q y0 c F

theorem testAmplitude_depends {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) :
    DependsOn (outside ({s.val}:Finset X)) (testAmplitude S s q y0 c) := by
  intro F G h
  rw [testAmplitude_expand,testAmplitude_expand]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_ignores_trivial_coordinate (testChar S s q i).val s.val
    (testChar_at_coordinate S s q i) F G h]

theorem testAmplitude_on_event {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (hS : S.card=q+1) (hm : 2 ≤ Fintype.card Y)
    (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) (F : X → Y) (hA : restrict S F=y0) :
    testAmplitude S s q y0 c F =
      ∑ χ : LowCharacter ↥(outside S) Y q, outsideCoeff S q y0 c χ * eval χ.val (restrict (outside S) F) := by
  unfold testAmplitude
  simp only [hA]
  simp_rw [innerKernel_at_target q _ (innerRest_card S s q hS) hm, mul_one]

theorem testCoefficient_norm {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (hm : 2 ≤ Fintype.card Y)
    (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) (i : TestIndex (Y:=Y) S s q) :
    ‖testCoefficient S s q y0 c i‖^2 =
      ‖outsideCoeff S q y0 c i.1‖^2 / (weightPrime q (charWeight i.1.val) (Fintype.card Y):ℝ)^2 := by
  have hw : (0:ℝ) < (weightPrime q (charWeight i.1.val) (Fintype.card Y):ℝ) := by
    exact_mod_cast (weight_positive q (charWeight i.1.val) (Fintype.card Y) hm).2
  have hn : 0 ≤ 1/(weightPrime q (charWeight i.1.val) (Fintype.card Y):ℝ) := by positivity
  simp only [testCoefficient,norm_mul,eval_norm,mul_one,norm_div,norm_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,abs_of_pos hw]
  rw [mul_pow,div_pow,one_pow,mul_one_div]

theorem testCoefficient_sum {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (hS : S.card=q+1) (hm : 2 ≤ Fintype.card Y)
    (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) :
    (∑ i : TestIndex (Y:=Y) S s q, ‖testCoefficient S s q y0 c i‖^2) =
      ∑ χ : LowCharacter ↥(outside S) Y q,
        ‖outsideCoeff S q y0 c χ‖^2 / (weightPrime q (charWeight χ.val) (Fintype.card Y):ℝ) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro χ hχ
  simp_rw [testCoefficient_norm S s q hm]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    kernel_count_real q (charWeight χ.val) (innerRest_card S s q hS) inferInstance]
  have hw : (weightPrime q (charWeight χ.val) (Fintype.card Y):ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (weight_positive q (charWeight χ.val) (Fintype.card Y) hm).2
  field_simp

theorem testAmplitude_energy {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (hS : S.card=q+1) (hm : 2 ≤ Fintype.card Y)
    (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) :
    energy uniform (testAmplitude S s q y0 c) =
      ∑ χ : LowCharacter ↥(outside S) Y q,
        ‖outsideCoeff S q y0 c χ‖^2 / (weightPrime q (charWeight χ.val) (Fintype.card Y):ℝ) := by
  have he : testAmplitude S s q y0 c =
      fun F => ∑ i : TestIndex (Y:=Y) S s q, testCoefficient S s q y0 c i * eval (testChar S s q i).val F := by
    funext F
    exact testAmplitude_expand S s q y0 c F
  rw [he,finite_parseval q uniform uniform_probability (uniform_kwise (2*q))
    (fun i : TestIndex (Y:=Y) S s q => (testChar S s q i).val)
    (testChar_injective S s q) (fun i => (testChar S s q i).property)]
  exact testCoefficient_sum S s q hS hm y0 c

end AttackFourier
