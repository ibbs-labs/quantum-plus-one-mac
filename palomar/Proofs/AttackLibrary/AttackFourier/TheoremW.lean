module

public import Proofs.AttackLibrary.AttackFourier.TestKernel
public import Proofs.AttackLibrary.AttackFourier.Constants

@[expose] public section

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AttackFourier

def testPhi {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ)
    (F : X → Y) : ℝ :=
  if F s.val=y0 s then ‖testAmplitude S s q y0 c F‖^2 else 0

theorem testPhi_nonneg {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ)
    (F : X → Y) : 0 ≤ testPhi S s q y0 c F := by
  unfold testPhi
  split_ifs <;> positivity

theorem testPhi_mem {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) :
    (fun F => (testPhi S s q y0 c F:ℂ)) ∈ Vq (2*q+1) := by
  exact event_square_mem q (testAmplitude S s q y0 c) (testAmplitude_mem S s q y0 c) s.val (y0 s)

theorem testPhi_transfer {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ)
    (p : (X → Y) → ℝ) (hp : probability p) (hk : KWise (2*q+1) p) :
    expectation p (testPhi S s q y0 c) = expectation uniform (testPhi S s q y0 c) := by
  have h := span_expectation_transfer (2*q+1) p hp hk _ (testPhi_mem S s q y0 c)
  rw [← expectation_real_cast,← expectation_real_cast] at h
  exact_mod_cast h

theorem restrict_singleton_eq {X Y : Type*} (x : X) (y : Y) (F : X → Y) :
    restrict ({x}:Finset X) F=(fun _ => y) ↔ F x=y := by
  constructor
  · intro h
    exact congrFun h ⟨x,Finset.mem_singleton_self x⟩
  · intro h
    funext i
    have hi : i.val=x := Finset.mem_singleton.mp i.property
    simpa only [restrict,hi] using h

theorem testPhi_uniform {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (S : Finset X) (s : ↥S) (q : ℕ) (hS : S.card=q+1) (hm : 2 ≤ Fintype.card Y)
    (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) :
    expectation uniform (testPhi S s q y0 c) =
      ∑ r ∈ Finset.range (q+1), outsideMass S q y0 c r /
        ((Fintype.card Y:ℝ)*(weightPrime q r (Fintype.card Y):ℝ)) := by
  have he : expectation uniform (testPhi S s q y0 c) =
      eventEnergy uniform ({s.val}:Finset X) (fun _ => y0 s) (testAmplitude S s q y0 c) := by
    unfold eventEnergy
    apply congrArg (expectation uniform)
    funext F
    simp only [testPhi,restrict_singleton_eq]
  rw [he,independent_event_energy ({s.val}:Finset X) (fun _ => y0 s)
    (testAmplitude S s q y0 c) (testAmplitude_depends S s q y0 c)]
  rw [testAmplitude_energy S s q hS hm y0 c]
  simp only [Fintype.card_fun,Fintype.card_coe,Finset.card_singleton,pow_one]
  rw [mass_weight_regroup,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem W2 {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (p : (X → Y) → ℝ) (hp : probability p) (hk : KWise (2*q+1) p)
    (S : Finset X) (s : ↥S) (hS : S.card=q+1) (hm : 2 ≤ Fintype.card Y)
    (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) :
    ((fun F => (testPhi S s q y0 c F:ℂ)) ∈ Vq (2*q+1)) ∧
    expectation p (testPhi S s q y0 c) =
      ∑ r ∈ Finset.range (q+1), outsideMass S q y0 c r /
        ((Fintype.card Y:ℝ)*(weightPrime q r (Fintype.card Y):ℝ)) := by
  refine ⟨testPhi_mem S s q y0 c,?_⟩
  rw [testPhi_transfer S s q y0 c p hp hk]
  exact testPhi_uniform S s q hS hm y0 c

theorem event_le_testPhi {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (p : (X → Y) → ℝ) (hp : probability p)
    (S : Finset X) (s : ↥S) (hS : S.card=q+1) (hm : 2 ≤ Fintype.card Y)
    (y0 : ↥S → Y) (c : LowCharacter X Y q → ℂ) (g : (X → Y) → ℂ)
    (hgon : ∀ F, restrict S F=y0 → g F =
      ∑ χ : LowCharacter ↥(outside S) Y q, outsideCoeff S q y0 c χ * eval χ.val (restrict (outside S) F)) :
    eventEnergy p S y0 g ≤ expectation p (testPhi S s q y0 c) := by
  simp only [eventEnergy,expectation,smul_eq_mul]
  apply Finset.sum_le_sum
  intro F hF
  apply mul_le_mul_of_nonneg_left _ (hp.1 F)
  by_cases hA : restrict S F=y0
  · have hs : F s.val=y0 s := congrFun hA s
    have hB : testAmplitude S s q y0 c F=g F :=
      (testAmplitude_on_event S s q hS hm y0 c F hA).trans (hgon F hA).symm
    simp only [if_pos hA,testPhi,if_pos hs,hB,le_refl]
  · simp only [if_neg hA]
    exact testPhi_nonneg S s q y0 c F

theorem u_nonneg (q m : ℕ) (hm : 2 ≤ m) : 0 ≤ u q m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1≤m by omega)
  have hd : (1:ℝ)/m ≤ 1 := (div_le_one hm0).2 hm1
  have hb0 : (0:ℝ) ≤ 1-1/m := sub_nonneg.mpr hd
  have hb1 : (1:ℝ)-1/m ≤ 1 := sub_le_self _ (by positivity)
  have hpow := pow_le_pow_left₀ hb0 hb1 (q+1)
  unfold u
  exact sub_nonneg.mpr (by simpa using hpow)

theorem theoremW_proof {X Y : Type*} [Fintype X] [Fintype Y] [AddCommGroup Y]
    (q : ℕ) (hq : 1 ≤ q) (hX : q+1 ≤ Fintype.card X) (hm : 2 ≤ Fintype.card Y)
    (p : (X → Y) → ℝ) (hp : probability p) (hk : KWise (2*q+1) p)
    (S : Finset X) (hS : S.card = q+1) (y0 : ↥S → Y)
    (g : (X → Y) → ℂ) (hg : g ∈ Vq q) :
    eventEnergy p S y0 g ≤ u q (Fintype.card Y) * energy p g := by
  obtain ⟨c,hrep,hgon,hW1⟩ := W1 q hq p hp (kwise_mono p (by omega) hk) S hS hm y0 g hg
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  let s : ↥S := ⟨Classical.choose hn,Classical.choose_spec hn⟩
  calc
    eventEnergy p S y0 g ≤ expectation p (testPhi S s q y0 c) :=
      event_le_testPhi q p hp S s hS hm y0 c g hgon
    _ = ∑ r ∈ Finset.range (q+1), outsideMass S q y0 c r /
        ((Fintype.card Y:ℝ)*(weightPrime q r (Fintype.card Y):ℝ)) :=
      (W2 q p hp hk S s hS hm y0 c).2
    _ ≤ u q (Fintype.card Y) *
        ∑ r ∈ Finset.range (q+1), outsideMass S q y0 c r / (weight q r (Fintype.card Y):ℝ) :=
      weighted_constants q (Fintype.card Y) hq hm (outsideMass S q y0 c)
        (fun r hr => outside_mass_nonneg S q y0 c r)
    _ ≤ u q (Fintype.card Y) * energy p g := mul_le_mul_of_nonneg_left hW1 (u_nonneg q (Fintype.card Y) hm)

end AttackFourier
