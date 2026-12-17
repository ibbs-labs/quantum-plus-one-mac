module

public import Proofs.AttackLibrary.PolynomialAttack
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.NatFactorial

@[expose] public section

noncomputable section
namespace BlockCounting

theorem choose_three_cast (p : ℕ) : (p.choose 3:ℝ) =
    (p:ℝ)*((p:ℝ)-1)*((p:ℝ)-2)/6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  norm_num [descPochhammer,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_sub,Nat.factorial]
  <;> ring

theorem ratio_one (p : ℕ) (hp : 2 ≤ p) :
    attackRatio p 1 = ((p:ℝ)-1)/(p:ℝ) := by
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (show p≠0 by omega)
  simp only [attackRatio,Nat.choose_one_right,Nat.mul_one,pow_one]
  field_simp [hn]
  <;> ring

theorem ratio_two (p : ℕ) (hp : 2 ≤ p) :
    attackRatio p 2 = ((p:ℝ)-1)^3/(2*(p:ℝ)^3) := by
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (show p≠0 by omega)
  rw [attackRatio,Nat.cast_choose_two]
  norm_num
  field_simp [hn]
  <;> ring

theorem ratio_three (p : ℕ) (hp : 2 ≤ p) :
    attackRatio p 3 = ((p:ℝ)-1)^4*((p:ℝ)-2)/(6*(p:ℝ)^5) := by
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast (show p≠0 by omega)
  rw [attackRatio,choose_three_cast]
  norm_num
  field_simp [hn]
  <;> ring

theorem crossing_one_integer (p : ℕ) (hp : 2 ≤ p) :
    (4/(p:ℝ) < attackRatio p 1) ↔ 6 ≤ p := by
  have hpos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  rw [ratio_one p hp,div_lt_div_iff_of_pos_right hpos]
  constructor
  · intro h
    have h' : (5:ℝ)<p := by linarith
    have : 5<p := by exact_mod_cast h'
    omega
  · intro h
    have : (6:ℝ)≤p := by exact_mod_cast h
    linarith

theorem crossing_two_integer (p : ℕ) (hp : 2 ≤ p) :
    (18/(p:ℝ) < attackRatio p 2) ↔ 39 ≤ p := by
  have hpos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hn := ne_of_gt hpos
  rw [ratio_two p hp,lt_div_iff₀ (show 0<2*(p:ℝ)^3 by positivity)]
  have he : (18/(p:ℝ))*(2*(p:ℝ)^3)=36*(p:ℝ)^2 := by field_simp [hn] <;> ring
  rw [he]
  constructor
  · intro h
    by_contra hh
    have hu : (p:ℝ)≤38 := by exact_mod_cast (show p≤38 by omega)
    by_cases h3 : 3≤p
    · have hl : (3:ℝ)≤p := by exact_mod_cast h3
      have h₁ := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (p:ℝ))
      have h₂ := mul_nonneg (sub_nonneg.mpr hl) (le_of_lt hpos)
      nlinarith
    · have heq : p=2 := by omega
      subst p; norm_num at h
  · intro h
    have hl : (39:ℝ)≤p := by exact_mod_cast h
    have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (p:ℝ))
    nlinarith

theorem crossing_three_integer (p : ℕ) (hp : 2 ≤ p) :
    (110/(p:ℝ) < attackRatio p 3) ↔ 666 ≤ p := by
  have hpos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hn := ne_of_gt hpos
  rw [ratio_three p hp,lt_div_iff₀ (show 0<6*(p:ℝ)^5 by positivity)]
  have he : (110/(p:ℝ))*(6*(p:ℝ)^5)=660*(p:ℝ)^4 := by field_simp [hn] <;> ring
  rw [he]
  constructor
  · intro h
    by_contra hh
    have hu : (p:ℝ)≤665 := by exact_mod_cast (show p≤665 by omega)
    by_cases h14 : 14≤p
    · have hl : (14:ℝ)≤p := by exact_mod_cast h14
      have h₁ := mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg (le_of_lt hpos) 4)
      have h₂ := mul_nonneg (sub_nonneg.mpr hl) (pow_nonneg (le_of_lt hpos) 3)
      have h₃ := mul_nonneg (show 0≤16*(p:ℝ)-9 by linarith) (le_of_lt hpos)
      nlinarith
    · have hu' : p≤13 := by omega
      interval_cases p <;> norm_num at h
  · intro h
    have hl : (666:ℝ)≤p := by exact_mod_cast h
    have h₁ := mul_nonneg (sub_nonneg.mpr hl) (pow_nonneg (le_of_lt hpos) 4)
    have h₂ := mul_nonneg (show 0≤14*(p:ℝ)-16 by linarith) (sq_nonneg (p:ℝ))
    nlinarith

theorem gap_mono (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 < x) (hxy : x ≤ y) :
    1-a/x ≤ 1-a/y := by
  exact sub_le_sub_left (div_le_div_of_nonneg_left ha hx hxy) 1

theorem gap_nonneg (a x : ℝ) (hx : 0 < x) (hax : a ≤ x) : 0 ≤ 1-a/x := by
  exact sub_nonneg.mpr ((div_le_one hx).mpr hax)

theorem ratio_one_mono (p r : ℕ) (hp : 2 ≤ p) (hpr : p ≤ r) :
    attackRatio p 1 ≤ attackRatio r 1 := by
  have hx : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hy : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hn := ne_of_gt hx
  have hn' := ne_of_gt hy
  have he (x : ℝ) (h : x≠0) : (x-1)/x=1-1/x := by field_simp [h] <;> ring_nf <;> simp_all
  rw [ratio_one p hp,ratio_one r (by omega),he _ hn,he _ hn']
  exact gap_mono 1 _ _ (by norm_num) hx (by exact_mod_cast hpr)

theorem ratio_two_mono (p r : ℕ) (hp : 2 ≤ p) (hpr : p ≤ r) :
    attackRatio p 2 ≤ attackRatio r 2 := by
  have hx : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hy : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have he (x : ℝ) (h : x≠0) : (x-1)^3/(2*x^3)=(1-1/x)^3/2 := by field_simp [h] <;> ring_nf <;> simp_all
  rw [ratio_two p hp,ratio_two r (by omega),he _ (ne_of_gt hx),he _ (ne_of_gt hy)]
  have hn := gap_nonneg 1 (p:ℝ) hx (by exact_mod_cast (show 1≤p by omega))
  have h := gap_mono 1 (p:ℝ) (r:ℝ) (by norm_num) hx (by exact_mod_cast hpr)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn h 3) (by norm_num)

theorem ratio_three_mono (p r : ℕ) (hp : 2 ≤ p) (hpr : p ≤ r) :
    attackRatio p 3 ≤ attackRatio r 3 := by
  have hx : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hy : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have he (x : ℝ) (h : x≠0) :
      (x-1)^4*(x-2)/(6*x^5)=(1-1/x)^4*(1-2/x)/6 := by field_simp [h] <;> ring_nf <;> simp_all
  rw [ratio_three p hp,ratio_three r (by omega),he _ (ne_of_gt hx),he _ (ne_of_gt hy)]
  have hn₁ := gap_nonneg 1 (p:ℝ) hx (by exact_mod_cast (show 1≤p by omega))
  have hn₂ := gap_nonneg 2 (p:ℝ) hx (by exact_mod_cast hp)
  have hn₃ := gap_nonneg 1 (r:ℝ) hy (by exact_mod_cast (show 1≤r by omega))
  have h₁ := gap_mono 1 (p:ℝ) (r:ℝ) (by norm_num) hx (by exact_mod_cast hpr)
  have h₂ := gap_mono 2 (p:ℝ) (r:ℝ) (by norm_num) hx (by exact_mod_cast hpr)
  exact div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ hn₁ h₁ 4) h₂ hn₂ (pow_nonneg hn₃ 4)) (by norm_num)

theorem crossing_one_prime (p : ℕ) (hp : p.Prime) :
    (4/(p:ℝ) < attackRatio p 1) ↔ 7 ≤ p := by
  rw [crossing_one_integer p hp.two_le]
  have hn : p≠6 := by intro h; subst p; norm_num at hp
  omega

theorem crossing_two_prime (p : ℕ) (hp : p.Prime) :
    (18/(p:ℝ) < attackRatio p 2) ↔ 41 ≤ p := by
  rw [crossing_two_integer p hp.two_le]
  have h39 : p≠39 := by intro h; subst p; norm_num at hp
  have h40 : p≠40 := by intro h; subst p; norm_num at hp
  omega

theorem crossing_three_prime (p : ℕ) (hp : p.Prime) :
    (110/(p:ℝ) < attackRatio p 3) ↔ 673 ≤ p := by
  rw [crossing_three_integer p hp.two_le]
  constructor
  · intro h
    by_contra hn
    have hu : p≤672 := by omega
    interval_cases p <;> norm_num at hp
  · omega

end BlockCounting
