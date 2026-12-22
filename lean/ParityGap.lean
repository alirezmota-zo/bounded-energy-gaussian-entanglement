import SpectralIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An entropy gap from the parity of a fixed-space dimension

The estimates only use parity and one conditional mean. The second moment
is treated separately because it controls the energy. All sums here are
finite and unnormalized.
-/

noncomputable section
namespace GaussianLoops.Fluctuation

open Finset GaussianLoops.Tilt

private theorem thermal_bounds_aux (x : ℝ) (hx : 0 ≤ x) :
    Real.log (2*x+1) ≤ (x+1)*Real.log (x+1) - x*Real.log x ∧
    (x+1)*Real.log (x+1) - x*Real.log x ≤ Real.log (2*x+1) + 1 := by
  rcases hx.eq_or_lt with rfl | hp
  · simp
  have ha : 0 < 2*x + 1 := by positivity
  have hb : 0 < x + 1 := by positivity
  constructor
  · have a := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have b := Real.log_le_sub_one_of_pos (div_pos hp hb)
    rw [Real.log_div ha.ne' hb.ne'] at a
    rw [Real.log_div hp.ne' hb.ne'] at b
    have e : (2*x+1)/(x+1) - 1 + x*(x/(x+1) - 1) = 0 := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left b hp.le]
  · have a := Real.log_le_sub_one_of_pos (div_pos hb hp)
    rw [Real.log_div hb.ne' hp.ne'] at a
    have b := Real.log_le_log hb (show x+1 ≤ 2*x+1 by linarith)
    have e : x*((x+1)/x-1) = 1 := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left a hp.le]

theorem thermal_bounds (y : ℝ) (hy : 1 ≤ y) :
    Real.log y / 2 ≤ thermal y ∧ thermal y ≤ Real.log y / 2 + 1 := by
  have h := thermal_bounds_aux ((Real.sqrt y-1)/2) (by linarith [Real.one_le_sqrt.mpr hy])
  rw [show 2*((Real.sqrt y-1)/2)+1 = Real.sqrt y by ring,
    show (Real.sqrt y-1)/2+1 = (Real.sqrt y+1)/2 by ring,
    Real.log_sqrt (by linarith)] at h
  exact h

theorem log_square_bound (x : ℝ) (hx : 0 ≤ x) : Real.log (1 + x^2) ≤ x := by
  have hm : Monotone (fun u : ℝ => u - Real.log (1 + u^2)) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun u => 1 - (2*u)/(1+u^2))
    · intro u
      simpa using (hasDerivAt_id' u).fun_sub
        ((((hasDerivAt_id' u).pow 2).const_add 1).log (by dsimp; positivity))
    · intro u
      change 0 ≤ 1 - 2*u/(1+u^2)
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (u-1)]
  have h := hm hx
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.log_one, sub_zero] at h
  linarith

private theorem plus_lower (j : ℕ) (hj : Even j) :
    2 ≤ Real.log (1 + ((11:ℝ)^j-11)^2) / 2 := by
  have ha : 101 ≤ 1 + ((11:ℝ)^j-11)^2 := by
    by_cases hz : j = 0
    · norm_num [hz]
    rw [Nat.even_iff] at hj
    have hb : (11:ℝ)^2 ≤ (11:ℝ)^j := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have he : Real.exp 4 ≤ 101 := by
    rw [show (4:ℝ) = (20:ℕ)*(1/5:ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) 20).trans
        (by norm_num)
  have := (Real.le_log_iff_exp_le (by positivity : 0 < 1 + ((11:ℝ)^j-11)^2)).mpr (he.trans ha)
  linarith

/-- For equal-size sectors, the total gap is at least half a nat per mode. -/
theorem parity_gap {ι : Type*} (P M : Finset ι) (j : ι → ℕ)
    (hP : ∀ g ∈ P, Even (j g)) (hM : ∀ g ∈ M, Odd (j g))
    (hcard : P.card = M.card)
    (hmean : ∑ g ∈ M, (11:ℝ) ^ j g = M.card * 12)
    (H : ℝ → ℝ) (hb : ∀ y, 1 ≤ y → Real.log y / 2 ≤ H y ∧ H y ≤ Real.log y / 2 + 1) :
    P.card / (2:ℝ) ≤ (∑ g ∈ P, H (1 + ((11:ℝ)^j g - 11)^2)) -
      ∑ g ∈ M, H (1 + ((11:ℝ)^j g - 11)^2) := by
  have h₁ : ∑ _g ∈ P, (2:ℝ) ≤ ∑ g ∈ P, H (1 + ((11:ℝ)^j g - 11)^2) := by
    refine sum_le_sum fun g hg => (plus_lower _ (hP g hg)).trans ?_
    exact (hb _ (le_add_of_nonneg_right (sq_nonneg _))).1
  have h₂ : (∑ g ∈ M, H (1 + ((11:ℝ)^j g - 11)^2)) ≤
      ∑ g ∈ M, (((11:ℝ)^j g - 11)/2 + 1) := by
    apply sum_le_sum
    intro g hg
    have ho := Nat.odd_iff.mp (hM g hg)
    have h : (11:ℝ)^1 ≤ (11:ℝ)^(j g) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_one] at h
    refine (hb _ (le_add_of_nonneg_right (sq_nonneg _))).2.trans ?_
    linarith [log_square_bound _ (sub_nonneg.mpr h)]
  rw [sum_const, nsmul_eq_mul, hcard] at h₁
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib, hmean, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h₂
  rw [hcard]
  linarith

/-- The second moment of the centered fixed-vector statistic. -/
theorem energy_sum {ι : Type*} (G : Finset ι) (j : ι → ℕ)
    (hmean : ∑ g ∈ G, (11:ℝ)^j g = (G.card : ℝ) * 12)
    (hsecond : ∑ g ∈ G, ((11:ℝ)^j g)^2 ≤ (G.card : ℝ) * 1464) :
    ∑ g ∈ G, ((11:ℝ)^j g-11)^2 ≤ (G.card : ℝ) * 1321 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib,
    show ∀ x : ℝ, 2*x*11 = 22*x by intro x; ring, ← mul_sum, hmean, sum_const, nsmul_eq_mul]
  linarith

end GaussianLoops.Fluctuation
end

#print axioms GaussianLoops.Fluctuation.thermal_bounds
#print axioms GaussianLoops.Fluctuation.parity_gap
#print axioms GaussianLoops.Fluctuation.energy_sum
