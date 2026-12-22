import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Uniform cosine-series remainder for a logarithm

Evaluate the Taylor polynomial of the complex logarithm at q exp(i θ)
and take real parts. The j = 0 term of the finite sum is zero under
Lean's convention for division by zero.
-/

namespace GaussianLoops.Tilt
open Complex

private theorem cosine_taylor (q θ : ℝ) (d : ℕ) :
    (Complex.logTaylor d (q * Complex.exp (θ * I))).re =
      ∑ j ∈ Finset.range d, (-1 : ℝ)^(j+1)*q^j*Real.cos (j*θ)/j := by
  rw [Complex.logTaylor, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hf :
      (-1 : ℂ)^(j+1) * ((q : ℂ) * Complex.exp (θ * I))^j / j =
        (((-1 : ℝ)^(j+1)*q^j : ℝ) : ℂ) * Complex.exp (((j*θ : ℝ) : ℂ) * I) /
          ((j : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, ← Complex.exp_nat_mul]
    simp only [mul_assoc]
  rw [hf, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_re]
  simp

/-- A uniform error bound for the first d cosine coefficients of
log(1 + 2q cos θ + q²), with degree at most d−1. -/
theorem log_tail {q : ℝ} (hq : 0 < q) (hq' : q < 1) {d : ℕ} (hd : 1 ≤ d) (θ : ℝ) :
    |Real.log (1 + 2*q*Real.cos θ + q^2) -
      2 * ∑ j ∈ Finset.range d, (-1 : ℝ)^(j+1)*q^j*Real.cos (j*θ)/j| ≤
       2*q^d/(d*(1-q)) := by
  let z : ℂ := q * Complex.exp (θ * I)
  have hn : ‖z‖ = q := by
    unfold z
    rw [norm_mul, Complex.norm_of_nonneg hq.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsq : 1 + 2*q*Real.cos θ + q^2 = ‖1 + z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq z, hn]
    simp [z, Complex.exp_re]
    ring_nf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := (Complex.abs_re_le_norm _).trans
    (Complex.norm_log_sub_logTaylor_le n (hn.trans_lt hq'))
  rw [Complex.sub_re, Complex.log_re, hn] at h
  rw [hsq, Real.log_pow, ← cosine_taylor, Nat.cast_ofNat, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  rw [Nat.cast_succ, Nat.succ_eq_add_one n, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring_nf

end GaussianLoops.Tilt
#print axioms GaussianLoops.Tilt.log_tail
