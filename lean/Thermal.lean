import Network
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A scalar integral for the von Neumann entropy

A squared mode y > 1 keeps both factors √y ± x strictly positive on [0,1].
Their logarithms have elementary primitives, which let us evaluate the
integral without an endpoint singularity.
-/

noncomputable section
open Set MeasureTheory
namespace GaussianLoops.Tilt

/-- Entropy of one thermal mode with occupation (√y − 1)/2, in nats. -/
def thermal (y : ℝ) : ℝ :=
  ((Real.sqrt y + 1)/2) * Real.log ((Real.sqrt y + 1)/2) -
  ((Real.sqrt y - 1)/2) * Real.log ((Real.sqrt y - 1)/2)

private def logPrimitive (u : ℝ) := u * Real.log u - u

private theorem logPrimitive_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt logPrimitive (Real.log u) u := by
  have h := hasDerivAt_id' u
  have hd := (h.mul (h.log hu.ne')).sub h
  simp [mul_inv_cancel₀ hu.ne'] at hd
  exact hd

theorem thermal_integral {y : ℝ} (hy : 1 < y) :
    thermal y = (∫ x in (0:ℝ)..1, Real.log (y - x^2) / 2) + 1 - Real.log 2 := by
  let s := Real.sqrt y
  have hs : s^2 = y := Real.sq_sqrt (by linarith)
  have hs1 : 1 < s := by nlinarith [show 0 ≤ s from Real.sqrt_nonneg y]
  let F := fun x => (logPrimitive (s + x) - logPrimitive (s - x)) / 2
  have hd (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F (Real.log (y - x^2) / 2) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hp : 0 < s + x := by linarith [hx.1]
    have hm : 0 < s - x := by linarith [hx.2]
    have h₁ := (logPrimitive_deriv hp).comp x ((hasDerivAt_id' x).const_add s)
    have h₂ := (logPrimitive_deriv hm).comp x ((hasDerivAt_id' x).const_sub s)
    rw [show y - x^2 = (s + x) * (s - x) by rw [← hs]; ring, Real.log_mul hp.ne' hm.ne']
    simpa [F, Function.comp_def] using (h₁.sub h₂).div_const 2
  have hc : ContinuousOn (fun x : ℝ => Real.log (y - x^2) / 2) (uIcc (0 : ℝ) 1) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact (show 0 < y - x^2 by nlinarith [hx.1, hx.2]).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  change ((s + 1)/2) * Real.log ((s + 1)/2) -
    ((s - 1)/2) * Real.log ((s - 1)/2) = _
  rw [Real.log_div (by linarith : s + 1 ≠ 0) (by norm_num),
    Real.log_div (by linarith : s - 1 ≠ 0) (by norm_num)]
  simp only [F, add_zero, sub_zero, logPrimitive]
  ring

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.thermal_integral
