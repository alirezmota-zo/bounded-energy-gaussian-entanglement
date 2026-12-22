import Thermal

/-!
# The von Neumann entropy as an integral of shifted determinants

We count the real roots of the squared-mode characteristic polynomial
with multiplicity. Positivity of every shift through one excludes vacuum
modes, so the individual logarithms are continuous on the closed interval.
-/

noncomputable section
namespace GaussianLoops.Tilt
open Matrix MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

theorem mode_shift_product (hp : M.PosDef) (A : Finset ι) (z : ℝ) :
    (modeMatrix M A - z • (1 : Matrix ↥A ↥A ℝ)).det =
      ((modes M A).map (fun y => y - z)).prod := by
  have h : modeMatrix M A - z • (1 : Matrix ↥A ↥A ℝ) =
      -(Matrix.scalar ↥A z - modeMatrix M A) := by
    rw [neg_sub, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have he : (fun y : ℝ => y - z) = Neg.neg ∘ (fun y : ℝ => z - y) := by
    funext y
    simp
  rw [h, Matrix.det_neg, ← Matrix.eval_charpoly,
    (modes_spec hp A).1.eval_eq_prod_roots_of_monic (modeMatrix M A).charpoly_monic,
    he, ← Multiset.map_map, Multiset.prod_map_neg, Multiset.card_map, modes_card hp]
  simp [modes]

theorem strictly_active (hp : M.PosDef) (A : Finset ι)
    (hd : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      0 < (modeMatrix M A - z • (1 : Matrix ↥A ↥A ℝ)).det) :
    ∀ y ∈ modes M A, 1 < y := by
  intro y hy
  by_contra! h
  have hf := hd y ((modes_spec hp A).2 y hy).le h
  rw [mode_shift_product hp] at hf
  exact hf.ne' (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y, hy, sub_self _⟩))

private lemma active_diff {y x : ℝ} (hy : 1 < y) (hx : x ∈ Set.uIcc (0:ℝ) 1) :
    y - x^2 ≠ 0 := by
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact ne_of_gt (by nlinarith [hx.1, hx.2])

private theorem sum_integrals (s : Multiset ℝ) (hs : ∀ y ∈ s, 1 < y) :
    IntervalIntegrable (fun x : ℝ => (s.map (fun y => Real.log (y - x^2) / 2)).sum)
      volume 0 1 ∧
    (s.map (fun y => ∫ x in (0:ℝ)..1, Real.log (y - x^2) / 2)).sum =
      ∫ x in (0:ℝ)..1, (s.map (fun y => Real.log (y - x^2) / 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons y s ih =>
    have hy := hs y (Multiset.mem_cons_self y s)
    obtain ⟨hi, he⟩ := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
    have hyi : IntervalIntegrable (fun x : ℝ => Real.log (y - x^2) / 2) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div_const
      exact ContinuousOn.log (by fun_prop) (fun _ hx => active_diff hy hx)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨hyi.add hi, by rw [intervalIntegral.integral_add hyi hi, he]⟩

def von (M : Matrix ι ι ℝ) (A : Finset ι) := ((modes M A).map thermal).sum

/-- Continuity of the log determinant integrand for the active modes. -/
theorem von_continuous (M : Matrix ι ι ℝ) (A : Finset ι)
    (hd : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      0 < (modeMatrix M A - z • (1 : Matrix ↥A ↥A ℝ)).det) :
    ContinuousOn (fun x : ℝ =>
      Real.log (modeMatrix M A - x^2 • (1 : Matrix ↥A ↥A ℝ)).det / 2)
      (Set.uIcc (0:ℝ) 1) := by
  apply ContinuousOn.div_const
  apply ContinuousOn.log
  · exact (Continuous.matrix_det (by fun_prop)).continuousOn
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact (hd (x^2) (sq_nonneg x) (by nlinarith [hx.1, hx.2])).ne'

/-- Sum the scalar thermal integrals with multiplicities. -/
theorem von_integral (hp : M.PosDef) (A : Finset ι)
    (hd : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      0 < (modeMatrix M A - z • (1 : Matrix ↥A ↥A ℝ)).det) :
    von M A = (∫ x in (0:ℝ)..1,
      Real.log (modeMatrix M A - x^2 • (1 : Matrix ↥A ↥A ℝ)).det / 2) +
        (A.card : ℝ) * (1 - Real.log 2) := by
  have hs := strictly_active hp A hd
  have he : (modes M A).map thermal = (modes M A).map (fun y =>
      (∫ x in (0:ℝ)..1, Real.log (y - x^2) / 2) + (1 - Real.log 2)) := by
    refine Multiset.map_congr rfl (fun y hy => ?_)
    rw [thermal_integral (hs y hy), add_sub_assoc]
  rw [von, he, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate,
    nsmul_eq_mul, modes_card hp, (sum_integrals _ hs).2]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have h : ∀ z ∈ ((modes M A).map (fun y => y - x^2)), z ≠ 0 := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
    exact active_diff (hs y hy) hx
  dsimp only
  rw [mode_shift_product hp, Real.log_multiset_prod h, Multiset.map_map, Multiset.sum_map_div]
  rfl

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.mode_shift_product
#print axioms GaussianLoops.Tilt.strictly_active
#print axioms GaussianLoops.Tilt.von_continuous
#print axioms GaussianLoops.Tilt.von_integral
