import Spectra
import WalkMoments
import LogTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # From finite spectral moments to an exponentially small entropy error -/
noncomputable section
namespace GaussianLoops.Tilt
open Polynomial Finset
variable {q : ℝ} {d : ℕ}

def scalePoly (q : ℝ) : ℝ[X] :=
  C ((1-q)^2 / (2*q)) * X - C ((1+q^2)/(2*q))

def approxLog (q : ℝ) (d : ℕ) : ℝ[X] :=
  C 2 * (∑ j ∈ range d, C ((-1 : ℝ)^(j+1)*q^j/j) *
    (Chebyshev.T ℝ (j : ℤ)).comp (scalePoly q)) - C (Real.log ((1-q)^2))

theorem approx_degree (q : ℝ) (hd : 1 ≤ d) : (approxLog q d).natDegree < d := by
  have ha : (scalePoly q).natDegree ≤ 1 := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  apply Nat.lt_of_le_of_lt _ (show d-1 < d by omega)
  refine le_trans (natDegree_sub_le _ _) (max_le ((natDegree_C_mul_le _ _).trans ?_) (by rw [natDegree_C]; omega))
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans (le_trans natDegree_comp_le ?_)
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left i ha).trans (by rw [mul_one]; simp at hi; omega)

theorem approx_error (hq : 0 < q) (hu : q < 1) (hd : 1 ≤ d)
    {y : ℝ} (hy : 1 ≤ y) (hb : y ≤ ((1+q)/(1-q))^2) :
    |Real.log y - (approxLog q d).eval y| ≤ 2*q^d/(d*(1-q)) := by
  let z := (scalePoly q).eval y
  have hv : 1 + 2*q*z + q^2 = y * (1-q)^2 := by
    simp only [z, scalePoly, eval_sub, eval_mul, eval_C, eval_X]
    field_simp
    ring
  have hlo : -1 ≤ z := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*q)
    linarith [mul_le_mul_of_nonneg_right hy (sq_nonneg (1-q))]
  have hh : z ≤ 1 := by
    rw [div_pow, le_div_iff₀ (by have := sub_pos.mpr hu; positivity)] at hb
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*q)
    linarith
  let θ := Real.arccos z
  have hz : z = Real.cos θ := (Real.cos_arccos hlo hh).symm
  have hp : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hsum : (approxLog q d).eval y =
      2 * (∑ j ∈ range d, (-1 : ℝ)^(j+1)*q^j*Real.cos (j*θ)/j) -
        Real.log ((1-q)^2) := by
    simp only [approxLog, eval_sub, eval_mul, eval_C, eval_finsetSum, eval_comp]
    congr 2
    apply sum_congr rfl
    intro j _
    rw [show (scalePoly q).eval y = Real.cos θ from hz, Chebyshev.T_real_cos]
    push_cast
    ring
  have h := log_tail hq hu hd θ
  rw [← hz, hv, Real.log_mul hp.ne' (pow_ne_zero _ (sub_pos.mpr hu).ne')] at h
  rw [hsum, sub_sub_eq_add_sub]
  exact h

private theorem poly_match {a b : Multiset ℝ}
    (he : ∀ j < d, (a.map (fun y => y^j)).sum = (b.map (fun y => y^j)).sum)
    (p : ℝ[X]) (hp : p.natDegree < d) :
    (a.map (fun y => p.eval y)).sum = (b.map (fun y => p.eval y)).sum := by
  simp only [eval_eq_sum_range' hp, Multiset.sum_map_sum, Multiset.sum_map_mul_left]
  apply sum_congr rfl
  intro j hj
  rw [he j (mem_range.mp hj)]

private theorem log_error {a : Multiset ℝ} (p : ℝ[X]) (ε : ℝ)
    (ha : ∀ y ∈ a, |Real.log y - p.eval y| ≤ ε) :
    |(a.map Real.log).sum - (a.map (fun y => p.eval y)).sum| ≤ (a.card : ℝ) * ε := by
  rw [← Multiset.sum_map_sub]
  have hu := Multiset.sum_map_le_sum_map (s := a) (fun y => Real.log y - p.eval y)
    (fun _ => ε) (fun y hy => (abs_le.mp (ha y hy)).2)
  have hl := Multiset.sum_map_le_sum_map (s := a) (fun _ => -ε)
    (fun y => Real.log y - p.eval y) (fun y hy => (abs_le.mp (ha y hy)).1)
  simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_neg] at hu hl
  exact abs_le.mpr ⟨hl, hu⟩

theorem matched_bound (hq : 0 < q) (hu : q < 1) (hd : 1 ≤ d)
    {a b : Multiset ℝ} (hc : a.card = b.card)
    (ha : ∀ y ∈ a, 1 ≤ y ∧ y ≤ ((1+q)/(1-q))^2)
    (hb : ∀ y ∈ b, 1 ≤ y ∧ y ≤ ((1+q)/(1-q))^2)
    (he : ∀ j < d, (a.map (fun y => y^j)).sum = (b.map (fun y => y^j)).sum) :
    |Real.log a.prod / 2 - Real.log b.prod / 2| ≤ (a.card : ℝ) * (2*q^d/(d*(1-q))) := by
  have h₁ := log_error (a := a) _ _ (fun y hy =>
    approx_error hq hu hd (ha y hy).1 (ha y hy).2)
  have h₂ := log_error (a := b) _ _ (fun y hy =>
    approx_error hq hu hd (hb y hy).1 (hb y hy).2)
  rw [poly_match he _ (approx_degree q hd)] at h₁
  rw [← hc] at h₂
  rw [Real.log_multiset_prod (fun y hy => (zero_lt_one.trans_le (ha y hy).1).ne'),
    Real.log_multiset_prod (fun y hy => (zero_lt_one.trans_le (hb y hy).1).ne')]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

/-- Uniform bound, parameterized by the upper endpoint ((1+q)/(1-q))². -/
theorem local_to_global {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M H : Matrix ι ι ℝ} (hM : M.PosDef) (hH : H.PosDef)
    {k : ℕ} (he : ∀ B : Finset ι, B.card ≤ k → modes M B = modes H B)
    (hq : 0 < q) (hu : q < 1) (A : Finset ι)
    (ha : ∀ y ∈ modes M A, y ≤ ((1+q)/(1-q))^2)
    (hb : ∀ y ∈ modes H A, y ≤ ((1+q)/(1-q))^2) :
    let l := k/2+1
    |entropy M A - entropy H A| ≤ (A.card : ℝ) * (2*q^l/(l*(1-q))) := by
  intro l
  rw [entropy, entropy, log_moment₂ hM, log_moment₂ hH]
  have h := matched_bound hq hu (show 1 ≤ l by unfold l; omega)
    ((modes_card hM A).trans (modes_card hH A).symm)
    (fun y hy => ⟨modes_ge_one hM A y hy, ha y hy⟩)
    (fun y hy => ⟨modes_ge_one hH A y hy, hb y hy⟩)
    (fun j hj => local_powers hM hH he A j (by unfold l at hj; omega))
  rwa [modes_card hM] at h

end GaussianLoops.Tilt
end
#print axioms GaussianLoops.Tilt.local_to_global
