import EntropyBound
import SpectralIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A uniform von Neumann entropy estimate from power sums

The scalar primitive subtracts the vacuum contribution before summing.
It is continuous on the closed unit interval even for y = 1. We bound
its derivative only on the open interval, then use the mean value theorem
for the difference and the sum with an explicit majorant.
-/

noncomputable section
namespace GaussianLoops.Tilt
open Polynomial Finset Set

private def logPrim (u : ℝ) := u * Real.log u - u

private lemma logPrim_diff {u : ℝ} (hu : 0 < u) :
    HasDerivAt logPrim (Real.log u) u := by
  simpa [logPrim] using! (Real.hasDerivAt_mul_log hu.ne').fun_sub (hasDerivAt_id' u)

private def prim (y : ℝ) := fun x : ℝ =>
  (logPrim (Real.sqrt y + x) - logPrim (Real.sqrt y - x)) / 2

private lemma prim_cont (y : ℝ) : Continuous (prim y) := by
  have h : Continuous logPrim := Real.continuous_mul_log.sub continuous_id
  exact ((h.comp (continuous_const.add continuous_id)).sub
    (h.comp (continuous_const.sub continuous_id))).div_const _

private lemma prim_diff {y x : ℝ} (hy : 1 ≤ y) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (prim y) (Real.log (y-x^2)/2) x := by
  let s := Real.sqrt y
  have hs : s^2 = y := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by nlinarith [show 0 ≤ s from Real.sqrt_nonneg y]
  have hp : 0 < s + x := by linarith [hx.1]
  have hm : 0 < s - x := by linarith [hx.2]
  have h₁ := (logPrim_diff hp).comp x ((hasDerivAt_id' x).const_add s)
  have h₂ := (logPrim_diff hm).comp x ((hasDerivAt_id' x).const_sub s)
  rw [show y - x^2 = (s + x) * (s - x) by rw [← hs]; ring, Real.log_mul hp.ne' hm.ne']
  simpa [prim, Function.comp_def, s] using! (h₁.sub h₂).div_const 2

private lemma prim_end (y : ℝ) : prim y 1 = thermal y + (Real.log 2 - 1) := by
  have h (u : ℝ) : u/2 * Real.log (u/2) = (u*Real.log u - u*Real.log 2)/2 := by
    by_cases hu : u = 0
    · simp [hu]
    rw [Real.log_div hu (by norm_num)]
    ring
  unfold prim logPrim thermal
  rw [h, h]
  ring

private def adjust (x y : ℝ) := (y - x^2)/(1 - x^2)

private def total (a : Multiset ℝ) := fun x : ℝ =>
  (a.map (fun y => prim y x - prim 1 x)).sum

private theorem total_zero (a : Multiset ℝ) : total a 0 = 0 := by
  simp [total, prim]

private theorem total_end (a : Multiset ℝ) : total a 1 = (a.map thermal).sum := by
  have ht : thermal 1 = 0 := by norm_num [thermal]
  simp [total, prim_end, ht]

private theorem total_cont (a : Multiset ℝ) : Continuous (total a) := by
  unfold total
  induction a using Multiset.induction_on with
  | empty => simp [continuous_const]
  | @cons y a ih =>
    simpa only [Multiset.map_cons, Multiset.sum_cons, Pi.sub_def, Pi.add_def] using
      ((prim_cont y).sub (prim_cont 1)).add ih

private theorem total_diff {a : Multiset ℝ} (ha : ∀ y ∈ a, 1 ≤ y)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (total a) (Real.log (a.map (adjust x)).prod / 2) x := by
  have hd : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hn (y : ℝ) (hy : 1 ≤ y) : 0 < y-x^2 := by linarith
  have hp : ∀ z ∈ a.map (adjust x), z ≠ 0 := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
    exact (div_pos (hn y (ha y hy)) hd).ne'
  rw [Real.log_multiset_prod hp, Multiset.map_map, ← Multiset.sum_map_div]
  clear hp
  unfold total
  induction a using Multiset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @cons y a ih =>
    have hy := ha y (Multiset.mem_cons_self _ _)
    have hy' := (prim_diff hy hx).fun_sub (prim_diff le_rfl hx)
    have hi := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz))
    rw [← sub_div, ← Real.log_div (hn y hy).ne' hd.ne'] at hy'
    simpa only [Multiset.map_cons, Multiset.sum_cons, adjust, Function.comp_def]
      using! hy'.fun_add hi

variable {a b : Multiset ℝ} {d : ℕ} {L x : ℝ}

private theorem adjust_match
    (he : ∀ j < d, (a.map (fun y => y^j)).sum = (b.map (fun y => y^j)).sum)
    (x : ℝ) (j : ℕ) (hj : j < d) :
    ((a.map (adjust x)).map (fun y => y^j)).sum =
      ((b.map (adjust x)).map (fun y => y^j)).sum := by
  let p : ℝ[X] := C ((1-x^2)⁻¹) * (X - C (x^2))
  have hp : (p^j).natDegree < d := by
    have h : p.natDegree ≤ 1 := by
      exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    rw [natDegree_pow]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left j h).trans (by rw [mul_one])) hj
  have hv : (fun y => y^j) ∘ adjust x = fun y => (p^j).eval y := by
    funext y
    simp only [Function.comp_apply, adjust, p, eval_pow, eval_mul, eval_sub, eval_X,
      eval_C, div_eq_mul_inv, mul_comm]
  rw [Multiset.map_map, Multiset.map_map, hv]
  simp only [eval_eq_sum_range' hp, Multiset.sum_map_sum, Multiset.sum_map_mul_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i (Finset.mem_range.mp hi)]

private def rate (L x : ℝ) : ℝ := 1 - Real.sqrt ((1-x)/L)

private theorem rate_bounds (hL : 1 ≤ L) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < rate L x ∧ rate L x < 1 := by
  have h : 0 < L := by linarith
  have hh : 0 < (1-x)/L := div_pos (by linarith [hx.2]) h
  have ht : (1-x)/L < 1 := by rw [div_lt_iff₀ h]; linarith [hx.1]
  unfold rate
  constructor
  · exact sub_pos.mpr ((Real.sqrt_lt_sqrt hh.le ht).trans_eq (by simp))
  · exact sub_lt_self _ (Real.sqrt_pos_of_pos hh)

private theorem adjust_bounds (hL : 1 ≤ L) (hx : x ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ y ∈ a, 1 ≤ y ∧ y ≤ L) :
    ∀ z ∈ a.map (adjust x), 1 ≤ z ∧ z ≤ ((1+rate L x)/(1-rate L x))^2 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨hl,hu⟩ := ha y hy
  have hd : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
  have h : 0 < L := by linarith
  have h' : 0 < 1-x := by linarith [hx.2]
  have hs : (1-rate L x)^2 = (1-x)/L := by
    rw [rate, sub_sub_cancel, Real.sq_sqrt (by positivity)]
  have hp := (rate_bounds hL hx).1
  unfold adjust
  constructor
  · rw [le_div_iff₀ hd]; linarith
  · rw [div_pow, hs, div_le_div_iff₀ hd (by positivity), ← mul_div_assoc, div_le_iff₀ h]
    calc
      _ ≤ L * (1-x) := mul_le_mul_of_nonneg_right (by nlinarith) h'.le
      _ ≤ L * (1-x^2) := mul_le_mul_of_nonneg_left (by nlinarith [hx.1,hx.2]) h.le
      _ ≤ _ := by
        rw [mul_comm L, mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg hd.le h.le) (by nlinarith)

private theorem rate_diff (hL : 1 ≤ L) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (rate L) (1 / (2 * L * (1-rate L x))) x := by
  have h : 0 < L := by linarith
  have hp : 0 < (1-x)/L := div_pos (sub_pos.mpr hx.2) h
  have hs : 0 < Real.sqrt ((1-x)/L) := Real.sqrt_pos_of_pos hp
  have hd := ((((hasDerivAt_id' x).const_sub 1).div_const L).sqrt hp.ne').const_sub 1
  unfold rate
  rw [sub_sub_cancel]
  convert! hd using 1
  field_simp

private def envelope (L n : ℝ) (d : ℕ) (x : ℝ) :=
  (4*n*L/((d : ℝ)*(d+1))) * (rate L x)^(d+1)

private theorem envelope_cont (L n : ℝ) (d : ℕ) : Continuous (envelope L n d) := by
  unfold envelope rate
  fun_prop

private theorem envelope_diff (n : ℝ) (hL : 1 ≤ L) (hd : 1 ≤ d) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (envelope L n d) (n * (2 * (rate L x)^d / (d * (1-rate L x)))) x := by
  have h : 0 < L := by linarith
  have hc : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < 1 - rate L x := sub_pos.mpr (rate_bounds hL hx).2
  have hder := ((rate_diff hL hx).pow (d+1)).const_mul (4*n*L/((d : ℝ)*(d+1)))
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hder
  convert! hder using 1
  field_simp
  ring

private lemma endpoint_compare {F G f g : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hfd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (f x) x)
    (hgd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt G (g x) x)
    (hbound : ∀ x ∈ Ioo (0:ℝ) 1, |f x| ≤ g x) :
    |F 1 - F 0| ≤ G 1 - G 0 := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (fun x => G x - F x) (fun x => g x - f x)
    zero_lt_one (hG.sub hF).continuousOn (fun x hx => (hgd x hx).fun_sub (hfd x hx))
  obtain ⟨y,hy,h'⟩ := exists_hasDerivAt_eq_slope (fun x => G x + F x) (fun x => g x + f x)
    zero_lt_one (hG.add hF).continuousOn (fun x hx => (hgd x hx).fun_add (hfd x hx))
  simp only [sub_zero, div_one] at h h'
  have hu := (abs_le.mp (hbound x hx)).2
  have hl := (abs_le.mp (hbound y hy)).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Equal power sums of orders below d imply a uniform entropy estimate.
The lower endpoint 1 is included, so either list may contain vacuum modes. -/
theorem thermal_matched_bound {L : ℝ} (hL : 1 ≤ L) {d : ℕ} (hd : 1 ≤ d)
    {a b : Multiset ℝ} (hc : a.card = b.card)
    (ha : ∀ y ∈ a, 1 ≤ y ∧ y ≤ L)
    (hb : ∀ y ∈ b, 1 ≤ y ∧ y ≤ L)
    (he : ∀ j < d, (a.map (fun y => y^j)).sum = (b.map (fun y => y^j)).sum) :
    |(a.map thermal).sum - (b.map thermal).sum| ≤
      4 * (a.card : ℝ) * L / ((d : ℝ) * (d+1)) := by
  let f := fun x : ℝ =>
    Real.log (a.map (adjust x)).prod / 2 - Real.log (b.map (adjust x)).prod / 2
  let g := fun x : ℝ => (a.card : ℝ) * (2 * (rate L x)^d / (d * (1-rate L x)))
  have hbound (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : |f x| ≤ g x := by
    obtain ⟨hp,hu⟩ := rate_bounds hL hx
    have h := matched_bound hp hu hd (by simp [hc])
      (adjust_bounds hL hx ha) (adjust_bounds hL hx hb) (adjust_match he x)
    rwa [Multiset.card_map] at h
  have h := endpoint_compare (F := fun x => total a x - total b x)
    ((total_cont a).sub (total_cont b)) (envelope_cont L a.card d)
    (fun _ hx => (total_diff (fun y hy => (ha y hy).1) hx).fun_sub
      (total_diff (fun y hy => (hb y hy).1) hx))
    (fun _ hx => envelope_diff _ hL hd hx) hbound
  simp only [total_zero, total_end, sub_zero] at h
  have h0 : 0 ≤ rate L 0 := by
    have hpos : 0 < L := by linarith
    unfold rate
    rw [sub_zero, sub_nonneg]
    exact (Real.sqrt_le_sqrt (show 1/L ≤ 1 by rw [div_le_iff₀ hpos]; linarith)).trans_eq
      (by simp)
  have h1 : rate L 1 = 1 := by simp [rate]
  have hp : 0 ≤ envelope L a.card d 0 := by
    unfold envelope
    have : 0 < L := by linarith
    positivity
  apply h.trans
  simpa only [envelope, h1, one_pow, mul_one] using
    (sub_le_self (envelope L a.card d 1) hp)

/-- Apply the multiset estimate to any two positive definite precisions
with matching local spectra and a common spectral ceiling on this cut. -/
theorem local_to_global_von {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M H : Matrix ι ι ℝ} (hM : M.PosDef) (hH : H.PosDef)
    {k : ℕ} (he : ∀ B : Finset ι, B.card ≤ k → modes M B = modes H B)
    {L : ℝ} (hL : 1 ≤ L) (A : Finset ι)
    (ha : ∀ y ∈ modes M A, y ≤ L) (hb : ∀ y ∈ modes H A, y ≤ L) :
    let d := k/2+1
    |von M A - von H A| ≤ 4 * (A.card : ℝ) * L / ((d : ℝ) * (d+1)) := by
  intro d
  have h := thermal_matched_bound hL (show 1 ≤ d by unfold d; omega)
    ((modes_card hM A).trans (modes_card hH A).symm)
    (fun y hy => ⟨modes_ge_one hM A y hy, ha y hy⟩)
    (fun y hy => ⟨modes_ge_one hH A y hy, hb y hy⟩)
    (fun j hj => local_powers hM hH he A j (by unfold d at hj; omega))
  rwa [modes_card hM] at h

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.thermal_matched_bound
#print axioms GaussianLoops.Tilt.local_to_global_von
