import Thermal
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The parity coefficient on a folded cube

Pair the 2m signs. Their half-sums are 1, 0, 0, -1. Minus their product
is -1, 1, 1, -1 respectively. The normalized alternating average is thus
the m-th power of a central difference, evaluated at the origin.
-/
noncomputable section
namespace SpectralGap.Cube

open GaussianLoops.Tilt Finset Set

def T : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f x := (2*f x - f (x+1) - f (x-1))/4
  map_add' f g := by ext x; simp; ring
  map_smul' a f := by ext x; simp; ring

private def U (f : ℝ → ℝ) (x : ℝ) := (f (x-1) - f (x+1))/4
private def X (f : ℝ → ℝ) (x : ℝ) := x * f x

def D : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ
  | 0 => LinearMap.proj 0
  | n+1 => (D n).comp T

theorem D_zero (f : ℝ → ℝ) : D 0 f = f 0 := rfl

theorem D_succ (n : ℕ) (f : ℝ → ℝ) : D (n+1) f = D n (T f) := rfl

theorem D_const {n : ℕ} (hn : 0 < n) (v : ℝ) :
    D n (fun _ => v) = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : T (fun _ => v) = 0 := by ext; simp [T]; ring
  rw [D_succ, this, map_zero]

private lemma first (n : ℕ) (f : ℝ → ℝ) :
    D (n+1) (X f) = (n+1 : ℝ) * D n (U f) := by
  induction n generalizing f with
  | zero =>
    rw [D_succ, D_zero, D_zero]
    simp [T, X, U]
    ring
  | succ n ih =>
    have h : T (X f) = X (T f) + U f := by ext; simp [T, X, U]; ring
    have h' : U (T f) = T (U f) := by
      ext x
      simp [T, U, sub_add_cancel]
      ring
    rw [D_succ, h, map_add, ih, h', ← D_succ, Nat.cast_succ]
    ring

private lemma second (n : ℕ) (f : ℝ → ℝ) :
    D (n+1) (fun x => x^2 * f x) =
      (n+1:ℝ)^2 * D (n+1) f - (n+1:ℝ)*(n+1/2:ℝ) * D n f := by
  have he : (fun x => x^2 * f x) = X (X f) := by ext; simp [X]; ring
  have h₁ : U (X f) = X (U f) + T f - (1/2:ℝ) • f := by
    ext; simp [U,X,T]; ring
  rw [he, first, h₁, map_sub, map_add, map_smul, smul_eq_mul, ← D_succ]
  cases n with
  | zero => simp [D_zero, X]
  | succ n =>
    have h₂ : U (U f) = T (T f) - T f := by
      ext; simp [U,T]; ring
    rw [first, h₂, map_sub, ← D_succ, ← D_succ, ← D_succ, Nat.cast_succ]
    ring

def resolvent (u x : ℝ) := 1 / (1 + u*x^2)

theorem recurrence (n : ℕ) {u : ℝ} (hu : 0 < u) :
    D (n+1) (resolvent u) =
      (u*(n+1:ℝ)*(n+1/2:ℝ)/(1+u*(n+1:ℝ)^2)) * D n (resolvent u) := by
  have he : resolvent u + u • (fun x => x^2 * resolvent u x) = fun _ => 1 := by
    ext x
    simp [resolvent]
    field_simp
  have h := congrArg (D (n+1)) he
  rw [map_add, map_smul, smul_eq_mul, second, D_const (by omega)] at h
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

private theorem resolvent_pos (n : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < D n (resolvent u) := by
  induction n with
  | zero => simp [D_zero,resolvent]
  | succ n ih => rw [recurrence _ hu]; positivity

private lemma coeff_bound {a u : ℝ} (ha : 0 < a) (hu : 1 ≤ u) :
    (a+2)/(8*(a+1)*Real.sqrt (a+1)) ≤
    u*(a+1)*(a+1/2)/(1+u*(a+1)^2) * ((a+1)/(8*a*Real.sqrt a)) := by
  have hpos : 0 < u := by linarith
  have h : (a+1)*Real.sqrt a ≤ (a+1/2)*Real.sqrt (a+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (by positivity)]
    nlinarith
  have hh : a*(a+2)*(1+u*(a+1)^2) ≤ u*(a+1)^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ a*(a+2) by positivity)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg a),
    mul_le_mul_of_nonneg_left h (show 0 ≤ u*(a+1)^3 by positivity)]

private theorem resolvent_bound {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 1 ≤ u) :
    (n+1 : ℝ)/(8*n*Real.sqrt n) ≤ D n (resolvent u) := by
  have hu' : 0 < u := by linarith
  induction n with
  | zero => omega
  | succ n ih =>
    rw [recurrence _ hu']
    by_cases hz : n = 0
    · subst n
      norm_num [D_zero, resolvent]
      field_simp
      linarith
    have ha : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    push_cast
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    exact (coeff_bound ha hu).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))

private theorem D_cont (n : ℕ) {f : ℝ → ℝ → ℝ}
    (hc : ∀ x, Continuous fun t => f t x) :
    Continuous fun t => D n (f t) := by
  induction n generalizing f with
  | zero => exact hc 0
  | succ n ih =>
    exact ih (f := fun t => T (f t)) fun x =>
      ((((continuous_const.mul (hc x)).sub (hc (x+1))).sub (hc (x-1))).div_const _)

private theorem D_deriv (n : ℕ) {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x, HasDerivAt (fun t => f t x) (g x) a) :
    HasDerivAt (fun t => D n (f t)) (D n g) a := by
  induction n generalizing f g with
  | zero => exact hd 0
  | succ n ih =>
    exact ih (f := fun t => T (f t)) (g := T g) fun x =>
      ((((hd x).const_mul 2).fun_sub (hd (x+1))).fun_sub (hd (x-1))).div_const 4

def logCoeff (n : ℕ) (u : ℝ) := D n fun x => Real.log (1+u*x^2)

private lemma logCoeff_deriv {n : ℕ} (_hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (logCoeff n) (D n fun x => x^2/(1+u*x^2)) u := by
  apply D_deriv (f := fun t x => Real.log (1+t*x^2))
  intro x
  simpa using! (((hasDerivAt_id' u).mul_const (x^2)).const_add 1).log
    (by dsimp; positivity)

private lemma logCoeff_deriv_pos {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (logCoeff n) (-(D n (resolvent u))/u) u := by
  have he : (fun x => x^2/(1+u*x^2)) =
      (1/u) • ((fun _ => (1:ℝ)) - resolvent u) := by
    ext x
    simp [resolvent]
    field_simp
    ring
  have h := logCoeff_deriv hn hu.le
  rw [he, map_smul, map_sub, D_const hn, smul_eq_mul] at h
  convert! h using 1
  ring

private theorem logCoeff_anti {n : ℕ} (hn : 0 < n) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    logCoeff n v ≤ logCoeff n u := by
  rcases hv.eq_or_lt with rfl | hv
  · exact le_rfl
  obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_slope (logCoeff n)
    (fun w => -(D n (resolvent w))/w) hv
    (fun _ h => (logCoeff_deriv hn (hu.trans h.1)).continuousAt.continuousWithinAt)
    (fun _ h => logCoeff_deriv_pos hn (hu.trans_lt h.1))
  have hw' := hu.trans_lt hw.1
  have hneg := div_neg_of_neg_of_pos (neg_lt_zero.mpr (resolvent_pos n hw')) hw'
  rw [he, div_lt_iff₀ (sub_pos.mpr hv), zero_mul] at hneg
  exact (sub_neg.mp hneg).le

theorem logCoeff_nonpos {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    logCoeff n u ≤ 0 := by
  have h := logCoeff_anti hn le_rfl hu
  simpa only [logCoeff, zero_mul, add_zero, Real.log_one, D_const hn] using h

theorem logCoeff_bound {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 2 ≤ v) :
    logCoeff n v ≤ -(1 / (16*Real.sqrt n)) := by
  apply (logCoeff_anti hn (by norm_num) hv).trans
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (logCoeff n)
    (fun u => -(D n (resolvent u))/u) (by norm_num : (1:ℝ)<2)
    (fun _ h => (logCoeff_deriv hn (zero_le_one.trans h.1)).continuousAt.continuousWithinAt)
    (fun _ h => logCoeff_deriv_pos hn (zero_lt_one.trans h.1))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu' : 0 < u := by linarith [hu.1]
  have h : D n (resolvent u) / u ≥ 1 / (16*Real.sqrt n) := by
    apply le_trans _ (div_le_div_of_nonneg_right (resolvent_bound hn hu.1.le) hu'.le)
    field_simp
    nlinarith [hu.2]
  rw [neg_div, show (2:ℝ)-1=1 by norm_num, div_one] at he
  linarith [logCoeff_nonpos hn zero_le_one]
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

private def antideriv (n : ℕ) (b t : ℝ) := D n fun x => prim (1 + b*x^2) t

private theorem antideriv_zero (n : ℕ) (b : ℝ) : antideriv n b 0 = 0 := by
  simp only [antideriv, prim, add_zero, sub_zero, sub_self, zero_div]
  exact map_zero (D n)

private theorem antideriv_end {n : ℕ} (hn : 0 < n) (b : ℝ) :
    antideriv n b 1 = D n (fun x => thermal (1 + b*x^2)) := by
  simp only [antideriv, prim_end]
  rw [show (fun x : ℝ => thermal (1+b*x^2) + (Real.log 2 - 1)) =
      (fun x => thermal (1+b*x^2)) + (fun _ => Real.log 2 - 1) by rfl,
    map_add, D_const hn, add_zero]

private theorem antideriv_cont (n : ℕ) (b : ℝ) : Continuous (antideriv n b) :=
  D_cont n (f := fun t x => prim (1+b*x^2) t) fun _ => prim_cont _

private theorem antideriv_diff {n : ℕ} (hn : 0 < n) {b t : ℝ} (hb : 0 < b)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (antideriv n b) (logCoeff n (b/(1-t^2))/2) t := by
  have hp : 0 < 1-t^2 := by nlinarith [ht.1, ht.2]
  have h := D_deriv n (f := fun t x => prim (1+b*x^2) t)
    (g := fun x => Real.log (1+b*x^2-t^2)/2)
    (fun x => prim_diff (le_add_of_nonneg_right (by positivity)) ht)
  have he : (fun x : ℝ => Real.log (1+b*x^2-t^2)/2) = (1/2:ℝ) •
      ((fun _ => Real.log (1-t^2)) + (fun x => Real.log (1+b/(1-t^2)*x^2))) := by
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← Real.log_mul hp.ne' (by positivity),
      show (1-t^2)*(1+b/(1-t^2)*x^2) = 1+b*x^2-t^2 by field_simp; ring]
    ring
  rw [he, map_smul, map_add, D_const hn, zero_add, smul_eq_mul, one_div,
    inv_mul_eq_div] at h
  exact h

/-- A quantitative signed lower bound for the alternating thermal average. -/
theorem cube_lower {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    b / (128 * Real.sqrt n) ≤ -D n (fun x => thermal (1 + b*x^2)) := by
  let a := 1-b/4
  have ha : 0 < a := by unfold a; linarith
  have ha' : a < 1 := by unfold a; linarith
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (antideriv n b)
    (fun t => logCoeff n (b/(1-t^2))/2) ha (antideriv_cont n b).continuousOn
    (fun x hx => antideriv_diff hn hb ⟨hx.1, hx.2.trans ha'⟩)
  have hp : 0 < 1-t^2 := by nlinarith [ht.1, ht.2]
  have hmid : antideriv n b a ≤ 0 := by
    have hh := logCoeff_nonpos hn (div_pos hb hp).le
    rw [antideriv_zero, sub_zero, sub_zero] at he
    have hnonpos := div_nonpos_of_nonpos_of_nonneg hh (by norm_num : (0:ℝ) ≤ 2)
    rw [he, div_le_iff₀ ha, zero_mul] at hnonpos
    exact hnonpos
  obtain ⟨s,hs,he'⟩ := exists_hasDerivAt_eq_slope (antideriv n b)
    (fun s => logCoeff n (b/(1-s^2))/2) ha' (antideriv_cont n b).continuousOn
    (fun x hx => antideriv_diff hn hb ⟨ha.trans hx.1,hx.2⟩)
  have hp' : 0 < 1-s^2 := by nlinarith [hs.1,hs.2]
  have hv : 2 ≤ b/(1-s^2) := by
    rw [le_div_iff₀ hp']
    have hh := hs.1
    unfold a at hh
    nlinarith [sq_nonneg (s-1)]
  have h₁ := logCoeff_bound hn hv
  rw [antideriv_end hn, eq_div_iff (sub_pos.mpr ha').ne'] at he'
  rw [show 1-a=b/4 by unfold a; ring] at he'
  rw [show b/(128*Real.sqrt n) = b/8*(1/(16*Real.sqrt n)) by ring]
  linarith [mul_le_mul_of_nonneg_right h₁ hb.le]


def bit (b : Bool) : ℝ := if b then 1 else -1

def step (p : Bool × Bool) : ℝ := (bit p.1 + bit p.2)/2

def parity (p : Bool × Bool) : ℝ := -(bit p.1 * bit p.2)

theorem pair_average (n : ℕ) (f : ℝ → ℝ) :
    D n f =
    (∑ p : Fin n → Bool × Bool, (∏ i, parity (p i)) * f (∑ i, step (p i))) / 4^n := by
  induction n generalizing f with
  | zero => simp [D_zero]
  | succ n ih =>
    rw [D_succ, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool × Bool)),
      Fintype.sum_prod_type, Finset.sum_comm, pow_succ]
    rw [mul_comm ((4:ℝ)^n) 4, ← div_div, Finset.sum_div _ _ (4:ℝ)]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [Fintype.sum_prod_type]
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ,
      T, Fin.consEquiv, step, parity, bit]
    ring_nf


/-- In dimension 2n the folded-cube coefficient has order at least
n^(-5/2). Here c is the squared-mode ceiling minus one. -/
theorem cube_fourier {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (hcn : c ≤ (n:ℝ)^2) :
    c / (128 * (n:ℝ)^2 * Real.sqrt n) ≤
      |(∑ p : Fin n → Bool × Bool, (∏ i, bit (p i).1 * bit (p i).2) *
        thermal (1 + c/(n:ℝ)^2 * (∑ i, step (p i))^2)) / 4^n| := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := cube_lower hn (div_pos hc (pow_pos hn' 2))
    ((div_le_one (pow_pos hn' 2)).mpr hcn)
  have h' := h.trans (neg_le_abs _)
  rw [pair_average] at h'
  simp only [parity, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, mul_assoc,
    ← Finset.mul_sum, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul] at h'
  rw [show c/(128*(n:ℝ)^2*Real.sqrt n) = c/(n:ℝ)^2/(128*Real.sqrt n) by ring]
  exact h'

end SpectralGap.Cube
#print axioms SpectralGap.Cube.cube_fourier
