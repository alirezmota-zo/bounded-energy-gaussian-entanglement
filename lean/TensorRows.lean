import AdaptedBasis
import Bridge
import RowEstimate

/-! # Pairing tensor rows under the determinant involution -/
noncomputable section
namespace SpectralGap
open Matrix Finset GaussianLoops.Fluctuation

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable {J : Type} [Fintype J] [DecidableEq J] {a m p k D : ℕ}

abbrev samples (p m : ℕ) := Fin p → OG m
def productG (x : samples p m) := word (List.finRange p) x
def signs (x : samples p m) := ogSign (productG x)
def value (x : samples p m) := score (productG x)

lemma tensor_orth (B : AdaptedBasis m a J) (u v : Fin p → J) :
    ∑ x, wave B.row u x * wave B.row v x = if u = v then 1 else 0 := by
  simp only [wave, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i g => B.row (u i) g * B.row (v i) g)]
  simp_rw [B.orth]
  split
  next h => subst v; simp
  next h =>
    obtain ⟨c,hc⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ c) (ite_eq_right hc)

lemma tensor_sign (x : samples p m) : signs x = ∏ i, ogSign (x i) := by
  have h (l : List (Fin p)) :
      ogSign (word l x) = (l.map (fun i => ogSign (x i))).prod := by
    induction l with
    | nil => simp [word, ogSign]
    | cons i l ih =>
      simp only [word, List.map_cons, List.prod_cons, sign_mul] at ih ⊢
      rw [ih]
  rw [signs, productG, h]
  rw [← List.ofFn_eq_map,List.prod_ofFn]

lemma tensor_twist (B : AdaptedBasis m a J) (u : Fin p → J) (x : samples p m) :
    signs x * wave B.row u x =
    (∏ i, B.sign (u i)) * wave B.row (B.flip ∘ u) x := by
  rw [tensor_sign, wave, wave, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => congrFun (B.signed (u i)) (x i)

lemma sign_cases (x : samples p m) : signs x = 1 ∨ signs x = -1 := by
  unfold signs ogSign
  split <;> simp

lemma value_minus (he : Even m) (x : samples p m) (hx : signs x = -1) :
    0 ≤ value x := by
  let g := productG x
  have hg : g.val.det = -1 := (det_cases g).resolve_left (by
    intro h; change ogSign g = -1 at hx; norm_num [ogSign,h] at hx)
  have h := (fixed_parity (g := g.val) (by rwa [Fintype.card_fin])
    ((Matrix.mem_orthogonalGroup_iff _ _).mp g.property)).2.mp hg
  rw [Nat.odd_iff] at h
  have h' : (11:ℝ)^1 ≤ (11:ℝ)^(fixedDim g.val) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_one] at h'
  exact sub_nonneg.mpr h'

def cap (m : ℕ) := ((11:ℝ)^m + 11)^2

lemma value_plus (he : Even m) (x : samples p m) (hx : signs x = 1) :
    100 ≤ (value x)^2 ∧ (value x)^2 ≤ cap m := by
  let g := productG x
  have hg : g.val.det = 1 := by
    change ogSign g = 1 at hx
    unfold ogSign at hx
    split at hx
    · assumption
    · norm_num at hx
  have h := (fixed_parity (g := g.val) (by rwa [Fintype.card_fin])
    ((Matrix.mem_orthogonalGroup_iff _ _).mp g.property)).1.mp hg
  change 100 ≤ ((11:ℝ)^fixedDim g.val - 11)^2 ∧ _ ≤ _
  constructor
  · by_cases hz : fixedDim g.val = 0
    · norm_num [hz]
    have hj := Nat.even_iff.mp h
    have hi : (11:ℝ)^2 ≤ (11:ℝ)^fixedDim g.val :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  · have hb := rank_fixedDim g.val
    rw [Fintype.card_fin] at hb
    have hi : (11:ℝ)^fixedDim g.val ≤ (11:ℝ)^m :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    change ((11:ℝ)^fixedDim g.val - 11)^2 ≤ ((11:ℝ)^m + 11)^2
    rw [sq_le_sq, abs_of_pos (by positivity : (0:ℝ) < 11^m + 11), abs_le]
    constructor <;> linarith [show (0:ℝ) ≤ 11^fixedDim g.val by positivity]

theorem tensor_rows (hk : 2*(k:ℤ)+2 < a) (hm : 4*a+2 < m)
    (B : AdaptedBasis m a J) (u : Fin D → Fin p → J)
    (hi : Function.Injective u) (hj : ∀ i j, u i ≠ B.flip ∘ u j)
    (good : ∀ i, ∃ c, |B.grade (u i c)| = (a:ℤ)) :
    ∃ (U : Fin D → samples p m → ℝ) (P Q : Matrix (Fin D) (Fin D) ℝ),
      (∀ i j, ∑ x, U i x * U j x = if i = j then 1 else 0) ∧
      (∀ i j, ∑ x, U i x * (signs x * U j x) = 0) ∧
      (∀ i j, P i j = ∑ x, U i x * U j x * value x) ∧
      (∀ i j, Q i j = ∑ x, U i x * (signs x * U j x) * value x) ∧
      (∀ i, (P-Q) i i = 1) ∧
      (∀ i, (∑ j, ((P+Q) i j)^2 ≤ 1321) ∧ (∑ j, ((P-Q) i j)^2 ≤ 1321)) ∧
      (∀ S : Finset (Fin D ⊕ Fin D), S.card ≤ k →
        shearModes (doubleShear (P-Q)) S = shearModes (doubleShear (P+Q)) S) := by
  let w (i : Fin D) := B.flip ∘ u i
  let U (i : Fin D) := wave B.row (u i)
  let W (i : Fin D) := wave B.row (w i)
  let e (i : Fin D) := ∏ c, B.sign (u i c)
  have he (i : Fin D) : (e i)^2 = 1 := by simp [e, ← prod_pow, B.sign_sq]
  have ht (i : Fin D) (x : samples p m) : signs x * U i x = e i * W i x :=
    tensor_twist B (u i) x
  have hw : Function.Injective w := by
    intro i j h
    exact hi (funext fun c => B.flip.injective (congrFun h c))
  have hu (i j) : ∑ x, U i x * U j x = if i = j then 1 else 0 := by
    simp only [U,tensor_orth,hi.eq_iff]
  have hw' (i j) : ∑ x, W i x * W j x = if i = j then 1 else 0 := by
    simp only [W,tensor_orth,hw.eq_iff]
  have huw (i j) : ∑ x, U i x * W j x = 0 :=
    (tensor_orth B (u i) (w j)).trans (ite_eq_right (hj i j))
  let l := List.finRange p
  let P : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j => coeff l score B.row (u i) (u j)
  let Q : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j => e j * coeff l score B.row (u i) (w j)
  have band := adapted_band hm B.grade B.row B.adapted
  have hl := List.nodup_finRange p
  have hc (c : Fin p) : c ∈ l := by simp [l]
  have ha : 0 < a := by omega
  have moments (i : Fin D) :
      P i i = 1 ∧ ∑ x, U i x ^ 2 * value x ^ 2 ≤ 1321 := by
    obtain ⟨c, hs⟩ := good i
    have hn (j : J) : ∑ g, B.row j g ^ 2 = 1 := by
      simp only [sq, B.orth, ite_true]
    exact flat_moments (by omega) l hl c (hc c) B.row (u i) (fun t => hn _)
      ((B.adapted _).flat ha hs (hn _))
  let z := fun i c => B.grade (u i c)
  have hP (i j : Fin D) (h : P i j ≠ 0) (c : Fin p) : |z i c - z j c| ≤ 1 := by
    by_contra! hh
    exact h (lifted_band l hl c (hc c) score B.row (u i) (u j) (band _ _ hh))
  have hQ (i j : Fin D) (h : Q i j ≠ 0) (c : Fin p) : |z i c + z j c| ≤ 1 := by
    by_contra! hh
    have ht' : 1 < |B.grade (u i c) - B.grade (w j c)| := by
      simp only [w, Function.comp_apply, B.flip_grade, sub_neg_eq_add]
      exact hh
    exact h (mul_eq_zero_of_right _ (lifted_band l hl c (hc c) score B.row (u i) (w j) (band _ _ ht')))
  have high (i : Fin D) : ∃ c, 2*(k:ℤ)+2 < |z i c| := by
    obtain ⟨c,h⟩ := good i
    exact ⟨c,hk.trans_eq h.symm⟩
  have rows := band_row_estimate (h := z) U W P Q value e he hu hw' huw
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i => by obtain ⟨c,hh⟩ := high i; exact ⟨c, by omega⟩)
    hP hQ (fun i => (moments i).2)
  refine ⟨U,P,Q,hu,?_,fun _ _ => rfl,?_,?_,fun i => (rows i).2,
    double_local_modes (h := z) high P Q hP hQ⟩
  · intro i j
    simp_rw [ht, mul_left_comm (U i _) (e j), ← mul_sum, huw, mul_zero]
  · intro i j
    change e j * (∑ x, U i x * W j x * value x) = _
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [ht]; ring
  · intro i
    rw [Matrix.sub_apply, (moments i).1, (rows i).1, sub_zero]

end SpectralGap
end
#print axioms SpectralGap.tensor_rows
