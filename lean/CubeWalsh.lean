import Cube
import ShearModes

/-!
# Walsh diagonalization of the folded cube

Omit one bit j from the generators, then replace its generator by the
simultaneous flip of all the others. Keeping the redundant bit in the
index type makes two disjoint identical copies. The doubled shear puts
its two copies on opposite sides of the cut.
-/
noncomputable section
namespace SpectralGap.Cube
open Finset Matrix GaussianLoops.Tilt

abbrev V (ι : Type*) := ι → Bool
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def toggle (s : Finset ι) (x : V ι) (i : ι) := if i ∈ s then !(x i) else x i

def flipEquiv (s : Finset ι) : V ι ≃ V ι where
  toFun := toggle s
  invFun := toggle s
  left_inv x := by ext i; simp [toggle]; split <;> simp
  right_inv x := by ext i; simp [toggle]; split <;> simp

def shift (s : Finset ι) : Matrix (V ι) (V ι) ℝ :=
  fun x y => if toggle s x = y then 1 else 0

theorem shift_symm (s : Finset ι) : (shift s).IsSymm := by
  ext x y
  change (if flipEquiv s y = x then (1:ℝ) else 0) = (if toggle s x = y then 1 else 0)
  have h : flipEquiv s y = x ↔ toggle s x = y :=
    ((flipEquiv s).eq_symm_apply).symm.trans eq_comm
  simp only [h]

def W (ι : Type*) [Fintype ι] : Matrix (V ι) (V ι) ℝ :=
  fun x y => ∏ i, if x i then bit (y i) else 1

private theorem walsh :
    ((2:ℝ)^Fintype.card ι)⁻¹ • (W ι)ᵀ * W ι = 1 := by
  rw [Matrix.smul_mul]
  ext a b
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
  let h := fun (i : ι) (x : Bool) =>
    (if x then bit (a i) else 1) * (if x then bit (b i) else 1)
  have he : (∑ x : V ι, (W ι)ᵀ a x * W ι x b) = ∏ i, ∑ z, h i z := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    rw [transpose_apply]
    exact (prod_mul_distrib).symm
  rw [he, smul_eq_mul]
  split
  next h' =>
    subst b
    have hy : ∀ i, ∑ z, h i z = 2 := by
      intro i
      cases hb : a i <;> norm_num [h,hb,bit]
    simp only [hy]
    simp
  next h' =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h'
    have hz : ∑ z, h i z = 0 := by
      cases ha : a i <;> cases hb : b i <;> simp_all [h,bit]
    rw [prod_eq_zero (mem_univ i) hz, mul_zero]

private theorem toggle_phase (s : Finset ι) (a b : V ι) :
    W ι (toggle s a) b = W ι a b * ∏ i ∈ s, bit (b i) := by
  rw [show (∏ i ∈ s, bit (b i)) =
      ∏ i, if i ∈ s then bit (b i) else 1 by rw [← prod_filter]; simp]
  unfold W
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> cases ha : a i <;> cases hb : b i <;>
    simp [toggle,ha,hi,bit]

private theorem shift_mul (s : Finset ι) (a b : V ι) :
    (shift s * W ι) a b = W ι a b * ∏ i ∈ s, bit (b i) := by
  rw [← toggle_phase]
  simp [Matrix.mul_apply, shift]

def edges (j : ι) : Matrix (V ι) (V ι) ℝ := ∑ i ∈ univ.erase j, shift {i}

def fold (j : ι) (t s : ℝ) := t • (edges j + s • shift (univ.erase j))

def eig (j : ι) (t s : ℝ) (p : V ι) :=
  t * ((∑ i ∈ univ.erase j, bit (p i)) + s * ∏ i ∈ univ.erase j, bit (p i))

theorem fold_symm (j : ι) (t s : ℝ) : (fold j t s).IsSymm := by
  unfold Matrix.IsSymm fold edges
  simp only [transpose_smul, transpose_add, transpose_sum, (shift_symm _).eq]

private theorem diagonalize (j : ι) (t s : ℝ) :
    fold j t s * W ι = W ι * diagonal (eig j t s) := by
  unfold fold edges
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.sum_mul]
  ext a b
  rw [mul_diagonal, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp only [shift_mul, prod_singleton, smul_eq_mul, ← Finset.mul_sum, eig]
  ring

theorem folded_modes (j : ι) (t s : ℝ) :
    shearModes (doubleShear (fold j t s)) (leftHalf (V ι)) =
      (univ : Finset (V ι)).val.map (fun p => 1 + eig j t s p ^ 2) := by
  let M := fold j t s
  let U := W ι
  let R := ((2:ℝ)^Fintype.card ι)⁻¹ • (W ι)ᵀ
  let E := diagonal (eig j t s)
  have hl : R * U = 1 := walsh
  have hr : U * R = 1 := mul_eq_one_comm.mp hl
  have he : M * U = U * E := diagonalize j t s
  have hd : (1 + M^2)*U = U*(1+E^2) := by
    rw [add_mul, one_mul, mul_add, mul_one, pow_two, pow_two, Matrix.mul_assoc,
      he, ← Matrix.mul_assoc M, he, Matrix.mul_assoc]
  have hcp : (1 + M^2).charpoly = (1 + E^2).charpoly := by
    calc
      _ = ((1 + M^2)*U*R).charpoly := by rw [Matrix.mul_assoc, hr, mul_one]
      _ = _ := by rw [hd, charpoly_mul_comm, ← Matrix.mul_assoc, hl, one_mul]
  have hdiag : 1+E^2 = diagonal (fun p => 1 + eig j t s p^2) := by
    unfold E
    rw [pow_two, diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b <;> simp [h,pow_two]
  rw [left_half_modes, hcp, hdiag, charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  · exact prod_ne_zero_iff.mpr (fun p _ => Polynomial.X_sub_C_ne_zero _)

private def agree (x c : V ι) (i : ι) : ℤ := if x i = c i then 1 else 0

def height (j : ι) (x c : V ι) : ℤ :=
  ∑ i ∈ univ.erase j, agree x c i - ((Fintype.card ι / 2 : ℕ) : ℤ)

private lemma near_edges (j : ι) (t : ℝ) (x y : V ι)
    (he : (t • edges j) x y ≠ 0) (c : V ι) :
    |height j x c - height j y c| ≤ 1 := by
  rw [Matrix.smul_apply, smul_eq_mul, edges, Matrix.sum_apply] at he
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul he)
  have ht : toggle {i} x = y := by by_contra hh; simp [shift,hh] at hne
  have heq : (∑ a ∈ (univ.erase j).erase i, agree x c a) =
      ∑ a ∈ (univ.erase j).erase i, agree y c a := by
    apply sum_congr rfl
    intro a ha
    simp [agree, ← ht, toggle, (mem_erase.mp ha).1]
  unfold height
  rw [← sum_erase_add _ (agree x c) hi, ← sum_erase_add _ (agree y c) hi, heq]
  unfold agree
  rw [abs_le]; split_ifs <;> omega

private lemma across_shift (j : ι) (t : ℝ) (x y : V ι)
    (he : (t • shift (univ.erase j)) x y ≠ 0) (c : V ι) :
    |height j x c + height j y c| ≤ 1 := by
  have ht : toggle (univ.erase j) x = y := by
    by_contra hh
    simp [shift,hh] at he
  have heq : (∑ i ∈ univ.erase j, agree x c i) + (∑ i ∈ univ.erase j, agree y c i) =
      ∑ _i ∈ univ.erase j, (1:ℤ) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp [← ht, agree, toggle, hi]
    cases x i <;> cases c i <;> simp
  rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ] at heq
  unfold height
  rw [abs_le]
  omega

theorem small_modes {k : ℕ} (j : ι) (t : ℝ)
    (hd : 4*k+8 ≤ Fintype.card ι)
    (s : Finset (V ι ⊕ V ι)) (hs : s.card ≤ k) :
    shearModes (doubleShear (fold j t (-1))) s =
      shearModes (doubleShear (fold j t 1)) s := by
  have hg (x : V ι) : ∃ c, 2*(k : ℤ)+2 < |height j x c| := by
    refine ⟨x, ?_⟩
    simp [height, agree, card_erase_of_mem]
    rw [lt_abs]
    omega
  simpa only [fold, neg_smul, one_smul, ← sub_eq_add_neg, smul_add, smul_sub]
    using double_local_modes (h := height j) hg (t • edges j) (t • shift (univ.erase j))
      (near_edges j t) (across_shift j t) s hs

def signedScore (t : ℝ) (F : ℝ → ℝ) (p : V ι) :=
  (∏ i, bit (p i)) * F (t * ∑ i, bit (p i))

private lemma bit_sq (b : Bool) : bit b ^ 2 = 1 := by cases b <;> norm_num [bit]

private lemma signed_split (j : ι) (t : ℝ) (F : ℝ → ℝ) (p : V ι) :
    F (eig j t 1 p) - F (eig j t (-1) p) =
      signedScore t F p + signedScore t F (flipEquiv {j} p) := by
  let q := flipEquiv {j} p
  have hq : bit (q j) = -bit (p j) := by
    change bit (toggle {j} p j) = _
    cases hp : p j <;> simp [toggle,hp,bit]
  have h₁ : (∏ i ∈ univ.erase j, bit (q i)) = ∏ i ∈ univ.erase j, bit (p i) := by
    apply prod_congr rfl
    intro i hi
    change bit (toggle {j} p i) = _
    simp [toggle, (mem_erase.mp hi).1]
  have h₂ : (∑ i ∈ univ.erase j, bit (q i)) = ∑ i ∈ univ.erase j, bit (p i) := by
    apply sum_congr rfl
    intro i hi
    change bit (toggle {j} p i) = _
    simp [toggle, (mem_erase.mp hi).1]
  have hp : (∏ i ∈ univ.erase j, bit (p i))^2 = 1 := by
    rw [← prod_pow]
    simp [bit_sq]
  have hp' := sq_eq_one_iff.mp hp
  have hj := sq_eq_one_iff.mp (bit_sq (p j))
  change _ = signedScore t F p + signedScore t F q
  unfold signedScore eig
  rw [← prod_erase_mul _ (fun i => bit (p i)) (mem_univ j),
    ← prod_erase_mul _ (fun i => bit (q i)) (mem_univ j),
    ← sum_erase_add _ (fun i => bit (p i)) (mem_univ j),
    ← sum_erase_add _ (fun i => bit (q i)) (mem_univ j), h₁, h₂, hq]
  rcases hp' with h|h <;> rcases hj with ha|ha <;> rw [h,ha] <;> ring_nf

theorem gap_identity (j : ι) (t : ℝ) (H : ℝ → ℝ) :
    ((shearModes (doubleShear (fold j t 1)) (leftHalf (V ι))).map H).sum -
    ((shearModes (doubleShear (fold j t (-1))) (leftHalf (V ι))).map H).sum =
      2 * ∑ p : V ι, signedScore t (fun x => H (1+x^2)) p := by
  rw [folded_modes, folded_modes, Multiset.map_map, Multiset.map_map]
  change (∑ p : V ι, H (1 + eig j t 1 p ^ 2)) -
      (∑ p : V ι, H (1 + eig j t (-1) p ^ 2)) = _
  rw [← Finset.sum_sub_distrib]
  let F := fun x : ℝ => H (1+x^2)
  rw [sum_congr rfl (fun p _ => signed_split j t F p), sum_add_distrib,
    Equiv.sum_comp, two_mul]

def pairs (n : ℕ) : (Fin n → Bool × Bool) ≃ V (Fin n × Bool) where
  toFun p i := if i.2 then (p i.1).1 else (p i.1).2
  invFun q i := (q (i,true), q (i,false))
  left_inv p := by ext <;> rfl
  right_inv q := by ext ⟨i,b⟩; cases b <;> rfl

theorem folded_gap {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (hcn : c ≤ (n:ℝ)^2)
    (j : Fin n × Bool) :
    let t := Real.sqrt c / (2*n)
    let V' := V (Fin n × Bool)
    c / (128 * (n:ℝ)^2 * Real.sqrt n) ≤
      |((shearModes (doubleShear (fold j t 1)) (leftHalf V')).map thermal).sum -
       ((shearModes (doubleShear (fold j t (-1))) (leftHalf V')).map thermal).sum| /
        (2 * (Fintype.card V' : ℝ)) := by
  intro t V'
  rw [gap_identity, ← Equiv.sum_comp (pairs n)]
  change _ ≤ |2 * _| / (2 * (Fintype.card (V (Fin n × Bool)) : ℝ))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_div_mul_left _ _ (by norm_num)]
  have hcard : (Fintype.card (V (Fin n × Bool)) : ℝ) = 4 ^ n := by
    simp [V, pow_mul, mul_comm n]
  rw [hcard, ← abs_of_pos (by positivity : 0 < (4:ℝ)^n), ← abs_div]
  apply (cube_fourier hn hc hcn).trans_eq
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  unfold signedScore
  rw [Fintype.sum_prod_type, Fintype.prod_prod_type]
  simp only [Fintype.sum_bool, Fintype.prod_bool, pairs, Equiv.coe_fn_mk, ↓reduceIte,
    Bool.false_eq_true, step, ← Finset.sum_div]
  unfold t
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hc.le]
  ring_nf

end SpectralGap.Cube
#print axioms SpectralGap.Cube.folded_gap
#print axioms SpectralGap.Cube.small_modes
