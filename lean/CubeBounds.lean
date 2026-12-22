import CubeWalsh
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Uniform squared-mode ceiling on arbitrary cuts of the folded cube -/

noncomputable section
namespace SpectralGap.Cube
open Finset Matrix GaussianLoops.Tilt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem cross_square {B : Matrix ι ι ℝ} (hB : B.IsSymm) (s : Finset ι) :
    let X := B.submatrix (Subtype.val : ↥s → ι) (Subtype.val : ↥(sᶜ) → ι)
    shearMode B s = 1 + X * Xᴴ := by
  intro X
  unfold shearMode
  rw [add_sub_assoc]
  congr 1
  ext i j
  rw [pow_two, pow_two, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.mul_apply, Matrix.mul_apply, ← s.sum_add_sum_compl, add_comm]
  simp only [X, submatrix_apply, conjTranspose_apply, star_trivial]
  rw [s.sum_subtype (p := fun i => i ∈ s) (fun _ => Iff.rfl),
    (sᶜ).sum_subtype (p := fun i => i ∈ sᶜ) (fun _ => Iff.rfl), add_sub_cancel_right]
  exact sum_congr rfl fun k _ => by rw [hB.apply _ j.val]

omit [DecidableEq ι] in
private theorem sub_bound {B : Matrix ι ι ℝ} {r : ℝ}
    (h : ∀ i, ∑ j, |B i j| ≤ r)
    (s : Finset ι) (i : ι) :
    ∑ j : ↥s, |B i j.val| ≤ r := by
  rw [← s.sum_subtype (p := fun j => j ∈ s) (fun _ => Iff.rfl) (fun j => |B i j|)]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _) (h i)

private lemma abs_row {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (i : α)
    (v : β → ℝ) {a r : ℝ} (ha : 0 ≤ a) (hv : ∀ j, |v j| ≤ a)
    (hr : ∑ j, |M i j| ≤ r) :
    |(M *ᵥ v) i| ≤ r * a := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hr ha)
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact hv j

/-- Any real symmetric shear with absolute row sums bounded by r has
all its squared symplectic modes in [1,1+r²] on every subsystem. -/
theorem shear_bounds {B : Matrix ι ι ℝ} (hB : B.IsSymm) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ∑ j, |B i j| ≤ r) (s : Finset ι) {y : ℝ}
    (hy : y ∈ shearModes B s) : 1 ≤ y ∧ y ≤ 1+r^2 := by
  let X := B.submatrix (Subtype.val : ↥s → ι) (Subtype.val : ↥(sᶜ) → ι)
  have he : Module.End.HasEigenvalue ((shearMode B s).toLin') y := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact Polynomial.isRoot_of_mem_roots hy
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have hv' : v ≠ 0 := hv.2
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv'
  change v j ≠ 0 at hj
  have heq : (X * Xᴴ) *ᵥ v = (y-1) • v := by
    have e := hv.apply_eq_smul
    rw [Matrix.toLin'_apply, cross_square hB, Matrix.add_mulVec, Matrix.one_mulVec] at e
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
    exact e
  constructor
  · have hq := (posSemidef_self_mul_conjTranspose X).dotProduct_mulVec_nonneg v
    rw [heq, dotProduct_smul, smul_eq_mul, star_trivial] at hq
    have hp : 0 < v ⬝ᵥ v := by
      exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨j,mem_univ _,mul_self_pos.mpr hj⟩
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hq hp)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |v i|) ⟨j,mem_univ _⟩
  have hp : 0 < |v i| := (abs_pos.mpr hj).trans_le (hi j (mem_univ _))
  have hb (k : ↥(sᶜ)) : |(Xᴴ *ᵥ v) k| ≤ r*|v i| := by
    apply abs_row _ _ _ hp.le (fun x => hi x (mem_univ _))
    simp only [X, conjTranspose_apply, submatrix_apply, star_trivial]
    simpa only [hB.apply k.val] using sub_bound h s k.val
  have hxx := abs_row X i (Xᴴ *ᵥ v) (mul_nonneg hr hp.le) hb (sub_bound h (sᶜ) i.val)
  rw [mulVec_mulVec, heq, Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_assoc] at hxx
  have := (le_abs_self (y-1)).trans (le_of_mul_le_mul_right hxx hp)
  nlinarith

private theorem shift_norm (s : Finset ι) (i : V ι) : ∑ j, |shift s i j| = 1 := by
  simp [shift, apply_ite abs]

private theorem edge_norm (j : ι) (x : V ι) : ∑ y, |edges j x y| ≤
    ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  unfold edges
  simp only [Matrix.sum_apply]
  apply le_trans (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  rw [sum_comm]
  simp [shift_norm, card_erase_of_mem]

theorem fold_norm (j : ι) {t s : ℝ} (ht : 0 ≤ t) (hs : |s| = 1)
    (x : V ι) : ∑ y, |fold j t s x y| ≤ t * Fintype.card ι := by
  simp only [fold, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
    Matrix.add_apply, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ ht
  apply le_trans (sum_le_sum fun _ _ => abs_add_le _ _)
  simp only [sum_add_distrib, abs_mul, hs, one_mul, shift_norm]
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have e := edge_norm j x
  rw [Nat.cast_sub hcard, Nat.cast_one] at e
  linarith

theorem cube_bounds {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (j : Fin n × Bool) {s : ℝ} (hs : |s| = 1)
    (A : Finset (V (Fin n × Bool) ⊕ V (Fin n × Bool))) {y : ℝ}
    (hy : y ∈ shearModes (doubleShear (fold j (Real.sqrt c / (2*n)) s)) A) :
    1 ≤ y ∧ y ≤ 1 + c := by
  suffices h : 1 ≤ y ∧ y ≤ 1 + Real.sqrt c ^ 2 by rwa [Real.sq_sqrt hc.le] at h
  refine shear_bounds (doubleShear_symm (fold_symm j _ s)) (Real.sqrt_nonneg c) ?_ A hy
  have h (x : V (Fin n × Bool)) :
      ∑ y, |fold j (Real.sqrt c / (2*n)) s x y| ≤ Real.sqrt c := by
    apply (fold_norm j (by positivity) hs x).trans_eq
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  intro i
  cases i with
  | inl x => simpa [doubleShear, Fintype.sum_sum_type] using h x
  | inr x => simpa [doubleShear, Fintype.sum_sum_type] using h x

/-- Simultaneous finite-matrix statement for the two signed constructions.
The local and uniform bounds concern all cuts of the respective sizes.
The entropy difference concerns the designated first half. -/
theorem folded_witness {k n : ℕ} (hn : 2*k+4 ≤ n)
    {c : ℝ} (hc : 0 < c) (hcn : c ≤ (n:ℝ)^2) :
    let I := V (Fin n × Bool)
    let A := leftHalf I
    ∃ B H : Matrix (I ⊕ I) (I ⊕ I) ℝ, B.IsSymm ∧ H.IsSymm ∧
      (∀ S, S.card ≤ k → shearModes B S = shearModes H S) ∧
      (∀ S y, y ∈ shearModes B S ∨ y ∈ shearModes H S → 1 ≤ y ∧ y ≤ 1+c) ∧
      c / (128 * (n:ℝ)^2 * Real.sqrt n) ≤
        |((shearModes B A).map thermal).sum - ((shearModes H A).map thermal).sum| /
          (Fintype.card (I ⊕ I) : ℝ) := by
  intro I A
  have hn' : 0 < n := by omega
  let j : Fin n × Bool := (⟨0, hn'⟩, false)
  let t := Real.sqrt c / (2*n)
  refine ⟨doubleShear (fold j t 1), doubleShear (fold j t (-1)),
    doubleShear_symm (fold_symm _ _ _), doubleShear_symm (fold_symm _ _ _), ?_, ?_, ?_⟩
  · intro S hS
    exact (small_modes j t (by simp; omega) S hS).symm
  · intro S y hy
    rcases hy with h|h
    · exact cube_bounds hn' hc j (by norm_num : |(1:ℝ)| = 1) _ h
    · exact cube_bounds hn' hc j (by norm_num : |(-1:ℝ)| = 1) _ h
  · rw [Fintype.card_sum, Nat.cast_add, ← two_mul]
    exact folded_gap hn' hc hcn j

end SpectralGap.Cube

#print axioms SpectralGap.Cube.folded_witness
