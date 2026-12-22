import Spectra

/-!
# Local marginal spectra determine low powers on every cut

An alternating trace of order p is a sum of terms each supported on at
most 2p vertices. A finite-difference argument determines such a function
of the cut from its values on sets of size at most 2p.
-/

noncomputable section
namespace GaussianLoops.Tilt

open Matrix MatrixOrder Finset Unitary
variable {ι : Type*} [DecidableEq ι]

/-- Linear combinations of monomials in the site membership indicators. -/
private inductive Low (d : ℕ) : (Finset ι → ℝ) → Prop
  | atom (T : Finset ι) (c : ℝ) (h : T.card ≤ d) :
      Low d (fun A => if T ⊆ A then c else 0)
  | add {f g : Finset ι → ℝ} (hf : Low d f) (hg : Low d g) :
      Low d (fun A => f A + g A)

variable {d : ℕ} {f g : Finset ι → ℝ}

private theorem low_const (d : ℕ) (c : ℝ) : Low (ι := ι) d (fun _ => c) := by
  simpa using Low.atom (ι := ι) (d := d) ∅ c (by simp)

private theorem low_mul (hf : Low d f) (c : ℝ) : Low d (fun A => c * f A) := by
  induction hf with
  | atom T x h => simpa [mul_ite] using Low.atom T (c*x) h
  | add _ _ ih ig => simpa [mul_add] using Low.add ih ig

private theorem low_ind (hf : Low d f) (i : ι) :
    Low (d+1) (fun A => if i ∈ A then f A else 0) := by
  induction hf with
  | atom T x h =>
    have ht : (insert i T).card ≤ d+1 := (card_insert_le i T).trans (by omega)
    simpa [insert_subset_iff, ite_and] using Low.atom (insert i T) x ht
  | add _ _ ih ig =>
    have he : ∀ (P : Prop) [Decidable P] (a b : ℝ),
        (if P then a+b else 0) = (if P then a else 0) + (if P then b else 0) := by
      intro P _ a b
      split <;> simp
    simpa only [he] using Low.add ih ig

private theorem low_diff (hf : Low (d+1) f) (i : ι) :
    Low d (fun A => f (insert i A) - f (A.erase i)) := by
  induction hf with
  | atom T c h =>
    by_cases hi : i ∈ T
    · have h₁ (A : Finset ι) : T ⊆ insert i A ↔ T.erase i ⊆ A := by
        simp only [Finset.subset_iff, mem_erase, mem_insert]
        grind
      have h₂ (A : Finset ι) : ¬T ⊆ A.erase i := fun hh => (notMem_erase _ _) (hh hi)
      have hc := card_erase_add_one hi
      simpa [h₁, h₂] using Low.atom (T.erase i) c (by omega : (T.erase i).card ≤ d)
    · have he (A : Finset ι) : T ⊆ insert i A ↔ T ⊆ A.erase i := by
        simp only [Finset.subset_iff, mem_erase, mem_insert]
        grind
      simpa [he] using low_const (ι := ι) d 0
  | add _ _ ih ig => simpa only [add_sub_add_comm] using Low.add ih ig

private theorem low_ext (hf : Low d f) (hg : Low d g)
    (he : ∀ A, A.card ≤ d → f A = g A) (A : Finset ι) : f A = g A := by
  induction d generalizing f g A with
  | zero =>
    have aux {u : Finset ι → ℝ} (hu : Low 0 u) (B : Finset ι) : u B = u ∅ := by
      induction hu with
      | atom T c h => simp [show T = ∅ by simpa using h]
      | add _ _ ih ig => simp only [ih, ig]
    rw [aux hf, aux hg, he ∅ (by simp)]
  | succ d ih =>
    have hΔ (i : ι) (B : Finset ι) :
        f (insert i B) - f (B.erase i) = g (insert i B) - g (B.erase i) := by
      apply ih (low_diff hf i) (low_diff hg i) _ B
      intro C hc
      rw [he _ ((card_insert_le i C).trans (by omega)),
        he (C.erase i) (card_erase_le.trans (by omega))]
    induction A using Finset.induction_on with
    | empty => exact he ∅ (by simp)
    | @insert i B hi ihB =>
      have h := hΔ i B
      rw [erase_eq_of_notMem hi, ihB] at h
      exact sub_left_inj.mp h

variable [Fintype ι]

private theorem low_sum (u : ι → Finset ι → ℝ) (hu : ∀ i, Low d (u i)) :
    Low (d+1) (fun A => ∑ i ∈ A, u i A) := by
  have aux (T : Finset ι) : Low (d+1) (fun A => ∑ i ∈ T, if i ∈ A then u i A else 0) := by
    induction T using Finset.induction_on with
    | empty => simpa using low_const (ι := ι) (d+1) 0
    | @insert i T hi ih => simpa only [sum_insert hi] using Low.add (low_ind (hu i) i) ih
  simpa only [← sum_filter, filter_mem_eq_inter, univ_inter] using aux univ

/-- Alternating walk with two specified endpoints, all internal sites in A. -/
private def walk (K : Matrix ι ι ℝ) : ℕ → ι → ι → Finset ι → ℝ
  | 0, i, j, _ => K⁻¹ i j
  | p+1, i, j, A => ∑ l ∈ A, ∑ u ∈ A, (K⁻¹ i l * K l u) * walk K p u j A

private theorem low_walk (K : Matrix ι ι ℝ) (p : ℕ) (i j : ι) :
    Low (2*p) (walk K p i j) := by
  induction p generalizing i with
  | zero => exact low_const _ _
  | succ p ih =>
    rw [show 2*(p+1) = 2*p+1+1 by omega]
    exact low_sum _ (fun l => low_sum _ (fun u => low_mul (ih u) (K⁻¹ i l * K l u)))

private theorem walk_eq (K : Matrix ι ι ℝ) (A : Finset ι) (p : ℕ) (i j : ↥A) :
    ((modeMatrix K A)^p * (K⁻¹).submatrix (Subtype.val : ↥A → ι) (Subtype.val : ↥A → ι)) i j =
      walk K p i j A := by
  induction p generalizing i with
  | zero => simp [walk]
  | succ p ih =>
    rw [pow_succ', Matrix.mul_assoc, walk]
    change (((K⁻¹).submatrix (Subtype.val : ↥A → ι) (Subtype.val : ↥A → ι) *
        K.submatrix (Subtype.val : ↥A → ι) (Subtype.val : ↥A → ι)) *
      ((modeMatrix K A)^p * (K⁻¹).submatrix (Subtype.val : ↥A → ι) (Subtype.val : ↥A → ι))) i j = _
    rw [Matrix.mul_assoc, Matrix.mul_apply,
      A.sum_subtype (p := fun l => l ∈ A) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro l _
    rw [Matrix.mul_apply, Finset.mul_sum,
      A.sum_subtype (p := fun u => u ∈ A) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro u _
    rw [ih, submatrix_apply, submatrix_apply, mul_assoc]

private theorem low_trace (K : Matrix ι ι ℝ) (p : ℕ) :
    Low (2*(p+1)) (fun A => ((modeMatrix K A)^(p+1)).trace) := by
  have he (A : Finset ι) : ((modeMatrix K A)^(p+1)).trace =
      ∑ i ∈ A, ∑ j ∈ A, K j i * walk K p i j A := by
    rw [pow_succ, Matrix.trace, A.sum_subtype (p := fun i => i ∈ A) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro i _
    rw [diag_apply]
    change ((modeMatrix K A)^p *
      ((K⁻¹).submatrix (Subtype.val : ↥A → ι) (Subtype.val : ↥A → ι) *
        K.submatrix (Subtype.val : ↥A → ι) (Subtype.val : ↥A → ι))) i i = _
    rw [← Matrix.mul_assoc, Matrix.mul_apply,
      A.sum_subtype (p := fun j => j ∈ A) (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro j _
    rw [walk_eq, submatrix_apply, mul_comm]
  simp only [he, show 2*(p+1) = 2*p+1+1 by omega]
  exact low_sum _ (fun i => low_sum _ (fun j => low_mul (low_walk K p i j) (K j i)))

private theorem trace_swap (M N : Matrix ι ι ℝ) (p : ℕ) :
    ((M*N)^p).trace = ((N*M)^p).trace := by
  cases p with
  | zero => simp
  | succ p =>
    rw [pow_succ, ← Matrix.mul_assoc, mul_pow_mul, trace_mul_cycle, ← pow_succ']

private theorem trace_hermitian {P : Matrix ι ι ℝ} (h : P.IsHermitian) (p : ℕ) :
    trace (P ^ p) = ∑ i, h.eigenvalues i ^ p := by
  have he : P = conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal h.eigenvalues) := by
    simpa using h.spectral_theorem
  conv_lhs => rw [he, ← map_pow, diagonal_pow, conjStarAlgAut_apply, trace_mul_cycle,
    coe_star_mul_self, one_mul, trace_diagonal]
  simp

private theorem trace_spectral {M N : Matrix ι ι ℝ} (hm : M.PosDef) (hn : N.PosDef)
    (p : ℕ) :
    ((M*N)^p).trace = ((M*N).charpoly.roots.map (fun y => y^p)).sum := by
  obtain ⟨B, hB, hM⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hm.isStrictlyPositive
  have hpos : (B * N * star B).PosDef := hB.posDef_star_right_conjugate_iff.mpr hn
  rw [hM, Matrix.mul_assoc, charpoly_mul_comm, trace_swap, trace_hermitian hpos.isHermitian,
    hpos.isHermitian.roots_charpoly_eq_eigenvalues]
  simp

theorem local_powers {K H : Matrix ι ι ℝ} (hk : K.PosDef) (hh : H.PosDef)
    {k : ℕ} (he : ∀ B : Finset ι, B.card ≤ k → modes K B = modes H B)
    (A : Finset ι) (p : ℕ) (hp : 2*p ≤ k) :
    ((modes K A).map (fun y => y^p)).sum = ((modes H A).map (fun y => y^p)).sum := by
  have ht {M : Matrix ι ι ℝ} (hm : M.PosDef) (B : Finset ι) :
      ((modeMatrix M B)^p).trace = ((modes M B).map (fun y => y^p)).sum :=
    trace_spectral (hm.inv.submatrix Subtype.val_injective) (hm.submatrix Subtype.val_injective) p
  rw [← ht hk, ← ht hh]
  cases p with
  | zero => simp
  | succ p =>
    apply low_ext (low_trace K p) (low_trace H p) _ A
    intro B hb
    rw [ht hk, ht hh, he B (hb.trans hp)]

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.local_powers
