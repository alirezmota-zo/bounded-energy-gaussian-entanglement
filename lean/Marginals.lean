import Links
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Recovering the interaction from small marginal spectra

We use squared normal modes and the Gaussian formulas for the second and third
moments. This argument needs only real positive definiteness. The sign and
diagonal assumptions enter when recovering the original matrix.
-/

noncomputable section
namespace GaussianLoops
open Matrix MatrixOrder Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first block is taken after inversion of the full matrix. -/
def modeMatrix (K : Matrix ι ι ℝ) (A : Finset ι) : Matrix ↥A ↥A ℝ :=
  (K⁻¹).submatrix Subtype.val Subtype.val * K.submatrix Subtype.val Subtype.val

/-- Squared normal modes, counting multiplicity. -/
def modes (K : Matrix ι ι ℝ) (A : Finset ι) : Multiset ℝ :=
  (modeMatrix K A).charpoly.roots

def moment₂ (K : Matrix ι ι ℝ) (A : Finset ι) : ℝ :=
  ((modes K A).map (fun y => 1 / Real.sqrt y)).prod

def moment₃ (K : Matrix ι ι ℝ) (A : Finset ι) : ℝ :=
  ((modes K A).map (fun y => 4 / (1 + 3*y))).prod

def excess (K : Matrix ι ι ℝ) (A : Finset ι) : ℝ :=
  ((modes K A).map (fun y => y - 1)).sum

variable {K : Matrix ι ι ℝ}

/-- Cycling factors replaces a nonsymmetric product of positive definite
matrices by a positive definite matrix with the same characteristic polynomial. -/
private theorem spectrum_pos {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M N : Matrix κ κ ℝ} (hm : M.PosDef) (hn : N.PosDef) :
    (M*N).charpoly.Splits ∧ ∀ x ∈ (M*N).charpoly.roots, 0 < x := by
  obtain ⟨B, hB, hM⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hm.isStrictlyPositive
  have hpos : (B * N * star B).PosDef := hB.posDef_star_right_conjugate_iff.mpr hn
  rw [hM, Matrix.mul_assoc, charpoly_mul_comm]
  refine ⟨hpos.isHermitian.splits_charpoly, ?_⟩
  rw [hpos.isHermitian.roots_charpoly_eq_eigenvalues]
  intro x hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
  simpa using hpos.eigenvalues_pos i

theorem modes_spec (hk : K.PosDef) (A : Finset ι) :
    (modeMatrix K A).charpoly.Splits ∧ ∀ x ∈ modes K A, 0 < x :=
  spectrum_pos (hk.inv.submatrix Subtype.val_injective) (hk.submatrix Subtype.val_injective)

theorem modes_card (hk : K.PosDef) (A : Finset ι) : (modes K A).card = A.card := by
  rw [modes, ← (modes_spec hk A).1.natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  simp

theorem excess_trace (hk : K.PosDef) (A : Finset ι) :
    excess K A = (modeMatrix K A).trace - A.card := by
  rw [trace_eq_sum_roots_charpoly_of_splits (modes_spec hk A).1]
  change ((modes K A).map (fun y => id y - (1 : ℝ))).sum =
    (modes K A).sum - A.card
  rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, modes_card hk]
  simp

private theorem trace_block (K : Matrix ι ι ℝ) (A : Finset ι) :
    (modeMatrix K A).trace = ∑ i ∈ A, ∑ j ∈ A, K⁻¹ i j * K j i := by
  simp only [modeMatrix, Matrix.trace, diag_apply, mul_apply, submatrix_apply]
  rw [A.sum_subtype (p := fun i => i ∈ A) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  exact (A.sum_subtype (p := fun j => j ∈ A) (fun _ => Iff.rfl)
    (fun j => K⁻¹ i j * K j i)).symm

/-- The sum of the excess squared modes is the graph cut of the interaction. -/
theorem excess_cut (hk : K.PosDef) (A : Finset ι) :
    excess K A = ∑ i ∈ A, ∑ j ∈ Aᶜ, interaction K i j := by
  rw [excess_trace hk, trace_block, show (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) by simp,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have h : ∑ j ∈ A, K⁻¹ i j * K j i + ∑ j ∈ Aᶜ, K⁻¹ i j * K j i = 1 := by
    rw [sum_add_sum_compl]
    change (K⁻¹ * K) i i = 1
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk.det_pos.ne'), one_apply_eq]
  rw [show (∑ j ∈ A, K⁻¹ i j * K j i) - 1 = -(∑ j ∈ Aᶜ, K⁻¹ i j * K j i)
    by linarith, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  have hij : i ≠ j := fun he => mem_compl.mp hj (he ▸ hi)
  have he : K j i = K i j := by simpa using hk.isHermitian.apply i j
  rw [interaction, ite_eq_right hij, he]
  ring

theorem interaction_polarization (hk : K.PosDef) {i j : ι} (hij : i ≠ j) :
    interaction K i j = (excess K {i} + excess K {j} - excess K {i,j}) / 2 := by
  have he : K j i = K i j := by simpa using hk.isHermitian.apply i j
  have hg : K⁻¹ j i = K⁻¹ i j := by simpa using hk.inv.isHermitian.apply i j
  simp [excess_trace hk, trace_block, interaction, hij, he, hg]
  ring

/-- The one-site second moment gives its only squared mode. -/
theorem singleton_trace (hk : K.PosDef) (i : ι) :
    (modeMatrix K {i}).trace = 1 / moment₂ K {i} ^ 2 := by
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp
    (show (modes K {i}).card = 1 by rw [modes_card hk, card_singleton])
  have hp := (modes_spec hk {i}).2 x (by simp [hx])
  rw [trace_eq_sum_roots_charpoly_of_splits (modes_spec hk {i}).1]
  change (modes K {i}).sum = _
  simp [moment₂, hx, Real.sq_sqrt hp.le]

/-- The two moments recover the trace on a two-site block without ordering its modes. -/
theorem pair_trace (hk : K.PosDef) {i j : ι} (hij : i ≠ j) :
    (modeMatrix K {i,j}).trace =
      (16 / moment₃ K {i,j} - 1 - 9 / moment₂ K {i,j} ^ 2) / 3 := by
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp
    (show (modes K {i,j}).card = 2 by simp [modes_card hk, hij])
  have hx := (modes_spec hk {i,j}).2 x (by simp [hxy])
  have hy := (modes_spec hk {i,j}).2 y (by simp [hxy])
  rw [trace_eq_sum_roots_charpoly_of_splits (modes_spec hk {i,j}).1]
  change (modes K {i,j}).sum = _
  simp [moment₂, moment₃, hxy, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  field_simp
  ring

/-- Data extracted solely from the one- and two-site measurements. -/
def observed (K : Matrix ι ι ℝ) : Matrix ι ι ℝ := fun i j =>
  if i = j then 0 else
    (1 / moment₂ K {i} ^ 2 + 1 / moment₂ K {j} ^ 2 -
      (16 / moment₃ K {i,j} - 1 - 9 / moment₂ K {i,j} ^ 2) / 3) / 2

theorem observed_eq_interaction (hk : K.PosDef) : observed K = interaction K := by
  ext i j
  by_cases h : i = j
  · simp [observed, interaction, h]
  rw [observed, ite_eq_right h, interaction_polarization hk h, excess_trace hk,
    excess_trace hk, excess_trace hk, singleton_trace hk, singleton_trace hk,
    pair_trace hk h]
  simp [h]
  ring

/-- Identical second moments on singletons and pairs and identical third moments
on pairs force equality of all the interactions. -/
theorem observed_injective_data {L : Matrix ι ι ℝ} (hk : K.PosDef) (hl : L.PosDef)
    (h₁ : ∀ i, moment₂ K {i} = moment₂ L {i})
    (h₂ : ∀ i j, i ≠ j → moment₂ K {i,j} = moment₂ L {i,j})
    (h₃ : ∀ i j, i ≠ j → moment₃ K {i,j} = moment₃ L {i,j}) :
    interaction K = interaction L := by
  rw [← observed_eq_interaction hk, ← observed_eq_interaction hl]
  ext i j
  by_cases h : i = j
  · simp [observed, h]
  simp [observed, h, h₁, h₂ i j h, h₃ i j h]

end GaussianLoops
end

#print axioms GaussianLoops.excess_cut
#print axioms GaussianLoops.interaction_polarization
#print axioms GaussianLoops.singleton_trace
#print axioms GaussianLoops.pair_trace
#print axioms GaussianLoops.observed_eq_interaction
#print axioms GaussianLoops.observed_injective_data
