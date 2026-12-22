import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# The parity of the fixed space of an orthogonal transformation

A rank factorization of the difference from the identity and the rectangular
determinant identity give the sign of the determinant over any field.
-/

noncomputable section
namespace GaussianLoops.Fluctuation
open Matrix Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]

private theorem rank_factors (N : Matrix ι ι F) :
    ∃ (B : Matrix ι (Fin N.rank) F) (C : Matrix (Fin N.rank) ι F)
      (A : Matrix (Fin N.rank) ι F) (R : Matrix ι (Fin N.rank) F),
      B * C = N ∧ A * B = 1 ∧ C * R = 1 := by
  unfold Matrix.rank
  let f := N.mulVecLin
  let e := (Module.finBasis F (LinearMap.range f)).equivFun
  let b := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let c := e.toLinearMap.comp f.rangeRestrict
  have hb : Function.Injective b := Subtype.val_injective.comp e.symm.injective
  have hc : Function.Surjective c := by
    intro y
    obtain ⟨x, hx⟩ := (e.symm y).property
    refine ⟨x, ?_⟩
    exact (show e (f.rangeRestrict x) = y by
      rw [show f.rangeRestrict x = e.symm y from Subtype.ext hx, e.apply_symm_apply])
  have he : b.comp c = Matrix.toLin' N := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = _
    rw [e.symm_apply_apply]
    rfl
  obtain ⟨a, ha⟩ := b.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hb)
  obtain ⟨r, hr⟩ := c.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hc)
  refine ⟨LinearMap.toMatrix' b, LinearMap.toMatrix' c, LinearMap.toMatrix' a,
    LinearMap.toMatrix' r, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, he, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, ha, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hr, LinearMap.toMatrix'_id]

/-- The rank of the difference from the identity detects the determinant. -/
theorem det_rank_parity (g : Matrix ι ι F) (hg : g * gᵀ = 1) :
    g.det = (-1 : F) ^ (g - 1).rank := by
  obtain ⟨B, C, A, R, hbc, hab, hcr⟩ := rank_factors (g - 1)
  have hn : g * (B * C)ᵀ = -(B * C) := by
    rw [hbc, transpose_sub, transpose_one, Matrix.mul_sub, hg, Matrix.mul_one, neg_sub]
  have hc : C = -(A * g * Cᵀ) * Bᵀ := by
    have h := congrArg (fun X => A * X) hn
    rw [transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_neg,
      ← Matrix.mul_assoc, hab, Matrix.one_mul] at h
    rw [Matrix.neg_mul, h, neg_neg]
  let D := -(A * g * Cᵀ)
  have hd : D * (Bᵀ * R) = 1 := by rw [← Matrix.mul_assoc, ← hc, hcr]
  have hdt := Matrix.det_ne_zero_of_right_inverse hd
  have ge : 1 + B*C = g := by rw [hbc, add_sub_cancel]
  have hgb : g * B = B * (1 + C*B) := by
    calc
      _ = (1 + B*C) * B := by rw [ge]
      _ = _ := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have hrel : (1 + C * B) * Dᵀ = -D := by
    calc
      _ = A * (g * B) * Dᵀ := by
        rw [hgb, ← Matrix.mul_assoc, hab, Matrix.one_mul]
      _ = A * (g * Cᵀ) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, show B * Dᵀ = Cᵀ by
          have ht := congrArg Matrix.transpose hc
          rw [transpose_mul, transpose_transpose] at ht
          exact ht.symm]
      _ = _ := by rw [← Matrix.mul_assoc]; simp [D]
  have h := congrArg Matrix.det hrel
  rw [det_mul, det_transpose, det_neg D, Fintype.card_fin] at h
  have h' := mul_right_cancel₀ hdt h
  exact (congrArg Matrix.det ge).symm.trans ((det_one_add_mul_comm B C).trans h')

/-- Dimension of the fixed subspace, including the zero transformation of the empty space. -/
def fixedDim (g : Matrix ι ι F) : ℕ :=
  Module.finrank F (LinearMap.ker (g - 1).mulVecLin)

theorem rank_fixedDim (g : Matrix ι ι F) :
    (g - 1).rank + fixedDim g = Fintype.card ι := by
  exact (LinearMap.finrank_range_add_finrank_ker (g - 1).mulVecLin).trans
    (Module.finrank_pi F)

theorem det_fixedDim {g : Matrix ι ι F} (he : Even (Fintype.card ι)) (hg : g * gᵀ = 1) :
    g.det = (-1 : F) ^ fixedDim g := by
  rw [det_rank_parity g hg]
  rw [← rank_fixedDim g, Nat.even_add] at he
  by_cases h : Even (fixedDim g)
  · rw [(he.mpr h).neg_one_pow, h.neg_one_pow]
  · rw [(Nat.not_even_iff_odd.mp (mt he.mp h)).neg_one_pow,
      (Nat.not_even_iff_odd.mp h).neg_one_pow]

theorem fixed_count [Fintype F] [DecidableEq F] (g : Matrix ι ι F) :
    Fintype.card {v : ι → F // g *ᵥ v = v} = Fintype.card F ^ fixedDim g := by
  classical
  let T := LinearMap.ker (g - 1).mulVecLin
  have h (v : ι → F) : g *ᵥ v = v ↔ v ∈ T := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight h)).trans
    (Module.card_eq_pow_finrank (K := F) (V := T))

local instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Fixed vectors over the eleven-element field, counted directly. -/
theorem fixed_count_eleven (g : Matrix ι ι (ZMod 11)) :
    Fintype.card {v : ι → ZMod 11 // g *ᵥ v = v} = 11 ^ fixedDim g := by
  rw [fixed_count, ZMod.card]

theorem fixed_parity {g : Matrix ι ι (ZMod 11)}
    (he : Even (Fintype.card ι)) (hg : g * gᵀ = 1) :
    (g.det = 1 ↔ Even (fixedDim g)) ∧ (g.det = -1 ↔ Odd (fixedDim g)) := by
  rw [det_fixedDim he hg]
  have hne : (1 : ZMod 11) ≠ -1 := by decide
  rw [← Nat.not_even_iff_odd]
  by_cases h : Even (fixedDim g)
  · simp [h.neg_one_pow, h, hne]
  · simp [(Nat.not_even_iff_odd.mp h).neg_one_pow, h, Ne.symm hne]

end GaussianLoops.Fluctuation
end

#print axioms GaussianLoops.Fluctuation.det_rank_parity
#print axioms GaussianLoops.Fluctuation.det_fixedDim
#print axioms GaussianLoops.Fluctuation.fixed_count_eleven
#print axioms GaussianLoops.Fluctuation.fixed_parity
