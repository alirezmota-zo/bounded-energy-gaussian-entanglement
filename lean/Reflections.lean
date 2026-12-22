import FixedParity
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Orthogonal reflections over the field with eleven elements

In dimension greater than twice the number of prescribed vectors,
a determinant-minus-one reflection fixes all the vectors simultaneously.
-/

noncomputable section
namespace GaussianLoops.Fluctuation
open Matrix Module

abbrev Eleven := ZMod 11
abbrev Vec (m : ℕ) := Fin m → Eleven
abbrev OG (m : ℕ) := ↥(Matrix.orthogonalGroup (Fin m) Eleven)

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable {k m : ℕ}

theorem two_ne : (2 : Eleven) ≠ 0 := by decide

/-- A subspace of codimension less than half the dimension is not totally isotropic. -/
theorem anisotropic_perp (hk : 2*k < m) (x : Fin k → Vec m) :
    ∃ v : Vec m, v ⬝ᵥ v ≠ 0 ∧ ∀ i, v ⬝ᵥ x i = 0 := by
  let X : Matrix (Fin k) (Fin m) Eleven := Matrix.of x
  let U := LinearMap.ker X.mulVecLin
  have h (v : Vec m) (hv : v ∈ U) (i : Fin k) : v ⬝ᵥ x i = 0 := by
    rw [dotProduct_comm]
    exact congrFun (LinearMap.mem_ker.mp hv) i
  by_contra! hn
  have hzero (v : Vec m) (hv : v ∈ U) : v ⬝ᵥ v = 0 := by
    by_contra hh
    obtain ⟨i,hi⟩ := hn v hh
    exact hi (h v hv i)
  have hpair (v w : Vec m) (hv : v ∈ U) (hw : w ∈ U) : v ⬝ᵥ w = 0 := by
    have ht := hzero (v+w) (U.add_mem hv hw)
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w v, hzero v hv,
      hzero w hw, zero_add, add_zero, ← two_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left two_ne
  let e := (Module.finBasis Eleven U).equivFun
  let b := U.subtype.comp e.symm.toLinearMap
  let B := LinearMap.toMatrix' b
  have hb : Function.Injective b := Subtype.val_injective.comp e.symm.injective
  have hb' : B.mulVecLin = b := Matrix.toLin'_toMatrix' b
  have hr : B.rank = finrank Eleven U := by
    rw [Matrix.rank, hb', LinearMap.finrank_range_of_inj hb,
      Module.finrank_pi, Fintype.card_fin]
  have hc (i : Fin (finrank Eleven U)) : B.col i ∈ U := by
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVecLin_apply, hb']
    exact (e.symm _).property
  have hB : Bᵀ * B = 0 := by
    ext i j
    exact hpair _ _ (hc i) (hc j)
  have hu := Matrix.rank_add_rank_le_card_of_mul_eq_zero hB
  rw [rank_transpose, hr, Fintype.card_fin] at hu
  have hx : X.rank + finrank Eleven U = m := by
    exact (LinearMap.finrank_range_add_finrank_ker X.mulVecLin).trans
      ((Module.finrank_pi Eleven).trans (Fintype.card_fin m))
  have hl := X.rank_le_card_height
  rw [Fintype.card_fin] at hl
  omega

def reflection (v : Vec m) : Matrix (Fin m) (Fin m) Eleven :=
  1 + (-2/(v ⬝ᵥ v)) • Matrix.vecMulVec v v

theorem reflect_apply (v u : Vec m) :
    reflection v *ᵥ u = u + (-2/(v ⬝ᵥ v) * (v ⬝ᵥ u)) • v := by
  unfold reflection
  rw [add_mulVec, one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, ← smul_smul]
  congr 2
  ext i
  exact mul_comm _ _

theorem reflect_fixed {v u : Vec m} (h : v ⬝ᵥ u = 0) : reflection v *ᵥ u = u := by
  rw [reflect_apply, h, mul_zero, zero_smul, add_zero]

theorem reflect_ortho {v : Vec m} (hv : v ⬝ᵥ v ≠ 0) :
    reflection v * (reflection v)ᵀ = 1 := by
  have ht : (reflection v)ᵀ = reflection v := by
    simp [reflection, transpose_vecMulVec]
  rw [ht]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, one_mulVec, reflect_apply, reflect_apply, dotProduct_add,
    dotProduct_smul, smul_eq_mul, add_assoc, ← add_smul]
  have he (a : Eleven) : (-2/(v ⬝ᵥ v)*a) +
      (-2/(v ⬝ᵥ v)*(a+(-2/(v ⬝ᵥ v)*a)*(v ⬝ᵥ v))) = 0 := by
    field_simp
    ring
  rw [he, zero_smul, add_zero]

theorem reflect_det {v : Vec m} (hv : v ⬝ᵥ v ≠ 0) :
    (reflection v).det = -1 := by
  let c := -2/(v ⬝ᵥ v)
  let B : Matrix (Fin m) Unit Eleven := Matrix.of fun i _ => c * v i
  let C : Matrix Unit (Fin m) Eleven := Matrix.of fun _ j => v j
  have hbc : B*C = c • Matrix.vecMulVec v v := by
    ext i j
    simp [Matrix.mul_apply, B, C, mul_assoc, vecMulVec_apply]
  have hcb : (C*B) default default = c * (v ⬝ᵥ v) := by
    simp only [Matrix.mul_apply, B, C, Matrix.of_apply, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [show reflection v = 1 + B*C by rw [hbc]; rfl, Matrix.det_one_add_mul_comm,
    Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq, hcb]
  dsimp [c]
  rw [div_mul_cancel₀ _ hv]
  ring

def mirror (v : Vec m) (hv : v ⬝ᵥ v ≠ 0) : OG m :=
  ⟨reflection v, (Matrix.mem_orthogonalGroup_iff _ _).mpr (reflect_ortho hv)⟩

theorem reflection_exists (hk : 2*k < m) (x : Fin k → Vec m) :
    ∃ g : OG m, g.val.det = -1 ∧ ∀ i, g.val *ᵥ x i = x i := by
  obtain ⟨v,hv,hi⟩ := anisotropic_perp hk x
  exact ⟨mirror v hv, reflect_det hv, fun i => reflect_fixed (hi i)⟩

end GaussianLoops.Fluctuation
end

#print axioms GaussianLoops.Fluctuation.reflection_exists
