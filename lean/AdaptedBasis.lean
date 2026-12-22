import TestFlag
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Constructing an adapted real orthonormal basis
The positive layers receive arbitrary orthonormal bases, the negative layers
their twists. The unlabelled part splits into two determinant eigenspaces.
-/
noncomputable section
namespace GaussianLoops.Fluctuation

open Matrix Finset Module
variable {m i j r : ℕ} {u v : OG m → ℝ}
private abbrev Row (m : ℕ) := OG m → ℝ
private abbrev Space (m : ℕ) := Submodule ℝ (Row m)

private theorem basis_rows (S : Space m) :
    ∃ (n : ℕ) (v : Fin n → Row m),
    (∀ i, v i ∈ S) ∧
    (∀ i j, v i ⬝ᵥ v j = if i=j then 1 else 0) ∧
    (∀ u ∈ S, ∃ c : Fin n → ℝ, ∑ i, c i • v i = u) := by
  let e : EuclideanSpace ℝ (OG m) ≃ₗ[ℝ] Row m := WithLp.linearEquiv 2 ℝ _
  let T := S.comap e.toLinearMap
  let b := stdOrthonormalBasis ℝ T
  refine ⟨_,fun i => e (b i).val,fun i => (b i).property,?_,?_⟩
  · intro i j
    have h := b.inner_eq_ite i j
    change inner ℝ (b i).val (b j).val = _ at h
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm] at h
    exact h
  · intro u hu
    let x : T := ⟨e.symm u, show e (e.symm u) ∈ S by simpa⟩
    let f := e.toLinearMap.comp T.subtype
    refine ⟨(b.repr x).ofLp, ?_⟩
    have h := congrArg f (b.sum_repr x)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.trans (e.apply_symm_apply u)

private theorem project (S : Space m) (u : Row m) :
    ∃ p ∈ S, ∀ x ∈ S, (u-p) ⬝ᵥ x = 0 := by
  obtain ⟨n,v,M,O,B⟩ := basis_rows S
  let p := ∑ i, (u ⬝ᵥ v i) • v i
  refine ⟨p, S.sum_mem (fun i _ => S.smul_mem _ (M i)), ?_⟩
  have h (j : Fin n) : (u-p) ⬝ᵥ v j = 0 := by
    simp [p, sub_dotProduct, sum_dotProduct, smul_dotProduct,O]
  intro x hx
  obtain ⟨c,rfl⟩ := B x hx
  simp [dotProduct_sum,dotProduct_smul,h]

private def layerSpace (m i : ℕ) : Space m where
  carrier := {u | FlagLayer i u}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro u v ⟨hu,pu⟩ ⟨hv,pv⟩
    refine ⟨Submodule.add_mem _ hu hv,?_⟩
    intro j hj x hx
    simp only [Pi.add_apply,add_mul,sum_add_distrib,pu j hj x hx,pv j hj x hx,zero_add]
  smul_mem' := by
    rintro a u ⟨hu,pu⟩
    refine ⟨Submodule.smul_mem _ a hu,?_⟩
    intro j hj x hx
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,pu j hj x hx,mul_zero]

private theorem lower_test (h : ∀ i, i < r → ∀ v ∈ layerSpace m i, u ⬝ᵥ v = 0) :
    ∀ j, j < r → ∀ v ∈ testFlag m j, u ⬝ᵥ v = 0 := by
  intro j
  induction j with
  | zero =>
    intro hj v hv
    exact h 0 hj v ⟨hv,fun k hk => by omega⟩
  | succ j ih =>
    intro hj v hv
    obtain ⟨p,hp,perp⟩ := project (testFlag m j) v
    have hl : v - p ∈ layerSpace m (j+1) :=
      ⟨Submodule.sub_mem _ hv (testFlag_mono m (by omega : j ≤ j+1) hp),
       fun k hk x hx => perp x (testFlag_mono m (by omega : k ≤ j) hx)⟩
    have hh := h _ hj _ hl
    rw [dotProduct_sub,ih (by omega) _ hp,sub_zero] at hh
    exact hh

private theorem twisted_dot (u v : Row m) : twist u ⬝ᵥ v = u ⬝ᵥ twist v := by
  exact sum_congr rfl fun g _ => by simp only [twist]; ring

private theorem double_dot (u v : Row m) : twist u ⬝ᵥ twist v = u ⬝ᵥ v := by
  rw [twisted_dot,twist_twice]

private theorem remainder_iff :
    Remainder r u ↔ ∀ j, j < r → ∀ v ∈ testFlag m j, u ⬝ᵥ v = 0 ∧ u ⬝ᵥ twist v = 0 :=
  Iff.rfl

private def midSpace (m r : ℕ) (a : ℝ) : Space m where
  carrier := {u | Remainder r u ∧ twist u = a • u}
  zero_mem' := ⟨by simp [Remainder],by ext; simp [twist]⟩
  add_mem' := by
    rintro u v ⟨hu,pu⟩ ⟨hv,pv⟩
    constructor
    · rw [remainder_iff]
      intro j hj x hx
      obtain ⟨a,b⟩ := remainder_iff.mp hu j hj x hx
      obtain ⟨c,d⟩ := remainder_iff.mp hv j hj x hx
      rw [add_dotProduct,add_dotProduct,a,b,c,d,zero_add]
      exact ⟨rfl,rfl⟩
    · rw [show twist (u+v) = twist u + twist v by ext; simp [twist,mul_add],pu,pv,smul_add]
  smul_mem' := by
    rintro c u ⟨hu,pu⟩
    constructor
    · rw [remainder_iff]
      intro j hj x hx
      obtain ⟨a,b⟩ := remainder_iff.mp hu j hj x hx
      simp [smul_dotProduct,a,b]
    · rw [show twist (c • u) = c • twist u by ext; simp [twist,mul_left_comm],pu,smul_comm]

private theorem split_mid (hu : Remainder r u) :
    u + twist u ∈ midSpace m r 1 ∧ u - twist u ∈ midSpace m r (-1) := by
  have ht : Remainder r (twist u) := by
    rw [remainder_iff]
    intro j hj x hx
    rw [double_dot,twisted_dot]
    exact (remainder_iff.mp hu j hj x hx).symm
  have h1 : twist (u+twist u) = (1:ℝ) • (u+twist u) := by
    rw [show twist (u+twist u) = twist u + twist (twist u) by ext; simp [twist,mul_add],
      twist_twice, add_comm]
    simp
  have h2 : twist (u-twist u) = (-1:ℝ) • (u-twist u) := by
    rw [show twist (u-twist u) = twist u - twist (twist u) by ext; simp [twist,mul_sub],
      twist_twice,neg_one_smul,neg_sub]
  refine ⟨⟨?_,h1⟩,⟨?_,h2⟩⟩ <;> rw [remainder_iff] <;> intro j hj v hv <;>
    obtain ⟨a,b⟩ := remainder_iff.mp hu j hj v hv <;>
    obtain ⟨c,d⟩ := remainder_iff.mp ht j hj v hv <;>
    simp [add_dotProduct,sub_dotProduct,a,b,c,d]

private theorem span_test {n : ℕ} {S : Space m} {v : Fin n → Row m}
    (B : ∀ x ∈ S, ∃ c : Fin n → ℝ, ∑ i, c i • v i = x)
    (h : ∀ i, u ⬝ᵥ v i = 0) : ∀ x ∈ S, u ⬝ᵥ x = 0 := by
  intro x hx
  obtain ⟨c,rfl⟩ := B x hx
  simp [dotProduct_sum,dotProduct_smul,h]

private theorem complete_test
    (hp : ∀ i, i < r → ∀ x ∈ layerSpace m i, u ⬝ᵥ x = 0)
    (hn : ∀ i, i < r → ∀ x ∈ layerSpace m i, twist u ⬝ᵥ x = 0)
    (ha : ∀ x ∈ midSpace m r 1, u ⬝ᵥ x = 0)
    (hb : ∀ x ∈ midSpace m r (-1), u ⬝ᵥ x = 0) : u = 0 := by
  have h : Remainder r u := by
    apply remainder_iff.mpr
    intro j hj v hv
    exact ⟨lower_test hp j hj v hv, (twisted_dot u v).symm.trans (lower_test hn j hj v hv)⟩
  obtain ⟨a,b⟩ := split_mid h
  have c := ha _ a
  have d := hb _ b
  rw [dotProduct_add] at c
  rw [dotProduct_sub] at d
  exact dotProduct_self_eq_zero.mp (by linarith)

private theorem layer_dot (hu : u ∈ layerSpace m i) (hv : v ∈ layerSpace m j)
    (h : i ≠ j) : u ⬝ᵥ v = 0 := by
  rcases h.lt_or_gt with h|h
  · rw [dotProduct_comm]
    exact FlagLayer.perp hv _ h _ (FlagLayer.mem hu)
  exact FlagLayer.perp hu _ h _ (FlagLayer.mem hv)

private theorem mid_dot (hu : u ∈ midSpace m r 1) (hv : v ∈ midSpace m r (-1)) :
    u ⬝ᵥ v = 0 := by
  have h := twisted_dot u v
  have a : twist u = (1:ℝ) • u := hu.2
  have b : twist v = (-1:ℝ) • v := hv.2
  rw [a,b,one_smul,neg_one_smul,dotProduct_neg] at h
  linarith

private theorem card_rows {J : Type} [Fintype J] [DecidableEq J] (v : J → Row m)
    (h : ∀ i j, v i ⬝ᵥ v j = if i=j then 1 else 0)
    (c : ∀ x : Row m, (∀ j, x ⬝ᵥ v j = 0) → x = 0) :
    Fintype.card J = Fintype.card (OG m) := by
  let V : Matrix J (OG m) ℝ := Matrix.of v
  have hv : V * Vᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  have hi : Function.Injective V.mulVecLin := by
    intro x y he
    apply sub_eq_zero.mp
    apply c
    intro j
    rw [dotProduct_comm]
    exact congrFun (show V.mulVecLin (x-y) = 0 by rw [map_sub,he,sub_self]) j
  have hl := Matrix.rank_mul_le_left V Vᵀ
  rw [hv, Matrix.rank_one] at hl
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Module.finrank_pi] at hr
  exact le_antisymm (hl.trans V.rank_le_card_width) hr

/-- A complete signed-permutation-adapted orthonormal system. -/
structure AdaptedBasis (m r : ℕ) (J : Type) [Fintype J] [DecidableEq J] where
  row : J → OG m → ℝ
  grade : J → ℤ
  flip : J ≃ J
  sign : J → ℝ
  card : Fintype.card J = Fintype.card (OG m)
  orth : ∀ i j, (∑ g, row i g * row j g) = if i=j then 1 else 0
  adapted : ∀ i, Adapted m r (grade i) (row i)
  flip_twice : ∀ i, flip (flip i) = i
  flip_grade : ∀ i, grade (flip i) = -grade i
  sign_sq : ∀ i, sign i ^ 2 = 1
  signed : ∀ i, twist (row i) = sign i • row (flip i)
  flip_sign : ∀ i, sign (flip i) = sign i
  endpoint : 0 < r → ∃ i, grade i = r

theorem adapted_basis_exists (hm : 4*r+2 < m) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Nonempty (AdaptedBasis m r J) := by
  classical
  choose n v M O B using fun i : Fin r => basis_rows (layerSpace m i.val)
  obtain ⟨na,a,Ma,Oa,Ba⟩ := basis_rows (midSpace m r 1)
  obtain ⟨nb,b,Mb,Ob,Bb⟩ := basis_rows (midSpace m r (-1))
  let A := Σ i : Fin r, Fin (n i)
  let w : A → Row m := fun i => v i.1 i.2
  let l : A → ℤ := fun i => (r:ℤ) - (i.1.val:ℤ)
  have L (i : A) : FlagLayer i.1.val (w i) := M i.1 i.2
  have P (i j : A) : w i ⬝ᵥ w j = if i=j then 1 else 0 := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    by_cases h : i = j
    · subst j
      simpa [w,A] using O i x y
    have hh : (⟨i,x⟩ : A) ≠ ⟨j,y⟩ := fun e => h (congrArg Sigma.fst e)
    rw [ite_eq_right hh]
    exact layer_dot (M i x) (M j y) (fun e => h (Fin.ext e))
  have N (i j : A) : w i ⬝ᵥ twist (w j) = 0 :=
    flag_orthogonal (by have := i.1.isLt; have := j.1.isLt; omega) (L i).mem (L j).mem
  have PM (i : A) {s : ℝ} {u : Row m} (hu : u ∈ midSpace m r s) :
      u ⬝ᵥ w i = 0 ∧ u ⬝ᵥ twist (w i) = 0 := remainder_iff.mp hu.1 _ i.1.isLt _ (L i).mem
  let J := A ⊕ A ⊕ Fin na ⊕ Fin nb
  let f : J → Row m := Sum.elim w (Sum.elim (fun i => twist (w i)) (Sum.elim a b))
  let z : J → ℤ := Sum.elim l (Sum.elim (fun i => -l i) (fun _ => 0))
  let p : J → J := Sum.elim (fun i => .inr (.inl i))
    (Sum.elim Sum.inl (fun i => .inr (.inr i)))
  let s : J → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1)
    (Sum.elim (fun _ => 1) (fun _ => -1)))
  have po : Function.Involutive p := by rintro (i|i|i|i) <;> rfl
  let e : J ≃ J := ⟨p,p,po,po⟩
  have on : ∀ i j, f i ⬝ᵥ f j = if i=j then 1 else 0 := by
    rintro (x|x|x|x) (y|y|y|y) <;> simp only [J,f,Sum.elim_inl,Sum.elim_inr,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,ite_false]
    · exact P x y
    · exact N x y
    · rw [dotProduct_comm]; exact (PM x (Ma y)).1
    · rw [dotProduct_comm]; exact (PM x (Mb y)).1
    · rw [dotProduct_comm]; exact N y x
    · rw [double_dot]; exact P x y
    · rw [dotProduct_comm]; exact (PM x (Ma y)).2
    · rw [dotProduct_comm]; exact (PM x (Mb y)).2
    · exact (PM y (Ma x)).1
    · exact (PM y (Ma x)).2
    · exact Oa x y
    · exact mid_dot (Ma x) (Mb y)
    · exact (PM y (Mb x)).1
    · exact (PM y (Mb x)).2
    · rw [dotProduct_comm]; exact mid_dot (Ma y) (Mb x)
    · exact Ob x y
  have hc : Fintype.card J = Fintype.card (OG m) := by
    apply card_rows f on
    intro u h
    apply complete_test (r := r)
    · intro i hi
      exact span_test (B ⟨i,hi⟩) (fun j => h (.inl ⟨⟨i,hi⟩,j⟩))
    · intro i hi
      exact span_test (B ⟨i,hi⟩) (fun j =>
        (twisted_dot _ _).trans (h (.inr (.inl ⟨⟨i,hi⟩,j⟩))))
    · exact span_test Ba (fun j => h (.inr (.inr (.inl j))))
    · exact span_test Bb (fun j => h (.inr (.inr (.inr j))))
  refine ⟨J,inferInstance,inferInstance,⟨⟨f,z,e,s,hc,on,?_,po,?_,?_,?_,?_,?_⟩⟩⟩
  · rintro (i|i|i|i)
    · exact .pos i.1.isLt (L i)
    · exact (Adapted.pos i.1.isLt (L i)).flip
    · exact .mid (Ma i).1
    · exact .mid (Mb i).1
  · rintro (i|i|i|i)
    · rfl
    · exact (neg_neg _).symm
    · exact (neg_zero).symm
    · exact (neg_zero).symm
  · rintro (i|i|i|i) <;> norm_num [s]
  · rintro (i|i|i|i)
    · exact (one_smul ℝ (twist (w i))).symm
    · exact (twist_twice (w i)).trans (one_smul ℝ (w i)).symm
    · exact (Ma i).2
    · exact (Mb i).2
  · rintro (i|i|i|i) <;> rfl
  · intro hr
    let i : Fin r := ⟨0,hr⟩
    have hn : Nonempty (Fin (n i)) := by
      by_contra! he
      have h1 : (fun _ : OG m => (1:ℝ)) ∈ layerSpace m i.val :=
        ⟨constant_mem m _ 1, fun j hj => by exact (Nat.not_lt_zero j hj).elim⟩
      obtain ⟨c,hc⟩ := B i _ h1
      have hj := congrFun hc (1 : OG m)
      simp at hj
    obtain ⟨j⟩ := hn
    refine ⟨.inl ⟨i,j⟩, ?_⟩
    change (r:ℤ) - ((0:ℕ):ℤ) = r
    simp

end GaussianLoops.Fluctuation
end
#print axioms GaussianLoops.Fluctuation.adapted_basis_exists
