import Reflections

/-!
# Small orbits of the orthogonal group

The required fragment of Witt extension follows from one or two reflections.
In the degenerate case a perturbation avoids at most four field elements.
-/

noncomputable section
namespace GaussianLoops.Fluctuation
open Matrix
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable {m : ℕ}

theorem og_preserves (g : OG m) (u v : Vec m) :
    (g.val *ᵥ u) ⬝ᵥ (g.val *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp g.property, Matrix.one_mulVec]

theorem og_injective (g : OG m) : Function.Injective (fun x => g.val *ᵥ x) := by
  intro x y h
  have h' := congrArg (fun z => g.valᵀ *ᵥ z) h
  dsimp only at h'
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp
    g.property, Matrix.one_mulVec, Matrix.one_mulVec] at h'
  exact h'

private theorem separates {w u : Vec m} (hu : ∀ t : Eleven, u ≠ t • w) :
    ∃ a : Vec m, a ⬝ᵥ w = 0 ∧ a ⬝ᵥ u ≠ 0 := by
  by_contra! h
  by_cases hw : w = 0
  · apply hu 0
    rw [zero_smul]
    ext i
    have ht := h (Pi.single i 1) (by simp [hw])
    simpa [single_dotProduct] using ht
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h'
    exact hw (funext h')
  apply hu (u i / w i)
  ext j
  let a : Vec m := w i • Pi.single j 1 - w j • Pi.single i 1
  have hw' : a ⬝ᵥ w = 0 := by
    simp only [a, sub_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul]
    ring
  have he := h a hw'
  simp only [a, sub_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul] at he
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp
  exact (mul_comm _ _).trans ((sub_eq_zero.mp he).trans (mul_comm _ _))

private theorem avoid_four (a b c : Eleven) :
    ∃ t : Eleven, t ≠ 0 ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c := by
  have h : ({0, a, b, c} : Finset Eleven).card < (Finset.univ : Finset Eleven).card := by
    rw [Finset.card_univ, ZMod.card]
    have h1 := Finset.card_insert_le 0 ({a,b,c} : Finset Eleven)
    have h2 := Finset.card_insert_le a ({b,c} : Finset Eleven)
    have h3 := Finset.card_insert_le b ({c} : Finset Eleven)
    rw [Finset.card_singleton] at h3
    omega
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨t, by simpa using ht⟩

private theorem avoid_value {a b t : Eleven} (h : a ≠ 0 ∨ b ≠ 0)
    (ht : t ≠ -a / b) : a + t*b ≠ 0 := by
  intro he
  by_cases hb : b = 0
  · rw [hb, mul_zero, add_zero] at he
    exact (h.resolve_right (not_ne_iff.mpr hb)) he
  exact ht ((eq_div_iff hb).mpr (eq_neg_of_add_eq_zero_right he))

private theorem good_vector (hm : 4 ≤ m) {w u v : Vec m}
    (hu : ∀ t : Eleven, u ≠ t • w) (hv : ∀ t : Eleven, v ≠ t • w) :
    ∃ z : Vec m, z ⬝ᵥ w = 0 ∧ z ⬝ᵥ z ≠ 0 ∧ z ⬝ᵥ u ≠ 0 ∧ z ⬝ᵥ v ≠ 0 := by
  obtain ⟨c,hw,cu,cv⟩ : ∃ c : Vec m, c ⬝ᵥ w = 0 ∧ c ⬝ᵥ u ≠ 0 ∧ c ⬝ᵥ v ≠ 0 := by
    obtain ⟨a,aw,au⟩ := separates hu
    obtain ⟨b,bw,bv⟩ := separates hv
    by_cases av : a ⬝ᵥ v = 0
    · by_cases bu : b ⬝ᵥ u = 0
      · exact ⟨a+b, by simp [add_dotProduct, aw, bw, av, bu, au, bv]⟩
      exact ⟨b,bw,bu,bv⟩
    exact ⟨a,aw,au,av⟩
  by_cases hc : c ⬝ᵥ c = 0
  · obtain ⟨b,hb,hperp⟩ := anisotropic_perp (k := 1) (m := m) (by omega) (fun _ => w)
    obtain ⟨t,ht,htc,htu,htv⟩ := avoid_four (-(2*(c ⬝ᵥ b))/(b ⬝ᵥ b))
      (-(c ⬝ᵥ u)/(b ⬝ᵥ u)) (-(c ⬝ᵥ v)/(b ⬝ᵥ v))
    refine ⟨c+t • b, ?_, ?_, ?_, ?_⟩
    · rw [add_dotProduct, smul_dotProduct, hw, hperp 0, smul_zero, zero_add]
    · rw [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
        dotProduct_smul, hc, dotProduct_comm b c]
      simp only [smul_eq_mul]
      convert mul_ne_zero ht (avoid_value (.inr hb) htc) using 1
      ring
    · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact avoid_value (.inl cu) htu
    · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact avoid_value (.inl cv) htv
  exact ⟨c,hw,hc,cu,cv⟩

private theorem one_mirror {u v w : Vec m}
    (hn : u ⬝ᵥ u = v ⬝ᵥ v) (hw : u ⬝ᵥ w = v ⬝ᵥ w)
    (hd : (u-v) ⬝ᵥ (u-v) ≠ 0) :
    ∃ g : OG m, g.val *ᵥ w = w ∧ g.val *ᵥ u = v := by
  refine ⟨mirror (u-v) hd, reflect_fixed (by rw [sub_dotProduct, hw, sub_self]), ?_⟩
  have hc : -2 / ((u-v) ⬝ᵥ (u-v)) * ((u-v) ⬝ᵥ u) = -1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hd, sub_dotProduct, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, hn, dotProduct_comm v u]
    ring
  change reflection (u-v) *ᵥ u = v
  rw [reflect_apply, hc, neg_one_smul]
  abel

/-- Move a vector while fixing a prescribed vector, including isotropic cases. -/
theorem vector_move (hm : 4 ≤ m) {u v w : Vec m}
    (hu : ∀ t : Eleven, u ≠ t • w) (hv : ∀ t : Eleven, v ≠ t • w)
    (hn : u ⬝ᵥ u = v ⬝ᵥ v) (hw : u ⬝ᵥ w = v ⬝ᵥ w) :
    ∃ g : OG m, g.val *ᵥ w = w ∧ g.val *ᵥ u = v := by
  by_cases hd : (u-v) ⬝ᵥ (u-v) = 0
  · obtain ⟨z,zw,hz,zu,zv⟩ := good_vector hm hu hv
    let a := mirror z hz
    have aw : a.val *ᵥ w = w := reflect_fixed zw
    let r := a.val *ᵥ u
    have rn : r ⬝ᵥ r = v ⬝ᵥ v := (og_preserves a u u).trans hn
    have rw' : r ⬝ᵥ w = v ⬝ᵥ w := by
      have h := og_preserves a u w
      rw [aw] at h
      exact h.trans hw
    have rd : (r-v) ⬝ᵥ (r-v) ≠ 0 := by
      intro he
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u, hn] at hd
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v r, rn] at he
      have hd' : r ⬝ᵥ v - u ⬝ᵥ v = 0 := by
        apply (mul_eq_zero.mp (show (2:Eleven) * (r ⬝ᵥ v - u ⬝ᵥ v) = 0 by
          linear_combination hd - he)).resolve_left two_ne
      change (reflection z *ᵥ u) ⬝ᵥ v - _ = _ at hd'
      rw [reflect_apply, add_dotProduct, smul_dotProduct, smul_eq_mul, add_sub_cancel_left] at hd'
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr two_ne) hz) zu) zv hd'
    obtain ⟨b,bw,br⟩ := one_mirror rn rw' rd
    refine ⟨b*a, ?_, ?_⟩
    · change (b.val * a.val) *ᵥ w = w
      rw [← Matrix.mulVec_mulVec, aw, bw]
    · exact (Matrix.mulVec_mulVec u b.val a.val).symm.trans br
  exact one_mirror hn hw hd

theorem vector_orbit (hm : 4 ≤ m) {u v : Vec m}
    (hu : u ≠ 0) (hv : v ≠ 0) (hn : u ⬝ᵥ u = v ⬝ᵥ v) :
    ∃ g : OG m, g.val *ᵥ u = v := by
  obtain ⟨g,_,hg⟩ := vector_move (w := 0) hm (by simp [hu]) (by simp [hv]) hn (by simp)
  exact ⟨g,hg⟩

theorem pair_orbit (hm : 4 ≤ m) {x y u v : Vec m}
    (hx : x ≠ 0) (hu : u ≠ 0) (hy : ∀ t : Eleven, y ≠ t • x)
    (hv : ∀ t : Eleven, v ≠ t • u)
    (he : x ⬝ᵥ x = u ⬝ᵥ u) (hf : x ⬝ᵥ y = u ⬝ᵥ v) (hh : y ⬝ᵥ y = v ⬝ᵥ v) :
    ∃ g : OG m, g.val *ᵥ x = u ∧ g.val *ᵥ y = v := by
  obtain ⟨a,ha⟩ := vector_orbit hm hx hu he
  have hya (t : Eleven) : a.val *ᵥ y ≠ t • u := by
    rw [← ha, ← Matrix.mulVec_smul]
    exact fun h => hy t (og_injective a h)
  have hwa : (a.val *ᵥ y) ⬝ᵥ u = v ⬝ᵥ u := by
    rw [← ha, og_preserves, dotProduct_comm, hf, ha, dotProduct_comm v]
  obtain ⟨b,hb,hyb⟩ := vector_move hm hya hv ((og_preserves a y y).trans hh) hwa
  refine ⟨b*a, ?_, (Matrix.mulVec_mulVec y b.val a.val).symm.trans hyb⟩
  change (b.val * a.val) *ᵥ x = u
  rw [← Matrix.mulVec_mulVec, ha, hb]

end GaussianLoops.Fluctuation
end
#print axioms GaussianLoops.Fluctuation.pair_orbit
