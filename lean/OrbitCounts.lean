import VectorOrbits
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Action.Prod

/-!
# Two fixed-vector moments

Burnside's lemma on single vectors and on ordered pairs. There are twelve
orbits on vectors. On pairs the zero, rank-one, and rank-two strata contribute
at most one, 132, and 1331 orbits respectively.
-/

noncomputable section
namespace GaussianLoops.Fluctuation
open Matrix MulAction
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable {m : ℕ}

instance ogFinite (m : ℕ) : Fintype (OG m) := Fintype.ofFinite _
local instance vecAction : MulAction (OG m) (Vec m) where
  smul g v := g.val *ᵥ v
  one_smul v := Matrix.one_mulVec v
  mul_smul g h v := (Matrix.mulVec_mulVec v g.val h.val).symm

private def vecTag (v : Vec m) : Option Eleven :=
  if v = 0 then none else some (v ⬝ᵥ v)

private theorem every_norm (hm : 4 ≤ m) (a : Eleven) :
    ∃ v : Vec m, v ≠ 0 ∧ v ⬝ᵥ v = a := by
  have h : ∀ d : Eleven, ∃ b c : Eleven, 1 + b*b + c*c = d := by decide
  obtain ⟨b,c,hbc⟩ := h a
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hik : i ≠ k := by simp [i,k]
  have hjk : j ≠ k := by simp [j,k]
  let v : Vec m := Pi.single i 1 + Pi.single j b + Pi.single k c
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have ht := congrFun hv i
    simp [v, hij, hik] at ht
  · simp [v, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, hbc]

private abbrev VOrbit (m : ℕ) := Quotient (orbitRel (OG m) (Vec m))
private abbrev POrbit (m : ℕ) := Quotient (orbitRel (OG m) (Vec m × Vec m))

private theorem vec_orbits (hm : 4 ≤ m) [Fintype (VOrbit m)] :
    Fintype.card (VOrbit m) = 12 := by
  let f : VOrbit m → Option Eleven := fun o => vecTag o.out
  have hi : Function.Injective f := by
    intro p q h
    have he : Quotient.mk (orbitRel (OG m) (Vec m)) q.out =
        Quotient.mk (orbitRel (OG m) (Vec m)) p.out := by
      apply Quotient.sound
      change (orbitRel (OG m) (Vec m)) q.out p.out
      rw [orbitRel_apply, mem_orbit_iff]
      change vecTag p.out = vecTag q.out at h
      by_cases hp : p.out = 0
      · by_cases hq : q.out = 0
        · exact ⟨1, by rw [one_smul, hp, hq]⟩
        simp [vecTag, hp, hq] at h
      by_cases hq : q.out = 0
      · simp [vecTag, hp, hq] at h
      simp [vecTag, hp, hq] at h
      exact vector_orbit hm hp hq h
    rw [Quotient.out_eq, Quotient.out_eq] at he
    exact he.symm
  have hs : Function.Surjective f := by
    intro d
    obtain ⟨v,hv⟩ : ∃ v : Vec m, vecTag v = d := by
      cases d with
      | none => exact ⟨0, by simp [vecTag]⟩
      | some a =>
        obtain ⟨v,hv,hn⟩ := every_norm hm a
        exact ⟨v, by simp [vecTag, hv, hn]⟩
    let p := Quotient.mk (orbitRel (OG m) (Vec m)) v
    have hr : (orbitRel (OG m) (Vec m)) p.out v := Quotient.exact p.out_eq
    rw [orbitRel_apply, mem_orbit_iff] at hr
    obtain ⟨g,hg⟩ := hr
    change g.val *ᵥ v = p.out at hg
    have hz : (g.val *ᵥ v = 0) ↔ v = 0 := by
      rw [← Matrix.mulVec_zero g.val, (og_injective g).eq_iff, Matrix.mulVec_zero]
    use p
    change vecTag p.out = d
    rw [← hg, ← hv]
    simp only [vecTag, hz, og_preserves]
  rw [Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Fintype.card_option, ZMod.card]

private abbrev Codes := Unit ⊕ ((Option Eleven × Eleven) ⊕ (Eleven × Eleven × Eleven))

private def code : Codes → Vec m × Vec m → Prop
  | .inl _, (x,y) => x = 0 ∧ y = 0
  | .inr (.inl (none,a)), (x,y) => x = 0 ∧ y ≠ 0 ∧ y ⬝ᵥ y = a
  | .inr (.inl (some t,a)), (x,y) => x ≠ 0 ∧ y = t • x ∧ x ⬝ᵥ x = a
  | .inr (.inr (a,b,c)), (x,y) =>
    x ≠ 0 ∧ (∀ t : Eleven, y ≠ t • x) ∧ x ⬝ᵥ x = a ∧ x ⬝ᵥ y = b ∧ y ⬝ᵥ y = c

private theorem has_code (z : Vec m × Vec m) : ∃ c : Codes, code c z := by
  obtain ⟨x,y⟩ := z
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact ⟨.inl (), hx, hy⟩
    exact ⟨.inr (.inl (none,y ⬝ᵥ y)), hx, hy, rfl⟩
  by_cases h : ∃ t : Eleven, y = t • x
  · obtain ⟨t,ht⟩ := h
    exact ⟨.inr (.inl (some t,x ⬝ᵥ x)), hx, ht, rfl⟩
  exact ⟨.inr (.inr (x ⬝ᵥ x, x ⬝ᵥ y, y ⬝ᵥ y)), hx, not_exists.mp h, rfl, rfl, rfl⟩

private theorem same_code (hm : 4 ≤ m) (c : Codes) (z r : Vec m × Vec m)
    (hz : code c z) (hr : code c r) : ∃ g : OG m, g • z = r := by
  obtain ⟨x,y⟩ := z
  obtain ⟨u,v⟩ := r
  suffices ∃ g : OG m, g.val *ᵥ x = u ∧ g.val *ᵥ y = v by
    obtain ⟨g,hx,hy⟩ := this
    exact ⟨g,Prod.ext hx hy⟩
  rcases c with _ | (⟨_ | t,a⟩ | ⟨a,b,c⟩)
  · simp only [code] at hz hr
    exact ⟨1, by simp [hz.1,hz.2,hr.1,hr.2]⟩
  · simp only [code] at hz hr
    obtain ⟨g,hg⟩ := vector_orbit hm hz.2.1 hr.2.1 (hz.2.2.trans hr.2.2.symm)
    exact ⟨g,by simp [hz.1,hr.1],hg⟩
  · simp only [code] at hz hr
    obtain ⟨g,hg⟩ := vector_orbit hm hz.1 hr.1 (hz.2.2.trans hr.2.2.symm)
    exact ⟨g,hg,by rw [hz.2.1,hr.2.1,Matrix.mulVec_smul,hg]⟩
  · simp only [code] at hz hr
    exact pair_orbit hm hz.1 hr.1 hz.2.1 hr.2.1 (hz.2.2.1.trans hr.2.2.1.symm)
      (hz.2.2.2.1.trans hr.2.2.2.1.symm) (hz.2.2.2.2.trans hr.2.2.2.2.symm)

private theorem pair_orbits (hm : 4 ≤ m) [Fintype (POrbit m)] :
    Fintype.card (POrbit m) ≤ 1464 := by
  let f : POrbit m → Codes := fun o => Classical.choose (has_code o.out)
  have hi : Function.Injective f := by
    intro p q h
    have hp : code (f p) p.out := Classical.choose_spec (has_code _)
    have hq : code (f q) q.out := Classical.choose_spec (has_code _)
    rw [h] at hp
    have h' : (orbitRel (OG m) (Vec m × Vec m)) p.out q.out :=
      orbitRel_apply.mpr (mem_orbit_iff.mpr (same_code hm _ _ _ hq hp))
    exact p.out_eq.symm.trans ((Quotient.sound h').trans q.out_eq)
  apply (Fintype.card_le_of_injective f hi).trans
  norm_num [Codes, Fintype.card_option, ZMod.card]

private theorem vec_fixed (g : OG m) [Fintype (fixedBy (Vec m) g)] :
    Fintype.card (fixedBy (Vec m) g) = 11 ^ fixedDim g.val := by
  let e : (fixedBy (Vec m) g) ≃ {v : Vec m // g.val *ᵥ v = v} := Equiv.refl _
  exact (Fintype.card_congr e).trans (fixed_count_eleven g.val)

private theorem pair_fixed (g : OG m) [Fintype (fixedBy (Vec m × Vec m) g)]
    [Fintype (fixedBy (Vec m) g)] :
    Fintype.card (fixedBy (Vec m × Vec m) g) = (11 ^ fixedDim g.val)^2 := by
  let e : fixedBy (Vec m × Vec m) g ≃ fixedBy (Vec m) g × fixedBy (Vec m) g :=
    { toFun := fun z => (⟨z.val.1,congrArg Prod.fst (mem_fixedBy.mp z.property)⟩,
                         ⟨z.val.2,congrArg Prod.snd (mem_fixedBy.mp z.property)⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val), Prod.ext z.1.property z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, vec_fixed, pow_two]

theorem fixed_first_moment (hm : 4 ≤ m) :
    ∑ g : OG m, 11 ^ fixedDim g.val = Fintype.card (OG m) * 12 := by
  classical
  let _ : Fintype (VOrbit m) := Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group (OG m) (Vec m)
  rw [vec_orbits hm, Nat.mul_comm] at h
  simpa only [vec_fixed] using h

theorem fixed_second_moment (hm : 4 ≤ m) :
    ∑ g : OG m, (11 ^ fixedDim g.val)^2 ≤ Fintype.card (OG m) * 1464 := by
  classical
  let _ : Fintype (POrbit m) := Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group (OG m) (Vec m × Vec m)
  simp only [pair_fixed] at h
  rw [h,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (pair_orbits hm)

end GaussianLoops.Fluctuation
end
#print axioms GaussianLoops.Fluctuation.fixed_first_moment
#print axioms GaussianLoops.Fluctuation.fixed_second_moment
