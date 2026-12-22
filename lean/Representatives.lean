import AdaptedBasis
import Bridge

/-!
# Selecting representatives of the retained tensor rows

A row is retained if some coordinate has extreme grade. On these rows the
simultaneous determinant twist acts freely. Choose the earlier member of each
pair in a finite enumeration. Avoiding even one specified extreme row gives
an exponentially small upper bound for the fraction of discarded rows.
-/

noncomputable section
namespace GaussianLoops.Fluctuation
open Finset Filter
variable {J : Type} [Fintype J] [DecidableEq J] {m a p : ℕ}

/-- One representative of each two-element orbit of a free involution. -/
private theorem halve {X : Type} [Fintype X] (S : Finset X) (f : X → X)
    (hf : Function.Involutive f) (hs : ∀ x ∈ S, f x ∈ S) (hn : ∀ x ∈ S, x ≠ f x) :
    ∃ T : Finset X, T ⊆ S ∧ 2*T.card = S.card ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ f y := by
  let e := Fintype.equivFin X
  let cut := fun x => e x < e (f x)
  have flip (x) (hx : x ∈ S) : cut (f x) ↔ ¬cut x := by
    have h : e x ≠ e (f x) := e.injective.ne (hn x hx)
    unfold cut
    rw [hf x, not_lt]
    exact (le_iff_lt_or_eq.trans (or_iff_left (Ne.symm h))).symm
  have hcard : (S.filter cut).card = (S.filter fun x => ¬cut x).card := by
    refine card_bij' (fun x _ => f x) (fun x _ => f x) ?_ ?_ (fun x _ => hf x)
      (fun x _ => hf x)
    · intro x hx
      obtain ⟨h,c⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs x h, fun hc => (flip x h).mp hc c⟩
    · intro x hx
      obtain ⟨h,c⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs x h, (flip x h).mpr c⟩
  refine ⟨S.filter cut, filter_subset _ _, ?_, ?_⟩
  · rw [two_mul]
    exact (congrArg ((S.filter cut).card + ·) hcard).trans
      (card_filter_add_card_filter_not cut)
  · intro x hx y hy he
    obtain ⟨h,c⟩ := mem_filter.mp hy
    subst x
    exact (flip y h).mp (mem_filter.mp hx).2 c

/-- The row count at every tensor power, with explicit exponential error. -/
theorem representative_words (ha : 0 < a) (B : AdaptedBasis m a J) (p : ℕ) :
    ∃ (D L : ℕ), 2*D+L = Fintype.card (Fin p → OG m) ∧ L ≤ (Fintype.card J - 1)^p ∧
      ∃ u : Fin D → Fin p → J, Function.Injective u ∧
        (∀ i j, u i ≠ B.flip ∘ u j) ∧ (∀ i, ∃ c, |B.grade (u i c)| = (a:ℤ)) := by
  classical
  let X := Fin p → J
  let good (x : X) := ∃ c, |B.grade (x c)| = (a:ℤ)
  let S := univ.filter good
  let T := univ.filter (fun x => ¬good x)
  let f (x : X) := B.flip ∘ x
  have hf : Function.Involutive f := fun x => funext fun c => B.flip_twice (x c)
  have hs (x : X) (hx : x ∈ S) : f x ∈ S := by
    obtain ⟨c,hc⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,c,by simp only [f,Function.comp_apply,B.flip_grade,abs_neg,hc]⟩
  have hn (x : X) (hx : x ∈ S) : x ≠ f x := by
    obtain ⟨c,hc⟩ := (mem_filter.mp hx).2
    intro he
    have h : B.grade (x c) = -B.grade (x c) :=
      (congrArg B.grade (congrFun he c)).trans (B.flip_grade (x c))
    rw [show B.grade (x c) = 0 by omega, abs_zero] at hc
    omega
  obtain ⟨U,hU,hcard,hpair⟩ := halve S f hf hs hn
  have ht : T.card ≤ (Fintype.card J - 1)^p := by
    obtain ⟨j,hj⟩ := B.endpoint ha
    have avoid (x : T) (c : Fin p) : x.val c ≠ j := by
      intro h
      exact (mem_filter.mp x.property).2 ⟨c,by rw [h,hj,abs_of_nonneg (by omega)]⟩
    let embed : T → Fin p → {k : J // k ≠ j} := fun x c => ⟨x.val c,avoid x c⟩
    have hi : Function.Injective embed := by
      intro x y he
      exact Subtype.ext (funext fun c => congrArg Subtype.val (congrFun he c))
    have h := Fintype.card_le_of_injective embed hi
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl (fun k : J => k = j)] at h
    simpa using h
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  refine ⟨U.card,T.card, ?_,ht, (fun i => (e i).val),
    Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · rw [hcard]
    have h : S.card + T.card = (univ : Finset X).card := card_filter_add_card_filter_not good
    rw [h,card_univ,Fintype.card_fun,Fintype.card_fun,B.card]
  · exact fun i j => hpair _ (e i).property _ (e j).property
  · exact fun i => (mem_filter.mp (hU (e i).property)).2

/-- A tensor power can always make the total deletion error as small as required. -/
theorem representatives (ha : 0 < a) (B : AdaptedBasis m a J) {R : ℝ} (hR : 0 < R) :
    ∃ p : ℕ, ∃ D : ℕ, 0 < p ∧ 0 < D ∧
      ((Fintype.card (Fin p → OG m) : ℝ)/2 - D)*R ≤ (D:ℝ)*10 ∧
      ∃ u : Fin D → Fin p → J, Function.Injective u ∧
        (∀ i j, u i ≠ B.flip ∘ u j) ∧ (∀ i, ∃ c, |B.grade (u i c)| = (a:ℤ)) := by
  let N := Fintype.card J
  have hn : 0 < N := by unfold N; rw [B.card]; exact Fintype.card_pos
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hq : ((N-1:ℕ) : ℝ) / N < 1 := by
    rw [div_lt_one hn']
    exact_mod_cast (by omega : N-1 < N)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq
  have hb := ht.eventually_lt_const (by positivity : (0:ℝ) < 10/(R+10))
  obtain ⟨p,hp,h⟩ := ((eventually_gt_atTop 0).and hb).exists
  obtain ⟨D,L,he,hl,u⟩ := representative_words ha B p
  have hc : Fintype.card (Fin p → OG m) = N^p := by
    rw [Fintype.card_fun,Fintype.card_fin,← B.card]
  have hL : (L:ℝ) * (R+10) < (N:ℝ)^p * 10 := by
    rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity),mul_comm (10:ℝ)] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hl : (L:ℝ) ≤ ((N-1:ℕ):ℝ)^p) (by positivity)) h
  have hE : (2:ℝ)*D + L = (N:ℝ)^p := by exact_mod_cast he.trans hc
  have hd : 0 < (D:ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hR.le]
  refine ⟨p,D,hp,by exact_mod_cast hd,?_,u⟩
  rw [hc,Nat.cast_pow,← hE]
  nlinarith

end GaussianLoops.Fluctuation
end

#print axioms GaussianLoops.Fluctuation.representative_words
#print axioms GaussianLoops.Fluctuation.representatives
