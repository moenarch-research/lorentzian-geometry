/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LorentzianGeometry.Lorentz
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Zeeman's theorem: causality determines the geometry

A map is a *causal automorphism* here if it is surjective and preserves chronological precedence in
both directions. It is then a bijection. Nothing else is assumed: it need not be linear or
continuous. The theorem says that in dimension at least three every causal automorphism is an
orthochronous Lorentz transformation followed by a dilation and a translation.

Zeeman (1964) proved this in dimension four, also for a bijection and without continuity, and
remarked that it is false in dimension two; see the tests for a counterexample. The theorem was
announced by Alexandrov in 1950 and proved by Alexandrov and Ovchinnikova in 1953, so it is also
called the Alexandrov–Zeeman theorem. Here the dimension is any cardinal number from three on, and
it may be infinite.

The proof uses that a causal automorphism preserves the relation "the difference is null or zero".

1. It takes null lines to null lines, because three points with null differences are on a line.
2. It takes parallel null lines to parallel null lines. Between two parallel null lines, the
   relation holds for a unique partner of each point, or for no two points, or for all of them.
   Between null lines that are not parallel there is exactly one point for which it holds for no or
   for all points of the other line.
3. So the four corners of a parallelogram with null sides go to the corners of a parallelogram.
   Hence the map is additive along null vectors. This step needs the third dimension.
4. Null vectors generate the space, so the map is affine over the rational numbers, and over the
   real numbers because it preserves the order.
5. A linear map that preserves null vectors multiplies the form by a constant.

## Main results

* `IsLorentzian.exists_mul_of_null`: a linear map that preserves null vectors is a similarity.
* `IsLorentzian.zeeman`: Zeeman's theorem for the chronological order.
* `IsLorentzian.zeeman_causalLE`: the same for the causal order.
* `IsLorentzian.chron_similarity_iff`: the converse.

## References

* E. C. Zeeman, *Causality implies the Lorentz group*, Journal of Mathematical Physics 5 (1964)
* A. D. Alexandrov, *On Lorentz transformations*, Uspekhi Matematicheskikh Nauk 5 (1950), in Russian
* A. D. Alexandrov and V. V. Ovchinnikova, *Remarks on the foundations of the theory of relativity*,
  Vestnik Leningradskogo Universiteta (1953), no. 11, in Russian
-/

@[expose] public section

namespace LorentzianGeometry

open LinearMap (BilinForm)

/-- An additive function on the real numbers that takes nonnegative numbers to nonnegative numbers
is the identity if it takes `1` to `1`. -/
private theorem additive_eq_id {φ : ℝ → ℝ}
    (hadd : ∀ r s, φ (r + s) = φ r + φ s) (hpos : ∀ r, 0 ≤ r → 0 ≤ φ r) (hone : φ 1 = 1) (r : ℝ) :
    φ r = r := by
  let g : ℝ →+ ℝ := AddMonoidHom.mk' φ hadd
  have hmono : ∀ r s, r ≤ s → φ r ≤ φ s := fun r s h => by
    have h1 := hpos (s - r) (sub_nonneg.2 h)
    have h2 := hadd r (s - r)
    rw [add_sub_cancel] at h2
    linarith
  have hrat : ∀ q : ℚ, φ q = q := fun q => by
    have := map_rat_smul g q (1 : ℝ)
    simpa [g, hone, Rat.smul_def] using this
  refine le_antisymm (le_of_forall_lt_rat_imp_le fun q hq => ?_)
    (le_of_forall_rat_lt_imp_le fun q hq => ?_)
  · rw [← hrat q]; exact hmono _ _ hq.le
  · rw [← hrat q]; exact hmono _ _ hq.le

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : BilinForm ℝ V} {t u v w x y a b : V}

namespace IsLorentzian

variable (hB : IsLorentzian B)
include hB

/-! ### Vectors orthogonal to an observer -/

theorem sq_smul_add {t m : V} (ht : B t t = 1) (hm : B m m = -1) (htm : B t m = 0) (p q : ℝ) :
    B (p • t + q • m) (p • t + q • m) = p ^ 2 - q ^ 2 := by
  rw [sq_comb hB.isSymm, ht, hm, htm]; ring

/-- Every vector is a multiple of the unit vector `t` plus an orthogonal vector, which is zero or a
multiple of a spacelike unit vector. -/
theorem exists_decomposition (ht : B t t = 1) (v : V) :
    v = B t v • t ∨ ∃ (r : ℝ) (m : V), B m m = -1 ∧ B t m = 0 ∧ v = B t v • t + r • m := by
  have ht' : Timelike B t := by rw [Timelike, ht]; exact one_pos
  set w := v - B t v • t with hw
  have hvw : v = B t v • t + w := by rw [hw]; module
  have h0 : B t w = 0 := by rw [hw]; simp [ht]
  rcases hB.spacelike_of_orthogonal ht' h0 with h | h
  · exact .inl (by rw [h, add_zero] at hvw; exact hvw)
  · have hr : 0 < √(-B w w) := Real.sqrt_pos.2 (neg_pos.2 h)
    have hr2 : √(-B w w) ^ 2 = -B w w := Real.sq_sqrt (neg_pos.2 h).le
    refine .inr ⟨√(-B w w), (√(-B w w))⁻¹ • w, ?_, by simp [h0], ?_⟩
    · rw [sq_smul, inv_pow, hr2]; have := h.ne; field_simp
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; exact hvw

/-- In dimension at least two there is a spacelike unit vector orthogonal to a timelike one. -/
theorem exists_spacelike_unit (ht : B t t = 1) (hdim : 2 ≤ Module.rank ℝ V) :
    ∃ m, B m m = -1 ∧ B t m = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span ℝ {t} := by
    by_contra! hall
    have h1 : Submodule.span ℝ {t} = ⊤ := eq_top_iff.2 fun v _ => hall v
    have h2 := rank_span_le (R := ℝ) ({t} : Set V)
    rw [h1, rank_top, Cardinal.mk_singleton] at h2
    exact absurd (hdim.trans h2) (by norm_num)
  rcases hB.exists_decomposition ht v with h | ⟨r, m, hm, htm, -⟩
  · exact absurd (h ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t)) hv
  · exact ⟨m, hm, htm⟩

/-- In dimension at least three there is a spacelike unit vector orthogonal to two given orthogonal
unit vectors. -/
theorem exists_third (hdim : 3 ≤ Module.rank ℝ V) {n : V} (h : IsPlaneFrame B t n) :
    ∃ m, B m m = -1 ∧ B t m = 0 ∧ B n m = 0 := by
  have ht' : Timelike B t := by rw [Timelike, h.sq_left]; exact one_pos
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span ℝ {t, n} := by
    by_contra! hall
    have h1 : Submodule.span ℝ {t, n} = ⊤ := eq_top_iff.2 fun v _ => hall v
    have h2 := rank_span_le (R := ℝ) ({t, n} : Set V)
    rw [h1, rank_top] at h2
    have h3 : Cardinal.mk ({t, n} : Set V) ≤ 2 := by
      refine (Cardinal.mk_insert_le).trans ?_
      rw [Cardinal.mk_singleton, one_add_one_eq_two]
    exact absurd (hdim.trans (h2.trans h3)) (by norm_num)
  set w := v - B t v • t + B n v • n with hw
  have hw0 : w ≠ 0 := by
    intro h0
    refine hv ?_
    have : v = B t v • t + (-B n v) • n := by rw [← sub_eq_zero, ← h0, hw]; module
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have h1 : B t w = 0 := by rw [hw]; simp [h.sq_left, h.orthogonal]
  have h2 : B n w = 0 := by rw [hw]; simp [h.sq_right, hB.symm n t, h.orthogonal]
  have h3 := hB.neg_of_orthogonal ht' h1 hw0
  refine ⟨(√(-B w w))⁻¹ • w, ?_, by simp [h1], by simp [h2]⟩
  rw [sq_smul, inv_pow, Real.sq_sqrt (neg_pos.2 h3).le]
  have := h3.ne; field_simp

/-! ### Linear maps that preserve null vectors -/

/-- A linear map that takes null vectors to null vectors or zero multiplies the form by a
constant. The dimension is arbitrary. -/
theorem exists_mul_of_null (f : V →ₗ[ℝ] V) (h : ∀ v, B v v = 0 → B (f v) (f v) = 0) :
    ∃ c : ℝ, ∀ u v, B (f u) (f v) = c * B u v := by
  obtain ⟨e, he, -⟩ := hB.exists_pos
  obtain ⟨r, -, ht⟩ := exists_unit he
  generalize r • e = t at ht
  have key : ∀ v, B (f v) (f v) = B (f t) (f t) * B v v := by
    intro v
    rcases hB.exists_decomposition ht v with hv | ⟨s, m, hm, htm, hv⟩
    · rw [hv, map_smul, sq_smul, sq_smul, ht]; ring
    · have h1 := h ((1 : ℝ) • t + (1 : ℝ) • m) (by rw [hB.sq_smul_add ht hm htm]; ring)
      have h2 := h ((1 : ℝ) • t + (-1 : ℝ) • m) (by rw [hB.sq_smul_add ht hm htm]; ring)
      rw [map_add, map_smul, map_smul, sq_comb hB.isSymm] at h1 h2
      have h3 : B (f t) (f m) = 0 := by linarith
      have h4 : B (f m) (f m) = -B (f t) (f t) := by linarith
      rw [hv, map_add, map_smul, map_smul, sq_comb hB.isSymm, h3, h4, hB.sq_smul_add ht hm htm]
      ring
  refine ⟨B (f t) (f t), fun u v => ?_⟩
  have h1 := key (u + v)
  rw [map_add, sq_add hB.isSymm, sq_add hB.isSymm, key u, key v] at h1
  linarith

/-! ### Bijections that preserve null separation -/

section NullPreserving

variable (f : V ≃ V)
  (hN : ∀ x y, B (f y - f x) (f y - f x) = 0 ↔ B (y - x) (y - x) = 0)
include hN

/-- Three points with null differences are on a line, and so are their images. -/
theorem exists_smul_map (ha : Null B a) (x : V) (s : ℝ) :
    ∃ c : ℝ, f (x + s • a) - f x = c • (f (x + a) - f x) := by
  have h1 : B (f (x + a) - f x) (f (x + a) - f x) = 0 := by rw [hN, add_sub_cancel_left, ha.2]
  have h0 : f (x + a) - f x ≠ 0 := sub_ne_zero.2 fun h => ha.1 (by simpa using f.injective h)
  have h2 : B (f (x + s • a) - f x) (f (x + s • a) - f x) = 0 := by
    rw [hN, add_sub_cancel_left, sq_smul, ha.2, mul_zero]
  by_cases h3 : f (x + s • a) - f x = 0
  · exact ⟨0, by rw [h3, zero_smul]⟩
  have h4 : B (f (x + s • a) - f (x + a)) (f (x + s • a) - f (x + a)) = 0 := by
    have : x + s • a - (x + a) = (s - 1) • a := by module
    rw [hN, this, sq_smul, ha.2, mul_zero]
  refine hB.exists_smul_of_causal_of_orthogonal ⟨h0, h1.ge⟩ ⟨h3, h2.ge⟩ ?_
  have h5 : f (x + s • a) - f (x + a) =
      (1 : ℝ) • (f (x + s • a) - f x) + (-1 : ℝ) • (f (x + a) - f x) := by module
  rw [h5, sq_comb hB.isSymm, h1, h2] at h4
  rw [hB.symm]; linarith

/-- Every point of the image line is the image of a point of the line. -/
theorem exists_map_eq (ha : Null B a) (x : V) (c : ℝ) :
    ∃ s : ℝ, f (x + s • a) = f x + c • (f (x + a) - f x) := by
  have hN' : ∀ x y, B (f.symm y - f.symm x) (f.symm y - f.symm x) = 0 ↔
      B (y - x) (y - x) = 0 := fun x y => by
    rw [← hN, f.apply_symm_apply, f.apply_symm_apply]
  have h0 : f (x + a) - f x ≠ 0 := sub_ne_zero.2 fun h => ha.1 (by simpa using f.injective h)
  have h1 : B (f (x + a) - f x) (f (x + a) - f x) = 0 := by rw [hN, add_sub_cancel_left, ha.2]
  obtain ⟨s, hs⟩ := hB.exists_smul_map f.symm hN' ⟨h0, h1⟩ (f x) c
  rw [add_sub_cancel, f.symm_apply_apply, f.symm_apply_apply, add_sub_cancel_left,
    sub_eq_iff_eq_add'] at hs
  exact ⟨s, by rw [← hs, f.apply_symm_apply]⟩

/-- Parallel null lines go to parallel null lines. -/
theorem exists_parallel (ha : Null B a) (x y : V) :
    ∃ c : ℝ, f (y + a) - f y = c • (f (x + a) - f x) := by
  have hne : ∀ z, f (z + a) - f z ≠ 0 := fun z =>
    sub_ne_zero.2 fun h => ha.1 (by simpa using f.injective h)
  have hnull : ∀ z, B (f (z + a) - f z) (f (z + a) - f z) = 0 := fun z => by
    rw [hN, add_sub_cancel_left, ha.2]
  by_contra! hpar
  have hβγ : B (f (x + a) - f x) (f (y + a) - f y) ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ :=
      hB.exists_smul_of_causal_of_orthogonal ⟨hne x, (hnull x).ge⟩ ⟨hne y, (hnull y).ge⟩ h0
    exact hpar c hc
  -- The relation between the points of the two image lines.
  have himg : ∀ s t : ℝ, B (f y + t • (f (y + a) - f y) - (f x + s • (f (x + a) - f x)))
      (f y + t • (f (y + a) - f y) - (f x + s • (f (x + a) - f x))) =
      B (f y - f x) (f y - f x) - 2 * s * B (f y - f x) (f (x + a) - f x) +
        2 * t * (B (f y - f x) (f (y + a) - f y) -
          s * B (f (x + a) - f x) (f (y + a) - f y)) := by
    intro s t
    have e : f y + t • (f (y + a) - f y) - (f x + s • (f (x + a) - f x)) =
      (f y - f x) + (t • (f (y + a) - f y) + (-s) • (f (x + a) - f x)) := by module
    rw [e, sq_add hB.isSymm, sq_comb hB.isSymm, hnull x, hnull y, map_add, map_smul, map_smul,
      hB.symm (f (y + a) - f y) (f (x + a) - f x)]
    simp only [smul_eq_mul]; ring
  -- The relation between the points of the two given lines.
  have hsrc : ∀ s t : ℝ, B (y + t • a - (x + s • a)) (y + t • a - (x + s • a)) =
      B (y - x) (y - x) + 2 * (t - s) * B (y - x) a := by
    intro s t
    have e : y + t • a - (x + s • a) = (y - x) + (t - s) • a := by module
    rw [e, sq_add hB.isSymm, sq_smul, ha.2, map_smul, smul_eq_mul]; ring
  -- The exceptional parameter of the first image line.
  set s₀ := B (f y - f x) (f (y + a) - f y) / B (f (x + a) - f x) (f (y + a) - f y) with hs₀
  have hs₀' : B (f y - f x) (f (y + a) - f y) -
      s₀ * B (f (x + a) - f x) (f (y + a) - f y) = 0 := by
    rw [hs₀, div_mul_cancel₀ _ hβγ, sub_self]
  have hs₁ : B (f y - f x) (f (y + a) - f y) -
      (s₀ + 1) * B (f (x + a) - f x) (f (y + a) - f y) ≠ 0 := by
    rw [add_mul, one_mul, ← sub_sub, hs₀', zero_sub]; exact neg_ne_zero.2 hβγ
  by_cases hya : B (y - x) a = 0
  · -- The relation holds for all pairs or for no pair of points of the given lines.
    obtain ⟨s, hs⟩ := hB.exists_map_eq f hN ha x (s₀ + 1)
    set k := B (f y - f x) (f (y + a) - f y) -
      (s₀ + 1) * B (f (x + a) - f x) (f (y + a) - f y) with hk
    set q := B (f y - f x) (f y - f x) - 2 * (s₀ + 1) * B (f y - f x) (f (x + a) - f x) with hq
    obtain ⟨r, hr⟩ := hB.exists_map_eq f hN ha y (-q / (2 * k))
    obtain ⟨r', hr'⟩ := hB.exists_map_eq f hN ha y (-q / (2 * k) + 1)
    have h1 := hN (x + s • a) (y + r • a)
    have h2 := hN (x + s • a) (y + r' • a)
    rw [hs, hr, himg, hsrc, hya, ← hk, ← hq] at h1
    rw [hs, hr', himg, hsrc, hya, ← hk, ← hq] at h2
    have h3 := h1.1 (by field_simp; ring)
    have h4 := h2.2 (by simpa using h3)
    have h5 : q + 2 * (-q / (2 * k) + 1) * k = 2 * k := by field_simp; ring
    rw [h5] at h4
    exact hs₁ (by linarith)
  · -- Each point of a given line has a unique partner.
    obtain ⟨s, hs⟩ := hB.exists_map_eq f hN ha x s₀
    set r := s - B (y - x) (y - x) / (2 * B (y - x) a) with hr
    have h1 : B (y + r • a - (x + s • a)) (y + r • a - (x + s • a)) = 0 := by
      rw [hsrc, hr]; field_simp; ring
    obtain ⟨c, hc⟩ := hB.exists_smul_map f hN ha y r
    obtain ⟨r', hr'⟩ := hB.exists_map_eq f hN ha y (c + 1)
    have hc' : f (y + r • a) = f y + c • (f (y + a) - f y) := by rw [← hc]; abel
    have h2 := (hN _ _).2 h1
    rw [hs, hc', himg, hs₀', mul_zero, add_zero] at h2
    have h3 := (hN (x + s • a) (y + r' • a)).1 (by
      rw [hs, hr', himg, hs₀', mul_zero, add_zero, h2])
    rw [hsrc] at h1 h3
    have h4 : r' = r := by
      have : (r' - r) * B (y - x) a = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero_iff_right hya).1 this)
    rw [h4, hc'] at hr'
    have h5 : (1 : ℝ) • (f (y + a) - f y) = 0 := by
      have := sub_eq_zero.2 hr'
      rw [← neg_eq_zero, ← this]; module
    exact hne y (by simpa using h5)

/-- The image of a parallelogram with null sides is a parallelogram. -/
theorem map_add_add (ha : B a a = 0) (hb : B b b = 0) (hab : B a b ≠ 0) (x : V) :
    f (x + b + a) - f (x + b) = f (x + a) - f x := by
  have ha' : Null B a := ⟨by rintro rfl; simp at hab, ha⟩
  have hb' : Null B b := ⟨by rintro rfl; simp at hab, hb⟩
  obtain ⟨c, hc⟩ := hB.exists_parallel f hN ha' x (x + b)
  obtain ⟨d, hd⟩ := hB.exists_parallel f hN hb' x (x + a)
  have h1 : B (f (x + a) - f x) (f (x + a) - f x) = 0 := by rw [hN, add_sub_cancel_left, ha]
  have h2 : B (f (x + b) - f x) (f (x + b) - f x) = 0 := by rw [hN, add_sub_cancel_left, hb]
  have h3 : B (f (x + a) - f x) (f (x + b) - f x) ≠ 0 := by
    intro h0
    have h4 : B (f (x + b) - f (x + a)) (f (x + b) - f (x + a)) = 0 := by
      have e : f (x + b) - f (x + a) =
        (1 : ℝ) • (f (x + b) - f x) + (-1 : ℝ) • (f (x + a) - f x) := by module
      rw [e, sq_comb hB.isSymm, h1, h2, hB.symm, h0]; ring
    have e : x + b - (x + a) = (1 : ℝ) • b + (-1 : ℝ) • a := by module
    rw [hN, e, sq_comb hB.isSymm, ha, hb, hB.symm] at h4
    exact hab (by linarith)
  -- Compare both ways to reach the fourth corner.
  have h5 : (c - 1) • (f (x + a) - f x) = (d - 1) • (f (x + b) - f x) := by
    rw [sub_smul, sub_smul, ← hc, ← hd, add_right_comm x b a]; module
  have h6 := congrArg (B (f (x + b) - f x)) h5
  rw [map_smul, map_smul, h2, smul_zero, smul_eq_mul, hB.symm] at h6
  have h7 : c = 1 := sub_eq_zero.1 ((mul_eq_zero_iff_right h3).1 h6)
  rw [hc, h7, one_smul]

/-- In dimension at least three, the increment along a null vector does not depend on the point. -/
theorem map_add_null (hdim : 3 ≤ Module.rank ℝ V) (ha : Null B a) (x : V) :
    f (x + a) - f x = f a - f 0 := by
  -- The vectors by which one can move the starting point form a subgroup.
  let S : AddSubgroup V :=
    { carrier := {b | ∀ x, f (x + b + a) - f (x + b) = f (x + a) - f x}
      zero_mem' := fun x => by simp
      add_mem' := fun {b c} hb hc x => by rw [← add_assoc, hc, hb]
      neg_mem' := fun {b} hb x => by have := hb (x + -b); simpa using this.symm }
  suffices hS : ∀ d, d ∈ S by have := hS x 0; simpa using this
  have hmem : ∀ b, B b b = 0 → B a b ≠ 0 → b ∈ S := fun b hb hab x =>
    hB.map_add_add f hN ha.2 hb hab x
  obtain ⟨e, he, -⟩ := hB.exists_pos
  obtain ⟨r, -, ht⟩ := exists_unit he
  generalize r • e = t at ht
  have ht' : Timelike B t := by rw [Timelike, ht]; exact one_pos
  have hta : B t a ≠ 0 := hB.ne_zero_of_causal ht' ha.causal
  -- Write `a` as a multiple of `t + n`.
  set n := (B t a)⁻¹ • a + (-1 : ℝ) • t with hn
  have han : a = B t a • (t + n) := by
    have : t + n = (B t a)⁻¹ • a := by rw [hn]; module
    rw [this, smul_smul, mul_inv_cancel₀ hta, one_smul]
  have hframe : IsPlaneFrame B t n := by
    refine ⟨ht, ?_, ?_⟩
    · rw [hn, sq_comb hB.isSymm, ha.2, hB.symm a t, ht]; field_simp; ring
    · rw [hn, map_add, map_smul, map_smul, ht]; simp [hta]
  have hplus : ∀ m, B m m = -1 → B t m = 0 → m ≠ n → ∀ c : ℝ, c • (t + m) ∈ S := by
    intro m hm htm hmn c
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul]; exact zero_mem S
    refine hmem _ ?_ ?_
    · rw [sq_smul, sq_add hB.isSymm, ht, hm, htm]; ring
    · have h1 : B (m - n) (m - n) < 0 :=
        hB.neg_of_orthogonal ht' (by rw [map_sub, htm, hframe.orthogonal, sub_zero])
          (sub_ne_zero.2 hmn)
      have h2 : B (m - n) (m - n) = -2 - 2 * B n m := by
        have : m - n = (1 : ℝ) • m + (-1 : ℝ) • n := by module
        rw [this, sq_comb hB.isSymm, hm, hframe.sq_right, hB.symm m n]; ring
      have h3 : B a (c • (t + m)) = B t a * c * (1 + B n m) := by
        conv_lhs => rw [han]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ht,
          htm, hB.symm n t, hframe.orthogonal]
        ring
      rw [h3]
      exact mul_ne_zero (mul_ne_zero hta hc) (by linarith)
  obtain ⟨m, hm, htm, hnm⟩ := hB.exists_third hdim hframe
  have hsq : ∀ m, B (-m) (-m) = B m m := fun m => by simp
  have hmn : m ≠ n := by
    rintro rfl; rw [hm] at hnm; norm_num at hnm
  have hmn' : -m ≠ n := by
    intro h0
    rw [← h0, map_neg, LinearMap.neg_apply, hm] at hnm; norm_num at hnm
  have hnn : -n ≠ n := by
    intro h
    have h1 := hframe.sq_right
    have h2 : B (-n) n = B n n := by rw [h]
    rw [map_neg, LinearMap.neg_apply, h1] at h2; norm_num at h2
  have hSt : ∀ c : ℝ, c • t ∈ S := fun c => by
    have h1 := add_mem (hplus m hm htm hmn (c / 2))
      (hplus (-m) (by rw [hsq, hm]) (by rw [map_neg, htm, neg_zero]) hmn' (c / 2))
    have e : (c / 2) • (t + m) + (c / 2) • (t + -m) = c • t := by module
    rwa [e] at h1
  have hSm : ∀ m, B m m = -1 → B t m = 0 → ∀ c : ℝ, c • m ∈ S := by
    intro m hm htm c
    by_cases h : m = n
    · have h1 := sub_mem (hSt c) (hplus (-m) (by rw [hsq, hm]) (by rw [map_neg, htm, neg_zero])
        (by rw [h]; exact hnn) c)
      have e : c • t - c • (t + -m) = c • m := by module
      rwa [e] at h1
    · have h1 := sub_mem (hplus m hm htm h c) (hSt c)
      have e : c • (t + m) - c • t = c • m := by module
      rwa [e] at h1
  intro d
  rcases hB.exists_decomposition ht d with hd | ⟨r, m, hm, htm, hd⟩
  · rw [hd]; exact hSt _
  · rw [hd]; exact add_mem (hSt _) (hSm m hm htm r)

end NullPreserving

/-- In dimension at least two every vector is a sum of two vectors with square zero. -/
theorem exists_null_add_null (hdim : 2 ≤ Module.rank ℝ V) (d : V) :
    ∃ p q, B p p = 0 ∧ B q q = 0 ∧ d = p + q := by
  obtain ⟨e, he, -⟩ := hB.exists_pos
  obtain ⟨r, -, ht⟩ := exists_unit he
  generalize r • e = t at ht
  have key : ∀ (m : V) (r c : ℝ), B m m = -1 → B t m = 0 → d = c • t + r • m →
      ∃ p q, B p p = 0 ∧ B q q = 0 ∧ d = p + q := by
    intro m r c hm htm hd
    refine ⟨((c + r) / 2) • t + ((c + r) / 2) • m, ((c - r) / 2) • t + (-((c - r) / 2)) • m,
      ?_, ?_, ?_⟩
    · rw [hB.sq_smul_add ht hm htm]; ring
    · rw [hB.sq_smul_add ht hm htm]; ring
    · rw [hd]; module
  rcases hB.exists_decomposition ht d with hd | ⟨r, m, hm, htm, hd⟩
  · -- Any spacelike unit vector will do.
    obtain ⟨m, hm, htm⟩ := hB.exists_spacelike_unit ht hdim
    exact key m 0 (B t d) hm htm (by rw [zero_smul, add_zero]; exact hd)
  · exact key m r _ hm htm hd

/-- Null separation is determined by the chronological order, since the causal order is. -/
theorem null_iff_of_chron (ht : Timelike B t) (x y : V) :
    B (y - x) (y - x) = 0 ↔
      CausalLE B t x y ∧ ¬ Chron B t x y ∨ CausalLE B t y x ∧ ¬ Chron B t y x := by
  have hswap : B (x - y) (x - y) = B (y - x) (y - x) := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  constructor
  · intro h
    rcases mem_or_neg_mem_causalCone (t := t) h.ge with h1 | h1
    · exact .inl ⟨h1, fun h2 => h2.1.ne' h⟩
    · rw [neg_sub] at h1
      exact .inr ⟨h1, fun h2 => h2.1.ne' (hswap.trans h)⟩
  · have key : ∀ x y, CausalLE B t x y ∧ ¬ Chron B t x y → B (y - x) (y - x) = 0 := by
      rintro x y ⟨h1, h2⟩
      rcases (hB.causalLE_iff_chron_or ht).1 h1 with h | rfl | h
      · exact absurd h h2
      · simp
      · exact h.1.2
    rintro (h | h)
    · exact key x y h
    · rw [← hswap]; exact key y x h

/-- Zeeman's theorem, also called the Alexandrov–Zeeman theorem. In dimension at least
three every surjective map that preserves the chronological order in both directions is an
orthochronous Lorentz transformation followed by a dilation and a translation. The dimension may be
infinite. -/
theorem zeeman (ht : Timelike B t) (hdim : 3 ≤ Module.rank ℝ V) {f : V → V}
    (hs : Function.Surjective f) (h : ∀ x y, Chron B t (f x) (f y) ↔ Chron B t x y) :
    ∃ g ∈ hB.orthochronous ht, ∃ c : ℝ, 0 < c ∧ ∀ x, f x = c • g x + f 0 := by
  have hcausal : ∀ x y, CausalLE B t (f x) (f y) ↔ CausalLE B t x y := fun x y => by
    rw [hB.causalLE_iff_forall_chron ht, hB.causalLE_iff_forall_chron ht, hs.forall]
    simp only [h]
  have hinj : Function.Injective f := fun x y hxy =>
    hB.causalLE_antisymm ht ((hcausal x y).1 (hxy ▸ .refl _)) ((hcausal y x).1 (hxy ▸ .refl _))
  let F : V ≃ V := Equiv.ofBijective f ⟨hinj, hs⟩
  have hN : ∀ x y, B (F y - F x) (F y - F x) = 0 ↔ B (y - x) (y - x) = 0 := fun x y => by
    rw [hB.null_iff_of_chron ht, hB.null_iff_of_chron ht]
    change CausalLE B t (f x) (f y) ∧ ¬ Chron B t (f x) (f y) ∨
      CausalLE B t (f y) (f x) ∧ ¬ Chron B t (f y) (f x) ↔ _
    rw [hcausal, hcausal, h, h]
  set k : V → V := fun x => f x - f 0 with hk
  have hk0 : k 0 = 0 := sub_self _
  -- The map is additive.
  have hnull : ∀ a, B a a = 0 → ∀ x, k (x + a) = k x + k a := by
    intro a ha x
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [add_zero, hk0, add_zero]
    have h1 : f (x + a) - f x = f a - f 0 := hB.map_add_null F hN hdim ⟨ha0, ha⟩ x
    simp only [hk]; rw [← h1]; abel
  have hadd : ∀ x d, k (x + d) = k x + k d := by
    intro x d
    obtain ⟨p, q, hp, hq, rfl⟩ := hB.exists_null_add_null (le_trans (by norm_num) hdim) d
    rw [← add_assoc, hnull q hq, hnull p hp, hnull q hq, add_assoc]
  have hkc : ∀ x, k x ∈ causalCone B t ↔ x ∈ causalCone B t := fun x => by
    have := hcausal 0 x
    rwa [CausalLE, CausalLE, sub_zero] at this
  have hkinj : Function.Injective k := fun x y hxy => hinj (sub_left_injective hxy)
  -- It commutes with multiplication on null lines.
  have hfut : ∀ a, B a a = 0 → a ∈ causalCone B t → ∀ s : ℝ, k (s • a) = s • k a := by
    intro a ha hat s
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [smul_zero, hk0, smul_zero]
    have hka0 : k a ≠ 0 := fun h0 => ha0 (hkinj (h0.trans hk0.symm))
    have hex : ∀ s : ℝ, ∃ c : ℝ, k (s • a) = c • k a := fun s => by
      obtain ⟨c, hc⟩ := hB.exists_smul_map F hN ⟨ha0, ha⟩ 0 s
      rw [zero_add, zero_add] at hc
      exact ⟨c, hc⟩
    choose φ hφ using hex
    have hcancel : ∀ r s : ℝ, r • k a = s • k a → r = s := fun r s h =>
      smul_left_injective ℝ hka0 h
    have h1 : φ 1 = 1 := hcancel _ _ (by rw [← hφ, one_smul, one_smul])
    have h2 : ∀ r s, φ (r + s) = φ r + φ s := fun r s =>
      hcancel _ _ (by rw [← hφ, add_smul, hadd, hφ, hφ, add_smul])
    have h3 : ∀ r, 0 ≤ r → 0 ≤ φ r := by
      intro r hr
      by_contra! hneg
      have h4 := (hkc (r • a)).2 (smul_mem_causalCone hr hat)
      have h5 := smul_mem_causalCone (neg_nonneg.2 hneg.le) ((hkc a).2 hat)
      rw [neg_smul, ← hφ] at h5
      have h6 := hB.eq_zero_of_mem_of_neg_mem ht h4 h5
      rw [hφ] at h6
      exact smul_ne_zero hneg.ne hka0 h6
    rw [hφ s, additive_eq_id h2 h3 h1]
  have hneg : ∀ x, k (-x) = -k x := fun x => by
    have := hadd (-x) x
    rw [neg_add_cancel, hk0] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have hnull' : ∀ a, B a a = 0 → ∀ s : ℝ, k (s • a) = s • k a := by
    intro a ha s
    rcases mem_or_neg_mem_causalCone (t := t) ha.ge with h1 | h1
    · exact hfut a ha h1 s
    · have h2 := hfut (-a) (by simpa using ha) h1 s
      rw [smul_neg, hneg, hneg, smul_neg] at h2
      exact neg_injective h2
  have hsmul : ∀ (s : ℝ) x, k (s • x) = s • k x := by
    intro s x
    obtain ⟨p, q, hp, hq, rfl⟩ := hB.exists_null_add_null (le_trans (by norm_num) hdim) x
    rw [smul_add, hadd, hadd, hnull' p hp, hnull' q hq, smul_add]
  let l : V →ₗ[ℝ] V := { toFun := k, map_add' := hadd, map_smul' := hsmul }
  have hlb : Function.Bijective l :=
    ⟨hkinj, fun y => (hs (y + f 0)).imp fun x hx => show f x - f 0 = y by rw [hx]; abel⟩
  -- A linear map that preserves null vectors is a similarity.
  obtain ⟨c, hc⟩ := hB.exists_mul_of_null l fun v hv => by
    have := (hN 0 v).2 (by rw [sub_zero]; exact hv)
    exact this
  have hlt : l t ∈ timeCone B t := by
    have := (h 0 t).2 (by rw [Chron, sub_zero]; exact self_mem_timeCone ht)
    exact this
  have hcpos : 0 < c := by
    have h1 := hlt.1
    rw [hc] at h1
    exact pos_of_mul_pos_left h1 ht.le
  have hr : 0 < √c := Real.sqrt_pos.2 hcpos
  let g : V ≃ₗ[ℝ] V :=
    (LinearEquiv.ofBijective l hlb).trans (LinearEquiv.smulOfNeZero ℝ V (√c)⁻¹ (by positivity))
  have hg : ∀ x, g x = (√c)⁻¹ • l x := fun x => rfl
  refine ⟨g, ⟨fun u v => ?_, ?_⟩, √c, hr, fun x => ?_⟩
  · rw [hg, hg, map_smul, map_smul, LinearMap.smul_apply, hc, smul_eq_mul, smul_eq_mul]
    have := Real.mul_self_sqrt hcpos.le
    field_simp
    rw [sq, this]
  · rw [hg, map_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 hr) hlt.2
  · rw [hg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    change f x = f x - f 0 + f 0
    abel

/-- In dimension at least two the chronological order is determined by the causal order: `x ≪ y`
holds if and only if `x ≤ y` and two events between `x` and `y` are not comparable. -/
theorem chron_iff_exists_incomparable (ht : Timelike B t) (hdim : 2 ≤ Module.rank ℝ V) :
    Chron B t x y ↔ CausalLE B t x y ∧ ∃ z w, (CausalLE B t x z ∧ CausalLE B t z y) ∧
      (CausalLE B t x w ∧ CausalLE B t w y) ∧ ¬ CausalLE B t z w ∧ ¬ CausalLE B t w z := by
  constructor
  · intro h
    refine ⟨h.causalLE, ?_⟩
    set d := y - x with hd
    obtain ⟨r, hr, hr1⟩ := exists_unit h.1
    obtain ⟨m, hm, hdm⟩ := hB.exists_spacelike_unit hr1 hdim
    -- The two events are the ends of the light rays that meet halfway to the side.
    have hside : ∀ q : ℝ, q ^ 2 = 1 →
        (2⁻¹ : ℝ) • d + (q * (2 * r)⁻¹) • m ∈ causalCone B t := by
      intro q hq
      have hdu : d ∈ timeCone B t := h
      have hdm' : B d m = 0 := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hdm
        exact (mul_eq_zero_iff_left hr.ne').1 hdm
      have hdd : r ^ 2 * B d d = 1 := by rw [← sq_smul]; exact hr1
      rw [← hB.causalCone_eq ht hdu]
      refine ⟨?_, ?_⟩
      · rw [sq_comb hB.isSymm, hdm', hm, mul_pow, hq]
        have : (2 : ℝ)⁻¹ ^ 2 * B d d = 1 * (2 * r)⁻¹ ^ 2 := by field_simp; linarith
        rw [this]; linarith
      · have h1 : B d ((2⁻¹ : ℝ) • d + (q * (2 * r)⁻¹) • m) = 2⁻¹ * B d d := by simp [hdm']
        have h2 : 0 < B d d := hdu.1
        rw [h1]; positivity
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have hinc : ∀ c : ℝ, c ≠ 0 → c • m ∉ causalCone B t := fun c hc h1 => by
      have h2 := h1.1
      rw [sq_smul, hm] at h2
      nlinarith [pow_pos (abs_pos.2 hc) 2, sq_abs c]
    refine ⟨x + ((2⁻¹ : ℝ) • d + (1 * (2 * r)⁻¹) • m),
      x + ((2⁻¹ : ℝ) • d + (-1 * (2 * r)⁻¹) • m), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [CausalLE, add_sub_cancel_left]; exact hside 1 (by norm_num)
    · have e : y - (x + ((2⁻¹ : ℝ) • d + (1 * (2 * r)⁻¹) • m)) =
        (2⁻¹ : ℝ) • d + (-1 * (2 * r)⁻¹) • m := by rw [hd]; module
      rw [CausalLE, e]; exact hside (-1) (by norm_num)
    · rw [CausalLE, add_sub_cancel_left]; exact hside (-1) (by norm_num)
    · have e : y - (x + ((2⁻¹ : ℝ) • d + (-1 * (2 * r)⁻¹) • m)) =
        (2⁻¹ : ℝ) • d + (1 * (2 * r)⁻¹) • m := by rw [hd]; module
      rw [CausalLE, e]; exact hside 1 (by norm_num)
    · have e : x + ((2⁻¹ : ℝ) • d + (-1 * (2 * r)⁻¹) • m) -
        (x + ((2⁻¹ : ℝ) • d + (1 * (2 * r)⁻¹) • m)) = (-r⁻¹) • m := by
        have : -r⁻¹ = -1 * (2 * r)⁻¹ - 1 * (2 * r)⁻¹ := by field_simp; norm_num
        rw [this]; module
      rw [CausalLE, e]; exact hinc _ (neg_ne_zero.2 (inv_ne_zero hr.ne'))
    · have e : x + ((2⁻¹ : ℝ) • d + (1 * (2 * r)⁻¹) • m) -
        (x + ((2⁻¹ : ℝ) • d + (-1 * (2 * r)⁻¹) • m)) = r⁻¹ • m := by
        have : r⁻¹ = 1 * (2 * r)⁻¹ - -1 * (2 * r)⁻¹ := by field_simp; norm_num
        rw [this]; module
      rw [CausalLE, e]; exact hinc _ (inv_ne_zero hr.ne')
  · rintro ⟨h, z, w, ⟨hxz, hzy⟩, ⟨hxw, hwy⟩, hzw, hwz⟩
    by_contra hn
    have h0 : B (y - x) (y - x) = 0 := (hB.null_iff_of_chron ht x y).2 (.inl ⟨h, hn⟩)
    -- All events between `x` and `y` are on the null line through both.
    have hline : ∀ z, CausalLE B t x z → CausalLE B t z y →
        ∃ c : ℝ, z = x + c • (y - x) := by
      intro z hxz hzy
      rcases eq_or_ne (z - x) 0 with h1 | h1
      · exact ⟨0, by rw [zero_smul, add_zero]; exact sub_eq_zero.1 h1⟩
      obtain ⟨c, hc⟩ := hB.exists_smul_of_add_null ht hxz hzy h1 (by
        rw [add_comm, sub_add_sub_cancel]; exact h0)
      have hsum : y - x = (1 + c) • (z - x) := by
        rw [add_smul, one_smul, ← hc]; abel
      have h2 : 1 + c ≠ 0 := by
        intro h3
        rw [h3, zero_smul] at hsum
        have := sub_eq_zero.1 hsum
        subst this
        exact h1 (sub_eq_zero.2 (hB.causalLE_antisymm ht hzy hxz))
      exact ⟨(1 + c)⁻¹, by rw [hsum, smul_smul, inv_mul_cancel₀ h2, one_smul]; abel⟩
    obtain ⟨p, rfl⟩ := hline z hxz hzy
    obtain ⟨q, rfl⟩ := hline w hxw hwy
    have hd : ∀ p q : ℝ, p ≤ q → CausalLE B t (x + p • (y - x)) (x + q • (y - x)) := by
      intro p q hpq
      have e : x + q • (y - x) - (x + p • (y - x)) = (q - p) • (y - x) := by module
      rw [CausalLE, e]; exact smul_mem_causalCone (sub_nonneg.2 hpq) h
    rcases le_total p q with h1 | h1
    exacts [hzw (hd p q h1), hwz (hd q p h1)]

/-- Zeeman's theorem for the causal order: in dimension at least three every surjective map that
preserves the causal order in both directions is an orthochronous Lorentz transformation followed by
a dilation and a translation. -/
theorem zeeman_causalLE (ht : Timelike B t) (hdim : 3 ≤ Module.rank ℝ V) {f : V → V}
    (hs : Function.Surjective f) (h : ∀ x y, CausalLE B t (f x) (f y) ↔ CausalLE B t x y) :
    ∃ g ∈ hB.orthochronous ht, ∃ c : ℝ, 0 < c ∧ ∀ x, f x = c • g x + f 0 := by
  refine hB.zeeman ht hdim hs fun x y => ?_
  have h2 : 2 ≤ Module.rank ℝ V := le_trans (by norm_num) hdim
  rw [hB.chron_iff_exists_incomparable ht h2, hB.chron_iff_exists_incomparable ht h2]
  refine and_congr (h x y) ?_
  rw [hs.exists]
  refine exists_congr fun z => ?_
  rw [hs.exists]
  simp only [h]

/-- The converse of Zeeman's theorem, in any dimension: an orthochronous Lorentz transformation
followed by a dilation and a translation preserves the chronological order in both directions. -/
theorem chron_similarity_iff (ht : Timelike B t) {g : V ≃ₗ[ℝ] V} (hg : g ∈ hB.orthochronous ht)
    {c : ℝ} (hc : 0 < c) (z : V) :
    Chron B t (c • g x + z) (c • g y + z) ↔ Chron B t x y := by
  rw [chron_add_right, ← hB.chron_map_iff ht hg (x := x) (y := y), Chron, ← smul_sub, Chron]
  refine ⟨fun h => ?_, smul_mem_timeCone hc⟩
  have := smul_mem_timeCone (inv_pos.2 hc) h
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

end IsLorentzian

end LorentzianGeometry
