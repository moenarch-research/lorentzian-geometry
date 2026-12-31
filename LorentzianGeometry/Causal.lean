/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LorentzianGeometry.Cone
public import Mathlib.Order.Defs.Unbundled

/-!
# The causal order

Points of the affine space over `V` are called *events*. As usual for Minkowski space, events are
written as vectors, and only differences of events matter.

The event `x` *chronologically precedes* `y`, written `x ≪ y` in the literature, if `y - x` is
future timelike. It *causally precedes* `y`, written `x ≤ y`, if `y - x` is future causal or zero.
The future is given by a timelike vector `t`.

An observer (inertial frame) is given by a future timelike vector `u`. It gives the event `x` the
time coordinate `B u x`, up to a constant factor. Two events are simultaneous for it if their time
coordinates are equal. So in this file *before*, *after* and *simultaneous* for an observer are
statements about the numbers `B u x`. They do not say when light from the events reaches somebody.

## Main results

* `IsLorentzian.isPartialOrder_causalLE`, `IsLorentzian.isStrictOrder_chron`
* `IsLorentzian.chron_of_chron_of_causalLE`: the push-up property.
* `IsLorentzian.causalLE_iff_forall_chron`: the causal order is determined by the chronological one.
  For the opposite direction see `IsLorentzian.chron_iff_exists_incomparable`.
* `IsLorentzian.exists_simultaneous_iff`: two events are simultaneous for some observer if and only
  if their difference is spacelike or zero.
* `IsLorentzian.causalLE_and_ne_iff`: one event is before another for all observers if and only if
  it causally precedes it.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983
* E. C. Zeeman, *Causality implies the Lorentz group*, Journal of Mathematical Physics 5 (1964)
-/

@[expose] public section

namespace LorentzianGeometry

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Chronological precedence `x ≪ y`: the vector from `x` to `y` is future timelike. -/
def Chron (B : BilinForm ℝ V) (t x y : V) : Prop := y - x ∈ timeCone B t

/-- Causal precedence `x ≤ y`: the vector from `x` to `y` is future causal, or zero. -/
def CausalLE (B : BilinForm ℝ V) (t x y : V) : Prop := y - x ∈ causalCone B t

variable {B : BilinForm ℝ V} {t u x y z : V}

/-- Chronological precedence implies causal precedence. -/
theorem Chron.causalLE (h : Chron B t x y) : CausalLE B t x y := timeCone_subset_causalCone h

/-- Every event causally precedes itself. -/
theorem CausalLE.refl (x : V) : CausalLE B t x x := by simp [CausalLE]

/-- No event chronologically precedes itself. -/
theorem Chron.irrefl (x : V) : ¬ Chron B t x x := by
  rw [Chron, sub_self]; exact zero_notMem_timeCone

/-- If one event chronologically precedes another, the two are different. -/
theorem Chron.ne (h : Chron B t x y) : x ≠ y := by rintro rfl; exact Chron.irrefl _ h

/-- Both relations are invariant under translations. -/
theorem chron_add_right (a : V) : Chron B t (x + a) (y + a) ↔ Chron B t x y := by simp [Chron]

/-- Both relations are invariant under translations. -/
theorem causalLE_add_right (a : V) : CausalLE B t (x + a) (y + a) ↔ CausalLE B t x y := by
  simp [CausalLE]

namespace IsLorentzian

variable (hB : IsLorentzian B)
include hB

/-- Causal precedence is transitive. -/
theorem causalLE_trans (ht : Timelike B t) (h : CausalLE B t x y) (h' : CausalLE B t y z) :
    CausalLE B t x z := by
  have := hB.add_mem_causalCone ht h' h
  rwa [sub_add_sub_cancel] at this

/-- Two events that causally precede each other are equal. -/
theorem causalLE_antisymm (ht : Timelike B t) (h : CausalLE B t x y) (h' : CausalLE B t y x) :
    x = y := by
  have := hB.eq_zero_of_mem_of_neg_mem ht h (by rwa [neg_sub])
  exact (sub_eq_zero.1 this).symm

/-- The push-up property: `x ≪ y ≤ z` implies `x ≪ z`. -/
theorem chron_of_chron_of_causalLE (ht : Timelike B t) (h : Chron B t x y)
    (h' : CausalLE B t y z) : Chron B t x z := by
  have := hB.add_mem_timeCone ht h h'
  rwa [add_comm, sub_add_sub_cancel] at this

/-- The push-up property on the other side: `x ≤ y ≪ z` implies `x ≪ z`. -/
theorem chron_of_causalLE_of_chron (ht : Timelike B t) (h : CausalLE B t x y)
    (h' : Chron B t y z) : Chron B t x z := by
  have := hB.add_mem_timeCone ht h' h
  rwa [sub_add_sub_cancel] at this

/-- Chronological precedence is transitive. -/
theorem chron_trans (ht : Timelike B t) (h : Chron B t x y) (h' : Chron B t y z) :
    Chron B t x z := hB.chron_of_chron_of_causalLE ht h h'.causalLE

/-- Causal precedence is a partial order. -/
theorem isPartialOrder_causalLE (ht : Timelike B t) : IsPartialOrder V (CausalLE B t) where
  refl := CausalLE.refl
  trans _ _ _ := hB.causalLE_trans ht
  antisymm _ _ := hB.causalLE_antisymm ht

/-- Chronological precedence is a strict order. -/
theorem isStrictOrder_chron (ht : Timelike B t) : IsStrictOrder V (Chron B t) where
  irrefl := Chron.irrefl
  trans _ _ _ := hB.chron_trans ht

/-- Two events with `x ≤ y` but not `x ≪ y` are equal or their difference is null. -/
theorem causalLE_iff_chron_or (ht : Timelike B t) :
    CausalLE B t x y ↔
      Chron B t x y ∨ x = y ∨ Null B (y - x) ∧ CausalLE B t x y := by
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hxy : x = y
    · exact .inr (.inl hxy)
    have h0 : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    rcases h.1.eq_or_lt with h1 | h1
    · exact .inr (.inr ⟨⟨h0, h1.symm⟩, h⟩)
    · exact .inl ⟨h1, hB.pos_of_mem_causalCone ht h h0⟩
  · rintro (h | rfl | h)
    exacts [h.causalLE, .refl _, h.2]

/-- The causal order is determined by the chronological one: `x ≤ y` if and only if everything after
`y` is after `x`. -/
theorem causalLE_iff_forall_chron (ht : Timelike B t) :
    CausalLE B t x y ↔ ∀ z, Chron B t y z → Chron B t x z := by
  refine ⟨fun h z => hB.chron_of_causalLE_of_chron ht h, fun h => ?_⟩
  refine (hB.mem_causalCone_iff_forall ht).2 fun u hu => ?_
  have hut : 0 < B u t := by rw [hB.symm]; exact hu.2
  by_contra! hneg
  -- Go from `y` by a small multiple of `t`. Then the product with `u` is still negative.
  have hε : 0 < -B u (y - x) / (2 * B u t) := div_pos (neg_pos.2 hneg) (by positivity)
  have h1 := h (y + (-B u (y - x) / (2 * B u t)) • t)
    (by rw [Chron, add_sub_cancel_left]; exact smul_mem_timeCone hε (self_mem_timeCone ht))
  have h2 := hB.nonneg_of_mem ht (timeCone_subset_causalCone hu) h1.causalLE
  rw [add_sub_right_comm, map_add, map_smul, smul_eq_mul, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hut.ne'] at h2
  linarith

omit hB in
/-- Between two events with `x ≪ y` there is a third one. -/
theorem exists_chron_between (h : Chron B t x y) : ∃ z, Chron B t x z ∧ Chron B t z y := by
  refine ⟨x + (2⁻¹ : ℝ) • (y - x), ?_, ?_⟩
  · rw [Chron, add_sub_cancel_left]; exact smul_mem_timeCone (by norm_num) h
  · have : y - (x + (2⁻¹ : ℝ) • (y - x)) = (2⁻¹ : ℝ) • (y - x) := by module
    rw [Chron, this]; exact smul_mem_timeCone (by norm_num) h

/-- Any two events have a common chronological future. -/
theorem exists_chron_chron (ht : Timelike B t) (x y : V) :
    ∃ z, Chron B t x z ∧ Chron B t y z := by
  -- It is enough to move far enough from `y` in direction `t`.
  have ht' : 0 < B t t := ht
  have key : ∀ v : V, ∃ c : ℝ, 0 < c ∧ c • t + v ∈ timeCone B t := by
    intro v
    set c := (|B v v| + 2 * |B t v| + 1) / B t t + 1 with hc
    have hc0 : 0 ≤ (|B v v| + 2 * |B t v| + 1) / B t t := by positivity
    have hc1 : 1 ≤ c := by linarith
    have hct : |B v v| + 2 * |B t v| + 1 < c * B t t := by
      rw [hc, add_mul, div_mul_cancel₀ _ ht'.ne']; linarith
    have h1 := neg_abs_le (B t v)
    have h2 := neg_abs_le (B v v)
    have h3 := abs_nonneg (B t v)
    have h4 := abs_nonneg (B v v)
    refine ⟨c, by linarith, ?_, by simp; linarith⟩
    have := sq_comb hB.isSymm c 1 t v
    rw [one_smul] at this
    rw [this]
    nlinarith
  obtain ⟨c, hc, h⟩ := key (y - x)
  refine ⟨y + c • t, ?_, ?_⟩
  · rwa [Chron, add_sub_right_comm, add_comm]
  · rw [Chron, add_sub_cancel_left]; exact smul_mem_timeCone hc (self_mem_timeCone ht)

/-! ### Observers -/

/-- The relativity of simultaneity. Two events are simultaneous for some observer if and only if
their difference is spacelike or zero. The case zero is part of `Spacelike`: an event is
simultaneous with itself. -/
theorem exists_simultaneous_iff (ht : Timelike B t) :
    (∃ u ∈ timeCone B t, B u x = B u y) ↔ Spacelike B (y - x) := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact hB.spacelike_of_orthogonal hu.1 (by rw [map_sub, h, sub_self])
  · intro h
    obtain ⟨u, hu, huv⟩ := hB.exists_orthogonal_mem_timeCone ht h
    exact ⟨u, hu, by rw [map_sub, sub_eq_zero] at huv; exact huv.symm⟩

/-- The event `x` causally precedes the different event `y` if and only if all observers agree that
`x` is before `y`. -/
theorem causalLE_and_ne_iff (ht : Timelike B t) :
    CausalLE B t x y ∧ x ≠ y ↔ ∀ u ∈ timeCone B t, B u x < B u y := by
  constructor
  · rintro ⟨h, hxy⟩ u hu
    have := hB.pos_of_mem ht hu h (sub_ne_zero.2 hxy.symm)
    rwa [map_sub, sub_pos] at this
  · intro h
    refine ⟨(hB.mem_causalCone_iff_forall ht).2 fun u hu => ?_, ?_⟩
    · rw [map_sub, sub_nonneg]; exact (h u hu).le
    · rintro rfl; exact lt_irrefl _ (h t (self_mem_timeCone ht))

/-- If the difference of two events has negative square, then `x` is before `y` for one observer,
and `y` is before `x` for another one. -/
theorem exists_before_and_after (ht : Timelike B t) (h : B (y - x) (y - x) < 0) :
    (∃ u ∈ timeCone B t, B u x < B u y) ∧ ∃ u ∈ timeCone B t, B u y < B u x := by
  obtain ⟨u, hu, h1⟩ := hB.exists_neg_mem_timeCone ht h
  obtain ⟨u', hu', h2⟩ := hB.exists_neg_mem_timeCone ht (v := x - y) (by
    rw [← neg_sub y x]; simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact h)
  rw [map_sub, sub_neg] at h1 h2
  exact ⟨⟨u', hu', h2⟩, u, hu, h1⟩

end IsLorentzian

end LorentzianGeometry
