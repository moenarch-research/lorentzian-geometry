/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LorentzianGeometry

/-! Worked examples in Minkowski space with one dimension of space, `ℝ × ℝ`, and with two. -/

namespace LorentzianGeometryTest.Examples

open LorentzianGeometry
open scoped RealInnerProductSpace

/-- The form in coordinates `(t, x)`. -/
theorem form (u v : ℝ × ℝ) : minkowski ℝ u v = u.1 * v.1 - u.2 * v.2 := by
  rw [minkowski_apply]; simp [mul_comm]

/-- The direction of time. -/
abbrev e : ℝ × ℝ := (1, 0)

/-- The direction of space. -/
abbrev n : ℝ × ℝ := (0, 1)

theorem isLorentzian : IsLorentzian (minkowski ℝ) := isLorentzian_minkowski ℝ

theorem timelike_e : Timelike (minkowski ℝ) e := timelike_one_zero ℝ

theorem frame : IsPlaneFrame (minkowski ℝ) e n := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [form] <;> norm_num

/-! ### The twin paradox -/

/-- One twin travels three light years away with velocity 3/5 and comes back. -/
def trip : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (5, 3)
  | _ => (10, 0)

theorem trip_causal : ∀ i < 2, CausalLE (minkowski ℝ) e (trip i) (trip (i + 1)) := by
  intro i hi
  rw [causalLE_minkowski_iff]
  interval_cases i <;> norm_num [trip]

/-- The twin at home is ten years older, the traveller eight years. -/
example : length (minkowski ℝ) (trip 2 - trip 0) = 10 ∧ properTime (minkowski ℝ) trip 2 = 8 := by
  have h1 : √(100 : ℝ) = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; simp
  have h2 : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; simp
  constructor
  · rw [length, form]; norm_num [trip, h1]
  · rw [properTime_succ, properTime_succ, properTime_zero, length, length, form, form]
    norm_num [trip, h2]

/-- The general theorem gives the strict inequality, since the first leg has another direction. -/
example : properTime (minkowski ℝ) trip 2 < length (minkowski ℝ) (trip 2 - trip 0) := by
  refine isLorentzian.properTime_lt timelike_e trip_causal (i := 0) (by norm_num) fun h => ?_
  obtain ⟨r, -, h⟩ := h.exists_nonneg_right (by norm_num [trip, Prod.ext_iff])
  have h1 := congrArg Prod.snd h
  norm_num [trip] at h1

/-- An accelerated observer. On the hyperbola `(sinh s, cosh s)` the parameter `s` is the proper
time, and it is at most the time `2 * sinh a` that passes for an observer at rest. -/
example (a : ℝ) (ha : 0 ≤ a) : 2 * a ≤ 2 * Real.sinh a := by
  have hsq : ∀ s : ℝ, minkowski ℝ (Real.cosh s, Real.sinh s) (Real.cosh s, Real.sinh s) = 1 := by
    intro s; rw [form]; nlinarith [Real.cosh_sq s]
  have h := isLorentzian.integral_length_le (t := e) (a := -a) (b := a)
    (γ := fun s => (Real.sinh s, Real.cosh s)) (γ' := fun s => (Real.cosh s, Real.sinh s))
    timelike_e (by linarith)
    (fun s _ => ((Real.hasDerivAt_sinh s).hasDerivWithinAt).prodMk
      (Real.hasDerivAt_cosh s).hasDerivWithinAt)
    (Real.continuous_cosh.prodMk Real.continuous_sinh).continuousOn
    (fun s _ => ⟨by rw [hsq]; exact zero_le_one, by rw [form]; simp [(Real.cosh_pos s).le]⟩)
  have h1 : length (minkowski ℝ) ((Real.sinh a, Real.cosh a) - (Real.sinh (-a), Real.cosh (-a))) =
      2 * Real.sinh a := by
    have h0 : (0 : ℝ) ≤ 2 * Real.sinh a := by have := Real.sinh_nonneg_iff.2 ha; positivity
    rw [length, form, ← Real.sqrt_sq h0]
    congr 1
    simp only [Prod.fst_sub, Prod.snd_sub, Real.sinh_neg, Real.cosh_neg]; ring
  simp only [length, hsq, Real.sqrt_one, intervalIntegral.integral_const, smul_eq_mul] at h
  rw [length] at h1
  rw [h1] at h
  linarith

/-! ### Boosts -/

/-- For velocity 3/5 the Lorentz factor is 5/4. -/
example : boost (minkowski ℝ) e n (Real.artanh (3 / 5)) e = (5 / 4, 3 / 4) := by
  rw [boost_artanh_left isLorentzian.isSymm frame (by norm_num)]
  have h : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]; norm_num

/-- Boosts are active. The traveller of `trip` turns at the event `(5, 3)`. In the rest frame of the
way out this event has the coordinates `(4, 0)`, and they are given by the boost with velocity
`-3/5`. -/
example : boost (minkowski ℝ) e n (Real.artanh (-(3 / 5))) (5, 3) = (4, 0) := by
  have h : √(1 - (-(3 / 5) : ℝ) ^ 2) = 4 / 5 := by
    rw [show 1 - (-(3 / 5) : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 := left_boost_artanh frame (v := -(3 / 5)) (by norm_num) (5, 3)
  have h2 := right_boost_artanh isLorentzian.isSymm frame (v := -(3 / 5)) (by norm_num) (5, 3)
  rw [h] at h1 h2
  simp only [form] at h1 h2
  ext
  · norm_num at h1 ⊢; linarith
  · norm_num at h2 ⊢; linarith

/-- Twice half the speed of light is four fifths of it. -/
example : boost (minkowski ℝ) e n (Real.artanh (1 / 2)) ∘ₗ
    boost (minkowski ℝ) e n (Real.artanh (1 / 2)) =
      boost (minkowski ℝ) e n (Real.artanh (4 / 5)) := by
  rw [boost_artanh_mul isLorentzian.isSymm frame (by norm_num) (by norm_num)]
  norm_num

/-- The boost in coordinates. -/
example (φ t x : ℝ) : boost (minkowski ℝ) e n φ (t, x) =
    (Real.cosh φ * t + Real.sinh φ * x, Real.sinh φ * t + Real.cosh φ * x) := by
  rw [boost_apply, form, form]
  ext <;> simp <;> ring

/-! ### Simultaneity -/

/-- The events `(0, 0)` and `(1, 2)` are not simultaneous. After a boost with velocity `-1/2` they
are. -/
example : minkowski ℝ e (boost (minkowski ℝ) e n (Real.artanh (-(1 / 2))) (1, 2)) = 0 := by
  rw [left_boost_artanh frame (by norm_num), form, form]; norm_num

/-- No Lorentz transformation makes `(0, 0)` and `(2, 1)` simultaneous. -/
example : ¬ ∃ f ∈ isLorentzian.orthochronous timelike_e,
    minkowski ℝ e (f (0, 0)) = minkowski ℝ e (f (2, 1)) := by
  rw [isLorentzian.exists_orthochronous_simultaneous_iff, not_spacelike]
  exact Timelike.causal (by rw [Timelike, form]; norm_num)

/-- Two different events on a light ray are simultaneous for no observer, but an event is
simultaneous with itself. -/
example : (¬ ∃ u ∈ timeCone (minkowski ℝ) e, minkowski ℝ u (0, 0) = minkowski ℝ u (1, 1)) ∧
    ∃ u ∈ timeCone (minkowski ℝ) e, minkowski ℝ u (1, 1) = minkowski ℝ u (1, 1) := by
  rw [isLorentzian.exists_simultaneous_iff timelike_e, isLorentzian.exists_simultaneous_iff
    timelike_e, not_spacelike]
  exact ⟨Null.causal ⟨by simp, by rw [form]; norm_num⟩, .inl (sub_self _)⟩

/-! ### Null vectors -/

/-- The sum of two light signals in opposite directions is timelike. -/
example : Null (minkowski ℝ) (1, 1) ∧ Null (minkowski ℝ) (1, -1) ∧
    Timelike (minkowski ℝ) ((1, 1) + (1, -1)) := by
  refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩, ?_⟩
  · rw [form]; norm_num
  · rw [form]; norm_num
  · rw [Timelike, form]; norm_num

/-- With two dimensions of space, Zeeman's theorem applies. -/
example {f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)}
    (hs : Function.Surjective f)
    (h : ∀ x y, ‖(f y).2 - (f x).2‖ < (f y).1 - (f x).1 ↔ ‖y.2 - x.2‖ < y.1 - x.1) :
    ∃ g ∈ (isLorentzian_minkowski (EuclideanSpace ℝ (Fin 2))).orthochronous
        (timelike_one_zero _),
      ∃ c : ℝ, 0 < c ∧ ∀ x, f x = c • g x + f 0 :=
  zeeman_minkowski (by rw [← Module.finrank_eq_rank]; simp) hs h

end LorentzianGeometryTest.Examples
