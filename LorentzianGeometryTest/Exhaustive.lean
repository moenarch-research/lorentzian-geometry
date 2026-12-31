/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LorentzianGeometryTest.Examples

/-! Checks of the definitions for all vectors with small integer coordinates. The library works over
the real numbers, where nothing can be decided by computation. But the form of two integer vectors
is an integer, so for such vectors all predicates of the library become decidable. The sentences
below are about the predicates of the library, and they compare them with other descriptions: the
coordinates along the light rays, the signs of the times, and the judgement of all observers. -/

namespace LorentzianGeometryTest.Exhaustive

open LorentzianGeometry LorentzianGeometryTest.Examples

/-! ### One dimension of space -/

/-- The vector with the given integer coordinates `(t, x)`. -/
def pt (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

theorem form_pt (u v : ℤ × ℤ) :
    minkowski ℝ (pt u) (pt v) = ((u.1 * v.1 - u.2 * v.2 : ℤ) : ℝ) := by
  rw [form]; push_cast; rfl

theorem pt_sub (u v : ℤ × ℤ) : pt u - pt v = pt (u - v) := by simp [pt]

theorem e_eq : e = pt (1, 0) := by simp [pt]

theorem pt_eq_zero (v : ℤ × ℤ) : pt v = 0 ↔ v = 0 := by simp [pt, Prod.ext_iff]

instance (v : ℤ × ℤ) : Decidable (Timelike (minkowski ℝ) (pt v)) :=
  decidable_of_iff (0 < v.1 * v.1 - v.2 * v.2) (by rw [Timelike, form_pt, Int.cast_pos])

instance (v : ℤ × ℤ) : Decidable (Null (minkowski ℝ) (pt v)) :=
  decidable_of_iff (v ≠ 0 ∧ v.1 * v.1 - v.2 * v.2 = 0)
    (by rw [Null, form_pt, Int.cast_eq_zero, ne_eq, ne_eq, pt_eq_zero])

instance (v : ℤ × ℤ) : Decidable (Spacelike (minkowski ℝ) (pt v)) :=
  decidable_of_iff (v = 0 ∨ v.1 * v.1 - v.2 * v.2 < 0)
    (by rw [Spacelike, form_pt, Int.cast_lt_zero, pt_eq_zero])

instance (v : ℤ × ℤ) : Decidable (Causal (minkowski ℝ) (pt v)) :=
  decidable_of_iff (v ≠ 0 ∧ 0 ≤ v.1 * v.1 - v.2 * v.2)
    (by rw [Causal, form_pt, Int.cast_nonneg_iff, ne_eq, ne_eq, pt_eq_zero])

instance (u v : ℤ × ℤ) : Decidable (SameOrientation (minkowski ℝ) (pt u) (pt v)) :=
  decidable_of_iff (0 < u.1 * v.1 - u.2 * v.2) (by rw [SameOrientation, form_pt, Int.cast_pos])

instance (u v : ℤ × ℤ) : Decidable (pt v ∈ timeCone (minkowski ℝ) (pt u)) :=
  decidable_of_iff (0 < v.1 * v.1 - v.2 * v.2 ∧ 0 < u.1 * v.1 - u.2 * v.2)
    (by rw [timeCone, Set.mem_ofPred_eq, form_pt, form_pt, Int.cast_pos, Int.cast_pos])

instance (u v : ℤ × ℤ) : Decidable (pt v ∈ causalCone (minkowski ℝ) (pt u)) :=
  decidable_of_iff (0 ≤ v.1 * v.1 - v.2 * v.2 ∧ 0 ≤ u.1 * v.1 - u.2 * v.2)
    (by rw [causalCone, Set.mem_ofPred_eq, form_pt, form_pt, Int.cast_nonneg_iff,
      Int.cast_nonneg_iff])

instance (u x y : ℤ × ℤ) : Decidable (Chron (minkowski ℝ) (pt u) (pt x) (pt y)) :=
  decidable_of_iff (pt (y - x) ∈ timeCone (minkowski ℝ) (pt u)) (by rw [Chron, pt_sub])

instance (u x y : ℤ × ℤ) : Decidable (CausalLE (minkowski ℝ) (pt u) (pt x) (pt y)) :=
  decidable_of_iff (pt (y - x) ∈ causalCone (minkowski ℝ) (pt u)) (by rw [CausalLE, pt_sub])

instance (u x y : ℤ × ℤ) :
    Decidable (minkowski ℝ (pt u) (pt x) = minkowski ℝ (pt u) (pt y)) :=
  decidable_of_iff (u.1 * x.1 - u.2 * x.2 = u.1 * y.1 - u.2 * y.2)
    (by rw [form_pt, form_pt, Int.cast_inj])

/-- All vectors with integer coordinates from `-n` to `n`. -/
def grid (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-n : ℤ) n ×ˢ Finset.Icc (-n : ℤ) n

/-- The three kinds of vectors, by the product of the coordinates `t + x` and `t - x` along the two
light rays. The zero vector is spacelike. -/
example : ∀ v ∈ grid 4,
    (Timelike (minkowski ℝ) (pt v) ↔ (0 < v.1 + v.2 ↔ 0 < v.1 - v.2) ∧
      v.1 + v.2 ≠ 0 ∧ v.1 - v.2 ≠ 0) ∧
    (Null (minkowski ℝ) (pt v) ↔ Xor (v.1 = v.2) (v.1 = -v.2)) ∧
    (Spacelike (minkowski ℝ) (pt v) ↔ v = 0 ∨ |v.1| < |v.2|) ∧
    (Causal (minkowski ℝ) (pt v) ↔ v ≠ 0 ∧ |v.2| ≤ |v.1|) := by decide +kernel

/-- The kinds of vectors with coordinates from `-4` to `4`: 32 timelike ones, 16 null ones, and 33
spacelike ones, of which one is zero. -/
example : ({v ∈ grid 4 | Timelike (minkowski ℝ) (pt v)} : Finset _).card = 32 ∧
    ({v ∈ grid 4 | Null (minkowski ℝ) (pt v)} : Finset _).card = 16 ∧
    ({v ∈ grid 4 | Spacelike (minkowski ℝ) (pt v)} : Finset _).card = 33 := by decide +kernel

/-- Two timelike vectors have the same time orientation if and only if their times have the same
sign. -/
example : ∀ u ∈ grid 3, ∀ v ∈ grid 3, Timelike (minkowski ℝ) (pt u) →
    Timelike (minkowski ℝ) (pt v) →
      (SameOrientation (minkowski ℝ) (pt u) (pt v) ↔ (0 < u.1 ↔ 0 < v.1)) := by decide +kernel

/-- The orders in light coordinates: an event is later than another one if both of its light
coordinates are larger. This holds for every choice `u` of the future direction with `|x| < t`. -/
example : ∀ u ∈ grid 2, |u.2| < u.1 → ∀ x ∈ grid 2, ∀ y ∈ grid 2,
    (Chron (minkowski ℝ) (pt u) (pt x) (pt y) ↔
      x.1 + x.2 < y.1 + y.2 ∧ x.1 - x.2 < y.1 - y.2) ∧
    (CausalLE (minkowski ℝ) (pt u) (pt x) (pt y) ↔
      x.1 + x.2 ≤ y.1 + y.2 ∧ x.1 - x.2 ≤ y.1 - y.2) := by decide +kernel

/-- A choice of the opposite future direction turns both orders around. -/
example : ∀ x ∈ grid 2, ∀ y ∈ grid 2,
    (Chron (minkowski ℝ) (pt (-1, 0)) (pt x) (pt y) ↔
      Chron (minkowski ℝ) (pt (1, 0)) (pt y) (pt x)) ∧
    (CausalLE (minkowski ℝ) (pt (-1, 0)) (pt x) (pt y) ↔
      CausalLE (minkowski ℝ) (pt (1, 0)) (pt y) (pt x)) := by decide +kernel

/-- The causal cone is dual to the time cone. The 25 observers with coordinates up to 5 and velocity
below that of light are enough to recognise each vector with coordinates up to 2. -/
example : ∀ v ∈ grid 2, pt v ∈ causalCone (minkowski ℝ) (pt (1, 0)) ↔
    ∀ u ∈ grid 5, pt u ∈ timeCone (minkowski ℝ) (pt (1, 0)) →
      pt v ∈ causalCone (minkowski ℝ) (pt u) := by decide +kernel

/-- The difference of two events is spacelike if and only if some observer finds them simultaneous.
For events with coordinates up to 1 the observers with coordinates up to 2 are enough. -/
example : ∀ x ∈ grid 1, ∀ y ∈ grid 1, Spacelike (minkowski ℝ) (pt (y - x)) ↔
    ∃ u ∈ grid 2, pt u ∈ timeCone (minkowski ℝ) (pt (1, 0)) ∧
      minkowski ℝ (pt u) (pt x) = minkowski ℝ (pt u) (pt y) := by decide +kernel

/-! ### Two dimensions of space -/

/-- The plane as space. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The vector with the given integer coordinates `(t, x, y)`. -/
noncomputable def pt₃ (p : ℤ × ℤ × ℤ) : ℝ × Plane := (p.1, !₂[(p.2.1 : ℝ), (p.2.2 : ℝ)])

/-- The form in integer coordinates. -/
def q (u v : ℤ × ℤ × ℤ) : ℤ := u.1 * v.1 - u.2.1 * v.2.1 - u.2.2 * v.2.2

theorem form_pt₃ (u v : ℤ × ℤ × ℤ) : minkowski Plane (pt₃ u) (pt₃ v) = (q u v : ℝ) := by
  rw [minkowski_apply]
  simp [pt₃, q, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem pt₃_eq_zero (v : ℤ × ℤ × ℤ) : pt₃ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun v : ℝ × Plane => v.2 0) h
    have h3 := congrArg (fun v : ℝ × Plane => v.2 1) h
    simp only [pt₃, Prod.fst_zero, Int.cast_eq_zero] at h1
    simp [pt₃] at h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro rfl
    ext i
    · simp [pt₃]
    · fin_cases i <;> simp [pt₃]

instance (v : ℤ × ℤ × ℤ) : Decidable (Causal (minkowski Plane) (pt₃ v)) :=
  decidable_of_iff (v ≠ 0 ∧ 0 ≤ q v v)
    (by rw [Causal, form_pt₃, Int.cast_nonneg_iff, ne_eq, ne_eq, pt₃_eq_zero])

instance (v : ℤ × ℤ × ℤ) : Decidable (Timelike (minkowski Plane) (pt₃ v)) :=
  decidable_of_iff (0 < q v v) (by rw [Timelike, form_pt₃, Int.cast_pos])

/-- All vectors with integer coordinates from `-n` to `n`. -/
def grid₃ (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-n : ℤ) n ×ˢ Finset.Icc (-n : ℤ) n ×ˢ Finset.Icc (-n : ℤ) n

/-- All three 2×2 determinants vanish, so the vectors are parallel. -/
def Parallel (u v : ℤ × ℤ × ℤ) : Prop :=
  u.1 * v.2.1 = u.2.1 * v.1 ∧ u.1 * v.2.2 = u.2.2 * v.1 ∧ u.2.1 * v.2.2 = u.2.2 * v.2.1

instance (u v : ℤ × ℤ × ℤ) : Decidable (Parallel u v) := by unfold Parallel; infer_instance

/-- **The reversed Cauchy–Schwarz inequality** for a causal vector and any other one, and for a
timelike vector equality holds exactly for the parallel vectors. The form is the one of the library
by `form_pt₃`. -/
example : ∀ u ∈ grid₃ 2, Causal (minkowski Plane) (pt₃ u) → ∀ v ∈ grid₃ 2,
    q u u * q v v ≤ q u v ^ 2 ∧
      (Timelike (minkowski Plane) (pt₃ u) → (q u u * q v v = q u v ^ 2 ↔ Parallel u v)) := by
  decide +kernel

/-- Two causal vectors are orthogonal if and only if they are null and parallel. -/
example : ∀ u ∈ grid₃ 2, Causal (minkowski Plane) (pt₃ u) → ∀ v ∈ grid₃ 2,
    Causal (minkowski Plane) (pt₃ v) → (q u v = 0 ↔
      ¬ Timelike (minkowski Plane) (pt₃ u) ∧ Parallel u v) := by decide +kernel

end LorentzianGeometryTest.Exhaustive
