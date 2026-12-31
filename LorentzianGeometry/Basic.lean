/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Lorentzian forms

A symmetric bilinear form `B` on a real vector space is *Lorentzian* here if some vector `e` has
`0 < B e e`, and `B` is negative definite on the orthogonal complement of `e`. In finite dimension
this says that the signature is `(1, n)`; see `LorentzianGeometry.Minkowski`. The dimension is
arbitrary and may be infinite. It may also be one. Then every nonzero vector is timelike.

The sign convention is `(+, -, …, -)`: the square of a timelike vector is positive. Texts with the
opposite convention, such as O'Neill (1983), get the same notions with `-B`.

A nonzero vector is *timelike*, *null* or *spacelike* if its square is positive, zero or negative.
The zero vector counts as spacelike, as in O'Neill. A *causal* vector is timelike or null, so it is
not zero.

## Main results

* `IsLorentzian.neg_of_orthogonal`: the complement of every timelike vector is negative definite.
* `IsLorentzian.mul_le_sq`: the reversed Cauchy–Schwarz inequality, with its equality cases.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983
-/

@[expose] public section

namespace LorentzianGeometry

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A Lorentzian form with signs `(+, -, …, -)`: symmetric, positive on some vector `e`, and
negative definite on the orthogonal complement of `e`. -/
structure IsLorentzian (B : BilinForm ℝ V) : Prop where
  /-- The form is symmetric. -/
  isSymm : B.IsSymm
  /-- There is one positive direction, and all directions orthogonal to it are negative. -/
  exists_pos : ∃ e, 0 < B e e ∧ ∀ v, B e v = 0 → v ≠ 0 → B v v < 0

/-- A timelike vector: its square is positive. -/
def Timelike (B : BilinForm ℝ V) (v : V) : Prop := 0 < B v v

/-- A null (or lightlike) vector: a nonzero vector with square zero. -/
def Null (B : BilinForm ℝ V) (v : V) : Prop := v ≠ 0 ∧ B v v = 0

/-- A spacelike vector: its square is negative, or it is the zero vector. -/
def Spacelike (B : BilinForm ℝ V) (v : V) : Prop := v = 0 ∨ B v v < 0

/-- A causal vector: a nonzero vector whose square is not negative. -/
def Causal (B : BilinForm ℝ V) (v : V) : Prop := v ≠ 0 ∧ 0 ≤ B v v

variable {B : BilinForm ℝ V} {u v w : V}

/-- A timelike vector is not zero. -/
theorem Timelike.ne_zero (h : Timelike B v) : v ≠ 0 := by
  rintro rfl; simp [Timelike] at h

/-- Timelike vectors are causal. -/
theorem Timelike.causal (h : Timelike B v) : Causal B v := ⟨h.ne_zero, h.le⟩

/-- Null vectors are causal. -/
theorem Null.causal (h : Null B v) : Causal B v := ⟨h.1, h.2.ge⟩

/-- A causal vector is timelike or null. -/
theorem causal_iff : Causal B v ↔ Timelike B v ∨ Null B v := by
  refine ⟨fun h => ?_, fun h => h.elim (·.causal) (·.causal)⟩
  rcases h.2.lt_or_eq with h' | h'
  exacts [.inl h', .inr ⟨h.1, h'.symm⟩]

/-- Every vector is spacelike or causal. -/
theorem spacelike_or_causal (B : BilinForm ℝ V) (v : V) : Spacelike B v ∨ Causal B v := by
  by_cases h : v = 0
  · exact .inl (.inl h)
  · exact (lt_or_ge (B v v) 0).imp .inr (⟨h, ·⟩)

/-- No vector is both spacelike and causal. -/
theorem Causal.not_spacelike (h : Causal B v) : ¬ Spacelike B v := by
  rintro (h' | h')
  exacts [h.1 h', h'.not_ge h.2]

/-- The vectors that are not spacelike are the causal ones. -/
theorem not_spacelike : ¬ Spacelike B v ↔ Causal B v :=
  ⟨(spacelike_or_causal B v).resolve_left, Causal.not_spacelike⟩

/-- No vector is both timelike and null. -/
theorem Timelike.not_null (h : Timelike B v) : ¬ Null B v := fun h' => h.ne' h'.2

/-- The square of a multiple: the factor comes out squared. -/
theorem sq_smul (c : ℝ) : B (c • v) (c • v) = c ^ 2 * B v v := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- A nonzero multiple of a timelike vector is timelike, also with a negative factor. -/
theorem Timelike.smul {c : ℝ} (hc : c ≠ 0) (h : Timelike B v) : Timelike B (c • v) := by
  rw [Timelike, sq_smul]; exact mul_pos (by positivity) h

/-- A nonzero multiple of a null vector is null. -/
theorem Null.smul {c : ℝ} (hc : c ≠ 0) (h : Null B v) : Null B (c • v) :=
  ⟨smul_ne_zero hc h.1, by rw [sq_smul, h.2, mul_zero]⟩

/-- The square of a linear combination, for a symmetric form. -/
theorem sq_comb (hB : B.IsSymm) (a b : ℝ) (u v : V) :
    B (a • u + b • v) (a • u + b • v) =
      a ^ 2 * B u u + 2 * (a * b) * B u v + b ^ 2 * B v v := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB.eq v u]
  ring

/-- The square of a sum, for a symmetric form. -/
theorem sq_add (hB : B.IsSymm) (u v : V) :
    B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
  simpa using sq_comb hB 1 1 u v

namespace IsLorentzian

variable (hB : IsLorentzian B)
include hB

/-- A Lorentzian form is symmetric. -/
theorem symm (u v : V) : B u v = B v u := hB.isSymm.eq u v

/-- The orthogonal complement of any timelike vector is negative definite. So the vector `e` in the
definition can be any timelike vector. -/
theorem neg_of_orthogonal (hu : Timelike B u) (h : B u v = 0) (hv : v ≠ 0) : B v v < 0 := by
  obtain ⟨e, -, hneg⟩ := hB.exists_pos
  by_cases hev : B e v = 0
  · exact hneg v hev hv
  have huw : B u (B e v • u + (-B e u) • v) = B e v * B u u := by simp [h]
  have hw : B e v • u + (-B e u) • v ≠ 0 := by
    intro h0
    rw [h0, map_zero] at huw
    exact mul_ne_zero hev hu.ne' huw.symm
  have := hneg _ (by simp; ring) hw
  rw [sq_comb hB.isSymm, h] at this
  by_contra! hv'
  have h1 : 0 < B e v ^ 2 * B u u := mul_pos (by positivity) hu
  have h2 : 0 ≤ (-B e u) ^ 2 * B v v := mul_nonneg (sq_nonneg _) hv'
  linarith

/-- A vector orthogonal to a timelike vector is spacelike or zero. -/
theorem spacelike_of_orthogonal (hu : Timelike B u) (h : B u v = 0) : Spacelike B v :=
  or_iff_not_imp_left.2 (hB.neg_of_orthogonal hu h)

/-- A causal vector is not orthogonal to a timelike one. -/
theorem ne_zero_of_causal (hu : Timelike B u) (hv : Causal B v) : B u v ≠ 0 := fun h =>
  (hB.neg_of_orthogonal hu h hv.1).not_ge hv.2

/-- For a timelike `u`, both sides of Cauchy–Schwarz differ by a multiple of the square of the part
of `v` orthogonal to `u`. -/
theorem sq_orthogonal_part (u v : V) :
    B (B u u • v + (-B u v) • u) (B u u • v + (-B u v) • u) =
      B u u * (B u u * B v v - B u v ^ 2) := by
  rw [sq_comb hB.isSymm, hB.symm v u]; ring

/-- The reversed Cauchy–Schwarz inequality: if `u` is causal, then `B u u * B v v ≤ (B u v)²`. -/
theorem mul_le_sq (hu : Causal B u) (v : V) : B u u * B v v ≤ B u v ^ 2 := by
  rcases causal_iff.1 hu with hu | hu
  · by_contra! h
    have h0 : B u (B u u • v + (-B u v) • u) = 0 := by simp; ring
    have hpos : 0 < B u u * (B u u * B v v - B u v ^ 2) := mul_pos hu (sub_pos.2 h)
    rw [← hB.sq_orthogonal_part] at hpos
    rcases hB.spacelike_of_orthogonal hu h0 with h1 | h1
    · rw [h1, map_zero] at hpos
      exact lt_irrefl _ hpos
    · exact hpos.not_gt h1
  · rw [hu.2, zero_mul]; positivity

/-- Equality in the reversed Cauchy–Schwarz inequality for a timelike `u` holds exactly if `v` is a
multiple of `u`. -/
theorem mul_eq_sq_iff_of_timelike (hu : Timelike B u) :
    B u u * B v v = B u v ^ 2 ↔ ∃ c : ℝ, v = c • u := by
  constructor
  · intro h
    have h0 : B u (B u u • v + (-B u v) • u) = 0 := by simp; ring
    have hs := hB.sq_orthogonal_part u v
    rw [h, sub_self, mul_zero] at hs
    have hz : B u u • v + (-B u v) • u = 0 := by
      by_contra hne
      exact (hB.neg_of_orthogonal hu h0 hne).ne hs
    refine ⟨B u v / B u u, ?_⟩
    have hz' : B u u • v = B u v • u := by simpa [← sub_eq_add_neg, sub_eq_zero] using hz
    rw [div_eq_inv_mul, mul_smul, ← hz', smul_smul, inv_mul_cancel₀ hu.ne', one_smul]
  · rintro ⟨c, rfl⟩
    simp; ring

/-- Two orthogonal causal vectors are multiples of each other. By `ne_zero_of_causal` both are
null. -/
theorem exists_smul_of_causal_of_orthogonal (hu : Causal B u) (hv : Causal B v)
    (h : B u v = 0) : ∃ c : ℝ, v = c • u := by
  obtain ⟨e, he, -⟩ := hB.exists_pos
  have heu : B e u ≠ 0 := hB.ne_zero_of_causal he hu
  have h0 : B e (B e u • v + (-B e v) • u) = 0 := by simp; ring
  have hz : B e u • v + (-B e v) • u = 0 := by
    by_contra hne
    have := hB.neg_of_orthogonal he h0 hne
    rw [sq_comb hB.isSymm, hB.symm v u, h] at this
    have h1 := mul_nonneg (sq_nonneg (B e u)) hv.2
    have h2 := mul_nonneg (sq_nonneg (-B e v)) hu.2
    linarith
  refine ⟨B e v / B e u, ?_⟩
  have hz' : B e u • v = B e v • u := by simpa [← sub_eq_add_neg, sub_eq_zero] using hz
  rw [div_eq_inv_mul, mul_smul, ← hz', smul_smul, inv_mul_cancel₀ heu, one_smul]

/-- Equality in the reversed Cauchy–Schwarz inequality for two causal vectors holds exactly if they
are multiples of each other. Causal vectors are not zero, so the number `c` is not zero either. -/
theorem mul_eq_sq_iff (hu : Causal B u) (hv : Causal B v) :
    B u u * B v v = B u v ^ 2 ↔ ∃ c : ℝ, v = c • u := by
  rcases causal_iff.1 hu with hu' | hu'
  · exact hB.mul_eq_sq_iff_of_timelike hu'
  constructor
  · intro h
    rw [hu'.2, zero_mul] at h
    exact hB.exists_smul_of_causal_of_orthogonal hu hv (by simpa using h.symm)
  · rintro ⟨c, rfl⟩
    simp [hu'.2]

/-- A Lorentzian form is nondegenerate: only the zero vector is orthogonal to everything. -/
theorem eq_zero_of_forall (h : ∀ u, B u v = 0) : v = 0 := by
  obtain ⟨e, -, hneg⟩ := hB.exists_pos
  by_contra hv
  exact (hneg v (h e) hv).ne (h v)

/-- A Lorentzian form is nondegenerate in the sense of Mathlib. -/
theorem nondegenerate : B.Nondegenerate := by
  refine ⟨fun v h => hB.eq_zero_of_forall fun u => ?_, fun v h => hB.eq_zero_of_forall h⟩
  rw [hB.symm]; exact h u

omit hB in
/-- Normalising a timelike vector. -/
theorem exists_unit (hu : Timelike B u) : ∃ c : ℝ, 0 < c ∧ B (c • u) (c • u) = 1 :=
  ⟨(√(B u u))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hu), by
    rw [sq_smul, inv_pow, Real.sq_sqrt hu.le, inv_mul_cancel₀ hu.ne']⟩

end IsLorentzian

end LorentzianGeometry
