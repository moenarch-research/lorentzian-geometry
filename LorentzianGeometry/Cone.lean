/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LorentzianGeometry.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Ray

/-!
# Time cones and the reversed triangle inequality

Two timelike vectors have the same time orientation if their product is positive. This is an
equivalence relation with two classes. Choosing a timelike vector `t` chooses one of the classes,
the *future*: `timeCone B t` is the set of future timelike vectors, and `causalCone B t` is the set
of future causal vectors together with zero.

## Main results

* `IsLorentzian.sameOrientation_equivalence`: having the same time orientation is an equivalence.
* `IsLorentzian.convex_timeCone`, `IsLorentzian.convex_causalCone`: the cones are convex.
* `IsLorentzian.mem_causalCone_iff_forall`: the two cones are dual to each other.
* `IsLorentzian.length_add_le`, `IsLorentzian.length_add_eq_iff`: the reversed triangle inequality
  for the length `√(B v v)`, with its equality case.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983
-/

@[expose] public section

namespace LorentzianGeometry

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two timelike vectors have the same time orientation if their product is positive. For vectors
that are not timelike the definition has no meaning. -/
def SameOrientation (B : BilinForm ℝ V) (u v : V) : Prop := 0 < B u v

/-- The time cone of `t`: the timelike vectors with the same time orientation as `t`. -/
def timeCone (B : BilinForm ℝ V) (t : V) : Set V := {v | 0 < B v v ∧ 0 < B t v}

/-- The causal cone of `t`: zero, and the timelike and null vectors on the side of `t`. -/
def causalCone (B : BilinForm ℝ V) (t : V) : Set V := {v | 0 ≤ B v v ∧ 0 ≤ B t v}

/-- The Lorentzian length `√(B v v)` of a vector. It is the proper time along `v` if `v` is
timelike. It is zero for null vectors, and also for spacelike vectors, where it has no meaning. -/
noncomputable def length (B : BilinForm ℝ V) (v : V) : ℝ := √(B v v)

variable {B : BilinForm ℝ V} {t u v w : V}

/-- The time cone of `t` consists of the timelike vectors with the time orientation of `t`. -/
theorem mem_timeCone : v ∈ timeCone B t ↔ Timelike B v ∧ SameOrientation B t v := Iff.rfl

/-- The time cone is contained in the causal cone. -/
theorem timeCone_subset_causalCone : timeCone B t ⊆ causalCone B t := fun _ h => ⟨h.1.le, h.2.le⟩

/-- A timelike vector lies in its own time cone. -/
theorem self_mem_timeCone (ht : Timelike B t) : t ∈ timeCone B t := ⟨ht, ht⟩

/-- The zero vector belongs to every causal cone. -/
@[simp]
theorem zero_mem_causalCone : (0 : V) ∈ causalCone B t := by simp [causalCone]

/-- The zero vector belongs to no time cone. -/
theorem zero_notMem_timeCone : (0 : V) ∉ timeCone B t := by simp [timeCone]

/-- The time cone is closed under multiplication by positive numbers. -/
theorem smul_mem_timeCone {c : ℝ} (hc : 0 < c) (h : v ∈ timeCone B t) : c • v ∈ timeCone B t := by
  refine ⟨Timelike.smul hc.ne' h.1, ?_⟩
  rw [map_smul, smul_eq_mul]; exact mul_pos hc h.2

/-- The causal cone is closed under multiplication by numbers that are not negative. -/
theorem smul_mem_causalCone {c : ℝ} (hc : 0 ≤ c) (h : v ∈ causalCone B t) :
    c • v ∈ causalCone B t := by
  refine ⟨?_, ?_⟩
  · rw [sq_smul]; exact mul_nonneg (sq_nonneg c) h.1
  · rw [map_smul, smul_eq_mul]; exact mul_nonneg hc h.2

/-- No length is negative. -/
theorem length_nonneg (v : V) : 0 ≤ length B v := Real.sqrt_nonneg _

/-- The square of the length is `B v v`, if this number is not negative. -/
theorem sq_length (h : 0 ≤ B v v) : length B v ^ 2 = B v v := Real.sq_sqrt h

/-- Timelike vectors have positive length. -/
theorem Timelike.length_pos (h : Timelike B v) : 0 < length B v := Real.sqrt_pos.2 h

/-- The zero vector has length zero. -/
@[simp]
theorem length_zero : length B 0 = 0 := by simp [length]

/-- Lengths scale with factors that are not negative. -/
theorem length_smul {c : ℝ} (hc : 0 ≤ c) (v : V) : length B (c • v) = c * length B v := by
  rw [length, sq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, length]

namespace IsLorentzian

variable (hB : IsLorentzian B)
include hB

/-- A nonzero vector of the causal cone has a positive product with `t`. -/
theorem pos_of_mem_causalCone (ht : Timelike B t) (hv : v ∈ causalCone B t) (h0 : v ≠ 0) :
    0 < B t v :=
  hv.2.lt_of_ne' (hB.ne_zero_of_causal ht ⟨h0, hv.1⟩)

omit hB in
/-- Every causal vector `v` is in the causal cone of `t`, or `-v` is. -/
theorem mem_or_neg_mem_causalCone (hv : 0 ≤ B v v) :
    v ∈ causalCone B t ∨ -v ∈ causalCone B t := by
  rcases le_total 0 (B t v) with h | h
  · exact .inl ⟨hv, h⟩
  · exact .inr ⟨by simpa using hv, by simpa using h⟩

/-- Vectors of the same causal cone have a product that is not negative. -/
theorem nonneg_of_mem (ht : Timelike B t) (hu : u ∈ causalCone B t) (hv : v ∈ causalCone B t) :
    0 ≤ B u v := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have htu := hB.pos_of_mem_causalCone ht hu hu0
  have htv := hB.pos_of_mem_causalCone ht hv hv0
  have h0 : B t (B t v • u + (-B t u) • v) = 0 := by simp; ring
  have h1 : B (B t v • u + (-B t u) • v) (B t v • u + (-B t u) • v) ≤ 0 := by
    rcases hB.spacelike_of_orthogonal ht h0 with h | h
    · rw [h, map_zero]
    · exact h.le
  rw [sq_comb hB.isSymm] at h1
  have h2 := mul_nonneg (sq_nonneg (B t v)) hu.1
  have h3 := mul_nonneg (sq_nonneg (-B t u)) hv.1
  by_contra! h
  have h4 : 0 < B t v * B t u * -B u v := mul_pos (mul_pos htv htu) (neg_pos.2 h)
  linarith

/-- A future timelike vector and a nonzero future causal vector have a positive product. -/
theorem pos_of_mem (ht : Timelike B t) (hu : u ∈ timeCone B t) (hv : v ∈ causalCone B t)
    (h0 : v ≠ 0) : 0 < B u v :=
  (hB.nonneg_of_mem ht (timeCone_subset_causalCone hu) hv).lt_of_ne'
    (hB.ne_zero_of_causal hu.1 ⟨h0, hv.1⟩)

/-- Two timelike vectors have the same or the opposite time orientation, and not both. -/
theorem sameOrientation_or (hu : Timelike B u) (hv : Timelike B v) :
    Xor (SameOrientation B u v) (SameOrientation B u (-v)) := by
  rcases (hB.ne_zero_of_causal hu hv.causal).lt_or_gt with h | h
  · exact .inr ⟨by simpa [SameOrientation] using h, h.not_gt⟩
  · exact .inl ⟨h, by simpa [SameOrientation] using h.le⟩

/-- Having the same time orientation is transitive for timelike vectors. -/
theorem sameOrientation_trans (hu : Timelike B u) (hv : Timelike B v) (hw : Timelike B w)
    (huv : SameOrientation B u v) (hvw : SameOrientation B v w) : SameOrientation B u w :=
  hB.pos_of_mem hv ⟨hu, by rwa [hB.symm]⟩ ⟨hw.le, hvw.le⟩ hw.ne_zero

/-- Having the same time orientation is an equivalence relation on the timelike vectors. By
`sameOrientation_or` it has at most two classes. -/
theorem sameOrientation_equivalence :
    Equivalence fun u v : {v // Timelike B v} => SameOrientation B u v where
  refl u := u.2
  symm {u v} h := by rwa [SameOrientation, hB.symm]
  trans {u v w} := hB.sameOrientation_trans u.2 v.2 w.2

/-- The time cone depends only on the time orientation. -/
theorem timeCone_eq (ht : Timelike B t) (hu : u ∈ timeCone B t) : timeCone B u = timeCone B t := by
  ext v
  exact ⟨fun h => ⟨h.1, hB.sameOrientation_trans ht hu.1 h.1 hu.2 h.2⟩, fun h =>
    ⟨h.1, hB.pos_of_mem ht hu (timeCone_subset_causalCone h) (Timelike.ne_zero h.1)⟩⟩

/-- If `u` lies in the time cone of `t`, then `t` lies in the time cone of `u`. -/
theorem mem_timeCone_comm (ht : Timelike B t) (hu : u ∈ timeCone B t) : t ∈ timeCone B u :=
  ⟨ht, by rw [hB.symm]; exact hu.2⟩

/-- The causal cone depends only on the time orientation. -/
theorem causalCone_eq (ht : Timelike B t) (hu : u ∈ timeCone B t) :
    causalCone B u = causalCone B t := by
  have key : ∀ {t u}, Timelike B t → u ∈ timeCone B t → causalCone B t ⊆ causalCone B u :=
    fun ht hu v hv => ⟨hv.1, hB.nonneg_of_mem ht (timeCone_subset_causalCone hu) hv⟩
  exact (key hu.1 (hB.mem_timeCone_comm ht hu)).antisymm (key ht hu)

/-- The sum of a future timelike and a future causal vector is timelike. -/
theorem add_mem_timeCone (ht : Timelike B t) (hu : u ∈ timeCone B t) (hv : v ∈ causalCone B t) :
    u + v ∈ timeCone B t := by
  have h := hB.nonneg_of_mem ht (timeCone_subset_causalCone hu) hv
  refine ⟨?_, by rw [map_add]; exact add_pos_of_pos_of_nonneg hu.2 hv.2⟩
  rw [sq_add hB.isSymm]
  linarith [hu.1, hv.1]

/-- The sum of two future causal vectors is causal, or zero. -/
theorem add_mem_causalCone (ht : Timelike B t) (hu : u ∈ causalCone B t)
    (hv : v ∈ causalCone B t) : u + v ∈ causalCone B t := by
  have h := hB.nonneg_of_mem ht hu hv
  refine ⟨?_, by rw [map_add]; exact add_nonneg hu.2 hv.2⟩
  rw [sq_add hB.isSymm]
  linarith [hu.1, hv.1]

/-- The time cone of a timelike vector is convex. -/
theorem convex_timeCone (ht : Timelike B t) : Convex ℝ (timeCone B t) := by
  refine convex_iff_forall_pos.2 fun u hu v hv a b ha hb _ => ?_
  exact hB.add_mem_timeCone ht (smul_mem_timeCone ha hu)
    (timeCone_subset_causalCone (smul_mem_timeCone hb hv))

/-- The causal cone of a timelike vector is convex. -/
theorem convex_causalCone (ht : Timelike B t) : Convex ℝ (causalCone B t) :=
  fun _ hu _ hv _ _ ha hb _ =>
    hB.add_mem_causalCone ht (smul_mem_causalCone ha hu) (smul_mem_causalCone hb hv)

/-- If `v` and `-v` are both in the causal cone, then `v` is zero. -/
theorem eq_zero_of_mem_of_neg_mem (ht : Timelike B t) (hv : v ∈ causalCone B t)
    (hv' : -v ∈ causalCone B t) : v = 0 := by
  by_contra h0
  have := hB.pos_of_mem_causalCone ht hv h0
  have h := hv'.2
  rw [map_neg] at h
  linarith

/-- If the sum of two vectors of the same causal cone has square zero, then the second one is a
multiple of the first one, provided that the first one is not zero. -/
theorem exists_smul_of_add_null (ht : Timelike B t) (hu : u ∈ causalCone B t)
    (hv : v ∈ causalCone B t) (hu0 : u ≠ 0) (h : B (u + v) (u + v) = 0) : ∃ c : ℝ, v = c • u := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact ⟨0, by simp⟩
  have h1 := hB.nonneg_of_mem ht hu hv
  rw [sq_add hB.isSymm] at h
  exact hB.exists_smul_of_causal_of_orthogonal ⟨hu0, hu.1⟩ ⟨hv0, hv.1⟩
    (by linarith [hu.1, hv.1])

/-- For every spacelike vector `v`, zero included, some future timelike vector is orthogonal to
it. -/
theorem exists_orthogonal_mem_timeCone (ht : Timelike B t) (hv : Spacelike B v) :
    ∃ u ∈ timeCone B t, B u v = 0 := by
  rcases hv with rfl | hv
  · exact ⟨t, self_mem_timeCone ht, map_zero _⟩
  have hq : 0 ≤ B t v ^ 2 / -B v v := div_nonneg (sq_nonneg _) (neg_pos.2 hv).le
  have hv' := hv.ne
  have ht' : 0 < B t t := ht
  refine ⟨(1 : ℝ) • t + (-(B t v / B v v)) • v, ⟨?_, ?_⟩, ?_⟩
  · rw [sq_comb hB.isSymm]
    have : 1 ^ 2 * B t t + 2 * (1 * -(B t v / B v v)) * B t v + (-(B t v / B v v)) ^ 2 * B v v =
      B t t + B t v ^ 2 / -B v v := by field_simp; ring
    rw [this]; linarith
  · have : B t ((1 : ℝ) • t + (-(B t v / B v v)) • v) = B t t + B t v ^ 2 / -B v v := by
      simp; field_simp
    rw [this]; linarith
  · simp; field_simp; ring

/-- For every vector `v` with negative square some future timelike vector has a negative product
with it. -/
theorem exists_neg_mem_timeCone (ht : Timelike B t) (hv : B v v < 0) :
    ∃ u ∈ timeCone B t, B u v < 0 := by
  obtain ⟨u, hu, huv⟩ := hB.exists_orthogonal_mem_timeCone ht (.inr hv)
  have hu' : 0 < B u u := hu.1
  have hk : 0 < -B v v := neg_pos.2 hv
  obtain ⟨ε, hε, hε1, hεq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * -B v v < B u u := by
    refine ⟨min 1 (B u u / (2 * -B v v)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ B u u / (2 * -B v v) * -B v v :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hk.le
      _ = B u u / 2 := by rw [div_mul_eq_div_div, div_mul_cancel₀ _ hk.ne']
      _ < _ := half_lt_self hu'
  refine ⟨(1 : ℝ) • u + ε • v, ?_, ?_⟩
  · rw [← hB.timeCone_eq ht hu]
    refine ⟨?_, by simpa [huv] using hu'⟩
    rw [sq_comb hB.isSymm, huv]
    have : ε ^ 2 * -B v v ≤ ε * -B v v :=
      mul_le_mul_of_nonneg_right (by nlinarith) hk.le
    linarith
  · simpa [huv] using mul_neg_of_pos_of_neg hε hv

/-- The causal cone is the dual of the time cone: `v` is in it exactly if its product with every
future timelike vector is not negative. -/
theorem mem_causalCone_iff_forall (ht : Timelike B t) :
    v ∈ causalCone B t ↔ ∀ u ∈ timeCone B t, 0 ≤ B u v := by
  refine ⟨fun hv u hu => hB.nonneg_of_mem ht (timeCone_subset_causalCone hu) hv, fun h => ?_⟩
  refine ⟨?_, h t (self_mem_timeCone ht)⟩
  by_contra! hv
  obtain ⟨u, hu, huv⟩ := hB.exists_neg_mem_timeCone ht hv
  exact huv.not_ge (h u hu)

/-- The time cone is the strict dual of the causal cone. -/
theorem mem_timeCone_iff_forall (ht : Timelike B t) :
    v ∈ timeCone B t ↔ ∀ u ∈ causalCone B t, u ≠ 0 → 0 < B u v := by
  refine ⟨fun hv u hu h0 => by rw [hB.symm]; exact hB.pos_of_mem ht hv hu h0, fun h => ?_⟩
  have hv : v ∈ causalCone B t := (hB.mem_causalCone_iff_forall ht).2 fun u hu =>
    (h u (timeCone_subset_causalCone hu) (Timelike.ne_zero hu.1)).le
  have h0 : v ≠ 0 := by
    rintro rfl
    simpa using h t (timeCone_subset_causalCone (self_mem_timeCone ht)) ht.ne_zero
  exact ⟨h v hv h0, hB.pos_of_mem_causalCone ht hv h0⟩

/-- The reversed Cauchy–Schwarz inequality for vectors with the same time orientation. -/
theorem length_mul_length_le (ht : Timelike B t) (hu : u ∈ causalCone B t)
    (hv : v ∈ causalCone B t) : length B u * length B v ≤ B u v := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  refine abs_le_of_sq_le_sq' ?_ (hB.nonneg_of_mem ht hu hv) |>.2
  rw [mul_pow, sq_length hu.1, sq_length hv.1]
  exact hB.mul_le_sq ⟨hu0, hu.1⟩ v

/-- Equality holds exactly if both vectors point in the same direction. -/
theorem length_mul_length_eq_iff (ht : Timelike B t) (hu : u ∈ causalCone B t)
    (hv : v ∈ causalCone B t) : length B u * length B v = B u v ↔ SameRay ℝ u v := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  constructor
  · intro h
    have h' : B u u * B v v = B u v ^ 2 := by
      rw [← h, mul_pow, sq_length hu.1, sq_length hv.1]
    obtain ⟨c, rfl⟩ := (hB.mul_eq_sq_iff ⟨hu0, hu.1⟩ ⟨hv0, hv.1⟩).1 h'
    have hc : 0 ≤ c := by
      have h1 := hv.2
      rw [map_smul, smul_eq_mul] at h1
      exact nonneg_of_mul_nonneg_left h1 (hB.pos_of_mem_causalCone ht hu hu0)
    exact SameRay.sameRay_nonneg_smul_right u hc
  · intro h
    obtain ⟨c, hc, rfl⟩ := h.exists_nonneg_left hu0
    rw [length_smul hc, map_smul, smul_eq_mul, ← sq_length hu.1]; ring

/-- The reversed triangle inequality: for two vectors of the same causal cone the length of the sum
is at least the sum of the lengths. -/
theorem length_add_le (ht : Timelike B t) (hu : u ∈ causalCone B t) (hv : v ∈ causalCone B t) :
    length B u + length B v ≤ length B (u + v) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_add hB.isSymm, add_sq, sq_length hu.1, sq_length hv.1]
  linarith [hB.length_mul_length_le ht hu hv]

/-- Equality in the reversed triangle inequality holds exactly if both vectors point in the same
direction. -/
theorem length_add_eq_iff (ht : Timelike B t) (hu : u ∈ causalCone B t)
    (hv : v ∈ causalCone B t) :
    length B u + length B v = length B (u + v) ↔ SameRay ℝ u v := by
  rw [← hB.length_mul_length_eq_iff ht hu hv,
    ← sq_eq_sq₀ (add_nonneg (length_nonneg u) (length_nonneg v)) (length_nonneg _),
    sq_length (hB.add_mem_causalCone ht hu hv).1, sq_add hB.isSymm, add_sq, sq_length hu.1,
    sq_length hv.1]
  constructor <;> intro h <;> linarith

end IsLorentzian

end LorentzianGeometry
