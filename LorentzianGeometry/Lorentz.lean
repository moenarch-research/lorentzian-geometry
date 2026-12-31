/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LorentzianGeometry.Causal
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Lorentz transformations

The Lorentz group of a form `B` consists of the linear equivalences that preserve `B`. The
orthochronous ones also map the future to the future. A map that preserves the interval between any
two events is a Lorentz transformation followed by a translation, if it is surjective. In finite
dimension it is always surjective.

A *boost* is a hyperbolic rotation in the plane of a timelike unit vector `e` and a spacelike unit
vector `n` orthogonal to it. It is given by its rapidity. Boosts are *active* here: the boost with
velocity `v` moves the events, and it takes a body at rest to a body with velocity `v`. The
coordinates of a fixed event in the rest frame of a body with velocity `v` are given by the inverse,
the boost with velocity `-v`. This is the formula `t' = (t - v * x) / √(1 - v ^ 2)` of many texts.

## Main results

* `IsLorentzian.exists_lorentzGroup_of_interval`: surjective maps that preserve the interval are
  affine.
* `IsLorentzian.surjective_of_interval`: in finite dimension surjectivity follows.
* `IsLorentzian.exists_orthochronous_map_eq`: the orthochronous Lorentz group acts transitively on
  the future timelike unit vectors.
* `boost_add`, `boostHom`: rapidities add, so the boosts of a plane form a group.
* `boost_artanh_mul`: velocities add by the relativistic rule `(v + w) / (1 + v * w)`.
* `IsLorentzian.exists_orthochronous_simultaneous_iff`: a Lorentz transformation can make two events
  simultaneous if and only if their difference is spacelike or zero.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983
-/

@[expose] public section

namespace LorentzianGeometry

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem apply_inv_self (f : V ≃ₗ[ℝ] V) (v : V) : f (f⁻¹ v) = v := f.apply_symm_apply v

theorem inv_apply_self (f : V ≃ₗ[ℝ] V) (v : V) : f⁻¹ (f v) = v := f.symm_apply_apply v

/-- The Lorentz group of `B`: all linear equivalences that preserve `B`. -/
def lorentzGroup (B : BilinForm ℝ V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {f | ∀ u v, B (f u) (f v) = B u v}
  mul_mem' {f g} hf hg u v := (hf (g u) (g v)).trans (hg u v)
  one_mem' _ _ := rfl
  inv_mem' {f} hf u v := by
    have := hf (f⁻¹ u) (f⁻¹ v)
    rw [apply_inv_self, apply_inv_self] at this
    exact this.symm

variable {B : BilinForm ℝ V} {t u v w x y : V}

/-- A linear equivalence is a Lorentz transformation if it preserves all products. -/
theorem mem_lorentzGroup {f : V ≃ₗ[ℝ] V} :
    f ∈ lorentzGroup B ↔ ∀ u v, B (f u) (f v) = B u v := Iff.rfl

/-- For a symmetric form it is enough to preserve squares. -/
theorem mem_lorentzGroup_of_sq (hB : B.IsSymm) {f : V ≃ₗ[ℝ] V} (h : ∀ v, B (f v) (f v) = B v v) :
    f ∈ lorentzGroup B := by
  intro u v
  have h1 := h (u + v)
  rw [map_add, sq_add hB, sq_add hB, h u, h v] at h1
  linarith

namespace IsLorentzian

variable (hB : IsLorentzian B)
include hB

/-- A Lorentz transformation that takes `t` to the future of `t` preserves the time cone. -/
theorem map_mem_timeCone (ht : Timelike B t) {f : V ≃ₗ[ℝ] V} (hf : f ∈ lorentzGroup B)
    (hft : 0 < B t (f t)) (hv : v ∈ timeCone B t) : f v ∈ timeCone B t := by
  have h1 : f t ∈ timeCone B t := ⟨by rw [hf]; exact ht, hft⟩
  rw [← hB.timeCone_eq ht h1]
  exact ⟨by rw [hf]; exact hv.1, by rw [hf]; exact hv.2⟩

/-- The orthochronous Lorentz group: the Lorentz transformations that take `t` to the future. -/
def orthochronous (ht : Timelike B t) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {f | f ∈ lorentzGroup B ∧ 0 < B t (f t)}
  mul_mem' {f g} hf hg := ⟨mul_mem hf.1 hg.1,
    (hB.map_mem_timeCone ht hf.1 hf.2 ⟨by rw [hg.1]; exact ht, hg.2⟩).2⟩
  one_mem' := ⟨one_mem _, ht⟩
  inv_mem' {f} hf := ⟨inv_mem hf.1, by
    have := hf.1 (f⁻¹ t) t
    rw [apply_inv_self] at this
    rw [hB.symm, ← this]; exact hf.2⟩

/-- A Lorentz transformation is orthochronous if it takes `t` to a vector with the time orientation
of `t`. -/
theorem mem_orthochronous (ht : Timelike B t) {f : V ≃ₗ[ℝ] V} :
    f ∈ hB.orthochronous ht ↔ f ∈ lorentzGroup B ∧ 0 < B t (f t) := Iff.rfl

/-- For every Lorentz transformation `f` exactly one of `f` and `-f` is orthochronous. -/
theorem orthochronous_or_neg (ht : Timelike B t) {f : V ≃ₗ[ℝ] V} (hf : f ∈ lorentzGroup B) :
    Xor (f ∈ hB.orthochronous ht) (f.trans (LinearEquiv.neg ℝ) ∈ hB.orthochronous ht) := by
  have hn : f.trans (LinearEquiv.neg ℝ) ∈ lorentzGroup B := fun u v => by simpa using hf u v
  have h1 : Timelike B (f t) := by rw [Timelike, hf]; exact ht
  simpa [mem_orthochronous, hf, hn, SameOrientation] using hB.sameOrientation_or ht h1

/-- An orthochronous transformation preserves the time cone in both directions. -/
theorem map_mem_timeCone_iff (ht : Timelike B t) {f : V ≃ₗ[ℝ] V} (hf : f ∈ hB.orthochronous ht) :
    f v ∈ timeCone B t ↔ v ∈ timeCone B t := by
  refine ⟨fun h => ?_, hB.map_mem_timeCone ht hf.1 hf.2⟩
  have hi := inv_mem hf
  have := hB.map_mem_timeCone ht hi.1 hi.2 h
  rwa [inv_apply_self] at this

/-- An orthochronous transformation preserves the causal cone in both directions. -/
theorem map_mem_causalCone_iff (ht : Timelike B t) {f : V ≃ₗ[ℝ] V}
    (hf : f ∈ hB.orthochronous ht) : f v ∈ causalCone B t ↔ v ∈ causalCone B t := by
  have key : ∀ {f : V ≃ₗ[ℝ] V} {v}, f ∈ hB.orthochronous ht → v ∈ causalCone B t →
      f v ∈ causalCone B t := by
    intro f v hf hv
    have h1 : f t ∈ timeCone B t := hB.map_mem_timeCone ht hf.1 hf.2 (self_mem_timeCone ht)
    rw [← hB.causalCone_eq ht h1]
    exact ⟨by rw [hf.1]; exact hv.1, by rw [hf.1]; exact hv.2⟩
  refine ⟨fun h => ?_, key hf⟩
  have := key (inv_mem hf) h
  rwa [inv_apply_self] at this

/-- Orthochronous Lorentz transformations preserve the chronological order. -/
theorem chron_map_iff (ht : Timelike B t) {f : V ≃ₗ[ℝ] V} (hf : f ∈ hB.orthochronous ht) :
    Chron B t (f x) (f y) ↔ Chron B t x y := by
  rw [Chron, ← map_sub, hB.map_mem_timeCone_iff ht hf, Chron]

/-- Orthochronous Lorentz transformations preserve the causal order. -/
theorem causalLE_map_iff (ht : Timelike B t) {f : V ≃ₗ[ℝ] V} (hf : f ∈ hB.orthochronous ht) :
    CausalLE B t (f x) (f y) ↔ CausalLE B t x y := by
  rw [CausalLE, ← map_sub, hB.map_mem_causalCone_iff ht hf, CausalLE]

/-- A map that preserves the interval between any two events preserves all products of differences
with the image of zero. -/
theorem apply_sub_of_interval {f : V → V}
    (h : ∀ x y, B (f x - f y) (f x - f y) = B (x - y) (x - y)) (x y : V) :
    B (f x - f 0) (f y - f 0) = B x y := by
  have e : ∀ a b : V, B (a - b) (a - b) = B a a - 2 * B a b + B b b := fun a b => by
    simp only [map_sub, LinearMap.sub_apply, hB.symm b a]; ring
  have h0 : ∀ x, B (f x - f 0) (f x - f 0) = B x x := fun x => by simpa using h x 0
  have h1 := h x y
  rw [← sub_sub_sub_cancel_right (f x) (f y) (f 0), e, e x y, h0, h0] at h1
  linarith

/-- In finite dimension every map that preserves the interval between any two events is surjective.
In infinite dimension this is false, because an isometry of the space part need not be
surjective. -/
theorem surjective_of_interval [FiniteDimensional ℝ V] {f : V → V}
    (h : ∀ x y, B (f x - f y) (f x - f y) = B (x - y) (x - y)) : Function.Surjective f := by
  obtain ⟨k, hk⟩ : ∃ k : V → V, ∀ x, k x = f x - f 0 := ⟨_, fun _ => rfl⟩
  have h2 : ∀ x y, B (k x) (k y) = B x y := fun x y => by
    rw [hk, hk]; exact hB.apply_sub_of_interval h x y
  let b := Module.finBasis ℝ V
  -- The images of a basis are linearly independent, so they span the space.
  have hli : LinearIndependent ℝ fun i => k (b i) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    refine Fintype.linearIndependent_iff.1 b.linearIndependent c ?_
    refine hB.eq_zero_of_forall fun u => ?_
    simpa only [map_sum, map_smul, h2, map_zero] using congrArg (B (k u)) hc
  have hspan : ∀ y, ∃ c : Fin (Module.finrank ℝ V) → ℝ, ∑ i, c i • k (b i) = y := fun y =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hli.span_eq_top_of_card_eq_finrank' (by simp) ▸ Submodule.mem_top)
  intro y
  obtain ⟨c, hc⟩ := hspan (y - f 0)
  refine ⟨∑ i, c i • b i, sub_left_injective (b := f 0) (sub_eq_zero.1 ?_)⟩
  refine hB.eq_zero_of_forall fun u => ?_
  obtain ⟨d, rfl⟩ := hspan u
  change B _ (f _ - f 0 - (y - f 0)) = 0
  rw [← hk, ← hc]
  simp [h2, LinearMap.sum_apply]

/-- A surjective map that preserves the interval between any two events is a Lorentz transformation
followed by a translation. Linearity is a conclusion and not a hypothesis. In finite dimension the
map is surjective by `surjective_of_interval`. -/
theorem exists_lorentzGroup_of_interval {f : V → V} (hs : Function.Surjective f)
    (h : ∀ x y, B (f x - f y) (f x - f y) = B (x - y) (x - y)) :
    ∃ g ∈ lorentzGroup B, ∀ x, f x = g x + f 0 := by
  set k : V → V := fun x => f x - f 0 with hk
  have hks : Function.Surjective k := fun y => (hs (y + f 0)).imp fun x hx => by simp [hk, hx]
  have h2 : ∀ x y, B (k x) (k y) = B x y := hB.apply_sub_of_interval h
  have hadd : ∀ x y, k (x + y) = k x + k y := fun x y => by
    rw [← sub_eq_zero]
    refine hB.eq_zero_of_forall fun u => ?_
    obtain ⟨z, rfl⟩ := hks u
    simp [h2]
  have hsmul : ∀ (c : ℝ) x, k (c • x) = c • k x := fun c x => by
    rw [← sub_eq_zero]
    refine hB.eq_zero_of_forall fun u => ?_
    obtain ⟨z, rfl⟩ := hks u
    simp [h2]
  have hinj : Function.Injective k := fun x y hxy => by
    rw [← sub_eq_zero]
    refine hB.eq_zero_of_forall fun u => ?_
    rw [map_sub, ← h2, ← h2 u y, hxy, sub_self]
  let g : V →ₗ[ℝ] V := { toFun := k, map_add' := hadd, map_smul' := hsmul }
  exact ⟨LinearEquiv.ofBijective g ⟨hinj, hks⟩, h2, fun x => by simp [g, hk]⟩

/-- The reflection at the hyperplane orthogonal to `n`, for `B n n ≠ 0`, is a Lorentz
transformation. -/
theorem exists_reflection {n : V} (hn : B n n ≠ 0) :
    ∃ f ∈ lorentzGroup B, ∀ v, f v = v - (2 * B n v / B n n) • n := by
  have h2 : ((2 / B n n) • B n) n = 2 := by simp [hn]
  refine ⟨Module.reflection h2, ?_, ?_⟩
  · refine mem_lorentzGroup_of_sq hB.isSymm fun v => ?_
    have := sq_comb hB.isSymm 1 (-(2 * B n v / B n n)) v n
    rw [Module.reflection_apply]
    have e : v - ((2 / B n n) • B n) v • n = (1 : ℝ) • v + (-(2 * B n v / B n n)) • n := by
      rw [one_smul, neg_smul, sub_eq_add_neg]; congr 3; simp; ring
    rw [e, this, hB.symm v n]
    field_simp; ring
  · intro v
    rw [Module.reflection_apply]; congr 2; simp; ring

/-- The orthochronous Lorentz group acts transitively on the observers: any future timelike unit
vector can be taken to any other one. -/
theorem exists_orthochronous_map_eq (ht : Timelike B t) (hu : u ∈ timeCone B t)
    (hw : w ∈ timeCone B t) (hu1 : B u u = 1) (hw1 : B w w = 1) :
    ∃ f ∈ hB.orthochronous ht, f u = w := by
  have huw : 0 < B u w :=
    hB.pos_of_mem ht hu (timeCone_subset_causalCone hw) (Timelike.ne_zero hw.1)
  have hs : B (u + w) (u + w) = 2 * (1 + B u w) := by rw [sq_add hB.isSymm, hu1, hw1]; ring
  -- Reflect at the complement of `u + w`, which takes `u` to `-w`, and then at that of `w`.
  obtain ⟨f, hf, hf'⟩ := hB.exists_reflection (n := u + w) (by rw [hs]; positivity)
  obtain ⟨g, hg, hg'⟩ := hB.exists_reflection (n := w) (by rw [hw1]; exact one_ne_zero)
  have hfu : f u = -w := by
    have : 2 * B (u + w) u / B (u + w) (u + w) = 1 := by
      rw [hs, map_add, LinearMap.add_apply, hu1, hB.symm w u]; field_simp
    rw [hf', this]; module
  have hgf : (g * f) u = w := by
    rw [mul_apply_eq_comp, hfu, hg', hw1, map_neg, hw1]; module
  refine ⟨g * f, ⟨mul_mem hg hf, ?_⟩, hgf⟩
  -- The map takes the future vector `u` to the future vector `w`, so it preserves the future.
  have h1 := mul_mem hg hf u t
  rw [hgf] at h1
  have h2 : Timelike B ((g * f) t) := by rw [Timelike, mul_mem hg hf]; exact ht
  refine hB.sameOrientation_trans ht hw.1 h2 hw.2 ?_
  rw [SameOrientation, h1, hB.symm]; exact hu.2

/-- The relativity of simultaneity, for Lorentz transformations: some orthochronous transformation
gives `x` and `y` the same time coordinate if and only if their difference is spacelike or zero. -/
theorem exists_orthochronous_simultaneous_iff (ht : Timelike B t) :
    (∃ f ∈ hB.orthochronous ht, B t (f x) = B t (f y)) ↔ Spacelike B (y - x) := by
  constructor
  · rintro ⟨f, hf, h⟩
    have h1 : B t (f (y - x)) = 0 := by rw [map_sub, map_sub, h, sub_self]
    rcases hB.spacelike_of_orthogonal ht h1 with h2 | h2
    · exact .inl ((map_eq_zero_iff f f.injective).1 h2)
    · exact .inr (by rwa [hf.1] at h2)
  · intro h
    obtain ⟨u, hu, huv⟩ := hB.exists_orthogonal_mem_timeCone ht h
    obtain ⟨a, ha, ha1⟩ := exists_unit hu.1
    obtain ⟨b, hb, hb1⟩ := exists_unit ht
    obtain ⟨f, hf, hfu⟩ := hB.exists_orthochronous_map_eq ht (smul_mem_timeCone ha hu)
      (smul_mem_timeCone hb (self_mem_timeCone ht)) ha1 hb1
    refine ⟨f, hf, ?_⟩
    have h1 := hf.1 (a • u) (y - x)
    rw [hfu, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, huv, smul_zero,
      smul_eq_mul, mul_eq_zero_iff_left hb.ne', map_sub, map_sub, sub_eq_zero] at h1
    exact h1.symm

end IsLorentzian

/-! ### Boosts -/

/-- A timelike unit vector `e` and a spacelike unit vector `n` that are orthogonal. -/
structure IsPlaneFrame (B : BilinForm ℝ V) (e n : V) : Prop where
  /-- The vector `e` is a timelike unit vector. -/
  sq_left : B e e = 1
  /-- The vector `n` is a spacelike unit vector. -/
  sq_right : B n n = -1
  /-- Both vectors are orthogonal. -/
  orthogonal : B e n = 0

/-- The boost with rapidity `φ` in the plane of `e` and `n`. On the plane it is the hyperbolic
rotation `e ↦ cosh φ • e + sinh φ • n`, `n ↦ sinh φ • e + cosh φ • n`; vectors orthogonal to `e` and
`n` are fixed. -/
noncomputable def boost (B : BilinForm ℝ V) (e n : V) (φ : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id + ((Real.cosh φ - 1) • B e - Real.sinh φ • B n).smulRight e +
    (Real.sinh φ • B e - (Real.cosh φ - 1) • B n).smulRight n

variable {e n : V}

/-- The boost as a formula: only the components along `e` and `n` change. -/
theorem boost_apply (φ : ℝ) (v : V) :
    boost B e n φ v = v + ((Real.cosh φ - 1) * B e v - Real.sinh φ * B n v) • e +
      (Real.sinh φ * B e v - (Real.cosh φ - 1) * B n v) • n := by simp [boost]

/-- The boost with rapidity zero is the identity. -/
@[simp]
theorem boost_zero : boost B e n 0 = LinearMap.id := by ext v; simp [boost_apply]

/-- A boost fixes all vectors orthogonal to its plane. -/
theorem boost_of_orthogonal (φ : ℝ) (he : B e v = 0) (hn : B n v = 0) : boost B e n φ v = v := by
  simp [boost_apply, he, hn]

section Boost

variable (hB : B.IsSymm) (h : IsPlaneFrame B e n)
include hB h

/-- The image of the timelike unit vector of the plane. -/
theorem boost_left (φ : ℝ) : boost B e n φ e = Real.cosh φ • e + Real.sinh φ • n := by
  rw [boost_apply, h.sq_left, hB.eq n e, h.orthogonal]; module

omit hB in
/-- The image of the spacelike unit vector of the plane. -/
theorem boost_right (φ : ℝ) : boost B e n φ n = Real.sinh φ • e + Real.cosh φ • n := by
  rw [boost_apply, h.sq_right, h.orthogonal]; module

omit hB in
/-- The time coordinate after a boost. -/
theorem left_boost (φ : ℝ) (v : V) :
    B e (boost B e n φ v) = Real.cosh φ * B e v - Real.sinh φ * B n v := by
  simp only [boost_apply, map_add, map_smul, h.sq_left, h.orthogonal, smul_eq_mul]; ring

/-- The space coordinate after a boost, up to the sign. -/
theorem right_boost (φ : ℝ) (v : V) :
    B n (boost B e n φ v) = Real.cosh φ * B n v - Real.sinh φ * B e v := by
  simp only [boost_apply, map_add, map_smul, h.sq_right, hB.eq n e, h.orthogonal, smul_eq_mul]; ring

/-- Rapidities add. -/
theorem boost_add (φ ψ : ℝ) : boost B e n (φ + ψ) = boost B e n φ ∘ₗ boost B e n ψ := by
  ext v
  rw [LinearMap.comp_apply, boost_apply φ, left_boost h, right_boost hB h, boost_apply,
    boost_apply, Real.cosh_add, Real.sinh_add]
  module

/-- The boost as a linear equivalence. Its inverse is the boost with the opposite rapidity. -/
noncomputable def boostEquiv (φ : ℝ) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinearMap (boost B e n φ) (boost B e n (-φ))
    (by rw [← boost_add hB h, add_neg_cancel, boost_zero])
    (by rw [← boost_add hB h, neg_add_cancel, boost_zero])

/-- The linear equivalence `boostEquiv` acts as the boost. -/
@[simp]
theorem boostEquiv_apply (φ : ℝ) (v : V) : boostEquiv hB h φ v = boost B e n φ v := rfl

/-- Boosts are Lorentz transformations. -/
theorem boostEquiv_mem (φ : ℝ) : boostEquiv hB h φ ∈ lorentzGroup B := by
  refine mem_lorentzGroup_of_sq hB fun v => ?_
  have h1 := Real.cosh_sq φ
  rw [boostEquiv_apply]
  conv_lhs => rw [boost_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h.sq_left, h.sq_right, h.orthogonal, hB.eq n e, hB.eq v e, hB.eq v n]
  linear_combination (B e v ^ 2 - B n v ^ 2) * h1

/-- The boosts of a plane are a one-parameter subgroup of the Lorentz group. -/
noncomputable def boostHom : Multiplicative ℝ →* lorentzGroup B where
  toFun φ := ⟨boostEquiv hB h φ.toAdd, boostEquiv_mem hB h _⟩
  map_one' := by ext v; simp
  map_mul' φ ψ := by ext v; simp [boost_add hB h]

/-- The homomorphism `boostHom` takes a rapidity to its boost. -/
theorem boostHom_apply (φ : ℝ) (v : V) :
    (boostHom hB h (Multiplicative.ofAdd φ) : V ≃ₗ[ℝ] V) v = boost B e n φ v := rfl

/-- Different rapidities give different boosts. -/
theorem boostHom_injective : Function.Injective (boostHom hB h) := by
  intro φ ψ hφ
  have h1 : boost B e n φ.toAdd e = boost B e n ψ.toAdd e :=
    congrArg (fun f : lorentzGroup B => (f : V ≃ₗ[ℝ] V) e) hφ
  have h2 := congrArg (B n) h1
  rw [right_boost hB h, right_boost hB h, hB.eq n e, h.orthogonal, h.sq_left] at h2
  exact Multiplicative.toAdd.injective (by simpa using h2)

/-- Boosts take the null direction `e + n` to a multiple of itself. The factor `exp φ` is the
Doppler factor. -/
theorem boost_null (φ : ℝ) : boost B e n φ (e + n) = Real.exp φ • (e + n) := by
  rw [map_add, boost_left hB h, boost_right h, ← Real.cosh_add_sinh]; module

/-- The boost with velocity `v` takes the observer `e` to the observer that moves with velocity `v`
in direction `n`. The factor `1 / √(1 - v ^ 2)` is the Lorentz factor. -/
theorem boost_artanh_left {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    boost B e n (Real.artanh v) e = (1 / √(1 - v ^ 2)) • (e + v • n) := by
  rw [boost_left hB h, Real.cosh_artanh hv, Real.sinh_artanh hv]; module

omit hB in
/-- The time coordinate after a boost with velocity `v`. The space coordinate of `x` is `-B n x`,
because of the sign convention. The boost moves the event `x`. To get the time coordinate of the
unmoved event in the frame that moves with velocity `v`, take the boost with velocity `-v`. -/
theorem left_boost_artanh {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) (x : V) :
    B e (boost B e n (Real.artanh v) x) = (B e x + v * -B n x) / √(1 - v ^ 2) := by
  rw [left_boost h, Real.cosh_artanh hv, Real.sinh_artanh hv]; ring

/-- The space coordinate after a boost with velocity `v`. As for `left_boost_artanh`, the boost with
velocity `-v` gives the coordinate of the unmoved event in the moving frame. -/
theorem right_boost_artanh {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) (x : V) :
    -B n (boost B e n (Real.artanh v) x) = (-B n x + v * B e x) / √(1 - v ^ 2) := by
  rw [right_boost hB h, Real.cosh_artanh hv, Real.sinh_artanh hv]; ring

end Boost

/-- The hyperbolic tangent of a sum. -/
theorem tanh_add (φ ψ : ℝ) :
    Real.tanh (φ + ψ) = (Real.tanh φ + Real.tanh ψ) / (1 + Real.tanh φ * Real.tanh ψ) := by
  have h1 := (Real.cosh_pos φ).ne'
  have h2 := (Real.cosh_pos ψ).ne'
  have h3 : Real.cosh φ * Real.cosh ψ + Real.sinh φ * Real.sinh ψ ≠ 0 := by
    rw [← Real.cosh_add]; exact (Real.cosh_pos _).ne'
  have h4 : 1 + Real.sinh φ / Real.cosh φ * (Real.sinh ψ / Real.cosh ψ) ≠ 0 := by
    have : 1 + Real.sinh φ / Real.cosh φ * (Real.sinh ψ / Real.cosh ψ) =
        (Real.cosh φ * Real.cosh ψ + Real.sinh φ * Real.sinh ψ) /
          (Real.cosh φ * Real.cosh ψ) := by field_simp
    rw [this]; exact div_ne_zero h3 (mul_ne_zero h1 h2)
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add, div_eq_div_iff h3 h4]
  field_simp

/-- The relativistic addition of velocities. -/
theorem artanh_add_artanh {v w : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.artanh v + Real.artanh w = Real.artanh ((v + w) / (1 + v * w)) := by
  rw [← Real.artanh_tanh (Real.artanh v + Real.artanh w), tanh_add, Real.tanh_artanh hv,
    Real.tanh_artanh hw]

/-- A boost with velocity `w` followed by a boost with velocity `v` in the same direction is the
boost with velocity `(v + w) / (1 + v * w)`. -/
theorem boost_artanh_mul (hB : B.IsSymm) (h : IsPlaneFrame B e n) {v w : ℝ}
    (hv : v ∈ Set.Ioo (-1 : ℝ) 1) (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    boost B e n (Real.artanh v) ∘ₗ boost B e n (Real.artanh w) =
      boost B e n (Real.artanh ((v + w) / (1 + v * w))) := by
  rw [← boost_add hB h, artanh_add_artanh hv hw]

/-- Boosts are orthochronous. -/
theorem IsLorentzian.boostEquiv_mem_orthochronous (hB : IsLorentzian B) (h : IsPlaneFrame B e n)
    (φ : ℝ) :
    boostEquiv hB.isSymm h φ ∈ hB.orthochronous (t := e) (by simp [Timelike, h.sq_left]) := by
  refine ⟨boostEquiv_mem hB.isSymm h φ, ?_⟩
  rw [boostEquiv_apply, left_boost h, h.sq_left, hB.symm n e, h.orthogonal]
  simpa using Real.cosh_pos φ

end LorentzianGeometry
