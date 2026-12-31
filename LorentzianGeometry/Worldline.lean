/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LorentzianGeometry.Causal
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Worldlines and the twin paradox

A traveller who moves uniformly from the event `x` to the event `y` ages by the proper time
`√(B (y - x) (y - x))`. For a traveller who changes the velocity these times are added up, or
integrated. The result is at most the proper time of the straight worldline with the same ends.
The theorems are about this sum and this integral. That a clock on the way shows it is an assumption
of physics.

## Main results

* `IsLorentzian.properTime_le`: a worldline of straight pieces has at most the proper time of the
  straight one.
* `IsLorentzian.properTime_eq_iff`: both are equal if and only if all pieces have the same
  direction.
* `IsLorentzian.integral_length_le`: the same inequality for continuously differentiable
  worldlines, in finite dimension. The case of equality is not treated there.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983
-/

@[expose] public section

namespace LorentzianGeometry

open LinearMap (BilinForm)

section Polygon

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : BilinForm ℝ V} {t : V} {x : ℕ → V} {n : ℕ}

/-- The proper time of the worldline that goes straight from `x 0` to `x 1`, then straight to `x 2`,
and so on up to `x n`. -/
noncomputable def properTime (B : BilinForm ℝ V) (x : ℕ → V) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, length B (x (i + 1) - x i)

/-- A worldline without pieces has proper time zero. -/
@[simp]
theorem properTime_zero : properTime B x 0 = 0 := rfl

/-- One more piece adds its length to the proper time. -/
theorem properTime_succ :
    properTime B x (n + 1) = properTime B x n + length B (x (n + 1) - x n) :=
  Finset.sum_range_succ _ _

namespace IsLorentzian

variable (hB : IsLorentzian B)
include hB

/-- If each vertex causally precedes the next one, then earlier vertices precede later ones. -/
theorem causalLE_of_steps (ht : Timelike B t) (h : ∀ i < n, CausalLE B t (x i) (x (i + 1)))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : CausalLE B t (x i) (x j) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl _
  | succ j _ ih => exact hB.causalLE_trans ht (ih (by lia)) (h j (by lia))

/-- A causal worldline that ends where it starts does not move. -/
theorem step_eq_zero_of_closed (ht : Timelike B t)
    (h : ∀ i < n, CausalLE B t (x i) (x (i + 1))) (h0 : x n - x 0 = 0) {i : ℕ} (hi : i < n) :
    x (i + 1) - x i = 0 := by
  have h1 := hB.causalLE_of_steps ht h (Nat.succ_le_of_lt hi) le_rfl
  have h2 := hB.causalLE_of_steps ht h (Nat.zero_le i) hi.le
  rw [sub_eq_zero.1 h0] at h1
  exact sub_eq_zero.2 (hB.causalLE_antisymm ht (hB.causalLE_trans ht h1 h2) (h i hi))

/-- The twin paradox: a worldline of straight causal pieces has at most the proper time of the
straight worldline with the same ends. -/
theorem properTime_le (ht : Timelike B t) (h : ∀ i < n, CausalLE B t (x i) (x (i + 1))) :
    properTime B x n ≤ length B (x n - x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hB.causalLE_of_steps ht h (Nat.zero_le n) (Nat.le_succ n)
    have h2 := hB.length_add_le ht h1 (h n n.lt_succ_self)
    rw [add_comm (x n - x 0), sub_add_sub_cancel] at h2
    rw [properTime_succ]
    linarith [ih fun i hi => h i (by lia)]

/-- Both proper times are equal if and only if all pieces have the same direction, so that the
worldline is straight. -/
theorem properTime_eq_iff (ht : Timelike B t) (h : ∀ i < n, CausalLE B t (x i) (x (i + 1))) :
    properTime B x n = length B (x n - x 0) ↔
      ∀ i < n, SameRay ℝ (x (i + 1) - x i) (x n - x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : ∀ i < n, CausalLE B t (x i) (x (i + 1)) := fun i hi => h i (by lia)
    have ha : x n - x 0 ∈ causalCone B t := hB.causalLE_of_steps ht h (Nat.zero_le n) n.le_succ
    have hs : x (n + 1) - x n ∈ causalCone B t := h n n.lt_succ_self
    have hsum : x (n + 1) - x 0 = x n - x 0 + (x (n + 1) - x n) := by abel
    have h1 := hB.length_add_le ht ha hs
    have h2 := hB.properTime_le ht h'
    have hstep : ∀ i < n, x n - x 0 = 0 → x (i + 1) - x i = 0 := fun i hi h0 =>
      hB.step_eq_zero_of_closed ht h' h0 hi
    rw [properTime_succ, hsum]
    constructor
    · intro h3
      have h4 := (ih h').1 (by linarith)
      have h5 := (hB.length_add_eq_iff ht ha hs).1 (by linarith)
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (h4 i hi).add_right ((h4 i hi).trans h5 fun h0 => .inl (hstep i hi h0))
      · exact h5.symm.add_right (.refl _)
    · intro h3
      -- If the ends agree, nothing moves.
      have h0 : x n - x 0 + (x (n + 1) - x n) = 0 → x n - x 0 = 0 := fun h0 =>
        hB.eq_zero_of_mem_of_neg_mem ht ha (by
          rw [neg_eq_of_add_eq_zero_right h0]; exact hs)
      have h4 : ∀ k ≤ n, SameRay ℝ (x k - x 0) (x n - x 0 + (x (n + 1) - x n)) := by
        intro k
        induction k with
        | zero => intro; simp
        | succ k ihk =>
          intro hk
          have := (h3 k (by lia)).add_left (ihk (by lia))
          rwa [sub_add_sub_cancel] at this
      have h5 := h4 n le_rfl
      have h6 : SameRay ℝ (x n - x 0) (x (n + 1) - x n) :=
        h5.trans (h3 n n.lt_succ_self).symm fun h7 => .inl (h0 h7)
      have h7 := (ih h').2 fun i hi =>
        (h3 i (by lia)).trans h5.symm fun h8 => .inl (hstep i hi (h0 h8))
      rw [h7]
      exact (hB.length_add_eq_iff ht ha hs).2 h6

/-- The traveller who does not go straight ages strictly less. -/
theorem properTime_lt (ht : Timelike B t) (h : ∀ i < n, CausalLE B t (x i) (x (i + 1))) {i : ℕ}
    (hi : i < n) (h' : ¬ SameRay ℝ (x (i + 1) - x i) (x n - x 0)) :
    properTime B x n < length B (x n - x 0) :=
  (hB.properTime_le ht h).lt_of_ne fun h0 => h' ((hB.properTime_eq_iff ht h).1 h0 i hi)

end IsLorentzian

end Polygon

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : BilinForm ℝ V} {t : V} {a b : ℝ} {γ γ' : ℝ → V}

open MeasureTheory

/-- The fundamental theorem of calculus for a component of a worldline. -/
theorem integral_apply_deriv (u : V) (hab : a ≤ b)
    (hγ : ∀ s ∈ Set.Icc a b, HasDerivWithinAt γ (γ' s) (Set.Icc a b) s)
    (hc : ContinuousOn γ' (Set.Icc a b)) :
    IntervalIntegrable (fun s => B u (γ' s)) volume a b ∧
      ∫ s in a..b, B u (γ' s) = B u (γ b - γ a) := by
  have hu := LinearMap.continuous_of_finiteDimensional (B u)
  have h1 : IntervalIntegrable (fun s => B u (γ' s)) volume a b :=
    (hu.comp_continuousOn hc).intervalIntegrable_of_Icc hab
  refine ⟨h1, ?_⟩
  have h2 : ContinuousOn (fun s => B u (γ s)) (Set.Icc a b) :=
    hu.comp_continuousOn fun s hs => (hγ s hs).continuousWithinAt
  have h3 : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s => B u (γ s)) (B u (γ' s)) s := fun s hs =>
    (LinearMap.toContinuousLinearMap (B u)).hasFDerivAt.comp_hasDerivAt s
      ((hγ s (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab h2 h3 h1, map_sub]

namespace IsLorentzian

variable (hB : IsLorentzian B)
include hB

/-- The ends of a continuously differentiable causal worldline are causally related. -/
theorem causalLE_of_deriv (ht : Timelike B t) (hab : a ≤ b)
    (hγ : ∀ s ∈ Set.Icc a b, HasDerivWithinAt γ (γ' s) (Set.Icc a b) s)
    (hc : ContinuousOn γ' (Set.Icc a b))
    (hcone : ∀ s ∈ Set.Icc a b, γ' s ∈ causalCone B t) : CausalLE B t (γ a) (γ b) := by
  refine (hB.mem_causalCone_iff_forall ht).2 fun u hu => ?_
  rw [← (integral_apply_deriv u hab hγ hc).2]
  refine intervalIntegral.integral_nonneg hab fun s hs => ?_
  exact hB.nonneg_of_mem ht (timeCone_subset_causalCone hu) (hcone s hs)

/-- The twin paradox for continuously differentiable causal worldlines `γ` with velocity `γ'`: the
integral of the length of the velocity is at most the length of the straight worldline. The velocity
is the derivative within the interval from `a` to `b`, so it is one-sided at the ends. -/
theorem integral_length_le (ht : Timelike B t) (hab : a ≤ b)
    (hγ : ∀ s ∈ Set.Icc a b, HasDerivWithinAt γ (γ' s) (Set.Icc a b) s)
    (hc : ContinuousOn γ' (Set.Icc a b))
    (hcone : ∀ s ∈ Set.Icc a b, γ' s ∈ causalCone B t) :
    ∫ s in a..b, length B (γ' s) ≤ length B (γ b - γ a) := by
  set I := ∫ s in a..b, length B (γ' s) with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab fun s _ => length_nonneg _
  have hΔ : γ b - γ a ∈ causalCone B t := hB.causalLE_of_deriv ht hab hγ hc hcone
  have hcont : ContinuousOn (fun s => length B (γ' s)) (Set.Icc a b) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    have h1 := (LinearMap.toContinuousBilinearMap B).continuous.comp_continuousOn hc
    exact h1.clm_apply hc
  -- Compare with the time that any observer `u` assigns to the worldline.
  have key : ∀ u ∈ timeCone B t, length B u * I ≤ B u (γ b - γ a) := by
    intro u hu
    obtain ⟨h1, h2⟩ := integral_apply_deriv (B := B) u hab hγ hc
    rw [← h2, hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      ((hcont.intervalIntegrable_of_Icc hab).const_mul _) h1 fun s hs => ?_
    exact hB.length_mul_length_le ht (timeCone_subset_causalCone hu)
      (hcone s hs)
  rcases hΔ.1.lt_or_eq with h | h
  · -- The straight worldline is that of an observer.
    have h1 := key _ ⟨h, hB.pos_of_mem_causalCone ht hΔ (Timelike.ne_zero h)⟩
    rw [← sq_length h.le, sq] at h1
    exact le_of_mul_le_mul_left h1 (Timelike.length_pos h)
  · -- The ends are on a light ray. Observers close to it assign arbitrarily small times.
    have h0 : length B (γ b - γ a) = 0 := by rw [length, ← h, Real.sqrt_zero]
    rw [h0]
    set k := B t (γ b - γ a) with hk
    have hk0 : 0 ≤ k := hΔ.2
    have ht' : 0 < B t t := ht
    have h1 : ∀ ε : ℝ, 0 < ε → I ^ 2 * (2 * k + ε * B t t) ≤ ε * k ^ 2 := by
      intro ε hε
      have hu : ε • t + (γ b - γ a) ∈ timeCone B t :=
        hB.add_mem_timeCone ht (smul_mem_timeCone hε (self_mem_timeCone ht)) hΔ
      have h2 := key _ hu
      have h3 : B (ε • t + (γ b - γ a)) (γ b - γ a) = ε * k := by
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ← h, add_zero,
          smul_eq_mul]
      have h4 : length B (ε • t + (γ b - γ a)) ^ 2 = ε * (2 * k + ε * B t t) := by
        rw [sq_length hu.1.le, sq_add hB.isSymm, sq_smul, ← h, map_smul, LinearMap.smul_apply,
          smul_eq_mul]; ring
      have h5 := pow_le_pow_left₀ (mul_nonneg (length_nonneg _) hI0) h2 2
      rw [h3, mul_pow, h4] at h5
      have h6 : ε * (I ^ 2 * (2 * k + ε * B t t)) ≤ ε * (ε * k ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left h6 hε
    rcases hk0.eq_or_lt with hk1 | hk1
    · have h2 := h1 1 one_pos
      rw [← hk1] at h2
      by_contra! hneg
      linarith [mul_pos (pow_pos hneg 2) ht']
    · by_contra! hneg
      have h2 := h1 (I ^ 2 / k) (by positivity)
      have h3 : I ^ 2 / k * k ^ 2 = I ^ 2 * k := by field_simp
      rw [h3] at h2
      have h4 : 0 < I ^ 2 * k := by positivity
      have h5 : 0 ≤ I ^ 2 * (I ^ 2 / k * B t t) := by positivity
      nlinarith

end IsLorentzian

end Smooth

end LorentzianGeometry
