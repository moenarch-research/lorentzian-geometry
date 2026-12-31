/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LorentzianGeometryTest.Examples

/-! Sanity checks: which forms are Lorentzian, that the hypotheses of the main theorems can be met,
and that they are needed. -/

namespace LorentzianGeometryTest.Sanity

open LorentzianGeometry LorentzianGeometryTest.Examples
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

/-! ### Which forms are Lorentzian -/

/-- A diagonal form on `ℝ × ℝ`. -/
noncomputable def diag (a b : ℝ) : BilinForm ℝ (ℝ × ℝ) :=
  a • (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) +
    b • (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.snd ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

theorem diag_apply (a b : ℝ) (u v : ℝ × ℝ) :
    diag a b u v = a * (u.1 * v.1) + b * (u.2 * v.2) := by simp [diag]

/-- Exactly one sign has to be positive and the other one negative. So definite forms, degenerate
forms and zero are not Lorentzian, and the order of the axes does not matter. -/
theorem isLorentzian_diag_iff (a b : ℝ) :
    IsLorentzian (diag a b) ↔ 0 < a ∧ b < 0 ∨ a < 0 ∧ 0 < b := by
  constructor
  · intro h
    have h12 : diag a b (1, 0) (0, 1) = 0 := by simp [diag_apply]
    have h21 : diag a b (0, 1) (1, 0) = 0 := by simp [diag_apply]
    have h1 : diag a b (1, 0) (1, 0) = a := by simp [diag_apply]
    have h2 : diag a b (0, 1) (0, 1) = b := by simp [diag_apply]
    rcases lt_or_ge 0 a with ha | ha
    · have := h.neg_of_orthogonal (u := (1, 0)) (by rwa [Timelike, h1]) h12 (by simp)
      exact .inl ⟨ha, by rwa [h2] at this⟩
    · obtain ⟨e, he, -⟩ := h.exists_pos
      rw [diag_apply] at he
      have hb : 0 < b := by nlinarith [mul_self_nonneg e.1, mul_self_nonneg e.2]
      have := h.neg_of_orthogonal (u := (0, 1)) (by rwa [Timelike, h2]) h21 (by simp)
      exact .inr ⟨by rwa [h1] at this, hb⟩
  · have hs : (diag a b).IsSymm := ⟨fun u v => by rw [diag_apply, diag_apply]; ring⟩
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · refine ⟨hs, (1, 0), by simpa [diag_apply] using ha, fun v h h0 => ?_⟩
      have h1 : v.1 = 0 := by simpa [diag_apply, ha.ne'] using h
      have h2 : v.2 ≠ 0 := fun h2 => h0 (Prod.ext h1 h2)
      rw [diag_apply, h1]
      have := mul_self_pos.2 h2
      nlinarith
    · refine ⟨hs, (0, 1), by simpa [diag_apply] using hb, fun v h h0 => ?_⟩
      have h1 : v.2 = 0 := by simpa [diag_apply, hb.ne'] using h
      have h2 : v.1 ≠ 0 := fun h2 => h0 (Prod.ext h2 h1)
      rw [diag_apply, h1]
      have := mul_self_pos.2 h2
      nlinarith

example : ¬ IsLorentzian (diag 1 1) ∧ ¬ IsLorentzian (diag (-1) (-1)) ∧
    ¬ IsLorentzian (diag 1 0) ∧ IsLorentzian (diag (-1) 2) := by
  simp only [isLorentzian_diag_iff]; norm_num

/-- The usual form on the plane is the diagonal form with signs `(+, -)`. -/
example : minkowski ℝ = diag 1 (-1) := by
  ext <;> simp [diag_apply]

/-! ### Hypotheses that are needed -/

/-- For two spacelike vectors neither inequality of Cauchy and Schwarz holds in general. Here
`B u u * B v v = 1` and `B u v = 0`. -/
example : ∃ u v : ℝ × EuclideanSpace ℝ (Fin 2),
    minkowski _ u v ^ 2 < minkowski _ u u * minkowski _ v v := by
  refine ⟨(0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1), ?_⟩
  simp [EuclideanSpace.inner_single_left]

/-- For two vectors with opposite time orientation the reversed triangle inequality fails. -/
example : ¬ length (minkowski ℝ) (1, 0) + length (minkowski ℝ) (-1, 0) ≤
    length (minkowski ℝ) ((1, 0) + (-1, 0)) := by
  simp only [length, form]; norm_num

/-- The usual triangle inequality fails for future vectors. -/
example : ¬ length (minkowski ℝ) ((1, 1) + (1, -1)) ≤
    length (minkowski ℝ) (1, 1) + length (minkowski ℝ) (1, -1) := by
  simp only [length, form]; norm_num

/-- The set of all timelike vectors is not convex: it consists of two cones. -/
example : ¬ Convex ℝ {v | Timelike (minkowski ℝ) v} := by
  intro h
  have h1 := h (x := ((1, 0) : ℝ × ℝ)) (by simp only [Set.mem_ofPred_eq, Timelike, form]; norm_num)
    (y := ((-1, 0) : ℝ × ℝ)) (by simp only [Set.mem_ofPred_eq, Timelike, form]; norm_num)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, Timelike, form] at h1
  norm_num at h1

/-- For vectors that are not timelike, a positive product is not transitive. -/
example : 0 < minkowski ℝ (1, 0) (1, 2) ∧ 0 < minkowski ℝ (1, 2) (0, -1) ∧
    ¬ 0 < minkowski ℝ (1, 0) (0, -1) := by
  simp only [form]; norm_num

/-- The causal order is not total. -/
example : ¬ CausalLE (minkowski ℝ) e (0, 0) (0, 1) ∧ ¬ CausalLE (minkowski ℝ) e (0, 1) (0, 0) := by
  simp only [causalLE_minkowski_iff]; norm_num

/-- The direction of the order: the future has larger times. -/
example : Chron (minkowski ℝ) e (0, 0) (2, 1) ∧ ¬ Chron (minkowski ℝ) e (2, 1) (0, 0) ∧
    CausalLE (minkowski ℝ) e (0, 0) (1, 1) ∧ ¬ Chron (minkowski ℝ) e (0, 0) (1, 1) := by
  simp only [chron_minkowski_iff, causalLE_minkowski_iff]; norm_num

/-- Two orthogonal null vectors are parallel, but a null vector is orthogonal to spacelike vectors
that are not parallel to it. So `Causal` is needed in `exists_smul_of_causal_of_orthogonal`. -/
example : ∃ u v : ℝ × EuclideanSpace ℝ (Fin 2), Null (minkowski _) u ∧ minkowski _ u v = 0 ∧
    ¬ ∃ c : ℝ, v = c • u := by
  refine ⟨(1, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1), ⟨by simp, by simp⟩,
    by simp [EuclideanSpace.inner_single_left], ?_⟩
  rintro ⟨c, h⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun v : ℝ × EuclideanSpace ℝ (Fin 2) => v.2 1) h
  simp at h1 h2

/-! ### The Lorentz group -/

/-- The reversal of time preserves the form, and it is not orthochronous. -/
example : LinearEquiv.neg ℝ ∈ lorentzGroup (minkowski ℝ) ∧
    LinearEquiv.neg ℝ ∉ isLorentzian.orthochronous timelike_e := by
  refine ⟨fun u v => by simp only [LinearEquiv.neg_apply, form, Prod.fst_neg, Prod.snd_neg]; ring,
    fun h => ?_⟩
  have := h.2
  simp only [LinearEquiv.neg_apply, form] at this
  norm_num at this

/-- Dilations are not Lorentz transformations. -/
example : LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) 2 two_ne_zero ∉ lorentzGroup (minkowski ℝ) := by
  intro h
  have := h e e
  simp only [LinearEquiv.smulOfNeZero_apply, form] at this
  norm_num at this

/-! ### Time orientation -/

/-- Two vectors into the future have the same orientation, also if they move apart. A vector into
the future and one into the past have not. -/
example : SameOrientation (minkowski ℝ) (2, 1) (3, -1) ∧
    SameOrientation (minkowski ℝ) (-2, 1) (-3, 1) ∧
    ¬ SameOrientation (minkowski ℝ) (2, 1) (-3, 1) := by
  simp only [SameOrientation, form]; norm_num

/-- For the timelike vectors of the plane it means that the times have the same sign. -/
example {u v : ℝ × ℝ} (hu : Timelike (minkowski ℝ) u) (hv : Timelike (minkowski ℝ) v) :
    SameOrientation (minkowski ℝ) u v ↔ 0 < u.1 * v.1 := by
  rw [Timelike, form] at hu hv
  rw [SameOrientation, form]
  have h : (u.2 * v.2) ^ 2 < (u.1 * v.1) ^ 2 := by
    have h0 := mul_lt_mul'' (sub_pos.1 hu) (sub_pos.1 hv) (mul_self_nonneg _) (mul_self_nonneg _)
    linarith [mul_mul_mul_comm u.2 u.2 v.2 v.2, mul_mul_mul_comm u.1 u.1 v.1 v.1,
      sq (u.2 * v.2), sq (u.1 * v.1)]
  have h1 := sq_lt_sq.1 h
  constructor
  · intro h2
    by_contra! h3
    rw [abs_of_nonpos h3] at h1
    linarith [neg_abs_le (u.2 * v.2)]
  · intro h2
    rw [abs_of_pos h2] at h1
    linarith [le_abs_self (u.2 * v.2)]

/-! ### The group of boosts -/

/-- The boosts of the plane, as a homomorphism from the rapidities. -/
noncomputable abbrev boosts : Multiplicative ℝ →* lorentzGroup (minkowski ℝ) :=
  boostHom isLorentzian.isSymm frame

theorem cosh_log_two : Real.cosh (Real.log 2) = 5 / 4 := by
  rw [Real.cosh_log two_pos]; norm_num

theorem sinh_log_two : Real.sinh (Real.log 2) = 3 / 4 := by
  rw [Real.sinh_log two_pos]; norm_num

/-- The boost with rapidity `log 2` has velocity 3/5 and Lorentz factor 5/4. -/
theorem boosts_log_two (v : ℝ × ℝ) : (boosts (.ofAdd (Real.log 2)) : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) v =
    (5 / 4 * v.1 + 3 / 4 * v.2, 3 / 4 * v.1 + 5 / 4 * v.2) := by
  rw [boostHom_apply, boost_apply, form, form, cosh_log_two, sinh_log_two]
  ext <;> simp <;> ring

/-- Its square, computed in the group, is the boost with rapidity `log 4`: it takes the observer at
rest to `(17/8, 15/8)`, which is `cosh (log 4)` and `sinh (log 4)`. The inverse is the boost in the
opposite direction. -/
example : (boosts (.ofAdd (Real.log 2)) ^ 2 : lorentzGroup (minkowski ℝ)).1 e = (17 / 8, 15 / 8) ∧
    (Real.cosh (Real.log 4), Real.sinh (Real.log 4)) = ((17 / 8, 15 / 8) : ℝ × ℝ) ∧
    ((boosts (.ofAdd (Real.log 2)))⁻¹ : lorentzGroup (minkowski ℝ)).1 e = (5 / 4, -(3 / 4)) := by
  have key (g : lorentzGroup (minkowski ℝ))
      (hg : ∀ v, g.1 v = (5 / 4 * v.1 + 3 / 4 * v.2, 3 / 4 * v.1 + 5 / 4 * v.2)) :
      (g ^ 2).1 e = (17 / 8, 15 / 8) ∧ (g⁻¹).1 e = (5 / 4, -(3 / 4)) := by
    constructor
    · rw [pow_two]
      change g.1 (g.1 e) = _
      rw [hg, hg]; norm_num
    · change g.1.symm e = _
      rw [LinearEquiv.symm_apply_eq, hg]; norm_num
  obtain ⟨h1, h2⟩ := key _ boosts_log_two
  refine ⟨h1, ?_, h2⟩
  rw [Real.cosh_log four_pos, Real.sinh_log four_pos]; norm_num

/-- Not every Lorentz transformation of the plane is a boost: the reversal of space takes `e` to
itself, so it would have rapidity zero, but it is not the identity. -/
example : ¬ Function.Surjective boosts := by
  intro h
  let r : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ := (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)
  have hr : ∀ v, r v = (v.1, -v.2) := fun v => rfl
  obtain ⟨φ, hφ⟩ := h ⟨r, fun u v => by rw [hr, hr, form, form]; ring⟩
  have hφ' (v : ℝ × ℝ) : boost (minkowski ℝ) e n φ.toAdd v = r v :=
    congrArg (fun f : lorentzGroup (minkowski ℝ) => f.1 v) hφ
  have h1 := congrArg Prod.snd (hφ' n)
  rw [boost_right frame, hr] at h1
  have h2 := Real.cosh_pos φ.toAdd
  simp at h1
  linarith

/-- The equivalence `boostEquiv` in coordinates. Its inverse has the opposite rapidity. -/
example (φ t x : ℝ) :
    boostEquiv isLorentzian.isSymm frame φ (t, x) =
      (Real.cosh φ * t + Real.sinh φ * x, Real.sinh φ * t + Real.cosh φ * x) ∧
    (boostEquiv isLorentzian.isSymm frame φ).symm (t, x) =
      (Real.cosh φ * t - Real.sinh φ * x, Real.cosh φ * x - Real.sinh φ * t) := by
  have key : ∀ t x, boostEquiv isLorentzian.isSymm frame φ (t, x) =
      (Real.cosh φ * t + Real.sinh φ * x, Real.sinh φ * t + Real.cosh φ * x) := fun t x => by
    rw [boostEquiv_apply, boost_apply, form, form]
    ext <;> simp <;> ring
  refine ⟨key t x, (LinearEquiv.symm_apply_eq _).2 ?_⟩
  rw [key]
  have h := Real.cosh_sq φ
  ext
  · linear_combination (-t) * h
  · linear_combination (-x) * h

/-! ### Zeeman's theorem fails with one dimension of space -/

/-- In the coordinates `t + x` and `t - x` this map takes the cube of the first one. -/
noncomputable def bend (v : ℝ × ℝ) : ℝ × ℝ :=
  (((v.1 + v.2) ^ 3 + (v.1 - v.2)) / 2, ((v.1 + v.2) ^ 3 - (v.1 - v.2)) / 2)

theorem chron_iff (x y : ℝ × ℝ) :
    Chron (minkowski ℝ) e x y ↔ x.1 + x.2 < y.1 + y.2 ∧ x.1 - x.2 < y.1 - y.2 := by
  rw [chron_minkowski_iff, Real.norm_eq_abs, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem bend_chron (x y : ℝ × ℝ) :
    Chron (minkowski ℝ) e (bend x) (bend y) ↔ Chron (minkowski ℝ) e x y := by
  have h1 : ∀ v, (bend v).1 + (bend v).2 = (v.1 + v.2) ^ 3 := fun v => by simp only [bend]; ring
  have h2 : ∀ v, (bend v).1 - (bend v).2 = v.1 - v.2 := fun v => by simp only [bend]; ring
  rw [chron_iff, chron_iff, h1, h1, h2, h2, Odd.pow_lt_pow (by decide)]

theorem bend_surjective : Function.Surjective bend := by
  intro y
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 3 = y.1 + y.2 := by
    set c := y.1 + y.2
    have h : c ∈ Set.range fun r : ℝ => r ^ 3 := by
      refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨-(|c| + 1), ?_⟩ ⟨|c| + 1, ?_⟩
      · have := neg_abs_le c
        have h0 := abs_nonneg c
        change (-(|c| + 1)) ^ 3 ≤ c
        nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (mul_nonneg h0 h0)]
      · have := le_abs_self c
        have h0 := abs_nonneg c
        change c ≤ (|c| + 1) ^ 3
        nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (mul_nonneg h0 h0)]
    exact h
  refine ⟨((r + (y.1 - y.2)) / 2, (r - (y.1 - y.2)) / 2), ?_⟩
  have h1 : (r + (y.1 - y.2)) / 2 + (r - (y.1 - y.2)) / 2 = r := by ring
  have h2 : (r + (y.1 - y.2)) / 2 - (r - (y.1 - y.2)) / 2 = y.1 - y.2 := by ring
  ext <;> simp only [bend, h1, h2, hr] <;> ring

/-- The map preserves the chronological order in both directions, but it is not affine. So the
dimension cannot be lowered in `IsLorentzian.zeeman`. -/
example : Function.Surjective bend ∧
    (∀ x y, Chron (minkowski ℝ) e (bend x) (bend y) ↔ Chron (minkowski ℝ) e x y) ∧
    ¬ ∃ g ∈ isLorentzian.orthochronous timelike_e,
      ∃ c : ℝ, 0 < c ∧ ∀ x, bend x = c • g x + bend 0 := by
  refine ⟨bend_surjective, bend_chron, ?_⟩
  rintro ⟨g, -, c, -, h⟩
  have h0 : bend 0 = 0 := by simp [bend]
  have h1 := h (1, 0)
  have h2 := h ((2 : ℝ) • (1, 0))
  rw [map_smul, smul_comm, h0, add_zero] at h2
  rw [h0, add_zero] at h1
  rw [← h1] at h2
  have := congrArg Prod.snd h2
  norm_num [bend] at this

/-! ### The theorems have instances -/

/-- The hypotheses of Zeeman's theorem hold for a dilation followed by a translation, with two
dimensions of space. -/
example (a : ℝ × EuclideanSpace ℝ (Fin 2)) :
    Function.Surjective (fun x => (2 : ℝ) • x + a) ∧
      ∀ x y, Chron (minkowski _) (1, 0) ((2 : ℝ) • x + a) ((2 : ℝ) • y + a) ↔
        Chron (minkowski _) (1, 0) x y := by
  refine ⟨fun y => ⟨(2 : ℝ)⁻¹ • (y - a), by simp⟩, fun x y => ?_⟩
  exact (isLorentzian_minkowski _).chron_similarity_iff (timelike_one_zero _)
    (g := 1) (one_mem _) two_pos a

/-- In finite dimension every map that preserves the interval is affine. Neither linearity nor
surjectivity is assumed. -/
example {f : ℝ × ℝ → ℝ × ℝ}
    (h : ∀ x y, minkowski ℝ (f x - f y) (f x - f y) = minkowski ℝ (x - y) (x - y)) :
    ∃ g ∈ lorentzGroup (minkowski ℝ), ∀ x, f x = g x + f 0 :=
  isLorentzian.exists_lorentzGroup_of_interval (isLorentzian.surjective_of_interval h) h

/-- A signal that goes to `(1, 1)` and back at the speed of light has proper time zero. -/
example : properTime (minkowski ℝ) (fun i => if i = 1 then (1, 1) else ((i : ℝ), 0)) 2 = 0 := by
  rw [properTime_succ, properTime_succ, properTime_zero]
  simp only [length, form]
  norm_num

/-- The classification covers the four dimensions of physics. -/
example : ∃ e : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3),
    ∀ u v, minkowski _ (e u) (e v) = minkowski (EuclideanSpace ℝ (Fin 3)) u v :=
  (isLorentzian_minkowski _).exists_equiv (by simp [add_comm])

/-- The signature of the form with three dimensions of space. -/
example : sigPos (minkowski (EuclideanSpace ℝ (Fin 3))).toQuadraticMap = 1 :=
  (isLorentzian_iff_sigPos.1 (isLorentzian_minkowski _)).2.2

/-- A straight worldline with two pieces has the proper time of its ends. -/
example : properTime (minkowski ℝ) (fun i => ((i : ℝ), 0)) 2 =
    length (minkowski ℝ) (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ), 0) := by
  have h : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp
  rw [properTime_succ, properTime_succ, properTime_zero]
  simp only [length, form]
  norm_num [h]

end LorentzianGeometryTest.Sanity
