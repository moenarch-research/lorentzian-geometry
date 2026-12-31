/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LorentzianGeometry.Zeeman
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Minkowski space

For a real inner product space `E` the product `ℝ × E` carries the Lorentzian form
`minkowski E u v = u.1 * v.1 - ⟪u.2, v.2⟫`. The first component is the time and the second one the
position in space, in units with speed of light one. The cones are what one expects: a vector is
future timelike if `‖v.2‖ < v.1`.

In finite dimension there is nothing else: every Lorentzian form of dimension `n + 1` is isometric
to `minkowski` over the Euclidean space of dimension `n`. A form is Lorentzian if and only if it is
symmetric and nondegenerate and has exactly one positive sign in the sense of Sylvester's law of
inertia, which is Mathlib's `sigPos`.

## Main results

* `isLorentzian_minkowski`
* `mem_timeCone_minkowski`, `mem_causalCone_minkowski`
* `isLorentzian_iff_exists_equiv`: the classification in finite dimension.
* `isLorentzian_iff_sigPos`: the characterisation by the signature.
* `zeeman_minkowski`: Zeeman's theorem for `ℝ × E`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983
* E. C. Zeeman, *Causality implies the Lorentz group*, Journal of Mathematical Physics 5 (1964)
-/

@[expose] public section

namespace LorentzianGeometry

open LinearMap (BilinForm)
open scoped RealInnerProductSpace

/-! ### The model -/

section Model

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Minkowski form on `ℝ × E`, with signs `(+, -, …, -)`. -/
noncomputable def minkowski : BilinForm ℝ (ℝ × E) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ E) (LinearMap.fst ℝ ℝ E) -
    (innerₗ E).compl₁₂ (LinearMap.snd ℝ ℝ E) (LinearMap.snd ℝ ℝ E)

variable {E}

/-- The Minkowski form is the product of the times minus the inner product of the positions. -/
@[simp]
theorem minkowski_apply (u v : ℝ × E) : minkowski E u v = u.1 * v.1 - ⟪u.2, v.2⟫ := by
  simp [minkowski]

/-- The interval: the square of the time minus the square of the distance. -/
theorem minkowski_self (v : ℝ × E) : minkowski E v v = v.1 ^ 2 - ‖v.2‖ ^ 2 := by
  rw [minkowski_apply, real_inner_self_eq_norm_sq, ← sq]

variable (E) in
/-- The Minkowski form is Lorentzian. -/
theorem isLorentzian_minkowski : IsLorentzian (minkowski E) where
  isSymm := ⟨fun u v => by simp [real_inner_comm, mul_comm]⟩
  exists_pos := by
    refine ⟨(1, 0), by simp, fun v h h0 => ?_⟩
    have h1 : v.1 = 0 := by simpa using h
    have h2 : v.2 ≠ 0 := fun h2 => h0 (Prod.ext h1 h2)
    rw [minkowski_self, h1]
    have := norm_pos_iff.2 h2
    nlinarith

variable (E) in
/-- The unit vector in the direction of time. -/
theorem timelike_one_zero : Timelike (minkowski E) (1, 0) := by simp [Timelike]

/-- A vector is timelike if its space part is shorter than its time part. -/
theorem timelike_minkowski_iff {v : ℝ × E} : Timelike (minkowski E) v ↔ ‖v.2‖ < |v.1| := by
  rw [Timelike, minkowski_self, sub_pos, sq_lt_sq, abs_norm]

/-- A nonzero vector is null if its space part is as long as its time part. -/
theorem null_minkowski_iff {v : ℝ × E} : Null (minkowski E) v ↔ v ≠ 0 ∧ ‖v.2‖ = |v.1| := by
  rw [Null, minkowski_self, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs, abs_norm, eq_comm (a := ‖v.2‖)]

/-- The future timelike vectors are the ones that go slower than light. -/
theorem mem_timeCone_minkowski {v : ℝ × E} : v ∈ timeCone (minkowski E) (1, 0) ↔ ‖v.2‖ < v.1 := by
  have h : minkowski E (1, 0) v = v.1 := by simp
  rw [mem_timeCone, timelike_minkowski_iff, SameOrientation, h]
  refine ⟨fun h => by simpa only [abs_of_pos h.2] using h.1, fun h => ?_⟩
  have h1 := (norm_nonneg _).trans_lt h
  rw [abs_of_pos h1]; exact ⟨h, h1⟩

/-- The future causal vectors are the ones that are not faster than light. -/
theorem mem_causalCone_minkowski {v : ℝ × E} :
    v ∈ causalCone (minkowski E) (1, 0) ↔ ‖v.2‖ ≤ v.1 := by
  have h : minkowski E (1, 0) v = v.1 := by simp
  rw [causalCone, Set.mem_ofPred_eq, minkowski_self, sub_nonneg, sq_le_sq, abs_norm, h]
  refine ⟨fun h => by simpa only [abs_of_nonneg h.2] using h.1, fun h => ?_⟩
  have h1 := (norm_nonneg _).trans h
  rw [abs_of_nonneg h1]; exact ⟨h, h1⟩

/-- The event `x` chronologically precedes `y` if something slower than light can get from `x` to
`y`. -/
theorem chron_minkowski_iff {x y : ℝ × E} :
    Chron (minkowski E) (1, 0) x y ↔ ‖y.2 - x.2‖ < y.1 - x.1 := mem_timeCone_minkowski

/-- The event `x` causally precedes `y` if something not faster than light can get from `x` to
`y`. -/
theorem causalLE_minkowski_iff {x y : ℝ × E} :
    CausalLE (minkowski E) (1, 0) x y ↔ ‖y.2 - x.2‖ ≤ y.1 - x.1 := mem_causalCone_minkowski

variable (E) in
/-- The time cone of Minkowski space is open. -/
theorem isOpen_timeCone_minkowski : IsOpen (timeCone (minkowski E) (1, 0)) := by
  have : timeCone (minkowski E) (1, 0) = {v : ℝ × E | ‖v.2‖ < v.1} :=
    Set.ext fun _ => mem_timeCone_minkowski
  rw [this]
  exact isOpen_lt (by fun_prop) (by fun_prop)

variable (E) in
/-- The causal cone is the closure of the time cone. -/
theorem closure_timeCone_minkowski :
    closure (timeCone (minkowski E) (1, 0)) = causalCone (minkowski E) (1, 0) := by
  refine (closure_minimal timeCone_subset_causalCone ?_).antisymm fun v hv => ?_
  · have : causalCone (minkowski E) (1, 0) = {v : ℝ × E | ‖v.2‖ ≤ v.1} :=
      Set.ext fun _ => mem_causalCone_minkowski
    rw [this]
    exact isClosed_le (by fun_prop) (by fun_prop)
  · refine mem_closure_of_tendsto (f := fun n : ℕ => v + (1 / ((n : ℝ) + 1)) • ((1, 0) : ℝ × E))
      (b := Filter.atTop) ?_ (.of_forall fun n => ?_)
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const ((1, 0) : ℝ × E)
      simpa using this.const_add v
    · rw [add_comm]
      exact (isLorentzian_minkowski E).add_mem_timeCone (timelike_one_zero E)
        (smul_mem_timeCone (by positivity) (self_mem_timeCone (timelike_one_zero E))) hv

/-- Zeeman's theorem for `ℝ × E`, where `E` has at least two dimensions. A surjective map `f` that
preserves the relation "a slower than light signal can go from `x` to `y`" is an orthochronous
Lorentz transformation followed by a dilation and a translation. -/
theorem zeeman_minkowski (hE : 2 ≤ Module.rank ℝ E) {f : ℝ × E → ℝ × E}
    (hs : Function.Surjective f)
    (h : ∀ x y, ‖(f y).2 - (f x).2‖ < (f y).1 - (f x).1 ↔ ‖y.2 - x.2‖ < y.1 - x.1) :
    ∃ g ∈ (isLorentzian_minkowski E).orthochronous (timelike_one_zero E),
      ∃ c : ℝ, 0 < c ∧ ∀ x, f x = c • g x + f 0 := by
  refine (isLorentzian_minkowski E).zeeman (timelike_one_zero E) ?_ hs fun x y => by
    rw [chron_minkowski_iff, chron_minkowski_iff, h]
  rw [rank_prod, Module.rank_self]
  calc (3 : Cardinal) = 1 + 2 := by norm_num
    _ ≤ _ := by simpa using add_le_add_right hE 1

end Model

/-! ### Classification -/

section Classification

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {B : BilinForm ℝ V}

/-- A form that is isometric to a Lorentzian one is Lorentzian. -/
theorem IsLorentzian.of_equiv {C : BilinForm ℝ W} (hC : IsLorentzian C) (e : V ≃ₗ[ℝ] W)
    (h : ∀ u v, C (e u) (e v) = B u v) : IsLorentzian B where
  isSymm := ⟨fun u v => by rw [← h, ← h, hC.symm]⟩
  exists_pos := by
    obtain ⟨c, hc, hneg⟩ := hC.exists_pos
    refine ⟨e.symm c, by rwa [← h, e.apply_symm_apply], fun v hv h0 => ?_⟩
    rw [← h]
    exact hneg _ (by rwa [← h, e.apply_symm_apply] at hv) (by simpa using h0)

variable [FiniteDimensional ℝ V]

/-- Every Lorentzian form of dimension `n + 1` is isometric to the Minkowski form over the Euclidean
space of dimension `n`. -/
theorem IsLorentzian.exists_equiv (hB : IsLorentzian B) {n : ℕ}
    (hn : Module.finrank ℝ V = n + 1) :
    ∃ e : V ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n),
      ∀ u v, minkowski (EuclideanSpace ℝ (Fin n)) (e u) (e v) = B u v := by
  obtain ⟨t', ht', -⟩ := hB.exists_pos
  obtain ⟨r, -, ht⟩ := exists_unit ht'
  generalize r • t' = t at ht
  have htt : Timelike B t := by rw [Timelike, ht]; exact one_pos
  -- The complement of `t` is a Euclidean space for the form `-B`.
  let W := (B t).ker
  have hW : Module.finrank ℝ W = n := by
    have h1 := (B t).finrank_range_add_finrank_ker
    have h2 : (B t).range = ⊤ := LinearMap.range_eq_top.2 fun c => ⟨c • t, by simp [ht]⟩
    rw [h2, finrank_top, Module.finrank_self, hn] at h1
    exact Nat.add_left_cancel (h1.trans (add_comm _ _))
  let core : InnerProductSpace.Core ℝ W :=
    { inner := fun x y => -B x y
      conj_inner_symm := fun x y => by simp [hB.symm (y : V) x]
      re_inner_nonneg := fun x => by
        rcases hB.spacelike_of_orthogonal htt x.2 with h | h
        · simp [h]
        · simpa using h.le
      add_left := fun x y z => by simp; ring
      smul_left := fun x y c => by simp
      definite := fun x h => by
        by_contra h0
        have := hB.neg_of_orthogonal htt x.2 (by simpa using h0)
        exact this.ne (by simpa using h) }
  let : NormedAddCommGroup W := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ x y : W, ⟪x, y⟫ = -B x y := fun _ _ => rfl
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let p : V →ₗ[ℝ] W := (LinearMap.id - (B t).smulRight t).codRestrict W fun v => by
    simp [W, ht]
  have hp : ∀ v, (p v : V) = v - B t v • t := fun v => rfl
  let f : V →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
    (B t).prod (b.repr.toLinearEquiv.toLinearMap ∘ₗ p)
  have hf : ∀ u v, minkowski (EuclideanSpace ℝ (Fin n)) (f u) (f v) = B u v := by
    intro u v
    have h1 : f u = (B t u, b.repr (p u)) := rfl
    have h2 : f v = (B t v, b.repr (p v)) := rfl
    rw [h1, h2, minkowski_apply, LinearIsometryEquiv.inner_map_map, hinner, hp, hp]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ht,
      hB.symm u t]
    ring
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    refine fun v hv => hB.eq_zero_of_forall fun u => ?_
    rw [← hf, hv, map_zero]
  exact ⟨f.linearEquivOfInjective hinj (by simp [hn, add_comm]), hf⟩

/-- A form on a space of dimension `n + 1` is Lorentzian if and only if it is isometric to the
Minkowski form with `n` dimensions of space. -/
theorem isLorentzian_iff_exists_equiv {n : ℕ} (hn : Module.finrank ℝ V = n + 1) :
    IsLorentzian B ↔ ∃ e : V ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n),
      ∀ u v, minkowski (EuclideanSpace ℝ (Fin n)) (e u) (e v) = B u v :=
  ⟨fun h => h.exists_equiv hn, fun ⟨e, he⟩ => (isLorentzian_minkowski _).of_equiv e he⟩

omit [FiniteDimensional ℝ V] in
/-- The span of a vector with positive square is a positive definite subspace. -/
private theorem posDef_span {v : V} (hv : 0 < B v v) :
    (B.toQuadraticMap.restrict (Submodule.span ℝ {v})).PosDef := by
  rintro ⟨w, hw⟩ h0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c ≠ 0 := by rintro rfl; simp at h0
  change 0 < B (c • v) (c • v)
  rw [sq_smul]
  positivity

/-- In finite dimension a form is Lorentzian if and only if it is symmetric and nondegenerate and
its quadratic form has exactly one positive sign. -/
theorem isLorentzian_iff_sigPos :
    IsLorentzian B ↔ B.IsSymm ∧ B.Nondegenerate ∧ sigPos B.toQuadraticMap = 1 := by
  constructor
  · intro hB
    refine ⟨hB.isSymm, hB.nondegenerate, ?_⟩
    obtain ⟨e, he, -⟩ := hB.exists_pos
    refine le_antisymm ?_ ?_
    · obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef B.toQuadraticMap
      rw [← hW]
      by_contra! hlt
      -- A positive definite plane meets the complement of `e`.
      have h1 := LinearMap.ker_ne_bot_of_finrank_lt (f := (B e).domRestrict W)
        (by rwa [Module.finrank_self])
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h1
      have h2 : 0 < B w w := hpos w hw0
      exact h2.not_gt (hB.neg_of_orthogonal he hw (by simpa using hw0))
    · have h1 := le_sigPos_of_posDef B.toQuadraticMap (posDef_span he)
      rwa [finrank_span_singleton (Timelike.ne_zero he)] at h1
  · rintro ⟨hsymm, hnd, hsig⟩
    obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef B.toQuadraticMap
    rw [hsig] at hW
    obtain ⟨⟨e, heW⟩, he0, -⟩ := finrank_eq_one_iff'.1 hW
    have he : 0 < B e e := hpos ⟨e, heW⟩ he0
    refine ⟨hsymm, e, he, fun v hev hv => ?_⟩
    -- No vector orthogonal to `e` has a positive square, since both would span a definite plane.
    have hle : ∀ w, B e w = 0 → B w w ≤ 0 := by
      intro w hew
      by_contra! hw
      have hw0 : w ≠ 0 := by rintro rfl; simp at hw
      have hP : (B.toQuadraticMap.restrict (Submodule.span ℝ {e, w})).PosDef := by
        rintro ⟨u, hu⟩ h0
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
        change 0 < B (a • e + b • w) (a • e + b • w)
        rw [sq_comb hsymm, hew]
        by_cases ha : a = 0
        · have hb : b ≠ 0 := by rintro rfl; simp [ha] at h0
          have : 0 < b ^ 2 * B w w := by positivity
          rw [ha]; linarith
        · have h1 : 0 < a ^ 2 * B e e := by positivity
          have h2 : 0 ≤ b ^ 2 * B w w := by positivity
          linarith
      have h1 := le_sigPos_of_posDef B.toQuadraticMap hP
      have hli : LinearIndependent ℝ ![e, w] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        have h2 := congrArg (B e) hab
        have h3 := congrArg (B w) hab
        simp only [map_add, map_smul, hew, hsymm.eq w e, map_zero, smul_eq_mul, mul_zero, add_zero,
          zero_add] at h2 h3
        exact ⟨(mul_eq_zero_iff_right he.ne').1 h2, (mul_eq_zero_iff_right hw.ne').1 h3⟩
      have h4 := finrank_span_eq_card hli
      rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at h4
      rw [h4, hsig] at h1
      exact absurd h1 (by norm_num)
    refine (hle v hev).lt_of_ne fun h0 => hv ?_
    -- A vector orthogonal to `e` with square zero would be orthogonal to everything.
    refine hnd.2 v fun u => ?_
    set w := u - (B e u / B e e) • e with hw
    have hew : B e w = 0 := by rw [hw]; simp [he.ne']
    have huw : B u v = B w v := by rw [hw]; simp [hev]
    rw [huw]
    by_contra hne
    have h1 := hle ((1 : ℝ) • w + ((1 - B w w) / (2 * B w v)) • v) (by simp [hew, hev])
    rw [sq_comb hsymm, h0] at h1
    have h2 : (1 : ℝ) ^ 2 * B w w + 2 * (1 * ((1 - B w w) / (2 * B w v))) * B w v +
        ((1 - B w w) / (2 * B w v)) ^ 2 * 0 = 1 := by field_simp; ring
    rw [h2] at h1
    exact absurd h1 (by norm_num)

end Classification

end LorentzianGeometry
