/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LorentzianGeometry

/-!
# The twin who travels stays younger

Two twins are twenty years old. One stays at home. The other flies away at three fifths of the speed
of light, turns round after three light years, and comes back at the same speed. When they meet
again, the one at home is thirty years old, and the traveller is twenty-eight.

![Space-time diagram of the journey](docs/journey.svg)

The picture shows **space-time**. Time goes upwards, in years, and space goes to the right, in light
years. Each point is an *event*: a place at a time. The black line is the life of the twin at home,
and the orange one that of the traveller. Light moves along the dashed line, at 45 degrees.

This page is about the geometry of such pictures. How long is a line in it?
-/

namespace LorentzianGeometryTest.Tour

open LorentzianGeometry
open LinearMap (BilinForm)

/-!
# A theorem of Pythagoras with a minus sign

For an ordinary distance one adds squares. In space-time one subtracts them. If somebody moves
uniformly and covers the time `t` and the distance `x`, their own clock shows

`√(t² - x²)`.

Behind this is the **Minkowski form**, a product of two vectors. Which sign the square of a vector
has decides what the vector can stand for:

| Square | Name | Somebody who goes along it moves |
| --- | --- | --- |
| positive | timelike | slower than light |
| zero | null | at the speed of light |
| negative | spacelike | faster than light, so nobody does |

That real clocks show this number is physics. The library proves what follows from the form.
-/

/-- The product of two vectors, each given by its time and its place. -/
theorem form (u v : ℝ × ℝ) : minkowski ℝ u v = u.1 * v.1 - u.2 * v.2 := by
  rw [minkowski_apply]; simp [mul_comm]

/-- Departure, turn and reunion. -/
def trip : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (5, 3)
  | _ => (10, 0)

/-- Each leg takes the traveller `√(25 - 9) = 4` years, both together 8 years. -/
theorem traveller_ages : properTime (minkowski ℝ) trip 2 = 8 := by
  have h : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; simp
  rw [properTime_succ, properTime_succ, properTime_zero, length, length, form, form]
  norm_num [trip, h]

/-- At home 10 years go by. -/
theorem home_ages : length (minkowski ℝ) (trip 2 - trip 0) = 10 := by
  have h : √(100 : ℝ) = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; simp
  rw [length, form]; norm_num [trip, h]

/-!
# Every detour is shorter

In ordinary geometry a detour is longer than the straight way. With the minus sign it is the
reverse. If two vectors `u` and `v` point into the future, and neither is faster than light, then
the way along both of them is at most as long as the straight way `u + v`. Both are equal only if
`u` and `v` have the same direction.

This holds for every **Lorentzian form** `B`. That is a symmetric form that is positive on some
vector and negative on everything orthogonal to it. There may be any number of dimensions. The
timelike vector `t` says which direction is the future.
-/

section Theorems

variable {V : Type} [AddCommGroup V] [Module ℝ V] {B : BilinForm ℝ V} {t : V}

example (hB : IsLorentzian B) (ht : Timelike B t) {u v : V}
    (hu : u ∈ causalCone B t) (hv : v ∈ causalCone B t) :
    length B u + length B v ≤ length B (u + v) ∧
      (length B u + length B v = length B (u + v) ↔ SameRay ℝ u v) :=
  ⟨hB.length_add_le ht hu hv, hB.length_add_eq_iff ht hu hv⟩

/-- The same for a journey with `n` legs: it never takes the traveller longer than the straight
way between the same two events. -/
example (hB : IsLorentzian B) (ht : Timelike B t) {x : ℕ → V} {n : ℕ}
    (h : ∀ i < n, CausalLE B t (x i) (x (i + 1))) :
    properTime B x n ≤ length B (x n - x 0) :=
  hB.properTime_le ht h

end Theorems

/-!
For curved journeys `integral_length_le` proves the inequality too, if the velocity is continuous
and the number of dimensions is finite.

A common objection is: “Seen by the traveller, it is the twin at home who flies away and comes back.
So why is it not the other way round?” But the two lines differ in a way that everybody can see.
One of them is straight and the other has a corner.

# “At the same moment” depends on who says it

How old is the twin at home at the moment when the traveller turns? At home one says: five years
older. The traveller has two other answers.

![Two lines through the turning point](docs/now.svg)

An observer is given by the direction `u` in which they move. Two events are **simultaneous** for
them if both have the same product with `u`. On the way out `u = (5, 3)`, and on the way back
`u = (5, -3)`.
-/

/-- On the way out, the turn is simultaneous with year 3.2 at home. -/
example : minkowski ℝ (5, 3) (5, 3) = minkowski ℝ (5, 3) (3.2, 0) := by
  rw [form, form]; norm_num

/-- On the way back, the same turn is simultaneous with year 6.8 at home. -/
example : minkowski ℝ (5, -3) (5, 3) = minkowski ℝ (5, -3) (6.8, 0) := by
  rw [form, form]; norm_num

/-!
The 3.6 years in between are the ones that the traveller forgets if they add up only what goes by
at home during the way out and during the way back, 3.2 years each time.

Not everything depends on the observer. Two events are simultaneous for *some* observer exactly if
the vector between them is spacelike (or zero). And one event is earlier than another for *all*
observers exactly if something that is not faster than light can get from the one to the other.
This is the relation `CausalLE`.
-/

section Order

variable {V : Type} [AddCommGroup V] [Module ℝ V] {B : BilinForm ℝ V} {t x y : V}

example (hB : IsLorentzian B) (ht : Timelike B t) :
    (∃ u ∈ timeCone B t, B u x = B u y) ↔ Spacelike B (y - x) :=
  hB.exists_simultaneous_iff ht

example (hB : IsLorentzian B) (ht : Timelike B t) :
    CausalLE B t x y ∧ x ≠ y ↔ ∀ u ∈ timeCone B t, B u x < B u y :=
  hB.causalLE_and_ne_iff ht

end Order

/-!
# Before and after determine nearly everything

Suppose that you know nothing about lengths and angles. You know only of which events a slower than
light message can get to which others. How much of the geometry is left?

Nearly all of it, if space has at least two dimensions. A **Lorentz transformation** is a linear
map that preserves the form. Zeeman showed in 1964: if a map of space-time onto itself preserves
this order in both directions, then it is a Lorentz transformation that does not exchange past and
future, followed by a change of scale and a shift. It need not be assumed that the map is linear, or
that it is continuous. Alexandrov and Ovchinnikova had proved the theorem before.
-/

/-- `E` is space, with at least two dimensions. `‖b - a‖ < t - s` says that a message slower than
light can get from the place `a` at the time `s` to the place `b` at the time `t`. -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : 2 ≤ Module.rank ℝ E) {f : ℝ × E → ℝ × E} (hs : Function.Surjective f)
    (h : ∀ x y, ‖(f y).2 - (f x).2‖ < (f y).1 - (f x).1 ↔ ‖y.2 - x.2‖ < y.1 - x.1) :
    ∃ g ∈ (isLorentzian_minkowski E).orthochronous (timelike_one_zero E),
      ∃ c : ℝ, 0 < c ∧ ∀ x, f x = c • g x + f 0 :=
  zeeman_minkowski hE hs h

/-!
In the pictures on this page space has only one dimension, and there the theorem is false. With a
single dimension of space, a slower than light message can get from one event to another exactly if
both `t + x` and `t - x` are larger at the second one. So one may replace `t + x` by its cube. That
keeps the order, but it does not keep the proportions.
-/

/-- The map that takes the cube of `t + x` and leaves `t - x` as it is. -/
noncomputable def bend (v : ℝ × ℝ) : ℝ × ℝ :=
  (((v.1 + v.2) ^ 3 + (v.1 - v.2)) / 2, ((v.1 + v.2) ^ 3 - (v.1 - v.2)) / 2)

/-- It preserves the order in both directions. -/
example (x y : ℝ × ℝ) :
    Chron (minkowski ℝ) (1, 0) (bend x) (bend y) ↔
      Chron (minkowski ℝ) (1, 0) x y := by
  have light : ∀ a b : ℝ × ℝ, Chron (minkowski ℝ) (1, 0) a b ↔
      a.1 + a.2 < b.1 + b.2 ∧ a.1 - a.2 < b.1 - b.2 := fun a b => by
    rw [chron_minkowski_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have plus : ∀ v, (bend v).1 + (bend v).2 = (v.1 + v.2) ^ 3 := fun v => by
    simp only [bend]; ring
  have minus : ∀ v, (bend v).1 - (bend v).2 = v.1 - v.2 := fun v => by
    simp only [bend]; ring
  rw [light, light, plus, plus, minus, minus, Odd.pow_lt_pow (by decide)]

/-- The life of the twin at home is straight. After the map, its middle is no longer halfway
between its ends. -/
example : bend (0, 0) = (0, 0) ∧ bend (5, 0) = (65, 60) ∧
    bend (10, 0) = (505, 495) := by
  norm_num [bend]

/-!
The tests of the library contain the rest of the proof: this map is onto, and it is not a Lorentz
transformation followed by a change of scale and a shift.
-/

end LorentzianGeometryTest.Tour
