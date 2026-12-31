# lorentzian-geometry

[![CI](https://github.com/moenarch-research/lorentzian-geometry/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/lorentzian-geometry/actions/workflows/ci.yml)

Causal structure and Lorentz transformations of Minkowski space, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/lorentzian-geometry/)** · [all definitions and theorems](https://moenarch-research.github.io/lorentzian-geometry/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`LorentzianGeometry.Basic`](LorentzianGeometry/Basic.lean) | Lorentzian forms; timelike, null, spacelike and causal vectors; the reversed Cauchy–Schwarz inequality with its equality case |
| [`LorentzianGeometry.Cone`](LorentzianGeometry/Cone.lean) | time orientation is an equivalence relation; the time cone and the causal cone are convex and dual to each other; the reversed triangle inequality with its equality case |
| [`LorentzianGeometry.Causal`](LorentzianGeometry/Causal.lean) | the chronological and the causal order, the push-up property, how the chronological order determines the causal one; observers and the relativity of simultaneity |
| [`LorentzianGeometry.Lorentz`](LorentzianGeometry/Lorentz.lean) | the Lorentz group and its orthochronous subgroup; surjective maps that preserve the interval are affine, and in finite dimension they are always surjective; boosts, addition of rapidities and of velocities |
| [`LorentzianGeometry.Worldline`](LorentzianGeometry/Worldline.lean) | the twin paradox for worldlines of straight pieces, with the equality case; the inequality for continuously differentiable worldlines |
| [`LorentzianGeometry.Zeeman`](LorentzianGeometry/Zeeman.lean) | Zeeman’s theorem: in dimension at least three, a surjective map that preserves the chronological or the causal order in both directions is an orthochronous Lorentz transformation followed by a dilation and a translation; the causal order determines the chronological one |
| [`LorentzianGeometry.Minkowski`](LorentzianGeometry/Minkowski.lean) | the form on `ℝ × E` for a real inner product space `E`; the classification in finite dimension and the characterisation by the signature |

For example:

```lean
theorem IsLorentzian.length_add_eq_iff (ht : Timelike B t) (hu : u ∈ causalCone B t)
    (hv : v ∈ causalCone B t) :
    length B u + length B v = length B (u + v) ↔ SameRay ℝ u v

theorem IsLorentzian.exists_simultaneous_iff (ht : Timelike B t) :
    (∃ u ∈ timeCone B t, B u x = B u y) ↔ Spacelike B (y - x)

theorem IsLorentzian.zeeman (ht : Timelike B t) (hdim : 3 ≤ Module.rank ℝ V) {f : V → V}
    (hs : Function.Surjective f) (h : ∀ x y, Chron B t (f x) (f y) ↔ Chron B t x y) :
    ∃ g ∈ hB.orthochronous ht, ∃ c : ℝ, 0 < c ∧ ∀ x, f x = c • g x + f 0
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "LorentzianGeometry"
git = "https://github.com/moenarch-research/lorentzian-geometry"
rev = "v0.1.0"
```

Then `import LorentzianGeometry`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

A Lorentzian form is a symmetric bilinear form on a real vector space that is positive on some vector and negative definite on the orthogonal complement of that vector. The dimension is arbitrary and may be infinite. Finite dimension is assumed only for the classification, for the signature, for the inequality on continuously differentiable worldlines, and where surjectivity is derived.

The signs are `(+, −, …, −)`, so the square of a timelike vector is positive. With the opposite convention, replace the form by its negative. The zero vector counts as spacelike, and it belongs to the causal cone. So “spacelike” in the theorem on simultaneity includes the case that both events are the same. The length `√(B v v)` is defined for all vectors, and it is zero for spacelike ones. The speed of light is one.

The future is not part of the form. It is given by a timelike vector `t`, and the definitions of the cones and of the orders take it as an argument.

Events are vectors, so the affine space is not a separate type. An observer is a future timelike vector `u`, and events are simultaneous for it if they have the same product with `u`. The proper time of a worldline is the sum or the integral of the lengths. The theorems are about these definitions, and not about clocks or light signals. Boosts are active: they move events and not coordinates.

The proof of Zeeman’s theorem uses only vectors and order. It does not assume that the map is linear or continuous. In dimension two the statement is false, and the tests contain a counterexample. The theorem is also attributed to A. D. Alexandrov, who announced it in 1950 and proved it with V. V. Ovchinnikova in 1953.

Not covered: the case of equality for continuously differentiable worldlines, curved spacetimes, electrodynamics, the topology of the Lorentz group, and spinors.

## Related work

* [Physlib](https://github.com/leanprover-community/physlib) is a large library of physics. It covers special relativity in coordinates, for a time and `d` dimensions of space: the Lorentz group with boosts and rotations, its connection with `SL(2, ℂ)`, tensors, spinors, proper time, the reversed Cauchy–Schwarz and triangle inequalities with their equality cases, and the twin paradox with an instantaneous turn and for one smooth journey. For calculations in physics it is the right choice. This library works with arbitrary Lorentzian forms, without coordinates and in any dimension. Its subject is the causal order, up to Zeeman’s theorem.
* [formal-papers](https://github.com/google-deepmind/formal-papers), a large collection of formalised papers, treats curved space-times: Lorentzian metrics on smooth manifolds, causal curves, Cauchy surfaces and global hyperbolicity. This library has only the flat case.
* [atg-special-relativity](https://github.com/amazedsaint/atg-special-relativity) is about triangles of light signals in flat and curved space-time, and has a proof that maps preserving the interval are Lorentz transformations.

We searched GitHub for a Lean proof of Zeeman’s or Alexandrov’s theorem on the causal order and found no other one.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests decide which diagonal forms on the plane are Lorentzian. They compute a twin paradox with velocity 3/5, a boost and a sum of two velocities in numbers, and they show for several theorems what fails without a hypothesis.

## References

* B. O’Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983
* E. C. Zeeman, *Causality implies the Lorentz group*, Journal of Mathematical Physics 5 (1964)
* A. D. Alexandrov, *On Lorentz transformations*, Uspekhi Matematicheskikh Nauk 5 (1950), in Russian
* A. D. Alexandrov and V. V. Ovchinnikova, *Remarks on the foundations of the theory of relativity*, Vestnik Leningradskogo Universiteta (1953), no. 11, in Russian

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
