# Steiner–Lehmus theorem

Every triangle with two angle bisectors of equal length is isosceles. In Lean: for a non-degenerate triangle `ABC` in the Euclidean plane, if `D ∈ [AC]` with `∠ABD = ∠DBC`, `E ∈ [AB]` with `∠ACE = ∠ECB`, and `BD = CE`, then `AB = AC`.

**Source:** Lehmus (1840) and Steiner; Wikipedia, "Steiner–Lehmus theorem", after Coxeter and Greitzer, *Geometry Revisited*, §1.5.
**Status:** verified, Tier 3. First in Lean by Hilbert's search of 2026-12-01; Coq and Isabelle were not checked.

## What is checked

`Theorems/SteinerLehmus/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

An algebraic proof. Equality of the cosines at the bisector gives the angle bisector theorem, `(1−t)c = ta` (using `ca − ⟨p,q⟩ > 0` by non-collinearity). Then `|BD|²(a+c)² = 2ac(ac+m)` and the law of cosines turn `BD = CE` into `(c−b)·a·K = 0` with `K > 0`, so `b = c`. No triangle inequality is needed, but `D ≠ B` is, which follows from `Wbtw` and non-collinearity.

Main Mathlib lemmas: `InnerProductGeometry.cos_angle`, `InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero`, `EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi`, `Wbtw.collinear`, `norm_sub_sq_real`, `real_inner_le_norm`, `AffineMap.lineMap_apply`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
