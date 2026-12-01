import Mathlib

/-!
# Steiner–Lehmus theorem: statement A (Noether)

Source (issue TuriMath/steiner-lehmus-theorem#1, Wikipedia citing Coxeter–Greitzer,
*Geometry Revisited*, §1.5):
> Every triangle with two angle bisectors of equal lengths is isosceles.
-/

namespace TuriMath.SteinerLehmus.A

open EuclideanGeometry

/-- The Steiner–Lehmus theorem.

Mapping of the source quote to the Lean:
* "triangle": three points `A B C` of the Euclidean plane `EuclideanSpace ℝ (Fin 2)`,
  non-degenerate: `AffineIndependent ℝ ![A, B, C]`.
* "two angle bisectors": the internal bisectors from `B` and from `C`
  (naming the two vertices `B`, `C` loses nothing: `A B C` are arbitrary).
* bisector from `B`, ending on the opposite side: `D` lies on segment `AC` (`Wbtw ℝ A D C`)
  and `BD` splits the angle at `B` in two: `∠ A B D = ∠ D B C` (unoriented angles).
  For a non-degenerate triangle exactly one such `D` exists, the foot of the internal
  bisector; the external bisector never meets the closed segment `AC`.
* bisector from `C`: `E` on segment `AB` (`Wbtw ℝ A E B`) with `∠ A C E = ∠ E C B`.
* "of equal lengths": `dist B D = dist C E`.
* "is isosceles": the sides opposite `B` and `C` are equal, `dist A B = dist A C`.
-/
def Statement : Prop :=
  ∀ (A B C D E : EuclideanSpace ℝ (Fin 2)),
    AffineIndependent ℝ ![A, B, C] →
    Wbtw ℝ A D C → ∠ A B D = ∠ D B C →
    Wbtw ℝ A E B → ∠ A C E = ∠ E C B →
    dist B D = dist C E →
    dist A B = dist A C

/-! ## Sanity section

All hypotheses of `Statement` hold at once: the triangle `B = (0,0)`, `C = (14,0)`,
`A = (7,24)` (sides 25, 25, 14), with bisector feet `D = (448/39, 336/39)` on `AC`
and `E = (98/39, 336/39)` on `AB`; both bisectors have length `560/39`. -/

example : ∃ A B C D E : EuclideanSpace ℝ (Fin 2),
    AffineIndependent ℝ ![A, B, C] ∧
    Wbtw ℝ A D C ∧ ∠ A B D = ∠ D B C ∧
    Wbtw ℝ A E B ∧ ∠ A C E = ∠ E C B ∧
    dist B D = dist C E := by
  refine ⟨!₂[7, 24], !₂[0, 0], !₂[14, 0], !₂[448/39, 336/39], !₂[98/39, 336/39],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- non-degenerate: the only zero-sum weights killing the points are zero
    rw [affineIndependent_iff_of_fintype]
    intro w hw hs
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
    have h0 := congrArg (fun v => v 0) hs
    have h1 := congrArg (fun v => v 1) hs
    simp [Fin.sum_univ_three] at h0 h1 hw
    intro i; fin_cases i <;> simp <;> linarith
  · -- D = A + (25/39) (C - A)
    refine ⟨25/39, ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply] <;> norm_num
  · simp only [EuclideanGeometry.angle, InnerProductGeometry.angle]
    congr 1
    simp [EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  · -- E = A + (25/39) (B - A)
    refine ⟨25/39, ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply] <;> norm_num
  · simp only [EuclideanGeometry.angle, InnerProductGeometry.angle]
    congr 1
    simp [EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  · simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
    norm_num

end TuriMath.SteinerLehmus.A
