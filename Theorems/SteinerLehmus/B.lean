import Mathlib

/-!
# Steiner–Lehmus theorem, statement B (Gauss, blind to A)

Source (Wikipedia, "Steiner–Lehmus theorem", citing Coxeter–Greitzer, *Geometry Revisited*, §1.5):

> Every triangle with two angle bisectors of equal lengths is isosceles.

Mapping from the quote to the Lean below, one line each:

* "triangle"             : three points `A B C` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`
                           that are not collinear, `¬ Collinear ℝ {A, B, C}` (so non-degenerate).
* "angle bisector" at A  : the segment from `A` to a point `D` on side `BC` (`D ∈ segment ℝ B C`)
                           with `∠ B A D = ∠ D A C`. Since `D` lies on the closed segment `BC`, this is
                           the internal bisector, and `D` is its foot on the opposite side.
* "angle bisector" at B  : likewise `E ∈ segment ℝ A C` with `∠ A B E = ∠ E B C`.
* "two ... of equal lengths" : `dist A D = dist B E` (the two bisectors are those at `A` and `B`;
                           any two vertices can be renamed to `A` and `B`, so this loses nothing).
* "is isosceles"         : the sides opposite `A` and `B` are equal, `dist B C = dist A C`.

`∠` is `EuclideanGeometry.angle`, the unoriented angle in `[0, π]`.
No coordinates are fixed, no acuteness is assumed, and the angles at `A` and `B` are not assumed equal.
-/

namespace TuriMath.SteinerLehmus.B

open EuclideanGeometry

/-- Steiner–Lehmus: in a (non-degenerate) plane triangle `ABC`, if the internal bisector from `A`
(ending at `D` on `BC`) and the internal bisector from `B` (ending at `E` on `AC`) have equal length,
then `BC = AC`. -/
def Statement : Prop :=
  ∀ (A B C D E : EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) →
    D ∈ segment ℝ B C → ∠ B A D = ∠ D A C →
    E ∈ segment ℝ A C → ∠ A B E = ∠ E B C →
    dist A D = dist B E →
    dist B C = dist A C

/-! ## Sanity section

The hypotheses can all hold at once. Concrete case: `A = (-3, 0)`, `B = (3, 0)`, `C = (0, 4)`,
so `AB = 6`, `AC = BC = 5`. The bisector from `A` meets `BC` at `D` with `BD : DC = AB : AC = 6 : 5`,
i.e. `D = (5 B + 6 C) / 11 = (15/11, 24/11)`; by symmetry `E = (-15/11, 24/11)`.
Check: `cos ∠BAD = (6·48/11) / (6 · (24/11)√5) = 2/√5` and
`cos ∠DAC = (240/11) / ((24/11)√5 · 5) = 2/√5`, and `AD = BE = (24/11)√5`.
-/

section Sanity

private lemma inner2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma dist2 (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = √((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private noncomputable abbrev pA : EuclideanSpace ℝ (Fin 2) := !₂[-3, 0]
private noncomputable abbrev pB : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
private noncomputable abbrev pC : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
private noncomputable abbrev pD : EuclideanSpace ℝ (Fin 2) := !₂[15/11, 24/11]
private noncomputable abbrev pE : EuclideanSpace ℝ (Fin 2) := !₂[-15/11, 24/11]

/-- The concrete triangle is non-degenerate. -/
example : ¬ Collinear ℝ ({pA, pB, pC} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_of_mem (p₀ := pA) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv pB (by simp)
  obtain ⟨s, hs⟩ := hv pC (by simp)
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hr
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hr
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hs
  have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hs
  simp at h0 h1 h2 h3
  -- h0 : 3 = r * v 0 - 3, h1 : 0 = r * v 1, h2 : 0 = s * v 0 - 3, h3 : 4 = s * v 1
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at h0
  have hv1 : v 1 = 0 := by tauto
  rw [hv1] at h3; norm_num at h3

/-- `D` is on side `BC`: `D = (5/11) B + (6/11) C`. -/
example : pD ∈ segment ℝ pB pC := by
  refine ⟨5/11, 6/11, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; fin_cases i <;> simp <;> norm_num

/-- `E` is on side `AC`: `E = (5/11) A + (6/11) C`. -/
example : pE ∈ segment ℝ pA pC := by
  refine ⟨5/11, 6/11, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; fin_cases i <;> simp <;> norm_num

/-- `AD` bisects the angle at `A`: both cosines are `2/√5`. -/
example : ∠ pB pA pD = ∠ pD pA pC := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  congr 1
  simp only [inner2, norm2]
  simp
  norm_num
  have hs : √(2880 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `BE` bisects the angle at `B`. -/
example : ∠ pA pB pE = ∠ pE pB pC := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  congr 1
  simp only [inner2, norm2]
  simp
  norm_num
  have hs : √(2880 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The two bisectors have equal length, `(24/11)√5`. -/
example : dist pA pD = dist pB pE := by
  simp only [dist2]; simp; norm_num

/-- And the conclusion holds here: `BC = AC = 5`. -/
example : dist pB pC = dist pA pC := by
  simp only [dist2]; simp

/-! Second concrete case, a scalene one: `A = (0,0)`, `B = (4,0)`, `C = (0,3)` (the 3-4-5 triangle).
Bisector feet: `D = (3 B + 4 C)/7 = (12/7, 12/7)` (`BD : DC = 4 : 3`) and `E = (5 A + 4 C)/9 = (0, 4/3)`
(`AE : EC = 4 : 5`). Here `cos ∠BAD = cos ∠DAC = 1/√2` and `cos ∠ABE = cos ∠EBC = 3/√10`.
The bisectors differ (`AD = 12√2/7 ≈ 2.42`, `BE = 4√10/3 ≈ 4.22`) and so do the sides (`BC = 5`, `AC = 3`):
consistent with the theorem, and it shows the conclusion is not forced by the other hypotheses alone. -/

private noncomputable abbrev qA : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
private noncomputable abbrev qB : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
private noncomputable abbrev qC : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
private noncomputable abbrev qD : EuclideanSpace ℝ (Fin 2) := !₂[12/7, 12/7]
private noncomputable abbrev qE : EuclideanSpace ℝ (Fin 2) := !₂[0, 4/3]

example : qD ∈ segment ℝ qB qC := by
  refine ⟨3/7, 4/7, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; fin_cases i <;> simp <;> norm_num

example : qE ∈ segment ℝ qA qC := by
  refine ⟨5/9, 4/9, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; fin_cases i <;> norm_num

example : ∠ qB qA qD = ∠ qD qA qC := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  congr 1
  simp only [inner2, norm2]
  simp
  norm_num
  have hs : √(288 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

example : ∠ qA qB qE = ∠ qE qB qC := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  congr 1
  simp only [inner2, norm2]
  simp
  norm_num
  have hs : √(160 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The two bisectors are unequal here, and the triangle is not isosceles. -/
example : dist qA qD ≠ dist qB qE ∧ dist qB qC ≠ dist qA qC := by
  simp only [dist2]
  simp
  norm_num
  intro h
  have h2 : (√288 / 7 : ℝ) ^ 2 = (√160 / 3) ^ 2 := by rw [h]
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at h2
  norm_num at h2

end Sanity

end TuriMath.SteinerLehmus.B
