import Theorems.SteinerLehmus.A
import Theorems.SteinerLehmus.Equiv

/-!
# Steiner–Lehmus: proof of statement A (Euler)

Algebraic route. Step 1 (`bisector_sq`): if `D` on segment `XY` satisfies `∠ X B D = ∠ D B Y`,
then with `c = |BX|`, `a = |BY|`, `m = ⟪X-B, Y-B⟫` we get `|BD|²(a+c)² = 2ac(ac+m)`
(this includes the angle-bisector theorem `AD : DY = c : a`, proved from the cosine equality).
Step 2: apply to both bisectors, express `m` through the sides by the law of cosines,
and the equality `BD = CE` reduces to `(c-b)·K = 0` with `K > 0`.
-/

namespace TuriMath.SteinerLehmus

open EuclideanGeometry

private lemma bisector_sq (B X Y D : EuclideanSpace ℝ (Fin 2))
    (hD : Wbtw ℝ X D Y) (hang : ∠ X B D = ∠ D B Y) (hDB : D ≠ B)
    (hx : X ≠ B) (hy : Y ≠ B)
    (hlt : inner ℝ (X - B) (Y - B) < ‖X - B‖ * ‖Y - B‖) :
    dist B D ^ 2 * (‖Y - B‖ + ‖X - B‖) ^ 2 =
      2 * (‖Y - B‖ * ‖X - B‖) * (‖Y - B‖ * ‖X - B‖ + inner ℝ (X - B) (Y - B)) := by
  obtain ⟨t, -, rfl⟩ := hD
  set p := X - B with hp
  set q := Y - B with hq
  set d := AffineMap.lineMap X Y t - B with hd
  have hdd : d = (1 - t) • p + t • q := by
    simp only [hd, hp, hq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have hdn : d ≠ 0 := sub_ne_zero.mpr hDB
  have hpn : p ≠ 0 := sub_ne_zero.mpr hx
  have hqn : q ≠ 0 := sub_ne_zero.mpr hy
  have hc : 0 < ‖p‖ := norm_pos_iff.mpr hpn
  have ha : 0 < ‖q‖ := norm_pos_iff.mpr hqn
  have hdp : 0 < ‖d‖ := norm_pos_iff.mpr hdn
  have hcos := congrArg Real.cos hang
  simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub] at hcos
  change inner ℝ p d / (‖p‖ * ‖d‖) = inner ℝ d q / (‖d‖ * ‖q‖) at hcos
  rw [div_eq_div_iff (by positivity) (by positivity)] at hcos
  have e1 : inner ℝ p d = (1 - t) * ‖p‖ ^ 2 + t * inner ℝ p q := by
    rw [hdd, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have e2 : inner ℝ d q = (1 - t) * inner ℝ p q + t * ‖q‖ ^ 2 := by
    rw [hdd]
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq]
  have e3 : ‖d‖ ^ 2 = (1 - t) ^ 2 * ‖p‖ ^ 2 + 2 * t * (1 - t) * inner ℝ p q + t ^ 2 * ‖q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hdd]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm p q, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  rw [e1, e2] at hcos
  have key : ((1 - t) * ‖p‖ - t * ‖q‖) * (‖p‖ * ‖q‖ - inner ℝ p q) = 0 := by
    have h := hcos
    have : ‖d‖ * (‖q‖ * ((1 - t) * ‖p‖ ^ 2 + t * inner ℝ p q) -
        ‖p‖ * ((1 - t) * inner ℝ p q + t * ‖q‖ ^ 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hdp.ne'
    · linear_combination h0
  have hk : (1 - t) * ‖p‖ = t * ‖q‖ := by
    rcases mul_eq_zero.mp key with h0 | h0
    · linarith
    · exact absurd h0 (by linarith)
  have hdist : dist B (AffineMap.lineMap X Y t) = ‖d‖ := by
    rw [dist_comm, dist_eq_norm]
  rw [hdist]
  have t1 : t * (‖q‖ + ‖p‖) = ‖p‖ := by linarith
  have t2 : (1 - t) * (‖q‖ + ‖p‖) = ‖q‖ := by linarith
  rw [e3]
  calc _ = ((1 - t) * (‖q‖ + ‖p‖)) ^ 2 * ‖p‖ ^ 2
        + 2 * (t * (‖q‖ + ‖p‖)) * ((1 - t) * (‖q‖ + ‖p‖)) * inner ℝ p q
        + (t * (‖q‖ + ‖p‖)) ^ 2 * ‖q‖ ^ 2 := by ring
    _ = _ := by rw [t1, t2]; ring

theorem main : A.Statement := by
  intro A B C D E hind hD hDa hE hEa hd
  have hnc : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineIndependent_iff_not_collinear_set.mp hind
  have hnc' : ¬ Collinear ℝ ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have : ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [this]
  have hnc0 := hnc
  rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at hnc hnc'
  simp only [not_or] at hnc hnc'
  obtain ⟨hAB, hCB, hB0, -⟩ := hnc
  obtain ⟨hAC, hBC, hC0, -⟩ := hnc'
  have hDB : D ≠ B := by
    intro h
    have hc := hD.collinear
    rw [h] at hc
    exact hnc0 hc
  have hEC : E ≠ C := by
    intro h0
    have h := hE.collinear
    rw [h0] at h
    have : ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
      rw [Set.pair_comm]
    rw [this] at h
    exact hnc0 h
  have hlt1 : inner ℝ (A - B) (C - B) < ‖A - B‖ * ‖C - B‖ := by
    refine lt_of_le_of_ne (real_inner_le_norm _ _) ?_
    intro h
    exact hB0 ((InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero
      (sub_ne_zero.mpr hAB) (sub_ne_zero.mpr hCB)).mp h)
  have hlt2 : inner ℝ (A - C) (B - C) < ‖A - C‖ * ‖B - C‖ := by
    refine lt_of_le_of_ne (real_inner_le_norm _ _) ?_
    intro h
    exact hC0 ((InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero
      (sub_ne_zero.mpr hAC) (sub_ne_zero.mpr hBC)).mp h)
  have h1 := bisector_sq B A C D hD hDa hDB hAB hCB hlt1
  have h2 := bisector_sq C A B E hE hEa hEC hAC hBC hlt2
  rw [← hd] at h2
  have hc : 0 < ‖A - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
  have ha : 0 < ‖C - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hCB)
  have hb : 0 < ‖A - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAC)
  have lc1 : ‖A - C‖ ^ 2 = ‖A - B‖ ^ 2 + ‖C - B‖ ^ 2 - 2 * inner ℝ (A - B) (C - B) := by
    have h := norm_sub_sq_real (A - B) (C - B)
    rw [sub_sub_sub_cancel_right] at h; linarith
  have lc2 : ‖A - B‖ ^ 2 = ‖A - C‖ ^ 2 + ‖B - C‖ ^ 2 - 2 * inner ℝ (A - C) (B - C) := by
    have h := norm_sub_sq_real (A - C) (B - C)
    rw [sub_sub_sub_cancel_right] at h; linarith
  rw [norm_sub_rev B C] at h2 lc2
  set a := ‖C - B‖
  set b := ‖A - C‖
  set c := ‖A - B‖
  set s := dist B D ^ 2
  have e1 : s * (a + c) ^ 2 = a * c * ((a + c) ^ 2 - b ^ 2) := by
    rw [h1]; linear_combination (a * c) * lc1
  have e2 : s * (a + b) ^ 2 = a * b * ((a + b) ^ 2 - c ^ 2) := by
    rw [h2]; linear_combination (a * b) * lc2
  have e3 : a * (c - b) * ((a + b) ^ 2 * (a + c) ^ 2 +
      b * c * (a ^ 2 + 2 * a * (b + c) + b ^ 2 + b * c + c ^ 2)) = 0 := by
    linear_combination (a + c) ^ 2 * e2 - (a + b) ^ 2 * e1
  have hK : 0 < a * ((a + b) ^ 2 * (a + c) ^ 2 +
      b * c * (a ^ 2 + 2 * a * (b + c) + b ^ 2 + b * c + c ^ 2)) := by positivity
  have hcb : c - b = 0 := by
    have h0 : (c - b) * (a * ((a + b) ^ 2 * (a + c) ^ 2 +
        b * c * (a ^ 2 + 2 * a * (b + c) + b ^ 2 + b * c + c ^ 2))) = 0 := by
      linear_combination e3
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hK.ne'
  rw [dist_eq_norm, dist_eq_norm]
  linarith

end TuriMath.SteinerLehmus
