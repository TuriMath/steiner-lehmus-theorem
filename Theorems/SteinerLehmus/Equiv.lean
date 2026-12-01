import Theorems.SteinerLehmus.A
import Theorems.SteinerLehmus.B

/-!
# Steiner–Lehmus: statements A and B are equivalent (Euler)

The two statements differ by a renaming of vertices: A's triangle `(A,B,C)` is B's `(B,C,A)`,
equivalently B's `(A,B,C)` is A's `(C,A,B)`; the angle and side orderings are matched with
`angle_comm`, `dist_comm`, `segment_symm` and `mem_segment_iff_wbtw`.
Each direction takes the other statement as hypothesis and instantiates it.
-/

namespace TuriMath.SteinerLehmus

open EuclideanGeometry

private lemma ind_iff (P Q R : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : S = {P, Q, R}) :
    AffineIndependent ℝ ![P, Q, R] ↔ ¬ Collinear ℝ S := by
  subst hS; exact affineIndependent_iff_not_collinear_set

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · -- A → B : apply A to (C', A', B')
    intro h A' B' C' D E hnc hD hDa hE hEa hd
    have hind : AffineIndependent ℝ ![C', A', B'] := by
      rw [ind_iff _ _ _ {C', A', B'} rfl]
      have : ({C', A', B'} : Set (EuclideanSpace ℝ (Fin 2))) = {A', B', C'} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [this]; exact hnc
    have key := h C' A' B' D E hind
      (by rw [segment_symm] at hD; exact mem_segment_iff_wbtw.mp hD)
      (by rw [angle_comm, ← hDa, angle_comm])
      (by rw [segment_symm] at hE; exact mem_segment_iff_wbtw.mp hE)
      (by rw [angle_comm, ← hEa, angle_comm])
      hd
    rw [dist_comm B' C', dist_comm A' C']
    exact key.symm
  · -- B → A : apply B to (B, C, A)
    intro h A' B' C' D E hind hD hDa hE hEa hd
    have hnc : ¬ Collinear ℝ ({B', C', A'} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have : ({B', C', A'} : Set (EuclideanSpace ℝ (Fin 2))) = {A', B', C'} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [this, ← affineIndependent_iff_not_collinear_set]; exact hind
    have key := h B' C' A' D E hnc
      (mem_segment_iff_wbtw.mpr hD.symm) (by rw [angle_comm, ← hDa, angle_comm])
      (mem_segment_iff_wbtw.mpr hE.symm) (by rw [angle_comm, ← hEa, angle_comm]) hd
    rw [dist_comm A' B', dist_comm A' C']
    exact key.symm

end TuriMath.SteinerLehmus
