import OMAReductions.R_Erdos91_erdos_91_test_wheelSeven_optimal_R1
open Fin
open Matrix
open Real
open Finset

open EuclideanGeometry Erdos91

namespace WheelCoordinates

-- Integer coordinates in units of 1/2 horizontally and sqrt(3)/2 vertically.
private def sites : Finset (ℤ × ℤ) :=
  {(2, 1), (4, 1), (3, 2), (1, 2), (0, 1), (1, 0), (3, 0)}

private noncomputable def point (p : ℤ × ℤ) : ℝ² :=
  !₂[(p.1 : ℝ) / 2, (p.2 : ℝ) * sqrt 3 / 2]

private lemma point_injective : Function.Injective point := by
  intro p q h
  have hx := congrArg (fun v : ℝ² => v 0) h
  have hy := congrArg (fun v : ℝ² => v 1) h
  have hs : sqrt 3 ≠ 0 := by positivity
  simp [point, hs] at hx hy
  exact Prod.ext (by exact_mod_cast hx) (by simpa using hy)

private lemma wheel_eq : wheelSeven = sites.image point := by
  classical
  norm_num [sites, point, wheelSeven, image_insert, image_singleton]

private def normCode (p q : ℤ × ℤ) : ℕ :=
  ((p.1 - q.1) ^ 2 + 3 * (p.2 - q.2) ^ 2).toNat

private noncomputable def lengthOf (n : ℕ) : ℝ := sqrt n / 2

private lemma length_injective : Function.Injective lengthOf := by
  intro m n h
  have he : sqrt (m : ℝ) = sqrt (n : ℝ) := by
    simpa [lengthOf] using h
  have hsq := congrArg (fun t : ℝ => t ^ 2) he
  simpa using hsq

private lemma dist_point (p q : ℤ × ℤ) :
    dist (point p) (point q) = lengthOf (normCode p q) := by
  have hpos : 0 ≤ (p.1 - q.1) ^ 2 + 3 * (p.2 - q.2) ^ 2 := by positivity
  have hc : (normCode p q : ℝ) =
      ((p.1 : ℝ) - q.1) ^ 2 + 3 * ((p.2 : ℝ) - q.2) ^ 2 := by
    unfold normCode
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
    push_cast
    ring
  have hd := EuclideanSpace.dist_sq_eq (point p) (point q)
  rw [sum_univ_two] at hd
  simp only [point, dist_eq, cons_val_zero, cons_val_one, sq_abs] at hd
  have hs : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hdsq : dist (point p) (point q) ^ 2 = (normCode p q : ℝ) / 4 := by
    simp only [point]
    rw [hd, hc]
    linear_combination ((p.2 : ℝ) - q.2) ^ 2 / 4 * hs
  unfold lengthOf
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).1
  rw [hdsq, div_pow, sq_sqrt (by positivity)]
  norm_num

private lemma lengths :
    distanceSet wheelSeven = (sites.offDiag.image (fun t => normCode t.1 t.2)).image lengthOf := by
  classical
  rw [wheel_eq]
  ext d
  constructor
  · intro hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hd
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.1 hxy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    exact mem_image.2 ⟨_, mem_image.2
      ⟨(p, q), mem_offDiag.2 ⟨hp, hq, fun e => hne (congrArg point e)⟩, rfl⟩,
      (dist_point p q).symm⟩
  · intro hd
    obtain ⟨_, hn, rfl⟩ := mem_image.1 hd
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hn
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
    exact mem_image.2 ⟨(point p, point q), mem_offDiag.2
      ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hq, point_injective.ne hne⟩,
      dist_point p q⟩

end WheelCoordinates

open WheelCoordinates

theorem OMA.solution : OMA.R_Erdos91_erdos_91_test_wheelSeven_optimal_R1.H1 := by
  constructor
  · rw [wheel_eq, card_image_of_injective _ point_injective]
    decide
  · have codes : sites.offDiag.image (fun t => normCode t.1 t.2) = {4, 12, 16} := by decide
    rw [distinctDistances, lengths, card_image_of_injective _ length_injective, codes]
    decide
