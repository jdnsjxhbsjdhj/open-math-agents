import OMAReductions.R_oeis_a234308_R1_H1_R1_H2_R1
import Mathlib

namespace OMA
open OMA.S_oeis_a234308

private theorem phi_sq (k : ℕ) : Nat.totient (k ^ 2) = k * Nat.totient k := by
  by_cases hk : k = 0
  · simp [hk]
  have hp : 0 < k.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk)
  have h := Nat.totient_gcd_mul_totient_mul k k
  rw [Nat.gcd_self] at h
  rw [pow_two]
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    k.totient * (k * k).totient = k.totient * k.totient * k := h
    _ = k.totient * (k * k.totient) := by ac_rfl

private def Goal (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_41 : Goal 41 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (41 - 5) = 12 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_42 : Goal 42 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (42 - 5) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_43 : Goal 43 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (43 - 1) = 12 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_44 : Goal 44 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (44 - 1) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_45 : Goal 45 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (45 - 2) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_46 : Goal 46 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (46 - 1) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_47 : Goal 47 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (47 - 5) = 12 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_48 : Goal 48 := by
  refine ⟨10, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 10 = 4 from by decide,
    show Nat.totient (48 - 10) = 18 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_49 : Goal 49 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (49 - 3) = 22 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_50 : Goal 50 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (50 - 1) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_51 : Goal 51 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (51 - 2) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_52 : Goal 52 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (52 - 3) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_53 : Goal 53 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (53 - 1) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_54 : Goal 54 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (54 - 3) = 32 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_55 : Goal 55 := by
  refine ⟨14, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 14 = 6 from by decide,
    show Nat.totient (55 - 14) = 40 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_56 : Goal 56 := by
  refine ⟨4, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 4 = 2 from by decide,
    show Nat.totient (56 - 4) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_57 : Goal 57 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (57 - 1) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_58 : Goal 58 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (58 - 3) = 40 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_59 : Goal 59 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (59 - 5) = 18 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_60 : Goal 60 := by
  refine ⟨4, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 4 = 2 from by decide,
    show Nat.totient (60 - 4) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_61 : Goal 61 := by
  refine ⟨14, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 14 = 6 from by decide,
    show Nat.totient (61 - 14) = 46 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_62 : Goal 62 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (62 - 5) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_63 : Goal 63 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (63 - 1) = 30 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_64 : Goal 64 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (64 - 3) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_65 : Goal 65 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (65 - 3) = 30 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_66 : Goal 66 := by
  refine ⟨4, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 4 = 2 from by decide,
    show Nat.totient (66 - 4) = 30 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_67 : Goal 67 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (67 - 3) = 32 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_68 : Goal 68 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (68 - 5) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_69 : Goal 69 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (69 - 2) = 66 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_70 : Goal 70 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (70 - 7) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_71 : Goal 71 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (71 - 1) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_72 : Goal 72 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (72 - 6) = 20 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_73 : Goal 73 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (73 - 1) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_74 : Goal 74 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (74 - 3) = 70 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_75 : Goal 75 := by
  refine ⟨14, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 14 = 6 from by decide,
    show Nat.totient (75 - 14) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_76 : Goal 76 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (76 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_77 : Goal 77 := by
  refine ⟨14, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 14 = 6 from by decide,
    show Nat.totient (77 - 14) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_78 : Goal 78 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (78 - 3) = 40 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_79 : Goal 79 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (79 - 1) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_80 : Goal 80 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (80 - 3) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_81 : Goal 81 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (81 - 5) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_82 : Goal 82 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (82 - 1) = 54 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_83 : Goal 83 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (83 - 3) = 32 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_84 : Goal 84 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (84 - 5) = 78 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_85 : Goal 85 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (85 - 1) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_86 : Goal 86 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (86 - 3) = 82 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_87 : Goal 87 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (87 - 1) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_88 : Goal 88 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (88 - 2) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_89 : Goal 89 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (89 - 3) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_90 : Goal 90 := by
  refine ⟨14, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 14 = 6 from by decide,
    show Nat.totient (90 - 14) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_91 : Goal 91 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (91 - 1) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_92 : Goal 92 := by
  refine ⟨22, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 22 = 10 from by decide,
    show Nat.totient (92 - 22) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_93 : Goal 93 := by
  refine ⟨14, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 14 = 6 from by decide,
    show Nat.totient (93 - 14) = 78 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_94 : Goal 94 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (94 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_95 : Goal 95 := by
  refine ⟨30, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 30 = 8 from by decide,
    show Nat.totient (95 - 30) = 48 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_96 : Goal 96 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (96 - 3) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_97 : Goal 97 := by
  refine ⟨28, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 28 = 12 from by decide,
    show Nat.totient (97 - 28) = 44 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_98 : Goal 98 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (98 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_99 : Goal 99 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (99 - 1) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_100 : Goal 100 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (100 - 2) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_101 : Goal 101 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (101 - 3) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_102 : Goal 102 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (102 - 3) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_103 : Goal 103 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (103 - 3) = 40 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_104 : Goal 104 := by
  refine ⟨31, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 31 = 30 from by decide,
    show Nat.totient (104 - 31) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_105 : Goal 105 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (105 - 3) = 32 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_106 : Goal 106 := by
  refine ⟨22, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 22 = 10 from by decide,
    show Nat.totient (106 - 22) = 24 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_107 : Goal 107 := by
  refine ⟨14, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 14 = 6 from by decide,
    show Nat.totient (107 - 14) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_108 : Goal 108 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (108 - 5) = 102 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_109 : Goal 109 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (109 - 6) = 102 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_110 : Goal 110 := by
  refine ⟨9, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 9 = 6 from by decide,
    show Nat.totient (110 - 9) = 100 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_111 : Goal 111 := by
  refine ⟨13, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 13 = 12 from by decide,
    show Nat.totient (111 - 13) = 42 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_112 : Goal 112 := by
  refine ⟨15, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 15 = 8 from by decide,
    show Nat.totient (112 - 15) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_113 : Goal 113 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (113 - 3) = 40 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_114 : Goal 114 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (114 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_115 : Goal 115 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (115 - 7) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_116 : Goal 116 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (116 - 5) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_117 : Goal 117 := by
  refine ⟨24, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 24 = 8 from by decide,
    show Nat.totient (117 - 24) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_118 : Goal 118 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (118 - 7) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_119 : Goal 119 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (119 - 5) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_120 : Goal 120 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (120 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_121 : Goal 121 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (121 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_122 : Goal 122 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (122 - 5) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_123 : Goal 123 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (123 - 3) = 32 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_124 : Goal 124 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (124 - 3) = 110 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_125 : Goal 125 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (125 - 3) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_126 : Goal 126 := by
  refine ⟨19, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 19 = 18 from by decide,
    show Nat.totient (126 - 19) = 106 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_127 : Goal 127 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (127 - 3) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_128 : Goal 128 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (128 - 6) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_129 : Goal 129 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (129 - 2) = 126 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_130 : Goal 130 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (130 - 1) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_131 : Goal 131 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (131 - 5) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_132 : Goal 132 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (132 - 6) = 36 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_133 : Goal 133 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (133 - 6) = 126 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_134 : Goal 134 := by
  refine ⟨9, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 9 = 6 from by decide,
    show Nat.totient (134 - 9) = 100 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_135 : Goal 135 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (135 - 3) = 40 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_136 : Goal 136 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (136 - 2) = 66 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_137 : Goal 137 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (137 - 6) = 130 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_138 : Goal 138 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (138 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_139 : Goal 139 := by
  refine ⟨10, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 10 = 4 from by decide,
    show Nat.totient (139 - 10) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_140 : Goal 140 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (140 - 5) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_141 : Goal 141 := by
  refine ⟨11, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 11 = 10 from by decide,
    show Nat.totient (141 - 11) = 48 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_142 : Goal 142 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (142 - 7) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_143 : Goal 143 := by
  refine ⟨4, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 4 = 2 from by decide,
    show Nat.totient (143 - 4) = 138 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_144 : Goal 144 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (144 - 7) = 136 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_145 : Goal 145 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (145 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_146 : Goal 146 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (146 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_147 : Goal 147 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (147 - 6) = 92 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_148 : Goal 148 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (148 - 1) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_149 : Goal 149 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (149 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_150 : Goal 150 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (150 - 7) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_151 : Goal 151 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (151 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_152 : Goal 152 := by
  refine ⟨31, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 31 = 30 from by decide,
    show Nat.totient (152 - 31) = 110 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_153 : Goal 153 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (153 - 3) = 40 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_154 : Goal 154 := by
  refine ⟨12, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 12 = 4 from by decide,
    show Nat.totient (154 - 12) = 70 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_155 : Goal 155 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (155 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_156 : Goal 156 := by
  refine ⟨27, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 27 = 18 from by decide,
    show Nat.totient (156 - 27) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_157 : Goal 157 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (157 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_158 : Goal 158 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (158 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_159 : Goal 159 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (159 - 7) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_160 : Goal 160 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (160 - 5) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_161 : Goal 161 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (161 - 6) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_162 : Goal 162 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (162 - 1) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_163 : Goal 163 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (163 - 1) = 54 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_164 : Goal 164 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (164 - 7) = 156 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_165 : Goal 165 := by
  refine ⟨27, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 27 = 18 from by decide,
    show Nat.totient (165 - 27) = 44 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_166 : Goal 166 := by
  refine ⟨4, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 4 = 2 from by decide,
    show Nat.totient (166 - 4) = 54 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_167 : Goal 167 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (167 - 6) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_168 : Goal 168 := by
  refine ⟨11, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 11 = 10 from by decide,
    show Nat.totient (168 - 11) = 156 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_169 : Goal 169 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (169 - 3) = 82 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_170 : Goal 170 := by
  refine ⟨17, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 17 = 16 from by decide,
    show Nat.totient (170 - 17) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_171 : Goal 171 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (171 - 7) = 80 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_172 : Goal 172 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (172 - 7) = 80 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_173 : Goal 173 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (173 - 1) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_174 : Goal 174 := by
  refine ⟨27, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 27 = 18 from by decide,
    show Nat.totient (174 - 27) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_175 : Goal 175 := by
  refine ⟨30, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 30 = 8 from by decide,
    show Nat.totient (175 - 30) = 112 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_176 : Goal 176 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (176 - 3) = 172 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_177 : Goal 177 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (177 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_178 : Goal 178 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (178 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_179 : Goal 179 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (179 - 6) = 172 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_180 : Goal 180 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (180 - 5) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_181 : Goal 181 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (181 - 6) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_182 : Goal 182 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (182 - 1) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_183 : Goal 183 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (183 - 2) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_184 : Goal 184 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (184 - 7) = 116 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_185 : Goal 185 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (185 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_186 : Goal 186 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (186 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_187 : Goal 187 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (187 - 5) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_188 : Goal 188 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (188 - 5) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_189 : Goal 189 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (189 - 3) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_190 : Goal 190 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (190 - 7) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_191 : Goal 191 := by
  refine ⟨11, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 11 = 10 from by decide,
    show Nat.totient (191 - 11) = 48 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_192 : Goal 192 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (192 - 6) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_193 : Goal 193 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (193 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_194 : Goal 194 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (194 - 1) = 192 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_195 : Goal 195 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (195 - 5) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_196 : Goal 196 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (196 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_197 : Goal 197 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (197 - 1) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_198 : Goal 198 := by
  refine ⟨23, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 23 = 22 from by decide,
    show Nat.totient (198 - 23) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_199 : Goal 199 := by
  refine ⟨27, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 27 = 18 from by decide,
    show Nat.totient (199 - 27) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_200 : Goal 200 := by
  refine ⟨14, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 14 = 6 from by decide,
    show Nat.totient (200 - 14) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_201 : Goal 201 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (201 - 3) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_202 : Goal 202 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (202 - 1) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_203 : Goal 203 := by
  refine ⟨4, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 4 = 2 from by decide,
    show Nat.totient (203 - 4) = 198 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_204 : Goal 204 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (204 - 6) = 60 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_205 : Goal 205 := by
  refine ⟨33, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 33 = 20 from by decide,
    show Nat.totient (205 - 33) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_206 : Goal 206 := by
  refine ⟨10, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 10 = 4 from by decide,
    show Nat.totient (206 - 10) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_207 : Goal 207 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (207 - 6) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_208 : Goal 208 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (208 - 1) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_209 : Goal 209 := by
  refine ⟨15, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 15 = 8 from by decide,
    show Nat.totient (209 - 15) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_210 : Goal 210 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (210 - 1) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_211 : Goal 211 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (211 - 2) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_212 : Goal 212 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (212 - 6) = 102 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_213 : Goal 213 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (213 - 2) = 210 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_214 : Goal 214 := by
  refine ⟨34, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 34 = 16 from by decide,
    show Nat.totient (214 - 34) = 48 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_215 : Goal 215 := by
  refine ⟨24, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 24 = 8 from by decide,
    show Nat.totient (215 - 24) = 190 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_216 : Goal 216 := by
  refine ⟨45, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 45 = 24 from by decide,
    show Nat.totient (216 - 45) = 108 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_217 : Goal 217 := by
  refine ⟨10, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 10 = 4 from by decide,
    show Nat.totient (217 - 10) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_218 : Goal 218 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (218 - 1) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_219 : Goal 219 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (219 - 2) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_220 : Goal 220 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (220 - 5) = 168 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_221 : Goal 221 := by
  refine ⟨4, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 4 = 2 from by decide,
    show Nat.totient (221 - 4) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_222 : Goal 222 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (222 - 1) = 192 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_223 : Goal 223 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (223 - 7) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_224 : Goal 224 := by
  refine ⟨23, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 23 = 22 from by decide,
    show Nat.totient (224 - 23) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_225 : Goal 225 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (225 - 2) = 222 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_226 : Goal 226 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (226 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_227 : Goal 227 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (227 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_228 : Goal 228 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (228 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_229 : Goal 229 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (229 - 7) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_230 : Goal 230 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (230 - 5) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_231 : Goal 231 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (231 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_232 : Goal 232 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (232 - 7) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_233 : Goal 233 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (233 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_234 : Goal 234 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (234 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_235 : Goal 235 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (235 - 7) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_236 : Goal 236 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (236 - 5) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_237 : Goal 237 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (237 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_238 : Goal 238 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (238 - 3) = 184 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_239 : Goal 239 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (239 - 5) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_240 : Goal 240 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (240 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_241 : Goal 241 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (241 - 7) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_242 : Goal 242 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (242 - 1) = 240 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_243 : Goal 243 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (243 - 7) = 116 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_244 : Goal 244 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (244 - 3) = 240 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_245 : Goal 245 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (245 - 3) = 110 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_246 : Goal 246 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (246 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_247 : Goal 247 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (247 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_248 : Goal 248 := by
  refine ⟨11, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 11 = 10 from by decide,
    show Nat.totient (248 - 11) = 156 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_249 : Goal 249 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (249 - 2) = 216 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_250 : Goal 250 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (250 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_251 : Goal 251 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (251 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_252 : Goal 252 := by
  refine ⟨38, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 38 = 18 from by decide,
    show Nat.totient (252 - 38) = 106 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_253 : Goal 253 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (253 - 5) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_254 : Goal 254 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (254 - 3) = 250 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_255 : Goal 255 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (255 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_256 : Goal 256 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (256 - 2) = 126 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_257 : Goal 257 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (257 - 5) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_258 : Goal 258 := by
  refine ⟨37, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 37 = 36 from by decide,
    show Nat.totient (258 - 37) = 192 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_259 : Goal 259 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (259 - 1) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_260 : Goal 260 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (260 - 6) = 126 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_261 : Goal 261 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (261 - 2) = 216 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_262 : Goal 262 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (262 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_263 : Goal 263 := by
  refine ⟨20, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 20 = 8 from by decide,
    show Nat.totient (263 - 20) = 162 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_264 : Goal 264 := by
  refine ⟨10, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 10 = 4 from by decide,
    show Nat.totient (264 - 10) = 126 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_265 : Goal 265 := by
  refine ⟨20, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 20 = 8 from by decide,
    show Nat.totient (265 - 20) = 168 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_266 : Goal 266 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (266 - 5) = 168 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_267 : Goal 267 := by
  refine ⟨23, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 23 = 22 from by decide,
    show Nat.totient (267 - 23) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_268 : Goal 268 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (268 - 6) = 130 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_269 : Goal 269 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (269 - 1) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_270 : Goal 270 := by
  refine ⟨102, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 102 = 32 from by decide,
    show Nat.totient (270 - 102) = 48 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_271 : Goal 271 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (271 - 7) = 80 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_272 : Goal 272 := by
  refine ⟨20, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 20 = 8 from by decide,
    show Nat.totient (272 - 20) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_273 : Goal 273 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (273 - 3) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_274 : Goal 274 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (274 - 6) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_275 : Goal 275 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (275 - 5) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_276 : Goal 276 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (276 - 5) = 270 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_277 : Goal 277 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (277 - 7) = 72 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_278 : Goal 278 := by
  refine ⟨10, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 10 = 4 from by decide,
    show Nat.totient (278 - 10) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_279 : Goal 279 := by
  refine ⟨26, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 26 = 12 from by decide,
    show Nat.totient (279 - 26) = 220 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_280 : Goal 280 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (280 - 1) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_281 : Goal 281 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (281 - 2) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_282 : Goal 282 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (282 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_283 : Goal 283 := by
  refine ⟨4, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 4 = 2 from by decide,
    show Nat.totient (283 - 4) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_284 : Goal 284 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (284 - 1) = 282 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_285 : Goal 285 := by
  refine ⟨27, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 27 = 18 from by decide,
    show Nat.totient (285 - 27) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_286 : Goal 286 := by
  refine ⟨31, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 31 = 30 from by decide,
    show Nat.totient (286 - 31) = 128 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_287 : Goal 287 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (287 - 6) = 280 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_288 : Goal 288 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (288 - 1) = 240 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_289 : Goal 289 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (289 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_290 : Goal 290 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (290 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_291 : Goal 291 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (291 - 5) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_292 : Goal 292 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (292 - 1) = 192 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_293 : Goal 293 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (293 - 7) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_294 : Goal 294 := by
  refine ⟨11, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 11 = 10 from by decide,
    show Nat.totient (294 - 11) = 282 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_295 : Goal 295 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (295 - 1) = 84 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_296 : Goal 296 := by
  refine ⟨9, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 9 = 6 from by decide,
    show Nat.totient (296 - 9) = 240 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_297 : Goal 297 := by
  refine ⟨17, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 17 = 16 from by decide,
    show Nat.totient (297 - 17) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_298 : Goal 298 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (298 - 1) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_299 : Goal 299 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (299 - 2) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_300 : Goal 300 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (300 - 7) = 292 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_301 : Goal 301 := by
  refine ⟨4, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 4 = 2 from by decide,
    show Nat.totient (301 - 4) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_302 : Goal 302 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (302 - 1) = 252 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_303 : Goal 303 := by
  refine ⟨15, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 15 = 8 from by decide,
    show Nat.totient (303 - 15) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_304 : Goal 304 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (304 - 3) = 252 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_305 : Goal 305 := by
  refine ⟨17, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 17 = 16 from by decide,
    show Nat.totient (305 - 17) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_306 : Goal 306 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (306 - 1) = 240 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_307 : Goal 307 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (307 - 6) = 252 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_308 : Goal 308 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (308 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_309 : Goal 309 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (309 - 6) = 200 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_310 : Goal 310 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (310 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_311 : Goal 311 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (311 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_312 : Goal 312 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (312 - 2) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_313 : Goal 313 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (313 - 3) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_314 : Goal 314 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (314 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_315 : Goal 315 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (315 - 5) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_316 : Goal 316 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (316 - 6) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_317 : Goal 317 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (317 - 7) = 120 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_318 : Goal 318 := by
  refine ⟨17, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 17 = 16 from by decide,
    show Nat.totient (318 - 17) = 252 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_319 : Goal 319 := by
  refine ⟨24, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 24 = 8 from by decide,
    show Nat.totient (319 - 24) = 232 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_320 : Goal 320 := by
  refine ⟨23, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 23 = 22 from by decide,
    show Nat.totient (320 - 23) = 180 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_321 : Goal 321 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (321 - 7) = 156 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_322 : Goal 322 := by
  refine ⟨23, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 23 = 22 from by decide,
    show Nat.totient (322 - 23) = 264 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_323 : Goal 323 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (323 - 1) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_324 : Goal 324 := by
  refine ⟨11, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 11 = 10 from by decide,
    show Nat.totient (324 - 11) = 312 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_325 : Goal 325 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (325 - 6) = 280 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_326 : Goal 326 := by
  refine ⟨1, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 1 = 1 from by decide,
    show Nat.totient (326 - 1) = 240 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_327 : Goal 327 := by
  refine ⟨6, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 6 = 2 from by decide,
    show Nat.totient (327 - 6) = 212 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_328 : Goal 328 := by
  refine ⟨3, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 3 = 2 from by decide,
    show Nat.totient (328 - 3) = 240 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_329 : Goal 329 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (329 - 2) = 216 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_330 : Goal 330 := by
  refine ⟨19, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 19 = 18 from by decide,
    show Nat.totient (330 - 19) = 310 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_331 : Goal 331 := by
  refine ⟨22, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 22 = 10 from by decide,
    show Nat.totient (331 - 22) = 204 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_332 : Goal 332 := by
  refine ⟨10, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 10 = 4 from by decide,
    show Nat.totient (332 - 10) = 132 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_333 : Goal 333 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (333 - 2) = 330 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_334 : Goal 334 := by
  refine ⟨9, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 9 = 6 from by decide,
    show Nat.totient (334 - 9) = 240 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_335 : Goal 335 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (335 - 2) = 216 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_336 : Goal 336 := by
  refine ⟨22, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 22 = 10 from by decide,
    show Nat.totient (336 - 22) = 156 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_337 : Goal 337 := by
  refine ⟨7, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 7 = 6 from by decide,
    show Nat.totient (337 - 7) = 80 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_338 : Goal 338 := by
  refine ⟨2, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 2 = 1 from by decide,
    show Nat.totient (338 - 2) = 96 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_339 : Goal 339 := by
  refine ⟨15, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 15 = 8 from by decide,
    show Nat.totient (339 - 15) = 108 from by decide]
  unfold IsSophieGermain
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem at_340 : Goal 340 := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [phi_sq, show Nat.totient 5 = 4 from by decide,
    show Nat.totient (340 - 5) = 264 from by decide]
  unfold IsSophieGermain
  norm_num

private theorem block_41 (n : ℕ) (hl : 41 ≤ n) (hu : n ≤ 60) : Goal n := by
  interval_cases n
  · exact at_41
  · exact at_42
  · exact at_43
  · exact at_44
  · exact at_45
  · exact at_46
  · exact at_47
  · exact at_48
  · exact at_49
  · exact at_50
  · exact at_51
  · exact at_52
  · exact at_53
  · exact at_54
  · exact at_55
  · exact at_56
  · exact at_57
  · exact at_58
  · exact at_59
  · exact at_60

private theorem block_61 (n : ℕ) (hl : 61 ≤ n) (hu : n ≤ 80) : Goal n := by
  interval_cases n
  · exact at_61
  · exact at_62
  · exact at_63
  · exact at_64
  · exact at_65
  · exact at_66
  · exact at_67
  · exact at_68
  · exact at_69
  · exact at_70
  · exact at_71
  · exact at_72
  · exact at_73
  · exact at_74
  · exact at_75
  · exact at_76
  · exact at_77
  · exact at_78
  · exact at_79
  · exact at_80

private theorem block_81 (n : ℕ) (hl : 81 ≤ n) (hu : n ≤ 100) : Goal n := by
  interval_cases n
  · exact at_81
  · exact at_82
  · exact at_83
  · exact at_84
  · exact at_85
  · exact at_86
  · exact at_87
  · exact at_88
  · exact at_89
  · exact at_90
  · exact at_91
  · exact at_92
  · exact at_93
  · exact at_94
  · exact at_95
  · exact at_96
  · exact at_97
  · exact at_98
  · exact at_99
  · exact at_100

private theorem block_101 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 120) : Goal n := by
  interval_cases n
  · exact at_101
  · exact at_102
  · exact at_103
  · exact at_104
  · exact at_105
  · exact at_106
  · exact at_107
  · exact at_108
  · exact at_109
  · exact at_110
  · exact at_111
  · exact at_112
  · exact at_113
  · exact at_114
  · exact at_115
  · exact at_116
  · exact at_117
  · exact at_118
  · exact at_119
  · exact at_120

private theorem block_121 (n : ℕ) (hl : 121 ≤ n) (hu : n ≤ 140) : Goal n := by
  interval_cases n
  · exact at_121
  · exact at_122
  · exact at_123
  · exact at_124
  · exact at_125
  · exact at_126
  · exact at_127
  · exact at_128
  · exact at_129
  · exact at_130
  · exact at_131
  · exact at_132
  · exact at_133
  · exact at_134
  · exact at_135
  · exact at_136
  · exact at_137
  · exact at_138
  · exact at_139
  · exact at_140

private theorem block_141 (n : ℕ) (hl : 141 ≤ n) (hu : n ≤ 160) : Goal n := by
  interval_cases n
  · exact at_141
  · exact at_142
  · exact at_143
  · exact at_144
  · exact at_145
  · exact at_146
  · exact at_147
  · exact at_148
  · exact at_149
  · exact at_150
  · exact at_151
  · exact at_152
  · exact at_153
  · exact at_154
  · exact at_155
  · exact at_156
  · exact at_157
  · exact at_158
  · exact at_159
  · exact at_160

private theorem block_161 (n : ℕ) (hl : 161 ≤ n) (hu : n ≤ 180) : Goal n := by
  interval_cases n
  · exact at_161
  · exact at_162
  · exact at_163
  · exact at_164
  · exact at_165
  · exact at_166
  · exact at_167
  · exact at_168
  · exact at_169
  · exact at_170
  · exact at_171
  · exact at_172
  · exact at_173
  · exact at_174
  · exact at_175
  · exact at_176
  · exact at_177
  · exact at_178
  · exact at_179
  · exact at_180

private theorem block_181 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 200) : Goal n := by
  interval_cases n
  · exact at_181
  · exact at_182
  · exact at_183
  · exact at_184
  · exact at_185
  · exact at_186
  · exact at_187
  · exact at_188
  · exact at_189
  · exact at_190
  · exact at_191
  · exact at_192
  · exact at_193
  · exact at_194
  · exact at_195
  · exact at_196
  · exact at_197
  · exact at_198
  · exact at_199
  · exact at_200

private theorem block_201 (n : ℕ) (hl : 201 ≤ n) (hu : n ≤ 220) : Goal n := by
  interval_cases n
  · exact at_201
  · exact at_202
  · exact at_203
  · exact at_204
  · exact at_205
  · exact at_206
  · exact at_207
  · exact at_208
  · exact at_209
  · exact at_210
  · exact at_211
  · exact at_212
  · exact at_213
  · exact at_214
  · exact at_215
  · exact at_216
  · exact at_217
  · exact at_218
  · exact at_219
  · exact at_220

private theorem block_221 (n : ℕ) (hl : 221 ≤ n) (hu : n ≤ 240) : Goal n := by
  interval_cases n
  · exact at_221
  · exact at_222
  · exact at_223
  · exact at_224
  · exact at_225
  · exact at_226
  · exact at_227
  · exact at_228
  · exact at_229
  · exact at_230
  · exact at_231
  · exact at_232
  · exact at_233
  · exact at_234
  · exact at_235
  · exact at_236
  · exact at_237
  · exact at_238
  · exact at_239
  · exact at_240

private theorem block_241 (n : ℕ) (hl : 241 ≤ n) (hu : n ≤ 260) : Goal n := by
  interval_cases n
  · exact at_241
  · exact at_242
  · exact at_243
  · exact at_244
  · exact at_245
  · exact at_246
  · exact at_247
  · exact at_248
  · exact at_249
  · exact at_250
  · exact at_251
  · exact at_252
  · exact at_253
  · exact at_254
  · exact at_255
  · exact at_256
  · exact at_257
  · exact at_258
  · exact at_259
  · exact at_260

private theorem block_261 (n : ℕ) (hl : 261 ≤ n) (hu : n ≤ 280) : Goal n := by
  interval_cases n
  · exact at_261
  · exact at_262
  · exact at_263
  · exact at_264
  · exact at_265
  · exact at_266
  · exact at_267
  · exact at_268
  · exact at_269
  · exact at_270
  · exact at_271
  · exact at_272
  · exact at_273
  · exact at_274
  · exact at_275
  · exact at_276
  · exact at_277
  · exact at_278
  · exact at_279
  · exact at_280

private theorem block_281 (n : ℕ) (hl : 281 ≤ n) (hu : n ≤ 300) : Goal n := by
  interval_cases n
  · exact at_281
  · exact at_282
  · exact at_283
  · exact at_284
  · exact at_285
  · exact at_286
  · exact at_287
  · exact at_288
  · exact at_289
  · exact at_290
  · exact at_291
  · exact at_292
  · exact at_293
  · exact at_294
  · exact at_295
  · exact at_296
  · exact at_297
  · exact at_298
  · exact at_299
  · exact at_300

private theorem block_301 (n : ℕ) (hl : 301 ≤ n) (hu : n ≤ 320) : Goal n := by
  interval_cases n
  · exact at_301
  · exact at_302
  · exact at_303
  · exact at_304
  · exact at_305
  · exact at_306
  · exact at_307
  · exact at_308
  · exact at_309
  · exact at_310
  · exact at_311
  · exact at_312
  · exact at_313
  · exact at_314
  · exact at_315
  · exact at_316
  · exact at_317
  · exact at_318
  · exact at_319
  · exact at_320

private theorem block_321 (n : ℕ) (hl : 321 ≤ n) (hu : n ≤ 340) : Goal n := by
  interval_cases n
  · exact at_321
  · exact at_322
  · exact at_323
  · exact at_324
  · exact at_325
  · exact at_326
  · exact at_327
  · exact at_328
  · exact at_329
  · exact at_330
  · exact at_331
  · exact at_332
  · exact at_333
  · exact at_334
  · exact at_335
  · exact at_336
  · exact at_337
  · exact at_338
  · exact at_339
  · exact at_340

private theorem finish : OMA.R_oeis_a234308_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu
  by_cases h60 : n ≤ 60
  · exact block_41 n (by omega) h60
  by_cases h80 : n ≤ 80
  · exact block_61 n (by omega) h80
  by_cases h100 : n ≤ 100
  · exact block_81 n (by omega) h100
  by_cases h120 : n ≤ 120
  · exact block_101 n (by omega) h120
  by_cases h140 : n ≤ 140
  · exact block_121 n (by omega) h140
  by_cases h160 : n ≤ 160
  · exact block_141 n (by omega) h160
  by_cases h180 : n ≤ 180
  · exact block_161 n (by omega) h180
  by_cases h200 : n ≤ 200
  · exact block_181 n (by omega) h200
  by_cases h220 : n ≤ 220
  · exact block_201 n (by omega) h220
  by_cases h240 : n ≤ 240
  · exact block_221 n (by omega) h240
  by_cases h260 : n ≤ 260
  · exact block_241 n (by omega) h260
  by_cases h280 : n ≤ 280
  · exact block_261 n (by omega) h280
  by_cases h300 : n ≤ 300
  · exact block_281 n (by omega) h300
  by_cases h320 : n ≤ 320
  · exact block_301 n (by omega) h320
  exact block_321 n (by omega) hu

end OMA

theorem OMA.solution : OMA.R_oeis_a234308_R1_H1_R1_H2_R1.H1 := OMA.finish
