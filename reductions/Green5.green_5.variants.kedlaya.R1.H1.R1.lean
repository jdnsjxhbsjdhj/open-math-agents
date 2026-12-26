import OMAReductions.R_Green5_green_5_variants_kedlaya_R1
import Mathlib

/-!
Small-index subgroups of finite nonabelian simple groups.

The alternating groups, all groups with a small enough projective representation
over a finite field, and all groups with a large enough Sylow normalizer are
treated here. Together these cover the alternating groups, the classical groups,
the exceptional families G2, E6, E7, 3D4, the Suzuki groups and the small Ree
groups. Groups of bounded order (hence the sporadic groups) are also treated.
What remains is the odd order theorem (H1) and, by the classification, the
families F4, 2E6, 2F4 and E8 (H2).

Source: https://arxiv.org/abs/0708.2295, Section 3.
Credit: @bigdegenenergy
-/

namespace OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1

open scoped LinearAlgebra.Projectivization

/-- A nontrivial action on a finite set gives a proper subgroup of small index. -/
theorem small_index_of_action {S X : Type} [Group S] [Finite X] [MulAction S X]
    (s : S) (x : X) (h : s • x ≠ x) :
    ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index ≤ Nat.card X := by
  refine ⟨MulAction.stabilizer S x, fun ht => h ?_, ?_⟩
  · have : s ∈ MulAction.stabilizer S x := ht ▸ Subgroup.mem_top s
    exact this
  · rw [MulAction.index_stabilizer]
    exact Set.ncard_le_card _

/-- A point stabilizer in an alternating group. -/
theorem alternating_index {S : Type} [Group S] {n : ℕ} (e : S ≃* alternatingGroup (Fin n))
    (hS : 12 < Nat.card S) :
    ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index ^ 7 ≤ 512 * Nat.card S ^ 3 := by
  classical
  have hcard : Nat.card S = Nat.card (alternatingGroup (Fin n)) := Nat.card_congr e.toEquiv
  have hn : 5 ≤ n := by
    by_contra hlt
    have hle : Nat.card (alternatingGroup (Fin n)) ≤ 12 := by
      have : n < 5 := by omega
      rw [Nat.card_eq_fintype_card]
      interval_cases n <;> decide +kernel
    omega
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h2 : 2 * Nat.card S = n.factorial := by
    rw [hcard, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  have hfac : n ^ 3 ≤ 2 * n.factorial := by
    clear h2 hcard e
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have ih' : m ^ 3 ≤ 2 * m.factorial := ih
      rw [Nat.factorial_succ]
      have h1 : (m + 1) ^ 2 ≤ m ^ 3 := by nlinarith [Nat.mul_le_mul hm hm]
      calc (m + 1) ^ 3 = (m + 1) * (m + 1) ^ 2 := by ring
        _ ≤ (m + 1) * (2 * m.factorial) := Nat.mul_le_mul_left _ (h1.trans ih')
        _ = _ := by ring
  let : MulAction S (Fin n) :=
    MulAction.compHom (Fin n) ((alternatingGroup (Fin n)).subtype.comp e.toMonoidHom)
  have hmove : ∃ (s : S) (x : Fin n), s • x ≠ x := by
    by_contra hall
    push Not at hall
    have : Subsingleton S := ⟨fun s t => by
      apply e.injective
      apply Subtype.ext
      ext x
      have hs : ((e s : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) x = x := hall s x
      have ht : ((e t : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) x = x := hall t x
      rw [hs, ht]⟩
    have := Nat.card_of_subsingleton (1 : S)
    omega
  obtain ⟨s, x, hx⟩ := hmove
  obtain ⟨H, hH, hi⟩ := small_index_of_action s x hx
  rw [Nat.card_fin] at hi
  refine ⟨H, hH, ?_⟩
  have h3 : n ^ 3 ≤ 4 * Nat.card S := by omega
  calc H.index ^ 7 ≤ n ^ 7 := Nat.pow_le_pow_left hi 7
    _ ≤ n ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ = (n ^ 3) ^ 3 := by ring
    _ ≤ (4 * Nat.card S) ^ 3 := Nat.pow_le_pow_left h3 3
    _ = 64 * Nat.card S ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

/-- The projective space of `F ^ n` has at most `2 * |F| ^ (n - 1)` points. -/
theorem card_projective_le (F : Type) [Field F] [Finite F] (n : ℕ) :
    Nat.card (ℙ F (Fin n → F)) ≤ 2 * Nat.card F ^ (n - 1) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h := Projectivization.card' F (Fin n → F)
  rw [Nat.card_fun, Nat.card_fin] at h
  generalize Nat.card (ℙ F (Fin n → F)) = P at h ⊢
  generalize Nat.card F = q at h hq ⊢
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have hr : r + 2 - 1 = r + 1 := by omega
  rw [hr] at h
  cases n with
  | zero =>
    have h0 : P * (r + 1) = 0 := by simpa using h.symm
    have hP : P = 0 := (Nat.mul_eq_zero.mp h0).resolve_right (by omega)
    simp [hP]
  | succ m =>
    rw [Nat.add_sub_cancel]
    rw [pow_succ] at h
    by_contra hlt
    push Not at hlt
    nlinarith [Nat.mul_le_mul_right (r + 1) hlt.le]

/-- An element of the projective linear group which fixes all points is trivial. -/
theorem pgl_faithful {F : Type} [Field F] {n : ℕ} (g : Matrix.ProjGenLinGroup (Fin n) F)
    (hg : ∀ x : ℙ F (Fin n → F), g • x = x) : g = 1 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
    rw [Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    obtain ⟨a, ha⟩ := (Matrix.toLin' g.val).exists_eq_smul_id_of_forall_notLinearIndependent
      fun v => by
        by_cases hv : v = 0
        · simp [hv, linearIndependent_fin2]
        · have h := hg (.mk F v hv)
          rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff'] at h
          obtain ⟨b, hb⟩ := h
          rw [LinearIndependent.pair_iff' hv]
          push Not
          exact ⟨b, hb⟩
    refine ⟨a, ?_⟩
    have h1 : g.val = LinearMap.toMatrix' (Matrix.toLin' g.val) :=
      (LinearMap.toMatrix'_toLin' _).symm
    rw [h1, ha]
    exact (LinearMap.toMatrix'_algebraMap a).symm

/-- A nontrivial projective representation gives a proper subgroup of small index. -/
theorem linear_index {S F : Type} [Group S] [Field F] [Finite F] {n : ℕ}
    (f : S →* Matrix.ProjGenLinGroup (Fin n) F) (hf : f ≠ 1) {C : ℕ}
    (hC : Nat.card F ^ (7 * (n - 1)) ≤ C * Nat.card S ^ 3) :
    ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index ^ 7 ≤ (128 * C) * Nat.card S ^ 3 := by
  let : MulAction S (ℙ F (Fin n → F)) := MulAction.compHom _ f
  have hmove : ∃ (s : S) (x : ℙ F (Fin n → F)), s • x ≠ x := by
    by_contra hall
    push Not at hall
    exact hf (MonoidHom.ext fun s => pgl_faithful (f s) (hall s))
  have : Finite (ℙ F (Fin n → F)) := (Projectivization.finite_iff_of_finite F (Fin n → F)).mpr inferInstance
  obtain ⟨s, x, hx⟩ := hmove
  obtain ⟨H, hH, hi⟩ := small_index_of_action s x hx
  refine ⟨H, hH, ?_⟩
  calc H.index ^ 7 ≤ (2 * Nat.card F ^ (n - 1)) ^ 7 :=
        Nat.pow_le_pow_left (hi.trans (card_projective_le F n)) 7
    _ = 128 * Nat.card F ^ (7 * (n - 1)) := by rw [mul_pow, ← pow_mul, mul_comm (n - 1) 7]; norm_num
    _ ≤ 128 * (C * Nat.card S ^ 3) := Nat.mul_le_mul_left _ hC
    _ = _ := by ring

/-- A Sylow normalizer in a finite nonabelian simple group is proper. -/
theorem sylow_normalizer_ne_top {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hS : ¬ IsMulCommutative S) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card S) (P : Sylow p S) :
    Subgroup.normalizer ((P : Subgroup S) : Set S) ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  intro hN
  have hPn : (P : Subgroup S).Normal := Subgroup.normalizer_eq_top_iff.mp hN
  rcases hPn.eq_bot_or_eq_top with h | h
  · exact P.ne_bot_of_dvd_card hd h
  · have hpS : IsPGroup p S := by
      have h1 : IsPGroup p (⊤ : Subgroup S) := h ▸ P.isPGroup'
      exact h1.of_equiv Subgroup.topEquiv
    have hc : Nontrivial (Subgroup.center S) := hpS.center_nontrivial
    rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with hb | ht
    · rw [hb] at hc
      exact not_subsingleton _ (inferInstance : Subsingleton (⊥ : Subgroup S))
    · exact hS ⟨⟨fun a b => by
        have ha : a ∈ Subgroup.center S := ht ▸ Subgroup.mem_top a
        exact (Subgroup.mem_center_iff.mp ha b).symm⟩⟩

/-- Odd order theorem: a finite nonabelian simple group has even order. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S → Even (Nat.card S)

/-- The small-index bound for the large finite nonabelian simple groups of even order
that are not alternating, have no small projective representation over a finite field,
and have only small Sylow normalizers. By the classification, only the families
F4, 2E6, 2F4 and E8 remain, where a maximal parabolic subgroup gives the bound. -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ IsMulCommutative S → Even (Nat.card S) → N < Nat.card S →
    (∀ n : ℕ, IsEmpty (S ≃* alternatingGroup (Fin n))) →
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ) (f : S →* Matrix.ProjGenLinGroup (Fin n) F),
      f ≠ 1 → C * Nat.card S ^ 3 < Nat.card F ^ (7 * (n - 1))) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.card S → ∀ P : Sylow p S,
      C * Nat.card S ^ 3 < (Subgroup.normalizer ((P : Subgroup S) : Set S)).index ^ 7) →
    ∃ H : Subgroup S, H ≠ ⊤ ∧ H.index ^ 7 ≤ C * Nat.card S ^ 3

theorem main : H1 → H2 → OMA.R_Green5_green_5_variants_kedlaya_R1.H1 := by
  classical
  rintro hodd ⟨C, N, hcore⟩
  let D : ℕ := 512 + 128 * C + (N + 12) ^ 4
  have hD : (0 : ℝ) < D := by
    have : 0 < D := by positivity
    exact_mod_cast this
  refine ⟨(D : ℝ) ^ ((1 : ℝ) / 7), Real.rpow_pos_of_pos hD _, ?_⟩
  intro Q _ _ hs hnc
  have hnc' : ¬ IsMulCommutative Q := fun h => hnc fun x y => h.is_comm.comm x y
  have key : ∃ H : Subgroup Q, H ≠ ⊤ ∧ H.index ^ 7 ≤ D * Nat.card Q ^ 3 := by
    have weaken {E : ℕ} (hE : E ≤ D)
        (h : ∃ H : Subgroup Q, H ≠ ⊤ ∧ H.index ^ 7 ≤ E * Nat.card Q ^ 3) :
        ∃ H : Subgroup Q, H ≠ ⊤ ∧ H.index ^ 7 ≤ D * Nat.card Q ^ 3 := by
      obtain ⟨H, h1, h2⟩ := h
      exact ⟨H, h1, h2.trans (Nat.mul_le_mul_right _ hE)⟩
    by_cases hsmall : Nat.card Q ≤ N + 12
    · refine weaken (E := (N + 12) ^ 4) (by simp only [D]; omega) ⟨⊥, bot_ne_top, ?_⟩
      rw [Subgroup.index_bot]
      calc Nat.card Q ^ 7 = Nat.card Q ^ 4 * Nat.card Q ^ 3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall 4)
    push Not at hsmall
    by_cases halt : ∃ n : ℕ, Nonempty (Q ≃* alternatingGroup (Fin n))
    · obtain ⟨n, ⟨e⟩⟩ := halt
      exact weaken (by simp only [D]; omega) (alternating_index e (by omega))
    by_cases hlin : ∃ (F : Type) (_ : Field F) (_ : Finite F) (n : ℕ)
        (f : Q →* Matrix.ProjGenLinGroup (Fin n) F), f ≠ 1 ∧
          Nat.card F ^ (7 * (n - 1)) ≤ C * Nat.card Q ^ 3
    · obtain ⟨F, _, _, n, f, hf, hle⟩ := hlin
      exact weaken (by simp only [D]; omega) (linear_index f hf hle)
    by_cases hsyl : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card Q ∧ ∃ P : Sylow p Q,
        (Subgroup.normalizer ((P : Subgroup Q) : Set Q)).index ^ 7 ≤ C * Nat.card Q ^ 3
    · obtain ⟨p, hp, hd, P, hP⟩ := hsyl
      exact weaken (by simp only [D]; omega) ⟨_, sylow_normalizer_ne_top hnc' hp hd P, hP⟩
    refine weaken (E := C) (by simp only [D]; omega)
      (hcore Q hnc' (hodd Q hnc') (by omega) ?_ ?_ ?_)
    · intro n
      exact not_nonempty_iff.mp fun h => halt ⟨n, h⟩
    · intro F _ _ n f hf
      by_contra h
      exact hlin ⟨F, _, inferInstance, n, f, hf, not_lt.mp h⟩
    · intro p hp hd P
      by_contra h
      exact hsyl ⟨p, hp, hd, P, not_lt.mp h⟩
  obtain ⟨H, hH, hi⟩ := key
  refine ⟨H, hH, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  have hiR : (H.index : ℝ) ^ 7 ≤ (D : ℝ) * (Nat.card Q : ℝ) ^ 3 := by exact_mod_cast hi
  have hx : (0 : ℝ) ≤ (Nat.card Q : ℝ) := Nat.cast_nonneg _
  calc (H.index : ℝ) = ((H.index : ℝ) ^ 7) ^ ((1 : ℝ) / 7) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
    _ ≤ ((D : ℝ) * (Nat.card Q : ℝ) ^ 3) ^ ((1 : ℝ) / 7) :=
        Real.rpow_le_rpow (by positivity) hiR (by norm_num)
    _ = (D : ℝ) ^ ((1 : ℝ) / 7) * (Nat.card Q : ℝ) ^ ((3 : ℝ) / 7) := by
        rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_natCast (Nat.card Q : ℝ) 3,
          ← Real.rpow_mul hx]
        norm_num

end OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1
