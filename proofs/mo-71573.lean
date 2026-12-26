import OMAStatements.S_mo_71573
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_71573

namespace OMA.P_mo_71573

private theorem tri (K : OrderedField) (a b : K.F) : K.lt a b ∨ a = b ∨ K.lt b a := by
  cases h : K.cmp a b
  · exact Or.inl ((K.cmp_lt a b).mp h)
  · exact Or.inr (Or.inl ((K.cmp_eq a b).mp h))
  · exact Or.inr (Or.inr ((K.cmp_gt a b).mp h))

private abbrev fieldOf (K : OrderedField) : Field K.F :=
  letI : Add K.F := ⟨K.add⟩
  letI : Mul K.F := ⟨K.mul⟩
  letI : Neg K.F := ⟨K.neg⟩
  letI : Zero K.F := ⟨K.zero⟩
  letI : One K.F := ⟨K.one⟩
  letI : DecidableEq K.F := fun a b => decidable_of_iff _ (K.cmp_eq a b)
  letI : Inv K.F := ⟨fun a => if a = 0 then 0 else K.inv a⟩
  Field.ofMinimalAxioms _ K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg a)) K.mul_assoc K.mul_comm K.one_mul
    (fun a ha => by
      change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
      exact (congrArg (K.mul a) (if_neg (show a ≠ K.zero from ha))).trans (K.mul_inv a ha))
    (by exact if_pos rfl) K.left_distrib ⟨0, 1, K.zero_ne_one⟩

private abbrev orderOf (K : OrderedField) : LinearOrder K.F :=
  letI : Preorder K.F := {
    le := fun a b => K.lt a b ∨ a = b
    lt := K.lt
    le_refl := fun a => Or.inr rfl
    le_trans := by
      rintro a b c (h | rfl) (j | rfl)
      exacts [Or.inl (K.lt_trans _ _ _ h j), Or.inl h, Or.inl j, Or.inr rfl]
    lt_iff_le_not_ge := by
      intro a b
      refine ⟨fun h => ⟨Or.inl h, ?_⟩, ?_⟩
      · rintro (j | rfl)
        exacts [K.lt_irrefl _ (K.lt_trans _ _ _ h j), K.lt_irrefl _ h]
      · rintro ⟨h | rfl, j⟩
        exacts [h, (j (Or.inr rfl)).elim] }
  linearOrderOfCompares K.cmp (fun a b => by
    cases h : K.cmp a b
    exacts [(K.cmp_lt a b).mp h, (K.cmp_eq a b).mp h, (K.cmp_gt a b).mp h])

private theorem strictOf (K : OrderedField) :
    letI := fieldOf K
    letI := orderOf K
    IsStrictOrderedRing K.F := by
  refine (letI := fieldOf K
    letI := orderOf K
    ?_)
  have h : K.lt K.zero K.one := by
    rcases tri K K.zero K.one with h | h | h
    · exact h
    · exact (K.zero_ne_one h).elim
    · have hn : (0 : K.F) < -1 := by
        have H := K.add_lt_add_left _ _ (K.neg K.one) h
        change (-1 : K.F) + 1 < -1 + 0 at H
        simpa only [neg_add_cancel, add_zero] using H
      have H := K.mul_pos _ _ hn hn
      change (0 : K.F) < -1 * -1 at H
      rw [neg_mul_neg, one_mul] at H
      exact H
  letI : ZeroLEOneClass K.F := ⟨le_of_lt h⟩
  refine (letI : IsOrderedAddMonoid K.F := {
    add_le_add_left := by
      rintro a b (h | rfl) c
      · exact Or.inl (by rw [add_comm a c, add_comm b c]; exact K.add_lt_add_left _ _ _ h)
      · exact le_rfl }
    ?_)
  exact IsStrictOrderedRing.of_mul_pos K.mul_pos

private noncomputable abbrev pack (A : Type) [Field A] [LinearOrder A] [IsStrictOrderedRing A] :
    OrderedField where
  F := A
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  lt := (· < ·)
  cmp := cmp
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv := fun _ => mul_inv_cancel₀
  lt_irrefl := lt_irrefl
  lt_trans := fun _ _ _ => lt_trans
  add_lt_add_left := fun _ _ c h => add_lt_add_right h c
  mul_pos := fun _ _ => mul_pos
  cmp_lt := cmp_eq_lt_iff
  cmp_eq := cmp_eq_eq_iff
  cmp_gt := cmp_eq_gt_iff

private theorem realBase (K : OrderedField) : IsFormallyReal K.zero K.one K.add K.neg K.mul := by
  refine (letI := fieldOf K
    letI := orderOf K
    letI := strictOf K
    ?_)
  have aux (a : K.F) (h : SumOfSquares K.zero K.add K.mul a) : 0 ≤ a := by
    induction h with
    | zero => exact le_rfl
    | add_sq s x _ ih => exact add_nonneg ih (mul_self_nonneg x)
  exact fun h => (not_le_of_gt (neg_lt_zero.mpr zero_lt_one)) (aux _ h)

private theorem realQuad (K : OrderedField) (d : K.F) (hd : (orderOf K).le K.zero d) :
    IsFormallyReal (qeZero K d) (qeOne K d) (qeAdd K d) (qeNeg K d) (qeMul K d) := by
  refine (letI := fieldOf K
    letI := orderOf K
    letI := strictOf K
    ?_)
  have aux (a : QuadExt K d) (h : SumOfSquares (qeZero K d) (qeAdd K d) (qeMul K d) a) :
      (0 : K.F) ≤ a.1 := by
    induction h with
    | zero => exact le_rfl
    | add_sq s x _ ih =>
      exact add_nonneg ih (add_nonneg (mul_self_nonneg x.1) (mul_nonneg (mul_self_nonneg x.2) hd))
  exact fun h => (not_le_of_gt (neg_lt_zero.mpr zero_lt_one)) (aux _ h)

private theorem nonrealQuad (K : OrderedField) (a : K.F) :
    let d := K.neg (K.add (K.mul a a) K.one)
    ¬ IsFormallyReal (qeZero K d) (qeOne K d) (qeAdd K d) (qeNeg K d) (qeMul K d) := by
  refine (letI := fieldOf K
    ?_)
  let d : K.F := -(a * a + 1)
  let u : QuadExt K d := (0, 1)
  let v : QuadExt K d := (a, 0)
  have h := SumOfSquares.add_sq _ v (SumOfSquares.add_sq _ u SumOfSquares.zero :
    SumOfSquares (qeZero K d) (qeAdd K d) (qeMul K d) (qeAdd K d (qeZero K d) (qeMul K d u u)))
  have he : qeAdd K d (qeAdd K d (qeZero K d) (qeMul K d u u)) (qeMul K d v v) =
      qeNeg K d (qeOne K d) := by
    apply Prod.ext
    · change 0 + (0 * 0 + 1 * 1 * d) + (a * a + 0 * 0 * d) = -(1 : K.F)
      dsimp only [d]
      ring
    · change 0 + (0 * 1 + 1 * 0) + (a * 0 + 0 * a) = -(0 : K.F)
      simp
  exact fun H => H (he ▸ h)

private theorem quad (K : OrderedField) (d : K.F) (hd : IsNonSquare K d) :
    IsQuadField K d ∧ IsQuadKAut K d (qeConj K d) ∧
    (∀ x, qeConj K d (qeConj K d x) = x) ∧ (∃ x, qeConj K d x ≠ x) ∧
    (∀ x, qeConj K d x = x ↔ x.2 = K.zero) ∧
    ∀ σ, IsQuadKAut K d σ → (∀ x, σ x = x) ∨ (∀ x, σ x = qeConj K d x) := by
  refine (letI := fieldOf K
    letI := orderOf K
    letI := strictOf K
    ?_)
  have ha : K.add = ((· + ·) : K.F → K.F → K.F) := rfl
  have hm : K.mul = ((· * ·) : K.F → K.F → K.F) := rfl
  have hn : K.neg = (Neg.neg : K.F → K.F) := rfl
  have hz : K.zero = (0 : K.F) := rfl
  have ho : K.one = (1 : K.F) := rfl
  have fixed (x : QuadExt K d) : qeConj K d x = x ↔ x.2 = K.zero := by
    rcases x with ⟨a, b⟩
    change ((a, -b) : K.F × K.F) = (a, b) ↔ b = 0
    exact ⟨fun h => CharZero.neg_eq_self_iff.mp (congrArg Prod.snd h),
      fun h => Prod.ext rfl (CharZero.neg_eq_self_iff.mpr h)⟩
  refine ⟨?_, ?_, ?_, ⟨(0, 1), fun h => one_ne_zero ((fixed _).mp h)⟩, fixed, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (solve
      | intros
        apply Prod.ext <;>
          simp only [qeAdd, qeMul, qeZero, qeOne, qeNeg, ha, hm, hn, hz, ho] <;> ring)
    · exact fun h => zero_ne_one (congrArg Prod.fst h)
    · rintro ⟨a,b⟩ h
      let n := a * a - b * b * d
      have hN : n ≠ 0 := by
        intro h0
        have H : a * a = b * b * d := sub_eq_zero.mp h0
        by_cases hb : b = 0
        · have hA : a = 0 := by simpa [hb] using H
          apply h
          subst a
          subst b
          rfl
        · apply hd (a / b)
          change a / b * (a / b) = d
          field_simp [hb]
          linear_combination H
      refine ⟨(a / n, -b / n), Prod.ext ?_ ?_⟩
      · change a * (a / n) + b * (-b / n) * d = 1
        field_simp [hN] <;> (try dsimp only [n]) <;> ring
      · change a * (-b / n) + b * (a / n) = 0
        field_simp [hN] <;> (try dsimp only [n]) <;> ring
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> apply Prod.ext <;>
      simp only [qeConj, qeOne, qeAdd, qeMul, qeEmbed, ha, hm, hn, hz, ho] <;> ring
  · rintro ⟨a,b⟩
    exact Prod.ext rfl (neg_neg b)
  · intro σ hσ
    let u : QuadExt K d := (0, 1)
    have hu : qeMul K d u u = qeEmbed K d d := by
      apply Prod.ext <;> simp [u, qeMul, qeEmbed, ha, hm, hz, ho]
    have hsu : qeMul K d (σ u) (σ u) = qeEmbed K d d := by
      rw [← hσ.2.2.1, hu, hσ.2.2.2]
    rcases hab : σ u with ⟨a, b⟩
    rw [hab] at hsu
    have h₁ : a * a + b * b * d = d := congrArg Prod.fst hsu
    have h₂ : a * b + b * a = 0 := congrArg Prod.snd hsu
    have hd0 : d ≠ 0 := fun h => hd 0 (by simpa [hm, h])
    have hb : b ≠ 0 := fun h => hd a (by simpa [hm, h] using h₁)
    have ha0 : a = 0 := by
      have H : (2 * a) * b = 0 := by linear_combination h₂
      exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hb)).resolve_left two_ne_zero
    have hb2 : b * b = 1 * 1 := by
      apply mul_right_cancel₀ hd0
      simpa [ha0] using h₁
    have form (x : QuadExt K d) : σ x = (x.1, x.2 * b) := by
      have H : x = qeAdd K d (qeEmbed K d x.1) (qeMul K d (qeEmbed K d x.2) u) := by
        apply Prod.ext <;> simp [qeAdd, qeMul, qeEmbed, ha, hm, hz, ho, u]
      conv_lhs =>
        rw [H]
        simp only [hσ.2.1, hσ.2.2.1, hσ.2.2.2, hab]
      apply Prod.ext <;> simp [qeAdd, qeMul, qeEmbed, ha, hm, hz, ha0]
    rcases mul_self_eq_mul_self_iff.mp hb2 with rfl | rfl
    · refine Or.inl ?_
      rintro ⟨x, y⟩
      simpa using form (x, y)
    · exact Or.inr (fun x => by simpa [qeConj, hn] using form x)

open HahnSeries

private theorem seriesCase (F : OrderedField) :
    ∃ (K : OrderedField) (ι : F.F → K.F) (t : K.F),
      IsOrderedFieldEmbedding F K ι ∧ IsTranscendental F K ι t ∧
      IsNonSquare K t ∧
      IsFormallyReal (qeZero K t) (qeOne K t) (qeAdd K t) (qeNeg K t) (qeMul K t) := by
  refine (letI := fieldOf F
    letI := orderOf F
    letI := strictOf F
    ?_)
  let K := pack (Lex (HahnSeries ℤ F.F))
  let ι : F.F → K.F := fun a => toLex (HahnSeries.C a)
  let t : K.F := toLex (single (-1 : ℤ) (1 : F.F))
  refine ⟨K, ι, t, ⟨map_zero (HahnSeries.C : F.F →+* _), map_one (HahnSeries.C : F.F →+* _),
    fun a b => map_add (HahnSeries.C : F.F →+* _) a b,
    fun a b => map_mul (HahnSeries.C : F.F →+* _) a b, ?_⟩, ?_, ?_, ?_⟩
  · intro a b h
    change ι a < ι b
    rw [← sub_pos, ← HahnSeries.leadingCoeff_pos_iff]
    change 0 < (HahnSeries.C b - HahnSeries.C a : HahnSeries ℤ F.F).leadingCoeff
    rw [← map_sub, C_apply, leadingCoeff_of_single]
    exact sub_pos.mpr h
  · let E (p : List F.F) : HahnSeries ℤ F.F := ofLex (polyEvalAt F K ι t p)
    have coeffStep (c : F.F) (p : List F.F) (n : ℤ) :
        (E (c :: p)).coeff n = (single 0 c).coeff n + (E p).coeff (n + 1) := by
      change (single 0 c + single (-1) 1 * E p).coeff n = _
      rw [coeff_add, coeff_single_mul, one_mul, sub_neg_eq_add]
    have vanish (p : List F.F) (n : ℤ) (hn : 0 < n) : (E p).coeff n = 0 := by
      induction p generalizing n with
      | nil => exact coeff_zero
      | cons c p ih =>
        rw [coeffStep, coeff_single_of_ne (ne_of_gt hn), ih _ (by omega), add_zero]
    intro p hp
    change E p = 0 at hp
    induction p with
    | nil => trivial
    | cons c p ih =>
      have H (n : ℤ) := congrArg (fun x : HahnSeries ℤ F.F => x.coeff n) hp
      have hc := H 0
      rw [coeffStep, coeff_single_same, vanish _ _ (by omega), add_zero, coeff_zero] at hc
      refine ⟨hc, ih ?_⟩
      ext n
      have he := H (n - 1)
      rw [coeffStep, hc, single_eq_zero, coeff_zero, zero_add, sub_add_cancel] at he
      exact he
  · change ∀ a : Lex (HahnSeries ℤ F.F),
      ofLex a * ofLex a ≠ single (-1 : ℤ) (1 : F.F)
    intro a h
    have ha : ofLex a ≠ 0 := by
      rintro ha
      rw [ha, zero_mul] at h
      exact (single_ne_zero one_ne_zero) h.symm
    have H : (ofLex a).order + (ofLex a).order = (-1 : ℤ) :=
      (order_mul ha ha).symm.trans ((congrArg HahnSeries.order h).trans (order_single one_ne_zero))
    omega
  · have ht : (0 : Lex (HahnSeries ℤ F.F)) < t := by
      rw [← HahnSeries.leadingCoeff_pos_iff]
      change 0 < (single (-1 : ℤ) (1 : F.F)).leadingCoeff
      simpa only [leadingCoeff_of_single] using (zero_lt_one : (0 : F.F) < 1)
    exact realQuad K t (Or.inl ht)

end OMA.P_mo_71573

open OMA.P_mo_71573 in
theorem OMA.solution : type_of% @OMA.S_mo_71573.main := by
  refine ⟨⟨pack ℚ⟩, realBase, quad, ?_, ?_⟩
  · intro K
    refine (letI := fieldOf K
      letI := orderOf K
      letI := strictOf K
      ?_)
    refine ⟨?_, ?_⟩
    · intro a h
      change a * a = -(1 : K.F) at h
      exact (not_le_of_gt (neg_lt_zero.mpr zero_lt_one)) (h ▸ mul_self_nonneg a)
    · have e : K.neg (K.add (K.mul K.zero K.zero) K.one) = K.neg K.one := by
        change -(0 * 0 + 1 : K.F) = -1
        simp
      exact e ▸ nonrealQuad K K.zero
  · intro F
    obtain ⟨K, ι, t, he, ht, hns, hreal⟩ := seriesCase F
    refine (letI := fieldOf K
      letI := orderOf K
      letI := strictOf K
      letI := fieldOf F
      letI := orderOf F
      letI := strictOf F
      ?_)
    refine ⟨K, ι, t, he, ht, ⟨?_, nonrealQuad K t, ?_⟩, hns, hreal, ?_, ?_, ?_⟩
    · intro a h
      change a * a = -(t * t + 1) at h
      exact (not_le_of_gt (neg_lt_zero.mpr (add_pos_of_nonneg_of_pos (mul_self_nonneg t) zero_lt_one)))
        (h ▸ mul_self_nonneg a)
    · intro x y h
      change y * y + (x * x + 1) = 0 at h
      exact (add_pos_of_nonneg_of_pos (mul_self_nonneg y)
        (add_pos_of_nonneg_of_pos (mul_self_nonneg x) zero_lt_one)).ne' h
    · intro x hx y h
      change y * y = x at h
      exact (not_le_of_gt hx) (h ▸ mul_self_nonneg y)
    · intro y
      change y * y = 0 ↔ y = 0
      simp
    · intro s hs
      change s ≠ -s ∧ ∀ y : F.F, y * y = s * s ↔ y = s ∨ y = -s
      exact ⟨fun h => (ne_of_gt hs) (CharZero.eq_neg_self_iff.mp h), fun _ => mul_self_eq_mul_self_iff⟩
