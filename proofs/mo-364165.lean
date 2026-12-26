import OMAStatements.S_mo_364165
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_364165

variable {k : Type} [Field k]

lemma form_one : (form (1 : kˣ) : GW k) = 1 := by
  unfold form
  rw [map_one]
  exact map_one (Ideal.Quotient.mk (Ideal.span (relations k)))

lemma form_sq (a b : kˣ) : (form (a * b ^ 2) : GW k) = form a :=
  (Ideal.Quotient.eq).2 (Ideal.subset_span (Or.inl (Or.inl ⟨a, b, rfl⟩)))

lemma form_add (a b c : kˣ) (h : (c : k) = a + b) :
    (form a + form b : GW k) = form c + form (c * a * b) :=
  (Ideal.Quotient.eq).2 (Ideal.subset_span (Or.inr ⟨a, b, c, h, rfl⟩))

lemma form_of_sq (a : kˣ) (h : IsSquare a) : (form a : GW k) = 1 := by
  obtain ⟨b, rfl⟩ := h
  have := form_sq (1 : kˣ) b
  rw [form_one, one_mul, pow_two] at this
  exact this

lemma isSquare_units (a : kˣ) : IsSquare a ↔ IsSquare (a : k) := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, by simp⟩
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact a.ne_zero (by simpa using hb)
    exact ⟨Units.mk0 b hb0, Units.ext (by simpa using hb)⟩

lemma exists_lift {R : Type} [CommRing R] (χ : kˣ →* R) (h1 : ∀ b, χ b ^ 2 = 1)
    (h2 : ∀ a, χ a + χ (-a) = χ 1 + χ (-1))
    (h3 : ∀ a b c : kˣ, (c : k) = a + b → χ a + χ b = χ c + χ (c * a * b)) :
    ∃ f : GW k →+* R, ∀ a, f (form a) = χ a := by
  let g : MonoidAlgebra ℤ kˣ →+* R := (MonoidAlgebra.lift ℤ R kˣ χ).toRingHom
  have hg : ∀ a, g (MonoidAlgebra.of ℤ kˣ a) = χ a := fun a =>
    MonoidAlgebra.lift_of (R := ℤ) χ a
  have hk : Ideal.span (relations k) ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    rintro x ((⟨a, b, rfl⟩ | ⟨a, rfl⟩) | ⟨a, b, c, h, rfl⟩)
    · change g _ = 0
      rw [map_sub, hg, hg, map_mul, map_pow, h1, mul_one, sub_self]
    · change g _ = 0
      rw [map_sub, map_add, map_add, hg, hg, hg, hg, h2, sub_self]
    · change g _ = 0
      rw [map_sub, map_add, map_add, hg, hg, hg, hg, h3 a b c h, sub_self]
  exact ⟨Ideal.Quotient.lift _ g (fun a ha => hk ha), fun a => hg a⟩

lemma exists_rep (u : GW k) (hu : ∀ a : kˣ, (form a : GW k) = 1 ∨ (form a : GW k) = u)
    (x : GW k) : ∃ m n : ℤ, x = m + n * u := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span (relations k)) x
  let q : MonoidAlgebra ℤ kˣ →+* GW k := Ideal.Quotient.mk (Ideal.span (relations k))
  change ∃ m n : ℤ, q y = m + n * u
  refine MonoidAlgebra.induction_on (motive := fun y => ∃ m n : ℤ, q y = m + n * u) y ?_ ?_ ?_
  · intro a
    rcases hu a with h | h
    · exact ⟨1, 0, by rw [Int.cast_one, Int.cast_zero, zero_mul, add_zero]; exact h⟩
    · exact ⟨0, 1, by rw [Int.cast_one, Int.cast_zero, one_mul, zero_add]; exact h⟩
  · rintro x y ⟨m, n, h⟩ ⟨m', n', h'⟩
    exact ⟨m + m', n + n', by rw [map_add, h, h']; push_cast; ring⟩
  · rintro r x ⟨m, n, h⟩
    exact ⟨r * m, r * n, by rw [map_zsmul, h, zsmul_eq_mul]; push_cast; ring⟩

lemma part1 (hs : ∀ a : kˣ, IsSquare a) : ∃ e : GW k ≃+* ℤ, ∀ a : kˣ, e (form a) = 1 := by
  obtain ⟨f, hf⟩ := exists_lift (k := k) (1 : kˣ →* ℤ) (by simp) (by simp) (by simp)
  refine ⟨RingEquiv.ofBijective f ⟨?_, fun n => ⟨n, by simp⟩⟩, fun a => hf a⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨m, n, rfl⟩ := exists_rep 1 (fun a => Or.inl (form_of_sq a (hs a))) x
  simp only [map_add, map_mul, map_intCast, map_one, mul_one, Int.cast_id] at hx
  rw [mul_one, ← Int.cast_add, hx, Int.cast_zero]

lemma part2 [LinearOrder k] [IsStrictOrderedRing k] (hs : ∀ a : k, 0 < a → IsSquare a) :
    ∃ f : GW k →+* ℤ × ℤ, Function.Injective f ∧
      (∀ a : kˣ, (0 < (a : k) → f (form a) = (1, 1)) ∧ ((a : k) < 0 → f (form a) = (1, -1))) ∧
      ∀ x : ℤ × ℤ, x ∈ Set.range f ↔ ∃ n : ℤ, x.2 = x.1 + 2 * n := by
  let s : kˣ → ℤ := fun a => if 0 < (a : k) then 1 else -1
  have sp : ∀ a : kˣ, 0 < (a : k) → s a = 1 := fun a h => if_pos h
  have sn : ∀ a : kˣ, (a : k) < 0 → s a = -1 := fun a h => if_neg h.not_gt
  have tri : ∀ a : kˣ, 0 < (a : k) ∨ (a : k) < 0 := fun a => (lt_or_gt_of_ne a.ne_zero).symm
  have s1 : s 1 = 1 := sp 1 (by simp)
  have sm : ∀ a b, s (a * b) = s a * s b := by
    intro a b
    rcases tri a with ha | ha <;> rcases tri b with hb | hb
    · rw [sp a ha, sp b hb, sp _ (by simpa using mul_pos ha hb)]; rfl
    · rw [sp a ha, sn b hb, sn _ (by simpa using mul_neg_of_pos_of_neg ha hb)]; rfl
    · rw [sn a ha, sp b hb, sn _ (by simpa using mul_neg_of_neg_of_pos ha hb)]; rfl
    · rw [sn a ha, sn b hb, sp _ (by simpa using mul_pos_of_neg_of_neg ha hb)]; rfl
  have sneg : s (-1) = -1 := sn _ (by simp)
  have sq : ∀ a, s a = 1 ∨ s a = -1 := fun a => (tri a).imp (sp a) (sn a)
  let χ : kˣ →* ℤ × ℤ :=
    { toFun := fun a => (1, s a)
      map_one' := by rw [s1]; rfl
      map_mul' := fun a b => by rw [sm]; rfl }
  have hχ : ∀ a, χ a = (1, s a) := fun _ => rfl
  obtain ⟨f, hf⟩ := exists_lift χ
    (by intro b; rw [hχ]; rcases sq b with h | h <;> rw [h] <;> rfl)
    (by
      intro a
      rw [hχ, hχ, hχ, hχ, ← neg_one_mul a, sm, sneg, s1]
      rcases sq a with h | h <;> rw [h] <;> rfl)
    (by
      intro a b c h
      rw [hχ, hχ, hχ, hχ, sm, sm]
      rcases tri a with ha | ha <;> rcases tri b with hb | hb
      · rw [sp a ha, sp b hb, sp c (by rw [h]; exact add_pos ha hb)]; rfl
      · rw [sp a ha, sn b hb]; rcases sq c with h | h <;> rw [h] <;> rfl
      · rw [sn a ha, sp b hb]; rcases sq c with h | h <;> rw [h] <;> rfl
      · rw [sn a ha, sn b hb, sn c (by rw [h]; exact add_neg ha hb)]; rfl)
  have hu : ∀ a : kˣ, (form a : GW k) = 1 ∨ (form a : GW k) = form (-1) := by
    intro a
    rcases tri a with ha | ha
    · exact Or.inl (form_of_sq a ((isSquare_units a).2 (hs _ ha)))
    · right
      obtain ⟨b, hb⟩ := (isSquare_units (-a)).2 (hs _ (by simpa using ha))
      have : a = -1 * b ^ 2 := by rw [pow_two, ← hb]; simp
      rw [this, form_sq]
  have hv : ∀ m n : ℤ, f ((m : GW k) + (n : GW k) * form (-1)) = (m + n, m - n) := by
    intro m n
    rw [map_add, map_mul, map_intCast, map_intCast, hf, hχ, sneg]
    ext <;> simp [sub_eq_add_neg]
  refine ⟨f, ?_, fun a => ⟨fun h => by rw [hf, hχ, sp a h], fun h => by rw [hf, hχ, sn a h]⟩, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨m, n, rfl⟩ := exists_rep _ hu x
    rw [hv, Prod.mk_eq_zero] at hx
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp
  · rintro ⟨p, q⟩
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨m, n, rfl⟩ := exists_rep _ hu x
      rw [hv, Prod.mk.injEq] at hx
      exact ⟨-n, by dsimp only; omega⟩
    · rintro ⟨n, hn⟩
      dsimp only at hn
      exact ⟨((p + n : ℤ) : GW k) + ((-n : ℤ) : GW k) * form (-1), by
        rw [hv, Prod.mk.injEq]; omega⟩

lemma part3 [Finite k] (h2 : ringChar k ≠ 2) :
    ∃ f : GW k →+* ℤ × ZMod 4, Function.Injective f ∧
      (∀ a : kˣ, (IsSquare a → f (form a) = (1, 1)) ∧ (¬ IsSquare a → f (form a) = (1, -1))) ∧
      ∀ x : ℤ × ZMod 4, x ∈ Set.range f ↔ ∃ n : ZMod 4, x.2 = x.1 + 2 * n := by
  classical
  haveI := Fintype.ofFinite k
  let s : kˣ → ZMod 4 := fun a => ((quadraticChar k (a : k) : ℤ) : ZMod 4)
  have sp : ∀ a : kˣ, IsSquare a → s a = 1 := fun a h => by
    have := (quadraticChar_one_iff_isSquare a.ne_zero).2 ((isSquare_units a).1 h)
    simp only [s, this]; rfl
  have sn : ∀ a : kˣ, ¬ IsSquare a → s a = -1 := fun a h => by
    have := (quadraticChar_neg_one_iff_not_isSquare (a := (a : k))).2
      (fun h' => h ((isSquare_units a).2 h'))
    simp only [s, this]; rfl
  have s1 : s 1 = 1 := sp 1 ⟨1, by simp⟩
  have sm : ∀ a b, s (a * b) = s a * s b := by
    intro a b
    simp only [s, Units.val_mul, map_mul, Int.cast_mul]
  have sq : ∀ a, s a = 1 ∨ s a = -1 := fun a => (em (IsSquare a)).imp (sp a) (sn a)
  let χ : kˣ →* ℤ × ZMod 4 :=
    { toFun := fun a => (1, s a)
      map_one' := by rw [s1]; rfl
      map_mul' := fun a b => by rw [sm]; rfl }
  have hχ : ∀ a, χ a = (1, s a) := fun _ => rfl
  obtain ⟨f, hf⟩ := exists_lift χ
    (by intro b; rw [hχ]; rcases sq b with h | h <;> rw [h] <;> rfl)
    (by
      intro a
      rw [hχ, hχ, hχ, hχ, ← neg_one_mul a, sm, s1]
      rcases sq a with h | h <;> rcases sq (-1) with h' | h' <;> rw [h, h'] <;> rfl)
    (by
      intro a b c _
      rw [hχ, hχ, hχ, hχ, sm, sm]
      rcases sq a with h | h <;> rcases sq b with h' | h' <;> rcases sq c with h'' | h'' <;>
        rw [h, h', h''] <;> rfl)
  obtain ⟨e0, he0⟩ := FiniteField.exists_nonsquare h2
  have he0' : e0 ≠ 0 := by rintro rfl; exact he0 ⟨0, by simp⟩
  obtain ⟨e, rfl⟩ : ∃ e : kˣ, (e : k) = e0 := ⟨Units.mk0 e0 he0', rfl⟩
  have he : ¬ IsSquare e := fun h => he0 ((isSquare_units e).1 h)
  have hu : ∀ a : kˣ, (form a : GW k) = 1 ∨ (form a : GW k) = form e := by
    intro a
    by_cases ha : IsSquare a
    · exact Or.inl (form_of_sq a ha)
    · right
      have h : IsSquare (a * e⁻¹) := by
        by_contra hc
        have h1 := sm (a * e⁻¹) e
        rw [inv_mul_cancel_right, sn a ha, sn _ hc, sn e he] at h1
        exact absurd h1 (by decide)
      obtain ⟨b, hb⟩ := h
      have : a = e * b ^ 2 := by rw [pow_two, ← hb]; simp
      rw [this, form_sq]
  have htwo : (2 : GW k) = 2 * form e := by
    obtain ⟨x, y, hxy⟩ : ∃ x y : k, x ^ 2 + y ^ 2 = e := by
      obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic (R := k)
        (f := Polynomial.X ^ 2) (g := Polynomial.X ^ 2 - Polynomial.C (e : k))
        (Polynomial.degree_X_pow 2) (Polynomial.degree_X_pow_sub_C (by norm_num) _)
        (FiniteField.odd_card_of_char_ne_two h2)
      refine ⟨x, y, ?_⟩
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_C] at h
      linear_combination h
    have hx : x ≠ 0 := by
      rintro rfl
      exact he0 ⟨y, by rw [← hxy]; ring⟩
    have hy : y ≠ 0 := by
      rintro rfl
      exact he0 ⟨x, by rw [← hxy]; ring⟩
    have h := form_add (Units.mk0 x hx ^ 2) (Units.mk0 y hy ^ 2) e (by simp [hxy])
    rw [form_sq, form_sq, form_of_sq _ ⟨_, pow_two _⟩, form_of_sq _ ⟨_, pow_two _⟩] at h
    rw [two_mul, ← h]; norm_num
  have hv : ∀ m n : ℤ, f ((m : GW k) + (n : GW k) * form e) = (m + n, (m : ZMod 4) - n) := by
    intro m n
    rw [map_add, map_mul, map_intCast, map_intCast, hf, hχ, sn e he]
    ext <;> simp [sub_eq_add_neg]
  refine ⟨f, ?_, fun a => ⟨fun h => by rw [hf, hχ, sp a h], fun h => by rw [hf, hχ, sn a h]⟩, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨m, n, rfl⟩ := exists_rep _ hu x
    rw [hv, Prod.mk_eq_zero] at hx
    obtain ⟨h, h'⟩ := hx
    rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by push_cast at h'; omega⟩
    obtain rfl : n = -(2 * t) := by omega
    push_cast
    linear_combination (t : GW k) * htwo
  · rintro ⟨p, q⟩
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨m, n, rfl⟩ := exists_rep _ hu x
      rw [hv, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨-n, by push_cast; ring⟩
    · rintro ⟨n, hn⟩
      dsimp only at hn
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective n
      refine ⟨((p + n : ℤ) : GW k) + ((-n : ℤ) : GW k) * form e, ?_⟩
      rw [hv, Prod.mk.injEq]
      refine ⟨by ring, ?_⟩
      rw [hn]; push_cast; ring

lemma part4 (f : GW k →+* ℤ × ZMod 4) (hf : Function.Injective f)
    (hr : ∀ x : ℤ × ZMod 4, x ∈ Set.range f ↔ ∃ n : ZMod 4, x.2 = x.1 + 2 * n) :
    Nonempty (GW k ≃+ ℤ × ZMod 2) := by
  let d : ZMod 2 →+ ZMod 4 :=
    { toFun := fun n => 2 * (n.val : ZMod 4)
      map_zero' := by decide
      map_add' := by decide }
  let h : ℤ × ZMod 2 →+ ℤ × ZMod 4 :=
    { toFun := fun x => (x.1, (x.1 : ZMod 4) + d x.2)
      map_zero' := by simp
      map_add' := fun x y => by
        ext
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add, map_add, Int.cast_add]; ring }
  have hd : ∀ a b, d a = d b → a = b := by decide
  have hd' : ∀ n : ZMod 4, ∃ m, d m = 2 * n := by decide
  have hh : Function.Injective h := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    have hab' := Prod.mk.inj hab
    obtain ⟨h1, h2⟩ := hab'
    dsimp only at h1 h2
    subst h1
    rw [hd _ _ (add_left_cancel h2)]
  have heq : f.toAddMonoidHom.range = h.range := by
    ext x
    refine (hr x).trans ?_
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨m, hm⟩ := hd' n
      refine ⟨(x.1, m), ?_⟩
      change (x.1, (x.1 : ZMod 4) + d m) = x
      rw [hm, ← hn]
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
  exact ⟨(AddMonoidHom.ofInjective (f := f.toAddMonoidHom) hf).trans
    ((AddEquiv.addSubgroupCongr heq).trans (AddMonoidHom.ofInjective hh).symm)⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_364165.main := by
  refine ⟨fun k _ hs => OMA_Helpers.part1 hs, fun k _ _ _ hs => OMA_Helpers.part2 hs,
    fun k _ _ h2 => ?_⟩
  have h := OMA_Helpers.part3 (k := k) h2
  refine ⟨h, ?_⟩
  obtain ⟨f, hf, _, hr⟩ := h
  exact OMA_Helpers.part4 f hf hr
