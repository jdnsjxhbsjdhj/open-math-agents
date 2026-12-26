import OMAStatements.S_mo_325225

open OMA.S_mo_325225

namespace W

noncomputable def f (n : ℕ) (p : Fin n × unitInterval) : Circle :=
  Circle.exp (2 * Real.pi * (((p.1.val : ℝ) + p.2) / n))

lemma f_eq_iff (n : ℕ) (hn : 0 < n) (p q : Fin n × unitInterval) :
    f n p = f n q ↔ ∃ m : ℤ, (p.1.val : ℝ) + p.2 = q.1.val + q.2 + m * n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  unfold f
  rw [Circle.exp_eq_exp]
  refine exists_congr fun m => ?_
  constructor
  · intro h
    have : ((p.1.val : ℝ) + p.2) / n = ((q.1.val : ℝ) + q.2) / n + m := by
      apply mul_left_cancel₀ hp
      rw [h]; ring
    field_simp at this
    linarith
  · intro h
    rw [h]
    field_simp

lemma glue_f (n : ℕ) (hn : 0 < n) (p q : Fin n × unitInterval) (h : Glue n p q) : f n p = f n q := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [f_eq_iff n hn]
  have hlt := p.1.isLt
  rcases Nat.lt_or_ge (p.1.val + 1) n with hc | hc
  · refine ⟨0, ?_⟩
    rw [Nat.mod_eq_of_lt hc] at h3
    rw [h1, h2, h3]; push_cast; ring
  · have e : p.1.val + 1 = n := by omega
    rw [e, Nat.mod_self] at h3
    refine ⟨1, ?_⟩
    rw [h1, h2, h3]
    have : (p.1.val : ℝ) + 1 = n := by exact_mod_cast e
    push_cast; linarith

lemma key (n : ℕ) (hn : 0 < n) (p q : Fin n × unitInterval) (m : ℤ)
    (h : (p.1.val : ℝ) + p.2 = q.1.val + q.2 + m * n) (hm : 0 ≤ m) :
    Quot.mk (Glue n) p = Quot.mk (Glue n) q := by
  obtain ⟨k, t⟩ := p
  obtain ⟨j, s⟩ := q
  simp only at h
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hs0 := s.2.1
  have hs1 := s.2.2
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : m ≤ 1 := by
    by_contra hc
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show (2:ℤ) ≤ m by omega)
    have := mul_le_mul_of_nonneg_right h2 hnR.le
    linarith
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · simp only [Int.cast_zero, zero_mul, add_zero] at h
    rcases lt_trichotomy k.val j.val with hkj | hkj | hkj
    · have h1 : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hkj
      have e : (j.val : ℝ) = k.val + 1 := by linarith
      have e' : j.val = k.val + 1 := by exact_mod_cast e
      refine Quot.sound ⟨by simp only; linarith, by simp only; linarith, ?_⟩
      simp only
      rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      exact e'
    · have : k = j := Fin.ext hkj
      subst this
      have : t = s := Subtype.ext (by linarith)
      rw [this]
    · have h1 : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hkj
      have e : (k.val : ℝ) = j.val + 1 := by linarith
      have e' : k.val = j.val + 1 := by exact_mod_cast e
      symm
      refine Quot.sound ⟨by simp only; linarith, by simp only; linarith, ?_⟩
      simp only
      rw [Nat.mod_eq_of_lt (by have := k.isLt; omega)]
      exact e'
  · simp only [Int.cast_one, one_mul] at h
    have e1 : (t : ℝ) = 1 := by linarith
    have e2 : (s : ℝ) = 0 := by linarith
    have e3 : (j.val : ℝ) = 0 := by linarith
    have e4 : (k.val : ℝ) + 1 = n := by linarith
    have e3' : j.val = 0 := by exact_mod_cast e3
    have e4' : k.val + 1 = n := by exact_mod_cast e4
    refine Quot.sound ⟨e1, e2, ?_⟩
    simp only
    rw [e4', Nat.mod_self, e3']

lemma homeo (n : ℕ) (hn : 0 < n) : Nonempty (Realization n ≃ₜ Circle) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let g : Quot (Glue n) → Circle := Quot.lift (f n) (glue_f n hn)
  have gc : Continuous g := by
    refine continuous_quot_lift _ ?_
    unfold f
    refine Circle.exp.continuous.comp (continuous_const.mul (Continuous.div_const ?_ _))
    exact ((continuous_of_discreteTopology (f := fun k : Fin n => (k.val : ℝ))).comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  have gi : Function.Injective g := by
    intro a b
    induction a using Quot.ind with
    | mk p =>
      induction b using Quot.ind with
      | mk q =>
        intro h
        obtain ⟨m, hm⟩ := (f_eq_iff n hn p q).1 h
        rcases le_total 0 m with h0 | h0
        · exact key n hn p q m hm h0
        · refine (key n hn q p (-m) ?_ (by omega)).symm
          push_cast; linarith
  have gs : Function.Surjective g := by
    intro z
    obtain ⟨x, hx⟩ : ∃ x, Circle.exp x = z := ⟨Complex.arg z, Circle.exp_arg z⟩
    have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
    set u := Int.fract (x / (2 * Real.pi)) with hu
    have u0 : 0 ≤ u := Int.fract_nonneg _
    have u1 : u < 1 := Int.fract_lt_one _
    set y := u * n with hy
    have y0 : 0 ≤ y := mul_nonneg u0 hnR.le
    have yn : y < n := by
      have := mul_lt_mul_of_pos_right u1 hnR
      linarith
    have kl : ⌊y⌋₊ < n := (Nat.floor_lt y0).2 yn
    have t0 : 0 ≤ y - ⌊y⌋₊ := sub_nonneg.2 (Nat.floor_le y0)
    have t1 : y - ⌊y⌋₊ ≤ 1 := by
      have := Nat.lt_floor_add_one y
      linarith
    refine ⟨Quot.mk _ (⟨⌊y⌋₊, kl⟩, ⟨y - ⌊y⌋₊, t0, t1⟩), ?_⟩
    show f n _ = z
    rw [← hx]
    unfold f
    rw [Circle.exp_eq_exp]
    refine ⟨-⌊x / (2 * Real.pi)⌋, ?_⟩
    simp only
    have e : ((⌊y⌋₊ : ℝ) + (y - ⌊y⌋₊)) / n = u := by
      rw [hy]; field_simp; ring
    rw [e, hu, Int.fract]
    push_cast
    field_simp
    ring
  have : CompactSpace (Realization n) := (Quot.compactSpace : CompactSpace (Quot (Glue n)))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨gi, gs⟩) gc⟩

lemma parity (n m : ℕ) (h : Relation.EqvGen Move n m) : n % 2 = m % 2 := by
  induction h with
  | rel a b h => obtain ⟨_, _, k, h1, h3, e⟩ := h; omega
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

lemma chain (n : ℕ) (hn : 3 ≤ n) (j : ℕ) : Relation.EqvGen Move n (n + 2 * j) := by
  induction j with
  | zero => exact Relation.EqvGen.refl _
  | succ j ih =>
    refine ih.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨by omega, by omega, 1, le_rfl, by omega, by omega⟩)

end W

theorem OMA.solution : type_of% @OMA.S_mo_325225.main := by
  refine ⟨?_, fun n hn => W.homeo n (by omega), ?_, ?_⟩
  · intro n hn a b h
    have h2 : (2 : ZMod n) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd two_pos h'
      omega
    have ha : a ∈ ends n b := by rw [← h]; simp [ends]
    have hb : b ∈ ends n a := by rw [h]; simp [ends]
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha
    · exact ha
    · rcases hb with hb | hb
      · exact hb.symm
      · exact absurd (by linear_combination (-1 : ZMod n) * ha - hb) h2
  · rintro n m ⟨e⟩
    simpa using Fintype.card_congr e.toEquiv
  · intro n m hn hm
    refine ⟨W.parity n m, fun h => ?_⟩
    rcases le_total n m with c | c
    · have e : m = n + 2 * ((m - n) / 2) := by omega
      rw [e]; exact W.chain n hn _
    · have e : n = m + 2 * ((n - m) / 2) := by omega
      rw [e]; exact (W.chain m hm _).symm _ _
