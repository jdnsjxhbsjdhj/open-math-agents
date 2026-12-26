import OMAStatements.S_mo_429716

open OMA.S_mo_429716

namespace OMA.P429716

theorem ev_lt {a b a' b' : ℚ} (h : a < a') : ∃ N : ℕ, ∀ m : ℕ, m ≥ N → a * m + b < a' * m + b' := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - b') / (a' - a))
  refine ⟨N, fun m hm => ?_⟩
  have h1 : (N : ℚ) ≤ m := by exact_mod_cast hm
  have h2 : 0 < a' - a := by linarith
  have h3 : (b - b') / (a' - a) < m := lt_of_lt_of_le hN h1
  rw [div_lt_iff₀ h2] at h3
  linarith

theorem ev_le_iff (a b a' b' : ℚ) :
    (∃ N : ℕ, ∀ m : ℕ, m ≥ N → a * m + b ≤ a' * m + b') ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  constructor
  · rintro ⟨N, hN⟩
    rcases lt_trichotomy a a' with h | h | h
    · exact .inl h
    · right; refine ⟨h, ?_⟩
      have := hN N le_rfl
      rw [h] at this; linarith
    · obtain ⟨N', h'⟩ := ev_lt (b := b') (b' := b) h
      have h1 := hN (max N N') (le_max_left _ _)
      have h2 := h' (max N N') (le_max_right _ _)
      linarith
  · rintro (h | ⟨rfl, h⟩)
    · obtain ⟨N, hN⟩ := ev_lt (b := b) (b' := b') h
      exact ⟨N, fun m hm => (hN m hm).le⟩
    · exact ⟨0, fun m _ => by linarith⟩

theorem ev_lt_iff (a b a' b' : ℚ) :
    (∃ N : ℕ, ∀ m : ℕ, m ≥ N → a * m + b < a' * m + b') ↔ a < a' ∨ (a = a' ∧ b < b') := by
  constructor
  · rintro ⟨N, hN⟩
    rcases (ev_le_iff a b a' b').1 ⟨N, fun m hm => (hN m hm).le⟩ with h | ⟨h, _⟩
    · exact .inl h
    · right; refine ⟨h, ?_⟩
      have := hN N le_rfl
      rw [h] at this; linarith
  · rintro (h | ⟨rfl, h⟩)
    · exact ev_lt h
    · exact ⟨0, fun m _ => by linarith⟩

theorem red_curve (k g : ℕ) (F : Inv) (hF : 0 < F.r) (m : ℕ) :
    hilbCurve k g F m / F.r = (k * m + 1 - g) + (F.d : ℚ) / F.r := by
  have : (F.r : ℚ) ≠ 0 := by positivity
  unfold hilbCurve; field_simp

theorem red_surface (h c : ℚ) (F : Inv) (hF : 0 < F.r) (m : ℕ) :
    hilbSurface h c F m / F.r = (h * m ^ 2 / 2 + c * m) + ((F.d : ℚ) / F.r * m + (F.χ : ℚ) / F.r) := by
  have : (F.r : ℚ) ≠ 0 := by positivity
  unfold hilbSurface; field_simp; ring

theorem gss_iff (h c : ℚ) (F E : Inv) (hF : 0 < F.r) (hE : 0 < E.r) :
    (∃ N : ℕ, ∀ m ≥ N, hilbSurface h c F m / F.r ≤ hilbSurface h c E m / E.r) ↔
      (F.d : ℚ) / F.r < E.d / E.r ∨ ((F.d : ℚ) / F.r = E.d / E.r ∧ (F.χ : ℚ) / F.r ≤ E.χ / E.r) := by
  simp only [red_surface h c F hF, red_surface h c E hE, add_le_add_iff_left]
  exact ev_le_iff _ _ _ _

theorem gs_iff (h c : ℚ) (F E : Inv) (hF : 0 < F.r) (hE : 0 < E.r) :
    (∃ N : ℕ, ∀ m ≥ N, hilbSurface h c F m / F.r < hilbSurface h c E m / E.r) ↔
      (F.d : ℚ) / F.r < E.d / E.r ∨ ((F.d : ℚ) / F.r = E.d / E.r ∧ (F.χ : ℚ) / F.r < E.χ / E.r) := by
  simp only [red_surface h c F hF, red_surface h c E hE, add_lt_add_iff_left]
  exact ev_lt_iff _ _ _ _

theorem curve (k g : ℕ) (S : Set Inv) (E : Inv) (hS : Smaller S E) :
    (GiesekerSS (hilbCurve k g) S E ↔ SlopeSS S E) ∧ (GiesekerS (hilbCurve k g) S E ↔ SlopeS S E) := by
  constructor
  · refine forall₂_congr fun F hF => ?_
    have h1 := (hS F hF).1
    have h2 := h1.trans (hS F hF).2
    simp only [red_curve k g F h1, red_curve k g E h2, add_le_add_iff_left]
    exact ⟨fun ⟨N, hN⟩ => hN N le_rfl, fun h => ⟨0, fun _ _ => h⟩⟩
  · refine forall₂_congr fun F hF => ?_
    have h1 := (hS F hF).1
    have h2 := h1.trans (hS F hF).2
    simp only [red_curve k g F h1, red_curve k g E h2, add_lt_add_iff_left]
    exact ⟨fun ⟨N, hN⟩ => hN N le_rfl, fun h => ⟨0, fun _ _ => h⟩⟩

theorem surface (h c : ℚ) (S : Set Inv) (E : Inv) (hS : Smaller S E) :
      (SlopeS S E → GiesekerS (hilbSurface h c) S E) ∧
      (GiesekerS (hilbSurface h c) S E → GiesekerSS (hilbSurface h c) S E) ∧
      (GiesekerSS (hilbSurface h c) S E → SlopeSS S E) := by
  refine ⟨fun H F hF => ?_, fun H F hF => ?_, fun H F hF => ?_⟩
  · exact (gs_iff h c F E (hS F hF).1 ((hS F hF).1.trans (hS F hF).2)).2 (.inl (H F hF))
  · obtain ⟨N, hN⟩ := H F hF
    exact ⟨N, fun m hm => (hN m hm).le⟩
  · rcases (gss_iff h c F E (hS F hF).1 ((hS F hF).1.trans (hS F hF).2)).1 (H F hF) with h | h
    · exact h.le
    · exact h.1.le

theorem strict (h c : ℚ) : (∃ S E, Smaller S E ∧ GiesekerS (hilbSurface h c) S E ∧ ¬ SlopeS S E) ∧
      (∃ S E, Smaller S E ∧ GiesekerSS (hilbSurface h c) S E ∧ ¬ GiesekerS (hilbSurface h c) S E) ∧
      (∃ S E, Smaller S E ∧ SlopeSS S E ∧ ¬ GiesekerSS (hilbSurface h c) S E) := by
  have sm : ∀ x y : ℤ, Smaller {⟨1, 0, x⟩} ⟨2, 0, y⟩ := by
    intro x y F hF
    rw [Set.mem_singleton_iff] at hF
    subst hF
    exact ⟨one_pos, one_lt_two⟩
  refine ⟨⟨{⟨1, 0, 0⟩}, ⟨2, 0, 1⟩, sm _ _, ?_, ?_⟩, ⟨{⟨1, 0, 0⟩}, ⟨2, 0, 0⟩, sm _ _, ?_, ?_⟩,
    ⟨{⟨1, 0, 1⟩}, ⟨2, 0, 1⟩, sm _ _, ?_, ?_⟩⟩
  · intro F hF
    rw [Set.mem_singleton_iff] at hF
    subst hF
    exact (gs_iff h c _ _ (by norm_num) (by norm_num)).2 (by norm_num)
  · intro H
    have := H _ rfl
    norm_num at this
  · intro F hF
    rw [Set.mem_singleton_iff] at hF
    subst hF
    exact (gss_iff h c _ _ (by norm_num) (by norm_num)).2 (by norm_num)
  · intro H
    have := (gs_iff h c _ _ (by norm_num) (by norm_num)).1 (H _ rfl)
    norm_num at this
  · intro F hF
    rw [Set.mem_singleton_iff] at hF
    subst hF
    norm_num
  · intro H
    have := (gss_iff h c _ _ (by norm_num) (by norm_num)).1 (H _ rfl)
    norm_num at this

theorem cross {a b : ℤ} {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (h : (a : ℚ) / r = b / s) : a * s = b * r := by
  have h1 : (r : ℚ) ≠ 0 := by positivity
  have h2 : (s : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2] at h
  exact_mod_cast h

theorem no_dvd {r s : ℕ} (hr : 0 < r) (h : r < s) (hd : (s : ℤ) ∣ r) : False := by
  have := Nat.le_of_dvd hr (Int.natCast_dvd_natCast.1 hd)
  omega

theorem coprime (h c : ℚ) (S : Set Inv) (E : Inv) (hS : Smaller S E) :
      (Int.gcd E.r E.d = 1 → SlopeSS S E → SlopeS S E) ∧
      (Int.gcd (Int.gcd E.r E.d) E.χ = 1 → GiesekerSS (hilbSurface h c) S E → GiesekerS (hilbSurface h c) S E) := by
  constructor
  · intro hg H F hF
    obtain ⟨h1, h2⟩ := hS F hF
    refine lt_of_le_of_ne (H F hF) fun e => ?_
    have e1 := cross h1 (h1.trans h2) e
    refine no_dvd h1 h2 ?_
    have : (E.r : ℤ) ∣ E.d * F.r := ⟨F.d, by rw [← e1]; ring⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this hg
  · intro hg H F hF
    obtain ⟨h1, h2⟩ := hS F hF
    refine (gs_iff h c F E h1 (h1.trans h2)).2 ?_
    rcases (gss_iff h c F E h1 (h1.trans h2)).1 (H F hF) with h3 | ⟨h3, h4⟩
    · exact .inl h3
    · refine .inr ⟨h3, lt_of_le_of_ne h4 fun e => ?_⟩
      have e1 := cross h1 (h1.trans h2) h3
      have e2 := cross h1 (h1.trans h2) e
      refine no_dvd h1 h2 ?_
      have b1 := Int.gcd_eq_gcd_ab (E.r : ℤ) E.d
      have b2 := Int.gcd_eq_gcd_ab (Int.gcd E.r E.d : ℤ) E.χ
      rw [hg] at b2
      generalize Int.gcdA (E.r : ℤ) E.d = x at b1
      generalize Int.gcdB (E.r : ℤ) E.d = y at b1
      generalize Int.gcdA (Int.gcd E.r E.d : ℤ) E.χ = z at b2
      generalize Int.gcdB (Int.gcd E.r E.d : ℤ) E.χ = w at b2
      rw [b1] at b2
      refine ⟨F.r * x * z + F.d * y * z + F.χ * w, ?_⟩
      push_cast at b2
      linear_combination (F.r : ℤ) * b2 - y * z * e1 - w * e2

theorem destab (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] (r : L → ℕ) (d : L → ℤ)
      (h0 : ∀ a, r a = 0 ↔ a = ⊥) (hd0 : d ⊥ = 0) (hr : ∀ a b, r (a ⊔ b) + r (a ⊓ b) = r a + r b)
      (hd : ∀ a b, d (a ⊔ b) + d (a ⊓ b) = d a + d b) (hlt : ∀ a b, a < b → r a < r b ∨ (r a = r b ∧ d a < d b))
      (hN : ∃ N, ∀ a, d a ≤ N) :
      ∃! M : L, M ≠ ⊥ ∧
        (∀ a, a ≠ ⊥ → (d a : ℚ) / r a ≤ d M / r M ∧ ((d a : ℚ) / r a = d M / r M → a ≤ M)) ∧
        (M = ⊤ ↔ ∀ a, a ≠ ⊥ → (d a : ℚ) / r a ≤ d ⊤ / r ⊤) := by
  obtain ⟨N, hN⟩ := hN
  have hN0 : 0 ≤ N := hd0 ▸ hN ⊥
  have hpos : ∀ a, a ≠ ⊥ → 0 < r a := fun a ha => Nat.pos_of_ne_zero fun h => ha ((h0 a).1 h)
  have hle : ∀ a, r a ≤ r ⊤ := by
    intro a
    rcases (le_top : a ≤ ⊤).eq_or_lt with h | h
    · rw [h]
    · rcases hlt _ _ h with h | h
      · exact h.le
      · exact h.1.le
  -- the largest value of the slope, scaled by the factorial of the rank
  have hF : (0 : ℤ) < (r ⊤).factorial := by exact_mod_cast Nat.factorial_pos _
  set f : ℤ := ((r ⊤).factorial : ℤ) with hf
  obtain ⟨z, ⟨a₀, ha₀, hz⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ a, a ≠ ⊥ ∧ z * r a = f * d a) ⟨f * N, by
      rintro z ⟨a, ha, e⟩
      have h1 : (1 : ℤ) ≤ r a := by exact_mod_cast hpos a ha
      have h2 : f * d a ≤ f * N := mul_le_mul_of_nonneg_left (hN a) hF.le
      have h3 : 0 ≤ f * N := mul_nonneg hF.le hN0
      by_contra hc
      push Not at hc
      nlinarith⟩ (by
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (hpos ⊤ top_ne_bot) le_rfl
      refine ⟨k * d ⊤, ⊤, top_ne_bot, ?_⟩
      rw [hf, hk]; push_cast; ring)
  have hD : ∀ a, f * d a ≤ z * r a := by
    intro a
    by_cases ha : a = ⊥
    · rw [ha, hd0, (h0 ⊥).2 rfl]; simp
    · obtain ⟨k, hk⟩ := Nat.dvd_factorial (hpos a ha) (hle a)
      have h1 := hmax (k * d a) ⟨a, ha, by rw [hf, hk]; push_cast; ring⟩
      have h2 : (0 : ℤ) ≤ r a := by positivity
      rw [hf, hk]; push_cast
      nlinarith
  -- the elements of maximal slope are closed under suprema
  have hsup : ∀ a b, f * d a = z * r a → f * d b = z * r b → f * d (a ⊔ b) = z * r (a ⊔ b) := by
    intro a b ha hb
    have h1 : (r (a ⊔ b) : ℤ) + r (a ⊓ b) = r a + r b := by exact_mod_cast hr a b
    have h2 := hd a b
    refine le_antisymm (hD _) ?_
    have h3 := hD (a ⊓ b)
    have h4 : f * d (a ⊔ b) + f * d (a ⊓ b) = f * d a + f * d b := by rw [← mul_add, h2, mul_add]
    have h5 : z * r (a ⊔ b) + z * r (a ⊓ b) = z * r a + z * r b := by rw [← mul_add, h1, mul_add]
    linarith
  -- one of largest rank
  obtain ⟨M, ⟨hM0, hMz⟩, hMr⟩ : ∃ M, (M ≠ ⊥ ∧ f * d M = z * r M) ∧
      ∀ a, a ≠ ⊥ → f * d a = z * r a → r a ≤ r M := by
    classical
    have hex : ∃ n, ∃ a, (a ≠ ⊥ ∧ f * d a = z * r a) ∧ r ⊤ - r a = n := ⟨_, a₀, ⟨ha₀, hz.symm⟩, rfl⟩
    obtain ⟨M, hM, e⟩ := Nat.find_spec hex
    refine ⟨M, hM, fun a ha ha' => ?_⟩
    have h1 := Nat.find_min' hex ⟨a, ⟨ha, ha'⟩, rfl⟩
    rw [← e] at h1
    have := hle a
    have := hle M
    omega
  have hgr : ∀ a, f * d a = z * r a → a ≤ M := by
    intro a ha
    have h1 := hsup a M ha hMz
    rcases (le_sup_right : M ≤ a ⊔ M).eq_or_lt with h | h
    · rw [h]; exact le_sup_left
    · exfalso
      have h2 : a ⊔ M ≠ ⊥ := fun e => hM0 (le_bot_iff.1 (e ▸ le_sup_right))
      have h3 := hMr _ h2 h1
      rcases hlt _ _ h with h4 | ⟨h4, h5⟩
      · omega
      · rw [← h4, ← hMz] at h1
        have := mul_left_cancel₀ hF.ne' h1
        omega
  have hFQ : (0 : ℚ) < f := by exact_mod_cast hF
  have slope : ∀ a, a ≠ ⊥ → (d a : ℚ) / r a ≤ z / f ∧ ((d a : ℚ) / r a = z / f ↔ f * d a = z * r a) := by
    intro a ha
    have h1 : (0 : ℚ) < r a := by exact_mod_cast hpos a ha
    constructor
    · rw [div_le_div_iff₀ h1 hFQ]
      have := hD a
      have h2 : ((f * d a : ℤ) : ℚ) ≤ ((z * r a : ℤ) : ℚ) := by exact_mod_cast this
      push_cast at h2; linarith
    · rw [div_eq_div_iff h1.ne' hFQ.ne', mul_comm]
      exact_mod_cast Iff.rfl
  have hMs : (d M : ℚ) / r M = z / f := ((slope M hM0).2).2 hMz
  have key : ∀ a, a ≠ ⊥ → (d a : ℚ) / r a ≤ d M / r M ∧ ((d a : ℚ) / r a = d M / r M → a ≤ M) := by
    intro a ha
    rw [hMs]
    exact ⟨(slope a ha).1, fun h => hgr a (((slope a ha).2).1 h)⟩
  refine ⟨M, ⟨hM0, key, ?_, ?_⟩, ?_⟩
  · rintro rfl a ha
    exact (key a ha).1
  · intro h
    exact top_le_iff.1 ((key ⊤ top_ne_bot).2 (le_antisymm (key ⊤ top_ne_bot).1 (h M hM0)))
  · rintro M' ⟨h1, h2, _⟩
    have e : (d M' : ℚ) / r M' = d M / r M := le_antisymm (key M' h1).1 (h2 M hM0).1
    exact le_antisymm ((key M' h1).2 e) ((h2 M hM0).2 e.symm)

end OMA.P429716

open OMA.P429716 in
theorem OMA.solution : type_of% @OMA.S_mo_429716.main :=
  ⟨curve, surface, strict, coprime, destab⟩
