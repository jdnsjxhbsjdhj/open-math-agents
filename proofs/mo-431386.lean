import OMAStatements.S_mo_431386
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_431386

lemma span_top {S : Set (ℤ × ℤ)} {a b : ℤ} (hab : a ≠ b) (ha : ((1 : ℤ), a) ∈ S)
    (hb : ((1 : ℤ), b) ∈ S) : ratSpan S = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨u, v⟩ -
  have hne : (b : ℚ) - a ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hab.symm
  have h1 : ((1 : ℚ), (a : ℚ)) ∈ ratSpan S :=
    Submodule.subset_span ⟨_, ha, by simp⟩
  have h2 : ((1 : ℚ), (b : ℚ)) ∈ ratSpan S :=
    Submodule.subset_span ⟨_, hb, by simp⟩
  have h3 := (ratSpan S).add_mem ((ratSpan S).smul_mem (u - (v - a * u) / (b - a)) h1)
    ((ratSpan S).smul_mem ((v - a * u) / (b - a)) h2)
  convert h3 using 1
  ext
  · simp
  · simp
    field_simp
    ring

lemma real_top : ratSpan realCoroots = ⊤ :=
  span_top (a := 0) (b := 1) (by norm_num) (Or.inl rfl) (Or.inl rfl)

lemma exists_two {S : Set (ℤ × ℤ)} (hS : S ⊆ realCoroots) (h : ratSpan S = ⊤) :
    ∃ β ∈ S, ∃ γ ∈ S, β.1 * β.2 ≠ γ.1 * γ.2 := by
  by_contra hc
  push Not at hc
  obtain rfl | ⟨β, hβ⟩ := S.eq_empty_or_nonempty
  · have : ((1 : ℚ), (0 : ℚ)) ∈ ratSpan ∅ := h ▸ Submodule.mem_top
    simp [ratSpan] at this
  · let f : ℚ × ℚ →ₗ[ℚ] ℚ :=
      LinearMap.snd ℚ ℚ ℚ - ((β.1 * β.2 : ℤ) : ℚ) • LinearMap.fst ℚ ℚ ℚ
    have hle : ratSpan S ≤ LinearMap.ker f := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨γ, hγ, rfl⟩
      have h1 := hc β hβ γ hγ
      have h2 : γ.2 - β.1 * β.2 * γ.1 = 0 := by
        rw [h1]
        rcases hS hγ with h | h <;> rw [h] <;> ring
      have h3 : (γ.2 : ℚ) - β.1 * β.2 * γ.1 = 0 := by exact_mod_cast h2
      simpa [f] using h3
    have : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker f := hle (h ▸ Submodule.mem_top)
    simp [f] at this

lemma integral_norm {j k : ℂ} {β : ℤ × ℤ} (h : β ∈ integralCoroots j k) :
    ∃ m : ℤ, (j + 1) + ((β.1 * β.2 : ℤ) : ℂ) * (k + 2) = m := by
  obtain ⟨h1, m, hm⟩ := h
  unfold shifted at hm
  rcases h1 with h | h
  · refine ⟨m, ?_⟩
    rw [← hm, h]; push_cast; ring
  · refine ⟨-m, ?_⟩
    push_cast
    rw [← hm, h]; push_cast; ring

lemma pos_one (s : ℕ) : ((1 : ℤ), (s : ℤ)) ∈ positiveRealCoroots := by
  refine ⟨Or.inl rfl, ?_⟩
  simp only
  grind

lemma pos_neg {q s : ℕ} (h : s < q) : ((-1 : ℤ), (q : ℤ) - s) ∈ positiveRealCoroots := by
  refine ⟨Or.inr rfl, Or.inl ?_⟩
  show (0 : ℤ) < q - s
  omega

lemma forward {j k : ℂ} (h : Admissible j k) :
    ∃ p q r s : ℕ, 2 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ 1 ≤ r ∧ r < p ∧ s < q ∧
        k + 2 = (p : ℂ) / q ∧ j + 1 = (r : ℂ) - s * ((p : ℂ) / q) := by
  obtain ⟨hpos, hspan⟩ := h
  rw [real_top] at hspan
  obtain ⟨β, hβ, γ, hγ, hne⟩ := exists_two (fun _ h => h.1) hspan
  obtain ⟨m, hm⟩ := integral_norm hβ
  obtain ⟨m', hm'⟩ := integral_norm hγ
  generalize β.1 * β.2 = a at *
  generalize γ.1 * γ.2 = b at *
  have hab : (a : ℂ) - b ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hne
  obtain ⟨w, hw⟩ : ∃ w : ℚ, k + 2 = w := by
    refine ⟨((m - m' : ℤ) : ℚ) / ((a - b : ℤ) : ℚ), ?_⟩
    push_cast
    rw [eq_div_iff hab]
    linear_combination hm - hm'
  have hq0 : (w.den : ℂ) ≠ 0 := by exact_mod_cast w.den_nz
  have hqpos := w.den_pos
  have hcop := w.reduced
  have hw2 : k + 2 = (w.num : ℂ) / w.den := by rw [hw]; exact Rat.cast_def w
  generalize w.num = p at *
  generalize w.den = q at *
  have hqz : (0 : ℤ) < q := by exact_mod_cast hqpos
  obtain ⟨s, hs⟩ : ∃ s : ℕ, a % q = (s : ℤ) :=
    Int.eq_ofNat_of_zero_le (Int.emod_nonneg a hqz.ne')
  have hsq : s < q := by
    have := Int.emod_lt_of_pos a hqz
    rw [hs] at this
    exact_mod_cast this
  have hdiv := Int.emod_add_mul_ediv a q
  rw [hs] at hdiv
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = m - (a / q) * p := ⟨_, rfl⟩
  have hkq : (q : ℂ) * (k + 2) = p := by rw [hw2]; field_simp
  have hx : j + 1 = (r : ℂ) - s * (k + 2) := by
    have h1 : (a : ℂ) = s + q * ((a / q : ℤ) : ℂ) := by exact_mod_cast hdiv.symm
    rw [h1] at hm
    rw [hr]; push_cast
    linear_combination hm - ((a / q : ℤ) : ℂ) * hkq
  have hr1 : 1 ≤ r := by
    by_contra hc
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -r by omega)
    refine hpos (1, s) (pos_one s) n ?_
    have : -(r : ℂ) = n := by exact_mod_cast hn
    simp only [shifted]; push_cast
    linear_combination hx - this
  have hrp : r < p := by
    by_contra hc
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r - p by omega)
    refine hpos (-1, q - s) (pos_neg hsq) n ?_
    have : (r : ℂ) - p = n := by exact_mod_cast hn
    simp only [shifted]; push_cast
    linear_combination -hx - this + hkq
  clear hr
  lift r to ℕ using by omega
  lift p to ℕ using by omega
  refine ⟨p, q, r, s, by omega, hqpos, by simpa using hcop, by omega, by omega, hsq, ?_, ?_⟩
  · simpa using hw2
  · rw [hx, hw2]; simp

lemma backward {j k : ℂ} {p q r s : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime p q)
    (hr : 1 ≤ r) (hrp : r < p) (hs : s < q) (hk : k + 2 = (p : ℂ) / q)
    (hj : j + 1 = (r : ℂ) - s * ((p : ℂ) / q)) : Admissible j k := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hkq : (q : ℂ) * (k + 2) = p := by rw [hk]; field_simp
  rw [← hk] at hj
  have hci : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 hc.symm
  have hqz : (0 : ℤ) < q := by omega
  constructor
  · rintro ⟨a, n⟩ ⟨ha, hn⟩ m hm
    simp only [shifted] at hm
    simp only at hn
    rcases ha with ha | ha <;> simp only at ha <;> subst ha
    · have h1 : (q : ℤ) * r + (n - s) * p = -m * q := by
        have : (q : ℂ) * r + (n - s) * p = -m * q := by
          rw [← hkq]; push_cast at hm
          linear_combination (q : ℂ) * hm - (q : ℂ) * hj
        exact_mod_cast this
      obtain ⟨l, hl⟩ : (q : ℤ) ∣ n - s :=
        hci.dvd_of_dvd_mul_right ⟨-m - r, by linear_combination h1⟩
      have h2 : (r : ℤ) + l * p = -m := by
        apply mul_left_cancel₀ hqz.ne'
        rw [hl] at h1; linear_combination h1
      have h3 : 0 ≤ l := by
        by_contra hc
        have : (q : ℤ) * l ≤ q * (-1) := by gcongr; omega
        omega
      have : 0 ≤ l * (p : ℤ) := by positivity
      omega
    · have h1 : -(q : ℤ) * r + (n + s) * p = -m * q := by
        have : -(q : ℂ) * r + (n + s) * p = -m * q := by
          rw [← hkq]; push_cast at hm
          linear_combination (q : ℂ) * hm + (q : ℂ) * hj
        exact_mod_cast this
      obtain ⟨l, hl⟩ : (q : ℤ) ∣ n + s :=
        hci.dvd_of_dvd_mul_right ⟨-m + r, by linear_combination h1⟩
      have h2 : -(r : ℤ) + l * p = -m := by
        apply mul_left_cancel₀ hqz.ne'
        rw [hl] at h1; linear_combination h1
      have h3 : 1 ≤ l := by
        by_contra hc
        have : (q : ℤ) * l ≤ q * 0 := by gcongr; omega
        omega
      have : 1 * (p : ℤ) ≤ l * p := by gcongr
      omega
  · rw [real_top]
    refine span_top (a := s) (b := s + q) (by omega) ⟨Or.inl rfl, r, ?_⟩ ⟨Or.inl rfl, r + p, ?_⟩
    · simp only [shifted]; push_cast; linear_combination hj
    · simp only [shifted]; push_cast; linear_combination hj + hkq

lemma frac_unique {p q p' q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (hc : Nat.Coprime p q)
    (hc' : Nat.Coprime p' q') (h : (p : ℂ) / q = (p' : ℂ) / q') : p = p' ∧ q = q' := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h0' : (q' : ℂ) ≠ 0 := by exact_mod_cast (by omega : q' ≠ 0)
  rw [div_eq_div_iff h0 h0'] at h
  have h1 : p * q' = p' * q := by exact_mod_cast h
  have e : q = q' := Nat.dvd_antisymm
    (hc.symm.dvd_of_dvd_mul_left ⟨p', by rw [h1]; ring⟩)
    (hc'.symm.dvd_of_dvd_mul_left ⟨p, by rw [← h1]; ring⟩)
  subst e
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) h1, rfl⟩

lemma count {p q : ℕ} (hq : 1 ≤ q) (hc : Nat.Coprime p q) :
    {j : ℂ | Admissible j ((p : ℂ) / q - 2)}.ncard = (p - 1) * q := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  let f : ℕ × ℕ → ℂ := fun x => (x.1 : ℂ) - x.2 * ((p : ℂ) / q) - 1
  let S : Set (ℕ × ℕ) := ((Finset.Ico 1 p ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
  have he : {j : ℂ | Admissible j ((p : ℂ) / q - 2)} = f '' S := by
    ext j
    simp only [f, S, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Ico, Finset.mem_range, Prod.exists]
    constructor
    · intro h
      obtain ⟨p', q', r, s, h2, h1, hc', hr, hrp, hs, hk, hj⟩ := forward h
      obtain ⟨rfl, rfl⟩ := frac_unique hq h1 hc hc' (by rw [← hk]; ring)
      exact ⟨r, s, ⟨⟨hr, hrp⟩, hs⟩, by rw [← hj]; ring⟩
    · rintro ⟨r, s, ⟨⟨hr, hrp⟩, hs⟩, rfl⟩
      exact backward hq hc hr hrp hs (by ring) (by ring)
  have hinj : Set.InjOn f S := by
    rintro ⟨r, s⟩ h ⟨r', s'⟩ h' heq
    simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h h'
    simp only [f] at heq
    have h1 : ((r : ℤ) - r') * q = (s - s') * p := by
      have : ((r : ℂ) - r') * q = (s - s') * p := by
        field_simp at heq
        linear_combination heq
      exact_mod_cast this
    have hci : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 hc.symm
    have h2 : (q : ℤ) ∣ s - s' :=
      hci.dvd_of_dvd_mul_right ⟨r - r', by linear_combination -h1⟩
    have h3 : (s : ℤ) - s' = 0 :=
      Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega)
    rw [h3, zero_mul] at h1
    have h4 : (r : ℤ) - r' = 0 := by
      rcases mul_eq_zero.1 h1 with h | h <;> omega
    ext <;> simp only <;> omega
  rw [he, Set.InjOn.ncard_image hinj, Set.ncard_coe_finset]
  simp

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_431386.main := by
  refine ⟨fun j k => ⟨forward, ?_⟩, fun p q _ hq hc => count hq hc, fun k j => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨p, q, r, s, _, hq, hc, hr, hrp, hs, hk, hj⟩
    exact backward hq hc hr hrp hs hk hj
  · obtain ⟨p, q, r, s, h2, h1, hc, hr, hrp, hs, hk, hj⟩ := forward h
    obtain ⟨rfl, rfl⟩ := frac_unique (p := k + 2) (q := 1) le_rfl h1 (by simp) hc
      (by rw [← hk]; push_cast; ring)
    obtain rfl : s = 0 := by omega
    refine ⟨r - 1, by omega, ?_⟩
    push_cast [Nat.cast_sub hr]
    linear_combination hj
  · rintro ⟨m, hm, rfl⟩
    exact backward (p := k + 2) (q := 1) (r := m + 1) (s := 0) le_rfl (by simp) (by omega)
      (by omega) (by omega) (by push_cast; ring) (by push_cast; ring)
