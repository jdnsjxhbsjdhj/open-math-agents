-- Credit: @jacobtop-tcg
import OMAReductions.R_oeis_a350545_R1_H1_R2
import Mathlib

-- Credit: @longvvy

namespace H1Aux350545

open OMA.S_oeis_a350545

/-- A reduced triple `(e, m, d)` with `e * d + m^2 = k`. -/
def Red (s k e m d : ℕ) : Prop :=
  0 < e ∧ 0 < d ∧ e * d + m * m = k ∧ m ≤ s ∧ s < m + e ∧ s < m + d

/-- One forward step on the pair `(m, d)`. -/
def Fs (s k m d : ℕ) : ℕ × ℕ × ℕ :=
  (d, d * ((s + m) / d) - m,
    (k - (d * ((s + m) / d) - m) * (d * ((s + m) / d) - m)) / d)

lemma red_symm {s k e m d : ℕ} (h : Red s k e m d) : Red s k d m e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h2, h1, by rw [mul_comm]; exact h3, h4, h6, h5⟩

lemma red_bound {s k e m d : ℕ} (hk : k < (s + 1) * (s + 1)) (h : Red s k e m d) :
    d ≤ s + m := by
  obtain ⟨he, hd, hk', hm, hse, hsd⟩ := h
  by_contra hcon
  push_neg at hcon
  obtain ⟨p, rfl⟩ : ∃ p, s = m + p := ⟨s - m, by omega⟩
  have h1 : (p + 1) * (2 * m + p + 1) ≤ e * d := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

lemma mod_unique {s d a1 a2 m1 m2 x : ℕ} (h1 : x + m1 = d * a1) (h2 : x + m2 = d * a2)
    (hm1 : m1 ≤ s) (hm2 : m2 ≤ s) (hs1 : s < m1 + d) (hs2 : s < m2 + d) : m1 = m2 := by
  rcases lt_trichotomy a1 a2 with h | h | h
  · have := Nat.mul_le_mul_left d (show a1 + 1 ≤ a2 from h)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · subst h; omega
  · have := Nat.mul_le_mul_left d (show a2 + 1 ≤ a1 from h)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

lemma fs_spec {s k e m d : ℕ} (hs1 : s * s < k) (hs2 : k < (s + 1) * (s + 1))
    (h : Red s k e m d) :
    ∃ a m' d', Fs s k m d = (d, m', d') ∧ m' + m = d * a ∧ Red s k d m' d' ∧
      (e : ℤ) = d' + a * ((m' : ℤ) - m) := by
  have hbd := red_bound hs2 h
  obtain ⟨he, hd, hk', hm, hse, hsd⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, a = (s + m) / d := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (s + m) d
  have hr := Nat.mod_lt (s + m) hd
  rw [← ha] at hdm
  have ha1 : 0 < a := by rw [ha]; exact Nat.div_pos hbd hd
  have hda1 : d * 1 ≤ d * a := Nat.mul_le_mul_left d ha1
  have hma : m ≤ d * a := by omega
  obtain ⟨m', hm'def⟩ : ∃ m', m' = d * a - m := ⟨_, rfl⟩
  have hsum : m' + m = d * a := by omega
  have hm's : m' ≤ s := by omega
  have hm'd : s < m' + d := by omega
  have hdle : d ≤ s + m' := by omega
  have hm'sq : m' * m' ≤ s * s := Nat.mul_le_mul hm's hm's
  have hm'k : m' * m' < k := lt_of_le_of_lt hm'sq hs1
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = (e : ℤ) + a * ((m : ℤ) - m') := ⟨_, rfl⟩
  have hsumz : (m' : ℤ) + m = d * a := by exact_mod_cast hsum
  have hkz : (e : ℤ) * d + m * m = k := by exact_mod_cast hk'
  have hdD : (d : ℤ) * D + m' * m' = k := by
    rw [hDdef]
    have : (m' : ℤ) = d * a - m := by linarith
    rw [this]
    linear_combination hkz
  have hm'kz : (m' : ℤ) * m' < k := by exact_mod_cast hm'k
  have hDpos : 0 < D := by
    by_contra hc
    push_neg at hc
    have hdz : (0 : ℤ) < d := by exact_mod_cast hd
    nlinarith
  obtain ⟨d', hd'⟩ : ∃ d' : ℕ, (d' : ℤ) = D := ⟨D.toNat, Int.toNat_of_nonneg hDpos.le⟩
  have hdd'z : (d : ℤ) * d' + m' * m' = k := by rw [hd']; exact hdD
  have hdd' : d * d' + m' * m' = k := by exact_mod_cast hdd'z
  have hd'pos : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with h0 | h0
    · rw [h0] at hdd'; omega
    · exact h0
  refine ⟨a, m', d', ?_, hsum, ⟨hd, hd'pos, hdd', hm's, hm'd, ?_⟩, ?_⟩
  · unfold Fs
    rw [← ha, ← hm'def]
    have : (k - m' * m') / d = d' := by
      have h2 : k - m' * m' = d * d' := by omega
      rw [h2]; exact Nat.mul_div_cancel_left d' hd
    rw [this]
  · by_contra hcon
    push_neg at hcon
    obtain ⟨t, ht⟩ : ∃ t, s = m' + d' + t := ⟨s - m' - d', by omega⟩
    have h1 : d * d' ≤ (s + m') * d' := Nat.mul_le_mul_right d' hdle
    rw [ht] at h1 hs1
    nlinarith [Nat.zero_le (t * t), Nat.zero_le (m' * t), Nat.zero_le (d' * t)]
  · rw [hd', hDdef]; ring

lemma fs_fs {s k e m d m' d' : ℕ} (hs1 : s * s < k) (hs2 : k < (s + 1) * (s + 1))
    (h : Red s k e m d) (hF : Fs s k m d = (d, m', d')) : Fs s k m' d = (d, m, e) := by
  obtain ⟨a, m'', d'', hF', hsum, _, _⟩ := fs_spec hs1 hs2 h
  rw [hF] at hF'
  obtain ⟨hm'', hd''⟩ : m' = m'' ∧ d' = d'' :=
    ⟨congrArg (fun x => x.2.1) hF', congrArg (fun x => x.2.2) hF'⟩
  subst hm'' hd''
  obtain ⟨he, hd, hk', hm, hse, hsd⟩ := h
  have h1 : a ≤ (s + m') / d :=
    (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  have h2 : (s + m') / d < a + 1 :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a d]; omega)
  have hdiv : (s + m') / d = a := by omega
  unfold Fs
  rw [hdiv]
  have e1 : d * a - m' = m := by omega
  rw [e1]
  have : (k - m * m) / d = e := by
    have h3 : k - m * m = d * e := by have := Nat.mul_comm d e; omega
    rw [h3]; exact Nat.mul_div_cancel_left e hd
  rw [this]

lemma fs_inj {s k e1 m1 d1 e2 m2 d2 : ℕ} (hs1 : s * s < k) (hs2 : k < (s + 1) * (s + 1))
    (h1 : Red s k e1 m1 d1) (h2 : Red s k e2 m2 d2)
    (h : Fs s k m1 d1 = Fs s k m2 d2) : e1 = e2 ∧ m1 = m2 ∧ d1 = d2 := by
  obtain ⟨a1, x1, y1, hF1, q1, _, _⟩ := fs_spec hs1 hs2 h1
  obtain ⟨a2, x2, y2, hF2, q2, _, _⟩ := fs_spec hs1 hs2 h2
  rw [hF1, hF2] at h
  obtain ⟨hd, hx, hy⟩ : d1 = d2 ∧ x1 = x2 ∧ y1 = y2 :=
    ⟨congrArg (fun x => x.1) h, congrArg (fun x => x.2.1) h, congrArg (fun x => x.2.2) h⟩
  subst hd hx
  obtain ⟨he1, hd1, hk1, hm1, hse1, hsd1⟩ := h1
  obtain ⟨he2, hd2, hk2, hm2, hse2, hsd2⟩ := h2
  have hm : m1 = m2 := mod_unique q1 q2 hm1 hm2 hsd1 hsd2
  subst hm
  refine ⟨?_, rfl, rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)

lemma sqrt_bounds {k : ℕ} (hnsq : ¬ IsSquare k) :
    Nat.sqrt k * Nat.sqrt k < k ∧ k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) :=
  ⟨lt_of_le_of_ne (Nat.sqrt_le k) (fun h => hnsq ⟨Nat.sqrt k, h.symm⟩), Nat.lt_succ_sqrt k⟩

lemma cf_succ (k n : ℕ) :
    Fs (Nat.sqrt k) k (cfState k n).1 (cfState k n).2 =
      ((cfState k n).2, (cfState k (n + 1)).1, (cfState k (n + 1)).2) := by
  rfl

lemma cf_one (k : ℕ) :
    cfState k 1 = (Nat.sqrt k, k - Nat.sqrt k * Nat.sqrt k) := by
  simp [cfState]

def T (k n : ℕ) : ℕ × ℕ × ℕ :=
  ((cfState k n).2, (cfState k (n + 1)).1, (cfState k (n + 1)).2)

def Rr (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (x.2.2, x.2.1, x.1)

lemma T_succ (k n : ℕ) :
    T k (n + 1) = Fs (Nat.sqrt k) k (T k n).2.1 (T k n).2.2 :=
  (cf_succ k (n + 1)).symm

lemma T_zero (k : ℕ) : T k 0 = (1, Nat.sqrt k, k - Nat.sqrt k * Nat.sqrt k) := by
  show ((cfState k 0).2, (cfState k 1).1, (cfState k 1).2) = _
  rw [cf_one]
  rfl

lemma cf_red {k : ℕ} (hnsq : ¬ IsSquare k) (n : ℕ) :
    Red (Nat.sqrt k) k (cfState k n).2 (cfState k (n + 1)).1 (cfState k (n + 1)).2 := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  induction n with
  | zero =>
    show Red (Nat.sqrt k) k (cfState k 0).2 (cfState k 1).1 (cfState k 1).2
    rw [cf_one]
    have h0 : (cfState k 0).2 = 1 := rfl
    rw [h0]
    dsimp only
    refine ⟨by omega, by omega, by omega, le_refl _, by omega, by omega⟩
  | succ n ih =>
    obtain ⟨a, m', d', hF, _, hred, _⟩ := fs_spec hs1 hs2 ih
    have hc := cf_succ k (n + 1)
    rw [hF] at hc
    have e2 : m' = (cfState k (n + 1 + 1)).1 := congrArg (fun x => x.2.1) hc
    have e3 : d' = (cfState k (n + 1 + 1)).2 := congrArg (fun x => x.2.2) hc
    rw [← e2, ← e3]
    exact hred

lemma refl_step {k : ℕ} (hnsq : ¬ IsSquare k) (c n : ℕ) (h : T k n = Rr (T k (c + 1))) :
    T k (n + 1) = Rr (T k c) := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  have hr := cf_red hnsq c
  have key := fs_fs hs1 hs2 hr (cf_succ k (c + 1))
  have h2 : (cfState k (n + 1)).1 = (cfState k (c + 1 + 1)).1 := congrArg (fun x => x.2.1) h
  have h3 : (cfState k (n + 1)).2 = (cfState k (c + 1)).2 := congrArg (fun x => x.2.2) h
  have e1 : Fs (Nat.sqrt k) k (cfState k (n + 1)).1 (cfState k (n + 1)).2 =
      Fs (Nat.sqrt k) k (cfState k (c + 1 + 1)).1 (cfState k (c + 1)).2 := by rw [h2, h3]
  exact (cf_succ k (n + 1)).symm.trans (e1.trans key)

lemma refl_back {k : ℕ} (hnsq : ¬ IsSquare k) (c n : ℕ) (h : T k (n + 1) = Rr (T k c)) :
    T k n = Rr (T k (c + 1)) := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  have hr := cf_red hnsq c
  have key := fs_fs hs1 hs2 hr (cf_succ k (c + 1))
  have hn := cf_red hnsq n
  have hr2 := red_symm (cf_red hnsq (c + 1))
  have heq : Fs (Nat.sqrt k) k (cfState k (n + 1)).1 (cfState k (n + 1)).2 =
      Fs (Nat.sqrt k) k (cfState k (c + 1 + 1)).1 (cfState k (c + 1)).2 := by
    rw [cf_succ k (n + 1), key]
    exact h
  obtain ⟨e, m, d⟩ := fs_inj hs1 hs2 hn hr2 heq
  exact Prod.ext e (Prod.ext m d)

lemma refl_fwd {k : ℕ} (hnsq : ¬ IsSquare k) :
    ∀ i c n : ℕ, T k n = Rr (T k (c + i)) → T k (n + i) = Rr (T k c) := by
  intro i
  induction i with
  | zero => intro c n h; exact h
  | succ i ih =>
    intro c n h
    have h' := refl_step hnsq (c + i) n h
    have := ih c (n + 1) h'
    have e : n + (i + 1) = n + 1 + i := by omega
    rw [e]; exact this

lemma refl_bwd {k : ℕ} (hnsq : ¬ IsSquare k) :
    ∀ i a c : ℕ, T k (a + i) = Rr (T k c) → T k a = Rr (T k (c + i)) := by
  intro i
  induction i with
  | zero => intro a c h; exact h
  | succ i ih =>
    intro a c h
    have h1 := refl_back hnsq c (a + i) h
    have h2 := ih a (c + 1) h1
    have e : c + 1 + i = c + (i + 1) := by omega
    rw [e] at h2; exact h2

lemma T_period {k p : ℕ} (hnsq : ¬ IsSquare k) (hp : 0 < p) (hd : (cfState k p).2 = 1) :
    ∀ n, T k (n + p) = T k n := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨he, hd0, hk, hm, hse, hsd⟩ := cf_red hnsq q
  rw [hd] at hk hsd
  have hms : (cfState k (q + 1)).1 = Nat.sqrt k := by omega
  have hF : Fs (Nat.sqrt k) k (Nat.sqrt k) 1 = (1, Nat.sqrt k, k - Nat.sqrt k * Nat.sqrt k) := by
    simp [Fs]
  have hT : T k (q + 1) = T k 0 := by
    have h1 : T k (q + 1) = Fs (Nat.sqrt k) k (Nat.sqrt k) 1 := by
      rw [T_succ k q]
      show Fs (Nat.sqrt k) k (cfState k (q + 1)).1 (cfState k (q + 1)).2 = _
      rw [hms, hd]
    rw [h1, hF, T_zero]
  intro n
  induction n with
  | zero => rw [Nat.zero_add]; exact hT
  | succ n ih =>
    have e : n + 1 + (q + 1) = (n + (q + 1)) + 1 := by omega
    rw [e, T_succ k (n + (q + 1)), T_succ k n, ih]

lemma d_mul {k p : ℕ} (hnsq : ¬ IsSquare k) (hp : 0 < p) (hd : (cfState k p).2 = 1) :
    ∀ q n, (cfState k (n + p * q)).2 = (cfState k n).2 := by
  intro q
  induction q with
  | zero => intro n; simp
  | succ q ih =>
    intro n
    have e : n + p * (q + 1) = (n + p * q) + p := by ring
    rw [e]
    have := congrArg (fun x => x.1) (T_period hnsq hp hd (n + p * q))
    exact this.trans (ih n)

lemma per_spec {k : ℕ} (h : ∃ p, 0 < p ∧ (cfState k p).2 = 1) :
    0 < OMA.S_oeis_a350545.period k ∧ (cfState k (OMA.S_oeis_a350545.period k)).2 = 1 ∧
      ∀ q, 0 < q → (cfState k q).2 = 1 → OMA.S_oeis_a350545.period k ≤ q := by
  have hne : {p : ℕ | 0 < p ∧ (cfState k p).2 = 1}.Nonempty := h
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, fun q hq hd => Nat.sInf_le ⟨hq, hd⟩⟩

lemma per_exists {k : ℕ} (hL : 0 < OMA.S_oeis_a350545.period k) :
    ∃ p, 0 < p ∧ (cfState k p).2 = 1 := by
  by_contra hne
  push_neg at hne
  have hempty : {p : ℕ | 0 < p ∧ (cfState k p).2 = 1} = ∅ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    exact hne p h1 h2
  unfold OMA.S_oeis_a350545.period at hL
  rw [hempty, Nat.sInf_empty] at hL
  exact lt_irrefl _ hL

lemma L_dvd {k : ℕ} (hnsq : ¬ IsSquare k) (hex : ∃ p, 0 < p ∧ (cfState k p).2 = 1)
    (n : ℕ) (hn : 0 < n) (hd : (cfState k n).2 = 1) :
    OMA.S_oeis_a350545.period k ∣ n := by
  obtain ⟨hL, hdL, hmin⟩ := per_spec hex
  have h1 : (cfState k (n % OMA.S_oeis_a350545.period k)).2 = 1 := by
    have := d_mul hnsq hL hdL (n / OMA.S_oeis_a350545.period k)
      (n % OMA.S_oeis_a350545.period k)
    calc (cfState k (n % OMA.S_oeis_a350545.period k)).2
        = (cfState k (n % OMA.S_oeis_a350545.period k +
            OMA.S_oeis_a350545.period k * (n / OMA.S_oeis_a350545.period k))).2 := this.symm
      _ = 1 := by rw [Nat.mod_add_div]; exact hd
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have hpos : 0 < n % OMA.S_oeis_a350545.period k := Nat.pos_of_ne_zero hne
  have hle := hmin _ hpos h1
  have hlt := Nat.mod_lt n hL
  omega

lemma sumsq {x y : ℕ} (h : 4 ∣ x * x + y * y) : 2 ∣ x ∧ 2 ∣ y := by
  rcases Nat.even_or_odd' x with ⟨u, hx | hx⟩ <;> rcases Nat.even_or_odd' y with ⟨v, hy | hy⟩
  · exact ⟨by omega, by omega⟩
  · exfalso
    have : x * x + y * y = 4 * (u * u + v * v + v) + 1 := by subst hx hy; ring
    omega
  · exfalso
    have : x * x + y * y = 4 * (u * u + u + v * v) + 1 := by subst hx hy; ring
    omega
  · exfalso
    have : x * x + y * y = 4 * (u * u + u + v * v + v) + 2 := by subst hx hy; ring
    omega

lemma inv2 {k : ℕ} (hnsq : ¬ IsSquare k) (n : ℕ) :
    ¬ (2 ∣ (cfState k n).2 ∧ 2 ∣ (cfState k (n + 1)).1 ∧ 2 ∣ (cfState k (n + 1)).2) := by
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  induction n with
  | zero =>
    rintro ⟨h, _, _⟩
    have h0 : (cfState k 0).2 = 1 := rfl
    rw [h0] at h
    omega
  | succ n ih =>
    rintro ⟨h1, h2, h3⟩
    apply ih
    obtain ⟨a, m', d', hF, hsum, hred, hid⟩ := fs_spec hs1 hs2 (cf_red hnsq n)
    have hc := cf_succ k (n + 1)
    rw [hF] at hc
    have e2 : m' = (cfState k (n + 1 + 1)).1 := congrArg (fun x => x.2.1) hc
    have e3 : d' = (cfState k (n + 1 + 1)).2 := congrArg (fun x => x.2.2) hc
    rw [← e2] at h2
    rw [← e3] at h3
    have hmeven : 2 ∣ (cfState k (n + 1)).1 := by
      have : 2 ∣ m' + (cfState k (n + 1)).1 := by
        rw [hsum]; exact dvd_mul_of_dvd_left h1 a
      exact (Nat.dvd_add_right h2).mp this
    have hez : (2 : ℤ) ∣ ((cfState k n).2 : ℤ) := by
      rw [hid]
      refine dvd_add (by exact_mod_cast h3) (dvd_mul_of_dvd_right ?_ _)
      exact dvd_sub (by exact_mod_cast h2) (by exact_mod_cast hmeven)
    exact ⟨by exact_mod_cast hez, hmeven, h1⟩

end H1Aux350545

open H1Aux350545 OMA.S_oeis_a350545 in
theorem OMA.solution : OMA.R_oeis_a350545_R1_H1_R2.H1 := by
  intro k j hnsq
  obtain ⟨hs1, hs2⟩ := sqrt_bounds hnsq
  have eqv : T k j = Rr (T k j) ↔ (cfState k j).2 = (cfState k (j + 1)).2 := by
    constructor
    · intro h; exact congrArg (fun x => x.1) h
    · intro h; exact Prod.ext h (Prod.ext rfl h.symm)
  have dvals : T k (j + j) = Rr (T k 0) ↔ (cfState k (j + j + 1)).2 = 1 := by
    constructor
    · intro h; exact congrArg (fun x => x.2.2) h
    · intro h1
      obtain ⟨he, hd0, hk, hm, hse, hsd⟩ := cf_red hnsq (j + j)
      rw [h1] at hk hsd
      have hm' : (cfState k (j + j + 1)).1 = Nat.sqrt k := by omega
      rw [hm'] at hk
      have he' : (cfState k (j + j)).2 = k - Nat.sqrt k * Nat.sqrt k := by omega
      rw [T_zero]
      show ((cfState k (j + j)).2, (cfState k (j + j + 1)).1, (cfState k (j + j + 1)).2) =
        (k - Nat.sqrt k * Nat.sqrt k, Nat.sqrt k, 1)
      rw [he', hm', h1]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    have h' := eqv.mpr h
    have hb := refl_fwd hnsq j 0 j (by rw [Nat.zero_add]; exact h')
    have h2 := dvals.mp hb
    have := L_dvd hnsq ⟨j + j + 1, by omega, h2⟩ (j + j + 1) (by omega) h2
    have e2 : 2 * j + 1 = j + j + 1 := by omega
    rw [e2]; exact this
  · intro h
    have hL : 0 < OMA.S_oeis_a350545.period k := by
      rcases Nat.eq_zero_or_pos (OMA.S_oeis_a350545.period k) with h0 | h0
      · rw [h0] at h
        have := zero_dvd_iff.mp h
        omega
      · exact h0
    have hex := per_exists hL
    obtain ⟨hL', hdL, _⟩ := per_spec hex
    obtain ⟨t, ht⟩ := h
    have h1 : (cfState k (j + j + 1)).2 = 1 := by
      have := d_mul hnsq hL hdL t 0
      calc (cfState k (j + j + 1)).2
          = (cfState k (0 + OMA.S_oeis_a350545.period k * t)).2 := by
            rw [show j + j + 1 = 0 + OMA.S_oeis_a350545.period k * t by omega]
        _ = (cfState k 0).2 := this
        _ = 1 := rfl
    have hb := dvals.mpr h1
    have := refl_bwd hnsq j j 0 hb
    rw [Nat.zero_add] at this
    exact eqv.mp this
  · intro h
    obtain ⟨he, hd0, hk, hm, hse, hsd⟩ := cf_red hnsq j
    rw [← h] at hk
    constructor
    · rw [sq, sq]; omega
    · intro h4
      have h4' : 4 ∣ (cfState k j).2 * (cfState k j).2 +
          (cfState k (j + 1)).1 * (cfState k (j + 1)).1 := by
        rw [hk]; exact h4
      obtain ⟨h2d, h2m⟩ := sumsq h4'
      exact inv2 hnsq j ⟨h2d, h2m, by rw [← h]; exact h2d⟩
