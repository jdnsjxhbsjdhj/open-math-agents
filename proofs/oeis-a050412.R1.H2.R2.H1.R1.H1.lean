import OMAReductions.R_oeis_a050412_R1_H2_R2_H1_R1

namespace OMA.P_a050412_H1

structure Q (n D : ℕ) where
  x : ZMod n
  y : ZMod n

theorem Q.ext {n D : ℕ} {a b : Q n D} (h1 : a.x = b.x) (h2 : a.y = b.y) : a = b := by
  cases a
  cases b
  simp only at h1 h2
  rw [h1, h2]

instance (n D : ℕ) : DecidableEq (Q n D) := fun a b =>
  decidable_of_iff (a.x = b.x ∧ a.y = b.y) ⟨fun h => Q.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance (n D : ℕ) : Mul (Q n D) := ⟨fun u v => ⟨u.x * v.x + (D : ZMod n) * (u.y * v.y), u.x * v.y + u.y * v.x⟩⟩
instance (n D : ℕ) : One (Q n D) := ⟨⟨1, 0⟩⟩

@[simp] theorem mul_x {n D : ℕ} (u v : Q n D) : (u * v).x = u.x * v.x + (D : ZMod n) * (u.y * v.y) := rfl
@[simp] theorem mul_y {n D : ℕ} (u v : Q n D) : (u * v).y = u.x * v.y + u.y * v.x := rfl
@[simp] theorem one_x {n D : ℕ} : (1 : Q n D).x = 1 := rfl
@[simp] theorem one_y {n D : ℕ} : (1 : Q n D).y = 0 := rfl

instance (n D : ℕ) : Monoid (Q n D) where
  mul_assoc a b c := by apply Q.ext <;> simp <;> ring
  one_mul a := by apply Q.ext <;> simp
  mul_one a := by apply Q.ext <;> simp

def Q.equiv (n D : ℕ) : Q n D ≃ ZMod n × ZMod n where
  toFun q := (q.x, q.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv q := rfl
  right_inv p := rfl

instance (n D : ℕ) [NeZero n] : Fintype (Q n D) := Fintype.ofEquiv _ (Q.equiv n D).symm

theorem card_Q (n D : ℕ) [NeZero n] : Fintype.card (Q n D) = n * n := by
  rw [Fintype.card_congr (Q.equiv n D), Fintype.card_prod, ZMod.card]

def Q.map {n r : ℕ} (D : ℕ) (h : r ∣ n) : Q n D →* Q r D where
  toFun q := ⟨ZMod.castHom h (ZMod r) q.x, ZMod.castHom h (ZMod r) q.y⟩
  map_one' := by
    apply Q.ext
    · exact map_one (ZMod.castHom h (ZMod r))
    · exact map_zero (ZMod.castHom h (ZMod r))
  map_mul' u v := by
    apply Q.ext
    · simp only [mul_x, map_add, map_mul, map_natCast]
    · simp only [mul_y, map_add, map_mul]

@[simp] theorem map_x {n r D : ℕ} (h : r ∣ n) (q : Q n D) : (Q.map D h q).x = ZMod.castHom h (ZMod r) q.x := rfl
@[simp] theorem map_y {n r D : ℕ} (h : r ∣ n) (q : Q n D) : (Q.map D h q).y = ZMod.castHom h (ZMod r) q.y := rfl

/-- Lucas-type `N+1` test. -/
theorem morrison {N D : ℕ} (ω : Q N D) (hN : 2 ≤ N) (h1 : ω ^ (N + 1) = 1)
    (h2 : ∀ q, q.Prime → q ∣ N + 1 → ∀ r, r.Prime → (hr : r ∣ N) →
      Q.map D hr (ω ^ ((N + 1) / q)) ≠ 1) : N.Prime := by
  by_contra hn
  set r := N.minFac with hrdef
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrN : r ∣ N := Nat.minFac_dvd N
  have hsq : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hn
  haveI : NeZero r := ⟨hr.ne_zero⟩
  haveI : Fact r.Prime := ⟨hr⟩
  set w := Q.map D hrN ω
  have hw1 : w ^ (N + 1) = 1 := by rw [← map_pow, h1, map_one]
  have hord : orderOf w = N + 1 :=
    orderOf_eq_of_pow_and_pow_div_prime (by omega) hw1
      (fun q hq hqd => by rw [← map_pow]; exact h2 q hq hqd r hr hrN)
  have hu : IsUnit w := IsUnit.of_pow_eq_one hw1 (by omega)
  have h3 : orderOf hu.unit ≤ Fintype.card (Q r D)ˣ := orderOf_le_card_univ
  rw [← orderOf_units, IsUnit.unit_spec, hord] at h3
  have h4 : Fintype.card (Q r D)ˣ < Fintype.card (Q r D) := by
    apply Fintype.card_lt_of_injective_not_surjective (fun v : (Q r D)ˣ => (v : Q r D))
      Units.val_injective
    intro hs
    obtain ⟨v, hv⟩ := hs ⟨0, 0⟩
    have hv' : (v : Q r D) = ⟨0, 0⟩ := hv
    have := v.mul_inv
    rw [hv'] at this
    have hx := congrArg Q.x this
    simp at hx
  rw [card_Q] at h4
  nlinarith

/-! Nat-level arithmetic. -/

def pmul (N D : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + D * (u.2 * v.2)) % N, (u.1 * v.2 + u.2 * v.1) % N)

def ppow (N D : ℕ) (u : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1 % N, 0)
  | f + 1, e => if e = 0 then (1 % N, 0) else
      if e % 2 = 0 then pmul N D (ppow N D u f (e / 2)) (ppow N D u f (e / 2))
      else pmul N D (pmul N D (ppow N D u f (e / 2)) (ppow N D u f (e / 2))) u

def toQ (N D : ℕ) (u : ℕ × ℕ) : Q N D := ⟨u.1, u.2⟩

theorem toQ_pmul (N D : ℕ) (u v : ℕ × ℕ) : toQ N D (pmul N D u v) = toQ N D u * toQ N D v := by
  apply Q.ext <;> simp [toQ, pmul, ZMod.natCast_mod]

theorem toQ_one (N D : ℕ) : toQ N D (1 % N, 0) = 1 := by
  apply Q.ext <;> simp [toQ, ZMod.natCast_mod]

theorem toQ_ppow (N D : ℕ) (u : ℕ × ℕ) : ∀ f e, e < 2 ^ f → toQ N D (ppow N D u f e) = toQ N D u ^ e := by
  intro f
  induction f with
  | zero => intro e he; rw [show e = 0 by simpa using he]; simp [ppow, toQ_one]
  | succ f ih =>
    intro e he
    by_cases h0 : e = 0
    · subst h0; simp [ppow, toQ_one]
    have hs : toQ N D u ^ e = toQ N D u ^ (e / 2) * toQ N D u ^ (e / 2) * toQ N D u ^ (e % 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have ih' := ih (e / 2) (by rw [pow_succ] at he; omega)
    rw [ppow, if_neg h0]
    split_ifs with h2
    · rw [toQ_pmul, ih', hs, h2, pow_zero, mul_one]
    · rw [toQ_pmul, toQ_pmul, ih', hs, show e % 2 = 1 by omega, pow_one]

/-- If the image of `toQ w` in `Q r D` is `1`, then `r ∣ (w.1 + N - 1) % N`. -/
theorem gcd_guard {N D r : ℕ} (hN : 1 ≤ N) (hr : r.Prime) (hrN : r ∣ N) (w : ℕ × ℕ)
    (hg : Nat.gcd ((w.1 + N - 1) % N) N = 1) : Q.map D hrN (toQ N D w) ≠ 1 := by
  intro h
  have hx := congrArg Q.x h
  simp only [map_x, toQ, one_x, map_natCast] at hx
  have h0 : (((w.1 + N - 1) % N : ℕ) : ZMod r) = 0 := by
    have e : (((w.1 + N - 1) % N : ℕ) : ZMod r) = ((w.1 + N - 1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd _ hrN)
    rw [e, Nat.cast_sub (by omega), Nat.cast_add, hx, (ZMod.natCast_eq_zero_iff N r).mpr hrN]
    simp
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.dvd_gcd h0 hrN
  rw [hg] at this
  exact hr.one_lt.ne' (Nat.dvd_one.mp this)


theorem mgen {N D F : ℕ} (u : ℕ × ℕ) (qs : List ℕ) (hN2 : 2 ≤ N) (hF : N + 1 < 2 ^ F)
    (hA : ppow N D u F (N + 1) = (1 % N, 0))
    (hfac : ∀ q, q.Prime → q ∣ N + 1 → q ∈ qs)
    (hg : ∀ q ∈ qs, Nat.gcd (((ppow N D u F ((N + 1) / q)).1 + N - 1) % N) N = 1) :
    N.Prime := by
  refine morrison (toQ N D u) hN2 ?_ ?_
  · rw [← toQ_ppow N D u F (N + 1) hF, hA, toQ_one]
  · intro q hq hqd r hr hrN
    rw [← toQ_ppow N D u F _ (lt_of_le_of_lt (Nat.div_le_self _ _) hF)]
    exact gcd_guard (by omega) hr hrN _ (hg q (hfac q hq hqd))

theorem P127 : Nat.Prime (127 * (4 ^ 12 * 2) - 1) := by
  have hN : 127 * (4 ^ 12 * 2) - 1 = 4261412863 := by norm_num
  rw [hN]
  refine mgen (D := 3) (F := 33) (4261412861, 4261412862) [2, 127] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
  intro q hq h
  have e : 4261412863 + 1 = 2 ^ 25 * 127 := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h); subst this; simp
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; simp

theorem P247 : Nat.Prime (247 * (4 ^ 66 * 2) - 1) := by
  have hN : 247 * (4 ^ 66 * 2) - 1 = 2689591828143097615214512897140695943348223 := by norm_num
  rw [hN]
  refine mgen (D := 3) (F := 142) (1711558436091062118772871843634988327585234, 733525044039026622331230790129280711822243) [2, 13, 19] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
  intro q hq h
  have e : 2689591828143097615214512897140695943348223 + 1 = 2 ^ 133 * 13 * 19 := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h); subst this; simp
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; simp
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; simp

theorem P253 : Nat.Prime (253 * (4 ^ 35 * 2) - 1) := by
  have hN : 253 * (4 ^ 35 * 2) - 1 = 597379360083010119532543 := by norm_num
  rw [hN]
  refine mgen (D := 3) (F := 80) (597379360083010119532541, 597379360083010119532542) [2, 11, 23] (by norm_num) (by norm_num) (by decide +kernel) ?_ (by decide +kernel)
  intro q hq h
  have e : 597379360083010119532543 + 1 = 2 ^ 71 * 11 * 23 := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h); subst this; simp
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; simp
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; simp

end OMA.P_a050412_H1

open OMA.P_a050412_H1 in
theorem OMA.solution : OMA.R_oeis_a050412_R1_H2_R2_H1_R1.H1 := by
  intro n hn _ hodd hmod hne
  obtain ⟨k, rfl⟩ := hodd
  have : ∃ i, k = 3 * i := ⟨k / 3, by omega⟩
  obtain ⟨i, rfl⟩ := this
  have hi1 : 1 ≤ i := by omega
  have hi2 : i ≤ 49 := by omega
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨12, P127⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨66, P247⟩
  · exact ⟨35, P253⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
