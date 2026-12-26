import OMAReductions.R_mo_191889_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Proof of mo-191889.R1.H3.R2.H1 (six prime factors)

If b <= 220261480241 is squarefree with 6 prime factors all congruent to 1 mod 8,
then its four smallest prime factors p1 < p2 < p3 < p4 satisfy
p1 * p2 * p3 * p4 * nextP(p4) * nextP2(p4) <= 220261480241,
leaving exactly 7 four-prime divisors d = p1 * p2 * p3 * p4.

For every such d, M = d^3 > 2 * 1325648472^2, so each lifted fourth root of -1
modulo M has at most one primitive short vector in [-H, H] x (0, H].
Using sign and swap symmetry to fix the root modulo p1 leaves 64 roots per d
(448 Euclid checks total). The single short-vector hit has cofactor divisible by
353 but not 353^2, contradicting that (b/d)^3 * k^2 is powerful.
-/

namespace OMA.P_mo_191889_R1_H3_R2_H1

open OMA.R_mo_191889_R1_H3_R2

private def H : ℕ := 1325648472

private def B6 : ℕ := 220261480241

private def extGcd : ℕ → ℕ → ℕ → ℤ × ℤ
  | 0, _, _ => (0, 0)
  | _ + 1, a, 0 => (if a == 1 then 1 else 0, 0)
  | fuel + 1, a, b =>
    let (x, y) := extGcd fuel b (a % b)
    (y, x - ((a / b : ℕ) : ℤ) * y)

private def modInv (a m : ℕ) : ℕ :=
  let (x, _) := extGcd 100 a m
  ((x % (m : ℤ) + (m : ℤ)) % (m : ℤ)).toNat

private def roots4 (m r : ℕ) : List ℕ :=
  let r3 := (r * r % m) * r % m
  [r, m - r, r3, m - r3]

private def badCandidate (M a u : ℕ) : Bool :=
  let v := a ^ 4 + u ^ 4
  if v % M != 0 then true
  else
    let rem := v / M
    if rem % 2 == 0 then true
    else if rem % 353 == 0 && rem % (353 * 353) != 0 then true
    else false

private def euclidCheck (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, a0, a1, u0, u1 =>
    if a1 ≤ H then
      if a1 == 0 then true
      else if H < u1 then true
      else badCandidate M a1 u1
    else
      let q := a0 / a1
      euclidCheck M fuel a1 (a0 - q * a1) u1 (u0 + q * u1)

private def checkTuple (p1 r1 p2 r2 p3 r3 p4 r4 : ℕ) : Bool :=
  let m1 := p1 ^ 3
  let m2 := p2 ^ 3
  let m3 := p3 ^ 3
  let m4 := p4 ^ 3
  let M := m1 * m2 * m3 * m4
  let q1 := m2 * m3 * m4
  let q2 := m1 * m3 * m4
  let q3 := m1 * m2 * m4
  let q4 := m1 * m2 * m3
  let c1 := q1 * modInv q1 m1
  let c2 := q2 * modInv q2 m2
  let c3 := q3 * modInv q3 m3
  let c4 := q4 * modInv q4 m4
  decide (2 * H ^ 2 < M) &&
  decide (r1 < m1 ∧ (r1 ^ 4 + 1) % m1 = 0) &&
  decide (r2 < m2 ∧ (r2 ^ 4 + 1) % m2 = 0) &&
  decide (r3 < m3 ∧ (r3 ^ 4 + 1) % m3 = 0) &&
  decide (r4 < m4 ∧ (r4 ^ 4 + 1) % m4 = 0) &&
  decide (c1 % m1 = 1 ∧ c1 % q1 = 0) &&
  decide (c2 % m2 = 1 ∧ c2 % q2 = 0) &&
  decide (c3 % m3 = 1 ∧ c3 % q3 = 0) &&
  decide (c4 % m4 = 1 ∧ c4 % q4 = 0) &&
  let b1 := (r1 * c1) % M
  (roots4 m2 r2).all fun s2 =>
    let b12 := (b1 + s2 * c2) % M
    (roots4 m3 r3).all fun s3 =>
      let b123 := (b12 + s3 * c3) % M
      (roots4 m4 r4).all fun s4 =>
        let T := (b123 + s4 * c4) % M
        euclidCheck M 100 M T 0 1

/-- (p, r_lift, nextP, next2P) for all 7 primes < 163 congruent to 1 mod 8. -/
private def p7 : List (ℕ × ℕ × ℕ × ℕ) := [
  (17, 4514, 41, 73),
  (41, 22629, 73, 89),
  (73, 91625, 89, 97),
  (89, 270241, 97, 113),
  (97, 391944, 113, 137),
  (113, 823562, 137, 193),
  (137, 1992655, 193, 233)
]

private theorem euclidCheck_sound {M T : ℕ} {X Y : ℤ}
    (hbig : 2 * (H : ℤ) ^ 2 < (M : ℤ))
    (hXY : (M : ℤ) ∣ X - (T : ℤ) * Y)
    (hX : -(H : ℤ) ≤ X ∧ X ≤ (H : ℤ)) (hXne : X ≠ 0)
    (hY : 0 < Y ∧ Y ≤ (H : ℤ)) (hcop : X.natAbs.Coprime Y.natAbs) :
    ∀ fuel a0 a1 u0 u1 : ℕ, ∀ s : Bool,
      a0 * u1 + a1 * u0 = M → H < a0 → a1 < a0 → 0 < u1 →
      (M : ℤ) ∣ (if s then (a1 : ℤ) - (T : ℤ) * (u1 : ℤ) else (a1 : ℤ) + (T : ℤ) * (u1 : ℤ)) →
      (M : ℤ) ∣ (if s then (a0 : ℤ) + (T : ℤ) * (u0 : ℤ) else (a0 : ℤ) - (T : ℤ) * (u0 : ℤ)) →
      euclidCheck M fuel a0 a1 u0 u1 = true →
      badCandidate M X.natAbs Y.natAbs = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [euclidCheck] at h
  | succ fuel ih =>
    intro a0 a1 u0 u1 s hdet ha0 ha1lt hu1 hca1 hca0 hok
    unfold euclidCheck at hok
    have hdet'0 : (a1 : ℤ) * (u0 : ℤ) + (a0 : ℤ) * (u1 : ℤ) = (M : ℤ) := by
      exact_mod_cast (add_comm (a1 * u0) (a0 * u1)).trans hdet
    split_ifs at hok with hle ha1z hu1gt
    · have hcand := only_candidate_signed (M := (M : ℤ)) (H := (H : ℤ))
        (a := (a1 : ℤ)) (b := (a0 : ℤ)) (u := (u1 : ℤ)) (v := (u0 : ℤ)) (s := s)
        (by decide) hbig (Nat.cast_nonneg _) (by exact_mod_cast hle) (by exact_mod_cast ha0)
        (by exact_mod_cast hu1) (Nat.cast_nonneg _) hdet'0 (T : ℤ)
        hca1 hca0 hXY hX hXne hY hcop
      have ha1_eq : a1 = 0 := beq_iff_eq.mp ha1z
      omega
    · have hcand := only_candidate_signed (M := (M : ℤ)) (H := (H : ℤ))
        (a := (a1 : ℤ)) (b := (a0 : ℤ)) (u := (u1 : ℤ)) (v := (u0 : ℤ)) (s := s)
        (by decide) hbig (Nat.cast_nonneg _) (by exact_mod_cast hle) (by exact_mod_cast ha0)
        (by exact_mod_cast hu1) (Nat.cast_nonneg _) hdet'0 (T : ℤ)
        hca1 hca0 hXY hX hXne hY hcop
      omega
    · have hcand := only_candidate_signed (M := (M : ℤ)) (H := (H : ℤ))
        (a := (a1 : ℤ)) (b := (a0 : ℤ)) (u := (u1 : ℤ)) (v := (u0 : ℤ)) (s := s)
        (by decide) hbig (Nat.cast_nonneg _) (by exact_mod_cast hle) (by exact_mod_cast ha0)
        (by exact_mod_cast hu1) (Nat.cast_nonneg _) hdet'0 (T : ℤ)
        hca1 hca0 hXY hX hXne hY hcop
      have hXeq : X.natAbs = a1 := by simpa using hcand.1
      have hYeq : Y.natAbs = u1 := by have := hcand.2.1; omega
      rwa [hXeq, hYeq]
    · set q := a0 / a1
      have hqle : q * a1 ≤ a0 := Nat.div_mul_le_self a0 a1
      have hdet' : a1 * (u0 + q * u1) + (a0 - q * a1) * u1 = M := by
        have h1 : (a0 - q * a1) * u1 + q * a1 * u1 = a0 * u1 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hqle]
        linarith
      have ha1pos : 0 < a1 := by
        have hHpos : 0 < H := by decide
        omega
      have hqpos : 0 < q := Nat.div_pos (by omega) ha1pos
      have hu2pos : 0 < u0 + q * u1 := Nat.add_pos_right u0 (Nat.mul_pos hqpos hu1)
      have hrem_lt : a0 - q * a1 < a1 := by
        have hdm : a1 * q + a0 % a1 = a0 := Nat.div_add_mod a0 a1
        have hmlt : a0 % a1 < a1 := Nat.mod_lt a0 ha1pos
        have hmul : q * a1 = a1 * q := Nat.mul_comm q a1
        omega
      have hsub_cast : ((a0 - q * a1 : ℕ) : ℤ) = (a0 : ℤ) - (q : ℤ) * (a1 : ℤ) := by
        rw [Nat.cast_sub hqle]; push_cast; ring
      have hca0' : (M : ℤ) ∣ (if !s then (a1 : ℤ) + (T : ℤ) * (u1 : ℤ) else (a1 : ℤ) - (T : ℤ) * (u1 : ℤ)) := by
        cases s <;> simpa using hca1
      have hca1' : (M : ℤ) ∣ (if !s then ((a0 - q * a1 : ℕ) : ℤ) - (T : ℤ) * ((u0 + q * u1 : ℕ) : ℤ)
          else ((a0 - q * a1 : ℕ) : ℤ) + (T : ℤ) * ((u0 + q * u1 : ℕ) : ℤ)) := by
        rw [hsub_cast]; push_cast
        cases s
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [Bool.false_eq_true, ↓reduceIte] at hca0 hca1
          have h := dvd_sub hca0 (dvd_mul_of_dvd_right hca1 (q : ℤ))
          have hr : (a0 : ℤ) - (T : ℤ) * (u0 : ℤ) - (q : ℤ) * ((a1 : ℤ) + (T : ℤ) * (u1 : ℤ)) =
              (a0 : ℤ) - (q : ℤ) * (a1 : ℤ) - (T : ℤ) * ((u0 : ℤ) + (q : ℤ) * (u1 : ℤ)) := by ring
          rwa [hr] at h
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [↓reduceIte] at hca0 hca1
          have h := dvd_sub hca0 (dvd_mul_of_dvd_right hca1 (q : ℤ))
          have hr : (a0 : ℤ) + (T : ℤ) * (u0 : ℤ) - (q : ℤ) * ((a1 : ℤ) - (T : ℤ) * (u1 : ℤ)) =
              (a0 : ℤ) - (q : ℤ) * (a1 : ℤ) + (T : ℤ) * ((u0 : ℤ) + (q : ℤ) * (u1 : ℤ)) := by ring
          rwa [hr] at h
      exact ih a1 (a0 - q * a1) u1 (u0 + q * u1) (!s) hdet' (by omega) hrem_lt hu2pos hca1' hca0' hok

private theorem badCandidate_false {M c k a u : ℕ} (hMpos : 0 < M) (hodd_c : Odd c) (hodd_k : Odd k)
    (heq : a ^ 4 + u ^ 4 = M * (c ^ 3 * k ^ 2)) (hbad : badCandidate M a u = true) : False := by
  unfold badCandidate at hbad
  have hmod0 : (a ^ 4 + u ^ 4) % M = 0 := by rw [heq, Nat.mul_mod_right]
  have hdiv : (a ^ 4 + u ^ 4) / M = c ^ 3 * k ^ 2 := by rw [heq, Nat.mul_div_right _ hMpos]
  simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv] at hbad
  split_ifs at hbad with h2 h353
  · have hev : Even (c ^ 3 * k ^ 2) := Nat.even_iff.mpr (beq_iff_eq.mp h2)
    have hodd : Odd (c ^ 3 * k ^ 2) := (hodd_c.pow).mul (hodd_k.pow)
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h353
    exact not_powerful_of_prime_exact (by norm_num : Nat.Prime 353)
      (Nat.dvd_of_mod_eq_zero h353.1)
      (fun h => h353.2 (Nat.mod_eq_zero_of_dvd (by simpa [pow_two] using h))) rfl

private theorem root_lift_mem {p r T : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hr_lt : r < p ^ 3) (hr4 : (r ^ 4 + 1) % p ^ 3 = 0)
    (hT4 : p ^ 3 ∣ T ^ 4 + 1) :
    ∃ s ∈ roots4 (p ^ 3) r, T ≡ s [MOD p ^ 3] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm_pos : 0 < p ^ 3 := pow_pos hp.pos 3
  have hr4_dvd : p ^ 3 ∣ r ^ 4 + 1 := Nat.dvd_of_mod_eq_zero hr4
  have hr_p : p ∣ r ^ 4 + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hr4_dvd
  have hT_p : p ∣ T ^ 4 + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hT4
  have hr_z : (r : ZMod p) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (r ^ 4 + 1) p).mpr hr_p
    push_cast at h; linear_combination h
  have hT_z : (T : ZMod p) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (T ^ 4 + 1) p).mpr hT_p
    push_cast at h; linear_combination h
  have hnot_p : ¬ p ∣ r := by
    intro hpr
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_pow hpr (by decide : 4 ≠ 0))).mpr hr_p
    exact hp.not_dvd_one h1
  have hr3_def : ((r * r % p ^ 3) * r % p ^ 3) ≡ r ^ 3 [MOD p ^ 3] := by
    change ((r * r % p ^ 3) * r % p ^ 3) % p ^ 3 = r ^ 3 % p ^ 3
    rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show r * r * r = r ^ 3 by ring]
  have hlift (s : ℕ) (hs4 : p ^ 3 ∣ s ^ 4 + 1)
      (hagree : (T : ZMod p) = (s : ZMod p)) : T ≡ s [MOD p ^ 3] := by
    have hns : ¬ p ∣ s := by
      intro hps
      have hp1 : p ∣ s ^ 4 + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hs4
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hps (by decide : 4 ≠ 0))).mpr hp1)
    have hfour : T ^ 4 ≡ s ^ 4 [MOD p ^ 3] :=
      Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr hT4).trans (Nat.modEq_zero_iff_dvd.mpr hs4).symm)
    exact lift_unique_pow hp hodd hns ((ZMod.natCast_eq_natCast_iff T s p).mp hagree) hfour
  have hneg_dvd (s : ℕ) (hs_le : s ≤ p ^ 3) (hs4 : p ^ 3 ∣ s ^ 4 + 1) :
      p ^ 3 ∣ (p ^ 3 - s) ^ 4 + 1 := by
    have hcast : ((p ^ 3 - s : ℕ) : ZMod (p ^ 3)) = -(s : ZMod (p ^ 3)) := by
      rw [Nat.cast_sub hs_le, ZMod.natCast_self, zero_sub]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [hcast]
    have hs_z : (s : ZMod (p ^ 3)) ^ 4 + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (s ^ 4 + 1) (p ^ 3)).mpr hs4
    linear_combination hs_z
  set r3 := (r * r % p ^ 3) * r % p ^ 3
  have hr3_lt : r3 < p ^ 3 := Nat.mod_lt _ hm_pos
  have hr3_dvd : p ^ 3 ∣ r3 ^ 4 + 1 := by
    have h1 : r3 ^ 4 + 1 ≡ (r ^ 3) ^ 4 + 1 [MOD p ^ 3] := (hr3_def.pow 4).add_right 1
    apply Nat.modEq_zero_iff_dvd.mp
    apply h1.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    have hz : ((r ^ 3) ^ 4 + 1 : ZMod (p ^ 3)) = 0 := by
      have h : (r : ZMod (p ^ 3)) ^ 4 = -1 := by
        have h0 := (ZMod.natCast_eq_zero_iff (r ^ 4 + 1) (p ^ 3)).mpr hr4_dvd
        push_cast at h0; linear_combination h0
      rw [← pow_mul, show 3 * 4 = 4 * 3 by decide, pow_mul, h]; norm_num
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  have hneg_cast (s : ℕ) (hs_le : s ≤ p ^ 3) : ((p ^ 3 - s : ℕ) : ZMod p) = -(s : ZMod p) := by
    rw [Nat.cast_sub hs_le]
    have hp0 : ((p ^ 3 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self p (by decide : 3 ≠ 0))
    rw [hp0, zero_sub]
  have hr3_cast : (r3 : ZMod p) = (r : ZMod p) ^ 3 := by
    have hmodp : r3 ≡ r ^ 3 [MOD p] := hr3_def.of_dvd (dvd_pow_self p (by decide : 3 ≠ 0))
    have := (ZMod.natCast_eq_natCast_iff r3 (r ^ 3) p).mpr hmodp
    simpa using this
  rcases four_roots_field hT_z hr_z with h | h | h | h
  · exact ⟨r, by simp [roots4], hlift r hr4_dvd h⟩
  · refine ⟨p ^ 3 - r, by simp [roots4], hlift (p ^ 3 - r) (hneg_dvd r hr_lt.le hr4_dvd) ?_⟩
    rw [hneg_cast r hr_lt.le]; exact h
  · exact ⟨r3, by simp [roots4, r3], hlift r3 hr3_dvd (h.trans hr3_cast.symm)⟩
  · refine ⟨p ^ 3 - r3, by simp [roots4, r3], hlift (p ^ 3 - r3) (hneg_dvd r3 hr3_lt.le hr3_dvd) ?_⟩
    rw [hneg_cast r3 hr3_lt.le, hr3_cast]; exact h

set_option maxHeartbeats 800000 in
private theorem exclude_tuple {p1 r1 p2 r2 p3 r3 p4 r4 b k x y : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (ho1 : p1 ≠ 2) (ho2 : p2 ≠ 2) (ho3 : p3 ≠ 2) (ho4 : p4 ≠ 2)
    (hdvd : p1 * p2 * p3 * p4 ∣ b) (hodd_b : Odd b) (hodd_k : Odd k)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ H) (hcop : x.Coprime y)
    (heq : x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2)
    (hcheck : checkTuple p1 r1 p2 r2 p3 r3 p4 r4 = true) : False := by
  unfold checkTuple at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbig, hr1_lt, hr1_4⟩, hr2_lt, hr2_4⟩, hr3_lt, hr3_4⟩, hr4_lt, hr4_4⟩,
    hc1_1, hc1_0⟩, hc2_1, hc2_0⟩, hc3_1, hc3_0⟩, hc4_1, hc4_0⟩, hall⟩ := hcheck
  set m1 := p1 ^ 3
  set m2 := p2 ^ 3
  set m3 := p3 ^ 3
  set m4 := p4 ^ 3
  set d := p1 * p2 * p3 * p4
  set M := m1 * m2 * m3 * m4
  have hMd : M = d ^ 3 := by dsimp [M, d, m1, m2, m3, m4]; ring
  obtain ⟨c, hbc⟩ := hdvd
  have hodd_c : Odd c := by
    rw [hbc] at hodd_b
    exact (Nat.odd_mul.mp hodd_b).2
  have hMpos : 0 < M := by
    have := pow_pos hp1.pos 3; have := pow_pos hp2.pos 3
    have := pow_pos hp3.pos 3; have := pow_pos hp4.pos 3
    positivity
  have hMeq : x ^ 4 + y ^ 4 = M * (c ^ 3 * k ^ 2) := by
    rw [heq, hbc, hMd]; ring
  obtain ⟨t, ht_lt, ht4, hxy_t⟩ := fourth_root_slope hMpos hcop ⟨c ^ 3 * k ^ 2, hMeq⟩
  let _ : Fact p1.Prime := ⟨hp1⟩
  have hm1_M : m1 ∣ M := by dsimp [M]; exact ⟨m2 * m3 * m4, by ring⟩
  have hp1_M : p1 ∣ M := (dvd_pow_self p1 (by decide : 3 ≠ 0)).trans hm1_M
  have hr1_p : p1 ∣ r1 ^ 4 + 1 := (dvd_pow_self p1 (by decide : 3 ≠ 0)).trans (Nat.dvd_of_mod_eq_zero hr1_4)
  have ht_p : p1 ∣ t ^ 4 + 1 := hp1_M.trans ht4
  have hr1_z : (r1 : ZMod p1) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (r1 ^ 4 + 1) p1).mpr hr1_p
    push_cast at h; linear_combination h
  have ht_z : (t : ZMod p1) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (t ^ 4 + 1) p1).mpr ht_p
    push_cast at h; linear_combination h
  have hnorm : ∃ (T : ℕ) (X Y : ℤ),
      T < M ∧ M ∣ T ^ 4 + 1 ∧ (T : ZMod p1) = (r1 : ZMod p1) ∧
      (M : ℤ) ∣ X - (T : ℤ) * Y ∧
      (-(H : ℤ) ≤ X ∧ X ≤ (H : ℤ)) ∧ X ≠ 0 ∧ (0 < Y ∧ Y ≤ (H : ℤ)) ∧
      X.natAbs.Coprime Y.natAbs ∧ X.natAbs ^ 4 + Y.natAbs ^ 4 = x ^ 4 + y ^ 4 := by
    have ht_zM : (t : ZMod M) ^ 4 = -1 := by
      have h := (ZMod.natCast_eq_zero_iff (t ^ 4 + 1) M).mpr ht4
      push_cast at h; linear_combination h
    have hxy_zM : (M : ℤ) ∣ (x : ℤ) - (t : ℤ) * (y : ℤ) := by
      have := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hxy_t.symm)
      simpa using this
    have ht_pos : 0 < t := by
      by_contra! h0
      have htz : t = 0 := by omega
      rw [htz] at ht4
      have : M ∣ 1 := by simpa using ht4
      have := Nat.le_of_dvd (by decide) this
      have : 1 < M := by nlinarith [show 0 < H by decide]
      omega
    rcases four_roots_field ht_z hr1_z with h | h | h | h
    · refine ⟨t, x, y, ht_lt, ht4, h, hxy_zM, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
        by simpa using hcop, by simp⟩
    · refine ⟨M - t, -(x : ℤ), y, by omega, ?_, ?_, ?_, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
        by simpa using hcop, by simp⟩
      · apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_sub ht_lt.le, ZMod.natCast_self, zero_sub]
        have : (-(t : ZMod M)) ^ 4 + 1 = (t : ZMod M) ^ 4 + 1 := by ring
        rw [this, ht_zM]; norm_num
      · rw [Nat.cast_sub ht_lt.le, (ZMod.natCast_eq_zero_iff M p1).mpr hp1_M, zero_sub, h, neg_neg]
      · rw [Nat.cast_sub ht_lt.le]
        have h1 : -(x : ℤ) - ((M : ℤ) - (t : ℤ)) * (y : ℤ) = -((x : ℤ) - (t : ℤ) * (y : ℤ)) - (M : ℤ) * (y : ℤ) := by ring
        rw [h1]; exact dvd_sub (dvd_neg.mpr hxy_zM) (dvd_mul_right _ _)
    · set T := t ^ 3 % M
      have hT_zM : (T : ZMod M) = (t : ZMod M) ^ 3 := by
        simp [T]
      refine ⟨T, -(y : ℤ), x, Nat.mod_lt _ hMpos, ?_, ?_, ?_, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
        by simpa using hcop.symm, by simp [add_comm]⟩
      · apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hT_zM, ← pow_mul, show 3 * 4 = 4 * 3 by decide, pow_mul, ht_zM]
        norm_num
      · have hTp : T ≡ t ^ 3 [MOD p1] := (Nat.mod_modEq (t ^ 3) M).of_dvd hp1_M
        have hTz : (T : ZMod p1) = (t : ZMod p1) ^ 3 := by
          simpa using (ZMod.natCast_eq_natCast_iff T (t ^ 3) p1).mpr hTp
        rw [hTz, h, ← pow_mul, show 3 * 3 = 4 * 2 + 1 by decide, pow_add, pow_mul, hr1_z]
        norm_num
      · have hTM : (M : ℤ) ∣ (T : ℤ) - (t : ℤ) ^ 3 := by
          have hmeq : (t ^ 3 : ℕ) ≡ T [MOD M] := (Nat.mod_modEq (t ^ 3) M).symm
          have hzd := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmeq)
          push_cast at hzd
          exact hzd
        have h1 : -(y : ℤ) - (T : ℤ) * (x : ℤ) =
            -((t : ℤ) ^ 3 * ((x : ℤ) - (t : ℤ) * (y : ℤ))) - (y : ℤ) * ((t : ℤ) ^ 4 + 1) -
            ((T : ℤ) - (t : ℤ) ^ 3) * (x : ℤ) := by ring
        rw [h1]
        have ht4z : (M : ℤ) ∣ (t : ℤ) ^ 4 + 1 := by exact_mod_cast ht4
        exact dvd_sub (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right hxy_zM _))
          (dvd_mul_of_dvd_right ht4z _)) (dvd_mul_of_dvd_left hTM _)
    · set T0 := t ^ 3 % M
      set T := (M - T0) % M
      have hT0_le : T0 ≤ M := (Nat.mod_lt _ hMpos).le
      have hT_zM : (T : ZMod M) = -((t : ZMod M) ^ 3) := by
        rw [show T = (M - T0) % M from rfl, ZMod.natCast_mod, Nat.cast_sub hT0_le,
          ZMod.natCast_self, zero_sub, show T0 = t ^ 3 % M from rfl, ZMod.natCast_mod]
        push_cast; rfl
      refine ⟨T, y, x, Nat.mod_lt _ hMpos, ?_, ?_, ?_, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
        by simpa using hcop.symm, by simp [add_comm]⟩
      · apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hT_zM]
        have : (-((t : ZMod M) ^ 3)) ^ 4 = ((t : ZMod M) ^ 4) ^ 3 := by ring
        rw [this, ht_zM]; norm_num
      · have hTp1 : T ≡ M - T0 [MOD p1] := (Nat.mod_modEq (M - T0) M).of_dvd hp1_M
        have hT0p1 : T0 ≡ t ^ 3 [MOD p1] := (Nat.mod_modEq (t ^ 3) M).of_dvd hp1_M
        have hTz : (T : ZMod p1) = -((t : ZMod p1) ^ 3) := by
          rw [(ZMod.natCast_eq_natCast_iff T (M - T0) p1).mpr hTp1, Nat.cast_sub hT0_le,
            (ZMod.natCast_eq_zero_iff M p1).mpr hp1_M, zero_sub,
            (ZMod.natCast_eq_natCast_iff T0 (t ^ 3) p1).mpr hT0p1]
          push_cast; rfl
        rw [hTz, h]
        have : -((-((r1 : ZMod p1) ^ 3)) ^ 3) = ((r1 : ZMod p1) ^ 4) ^ 2 * (r1 : ZMod p1) := by ring
        rw [this, hr1_z]; norm_num
      · have hTM : (M : ℤ) ∣ (T : ℤ) + (t : ℤ) ^ 3 := by
          have h1 : (M : ℤ) ∣ (T : ℤ) - ((M - T0 : ℕ) : ℤ) := by
            have hmeq : (M - T0 : ℕ) ≡ T [MOD M] := (Nat.mod_modEq (M - T0) M).symm
            exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmeq)
          have h2 : (M : ℤ) ∣ (T0 : ℤ) - (t : ℤ) ^ 3 := by
            have hmeq : (t ^ 3 : ℕ) ≡ T0 [MOD M] := (Nat.mod_modEq (t ^ 3) M).symm
            have hzd := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmeq)
            push_cast at hzd
            exact hzd
          have h3 : (T : ℤ) + (t : ℤ) ^ 3 = ((T : ℤ) - ((M - T0 : ℕ) : ℤ)) + (M : ℤ) - ((T0 : ℤ) - (t : ℤ) ^ 3) := by
            rw [Nat.cast_sub hT0_le]; ring
          rw [h3]; exact dvd_sub (dvd_add h1 dvd_rfl) h2
        have h1 : (y : ℤ) - (T : ℤ) * (x : ℤ) =
            (t : ℤ) ^ 3 * ((x : ℤ) - (t : ℤ) * (y : ℤ)) + (y : ℤ) * ((t : ℤ) ^ 4 + 1) -
            ((T : ℤ) + (t : ℤ) ^ 3) * (x : ℤ) := by ring
        rw [h1]
        have ht4z : (M : ℤ) ∣ (t : ℤ) ^ 4 + 1 := by exact_mod_cast ht4
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hxy_zM _) (dvd_mul_of_dvd_right ht4z _))
          (dvd_mul_of_dvd_left hTM _)
  obtain ⟨T, X, Y, hT_lt, hT4, hT_r1, hXY_T, hX, hXne, hY, hcopXY, hpowXY⟩ := hnorm
  have hT_m1 : T ≡ r1 [MOD m1] := by
    have hnr1 : ¬ p1 ∣ r1 := by
      intro hpr
      exact hp1.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hpr (by decide : 4 ≠ 0))).mpr hr1_p)
    have hfour : T ^ 4 ≡ r1 ^ 4 [MOD m1] :=
      Nat.ModEq.add_right_cancel' 1
        ((Nat.modEq_zero_iff_dvd.mpr (hm1_M.trans hT4)).trans
          (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hr1_4)).symm)
    exact lift_unique_pow hp1 ho1 hnr1 ((ZMod.natCast_eq_natCast_iff T r1 p1).mp hT_r1) hfour
  have hm2_M : m2 ∣ M := by dsimp [M]; exact ⟨m1 * m3 * m4, by ring⟩
  have hm3_M : m3 ∣ M := by dsimp [M]; exact ⟨m1 * m2 * m4, by ring⟩
  have hm4_M : m4 ∣ M := by dsimp [M]; exact ⟨m1 * m2 * m3, by ring⟩
  obtain ⟨s2, hs2_mem, hT_m2⟩ := root_lift_mem hp2 ho2 hr2_lt hr2_4 (hm2_M.trans hT4)
  obtain ⟨s3, hs3_mem, hT_m3⟩ := root_lift_mem hp3 ho3 hr3_lt hr3_4 (hm3_M.trans hT4)
  obtain ⟨s4, hs4_mem, hT_m4⟩ := root_lift_mem hp4 ho4 hr4_lt hr4_4 (hm4_M.trans hT4)
  set q1 := m2 * m3 * m4
  set q2 := m1 * m3 * m4
  set q3 := m1 * m2 * m4
  set q4 := m1 * m2 * m3
  set c1 := q1 * modInv q1 m1
  set c2 := q2 * modInv q2 m2
  set c3 := q3 * modInv q3 m3
  set c4 := q4 * modInv q4 m4
  set T' := (((r1 * c1 % M + s2 * c2) % M + s3 * c3) % M + s4 * c4) % M
  have hT'_mod : T' ≡ r1 * c1 + s2 * c2 + s3 * c3 + s4 * c4 [MOD M] := by
    change T' % M = (r1 * c1 + s2 * c2 + s3 * c3 + s4 * c4) % M
    dsimp [T']
    simp [Nat.add_mod]
  have hc_mod (c' m q : ℕ) (hm1' : 1 < m) (h1 : c' % m = 1) (h0 : c' % q = 0) :
      c' ≡ 1 [MOD m] ∧ c' ≡ 0 [MOD q] :=
    ⟨by change c' % m = 1 % m; rw [h1, Nat.mod_eq_of_lt hm1'], h0⟩
  have hm1_gt : 1 < m1 := one_lt_pow₀ hp1.one_lt (by decide)
  have hm2_gt : 1 < m2 := one_lt_pow₀ hp2.one_lt (by decide)
  have hm3_gt : 1 < m3 := one_lt_pow₀ hp3.one_lt (by decide)
  have hm4_gt : 1 < m4 := one_lt_pow₀ hp4.one_lt (by decide)
  obtain ⟨h11, h10⟩ := hc_mod c1 m1 q1 hm1_gt hc1_1 hc1_0
  obtain ⟨h21, h20⟩ := hc_mod c2 m2 q2 hm2_gt hc2_1 hc2_0
  obtain ⟨h31, h30⟩ := hc_mod c3 m3 q3 hm3_gt hc3_1 hc3_0
  obtain ⟨h41, h40⟩ := hc_mod c4 m4 q4 hm4_gt hc4_1 hc4_0
  have hT'_m1 : T' ≡ r1 [MOD m1] := by
    have h0 := hT'_mod.of_dvd hm1_M
    have h2 : c2 ≡ 0 [MOD m1] := h20.of_dvd (by dsimp [q2]; exact ⟨m3 * m4, by ring⟩)
    have h3 : c3 ≡ 0 [MOD m1] := h30.of_dvd (by dsimp [q3]; exact ⟨m2 * m4, by ring⟩)
    have h4 : c4 ≡ 0 [MOD m1] := h40.of_dvd (by dsimp [q4]; exact ⟨m2 * m3, by ring⟩)
    have hsum := (((h11.mul_left r1).add (h2.mul_left s2)).add (h3.mul_left s3)).add (h4.mul_left s4)
    simpa using h0.trans hsum
  have hT'_m2 : T' ≡ s2 [MOD m2] := by
    have h0 := hT'_mod.of_dvd hm2_M
    have h1 : c1 ≡ 0 [MOD m2] := h10.of_dvd (by dsimp [q1]; exact ⟨m3 * m4, by ring⟩)
    have h3 : c3 ≡ 0 [MOD m2] := h30.of_dvd (by dsimp [q3]; exact ⟨m1 * m4, by ring⟩)
    have h4 : c4 ≡ 0 [MOD m2] := h40.of_dvd (by dsimp [q4]; exact ⟨m1 * m3, by ring⟩)
    have hsum := (((h1.mul_left r1).add (h21.mul_left s2)).add (h3.mul_left s3)).add (h4.mul_left s4)
    simpa using h0.trans hsum
  have hT'_m3 : T' ≡ s3 [MOD m3] := by
    have h0 := hT'_mod.of_dvd hm3_M
    have h1 : c1 ≡ 0 [MOD m3] := h10.of_dvd (by dsimp [q1]; exact ⟨m2 * m4, by ring⟩)
    have h2 : c2 ≡ 0 [MOD m3] := h20.of_dvd (by dsimp [q2]; exact ⟨m1 * m4, by ring⟩)
    have h4 : c4 ≡ 0 [MOD m3] := h40.of_dvd (by dsimp [q4]; exact ⟨m1 * m2, by ring⟩)
    have hsum := (((h1.mul_left r1).add (h2.mul_left s2)).add (h31.mul_left s3)).add (h4.mul_left s4)
    simpa using h0.trans hsum
  have hT'_m4 : T' ≡ s4 [MOD m4] := by
    have h0 := hT'_mod.of_dvd hm4_M
    have h1 : c1 ≡ 0 [MOD m4] := h10.of_dvd (by dsimp [q1]; exact ⟨m2 * m3, by ring⟩)
    have h2 : c2 ≡ 0 [MOD m4] := h20.of_dvd (by dsimp [q2]; exact ⟨m1 * m3, by ring⟩)
    have h3 : c3 ≡ 0 [MOD m4] := h30.of_dvd (by dsimp [q3]; exact ⟨m1 * m2, by ring⟩)
    have hsum := (((h1.mul_left r1).add (h2.mul_left s2)).add (h3.mul_left s3)).add (h41.mul_left s4)
    simpa using h0.trans hsum
  have hcp (a b' : ℕ) (ha : a.Prime) (hb' : b'.Prime) (hlt : a < b') : (a ^ 3).Coprime (b' ^ 3) :=
    ((ha.coprime_iff_not_dvd.mpr (fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq ha hb').mp hd; omega)).pow_left 3).pow_right 3
  have h12c := hcp p1 p2 hp1 hp2 h12
  have h13c := hcp p1 p3 hp1 hp3 (h12.trans h23)
  have h14c := hcp p1 p4 hp1 hp4 ((h12.trans h23).trans h34)
  have h23c := hcp p2 p3 hp2 hp3 h23
  have h24c := hcp p2 p4 hp2 hp4 (h23.trans h34)
  have h34c := hcp p3 p4 hp3 hp4 h34
  have hT_eq_T' : T = T' := by
    have hm12 : T ≡ T' [MOD m1 * m2] := (Nat.modEq_and_modEq_iff_modEq_mul h12c).mp ⟨hT_m1.trans hT'_m1.symm, hT_m2.trans hT'_m2.symm⟩
    have hm123 : T ≡ T' [MOD m1 * m2 * m3] := (Nat.modEq_and_modEq_iff_modEq_mul (h13c.mul_left h23c)).mp ⟨hm12, hT_m3.trans hT'_m3.symm⟩
    have hmM : T ≡ T' [MOD M] := (Nat.modEq_and_modEq_iff_modEq_mul ((h14c.mul_left h24c).mul_left h34c)).mp ⟨hm123, hT_m4.trans hT'_m4.symm⟩
    have hT'_lt : T' < M := Nat.mod_lt _ hMpos
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hT_lt, Nat.mod_eq_of_lt hT'_lt] using hmM
  have heuc : euclidCheck M 100 M T 0 1 = true := by
    rw [hT_eq_T']
    have h2 := List.all_eq_true.mp hall s2 hs2_mem
    have h3 := List.all_eq_true.mp h2 s3 hs3_mem
    exact List.all_eq_true.mp h3 s4 hs4_mem
  have hbad := euclidCheck_sound (M := M) (T := T) (X := X) (Y := Y)
    (by exact_mod_cast hbig) hXY_T hX hXne hY hcopXY 100 M T 0 1 true
    (by ring) (by nlinarith [show 0 < H by decide]) hT_lt (by decide)
    (by simp) (by simp) heuc
  exact badCandidate_false hMpos hodd_c hodd_k (hpowXY.trans hMeq) hbad

set_option maxHeartbeats 2000000 in
private theorem all_p7_checked :
    p7.all (fun e1 =>
      p7.all (fun e2 =>
        p7.all (fun e3 =>
          p7.all (fun e4 =>
            if decide (e1.1 < e2.1 ∧ e2.1 < e3.1 ∧ e3.1 < e4.1 ∧
                e1.1 * e2.1 * e3.1 * e4.1 * e4.2.2.1 * e4.2.2.2 ≤ B6) then
              checkTuple e1.1 e1.2.1 e2.1 e2.2.1 e3.1 e3.2.1 e4.1 e4.2.1
            else true)))) = true := by
  decide +kernel

private theorem p7_complete :
    ∀ p : Fin 163, p.val.Prime → p.val % 8 = 1 → ∃ e ∈ p7, e.1 = p.val := by decide +kernel

private theorem p7_next1 :
    ∀ e ∈ p7, ∀ q : Fin 194, e.1 < q.val → q.val < e.2.2.1 → q.val.Prime → q.val % 8 = 1 → False := by
  decide +kernel

private theorem p7_next2 :
    ∀ e ∈ p7, ∀ q : Fin 234, e.2.2.1 < q.val → q.val < e.2.2.2 → q.val.Prime → q.val % 8 = 1 → False := by
  decide +kernel

private theorem p7_bounds : ∀ e ∈ p7, e.2.2.1 ≤ 193 ∧ e.2.2.2 ≤ 233 := by decide +kernel

end OMA.P_mo_191889_R1_H3_R2_H1

theorem OMA.solution : OMA.R_mo_191889_R1_H3_R2.H1 := by
  intro b k x y _ hb hcard hsq hres hk17 kres hfilt _ hx hxy hy hcop heq _
  let l := b.primeFactors.sort (· ≤ ·)
  have hlen : l.length = 6 := by rw [Finset.length_sort]; exact hcard
  have hnd : l.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hlt : l.Pairwise (· < ·) := (Finset.pairwise_sort b.primeFactors (· ≤ ·)).and hnd |>.imp
    (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)
  have hmem : ∀ p ∈ l, p.Prime ∧ p % 8 = 1 := by
    intro p hp
    have hpf : p ∈ b.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact ⟨(Nat.mem_primeFactors.mp hpf).1, hres p hpf⟩
  have hprod : l.prod = b := by
    have hperm : l.Perm b.primeFactors.toList := b.primeFactors.sort_perm_toList (· ≤ ·)
    rw [hperm.prod_eq, Finset.prod_toList]
    exact Nat.prod_primeFactors_of_squarefree hsq
  rcases l with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩
  all_goals simp at hlen
  simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hlt
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := hlt
  have hp1 := hmem p1 (by simp)
  have hp2 := hmem p2 (by simp)
  have hp3 := hmem p3 (by simp)
  have hp4 := hmem p4 (by simp)
  have hp5 := hmem p5 (by simp)
  have hp6 := hmem p6 (by simp)
  have hodd_b : Odd b := Nat.odd_iff.mpr (by omega)
  have hodd_k : Odd k := by
    rcases Nat.even_or_odd k with hev | hod
    · have h2k : 2 ∣ k := even_iff_two_dvd.mp hev
      have h2m : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2k, by omega⟩
      have := kres 2 h2m
      omega
    · exact hod
  have hsm3 : ∀ p : Fin 74, p.val.Prime → p.val % 8 = 1 → p.val = 17 ∨ p.val = 41 ∨ p.val = 73 := by
    decide +kernel
  have hlb1 : 17 ≤ p1 := by
    by_contra! h; have := hsm3 ⟨p1, by omega⟩ hp1.1 hp1.2; dsimp at this; omega
  have hlb2 : 41 ≤ p2 := by
    by_contra! h; have := hsm3 ⟨p2, by omega⟩ hp2.1 hp2.2; dsimp at this; omega
  have hlb3 : 73 ≤ p3 := by
    by_contra! h; have := hsm3 ⟨p3, by omega⟩ hp3.1 hp3.2; dsimp at this; omega
  have hp4_lt : p4 < 163 := by
    by_contra! hge
    have : 17 * (41 * (73 * (163 * (163 * 163)))) ≤ p1 * (p2 * (p3 * (p4 * (p5 * p6)))) := by
      gcongr <;> omega
    omega
  obtain ⟨e1, he1m, he1eq⟩ := OMA.P_mo_191889_R1_H3_R2_H1.p7_complete ⟨p1, by omega⟩ hp1.1 hp1.2
  obtain ⟨e2, he2m, he2eq⟩ := OMA.P_mo_191889_R1_H3_R2_H1.p7_complete ⟨p2, by omega⟩ hp2.1 hp2.2
  obtain ⟨e3, he3m, he3eq⟩ := OMA.P_mo_191889_R1_H3_R2_H1.p7_complete ⟨p3, by omega⟩ hp3.1 hp3.2
  obtain ⟨e4, he4m, he4eq⟩ := OMA.P_mo_191889_R1_H3_R2_H1.p7_complete ⟨p4, hp4_lt⟩ hp4.1 hp4.2
  dsimp at he1eq he2eq he3eq he4eq
  have hbnds := OMA.P_mo_191889_R1_H3_R2_H1.p7_bounds e4 he4m
  have hp5_ge : e4.2.2.1 ≤ p5 := by
    by_contra! hlt5
    exact OMA.P_mo_191889_R1_H3_R2_H1.p7_next1 e4 he4m ⟨p5, by omega⟩
      (by dsimp; omega) (by dsimp; omega) hp5.1 hp5.2
  have hp6_ge : e4.2.2.2 ≤ p6 := by
    by_contra! hlt6
    exact OMA.P_mo_191889_R1_H3_R2_H1.p7_next2 e4 he4m ⟨p6, by omega⟩
      (by dsimp; omega) (by dsimp; omega) hp6.1 hp6.2
  have hbnd : e1.1 * e2.1 * e3.1 * e4.1 * e4.2.2.1 * e4.2.2.2 ≤ OMA.P_mo_191889_R1_H3_R2_H1.B6 := by
    have hle : p1 * p2 * p3 * p4 * e4.2.2.1 * e4.2.2.2 ≤ p1 * (p2 * (p3 * (p4 * (p5 * p6)))) := by
      have : p1 * p2 * p3 * p4 * e4.2.2.1 * e4.2.2.2 = p1 * (p2 * (p3 * (p4 * (e4.2.2.1 * e4.2.2.2)))) := by ring
      rw [this]
      gcongr
    rw [he1eq, he2eq, he3eq, he4eq]
    dsimp [OMA.P_mo_191889_R1_H3_R2_H1.B6]
    omega
  have hall := OMA.P_mo_191889_R1_H3_R2_H1.all_p7_checked
  have s1 := List.all_eq_true.mp hall e1 he1m
  have s2 := List.all_eq_true.mp s1 e2 he2m
  have s3 := List.all_eq_true.mp s2 e3 he3m
  have s4 := List.all_eq_true.mp s3 e4 he4m
  have hcond : e1.1 < e2.1 ∧ e2.1 < e3.1 ∧ e3.1 < e4.1 ∧
      e1.1 * e2.1 * e3.1 * e4.1 * e4.2.2.1 * e4.2.2.2 ≤ OMA.P_mo_191889_R1_H3_R2_H1.B6 :=
    ⟨by omega, by omega, by omega, hbnd⟩
  rw [if_pos (decide_eq_true hcond)] at s4
  rw [he1eq, he2eq, he3eq, he4eq] at s4
  exact OMA.P_mo_191889_R1_H3_R2_H1.exclude_tuple hp1.1 hp2.1 hp3.1 hp4.1
    h12 h23 h34 (by omega) (by omega) (by omega) (by omega)
    ⟨p5 * p6, by rw [← hprod]; ring⟩ hodd_b hodd_k hx hxy hy hcop heq s4
