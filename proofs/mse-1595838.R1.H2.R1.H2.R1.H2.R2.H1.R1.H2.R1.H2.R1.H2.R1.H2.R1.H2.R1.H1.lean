import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

-- Adaptive finite-window certificate. Credits: @science-prince; earlier lcm/support checker
-- architecture by @bigdegenenergy, PR #348036, and exact target by PR #348094.

namespace OMA.P_FibAdjacent3031to4500
open Finset

private def smallT (B a : ℕ) : ℚ :=
  (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ B), (1 - (p : ℚ)⁻¹)

private def sizeC (B u v : ℕ) : Prop :=
  (B : ℚ) * smallT B (Nat.fib v) ^ (if v % 2 = 1 then 4 else 2) ≤
    ((B : ℚ) + (((if v % 2 = 1 then 4 else 2 : ℕ)) : ℚ) *
      (((Nat.fib v).primeFactors.filter (fun p => ¬ p ≤ B)).card : ℚ)) *
      smallT B (Nat.fib u) ^ (if v % 2 = 1 then 4 else 2)

private def lcmTree (B : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if a ≤ B then a else 1
  | k + 1, a => Nat.lcm (lcmTree B k a) (lcmTree B k (a + 2 ^ k))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem dvd_lcmTree (B k : ℕ) : ∀ a d, a ≤ d → d < a + 2 ^ k → d ≤ B → d ∣ lcmTree B k a := by
  induction k with
  | zero =>
    intro a d h1 h2 h3
    have : d = a := by simp at h2; omega
    subst this
    simp [lcmTree, h3]
  | succ k ih =>
    intro a d h1 h2 h3
    rw [lcmTree]
    by_cases h : d < a + 2 ^ k
    · exact (ih a d h1 h h3).trans (Nat.dvd_lcm_left _ _)
    · have h2' : d < a + 2 ^ k + 2 ^ k := by rw [pow_succ] at h2; omega
      exact (ih (a + 2 ^ k) d (by omega) h2' h3).trans (Nat.dvd_lcm_right _ _)

private def tdLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if p < d * d then true else (p % d != 0 && tdLoop p fuel (d + 1))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem tdLoop_sound (p : ℕ) : ∀ fuel d, tdLoop p fuel d = true →
    ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [tdLoop] at h
  | succ fuel ih =>
    intro d h e hde hep hdvd
    simp only [tdLoop] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [hlt, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with heq | hlt2
      · subst heq; exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 e hlt2 hep hdvd

private def isPrimeTD (p : ℕ) : Bool := decide (2 ≤ p) && tdLoop p 1450 2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime_of_td {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  exact tdLoop_sound p 1450 2 h.2 _ hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

private def Info (B cap f : ℕ) (L : List ℕ) : Prop :=
  0 < f ∧ f < (B + 1) ^ (cap + 1) ∧ L.Nodup ∧ (∀ p ∈ L, 1 ≤ p) ∧
    f.primeFactors.filter (fun p => p ≤ B) = L.toFinset

private def goodSet (B cap Q f : ℕ) (L : List ℕ) : Bool :=
  decide (0 < f) && decide (f < (B + 1) ^ (cap + 1)) && decide (L.Nodup) &&
    L.all (fun p => isPrimeTD p && decide (p ≤ B) && f % p == 0) &&
    (L.prod ^ 22 % Nat.gcd f Q == 0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem goodSet_sound {B cap Q f : ℕ} {L : List ℕ}
    (hQ : ∀ d, 1 ≤ d → d ≤ B → d ∣ Q) (h : goodSet B cap Q f L = true) :
    Info B cap f L := by
  simp only [goodSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hf, hfb⟩, hnd⟩, hall⟩, hprod⟩ := h
  refine ⟨hf, hfb, hnd, fun p hp => (prime_of_td (hall p hp).1.1).one_lt.le, ?_⟩
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp, hpf, -⟩, hpB⟩
    have hpg : p ∣ Nat.gcd f Q := Nat.dvd_gcd hpf (hQ p hp.one_lt.le hpB)
    have hg : Nat.gcd f Q ∣ L.prod ^ 22 := Nat.dvd_of_mod_eq_zero hprod
    have h1 : p ∣ L.prod := hp.dvd_of_dvd_pow (hpg.trans hg)
    obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_prod_iff.mp h1
    have hqp := prime_of_td (hall q hq).1.1
    rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
  · intro hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hall p hp
    exact ⟨⟨prime_of_td h1, Nat.dvd_of_mod_eq_zero h3, by omega⟩, h2⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prod_ratio (L : List ℕ) (h : ∀ p ∈ L, 1 ≤ p) :
    (L.map (fun p : ℕ => (1 - (p : ℚ)⁻¹))).prod * ((L.prod : ℕ) : ℚ) =
      (((L.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : 1 ≤ a := h a (by simp)
    have ih' := ih (fun p hp => h p (by simp [hp]))
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [Nat.cast_sub ha]
    rw [mul_mul_mul_comm, sub_mul, one_mul, inv_mul_cancel₀ ha0, ih', Nat.cast_one]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem smallT_eq {B cap f : ℕ} {L : List ℕ} (h : Info B cap f L) :
    smallT B f * ((L.prod : ℕ) : ℚ) = (f : ℚ) * (((L.map (fun p => p - 1)).prod : ℕ) : ℚ) := by
  obtain ⟨-, -, hnd, hone, hset⟩ := h
  unfold smallT
  rw [hset, List.prod_toFinset _ hnd, mul_assoc, prod_ratio L hone]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem tail_card_le {B cap f : ℕ} (hB : 0 < B) (hf : 0 < f)
    (hb : f < (B + 1) ^ (cap + 1)) :
    (f.primeFactors.filter (fun p => ¬ p ≤ B)).card ≤ cap := by
  set s := f.primeFactors.filter (fun p => ¬ p ≤ B)
  have h1 : (B + 1) ^ s.card ≤ ∏ p ∈ s, p :=
    Finset.pow_card_le_prod s id (B + 1) (fun x hx => by
      have := (mem_filter.mp hx).2; show B + 1 ≤ x; omega)
  have h2 : ∏ p ∈ s, p ∣ f :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd f)
  have h4 : (B + 1) ^ s.card < (B + 1) ^ (cap + 1) := h1.trans_lt ((Nat.le_of_dvd hf h2).trans_lt hb)
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < B + 1)).mp h4
  omega

private def failB (B cap fu fv : ℕ) (Lu Lv : List ℕ) (d : ℕ) : Bool :=
  decide ((B + d * cap) * (fu * (Lu.map (fun p => p - 1)).prod) ^ d * Lv.prod ^ d <
    B * (fv * (Lv.map (fun p => p - 1)).prod) ^ d * Lu.prod ^ d)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem algebra_step (b x y P R c : ℚ) (d : ℕ)
    (hP : 0 < P) (hR : 0 < R) (X Y : ℚ) (hx : x * P = X) (hy : y * R = Y)
    (h : b * y ^ d ≤ c * x ^ d) : b * Y ^ d * P ^ d ≤ c * X ^ d * R ^ d := by
  rw [← hx, ← hy, mul_pow, mul_pow]
  have hPd : 0 ≤ P ^ d * R ^ d := mul_nonneg (pow_nonneg hP.le _) (pow_nonneg hR.le _)
  have hh := mul_le_mul_of_nonneg_right h hPd
  calc b * (y ^ d * R ^ d) * P ^ d = b * y ^ d * (P ^ d * R ^ d) := by ac_rfl
    _ ≤ c * x ^ d * (P ^ d * R ^ d) := hh
    _ = (c * x ^ d * P ^ d) * R ^ d :=
      (mul_assoc (c * x ^ d) (P ^ d) (R ^ d)).symm
    _ = (c * (x ^ d * P ^ d)) * R ^ d :=
      congrArg (fun z : ℚ => z * R ^ d) (mul_assoc c (x ^ d) (P ^ d))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem fail_dir {B cap : ℕ} (hB : 0 < B) (u v : ℕ) (Lu Lv : List ℕ)
    (hu : Info B cap (Nat.fib u) Lu) (hv : Info B cap (Nat.fib v) Lv)
    (hfail : failB B cap (Nat.fib u) (Nat.fib v) Lu Lv (if v % 2 = 1 then 4 else 2) = true) :
    ¬ sizeC B u v := by
  intro hs
  unfold sizeC at hs
  set d := (if v % 2 = 1 then 4 else 2 : ℕ) with hd
  have ht := tail_card_le hB hv.1 hv.2.1
  set t := ((Nat.fib v).primeFactors.filter (fun p => ¬ p ≤ B)).card
  have hc : (B : ℚ) + (d : ℚ) * (t : ℚ) ≤ (B : ℚ) + (d : ℚ) * (cap : ℚ) := by
    have htc : (t : ℚ) ≤ (cap : ℚ) := Nat.cast_le.mpr ht
    simpa only [add_comm (B : ℚ)] using
      (add_le_add_left (mul_le_mul_of_nonneg_left htc (Nat.cast_nonneg d)) (B : ℚ))
  have hsu : 0 ≤ smallT B (Nat.fib u) ^ d := by
    unfold smallT
    refine pow_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) _
    refine Finset.prod_nonneg ?_
    intro p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le
    have h1 : (1 : ℚ) ≤ (p : ℚ) := by simpa only [Nat.cast_one] using
      (Nat.cast_le.mpr hp1 : ((1 : ℕ) : ℚ) ≤ (p : ℚ))
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  have hs2 : (B : ℚ) * smallT B (Nat.fib v) ^ d ≤ ((B : ℚ) + (d : ℚ) * cap) * smallT B (Nat.fib u) ^ d :=
    hs.trans (mul_le_mul_of_nonneg_right hc hsu)
  have hPu : (0 : ℚ) < (Lu.prod : ℚ) :=
    Nat.cast_pos.mpr (List.prod_pos (fun p hp => hu.2.2.2.1 p hp))
  have hPv : (0 : ℚ) < (Lv.prod : ℚ) :=
    Nat.cast_pos.mpr (List.prod_pos (fun p hp => hv.2.2.2.1 p hp))
  have key := algebra_step _ _ _ _ _ _ d hPu hPv _ _ (smallT_eq hu) (smallT_eq hv) hs2
  simp only [failB, decide_eq_true_eq] at hfail
  have hfq : ((B * (Nat.fib v * (Lv.map (fun p => p - 1)).prod) ^ d * Lu.prod ^ d : ℕ) : ℚ) ≤
      (((B + d * cap) * (Nat.fib u * (Lu.map (fun p => p - 1)).prod) ^ d * Lv.prod ^ d : ℕ) : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using key
  have := (Nat.cast_le.mp hfq)
  omega

/-
Wheel certificate: if a prime divides the cofactor C, its residue modulo 210
is a unit. The checked product in that residue class includes the prime.
-/
private def apProd (r : ℕ) : ℕ → ℕ → ℕ
  | 0, a => 210 * a + r
  | k + 1, a => apProd r k a * apProd r k (a + 2 ^ k)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem dvd_apProd {p r : ℕ} (k : ℕ) :
    ∀ a j, a ≤ j → j < a + 2 ^ k → p ∣ 210 * j + r → p ∣ apProd r k a := by
  induction k with
  | zero =>
    intro a j h1 h2 hj
    have h : j = a := by simp at h2; omega
    subst j
    simpa only [apProd] using hj
  | succ k ih =>
    intro a j h1 h2 hj
    simp only [apProd]
    by_cases hb : j < a + 2 ^ k
    · exact dvd_mul_of_dvd_left (ih a j h1 hb hj) _
    · exact dvd_mul_of_dvd_right (ih (a + 2 ^ k) j (by omega)
        (by rw [pow_succ] at h2; omega) hj) _

private def wheelChecks (C : ℕ) : Prop :=
  ∀ r : Fin 210, Nat.Coprime r.val 210 →
    C.Coprime (apProd r.val 13 0) ∧ C.Coprime (apProd r.val 11 8192)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel_sound {C : ℕ} (hc : C.Coprime 210) (hwa : wheelChecks C)
    (p : ℕ) (hp : p.Prime) (hB : p ≤ 2150399) (hpC : p ∣ C) : False := by
  have hpc : Nat.Coprime p 210 :=
    hp.coprime_iff_not_dvd.mpr (fun hd => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpC hd))
  let r : Fin 210 := ⟨p % 210, Nat.mod_lt _ (by decide)⟩
  let j := p / 210
  have hform : 210 * j + r.val = p := Nat.div_add_mod _ _
  have hrc : Nat.Coprime r.val 210 := by
    apply (Nat.coprime_mul_left_add_left r.val 210 j).mp
    rwa [hform]
  obtain ⟨h0, h1⟩ := hwa r hrc
  have hj : j < 10240 := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 210)).2 (by omega)
  have hd : p ∣ 210 * j + r.val := by simpa only [hform] using (dvd_refl p)
  by_cases hfirst : j < 8192
  · have hj' : j < 0 + (2 : ℕ) ^ 13 := by
      simpa only [Nat.zero_add, show (2 : ℕ) ^ 13 = 8192 by decide] using hfirst
    have d := dvd_apProd (r := r.val) 13 0 j (Nat.zero_le _) hj' hd
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h0 hpC d)
  · have hlo : 8192 ≤ j := by omega
    have hj' : j < 8192 + (2 : ℕ) ^ 11 := by
      simpa only [show 8192 + (2 : ℕ) ^ 11 = 10240 by decide] using hj
    have d := dvd_apProd (r := r.val) 11 8192 j hlo hj' hd
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h1 hpC d)

private def goodList (B cap f : ℕ) (L : List ℕ) : Bool :=
  decide (0 < f) && decide (f < (B + 1) ^ (cap + 1)) && decide (L.Nodup) &&
    L.all (fun p => isPrimeTD p && decide (p ≤ B) && f % p == 0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info_of_wheel {B cap f K C : ℕ} {L : List ℕ}
    (hB : B ≤ 2150399) (hc : C.Coprime 210) (hW : wheelChecks C)
    (hK : K ∣ C) (hF : f = L.prod * K) (hL : goodList B cap f L = true) :
    Info B cap f L := by
  simp only [goodList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hL
  obtain ⟨⟨⟨hf, hb⟩, hnd⟩, hall⟩ := hL
  refine ⟨hf, hb, hnd, fun p hp => (prime_of_td (hall p hp).1.1).one_lt.le, ?_⟩
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp, hpf, -⟩, hpB⟩
    rw [hF] at hpf
    rcases hp.dvd_mul.mp hpf with hd | hd
    · obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_prod_iff.mp hd
      have hp' := (Nat.prime_dvd_prime_iff_eq hp (prime_of_td (hall q hq).1.1)).mp hpq
      simpa only [hp'] using hq
    · exact (wheel_sound hc hW p hp (hpB.trans hB) (hd.trans hK)).elim
  · intro hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hall p hp
    exact ⟨⟨prime_of_td h1, Nat.dvd_of_mod_eq_zero h3, by omega⟩, h2⟩

private def wheelBool (C r : ℕ) : Bool :=
  if Nat.Coprime r 210 then
    decide (C.Coprime (apProd r 13 0) ∧ C.Coprime (apProd r 11 8192))
  else true

private theorem wheelBool_sound {C r : Nat} (hr : Nat.Coprime r 210)
    (h : wheelBool C r = true) : C.Coprime (apProd r 13 0) ∧ C.Coprime (apProd r 11 8192) := by
  unfold wheelBool at h
  rw [if_pos hr] at h
  exact of_decide_eq_true h




private def numer (s : List Nat) : Nat := (s.map (fun p => p - 1)).prod

/-- Exact multiplication-only version of the Euler-factor / Bernoulli tail estimate. -/
private theorem naturalTail (b : Nat) (s : List Nat)
    (hs : ∀ p ∈ s, 0 < p ∧ b ≤ p) :
    b * s.prod ≤ b * numer s + s.length * s.prod := by
  induction s with
  | nil => simp [numer]
  | cons a s ih =>
    have ha := hs a List.mem_cons_self
    have hi := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    let D := s.prod
    let N := numer s
    let t := s.length
    change b * (a * D) ≤ b * ((a - 1) * N) + (t + 1) * (a * D)
    have le₀ : (a - 1) * (b * D) ≤ (a - 1) * (b * N + t * D) :=
      Nat.mul_le_mul_left _ hi
    have le₁ : (a - 1) * (t * D) + b * D ≤ (t + 1) * (a * D) := by
      calc
        _ ≤ a * (t * D) + a * D :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ ha.2)
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    calc
      b * (a * D) = (a - 1) * (b * D) + b * D := by
        calc
          _ = a * (b * D) := Nat.mul_left_comm b a D
          _ = ((a - 1) + 1) * (b * D) :=
            congrArg (fun c => c * (b * D)) (Nat.sub_add_cancel (Nat.one_le_of_lt ha.1)).symm
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (a - 1) * (b * N + t * D) + b * D := Nat.add_le_add_right le₀ _
      _ = b * ((a - 1) * N) + ((a - 1) * (t * D) + b * D) := by rw [Nat.mul_add]; ac_rfl
      _ ≤ _ := Nat.add_le_add_left le₁ _

private theorem naturalTail_cap (b cap : Nat) (s : List Nat)
    (hs : ∀ p ∈ s, 0 < p ∧ b ≤ p) (hcap : s.length ≤ cap) :
    b * s.prod ≤ b * numer s + cap * s.prod :=
  Nat.le_trans (naturalTail b s hs) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcap) _)



/-- Given the cleared-denominator Euler identity, deleting factors bounded by 1 gives an upper bound. -/
private theorem eulerScaledUpper {A P T phiD : Nat} (hp : 0 < P)
    (he : phiD * P = A * T) (ht : T ≤ P) : phiD ≤ A :=
  Nat.le_of_mul_le_mul_right (he.symm ▸ Nat.mul_le_mul_left A ht) hp

/-- Cleared-denominator lower bound with the linear counting error. -/
private theorem eulerScaledLower {q cap A P T phiD : Nat} (hp : 0 < P)
    (he : phiD * P = A * T) (ht : q * P ≤ q * T + cap * P) :
    q * A ≤ q * phiD + cap * A := by
  apply Nat.le_of_mul_le_mul_right ?_ hp
  calc
    (q * A) * P = A * (q * P) := by ac_rfl
    _ ≤ A * (q * T + cap * P) := Nat.mul_le_mul_left _ ht
    _ = q * (A * T) + (cap * A) * P := by rw [Nat.mul_add]; ac_rfl
    _ = (q * phiD + cap * A) * P := by rw [← he, Nat.add_mul]; ac_rfl

/-- If real totients are equal, the strict test on cross-multiplied front Euler data is impossible. -/
private theorem linearContraNat {q cap A V Du Dv phiU phiV : Nat}
    (hu : phiU * Du ≤ A)
    (hv : q * V ≤ q * (phiV * Dv) + cap * V)
    (hf : q * (A * Dv) + cap * (V * Du) < q * (V * Du)) :
    phiU ≠ phiV := by
  intro he
  have bound : q * (V * Du) ≤ q * (A * Dv) + cap * (V * Du) := by
    calc
      q * (V * Du) = (q * V) * Du := (Nat.mul_assoc _ _ _).symm
      _ ≤ (q * (phiV * Dv) + cap * V) * Du := Nat.mul_le_mul_right _ hv
      _ = q * ((phiU * Du) * Dv) + cap * (V * Du) := by rw [Nat.add_mul, ← he]; ac_rfl
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left q (Nat.mul_le_mul_right Dv hu)) _
  exact (Nat.not_lt_of_ge bound) hf




private def TailProd (B f : ℕ) : ℕ :=
  ∏ p ∈ f.primeFactors.filter (fun p => ¬ p ≤ B), p

private def TailNumer (B f : ℕ) : ℕ :=
  ∏ p ∈ f.primeFactors.filter (fun p => ¬ p ≤ B), (p - 1)

private theorem tailProd_pos (B f : ℕ) : 0 < TailProd B f := by
  unfold TailProd
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)

private theorem tailNumer_le (B f : ℕ) : TailNumer B f ≤ TailProd B f := by
  unfold TailNumer TailProd
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)

private theorem integerEuler {B cap f : ℕ} {L : List ℕ} (h : Info B cap f L) :
    (f.totient * L.prod) * TailProd B f = (f * numer L) * TailNumer B f := by
  obtain ⟨_,_,hnd,_,hset⟩ := h
  let small := f.primeFactors.filter (fun p => p ≤ B)
  have hp : (∏ p ∈ small, p) = L.prod := by
    dsimp only [small]
    rw [hset, List.prod_toFinset _ hnd]; simp
  have hn : (∏ p ∈ small, (p - 1)) = numer L := by
    dsimp only [small,numer]
    rw [hset, List.prod_toFinset _ hnd]
  have hProd : L.prod * TailProd B f = ∏ p ∈ f.primeFactors, p := by
    rw [← hp]
    exact Finset.prod_filter_mul_prod_filter_not f.primeFactors (fun p => p ≤ B) id
  have hNumer : numer L * TailNumer B f = ∏ p ∈ f.primeFactors, (p - 1) := by
    rw [← hn]
    exact Finset.prod_filter_mul_prod_filter_not f.primeFactors (fun p => p ≤ B) (fun p => p - 1)
  calc
    (f.totient * L.prod) * TailProd B f = f.totient * (L.prod * TailProd B f) := Nat.mul_assoc _ _ _
    _ = f.totient * (∏ p ∈ f.primeFactors, p) := congrArg (fun t => f.totient * t) hProd
    _ = f * (∏ p ∈ f.primeFactors, (p - 1)) := Nat.totient_mul_prod_primeFactors _
    _ = f * (numer L * TailNumer B f) := congrArg (fun t => f * t) hNumer.symm
    _ = (f * numer L) * TailNumer B f := (Nat.mul_assoc _ _ _).symm

private theorem natThetaUpper {B cap f : ℕ} {L : List ℕ}
    (h : Info B cap f L) : f.totient * L.prod ≤ f * numer L :=
  eulerScaledUpper (tailProd_pos B f) (integerEuler h) (tailNumer_le B f)

private theorem natThetaLower {B cap f : ℕ} {L : List ℕ} (hB : 0 < B)
    (h : Info B cap f L) :
    (B + 1) * (f * numer L) ≤ (B + 1) * (f.totient * L.prod) + cap * (f * numer L) := by
  let s := f.primeFactors.filter (fun p => ¬ p ≤ B)
  have hLength : s.toList.length ≤ cap := by
    rw [Finset.length_toList]
    exact tail_card_le hB h.1 h.2.1
  have hs : ∀ p ∈ s.toList, 0 < p ∧ B + 1 ≤ p := by
    intro p hp
    have hmem := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    exact ⟨(Nat.prime_of_mem_primeFactors hmem.1).pos, Nat.succ_le_of_lt (lt_of_not_ge hmem.2)⟩
  have H := naturalTail_cap (B + 1) cap s.toList hs hLength
  have H' : (B + 1) * TailProd B f ≤ (B + 1) * TailNumer B f + cap * TailProd B f := by
    simpa only [numer, Finset.prod_toList, Finset.prod_map_toList, TailProd, TailNumer, s] using H
  exact eulerScaledLower (tailProd_pos B f) (integerEuler h) H'

private def linearGap (B cap fu fv : ℕ) (Lu Lv : List ℕ) : Bool :=
  let X := fu * (Lu.map (fun p => p - 1)).prod * Lv.prod
  let Y := fv * (Lv.map (fun p => p - 1)).prod * Lu.prod
  decide ((B + 1) * X + cap * Y < (B + 1) * Y)

private theorem linearGap_sound {B capU capV fu fv : ℕ} {Lu Lv : List ℕ} (hB : 0 < B)
    (hu : Info B capU fu Lu) (hv : Info B capV fv Lv)
    (ht : linearGap B capV fu fv Lu Lv = true) : fu.totient ≠ fv.totient := by
  have ht' : (B + 1) * ((fu * numer Lu) * Lv.prod) + capV * ((fv * numer Lv) * Lu.prod) <
      (B + 1) * ((fv * numer Lv) * Lu.prod) := of_decide_eq_true ht
  exact linearContraNat (natThetaUpper hu) (natThetaLower hB hv) ht'

private theorem joinCertIntervals {P : Nat → Prop} {lo mid hi : Nat}
    (h0 : ∀ n, lo ≤ n → n < mid → P n)
    (h1 : ∀ n, mid ≤ n → n < hi → P n) :
    ∀ n, lo ≤ n → n < hi → P n := by
  intro n hn0 hn1
  by_cases hm : n < mid
  · exact h0 n hn0 hm
  · exact h1 n (Nat.le_of_not_gt hm) hn1

private theorem singletonCertInterval {P : Nat → Prop} {k : Nat} (h : P k) :
    ∀ n, k ≤ n → n < k + 1 → P n := by
  intro n hlo hhi
  have e : n = k := Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
  subst n
  exact h

private def Q301 : ℕ := 9014716836799586623329573573945377845159029877980505339167320652785333649613624539473353602148614605570705738411136004478202144000

private def qShard301 (i : ℕ) : Bool := Q301 % lcmTree 301 9 (1 + 512 * i) == 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard301_0 : qShard301 0 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q301chunk0 : ∀ i, 0 ≤ i → i < 1 → qShard301 i = true :=
  singletonCertInterval (P := fun j => qShard301 j = true) shard301_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q301sound (d : ℕ) (hlo : 1 ≤ d) (hhi : d ≤ 301) : d ∣ Q301 := by
  let i := (d - 1) / 512
  have hi : i < 1 := by dsimp [i]; omega
  have hlow : 1 + 512 * i ≤ d := by dsimp [i]; omega
  have hhigh : d < 1 + 512 * i + 2 ^ 9 := by
    rw [show (2 : ℕ) ^ 9 = 512 by decide]
    dsimp [i]
    omega
  have hx : qShard301 i = true := (q301chunk0) i (Nat.zero_le _) hi
  have hmod : Q301 % lcmTree 301 9 (1 + 512 * i) = 0 := by simpa only [qShard301, beq_iff_eq] using hx
  exact (dvd_lcmTree 301 9 _ _ hlow hhigh hhi).trans (Nat.dvd_of_mod_eq_zero hmod)

private def Q1001 : ℕ := 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000

private def qShard1001 (i : ℕ) : Bool := Q1001 % lcmTree 1001 9 (1 + 512 * i) == 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard1001_0 : qShard1001 0 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard1001_1 : qShard1001 1 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q1001chunk0 : ∀ i, 0 ≤ i → i < 2 → qShard1001 i = true :=
  joinCertIntervals (lo := 0) (mid := 1) (hi := 2)
  (singletonCertInterval (P := fun j => qShard1001 j = true) shard1001_0)
  (singletonCertInterval (P := fun j => qShard1001 j = true) shard1001_1)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q1001sound (d : ℕ) (hlo : 1 ≤ d) (hhi : d ≤ 1001) : d ∣ Q1001 := by
  let i := (d - 1) / 512
  have hi : i < 2 := by dsimp [i]; omega
  have hlow : 1 + 512 * i ≤ d := by dsimp [i]; omega
  have hhigh : d < 1 + 512 * i + 2 ^ 9 := by
    rw [show (2 : ℕ) ^ 9 = 512 by decide]
    dsimp [i]
    omega
  have hx : qShard1001 i = true := (q1001chunk0) i (Nat.zero_le _) hi
  have hmod : Q1001 % lcmTree 1001 9 (1 + 512 * i) = 0 := by simpa only [qShard1001, beq_iff_eq] using hx
  exact (dvd_lcmTree 1001 9 _ _ hlow hhigh hhi).trans (Nat.dvd_of_mod_eq_zero hmod)

private def Q4001 : ℕ := 198429788141557666712164172608579023553019211306638358057651953607960751052027518041425111203058462094812468493855683846139903973711357536343809110706796703865972908888035318713334795749971382029287380014900687129808088939665936051027732143807290546230900751998692593146632106943715743571000662058357008903942617858271996546028891821332645933019408837421894893743040103733351109828662468346364274790838909522931846587811737295616533247299724627466251198788969767137234997366086359726763848252845168125408561771336420504874965756957944778622723662570227006844821966025871682608329209905023819438032893763761128861557162488081176873105333402998798322431806567231244547664626505901240372821993585131815289460572340646083104543156345814980079023399125623863483124759751967344261371319768021197750980343179420204391525082721201277773504645208864563112874446716270721476602197987929972091220685240689060421064311103906937285346724769957728685218700351281328797219169477553158047901584554713294890725031803668599969452564268979126580560661013791391437364460333904371596651033359336951469808640937483432924886809559109738630902056603291626755300649533417367482455008349603535075073891093810753152437627880419559148027128449944584460284102257410587842117541862588809452337461259227025362350696195245905027294302448681954673489130043143476556508129299951643117897653399064352848150500293307638934863637105329694778707296663980304514810485657414693859477270946127306888521163117177269197415075813799792720453985974066500654612002463755894652643248579698798607797858971690990854454742353026209325482825338982864468841687686998145664751529636134684780758573033033690860242638550337924283077989182817495611285460814258397139098903244127770250617600000

private def qShard4001 (i : ℕ) : Bool := Q4001 % lcmTree 4001 9 (1 + 512 * i) == 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard4001_0 : qShard4001 0 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard4001_1 : qShard4001 1 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard4001_2 : qShard4001 2 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard4001_3 : qShard4001 3 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard4001_4 : qShard4001 4 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard4001_5 : qShard4001 5 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard4001_6 : qShard4001 6 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard4001_7 : qShard4001 7 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q4001chunk0 : ∀ i, 0 ≤ i → i < 8 → qShard4001 i = true :=
  joinCertIntervals (lo := 0) (mid := 4) (hi := 8)
  (joinCertIntervals (lo := 0) (mid := 2) (hi := 4)
    (joinCertIntervals (lo := 0) (mid := 1) (hi := 2)
      (singletonCertInterval (P := fun j => qShard4001 j = true) shard4001_0)
      (singletonCertInterval (P := fun j => qShard4001 j = true) shard4001_1))
    (joinCertIntervals (lo := 2) (mid := 3) (hi := 4)
      (singletonCertInterval (P := fun j => qShard4001 j = true) shard4001_2)
      (singletonCertInterval (P := fun j => qShard4001 j = true) shard4001_3)))
  (joinCertIntervals (lo := 4) (mid := 6) (hi := 8)
    (joinCertIntervals (lo := 4) (mid := 5) (hi := 6)
      (singletonCertInterval (P := fun j => qShard4001 j = true) shard4001_4)
      (singletonCertInterval (P := fun j => qShard4001 j = true) shard4001_5))
    (joinCertIntervals (lo := 6) (mid := 7) (hi := 8)
      (singletonCertInterval (P := fun j => qShard4001 j = true) shard4001_6)
      (singletonCertInterval (P := fun j => qShard4001 j = true) shard4001_7)))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q4001sound (d : ℕ) (hlo : 1 ≤ d) (hhi : d ≤ 4001) : d ∣ Q4001 := by
  let i := (d - 1) / 512
  have hi : i < 8 := by dsimp [i]; omega
  have hlow : 1 + 512 * i ≤ d := by dsimp [i]; omega
  have hhigh : d < 1 + 512 * i + 2 ^ 9 := by
    rw [show (2 : ℕ) ^ 9 = 512 by decide]
    dsimp [i]
    omega
  have hx : qShard4001 i = true := (q4001chunk0) i (Nat.zero_le _) hi
  have hmod : Q4001 % lcmTree 4001 9 (1 + 512 * i) = 0 := by simpa only [qShard4001, beq_iff_eq] using hx
  exact (dvd_lcmTree 4001 9 _ _ hlow hhigh hhi).trans (Nat.dvd_of_mod_eq_zero hmod)

private def Q12001 : ℕ := 213833082870896424768339631169823593562554317310011604794559955840883559613939200529622681476321503739724638961370789589652622704138325104060516410214911730745991216283768643864690984108993958633765837162414008219713161386160858384855732334353004484098532207593450340610720930470388889643542458649681946670117544945321567509455321637393465679977455660033143908137118011720950664645009196182966333576585452529988924567502829477416180032728721827473326262052758219071698434294939087856662020721687346643127550322308067228861557534927599694154261549561437790585108011682553752434235029447274169267973493789281941519321155750157370649758792027414240051117805910906409474205865115278809777527832672833361244996481904496403649430489022735610699354256753044276986427650363204276324709936091438706137680203084754075356067041451930896224878209857488092318243920014113135608127120048083723225568074476954536785243233813727234903808523984927650833819190907620922554824437136249334505571131418074876002322976146385181703850325370856909474008629461681049099654146588893839280115015798219030148071446691141946149220199600075391404932266621234694590800213860235680760456676458661588629159352425735817719484942526729590313631433706075877038665303982426804631021295002470217964361871824769357933611177993529635088043298733555088488270813762989480230233707403619186510606356520946023301599448560382525070141769753160408197318457254958816406813289667824366449825954709214529864158133108074836836650494702555942728883014663562420155412811915745392546316630527639642749450438387886835979925845925093686082965737645276377840760760337425471642841518164747875919561885775299969135444575094287158224509449711429052242551885587481258304287661050970439203774451407271992975359141118289022921580335850993920416070926022956559367318171985984962893557100919962362548976265932949789391933063466321989207383760837623679312096757440920316490739249385690609564874066831021193044510046856480211041294493050356475150892321580168299547700716100118876965817583127166882006800702990309072254637355278231580596938534424062241079844824723452977482639480354201150353753454179692103708565711657155464382782289523339789483415487192459234832557770138448222949731347946938886670041788062847288963093178468560528926184032655401367962965874883012244039287054006282584071376390994011665524136522408779575580282105257867941581748479966148134477755927076694354693851847369352793954477692551080108247650466567721045968466830311951059191960334288086801933815527397543897946776033141858542325371814100298713021101401918301640237667605071766799097462503951631065284823137259638178753519464045454175275047201229094279780921344996218018264929528501688364550504606102471773426412357341715723150722497314437583971628302697484778235672212797611910407915331044910279689922472404086497432642041959322257280349895720681282236561829111206925277312804352333870235344134358959425952819318770493538257770348218263029188092531694845297817468753715732301805742006090160065575402660142147756673370598462004293747767857307409715344365599492449564951379987774703199109717206643286308167540551905623642344872810696247097256638626543185664170674006962896499247143926326748507451345585383046180680405959424250621689116681061568964090373052694470332870677158778223179024755330148809918965704541788575174390005774784956384622741254346448386557168911172704032014763772551739235220687877579878120566512848764712378570863714321603474700817856464497388733886232073488273000188604649467198264129195501551623723937902415627234842277066627528678778325868408782982546882492729412632293186999865346581748260706175422221926764452958114786833970552063383616213295680312266391534751253408917508060016947211646711050487359044582769296539962523846833773963518109729740031286632593868910798950746041364683814977456599484473541785090285810454269102952063643474353433809970661244026840871330680810323922503527554007806710939579527948249534968231604763796201515785072617606395068251896544576777107496058547199057978706303468443918558748116699192341607808728449211835028019763513783791159177590246387723471946359629283393231474055275336712139084624035985770317178741552865484542928096908487670617946785930106031165775873240073491110290767219148422623590149508720016272021315142577662752328986709884558871941586510087955010656373830773598148548400127488497913277447875083192429072590921648257780892474356741081964702410936544841744033565840422199347397529787583556107497721815509873554887645332914013039405044080632541413708046753559710658633240747516288540504392031343081282015067107230116749303431437812897016643743122984550911506999237788191967443268057626370562939880101509742313355956561107813530889580430614145092217030258982046338142225663414186590893726564831868446278382260495026628703338508881525328700223701009363639509678007736069975835453341720259950361026991353298576268985738881957216759218269044562104284139596842535425515667163133909153809727124545979076692296443568660124436307922549320766306776477396199132480515271501427402998330826556604085466981344977238284406214582238558246241119924390237351446324360726749915651389272207928889829139737173611771397509998042873452825881600000

private def qShard12001 (i : ℕ) : Bool := Q12001 % lcmTree 12001 9 (1 + 512 * i) == 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_0 : qShard12001 0 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_1 : qShard12001 1 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_2 : qShard12001 2 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_3 : qShard12001 3 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_4 : qShard12001 4 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_5 : qShard12001 5 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_6 : qShard12001 6 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_7 : qShard12001 7 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_8 : qShard12001 8 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_9 : qShard12001 9 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_10 : qShard12001 10 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_11 : qShard12001 11 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_12 : qShard12001 12 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_13 : qShard12001 13 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_14 : qShard12001 14 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_15 : qShard12001 15 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_16 : qShard12001 16 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_17 : qShard12001 17 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_18 : qShard12001 18 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_19 : qShard12001 19 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_20 : qShard12001 20 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_21 : qShard12001 21 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_22 : qShard12001 22 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard12001_23 : qShard12001 23 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q12001chunk0 : ∀ i, 0 ≤ i → i < 12 → qShard12001 i = true :=
  joinCertIntervals (lo := 0) (mid := 6) (hi := 12)
  (joinCertIntervals (lo := 0) (mid := 3) (hi := 6)
    (joinCertIntervals (lo := 0) (mid := 1) (hi := 3)
      (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_0)
      (joinCertIntervals (lo := 1) (mid := 2) (hi := 3)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_1)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_2)))
    (joinCertIntervals (lo := 3) (mid := 4) (hi := 6)
      (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_3)
      (joinCertIntervals (lo := 4) (mid := 5) (hi := 6)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_4)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_5))))
  (joinCertIntervals (lo := 6) (mid := 9) (hi := 12)
    (joinCertIntervals (lo := 6) (mid := 7) (hi := 9)
      (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_6)
      (joinCertIntervals (lo := 7) (mid := 8) (hi := 9)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_7)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_8)))
    (joinCertIntervals (lo := 9) (mid := 10) (hi := 12)
      (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_9)
      (joinCertIntervals (lo := 10) (mid := 11) (hi := 12)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_10)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_11))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q12001chunk12 : ∀ i, 12 ≤ i → i < 24 → qShard12001 i = true :=
  joinCertIntervals (lo := 12) (mid := 18) (hi := 24)
  (joinCertIntervals (lo := 12) (mid := 15) (hi := 18)
    (joinCertIntervals (lo := 12) (mid := 13) (hi := 15)
      (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_12)
      (joinCertIntervals (lo := 13) (mid := 14) (hi := 15)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_13)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_14)))
    (joinCertIntervals (lo := 15) (mid := 16) (hi := 18)
      (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_15)
      (joinCertIntervals (lo := 16) (mid := 17) (hi := 18)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_16)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_17))))
  (joinCertIntervals (lo := 18) (mid := 21) (hi := 24)
    (joinCertIntervals (lo := 18) (mid := 19) (hi := 21)
      (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_18)
      (joinCertIntervals (lo := 19) (mid := 20) (hi := 21)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_19)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_20)))
    (joinCertIntervals (lo := 21) (mid := 22) (hi := 24)
      (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_21)
      (joinCertIntervals (lo := 22) (mid := 23) (hi := 24)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_22)
        (singletonCertInterval (P := fun j => qShard12001 j = true) shard12001_23))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q12001sound (d : ℕ) (hlo : 1 ≤ d) (hhi : d ≤ 12001) : d ∣ Q12001 := by
  let i := (d - 1) / 512
  have hi : i < 24 := by dsimp [i]; omega
  have hlow : 1 + 512 * i ≤ d := by dsimp [i]; omega
  have hhigh : d < 1 + 512 * i + 2 ^ 9 := by
    rw [show (2 : ℕ) ^ 9 = 512 by decide]
    dsimp [i]
    omega
  have hx : qShard12001 i = true := (joinCertIntervals (lo := 0) (mid := 12) (hi := 24)
  (q12001chunk0)
  (q12001chunk12)) i (Nat.zero_le _) hi
  have hmod : Q12001 % lcmTree 12001 9 (1 + 512 * i) = 0 := by simpa only [qShard12001, beq_iff_eq] using hx
  exact (dvd_lcmTree 12001 9 _ _ hlow hhigh hhi).trans (Nat.dvd_of_mod_eq_zero hmod)

private def Q24001 : ℕ := 17044006158997882758879058297740047821762165742137918134146205275366639831733031573473006233621053307137301414520466762993706761947290989096689308863276699649540826921409015907838340861317769681415621184557075261610842027165370352324223674057450093900760310811647053856275531893358806494263051518632564398461311202110536870301691224028109100389805335707506756898951902516619248406014034249175183493345497214677387390107151860060430869427875244999539278383643782859406519775622068748509017176241919289920812565455498593300977489564053125298230313423247154834922070494976600105275687067254456907969549903750893876065141952187167575412981353508938068241499250974614050974135900988090658932180585598145314748537322491307462441733585030461772813807520558018421382119373478800309222114534742964561765995153046793702771091634092779771965629465577681986646229084908330876684813144788708593190889810657898355238769979636206412162190743221923928069345953730155203317889070589139689951727821478895334406947802236866238117887578955219092434821244360464759887542969122004173085053889174649260062459371212281492726800476337309858265876669334823084847716980509260138414662461676716945753725542288732838582375706671732363172246729940550228561439478440493917075873443666064013358713981042488863915177345671667266852584334019889121302162860275634264177088053686623719950057106571500417927455841741755870484133002053631793574106136574620873055400315184705958085523967001136315885061345482569196914732720209071809182265602703768819822634342157837198840406500535345791493490434112511376396135977903482956323941895454639149246941817780597552556355044905260712989883837734636158064672976061212145954007192977182420206228572166832048608331704379880311271574257655846587964119720110755479176676602183981722099281267180121330919211552726347986693513213506072895977828373062926954230975458754750739616505308637410189012741966686009939947767410748558943973551937749870863219569153511184566656819247987015668751301605056251310007603164638869697191372884158383231044005154649766055401087164055698631282538856037737074370295184716185069875285047133032334289488172698841624234885546253713853505774125432582989065766420411692384488338022070145841891952333596036945491460439899832205954595586713039840610113097384668036358271238094323690247049901041919120436056963839695252910954312250664774062611966430181686724694282358936997923221182318510455604070070499600274923943896750644630580288224854205679328604430875336243740634448849346298221074073104099137082867906030068222954122739304395880750841870519525483347530983129847834189458595916193345877422211382648008886563187127453498534303860291095151532146131083936834908693944379640241583854369806473512539671243477914976080948841541970807597536320466056260625788987152467901981842863592555062090422163556835883427857134384225928947667663803119650344101254562913914865012064633035352634512750642191537278757244595243842536643201961459515045033661142483689528873912346444007316407943653255843310291235061666162589091253966615463978530148247114777849642196266094464040040547838472627120914872761145609202680615708832831739285958951653662011256891730678396150330775008750855354834095528715087625733470591419560958291777062911947528759094774008376786728785764074110014732903311150239791455406125391443812149120253473044805841787184226856053068332450520893293427579492306996503952711305256876662741222606158769609717529763631551448700831950404613125031022195424070608957641878148303861389165083257499461037102436890596961628918481539970112861584803805638389226546562163687089002659289955324406089486431253596143560723066141214249589191481724158057007003976152348788839372324814189105222284769058231841717481463067360987399428383091144038874887254191758583489411865710670603595628699449155142035519524499824074125448827567092119045331982662986474331875444889066327195540865430968729309131910105635084461683129450165042921006239697670594510663810706458901376300669079020849994037455537372884115494714470452098226269077045711639559683509710056048952444129195775003160677867889172457441632006613236748594182575592445537645309298130067413818486861066236230380696852293271199976292009614945090658914736031726719856128404045071495403863032340356119363623199557526142964519519319515095159920510789648095005125269535810091408305230837098571760662434875181585458756702704213069772189347366450658073696660629959477362290656181460999243527446247165120503479905003378068962056277865022562755077322894575493616985332263229534817018770900579886365068417645382635213823843901421534653532934965561030738027806380196069439227268221499421639838487166484729820817367554654512052450885215552740692897688218306761944588410511371173735741599744702210308399863803590808153861278543230776344326444755434985625220689504640294244522166540976354795847498432824064656009789419095322473947574766782534443257591608480042417063482038351538755357085175148559458535816409751944241779946760627414935897751194055432744527926234655427438192068239343889393578271119195622772219058282522018218379290385886903289485952263998940753908502778488764852222884844040509655014925022671004778690690948655030381552031283341898634838213550506260336929121520577939929224557527702295307218114592526695252612686302022018361920543169638942781014729200262903074396234531012003130966122991805094380496724433563758939226982473185967996329565043650913530286698584201411602346391423953915050339233034969071742428880645332206735045004404754229885382595143667449249439724016918569552246803245585171338907781547910670875246655860250371908518284220946247724755580496230168324127873381009057783496492904390955595370598512638947313078213836220490462078202620957028365888027064505617923558983030275499028442817739504366634173199200849576271049858735957790975334376651679525755632861793886552925586729768989392196169360368050475407751936076760388155447080038701800941330718642019755668956798863029908458474336583426297569168052666050965515705167438081831941949068754064833595892276334691140016789242257498976656844703708707718452392687254222047210022402151186414735563467021913434392226160721654447267421529802255554738600256477122115523290375109801564823349772648133247659400103252598768611436599221474866562791987289145743318413574494428290471349879922196478705312336632841011132713807509728715162085103196867993477378492217197576783340114551215907580012288656680768664020826238416115033459402564498552798608216113584175325773117253718988966275681176186368047098959478250628152248297305055725289311507961532256558769130863505417265236386389564411272045513443190362010198069059919862613585187027903201578141516440228481454009696989555491703194243533067213458598881843761180504303913211452870244804935525122169529623673090217196143962714702872538598972734398768549826474220098212855645704092226365192192024929229979267797708599183934820734134673272977606818997049451090863219259613038738488104942077685864288205069575037926914108542649597546536898678880790179905555708562939141169241043030851681182047705575373815309994355888845060287986305266592958746448560054089017710023591456101440105679400927243853577770760239615192525391042466273792174771376664405378260487666583709258768724852756174479435113287017057734331301440126207465024417024628227099499843753964811567412983133375607942332996574969796928894668888726989152321216453721735970228848801202545069550486462503924176019074351656916747158504335984223175684279559289800856521935079961884823319906283468836062091902556193788448132890893436077715750260856402395897674494682906386626748242408626231229285005648343297557104338167400054896081114186798789599549811698217878996473987796475290409234642009632187514899409272871151905172129987414046133230868466950953634306748159064579284941201900671959474729877329253893517091049861241065061995397713169566890137366692919272082292423426890928026330930539480229103948303732310103762165209490875935308352092848026388251295181173021109373421950323808770230952301994032397037956187939945345646752271854674244164558327859600570298399315507048307578950235769169197111785856652626311156016939651639059671226611538656855003754646449968763119774169248421789728296971188657871101032078858600248565191350018190645074396996641326912210575330704983596525447646002474415149631541607390336047286666206505956674253224421641000478500650946344413907922675028411830772367632671249033266944817646666709997504741237585877327276896460491923586679737835144104736301783671553737669247458380277172871670479687723647208368548613386684957140608275060590562214683031414325563101096362712001995429926355617362315644711992891550427626022566835343826001845060924822754153916071836588216902230854391497294858497106155241100917627810317557392444867652577660480869094117036907568898646582849093321189373391947571353333485493635675571222663701108943188232364315339763214023062493653986241958270606990195252236965415343138912954642187382436639610269766333315030026919694918732375481961755795937264703599765123774974821013097623930797344491643234826087844488603299755734029155859622958674004668884998733250251377711378217772728389937735297514274314639425465669092430379630253846501502648868716409900678442933955794462255401227374767148846215998681975448542177723074926117463518130338700405441708971240725215344570221586270740896448874408629649662255072025084776270554289809446041525818288970458081624562409242415523771488852745818526292993565671247825517412188320247164504972737869682959397103238513592099783970305431348549026093726406204595069981136151739454187120312336597767992564539373547412498417030070753144920038162109440113147242093309686287000847255965509226258805032454537699593181265204651890511762372640843420777682747555756947554583558208178825566658654765912817234780167708886680518089102061270112375054157887876168151682744307211400093038779376798275649918447725513446319860668865155502587080361201043001984448071981313020928497513963047009172217956299969838679380550749853844652693403544328074962827389775261070753685601686350127636281669229747973063898402058136932730780973595824191722897010011858174638563128593780647487797944616051592864389603471742019847294341277893096995529831461628240875873515964307790996355922961176443644810731928317473389607537580799784224141290252851702778707464401062020277581104458959835072860721013362432942752116500731915263279593507094268308787955665562184016146871867712268388659781497032448000000

private def qShard24001 (i : ℕ) : Bool := Q24001 % lcmTree 24001 9 (1 + 512 * i) == 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_0 : qShard24001 0 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_1 : qShard24001 1 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_2 : qShard24001 2 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_3 : qShard24001 3 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_4 : qShard24001 4 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_5 : qShard24001 5 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_6 : qShard24001 6 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_7 : qShard24001 7 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_8 : qShard24001 8 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_9 : qShard24001 9 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_10 : qShard24001 10 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_11 : qShard24001 11 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_12 : qShard24001 12 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_13 : qShard24001 13 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_14 : qShard24001 14 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_15 : qShard24001 15 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_16 : qShard24001 16 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_17 : qShard24001 17 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_18 : qShard24001 18 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_19 : qShard24001 19 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_20 : qShard24001 20 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_21 : qShard24001 21 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_22 : qShard24001 22 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_23 : qShard24001 23 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_24 : qShard24001 24 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_25 : qShard24001 25 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_26 : qShard24001 26 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_27 : qShard24001 27 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_28 : qShard24001 28 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_29 : qShard24001 29 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_30 : qShard24001 30 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_31 : qShard24001 31 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_32 : qShard24001 32 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_33 : qShard24001 33 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_34 : qShard24001 34 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_35 : qShard24001 35 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_36 : qShard24001 36 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_37 : qShard24001 37 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_38 : qShard24001 38 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_39 : qShard24001 39 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_40 : qShard24001 40 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_41 : qShard24001 41 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_42 : qShard24001 42 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_43 : qShard24001 43 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_44 : qShard24001 44 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_45 : qShard24001 45 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard24001_46 : qShard24001 46 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q24001chunk0 : ∀ i, 0 ≤ i → i < 12 → qShard24001 i = true :=
  joinCertIntervals (lo := 0) (mid := 6) (hi := 12)
  (joinCertIntervals (lo := 0) (mid := 3) (hi := 6)
    (joinCertIntervals (lo := 0) (mid := 1) (hi := 3)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_0)
      (joinCertIntervals (lo := 1) (mid := 2) (hi := 3)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_1)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_2)))
    (joinCertIntervals (lo := 3) (mid := 4) (hi := 6)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_3)
      (joinCertIntervals (lo := 4) (mid := 5) (hi := 6)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_4)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_5))))
  (joinCertIntervals (lo := 6) (mid := 9) (hi := 12)
    (joinCertIntervals (lo := 6) (mid := 7) (hi := 9)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_6)
      (joinCertIntervals (lo := 7) (mid := 8) (hi := 9)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_7)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_8)))
    (joinCertIntervals (lo := 9) (mid := 10) (hi := 12)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_9)
      (joinCertIntervals (lo := 10) (mid := 11) (hi := 12)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_10)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_11))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q24001chunk12 : ∀ i, 12 ≤ i → i < 24 → qShard24001 i = true :=
  joinCertIntervals (lo := 12) (mid := 18) (hi := 24)
  (joinCertIntervals (lo := 12) (mid := 15) (hi := 18)
    (joinCertIntervals (lo := 12) (mid := 13) (hi := 15)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_12)
      (joinCertIntervals (lo := 13) (mid := 14) (hi := 15)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_13)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_14)))
    (joinCertIntervals (lo := 15) (mid := 16) (hi := 18)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_15)
      (joinCertIntervals (lo := 16) (mid := 17) (hi := 18)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_16)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_17))))
  (joinCertIntervals (lo := 18) (mid := 21) (hi := 24)
    (joinCertIntervals (lo := 18) (mid := 19) (hi := 21)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_18)
      (joinCertIntervals (lo := 19) (mid := 20) (hi := 21)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_19)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_20)))
    (joinCertIntervals (lo := 21) (mid := 22) (hi := 24)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_21)
      (joinCertIntervals (lo := 22) (mid := 23) (hi := 24)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_22)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_23))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q24001chunk24 : ∀ i, 24 ≤ i → i < 36 → qShard24001 i = true :=
  joinCertIntervals (lo := 24) (mid := 30) (hi := 36)
  (joinCertIntervals (lo := 24) (mid := 27) (hi := 30)
    (joinCertIntervals (lo := 24) (mid := 25) (hi := 27)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_24)
      (joinCertIntervals (lo := 25) (mid := 26) (hi := 27)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_25)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_26)))
    (joinCertIntervals (lo := 27) (mid := 28) (hi := 30)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_27)
      (joinCertIntervals (lo := 28) (mid := 29) (hi := 30)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_28)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_29))))
  (joinCertIntervals (lo := 30) (mid := 33) (hi := 36)
    (joinCertIntervals (lo := 30) (mid := 31) (hi := 33)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_30)
      (joinCertIntervals (lo := 31) (mid := 32) (hi := 33)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_31)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_32)))
    (joinCertIntervals (lo := 33) (mid := 34) (hi := 36)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_33)
      (joinCertIntervals (lo := 34) (mid := 35) (hi := 36)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_34)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_35))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q24001chunk36 : ∀ i, 36 ≤ i → i < 47 → qShard24001 i = true :=
  joinCertIntervals (lo := 36) (mid := 41) (hi := 47)
  (joinCertIntervals (lo := 36) (mid := 38) (hi := 41)
    (joinCertIntervals (lo := 36) (mid := 37) (hi := 38)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_36)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_37))
    (joinCertIntervals (lo := 38) (mid := 39) (hi := 41)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_38)
      (joinCertIntervals (lo := 39) (mid := 40) (hi := 41)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_39)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_40))))
  (joinCertIntervals (lo := 41) (mid := 44) (hi := 47)
    (joinCertIntervals (lo := 41) (mid := 42) (hi := 44)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_41)
      (joinCertIntervals (lo := 42) (mid := 43) (hi := 44)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_42)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_43)))
    (joinCertIntervals (lo := 44) (mid := 45) (hi := 47)
      (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_44)
      (joinCertIntervals (lo := 45) (mid := 46) (hi := 47)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_45)
        (singletonCertInterval (P := fun j => qShard24001 j = true) shard24001_46))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q24001sound (d : ℕ) (hlo : 1 ≤ d) (hhi : d ≤ 24001) : d ∣ Q24001 := by
  let i := (d - 1) / 512
  have hi : i < 47 := by dsimp [i]; omega
  have hlow : 1 + 512 * i ≤ d := by dsimp [i]; omega
  have hhigh : d < 1 + 512 * i + 2 ^ 9 := by
    rw [show (2 : ℕ) ^ 9 = 512 by decide]
    dsimp [i]
    omega
  have hx : qShard24001 i = true := (joinCertIntervals (lo := 0) (mid := 24) (hi := 47)
  (joinCertIntervals (lo := 0) (mid := 12) (hi := 24)
    (q24001chunk0)
    (q24001chunk12))
  (joinCertIntervals (lo := 24) (mid := 36) (hi := 47)
    (q24001chunk24)
    (q24001chunk36))) i (Nat.zero_le _) hi
  have hmod : Q24001 % lcmTree 24001 9 (1 + 512 * i) = 0 := by simpa only [qShard24001, beq_iff_eq] using hx
  exact (dvd_lcmTree 24001 9 _ _ hlow hhigh hhi).trans (Nat.dvd_of_mod_eq_zero hmod)

private def Q50001 : ℕ := 4222978638449904770116605762307998520044123423533732167639477651541581450581770039845437123902585199997157118071589993576529274477627295024237449370325703677105001265672125461973092943612242384410311121778990396543604594051693637216310422184826338313340476997211986822007538618914180909249862250565998637467306124314077131289235324512340376045478302200184701689846411212974440364478825266973510680312810246331200869077969921428769707666786690921442054000670503307966211606861982432909803780465135564858489982094296904994067959371328398985296604749513026440758616555897353708773669712742792939956104907532796915460801200075048052283453220926568795593948318730250712919837904874708539160447344800030809459572169201884390825660970974285236279331447498937450272837073988051826848942060274222988199053941206151801688273657844081770097359837714417842176340105370837818405703305570868875807895557033001207572172078824841494449255727025883873031863201563403326813126194749451238607833761797429539472829027004452607660476391559116687817062197100682663532390771398395168568479009366467443695892948773294705831396823602007692024174514960851316864764446870289241223775641698780907616473541383643117006515615590757856372497367367753796598735370623522182400542205172210141967737797706359438733642195996725121439374007562445047821651224146239046577281433513378123061922299973029824071892306462588897583628911031767310866799063481989631450118760924599579702563626743315342930683162372155606050713109707567907898939429805190850663316318522275387922029569015011781117887029898500166659854231224323871056621680266126070047783974586369748053836836884494284529983238322550259168565219808540178562732210588261378843853194539292097744575628182911377737686452364008843563993252915257752132459172901297146286055392721057876982109613651221781116834581507906083672860989070060090169865938682191795081448114149634384596897179849290521487494129305595014629797263165658575461030447485252764641746935771884371336244758595079543656709867232597799740212971092315613757682331814125279978143937604384473322324433820685964285279987230664647323761695532706684996666602235447792570162446438715962577678789005647515894837944177674947186159409269874017959461280117432115849574590175848825128865187853741382133822190341393083763315673860155310130728195085895807622952978567881842222714968937485903245401592611746244488126075174809783111559815845494022324856858700772557609769818584064849780169553855333836902346735919174409072661837209028353291883405691919729542479135240357254774295889609498637230693261423926829669414212924135374461719033718758934963357224686873419924949175488392658361433248298988642610640250008644644767243077674238320338684308277548750085484240341497591555924829348362492003001121022030032499638924558183390219238426837306605088787027100246019880586050680315731289324956322756711492302641342471751371937637241563550184797403903617083872470380002474622938824109653924241679509752075711856397009379507886582650961837081814963703279163567441066827656111785510013118198585798134054449752109775017742979341964841677262196402491957049637984814994056550657139962206051261362714101907827473661526429738707367102367168604303602800150747419121187377972290380299513481562331174974283804527859195248504185569146049704935650427629210884926805516835537824491401164841177466977611214793311747322965517946645560684230147614095976433585887677795912990435017522622341468891771793629060213533273980753739569546470791891021501511120503852722489544119332911549609895370479053964041833651829913749388841665840308233483644471034367522205076021403405654285170303371658447861509324943695269785203723450643481896189595508636946985652713346925260445752123160806194331640532370672884261253856628094100559721393778611020832994659282275181042359993039038723561106175275696555338570260766866252116482889079985216843909358505194168727213404181685273311127084552073924533587464218511523313426743921355826851087403858029595645662301902782096696101305704951194955272640363977085939325224589369245144704613758832918877351587571550602890059484175749110097134994007489522898594074802563669798312388315573537303624728249453118370052262501515043677920274755769321716515256743154496347438277108949812978146039578272399330257950103076634457852211300185610975276178840413436130932845704183896844702779076057807288947910775179672084483200262653141448335015345962827867620395715714860882275463839124625079911428260105954781751220882875775099511489153805591084728003426385908347158456154666741906427501975895836127875300671493524700046768149132122748601543371253640297706136237832614426999870999286356259244938996110661955897779583932016892002238272378064001303228136889082574372980456758412863870177957133983472614590731451904314304848684636370163214674821426676453063547653699510483294377097919280229376427789513066445210318755688664677888154253551131295381886270145608856099919402481421607035020007096004206778575856632978182418859809772730133532573598099896690033236407599334331268191549834462810050140116959797573469570685034447346135948303271392936773825899598659291561471308610298441391516504740054665834749676761232091536503263879674984582935510134233375790542223897478649596206453766903632702313777760393709028786597767677128658557497582664233557587449301757164030546254063037534000798603124380812682581912062382993837972728639524055638520799273146443502612067466256340531888059862241001019999597290464551419888400394619729909922245831726473729188479989981615049819933886334984799159508083402156266036646032411913725733922140453727238911725872672010213858992881679606749332353054556846602625167439454338954077885704114229729492753963146441421402956055226827018288523044124735301324510893152097551435450629984000876527011716757679477763483179311452463246624785106469375916064649309220762599026474636199340569744145608078881860915696584707837675993398125812282590084969435690275829191911073208767660561629326568471818923664273058443669639744007919808645520056930794995432114617149804667948250167770392715887515029179436169297167145031541920908597148403260302062631423559832947543786232761063733144170668027054294589161274217180231489438101110266363112805106922866206914692123369180881171167677952814825357831363418549222475558043351134586437800164948603224225495155365910509536164694958893956194676302908717166329748344270767276925681198954773062000754003296504456826094634309874638140017962152851539430343732100060911250029414657074504107258007435708630375487091060381699387034617051322168016942248767492284548265475835131176904020445355975025535757472978771503476018026506705842270089667126704552998988037882530601060869984298916146860465978117074945439375909193403426906455306191282688374162591289255640294118683008760431798681442413981213179622497934130910799361531682904339907702269927335311840425451002707392272569676288674541858139099599612114303606971803222503667976353785406551860129223150035669861150349955272828464435942148532469953365719120812529205944337625409122645606035071802472131116713889743793350329298060051070795931002886472747452896895434525186699518704653027461487594199229027431342737034662063881945238636040652440066100470483819017215647270560579776040719594459612635524817635387820911616088437372050117562577984881217908299640306132909500123549152383726616308449874039213910552987057881254095251790765153396352053979457407774321302896488615696367683076447460248176017985226809161922457621277711975531840935314312271435267087559044828880748676618083290093806851037358650430289926837983342529860325037663193284383288617047291273963785963058841883394374387179922740824700539088923713125032028144935157775165381507561673558636367996156779407471604221713942257903281627269140284302854695995097337576277779511481895529611594303850445345275201036791265194651313683177976458786460367497245399514320864365216917914342917925797319459713098877732427544329064653149859982281302484311063305809611481900327517618989086069192966382504772730915561615223836465675592744253101786055477827698538649313382704793180547468090186751972190761461399862426344594146640943105933647941524491763156602567592347186304078781623583229111841845613130903976756535470934733595683877699029657410617536055190500529185989731093515971805564840202356530028247290662173048246690031865256514735230982106194533946697562349152598393297695331052459090647928339013190539555975591960274279942836321948406049074739633144130948234868213908721485370013291334523871573282536154316468806825460027161905405668237739677053018209359207352367661797466045805668911309601975866434091482689120045144044869113764784254861833003563632022687996703645436069040129176784390191521954409436368749823776151126838180500025809350860303648321890784313315887135913362381957628314108576999125462539378896761360392582553379810001292446836569745473969891531443849047857335666435559810413692049645316966212177987557428750936520595177160550820663018343733134024988166584883588472334004020231831693237302847714211689266132715341490072634337020811441987352806546383223619907190927931385115161637934438232061724366995242288681610582427480817144664824134267972539208553215372044106275594505463275058605434353851916769138597169584012869329413532585434117270612539286142299553939782284909390653351260244782232244486765368098070856757600748816450070899765707901952723557181720053645489148841307333330549881658313809743062817506053897750742003012570393418849920416217685067849257516641376870470187657467128941163221211390634829538285629786651768199443969945148189525426975914625678499069056224246021383670978715970010913526584791104107093118053426591702880049013949208623906464091382945398141344868935993161089013634560891202090667792897368159928041808533331349999591093704642700787080451583616614208752389628464079290383849001072812374074897415013835814039349705901120645682672474104411499097909054765692277281550983614374604426459439257997911354899866161310746442751179279052906193404663919391277633586308421299677899223182407628038583745914696932402951857276601062736668783685877164299007189398766174638654217777577261224477706020112715475940679483446389950986207190224204673239006800167272309520255561857169179327799752623788314550462414293237827516125364439965706560423012534692449432275706187615344125372488219770778802052334778949036090335998089795989133300381150023137793388027243027193913712371714068089029831572724680121983439474606864524177849186528844332931720327120588130409012374277149157317126394948751179979753543682050743676924946040530033195362877701506946849835562838032495153341088266251022013647178381417773740863639335765783308346050896368574124361746156379372922367594334707530800791746956642781666988999480465527000010402257503801466448495849249677677833119373615768284616050504976363623040319035491851248843767539441717653081790612936519431636039384457903541716766066257545769888738029376826696644045735667838820030646676183852891360997685472475587446542507688818569573992048342052444045049987676224518130661758733199532636263210456784787428362849933125590186252736446768967614122522974365219478267469707799056100383135418086733840648653575043998789240725321231164219760578643744989370764011685343613059972846765453325233930785327474698977507422711940626190148142705162074593817785438473300139206384181744005011318537578599826797752381340824838599013979404732465258981232366755818521637117807794986446704427116180180138314690359329181536813924960936271309708561989827946356658196457033497325631691037177627558227385426458697325225413844459514815881821926659568841511132911661002289464312036035718080125561467781580401705129210249915430344323059170883330100080847102201710792933278359162439556636821949214655677123499804211279883641554833207391210231271427538435004198862145108291205638333100715127763596790839455521808643756329460090362029819087661951325129596902697695141293515185737607082258157898485890700807565202764957054450589549538356631419562240545941468823775295015340287181419732691718044711924840279800617259482641323607358641986634809672827152994562085879294393443015368276557757543904458633924492576264645191400319964941215602073337562239452273878983578692760124212854748880896297573629753003167285302276205592961854152973933082814373492341598217608297438801789639043259775948689316306197331880955469450751490453104768432131111099057626899748837462027623149630859609968410999039367177333681531160513278410412870152122485470181906146313280293615797639607744069489323470421011434102052801455874910091321913898016912692170536266268042749108463724162950447637993947790359425594545179658690984679229833850197427793063381132398897285617685806748026978255165922818833091303851183038330376102666816207401974106611427502561827971469542996842536797145899573427884498530893500228577998303111876516296055555733482466538892276254740297015259620504905730887125512333938813134836988724099245844759968067466707778466757756082326293615585084467806143107149128063901348248685575123114550700511855589872630805177538324074618655802996008590152786896636838520540733779397065157029831467942155943376141267625360489307118878318017871263288709510560872226878439777812651835732572709377702891939940261291994612402594888756414140790546863379325313575140019515602903294108822626966695420554565149271565671596430834744957341001295036292772380690956657929765899023043235974992970777232590578653986103874744734717030386559514590650833115192997835720473095042885295191062612214528303259762970626734346870069133895757634621447974284108326981990940353992474328932352040991312945415862096819662442160971478577793197439206656134135239031313863189204306331922185834989468109114663348119819628657392145826172427068807968272712223440322729272689522689311277111305495884041843812915042432895003574593867641281478337154547528480622922057688494923010160572689326023503751373019554692705882869779129963422769399819707509617996816967295119612303288625127300262253693734767185001675566555469057386648468811881366743178934327852248600409453546978420608308706117787923590180187757365244156926392630121496255397980020050137690542440710530093889217857847939538511009194881738208254852070948452677525678667901336332515995596668606634608923521620917671381110899379508715084349688566138285478581884815400207330255084576557509827231158695753080851646721030251463852675808149257560300726810875668005473062254322115914135585782569490017875325580692423250214488426880032148163615130138964447871629898934658064121285765162000869635354042220135404918434004215153880020185625341426076089543778151820561737997956507766191682536730375629544443126503138632115110487738487360413467741574291426146846847118165595742583320846269769166856067037393218122946250479976474891466682909186970979868968194599619889680903424305840692517377436150148903227614169421577045517992798871257124924319929387678896268457212140093658400096155650500265512655930938916763650316057144552891478362694917408598220156320955960379961134940617281212413289365563790444202231054077014679828327956042982433649095150809650478542425104291143350264499129551274373549373880532813701132994967198515868311505170124405990668869775902034234199961326296291867239699361619908155356487353813145887250558542327792941213423599128854248095670581127994665189743307701838526570063628780291148145248682243894545479103087788901317782222510283902981174545096008432266633631581828952721120656919842566016468543981495053708353998341997155363355113552705788255562077485682802572758008888192191309584077197405483817176174860839204215451145223661785075926518150643587991805724617818940859502785990049707537162064252657151467023714502316567726812252822481078970990839872471573317549047367825145512788152122135530804933771721030429068806074523824676293447829886843396033784194390209931260752773564835044371428872083097290380745292053966230405068588217010355097969959401817196552490986256468671872343053095855642328970546596335919680970846011054140730635515780703746755707740643872605410834895779871890135546076574164136615907047456621902701530132255742344053865762775590311957334770601435564578420944340228670194496265069180184257617514577103828173050545506986449092874075780333976646910566976761989789626121563353436979571978034066563399802621782982851234998462831758827711547346889660735897864772356362521364592560232238617899978251931543680480472631425332154469676232770526341218846482516729854419181333989016514522271375101992052885184731421624549909846063049644997374913022965021850019921372709494135715894819069070112389499351671971477035011517820297691052689930641904069605539773665561390832739769070809716133150972173811399901280440628194359896525964085719368567212535649455225176960396345090920713040110966894228523719756759335715875378747206288409888051420179256458350303830924128599689677748302039192425285649916086768096134912381952231405758662240928082514256123173986920801632634499904639897459096660375443978514813905770491000468256362111142655103784852948894156176642446730451423777597300715211374243369367211316831846203295169540517507921636373748622771623202830589823559816254342684667128086912374251449859083953199000605686521806615709807910223521584562687029894541334247365007018925466492623016609210626793969806111814138219052254180822154054161754280909095498107821882040791207792140411236947289147226228068718900858752031437493403982995318362229781411168917873025408947244277289083760046426932413138409621632875392078960453321568501541028194113213497030644703036702254178942097059244611304135524759820518277249804917882687577373386237082717571535636936159126333136424804185070869531908774762167438798678299237781482824348392031198251160402021407780836355601645494168316655748706078337907908421126133838285401548348712626047430340148275596491331383981866914256905605656874461448551689739675485444276344572883860993981890396923769612102641943606329761384118595776269981222909651109989284054508888022354839922944708943835404810022280131549073338507570894810005838852941704057856441660700109116049020478773087031003340788739183403296067685320591297059438995184491051280520064135530431612572394918223087713426337489556856988696550640269290025035409770442123014046766497586519675468375524582361255659967572640535309179268142423436678941771268593734472700406945180543162162805026656730071184220690867255941082498098487619178944851219812512181616090529482688299226991857465181892520908820202667186007838427852802241531735239602173964105809085727608462605728064553883061742510413752242859425245307192969603249150717243902671198111864873689580863156893244704486962012062314933824110999916811925849176273542780621412617844358142715779951496949769042266238771993921839517381943581729318417897687603550618047306816431923671252004085120252149951844682552686852070105309728229968766881439645684739712264851731462840018582203598205917392180711428485078779485003572598770003418994234846207251218498391651858257789205414817014869094488619529283551319919239194258674511852469101274544645849979000368469496331362096383135494876951344159192760316161953690254154197200191675239866427437310098658739436089362241368853124034513671481096212361278004167080137594898575836259962386019191388486003811530306109334154434795143289807123115337997627672130759658319635324827034194305351975936012711874472532407613715537910798812167838007709329910797690622404830822601124189840225318420265046145729032794582805579546889790432737507018254994416507237397601931686192170159614060423585926177693492137120954550764002688845297630581127103644075298052372343317173424455237946688789450223252397990026712326140059317253662712734834245234866735922437817249330871011636777551377796874347793170648595806650678714090227505265764224379659987061082618673595466514472921240720481171965041243010749088531908825098503619797713297878680596203093253047116538922506122175474306550369537056242185719203528199748940167074436469971424714050624379711093889252478523545696147014884702481786799361229782935780819239949146576446398905511308685309943878886753973445184177840016459148866524050190904200617036771382316321779780265634809242573242647452655217167310846143590650192697907806298459024417661387368566785452120123560385483878238604130855441920668359998449095564469384188914172715187813085331067689203756708900213184093333986037344242582197999525554102683420520682007071761707590953904919259371897343714255434458155309487013971869039132013230218485285736008913179444203937695659448311410081729907882811347201946849481570646188028837898829749025120078187857476148407901095642550231102640560518482779183118949063202319793514636389218022500195573963637271053798894934644868691310538116865444753200369353262427098572008884464993647818829406913307630573661948622435589682971945715235594847740907859314039789048438563331761086496920381725608425257902923919574770258761052540615820090153530526798426272851827500843538009884955198804142954278550839378900978242816697418886613884639458321143648147367335956282514139731729782589570419244803264068753948629461820366386767589356433832535427565675895476449228580953084289584318389998263559606324654175422169009382121590961751185646091881253825582962670742855379127898972232330424879659966690766769068538937954734899417105671076771054693617497093706522963209754057143414678114272957506439401624634579914844512794202871052003728003645719582070571420388083659424444828434453525262214328177166018197852876764434604802624707076672712439995759371538852565178447330821167684400377947817072274525606439289126145686968685402237946219247840437461603436774471931556813595677748383283325194843772006313376403713789200696112952579046869975468764210526970151236386978197332283784857044439111940390348322959757824000000

private def qShard50001 (i : ℕ) : Bool := Q50001 % lcmTree 50001 9 (1 + 512 * i) == 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_0 : qShard50001 0 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_1 : qShard50001 1 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_2 : qShard50001 2 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_3 : qShard50001 3 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_4 : qShard50001 4 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_5 : qShard50001 5 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_6 : qShard50001 6 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_7 : qShard50001 7 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_8 : qShard50001 8 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_9 : qShard50001 9 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_10 : qShard50001 10 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_11 : qShard50001 11 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_12 : qShard50001 12 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_13 : qShard50001 13 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_14 : qShard50001 14 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_15 : qShard50001 15 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_16 : qShard50001 16 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_17 : qShard50001 17 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_18 : qShard50001 18 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_19 : qShard50001 19 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_20 : qShard50001 20 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_21 : qShard50001 21 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_22 : qShard50001 22 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_23 : qShard50001 23 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_24 : qShard50001 24 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_25 : qShard50001 25 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_26 : qShard50001 26 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_27 : qShard50001 27 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_28 : qShard50001 28 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_29 : qShard50001 29 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_30 : qShard50001 30 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_31 : qShard50001 31 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_32 : qShard50001 32 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_33 : qShard50001 33 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_34 : qShard50001 34 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_35 : qShard50001 35 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_36 : qShard50001 36 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_37 : qShard50001 37 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_38 : qShard50001 38 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_39 : qShard50001 39 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_40 : qShard50001 40 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_41 : qShard50001 41 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_42 : qShard50001 42 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_43 : qShard50001 43 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_44 : qShard50001 44 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_45 : qShard50001 45 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_46 : qShard50001 46 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_47 : qShard50001 47 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_48 : qShard50001 48 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_49 : qShard50001 49 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_50 : qShard50001 50 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_51 : qShard50001 51 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_52 : qShard50001 52 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_53 : qShard50001 53 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_54 : qShard50001 54 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_55 : qShard50001 55 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_56 : qShard50001 56 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_57 : qShard50001 57 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_58 : qShard50001 58 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_59 : qShard50001 59 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_60 : qShard50001 60 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_61 : qShard50001 61 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_62 : qShard50001 62 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_63 : qShard50001 63 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_64 : qShard50001 64 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_65 : qShard50001 65 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_66 : qShard50001 66 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_67 : qShard50001 67 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_68 : qShard50001 68 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_69 : qShard50001 69 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_70 : qShard50001 70 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_71 : qShard50001 71 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_72 : qShard50001 72 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_73 : qShard50001 73 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_74 : qShard50001 74 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_75 : qShard50001 75 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_76 : qShard50001 76 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_77 : qShard50001 77 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_78 : qShard50001 78 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_79 : qShard50001 79 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_80 : qShard50001 80 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_81 : qShard50001 81 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_82 : qShard50001 82 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_83 : qShard50001 83 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_84 : qShard50001 84 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_85 : qShard50001 85 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_86 : qShard50001 86 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_87 : qShard50001 87 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_88 : qShard50001 88 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_89 : qShard50001 89 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_90 : qShard50001 90 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_91 : qShard50001 91 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_92 : qShard50001 92 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_93 : qShard50001 93 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_94 : qShard50001 94 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_95 : qShard50001 95 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_96 : qShard50001 96 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem shard50001_97 : qShard50001 97 = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001chunk0 : ∀ i, 0 ≤ i → i < 12 → qShard50001 i = true :=
  joinCertIntervals (lo := 0) (mid := 6) (hi := 12)
  (joinCertIntervals (lo := 0) (mid := 3) (hi := 6)
    (joinCertIntervals (lo := 0) (mid := 1) (hi := 3)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_0)
      (joinCertIntervals (lo := 1) (mid := 2) (hi := 3)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_1)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_2)))
    (joinCertIntervals (lo := 3) (mid := 4) (hi := 6)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_3)
      (joinCertIntervals (lo := 4) (mid := 5) (hi := 6)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_4)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_5))))
  (joinCertIntervals (lo := 6) (mid := 9) (hi := 12)
    (joinCertIntervals (lo := 6) (mid := 7) (hi := 9)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_6)
      (joinCertIntervals (lo := 7) (mid := 8) (hi := 9)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_7)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_8)))
    (joinCertIntervals (lo := 9) (mid := 10) (hi := 12)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_9)
      (joinCertIntervals (lo := 10) (mid := 11) (hi := 12)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_10)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_11))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001chunk12 : ∀ i, 12 ≤ i → i < 24 → qShard50001 i = true :=
  joinCertIntervals (lo := 12) (mid := 18) (hi := 24)
  (joinCertIntervals (lo := 12) (mid := 15) (hi := 18)
    (joinCertIntervals (lo := 12) (mid := 13) (hi := 15)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_12)
      (joinCertIntervals (lo := 13) (mid := 14) (hi := 15)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_13)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_14)))
    (joinCertIntervals (lo := 15) (mid := 16) (hi := 18)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_15)
      (joinCertIntervals (lo := 16) (mid := 17) (hi := 18)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_16)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_17))))
  (joinCertIntervals (lo := 18) (mid := 21) (hi := 24)
    (joinCertIntervals (lo := 18) (mid := 19) (hi := 21)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_18)
      (joinCertIntervals (lo := 19) (mid := 20) (hi := 21)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_19)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_20)))
    (joinCertIntervals (lo := 21) (mid := 22) (hi := 24)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_21)
      (joinCertIntervals (lo := 22) (mid := 23) (hi := 24)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_22)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_23))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001chunk24 : ∀ i, 24 ≤ i → i < 36 → qShard50001 i = true :=
  joinCertIntervals (lo := 24) (mid := 30) (hi := 36)
  (joinCertIntervals (lo := 24) (mid := 27) (hi := 30)
    (joinCertIntervals (lo := 24) (mid := 25) (hi := 27)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_24)
      (joinCertIntervals (lo := 25) (mid := 26) (hi := 27)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_25)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_26)))
    (joinCertIntervals (lo := 27) (mid := 28) (hi := 30)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_27)
      (joinCertIntervals (lo := 28) (mid := 29) (hi := 30)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_28)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_29))))
  (joinCertIntervals (lo := 30) (mid := 33) (hi := 36)
    (joinCertIntervals (lo := 30) (mid := 31) (hi := 33)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_30)
      (joinCertIntervals (lo := 31) (mid := 32) (hi := 33)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_31)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_32)))
    (joinCertIntervals (lo := 33) (mid := 34) (hi := 36)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_33)
      (joinCertIntervals (lo := 34) (mid := 35) (hi := 36)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_34)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_35))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001chunk36 : ∀ i, 36 ≤ i → i < 48 → qShard50001 i = true :=
  joinCertIntervals (lo := 36) (mid := 42) (hi := 48)
  (joinCertIntervals (lo := 36) (mid := 39) (hi := 42)
    (joinCertIntervals (lo := 36) (mid := 37) (hi := 39)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_36)
      (joinCertIntervals (lo := 37) (mid := 38) (hi := 39)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_37)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_38)))
    (joinCertIntervals (lo := 39) (mid := 40) (hi := 42)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_39)
      (joinCertIntervals (lo := 40) (mid := 41) (hi := 42)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_40)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_41))))
  (joinCertIntervals (lo := 42) (mid := 45) (hi := 48)
    (joinCertIntervals (lo := 42) (mid := 43) (hi := 45)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_42)
      (joinCertIntervals (lo := 43) (mid := 44) (hi := 45)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_43)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_44)))
    (joinCertIntervals (lo := 45) (mid := 46) (hi := 48)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_45)
      (joinCertIntervals (lo := 46) (mid := 47) (hi := 48)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_46)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_47))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001chunk48 : ∀ i, 48 ≤ i → i < 60 → qShard50001 i = true :=
  joinCertIntervals (lo := 48) (mid := 54) (hi := 60)
  (joinCertIntervals (lo := 48) (mid := 51) (hi := 54)
    (joinCertIntervals (lo := 48) (mid := 49) (hi := 51)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_48)
      (joinCertIntervals (lo := 49) (mid := 50) (hi := 51)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_49)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_50)))
    (joinCertIntervals (lo := 51) (mid := 52) (hi := 54)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_51)
      (joinCertIntervals (lo := 52) (mid := 53) (hi := 54)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_52)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_53))))
  (joinCertIntervals (lo := 54) (mid := 57) (hi := 60)
    (joinCertIntervals (lo := 54) (mid := 55) (hi := 57)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_54)
      (joinCertIntervals (lo := 55) (mid := 56) (hi := 57)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_55)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_56)))
    (joinCertIntervals (lo := 57) (mid := 58) (hi := 60)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_57)
      (joinCertIntervals (lo := 58) (mid := 59) (hi := 60)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_58)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_59))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001chunk60 : ∀ i, 60 ≤ i → i < 72 → qShard50001 i = true :=
  joinCertIntervals (lo := 60) (mid := 66) (hi := 72)
  (joinCertIntervals (lo := 60) (mid := 63) (hi := 66)
    (joinCertIntervals (lo := 60) (mid := 61) (hi := 63)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_60)
      (joinCertIntervals (lo := 61) (mid := 62) (hi := 63)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_61)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_62)))
    (joinCertIntervals (lo := 63) (mid := 64) (hi := 66)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_63)
      (joinCertIntervals (lo := 64) (mid := 65) (hi := 66)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_64)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_65))))
  (joinCertIntervals (lo := 66) (mid := 69) (hi := 72)
    (joinCertIntervals (lo := 66) (mid := 67) (hi := 69)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_66)
      (joinCertIntervals (lo := 67) (mid := 68) (hi := 69)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_67)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_68)))
    (joinCertIntervals (lo := 69) (mid := 70) (hi := 72)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_69)
      (joinCertIntervals (lo := 70) (mid := 71) (hi := 72)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_70)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_71))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001chunk72 : ∀ i, 72 ≤ i → i < 84 → qShard50001 i = true :=
  joinCertIntervals (lo := 72) (mid := 78) (hi := 84)
  (joinCertIntervals (lo := 72) (mid := 75) (hi := 78)
    (joinCertIntervals (lo := 72) (mid := 73) (hi := 75)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_72)
      (joinCertIntervals (lo := 73) (mid := 74) (hi := 75)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_73)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_74)))
    (joinCertIntervals (lo := 75) (mid := 76) (hi := 78)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_75)
      (joinCertIntervals (lo := 76) (mid := 77) (hi := 78)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_76)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_77))))
  (joinCertIntervals (lo := 78) (mid := 81) (hi := 84)
    (joinCertIntervals (lo := 78) (mid := 79) (hi := 81)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_78)
      (joinCertIntervals (lo := 79) (mid := 80) (hi := 81)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_79)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_80)))
    (joinCertIntervals (lo := 81) (mid := 82) (hi := 84)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_81)
      (joinCertIntervals (lo := 82) (mid := 83) (hi := 84)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_82)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_83))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001chunk84 : ∀ i, 84 ≤ i → i < 96 → qShard50001 i = true :=
  joinCertIntervals (lo := 84) (mid := 90) (hi := 96)
  (joinCertIntervals (lo := 84) (mid := 87) (hi := 90)
    (joinCertIntervals (lo := 84) (mid := 85) (hi := 87)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_84)
      (joinCertIntervals (lo := 85) (mid := 86) (hi := 87)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_85)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_86)))
    (joinCertIntervals (lo := 87) (mid := 88) (hi := 90)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_87)
      (joinCertIntervals (lo := 88) (mid := 89) (hi := 90)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_88)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_89))))
  (joinCertIntervals (lo := 90) (mid := 93) (hi := 96)
    (joinCertIntervals (lo := 90) (mid := 91) (hi := 93)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_90)
      (joinCertIntervals (lo := 91) (mid := 92) (hi := 93)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_91)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_92)))
    (joinCertIntervals (lo := 93) (mid := 94) (hi := 96)
      (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_93)
      (joinCertIntervals (lo := 94) (mid := 95) (hi := 96)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_94)
        (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_95))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001chunk96 : ∀ i, 96 ≤ i → i < 98 → qShard50001 i = true :=
  joinCertIntervals (lo := 96) (mid := 97) (hi := 98)
  (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_96)
  (singletonCertInterval (P := fun j => qShard50001 j = true) shard50001_97)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem q50001sound (d : ℕ) (hlo : 1 ≤ d) (hhi : d ≤ 50001) : d ∣ Q50001 := by
  let i := (d - 1) / 512
  have hi : i < 98 := by dsimp [i]; omega
  have hlow : 1 + 512 * i ≤ d := by dsimp [i]; omega
  have hhigh : d < 1 + 512 * i + 2 ^ 9 := by
    rw [show (2 : ℕ) ^ 9 = 512 by decide]
    dsimp [i]
    omega
  have hx : qShard50001 i = true := (joinCertIntervals (lo := 0) (mid := 48) (hi := 98)
  (joinCertIntervals (lo := 0) (mid := 24) (hi := 48)
    (joinCertIntervals (lo := 0) (mid := 12) (hi := 24)
      (q50001chunk0)
      (q50001chunk12))
    (joinCertIntervals (lo := 24) (mid := 36) (hi := 48)
      (q50001chunk24)
      (q50001chunk36)))
  (joinCertIntervals (lo := 48) (mid := 72) (hi := 98)
    (joinCertIntervals (lo := 48) (mid := 60) (hi := 72)
      (q50001chunk48)
      (q50001chunk60))
    (joinCertIntervals (lo := 72) (mid := 84) (hi := 98)
      (q50001chunk72)
      (joinCertIntervals (lo := 84) (mid := 96) (hi := 98)
        (q50001chunk84)
        (q50001chunk96))))) i (Nat.zero_le _) hi
  have hmod : Q50001 % lcmTree 50001 9 (1 + 512 * i) = 0 := by simpa only [qShard50001, beq_iff_eq] using hx
  exact (dvd_lcmTree 50001 9 _ _ hlow hhigh hhi).trans (Nat.dvd_of_mod_eq_zero hmod)
private def adaptiveCutoffs : List ℕ := [301, 1001, 4001, 12001, 24001, 50001]
private def adaptiveQ : ℕ → ℕ
  | 301 => Q301
  | 1001 => Q1001
  | 4001 => Q4001
  | 12001 => Q12001
  | 24001 => Q24001
  | 50001 => Q50001
  | _ => 1

private theorem adaptiveQ_dvd (B : ℕ) (hB : B ∈ adaptiveCutoffs) :
    ∀ d, 1 ≤ d → d ≤ B → d ∣ adaptiveQ B := by
  simp only [adaptiveCutoffs,List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
  · exact q301sound
  · exact q1001sound
  · exact q4001sound
  · exact q12001sound
  · exact q24001sound
  · exact q50001sound

private theorem adaptiveCutoffs_pos {B} (hB : B ∈ adaptiveCutoffs) : 0 < B := by
  simp only [adaptiveCutoffs,List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    

private structure AdaptiveRow where
  B : ℕ
  capU : ℕ
  capV : ℕ
  isBack : Bool
  Lu : List ℕ
  Lv : List ℕ

private def adaptiveOK (fu fv : ℕ) (r : AdaptiveRow) : Bool :=
  decide (r.B ∈ adaptiveCutoffs) &&
  goodSet r.B r.capU (adaptiveQ r.B) fu r.Lu &&
  goodSet r.B r.capV (adaptiveQ r.B) fv r.Lv &&
  (if r.isBack then linearGap r.B r.capU fv fu r.Lv r.Lu
   else linearGap r.B r.capV fu fv r.Lu r.Lv)

private theorem adaptiveOK_sound {fu fv : ℕ} {r : AdaptiveRow}
    (h : adaptiveOK fu fv r = true) : fu.totient ≠ fv.totient := by
  simp only [adaptiveOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, hU⟩,hV⟩,hTest⟩ := h
  have hQ := adaptiveQ_dvd r.B hb
  have hpos := adaptiveCutoffs_pos hb
  have hUi := goodSet_sound hQ hU
  have hVi := goodSet_sound hQ hV
  cases hbck : r.isBack
  · have hTest' : linearGap r.B r.capV fu fv r.Lu r.Lv = true := by simpa only [hbck, Bool.false_eq_true, if_false] using hTest
    exact linearGap_sound hpos hUi hVi hTest'
  · have hTest' : linearGap r.B r.capU fv fu r.Lv r.Lu = true := by simpa only [hbck, if_true] using hTest
    exact Ne.symm (linearGap_sound hpos hVi hUi hTest')

private def adaptiveChk (a b : ℕ) : List AdaptiveRow → Bool
  | [] => true
  | r :: rest => adaptiveOK a b r && adaptiveChk b (a + b) rest

private theorem adaptiveChk_sound (rest : List AdaptiveRow) :
    ∀ n, adaptiveChk (Nat.fib n) (Nat.fib (n + 1)) rest = true →
      ∀ k, k < rest.length → (Nat.fib (n + k)).totient ≠ (Nat.fib (n + k + 1)).totient := by
  induction rest with
  | nil => intro n _ k hk; simp at hk
  | cons r rest ih =>
    intro n h k hk
    simp only [adaptiveChk, Bool.and_eq_true] at h
    obtain ⟨hr, ht⟩ := h
    cases k with
    | zero => simpa only [Nat.add_zero] using (adaptiveOK_sound hr)
    | succ k =>
      have hFib : Nat.fib n + Nat.fib (n + 1) = Nat.fib (n + 1 + 1) := (Nat.fib_add_two).symm
      rw [hFib] at ht
      have hLess : k < rest.length := by simp at hk; omega
      have hv := ih (n + 1) ht k hLess
      simpa only [show n + 1 + k = n + (k+1) by omega] using hv

private def adaptiveCert (start : ℕ) (rows : List AdaptiveRow) : Bool :=
  adaptiveChk (Nat.fastFib start) (Nat.fastFib (start + 1)) rows

private theorem adaptiveCover {start k : ℕ} {rows : List AdaptiveRow}
    (h : adaptiveCert start rows = true) (hlen : rows.length = k) :
    ∀ n, start ≤ n → n < start + k → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient := by
  simp only [adaptiveCert, Nat.fastFib_eq] at h
  intro n hlo hhi
  have hb : n - start < rows.length := by omega
  have hn := adaptiveChk_sound rows start h (n - start) hb
  simpa only [Nat.add_sub_of_le hlo] using hn

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3032 : adaptiveCert 3032
  [⟨1001,211,211,false,[3,7,757],[2,17,673]⟩,
   ⟨1001,211,211,false,[2,17,673],[73,149]⟩,
   ⟨1001,211,211,false,[73,149],[5]⟩,
   ⟨1001,211,211,true,[5],[2,3,43,89,137,139,199,307,461,691,829]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3036 : adaptiveCert 3036
  [⟨1001,211,211,false,[2,3,43,89,137,139,199,307,461,691,829],[]⟩,
   ⟨1001,211,211,false,[],[13,29,97,433,557]⟩,
   ⟨4001,176,176,true,[13,29,97,433,557,2417,3037],[2]⟩,
   ⟨4001,176,176,false,[2],[3,5,7,11,37,41,47,113,191,607,761,1601,1823,2161,2207,2281,3041]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3040 : adaptiveCert 3040
  [⟨1001,211,211,false,[3,5,7,11,37,41,47,113,191,607,761],[]⟩,
   ⟨1001,211,211,true,[],[2,17,19,79,233,337,521,859]⟩,
   ⟨1001,211,211,false,[2,17,19,79,233,337,521,859],[]⟩,
   ⟨4001,176,176,false,[1597],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3044 : adaptiveCert 3044
  [⟨4001,176,176,true,[3],[2,5,13,61,173,421,1217]⟩,
   ⟨1001,211,212,false,[2,5,13,61,173,421],[]⟩,
   ⟨1001,212,212,false,[],[89]⟩,
   ⟨1001,212,212,true,[89],[2,3,7,23,509]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3048 : adaptiveCert 3048
  [⟨1001,212,212,false,[2,3,7,23,509],[]⟩,
   ⟨4001,176,176,false,[],[5,11,101,151,2441,3001]⟩,
   ⟨12001,156,156,false,[5,11,101,151,2441,3001,4513,6101,9151],[2,17,53,109,677]⟩,
   ⟨1001,212,212,false,[2,17,53,109,677],[3,13,29,281]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3052 : adaptiveCert 3052
  [⟨1001,212,212,false,[3,13,29,281],[]⟩,
   ⟨4001,177,177,true,[],[2,1019]⟩,
   ⟨1001,212,212,false,[2],[5,233]⟩,
   ⟨4001,177,177,false,[5,233],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3056 : adaptiveCert 3056
  [⟨1001,212,212,false,[3,7,47],[2]⟩,
   ⟨1001,212,212,false,[2],[89,199,277]⟩,
   ⟨1001,212,212,false,[89,199,277],[13,37,113]⟩,
   ⟨1001,212,212,true,[13,37,113],[2,3,5,11,17,19,31,41,61,67,107,181,409,541,919]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3060 : adaptiveCert 3060
  [⟨301,257,257,false,[2,3,5,11,17,19,31,41,61,67,107,181],[]⟩,
   ⟨1001,213,213,false,[],[]⟩,
   ⟨4001,177,177,true,[],[2]⟩,
   ⟨1001,213,213,false,[2],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3064 : adaptiveCert 3064
  [⟨1001,213,213,false,[3,7],[5]⟩,
   ⟨4001,177,177,true,[5],[2,13,29,211,421,439]⟩,
   ⟨1001,213,213,false,[2,13,29,211,421,439],[]⟩,
   ⟨4001,177,177,false,[],[3,233,353,521,709,3067]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3068 : adaptiveCert 3068
  [⟨4001,177,177,false,[3,233,353,521,709,3067],[2,17,89,197,557,2417]⟩,
   ⟨1001,213,213,false,[2,17,89,197,557],[5,11,613]⟩,
   ⟨1001,213,213,false,[5,11,613],[73,149]⟩,
   ⟨1001,213,213,true,[73,149],[2,3,7,23,47,127,383,769]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3072 : adaptiveCert 3072
  [⟨1001,213,213,false,[2,3,7,23,47,127,383,769],[13,877]⟩,
   ⟨1001,213,213,false,[13,877],[59,953]⟩,
   ⟨1001,213,214,true,[59,953],[2,5,61,821]⟩,
   ⟨1001,214,214,false,[2,5,61,821],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3076 : adaptiveCert 3076
  [⟨1001,214,214,false,[3],[]⟩,
   ⟨1001,214,214,true,[],[2,17,19,37,53,109,113,229,797]⟩,
   ⟨1001,214,214,false,[2,17,19,37,53,109,113,229,797],[]⟩,
   ⟨1001,214,214,true,[],[3,5,7,11,13,29,41,43,71,89,199,263,281,307,331,661,881,911,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3080 : adaptiveCert 3080
  [⟨1001,214,214,false,[3,5,7,11,13,29,41,43,71,89,199,263,281,307,331,661,881,911,967],[2,157,233]⟩,
   ⟨1001,214,214,false,[2,157,233],[139,269,461]⟩,
   ⟨1001,214,214,false,[139,269,461],[]⟩,
   ⟨1001,214,214,true,[],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3084 : adaptiveCert 3084
  [⟨1001,214,214,false,[2,3],[5]⟩,
   ⟨1001,214,214,false,[5],[]⟩,
   ⟨1001,214,214,true,[],[2,13,17,97,293,421]⟩,
   ⟨1001,214,214,false,[2,13,17,97,293,421],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3088 : adaptiveCert 3088
  [⟨1001,214,215,false,[3,7,47],[]⟩,
   ⟨1001,215,215,true,[],[2,5,11,31,61,617,619]⟩,
   ⟨1001,215,215,false,[2,5,11,31,61,617,619],[89]⟩,
   ⟨4001,179,179,false,[89],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3092 : adaptiveCert 3092
  [⟨4001,179,179,false,[3],[2]⟩,
   ⟨1001,215,215,false,[2],[13,29,233,239,521]⟩,
   ⟨1001,215,215,false,[13,29,233,239,521],[5]⟩,
   ⟨1001,215,215,true,[5],[2,3,7,17,19,23,107,257,773]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3096 : adaptiveCert 3096
  [⟨1001,215,215,false,[2,3,7,17,19,23,107,257,773],[37,113,977]⟩,
   ⟨1001,215,215,false,[37,113,977],[]⟩,
   ⟨4001,179,179,true,[],[2]⟩,
   ⟨1001,215,215,false,[2],[3,5,11,41,101,151,311,401,557]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3100 : adaptiveCert 3100
  [⟨1001,215,215,false,[3,5,11,41,101,151,311,401,557],[13]⟩,
   ⟨4001,179,179,true,[13],[2,89,199,1033,2069]⟩,
   ⟨1001,215,215,false,[2,89,199],[]⟩,
   ⟨4001,179,179,true,[],[3,7,47,193,389,2207,3299]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3104 : adaptiveCert 3104
  [⟨12001,158,158,false,[3,7,47,193,389,2207,3299,6983],[2,5,17,53,61,109,137,829,1381]⟩,
   ⟨1001,216,216,false,[2,5,17,53,61,109,137,829],[]⟩,
   ⟨1001,216,216,false,[],[233]⟩,
   ⟨1001,216,216,true,[233],[2,3,13,29,73,83,149,211,281,421,443]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3108 : adaptiveCert 3108
  [⟨1001,216,216,false,[2,3,13,29,73,83,149,211,281,421,443],[]⟩,
   ⟨4001,180,180,false,[],[5,11]⟩,
   ⟨4001,180,180,false,[5,11],[2,1097,1597]⟩,
   ⟨1001,216,216,false,[2],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3112 : adaptiveCert 3112
  [⟨1001,216,216,false,[3,7],[89]⟩,
   ⟨1001,216,216,true,[89],[2,17,19]⟩,
   ⟨1001,216,216,false,[2,17,19],[5,13]⟩,
   ⟨1001,216,216,false,[5,13],[3,37,113,163]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3116 : adaptiveCert 3116
  [⟨4001,180,180,false,[3,37,113,163,1559,2789],[2]⟩,
   ⟨1001,216,217,false,[2],[]⟩,
   ⟨1001,217,217,false,[],[]⟩,
   ⟨1001,217,217,true,[],[2,3,5,7,11,23,31,41,47,61,79,103,131,233,241,521,859]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3120 : adaptiveCert 3120
  [⟨301,262,262,false,[2,3,5,7,11,23,31,41,47,61,79,103,131,233,241],[]⟩,
   ⟨1001,217,217,false,[],[13,29]⟩,
   ⟨4001,181,181,true,[13,29],[2,17]⟩,
   ⟨1001,217,217,false,[2,17],[3,43,89,199,283,307,569]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3124 : adaptiveCert 3124
  [⟨1001,217,217,false,[3,43,89,199,283,307,569],[5]⟩,
   ⟨24001,149,149,false,[5,3001],[2,9377]⟩,
   ⟨1001,217,217,false,[2],[353,953]⟩,
   ⟨4001,181,181,true,[353,953],[3,7,67,139,461,1597,3571]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3128 : adaptiveCert 3128
  [⟨1001,217,217,false,[3,7,67,139,461],[2,13,421]⟩,
   ⟨1001,217,217,false,[2,13,421],[5,11]⟩,
   ⟨1001,217,217,false,[5,11],[557]⟩,
   ⟨1001,217,218,true,[557],[2,3,17,19,53,59,107,109,173,347,349]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3132 : adaptiveCert 3132
  [⟨1001,218,218,false,[2,3,17,19,53,59,107,109,173,347,349],[233]⟩,
   ⟨1001,218,218,false,[233],[]⟩,
   ⟨1001,218,218,true,[],[2,5,37,61,89,113,661,761,797]⟩,
   ⟨1001,218,218,false,[2,5,37,61,89,113,661,761,797],[3,7,13,29,47,97,223,281,449]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3136 : adaptiveCert 3136
  [⟨1001,218,218,false,[3,7,13,29,47,97,223,281,449],[]⟩,
   ⟨4001,181,181,true,[],[2,3137]⟩,
   ⟨1001,218,218,false,[2],[]⟩,
   ⟨1001,218,218,true,[],[3,5,11,41,313]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3140 : adaptiveCert 3140
  [⟨1001,218,218,false,[3,5,11,41,313],[2,17]⟩,
   ⟨1001,218,218,false,[2,17],[]⟩,
   ⟨1001,218,218,false,[],[13]⟩,
   ⟨1001,218,218,true,[13],[2,3,7,23,523]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3144 : adaptiveCert 3144
  [⟨1001,218,218,false,[2,3,7,23,523],[5,73,149]⟩,
   ⟨1001,218,218,false,[5,73,149],[89,199,233,521]⟩,
   ⟨4001,182,182,true,[89,199,233,521],[2]⟩,
   ⟨1001,219,219,false,[2],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3148 : adaptiveCert 3148
  [⟨1001,219,219,false,[3],[269]⟩,
   ⟨1001,219,219,true,[269],[2,5,11,13,17,19,29,31,61,71,101,151,181,211,421,541,631,701,911]⟩,
   ⟨1001,219,219,false,[2,5,11,13,17,19,29,31,61,71,101,151,181,211,421,541,631,701,911],[]⟩,
   ⟨4001,182,182,true,[],[3,7,47,787]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3152 : adaptiveCert 3152
  [⟨1001,219,219,false,[3,7,47,787],[2]⟩,
   ⟨1001,219,219,false,[2],[37,113]⟩,
   ⟨1001,219,219,false,[37,113],[5]⟩,
   ⟨1001,219,219,true,[5],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3156 : adaptiveCert 3156
  [⟨1001,219,219,false,[2,3],[13,89]⟩,
   ⟨1001,219,219,false,[13,89],[]⟩,
   ⟨1001,219,219,true,[],[2,17,53,109,233]⟩,
   ⟨1001,219,219,false,[2,17,53,109,233],[3,5,7,11,41,157]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3160 : adaptiveCert 3160
  [⟨1001,219,220,false,[3,5,7,11,41,157],[]⟩,
   ⟨4001,183,183,true,[],[2,557,919,1597,2417,3469,3571]⟩,
   ⟨1001,220,220,false,[2,557,919],[]⟩,
   ⟨12001,161,162,true,[],[3,13,29,281,677,3163,6329]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3164 : adaptiveCert 3164
  [⟨4001,183,183,false,[3,13,29,281,677,3163],[2,5,61]⟩,
   ⟨1001,220,220,false,[2,5,61],[]⟩,
   ⟨1001,220,220,false,[],[]⟩,
   ⟨1001,220,220,true,[],[2,3,7,17,19,23,43,47,89,107,197,199,263,307,769,881,967,991]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3168 : adaptiveCert 3168
  [⟨1001,220,220,false,[2,3,7,17,19,23,43,47,89,107,197,199,263,307,769,881,967,991],[]⟩,
   ⟨4001,183,183,false,[],[5,11]⟩,
   ⟨12001,162,162,false,[5,11],[2,13,421,2113,5737]⟩,
   ⟨1001,220,220,false,[2,13,421],[3,233,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3172 : adaptiveCert 3172
  [⟨1001,220,220,false,[3,233,521],[37,113]⟩,
   ⟨4001,183,184,true,[37,113],[2,137,139,461,691,829]⟩,
   ⟨1001,220,220,false,[2,137,139,461,691,829],[5]⟩,
   ⟨4001,184,184,false,[5,3001],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3176 : adaptiveCert 3176
  [⟨1001,221,221,false,[3,7],[2,17]⟩,
   ⟨1001,221,221,false,[2,17],[13,29]⟩,
   ⟨1001,221,221,false,[13,29],[89,373,577]⟩,
   ⟨1001,221,221,true,[89,373,577],[2,3,5,11,31,41,61,317,953]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3180 : adaptiveCert 3180
  [⟨1001,221,221,false,[2,3,5,11,31,41,61,317,953],[]⟩,
   ⟨1001,221,221,false,[],[73,149]⟩,
   ⟨4001,184,184,true,[73,149,2221],[2]⟩,
   ⟨1001,221,221,false,[2],[3,7,47,397]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3184 : adaptiveCert 3184
  [⟨1001,221,221,false,[3,7,47,397],[5,13,97,233]⟩,
   ⟨12001,163,163,true,[5,13,97,233,2549],[2,17,19,53,109,353,709,5779,7433,8969]⟩,
   ⟨1001,221,221,false,[2,17,19,53,109,353,709],[]⟩,
   ⟨4001,184,184,false,[],[3,3187]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3188 : adaptiveCert 3188
  [⟨4001,184,184,false,[3,3187],[2]⟩,
   ⟨1001,221,222,false,[2],[5,11,59,89,199,331,661]⟩,
   ⟨1001,222,222,false,[5,11,59,89,199,331,661],[]⟩,
   ⟨1001,222,222,true,[],[2,3,7,13,23,29,37,83,113,167,211,227,229,281,421,797]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3192 : adaptiveCert 3192
  [⟨1001,222,222,false,[2,3,7,13,23,29,37,83,113,167,211,227,229,281,421,797],[557]⟩,
   ⟨1001,222,222,false,[557],[]⟩,
   ⟨1001,222,222,true,[],[2,5,17,61]⟩,
   ⟨1001,222,222,false,[2,5,17,61],[3,67,563]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3196 : adaptiveCert 3196
  [⟨1001,222,222,false,[3,67,563],[277]⟩,
   ⟨4001,185,185,true,[277],[2,79,233,521,859,2789]⟩,
   ⟨1001,222,222,false,[2,79,233,521,859],[13]⟩,
   ⟨1001,222,222,true,[13],[3,5,7,11,41,47,101,127,151,401,641]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3200 : adaptiveCert 3200
  [⟨1001,222,222,false,[3,5,7,11,41,47,101,127,151,401,641],[2,89,193,389]⟩,
   ⟨1001,222,222,false,[2,89,193,389],[]⟩,
   ⟨1001,222,222,false,[],[]⟩,
   ⟨1001,222,223,true,[],[2,3,17,19,107,179]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3204 : adaptiveCert 3204
  [⟨1001,223,223,false,[2,3,17,19,107,179],[5]⟩,
   ⟨1001,223,223,false,[5],[13,29,457]⟩,
   ⟨4001,185,185,true,[13,29,457,2749],[2,2137]⟩,
   ⟨1001,223,223,false,[2],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3208 : adaptiveCert 3208
  [⟨1001,223,223,false,[3,7],[]⟩,
   ⟨1001,223,223,true,[],[2,5,11,31,61]⟩,
   ⟨1001,223,223,false,[2,5,11,31,61],[37,113,233,337]⟩,
   ⟨4001,186,186,false,[37,113,233,337],[3,43,89,199,307]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3212 : adaptiveCert 3212
  [⟨4001,186,186,false,[3,43,89,199,307],[2,13,17,53,109,421,1429,1597,2753]⟩,
   ⟨1001,223,223,false,[2,13,17,53,109,421],[]⟩,
   ⟨1001,223,223,false,[],[5]⟩,
   ⟨1001,223,223,true,[5],[2,3,7,23,47,269]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3216 : adaptiveCert 3216
  [⟨1001,223,223,false,[2,3,7,23,47,269],[]⟩,
   ⟨1001,223,223,false,[],[]⟩,
   ⟨4001,186,186,true,[3217],[2,73,149,173,2221]⟩,
   ⟨1001,224,224,false,[2,73,149,173],[3,5,11,13,29,41,71,139,281,461,643,911]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3220 : adaptiveCert 3220
  [⟨1001,224,224,false,[3,5,11,13,29,41,71,139,281,461,643,911],[]⟩,
   ⟨1001,224,224,true,[],[2,17,19,359]⟩,
   ⟨1001,224,224,false,[2,17,19,359],[89]⟩,
   ⟨4001,186,186,true,[89],[3,7,103,233,521,557,743,2417]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3224 : adaptiveCert 3224
  [⟨4001,186,187,false,[3,7,103,233,521,557,743,2417],[2,5,61,257,3001]⟩,
   ⟨1001,224,224,false,[2,5,61,257],[]⟩,
   ⟨1001,224,224,false,[],[13]⟩,
   ⟨1001,224,224,true,[13],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3228 : adaptiveCert 3228
  [⟨1001,224,224,false,[2,3],[]⟩,
   ⟨4001,187,187,false,[],[5,11,37,113,191,761,1597,3571]⟩,
   ⟨4001,187,187,false,[5,11,37,113,191,761,1597,3571],[2,17,2153]⟩,
   ⟨1001,224,224,false,[2,17],[3,7,47,809]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3232 : adaptiveCert 3232
  [⟨1001,224,225,false,[3,7,47,809],[953]⟩,
   ⟨1001,225,225,true,[953],[2,13,29,89,97,199,211,293,421]⟩,
   ⟨1001,225,225,false,[2,13,29,89,97,199,211,293,421],[5]⟩,
   ⟨1001,225,225,false,[5],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3236 : adaptiveCert 3236
  [⟨4001,187,187,false,[3,1619],[2,233]⟩,
   ⟨1001,225,225,false,[2,233],[]⟩,
   ⟨1001,225,225,false,[],[157]⟩,
   ⟨1001,225,225,true,[157],[2,3,5,7,11,17,19,23,31,41,53,61,107,109,181,241,271,541,647,811]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3240 : adaptiveCert 3240
  [⟨1001,225,225,false,[2,3,5,7,11,17,19,23,31,41,53,61,107,109,181,241,271,541,647,811],[13]⟩,
   ⟨1001,225,225,false,[13],[]⟩,
   ⟨4001,187,188,true,[],[2,137,829]⟩,
   ⟨1001,225,225,false,[2,137,829],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3244 : adaptiveCert 3244
  [⟨1001,225,225,false,[3],[5,89,353,661]⟩,
   ⟨12001,166,166,false,[5,89,353,661,1181,1297],[2,9739]⟩,
   ⟨1001,225,226,false,[2],[]⟩,
   ⟨4001,188,188,true,[1597],[3,7,13,29,47,59,281,347,463,929,1217]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3248 : adaptiveCert 3248
  [⟨1001,226,226,false,[3,7,13,29,47,59,281,347,463,929],[2,17,37,113,797]⟩,
   ⟨1001,226,226,false,[2,17,37,113,797],[5,11,101,131,151,233,251,521]⟩,
   ⟨1001,226,226,false,[5,11,101,131,151,233,251,521],[]⟩,
   ⟨1001,226,226,true,[],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3252 : adaptiveCert 3252
  [⟨1001,226,226,false,[2,3],[]⟩,
   ⟨1001,226,226,false,[],[]⟩,
   ⟨1001,226,226,true,[],[2,5,13,61,421,433,557]⟩,
   ⟨1001,226,226,false,[2,5,13,61,421,433,557],[3,7,43,73,89,149,199,263,307,881,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3256 : adaptiveCert 3256
  [⟨1001,226,226,false,[3,7,43,73,89,149,199,263,307,881,967],[]⟩,
   ⟨1001,226,226,true,[],[2,17,19]⟩,
   ⟨1001,226,226,false,[2,17,19],[]⟩,
   ⟨1001,226,226,true,[],[3,5,11,41,977]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3260 : adaptiveCert 3260
  [⟨1001,226,226,false,[3,5,11,41,977],[2]⟩,
   ⟨1001,226,227,false,[2],[13,29]⟩,
   ⟨1001,227,227,false,[13,29],[233]⟩,
   ⟨1001,227,227,true,[233],[2,3,7,23,47,67,409,769,919]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3264 : adaptiveCert 3264
  [⟨1001,227,227,false,[2,3,7,23,47,67,409,769,919],[5]⟩,
   ⟨1001,227,227,false,[5],[139,461]⟩,
   ⟨1001,227,227,true,[139,461],[2,17,53,89,109,197,593]⟩,
   ⟨1001,227,227,false,[2,17,53,89,109,197,593],[3,37,113]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3268 : adaptiveCert 3268
  [⟨1001,227,227,false,[3,37,113],[13]⟩,
   ⟨1001,227,227,true,[13],[2,5,11,31,61,653]⟩,
   ⟨1001,227,227,false,[2,5,11,31,61,653],[]⟩,
   ⟨4001,189,189,true,[],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3272 : adaptiveCert 3272
  [⟨1001,227,227,false,[3,7],[2]⟩,
   ⟨1001,227,227,false,[2],[]⟩,
   ⟨1001,227,227,false,[],[5]⟩,
   ⟨1001,227,228,true,[5],[2,3,13,17,19,29,79,83,107,211,233,281,421,467,521,859]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3276 : adaptiveCert 3276
  [⟨1001,228,228,false,[2,3,13,17,19,29,79,83,107,211,233,281,421,467,521,859],[677]⟩,
   ⟨1001,228,228,false,[677],[89,199]⟩,
   ⟨4001,190,190,true,[89,199],[2]⟩,
   ⟨4001,190,190,false,[2],[3,5,7,11,41,47,163,821,1231,1601,2161,2789,3041]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3280 : adaptiveCert 3280
  [⟨1001,228,228,false,[3,5,7,11,41,47,163,821],[]⟩,
   ⟨4001,190,190,true,[1597],[2,1093]⟩,
   ⟨1001,228,228,false,[2],[13,97,269,937]⟩,
   ⟨4001,190,190,false,[13,97,269,937],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3284 : adaptiveCert 3284
  [⟨4001,190,190,true,[3],[2,5,17,61]⟩,
   ⟨1001,228,228,false,[2,5,17,61],[557,953]⟩,
   ⟨1001,228,228,false,[557,953],[37,113]⟩,
   ⟨1001,228,228,true,[37,113],[2,3,7,23,547]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3288 : adaptiveCert 3288
  [⟨1001,228,228,false,[2,3,7,23,547],[89,233]⟩,
   ⟨12001,168,168,false,[89,233,6577,8581],[5,11,13,29,71,659,911,941,1973,6581,8461]⟩,
   ⟨4001,190,190,false,[5,11,13,29,71,659,911,941,1973],[2]⟩,
   ⟨1001,229,229,false,[2],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3292 : adaptiveCert 3292
  [⟨1001,229,229,false,[3],[73,149]⟩,
   ⟨1001,229,229,true,[73,149],[2,17,19,53,109]⟩,
   ⟨1001,229,229,false,[2,17,19,53,109],[5]⟩,
   ⟨4001,191,191,false,[5],[3,7,47,619,823,1031,2207]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3296 : adaptiveCert 3296
  [⟨1001,229,229,false,[3,7,47,619,823],[2,13,313,421]⟩,
   ⟨1001,229,229,false,[2,13,313,421],[193,389]⟩,
   ⟨1001,229,229,false,[193,389],[]⟩,
   ⟨1001,229,229,true,[],[2,3,5,11,31,41,43,61,89,101,151,199,307,331,401,601,661]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3300 : adaptiveCert 3300
  [⟨1001,229,229,false,[2,3,5,11,31,41,43,61,89,101,151,199,307,331,401,601,661],[]⟩,
   ⟨1001,229,229,false,[],[233,509,521]⟩,
   ⟨1001,229,229,true,[233,509,521],[2,17,733]⟩,
   ⟨1001,229,229,false,[2,17,733],[3,7,13,29,281,353,709]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3304 : adaptiveCert 3304
  [⟨1001,229,230,false,[3,7,13,29,281,353,709],[5]⟩,
   ⟨4001,191,191,true,[5],[2,37,59,113,173,229,349,797]⟩,
   ⟨1001,230,230,false,[2,37,59,113,173,229,349,797],[]⟩,
   ⟨4001,191,191,false,[],[3,3307]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3308 : adaptiveCert 3308
  [⟨4001,191,191,false,[3,3307],[2]⟩,
   ⟨1001,230,230,false,[2],[5,11]⟩,
   ⟨1001,230,230,false,[5,11],[13,89]⟩,
   ⟨1001,230,230,true,[13,89],[2,3,7,17,19,23,47,107,137,139,367,461,691,827,829]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3312 : adaptiveCert 3312
  [⟨1001,230,230,false,[2,3,7,17,19,23,47,107,137,139,367,461,691,827,829],[]⟩,
   ⟨1001,230,230,false,[],[]⟩,
   ⟨1001,230,230,true,[],[2,5,61,233]⟩,
   ⟨1001,230,230,false,[2,5,61,233],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3316 : adaptiveCert 3316
  [⟨1001,230,230,false,[3],[557]⟩,
   ⟨1001,230,230,true,[557],[2,13,29,157,211,421]⟩,
   ⟨1001,230,231,false,[2,13,29,157,211,421],[]⟩,
   ⟨1001,231,231,true,[],[3,5,7,11,41]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3320 : adaptiveCert 3320
  [⟨1001,231,231,false,[3,5,7,11,41],[2,17,53,109]⟩,
   ⟨1001,231,231,false,[2,17,53,109],[89,199]⟩,
   ⟨1001,231,231,false,[89,199],[]⟩,
   ⟨1001,231,231,true,[],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3324 : adaptiveCert 3324
  [⟨1001,231,231,false,[2,3],[5,13,37,113,701,761]⟩,
   ⟨1001,231,231,false,[5,13,37,113,701,761],[]⟩,
   ⟨4001,192,192,true,[],[2]⟩,
   ⟨1001,231,231,false,[2],[3,7,47,103,127,233,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3328 : adaptiveCert 3328
  [⟨1001,231,231,false,[3,7,47,103,127,233,521],[]⟩,
   ⟨1001,231,231,true,[],[2,5,11,17,19,31,61,73,149,181,541]⟩,
   ⟨1001,231,231,false,[2,5,11,17,19,31,61,73,149,181,541],[]⟩,
   ⟨4001,193,193,true,[],[3,13,29,67,97,239,281,1597,3571]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3332 : adaptiveCert 3332
  [⟨1001,231,232,false,[3,13,29,67,97,239,281],[2,89]⟩,
   ⟨1001,232,232,false,[2,89],[]⟩,
   ⟨4001,193,193,false,[],[5,1381]⟩,
   ⟨1001,232,232,true,[5],[2,3,7,23,277]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3336 : adaptiveCert 3336
  [⟨1001,232,232,false,[2,3,7,23,277],[]⟩,
   ⟨1001,232,232,false,[],[]⟩,
   ⟨1001,232,232,true,[],[2,13,17,317,421,953]⟩,
   ⟨1001,232,232,false,[2,13,17,317,421,953],[3,5,11,41]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3340 : adaptiveCert 3340
  [⟨1001,232,232,false,[3,5,11,41],[233]⟩,
   ⟨4001,193,193,true,[233],[2]⟩,
   ⟨1001,232,232,false,[2],[]⟩,
   ⟨4001,193,193,true,[],[3,7,37,43,47,89,113,199,263,307,419,881,967,3343]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3344 : adaptiveCert 3344
  [⟨4001,193,193,false,[3,7,37,43,47,89,113,199,263,307,419,881,967,3343],[2,5,61]⟩,
   ⟨1001,232,232,false,[2,5,61],[13,29,479]⟩,
   ⟨1001,232,232,false,[13,29,479],[]⟩,
   ⟨1001,232,233,true,[],[2,3,17,19,53,107,109,557]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3348 : adaptiveCert 3348
  [⟨1001,233,233,false,[2,3,17,19,53,107,109,557],[]⟩,
   ⟨4001,194,194,false,[1597],[5,11,101,151,269,3001]⟩,
   ⟨4001,194,194,false,[5,11,101,151,269,3001],[2]⟩,
   ⟨1001,233,233,false,[2],[3,7,839]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3352 : adaptiveCert 3352
  [⟨1001,233,233,false,[3,7,839],[13]⟩,
   ⟨4001,194,194,true,[13],[2,79,233,257,521,859,1117]⟩,
   ⟨1001,233,233,false,[2,79,233,257,521,859],[5,89,661]⟩,
   ⟨1001,233,233,false,[5,89,661],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3356 : adaptiveCert 3356
  [⟨4001,194,194,false,[3],[2,17,2237]⟩,
   ⟨1001,233,233,false,[2,17],[139,461]⟩,
   ⟨1001,233,233,false,[139,461],[]⟩,
   ⟨1001,233,233,true,[],[2,3,5,7,11,13,23,29,31,41,47,61,71,83,167,211,223,241,281,421,449,769,911]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3360 : adaptiveCert 3360
  [⟨1001,233,233,false,[2,3,5,7,11,13,23,29,31,41,47,61,71,83,167,211,223,241,281,421,449,769,911],[]⟩,
   ⟨1001,233,234,false,[],[]⟩,
   ⟨4001,194,195,true,[2789],[2,37,113,353,797]⟩,
   ⟨1001,234,234,false,[2,37,113,353,797],[3,59,347]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3364 : adaptiveCert 3364
  [⟨1001,234,234,false,[3,59,347],[5]⟩,
   ⟨4001,195,195,true,[5],[2,17,19,89,197,199,373,919,991,1597,1871,2179,3469,3571]⟩,
   ⟨1001,234,234,false,[2,17,19,89,197,199,373,919,991],[13,73,149,233]⟩,
   ⟨12001,172,172,false,[13,73,149,233,1553,2221,6733],[3,7,11789]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3368 : adaptiveCert 3368
  [⟨1001,234,234,false,[3,7],[2]⟩,
   ⟨1001,234,234,false,[2],[5,11,673]⟩,
   ⟨1001,234,234,false,[5,11,673],[]⟩,
   ⟨1001,234,234,true,[],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3372 : adaptiveCert 3372
  [⟨1001,234,234,false,[2,3],[]⟩,
   ⟨1001,234,234,false,[],[13,29]⟩,
   ⟨1001,234,234,true,[13,29],[2,5,17,53,61,109]⟩,
   ⟨1001,234,234,false,[2,5,17,53,61,109],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3376 : adaptiveCert 3376
  [⟨1001,234,235,false,[3,7,47],[89,613]⟩,
   ⟨4001,195,195,true,[89,613],[2]⟩,
   ⟨1001,235,235,false,[2],[557]⟩,
   ⟨1001,235,235,true,[557],[3,5,11,41,131,233,337,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3380 : adaptiveCert 3380
  [⟨1001,235,235,false,[3,5,11,41,131,233,337,521],[2,13,97,137,293,421,829]⟩,
   ⟨1001,235,235,false,[2,13,97,137,293,421,829],[37,113,179]⟩,
   ⟨1001,235,235,false,[37,113,179],[397]⟩,
   ⟨1001,235,235,true,[397],[2,3,7,17,19,23,107,563]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3384 : adaptiveCert 3384
  [⟨1001,235,235,false,[2,3,7,17,19,23,107,563],[5]⟩,
   ⟨1001,235,235,false,[5],[]⟩,
   ⟨4001,196,196,true,[],[2]⟩,
   ⟨1001,235,235,false,[2],[3,13,29,43,89,199,281,307]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3388 : adaptiveCert 3388
  [⟨1001,235,235,false,[3,13,29,43,89,199,281,307],[]⟩,
   ⟨1001,235,235,true,[],[2,5,11,31,61,677]⟩,
   ⟨1001,235,236,false,[2,5,11,31,61,677],[]⟩,
   ⟨4001,196,196,true,[],[3,7,47,953,1087,1483,2207,2969]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3392 : adaptiveCert 3392
  [⟨1001,236,236,false,[3,7,47,953],[2,17,173,233]⟩,
   ⟨1001,236,236,false,[2,17,173,233],[]⟩,
   ⟨4001,196,196,false,[],[5,13,193,389,3881]⟩,
   ⟨1001,236,236,true,[5,13,193,389],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3396 : adaptiveCert 3396
  [⟨1001,236,236,false,[2,3],[157]⟩,
   ⟨1001,236,236,false,[157],[]⟩,
   ⟨4001,197,197,true,[],[2,89,617]⟩,
   ⟨4001,197,197,false,[2,89,617],[3,5,7,11,41,67,101,151,401,1361,1597,2161,3001,3571]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3400 : adaptiveCert 3400
  [⟨1001,236,236,false,[3,5,7,11,41,67,101,151,401],[37,113]⟩,
   ⟨1001,236,236,true,[37,113],[2,13,17,19,29,53,109,211,379,421]⟩,
   ⟨1001,236,236,false,[2,13,17,19,29,53,109,211,379,421],[]⟩,
   ⟨12001,174,174,false,[2789],[3,73,139,149,461,2221,4969,11987]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3404 : adaptiveCert 3404
  [⟨12001,174,174,true,[3,73,139,149,461,2221,4969,11987],[2,5,61]⟩,
   ⟨1001,237,237,false,[2,5,61],[233,521]⟩,
   ⟨1001,237,237,false,[233,521],[]⟩,
   ⟨1001,237,237,true,[],[2,3,7,23,47,283,569]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3408 : adaptiveCert 3408
  [⟨1001,237,237,false,[2,3,7,23,47,283,569],[13]⟩,
   ⟨4001,197,197,false,[13,1949],[5,11,89,199,311,331,557,661,2417,2729]⟩,
   ⟨4001,197,197,false,[5,11,89,199,311,331,557,661,2417,2729],[2,17,757,2273]⟩,
   ⟨1001,237,237,false,[2,17,757],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3412 : adaptiveCert 3412
  [⟨1001,237,237,false,[3],[]⟩,
   ⟨4001,197,197,true,[],[2,3413]⟩,
   ⟨1001,237,237,false,[2],[5]⟩,
   ⟨12001,174,174,false,[5],[3,7,13,29,281,487,853,1709,4513,10247]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3416 : adaptiveCert 3416
  [⟨1001,237,237,false,[3,7,13,29,281,487,853],[2,269]⟩,
   ⟨1001,237,237,false,[2,269],[]⟩,
   ⟨1001,237,237,false,[],[233]⟩,
   ⟨1001,237,238,true,[233],[2,3,5,11,17,19,31,37,41,61,107,113,181,191,227,229,541,571,683,761,797]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3420 : adaptiveCert 3420
  [⟨1001,238,238,false,[2,3,5,11,17,19,31,37,41,61,107,113,181,191,227,229,541,571,683,761,797],[89]⟩,
   ⟨1001,238,238,false,[89],[59,353,709]⟩,
   ⟨1001,238,238,true,[59,353,709],[2,13,421,977]⟩,
   ⟨1001,238,238,false,[2,13,421,977],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3424 : adaptiveCert 3424
  [⟨1001,238,238,false,[3,7,47],[5]⟩,
   ⟨24001,163,163,false,[5,2741,3001],[2]⟩,
   ⟨1001,238,238,false,[2],[]⟩,
   ⟨4001,198,198,false,[],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3428 : adaptiveCert 3428
  [⟨4001,198,198,false,[3],[2,17,53,109]⟩,
   ⟨1001,238,238,false,[2,17,53,109],[5,11,13,29,71,97,491,911]⟩,
   ⟨1001,238,238,false,[5,11,13,29,71,97,491,911],[]⟩,
   ⟨1001,238,238,true,[],[2,3,7,23,43,79,89,103,199,233,263,307,521,857,859,881,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3432 : adaptiveCert 3432
  [⟨1001,238,238,false,[2,3,7,23,43,79,89,103,199,233,263,307,521,857,859,881,967],[]⟩,
   ⟨1001,238,239,false,[],[809]⟩,
   ⟨1001,239,239,true,[809],[2,5,61,457]⟩,
   ⟨1001,239,239,false,[2,5,61,457],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3436 : adaptiveCert 3436
  [⟨1001,239,239,false,[3],[13]⟩,
   ⟨4001,199,199,true,[13],[2,17,19]⟩,
   ⟨1001,239,239,false,[2,17,19],[37,113]⟩,
   ⟨1001,239,239,true,[37,113],[3,5,7,11,41,47,431]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3440 : adaptiveCert 3440
  [⟨1001,239,239,false,[3,5,7,11,41,47,431],[2,73,149,557]⟩,
   ⟨1001,239,239,false,[2,73,149,557],[]⟩,
   ⟨1001,239,239,false,[],[89]⟩,
   ⟨1001,239,239,true,[89],[2,3,13,29,83,163,211,281,421]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3444 : adaptiveCert 3444
  [⟨1001,239,239,false,[2,3,13,29,83,163,211,281,421],[5,233,953]⟩,
   ⟨1001,239,239,false,[5,233,953],[]⟩,
   ⟨1001,239,239,true,[],[2,17]⟩,
   ⟨1001,239,240,false,[2,17],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3448 : adaptiveCert 3448
  [⟨1001,240,240,false,[3,7],[]⟩,
   ⟨1001,240,240,true,[],[2,5,11,31,61,101,137,139,151,461,691,829]⟩,
   ⟨1001,240,240,false,[2,5,11,31,61,101,137,139,151,461,691,829],[13]⟩,
   ⟨4001,200,200,false,[13,1217,1597],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3452 : adaptiveCert 3452
  [⟨4001,200,200,false,[3],[2]⟩,
   ⟨1001,240,240,false,[2],[89,199,313]⟩,
   ⟨1001,240,240,false,[89,199,313],[5]⟩,
   ⟨1001,240,240,true,[5],[2,3,7,17,19,23,47,53,107,109,127,383,769,863]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3456 : adaptiveCert 3456
  [⟨1001,240,240,false,[2,3,7,17,19,23,47,53,107,109,127,383,769,863],[]⟩,
   ⟨1001,240,240,false,[],[13,29,37,113,233,521]⟩,
   ⟨4001,200,200,true,[13,29,37,113,233,521,3457],[2]⟩,
   ⟨1001,240,240,false,[2],[3,5,11,41]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3460 : adaptiveCert 3460
  [⟨1001,240,240,false,[3,5,11,41],[]⟩,
   ⟨4001,200,200,true,[],[2,1153,2309]⟩,
   ⟨1001,240,241,false,[2],[]⟩,
   ⟨4001,200,200,true,[],[3,7,3463]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3464 : adaptiveCert 3464
  [⟨4001,200,200,true,[3,7,3463],[2,5,13,17,61,89,197,421,661]⟩,
   ⟨1001,241,241,false,[2,5,13,17,61,89,197,421,661],[]⟩,
   ⟨1001,241,241,false,[],[]⟩,
   ⟨1001,241,241,true,[],[2,3,67,409,577,919]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3468 : adaptiveCert 3468
  [⟨1001,241,241,false,[2,3,67,409,577,919],[]⟩,
   ⟨4001,201,201,false,[],[5,11]⟩,
   ⟨4001,201,201,false,[5,11],[2,233,1069]⟩,
   ⟨1001,241,241,false,[2,233],[3,7,13,29,47,281,433,557,743]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3472 : adaptiveCert 3472
  [⟨1001,241,241,false,[3,7,13,29,47,281,433,557,743],[]⟩,
   ⟨1001,241,241,true,[],[2,17,19]⟩,
   ⟨1001,241,241,false,[2,17,19],[5,277]⟩,
   ⟨4001,201,201,false,[5,277,3001],[3,43,89,157,199,307]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3476 : adaptiveCert 3476
  [⟨4001,201,201,false,[3,43,89,157,199,307],[2,37,113,797,1097]⟩,
   ⟨1001,242,242,false,[2,37,113,797],[73,149]⟩,
   ⟨1001,242,242,false,[73,149],[13,97]⟩,
   ⟨1001,242,242,true,[13,97],[2,3,5,7,11,23,31,41,59,61,173,241,347,349]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3480 : adaptiveCert 3480
  [⟨1001,242,242,false,[2,3,5,7,11,23,31,41,59,61,173,241,347,349],[353]⟩,
   ⟨1001,242,242,false,[353],[]⟩,
   ⟨1001,242,242,true,[],[2,17,53,109,257,773]⟩,
   ⟨1001,242,242,false,[2,17,53,109,257,773],[3,233,269,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3484 : adaptiveCert 3484
  [⟨1001,242,242,false,[3,233,269,521],[5,821]⟩,
   ⟨4001,202,202,true,[5,821,1597,2789],[2,13,29,211,421,499]⟩,
   ⟨1001,242,242,false,[2,13,29,211,421,499],[89]⟩,
   ⟨4001,202,202,true,[89],[3,7,47,1307,2207]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3488 : adaptiveCert 3488
  [⟨1001,242,242,false,[3,7,47],[2]⟩,
   ⟨1001,242,242,false,[2],[5,11]⟩,
   ⟨1001,242,243,false,[5,11],[]⟩,
   ⟨1001,243,243,true,[],[2,3,17,19,107,193,389]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3492 : adaptiveCert 3492
  [⟨1001,243,243,false,[2,3,17,19,107,193,389],[13,997]⟩,
   ⟨1001,243,243,false,[13,997],[]⟩,
   ⟨1001,243,243,true,[],[2,5,61]⟩,
   ⟨1001,243,243,false,[2,5,61],[3,7,37,113,139,461]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3496 : adaptiveCert 3496
  [⟨1001,243,243,false,[3,7,37,113,139,461],[233]⟩,
   ⟨4001,202,202,true,[233],[2,89,199,317,953,3499]⟩,
   ⟨1001,243,243,false,[2,89,199,317,953],[]⟩,
   ⟨1001,243,243,true,[],[3,5,11,13,29,41,71,101,151,251,281,401,701,911]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3500 : adaptiveCert 3500
  [⟨1001,243,243,false,[3,5,11,13,29,41,71,101,151,251,281,401,701,911],[2,17]⟩,
   ⟨1001,243,243,false,[2,17],[619]⟩,
   ⟨1001,243,243,false,[619],[557,677]⟩,
   ⟨1001,243,243,true,[557,677],[2,3,7,23,47,439]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3504 : adaptiveCert 3504
  [⟨1001,243,243,false,[2,3,7,23,47,439],[5]⟩,
   ⟨1001,243,244,false,[5],[]⟩,
   ⟨1001,244,244,true,[],[2,13,421]⟩,
   ⟨1001,244,244,false,[2,13,421],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3508 : adaptiveCert 3508
  [⟨1001,244,244,false,[3],[89]⟩,
   ⟨1001,244,244,true,[89],[2,5,11,17,19,31,53,61,79,109,131,181,233,271,521,541,811,859]⟩,
   ⟨1001,244,244,false,[2,5,11,17,19,31,53,61,79,109,131,181,233,271,521,541,811,859],[]⟩,
   ⟨4001,203,203,true,[],[3,7,877]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3512 : adaptiveCert 3512
  [⟨1001,244,244,false,[3,7,877],[2]⟩,
   ⟨1001,244,244,false,[2],[13,29]⟩,
   ⟨1001,244,244,false,[13,29],[5,37,73,113,149,761]⟩,
   ⟨1001,244,244,true,[5,37,73,113,149,761],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3516 : adaptiveCert 3516
  [⟨1001,244,244,false,[2,3],[]⟩,
   ⟨1001,244,244,false,[],[]⟩,
   ⟨1001,244,244,true,[],[2,17,137,829]⟩,
   ⟨4001,204,204,false,[2,17,137,829,1597],[3,5,7,11,41,43,47,89,199,263,307,331,641,661,881,967,1087,1409,1601,2161,2207,3041]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3520 : adaptiveCert 3520
  [⟨1001,245,245,false,[3,5,7,11,41,43,47,89,199,263,307,331,641,661,881,967],[13]⟩,
   ⟨4001,204,204,true,[13],[2]⟩,
   ⟨1001,245,245,false,[2],[233]⟩,
   ⟨4001,204,204,false,[233],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3524 : adaptiveCert 3524
  [⟨12001,180,180,true,[3],[2,5,61,3001]⟩,
   ⟨1001,245,245,false,[2,5,61],[]⟩,
   ⟨1001,245,245,false,[],[]⟩,
   ⟨1001,245,245,true,[],[2,3,7,13,17,19,23,29,83,97,107,167,211,281,293,421,503,587]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3528 : adaptiveCert 3528
  [⟨1001,245,245,false,[2,3,7,13,17,19,23,29,83,97,107,167,211,281,293,421,503,587],[]⟩,
   ⟨4001,204,204,false,[],[5,11]⟩,
   ⟨4001,204,204,false,[5,11],[2,89]⟩,
   ⟨1001,245,245,false,[2,89],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3532 : adaptiveCert 3532
  [⟨1001,245,245,false,[3],[]⟩,
   ⟨4001,204,204,true,[],[2,37,113,229,557,797,2417,3533]⟩,
   ⟨1001,245,246,false,[2,37,113,229,557,797],[5,13]⟩,
   ⟨4001,204,205,false,[5,13],[3,7,47,67,103,233,521,883,1597,3329,3571]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3536 : adaptiveCert 3536
  [⟨1001,246,246,false,[3,7,47,67,103,233,521,883],[2,17,53,109]⟩,
   ⟨1001,246,246,false,[2,17,53,109],[59]⟩,
   ⟨1001,246,246,false,[59],[]⟩,
   ⟨1001,246,246,true,[],[2,3,5,11,31,41,61,353,709]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3540 : adaptiveCert 3540
  [⟨1001,246,246,false,[2,3,5,11,31,41,61,353,709],[]⟩,
   ⟨1001,246,246,false,[],[13,29,89,139,199,461]⟩,
   ⟨4001,205,205,true,[13,29,89,139,199,461,1289],[2]⟩,
   ⟨1001,246,246,false,[2],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3544 : adaptiveCert 3544
  [⟨1001,246,246,false,[3,7],[5]⟩,
   ⟨4001,205,205,true,[5],[2,17,19]⟩,
   ⟨1001,246,246,false,[2,17,19],[]⟩,
   ⟨4001,205,205,false,[],[3,3547]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3548 : adaptiveCert 3548
  [⟨4001,205,205,false,[3,3547],[2,13,233,337,421,1013]⟩,
   ⟨1001,247,247,false,[2,13,233,337,421],[5,11,101,151]⟩,
   ⟨1001,247,247,false,[5,11,101,151],[269,953]⟩,
   ⟨1001,247,247,true,[269,953],[2,3,7,23,47,73,149,443,769,887]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3552 : adaptiveCert 3552
  [⟨1001,247,247,false,[2,3,7,23,47,73,149,443,769,887],[37,89,113,373]⟩,
   ⟨1001,247,247,false,[37,89,113,373],[]⟩,
   ⟨1001,247,247,true,[],[2,5,17,61,157]⟩,
   ⟨1001,247,247,false,[2,5,17,61,157],[3,13,29,281,509]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3556 : adaptiveCert 3556
  [⟨1001,247,247,false,[3,13,29,281,509],[]⟩,
   ⟨4001,206,206,true,[],[2,3557,3559]⟩,
   ⟨1001,247,247,false,[2],[]⟩,
   ⟨1001,247,247,true,[],[3,5,7,11,41,179]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3560 : adaptiveCert 3560
  [⟨1001,247,247,false,[3,5,7,11,41,179],[2]⟩,
   ⟨1001,247,247,false,[2],[233,521]⟩,
   ⟨1001,247,248,false,[233,521],[13]⟩,
   ⟨1001,248,248,true,[13],[2,3,17,19,43,53,89,107,109,197,199,307,593,991]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3564 : adaptiveCert 3564
  [⟨1001,248,248,false,[2,3,17,19,43,53,89,107,109,197,199,307,593,991],[5,557]⟩,
   ⟨1001,248,248,false,[5,557],[]⟩,
   ⟨4001,206,206,true,[],[2,173,2377,2789]⟩,
   ⟨1001,248,248,false,[2,173],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3568 : adaptiveCert 3568
  [⟨1001,248,248,false,[3,7,47],[]⟩,
   ⟨1001,248,248,true,[],[2,5,11,13,29,31,61,71,211,239,421,911,919]⟩,
   ⟨1001,248,248,false,[2,5,11,13,29,31,61,71,211,239,421,911,919],[]⟩,
   ⟨12001,182,182,false,[],[3,37,113,563,5641,9349]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3572 : adaptiveCert 3572
  [⟨4001,207,207,false,[3,37,113,563],[2,17]⟩,
   ⟨1001,248,248,false,[2,17],[]⟩,
   ⟨4001,207,207,false,[],[5,89,233,661,1301,3001]⟩,
   ⟨1001,248,248,true,[5,89,233,661],[2,3,7,23]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3576 : adaptiveCert 3576
  [⟨1001,248,248,false,[2,3,7,23],[13,97]⟩,
   ⟨1001,248,249,false,[13,97],[]⟩,
   ⟨4001,207,207,true,[],[2]⟩,
   ⟨1001,249,249,false,[2],[3,5,11,41,359]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3580 : adaptiveCert 3580
  [⟨1001,249,249,false,[3,5,11,41,359],[]⟩,
   ⟨1001,249,249,true,[],[2,17,19,397]⟩,
   ⟨1001,249,249,false,[2,17,19,397],[]⟩,
   ⟨4001,207,207,true,[],[3,7,13,29,47,127,223,281,449,1087,2207,2687,2689,3583]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3584 : adaptiveCert 3584
  [⟨4001,207,207,false,[3,7,13,29,47,127,223,281,449,1087,2207,2687,2689,3583],[2,5,61,1433]⟩,
   ⟨1001,249,249,false,[2,5,61],[89,199,977]⟩,
   ⟨1001,249,249,false,[89,199,977],[]⟩,
   ⟨1001,249,249,true,[],[2,3,79,137,139,233,461,521,599,691,829,859]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3588 : adaptiveCert 3588
  [⟨1001,249,249,false,[2,3,79,137,139,233,461,521,599,691,829,859],[73,149,193,389]⟩,
   ⟨4001,208,208,false,[73,149,193,389,2221],[5,11,719]⟩,
   ⟨4001,208,208,true,[5,11,719],[2,13,17,37,53,109,113,421,797,2393,3457]⟩,
   ⟨1001,249,250,false,[2,13,17,37,53,109,113,421,797],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3592 : adaptiveCert 3592
  [⟨1001,250,250,false,[3,7],[]⟩,
   ⟨4001,208,208,true,[],[2,3593]⟩,
   ⟨1001,250,250,false,[2],[5]⟩,
   ⟨4001,208,208,false,[5],[3,59,347,557,2417]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3596 : adaptiveCert 3596
  [⟨4001,208,208,false,[3,59,347,557,2417],[2,89,653]⟩,
   ⟨1001,250,250,false,[2,89,653],[13,29]⟩,
   ⟨1001,250,250,false,[13,29],[353]⟩,
   ⟨1001,250,250,true,[353],[2,3,5,7,11,17,19,23,31,41,47,61,101,107,151,181,241,401,541,601]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3600 : adaptiveCert 3600
  [⟨1001,250,250,false,[2,3,5,7,11,17,19,23,31,41,47,61,101,107,151,181,241,401,541,601],[233]⟩,
   ⟨1001,250,250,false,[233],[]⟩,
   ⟨4001,208,208,true,[],[2]⟩,
   ⟨1001,250,250,false,[2],[3,67,953]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3604 : adaptiveCert 3604
  [⟨1001,250,250,false,[3,67,953],[5,13]⟩,
   ⟨4001,209,209,false,[5,13],[2]⟩,
   ⟨1001,251,251,false,[2],[]⟩,
   ⟨4001,209,209,true,[],[3,7,43,89,163,199,263,307,881,967,2789,3607]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3608 : adaptiveCert 3608
  [⟨1001,251,251,false,[3,7,43,89,163,199,263,307,881,967],[2,17]⟩,
   ⟨1001,251,251,false,[2,17],[5,11,37,113,191,761]⟩,
   ⟨1001,251,251,false,[5,11,37,113,191,761],[313]⟩,
   ⟨1001,251,251,true,[313],[2,3,13,29,83,211,257,281,421]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3612 : adaptiveCert 3612
  [⟨1001,251,251,false,[2,3,13,29,83,211,257,281,421],[]⟩,
   ⟨1001,251,251,false,[],[233,277,521]⟩,
   ⟨1001,251,251,true,[233,277,521],[2,5,61]⟩,
   ⟨1001,251,251,false,[2,5,61],[3,7,47,677]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3616 : adaptiveCert 3616
  [⟨1001,251,251,false,[3,7,47,677],[]⟩,
   ⟨1001,251,251,true,[],[2,17,19,53,109,269]⟩,
   ⟨1001,251,251,false,[2,17,19,53,109,269],[13,89]⟩,
   ⟨4001,209,209,true,[13,89,1033,1973],[3,5,11,41,1811]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3620 : adaptiveCert 3620
  [⟨1001,251,252,false,[3,5,11,41],[2]⟩,
   ⟨1001,252,252,false,[2],[]⟩,
   ⟨1001,252,252,false,[],[]⟩,
   ⟨1001,252,252,true,[],[2,3,7,23]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3624 : adaptiveCert 3624
  [⟨1001,252,252,false,[2,3,7,23],[5]⟩,
   ⟨1001,252,252,false,[5],[13,29,73,97,149]⟩,
   ⟨4001,210,210,true,[13,29,73,97,149,1553,2221,2591],[2,17,233,557,2417]⟩,
   ⟨1001,252,252,false,[2,17,233,557],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3628 : adaptiveCert 3628
  [⟨1001,252,252,false,[3],[37,113]⟩,
   ⟨1001,252,252,true,[37,113],[2,5,11,31,61,89,199,331,661]⟩,
   ⟨1001,252,252,false,[2,5,11,31,61,89,199,331,661],[]⟩,
   ⟨4001,210,210,true,[],[3,7,47,907]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3632 : adaptiveCert 3632
  [⟨4001,210,210,false,[3,7,47,907],[2,13,421]⟩,
   ⟨1001,252,252,false,[2,13,421],[139,157,461]⟩,
   ⟨4001,210,210,false,[139,157,461],[5,1453,2909]⟩,
   ⟨1001,253,253,true,[5],[2,3,17,19,107,809]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3636 : adaptiveCert 3636
  [⟨1001,253,253,false,[2,3,17,19,107,809],[]⟩,
   ⟨1001,253,253,false,[],[]⟩,
   ⟨4001,210,211,true,[1597,3571,3637],[2]⟩,
   ⟨4001,211,211,false,[2],[3,5,7,11,13,29,41,71,103,131,233,281,521,727,911,2081,2161,3121]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3640 : adaptiveCert 3640
  [⟨1001,253,253,false,[3,5,7,11,13,29,41,71,103,131,233,281,521,727,911],[89]⟩,
   ⟨4001,211,211,true,[89],[2,1213]⟩,
   ⟨1001,253,253,false,[2],[]⟩,
   ⟨4001,211,211,false,[],[3,3643]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3644 : adaptiveCert 3644
  [⟨4001,211,211,true,[3,3643],[2,5,17,53,61,109,2269]⟩,
   ⟨1001,253,253,false,[2,5,17,53,61,109],[]⟩,
   ⟨1001,253,253,false,[],[13]⟩,
   ⟨1001,253,253,true,[13],[2,3,7,23,37,47,113,227,229,607,769,797]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3648 : adaptiveCert 3648
  [⟨1001,253,254,false,[2,3,7,23,37,47,113,227,229,607,769,797],[]⟩,
   ⟨4001,211,211,false,[1069,2789],[5,11,101,151,3001]⟩,
   ⟨4001,211,211,false,[5,11,101,151,3001],[2]⟩,
   ⟨1001,254,254,false,[2],[3,43,89,199,307]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3652 : adaptiveCert 3652
  [⟨1001,254,254,false,[3,43,89,199,307],[233]⟩,
   ⟨1001,254,254,true,[233],[2,13,17,19,29,59,173,211,349,421]⟩,
   ⟨1001,254,254,false,[2,13,17,19,29,59,173,211,349,421],[5]⟩,
   ⟨4001,211,212,false,[5,1597],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3656 : adaptiveCert 3656
  [⟨1001,254,254,false,[3,7],[2,137,317,829,953]⟩,
   ⟨1001,254,254,false,[2,137,317,829,953],[353,557,709]⟩,
   ⟨1001,254,254,false,[353,557,709],[]⟩,
   ⟨1001,254,254,true,[],[2,3,5,11,31,41,61]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3660 : adaptiveCert 3660
  [⟨1001,254,254,false,[2,3,5,11,31,41,61],[13]⟩,
   ⟨1001,254,254,false,[13],[]⟩,
   ⟨1001,254,254,true,[],[2,17,73,89,149,197]⟩,
   ⟨1001,254,255,false,[2,17,73,89,149,197],[3,7,47,457]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3664 : adaptiveCert 3664
  [⟨1001,255,255,false,[3,7,47,457],[5]⟩,
   ⟨24001,174,174,true,[5],[2,79,233,521,859]⟩,
   ⟨1001,255,255,false,[2,79,233,521,859],[37,113]⟩,
   ⟨24001,174,174,true,[37,113,7333],[3,13,29,281,523,1049,11003]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3668 : adaptiveCert 3668
  [⟨1001,255,255,false,[3,13,29,281,523],[2]⟩,
   ⟨1001,255,255,false,[2],[5,11,733]⟩,
   ⟨1001,255,255,false,[5,11,733],[]⟩,
   ⟨1001,255,255,true,[],[2,3,7,17,19,23,53,67,107,109,409,919]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3672 : adaptiveCert 3672
  [⟨1001,255,255,false,[2,3,7,17,19,23,53,67,107,109,409,919],[]⟩,
   ⟨1001,255,255,false,[],[89,199]⟩,
   ⟨1001,255,255,true,[89,199],[2,5,13,61,97,293,421,701]⟩,
   ⟨1001,255,255,false,[2,5,13,61,97,293,421,701],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3676 : adaptiveCert 3676
  [⟨1001,255,255,false,[3],[]⟩,
   ⟨4001,213,213,true,[],[2,3677]⟩,
   ⟨1001,256,256,false,[2],[233]⟩,
   ⟨1001,256,256,true,[233],[3,5,7,11,41,47,139,367,461]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3680 : adaptiveCert 3680
  [⟨1001,256,256,false,[3,5,7,11,41,47,139,367,461],[2,17]⟩,
   ⟨1001,256,256,false,[2,17],[13,29]⟩,
   ⟨1001,256,256,false,[13,29],[]⟩,
   ⟨1001,256,256,true,[],[2,3,613]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3684 : adaptiveCert 3684
  [⟨1001,256,256,false,[2,3,613],[5,89,269,661]⟩,
   ⟨1001,256,256,false,[5,89,269,661],[37,113,193,389]⟩,
   ⟨4001,213,213,true,[37,113,193,389,3299],[2]⟩,
   ⟨1001,256,256,false,[2],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3688 : adaptiveCert 3688
  [⟨1001,256,256,false,[3,7],[13,433,557]⟩,
   ⟨1001,256,256,true,[13,433,557],[2,5,11,17,19,31,61,181,541,739,821]⟩,
   ⟨1001,256,256,false,[2,5,11,17,19,31,61,181,541,739,821],[]⟩,
   ⟨4001,214,214,false,[],[3,233,283,521,569]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3692 : adaptiveCert 3692
  [⟨4001,214,214,false,[3,233,283,521,569],[2]⟩,
   ⟨1001,257,257,false,[2],[]⟩,
   ⟨4001,214,214,false,[],[5]⟩,
   ⟨1001,257,257,true,[5],[2,3,7,13,23,29,43,47,83,89,167,199,211,263,281,307,421,881,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3696 : adaptiveCert 3696
  [⟨1001,257,257,false,[2,3,7,13,23,29,43,47,83,89,167,199,211,263,281,307,421,881,967],[]⟩,
   ⟨1001,257,257,false,[],[]⟩,
   ⟨1001,257,257,true,[],[2,17,53,109]⟩,
   ⟨1001,257,257,false,[2,17,53,109],[3,5,11,41,73,101,149,151,401]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3700 : adaptiveCert 3700
  [⟨1001,257,257,false,[3,5,11,41,73,101,149,151,401],[]⟩,
   ⟨4001,214,214,true,[],[2]⟩,
   ⟨1001,257,257,false,[2],[13]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3704 : adaptiveCert 3704
  [⟨4001,214,214,false,[3,7,2777],[2,5,37,61,113,233,761,797]⟩,
   ⟨1001,257,257,false,[2,5,37,61,113,233,761,797],[]⟩,
   ⟨1001,257,258,false,[],[89,673]⟩,
   ⟨1001,258,258,true,[89,673],[2,3,17,19,107,617,619]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3708 : adaptiveCert 3708
  [⟨1001,258,258,false,[2,3,17,19,107,617,619],[]⟩,
   ⟨12001,189,189,false,[7417],[5,11,13,29,71,911,953,1061,6679,11131]⟩,
   ⟨4001,215,215,false,[5,11,13,29,71,911,953,1061],[2,2473]⟩,
   ⟨1001,258,258,false,[2],[3,7,47,59,127,347,463,929]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3712 : adaptiveCert 3712
  [⟨1001,258,258,false,[3,7,47,59,127,347,463,929],[157]⟩,
   ⟨4001,215,215,true,[157],[2,1237]⟩,
   ⟨1001,258,258,false,[2],[5]⟩,
   ⟨1001,258,258,false,[5],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3716 : adaptiveCert 3716
  [⟨12001,190,190,false,[3,11149],[2,13,17,353,421,2477,7433]⟩,
   ⟨1001,258,258,false,[2,13,17,353,421],[89,199,233,337,521]⟩,
   ⟨1001,258,258,false,[89,199,233,337,521],[]⟩,
   ⟨1001,258,258,true,[],[2,3,5,7,11,23,31,41,61,241,311,557,743]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3720 : adaptiveCert 3720
  [⟨1001,258,259,false,[2,3,5,7,11,23,31,41,61,241,311,557,743],[]⟩,
   ⟨1001,259,259,false,[],[]⟩,
   ⟨4001,215,215,true,[],[2,1597]⟩,
   ⟨1001,259,259,false,[2],[3,13,29,37,97,113,281]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3724 : adaptiveCert 3724
  [⟨1001,259,259,false,[3,13,29,37,97,113,281],[5]⟩,
   ⟨4001,216,216,true,[5,3001],[2,17,19,53,109,137,139,461,691,829,2269,3079]⟩,
   ⟨1001,259,259,false,[2,17,19,53,109,137,139,461,691,829],[]⟩,
   ⟨4001,216,216,true,[],[3,7,47,3727]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3728 : adaptiveCert 3728
  [⟨1001,259,259,false,[3,7,47],[2,89,677]⟩,
   ⟨1001,259,259,false,[2,89,677],[5,11]⟩,
   ⟨1001,259,259,false,[5,11],[13,233]⟩,
   ⟨1001,259,259,true,[13,233],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3732 : adaptiveCert 3732
  [⟨1001,259,259,false,[2,3],[]⟩,
   ⟨1001,259,259,false,[],[]⟩,
   ⟨1001,259,259,true,[],[2,5,17,61]⟩,
   ⟨1001,259,260,false,[2,5,17,61],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3736 : adaptiveCert 3736
  [⟨1001,260,260,false,[3,7],[73,149]⟩,
   ⟨1001,260,260,true,[73,149],[2,13,29,179,211,421]⟩,
   ⟨1001,260,260,false,[2,13,29,179,211,421],[]⟩,
   ⟨1001,260,260,true,[],[3,5,11,41,43,67,89,199,307,331,373,661]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3740 : adaptiveCert 3740
  [⟨1001,260,260,false,[3,5,11,41,43,67,89,199,307,331,373,661],[2,173,257]⟩,
   ⟨1001,260,260,false,[2,173,257],[]⟩,
   ⟨1001,260,260,false,[],[37,113]⟩,
   ⟨1001,260,260,true,[37,113],[2,3,7,17,19,23,47,79,103,107,233,467,521,769,859]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3744 : adaptiveCert 3744
  [⟨1001,260,260,false,[2,3,7,17,19,23,47,79,103,107,233,467,521,769,859],[5,13]⟩,
   ⟨1001,260,260,false,[5,13],[]⟩,
   ⟨4001,217,217,true,[],[2]⟩,
   ⟨1001,260,260,false,[2],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3748 : adaptiveCert 3748
  [⟨1001,260,260,false,[3],[977]⟩,
   ⟨1001,260,261,true,[977],[2,5,11,31,61,101,151,251,751]⟩,
   ⟨1001,261,261,false,[2,5,11,31,61,101,151,251,751],[89,557]⟩,
   ⟨4001,217,217,true,[89,557,2417],[3,7,13,29,269,281,937]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3752 : adaptiveCert 3752
  [⟨1001,261,261,false,[3,7,13,29,269,281,937],[2,17,53,109,277]⟩,
   ⟨1001,261,261,false,[2,17,53,109,277],[]⟩,
   ⟨4001,217,217,false,[],[5]⟩,
   ⟨1001,261,261,true,[5],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3756 : adaptiveCert 3756
  [⟨1001,261,261,false,[2,3],[233,577]⟩,
   ⟨1001,261,261,false,[233,577],[]⟩,
   ⟨4001,217,217,true,[],[2,13,421]⟩,
   ⟨1001,261,261,false,[2,13,421],[3,5,7,11,41,47,563,941]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3760 : adaptiveCert 3760
  [⟨1001,261,261,false,[3,5,7,11,41,47,563,941],[]⟩,
   ⟨1001,261,261,true,[],[2,17,19,37,89,113,197,199,229,419,797,991]⟩,
   ⟨1001,261,261,false,[2,17,19,37,89,113,197,199,229,419,797,991],[953]⟩,
   ⟨4001,218,218,false,[953],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3764 : adaptiveCert 3764
  [⟨12001,192,192,true,[3,7529],[2,5,61]⟩,
   ⟨1001,262,262,false,[2,5,61],[13,29]⟩,
   ⟨1001,262,262,false,[13,29],[]⟩,
   ⟨1001,262,262,true,[],[2,3,7,23,313]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3768 : adaptiveCert 3768
  [⟨1001,262,262,false,[2,3,7,23,313],[]⟩,
   ⟨4001,218,218,false,[],[5,11,59,131,233,521,2081]⟩,
   ⟨4001,218,218,false,[5,11,59,131,233,521,2081],[2,17]⟩,
   ⟨1001,262,262,false,[2,17],[3,139,163,461]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3772 : adaptiveCert 3772
  [⟨1001,262,262,false,[3,139,163,461],[13,89,97]⟩,
   ⟨4001,218,218,true,[13,89,97],[2,73,149,919,1259,1597,2221,3469,3571]⟩,
   ⟨1001,262,262,false,[2,73,149,919],[5]⟩,
   ⟨4001,218,218,false,[5,3001],[3,7,47,353,709,1087,1889,2207]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3776 : adaptiveCert 3776
  [⟨1001,262,262,false,[3,7,47,353,709],[2]⟩,
   ⟨1001,262,262,false,[2],[]⟩,
   ⟨1001,262,263,false,[],[]⟩,
   ⟨1001,263,263,true,[],[2,3,5,11,13,17,19,29,31,41,53,61,71,83,107,109,181,211,271,281,379,421,541,631,811,911]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3780 : adaptiveCert 3780
  [⟨1001,263,263,false,[2,3,5,11,13,17,19,29,31,41,53,61,71,83,107,109,181,211,271,281,379,421,541,631,811,911],[37,113,397]⟩,
   ⟨1001,263,263,false,[37,113,397],[557]⟩,
   ⟨4001,219,219,true,[557,2417],[2,193,233,389]⟩,
   ⟨1001,263,263,false,[2,193,233,389],[3,7,43,89,199,263,307,881,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3784 : adaptiveCert 3784
  [⟨1001,263,263,false,[3,7,43,89,199,263,307,881,967],[5]⟩,
   ⟨24001,180,180,false,[5,10597],[2]⟩,
   ⟨1001,263,263,false,[2],[13]⟩,
   ⟨4001,219,219,false,[13],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3788 : adaptiveCert 3788
  [⟨4001,219,219,false,[3],[2,17]⟩,
   ⟨1001,263,263,false,[2,17],[5,11,757]⟩,
   ⟨1001,263,263,false,[5,11,757],[]⟩,
   ⟨1001,263,263,true,[],[2,3,7,23,47,157,947]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3792 : adaptiveCert 3792
  [⟨1001,263,264,false,[2,3,7,23,47,157,947],[]⟩,
   ⟨1001,264,264,false,[],[13,29]⟩,
   ⟨1001,264,264,true,[13,29],[2,5,61,89,137,661,829]⟩,
   ⟨1001,264,264,false,[2,5,61,89,137,661,829],[3,233,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3796 : adaptiveCert 3796
  [⟨1001,264,264,false,[3,233,521],[]⟩,
   ⟨1001,264,264,true,[],[2,17,19]⟩,
   ⟨1001,264,264,false,[2,17,19],[]⟩,
   ⟨1001,264,264,true,[],[3,5,7,11,37,41,101,113,151,191,401,761]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3800 : adaptiveCert 3800
  [⟨1001,264,264,false,[3,5,7,11,37,41,101,113,151,191,401,761],[2,13,421]⟩,
   ⟨1001,264,264,false,[2,13,421],[]⟩,
   ⟨1001,264,264,false,[],[]⟩,
   ⟨1001,264,264,true,[],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3804 : adaptiveCert 3804
  [⟨1001,264,264,false,[2,3],[5]⟩,
   ⟨1001,264,264,false,[5],[89,199]⟩,
   ⟨4001,220,220,true,[89,199],[2,17,53,109,2269]⟩,
   ⟨1001,265,265,false,[2,17,53,109],[3,7,13,29,47,67,223,239,281,449]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3808 : adaptiveCert 3808
  [⟨1001,265,265,false,[3,7,13,29,47,67,223,239,281,449],[233]⟩,
   ⟨1001,265,265,true,[233],[2,5,11,31,61,509]⟩,
   ⟨1001,265,265,false,[2,5,11,31,61,509],[73,149]⟩,
   ⟨4001,220,221,false,[73,149,2221],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3812 : adaptiveCert 3812
  [⟨4001,221,221,false,[3],[2,557,2417,2789]⟩,
   ⟨1001,265,265,false,[2,557],[]⟩,
   ⟨4001,221,221,false,[],[5,13]⟩,
   ⟨1001,265,265,true,[5,13],[2,3,7,17,19,23,107,317,953]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3816 : adaptiveCert 3816
  [⟨1001,265,265,false,[2,3,7,17,19,23,107,317,953],[89]⟩,
   ⟨1001,265,265,false,[89],[139,461]⟩,
   ⟨4001,221,221,true,[139,461],[2,37,113,269,797]⟩,
   ⟨1001,265,265,false,[2,37,113,269,797],[3,5,11,41]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3820 : adaptiveCert 3820
  [⟨1001,265,265,false,[3,5,11,41],[]⟩,
   ⟨1001,265,266,true,[],[2,13,29,79,97,211,233,293,421,521,859]⟩,
   ⟨1001,266,266,false,[2,13,29,79,97,211,233,293,421,521,859],[]⟩,
   ⟨4001,221,221,true,[],[3,7,47,479,3823]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3824 : adaptiveCert 3824
  [⟨4001,221,221,false,[3,7,47,479,3823],[2,5,17,61,1597,3001,3061]⟩,
   ⟨1001,266,266,false,[2,5,17,61],[]⟩,
   ⟨1001,266,266,false,[],[]⟩,
   ⟨1001,266,266,true,[],[2,3,43,59,89,173,199,307,347,349]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3828 : adaptiveCert 3828
  [⟨1001,266,266,false,[2,3,43,59,89,173,199,307,347,349],[13]⟩,
   ⟨4001,222,222,false,[13,1093],[5,11]⟩,
   ⟨4001,222,222,false,[5,11],[2]⟩,
   ⟨1001,266,266,false,[2],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3832 : adaptiveCert 3832
  [⟨1001,266,266,false,[3,7],[]⟩,
   ⟨1001,266,266,true,[],[2,17,19,53,109]⟩,
   ⟨1001,266,266,false,[2,17,19,53,109],[5,233,353]⟩,
   ⟨4001,222,222,false,[5,233,353,1181],[3,13,29,281,547]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3836 : adaptiveCert 3836
  [⟨1001,267,267,false,[3,13,29,281,547],[2]⟩,
   ⟨1001,267,267,false,[2],[37,113,809]⟩,
   ⟨1001,267,267,false,[37,113,809],[89]⟩,
   ⟨1001,267,267,true,[89],[2,3,5,7,11,23,31,41,47,61,127,241,383,641,769]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3840 : adaptiveCert 3840
  [⟨1001,267,267,false,[2,3,5,7,11,23,31,41,47,61,127,241,383,641,769],[]⟩,
   ⟨1001,267,267,false,[],[677]⟩,
   ⟨1001,267,267,true,[677],[2,13,17,421,853]⟩,
   ⟨1001,267,267,false,[2,13,17,421,853],[3,557]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3844 : adaptiveCert 3844
  [⟨1001,267,267,false,[3,557],[5]⟩,
   ⟨24001,183,183,false,[5],[2,12821]⟩,
   ⟨1001,267,267,false,[2],[]⟩,
   ⟨4001,223,223,true,[],[3,7,73,103,149,233,521,2221,3847]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3848 : adaptiveCert 3848
  [⟨1001,267,267,false,[3,7,73,103,149,233,521],[2]⟩,
   ⟨1001,267,268,false,[2],[5,11,13,29,71,89,101,151,199,331,661,701,911]⟩,
   ⟨1001,268,268,false,[5,11,13,29,71,89,101,151,199,331,661,701,911],[]⟩,
   ⟨1001,268,268,true,[],[2,3,17,19,107]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3852 : adaptiveCert 3852
  [⟨1001,268,268,false,[2,3,17,19,107],[]⟩,
   ⟨1001,268,268,false,[],[]⟩,
   ⟨1001,268,268,true,[],[2,5,61]⟩,
   ⟨1001,268,268,false,[2,5,61],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3856 : adaptiveCert 3856
  [⟨1001,268,268,false,[3,7,47],[13,37,113]⟩,
   ⟨4001,223,223,true,[13,37,113,1217,3457],[2]⟩,
   ⟨1001,268,268,false,[2],[]⟩,
   ⟨4001,223,223,true,[1597],[3,5,11,41,1931,3089]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3860 : adaptiveCert 3860
  [⟨1001,268,268,false,[3,5,11,41],[2,17,53,89,109,197,233,593,857]⟩,
   ⟨1001,268,268,false,[2,17,53,89,109,197,233,593,857],[]⟩,
   ⟨1001,268,268,false,[],[]⟩,
   ⟨1001,268,268,true,[],[2,3,7,13,23,29,83,137,139,167,211,281,421,461,643,691,829]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3864 : adaptiveCert 3864
  [⟨1001,268,269,false,[2,3,7,13,23,29,83,137,139,167,211,281,421,461,643,691,829],[5]⟩,
   ⟨1001,269,269,false,[5],[]⟩,
   ⟨4001,224,224,true,[],[2]⟩,
   ⟨1001,269,269,false,[2],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3868 : adaptiveCert 3868
  [⟨1001,269,269,false,[3],[953]⟩,
   ⟨1001,269,269,true,[953],[2,5,11,17,19,31,61,181,257,431,541,773]⟩,
   ⟨1001,269,269,false,[2,5,11,17,19,31,61,181,257,431,541,773],[13,97,157]⟩,
   ⟨12001,198,198,true,[13,97,157],[3,7,43,47,89,199,263,307,881,967,1409,2207,5807]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3872 : adaptiveCert 3872
  [⟨1001,269,269,false,[3,7,43,47,89,199,263,307,881,967],[2]⟩,
   ⟨1001,269,269,false,[2],[233,521]⟩,
   ⟨4001,224,224,false,[233,521],[5,557,2417,3001]⟩,
   ⟨1001,269,269,true,[5,557],[2,3,37,67,113,227,229,409,797,919]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3876 : adaptiveCert 3876
  [⟨1001,269,269,false,[2,3,37,67,113,227,229,409,797,919],[]⟩,
   ⟨1001,269,269,false,[],[13,29]⟩,
   ⟨4001,224,224,true,[13,29,1109,3877],[2,17]⟩,
   ⟨1001,270,270,false,[2,17],[3,5,7,11,41,193,389,971]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3880 : adaptiveCert 3880
  [⟨1001,270,270,false,[3,5,7,11,41,193,389,971],[]⟩,
   ⟨4001,225,225,true,[],[2]⟩,
   ⟨1001,270,270,false,[2],[89]⟩,
   ⟨4001,225,225,false,[89],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3884 : adaptiveCert 3884
  [⟨4001,225,225,true,[3],[2,5,13,61,73,149,421,1553,2221,3109]⟩,
   ⟨1001,270,270,false,[2,5,13,61,73,149,421],[59,269]⟩,
   ⟨1001,270,270,false,[59,269],[233,337]⟩,
   ⟨1001,270,270,true,[233,337],[2,3,7,17,19,23,47,53,107,109,647]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3888 : adaptiveCert 3888
  [⟨1001,270,270,false,[2,3,7,17,19,23,47,53,107,109,647],[]⟩,
   ⟨4001,225,225,false,[],[5,11,2333]⟩,
   ⟨4001,225,225,false,[5,11,2333],[2,2593]⟩,
   ⟨1001,270,270,false,[2],[3,13,29,277,281]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3892 : adaptiveCert 3892
  [⟨1001,270,271,false,[3,13,29,277,281],[457]⟩,
   ⟨4001,225,225,true,[457,1597,2749],[2,89,199,353,709,1297]⟩,
   ⟨1001,271,271,false,[2,89,199,353,709],[5,37,113,761,821]⟩,
   ⟨4001,225,225,false,[5,37,113,761,821,2789],[3,7,1949]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3896 : adaptiveCert 3896
  [⟨4001,225,225,false,[3,7,1949],[2,17]⟩,
   ⟨1001,271,271,false,[2,17],[]⟩,
   ⟨1001,271,271,false,[],[13]⟩,
   ⟨1001,271,271,true,[13],[2,3,5,11,31,41,61,79,101,131,151,233,401,521,601,859]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3900 : adaptiveCert 3900
  [⟨1001,271,271,false,[2,3,5,11,31,41,61,79,101,131,151,233,401,521,601,859],[]⟩,
   ⟨1001,271,271,false,[],[]⟩,
   ⟨4001,226,226,true,[],[2]⟩,
   ⟨1001,271,271,false,[2],[3,7,47,487]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3904 : adaptiveCert 3904
  [⟨1001,271,271,false,[3,7,47,487],[5,89,661]⟩,
   ⟨4001,226,226,true,[5,89,661],[2,13,17,19,29,211,421,433,557,1009,2417]⟩,
   ⟨1001,271,271,false,[2,13,17,19,29,211,421,433,557],[]⟩,
   ⟨4001,226,226,false,[],[3,3907]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3908 : adaptiveCert 3908
  [⟨4001,226,226,false,[3,3907],[2]⟩,
   ⟨1001,272,272,false,[2],[5,11,139,461]⟩,
   ⟨1001,272,272,false,[5,11,139,461],[]⟩,
   ⟨1001,272,272,true,[],[2,3,7,23,977]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3912 : adaptiveCert 3912
  [⟨1001,272,272,false,[2,3,7,23,977],[13,233]⟩,
   ⟨1001,272,272,false,[13,233],[37,113,619]⟩,
   ⟨1001,272,272,true,[37,113,619],[2,5,17,53,61,109,173]⟩,
   ⟨1001,272,272,false,[2,5,17,53,61,109,173],[3,43,89,179,199,307]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3916 : adaptiveCert 3916
  [⟨1001,272,272,false,[3,43,89,179,199,307],[]⟩,
   ⟨4001,227,227,true,[],[2,3917,3919]⟩,
   ⟨1001,272,272,false,[2],[]⟩,
   ⟨1001,272,272,true,[],[3,5,7,11,13,29,41,47,71,97,281,491,911]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3920 : adaptiveCert 3920
  [⟨1001,272,272,false,[3,5,7,11,13,29,41,47,71,97,281,491,911],[2]⟩,
   ⟨1001,272,273,false,[2],[73,149,953]⟩,
   ⟨1001,273,273,false,[73,149,953],[]⟩,
   ⟨1001,273,273,true,[],[2,3,17,19,107,653]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3924 : adaptiveCert 3924
  [⟨1001,273,273,false,[2,3,17,19,107,653],[5,313]⟩,
   ⟨1001,273,273,false,[5,313],[233,521]⟩,
   ⟨4001,227,227,true,[233,521,1511],[2,13,89,373,421,1429,1597,2617]⟩,
   ⟨1001,273,273,false,[2,13,89,373,421],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3928 : adaptiveCert 3928
  [⟨1001,273,273,false,[3,7],[]⟩,
   ⟨1001,273,273,true,[],[2,5,11,31,61]⟩,
   ⟨1001,273,273,false,[2,5,11,31,61],[]⟩,
   ⟨4001,227,228,false,[],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3932 : adaptiveCert 3932
  [⟨4001,228,228,false,[3],[2,17,37,113,137,797,829]⟩,
   ⟨1001,273,273,false,[2,17,37,113,137,797,829],[13,29]⟩,
   ⟨1001,273,273,false,[13,29],[5]⟩,
   ⟨1001,273,273,true,[5],[2,3,7,23,47,163,769,983]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3936 : adaptiveCert 3936
  [⟨1001,273,274,false,[2,3,7,23,47,163,769,983],[557]⟩,
   ⟨1001,274,274,false,[557],[89,199,359]⟩,
   ⟨4001,228,228,true,[89,199,359],[2,233]⟩,
   ⟨1001,274,274,false,[2,233],[3,5,11,41,787]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3940 : adaptiveCert 3940
  [⟨1001,274,274,false,[3,5,11,41,787],[13]⟩,
   ⟨4001,228,228,true,[13],[2,17,19,53,109,439]⟩,
   ⟨1001,274,274,false,[2,17,19,53,109,439],[]⟩,
   ⟨4001,228,228,true,[],[3,7,59,67,347,1597,3571,3943]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3944 : adaptiveCert 3944
  [⟨4001,228,228,false,[3,7,59,67,347,1597,3571,3943],[2,5,61]⟩,
   ⟨1001,274,274,false,[2,5,61],[]⟩,
   ⟨1001,274,274,false,[],[]⟩,
   ⟨1001,274,274,true,[],[2,3,13,29,83,211,281,421,563,659]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3948 : adaptiveCert 3948
  [⟨1001,274,274,false,[2,3,13,29,83,211,281,421,563,659],[89]⟩,
   ⟨4001,229,229,false,[89],[5,11,101,151,157,2371,3001]⟩,
   ⟨4001,229,229,false,[5,11,101,151,157,2371,3001],[2,17,877,2633]⟩,
   ⟨1001,275,275,false,[2,17,877],[3,7,37,47,103,113,233,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3952 : adaptiveCert 3952
  [⟨1001,275,275,false,[3,7,37,47,103,113,233,521],[269,353]⟩,
   ⟨4001,229,229,true,[269,353],[2,1319]⟩,
   ⟨1001,275,275,false,[2],[5,13,677]⟩,
   ⟨1001,275,275,false,[5,13,677],[3,139,461]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3956 : adaptiveCert 3956
  [⟨4001,229,229,false,[3,139,461,1979],[2]⟩,
   ⟨1001,275,275,false,[2],[]⟩,
   ⟨1001,275,275,false,[],[73,149]⟩,
   ⟨1001,275,275,true,[73,149],[2,3,5,7,11,17,19,23,31,41,43,61,89,107,181,197,199,241,263,307,331,541,661,881,967,991]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3960 : adaptiveCert 3960
  [⟨1001,275,275,false,[2,3,5,7,11,17,19,23,31,41,43,61,89,107,181,197,199,241,263,307,331,541,661,881,967,991],[]⟩,
   ⟨1001,275,275,false,[],[13,29]⟩,
   ⟨4001,229,229,true,[13,29,1699],[2]⟩,
   ⟨1001,275,275,false,[2],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3964 : adaptiveCert 3964
  [⟨1001,275,276,false,[3],[5,233]⟩,
   ⟨24001,189,189,false,[5,233,2441,4513,6101],[2]⟩,
   ⟨1001,276,276,false,[2],[]⟩,
   ⟨4001,230,230,true,[],[3,7,47,127,557,743,1087,2207,2417,3967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3968 : adaptiveCert 3968
  [⟨4001,230,230,false,[3,7,47,127,557,743,1087,2207,2417,3967],[2,13,17,53,97,109,293,421,2269,3529]⟩,
   ⟨1001,276,276,false,[2,13,17,53,97,109,293,421],[5,11]⟩,
   ⟨1001,276,276,false,[5,11],[37,89,113]⟩,
   ⟨1001,276,276,true,[37,89,113],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3972 : adaptiveCert 3972
  [⟨1001,276,276,false,[2,3],[]⟩,
   ⟨1001,276,276,false,[],[]⟩,
   ⟨1001,276,276,true,[],[2,5,61,317,953]⟩,
   ⟨1001,276,276,false,[2,5,61,317,953],[3,7,13,29,281,283,569]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3976 : adaptiveCert 3976
  [⟨1001,276,276,false,[3,7,13,29,281,283,569],[193,389]⟩,
   ⟨1001,276,276,true,[193,389],[2,17,19,79,233,521,859,919]⟩,
   ⟨1001,276,276,false,[2,17,19,79,233,521,859,919],[]⟩,
   ⟨4001,230,230,true,[],[3,5,11,41,397,2389]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3980 : adaptiveCert 3980
  [⟨1001,277,277,false,[3,5,11,41,397],[2]⟩,
   ⟨1001,277,277,false,[2],[89,199]⟩,
   ⟨1001,277,277,false,[89,199],[13]⟩,
   ⟨1001,277,277,true,[13],[2,3,7,23,47,499]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3984 : adaptiveCert 3984
  [⟨1001,277,277,false,[2,3,7,23,47,499],[5]⟩,
   ⟨1001,277,277,false,[5],[]⟩,
   ⟨4001,231,231,true,[],[2,17,2657]⟩,
   ⟨1001,277,277,false,[2,17],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3988 : adaptiveCert 3988
  [⟨1001,277,277,false,[3],[]⟩,
   ⟨1001,277,277,true,[],[2,5,11,13,29,31,37,61,71,113,191,211,229,421,571,761,797,911]⟩,
   ⟨1001,277,277,false,[2,5,11,13,29,31,37,61,71,113,191,211,229,421,571,761,797,911],[233,613]⟩,
   ⟨4001,231,231,true,[233,613],[3,7,997]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3992 : adaptiveCert 3992
  [⟨1001,277,277,false,[3,7,997],[2,89]⟩,
   ⟨1001,277,278,false,[2,89],[]⟩,
   ⟨4001,231,231,false,[],[5,1597]⟩,
   ⟨1001,278,278,true,[5],[2,3,17,19,53,73,107,109,149,443]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof3996 : adaptiveCert 3996
  [⟨1001,278,278,false,[2,3,17,19,53,73,107,109,149,443],[13]⟩,
   ⟨1001,278,278,false,[13],[]⟩,
   ⟨4001,231,231,true,[],[2,257,557,2417]⟩,
   ⟨4001,231,231,false,[2,257,557,2417],[3,5,7,11,41,47,101,151,251,401,1601,2161,2207,3001,3041,4001]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4000 : adaptiveCert 4000
  [⟨1001,278,278,false,[3,5,7,11,41,47,101,151,251,401],[]⟩,
   ⟨4001,232,232,true,[],[2,59,137,139,173,349,461,691,829]⟩,
   ⟨1001,278,278,false,[2,59,137,139,173,349,461,691,829],[]⟩,
   ⟨4001,232,232,true,[],[3,13,29,43,89,199,233,281,307,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4004 : adaptiveCert 4004
  [⟨4001,232,232,false,[3,13,29,43,89,199,233,281,307,521],[2,5,17,61,1069]⟩,
   ⟨1001,278,278,false,[2,5,17,61],[]⟩,
   ⟨1001,278,278,false,[],[]⟩,
   ⟨1001,278,279,true,[],[2,3,7,23]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4008 : adaptiveCert 4008
  [⟨1001,279,279,false,[2,3,7,23],[37,113]⟩,
   ⟨4001,232,232,false,[37,113],[5,11]⟩,
   ⟨12001,205,205,false,[5,11],[2,13,421]⟩,
   ⟨1001,279,279,false,[2,13,421],[3,67,353,709]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4012 : adaptiveCert 4012
  [⟨1001,279,279,false,[3,67,353,709],[]⟩,
   ⟨1001,279,279,true,[],[2,17,19]⟩,
   ⟨1001,279,279,false,[2,17,19],[5,89,661]⟩,
   ⟨4001,232,232,false,[5,89,661],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4016 : adaptiveCert 4016
  [⟨1001,279,279,false,[3,7,47],[2,233,617]⟩,
   ⟨1001,279,279,false,[2,233,617],[13,29,97]⟩,
   ⟨1001,279,279,false,[13,29,97],[]⟩,
   ⟨1001,279,279,true,[],[2,3,5,11,31,41,61,269]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4020 : adaptiveCert 4020
  [⟨1001,279,279,false,[2,3,5,11,31,41,61,269],[]⟩,
   ⟨1001,279,279,false,[],[]⟩,
   ⟨4001,233,233,true,[],[2,17,53,109]⟩,
   ⟨1001,280,280,false,[2,17,53,109],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4024 : adaptiveCert 4024
  [⟨1001,280,280,false,[3,7],[5,13,701]⟩,
   ⟨4001,233,233,false,[5,13,701,1381,3001,3221],[2,89,199,1097]⟩,
   ⟨1001,280,280,false,[2,89,199],[]⟩,
   ⟨12001,206,206,false,[8053],[3,37,113,953,1483,2969,4027,9349]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4028 : adaptiveCert 4028
  [⟨4001,233,233,false,[3,37,113,953,1483,2969],[2,157,1597]⟩,
   ⟨1001,280,280,false,[2,157],[5,11,131,233,311,521,557]⟩,
   ⟨1001,280,280,false,[5,11,131,233,311,521,557],[277]⟩,
   ⟨1001,280,280,true,[277],[2,3,7,13,17,19,23,29,47,83,107,167,211,223,281,421,449,503,769]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4032 : adaptiveCert 4032
  [⟨1001,280,280,false,[2,3,7,13,17,19,23,29,47,83,107,167,211,223,281,421,449,503,769],[73,149]⟩,
   ⟨1001,280,280,false,[73,149],[]⟩,
   ⟨1001,280,280,true,[],[2,5,61]⟩,
   ⟨1001,280,280,false,[2,5,61],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4036 : adaptiveCert 4036
  [⟨1001,280,281,false,[3],[89,733]⟩,
   ⟨4001,234,234,true,[89,733],[2]⟩,
   ⟨1001,281,281,false,[2],[13]⟩,
   ⟨1001,281,281,true,[13],[3,5,7,11,41,809]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4040 : adaptiveCert 4040
  [⟨1001,281,281,false,[3,5,7,11,41,809],[2,17]⟩,
   ⟨1001,281,281,false,[2,17],[]⟩,
   ⟨1001,281,281,false,[],[233]⟩,
   ⟨1001,281,281,true,[233],[2,3,673]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4044 : adaptiveCert 4044
  [⟨1001,281,281,false,[2,3,673],[5]⟩,
   ⟨1001,281,281,false,[5],[13,29,239,577]⟩,
   ⟨4001,234,234,true,[13,29,239,577,1597,1733,3571],[2,37,113,797,1277]⟩,
   ⟨1001,281,281,false,[2,37,113,797],[3,7,43,47,89,139,199,263,307,367,461,881,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4048 : adaptiveCert 4048
  [⟨1001,281,281,false,[3,7,43,47,89,139,199,263,307,367,461,881,967],[]⟩,
   ⟨1001,281,281,true,[],[2,5,11,17,19,31,53,61,101,109,151,181,271,541,811]⟩,
   ⟨1001,281,282,false,[2,5,11,17,19,31,53,61,101,109,151,181,271,541,811],[]⟩,
   ⟨4001,234,234,false,[],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4052 : adaptiveCert 4052
  [⟨4001,234,235,false,[3],[2,13,421]⟩,
   ⟨1001,282,282,false,[2,13,421],[]⟩,
   ⟨4001,235,235,false,[],[5]⟩,
   ⟨1001,282,282,true,[5],[2,3,7,23,79,103,233,337,521,859]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4056 : adaptiveCert 4056
  [⟨1001,282,282,false,[2,3,7,23,79,103,233,337,521,859],[]⟩,
   ⟨1001,282,282,false,[],[]⟩,
   ⟨4001,235,235,true,[],[2,17,89,197,2789]⟩,
   ⟨1001,282,282,false,[2,17,89,197],[3,5,11,13,29,41,59,71,281,347,911]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4060 : adaptiveCert 4060
  [⟨1001,282,282,false,[3,5,11,13,29,41,59,71,281,347,911],[557]⟩,
   ⟨4001,235,235,true,[557,2417],[2]⟩,
   ⟨1001,282,282,false,[2],[]⟩,
   ⟨4001,235,235,true,[1597],[3,7,47,509,1523,2207]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4064 : adaptiveCert 4064
  [⟨4001,235,235,false,[3,7,47,509,1523,2207],[2,5,61]⟩,
   ⟨1001,282,283,false,[2,5,61],[37,113]⟩,
   ⟨1001,283,283,false,[37,113],[13,97]⟩,
   ⟨1001,283,283,true,[13,97],[2,3,17,19,107,677]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4068 : adaptiveCert 4068
  [⟨1001,283,283,false,[2,3,17,19,107,677],[233]⟩,
   ⟨4001,235,236,false,[233,1877],[5,11,73,89,149,199,331,661,2221]⟩,
   ⟨4001,236,236,false,[5,11,73,89,149,199,331,661,2221],[2,137,353,829,2713]⟩,
   ⟨1001,283,283,false,[2,137,353,829],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4072 : adaptiveCert 4072
  [⟨1001,283,283,false,[3,7],[]⟩,
   ⟨1001,283,283,true,[],[2,13,29,193,211,389,421]⟩,
   ⟨1001,283,283,false,[2,13,29,193,211,389,421],[5,977]⟩,
   ⟨4001,236,236,false,[5,977,3001],[3,2039]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4076 : adaptiveCert 4076
  [⟨4001,236,236,false,[3,2039],[2,17,53,109]⟩,
   ⟨1001,283,283,false,[2,17,53,109],[]⟩,
   ⟨1001,283,283,false,[],[]⟩,
   ⟨1001,283,284,true,[],[2,3,5,7,11,23,31,41,47,61,67,241,409,919]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4080 : adaptiveCert 4080
  [⟨1001,284,284,false,[2,3,5,7,11,23,31,41,47,61,67,241,409,919],[13,89,953]⟩,
   ⟨1001,284,284,false,[13,89,953],[233,313,521]⟩,
   ⟨4001,236,236,true,[233,313,521],[2]⟩,
   ⟨1001,284,284,false,[2],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4084 : adaptiveCert 4084
  [⟨1001,284,284,false,[3],[5,37,113,761]⟩,
   ⟨4001,236,236,true,[5,37,113,761],[2,17,19]⟩,
   ⟨1001,284,284,false,[2,17,19],[269]⟩,
   ⟨4001,237,237,true,[269],[3,7,13,29,281]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4088 : adaptiveCert 4088
  [⟨1001,284,284,false,[3,7,13,29,281],[2,173]⟩,
   ⟨1001,284,284,false,[2,173],[5,11]⟩,
   ⟨1001,284,284,false,[5,11],[]⟩,
   ⟨1001,284,284,true,[],[2,3,43,89,199,307,557]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4092 : adaptiveCert 4092
  [⟨1001,284,284,false,[2,3,43,89,199,307,557],[]⟩,
   ⟨1001,284,284,false,[],[139,179,461]⟩,
   ⟨1001,284,285,true,[139,179,461],[2,5,13,17,61,233,421]⟩,
   ⟨1001,285,285,false,[2,5,13,17,61,233,421],[3,7,47,127]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4096 : adaptiveCert 4096
  [⟨1001,285,285,false,[3,7,47,127],[]⟩,
   ⟨4001,237,237,true,[1597],[2]⟩,
   ⟨1001,285,285,false,[2],[]⟩,
   ⟨4001,237,237,true,[],[3,5,11,41,101,151,163,401,821,1231,2789,3001]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4100 : adaptiveCert 4100
  [⟨1001,285,285,false,[3,5,11,41,101,151,163,401,821],[2]⟩,
   ⟨1001,285,285,false,[2],[13,29]⟩,
   ⟨1001,285,285,false,[13,29],[89]⟩,
   ⟨1001,285,285,true,[89],[2,3,7,17,19,23,37,53,107,109,113,227,229,683,797]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4104 : adaptiveCert 4104
  [⟨1001,285,285,false,[2,3,7,17,19,23,37,53,107,109,113,227,229,683,797],[5]⟩,
   ⟨1001,285,285,false,[5],[]⟩,
   ⟨4001,238,238,true,[],[2,73,149,2221]⟩,
   ⟨1001,285,285,false,[2,73,149],[3,157,233,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4108 : adaptiveCert 4108
  [⟨1001,285,286,false,[3,157,233,521],[13]⟩,
   ⟨1001,286,286,true,[13],[2,5,11,31,61]⟩,
   ⟨1001,286,286,false,[2,5,11,31,61],[]⟩,
   ⟨4001,238,238,true,[],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4112 : adaptiveCert 4112
  [⟨4001,238,238,false,[3,7,47],[2,17]⟩,
   ⟨1001,286,286,false,[2,17],[89,199,373]⟩,
   ⟨4001,238,238,false,[89,199,373,1597,1871,3571],[5]⟩,
   ⟨1001,286,286,true,[5],[2,3,13,29,83,97,211,281,293,421,587]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4116 : adaptiveCert 4116
  [⟨1001,286,286,false,[2,3,13,29,83,97,211,281,293,421,587],[]⟩,
   ⟨1001,286,286,false,[],[59]⟩,
   ⟨4001,238,238,true,[59],[2]⟩,
   ⟨4001,238,238,false,[2],[3,5,7,11,41,619,823,1031,2161]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4120 : adaptiveCert 4120
  [⟨1001,286,286,false,[3,5,7,11,41,619,823],[233]⟩,
   ⟨4001,238,239,true,[233],[2,17,19,457,1373,2749]⟩,
   ⟨1001,286,287,false,[2,17,19,457],[13,37,113,433,557]⟩,
   ⟨4001,239,239,false,[13,37,113,433,557,2417,3457,3533],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4124 : adaptiveCert 4124
  [⟨12001,211,211,true,[3],[2,5,61,89,661,3001,5501,9001]⟩,
   ⟨1001,287,287,false,[2,5,61,89,661],[]⟩,
   ⟨1001,287,287,false,[],[]⟩,
   ⟨1001,287,287,true,[],[2,3,7,23,47,257,769]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4128 : adaptiveCert 4128
  [⟨1001,287,287,false,[2,3,7,23,47,257,769],[]⟩,
   ⟨12001,211,211,false,[],[5,11,13,29,71,353,709,911,1181,8969]⟩,
   ⟨4001,239,239,false,[5,11,13,29,71,353,709,911,1181],[2,17,53,109,1597,2269,2753]⟩,
   ⟨1001,287,287,false,[2,17,53,109],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4132 : adaptiveCert 4132
  [⟨1001,287,287,false,[3],[]⟩,
   ⟨4001,239,239,true,[],[2,79,233,317,521,859,953]⟩,
   ⟨1001,287,287,false,[2,79,233,317,521,859,953],[5]⟩,
   ⟨4001,239,239,false,[5],[3,7,43,89,199,263,307,563,881,967,1033,2069]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4136 : adaptiveCert 4136
  [⟨4001,239,239,false,[3,7,43,89,199,263,307,563,881,967,1033,2069],[2,13,421]⟩,
   ⟨1001,287,288,false,[2,13,421],[]⟩,
   ⟨1001,288,288,false,[],[]⟩,
   ⟨1001,288,288,true,[],[2,3,5,11,17,19,31,41,61,107,137,139,181,461,541,691,827,829]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4140 : adaptiveCert 4140
  [⟨1001,288,288,false,[2,3,5,11,17,19,31,41,61,107,137,139,181,461,541,691,827,829],[]⟩,
   ⟨1001,288,288,false,[],[37,113]⟩,
   ⟨4001,240,240,true,[37,113],[2]⟩,
   ⟨1001,288,288,false,[2],[3,7,13,29,47,73,149,281]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4144 : adaptiveCert 4144
  [⟨1001,288,288,false,[3,7,13,29,47,73,149,281],[5]⟩,
   ⟨24001,197,197,false,[5,1657,9949],[2,12437]⟩,
   ⟨1001,288,288,false,[2],[89,233]⟩,
   ⟨4001,240,240,false,[89,233,1913],[3,67,1597,3571]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4148 : adaptiveCert 4148
  [⟨4001,240,240,false,[3,67,1597,3571],[2,17]⟩,
   ⟨1001,288,288,false,[2,17],[5,11,101,151]⟩,
   ⟨1001,288,288,false,[5,11,101,151],[13]⟩,
   ⟨1001,288,289,true,[13],[2,3,7,23]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4152 : adaptiveCert 4152
  [⟨1001,289,289,false,[2,3,7,23],[]⟩,
   ⟨1001,289,289,false,[],[269,557]⟩,
   ⟨1001,289,289,true,[269,557],[2,5,61]⟩,
   ⟨1001,289,289,false,[2,5,61],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4156 : adaptiveCert 4156
  [⟨1001,289,289,false,[3],[]⟩,
   ⟨1001,289,289,true,[],[2,13,17,19,29,53,89,109,197,199,211,379,421,593,991]⟩,
   ⟨1001,289,289,false,[2,13,17,19,29,53,89,109,197,199,211,379,421,593,991],[]⟩,
   ⟨1001,289,289,true,[],[3,5,7,11,41,47,103,131,233,521,641]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4160 : adaptiveCert 4160
  [⟨1001,289,289,false,[3,5,7,11,41,47,103,131,233,521,641],[2,37,113,797]⟩,
   ⟨1001,289,289,false,[2,37,113,797],[]⟩,
   ⟨1001,289,289,false,[],[]⟩,
   ⟨1001,289,289,true,[],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4164 : adaptiveCert 4164
  [⟨1001,289,289,false,[2,3],[5,13,97]⟩,
   ⟨1001,289,290,false,[5,13,97],[]⟩,
   ⟨4001,241,241,true,[],[2,17,2777]⟩,
   ⟨1001,290,290,false,[2,17],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4168 : adaptiveCert 4168
  [⟨1001,290,290,false,[3,7],[89,757]⟩,
   ⟨1001,290,290,true,[89,757],[2,5,11,31,61,277]⟩,
   ⟨1001,290,290,false,[2,5,11,31,61,277],[193,389]⟩,
   ⟨12001,213,213,true,[193,389],[3,13,29,281]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4172 : adaptiveCert 4172
  [⟨4001,241,242,false,[3,13,29,281],[2,233]⟩,
   ⟨1001,290,290,false,[2,233],[]⟩,
   ⟨4001,242,242,false,[],[5,3001]⟩,
   ⟨1001,290,290,true,[5],[2,3,7,17,19,23,47,59,107,173,347,349,463,929]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4176 : adaptiveCert 4176
  [⟨1001,290,290,false,[2,3,7,17,19,23,47,59,107,173,347,349,463,929],[]⟩,
   ⟨1001,290,290,false,[],[]⟩,
   ⟨4001,242,242,true,[],[2,13,397,421,1193]⟩,
   ⟨1001,290,290,false,[2,13,397,421],[3,5,11,37,41,43,89,113,191,199,307,331,419,661,761]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4180 : adaptiveCert 4180
  [⟨1001,290,291,false,[3,5,11,37,41,43,89,113,191,199,307,331,419,661,761],[73,149,677]⟩,
   ⟨4001,242,242,true,[73,149,677,2221],[2,919,1597,2789,3469,3571]⟩,
   ⟨1001,291,291,false,[2,919],[]⟩,
   ⟨4001,242,242,true,[1069],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4184 : adaptiveCert 4184
  [⟨24001,199,199,false,[3,7,8369,20921],[2,5,17,53,61,109,557,2417,5581,11717,21701]⟩,
   ⟨1001,291,291,false,[2,5,17,53,61,109,557],[13,29,139,233,461,521,599]⟩,
   ⟨1001,291,291,false,[13,29,139,233,461,521,599],[157,953]⟩,
   ⟨1001,291,291,true,[157,953],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4188 : adaptiveCert 4188
  [⟨1001,291,291,false,[2,3],[353]⟩,
   ⟨4001,242,242,false,[353],[5,11,839]⟩,
   ⟨4001,242,243,false,[5,11,839],[2,89]⟩,
   ⟨1001,291,291,false,[2,89],[3,7,47,523]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4192 : adaptiveCert 4192
  [⟨1001,291,291,false,[3,7,47,523],[13]⟩,
   ⟨4001,243,243,true,[13],[2,17,19,1399]⟩,
   ⟨1001,291,292,false,[2,17,19],[5]⟩,
   ⟨4001,243,243,false,[5],[3,2099]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4196 : adaptiveCert 4196
  [⟨4001,243,243,false,[3,2099],[2,2797]⟩,
   ⟨1001,292,292,false,[2],[]⟩,
   ⟨1001,292,292,false,[],[37,113,233]⟩,
   ⟨1001,292,292,true,[37,113,233],[2,3,5,7,11,13,23,29,31,41,61,71,83,101,151,167,211,241,281,401,421,601,701,911]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4200 : adaptiveCert 4200
  [⟨1001,292,292,false,[2,3,5,7,11,13,23,29,31,41,61,71,83,101,151,167,211,241,281,401,421,601,701,911],[]⟩,
   ⟨1001,292,292,false,[],[89,199]⟩,
   ⟨4001,243,243,true,[89,199],[2,17]⟩,
   ⟨1001,292,292,false,[2,17],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4204 : adaptiveCert 4204
  [⟨1001,292,292,false,[3],[5]⟩,
   ⟨24001,200,200,false,[5],[2,21031]⟩,
   ⟨1001,292,292,false,[2],[13]⟩,
   ⟨12001,215,215,true,[13],[3,7,47,1579,4733]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4208 : adaptiveCert 4208
  [⟨1001,292,293,false,[3,7,47],[2,137,829]⟩,
   ⟨1001,293,293,false,[2,137,829],[5,11]⟩,
   ⟨1001,293,293,false,[5,11],[]⟩,
   ⟨1001,293,293,true,[],[2,3,17,19,53,79,107,109,233,467,521,859]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4212 : adaptiveCert 4212
  [⟨1001,293,293,false,[2,3,17,19,53,79,107,109,233,467,521,859],[89]⟩,
   ⟨1001,293,293,false,[89],[13,29,97]⟩,
   ⟨4001,244,244,true,[13,29,97],[2,5,61]⟩,
   ⟨1001,293,293,false,[2,5,61],[3,7,67,557,743]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4216 : adaptiveCert 4216
  [⟨1001,293,293,false,[3,7,67,557,743],[]⟩,
   ⟨4001,244,244,true,[],[2,37,73,113,149,229,797,2221]⟩,
   ⟨1001,293,293,false,[2,37,73,113,149,229,797],[]⟩,
   ⟨4001,244,244,true,[],[3,5,11,41,2111]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4220 : adaptiveCert 4220
  [⟨1001,293,293,false,[3,5,11,41],[2,13,17,269,421,937]⟩,
   ⟨1001,293,293,false,[2,13,17,269,421,937],[]⟩,
   ⟨1001,293,293,false,[],[]⟩,
   ⟨1001,293,294,true,[],[2,3,7,23,43,47,89,127,199,263,307,383,769,881,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4224 : adaptiveCert 4224
  [⟨1001,294,294,false,[2,3,7,23,43,47,89,127,199,263,307,383,769,881,967],[5,233,337]⟩,
   ⟨1001,294,294,false,[5,233,337],[]⟩,
   ⟨4001,245,245,true,[],[2]⟩,
   ⟨1001,294,294,false,[2],[3,13,29,281]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4228 : adaptiveCert 4228
  [⟨1001,294,294,false,[3,13,29,281],[]⟩,
   ⟨1001,294,294,true,[],[2,5,11,17,19,31,61,181,541,941]⟩,
   ⟨1001,294,294,false,[2,5,11,17,19,31,61,181,541,941],[]⟩,
   ⟨4001,245,245,true,[],[3,7,139,461]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4232 : adaptiveCert 4232
  [⟨1001,294,294,false,[3,7,139,461],[2]⟩,
   ⟨1001,294,294,false,[2],[59]⟩,
   ⟨4001,245,245,false,[59],[5,13,89,661,1693]⟩,
   ⟨4001,245,245,true,[5,13,89,661,1693],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4236 : adaptiveCert 4236
  [⟨1001,294,294,false,[2,3],[37,113]⟩,
   ⟨1001,294,295,false,[37,113],[233,521,977]⟩,
   ⟨4001,245,245,true,[233,521,977],[2,17,53,109,313]⟩,
   ⟨4001,245,245,false,[2,17,53,109,313],[3,5,7,11,41,47,953,1061,1483,1601,2161,2969,3041]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4240 : adaptiveCert 4240
  [⟨1001,295,295,false,[3,5,7,11,41,47,953],[]⟩,
   ⟨4001,245,246,true,[],[2,13,29,211,421,809]⟩,
   ⟨1001,295,295,false,[2,13,29,211,421,809],[]⟩,
   ⟨4001,246,246,false,[],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4244 : adaptiveCert 4244
  [⟨12001,217,217,true,[3,4243],[2,5,61,1697,10753]⟩,
   ⟨1001,295,295,false,[2,5,61],[89,199]⟩,
   ⟨1001,295,295,false,[89,199],[557]⟩,
   ⟨1001,295,295,true,[557],[2,3,7,17,19,23,107,353,709]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4248 : adaptiveCert 4248
  [⟨1001,295,295,false,[2,3,7,17,19,23,107,353,709],[13]⟩,
   ⟨4001,246,246,false,[13,1213],[5,11,101,151,251,1597,3001,3571]⟩,
   ⟨4001,246,246,false,[5,11,101,151,251,1597,3001,3571],[2,233,653,2833]⟩,
   ⟨1001,295,296,false,[2,233,653],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4252 : adaptiveCert 4252
  [⟨1001,296,296,false,[3],[]⟩,
   ⟨4001,246,246,true,[],[2]⟩,
   ⟨1001,296,296,false,[2],[5,73,149]⟩,
   ⟨12001,217,217,true,[5,73,149,1381,2221],[3,7,13,29,37,47,113,223,281,449,607,1063,1823,2129,2207,3457,9349]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4256 : adaptiveCert 4256
  [⟨1001,296,296,false,[3,7,13,29,37,47,113,223,281,449,607],[2,17,89,197,257,773]⟩,
   ⟨1001,296,296,false,[2,17,89,197,257,773],[]⟩,
   ⟨1001,296,296,false,[],[]⟩,
   ⟨1001,296,296,true,[],[2,3,5,11,31,41,61,283,569]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4260 : adaptiveCert 4260
  [⟨1001,296,296,false,[2,3,5,11,31,41,61,283,569],[]⟩,
   ⟨1001,296,296,false,[],[]⟩,
   ⟨4001,247,247,true,[],[2,13,97,173,293,421,1217,3529]⟩,
   ⟨1001,296,296,false,[2,13,97,173,293,421],[3,7,103,163,233,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4264 : adaptiveCert 4264
  [⟨1001,296,296,false,[3,7,103,163,233,521],[5]⟩,
   ⟨4001,247,247,true,[5],[2,17,19,53,109,157]⟩,
   ⟨1001,296,297,false,[2,17,19,53,109,157],[]⟩,
   ⟨12001,218,218,false,[1597],[3,43,89,193,199,307,389,3299]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4268 : adaptiveCert 4268
  [⟨4001,247,247,false,[3,43,89,193,199,307,389,3299],[2]⟩,
   ⟨1001,297,297,false,[2],[5,11,13,29,71,853,911]⟩,
   ⟨1001,297,297,false,[5,11,13,29,71,853,911],[]⟩,
   ⟨1001,297,297,true,[],[2,3,7,23,47,179]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4272 : adaptiveCert 4272
  [⟨1001,297,297,false,[2,3,7,23,47,179],[]⟩,
   ⟨1001,297,297,false,[],[]⟩,
   ⟨1001,297,297,true,[],[2,5,17,37,61,113,761,797]⟩,
   ⟨1001,297,297,false,[2,5,17,37,61,113,761,797],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4276 : adaptiveCert 4276
  [⟨1001,297,297,false,[3],[13,233]⟩,
   ⟨4001,248,248,true,[13,233,1973],[2,137,139,461,557,691,829,2417]⟩,
   ⟨1001,297,297,false,[2,137,139,461,557,691,829],[89]⟩,
   ⟨1001,297,297,true,[89],[3,5,7,11,41]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4280 : adaptiveCert 4280
  [⟨1001,297,298,false,[3,5,7,11,41],[2]⟩,
   ⟨1001,298,298,false,[2],[]⟩,
   ⟨1001,298,298,false,[],[]⟩,
   ⟨1001,298,298,true,[],[2,3,13,17,19,29,67,83,107,211,239,281,409,421,919]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4284 : adaptiveCert 4284
  [⟨1001,298,298,false,[2,3,13,17,19,29,67,83,107,211,239,281,409,421,919],[5]⟩,
   ⟨1001,298,298,false,[5],[]⟩,
   ⟨4001,248,248,true,[],[2,2857]⟩,
   ⟨1001,298,298,false,[2],[3,7,47,269]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4288 : adaptiveCert 4288
  [⟨1001,298,298,false,[3,7,47,269],[]⟩,
   ⟨1001,298,298,true,[],[2,5,11,31,61,79,89,131,199,233,331,521,661,857,859]⟩,
   ⟨1001,298,298,false,[2,5,11,31,61,79,89,131,199,233,331,521,661,857,859],[13]⟩,
   ⟨4001,248,248,false,[13],[3,59,73,149,347,2221]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4292 : adaptiveCert 4292
  [⟨4001,248,248,false,[3,59,73,149,347,2221],[2,17,53,109,317,953,2269]⟩,
   ⟨1001,298,298,false,[2,17,53,109,317,953],[37,113,677]⟩,
   ⟨4001,249,249,false,[37,113,677],[5]⟩,
   ⟨1001,298,299,true,[5],[2,3,7,23,359]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4296 : adaptiveCert 4296
  [⟨1001,299,299,false,[2,3,7,23,359],[]⟩,
   ⟨1001,299,299,false,[],[13,29,613]⟩,
   ⟨4001,249,249,true,[13,29,613,1229],[2]⟩,
   ⟨1001,299,299,false,[2],[3,5,11,41,101,151,401,431]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4300 : adaptiveCert 4300
  [⟨1001,299,299,false,[3,5,11,41,101,151,401,431],[89,373]⟩,
   ⟨4001,249,249,true,[89,373,1597],[2,17,19,479,1433]⟩,
   ⟨1001,299,299,false,[2,17,19,479],[233]⟩,
   ⟨4001,249,249,true,[233],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4304 : adaptiveCert 4304
  [⟨12001,220,220,false,[3,7,47,5381,8609],[2,5,13,61,421,821,2789]⟩,
   ⟨1001,299,299,false,[2,5,13,61,421,821],[]⟩,
   ⟨1001,299,299,false,[],[353]⟩,
   ⟨1001,299,299,true,[353],[2,3,719]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4308 : adaptiveCert 4308
  [⟨1001,299,299,false,[2,3,719],[277,557]⟩,
   ⟨4001,249,249,false,[277,557,2417],[5,11]⟩,
   ⟨12001,220,220,false,[5,11],[2,17,5749]⟩,
   ⟨1001,300,300,false,[2,17],[3,7,13,29,43,89,97,199,263,281,307,881,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4312 : adaptiveCert 4312
  [⟨1001,300,300,false,[3,7,13,29,43,89,97,199,263,281,307,881,967],[37,113]⟩,
   ⟨4001,250,250,true,[37,113],[2,1439]⟩,
   ⟨1001,300,300,false,[2],[5]⟩,
   ⟨4001,250,250,false,[5],[3,233,521]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4316 : adaptiveCert 4316
  [⟨4001,250,250,false,[3,233,521],[2]⟩,
   ⟨1001,300,300,false,[2],[509]⟩,
   ⟨1001,300,300,false,[509],[13]⟩,
   ⟨1001,300,300,true,[13],[2,3,5,7,11,17,19,23,31,41,47,53,61,107,109,181,241,271,541,769,811,863]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4320 : adaptiveCert 4320
  [⟨1001,300,300,false,[2,3,5,7,11,17,19,23,31,41,47,53,61,107,109,181,241,271,541,769,811,863],[]⟩,
   ⟨1001,300,300,false,[],[]⟩,
   ⟨4001,250,250,true,[],[2,89]⟩,
   ⟨1001,300,301,false,[2,89],[3,139,461,563]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4324 : adaptiveCert 4324
  [⟨1001,301,301,false,[3,139,461,563],[5]⟩,
   ⟨4001,250,250,true,[5,3001],[2,13,29,211,421,617,619,1031]⟩,
   ⟨1001,301,301,false,[2,13,29,211,421,617,619],[]⟩,
   ⟨4001,250,250,true,[],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4328 : adaptiveCert 4328
  [⟨4001,250,251,false,[3,7],[2,17,73,149,233,2221]⟩,
   ⟨1001,301,301,false,[2,17,73,149,233],[5,11]⟩,
   ⟨1001,301,301,false,[5,11],[]⟩,
   ⟨1001,301,301,true,[],[2,3,37,113,227,229,797]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4332 : adaptiveCert 4332
  [⟨1001,301,301,false,[2,3,37,113,227,229,797],[13]⟩,
   ⟨1001,301,301,false,[13],[89,199]⟩,
   ⟨1001,301,301,true,[89,199],[2,5,61,577]⟩,
   ⟨1001,301,301,false,[2,5,61,577],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4336 : adaptiveCert 4336
  [⟨1001,301,301,false,[3,7,47],[]⟩,
   ⟨4001,251,251,true,[],[2,17,19]⟩,
   ⟨1001,301,302,false,[2,17,19],[]⟩,
   ⟨1001,302,302,true,[],[3,5,11,13,29,41,71,281,311,433,557,911]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4340 : adaptiveCert 4340
  [⟨1001,302,302,false,[3,5,11,13,29,41,71,281,311,433,557,911],[2]⟩,
   ⟨1001,302,302,false,[2],[233,521]⟩,
   ⟨1001,302,302,false,[233,521],[]⟩,
   ⟨1001,302,302,true,[],[2,3,7,23]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4344 : adaptiveCert 4344
  [⟨1001,302,302,false,[2,3,7,23],[5,89,157,661]⟩,
   ⟨1001,302,302,false,[5,89,157,661],[953]⟩,
   ⟨1001,302,302,true,[953],[2,13,17,53,109,137,421,829]⟩,
   ⟨1001,302,302,false,[2,13,17,53,109,137,421,829],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4348 : adaptiveCert 4348
  [⟨1001,302,302,false,[3],[]⟩,
   ⟨1001,302,302,true,[],[2,5,11,31,59,61,101,151,173,349]⟩,
   ⟨1001,302,302,false,[2,5,11,31,59,61,101,151,173,349],[37,113,457]⟩,
   ⟨4001,252,252,true,[37,113,457,2749],[3,7,47,67,127,1087,1597,2207,3571]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4352 : adaptiveCert 4352
  [⟨1001,302,303,false,[3,7,47,67,127],[2]⟩,
   ⟨1001,303,303,false,[2],[13,29]⟩,
   ⟨1001,303,303,false,[13,29],[5,233,269]⟩,
   ⟨1001,303,303,true,[5,233,269],[2,3,17,19,43,89,107,197,199,307,991]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4356 : adaptiveCert 4356
  [⟨1001,303,303,false,[2,3,17,19,43,89,107,197,199,307,991],[]⟩,
   ⟨1001,303,303,false,[],[]⟩,
   ⟨4001,252,252,true,[],[2]⟩,
   ⟨4001,252,252,false,[2],[3,5,7,11,41,1091,1307,2161,3271]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4360 : adaptiveCert 4360
  [⟨1001,303,303,false,[3,5,7,11,41],[13,97]⟩,
   ⟨4001,252,252,true,[13,97,1069],[2,1453,2909]⟩,
   ⟨1001,303,303,false,[2],[]⟩,
   ⟨4001,253,253,false,[],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4364 : adaptiveCert 4364
  [⟨4001,253,253,true,[3],[2,5,17,61,193,389,3881]⟩,
   ⟨1001,303,303,false,[2,5,17,61,193,389],[73,149,353,709]⟩,
   ⟨1001,303,304,false,[73,149,353,709],[89]⟩,
   ⟨1001,304,304,true,[89],[2,3,7,13,23,29,47,79,83,103,167,211,233,281,421,521,727,859]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4368 : adaptiveCert 4368
  [⟨1001,304,304,false,[2,3,7,13,23,29,47,79,83,103,167,211,233,281,421,521,727,859],[]⟩,
   ⟨4001,253,253,false,[1597],[5,11,37,113,139,191,461,761,1151,1381]⟩,
   ⟨4001,253,253,false,[5,11,37,113,139,191,461,761,1151,1381],[2,557,2417]⟩,
   ⟨1001,304,304,false,[2,557],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4372 : adaptiveCert 4372
  [⟨1001,304,304,false,[3],[]⟩,
   ⟨4001,253,253,true,[],[2,17,19,53,109,1459,2269,3079]⟩,
   ⟨1001,304,304,false,[2,17,19,53,109],[5,13,701]⟩,
   ⟨4001,253,253,false,[5,13,701,3001],[3,7,1093]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4376 : adaptiveCert 4376
  [⟨4001,253,253,false,[3,7,1093],[2,2917]⟩,
   ⟨1001,304,304,false,[2],[89,199,397]⟩,
   ⟨1001,304,304,false,[89,199,397],[]⟩,
   ⟨1001,304,304,true,[],[2,3,5,11,31,41,61,439]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4380 : adaptiveCert 4380
  [⟨1001,304,304,false,[2,3,5,11,31,41,61,439],[233,673]⟩,
   ⟨1001,304,305,false,[233,673],[13,29]⟩,
   ⟨4001,254,254,true,[13,29,1877],[2,17,1949]⟩,
   ⟨1001,305,305,false,[2,17],[3,7,47,547]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4384 : adaptiveCert 4384
  [⟨1001,305,305,false,[3,7,47,547],[5]⟩,
   ⟨50001,194,194,false,[5,1753],[2,257,919,1597,3469,3571,5417,5849,6709,8513,14621]⟩,
   ⟨1001,305,305,false,[2,257,919],[]⟩,
   ⟨4001,254,254,false,[2789],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4388 : adaptiveCert 4388
  [⟨12001,224,224,false,[3],[2,13,37,89,113,421,797,3457]⟩,
   ⟨1001,305,305,false,[2,13,37,89,113,421,797],[5,11,877]⟩,
   ⟨1001,305,305,false,[5,11,877],[]⟩,
   ⟨1001,305,305,true,[],[2,3,7,17,19,23,107,487]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4392 : adaptiveCert 4392
  [⟨1001,305,305,false,[2,3,7,17,19,23,107,487],[]⟩,
   ⟨1001,305,305,false,[],[233,337,521]⟩,
   ⟨1001,305,305,true,[233,337,521],[2,5,61]⟩,
   ⟨1001,305,306,false,[2,5,61],[3,13,29,281,313]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4396 : adaptiveCert 4396
  [⟨1001,306,306,false,[3,13,29,281,313],[]⟩,
   ⟨4001,254,255,true,[],[2]⟩,
   ⟨1001,306,306,false,[2],[953]⟩,
   ⟨1001,306,306,true,[953],[3,5,7,11,41,43,47,89,101,151,199,263,307,331,401,661,881,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4400 : adaptiveCert 4400
  [⟨1001,306,306,false,[3,5,7,11,41,43,47,89,101,151,199,263,307,331,401,661,881,967],[2,17,53,109,977]⟩,
   ⟨1001,306,306,false,[2,17,53,109,977],[557]⟩,
   ⟨1001,306,306,false,[557],[13,73,149]⟩,
   ⟨1001,306,306,true,[13,73,149],[2,3,733]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4404 : adaptiveCert 4404
  [⟨1001,306,306,false,[2,3,733],[5]⟩,
   ⟨1001,306,306,false,[5],[]⟩,
   ⟨4001,255,255,true,[],[2,233,677]⟩,
   ⟨1001,306,306,false,[2,233,677],[3,7,37,59,113,347]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4408 : adaptiveCert 4408
  [⟨1001,306,306,false,[3,7,37,59,113,347],[]⟩,
   ⟨1001,306,307,true,[],[2,5,11,13,17,19,29,31,61,71,97,181,211,293,421,491,541,631,911]⟩,
   ⟨1001,307,307,false,[2,5,11,13,17,19,29,31,61,71,97,181,211,293,421,491,541,631,911],[89]⟩,
   ⟨4001,255,255,false,[89],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4412 : adaptiveCert 4412
  [⟨4001,255,255,false,[3],[2]⟩,
   ⟨1001,307,307,false,[2],[]⟩,
   ⟨4001,255,256,false,[],[5]⟩,
   ⟨1001,307,307,true,[5],[2,3,7,23,47,137,139,367,461,691,769,829]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4416 : adaptiveCert 4416
  [⟨1001,307,307,false,[2,3,7,23,47,137,139,367,461,691,769,829],[13]⟩,
   ⟨1001,307,307,false,[13],[]⟩,
   ⟨4001,256,256,true,[],[2,17]⟩,
   ⟨1001,307,307,false,[2,17],[3,5,11,41,67,131,233,521,883]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4420 : adaptiveCert 4420
  [⟨1001,307,307,false,[3,5,11,41,67,131,233,521,883],[]⟩,
   ⟨4001,256,256,true,[],[2,89,199,269]⟩,
   ⟨1001,307,307,false,[2,89,199,269],[]⟩,
   ⟨4001,256,256,true,[],[3,7,13,29,157,281]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4424 : adaptiveCert 4424
  [⟨4001,256,256,false,[3,7,13,29,157,281],[2,5,61,353,1181,3001,3541]⟩,
   ⟨1001,308,308,false,[2,5,61,353],[]⟩,
   ⟨1001,308,308,false,[],[37,113]⟩,
   ⟨1001,308,308,true,[37,113],[2,3,17,19,53,107,109,163,739]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4428 : adaptiveCert 4428
  [⟨1001,308,308,false,[2,3,17,19,53,107,109,163,739],[]⟩,
   ⟨4001,256,256,false,[],[5,11,2659]⟩,
   ⟨12001,226,226,false,[5,11,2659,8861],[2,13,421,2953]⟩,
   ⟨1001,308,308,false,[2,13,421],[3,7,47]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4432 : adaptiveCert 4432
  [⟨1001,308,308,false,[3,7,47],[89,233,557]⟩,
   ⟨4001,257,257,true,[89,233,557,2417],[2]⟩,
   ⟨1001,308,308,false,[2],[5]⟩,
   ⟨4001,257,257,false,[5],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4436 : adaptiveCert 4436
  [⟨4001,257,257,false,[3],[2,17,173,1597,2089,2957]⟩,
   ⟨1001,308,308,false,[2,17,173],[13,29]⟩,
   ⟨1001,308,309,false,[13,29],[]⟩,
   ⟨1001,309,309,true,[],[2,3,5,7,11,23,31,41,61,73,149,241,443,887]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4440 : adaptiveCert 4440
  [⟨1001,309,309,false,[2,3,5,7,11,23,31,41,61,73,149,241,443,887],[]⟩,
   ⟨1001,309,309,false,[],[]⟩,
   ⟨4001,257,257,true,[],[2]⟩,
   ⟨1001,309,309,false,[2],[3,43,89,199,307,809]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4444 : adaptiveCert 4444
  [⟨1001,309,309,false,[3,43,89,199,307,809],[5,13]⟩,
   ⟨4001,257,257,true,[5,13,1777],[2,17,19,37,79,113,229,233,521,797,859]⟩,
   ⟨1001,309,309,false,[2,17,19,37,79,113,229,233,521,797,859],[]⟩,
   ⟨4001,257,257,true,[],[3,7,47,277,2207]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4448 : adaptiveCert 4448
  [⟨1001,309,309,false,[3,7,47,277],[2]⟩,
   ⟨1001,309,309,false,[2],[5,11,101,151,179]⟩,
   ⟨1001,309,309,false,[5,11,101,151,179],[]⟩,
   ⟨1001,309,309,true,[],[2,3,13,29,83,211,281,317,421,953]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4452 : adaptiveCert 4452
  [⟨1001,309,310,false,[2,3,13,29,83,211,281,317,421,953],[]⟩,
   ⟨1001,310,310,false,[],[]⟩,
   ⟨1001,310,310,true,[],[2,5,17,53,61,89,109,197,593,661]⟩,
   ⟨1001,310,310,false,[2,5,17,53,61,89,109,197,593,661],[3,7]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4456 : adaptiveCert 4456
  [⟨1001,310,310,false,[3,7],[]⟩,
   ⟨4001,258,258,true,[],[2]⟩,
   ⟨1001,310,310,false,[2],[13,97,233]⟩,
   ⟨4001,258,258,true,[13,97,233,2549],[3,5,11,41]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4460 : adaptiveCert 4460
  [⟨1001,310,310,false,[3,5,11,41],[2]⟩,
   ⟨1001,310,310,false,[2],[139,193,389,461]⟩,
   ⟨1001,310,310,false,[139,193,389,461],[]⟩,
   ⟨1001,310,310,true,[],[2,3,7,17,19,23,47,107,557,743]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4464 : adaptiveCert 4464
  [⟨1001,310,310,false,[2,3,7,17,19,23,47,107,557,743],[5,37,113,761]⟩,
   ⟨1001,310,310,false,[5,37,113,761],[13,29,59,89,199]⟩,
   ⟨12001,228,228,true,[13,29,59,89,199,1217,1913],[2,8933]⟩,
   ⟨1001,310,311,false,[2],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4468 : adaptiveCert 4468
  [⟨1001,311,311,false,[3],[]⟩,
   ⟨1001,311,311,true,[],[2,5,11,31,61]⟩,
   ⟨1001,311,311,false,[2,5,11,31,61],[]⟩,
   ⟨4001,259,259,true,[1597],[3,7,103,233,521,1117]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4472 : adaptiveCert 4472
  [⟨4001,259,259,false,[3,7,103,233,521,1117],[2,13,17,421,1277]⟩,
   ⟨1001,311,311,false,[2,13,17,421],[]⟩,
   ⟨4001,259,259,false,[],[5,3001]⟩,
   ⟨1001,311,311,true,[5],[2,3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4476 : adaptiveCert 4476
  [⟨1001,311,311,false,[2,3],[73,89,149]⟩,
   ⟨1001,311,311,false,[73,89,149],[]⟩,
   ⟨4001,259,259,true,[],[2]⟩,
   ⟨4001,259,259,false,[2],[3,5,7,11,13,29,41,47,71,127,223,281,449,641,911,1087,1601,2161,2207,2687,2689,3041]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4480 : adaptiveCert 4480
  [⟨1001,311,311,false,[3,5,7,11,13,29,41,47,71,127,223,281,449,641,911],[]⟩,
   ⟨4001,259,259,true,[],[2,17,19,53,109,499,1493]⟩,
   ⟨1001,312,312,false,[2,17,19,53,109,499],[]⟩,
   ⟨12001,229,229,false,[],[3,37,113,353,709,4483,8969,9349]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4484 : adaptiveCert 4484
  [⟨24001,213,213,true,[3,37,113,353,709,4483,8969,9349],[2,5,61,137,233,829,1381,18077]⟩,
   ⟨1001,312,312,false,[2,5,61,137,233,829],[]⟩,
   ⟨1001,312,312,false,[],[13]⟩,
   ⟨1001,312,312,true,[13],[2,3,7,23,43,67,89,199,263,307,373,409,881,919,967]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4488 : adaptiveCert 4488
  [⟨1001,312,312,false,[2,3,7,23,43,67,89,199,263,307,373,409,881,919,967],[269]⟩,
   ⟨4001,260,260,false,[269],[5,11]⟩,
   ⟨12001,229,229,false,[5,11],[2,17,997]⟩,
   ⟨1001,312,312,false,[2,17,997],[3]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4492 : adaptiveCert 4492
  [⟨1001,312,312,false,[3],[]⟩,
   ⟨4001,260,260,true,[],[2,13,29,211,421,1499]⟩,
   ⟨1001,312,312,false,[2,13,29,211,421],[5,557]⟩,
   ⟨4001,260,260,false,[5,557,2417],[3,7,47,1123]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4496 : adaptiveCert 4496
  [⟨4001,260,260,false,[3,7,47,1123],[2]⟩,
   ⟨1001,313,313,false,[2],[233,521]⟩,
   ⟨1001,313,313,false,[233,521],[89]⟩,
   ⟨1001,313,313,true,[89],[2,3,5,11,17,19,31,41,61,101,107,151,181,251,401,541,601,751]⟩] = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adProof4500 : adaptiveCert 4500
  [⟨1001,313,313,false,[2,3,5,11,17,19,31,41,61,101,107,151,181,251,401,541,601,751],[13]⟩] = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3032 :
    ∀ n, 3032 ≤ n → n < 3072 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3032) (mid := 3052) (hi := 3072)
  (joinCertIntervals (lo := 3032) (mid := 3040) (hi := 3052)
    (joinCertIntervals (lo := 3032) (mid := 3036) (hi := 3040)
      (adaptiveCover (k := 4) adProof3032 rfl)
      (adaptiveCover (k := 4) adProof3036 rfl))
    (joinCertIntervals (lo := 3040) (mid := 3044) (hi := 3052)
      (adaptiveCover (k := 4) adProof3040 rfl)
      (joinCertIntervals (lo := 3044) (mid := 3048) (hi := 3052)
        (adaptiveCover (k := 4) adProof3044 rfl)
        (adaptiveCover (k := 4) adProof3048 rfl))))
  (joinCertIntervals (lo := 3052) (mid := 3060) (hi := 3072)
    (joinCertIntervals (lo := 3052) (mid := 3056) (hi := 3060)
      (adaptiveCover (k := 4) adProof3052 rfl)
      (adaptiveCover (k := 4) adProof3056 rfl))
    (joinCertIntervals (lo := 3060) (mid := 3064) (hi := 3072)
      (adaptiveCover (k := 4) adProof3060 rfl)
      (joinCertIntervals (lo := 3064) (mid := 3068) (hi := 3072)
        (adaptiveCover (k := 4) adProof3064 rfl)
        (adaptiveCover (k := 4) adProof3068 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3072 :
    ∀ n, 3072 ≤ n → n < 3112 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3072) (mid := 3092) (hi := 3112)
  (joinCertIntervals (lo := 3072) (mid := 3080) (hi := 3092)
    (joinCertIntervals (lo := 3072) (mid := 3076) (hi := 3080)
      (adaptiveCover (k := 4) adProof3072 rfl)
      (adaptiveCover (k := 4) adProof3076 rfl))
    (joinCertIntervals (lo := 3080) (mid := 3084) (hi := 3092)
      (adaptiveCover (k := 4) adProof3080 rfl)
      (joinCertIntervals (lo := 3084) (mid := 3088) (hi := 3092)
        (adaptiveCover (k := 4) adProof3084 rfl)
        (adaptiveCover (k := 4) adProof3088 rfl))))
  (joinCertIntervals (lo := 3092) (mid := 3100) (hi := 3112)
    (joinCertIntervals (lo := 3092) (mid := 3096) (hi := 3100)
      (adaptiveCover (k := 4) adProof3092 rfl)
      (adaptiveCover (k := 4) adProof3096 rfl))
    (joinCertIntervals (lo := 3100) (mid := 3104) (hi := 3112)
      (adaptiveCover (k := 4) adProof3100 rfl)
      (joinCertIntervals (lo := 3104) (mid := 3108) (hi := 3112)
        (adaptiveCover (k := 4) adProof3104 rfl)
        (adaptiveCover (k := 4) adProof3108 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3112 :
    ∀ n, 3112 ≤ n → n < 3152 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3112) (mid := 3132) (hi := 3152)
  (joinCertIntervals (lo := 3112) (mid := 3120) (hi := 3132)
    (joinCertIntervals (lo := 3112) (mid := 3116) (hi := 3120)
      (adaptiveCover (k := 4) adProof3112 rfl)
      (adaptiveCover (k := 4) adProof3116 rfl))
    (joinCertIntervals (lo := 3120) (mid := 3124) (hi := 3132)
      (adaptiveCover (k := 4) adProof3120 rfl)
      (joinCertIntervals (lo := 3124) (mid := 3128) (hi := 3132)
        (adaptiveCover (k := 4) adProof3124 rfl)
        (adaptiveCover (k := 4) adProof3128 rfl))))
  (joinCertIntervals (lo := 3132) (mid := 3140) (hi := 3152)
    (joinCertIntervals (lo := 3132) (mid := 3136) (hi := 3140)
      (adaptiveCover (k := 4) adProof3132 rfl)
      (adaptiveCover (k := 4) adProof3136 rfl))
    (joinCertIntervals (lo := 3140) (mid := 3144) (hi := 3152)
      (adaptiveCover (k := 4) adProof3140 rfl)
      (joinCertIntervals (lo := 3144) (mid := 3148) (hi := 3152)
        (adaptiveCover (k := 4) adProof3144 rfl)
        (adaptiveCover (k := 4) adProof3148 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3152 :
    ∀ n, 3152 ≤ n → n < 3192 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3152) (mid := 3172) (hi := 3192)
  (joinCertIntervals (lo := 3152) (mid := 3160) (hi := 3172)
    (joinCertIntervals (lo := 3152) (mid := 3156) (hi := 3160)
      (adaptiveCover (k := 4) adProof3152 rfl)
      (adaptiveCover (k := 4) adProof3156 rfl))
    (joinCertIntervals (lo := 3160) (mid := 3164) (hi := 3172)
      (adaptiveCover (k := 4) adProof3160 rfl)
      (joinCertIntervals (lo := 3164) (mid := 3168) (hi := 3172)
        (adaptiveCover (k := 4) adProof3164 rfl)
        (adaptiveCover (k := 4) adProof3168 rfl))))
  (joinCertIntervals (lo := 3172) (mid := 3180) (hi := 3192)
    (joinCertIntervals (lo := 3172) (mid := 3176) (hi := 3180)
      (adaptiveCover (k := 4) adProof3172 rfl)
      (adaptiveCover (k := 4) adProof3176 rfl))
    (joinCertIntervals (lo := 3180) (mid := 3184) (hi := 3192)
      (adaptiveCover (k := 4) adProof3180 rfl)
      (joinCertIntervals (lo := 3184) (mid := 3188) (hi := 3192)
        (adaptiveCover (k := 4) adProof3184 rfl)
        (adaptiveCover (k := 4) adProof3188 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3192 :
    ∀ n, 3192 ≤ n → n < 3232 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3192) (mid := 3212) (hi := 3232)
  (joinCertIntervals (lo := 3192) (mid := 3200) (hi := 3212)
    (joinCertIntervals (lo := 3192) (mid := 3196) (hi := 3200)
      (adaptiveCover (k := 4) adProof3192 rfl)
      (adaptiveCover (k := 4) adProof3196 rfl))
    (joinCertIntervals (lo := 3200) (mid := 3204) (hi := 3212)
      (adaptiveCover (k := 4) adProof3200 rfl)
      (joinCertIntervals (lo := 3204) (mid := 3208) (hi := 3212)
        (adaptiveCover (k := 4) adProof3204 rfl)
        (adaptiveCover (k := 4) adProof3208 rfl))))
  (joinCertIntervals (lo := 3212) (mid := 3220) (hi := 3232)
    (joinCertIntervals (lo := 3212) (mid := 3216) (hi := 3220)
      (adaptiveCover (k := 4) adProof3212 rfl)
      (adaptiveCover (k := 4) adProof3216 rfl))
    (joinCertIntervals (lo := 3220) (mid := 3224) (hi := 3232)
      (adaptiveCover (k := 4) adProof3220 rfl)
      (joinCertIntervals (lo := 3224) (mid := 3228) (hi := 3232)
        (adaptiveCover (k := 4) adProof3224 rfl)
        (adaptiveCover (k := 4) adProof3228 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3232 :
    ∀ n, 3232 ≤ n → n < 3272 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3232) (mid := 3252) (hi := 3272)
  (joinCertIntervals (lo := 3232) (mid := 3240) (hi := 3252)
    (joinCertIntervals (lo := 3232) (mid := 3236) (hi := 3240)
      (adaptiveCover (k := 4) adProof3232 rfl)
      (adaptiveCover (k := 4) adProof3236 rfl))
    (joinCertIntervals (lo := 3240) (mid := 3244) (hi := 3252)
      (adaptiveCover (k := 4) adProof3240 rfl)
      (joinCertIntervals (lo := 3244) (mid := 3248) (hi := 3252)
        (adaptiveCover (k := 4) adProof3244 rfl)
        (adaptiveCover (k := 4) adProof3248 rfl))))
  (joinCertIntervals (lo := 3252) (mid := 3260) (hi := 3272)
    (joinCertIntervals (lo := 3252) (mid := 3256) (hi := 3260)
      (adaptiveCover (k := 4) adProof3252 rfl)
      (adaptiveCover (k := 4) adProof3256 rfl))
    (joinCertIntervals (lo := 3260) (mid := 3264) (hi := 3272)
      (adaptiveCover (k := 4) adProof3260 rfl)
      (joinCertIntervals (lo := 3264) (mid := 3268) (hi := 3272)
        (adaptiveCover (k := 4) adProof3264 rfl)
        (adaptiveCover (k := 4) adProof3268 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3272 :
    ∀ n, 3272 ≤ n → n < 3312 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3272) (mid := 3292) (hi := 3312)
  (joinCertIntervals (lo := 3272) (mid := 3280) (hi := 3292)
    (joinCertIntervals (lo := 3272) (mid := 3276) (hi := 3280)
      (adaptiveCover (k := 4) adProof3272 rfl)
      (adaptiveCover (k := 4) adProof3276 rfl))
    (joinCertIntervals (lo := 3280) (mid := 3284) (hi := 3292)
      (adaptiveCover (k := 4) adProof3280 rfl)
      (joinCertIntervals (lo := 3284) (mid := 3288) (hi := 3292)
        (adaptiveCover (k := 4) adProof3284 rfl)
        (adaptiveCover (k := 4) adProof3288 rfl))))
  (joinCertIntervals (lo := 3292) (mid := 3300) (hi := 3312)
    (joinCertIntervals (lo := 3292) (mid := 3296) (hi := 3300)
      (adaptiveCover (k := 4) adProof3292 rfl)
      (adaptiveCover (k := 4) adProof3296 rfl))
    (joinCertIntervals (lo := 3300) (mid := 3304) (hi := 3312)
      (adaptiveCover (k := 4) adProof3300 rfl)
      (joinCertIntervals (lo := 3304) (mid := 3308) (hi := 3312)
        (adaptiveCover (k := 4) adProof3304 rfl)
        (adaptiveCover (k := 4) adProof3308 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3312 :
    ∀ n, 3312 ≤ n → n < 3352 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3312) (mid := 3332) (hi := 3352)
  (joinCertIntervals (lo := 3312) (mid := 3320) (hi := 3332)
    (joinCertIntervals (lo := 3312) (mid := 3316) (hi := 3320)
      (adaptiveCover (k := 4) adProof3312 rfl)
      (adaptiveCover (k := 4) adProof3316 rfl))
    (joinCertIntervals (lo := 3320) (mid := 3324) (hi := 3332)
      (adaptiveCover (k := 4) adProof3320 rfl)
      (joinCertIntervals (lo := 3324) (mid := 3328) (hi := 3332)
        (adaptiveCover (k := 4) adProof3324 rfl)
        (adaptiveCover (k := 4) adProof3328 rfl))))
  (joinCertIntervals (lo := 3332) (mid := 3340) (hi := 3352)
    (joinCertIntervals (lo := 3332) (mid := 3336) (hi := 3340)
      (adaptiveCover (k := 4) adProof3332 rfl)
      (adaptiveCover (k := 4) adProof3336 rfl))
    (joinCertIntervals (lo := 3340) (mid := 3344) (hi := 3352)
      (adaptiveCover (k := 4) adProof3340 rfl)
      (joinCertIntervals (lo := 3344) (mid := 3348) (hi := 3352)
        (adaptiveCover (k := 4) adProof3344 rfl)
        (adaptiveCover (k := 4) adProof3348 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3352 :
    ∀ n, 3352 ≤ n → n < 3392 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3352) (mid := 3372) (hi := 3392)
  (joinCertIntervals (lo := 3352) (mid := 3360) (hi := 3372)
    (joinCertIntervals (lo := 3352) (mid := 3356) (hi := 3360)
      (adaptiveCover (k := 4) adProof3352 rfl)
      (adaptiveCover (k := 4) adProof3356 rfl))
    (joinCertIntervals (lo := 3360) (mid := 3364) (hi := 3372)
      (adaptiveCover (k := 4) adProof3360 rfl)
      (joinCertIntervals (lo := 3364) (mid := 3368) (hi := 3372)
        (adaptiveCover (k := 4) adProof3364 rfl)
        (adaptiveCover (k := 4) adProof3368 rfl))))
  (joinCertIntervals (lo := 3372) (mid := 3380) (hi := 3392)
    (joinCertIntervals (lo := 3372) (mid := 3376) (hi := 3380)
      (adaptiveCover (k := 4) adProof3372 rfl)
      (adaptiveCover (k := 4) adProof3376 rfl))
    (joinCertIntervals (lo := 3380) (mid := 3384) (hi := 3392)
      (adaptiveCover (k := 4) adProof3380 rfl)
      (joinCertIntervals (lo := 3384) (mid := 3388) (hi := 3392)
        (adaptiveCover (k := 4) adProof3384 rfl)
        (adaptiveCover (k := 4) adProof3388 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3392 :
    ∀ n, 3392 ≤ n → n < 3432 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3392) (mid := 3412) (hi := 3432)
  (joinCertIntervals (lo := 3392) (mid := 3400) (hi := 3412)
    (joinCertIntervals (lo := 3392) (mid := 3396) (hi := 3400)
      (adaptiveCover (k := 4) adProof3392 rfl)
      (adaptiveCover (k := 4) adProof3396 rfl))
    (joinCertIntervals (lo := 3400) (mid := 3404) (hi := 3412)
      (adaptiveCover (k := 4) adProof3400 rfl)
      (joinCertIntervals (lo := 3404) (mid := 3408) (hi := 3412)
        (adaptiveCover (k := 4) adProof3404 rfl)
        (adaptiveCover (k := 4) adProof3408 rfl))))
  (joinCertIntervals (lo := 3412) (mid := 3420) (hi := 3432)
    (joinCertIntervals (lo := 3412) (mid := 3416) (hi := 3420)
      (adaptiveCover (k := 4) adProof3412 rfl)
      (adaptiveCover (k := 4) adProof3416 rfl))
    (joinCertIntervals (lo := 3420) (mid := 3424) (hi := 3432)
      (adaptiveCover (k := 4) adProof3420 rfl)
      (joinCertIntervals (lo := 3424) (mid := 3428) (hi := 3432)
        (adaptiveCover (k := 4) adProof3424 rfl)
        (adaptiveCover (k := 4) adProof3428 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3432 :
    ∀ n, 3432 ≤ n → n < 3472 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3432) (mid := 3452) (hi := 3472)
  (joinCertIntervals (lo := 3432) (mid := 3440) (hi := 3452)
    (joinCertIntervals (lo := 3432) (mid := 3436) (hi := 3440)
      (adaptiveCover (k := 4) adProof3432 rfl)
      (adaptiveCover (k := 4) adProof3436 rfl))
    (joinCertIntervals (lo := 3440) (mid := 3444) (hi := 3452)
      (adaptiveCover (k := 4) adProof3440 rfl)
      (joinCertIntervals (lo := 3444) (mid := 3448) (hi := 3452)
        (adaptiveCover (k := 4) adProof3444 rfl)
        (adaptiveCover (k := 4) adProof3448 rfl))))
  (joinCertIntervals (lo := 3452) (mid := 3460) (hi := 3472)
    (joinCertIntervals (lo := 3452) (mid := 3456) (hi := 3460)
      (adaptiveCover (k := 4) adProof3452 rfl)
      (adaptiveCover (k := 4) adProof3456 rfl))
    (joinCertIntervals (lo := 3460) (mid := 3464) (hi := 3472)
      (adaptiveCover (k := 4) adProof3460 rfl)
      (joinCertIntervals (lo := 3464) (mid := 3468) (hi := 3472)
        (adaptiveCover (k := 4) adProof3464 rfl)
        (adaptiveCover (k := 4) adProof3468 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3472 :
    ∀ n, 3472 ≤ n → n < 3512 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3472) (mid := 3492) (hi := 3512)
  (joinCertIntervals (lo := 3472) (mid := 3480) (hi := 3492)
    (joinCertIntervals (lo := 3472) (mid := 3476) (hi := 3480)
      (adaptiveCover (k := 4) adProof3472 rfl)
      (adaptiveCover (k := 4) adProof3476 rfl))
    (joinCertIntervals (lo := 3480) (mid := 3484) (hi := 3492)
      (adaptiveCover (k := 4) adProof3480 rfl)
      (joinCertIntervals (lo := 3484) (mid := 3488) (hi := 3492)
        (adaptiveCover (k := 4) adProof3484 rfl)
        (adaptiveCover (k := 4) adProof3488 rfl))))
  (joinCertIntervals (lo := 3492) (mid := 3500) (hi := 3512)
    (joinCertIntervals (lo := 3492) (mid := 3496) (hi := 3500)
      (adaptiveCover (k := 4) adProof3492 rfl)
      (adaptiveCover (k := 4) adProof3496 rfl))
    (joinCertIntervals (lo := 3500) (mid := 3504) (hi := 3512)
      (adaptiveCover (k := 4) adProof3500 rfl)
      (joinCertIntervals (lo := 3504) (mid := 3508) (hi := 3512)
        (adaptiveCover (k := 4) adProof3504 rfl)
        (adaptiveCover (k := 4) adProof3508 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3512 :
    ∀ n, 3512 ≤ n → n < 3552 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3512) (mid := 3532) (hi := 3552)
  (joinCertIntervals (lo := 3512) (mid := 3520) (hi := 3532)
    (joinCertIntervals (lo := 3512) (mid := 3516) (hi := 3520)
      (adaptiveCover (k := 4) adProof3512 rfl)
      (adaptiveCover (k := 4) adProof3516 rfl))
    (joinCertIntervals (lo := 3520) (mid := 3524) (hi := 3532)
      (adaptiveCover (k := 4) adProof3520 rfl)
      (joinCertIntervals (lo := 3524) (mid := 3528) (hi := 3532)
        (adaptiveCover (k := 4) adProof3524 rfl)
        (adaptiveCover (k := 4) adProof3528 rfl))))
  (joinCertIntervals (lo := 3532) (mid := 3540) (hi := 3552)
    (joinCertIntervals (lo := 3532) (mid := 3536) (hi := 3540)
      (adaptiveCover (k := 4) adProof3532 rfl)
      (adaptiveCover (k := 4) adProof3536 rfl))
    (joinCertIntervals (lo := 3540) (mid := 3544) (hi := 3552)
      (adaptiveCover (k := 4) adProof3540 rfl)
      (joinCertIntervals (lo := 3544) (mid := 3548) (hi := 3552)
        (adaptiveCover (k := 4) adProof3544 rfl)
        (adaptiveCover (k := 4) adProof3548 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3552 :
    ∀ n, 3552 ≤ n → n < 3592 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3552) (mid := 3572) (hi := 3592)
  (joinCertIntervals (lo := 3552) (mid := 3560) (hi := 3572)
    (joinCertIntervals (lo := 3552) (mid := 3556) (hi := 3560)
      (adaptiveCover (k := 4) adProof3552 rfl)
      (adaptiveCover (k := 4) adProof3556 rfl))
    (joinCertIntervals (lo := 3560) (mid := 3564) (hi := 3572)
      (adaptiveCover (k := 4) adProof3560 rfl)
      (joinCertIntervals (lo := 3564) (mid := 3568) (hi := 3572)
        (adaptiveCover (k := 4) adProof3564 rfl)
        (adaptiveCover (k := 4) adProof3568 rfl))))
  (joinCertIntervals (lo := 3572) (mid := 3580) (hi := 3592)
    (joinCertIntervals (lo := 3572) (mid := 3576) (hi := 3580)
      (adaptiveCover (k := 4) adProof3572 rfl)
      (adaptiveCover (k := 4) adProof3576 rfl))
    (joinCertIntervals (lo := 3580) (mid := 3584) (hi := 3592)
      (adaptiveCover (k := 4) adProof3580 rfl)
      (joinCertIntervals (lo := 3584) (mid := 3588) (hi := 3592)
        (adaptiveCover (k := 4) adProof3584 rfl)
        (adaptiveCover (k := 4) adProof3588 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3592 :
    ∀ n, 3592 ≤ n → n < 3632 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3592) (mid := 3612) (hi := 3632)
  (joinCertIntervals (lo := 3592) (mid := 3600) (hi := 3612)
    (joinCertIntervals (lo := 3592) (mid := 3596) (hi := 3600)
      (adaptiveCover (k := 4) adProof3592 rfl)
      (adaptiveCover (k := 4) adProof3596 rfl))
    (joinCertIntervals (lo := 3600) (mid := 3604) (hi := 3612)
      (adaptiveCover (k := 4) adProof3600 rfl)
      (joinCertIntervals (lo := 3604) (mid := 3608) (hi := 3612)
        (adaptiveCover (k := 4) adProof3604 rfl)
        (adaptiveCover (k := 4) adProof3608 rfl))))
  (joinCertIntervals (lo := 3612) (mid := 3620) (hi := 3632)
    (joinCertIntervals (lo := 3612) (mid := 3616) (hi := 3620)
      (adaptiveCover (k := 4) adProof3612 rfl)
      (adaptiveCover (k := 4) adProof3616 rfl))
    (joinCertIntervals (lo := 3620) (mid := 3624) (hi := 3632)
      (adaptiveCover (k := 4) adProof3620 rfl)
      (joinCertIntervals (lo := 3624) (mid := 3628) (hi := 3632)
        (adaptiveCover (k := 4) adProof3624 rfl)
        (adaptiveCover (k := 4) adProof3628 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3632 :
    ∀ n, 3632 ≤ n → n < 3672 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3632) (mid := 3652) (hi := 3672)
  (joinCertIntervals (lo := 3632) (mid := 3640) (hi := 3652)
    (joinCertIntervals (lo := 3632) (mid := 3636) (hi := 3640)
      (adaptiveCover (k := 4) adProof3632 rfl)
      (adaptiveCover (k := 4) adProof3636 rfl))
    (joinCertIntervals (lo := 3640) (mid := 3644) (hi := 3652)
      (adaptiveCover (k := 4) adProof3640 rfl)
      (joinCertIntervals (lo := 3644) (mid := 3648) (hi := 3652)
        (adaptiveCover (k := 4) adProof3644 rfl)
        (adaptiveCover (k := 4) adProof3648 rfl))))
  (joinCertIntervals (lo := 3652) (mid := 3660) (hi := 3672)
    (joinCertIntervals (lo := 3652) (mid := 3656) (hi := 3660)
      (adaptiveCover (k := 4) adProof3652 rfl)
      (adaptiveCover (k := 4) adProof3656 rfl))
    (joinCertIntervals (lo := 3660) (mid := 3664) (hi := 3672)
      (adaptiveCover (k := 4) adProof3660 rfl)
      (joinCertIntervals (lo := 3664) (mid := 3668) (hi := 3672)
        (adaptiveCover (k := 4) adProof3664 rfl)
        (adaptiveCover (k := 4) adProof3668 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3672 :
    ∀ n, 3672 ≤ n → n < 3703 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3672) (mid := 3688) (hi := 3703)
  (joinCertIntervals (lo := 3672) (mid := 3680) (hi := 3688)
    (joinCertIntervals (lo := 3672) (mid := 3676) (hi := 3680)
      (adaptiveCover (k := 4) adProof3672 rfl)
      (adaptiveCover (k := 4) adProof3676 rfl))
    (joinCertIntervals (lo := 3680) (mid := 3684) (hi := 3688)
      (adaptiveCover (k := 4) adProof3680 rfl)
      (adaptiveCover (k := 4) adProof3684 rfl)))
  (joinCertIntervals (lo := 3688) (mid := 3696) (hi := 3703)
    (joinCertIntervals (lo := 3688) (mid := 3692) (hi := 3696)
      (adaptiveCover (k := 4) adProof3688 rfl)
      (adaptiveCover (k := 4) adProof3692 rfl))
    (joinCertIntervals (lo := 3696) (mid := 3700) (hi := 3703)
      (adaptiveCover (k := 4) adProof3696 rfl)
      (adaptiveCover (k := 3) adProof3700 rfl)))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3704 :
    ∀ n, 3704 ≤ n → n < 3744 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3704) (mid := 3724) (hi := 3744)
  (joinCertIntervals (lo := 3704) (mid := 3712) (hi := 3724)
    (joinCertIntervals (lo := 3704) (mid := 3708) (hi := 3712)
      (adaptiveCover (k := 4) adProof3704 rfl)
      (adaptiveCover (k := 4) adProof3708 rfl))
    (joinCertIntervals (lo := 3712) (mid := 3716) (hi := 3724)
      (adaptiveCover (k := 4) adProof3712 rfl)
      (joinCertIntervals (lo := 3716) (mid := 3720) (hi := 3724)
        (adaptiveCover (k := 4) adProof3716 rfl)
        (adaptiveCover (k := 4) adProof3720 rfl))))
  (joinCertIntervals (lo := 3724) (mid := 3732) (hi := 3744)
    (joinCertIntervals (lo := 3724) (mid := 3728) (hi := 3732)
      (adaptiveCover (k := 4) adProof3724 rfl)
      (adaptiveCover (k := 4) adProof3728 rfl))
    (joinCertIntervals (lo := 3732) (mid := 3736) (hi := 3744)
      (adaptiveCover (k := 4) adProof3732 rfl)
      (joinCertIntervals (lo := 3736) (mid := 3740) (hi := 3744)
        (adaptiveCover (k := 4) adProof3736 rfl)
        (adaptiveCover (k := 4) adProof3740 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3744 :
    ∀ n, 3744 ≤ n → n < 3784 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3744) (mid := 3764) (hi := 3784)
  (joinCertIntervals (lo := 3744) (mid := 3752) (hi := 3764)
    (joinCertIntervals (lo := 3744) (mid := 3748) (hi := 3752)
      (adaptiveCover (k := 4) adProof3744 rfl)
      (adaptiveCover (k := 4) adProof3748 rfl))
    (joinCertIntervals (lo := 3752) (mid := 3756) (hi := 3764)
      (adaptiveCover (k := 4) adProof3752 rfl)
      (joinCertIntervals (lo := 3756) (mid := 3760) (hi := 3764)
        (adaptiveCover (k := 4) adProof3756 rfl)
        (adaptiveCover (k := 4) adProof3760 rfl))))
  (joinCertIntervals (lo := 3764) (mid := 3772) (hi := 3784)
    (joinCertIntervals (lo := 3764) (mid := 3768) (hi := 3772)
      (adaptiveCover (k := 4) adProof3764 rfl)
      (adaptiveCover (k := 4) adProof3768 rfl))
    (joinCertIntervals (lo := 3772) (mid := 3776) (hi := 3784)
      (adaptiveCover (k := 4) adProof3772 rfl)
      (joinCertIntervals (lo := 3776) (mid := 3780) (hi := 3784)
        (adaptiveCover (k := 4) adProof3776 rfl)
        (adaptiveCover (k := 4) adProof3780 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3784 :
    ∀ n, 3784 ≤ n → n < 3824 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3784) (mid := 3804) (hi := 3824)
  (joinCertIntervals (lo := 3784) (mid := 3792) (hi := 3804)
    (joinCertIntervals (lo := 3784) (mid := 3788) (hi := 3792)
      (adaptiveCover (k := 4) adProof3784 rfl)
      (adaptiveCover (k := 4) adProof3788 rfl))
    (joinCertIntervals (lo := 3792) (mid := 3796) (hi := 3804)
      (adaptiveCover (k := 4) adProof3792 rfl)
      (joinCertIntervals (lo := 3796) (mid := 3800) (hi := 3804)
        (adaptiveCover (k := 4) adProof3796 rfl)
        (adaptiveCover (k := 4) adProof3800 rfl))))
  (joinCertIntervals (lo := 3804) (mid := 3812) (hi := 3824)
    (joinCertIntervals (lo := 3804) (mid := 3808) (hi := 3812)
      (adaptiveCover (k := 4) adProof3804 rfl)
      (adaptiveCover (k := 4) adProof3808 rfl))
    (joinCertIntervals (lo := 3812) (mid := 3816) (hi := 3824)
      (adaptiveCover (k := 4) adProof3812 rfl)
      (joinCertIntervals (lo := 3816) (mid := 3820) (hi := 3824)
        (adaptiveCover (k := 4) adProof3816 rfl)
        (adaptiveCover (k := 4) adProof3820 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3824 :
    ∀ n, 3824 ≤ n → n < 3864 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3824) (mid := 3844) (hi := 3864)
  (joinCertIntervals (lo := 3824) (mid := 3832) (hi := 3844)
    (joinCertIntervals (lo := 3824) (mid := 3828) (hi := 3832)
      (adaptiveCover (k := 4) adProof3824 rfl)
      (adaptiveCover (k := 4) adProof3828 rfl))
    (joinCertIntervals (lo := 3832) (mid := 3836) (hi := 3844)
      (adaptiveCover (k := 4) adProof3832 rfl)
      (joinCertIntervals (lo := 3836) (mid := 3840) (hi := 3844)
        (adaptiveCover (k := 4) adProof3836 rfl)
        (adaptiveCover (k := 4) adProof3840 rfl))))
  (joinCertIntervals (lo := 3844) (mid := 3852) (hi := 3864)
    (joinCertIntervals (lo := 3844) (mid := 3848) (hi := 3852)
      (adaptiveCover (k := 4) adProof3844 rfl)
      (adaptiveCover (k := 4) adProof3848 rfl))
    (joinCertIntervals (lo := 3852) (mid := 3856) (hi := 3864)
      (adaptiveCover (k := 4) adProof3852 rfl)
      (joinCertIntervals (lo := 3856) (mid := 3860) (hi := 3864)
        (adaptiveCover (k := 4) adProof3856 rfl)
        (adaptiveCover (k := 4) adProof3860 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3864 :
    ∀ n, 3864 ≤ n → n < 3904 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3864) (mid := 3884) (hi := 3904)
  (joinCertIntervals (lo := 3864) (mid := 3872) (hi := 3884)
    (joinCertIntervals (lo := 3864) (mid := 3868) (hi := 3872)
      (adaptiveCover (k := 4) adProof3864 rfl)
      (adaptiveCover (k := 4) adProof3868 rfl))
    (joinCertIntervals (lo := 3872) (mid := 3876) (hi := 3884)
      (adaptiveCover (k := 4) adProof3872 rfl)
      (joinCertIntervals (lo := 3876) (mid := 3880) (hi := 3884)
        (adaptiveCover (k := 4) adProof3876 rfl)
        (adaptiveCover (k := 4) adProof3880 rfl))))
  (joinCertIntervals (lo := 3884) (mid := 3892) (hi := 3904)
    (joinCertIntervals (lo := 3884) (mid := 3888) (hi := 3892)
      (adaptiveCover (k := 4) adProof3884 rfl)
      (adaptiveCover (k := 4) adProof3888 rfl))
    (joinCertIntervals (lo := 3892) (mid := 3896) (hi := 3904)
      (adaptiveCover (k := 4) adProof3892 rfl)
      (joinCertIntervals (lo := 3896) (mid := 3900) (hi := 3904)
        (adaptiveCover (k := 4) adProof3896 rfl)
        (adaptiveCover (k := 4) adProof3900 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3904 :
    ∀ n, 3904 ≤ n → n < 3944 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3904) (mid := 3924) (hi := 3944)
  (joinCertIntervals (lo := 3904) (mid := 3912) (hi := 3924)
    (joinCertIntervals (lo := 3904) (mid := 3908) (hi := 3912)
      (adaptiveCover (k := 4) adProof3904 rfl)
      (adaptiveCover (k := 4) adProof3908 rfl))
    (joinCertIntervals (lo := 3912) (mid := 3916) (hi := 3924)
      (adaptiveCover (k := 4) adProof3912 rfl)
      (joinCertIntervals (lo := 3916) (mid := 3920) (hi := 3924)
        (adaptiveCover (k := 4) adProof3916 rfl)
        (adaptiveCover (k := 4) adProof3920 rfl))))
  (joinCertIntervals (lo := 3924) (mid := 3932) (hi := 3944)
    (joinCertIntervals (lo := 3924) (mid := 3928) (hi := 3932)
      (adaptiveCover (k := 4) adProof3924 rfl)
      (adaptiveCover (k := 4) adProof3928 rfl))
    (joinCertIntervals (lo := 3932) (mid := 3936) (hi := 3944)
      (adaptiveCover (k := 4) adProof3932 rfl)
      (joinCertIntervals (lo := 3936) (mid := 3940) (hi := 3944)
        (adaptiveCover (k := 4) adProof3936 rfl)
        (adaptiveCover (k := 4) adProof3940 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3944 :
    ∀ n, 3944 ≤ n → n < 3984 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3944) (mid := 3964) (hi := 3984)
  (joinCertIntervals (lo := 3944) (mid := 3952) (hi := 3964)
    (joinCertIntervals (lo := 3944) (mid := 3948) (hi := 3952)
      (adaptiveCover (k := 4) adProof3944 rfl)
      (adaptiveCover (k := 4) adProof3948 rfl))
    (joinCertIntervals (lo := 3952) (mid := 3956) (hi := 3964)
      (adaptiveCover (k := 4) adProof3952 rfl)
      (joinCertIntervals (lo := 3956) (mid := 3960) (hi := 3964)
        (adaptiveCover (k := 4) adProof3956 rfl)
        (adaptiveCover (k := 4) adProof3960 rfl))))
  (joinCertIntervals (lo := 3964) (mid := 3972) (hi := 3984)
    (joinCertIntervals (lo := 3964) (mid := 3968) (hi := 3972)
      (adaptiveCover (k := 4) adProof3964 rfl)
      (adaptiveCover (k := 4) adProof3968 rfl))
    (joinCertIntervals (lo := 3972) (mid := 3976) (hi := 3984)
      (adaptiveCover (k := 4) adProof3972 rfl)
      (joinCertIntervals (lo := 3976) (mid := 3980) (hi := 3984)
        (adaptiveCover (k := 4) adProof3976 rfl)
        (adaptiveCover (k := 4) adProof3980 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval3984 :
    ∀ n, 3984 ≤ n → n < 4024 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 3984) (mid := 4004) (hi := 4024)
  (joinCertIntervals (lo := 3984) (mid := 3992) (hi := 4004)
    (joinCertIntervals (lo := 3984) (mid := 3988) (hi := 3992)
      (adaptiveCover (k := 4) adProof3984 rfl)
      (adaptiveCover (k := 4) adProof3988 rfl))
    (joinCertIntervals (lo := 3992) (mid := 3996) (hi := 4004)
      (adaptiveCover (k := 4) adProof3992 rfl)
      (joinCertIntervals (lo := 3996) (mid := 4000) (hi := 4004)
        (adaptiveCover (k := 4) adProof3996 rfl)
        (adaptiveCover (k := 4) adProof4000 rfl))))
  (joinCertIntervals (lo := 4004) (mid := 4012) (hi := 4024)
    (joinCertIntervals (lo := 4004) (mid := 4008) (hi := 4012)
      (adaptiveCover (k := 4) adProof4004 rfl)
      (adaptiveCover (k := 4) adProof4008 rfl))
    (joinCertIntervals (lo := 4012) (mid := 4016) (hi := 4024)
      (adaptiveCover (k := 4) adProof4012 rfl)
      (joinCertIntervals (lo := 4016) (mid := 4020) (hi := 4024)
        (adaptiveCover (k := 4) adProof4016 rfl)
        (adaptiveCover (k := 4) adProof4020 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4024 :
    ∀ n, 4024 ≤ n → n < 4064 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4024) (mid := 4044) (hi := 4064)
  (joinCertIntervals (lo := 4024) (mid := 4032) (hi := 4044)
    (joinCertIntervals (lo := 4024) (mid := 4028) (hi := 4032)
      (adaptiveCover (k := 4) adProof4024 rfl)
      (adaptiveCover (k := 4) adProof4028 rfl))
    (joinCertIntervals (lo := 4032) (mid := 4036) (hi := 4044)
      (adaptiveCover (k := 4) adProof4032 rfl)
      (joinCertIntervals (lo := 4036) (mid := 4040) (hi := 4044)
        (adaptiveCover (k := 4) adProof4036 rfl)
        (adaptiveCover (k := 4) adProof4040 rfl))))
  (joinCertIntervals (lo := 4044) (mid := 4052) (hi := 4064)
    (joinCertIntervals (lo := 4044) (mid := 4048) (hi := 4052)
      (adaptiveCover (k := 4) adProof4044 rfl)
      (adaptiveCover (k := 4) adProof4048 rfl))
    (joinCertIntervals (lo := 4052) (mid := 4056) (hi := 4064)
      (adaptiveCover (k := 4) adProof4052 rfl)
      (joinCertIntervals (lo := 4056) (mid := 4060) (hi := 4064)
        (adaptiveCover (k := 4) adProof4056 rfl)
        (adaptiveCover (k := 4) adProof4060 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4064 :
    ∀ n, 4064 ≤ n → n < 4104 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4064) (mid := 4084) (hi := 4104)
  (joinCertIntervals (lo := 4064) (mid := 4072) (hi := 4084)
    (joinCertIntervals (lo := 4064) (mid := 4068) (hi := 4072)
      (adaptiveCover (k := 4) adProof4064 rfl)
      (adaptiveCover (k := 4) adProof4068 rfl))
    (joinCertIntervals (lo := 4072) (mid := 4076) (hi := 4084)
      (adaptiveCover (k := 4) adProof4072 rfl)
      (joinCertIntervals (lo := 4076) (mid := 4080) (hi := 4084)
        (adaptiveCover (k := 4) adProof4076 rfl)
        (adaptiveCover (k := 4) adProof4080 rfl))))
  (joinCertIntervals (lo := 4084) (mid := 4092) (hi := 4104)
    (joinCertIntervals (lo := 4084) (mid := 4088) (hi := 4092)
      (adaptiveCover (k := 4) adProof4084 rfl)
      (adaptiveCover (k := 4) adProof4088 rfl))
    (joinCertIntervals (lo := 4092) (mid := 4096) (hi := 4104)
      (adaptiveCover (k := 4) adProof4092 rfl)
      (joinCertIntervals (lo := 4096) (mid := 4100) (hi := 4104)
        (adaptiveCover (k := 4) adProof4096 rfl)
        (adaptiveCover (k := 4) adProof4100 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4104 :
    ∀ n, 4104 ≤ n → n < 4144 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4104) (mid := 4124) (hi := 4144)
  (joinCertIntervals (lo := 4104) (mid := 4112) (hi := 4124)
    (joinCertIntervals (lo := 4104) (mid := 4108) (hi := 4112)
      (adaptiveCover (k := 4) adProof4104 rfl)
      (adaptiveCover (k := 4) adProof4108 rfl))
    (joinCertIntervals (lo := 4112) (mid := 4116) (hi := 4124)
      (adaptiveCover (k := 4) adProof4112 rfl)
      (joinCertIntervals (lo := 4116) (mid := 4120) (hi := 4124)
        (adaptiveCover (k := 4) adProof4116 rfl)
        (adaptiveCover (k := 4) adProof4120 rfl))))
  (joinCertIntervals (lo := 4124) (mid := 4132) (hi := 4144)
    (joinCertIntervals (lo := 4124) (mid := 4128) (hi := 4132)
      (adaptiveCover (k := 4) adProof4124 rfl)
      (adaptiveCover (k := 4) adProof4128 rfl))
    (joinCertIntervals (lo := 4132) (mid := 4136) (hi := 4144)
      (adaptiveCover (k := 4) adProof4132 rfl)
      (joinCertIntervals (lo := 4136) (mid := 4140) (hi := 4144)
        (adaptiveCover (k := 4) adProof4136 rfl)
        (adaptiveCover (k := 4) adProof4140 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4144 :
    ∀ n, 4144 ≤ n → n < 4184 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4144) (mid := 4164) (hi := 4184)
  (joinCertIntervals (lo := 4144) (mid := 4152) (hi := 4164)
    (joinCertIntervals (lo := 4144) (mid := 4148) (hi := 4152)
      (adaptiveCover (k := 4) adProof4144 rfl)
      (adaptiveCover (k := 4) adProof4148 rfl))
    (joinCertIntervals (lo := 4152) (mid := 4156) (hi := 4164)
      (adaptiveCover (k := 4) adProof4152 rfl)
      (joinCertIntervals (lo := 4156) (mid := 4160) (hi := 4164)
        (adaptiveCover (k := 4) adProof4156 rfl)
        (adaptiveCover (k := 4) adProof4160 rfl))))
  (joinCertIntervals (lo := 4164) (mid := 4172) (hi := 4184)
    (joinCertIntervals (lo := 4164) (mid := 4168) (hi := 4172)
      (adaptiveCover (k := 4) adProof4164 rfl)
      (adaptiveCover (k := 4) adProof4168 rfl))
    (joinCertIntervals (lo := 4172) (mid := 4176) (hi := 4184)
      (adaptiveCover (k := 4) adProof4172 rfl)
      (joinCertIntervals (lo := 4176) (mid := 4180) (hi := 4184)
        (adaptiveCover (k := 4) adProof4176 rfl)
        (adaptiveCover (k := 4) adProof4180 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4184 :
    ∀ n, 4184 ≤ n → n < 4224 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4184) (mid := 4204) (hi := 4224)
  (joinCertIntervals (lo := 4184) (mid := 4192) (hi := 4204)
    (joinCertIntervals (lo := 4184) (mid := 4188) (hi := 4192)
      (adaptiveCover (k := 4) adProof4184 rfl)
      (adaptiveCover (k := 4) adProof4188 rfl))
    (joinCertIntervals (lo := 4192) (mid := 4196) (hi := 4204)
      (adaptiveCover (k := 4) adProof4192 rfl)
      (joinCertIntervals (lo := 4196) (mid := 4200) (hi := 4204)
        (adaptiveCover (k := 4) adProof4196 rfl)
        (adaptiveCover (k := 4) adProof4200 rfl))))
  (joinCertIntervals (lo := 4204) (mid := 4212) (hi := 4224)
    (joinCertIntervals (lo := 4204) (mid := 4208) (hi := 4212)
      (adaptiveCover (k := 4) adProof4204 rfl)
      (adaptiveCover (k := 4) adProof4208 rfl))
    (joinCertIntervals (lo := 4212) (mid := 4216) (hi := 4224)
      (adaptiveCover (k := 4) adProof4212 rfl)
      (joinCertIntervals (lo := 4216) (mid := 4220) (hi := 4224)
        (adaptiveCover (k := 4) adProof4216 rfl)
        (adaptiveCover (k := 4) adProof4220 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4224 :
    ∀ n, 4224 ≤ n → n < 4264 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4224) (mid := 4244) (hi := 4264)
  (joinCertIntervals (lo := 4224) (mid := 4232) (hi := 4244)
    (joinCertIntervals (lo := 4224) (mid := 4228) (hi := 4232)
      (adaptiveCover (k := 4) adProof4224 rfl)
      (adaptiveCover (k := 4) adProof4228 rfl))
    (joinCertIntervals (lo := 4232) (mid := 4236) (hi := 4244)
      (adaptiveCover (k := 4) adProof4232 rfl)
      (joinCertIntervals (lo := 4236) (mid := 4240) (hi := 4244)
        (adaptiveCover (k := 4) adProof4236 rfl)
        (adaptiveCover (k := 4) adProof4240 rfl))))
  (joinCertIntervals (lo := 4244) (mid := 4252) (hi := 4264)
    (joinCertIntervals (lo := 4244) (mid := 4248) (hi := 4252)
      (adaptiveCover (k := 4) adProof4244 rfl)
      (adaptiveCover (k := 4) adProof4248 rfl))
    (joinCertIntervals (lo := 4252) (mid := 4256) (hi := 4264)
      (adaptiveCover (k := 4) adProof4252 rfl)
      (joinCertIntervals (lo := 4256) (mid := 4260) (hi := 4264)
        (adaptiveCover (k := 4) adProof4256 rfl)
        (adaptiveCover (k := 4) adProof4260 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4264 :
    ∀ n, 4264 ≤ n → n < 4304 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4264) (mid := 4284) (hi := 4304)
  (joinCertIntervals (lo := 4264) (mid := 4272) (hi := 4284)
    (joinCertIntervals (lo := 4264) (mid := 4268) (hi := 4272)
      (adaptiveCover (k := 4) adProof4264 rfl)
      (adaptiveCover (k := 4) adProof4268 rfl))
    (joinCertIntervals (lo := 4272) (mid := 4276) (hi := 4284)
      (adaptiveCover (k := 4) adProof4272 rfl)
      (joinCertIntervals (lo := 4276) (mid := 4280) (hi := 4284)
        (adaptiveCover (k := 4) adProof4276 rfl)
        (adaptiveCover (k := 4) adProof4280 rfl))))
  (joinCertIntervals (lo := 4284) (mid := 4292) (hi := 4304)
    (joinCertIntervals (lo := 4284) (mid := 4288) (hi := 4292)
      (adaptiveCover (k := 4) adProof4284 rfl)
      (adaptiveCover (k := 4) adProof4288 rfl))
    (joinCertIntervals (lo := 4292) (mid := 4296) (hi := 4304)
      (adaptiveCover (k := 4) adProof4292 rfl)
      (joinCertIntervals (lo := 4296) (mid := 4300) (hi := 4304)
        (adaptiveCover (k := 4) adProof4296 rfl)
        (adaptiveCover (k := 4) adProof4300 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4304 :
    ∀ n, 4304 ≤ n → n < 4344 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4304) (mid := 4324) (hi := 4344)
  (joinCertIntervals (lo := 4304) (mid := 4312) (hi := 4324)
    (joinCertIntervals (lo := 4304) (mid := 4308) (hi := 4312)
      (adaptiveCover (k := 4) adProof4304 rfl)
      (adaptiveCover (k := 4) adProof4308 rfl))
    (joinCertIntervals (lo := 4312) (mid := 4316) (hi := 4324)
      (adaptiveCover (k := 4) adProof4312 rfl)
      (joinCertIntervals (lo := 4316) (mid := 4320) (hi := 4324)
        (adaptiveCover (k := 4) adProof4316 rfl)
        (adaptiveCover (k := 4) adProof4320 rfl))))
  (joinCertIntervals (lo := 4324) (mid := 4332) (hi := 4344)
    (joinCertIntervals (lo := 4324) (mid := 4328) (hi := 4332)
      (adaptiveCover (k := 4) adProof4324 rfl)
      (adaptiveCover (k := 4) adProof4328 rfl))
    (joinCertIntervals (lo := 4332) (mid := 4336) (hi := 4344)
      (adaptiveCover (k := 4) adProof4332 rfl)
      (joinCertIntervals (lo := 4336) (mid := 4340) (hi := 4344)
        (adaptiveCover (k := 4) adProof4336 rfl)
        (adaptiveCover (k := 4) adProof4340 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4344 :
    ∀ n, 4344 ≤ n → n < 4384 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4344) (mid := 4364) (hi := 4384)
  (joinCertIntervals (lo := 4344) (mid := 4352) (hi := 4364)
    (joinCertIntervals (lo := 4344) (mid := 4348) (hi := 4352)
      (adaptiveCover (k := 4) adProof4344 rfl)
      (adaptiveCover (k := 4) adProof4348 rfl))
    (joinCertIntervals (lo := 4352) (mid := 4356) (hi := 4364)
      (adaptiveCover (k := 4) adProof4352 rfl)
      (joinCertIntervals (lo := 4356) (mid := 4360) (hi := 4364)
        (adaptiveCover (k := 4) adProof4356 rfl)
        (adaptiveCover (k := 4) adProof4360 rfl))))
  (joinCertIntervals (lo := 4364) (mid := 4372) (hi := 4384)
    (joinCertIntervals (lo := 4364) (mid := 4368) (hi := 4372)
      (adaptiveCover (k := 4) adProof4364 rfl)
      (adaptiveCover (k := 4) adProof4368 rfl))
    (joinCertIntervals (lo := 4372) (mid := 4376) (hi := 4384)
      (adaptiveCover (k := 4) adProof4372 rfl)
      (joinCertIntervals (lo := 4376) (mid := 4380) (hi := 4384)
        (adaptiveCover (k := 4) adProof4376 rfl)
        (adaptiveCover (k := 4) adProof4380 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4384 :
    ∀ n, 4384 ≤ n → n < 4424 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4384) (mid := 4404) (hi := 4424)
  (joinCertIntervals (lo := 4384) (mid := 4392) (hi := 4404)
    (joinCertIntervals (lo := 4384) (mid := 4388) (hi := 4392)
      (adaptiveCover (k := 4) adProof4384 rfl)
      (adaptiveCover (k := 4) adProof4388 rfl))
    (joinCertIntervals (lo := 4392) (mid := 4396) (hi := 4404)
      (adaptiveCover (k := 4) adProof4392 rfl)
      (joinCertIntervals (lo := 4396) (mid := 4400) (hi := 4404)
        (adaptiveCover (k := 4) adProof4396 rfl)
        (adaptiveCover (k := 4) adProof4400 rfl))))
  (joinCertIntervals (lo := 4404) (mid := 4412) (hi := 4424)
    (joinCertIntervals (lo := 4404) (mid := 4408) (hi := 4412)
      (adaptiveCover (k := 4) adProof4404 rfl)
      (adaptiveCover (k := 4) adProof4408 rfl))
    (joinCertIntervals (lo := 4412) (mid := 4416) (hi := 4424)
      (adaptiveCover (k := 4) adProof4412 rfl)
      (joinCertIntervals (lo := 4416) (mid := 4420) (hi := 4424)
        (adaptiveCover (k := 4) adProof4416 rfl)
        (adaptiveCover (k := 4) adProof4420 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4424 :
    ∀ n, 4424 ≤ n → n < 4464 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4424) (mid := 4444) (hi := 4464)
  (joinCertIntervals (lo := 4424) (mid := 4432) (hi := 4444)
    (joinCertIntervals (lo := 4424) (mid := 4428) (hi := 4432)
      (adaptiveCover (k := 4) adProof4424 rfl)
      (adaptiveCover (k := 4) adProof4428 rfl))
    (joinCertIntervals (lo := 4432) (mid := 4436) (hi := 4444)
      (adaptiveCover (k := 4) adProof4432 rfl)
      (joinCertIntervals (lo := 4436) (mid := 4440) (hi := 4444)
        (adaptiveCover (k := 4) adProof4436 rfl)
        (adaptiveCover (k := 4) adProof4440 rfl))))
  (joinCertIntervals (lo := 4444) (mid := 4452) (hi := 4464)
    (joinCertIntervals (lo := 4444) (mid := 4448) (hi := 4452)
      (adaptiveCover (k := 4) adProof4444 rfl)
      (adaptiveCover (k := 4) adProof4448 rfl))
    (joinCertIntervals (lo := 4452) (mid := 4456) (hi := 4464)
      (adaptiveCover (k := 4) adProof4452 rfl)
      (joinCertIntervals (lo := 4456) (mid := 4460) (hi := 4464)
        (adaptiveCover (k := 4) adProof4456 rfl)
        (adaptiveCover (k := 4) adProof4460 rfl))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem adInterval4464 :
    ∀ n, 4464 ≤ n → n < 4501 → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient :=
  joinCertIntervals (lo := 4464) (mid := 4484) (hi := 4501)
  (joinCertIntervals (lo := 4464) (mid := 4472) (hi := 4484)
    (joinCertIntervals (lo := 4464) (mid := 4468) (hi := 4472)
      (adaptiveCover (k := 4) adProof4464 rfl)
      (adaptiveCover (k := 4) adProof4468 rfl))
    (joinCertIntervals (lo := 4472) (mid := 4476) (hi := 4484)
      (adaptiveCover (k := 4) adProof4472 rfl)
      (joinCertIntervals (lo := 4476) (mid := 4480) (hi := 4484)
        (adaptiveCover (k := 4) adProof4476 rfl)
        (adaptiveCover (k := 4) adProof4480 rfl))))
  (joinCertIntervals (lo := 4484) (mid := 4492) (hi := 4501)
    (joinCertIntervals (lo := 4484) (mid := 4488) (hi := 4492)
      (adaptiveCover (k := 4) adProof4484 rfl)
      (adaptiveCover (k := 4) adProof4488 rfl))
    (joinCertIntervals (lo := 4492) (mid := 4496) (hi := 4501)
      (adaptiveCover (k := 4) adProof4492 rfl)
      (joinCertIntervals (lo := 4496) (mid := 4500) (hi := 4501)
        (adaptiveCover (k := 4) adProof4496 rfl)
        (adaptiveCover (k := 1) adProof4500 rfl))))
private def C0 : ℕ := 2630930347619099906662275559973987666064009268409370315890618435450715856125506267793892771233200427853673845983320019168007792283288761849125854452625199589746509630047367089365698563034638514205474530912849914249203005835498383007779566610664185689949444191266721909812821475752246477345928049282785895979461387331951164675881776886169198464773310683092962557719392314071574867497318773099353763281799753714638800358099591388031694099575861306991846694028393096776015582966476326087709785429034542413253446654454517564288588765266172641831463295914670006216723446991749655907994958429627203846310659412478943253014007045586882981395315470932572793309511207475640911645336556750702545363844741782243412690581260740865563438463699149825695574120657017188393083192116261730348434659547265197225708976070122067491909307831440389792032454363127443253030406593669324221998619106425039286011438132566488354691138654588510820902096392496069028089025922943819165913038616534579586376841057010912974534037795636447877438233101398068428194526214505020785938993307099721121830312894157882900626890100097942827967662890284684641312727316584499271718250438882226295726363287796364793228830941372812246287192846924952876373547633449325360275358143836674293688329182743263
private def R0a : ℕ := 95084394056265490538196833512179166850412204856687136817767653794286280131311061913575177912597373559580170438028700004964775963147254143448738621760623248515966878533816355939727168041622417052635159426262821448283470259294080373493841851938153981598580869381893765511317699643350249633521710075826325085055335570173896253965522114599993136428100186930252691277239554016036313829897689470767607040922475408679834533421384847787416560808768447642844164574986466297969689054203583104767124684299564404746592048230415977407906284766590069816555075862827951132266673279652642407240337671517930737410873208105696708528269417141963903713
private def R0b : ℕ := 27669423292136312423900149100327218218603352474556279934359255854880228578819422205618807440148101584028154173758296223663250824832119228047976751511183896191769446163156877527310178627099915503855269789527899744801572024309145754445942849978975077521314229745506871093021308956537198768705231103987558417478954726855154340703462457574302710922745999343496858763497197001939446585212942879071229185613682180444804190851056950066891341823650511836590687129542185450755510084527044267871006547297453953721297995393827848829076968456351515593393992175714659966809738167410094183113453961999211290623461230776707768405783123580351

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem cof0 : C0 = R0a * R0b := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem reg0 : C0.Coprime 210 := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_0 : (List.range 10).all (fun k => wheelBool C0 (0 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_1 : (List.range 10).all (fun k => wheelBool C0 (10 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_2 : (List.range 10).all (fun k => wheelBool C0 (20 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_3 : (List.range 10).all (fun k => wheelBool C0 (30 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_4 : (List.range 10).all (fun k => wheelBool C0 (40 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_5 : (List.range 10).all (fun k => wheelBool C0 (50 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_6 : (List.range 10).all (fun k => wheelBool C0 (60 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_7 : (List.range 10).all (fun k => wheelBool C0 (70 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_8 : (List.range 10).all (fun k => wheelBool C0 (80 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_9 : (List.range 10).all (fun k => wheelBool C0 (90 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_10 : (List.range 10).all (fun k => wheelBool C0 (100 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_11 : (List.range 10).all (fun k => wheelBool C0 (110 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_12 : (List.range 10).all (fun k => wheelBool C0 (120 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_13 : (List.range 10).all (fun k => wheelBool C0 (130 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_14 : (List.range 10).all (fun k => wheelBool C0 (140 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_15 : (List.range 10).all (fun k => wheelBool C0 (150 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_16 : (List.range 10).all (fun k => wheelBool C0 (160 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_17 : (List.range 10).all (fun k => wheelBool C0 (170 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_18 : (List.range 10).all (fun k => wheelBool C0 (180 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_19 : (List.range 10).all (fun k => wheelBool C0 (190 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0_20 : (List.range 10).all (fun k => wheelBool C0 (200 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem okWheel0 : wheelChecks C0 := by
  intro r hr
  have rh : r.val < 210 := r.isLt
  have hc : (0 ≤ r.val ∧ r.val < 10) ∨ (10 ≤ r.val ∧ r.val < 20) ∨ (20 ≤ r.val ∧ r.val < 30) ∨ (30 ≤ r.val ∧ r.val < 40) ∨ (40 ≤ r.val ∧ r.val < 50) ∨ (50 ≤ r.val ∧ r.val < 60) ∨ (60 ≤ r.val ∧ r.val < 70) ∨ (70 ≤ r.val ∧ r.val < 80) ∨ (80 ≤ r.val ∧ r.val < 90) ∨ (90 ≤ r.val ∧ r.val < 100) ∨ (100 ≤ r.val ∧ r.val < 110) ∨ (110 ≤ r.val ∧ r.val < 120) ∨ (120 ≤ r.val ∧ r.val < 130) ∨ (130 ≤ r.val ∧ r.val < 140) ∨ (140 ≤ r.val ∧ r.val < 150) ∨ (150 ≤ r.val ∧ r.val < 160) ∨ (160 ≤ r.val ∧ r.val < 170) ∨ (170 ≤ r.val ∧ r.val < 180) ∨ (180 ≤ r.val ∧ r.val < 190) ∨ (190 ≤ r.val ∧ r.val < 200) ∨ (200 ≤ r.val ∧ r.val < 210) := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20
  · have h := List.all_eq_true.mp wheel0_0 (r.val - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (r.val - 0) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_1 (r.val - 10) (List.mem_range.mpr (by omega))
    rw [show 10 + (r.val - 10) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_2 (r.val - 20) (List.mem_range.mpr (by omega))
    rw [show 20 + (r.val - 20) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_3 (r.val - 30) (List.mem_range.mpr (by omega))
    rw [show 30 + (r.val - 30) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_4 (r.val - 40) (List.mem_range.mpr (by omega))
    rw [show 40 + (r.val - 40) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_5 (r.val - 50) (List.mem_range.mpr (by omega))
    rw [show 50 + (r.val - 50) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_6 (r.val - 60) (List.mem_range.mpr (by omega))
    rw [show 60 + (r.val - 60) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_7 (r.val - 70) (List.mem_range.mpr (by omega))
    rw [show 70 + (r.val - 70) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_8 (r.val - 80) (List.mem_range.mpr (by omega))
    rw [show 80 + (r.val - 80) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_9 (r.val - 90) (List.mem_range.mpr (by omega))
    rw [show 90 + (r.val - 90) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_10 (r.val - 100) (List.mem_range.mpr (by omega))
    rw [show 100 + (r.val - 100) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_11 (r.val - 110) (List.mem_range.mpr (by omega))
    rw [show 110 + (r.val - 110) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_12 (r.val - 120) (List.mem_range.mpr (by omega))
    rw [show 120 + (r.val - 120) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_13 (r.val - 130) (List.mem_range.mpr (by omega))
    rw [show 130 + (r.val - 130) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_14 (r.val - 140) (List.mem_range.mpr (by omega))
    rw [show 140 + (r.val - 140) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_15 (r.val - 150) (List.mem_range.mpr (by omega))
    rw [show 150 + (r.val - 150) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_16 (r.val - 160) (List.mem_range.mpr (by omega))
    rw [show 160 + (r.val - 160) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_17 (r.val - 170) (List.mem_range.mpr (by omega))
    rw [show 170 + (r.val - 170) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_18 (r.val - 180) (List.mem_range.mpr (by omega))
    rw [show 180 + (r.val - 180) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_19 (r.val - 190) (List.mem_range.mpr (by omega))
    rw [show 190 + (r.val - 190) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel0_20 (r.val - 200) (List.mem_range.mpr (by omega))
    rw [show 200 + (r.val - 200) = r.val by omega] at h
    exact wheelBool_sound hr h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info0a : Info 2000001 149 (Nat.fib 3031) [13] := by
  apply info_of_wheel (K := R0a) (C := C0) (by decide) reg0 okWheel0
  · rw [cof0]; exact dvd_mul_right _ _
  · rw [← Nat.fastFib_eq]; decide +kernel
  · rw [← Nat.fastFib_eq]; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info0b : Info 2000001 149 (Nat.fib 3032) [3, 7, 757, 4547] := by
  apply info_of_wheel (K := R0b) (C := C0) (by decide) reg0 okWheel0
  · rw [cof0]; exact dvd_mul_left _ _
  · rw [← Nat.fastFib_eq]; decide +kernel
  · rw [← Nat.fastFib_eq]; decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem exception0 : ¬ (sizeC 2000001 3031 3032 ∧ sizeC 2000001 3032 3031) := by
  have test : failB 2000001 149 (Nat.fastFib 3031) (Nat.fastFib 3032) [13] [3, 7, 757, 4547]
      (if (3032 : ℕ) % 2 = 1 then 4 else 2) = true := by decide +kernel
  simp only [Nat.fastFib_eq] at test
  rintro ⟨ha, _⟩
  exact fail_dir (by decide) 3031 3032 [13] [3, 7, 757, 4547] info0a info0b test ha

private def C1 : ℕ := 991613423409319961453629867090459090966668286693163147009323690308649762087813622614960752072347288743521002124577086710359226173689702881213471732792183307376049478196654241078157689007398095322443936829112296460144305119379318994162453286311882003708367196099121976333625109888217109832092554350206904737752232257315426122758434103918381959785543967146149192444502016077442430771500915198066550601548825507455771738484318250331325005121208354493865119263172314497501150928307770929880722092085601081509083236551297241738826445655807053364748343496991889642947989687504569713420587237673055197052926376559795043985932626664970386395833027584629676975770227049910733129801509016636592057134515747368662860737352699177398309811428585250155195329757896510347322290213434912246268998994789555620991116495788663022710313709801437004568958025100783885170418278952453626914066023756357432056852788888482013019654336643800751444392645243027550493435212356929963304025711803266710890434060997137289353282634241798170048446470184845586185647370027744402124137298748589777140794765979952859382825025027459961574083579170266491509756810046370612817718625678485406337620571697878128828564096648607862646577376828921220119861133367434127261293327335832372600726831376107175308228592185628537898548868144068361053799651501608462410589240865125584796814024275609180840651166134465708246645585025478623895315953736992562935756503412702534054675241049080710470596568027416557107518170722899402427639661381667613342207464381662318040519776290480393461
private def R1a : ℕ := 105051700752543759601243387155195154357576952531978909347733028659190162519429810257184743434077723778087145618118318739294063658525634934414221853811349998425332650821950104613282061140039606344151579358518989351053389656267890477083286115104224952035750771823531695359596112089477823851085144360156283680291351245443880222090597347747901086333222267139172573500862525251075367181429948047178906047867751566690229012711015960375283169152357176248764432915588297395177309972171907912764340676420963741865128191877670012795739241336010116931147095176079544787422654671409746869876935575191905453660415088983564890801203054477762970779363404306366596119807582648539296358657411476650562621332410048775532493755132520497309779403647499585976272032440488782813876420429
private def R1b : ℕ := 9439289571761727788843479449401542560692296802575567622445358384352970338962770997816021202748954086212318045236881175835819413098198159097311207319439182492023290749495073156340679649064233996037451957041781296125071110996659274443348017489008550040276919744178662048008528936769189348448300902700946077810144373824400819335950347443368233530332829300904174894006872338343683164373716648413241286111508240318023895625596087970794912931872401829686170622444533565502210768101204296509792734015258339862034760086045425583349848644423754902541695496951879109662434040335572575050114975934257215078922869996563343519144946044049841493525634458332215036521731477951431777180926048865503242483791998542624101059654299028345473632450018989150467295196297647325997670475022409

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem cof1 : C1 = R1a * R1b := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem reg1 : C1.Coprime 210 := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_0 : (List.range 10).all (fun k => wheelBool C1 (0 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_1 : (List.range 10).all (fun k => wheelBool C1 (10 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_2 : (List.range 10).all (fun k => wheelBool C1 (20 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_3 : (List.range 10).all (fun k => wheelBool C1 (30 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_4 : (List.range 10).all (fun k => wheelBool C1 (40 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_5 : (List.range 10).all (fun k => wheelBool C1 (50 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_6 : (List.range 10).all (fun k => wheelBool C1 (60 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_7 : (List.range 10).all (fun k => wheelBool C1 (70 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_8 : (List.range 10).all (fun k => wheelBool C1 (80 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_9 : (List.range 10).all (fun k => wheelBool C1 (90 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_10 : (List.range 10).all (fun k => wheelBool C1 (100 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_11 : (List.range 10).all (fun k => wheelBool C1 (110 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_12 : (List.range 10).all (fun k => wheelBool C1 (120 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_13 : (List.range 10).all (fun k => wheelBool C1 (130 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_14 : (List.range 10).all (fun k => wheelBool C1 (140 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_15 : (List.range 10).all (fun k => wheelBool C1 (150 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_16 : (List.range 10).all (fun k => wheelBool C1 (160 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_17 : (List.range 10).all (fun k => wheelBool C1 (170 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_18 : (List.range 10).all (fun k => wheelBool C1 (180 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_19 : (List.range 10).all (fun k => wheelBool C1 (190 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1_20 : (List.range 10).all (fun k => wheelBool C1 (200 + k)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem okWheel1 : wheelChecks C1 := by
  intro r hr
  have rh : r.val < 210 := r.isLt
  have hc : (0 ≤ r.val ∧ r.val < 10) ∨ (10 ≤ r.val ∧ r.val < 20) ∨ (20 ≤ r.val ∧ r.val < 30) ∨ (30 ≤ r.val ∧ r.val < 40) ∨ (40 ≤ r.val ∧ r.val < 50) ∨ (50 ≤ r.val ∧ r.val < 60) ∨ (60 ≤ r.val ∧ r.val < 70) ∨ (70 ≤ r.val ∧ r.val < 80) ∨ (80 ≤ r.val ∧ r.val < 90) ∨ (90 ≤ r.val ∧ r.val < 100) ∨ (100 ≤ r.val ∧ r.val < 110) ∨ (110 ≤ r.val ∧ r.val < 120) ∨ (120 ≤ r.val ∧ r.val < 130) ∨ (130 ≤ r.val ∧ r.val < 140) ∨ (140 ≤ r.val ∧ r.val < 150) ∨ (150 ≤ r.val ∧ r.val < 160) ∨ (160 ≤ r.val ∧ r.val < 170) ∨ (170 ≤ r.val ∧ r.val < 180) ∨ (180 ≤ r.val ∧ r.val < 190) ∨ (190 ≤ r.val ∧ r.val < 200) ∨ (200 ≤ r.val ∧ r.val < 210) := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20
  · have h := List.all_eq_true.mp wheel1_0 (r.val - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (r.val - 0) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_1 (r.val - 10) (List.mem_range.mpr (by omega))
    rw [show 10 + (r.val - 10) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_2 (r.val - 20) (List.mem_range.mpr (by omega))
    rw [show 20 + (r.val - 20) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_3 (r.val - 30) (List.mem_range.mpr (by omega))
    rw [show 30 + (r.val - 30) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_4 (r.val - 40) (List.mem_range.mpr (by omega))
    rw [show 40 + (r.val - 40) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_5 (r.val - 50) (List.mem_range.mpr (by omega))
    rw [show 50 + (r.val - 50) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_6 (r.val - 60) (List.mem_range.mpr (by omega))
    rw [show 60 + (r.val - 60) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_7 (r.val - 70) (List.mem_range.mpr (by omega))
    rw [show 70 + (r.val - 70) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_8 (r.val - 80) (List.mem_range.mpr (by omega))
    rw [show 80 + (r.val - 80) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_9 (r.val - 90) (List.mem_range.mpr (by omega))
    rw [show 90 + (r.val - 90) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_10 (r.val - 100) (List.mem_range.mpr (by omega))
    rw [show 100 + (r.val - 100) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_11 (r.val - 110) (List.mem_range.mpr (by omega))
    rw [show 110 + (r.val - 110) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_12 (r.val - 120) (List.mem_range.mpr (by omega))
    rw [show 120 + (r.val - 120) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_13 (r.val - 130) (List.mem_range.mpr (by omega))
    rw [show 130 + (r.val - 130) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_14 (r.val - 140) (List.mem_range.mpr (by omega))
    rw [show 140 + (r.val - 140) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_15 (r.val - 150) (List.mem_range.mpr (by omega))
    rw [show 150 + (r.val - 150) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_16 (r.val - 160) (List.mem_range.mpr (by omega))
    rw [show 160 + (r.val - 160) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_17 (r.val - 170) (List.mem_range.mpr (by omega))
    rw [show 170 + (r.val - 170) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_18 (r.val - 180) (List.mem_range.mpr (by omega))
    rw [show 180 + (r.val - 180) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_19 (r.val - 190) (List.mem_range.mpr (by omega))
    rw [show 190 + (r.val - 190) = r.val by omega] at h
    exact wheelBool_sound hr h
  · have h := List.all_eq_true.mp wheel1_20 (r.val - 200) (List.mem_range.mpr (by omega))
    rw [show 200 + (r.val - 200) = r.val by omega] at h
    exact wheelBool_sound hr h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info1a : Info 2000001 149 (Nat.fib 3703) [13, 8693, 28657] := by
  apply info_of_wheel (K := R1a) (C := C1) (by decide) reg1 okWheel1
  · rw [cof1]; exact dvd_mul_right _ _
  · rw [← Nat.fastFib_eq]; decide +kernel
  · rw [← Nat.fastFib_eq]; decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem info1b : Info 2000001 149 (Nat.fib 3704) [3, 7, 2777] := by
  apply info_of_wheel (K := R1b) (C := C1) (by decide) reg1 okWheel1
  · rw [cof1]; exact dvd_mul_left _ _
  · rw [← Nat.fastFib_eq]; decide +kernel
  · rw [← Nat.fastFib_eq]; decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem exception1 : ¬ (sizeC 2000001 3703 3704 ∧ sizeC 2000001 3704 3703) := by
  have test : failB 2000001 149 (Nat.fastFib 3703) (Nat.fastFib 3704) [13, 8693, 28657] [3, 7, 2777]
      (if (3704 : ℕ) % 2 = 1 then 4 else 2) = true := by decide +kernel
  simp only [Nat.fastFib_eq] at test
  rintro ⟨ha, _⟩
  exact fail_dir (by decide) 3703 3704 [13, 8693, 28657] [3, 7, 2777] info1a info1b test ha

private def AdWindow (n : ℕ) : Prop :=
  sizeC 2000001 n (n + 1) → sizeC 2000001 (n + 1) n →
  (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

private theorem passAd {lo hi : ℕ}
    (h : ∀ n, lo ≤ n → n < hi → (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient) :
    ∀ n, lo ≤ n → n < hi → AdWindow n := by
  intro n hlo hhi _ _
  exact h n hlo hhi

private theorem keepHigh {n : ℕ}
    (h : ¬ (sizeC 2000001 n (n + 1) ∧ sizeC 2000001 (n + 1) n)) : AdWindow n := by
  intro h0 h1
  exact (h ⟨h0,h1⟩).elim

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem window :
    ∀ n : ℕ, 3030 < n → n ≤ 4500 →
      sizeC 99989 n (n + 1) → sizeC 99989 (n + 1) n →
      sizeC 2000001 n (n + 1) → sizeC 2000001 (n + 1) n →
      (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient := by
  intro n hlo hhi _ _
  exact (joinCertIntervals (lo := 3031) (mid := 3704) (hi := 4501)
  (joinCertIntervals (lo := 3031) (mid := 3352) (hi := 3704)
    (joinCertIntervals (lo := 3031) (mid := 3152) (hi := 3352)
      (joinCertIntervals (lo := 3031) (mid := 3072) (hi := 3152)
        (joinCertIntervals (lo := 3031) (mid := 3032) (hi := 3072)
          (singletonCertInterval (P := AdWindow) (keepHigh exception0))
          (passAd adInterval3032))
        (joinCertIntervals (lo := 3072) (mid := 3112) (hi := 3152)
          (passAd adInterval3072)
          (passAd adInterval3112)))
      (joinCertIntervals (lo := 3152) (mid := 3232) (hi := 3352)
        (joinCertIntervals (lo := 3152) (mid := 3192) (hi := 3232)
          (passAd adInterval3152)
          (passAd adInterval3192))
        (joinCertIntervals (lo := 3232) (mid := 3272) (hi := 3352)
          (passAd adInterval3232)
          (joinCertIntervals (lo := 3272) (mid := 3312) (hi := 3352)
            (passAd adInterval3272)
            (passAd adInterval3312)))))
    (joinCertIntervals (lo := 3352) (mid := 3552) (hi := 3704)
      (joinCertIntervals (lo := 3352) (mid := 3432) (hi := 3552)
        (joinCertIntervals (lo := 3352) (mid := 3392) (hi := 3432)
          (passAd adInterval3352)
          (passAd adInterval3392))
        (joinCertIntervals (lo := 3432) (mid := 3472) (hi := 3552)
          (passAd adInterval3432)
          (joinCertIntervals (lo := 3472) (mid := 3512) (hi := 3552)
            (passAd adInterval3472)
            (passAd adInterval3512))))
      (joinCertIntervals (lo := 3552) (mid := 3632) (hi := 3704)
        (joinCertIntervals (lo := 3552) (mid := 3592) (hi := 3632)
          (passAd adInterval3552)
          (passAd adInterval3592))
        (joinCertIntervals (lo := 3632) (mid := 3672) (hi := 3704)
          (passAd adInterval3632)
          (joinCertIntervals (lo := 3672) (mid := 3703) (hi := 3704)
            (passAd adInterval3672)
            (singletonCertInterval (P := AdWindow) (keepHigh exception1)))))))
  (joinCertIntervals (lo := 3704) (mid := 4104) (hi := 4501)
    (joinCertIntervals (lo := 3704) (mid := 3904) (hi := 4104)
      (joinCertIntervals (lo := 3704) (mid := 3784) (hi := 3904)
        (joinCertIntervals (lo := 3704) (mid := 3744) (hi := 3784)
          (passAd adInterval3704)
          (passAd adInterval3744))
        (joinCertIntervals (lo := 3784) (mid := 3824) (hi := 3904)
          (passAd adInterval3784)
          (joinCertIntervals (lo := 3824) (mid := 3864) (hi := 3904)
            (passAd adInterval3824)
            (passAd adInterval3864))))
      (joinCertIntervals (lo := 3904) (mid := 3984) (hi := 4104)
        (joinCertIntervals (lo := 3904) (mid := 3944) (hi := 3984)
          (passAd adInterval3904)
          (passAd adInterval3944))
        (joinCertIntervals (lo := 3984) (mid := 4024) (hi := 4104)
          (passAd adInterval3984)
          (joinCertIntervals (lo := 4024) (mid := 4064) (hi := 4104)
            (passAd adInterval4024)
            (passAd adInterval4064)))))
    (joinCertIntervals (lo := 4104) (mid := 4304) (hi := 4501)
      (joinCertIntervals (lo := 4104) (mid := 4184) (hi := 4304)
        (joinCertIntervals (lo := 4104) (mid := 4144) (hi := 4184)
          (passAd adInterval4104)
          (passAd adInterval4144))
        (joinCertIntervals (lo := 4184) (mid := 4224) (hi := 4304)
          (passAd adInterval4184)
          (joinCertIntervals (lo := 4224) (mid := 4264) (hi := 4304)
            (passAd adInterval4224)
            (passAd adInterval4264))))
      (joinCertIntervals (lo := 4304) (mid := 4384) (hi := 4501)
        (joinCertIntervals (lo := 4304) (mid := 4344) (hi := 4384)
          (passAd adInterval4304)
          (passAd adInterval4344))
        (joinCertIntervals (lo := 4384) (mid := 4424) (hi := 4501)
          (passAd adInterval4384)
          (joinCertIntervals (lo := 4424) (mid := 4464) (hi := 4501)
            (passAd adInterval4424)
            (passAd adInterval4464))))))) n (Nat.succ_le_of_lt hlo) (Nat.lt_succ_of_le hhi)
end OMA.P_FibAdjacent3031to4500

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_FibAdjacent3031to4500.window
