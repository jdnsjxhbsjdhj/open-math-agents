import OMAReductions.R_OeisA217317_conjecture_R1_H2_R1_H2_R1

/-
Proof of OeisA217317.conjecture.R1.H2.R1.H2.R1.H1:
For every n with 4*10^18 < n <= 4*10^18 + 1000:
1. Since 2^6179 < (4*10^18)^100 and 6179^2 > 3818 * 100^2, we have
   3818 < (Real.logb 2 n)^2 < d, so 3818 < d.
2. For each of the 1000 values n = 4*10^18 + k (1 <= k <= 1000), we exhibit an
   explicit 0 < e <= 3818 together with a recursive Pocklington primality certificate
   for p = n^2 + e (verified by `decide +kernel` in 10 chunks of 100).
   Hence e < d and (n^2 + e).Prime holds unconditionally for all n in the interval.
-/

namespace OMA.Proof_OeisA217317_R1_H2_R1_H2_R1_H1

private def BASE : ℕ := 4000000000000000000

private lemma two_pow_6179_lt_base_pow_100 : (2 : ℕ) ^ 6179 < BASE ^ 100 := by
  decide +kernel

private lemma lower_bound_d {n d : ℕ} (hn : BASE < n)
    (hd : (Real.logb 2 (n : ℝ)) ^ 2 < (d : ℝ)) : 3818 < d := by
  have hpow_nat : (2 : ℕ) ^ 6179 < n ^ 100 :=
    lt_of_lt_of_le two_pow_6179_lt_base_pow_100 (Nat.pow_le_pow_left (Nat.le_of_lt hn) 100)
  have hpow : ((2 : ℝ) ^ (6179 : ℕ)) < ((n : ℝ) ^ (100 : ℕ)) := by
    exact_mod_cast hpow_nat
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : (6179 : ℝ) / 100 < Real.logb 2 (n : ℝ) := by
    rw [Real.logb, div_lt_div_iff₀ (by norm_num) hlog2]
    push_cast at hlog
    linarith
  have hsq : (3818 : ℝ) < (Real.logb 2 (n : ℝ)) ^ 2 := by
    nlinarith
  have hd_real : (3818 : ℝ) < (d : ℝ) := lt_trans hsq hd
  exact_mod_cast hd_real

private def BOUND : ℕ := 2 ^ 130

private def powModAux (fuel b e m acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc % m
  | fuel' + 1 =>
    if e = 0 then acc % m
    else powModAux fuel' ((b * b) % m) (e / 2) m (if e % 2 = 1 then (acc * b) % m else acc)

private def powMod (b e m : ℕ) : ℕ := powModAux 130 (b % m) e m (1 % m)

private lemma powModAux_eq (fuel : ℕ) :
    ∀ b e m acc : ℕ, e < 2 ^ fuel → powModAux fuel b e m acc = (acc * b ^ e) % m := by
  induction fuel with
  | zero =>
    intro b e m acc he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ fuel' ih =>
    intro b e m acc he
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ fuel' := by
        have : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by rw [pow_succ, mul_comm]
        omega
      rw [ih ((b * b) % m) (e / 2) m _ hhalf]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1
        ring
      · simp only [hodd, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private lemma powMod_eq {b e m : ℕ} (he : e < BOUND) : powMod b e m = (b ^ e) % m := by
  unfold powMod
  rw [powModAux_eq 130 (b % m) e m (1 % m) he,
    Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

private def checkNoDiv (p d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > p then true
    else if p % d = 0 then false
    else checkNoDiv p (d + 1) fuel'

private lemma checkNoDiv_sound (p d fuel : ℕ) (h : checkNoDiv p d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ p → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel' ih =>
    intro k hk1 hk2 hsq hdvd
    unfold checkNoDiv at h
    by_cases hgt : d * d > p
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hmod : p % d = 0
      · simp [hmod] at h
      · simp only [hmod, ↓reduceIte] at h
        by_cases hkd : k = d
        · subst hkd
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h k (by omega) (by omega) hsq hdvd

private def isPrimeSmall (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 10000) && checkNoDiv p 2 100

private lemma prime_of_isPrimeSmall {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  unfold isPrimeSmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt⟩, hnd⟩ := h
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hmf_ge : 2 ≤ p.minFac := (Nat.minFac_prime hp1).two_le
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    simpa [sq] using this
  have hmf_lt : p.minFac < 2 + 100 := by nlinarith
  exact checkNoDiv_sound p 2 100 hnd p.minFac hmf_ge hmf_lt hmf_sq (Nat.minFac_dvd p)

private inductive Cert where
  | S (p : ℕ) : Cert
  | P (p a : ℕ) (fs : List (Cert × ℕ)) : Cert

private def Cert.val : Cert → ℕ
  | Cert.S p => p
  | Cert.P p _ _ => p

private def prodF : List (Cert × ℕ) → ℕ
  | [] => 1
  | (c, e) :: rest => c.val ^ e * prodF rest

private def strictDesc : List (Cert × ℕ) → Bool
  | [] => true
  | [_] => true
  | (c₁, _) :: (c₂, e₂) :: rest =>
    decide (c₂.val < c₁.val) && strictDesc ((c₂, e₂) :: rest)

private def checkCert : ℕ → Cert → Bool
  | 0, _ => false
  | _ + 1, Cert.S p => isPrimeSmall p
  | fuel' + 1, Cert.P p a fs =>
    let F := prodF fs
    decide (2 < p) &&
    decide (p < BOUND) &&
    decide (p < F * F) &&
    decide ((p - 1) % F = 0) &&
    strictDesc fs &&
    decide (powMod a (p - 1) p = 1) &&
    fs.all (fun x =>
      let q := x.1.val
      decide (1 < q) && decide ((p - 1) % q = 0) &&
      let z := powMod a ((p - 1) / q) p
      decide (0 < z) && decide (Nat.gcd (z - 1) p = 1) && checkCert fuel' x.1)

private lemma pow_dvd_of_dvd_not_dvd_div' {q e d N : ℕ} (hq : q.Prime) (hN : N ≠ 0)
    (hqN : q ∣ N) (hdN : d ∣ N) (hnd : ¬ d ∣ N / q) (hqe : q ^ e ∣ N) : q ^ e ∣ d := by
  have hd0 : d ≠ 0 := by
    intro h0; subst h0; exact hN (zero_dvd_iff.mp hdN)
  have hfactor : d.factorization q = N.factorization q := by
    have hle : d.factorization q ≤ N.factorization q :=
      (Nat.factorization_le_iff_dvd hd0 hN).mpr hdN q
    by_contra hne
    have hlt : d.factorization q < N.factorization q := lt_of_le_of_ne hle hne
    have hNq0 : N / q ≠ 0 := by
      intro h0
      have : N < q := (Nat.div_eq_zero_iff_lt hq.pos).mp h0
      have : q ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hqN
      omega
    apply hnd
    rw [← Nat.factorization_le_iff_dvd hd0 hNq0]
    intro ℓ
    rw [Nat.factorization_div hqN, Finsupp.tsub_apply, hq.factorization]
    by_cases hℓ : ℓ = q
    · subst hℓ
      simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_apply, if_neg (Ne.symm hℓ), tsub_zero]
      exact (Nat.factorization_le_iff_dvd hd0 hN).mpr hdN ℓ
  rw [hq.pow_dvd_iff_le_factorization hd0, hfactor]
  exact (hq.pow_dvd_iff_le_factorization hN).mp hqe

private lemma strictDesc_head_gt :
    ∀ (c : Cert) (e : ℕ) (rest : List (Cert × ℕ)),
      strictDesc ((c, e) :: rest) = true →
      ∀ x ∈ rest, x.1.val < c.val := by
  intro c e rest
  induction rest generalizing c e with
  | nil => intro _ x hx; simp at hx
  | cons y ys ih =>
    intro h x hx
    unfold strictDesc at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact lt_trans (ih y.1 y.2 h.2 x hmem) h.1

private lemma prodF_coprime_of_gt {q : ℕ} (hq : q.Prime) :
    ∀ (rest : List (Cert × ℕ)),
      (∀ x ∈ rest, x.1.val.Prime ∧ x.1.val < q) →
      Nat.Coprime q (prodF rest) := by
  intro rest
  induction rest with
  | nil => intro _; exact Nat.coprime_one_right q
  | cons y ys ih =>
    intro h
    unfold prodF
    have hy := h y List.mem_cons_self
    have hcop_y : Nat.Coprime q (y.1.val ^ y.2) :=
      ((Nat.coprime_primes hq hy.1).mpr (Nat.ne_of_gt hy.2)).pow_right y.2
    have hcop_ys : Nat.Coprime q (prodF ys) :=
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact hcop_y.mul_right hcop_ys

private lemma prodF_dvd_of_all_dvd :
    ∀ (fs : List (Cert × ℕ)) (d : ℕ),
      strictDesc fs = true →
      (∀ x ∈ fs, x.1.val.Prime ∧ x.1.val ^ x.2 ∣ d) →
      prodF fs ∣ d := by
  intro fs d
  induction fs with
  | nil => intro _ _; exact one_dvd d
  | cons y ys ih =>
    intro hsd hall
    unfold prodF
    have hy := hall y List.mem_cons_self
    have hgt := strictDesc_head_gt y.1 y.2 ys hsd
    have hsd_ys : strictDesc ys = true := by
      cases ys with
      | nil => rfl
      | cons z zs =>
        unfold strictDesc at hsd
        simp only [Bool.and_eq_true] at hsd
        exact hsd.2
    have hys_dvd : prodF ys ∣ d :=
      ih hsd_ys (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    have hcop : Nat.Coprime (y.1.val ^ y.2) (prodF ys) :=
      (prodF_coprime_of_gt hy.1 ys (fun x hx => ⟨(hall x (List.mem_cons_of_mem _ hx)).1, hgt x hx⟩)).pow_left y.2
    exact hcop.mul_dvd_of_dvd_of_dvd hy.2 hys_dvd

private lemma pow_dvd_prodF_of_mem :
    ∀ (fs : List (Cert × ℕ)) (x : Cert × ℕ), x ∈ fs → x.1.val ^ x.2 ∣ prodF fs := by
  intro fs x hx
  induction fs with
  | nil => simp at hx
  | cons y ys ih =>
    unfold prodF
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hmem) _

private lemma prime_of_checkCert (fuel : ℕ) :
    ∀ c : Cert, checkCert fuel c = true → c.val.Prime := by
  induction fuel with
  | zero =>
    intro c hc
    simp [checkCert] at hc
  | succ fuel' ih =>
    intro c hc
    cases c with
    | S p =>
      unfold checkCert at hc
      exact prime_of_isPrimeSmall hc
    | P p a fs =>
      unfold checkCert at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨hp2, hpB⟩, hFsq⟩, hFdvd⟩, hsd⟩, hpow1⟩, hall⟩ := hc
      have hpm1_lt : p - 1 < BOUND := by omega
      rw [powMod_eq hpm1_lt] at hpow1
      have hF_dvd_pm1 : prodF fs ∣ p - 1 := Nat.dvd_of_mod_eq_zero hFdvd
      by_contra hnp
      have hp1 : p ≠ 1 := by omega
      let r := p.minFac
      have hr_prime : r.Prime := Nat.minFac_prime hp1
      have hr_dvd : r ∣ p := Nat.minFac_dvd p
      have hr_sq : r * r ≤ p := by
        have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
        simpa [sq] using this
      have : Fact r.Prime := ⟨hr_prime⟩
      let u : ZMod r := (a : ZMod r)
      have hu_pow : u ^ (p - 1) = 1 := by
        have hmod : a ^ (p - 1) % r = 1 % r := by
          have h1 : (a ^ (p - 1) % p) % r = 1 % r := congrArg (· % r) hpow1
          rw [Nat.mod_mod_of_dvd _ hr_dvd] at h1
          exact h1
        have hcast : ((a ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
          (ZMod.natCast_eq_natCast_iff' _ _ r).mpr hmod
        simpa [u] using hcast
      have hu_ne : u ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at hu_pow
        exact zero_ne_one hu_pow
      have hord_pm1 : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
      have hord_rm1 : orderOf u ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu_ne)
      have hall_dvd : ∀ x ∈ fs, x.1.val.Prime ∧ x.1.val ^ x.2 ∣ orderOf u := by
        intro x hx
        have hx_chk := hall x hx
        obtain ⟨⟨_, hqdvd⟩, ⟨⟨hxpos, hgcd⟩, hc_sub⟩⟩ := hx_chk
        have hq_prime : x.1.val.Prime := ih x.1 hc_sub
        have hq_dvd_pm1 : x.1.val ∣ p - 1 := Nat.dvd_of_mod_eq_zero hqdvd
        have hqe_dvd_pm1 : x.1.val ^ x.2 ∣ p - 1 :=
          dvd_trans (pow_dvd_prodF_of_mem fs x hx) hF_dvd_pm1
        have hnot_dvd : ¬ orderOf u ∣ (p - 1) / x.1.val := by
          intro hdvd
          have hu_div : u ^ ((p - 1) / x.1.val) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
          set y := powMod a ((p - 1) / x.1.val) p
          have hdiv_lt : (p - 1) / x.1.val < BOUND :=
            lt_of_le_of_lt (Nat.div_le_self _ _) hpm1_lt
          have hy_eq : y = a ^ ((p - 1) / x.1.val) % p := powMod_eq hdiv_lt
          have hy_zmod : (y : ZMod r) = 1 := by
            have hmod : y % r = a ^ ((p - 1) / x.1.val) % r := by
              rw [hy_eq, Nat.mod_mod_of_dvd _ hr_dvd]
            have hcast : (y : ZMod r) = ((a ^ ((p - 1) / x.1.val) : ℕ) : ZMod r) :=
              (ZMod.natCast_eq_natCast_iff' _ _ r).mpr hmod
            rw [hcast]
            simpa [u] using hu_div
          have hr_dvd_ym1 : r ∣ y - 1 := by
            rw [← ZMod.natCast_eq_zero_iff]
            have hy1 : 1 ≤ y := Nat.succ_le_of_lt hxpos
            rw [Nat.cast_sub hy1, Nat.cast_one, hy_zmod, sub_self]
          have hr_dvd_1 : r ∣ 1 := by
            rw [← hgcd]
            exact Nat.dvd_gcd hr_dvd_ym1 hr_dvd
          exact hr_prime.not_dvd_one hr_dvd_1
        exact ⟨hq_prime, pow_dvd_of_dvd_not_dvd_div' hq_prime (by omega) hq_dvd_pm1
          hord_pm1 hnot_dvd hqe_dvd_pm1⟩
      have hF_dvd_ord : prodF fs ∣ orderOf u := prodF_dvd_of_all_dvd fs (orderOf u) hsd hall_dvd
      have hF_dvd_rm1 : prodF fs ∣ r - 1 := dvd_trans hF_dvd_ord hord_rm1
      have hr_pos : 0 < r - 1 := by have := hr_prime.two_le; omega
      have hF_le : prodF fs ≤ r - 1 := Nat.le_of_dvd hr_pos hF_dvd_rm1
      have hF_lt : prodF fs < r := by omega
      nlinarith

private abbrev Entry := ℕ × ℕ × List (Cert × ℕ)

private def checkChunkAux (start : ℕ) : List Entry → Bool
  | [] => true
  | (e, a, fs) :: rest =>
    decide (0 < e) && decide (e ≤ 3818) &&
    checkCert 12 (Cert.P ((BASE + start) ^ 2 + e) a fs) &&
    checkChunkAux (start + 1) rest

private lemma checkChunkAux_sound (start : ℕ) (xs : List Entry)
    (h : checkChunkAux start xs = true) :
    ∀ i : ℕ, i < xs.length →
      ∃ e : ℕ, 0 < e ∧ e ≤ 3818 ∧ ((BASE + start + i) ^ 2 + e).Prime := by
  induction xs generalizing start with
  | nil => intro i hi; simp at hi
  | cons x rest ih =>
    rcases x with ⟨e, a, fs⟩
    unfold checkChunkAux at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨he0, hele⟩, hcert⟩, hrest⟩ := h
    intro i hi
    cases i with
    | zero =>
      refine ⟨e, he0, hele, ?_⟩
      have hp := prime_of_checkCert 12 (Cert.P ((BASE + start) ^ 2 + e) a fs) hcert
      simpa [Cert.val] using hp
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hres := ih (start + 1) hrest i' hi'
      have heq : BASE + (start + 1) + i' = BASE + start + (i' + 1) := by omega
      rw [heq] at hres
      exact hres
private def chunk0 : List Entry := [
  (3568,2,[(Cert.P 3891050583657587550583657587548639 2 [(Cert.P 3184165780407191121590554490629 2 [(Cert.P 12666649785603415024637 2 [(Cert.P 4474961065633 5 [(Cert.P 964039 2 [(Cert.S 71,1),(Cert.S 31,1)],1),(Cert.S 2,5)],1)],1)],1)],1)]),
  (2717,2,[(Cert.P 100000000000000000100000000000000017 2 [(Cert.P 337583646530625909563333 2 [(Cert.P 8004649715840753 2 [(Cert.P 38483892864619 2 [(Cert.P 6413982144103 2 [(Cert.P 132416329 2 [(Cert.P 501577 2 [(Cert.P 20899 2 [(Cert.S 3,5)],1)],1)],1)],1)],1)],1)],1)],1)]),
  (1474,2,[(Cert.P 8000000000000000012000000000000000741 2 [(Cert.P 1238390092879256967801857585139319 2 [(Cert.P 337609723160027 2 [(Cert.P 336870629 2 [(Cert.S 787,1),(Cert.S 113,1)],1)],1),(Cert.S 193,1)],1)],1)]),
  (855,2,[(Cert.P 524418223533267782104228121927237 2 [(Cert.P 131104555883316945526057030481809 2 [(Cert.P 23768852067188509 2 [(Cert.P 1015123121 3 [(Cert.S 37,1),(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,4)],1)],1)],1)],1)]),
  (574,2,[(Cert.P 189280995491146090144279643 2 [(Cert.P 1086584535661 2 [(Cert.P 1393057097 2 [(Cert.P 271657 2 [(Cert.S 7,3),(Cert.S 3,2)],1)],1)],1),(Cert.S 73,1)],1)]),
  (2205,2,[(Cert.P 5555555555555555572222222222222223 2 [(Cert.P 369743471 2 [(Cert.P 36974347 2 [(Cert.P 6162391 2 [(Cert.S 23,1),(Cert.S 13,1),(Cert.S 3,2)],1)],1)],1),(Cert.P 31139 2 [(Cert.P 15569 2 [(Cert.S 139,1)],1)],1),(Cert.S 599,1),(Cert.S 97,1)],1)]),
  (1938,2,[(Cert.P 22408963585434173747899159663865549 2 [(Cert.P 20611320627114161887393019 2 [(Cert.P 1079072212105273 2 [(Cert.P 241386331 2 [(Cert.S 6091,1),(Cert.S 5,1)],1)],1)],1)],1)]),
  (533,2,[(Cert.P 307692307692307693538461538461538473 2 [(Cert.P 263381527281588841 2 [(Cert.P 813105611 2 [(Cert.S 4831,1),(Cert.S 5,1),(Cert.S 2,1)],1)],1),(Cert.S 163,1)],1)]),
  (1302,2,[(Cert.P 380952380952380954095238095238095271 2 [(Cert.P 67553252440002368045487658063 2 [(Cert.P 5134322952559 2 [(Cert.P 81749 2 [(Cert.S 107,1),(Cert.S 2,2)],1),(Cert.S 317,1)],1),(Cert.S 733,1)],1)],1)]),
  (1353,2,[(Cert.P 444444444444444446666666666666666707 2 [(Cert.P 448046290024314440521 2 [(Cert.P 3733719083535953671 2 [(Cert.P 1208323328005163 2 [(Cert.P 247505802541 2 [(Cert.P 4125096709 2 [(Cert.P 1277911 2 [(Cert.S 4733,1)],1)],1)],1)],1)],1)],1)],1)]),
  (46,2,[(Cert.P 438093214467374492941 2 [(Cert.P 7301553574456241549 2 [(Cert.P 182184617809 7 [(Cert.S 73,1),(Cert.S 47,1),(Cert.S 17,1),(Cert.S 2,4)],1)],1)],1)]),
  (2827,2,[(Cert.P 1600000000000000009600000000000000297 2 [(Cert.P 66666666666666667066666666666666679 2 [(Cert.P 104721333353653461485604251 2 [(Cert.P 1564037 2 [(Cert.P 391009 2 [(Cert.S 4073,1)],1)],1),(Cert.S 311,1),(Cert.S 283,1),(Cert.S 5,3)],1)],1)],1)]),
  (864,2,[(Cert.P 3110569871953391241257354553641 2 [(Cert.P 223272251151181 3 [(Cert.P 546881 2 [(Cert.S 1709,1)],1),(Cert.S 19,1),(Cert.S 11,1)],1),(Cert.S 311,1)],1)]),
  (1537,2,[(Cert.P 10178117048346056050890585241730281 2 [(Cert.P 52445056723 2 [(Cert.P 8740842787 2 [(Cert.P 234931 3 [(Cert.S 41,1),(Cert.S 5,1),(Cert.S 3,1)],1)],1)],1),(Cert.P 2187161 2 [(Cert.P 54679 2 [(Cert.S 701,1)],1)],1)],1)]),
  (1314,2,[(Cert.P 513511778676423394312857051158611 2 [(Cert.P 56686970851457 2 [(Cert.P 256437151 5 [(Cert.S 317,1),(Cert.S 5,2),(Cert.S 3,1)],1)],1),(Cert.S 163,1),(Cert.S 61,1)],1)]),
  (2235,2,[(Cert.P 533333333333333337600000000000000083 2 [(Cert.P 21989779062897372568612349 2 [(Cert.P 22956286445527 2 [(Cert.P 114899779 2 [(Cert.P 911903 2 [(Cert.P 12323 2 [(Cert.S 61,1),(Cert.S 2,1)],1)],1)],1)],1)],1)],1)]),
  (2294,2,[(Cert.P 58394160583941606335766423357664243 2 [(Cert.P 5461863482861729 2 [(Cert.P 494345699 2 [(Cert.P 47911 2 [(Cert.S 1597,1)],1)],1)],1),(Cert.S 107,1)],1)]),
  (1225,2,[(Cert.P 377202382975639529376253631 2 [(Cert.P 21145822805664251 2 [(Cert.P 147302989 2 [(Cert.P 1753607 2 [(Cert.P 12011 2 [(Cert.S 1201,1)],1)],1)],1)],1)],1)]),
  (3528,2,[(Cert.P 134246207544636865283930728956907 2 [(Cert.P 1058080491017418138503573 2 [(Cert.P 643994562991886857 2 [(Cert.P 5622076129 7 [(Cert.S 67,1),(Cert.S 41,1),(Cert.S 2,5)],1)],1)],1)],1)]),
  (559,2,[(Cert.P 14109347442680776155202821869488537 2 [(Cert.P 16167887342161 2 [(Cert.P 194138897 2 [(Cert.P 1733383 2 [(Cert.P 13757 2 [(Cert.S 181,1)],1)],1)],1)],1),(Cert.S 389,1),(Cert.S 53,1)],1)]),
  (1588,2,[(Cert.P 2108592514496573559304164470216131 2 [(Cert.P 46629450705317 2 [(Cert.P 34817533 2 [(Cert.P 13751 5 [(Cert.S 5,4)],1)],1)],1),(Cert.S 199,1),(Cert.S 7,3)],1)]),
  (123,2,[(Cert.P 646778235912361556148435605141887 2 [(Cert.P 2218232319503127624695399 2 [(Cert.P 11928853 2 [(Cert.S 71,1),(Cert.S 13,1),(Cert.S 3,2)],1),(Cert.P 10705367 2 [(Cert.P 17783 2 [(Cert.S 523,1)],1)],1)],1)],1)]),
  (388,2,[(Cert.P 82472526339663100678336529143729 2 [(Cert.P 5417913946931105630407009 2 [(Cert.P 729990150798547 2 [(Cert.P 1228939647809 2 [(Cert.P 113921 3 [(Cert.S 5,1),(Cert.S 2,8)],1),(Cert.S 73,1)],1)],1)],1)],1)]),
  (3013,2,[(Cert.P 307692307692307696000000000000000069 2 [(Cert.P 14223849908306056201 2 [(Cert.P 710186963 2 [(Cert.P 291299 2 [(Cert.P 20807 5 [(Cert.S 101,1),(Cert.S 2,1)],1)],1)],1),(Cert.S 5,2)],1)],1)]),
  (3606,2,[(Cert.P 4830524081672085971252343558949 2 [(Cert.P 4486414926251996429599 2 [(Cert.P 2969671853 2 [(Cert.P 15151387 2 [(Cert.S 41,1),(Cert.S 17,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1),(Cert.S 283,1)],1)],1)]),
  (2423,2,[(Cert.P 727272727272727282181818181818181959 2 [(Cert.P 1171673396534094915151547 2 [(Cert.P 243853152448583 2 [(Cert.P 180114569 2 [(Cert.P 34061 2 [(Cert.S 13,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (1584,2,[(Cert.P 291260340288193372836973286621 2 [(Cert.P 79572810763 2 [(Cert.P 635251 2 [(Cert.S 7,1),(Cert.S 5,3)],1)],1),(Cert.S 61,1),(Cert.S 19,2)],1)]),
  (675,2,[(Cert.P 6650041562759767341645885286783043 2 [(Cert.P 57594369106994125893002779 2 [(Cert.P 46116565075148137 2 [(Cert.P 1129873963 2 [(Cert.S 983,1),(Cert.S 7,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)],1)]),
  (520,2,[(Cert.P 66666666666666667633333333333333339 2 [(Cert.P 16636941219191630762562847 2 [(Cert.P 439224384053847372157 2 [(Cert.P 9206497 5 [(Cert.S 13,1),(Cert.S 3,2),(Cert.S 2,5)],1),(Cert.P 1805653 2 [(Cert.S 5573,1)],1)],1)],1)],1)]),
  (1081,2,[(Cert.P 3619909502262443493212669683257919 2 [(Cert.P 144809998034297684925541 2 [(Cert.P 302287 2 [(Cert.S 607,1)],1),(Cert.S 167,1),(Cert.S 59,1),(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)]),
  (472,2,[(Cert.P 321055167069885206885541746081 2 [(Cert.P 2006594794186782543034635913 2 [(Cert.P 13907058949829 2 [(Cert.S 677,1),(Cert.S 61,1),(Cert.S 53,1),(Cert.S 11,1)],1),(Cert.S 79,1)],1)],1)]),
  (49,2,[(Cert.P 292141396435874968156587788489629 2 [(Cert.P 327269588552728408398101 2 [(Cert.P 482627324218741201 2 [(Cert.P 44687715205439 2 [(Cert.P 476599 2 [(Cert.P 79433 2 [(Cert.S 9929,1)],1)],1),(Cert.S 383,1)],1)],1)],1)],1)]),
  (342,2,[(Cert.P 68972631687506115542387 2 [(Cert.P 42565557932683 2 [(Cert.P 7094259655447 2 [(Cert.P 15208003 2 [(Cert.S 773,1),(Cert.S 3,2)],1)],1)],1)],1)]),
  (1887,2,[(Cert.P 7072129533124528829094033686321 2 [(Cert.P 877113309891718280767117 2 [(Cert.P 59660218066434143 2 [(Cert.P 25847993069 2 [(Cert.P 208451557 2 [(Cert.P 643369 2 [(Cert.S 2437,1)],1)],1)],1)],1)],1)],1)]),
  (472,2,[(Cert.P 91124476034262804583561144523419 2 [(Cert.P 1897988652549040147 2 [(Cert.P 5968517775311447 2 [(Cert.P 5980478732777 2 [(Cert.P 747559841597 2 [(Cert.P 186889960399 2 [(Cert.P 500431 2 [(Cert.S 2383,1)],1)],1)],1)],1)],1)],1)],1)]),
  (1197,2,[(Cert.P 1333333333333333357333333333333333541 2 [(Cert.P 156868184396770115954807 5 [(Cert.S 251,1),(Cert.S 47,1),(Cert.S 41,4),(Cert.S 11,1),(Cert.S 2,1)],1)],1)]),
  (1110,2,[(Cert.P 1373862270307401708397733127253993 2 [(Cert.P 4130668670206648657 2 [(Cert.P 7255334077 5 [(Cert.S 163,1),(Cert.S 59,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1)],1)]),
  (3025,2,[(Cert.P 3341687552213868066833751044277361 19 [(Cert.P 594085421 3 [(Cert.S 331,1),(Cert.S 43,1),(Cert.S 5,1)],1),(Cert.S 61,1),(Cert.S 37,1),(Cert.S 13,1),(Cert.S 11,1),(Cert.S 3,3),(Cert.S 2,4)],1)]),
  (156,2,[(Cert.P 1333333333333333359333333333333333473 2 [(Cert.P 273486044051127281683 2 [(Cert.P 6146477840179 2 [(Cert.P 673512803 2 [(Cert.P 525361 13 [(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,4)],1)],1)],1)],1)],1)]),
  (757,2,[(Cert.P 2449479485609308071034905082669933 2 [(Cert.P 10961219 2 [(Cert.P 5480609 3 [(Cert.S 43,1),(Cert.S 7,1),(Cert.S 2,5)],1)],1),(Cert.P 320861 2 [(Cert.S 61,1),(Cert.S 5,1),(Cert.S 2,2)],1),(Cert.P 94777 2 [(Cert.S 359,1)],1)],1)]),
  (2020,2,[(Cert.P 223152022315202236094839609483961 2 [(Cert.P 3180284245075944700393853 2 [(Cert.P 182660973352789 2 [(Cert.P 1774973 2 [(Cert.S 79,1),(Cert.S 41,1)],1),(Cert.S 7,1),(Cert.S 2,2)],1)],1)],1)]),
  (1645,2,[(Cert.P 422119037568594352469396369776277 2 [(Cert.P 5568112032368596537 5 [(Cert.P 7119253 2 [(Cert.S 43,1),(Cert.S 3,4)],1),(Cert.S 53,1),(Cert.S 2,3)],1)],1)]),
  (1044,2,[(Cert.P 38939672712050856049764901726001 2 [(Cert.P 5055016634967723181349 2 [(Cert.P 4638808553 2 [(Cert.P 2020387 2 [(Cert.S 4057,1)],1)],1),(Cert.S 157,1)],1)],1)]),
  (505,2,[(Cert.P 1139601139601139626210826210826211 2 [(Cert.P 47050728563389 2 [(Cert.P 176573 2 [(Cert.S 4013,1)],1),(Cert.S 37,1),(Cert.S 11,1)],1),(Cert.P 18010607 2 [(Cert.P 11299 2 [(Cert.S 269,1)],1)],1)],1)]),
  (312,2,[(Cert.P 2946671145606808055314910745331 2 [(Cert.P 3645832430875874510120771 2 [(Cert.P 1189458189543313 2 [(Cert.P 635394332021 2 [(Cert.P 156501067 2 [(Cert.P 16091 2 [(Cert.S 1609,1)],1)],1)],1)],1)],1)],1)]),
  (1351,2,[(Cert.P 2120328650940895887622581500132521 2 [(Cert.P 1740954532807699015208117 2 [(Cert.P 2812053667 2 [(Cert.P 468675611 2 [(Cert.P 3605197 2 [(Cert.S 167,1),(Cert.S 7,1),(Cert.S 2,2)],1)],1)],1),(Cert.S 569,1)],1)],1)]),
  (1960,2,[(Cert.P 42325355003915096332507988910757 2 [(Cert.P 15817102729302031 2 [(Cert.P 40556673664877 2 [(Cert.P 459430351 11 [(Cert.S 179,1),(Cert.S 71,1),(Cert.S 5,2)],1)],1)],1)],1)]),
  (25,2,[(Cert.P 322945260778298086226384627805587 2 [(Cert.P 92276349299837556447091153 2 [(Cert.P 227457951722461 2 [(Cert.P 30820860667 2 [(Cert.P 570756679 2 [(Cert.P 1612307 2 [(Cert.P 806153 2 [(Cert.P 100769 3 [(Cert.S 47,1),(Cert.S 2,5)],1)],1)],1)],1)],1)],1)],1)],1)]),
  (100,2,[(Cert.P 80169357768285505089501572071 2 [(Cert.P 816769 13 [(Cert.S 3,2),(Cert.S 2,7)],1),(Cert.S 503,1),(Cert.S 347,1),(Cert.S 227,1),(Cert.S 157,1)],1)]),
  (557,2,[(Cert.P 4290133122830801547022004092787 2 [(Cert.P 10730888224771569161 2 [(Cert.P 2112379571805427 5 [(Cert.P 11027 2 [(Cert.S 149,1)],1),(Cert.S 71,1),(Cert.S 3,7)],1)],1)],1)]),
  (58,2,[(Cert.P 2229625197217316329468370955007 3 [(Cert.P 78888078977 3 [(Cert.P 74551 2 [(Cert.S 7,1),(Cert.S 5,2),(Cert.S 3,1)],1),(Cert.S 2,7)],1),(Cert.S 101,1),(Cert.S 11,1),(Cert.S 7,1),(Cert.S 3,1)],1)]),
  (3729,2,[(Cert.P 1165501165501165531468531468531469 2 [(Cert.P 22727272727272727 2 [(Cert.P 11363636363636363 2 [(Cert.P 58099 2 [(Cert.S 421,1)],1),(Cert.S 331,1),(Cert.S 79,1)],1)],1),(Cert.S 239,1)],1)]),
  (1724,2,[(Cert.P 363636363636363646000000000000000103 2 [(Cert.P 149232486728787831163033 2 [(Cert.P 61597051 2 [(Cert.P 21613 2 [(Cert.S 1801,1)],1)],1),(Cert.P 2751103 2 [(Cert.P 152839 2 [(Cert.S 1213,1)],1)],1)],1)],1)]),
  (505,2,[(Cert.P 6106870229007633752671755725190841 2 [(Cert.P 52445056723 2 [(Cert.P 8740842787 2 [(Cert.P 234931 3 [(Cert.S 41,1),(Cert.S 5,1),(Cert.S 3,1)],1)],1)],1),(Cert.S 821,1),(Cert.S 569,1),(Cert.S 457,1)],1)]),
  (3594,2,[(Cert.P 3496380119212550417970674957 2 [(Cert.P 5070421482578194943429 2 [(Cert.P 1267605370644548735857 2 [(Cert.P 168847176539 2 [(Cert.S 277,1),(Cert.S 239,1),(Cert.S 41,1)],1)],1)],1)],1)]),
  (3223,2,[(Cert.P 888888888888888913777777777777778131 2 [(Cert.P 4766533278897601791511 2 [(Cert.P 135914835440479093 2 [(Cert.P 191970106554349 2 [(Cert.P 220859 2 [(Cert.P 10039 2 [(Cert.S 239,1)],1)],1),(Cert.S 569,1)],1)],1)],1)],1)]),
  (1758,2,[(Cert.P 242424242424242431151515151515151591 2 [(Cert.P 119384606135247110533370401 2 [(Cert.P 58030277 2 [(Cert.S 61,1),(Cert.S 59,1),(Cert.S 29,1)],1),(Cert.P 481681 11 [(Cert.S 5,1),(Cert.S 3,3),(Cert.S 2,4)],1)],1)],1)]),
  (1375,2,[(Cert.P 8000000000000000232000000000000002369 2 [(Cert.P 125000000000000003625000000000000037 2 [(Cert.P 351649049268931 2 [(Cert.S 71,1),(Cert.S 41,1),(Cert.S 17,1),(Cert.S 7,2),(Cert.S 5,1),(Cert.S 3,1)],1),(Cert.P 126616169 2 [(Cert.P 27241 2 [(Cert.S 227,1)],1)],1)],1)],1)]),
  (598,2,[(Cert.P 1818237391367978085408377267 2 [(Cert.P 62402308054316625223 2 [(Cert.P 3466794891906479179 5 [(Cert.P 1380921499 2 [(Cert.P 6974351 2 [(Cert.P 139487 2 [(Cert.S 719,1)],1)],1)],1),(Cert.S 3,2)],1)],1)],1)]),
  (1339,2,[(Cert.P 2944423997055576091277143908722857 2 [(Cert.P 1000000000000000031 2 [(Cert.P 100000000000000003 2 [(Cert.P 594085421 3 [(Cert.S 331,1),(Cert.S 43,1),(Cert.S 5,1)],1)],1)],1)],1)]),
  (2088,2,[(Cert.P 478240076518412257532281205164993 2 [(Cert.P 191602594758979269844663944377 3 [(Cert.P 5090062767379 2 [(Cert.P 398470547 2 [(Cert.P 49697 2 [(Cert.S 1553,1)],1)],1)],1),(Cert.S 13,1),(Cert.S 2,3)],1)],1)]),
  (2227,2,[(Cert.P 533333333333333349866666666666666869 2 [(Cert.P 3369464352292795504824563321 2 [(Cert.P 12938404602737032409 2 [(Cert.P 159234392819 2 [(Cert.P 1502211253 2 [(Cert.S 3547,1),(Cert.S 29,1)],1)],1)],1)],1)],1)]),
  (468,2,[(Cert.P 4429678848283499585825027685492803 2 [(Cert.P 601227841197532560046421 2 [(Cert.P 1231569997127150969 2 [(Cert.P 82347580859 2 [(Cert.P 41173790429 3 [(Cert.P 29863 10 [(Cert.S 7,1),(Cert.S 3,3)],1),(Cert.S 31,1)],1)],1)],1)],1)],1)]),
  (681,2,[(Cert.P 51282051282051283692307692307692323 2 [(Cert.P 17073659951 2 [(Cert.P 701177 5 [(Cert.S 19,1),(Cert.S 7,1),(Cert.S 2,3)],1)],1),(Cert.P 6559153 2 [(Cert.P 136649 2 [(Cert.S 29,1),(Cert.S 19,1)],1)],1),(Cert.S 257,1)],1)]),
  (1688,2,[(Cert.P 179099131369212865138354078982717 2 [(Cert.P 38730497671985299 2 [(Cert.P 4510268639 2 [(Cert.P 27170293 2 [(Cert.P 2264191 12 [(Cert.S 71,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)],1)],1)]),
  (673,2,[(Cert.P 409561332167858315943188518931 2 [(Cert.P 771548955725671714001071 2 [(Cert.P 2172919164397 2 [(Cert.P 186247 2 [(Cert.S 3449,1)],1),(Cert.S 317,1)],1)],1)],1)]),
  (2808,2,[(Cert.P 126367166372989376249139439597 5 [(Cert.P 1660231 6 [(Cert.S 11,1),(Cert.S 5,1),(Cert.S 3,3)],1),(Cert.P 1225297 5 [(Cert.S 67,1),(Cert.S 3,2),(Cert.S 2,4)],1),(Cert.S 23,1),(Cert.S 7,1),(Cert.S 2,2)],1)]),
  (1205,2,[(Cert.P 156574157435315306533056718988531 2 [(Cert.P 1133870077706928376559839 2 [(Cert.P 563411669077 2 [(Cert.P 15650324141 3 [(Cert.S 139,1),(Cert.S 47,1),(Cert.S 11,1),(Cert.S 5,1)],1)],1),(Cert.S 3,1)],1)],1)]),
  (2158,2,[(Cert.P 2326257633032858469322477464379181 2 [(Cert.P 308998060103013614521 2 [(Cert.P 44930044253 2 [(Cert.P 1668773 2 [(Cert.S 107,1),(Cert.S 7,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (1347,2,[(Cert.P 5965697240865026308724832214765103 2 [(Cert.P 1298584510419030541733746672783 2 [(Cert.P 216430751736505090288957778797 2 [(Cert.P 65489074777433775679 2 [(Cert.P 3424762157 2 [(Cert.P 1387667 2 [(Cert.P 99119 2 [(Cert.P 49559 2 [(Cert.S 349,1)],1)],1)],1)],1),(Cert.S 617,1)],1)],1)],1)],1)]),
  (1106,2,[(Cert.P 8000000000000000284000000000000003073 2 [(Cert.P 238265881850620643427483302327 2 [(Cert.P 2448624769804746299585671 2 [(Cert.P 81620825660158209986189 2 [(Cert.P 15904291827778295009 2 [(Cert.P 4502621 2 [(Cert.S 17,2),(Cert.S 5,1),(Cert.S 2,2)],1),(Cert.S 911,1)],1)],1)],1)],1)],1)]),
  (283,2,[(Cert.P 34890363639625093657184409323 2 [(Cert.P 3658037705978726531472469 2 [(Cert.P 45709399 2 [(Cert.S 499,1),(Cert.S 7,1),(Cert.S 3,2)],1),(Cert.P 5140673 3 [(Cert.S 47,1),(Cert.S 2,6)],1)],1)],1)]),
  (508,2,[(Cert.P 3000750187546886831207801950487623 2 [(Cert.P 2472008056636194511 2 [(Cert.P 1041446247577 2 [(Cert.S 4801,1),(Cert.S 421,1)],1)],1)],1)]),
  (323,2,[(Cert.P 8000000000000000296000000000000002899 2 [(Cert.P 13307215589833459081 2 [(Cert.P 29743762963 2 [(Cert.P 343517 2 [(Cert.S 157,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (2104,2,[(Cert.P 142857142857142862500000000000000069 2 [(Cert.P 50129404244281601 3 [(Cert.P 254647 3 [(Cert.S 43,1),(Cert.S 7,1),(Cert.S 3,2)],1),(Cert.S 5,2),(Cert.S 2,8)],1),(Cert.S 541,1)],1)]),
  (1701,2,[(Cert.P 1701737346200169472618833382471 2 [(Cert.P 144234219824177409419629 2 [(Cert.P 12019518318681450784969 2 [(Cert.P 816987378920707639 2 [(Cert.P 3455281 2 [(Cert.S 4799,1)],1),(Cert.P 1462631 2 [(Cert.P 11251 7 [(Cert.S 5,4)],1)],1)],1)],1)],1)],1)]),
  (1522,2,[(Cert.P 867208672086720900596205962059621 2 [(Cert.P 154958861279384334265401199 2 [(Cert.P 13730184412491966530693 2 [(Cert.P 5473266334559 2 [(Cert.P 16114051 2 [(Cert.P 35809 2 [(Cert.S 373,1)],1)],1)],1)],1)],1)],1)]),
  (1045,2,[(Cert.P 64516129032258067032258064516129061 2 [(Cert.P 188286339426065778464639 2 [(Cert.P 6436192501 2 [(Cert.S 97,1),(Cert.S 5,4),(Cert.S 3,3)],1),(Cert.S 229,1)],1)],1)]),
  (2418,2,[(Cert.P 86983940589968580487327527155299 2 [(Cert.P 868818908586038815401481 2 [(Cert.P 73132904763134580421 2 [(Cert.P 58041987907249667 2 [(Cert.P 75761159387 2 [(Cert.P 3443689063 2 [(Cert.P 17392369 13 [(Cert.S 37,1),(Cert.S 7,1),(Cert.S 3,1),(Cert.S 2,4)],1)],1)],1)],1)],1)],1)],1)]),
  (2509,2,[(Cert.P 4343105320304017546145494028230187 2 [(Cert.P 44317401227592015776994837022757 2 [(Cert.P 5619097520343485440193 2 [(Cert.P 52577507449 2 [(Cert.P 3274633 2 [(Cert.P 45481 2 [(Cert.S 379,1)],1)],1)],1),(Cert.S 73,1)],1)],1)],1)]),
  (600,2,[(Cert.P 133333333333333338733333333333333393 2 [(Cert.P 878755699 2 [(Cert.S 37,1),(Cert.S 31,2)],1),(Cert.P 5031553 2 [(Cert.P 13103 2 [(Cert.S 6551,1)],1)],1),(Cert.S 163,1)],1)]),
  (2407,2,[(Cert.P 75368599557209480691506900937397 2 [(Cert.P 455150210425319053 2 [(Cert.P 471007 3 [(Cert.S 137,1),(Cert.S 3,2)],1),(Cert.S 83,1),(Cert.S 67,1)],1)],1)]),
  (1390,2,[(Cert.P 9657601800176975953778717784353 2 [(Cert.P 308844895408183619 2 [(Cert.P 31948339 2 [(Cert.P 313219 2 [(Cert.P 17401 11 [(Cert.S 5,2),(Cert.S 2,3)],1)],1)],1),(Cert.S 59,1)],1)],1)]),
  (2391,2,[(Cert.P 16313779229704129906624006133981 2 [(Cert.P 63726924255481379713 2 [(Cert.P 1545454419371 2 [(Cert.P 154545441937 2 [(Cert.P 19279621 10 [(Cert.S 5,1),(Cert.S 3,5),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (6,2,[(Cert.P 2946593001841620751381215469613261 2 [(Cert.P 2029934643500799975941377 2 [(Cert.P 25661592884061488369 2 [(Cert.P 4101780644771 2 [(Cert.S 569,1),(Cert.S 31,1),(Cert.S 19,1),(Cert.S 5,1),(Cert.S 2,1)],1)],1)],1)],1)]),
  (193,2,[(Cert.P 2310803004043905356441363373772387 3 [(Cert.P 1083994206562291 2 [(Cert.P 4521729473 2 [(Cert.P 5434771 3 [(Cert.S 43,1),(Cert.S 11,1),(Cert.S 5,1)],1)],1)],1),(Cert.S 31,1),(Cert.S 19,1)],1)]),
  (358,2,[(Cert.P 1142857142857142906857142857142857709 2 [(Cert.P 43574070373 2 [(Cert.S 859,1),(Cert.S 373,1)],1),(Cert.P 1563937 2 [(Cert.S 1481,1)],1),(Cert.S 11,2)],1)]),
  (249,2,[(Cert.P 20202020202020202909090909090909101 2 [(Cert.P 39993950882706905957 2 [(Cert.P 62515163599897 2 [(Cert.P 54078487 2 [(Cert.P 117053 2 [(Cert.S 2251,1)],1)],1)],1)],1)],1)]),
  (716,2,[(Cert.P 13840830449826990235294117647058831 2 [(Cert.P 103100510729 2 [(Cert.P 299710787 2 [(Cert.P 149855393 3 [(Cert.S 3583,1),(Cert.S 2,5)],1)],1)],1),(Cert.P 63574681 29 [(Cert.S 83,1),(Cert.S 13,1),(Cert.S 2,3)],1)],1)]),
  (633,2,[(Cert.P 169441267420680314313551065361969 2 [(Cert.P 41356388376791274789721 2 [(Cert.P 64693 2 [(Cert.S 599,1)],1),(Cert.S 229,1),(Cert.S 211,1),(Cert.S 71,1)],1)],1)]),
  (562,2,[(Cert.P 34934497816593888052401746724890849 2 [(Cert.P 1133062183003374048851 2 [(Cert.P 12122156202511 2 [(Cert.S 8297,1),(Cert.S 233,1),(Cert.S 197,1)],1)],1)],1)]),
  (3163,2,[(Cert.P 656652712796519770828203234014611 2 [(Cert.P 1684329435803909 2 [(Cert.P 11228563477 2 [(Cert.S 23,1),(Cert.S 13,2),(Cert.S 3,2),(Cert.S 2,2)],1)],1),(Cert.S 349,1)],1)]),
  (654,2,[(Cert.P 605097950230693621662506618258831 2 [(Cert.P 160838646562976501351 2 [(Cert.P 66416966350619 2 [(Cert.P 2554498705793 3 [(Cert.P 53777 2 [(Cert.S 3361,1)],1),(Cert.S 2,7)],1)],1)],1)],1)]),
  (453,2,[(Cert.P 519599690006824966349425075933 2 [(Cert.P 7303088964915400781 2 [(Cert.P 3164741507 2 [(Cert.P 14003281 11 [(Cert.S 5,1),(Cert.S 3,4),(Cert.S 2,4)],1)],1)],1)],1)]),
  (2494,2,[(Cert.P 30651340996168583831417624521072819 2 [(Cert.P 29960977105679844084674459 2 [(Cert.P 12410743982431 2 [(Cert.P 413691466081 7 [(Cert.S 89,1),(Cert.S 53,1),(Cert.S 5,1),(Cert.S 2,5)],1)],1)],1)],1)]),
  (895,2,[(Cert.P 5143851008355543228602383531961 2 [(Cert.P 1532443199663059851649 2 [(Cert.P 306979807624811669 2 [(Cert.P 76744951906202917 2 [(Cert.P 1693755559 2 [(Cert.P 371927 2 [(Cert.P 10939 2 [(Cert.S 1823,1)],1)],1)],1)],1)],1)],1)],1)]),
  (3388,2,[(Cert.P 25477707006369427987261146496815307 2 [(Cert.P 6990967179660922397 2 [(Cert.P 259547663201 3 [(Cert.S 17,2),(Cert.S 7,1),(Cert.S 5,2),(Cert.S 2,5)],1)],1)],1)]),
  (1115,2,[(Cert.P 103722335308379473246120136394871 2 [(Cert.P 43478971026762571 2 [(Cert.P 129698489 2 [(Cert.P 67271 2 [(Cert.S 31,2)],1)],1),(Cert.S 13,1)],1)],1)]),
  (3672,2,[(Cert.P 33393441528083885978093902357577 2 [(Cert.P 59734525828229053001 2 [(Cert.P 1012449590308967 2 [(Cert.P 3939569 2 [(Cert.P 246223 2 [(Cert.P 13679 2 [(Cert.S 977,1)],1)],1)],1),(Cert.S 131,1)],1)],1)],1)]),
  (1,2,[(Cert.S 569,2),(Cert.S 457,2),(Cert.S 41,2),(Cert.S 13,2),(Cert.S 5,4)])
]

private lemma chunk0_len : chunk0.length = 100 := by decide

private lemma chunk0_ok : checkChunkAux 1 chunk0 = true := by
  decide +kernel

private def chunk1 : List Entry := [
  (346,2,[(Cert.P 265789561114987222299744177547427 2 [(Cert.P 1848446910627784267 2 [(Cert.P 308074485104630711 2 [(Cert.P 525445183 2 [(Cert.P 267811 6 [(Cert.S 79,1),(Cert.S 5,1),(Cert.S 3,1)],1)],1),(Cert.S 47,1)],1)],1)],1)]),
  (669,2,[(Cert.P 83333333333333337583333333333333391 2 [(Cert.P 1213927713129652834397389531 2 [(Cert.P 397872860640461 2 [(Cert.P 8860123 2 [(Cert.S 277,1),(Cert.S 3,2),(Cert.S 2,1)],1),(Cert.S 5,1)],1)],1)],1)]),
  (1602,2,[(Cert.P 177777777777777786933333333333333469 2 [(Cert.P 1198264672004102103263 2 [(Cert.P 5816818796136417977 2 [(Cert.P 22998820441 2 [(Cert.P 4674557 2 [(Cert.P 1168639 2 [(Cert.S 61,1),(Cert.S 31,1)],1)],1)],1)],1)],1)],1)]),
  (505,2,[(Cert.P 33849538800033851298976051451299 2 [(Cert.P 141789940840213931 2 [(Cert.P 402331169 2 [(Cert.S 227,1),(Cert.S 97,1)],1)],1)],1)]),
  (948,2,[(Cert.P 110567487630262327169195897946209 2 [(Cert.P 69316789143693657071385877 2 [(Cert.P 124574588524829190967 2 [(Cert.P 3530425339364881 2 [(Cert.P 628126973 2 [(Cert.P 30181 2 [(Cert.S 503,1)],1)],1)],1)],1)],1)],1)]),
  (327,2,[(Cert.P 705280789914484741602750595080667 2 [(Cert.P 10686677063 2 [(Cert.P 5343338531 2 [(Cert.P 13032533 2 [(Cert.P 33589 2 [(Cert.S 311,1)],1)],1)],1)],1),(Cert.P 7717013 2 [(Cert.S 89,1),(Cert.S 53,1)],1)],1)]),
  (2248,2,[(Cert.P 13921372090433233844247689052233 2 [(Cert.P 33127547299634116253 2 [(Cert.P 819305737 2 [(Cert.P 46957 5 [(Cert.S 13,1),(Cert.S 7,1),(Cert.S 2,2)],1)],1),(Cert.S 269,1)],1)],1)]),
  (589,2,[(Cert.P 81632653061224494204081632653061287 2 [(Cert.P 164388281713801 2 [(Cert.P 129023 2 [(Cert.S 2081,1)],1),(Cert.S 733,1)],1),(Cert.P 9901009 11 [(Cert.S 13,1),(Cert.S 3,3),(Cert.S 2,4)],1)],1)]),
  (1332,2,[(Cert.P 57971014492753626347826086956521787 2 [(Cert.P 19070755142879671907109937001 2 [(Cert.P 34352618029556611 2 [(Cert.P 36493 2 [(Cert.S 3041,1)],1),(Cert.S 443,1),(Cert.S 7,2)],1)],1)],1)]),
  (443,2,[(Cert.P 11566058822083655048078660766049 2 [(Cert.P 1091114567209490577565027 2 [(Cert.P 45441983 2 [(Cert.P 40357 5 [(Cert.S 19,1),(Cert.S 3,2),(Cert.S 2,2)],1)],1),(Cert.P 2536217 2 [(Cert.S 4013,1)],1)],1)],1)]),
  (2718,2,[(Cert.P 2666666666666666814666666666666669173 2 [(Cert.P 469619191454688127 2 [(Cert.P 36046255177 2 [(Cert.P 911917 2 [(Cert.S 73,1),(Cert.S 3,2),(Cert.S 2,2)],1)],1)],1),(Cert.S 173,1)],1)]),
  (1149,2,[(Cert.P 1333333333333333408000000000000001141 2 [(Cert.P 23308184911613089 2 [(Cert.P 11224335113 2 [(Cert.S 6637,1),(Cert.S 59,1)],1)],1),(Cert.S 83,1)],1)]),
  (3764,2,[(Cert.P 11331444759206799507082152974504261 2 [(Cert.P 125890023437504804717651 2 [(Cert.P 42944677597 2 [(Cert.P 1192907711 2 [(Cert.S 421,1),(Cert.S 41,1),(Cert.S 5,1)],1)],1),(Cert.S 131,1)],1)],1)]),
  (505,2,[(Cert.P 450704225352112701746478873239437 2 [(Cert.P 18155137058054312642563 2 [(Cert.P 1130093043329 2 [(Cert.P 3853711 2 [(Cert.S 2039,1)],1)],1)],1)],1)]),
  (834,2,[(Cert.P 18140589569160998775510204081632669 3 [(Cert.P 31746031746031747 2 [(Cert.P 333667 2 [(Cert.S 37,1),(Cert.S 3,3)],1),(Cert.S 37,1),(Cert.S 19,1)],1),(Cert.S 7,1)],1)]),
  (721,2,[(Cert.P 377928949357520808012093726379441 2 [(Cert.P 22278185023 2 [(Cert.P 3713030837 2 [(Cert.P 928257709 2 [(Cert.S 191,1),(Cert.S 47,1),(Cert.S 7,1)],1)],1)],1),(Cert.P 1230349 2 [(Cert.S 97,1),(Cert.S 7,1),(Cert.S 2,2)],1)],1)]),
  (3070,2,[(Cert.P 103896103896103902181818181818181927 2 [(Cert.P 3017609381001612671559797227 2 [(Cert.P 654817957658653910507 2 [(Cert.P 1779851259992101 2 [(Cert.P 5932837533307 2 [(Cert.P 6306283 2 [(Cert.S 4027,1)],1)],1)],1)],1)],1)],1)]),
  (609,2,[(Cert.P 18264840182648402904109589041095907 2 [(Cert.P 2021995890985849 2 [(Cert.P 5379594457 5 [(Cert.S 191,1),(Cert.S 71,1),(Cert.S 2,3)],1)],1),(Cert.S 17,1),(Cert.S 7,1)],1)]),
  (2158,2,[(Cert.P 314944994266229557501102012219 2 [(Cert.P 13251914258446080850841623 2 [(Cert.P 736217458802560047268979 2 [(Cert.P 789125143150208957 3 [(Cert.P 1064407 2 [(Cert.P 25343 2 [(Cert.P 12671 2 [(Cert.S 181,1)],1)],1)],1),(Cert.S 71,1),(Cert.S 13,1)],1)],1)],1)],1)]),
  (3343,2,[(Cert.P 19370460048426151283292978208232467 2 [(Cert.P 160330660753611623364866639 2 [(Cert.P 444730744176097 5 [(Cert.S 229,1),(Cert.S 89,1),(Cert.S 29,1),(Cert.S 7,1),(Cert.S 2,5)],1)],1)],1)]),
  (1512,2,[(Cert.P 5966177738401005065284899902453 2 [(Cert.P 3427830621872687 2 [(Cert.P 4670068967129 2 [(Cert.P 19962337 2 [(Cert.P 207941 2 [(Cert.S 37,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (1457,2,[(Cert.P 44417300538559771739492532341347 2 [(Cert.P 637291184553932515067 2 [(Cert.P 233497493057 3 [(Cert.S 3967,1),(Cert.S 103,1),(Cert.S 2,6)],1)],1)],1)]),
  (1134,2,[(Cert.P 126984126984126991936507936507936637 2 [(Cert.P 11385676121497210961930859013 2 [(Cert.P 4279337630431 2 [(Cert.P 596839279 2 [(Cert.P 94109 2 [(Cert.S 3361,1)],1)],1)],1),(Cert.S 37,1)],1)],1)]),
  (1005,2,[(Cert.P 4232804232804233066666666666666671 2 [(Cert.P 1946295706241476460187451 2 [(Cert.P 5138920294127 2 [(Cert.P 2698103 2 [(Cert.S 4229,1)],1)],1)],1)],1)]),
  (1142,2,[(Cert.P 119402985074626873134328358208955349 2 [(Cert.P 110150355234895639422812138569147 2 [(Cert.P 3626994324715559653 2 [(Cert.P 26936083 2 [(Cert.P 65063 2 [(Cert.P 32531 2 [(Cert.S 3253,1)],1)],1)],1),(Cert.S 257,1)],1)],1)],1)]),
  (795,2,[(Cert.P 1661474558670820457736240913811009 3 [(Cert.P 18362501 2 [(Cert.S 5,5),(Cert.S 2,2)],1),(Cert.P 14541739 2 [(Cert.S 7793,1)],1),(Cert.S 97,1),(Cert.S 2,6)],1)]),
  (432,2,[(Cert.P 2298850574712643824137931034482761 2 [(Cert.P 82527182091879568861 2 [(Cert.P 228883 2 [(Cert.S 1031,1)],1),(Cert.S 5741,1),(Cert.S 23,1)],1)],1)]),
  (2437,2,[(Cert.P 266666666666666683733333333333333647 2 [(Cert.P 1635787954357579806481 2 [(Cert.P 118755031 2 [(Cert.P 232853 2 [(Cert.S 2531,1)],1)],1),(Cert.S 677,1)],1)],1)]),
  (2260,2,[(Cert.P 160000000000000010320000000000000189 2 [(Cert.P 15583655651 2 [(Cert.P 2454119 13 [(Cert.S 1181,1),(Cert.S 2,1)],1)],1),(Cert.S 953,1),(Cert.S 881,1),(Cert.S 233,1)],1)]),
  (723,2,[(Cert.P 126196898711214180114523685580427 2 [(Cert.P 37625249361309289 2 [(Cert.P 4490371 2 [(Cert.P 16631 2 [(Cert.S 1663,1)],1)],1),(Cert.S 73,1)],1)],1)]),
  (3178,2,[(Cert.P 46298707687321680666238403620559 2 [(Cert.P 87129136077332516059747 2 [(Cert.P 672395412593591 2 [(Cert.P 143367891811 3 [(Cert.S 1009,1),(Cert.S 13,1),(Cert.S 11,2)],1)],1)],1)],1)]),
  (1987,2,[(Cert.P 1093643198906356873274094326725907 2 [(Cert.P 3189605308719044480975833 2 [(Cert.P 3708463911505618589 2 [(Cert.P 15794408386453 2 [(Cert.P 3019453 2 [(Cert.P 251621 2 [(Cert.S 547,1)],1)],1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (1164,2,[(Cert.P 121212121212121220181818181818181961 2 [(Cert.P 1010101010101010168181818181818183 2 [(Cert.P 922489392730131601 2 [(Cert.P 57071753 2 [(Cert.P 7133969 3 [(Cert.S 31,1),(Cert.S 19,1),(Cert.S 2,4)],1)],1),(Cert.S 241,1)],1)],1)],1)]),
  (553,2,[(Cert.P 5563939415382058100049142243 2 [(Cert.P 151295166479720231 2 [(Cert.P 6981779717569 2 [(Cert.P 10440263 2 [(Cert.P 745733 2 [(Cert.P 14341 2 [(Cert.S 239,1)],1)],1)],1)],1)],1)],1)]),
  (3088,2,[(Cert.P 371471025260029742756315007429421 2 [(Cert.P 9711345960700955669471 2 [(Cert.P 61106867395151 2 [(Cert.P 222895741 2 [(Cert.S 53,1),(Cert.S 29,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (1461,2,[(Cert.P 56696574109509436747884509078539 2 [(Cert.P 410844739923981425709308036801 2 [(Cert.P 51726502549680416609 3 [(Cert.P 2685971 2 [(Cert.P 38371 2 [(Cert.S 1279,1)],1)],1),(Cert.S 97,1),(Cert.S 2,5)],1)],1)],1)]),
  (310,2,[(Cert.P 7428040854224698744661095636026007 2 [(Cert.P 172564393002155062440904237 2 [(Cert.P 483519924801214547933 2 [(Cert.P 138739 2 [(Cert.S 1217,1)],1),(Cert.S 839,1),(Cert.S 421,1)],1)],1)],1)]),
  (3273,2,[(Cert.P 21164021164021165481481481481481511 2 [(Cert.P 705467372134038849382716049382717 2 [(Cert.P 592951213 2 [(Cert.P 784327 2 [(Cert.S 3533,1)],1)],1),(Cert.P 333667 2 [(Cert.S 37,1),(Cert.S 3,3)],1),(Cert.S 37,1),(Cert.S 19,1)],1)],1)]),
  (966,2,[(Cert.P 26402640264026404475247524752475281 2 [(Cert.P 178772896346686093 5 [(Cert.P 2967509 2 [(Cert.P 741877 2 [(Cert.S 211,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1),(Cert.S 3,5)],1)],1)]),
  (1423,2,[(Cert.P 47379611368737751245195411284639 2 [(Cert.P 422437260403 2 [(Cert.P 20747 3 [(Cert.S 23,1),(Cert.S 11,1)],1),(Cert.S 239,1)],1),(Cert.S 827,1),(Cert.S 71,1)],1)]),
  (1038,2,[(Cert.P 59639627550525951170054943006881 2 [(Cert.P 4490935809527556564010161371 2 [(Cert.P 1124299539490629843059 2 [(Cert.P 93311542091 2 [(Cert.S 739,1),(Cert.S 37,1),(Cert.S 13,1)],1)],1)],1)],1)]),
  (2577,2,[(Cert.P 24242424242424244145454545454545489 2 [(Cert.P 1116831994221393259 2 [(Cert.P 289484705604301 2 [(Cert.P 964949018681 2 [(Cert.P 10384729 17 [(Cert.S 167,1),(Cert.S 3,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (1328,2,[(Cert.P 1000000000000000071500000000000001361 2 [(Cert.P 50200803212851409211847389558233 2 [(Cert.P 16939632170496157670982061 2 [(Cert.P 45750640551223890431 2 [(Cert.P 30982926839 2 [(Cert.P 20040703 2 [(Cert.P 303647 2 [(Cert.S 23,2),(Cert.S 7,1)],1)],1)],1)],1)],1)],1)],1)]),
  (721,2,[(Cert.P 328512388949060208988169329 2 [(Cert.P 64945121318089 2 [(Cert.P 1795651441 7 [(Cert.S 31,1),(Cert.S 11,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,4)],1)],1)],1)]),
  (1428,2,[(Cert.P 12734571483245492933501917411 2 [(Cert.P 35082649641891407 2 [(Cert.P 544257391 2 [(Cert.S 599,1),(Cert.S 31,1),(Cert.S 5,1)],1)],1)],1)]),
  (1423,2,[(Cert.P 560106420219841810824056570748443 2 [(Cert.P 514899292166231056523413879 2 [(Cert.P 30947186691082525334981 2 [(Cert.P 14461302192094638007 2 [(Cert.P 187027006441823 2 [(Cert.P 909567101 2 [(Cert.S 457,1),(Cert.S 13,1),(Cert.S 5,2)],1)],1)],1)],1)],1)],1)]),
  (204,2,[(Cert.P 121368940917326490249022062173 2 [(Cert.P 312806548755996108889232119 2 [(Cert.P 21540685462726531 2 [(Cert.P 660554598673 2 [(Cert.P 1529061571 3 [(Cert.S 647,1),(Cert.S 5,1),(Cert.S 3,3)],1)],1)],1)],1)],1)]),
  (3597,2,[(Cert.P 10666666666666667456000000000000017 5 [(Cert.P 30007012555207 5 [(Cert.P 2272993 2 [(Cert.P 23677 2 [(Cert.S 1973,1)],1)],1),(Cert.S 3,4)],1),(Cert.S 769,1),(Cert.S 2,4)],1)]),
  (1130,2,[(Cert.P 1600000000000000119200000000000002333 2 [(Cert.P 836409633655057644359 2 [(Cert.P 38018619711593529289 2 [(Cert.P 32328758258157763 2 [(Cert.P 26029596021061 2 [(Cert.P 433826600351 2 [(Cert.S 9109,1),(Cert.S 13,1),(Cert.S 5,2)],1)],1)],1)],1)],1)],1)]),
  (2829,2,[(Cert.P 4634498234392890741810717647 2 [(Cert.P 226132673321667043277 2 [(Cert.P 754389147578921 2 [(Cert.S 9649,1),(Cert.S 439,1),(Cert.S 73,1)],1)],1)],1)]),
  (616,2,[(Cert.P 25974025974025975987012987012987051 2 [(Cert.P 19909163 2 [(Cert.P 109391 2 [(Cert.P 10939 2 [(Cert.S 1823,1)],1)],1)],1),(Cert.P 152123 2 [(Cert.S 3307,1)],1),(Cert.S 239,1),(Cert.S 59,1),(Cert.S 53,1)],1)]),
  (349,2,[(Cert.P 121212121212121221333333333333333511 2 [(Cert.P 1166735212360392928417877883659 2 [(Cert.P 583367606180196464208938941829 2 [(Cert.P 10496947673 2 [(Cert.P 9577507 2 [(Cert.P 1596251 2 [(Cert.S 1277,1)],1)],1)],1),(Cert.P 10888643 2 [(Cert.P 5444321 2 [(Cert.S 4861,1)],1)],1)],1)],1)],1)]),
  (384,2,[(Cert.P 344508856116909795695913056989 2 [(Cert.P 26557882833557646908411429 2 [(Cert.P 657764283899570381 2 [(Cert.P 2529862630382963 2 [(Cert.P 257047615361 3 [(Cert.S 43,1),(Cert.S 31,1),(Cert.S 5,1),(Cert.S 2,7)],1)],1)],1)],1)],1)]),
  (795,2,[(Cert.P 19753086419753087940740740740740771 2 [(Cert.P 24691358024691359 2 [(Cert.P 333667 2 [(Cert.S 37,1),(Cert.S 3,3)],1),(Cert.S 37,1),(Cert.S 19,1)],1),(Cert.S 53,1)],1)]),
  (884,2,[(Cert.P 4000000000000000310000000000000006227 2 [(Cert.P 41166501393455200482817194943 2 [(Cert.P 46228523516578988267 2 [(Cert.P 3048111019 2 [(Cert.P 7362587 2 [(Cert.P 47809 7 [(Cert.S 3,2),(Cert.S 2,6)],1)],1)],1),(Cert.S 383,1)],1)],1)],1)]),
  (1857,2,[(Cert.P 1599864331504688527212892346729 2 [(Cert.P 8694914845134176778330936667 2 [(Cert.P 11373854953718969 2 [(Cert.P 69138919 2 [(Cert.S 131,1),(Cert.S 109,1)],1),(Cert.S 397,1)],1)],1)],1)]),
  (454,2,[(Cert.P 119120296609538567101952083860689 2 [(Cert.P 310552517820798414013 2 [(Cert.P 5908740451 2 [(Cert.S 97,1),(Cert.S 73,1),(Cert.S 5,2)],1),(Cert.S 89,1)],1)],1)]),
  (989,2,[(Cert.P 853503032496274526689893329191 2 [(Cert.P 198268764613 2 [(Cert.P 16522397051 2 [(Cert.S 911,1),(Cert.S 31,1),(Cert.S 5,2)],1)],1),(Cert.S 239,1),(Cert.S 61,1)],1)]),
  (420,2,[(Cert.P 4102564102564102890256410256410263 2 [(Cert.P 4981481343107 2 [(Cert.P 2490740671553 3 [(Cert.S 4937,1),(Cert.S 43,1),(Cert.S 2,6)],1)],1),(Cert.S 821,1),(Cert.S 569,1)],1)]),
  (3361,2,[(Cert.P 33146673157960875655141799 2 [(Cert.P 41330016406435007051299 2 [(Cert.P 9917928020701 2 [(Cert.P 224896327 2 [(Cert.P 98899 2 [(Cert.S 53,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)],1)],1)]),
  (2008,2,[(Cert.P 31746031746031748587301587301587357 2 [(Cert.P 9643002500367888891407699 2 [(Cert.P 112127936050789405714043 2 [(Cert.P 942931861 2 [(Cert.S 17,2),(Cert.S 13,1),(Cert.S 5,1),(Cert.S 2,2)],1),(Cert.P 106973929 7 [(Cert.S 17,2),(Cert.S 3,2),(Cert.S 2,3)],1)],1)],1)],1)]),
  (145,2,[(Cert.P 4000000000000000324000000000000006597 2 [(Cert.P 15457311260126798071 2 [(Cert.P 8749471373 2 [(Cert.P 685051 2 [(Cert.S 4567,1)],1)],1)],1)],1)]),
  (420,2,[(Cert.P 12566879361099854305884127088851 2 [(Cert.P 2426942288440418976083 2 [(Cert.P 1782945823047359 2 [(Cert.P 62966149 2 [(Cert.S 463,1),(Cert.S 7,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (2467,2,[(Cert.P 80808080808080814707070707070707219 2 [(Cert.P 323485277989483 2 [(Cert.P 893863 2 [(Cert.P 16553 2 [(Cert.S 2069,1)],1)],1),(Cert.S 29,1)],1),(Cert.P 77491 3 [(Cert.S 7,1),(Cert.S 5,1),(Cert.S 3,3)],1)],1)]),
  (388,2,[(Cert.P 154960678727772840429241080075931 2 [(Cert.P 610127940574731389670311 2 [(Cert.P 1692590064567734873 2 [(Cert.P 19577473681037 2 [(Cert.P 39740887 2 [(Cert.P 59671 12 [(Cert.S 5,1),(Cert.S 3,3),(Cert.S 2,1)],1)],1)],1)],1)],1)],1)]),
  (273,2,[(Cert.P 55832391161732483731837025250199 2 [(Cert.P 20666727153224431 2 [(Cert.P 18618673111013 2 [(Cert.P 1874614691 2 [(Cert.S 409,1),(Cert.S 13,1),(Cert.S 5,1),(Cert.S 2,1)],1)],1)],1)],1)]),
  (1228,2,[(Cert.P 17706714828931002837501051336193 5 [(Cert.P 118657478306929 19 [(Cert.S 619,1),(Cert.S 269,1),(Cert.S 43,1),(Cert.S 2,4)],1),(Cert.S 2,9)],1)]),
  (2815,2,[(Cert.P 8000000000000000672000000000000015519 2 [(Cert.P 8686074963004196819 2 [(Cert.P 142009862047 2 [(Cert.P 334861 2 [(Cert.S 5581,1)],1),(Cert.S 13,1)],1)],1)],1)]),
  (2380,2,[(Cert.P 77965110613000688782769710554527 2 [(Cert.P 455739098945489605567004399 2 [(Cert.P 7267716003083 2 [(Cert.P 4757411 7 [(Cert.S 7,3),(Cert.S 5,1),(Cert.S 2,1)],1)],1),(Cert.S 13,1)],1)],1)]),
  (889,2,[(Cert.P 202696995001846840224955152023 2 [(Cert.P 602175636099539 2 [(Cert.P 301087818049769 2 [(Cert.P 22415710099 2 [(Cert.P 15631597 2 [(Cert.P 144737 2 [(Cert.S 4523,1)],1)],1)],1)],1)],1)],1)]),
  (108,2,[(Cert.P 7889546351084813297830374753451691 2 [(Cert.P 235055084738947628498369707 2 [(Cert.P 446137721 2 [(Cert.P 1593349 2 [(Cert.S 23,2),(Cert.S 2,2)],1)],1),(Cert.S 379,1),(Cert.S 311,1)],1)],1)]),
  (463,2,[(Cert.P 1273682534628244019742079286737783 2 [(Cert.P 7336407287987 2 [(Cert.P 150022643 2 [(Cert.S 113,1),(Cert.S 37,1),(Cert.S 11,1)],1)],1),(Cert.S 751,1),(Cert.S 11,2)],1)]),
  (988,2,[(Cert.P 4258857625324871351622997405291 2 [(Cert.P 108759076400321 2 [(Cert.S 8501,1),(Cert.S 6131,1)],1),(Cert.S 439,1)],1)]),
  (631,2,[(Cert.P 90794565945228185992668338799923 2 [(Cert.P 421313737798067 2 [(Cert.P 835271 23 [(Cert.S 101,1),(Cert.S 5,1),(Cert.S 2,1)],1),(Cert.S 607,1)],1),(Cert.S 257,1)],1)]),
  (2736,2,[(Cert.P 24609326934908332410483573274271 2 [(Cert.P 29328558171900563 2 [(Cert.P 629617 2 [(Cert.S 1009,1)],1),(Cert.S 691,1)],1)],1)]),
  (173,2,[(Cert.P 75471698113207553811320754716981279 2 [(Cert.P 21562500053798092510241 2 [(Cert.P 81034170559 2 [(Cert.P 1227790463 2 [(Cert.P 721381 2 [(Cert.S 1093,1)],1)],1)],1),(Cert.S 191,1)],1)],1)]),
  (3784,2,[(Cert.P 10152284263959391761421319796954337 2 [(Cert.P 1792423069201870014375233014999 2 [(Cert.P 4659514965097673 2 [(Cert.P 3624321703 2 [(Cert.S 1811,1),(Cert.S 281,1)],1)],1)],1)],1)]),
  (2787,2,[(Cert.P 445558340295182440100250626566417 2 [(Cert.P 84530853761623 2 [(Cert.P 14088475626937 5 [(Cert.P 67307 2 [(Cert.S 461,1)],1),(Cert.S 17,1),(Cert.S 2,3)],1)],1),(Cert.S 13,3)],1)]),
  (3220,2,[(Cert.P 64677823591236160692052712426227 2 [(Cert.P 887480763661571539 2 [(Cert.P 3189336859 2 [(Cert.S 443,1),(Cert.S 73,1),(Cert.S 3,2)],1)],1)],1)]),
  (2823,2,[(Cert.P 14897579143389200595903165735568003 2 [(Cert.P 324046089934056071 2 [(Cert.P 1773998609 2 [(Cert.P 98731 2 [(Cert.S 1097,1)],1)],1)],1)],1)]),
  (1732,2,[(Cert.P 4000000000000000362000000000000008623 2 [(Cert.P 20835286641455971716098384223521 2 [(Cert.P 1715039081035893383 2 [(Cert.P 71516693 2 [(Cert.S 431,1),(Cert.S 13,1),(Cert.S 2,2)],1),(Cert.S 307,1)],1)],1)],1)]),
  (3535,2,[(Cert.P 50314465408805036025157232704402631 2 [(Cert.P 62082915293801666933969 2 [(Cert.P 3485444976929 2 [(Cert.P 307121 3 [(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,4)],1),(Cert.S 59,1)],1)],1)],1)]),
  (1234,2,[(Cert.P 3864153743084976475515031316551 2 [(Cert.P 2783893750564076663 2 [(Cert.P 326912546683 2 [(Cert.P 713599 2 [(Cert.S 5171,1)],1)],1)],1)],1)]),
  (3241,2,[(Cert.P 3139717425431711434850863422292001 2 [(Cert.P 7459501561404002439911 2 [(Cert.P 11771636828761 2 [(Cert.P 3707789 2 [(Cert.P 132421 2 [(Cert.S 2207,1)],1)],1)],1)],1)],1)]),
  (772,2,[(Cert.P 15368242295708035554428551120537 2 [(Cert.P 2090120033885717657 2 [(Cert.P 5276695094939 2 [(Cert.P 34591 2 [(Cert.S 1153,1)],1),(Cert.S 683,1)],1)],1)],1)]),
  (1395,2,[(Cert.P 5734767025089606268100358422939081 2 [(Cert.P 80864737935968895473 2 [(Cert.P 166870326101 2 [(Cert.P 1668703261 2 [(Cert.P 3973103 2 [(Cert.P 283793 2 [(Cert.P 17737 2 [(Cert.S 739,1)],1)],1)],1)],1)],1)],1)],1)]),
  (1600,2,[(Cert.P 770119368502117900269541778975743 2 [(Cert.P 3199758230236878446471 2 [(Cert.P 188144381 2 [(Cert.P 57713 2 [(Cert.S 3607,1)],1)],1),(Cert.S 643,1)],1)],1)]),
  (3095,2,[(Cert.P 8000000000000000752000000000000019219 2 [(Cert.P 243525635538266857301 2 [(Cert.P 436504096680887 2 [(Cert.P 16788619103111 2 [(Cert.P 362370367 2 [(Cert.S 239,1),(Cert.S 131,1)],1)],1)],1)],1)],1)]),
  (1080,2,[(Cert.P 13270537151532283826267435827 2 [(Cert.P 154531313624713 2 [(Cert.P 178345421 2 [(Cert.S 83,1),(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)]),
  (1993,2,[(Cert.P 117367448138258865056776503036883 2 [(Cert.P 2921226533647831 2 [(Cert.P 39929 3 [(Cert.S 23,1),(Cert.S 7,1),(Cert.S 2,3)],1),(Cert.P 14423 2 [(Cert.S 7211,1)],1)],1),(Cert.S 3,2)],1)]),
  (218,2,[(Cert.P 19093078758949882491646778042959471 2 [(Cert.P 5065549986378648873053699 2 [(Cert.P 232452454432309 2 [(Cert.P 8849263531 2 [(Cert.S 251,1),(Cert.S 131,1),(Cert.S 5,1)],1)],1)],1)],1)]),
  (1345,2,[(Cert.P 179468772433596571428571428571429 2 [(Cert.P 7791197204735441470651 2 [(Cert.P 5515251109 2 [(Cert.P 1232183 2 [(Cert.S 283,1),(Cert.S 7,1)],1)],1),(Cert.S 331,1)],1)],1)]),
  (3652,2,[(Cert.P 1897150716767255361703641343657 2 [(Cert.P 1436051610481 7 [(Cert.S 167,1),(Cert.S 61,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,4)],1),(Cert.S 383,1),(Cert.S 31,1)],1)]),
  (2891,2,[(Cert.P 71134506459902374789930910610601 2 [(Cert.P 30463817240046199 2 [(Cert.P 118076811007931 2 [(Cert.P 875183 2 [(Cert.S 5683,1)],1),(Cert.S 661,1)],1)],1)],1)]),
  (2778,2,[(Cert.P 380952380952380989523809523809524781 2 [(Cert.P 39412318970597527113458508829 2 [(Cert.P 243788503114566080101 2 [(Cert.P 3710631706462193 2 [(Cert.P 23020843 2 [(Cert.S 73,1),(Cert.S 13,2)],1),(Cert.S 421,1)],1)],1)],1)],1)]),
  (2863,2,[(Cert.P 48528671345639400331208181933989 2 [(Cert.P 95737849171363433 2 [(Cert.P 327986163467 2 [(Cert.S 349,1),(Cert.S 271,1),(Cert.S 13,1)],1)],1)],1)]),
  (1910,2,[(Cert.P 170212765957446825276595744680851497 2 [(Cert.P 424403002905887402700306546289 2 [(Cert.P 881561309770418359 2 [(Cert.P 274970449289 2 [(Cert.P 683041 2 [(Cert.S 1423,1)],1)],1)],1)],1)],1)]),
  (3063,2,[(Cert.P 11251758087201126289732770745429003 3 [(Cert.P 35191536329767 2 [(Cert.P 46183118543 2 [(Cert.P 2099232661 6 [(Cert.S 367,1),(Cert.S 7,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1),(Cert.S 347,1),(Cert.S 3,3)],1)]),
  (1192,2,[(Cert.P 779119594857810751460849240358397 2 [(Cert.P 2822897082818154896597279856371 2 [(Cert.P 282289708281815489659727985637 2 [(Cert.P 1156616697157 2 [(Cert.P 358307527 2 [(Cert.P 90619 2 [(Cert.S 1373,1)],1)],1)],1),(Cert.S 29,2)],1)],1)],1)]),
  (3049,2,[(Cert.P 3683241252302026151012891344383067 2 [(Cert.P 315357931251971 2 [(Cert.P 312235575497 2 [(Cert.S 683,1),(Cert.S 179,1),(Cert.S 13,2)],1)],1),(Cert.S 263,1)],1)])
]

private lemma chunk1_len : chunk1.length = 100 := by decide

private lemma chunk1_ok : checkChunkAux 101 chunk1 = true := by
  decide +kernel

private def chunk2 : List Entry := [
  (1468,2,[(Cert.P 4000000000000000402000000000000010467 2 [(Cert.P 1002510005690098909 2 [(Cert.P 35509760843 2 [(Cert.P 479861633 2 [(Cert.P 63541 2 [(Cert.S 353,1)],1)],1)],1)],1),(Cert.S 73,1)],1)]),
  (1567,2,[(Cert.P 2421551100831916099490383 2 [(Cert.P 5020314983 2 [(Cert.P 699793 5 [(Cert.S 61,1),(Cert.S 2,4)],1)],1),(Cert.P 11437163 2 [(Cert.S 167,1),(Cert.S 11,2)],1)],1)]),
  (1418,2,[(Cert.P 282475901274672533173263655944353 2 [(Cert.P 689893066574681 3 [(Cert.P 14796101 2 [(Cert.P 13451 2 [(Cert.S 269,1)],1)],1),(Cert.S 2,3)],1),(Cert.S 127,1)],1)]),
  (103,2,[(Cert.P 35874439461883411730941704035874533 2 [(Cert.P 109636782028621 3 [(Cert.S 937,1),(Cert.S 31,1),(Cert.S 23,1),(Cert.S 11,1),(Cert.S 7,1)],1),(Cert.S 643,1),(Cert.S 193,1)],1)]),
  (1134,2,[(Cert.P 10378194375797013959968709743957 2 [(Cert.P 88752321186187366793 3 [(Cert.P 202856347 2 [(Cert.P 48787 2 [(Cert.S 47,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1),(Cert.S 7,1),(Cert.S 2,3)],1)],1)]),
  (47,2,[(Cert.P 641077009375751328151294174212679 2 [(Cert.P 137656515998893699 2 [(Cert.P 7647584222160761 2 [(Cert.P 857317891 2 [(Cert.S 337,1),(Cert.S 13,1),(Cert.S 11,1)],1)],1)],1)],1)]),
  (2028,2,[(Cert.P 4778972520908005273596176821983287 2 [(Cert.P 78369850306981 2 [(Cert.P 13957877 2 [(Cert.P 85109 2 [(Cert.P 21277 2 [(Cert.S 197,1)],1)],1)],1)],1),(Cert.P 4862797 5 [(Cert.S 311,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1)]),
  (3207,2,[(Cert.P 3911588324886747701086199182967 2 [(Cert.P 85034528801885819588830417021 2 [(Cert.P 82097684936881 7 [(Cert.P 409753 10 [(Cert.S 7,1),(Cert.S 3,3),(Cert.S 2,3)],1),(Cert.S 5,1),(Cert.S 2,4)],1),(Cert.S 179,1)],1)],1)]),
  (1070,2,[(Cert.P 13465179886387546115716389648643 2 [(Cert.P 7901714050002889069669 2 [(Cert.P 647550058693243 2 [(Cert.P 6594611 2 [(Cert.P 59951 2 [(Cert.S 11,1),(Cert.S 5,2)],1)],1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)]),
  (1843,2,[(Cert.P 8000000000000000840000000000000022971 3 [(Cert.P 64740640425534709 2 [(Cert.P 9923891 2 [(Cert.S 19,2),(Cert.S 5,1),(Cert.S 2,1)],1),(Cert.S 167,1)],1),(Cert.S 113,2)],1)]),
  (3190,2,[(Cert.P 55172413793103454096551724137931199 2 [(Cert.P 27586206896551727048275862068965599 2 [(Cert.P 199031809761415614841603022099 2 [(Cert.P 2182594523 2 [(Cert.P 109579 2 [(Cert.S 2609,1)],1)],1),(Cert.P 8600741 3 [(Cert.S 457,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (779,2,[(Cert.P 216216216216216239135135135135135753 2 [(Cert.P 12914832055655287076801 2 [(Cert.P 988887081337 2 [(Cert.P 1458071 2 [(Cert.P 145807 2 [(Cert.S 1279,1)],1)],1)],1)],1)],1)]),
  (1728,2,[(Cert.P 2389486260454002643966547192353651 5 [(Cert.P 51236057 2 [(Cert.P 206597 2 [(Cert.S 29,1),(Cert.S 13,1),(Cert.S 2,2)],1)],1),(Cert.P 1665451 2 [(Cert.S 3701,1)],1),(Cert.S 43,1),(Cert.S 5,2)],1)]),
  (501,2,[(Cert.P 343195572914387670287208363127 2 [(Cert.P 1155937638227228443058587 2 [(Cert.P 31392581560676455463 2 [(Cert.P 72583667961481 11 [(Cert.S 227,1),(Cert.S 29,1),(Cert.S 13,1),(Cert.S 5,1),(Cert.S 3,2),(Cert.S 2,3)],1)],1)],1)],1)]),
  (328,2,[(Cert.P 113629907391625488040452247031419 2 [(Cert.P 266978765853984069689593 2 [(Cert.P 4672519679242661 2 [(Cert.P 280463366101 2 [(Cert.S 83,1),(Cert.S 61,1),(Cert.S 5,2),(Cert.S 3,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (471,2,[(Cert.P 3750586029067042130332864510079711 2 [(Cert.P 428137034304199807461913 2 [(Cert.P 16172901808121 3 [(Cert.P 3452237 2 [(Cert.S 691,1),(Cert.S 2,2)],1),(Cert.S 2,3)],1)],1)],1)]),
  (724,2,[(Cert.P 698202129516495101064758247512657 2 [(Cert.P 198375226959163 2 [(Cert.P 478079411 2 [(Cert.P 47807941 2 [(Cert.P 796799 2 [(Cert.S 3137,1)],1)],1)],1)],1),(Cert.S 353,1)],1)]),
  (3217,2,[(Cert.P 38095238095238099390476190476190597 2 [(Cert.P 18408394635694677169 2 [(Cert.P 383508221576972441 2 [(Cert.P 4253719 2 [(Cert.P 101279 2 [(Cert.S 641,1)],1)],1),(Cert.S 397,1)],1)],1)],1)]),
  (60,2,[(Cert.P 96513451562311507733140306430209 2 [(Cert.P 356929590180333553 2 [(Cert.P 1410666941 2 [(Cert.P 389687 2 [(Cert.P 17713 7 [(Cert.S 3,3),(Cert.S 2,4)],1)],1)],1)],1)],1)]),
  (1431,2,[(Cert.P 9763181820955450454903252970143 2 [(Cert.P 7897439236933758999217 2 [(Cert.P 474149810094486011 2 [(Cert.P 2110052112031 2 [(Cert.P 28081 17 [(Cert.S 3,3),(Cert.S 2,4)],1),(Cert.S 61,1)],1)],1)],1)],1)]),
  (598,2,[(Cert.P 7428040854224699056638811513463347 2 [(Cert.P 50156097215119868683 2 [(Cert.P 175017263066669 2 [(Cert.P 1592977601 2 [(Cert.P 995611 3 [(Cert.S 11,1),(Cert.S 7,1),(Cert.S 5,1),(Cert.S 3,1)],1)],1)],1)],1)],1)]),
  (3645,2,[(Cert.P 9812002040896425595588523882413 2 [(Cert.P 2290026049 7 [(Cert.S 71,1),(Cert.S 31,1),(Cert.S 2,6)],1),(Cert.P 124086569 2 [(Cert.S 73,1),(Cert.S 53,1),(Cert.S 19,1)],1)],1)]),
  (1464,2,[(Cert.P 222222222222222247000000000000000711 2 [(Cert.P 15441653682056170403767 2 [(Cert.P 707062019 2 [(Cert.S 113,1),(Cert.S 59,1),(Cert.S 13,1)],1),(Cert.S 3347,1)],1)],1)]),
  (1291,2,[(Cert.P 33769634050421807406449850673 2 [(Cert.P 15768593928440713 2 [(Cert.P 191608266847 2 [(Cert.P 874229 2 [(Cert.P 11503 3 [(Cert.S 3,4),(Cert.S 2,1)],1)],1)],1)],1)],1)]),
  (468,2,[(Cert.P 1775410563692854172214824678206841 2 [(Cert.P 1032215444007473355938851557097 2 [(Cert.P 432566673132800399 2 [(Cert.P 25911505518917 2 [(Cert.P 163364093 2 [(Cert.S 6263,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (1417,2,[(Cert.P 108108108108108120324324324324324679 2 [(Cert.P 7281597701898497 3 [(Cert.S 8171,1),(Cert.S 421,1),(Cert.S 2,8)],1),(Cert.S 673,1)],1)]),
  (2050,2,[(Cert.P 176635534653683974917754079176879 2 [(Cert.P 211793207018805725321048056567 2 [(Cert.P 6066139858475274254483819 2 [(Cert.P 7816855447421 2 [(Cert.P 10806613 2 [(Cert.P 900551 2 [(Cert.S 31,1),(Cert.S 7,1),(Cert.S 5,2)],1)],1)],1)],1)],1)],1)]),
  (37,2,[(Cert.P 3325670434374129988817433164417 2 [(Cert.P 3711685752649698648233742371 2 [(Cert.P 2358252200280684139 2 [(Cert.P 393042033380114023 2 [(Cert.P 17260757 2 [(Cert.P 28961 2 [(Cert.S 181,1)],1)],1),(Cert.S 29,1),(Cert.S 3,1)],1)],1)],1)],1)]),
  (1180,2,[(Cert.P 1581488937765324957537011 2 [(Cert.P 54850192099 2 [(Cert.S 379,1),(Cert.S 163,1),(Cert.S 13,1)],1),(Cert.S 71,1)],1)]),
  (2533,2,[(Cert.P 110260798212099117511162389733 2 [(Cert.P 67113190885977253450079 2 [(Cert.P 334479524059 2 [(Cert.P 11563283 2 [(Cert.P 94781 2 [(Cert.S 677,1)],1)],1)],1)],1)],1)]),
  (546,2,[(Cert.P 40276498159867494972989573421539 2 [(Cert.P 10729947756181961377387 2 [(Cert.P 885020594999 2 [(Cert.P 4135610257 5 [(Cert.P 25423 2 [(Cert.S 223,1)],1),(Cert.S 2,4)],1)],1)],1)],1)]),
  (2839,2,[(Cert.P 109921818106871500405336704269089 2 [(Cert.P 27927291185688897460705463483 2 [(Cert.P 1632282136784022917 2 [(Cert.P 3032983 2 [(Cert.P 168499 6 [(Cert.S 23,1),(Cert.S 11,1),(Cert.S 3,2)],1)],1),(Cert.S 313,1),(Cert.S 71,1)],1)],1)],1)]),
  (2644,2,[(Cert.P 3871658395836419012165718594317 2 [(Cert.P 14697216680977037415026947 2 [(Cert.P 12062766799 2 [(Cert.P 1554881 3 [(Cert.S 43,1),(Cert.S 2,6)],1)],1),(Cert.S 641,1)],1)],1)]),
  (321,2,[(Cert.P 19900497512437813273631840796019969 11 [(Cert.P 4807673077 2 [(Cert.S 251,1),(Cert.S 83,1),(Cert.S 2,2)],1),(Cert.S 89,1),(Cert.S 53,2),(Cert.S 2,8)],1)]),
  (1108,2,[(Cert.P 65573770491803286393442622950819903 2 [(Cert.P 2077860995923 2 [(Cert.P 38127289 2 [(Cert.S 131,1),(Cert.S 67,1)],1)],1),(Cert.S 397,1),(Cert.S 389,1)],1)]),
  (137,2,[(Cert.P 553407138676203689719 2 [(Cert.P 364853604509 2 [(Cert.P 6873137 3 [(Cert.S 23,1),(Cert.S 19,1),(Cert.S 2,4)],1)],1)],1)]),
  (2808,2,[(Cert.P 166666666666666686416666666666667281 2 [(Cert.P 1427918665752798889793237377199 2 [(Cert.P 14067791 2 [(Cert.S 53,1),(Cert.S 19,1),(Cert.S 11,1)],1),(Cert.P 746483 2 [(Cert.P 33931 2 [(Cert.S 13,1),(Cert.S 5,1),(Cert.S 3,2)],1)],1),(Cert.S 953,1)],1)],1)]),
  (427,2,[(Cert.P 55172413793103454841379310344827783 2 [(Cert.P 30510913799991000862397 2 [(Cert.P 3995699 2 [(Cert.P 12409 7 [(Cert.S 11,1),(Cert.S 3,1),(Cert.S 2,3)],1)],1),(Cert.S 401,1),(Cert.S 107,1),(Cert.S 23,1)],1)],1)]),
  (616,2,[(Cert.P 23641762705712742807256711397 2 [(Cert.P 56326458492560241319 2 [(Cert.P 552220181299610209 2 [(Cert.P 323398749379 2 [(Cert.P 14795441 3 [(Cert.S 17,1),(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,4)],1)],1)],1)],1)],1)]),
  (787,2,[(Cert.P 8000000000000000960000000000000029193 2 [(Cert.P 23822569502346525954689472806537 2 [(Cert.P 4909210387530721469 2 [(Cert.P 10313467200694793 2 [(Cert.P 101839276411 2 [(Cert.P 192233 2 [(Cert.P 24029 2 [(Cert.S 6007,1)],1)],1),(Cert.S 5,1)],1)],1)],1)],1)],1)]),
  (190,2,[(Cert.P 1646787900522734626715953121 2 [(Cert.P 3452778092089919 2 [(Cert.P 12023966221 2 [(Cert.S 37,1),(Cert.S 23,1),(Cert.S 7,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)]),
  (3049,2,[(Cert.P 1333333333333333494666666666666671801 2 [(Cert.P 151229665383026633057 2 [(Cert.P 4215813597876523 2 [(Cert.P 27510105307 2 [(Cert.P 21729941 5 [(Cert.S 97,1),(Cert.S 23,1),(Cert.S 5,1)],1)],1)],1)],1)],1)]),
  (1342,2,[(Cert.P 5460750853242321482593856655290123 2 [(Cert.P 249893652688801676657857 5 [(Cert.P 102329768927 2 [(Cert.P 56701 2 [(Cert.S 3,4),(Cert.S 2,2)],1),(Cert.S 11,1)],1),(Cert.S 2,6)],1)],1)]),
  (801,2,[(Cert.P 218007412252016595160235448005233 2 [(Cert.P 570993788993885363149 2 [(Cert.P 6797545107070063847 2 [(Cert.P 3109581476244311 2 [(Cert.P 922724473663 2 [(Cert.P 12269 2 [(Cert.S 3067,1)],1),(Cert.S 31,1),(Cert.S 3,3)],1)],1)],1)],1)],1)]),
  (1798,2,[(Cert.P 8859357696566999977851605758582537 2 [(Cert.P 6681917743 2 [(Cert.P 225299 2 [(Cert.S 887,1)],1)],1),(Cert.P 184043 2 [(Cert.S 5413,1)],1),(Cert.S 71,1),(Cert.S 43,1)],1)]),
  (405,2,[(Cert.P 3611079593975489101019 2 [(Cert.P 892506078590086283 2 [(Cert.P 9107204883572309 2 [(Cert.P 2276801220893077 2 [(Cert.P 208727651347 2 [(Cert.P 2046349523 2 [(Cert.P 469993 2 [(Cert.P 19583 2 [(Cert.S 9791,1)],1)],1)],1)],1)],1)],1)],1)],1)]),
  (1012,2,[(Cert.P 61538461538461546061538461538461777 2 [(Cert.P 61798900801922657 2 [(Cert.P 650459969707 2 [(Cert.P 108409994951 2 [(Cert.P 1643821 2 [(Cert.P 27397 2 [(Cert.S 761,1)],1)],1)],1)],1)],1),(Cert.S 271,1)],1)]),
  (919,2,[(Cert.P 7422809737612955207982489591829 2 [(Cert.P 175224184059769979680331 2 [(Cert.P 78983719 2 [(Cert.P 108793 2 [(Cert.S 1511,1)],1)],1),(Cert.P 14633 3 [(Cert.S 31,1),(Cert.S 2,3)],1)],1)],1)]),
  (870,2,[(Cert.P 370113347212583899884339578996069 2 [(Cert.P 8349877132245821171085217 5 [(Cert.P 42992849 2 [(Cert.P 92657 2 [(Cert.S 5791,1)],1)],1),(Cert.S 257,1),(Cert.S 107,1),(Cert.S 2,5)],1)],1)]),
  (481,2,[(Cert.P 2605863192182410749185667752443007 2 [(Cert.P 111317085823 2 [(Cert.P 350053729 2 [(Cert.P 3646393 10 [(Cert.S 137,1),(Cert.S 3,1),(Cert.S 2,3)],1)],1)],1),(Cert.P 2252743 2 [(Cert.P 375457 2 [(Cert.S 3911,1)],1)],1)],1)]),
  (1330,2,[(Cert.P 5945016032965114648891068728101 2 [(Cert.P 32478170008766959 2 [(Cert.P 144567164351 2 [(Cert.S 5351,1),(Cert.S 7,1),(Cert.S 5,2)],1)],1)],1)]),
  (2643,2,[(Cert.P 2353633421594586939688143571638727 2 [(Cert.P 9568315655595071751949913293 2 [(Cert.P 2942286486960354167266271 2 [(Cert.P 85590775916261687 2 [(Cert.P 5459848243 2 [(Cert.P 24593911 2 [(Cert.P 74527 2 [(Cert.P 12421 5 [(Cert.S 5,1),(Cert.S 3,3)],1)],1)],1)],1)],1)],1)],1)],1)]),
  (312,2,[(Cert.P 2380952380952381253571428571428581 2 [(Cert.P 1449672454018331941 2 [(Cert.P 95068541 2 [(Cert.P 18353 3 [(Cert.S 31,1),(Cert.S 2,4)],1)],1),(Cert.S 71,1)],1)],1)]),
  (2111,2,[(Cert.P 8000000000000001016000000000000033313 2 [(Cert.P 10931653683287343797053936823 2 [(Cert.P 92940007 2 [(Cert.P 15490001 3 [(Cert.S 5,4),(Cert.S 2,4)],1)],1),(Cert.P 44230579 2 [(Cert.S 8039,1)],1)],1)],1)]),
  (852,2,[(Cert.P 65639409901704992041221549418271 2 [(Cert.P 493213091264582865817 2 [(Cert.P 6383510996077 2 [(Cert.P 2301031 7 [(Cert.S 37,1),(Cert.S 5,1),(Cert.S 3,2)],1),(Cert.S 3,3)],1)],1)],1)]),
  (693,2,[(Cert.P 63492063492063500190476190476190739 2 [(Cert.P 5323231032607819427431 2 [(Cert.P 282634478243071 2 [(Cert.P 382727 2 [(Cert.S 6173,1)],1),(Cert.S 79,1)],1)],1)],1)]),
  (2302,2,[(Cert.P 23708972364229090992072312365711 2 [(Cert.P 81492941 2 [(Cert.P 4074647 2 [(Cert.P 14657 2 [(Cert.S 229,1)],1)],1)],1),(Cert.P 6907409 3 [(Cert.S 349,1),(Cert.S 2,4)],1),(Cert.S 73,1)],1)]),
  (2619,2,[(Cert.P 24024024024024027123123123123123227 2 [(Cert.P 91694748183297813447034821080623 2 [(Cert.P 15430108741093155984117827 2 [(Cert.P 8878083280260734168077 2 [(Cert.P 479543809 2 [(Cert.P 312203 2 [(Cert.S 617,1)],1)],1),(Cert.S 131,1),(Cert.S 7,1)],1)],1)],1)],1)]),
  (2992,2,[(Cert.P 181818181818181841727272727272728069 2 [(Cert.P 4356310656485173 2 [(Cert.P 247655719 2 [(Cert.P 22817 3 [(Cert.S 23,1),(Cert.S 2,5)],1)],1)],1),(Cert.S 13,1),(Cert.S 3,2)],1)]),
  (3667,2,[(Cert.P 2666666666666667013333333333333345211 2 [(Cert.P 1336354927715045061744329 2 [(Cert.P 34600200919 5 [(Cert.P 99137 2 [(Cert.S 1549,1)],1),(Cert.S 3,1)],1),(Cert.S 761,1)],1)],1)]),
  (3190,2,[(Cert.P 38658717435678362486315116049 3 [(Cert.P 36905059305221 2 [(Cert.S 827,1),(Cert.S 149,1),(Cert.S 19,1),(Cert.S 5,1)],1),(Cert.S 2,4)],1)]),
  (15,2,[(Cert.P 380952380952381002285714285714287349 2 [(Cert.P 336534064541062858711 2 [(Cert.P 19606160811401 2 [(Cert.P 5159516003 2 [(Cert.P 2579758001 3 [(Cert.S 31,1),(Cert.S 5,3),(Cert.S 2,4)],1)],1)],1)],1)],1)]),
  (760,2,[(Cert.P 19310797632496212795334511291989 2 [(Cert.P 20393014105021493407482809 2 [(Cert.P 3980901933394165709 2 [(Cert.P 7123338641 3 [(Cert.S 19,2),(Cert.S 17,1),(Cert.S 2,4)],1)],1)],1)],1)]),
  (1201,2,[(Cert.P 142857142857142876000000000000000633 2 [(Cert.P 2071056945479 2 [(Cert.P 43969 2 [(Cert.S 229,1)],1),(Cert.S 3467,1)],1),(Cert.P 6305987 2 [(Cert.P 165947 2 [(Cert.S 19,1),(Cert.S 11,1),(Cert.S 2,1)],1)],1)],1)]),
  (144,2,[(Cert.P 5612239171184519943091894804189 2 [(Cert.P 7778580196602803506879 2 [(Cert.P 12538873 10 [(Cert.S 349,1),(Cert.S 3,2),(Cert.S 2,3)],1),(Cert.P 2188181 2 [(Cert.S 2957,1)],1)],1)],1)]),
  (2155,2,[(Cert.P 76190476190476200609523809523809871 2 [(Cert.P 21222924861400863397316503 2 [(Cert.P 319577320729001 2 [(Cert.P 319577320729 2 [(Cert.P 607109 2 [(Cert.S 6599,1)],1)],1)],1)],1)],1)]),
  (1390,2,[(Cert.P 1630324026900346661503973914815577 2 [(Cert.P 766275001021410931 2 [(Cert.P 493953463 2 [(Cert.P 55663 2 [(Cert.S 9277,1)],1)],1),(Cert.S 7,4)],1)],1)]),
  (537,2,[(Cert.P 39742207532922087149695927 2 [(Cert.P 12990106857829 2 [(Cert.P 2707037 2 [(Cert.S 3739,1)],1),(Cert.S 2,2)],1)],1)]),
  (496,2,[(Cert.P 802246289610910657440834336141199 2 [(Cert.P 42444185286955269279686933 2 [(Cert.P 10611046321738817319921733 2 [(Cert.P 1587059570918617 2 [(Cert.P 82970491997 2 [(Cert.S 1193,1),(Cert.S 743,1)],1)],1)],1)],1)],1)]),
  (1911,2,[(Cert.P 1953601953601953865689865689865699 2 [(Cert.P 325600325600325644281644281644283 2 [(Cert.P 3358906370988322591 2 [(Cert.P 14970961 7 [(Cert.S 29,1),(Cert.S 3,3),(Cert.S 2,4)],1),(Cert.S 5,1),(Cert.S 3,3)],1)],1)],1)]),
  (772,2,[(Cert.P 510790448218618381049674371089263 2 [(Cert.P 4742979629492992934143725473 2 [(Cert.P 14405550949107749 2 [(Cert.P 12815915993 2 [(Cert.P 145635409 7 [(Cert.S 103,1),(Cert.S 3,4),(Cert.S 2,4)],1)],1)],1)],1)],1)]),
  (1367,2,[(Cert.P 320000000000000043520000000000001507 2 [(Cert.P 23725487179481701381 2 [(Cert.P 2188766730643 2 [(Cert.P 1743701 2 [(Cert.S 47,1),(Cert.S 7,1),(Cert.S 5,2)],1)],1)],1)],1)]),
  (2652,2,[(Cert.P 10937478637737037162818041371013 2 [(Cert.P 118885637366706925682804797511 2 [(Cert.P 320425586739286892503 2 [(Cert.P 142783687393 2 [(Cert.S 5393,1),(Cert.S 79,1)],1)],1)],1)],1)]),
  (1887,2,[(Cert.P 29304029304029308043956043956044097 2 [(Cert.P 377123198706113889392800907 2 [(Cert.P 1289671630016325566117 2 [(Cert.P 1764818893 5 [(Cert.S 103,1),(Cert.S 17,1),(Cert.S 3,2),(Cert.S 2,2)],1),(Cert.S 251,1)],1)],1)],1)]),
  (56,2,[(Cert.P 7193126306046952970117379593 2 [(Cert.P 1435682685976213746329 2 [(Cert.P 3339356092127551 2 [(Cert.P 22742723 2 [(Cert.P 494407 2 [(Cert.S 11,2),(Cert.S 3,2)],1)],1),(Cert.S 5,2)],1)],1)],1)]),
  (2935,2,[(Cert.P 145454545454545474618181818181818901 2 [(Cert.P 4992840464926651823062223 2 [(Cert.P 5464384019505893387 2 [(Cert.P 1247285773 2 [(Cert.P 181397 2 [(Cert.S 449,1)],1)],1),(Cert.S 751,1)],1)],1)],1)]),
  (2202,2,[(Cert.P 1161946259985475832679738562091509 2 [(Cert.P 2219883671006774031701257 2 [(Cert.P 3379471152059 2 [(Cert.S 653,1),(Cert.S 401,1),(Cert.S 29,2)],1)],1)],1)]),
  (3077,2,[(Cert.P 20140361198244750180721978577 2 [(Cert.P 10572228585148049291 2 [(Cert.P 5584568399 2 [(Cert.P 14619289 7 [(Cert.S 83,1),(Cert.S 41,1),(Cert.S 2,3)],1)],1)],1)],1)]),
  (1246,2,[(Cert.P 3446790176647997034037052994398983 2 [(Cert.P 210312966003862686380363261 2 [(Cert.P 2567005071164147 2 [(Cert.P 77649191 7 [(Cert.S 937,1),(Cert.S 5,1),(Cert.S 2,1)],1)],1)],1)],1)]),
  (583,2,[(Cert.P 31128404669260704747081712062256963 2 [(Cert.P 69001455482961135279577 2 [(Cert.P 107154119 2 [(Cert.P 53577059 2 [(Cert.P 26788529 2 [(Cert.S 9907,1)],1)],1)],1),(Cert.S 557,1),(Cert.S 277,1)],1)],1)]),
  (100,2,[(Cert.P 9876543209876544597530864197530913 2 [(Cert.P 22278185023 2 [(Cert.P 3713030837 2 [(Cert.P 928257709 2 [(Cert.S 191,1),(Cert.S 47,1),(Cert.S 7,1)],1)],1)],1),(Cert.P 184043 2 [(Cert.S 5413,1)],1),(Cert.S 43,2)],1)]),
  (135,2,[(Cert.P 15968063872255491273453093812375329 2 [(Cert.P 23175978635826673275528734459 2 [(Cert.P 2599952730068058478295797 2 [(Cert.P 39113993863727 2 [(Cert.P 674379204547 2 [(Cert.P 112396534091 2 [(Cert.P 488680583 2 [(Cert.S 7681,1),(Cert.S 13,1)],1)],1)],1)],1)],1)],1)],1)]),
  (352,2,[(Cert.P 83980684442578218895653999580097 2 [(Cert.P 7111552850648012937671 2 [(Cert.P 45345615320079149 2 [(Cert.P 3455167275227 2 [(Cert.P 1727583637613 2 [(Cert.P 693251861 2 [(Cert.S 79,1),(Cert.S 19,1),(Cert.S 7,1),(Cert.S 5,1)],1)],1)],1)],1)],1)],1)]),
  (2023,2,[(Cert.P 380952380952381006476190476190478159 2 [(Cert.P 4233058498518044389157314007 2 [(Cert.P 3033112358913251 2 [(Cert.P 12132449435653 2 [(Cert.S 9011,1),(Cert.S 173,1),(Cert.S 13,1)],1)],1)],1)],1)]),
  (2038,2,[(Cert.P 61316307838523512044822221029961 2 [(Cert.P 4194936990600610135787 2 [(Cert.P 51564525504967 2 [(Cert.P 311820601 17 [(Cert.S 13,1),(Cert.S 7,1),(Cert.S 5,2),(Cert.S 2,3)],1)],1)],1)],1)]),
  (3061,2,[(Cert.P 2000000000000000286000000000000010607 2 [(Cert.P 901707265214226609371117009 2 [(Cert.P 901106897337234293 2 [(Cert.P 225276724334308573 2 [(Cert.P 51588089027 2 [(Cert.P 1103111 2 [(Cert.P 110311 2 [(Cert.S 3677,1)],1)],1)],1)],1)],1)],1)],1)]),
  (3458,2,[(Cert.P 87089996625262643268487573346107 2 [(Cert.P 385107867385909946723 2 [(Cert.P 26941373047 2 [(Cert.P 1560733 2 [(Cert.S 1567,1)],1)],1)],1)],1)]),
  (223,2,[(Cert.P 89887640449438215191011235955056647 2 [(Cert.P 342085616446498580969 2 [(Cert.P 101649765861863 2 [(Cert.P 10294771 2 [(Cert.P 18061 6 [(Cert.S 7,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (2320,2,[(Cert.P 219538968166849647530186608122943 2 [(Cert.P 402086022283607413058949831727 2 [(Cert.P 6610167656324899 2 [(Cert.P 159073877 2 [(Cert.P 3059113 11 [(Cert.S 131,1),(Cert.S 7,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (2329,2,[(Cert.P 219190128641042605245647199131 2 [(Cert.P 14720626503763774697491417 2 [(Cert.P 12497326819 2 [(Cert.P 2082887803 2 [(Cert.P 115715989 2 [(Cert.P 3214333 2 [(Cert.S 8117,1)],1)],1)],1)],1),(Cert.S 811,1)],1)],1)]),
  (1680,2,[(Cert.P 83785829177032556911000807067 2 [(Cert.P 328683521 3 [(Cert.S 5,1),(Cert.S 2,12)],1),(Cert.P 21977743 5 [(Cert.S 67,1),(Cert.S 23,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)]),
  (2893,2,[(Cert.P 22562286010818619436281284019697 2 [(Cert.P 791904120615647964517069 2 [(Cert.P 3142476669109714144909 2 [(Cert.P 145565900922258391 2 [(Cert.P 281094529 17 [(Cert.S 13,1),(Cert.S 11,1),(Cert.S 2,7)],1),(Cert.S 359,1)],1)],1)],1)],1)]),
  (2422,2,[(Cert.P 158588561799980199662999306175043 2 [(Cert.P 26478434773171 2 [(Cert.P 821753 2 [(Cert.S 1741,1)],1),(Cert.S 151,1)],1),(Cert.S 347,1),(Cert.S 101,1)],1)]),
  (3525,2,[(Cert.P 72265940104904862576378323759 2 [(Cert.P 362919248067655759 2 [(Cert.P 1471583 3 [(Cert.S 257,1),(Cert.S 7,1)],1),(Cert.P 126047 2 [(Cert.S 31,1),(Cert.S 19,1)],1)],1)],1)]),
  (2202,2,[(Cert.P 644589477076786816533720087019583 2 [(Cert.P 872199987779240604469681 2 [(Cert.P 9388112765199019 2 [(Cert.P 19003867 3 [(Cert.S 37,1),(Cert.S 7,2),(Cert.S 3,1)],1),(Cert.S 107,1)],1)],1)],1)]),
  (2153,2,[(Cert.P 2000000000000000296000000000000011221 2 [(Cert.P 20491161136926399191916143 2 [(Cert.P 3360308484245063822879 2 [(Cert.P 395663963663 2 [(Cert.P 17984725621 2 [(Cert.S 461,1),(Cert.S 163,1),(Cert.S 5,1)],1)],1)],1)],1)],1)]),
  (720,2,[(Cert.P 166666666666666691416666666666667593 2 [(Cert.P 5213542500841 2 [(Cert.P 2995669 3 [(Cert.S 37,1),(Cert.S 13,1),(Cert.S 3,2)],1)],1),(Cert.P 64105961 2 [(Cert.P 39089 2 [(Cert.S 349,1)],1)],1)],1)]),
  (945,2,[(Cert.P 34575456612123889012784275082333 2 [(Cert.P 2158828574458490651 3 [(Cert.S 263,1),(Cert.S 233,1),(Cert.S 59,1),(Cert.S 47,1),(Cert.S 5,2)],1)],1)]),
  (2630,2,[(Cert.P 39024390243902444858536585365853883 2 [(Cert.P 845794338272556020951 2 [(Cert.P 3981145390786331 2 [(Cert.P 57031589 2 [(Cert.P 331579 2 [(Cert.S 13,2),(Cert.S 3,2)],1)],1),(Cert.S 131,1)],1)],1)],1)]),
  (1773,2,[(Cert.P 1333333333333333533333333333333340981 2 [(Cert.P 340908746707475676599842433 2 [(Cert.P 18038385520065518381 2 [(Cert.P 6760981069 2 [(Cert.P 563415089 2 [(Cert.P 2071379 2 [(Cert.S 7451,1)],1)],1)],1)],1)],1)],1)])
]

private lemma chunk2_len : chunk2.length = 100 := by decide

private lemma chunk2_ok : checkChunkAux 201 chunk2 = true := by
  decide +kernel

private def chunk3 : List Entry := [
  (2178,2,[(Cert.P 72925497488628191210654415183089 2 [(Cert.P 180809631789029173697647 2 [(Cert.P 5157726209 2 [(Cert.P 2518421 2 [(Cert.P 125921 2 [(Cert.S 787,1)],1)],1)],1),(Cert.P 17123461 2 [(Cert.S 6637,1)],1)],1)],1)]),
  (355,2,[(Cert.P 2583771524835373772587411412971 2 [(Cert.P 15374874590828563 2 [(Cert.P 414171504521 2 [(Cert.P 16903 2 [(Cert.S 313,1)],1),(Cert.S 397,1)],1)],1)],1)]),
  (480,2,[(Cert.P 41666666666666672979166666666666907 2 [(Cert.P 20833333333333336489583333333333453 2 [(Cert.P 2061653045483423445709 2 [(Cert.P 2246484831478117 2 [(Cert.P 187207069289843 2 [(Cert.P 413537 2 [(Cert.P 12923 2 [(Cert.S 13,1),(Cert.S 7,1),(Cert.S 2,1)],1)],1),(Cert.P 14251 3 [(Cert.S 5,3)],1)],1)],1)],1)],1)],1)]),
  (921,2,[(Cert.P 232045480914259230073094326487993 2 [(Cert.P 1322696449575307033 5 [(Cert.P 2609339 2 [(Cert.P 1304669 2 [(Cert.S 5347,1)],1)],1),(Cert.S 223,1),(Cert.S 2,3)],1)],1)]),
  (2476,2,[(Cert.P 121017542880760529604988567 2 [(Cert.P 66935096213 2 [(Cert.P 66749 3 [(Cert.S 37,1),(Cert.S 11,1)],1),(Cert.S 31,1)],1),(Cert.S 853,1)],1)]),
  (3633,2,[(Cert.P 2650762094102054746189529489728313 2 [(Cert.P 17470217388435201505834123 2 [(Cert.P 41815928840603 2 [(Cert.P 96350066453 2 [(Cert.S 9833,1),(Cert.S 73,1)],1)],1)],1)],1)]),
  (234,2,[(Cert.P 4207043417470053131945067799 2 [(Cert.P 25071031 3 [(Cert.S 163,1),(Cert.S 5,1),(Cert.S 3,2)],1),(Cert.P 941723 2 [(Cert.S 1283,1)],1),(Cert.S 131,1)],1)]),
  (625,2,[(Cert.P 116372384181548385077150235817 2 [(Cert.P 40864308245235448879 2 [(Cert.P 6810718040872574813 2 [(Cert.P 282926471 2 [(Cert.P 28292647 2 [(Cert.P 152111 2 [(Cert.S 41,1),(Cert.S 7,1),(Cert.S 5,1)],1)],1)],1),(Cert.S 223,1)],1)],1)],1)]),
  (330,2,[(Cert.P 434664493344200012822602553653901 2 [(Cert.P 1638687444131 2 [(Cert.P 85577 2 [(Cert.S 563,1)],1),(Cert.S 11,1),(Cert.S 5,1)],1),(Cert.S 163,1),(Cert.S 43,1),(Cert.S 7,2)],1)]),
  (3721,2,[(Cert.P 800000000000000124000000000000004991 2 [(Cert.P 7714026932903 2 [(Cert.P 13726026571 2 [(Cert.P 551911 2 [(Cert.P 18397 6 [(Cert.S 7,1),(Cert.S 3,2),(Cert.S 2,2)],1)],1)],1)],1),(Cert.P 18770693 2 [(Cert.S 53,1),(Cert.S 37,1),(Cert.S 2,2)],1)],1)]),
  (1366,2,[(Cert.P 380952380952381011619047619047621383 2 [(Cert.P 1777787470275065993882020867 2 [(Cert.P 250312036438206989 2 [(Cert.P 9645637 5 [(Cert.S 11,2),(Cert.S 7,1),(Cert.S 2,2)],1),(Cert.S 19,2)],1)],1)],1)]),
  (1579,2,[(Cert.P 3078106964217007021161985378991939 2 [(Cert.P 8655610269582090841803493 2 [(Cert.P 281866352316137 2 [(Cert.P 1196417333 2 [(Cert.P 240631 2 [(Cert.S 617,1)],1)],1)],1)],1)],1)]),
  (2074,2,[(Cert.P 24767801857585143195046439628483127 2 [(Cert.P 723823772797508422322942300207 2 [(Cert.P 18788841549523387 2 [(Cert.P 263352841 2 [(Cert.P 53527 2 [(Cert.S 811,1)],1)],1)],1)],1)],1)]),
  (3161,2,[(Cert.P 107385433165991050175843646809311 2 [(Cert.P 326615780713 2 [(Cert.P 1899901 2 [(Cert.S 2111,1)],1)],1),(Cert.S 41,1),(Cert.S 3,7)],1)]),
  (1908,2,[(Cert.P 1333333333333333543333333333333341761 2 [(Cert.P 277650836279792469061 2 [(Cert.P 2085405109507229 2 [(Cert.P 129657119467 2 [(Cert.P 106450837 2 [(Cert.S 5419,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (1507,2,[(Cert.P 727272727272727387636363636363640971 2 [(Cert.P 180209868660171148911958691 2 [(Cert.P 2925745642723 2 [(Cert.P 4097682973 2 [(Cert.S 149,2),(Cert.S 3,3)],1)],1),(Cert.S 661,1)],1)],1)]),
  (1670,2,[(Cert.P 216216216216216250486486486486487867 2 [(Cert.P 21042527068199364887083143133 2 [(Cert.P 72583464644643696921379 2 [(Cert.P 3988540754184179411 2 [(Cert.P 56979153631202563 2 [(Cert.P 386098319 2 [(Cert.P 193049159 2 [(Cert.P 5080241 3 [(Cert.S 23,1),(Cert.S 11,1),(Cert.S 2,4)],1)],1)],1)],1)],1)],1)],1)],1)]),
  (2883,2,[(Cert.P 2666666666666667090666666666666684001 2 [(Cert.P 33006780563307290651 2 [(Cert.P 6687558744883 2 [(Cert.S 271,1),(Cert.S 269,1),(Cert.S 43,1)],1)],1)],1)]),
  (2730,2,[(Cert.P 194860552916818932553891121666059 2 [(Cert.P 1718401852687142457101419 2 [(Cert.P 2255120541584176452889 2 [(Cert.P 363049397448161 3 [(Cert.S 701,1),(Cert.S 107,1),(Cert.S 97,1),(Cert.S 2,5)],1)],1)],1)],1)]),
  (187,2,[(Cert.P 2666666666666667093333333333333350431 2 [(Cert.P 385796759040690545543581 2 [(Cert.P 153685723963 2 [(Cert.S 3823,1),(Cert.S 467,1)],1),(Cert.S 227,1)],1)],1)]),
  (2298,2,[(Cert.P 1998396101777085769844994239 2 [(Cert.P 14157355533821 2 [(Cert.P 2723333 2 [(Cert.S 29,1),(Cert.S 17,1),(Cert.S 2,2)],1),(Cert.S 29,1)],1),(Cert.S 83,1)],1)]),
  (1477,2,[(Cert.P 400000000000000064400000000000002629 2 [(Cert.P 800762621189286702050459 2 [(Cert.P 977831 2 [(Cert.S 61,1),(Cert.S 7,1),(Cert.S 5,1)],1),(Cert.P 609047 2 [(Cert.P 304523 2 [(Cert.S 1423,1)],1)],1),(Cert.S 101,1)],1)],1)]),
  (890,2,[(Cert.P 83721046371172479577637367583 2 [(Cert.P 18870868223525573 2 [(Cert.P 4717717055881393 2 [(Cert.P 87676870649 2 [(Cert.P 40441361 3 [(Cert.S 31,1),(Cert.S 23,1),(Cert.S 2,4)],1)],1)],1)],1)],1)]),
  (1711,2,[(Cert.P 8000000000000001296000000000000053343 2 [(Cert.P 1498044133168883634101277857 2 [(Cert.P 173126858320789 2 [(Cert.P 161430869 2 [(Cert.P 18041 3 [(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (1422,2,[(Cert.P 54421768707483002040816326530612609 2 [(Cert.P 31755177237076029086853204199 2 [(Cert.P 668493274219 2 [(Cert.P 8987299 2 [(Cert.S 967,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1),(Cert.S 19,1),(Cert.S 3,4)],1)],1)]),
  (1627,2,[(Cert.P 3194496521392944756373719356293 2 [(Cert.P 770005128329412277 2 [(Cert.P 21491452441 11 [(Cert.S 2897,1),(Cert.S 3,3),(Cert.S 2,3)],1)],1)],1)]),
  (982,2,[(Cert.P 4255851130327461841240793397047 2 [(Cert.P 1339244023341121 19 [(Cert.P 45341 2 [(Cert.S 2267,1)],1),(Cert.S 193,1),(Cert.S 2,6)],1),(Cert.S 977,1)],1)]),
  (1707,2,[(Cert.P 110581242656714372962886170433341 2 [(Cert.P 882019329610752148961 2 [(Cert.P 4026750043876699 2 [(Cert.P 671125007312783 2 [(Cert.P 18257 2 [(Cert.S 163,1)],1),(Cert.S 107,1),(Cert.S 11,2)],1)],1)],1)],1)]),
  (1108,2,[(Cert.P 2487000757913481383244951543899 2 [(Cert.P 13739794741083737130023 2 [(Cert.P 28984476364099 2 [(Cert.P 96799 2 [(Cert.S 17,1),(Cert.S 13,1),(Cert.S 3,1)],1),(Cert.S 73,1)],1)],1)],1)]),
  (403,2,[(Cert.P 610016051809883412969658030339 2 [(Cert.P 981733876346442214362643 2 [(Cert.P 7397111673713551 2 [(Cert.P 444967 2 [(Cert.P 74161 7 [(Cert.S 5,1),(Cert.S 3,2),(Cert.S 2,4)],1)],1),(Cert.S 293,1)],1)],1)],1)]),
  (3172,2,[(Cert.P 8676789587852496013015184381778803 2 [(Cert.P 1098809758366960687 2 [(Cert.P 26624099 2 [(Cert.P 31771 2 [(Cert.S 353,1)],1)],1),(Cert.P 2628407 2 [(Cert.S 3229,1)],1)],1)],1)]),
  (1303,2,[(Cert.P 5004169098380088741432706123289 2 [(Cert.P 210283664125933 2 [(Cert.P 1947070964129 2 [(Cert.P 1415022503 2 [(Cert.P 5090009 2 [(Cert.S 8263,1)],1)],1)],1)],1),(Cert.S 499,1)],1)]),
  (894,2,[(Cert.P 3033750474023512071293136139552543 2 [(Cert.P 168541693001306226182952007752919 2 [(Cert.P 13802934386993131 2 [(Cert.P 153365937633257 2 [(Cert.P 137919008663 2 [(Cert.P 68959504331 2 [(Cert.S 641,1),(Cert.S 131,1),(Cert.S 41,1)],1)],1)],1)],1)],1)],1)]),
  (405,2,[(Cert.P 133333333333333355600000000000000933 2 [(Cert.P 59783547687243575928991493399 2 [(Cert.P 1550728391 2 [(Cert.P 155072839 2 [(Cert.S 331,1),(Cert.S 113,1)],1)],1),(Cert.P 288823 2 [(Cert.S 1301,1)],1)],1)],1)]),
  (476,2,[(Cert.P 3404255319148936740425531914893641 2 [(Cert.P 37970020201 2 [(Cert.P 531793 2 [(Cert.S 1231,1)],1)],1),(Cert.S 641,1),(Cert.S 449,1),(Cert.S 353,1)],1)]),
  (1555,2,[(Cert.P 16842105263157897566315789473684331 2 [(Cert.P 59769928151962410133441 2 [(Cert.P 339506365063 2 [(Cert.P 65872403 2 [(Cert.P 326101 2 [(Cert.S 1087,1)],1)],1)],1)],1)],1)]),
  (282,2,[(Cert.P 14416638023025728039484689 2 [(Cert.P 2724973021886677 2 [(Cert.P 20643735014293 2 [(Cert.P 132331634707 2 [(Cert.P 5364941 2 [(Cert.P 38321 2 [(Cert.S 479,1)],1)],1)],1)],1)],1)],1)]),
  (2275,2,[(Cert.P 23069846845054261294852828795783 2 [(Cert.P 5125759933058411 2 [(Cert.P 5719001 3 [(Cert.S 7,1),(Cert.S 5,3),(Cert.S 2,3)],1),(Cert.S 59,1)],1)],1)]),
  (1200,2,[(Cert.P 2512925862404744829969153835039 2 [(Cert.P 1232455878525964973 2 [(Cert.P 353785973 2 [(Cert.P 85621 2 [(Cert.S 1427,1)],1)],1),(Cert.S 251,1)],1)],1)]),
  (1501,2,[(Cert.P 2323707197150043228941610481 2 [(Cert.P 1384797261082505383 2 [(Cert.P 592824299 3 [(Cert.S 107,1),(Cert.S 71,1),(Cert.S 11,1)],1),(Cert.S 7,2)],1)],1)]),
  (1946,2,[(Cert.P 20548279466874892735412647979719 2 [(Cert.P 374878833460722385469 2 [(Cert.P 92040069143383 2 [(Cert.P 6506183 2 [(Cert.P 3253091 2 [(Cert.P 325309 2 [(Cert.P 27109 2 [(Cert.S 251,1)],1)],1)],1)],1),(Cert.S 379,1)],1)],1)],1)]),
  (3735,2,[(Cert.P 470228648680420935049667901016873 2 [(Cert.P 2176984484631578403007721763967 2 [(Cert.P 446286282212295695573538697 2 [(Cert.P 111227659302073603 2 [(Cert.P 153458447 2 [(Cert.P 59159 2 [(Cert.S 2689,1)],1)],1),(Cert.S 43,1)],1)],1)],1)],1)]),
  (900,2,[(Cert.P 101094346298683263477140040943211 2 [(Cert.P 1444204947124046621102000584903 2 [(Cert.P 2150669899844302011725743 2 [(Cert.P 107243395003 2 [(Cert.P 104173 2 [(Cert.S 8681,1)],1),(Cert.S 3,2)],1),(Cert.S 757,1)],1)],1)],1)]),
  (427,2,[(Cert.P 281620727285528263315380011968883 2 [(Cert.P 1725113363 2 [(Cert.P 1559777 3 [(Cert.S 79,1),(Cert.S 2,5)],1)],1),(Cert.P 1065313 5 [(Cert.S 3,5),(Cert.S 2,5)],1),(Cert.S 241,1)],1)]),
  (3144,2,[(Cert.P 1525553012967200873379099923722361 2 [(Cert.P 63023442541274721986799203 2 [(Cert.P 112874942983909 2 [(Cert.P 1300822189 2 [(Cert.P 348559 2 [(Cert.S 43,1),(Cert.S 7,1),(Cert.S 3,1)],1)],1)],1)],1)],1)]),
  (1293,2,[(Cert.P 333333333333333391000000000000002521 2 [(Cert.P 384295053995069192017035769 2 [(Cert.P 786521419 3 [(Cert.S 353,1),(Cert.S 73,1),(Cert.S 3,1)],1),(Cert.P 27066401 3 [(Cert.S 23,1),(Cert.S 5,2),(Cert.S 2,5)],1)],1)],1)]),
  (8,2,[(Cert.P 6329113924050634009493670886075997 2 [(Cert.P 16655274832037772883 2 [(Cert.P 1463299493238251 2 [(Cert.P 2857891 3 [(Cert.S 31,1),(Cert.S 7,1),(Cert.S 5,1),(Cert.S 3,1)],1),(Cert.S 887,1)],1)],1)],1)]),
  (735,2,[(Cert.P 65040650406504076357723577235772853 2 [(Cert.P 18711590776637207 2 [(Cert.P 335561771 2 [(Cert.P 119417 3 [(Cert.S 23,1),(Cert.S 11,1),(Cert.S 2,3)],1)],1)],1),(Cert.S 181,1)],1)]),
  (630,2,[(Cert.P 533333333333333426400000000000004081 2 [(Cert.P 12349293289823641298681 3 [(Cert.P 190391 11 [(Cert.S 79,1),(Cert.S 5,1),(Cert.S 2,1)],1),(Cert.S 661,1),(Cert.S 47,1),(Cert.S 13,1),(Cert.S 2,3)],1)],1)]),
  (769,2,[(Cert.P 4429987917207956590548399279241 2 [(Cert.P 2839735844364074737531025179 2 [(Cert.P 176214722245745026189 2 [(Cert.P 3366448517 2 [(Cert.P 841612129 2 [(Cert.P 1252399 2 [(Cert.P 29819 2 [(Cert.S 877,1)],1)],1)],1)],1),(Cert.S 2,2)],1)],1)],1)]),
  (2770,2,[(Cert.P 1600000000000000280800000000000012597 2 [(Cert.P 578662004375324276147467261 2 [(Cert.P 92500778247712843 2 [(Cert.P 1259091733 2 [(Cert.P 341773 2 [(Cert.S 1499,1)],1)],1)],1)],1)],1)]),
  (2413,2,[(Cert.P 23952095808383237748502994011976237 2 [(Cert.P 9931627990970063722541 2 [(Cert.P 10134314276500065023 2 [(Cert.P 156754569469 2 [(Cert.P 151189 2 [(Cert.S 43,1),(Cert.S 3,1),(Cert.S 2,2)],1),(Cert.S 7,1)],1)],1)],1)],1)]),
  (2144,2,[(Cert.P 5119646130059491191648833232647 2 [(Cert.P 2764511920029707 2 [(Cert.P 1817093 2 [(Cert.P 19751 7 [(Cert.S 5,3),(Cert.S 2,1)],1)],1),(Cert.S 31,1)],1)],1)]),
  (273,2,[(Cert.P 17316017316017319082251082251082387 2 [(Cert.P 387867200374398600371 2 [(Cert.P 3401518248811 2 [(Cert.S 5197,1),(Cert.S 157,1),(Cert.S 11,1)],1)],1)],1)]),
  (1068,2,[(Cert.P 1693678725235770964672825729351 2 [(Cert.P 60216207711013351 2 [(Cert.P 924492341 2 [(Cert.P 175759 2 [(Cert.S 2663,1)],1)],1)],1)],1)]),
  (1021,2,[(Cert.P 27210884353741501442176870748299537 2 [(Cert.P 55776541191229 2 [(Cert.P 4616363 2 [(Cert.P 2308181 2 [(Cert.P 16487 2 [(Cert.S 8243,1)],1)],1)],1),(Cert.S 13,1)],1),(Cert.P 1396789 2 [(Cert.S 41,1),(Cert.S 17,1),(Cert.S 2,2)],1)],1)]),
  (724,2,[(Cert.P 50632911392405072329113924050633317 2 [(Cert.P 324569944823109438007140538786111 2 [(Cert.P 5855716611335826245431 2 [(Cert.P 2726717503567 2 [(Cert.P 56306891 2 [(Cert.P 331217 3 [(Cert.S 127,1),(Cert.S 2,4)],1)],1)],1)],1)],1)],1)]),
  (2989,2,[(Cert.P 2179442193564979369400195713909 2 [(Cert.P 1673656503562406020408627 2 [(Cert.P 278942750593734336734771 2 [(Cert.P 192541169 2 [(Cert.P 20023 3 [(Cert.S 47,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1),(Cert.P 33494611 2 [(Cert.P 10243 2 [(Cert.S 569,1)],1)],1)],1)],1)],1)]),
  (2462,2,[(Cert.P 1429337144899053320707521886725043 2 [(Cert.P 106383181 2 [(Cert.S 191,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,2)],1),(Cert.P 18162317 2 [(Cert.P 4540579 2 [(Cert.P 108109 2 [(Cert.S 7,1),(Cert.S 3,3),(Cert.S 2,2)],1)],1)],1),(Cert.S 29,1)],1)]),
  (163,2,[(Cert.P 24694542558434981949374113 2 [(Cert.P 3633937300167121 2 [(Cert.P 23924267 2 [(Cert.P 11962133 3 [(Cert.S 59,1),(Cert.S 13,1),(Cert.S 7,1)],1)],1),(Cert.S 3,3)],1)],1)]),
  (1176,2,[(Cert.P 928400217082257883673 2 [(Cert.P 754454017 5 [(Cert.S 17,1),(Cert.S 3,2),(Cert.S 2,9)],1),(Cert.S 271,1)],1)]),
  (1499,2,[(Cert.P 727272727272727404363636363636369661 2 [(Cert.P 236489721967091988487 2 [(Cert.P 2791109 2 [(Cert.S 3307,1)],1),(Cert.S 479,1),(Cert.S 307,1)],1)],1)]),
  (1002,2,[(Cert.P 533333333333333430133333333333337759 2 [(Cert.P 3790193821036523943128141715347 2 [(Cert.P 238273268911519 2 [(Cert.P 333573103 2 [(Cert.S 631,1),(Cert.S 43,1)],1)],1),(Cert.S 19,1)],1)],1)]),
  (315,2,[(Cert.P 3354297693920336040251572327044053 2 [(Cert.P 5193827077893831922451 2 [(Cert.P 294679372488707 2 [(Cert.P 1723613891 5 [(Cert.P 24683 2 [(Cert.S 41,1),(Cert.S 7,1)],1),(Cert.S 5,1)],1)],1)],1)],1)]),
  (874,2,[(Cert.P 98252336563378915785466023113863 2 [(Cert.P 192885054316472422813 2 [(Cert.P 1513217178259 2 [(Cert.P 810913 2 [(Cert.S 8447,1)],1),(Cert.S 19,1)],1)],1)],1)]),
  (561,2,[(Cert.P 1633607388896238942163 2 [(Cert.P 272267898149373157027 2 [(Cert.P 1281823 2 [(Cert.P 213637 2 [(Cert.S 937,1)],1)],1),(Cert.P 399691 2 [(Cert.S 4441,1)],1)],1)],1)]),
  (264,2,[(Cert.P 12074888458217869428193657061093 2 [(Cert.P 499999993 2 [(Cert.P 672043 2 [(Cert.P 16001 3 [(Cert.S 2,7)],1)],1)],1),(Cert.P 53733707 2 [(Cert.P 2066681 3 [(Cert.S 11,2),(Cert.S 7,1),(Cert.S 2,3)],1)],1)],1)]),
  (1697,2,[(Cert.P 36245016310257346284885828198623 2 [(Cert.P 8611701067935213678329 2 [(Cert.P 1076462633491901709791 2 [(Cert.P 1925665847779 2 [(Cert.P 2675227 2 [(Cert.P 445871 2 [(Cert.P 44587 2 [(Cert.S 2477,1)],1)],1)],1)],1)],1)],1)],1)]),
  (532,2,[(Cert.P 4000000000000000738000000000000034173 2 [(Cert.P 174018485031087697488930193 5 [(Cert.P 3011119 6 [(Cert.S 43,1),(Cert.S 11,1),(Cert.S 3,1),(Cert.S 2,1)],1),(Cert.S 557,1),(Cert.S 59,1),(Cert.S 17,1),(Cert.S 2,4)],1)],1)]),
  (657,2,[(Cert.P 708089927420782570366436537440261 2 [(Cert.P 2322860926758056256769 11 [(Cert.P 136260979 2 [(Cert.P 19427 2 [(Cert.S 883,1)],1)],1),(Cert.S 283,1),(Cert.S 2,8)],1)],1)]),
  (1942,2,[(Cert.P 16359918200409000989775051124744519 2 [(Cert.P 11365174181480370655039570681 2 [(Cert.P 181392237608225116607 2 [(Cert.P 6694600076051 2 [(Cert.P 23209 2 [(Cert.S 967,1)],1),(Cert.S 599,1)],1)],1)],1)],1)]),
  (565,2,[(Cert.P 48192771084337358361445783132530539 2 [(Cert.P 1048697727461677442430977 2 [(Cert.P 982839610819860247 2 [(Cert.P 13347311 2 [(Cert.P 70249 2 [(Cert.S 2927,1)],1)],1),(Cert.P 386041 2 [(Cert.S 3217,1)],1)],1)],1)],1)]),
  (2608,2,[(Cert.P 33898305084745769033898305084746063 2 [(Cert.P 180318108388075558261 2 [(Cert.P 20327238697 5 [(Cert.S 479,1),(Cert.S 103,1),(Cert.S 2,3)],1)],1)],1)]),
  (3677,2,[(Cert.P 137438152831225974024189114898297 2 [(Cert.P 32726656039015176369727 2 [(Cert.P 710514285553957 3 [(Cert.P 6617363 2 [(Cert.S 7369,1)],1),(Cert.S 13,1)],1)],1)],1)]),
  (738,2,[(Cert.P 68376068376068388888888888888889493 2 [(Cert.P 382174101142040672464547 2 [(Cert.P 18056038039404737431 2 [(Cert.P 601867934646824581 2 [(Cert.P 3781052485531 2 [(Cert.P 13999 2 [(Cert.S 2333,1)],1),(Cert.S 41,1),(Cert.S 17,1)],1)],1)],1)],1)],1)]),
  (805,2,[(Cert.P 30526195291334382050597168695387 2 [(Cert.P 52831914032642198586707 2 [(Cert.P 9845587580027 2 [(Cert.S 7177,1),(Cert.S 251,1),(Cert.S 71,1)],1)],1)],1)]),
  (1124,2,[(Cert.P 4000000000000000754000000000000035813 2 [(Cert.P 155690487311225313482796201152111 2 [(Cert.P 22012013187728107777 2 [(Cert.P 95075235287 2 [(Cert.P 1128811 5 [(Cert.S 191,1),(Cert.S 5,1),(Cert.S 3,1)],1)],1)],1)],1)],1)]),
  (459,2,[(Cert.P 70059889372210363262543857 2 [(Cert.P 4321932872941561 2 [(Cert.P 6592219 2 [(Cert.S 449,1),(Cert.S 3,1),(Cert.S 2,1)],1),(Cert.S 739,1)],1)],1)]),
  (2776,2,[(Cert.P 1106810537279039321104552643783 2 [(Cert.P 7728800031276897065098897 5 [(Cert.P 834605287 2 [(Cert.P 385321 7 [(Cert.S 13,2),(Cert.S 2,3)],1)],1),(Cert.S 31,1),(Cert.S 3,2),(Cert.S 2,4)],1)],1)]),
  (3257,2,[(Cert.P 106820048862694971558360839941 2 [(Cert.P 90271134245152249 2 [(Cert.P 10630328551 3 [(Cert.S 269,1),(Cert.S 109,1),(Cert.S 5,2)],1)],1)],1)]),
  (438,2,[(Cert.P 1011250158007837381367715838705609 2 [(Cert.P 67285969723751369 2 [(Cert.P 8410746215468921 3 [(Cert.P 29673317 2 [(Cert.S 5009,1),(Cert.S 2,2)],1),(Cert.S 2,3)],1)],1)],1)]),
  (159,2,[(Cert.P 54197051142512125103161546363 2 [(Cert.P 5145033390663907288589 2 [(Cert.P 614561585797963 2 [(Cert.S 401,1),(Cert.S 137,1),(Cert.S 41,1),(Cert.S 11,1),(Cert.S 3,2)],1)],1)],1)]),
  (610,2,[(Cert.P 55505831581430534673799166024881 2 [(Cert.P 75064601625793337 2 [(Cert.P 29737039 2 [(Cert.P 4956173 2 [(Cert.P 95311 2 [(Cert.S 353,1)],1)],1)],1),(Cert.S 877,1)],1)],1)]),
  (361,2,[(Cert.P 14949582532907771420883071840219 2 [(Cert.P 577343903395107563944769 2 [(Cert.P 187514473213 2 [(Cert.S 577,1),(Cert.S 109,1),(Cert.S 11,1)],1),(Cert.S 73,1)],1)],1)]),
  (2106,2,[(Cert.P 82546561419800872310787803745551 2 [(Cert.P 239900463281 2 [(Cert.P 27479 2 [(Cert.S 1249,1)],1),(Cert.S 61,1)],1),(Cert.S 71,1),(Cert.S 37,2)],1)]),
  (3001,2,[(Cert.P 7100469873593886445735546549793 2 [(Cert.P 347025581017 2 [(Cert.P 14358887 2 [(Cert.S 6691,1)],1)],1),(Cert.P 192644579 2 [(Cert.P 16519 2 [(Cert.S 2753,1)],1)],1)],1)]),
  (634,2,[(Cert.P 8000000000000001548000000000000075201 2 [(Cert.P 377899701491637015136301 2 [(Cert.P 415000016699 2 [(Cert.P 10921053071 2 [(Cert.S 1699,1),(Cert.S 443,1)],1)],1),(Cert.S 941,1)],1)],1)]),
  (957,2,[(Cert.P 37873004714005562843741900207 2 [(Cert.P 1447871794032915686251 2 [(Cert.P 11743 3 [(Cert.S 19,1),(Cert.S 3,1),(Cert.S 2,1)],1),(Cert.S 499,1),(Cert.S 37,1),(Cert.S 5,4)],1)],1)]),
  (2878,2,[(Cert.P 15779092702169628315581854043392657 2 [(Cert.P 1756402060742477 2 [(Cert.P 9926989243 2 [(Cert.S 229,1),(Cert.S 73,1),(Cert.S 19,1)],1)],1),(Cert.S 821,1)],1)]),
  (2121,2,[(Cert.P 502197112366603989956057752667927 2 [(Cert.P 54679462576600038139 2 [(Cert.P 3509336209 13 [(Cert.S 191,1),(Cert.S 149,1),(Cert.S 2,4)],1),(Cert.S 167,1)],1)],1)]),
  (2592,2,[(Cert.P 5200126883095948557744808973339 2 [(Cert.P 29730238043923 3 [(Cert.P 1921919 2 [(Cert.P 56527 2 [(Cert.S 9421,1)],1)],1),(Cert.S 13,1)],1),(Cert.S 239,1)],1)]),
  (65,2,[(Cert.P 3378378378378379040540540540540573 2 [(Cert.P 25761435493931331743 2 [(Cert.P 42575879 2 [(Cert.P 26249 2 [(Cert.S 193,1)],1)],1),(Cert.S 211,1)],1)],1)]),
  (1618,2,[(Cert.P 52980132450331136238410596026490583 2 [(Cert.P 72437367586390151710308553 2 [(Cert.P 143724935687282047044263 2 [(Cert.P 170694697965893167511 2 [(Cert.P 7406779 2 [(Cert.P 1234463 2 [(Cert.P 617231 2 [(Cert.P 61723 5 [(Cert.S 3,5),(Cert.S 2,1)],1)],1)],1)],1),(Cert.P 120413 2 [(Cert.P 30103 3 [(Cert.S 29,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)],1)],1)],1)]),
  (1053,2,[(Cert.P 15724828497796419918181697 2 [(Cert.P 3365759524357110427693 2 [(Cert.P 196312375487 5 [(Cert.S 107,1),(Cert.S 101,1),(Cert.S 37,1),(Cert.S 2,1)],1)],1)],1)]),
  (1352,2,[(Cert.P 533049040511727184168443496801711 2 [(Cert.P 468183839001160133 2 [(Cert.P 1158870888616733 2 [(Cert.P 21435299 2 [(Cert.P 10903 3 [(Cert.S 23,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1),(Cert.S 2,2)],1)],1)],1)]),
  (1155,2,[(Cert.P 193868896158972533236398885253849 2 [(Cert.P 4308186777474611 2 [(Cert.P 11571504331 2 [(Cert.P 1699193 2 [(Cert.P 19309 2 [(Cert.S 1609,1)],1)],1)],1)],1),(Cert.S 229,1)],1)]),
  (760,2,[(Cert.P 2127306151402633238159 2 [(Cert.P 1057257723730471 2 [(Cert.P 35241924124349 2 [(Cert.P 7422477701 2 [(Cert.P 6747707 2 [(Cert.S 6101,1)],1)],1)],1)],1)],1)]),
  (3545,2,[(Cert.P 17845750257648022896097580562409 2 [(Cert.P 5755348288484737 2 [(Cert.P 14987886167929 2 [(Cert.P 5836404271 2 [(Cert.P 17707 2 [(Cert.S 227,1)],1),(Cert.S 5,1)],1)],1)],1)],1)]),
  (2160,2,[(Cert.P 83437630371297471798080934501461 2 [(Cert.P 56569369535963483 2 [(Cert.P 1532204567 2 [(Cert.P 10790173 2 [(Cert.S 17,1),(Cert.S 3,5)],1)],1)],1)],1)]),
  (1969,2,[(Cert.P 1964636542239686051080550098231847 2 [(Cert.P 39057928444290338269 2 [(Cert.P 161836773779 2 [(Cert.P 80918386889 2 [(Cert.P 1262929 7 [(Cert.S 83,1),(Cert.S 2,4)],1)],1)],1)],1)],1)])
]

private lemma chunk3_len : chunk3.length = 100 := by decide

private lemma chunk3_ok : checkChunkAux 301 chunk3 = true := by
  decide +kernel

private def chunk4 : List Entry := [
  (910,2,[(Cert.P 29235337505252545366437456139 2 [(Cert.P 16187894521180811387839123 2 [(Cert.P 5620026019 2 [(Cert.P 183697 5 [(Cert.S 43,1),(Cert.S 2,4)],1)],1),(Cert.P 1784929 2 [(Cert.P 18593 3 [(Cert.S 7,1),(Cert.S 2,5)],1)],1)],1)],1)]),
  (613,2,[(Cert.P 2000000000000000402000000000000020277 2 [(Cert.P 598162549 2 [(Cert.P 97931 2 [(Cert.S 1399,1)],1)],1),(Cert.P 255028981 2 [(Cert.P 4250483 2 [(Cert.S 4259,1)],1)],1),(Cert.S 11,1)],1)]),
  (1348,2,[(Cert.P 7005253940455342917688266199649809 2 [(Cert.P 1451639101896807921803 2 [(Cert.P 184163986012339 2 [(Cert.P 359291 2 [(Cert.S 31,1),(Cert.S 19,1),(Cert.S 5,1)],1),(Cert.P 16189 2 [(Cert.S 19,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (1945,2,[(Cert.P 95170116583392833880561503687843 2 [(Cert.P 213385911621957026638030277327 2 [(Cert.P 2013929842344922499 2 [(Cert.P 320791628280491 2 [(Cert.P 32079162828049 2 [(Cert.P 188653 2 [(Cert.S 79,1),(Cert.S 3,1),(Cert.S 2,2)],1),(Cert.S 281,1)],1)],1)],1)],1)],1)]),
  (3276,2,[(Cert.P 53333333333333344133333333333333891 2 [(Cert.P 919156137233033459 2 [(Cert.P 787159999 2 [(Cert.P 470227 2 [(Cert.S 719,1)],1)],1),(Cert.S 11,2)],1)],1)]),
  (1917,2,[(Cert.P 2164502164502164941558441558441581 2 [(Cert.P 497810381039 2 [(Cert.P 248905190519 2 [(Cert.P 124452595259 2 [(Cert.P 2145734401 7 [(Cert.S 23,1),(Cert.S 5,2),(Cert.S 2,8)],1)],1)],1)],1),(Cert.S 283,1),(Cert.S 67,1),(Cert.S 23,1)],1)]),
  (1190,2,[(Cert.P 82474226804123728123711340206186427 2 [(Cert.P 18176047412814132143 2 [(Cert.P 3499431538855243 2 [(Cert.P 22000961 3 [(Cert.S 197,1),(Cert.S 2,6)],1),(Cert.S 113,1)],1)],1)],1)]),
  (843,2,[(Cert.P 7597340930674265557454890788224201 2 [(Cert.P 7387674743496825997 2 [(Cert.P 615639561958068833 2 [(Cert.P 429983155157 2 [(Cert.P 616223 2 [(Cert.S 5051,1)],1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (880,2,[(Cert.P 4347826086956522628260869565217437 2 [(Cert.P 194326388078247914149 2 [(Cert.P 163574400739265921 3 [(Cert.P 60729611 2 [(Cert.S 8713,1)],1),(Cert.S 2,7)],1)],1)],1)]),
  (1177,2,[(Cert.P 43010752688172051827956989247312283 2 [(Cert.P 255991436160031112719 2 [(Cert.P 30262619303141 2 [(Cert.P 32999 2 [(Cert.S 2357,1)],1),(Cert.S 29,2)],1)],1)],1)]),
  (1422,2,[(Cert.P 298184800029818541279958254127999 2 [(Cert.P 9742690976599965408088553033 2 [(Cert.P 318222203311992598905427 2 [(Cert.P 1052250051000121 2 [(Cert.P 1252678632143 2 [(Cert.P 3890306311 2 [(Cert.P 11788807 2 [(Cert.P 1964801 3 [(Cert.S 5,2),(Cert.S 2,8)],1)],1)],1)],1)],1)],1)],1)],1)]),
  (115,2,[(Cert.P 70796460176991165026548672566372433 2 [(Cert.P 396017038360615824679753159 2 [(Cert.P 24841113935554875466049 2 [(Cert.P 22210265677687 2 [(Cert.P 3701710946281 11 [(Cert.S 971,1),(Cert.S 53,1),(Cert.S 5,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (254,2,[(Cert.P 131147540983606584459016393442624351 2 [(Cert.P 8288416782223245556367 2 [(Cert.P 94515203037061 3 [(Cert.S 863,1),(Cert.S 367,1),(Cert.S 13,1),(Cert.S 3,2)],1)],1)],1)]),
  (615,2,[(Cert.P 59259259259259271525925925925926563 2 [(Cert.P 17725644365394012432349 2 [(Cert.P 149826253215285631 2 [(Cert.P 7593594583 2 [(Cert.S 787,1),(Cert.S 37,1),(Cert.S 7,2)],1)],1)],1)],1)]),
  (1302,2,[(Cert.P 54421768707483004489795918367347529 2 [(Cert.P 1123080656256409755737617 2 [(Cert.P 1601582152920017563 2 [(Cert.P 8778557 2 [(Cert.P 2194639 2 [(Cert.P 365773 2 [(Cert.S 17,1),(Cert.S 11,1),(Cert.S 2,2)],1)],1)],1),(Cert.S 557,1)],1)],1)],1)]),
  (1315,2,[(Cert.P 22888860277813546382844799221779 2 [(Cert.P 59722270969 2 [(Cert.P 779827 2 [(Cert.P 129971 2 [(Cert.S 41,1),(Cert.S 5,1),(Cert.S 2,1)],1)],1)],1),(Cert.P 35589419 2 [(Cert.P 773683 2 [(Cert.S 13,2),(Cert.S 7,1)],1)],1)],1)]),
  (1270,2,[(Cert.P 16293279022403262052953156822810769 2 [(Cert.P 40739975058258847074182153 2 [(Cert.P 5092496882282355884272769 2 [(Cert.P 7343032521193 2 [(Cert.P 3584303 2 [(Cert.P 43711 11 [(Cert.S 31,1),(Cert.S 5,1),(Cert.S 3,1)],1)],1)],1)],1)],1)],1)]),
  (1129,2,[(Cert.P 411819211366210319777617625862251 2 [(Cert.P 3188362102735958717186333 2 [(Cert.P 3500201017752473 2 [(Cert.P 24137417 2 [(Cert.P 177481 11 [(Cert.S 17,1),(Cert.S 3,2),(Cert.S 2,3)],1)],1),(Cert.S 11,1)],1)],1)],1)]),
  (1690,2,[(Cert.P 31698860822189209216443784051511 2 [(Cert.P 3169886082218920921644378405151 2 [(Cert.P 10303546504855910683063151 2 [(Cert.P 332726323954069 2 [(Cert.P 51512353 2 [(Cert.P 18503 3 [(Cert.S 29,2)],1)],1)],1)],1)],1)],1)]),
  (501,2,[(Cert.P 53333333333333344533333333333333923 2 [(Cert.P 15717404215682868520573787417 2 [(Cert.P 1211401630572306157 2 [(Cert.P 119354759087 2 [(Cert.P 679751 2 [(Cert.S 2719,1)],1)],1)],1)],1)],1)]),
  (1948,2,[(Cert.P 18099547511312221004524886877828257 2 [(Cert.P 389210622052127 2 [(Cert.P 424103 2 [(Cert.P 30293 2 [(Cert.S 7573,1)],1)],1),(Cert.S 313,1)],1),(Cert.S 431,1)],1)]),
  (1337,2,[(Cert.P 663450275763148726582953401 2 [(Cert.P 28482974774479 2 [(Cert.P 9828493711 2 [(Cert.P 341623 2 [(Cert.P 18979 2 [(Cert.S 3163,1)],1)],1)],1)],1)],1)]),
  (834,2,[(Cert.P 365246769848879226224718075149527 2 [(Cert.P 1882974829019884329339773 2 [(Cert.P 5467271317 2 [(Cert.S 331,1),(Cert.S 113,1),(Cert.S 13,1)],1),(Cert.S 421,1)],1)],1)]),
  (3615,2,[(Cert.P 533333333333333446400000000000006113 2 [(Cert.P 1914951719 7 [(Cert.S 257,1),(Cert.S 101,1),(Cert.S 2,1)],1),(Cert.P 19169329 2 [(Cert.P 21019 2 [(Cert.S 31,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1),(Cert.S 349,1)],1)]),
  (644,2,[(Cert.P 4236820138554638406399293 2 [(Cert.P 3053730818267 2 [(Cert.P 644518957 2 [(Cert.P 91499 2 [(Cert.S 4159,1)],1)],1)],1)],1)]),
  (3367,2,[(Cert.P 615384615384615515692307692307699417 2 [(Cert.P 427169290958921765777344301 2 [(Cert.P 4271692909589217657773443 2 [(Cert.P 460725041360063 2 [(Cert.P 61446391219 2 [(Cert.P 34913 2 [(Cert.S 1091,1)],1),(Cert.S 3,2)],1)],1)],1)],1)],1)]),
  (1152,2,[(Cert.P 4040404040404041266666666666666713 2 [(Cert.P 10582010582010583 2 [(Cert.P 333667 2 [(Cert.S 37,1),(Cert.S 3,3)],1),(Cert.S 37,1),(Cert.S 19,1)],1),(Cert.S 283,1)],1)]),
  (415,2,[(Cert.P 16771488469601680737945492662473987 2 [(Cert.P 14711009739740227741 2 [(Cert.P 5172538462529 2 [(Cert.P 4754171381 2 [(Cert.P 117503 2 [(Cert.S 11,1),(Cert.S 7,2)],1)],1)],1)],1)],1)]),
  (180,2,[(Cert.P 6837606837606839073504273504273583 2 [(Cert.P 361499725894166400403969 2 [(Cert.P 34203078628932023 2 [(Cert.P 2000060501 2 [(Cert.S 457,1),(Cert.S 5,3)],1)],1)],1)],1)]),
  (141,2,[(Cert.P 338335625557196556081667453297 2 [(Cert.P 437948393 2 [(Cert.P 7820507 2 [(Cert.S 197,1),(Cert.S 23,1)],1)],1),(Cert.P 45133573 2 [(Cert.P 20113 2 [(Cert.S 419,1)],1)],1)],1)]),
  (1106,2,[(Cert.P 1142857142857143103428571428571441919 2 [(Cert.P 2789977547974459136472791 2 [(Cert.P 4164145593991730054437 2 [(Cert.P 272855753 3 [(Cert.S 641,1),(Cert.S 13,1),(Cert.S 2,3)],1),(Cert.S 809,1)],1)],1)],1)]),
  (387,2,[(Cert.P 533333333333333448533333333333339567 2 [(Cert.P 62638112143674304116020816837 2 [(Cert.P 597669097970252128888409 2 [(Cert.P 14226454523219 2 [(Cert.P 5158250371 3 [(Cert.S 149,1),(Cert.S 13,1),(Cert.S 7,1),(Cert.S 3,3)],1)],1)],1)],1)],1)]),
  (2740,2,[(Cert.P 12779552715654954843450479233226989 2 [(Cert.P 10544319979534982087915359 2 [(Cert.P 465949496805797 2 [(Cert.P 2197874984933 2 [(Cert.P 193513 2 [(Cert.S 733,1)],1),(Cert.S 11,1)],1)],1)],1)],1)]),
  (757,2,[(Cert.P 222222222222222270444444444444447071 2 [(Cert.P 103758197136569057 2 [(Cert.P 208352779 2 [(Cert.S 419,1),(Cert.S 179,1)],1),(Cert.S 71,1)],1),(Cert.S 199,1)],1)]),
  (426,2,[(Cert.P 106666666666666689866666666666667931 2 [(Cert.P 55069544367383247883 2 [(Cert.P 6587389 2 [(Cert.S 4463,1)],1),(Cert.S 281,1),(Cert.S 53,1)],1)],1)]),
  (427,2,[(Cert.P 14052270934809761662945742425387 2 [(Cert.P 718622938080415679327 2 [(Cert.P 286646394029 2 [(Cert.P 71661598507 2 [(Cert.P 32367479 2 [(Cert.P 113173 2 [(Cert.S 9431,1)],1)],1)],1)],1)],1)],1)]),
  (128,2,[(Cert.P 2000000000000000437000000000000023887 2 [(Cert.P 510312415490828852553455311 2 [(Cert.P 974361222721 2 [(Cert.P 4076143 2 [(Cert.S 43,1),(Cert.S 37,1),(Cert.S 7,1)],1)],1),(Cert.S 47,1)],1)],1)]),
  (1185,2,[(Cert.P 50301485569810715372351993 2 [(Cert.P 33581389059803723 2 [(Cert.P 713189 2 [(Cert.P 25471 2 [(Cert.S 283,1)],1)],1),(Cert.S 227,1),(Cert.S 2,1)],1)],1)]),
  (1050,2,[(Cert.P 2000267535782911403400204777389 2 [(Cert.P 41705297570696351959 3 [(Cert.P 8269931 2 [(Cert.P 28517 2 [(Cert.S 7129,1)],1)],1),(Cert.S 67,1),(Cert.S 3,3)],1)],1)]),
  (3173,2,[(Cert.P 4000000000000000880000000000000049193 2 [(Cert.P 360609320969409269 2 [(Cert.P 213257521 31 [(Cert.S 17,1),(Cert.S 7,1),(Cert.S 3,2),(Cert.S 2,4)],1),(Cert.S 73,1)],1),(Cert.S 89,1)],1)]),
  (2992,2,[(Cert.P 500000000000000110250000000000006171 2 [(Cert.P 30755168559852332764157680519 2 [(Cert.P 89099117 2 [(Cert.S 7211,1),(Cert.S 2,2)],1),(Cert.P 4673023 2 [(Cert.S 73,1),(Cert.S 47,1)],1)],1)],1)]),
  (39,2,[(Cert.P 9210424819331762688799317507521 2 [(Cert.P 1367989056087551 2 [(Cert.P 37159 2 [(Cert.S 563,1)],1),(Cert.S 6871,1)],1),(Cert.S 191,1)],1)]),
  (1060,2,[(Cert.P 166687502604492265116472892444891 2 [(Cert.P 831034387987719847039 2 [(Cert.P 2715798653554640023 2 [(Cert.P 230707965227 2 [(Cert.P 31153 10 [(Cert.S 11,1),(Cert.S 3,1),(Cert.S 2,4)],1),(Cert.S 139,1)],1)],1)],1)],1)]),
  (1185,2,[(Cert.P 547979735709373589020678015327 2 [(Cert.P 9097515285542610303494339 2 [(Cert.P 349904434059331165519013 2 [(Cert.P 11714565287 2 [(Cert.P 1481731 2 [(Cert.P 49391 2 [(Cert.S 449,1)],1)],1)],1),(Cert.S 277,1)],1)],1)],1)]),
  (1276,2,[(Cert.P 222370778256029424657305783447 2 [(Cert.P 145500340087451 2 [(Cert.P 255419 2 [(Cert.P 127709 2 [(Cert.S 4561,1)],1)],1),(Cert.S 5,2),(Cert.S 2,1)],1),(Cert.P 406579 2 [(Cert.P 67763 2 [(Cert.S 1993,1)],1)],1)],1)]),
  (1745,2,[(Cert.P 800000000000000178400000000000010033 2 [(Cert.P 9057971278683584604720493 2 [(Cert.P 714234561641175919 2 [(Cert.P 17005584800980379 2 [(Cert.P 142105819 2 [(Cert.P 23684303 2 [(Cert.P 25577 3 [(Cert.S 23,1),(Cert.S 2,3)],1)],1)],1)],1)],1)],1)],1)]),
  (762,2,[(Cert.P 398903016704063913637496883570187 2 [(Cert.P 15876036241612457 3 [(Cert.P 7459997 2 [(Cert.S 9467,1)],1),(Cert.S 7,3)],1),(Cert.S 31,1)],1)]),
  (73,2,[(Cert.P 35697074624734511003623253074411 2 [(Cert.P 2903440526132166417317 2 [(Cert.P 3858515788054591 2 [(Cert.S 179,1),(Cert.S 127,1),(Cert.S 13,1),(Cert.S 5,1),(Cert.S 3,4)],1)],1)],1)]),
  (1208,2,[(Cert.P 15037593984962409390977443609022747 2 [(Cert.P 8405228067359529733 2 [(Cert.P 853149418124191 2 [(Cert.P 116681 2 [(Cert.S 2917,1)],1),(Cert.S 743,1)],1)],1)],1)]),
  (903,2,[(Cert.P 13752764243295692550519047459 2 [(Cert.P 341717543191762971488323 2 [(Cert.P 100645056390666253 2 [(Cert.P 2006000486141 2 [(Cert.P 33091397 2 [(Cert.S 8963,1)],1)],1)],1)],1)],1)]),
  (2500,2,[(Cert.P 3265306122448980328163265306122491 2 [(Cert.P 133548604781 2 [(Cert.P 609199 2 [(Cert.P 101533 2 [(Cert.S 8461,1)],1)],1)],1),(Cert.S 409,1),(Cert.S 163,1),(Cert.S 7,2)],1)]),
  (235,2,[(Cert.P 5809731299927379671750181554103197 2 [(Cert.P 13908062021639598566877128329 2 [(Cert.P 171120312127 2 [(Cert.P 739187 2 [(Cert.S 1427,1)],1)],1),(Cert.S 719,1)],1)],1)]),
  (202,2,[(Cert.P 1236687254933029800607368028079 2 [(Cert.P 1290216171452500847 2 [(Cert.P 37947534454485319 2 [(Cert.P 16787767 2 [(Cert.P 2797961 2 [(Cert.S 6359,1)],1)],1),(Cert.S 461,1)],1)],1)],1)]),
  (2443,2,[(Cert.P 18932177839412538819247398600439 2 [(Cert.P 70897341678786316390531 2 [(Cert.P 8350688065816998397 3 [(Cert.P 9286021 2 [(Cert.S 23,1),(Cert.S 5,1),(Cert.S 3,2),(Cert.S 2,2)],1),(Cert.S 29,1),(Cert.S 11,2)],1)],1)],1)]),
  (2314,2,[(Cert.P 5661712668082096121726822363765113 2 [(Cert.P 201800423014046767954334985877 2 [(Cert.P 604967843460500089337 2 [(Cert.P 22482905923 3 [(Cert.S 37,1),(Cert.S 29,1),(Cert.S 19,1),(Cert.S 3,2)],1),(Cert.S 227,1)],1)],1)],1)]),
  (1773,2,[(Cert.P 1060726597719438056748872977989937 2 [(Cert.P 10880586305180515106975966047 2 [(Cert.P 9429038989154337599 2 [(Cert.P 125796149 2 [(Cert.P 31449037 2 [(Cert.S 523,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1),(Cert.S 173,1)],1)],1)],1)]),
  (2010,2,[(Cert.P 2666666666666667276000000000000035143 2 [(Cert.P 15571626486245085644315500477 2 [(Cert.P 380177616537813331 2 [(Cert.P 14417050304809 7 [(Cert.S 617,1),(Cert.S 41,1),(Cert.S 3,4),(Cert.S 2,3)],1)],1)],1)],1)]),
  (689,2,[(Cert.P 151765605004288741044738489461 2 [(Cert.P 23996623754872666237 2 [(Cert.P 1003914636293 2 [(Cert.P 235699 2 [(Cert.S 163,1),(Cert.S 3,1)],1),(Cert.S 331,1)],1)],1)],1)]),
  (226,2,[(Cert.P 30900796854298887324106870405921 2 [(Cert.P 6594491527521479 2 [(Cert.P 471035109108677 2 [(Cert.P 5004929 3 [(Cert.S 61,1),(Cert.S 2,7)],1),(Cert.S 163,1)],1)],1)],1)]),
  (1197,2,[(Cert.P 1333333333333333640000000000000017733 2 [(Cert.P 23973901508504360053 2 [(Cert.P 1059111953 2 [(Cert.P 421621 2 [(Cert.S 7027,1)],1)],1),(Cert.S 131,1)],1)],1)]),
  (1522,2,[(Cert.P 888888888888889093777777777777789669 2 [(Cert.P 3824956439909948341 3 [(Cert.P 764809 2 [(Cert.S 2897,1)],1),(Cert.S 127,1),(Cert.S 5,1),(Cert.S 3,2)],1)],1)]),
  (2523,2,[(Cert.P 2986188876446435926838372527062377 2 [(Cert.P 373273609555804490854796565882797 2 [(Cert.P 15188215712114107387 2 [(Cert.P 29404988579 2 [(Cert.S 2251,1),(Cert.S 103,1)],1)],1)],1)],1)]),
  (2062,2,[(Cert.P 3787618747765897631081199444167 2 [(Cert.P 89672441977987475177 2 [(Cert.P 49379098005499711 2 [(Cert.P 5242894199 2 [(Cert.S 499,1),(Cert.S 199,1)],1)],1)],1)],1)]),
  (287,2,[(Cert.P 62660076915244427999655369576967 2 [(Cert.P 145213644463410961 2 [(Cert.P 7469837678159 3 [(Cert.P 50777 2 [(Cert.S 577,1)],1),(Cert.S 43,1),(Cert.S 19,1)],1)],1)],1)]),
  (408,2,[(Cert.P 52119980194407538243035467646523 2 [(Cert.P 2895554455244863235724192647029 2 [(Cert.P 35393614621 14 [(Cert.S 163,1),(Cert.S 13,1),(Cert.S 7,1),(Cert.S 5,1),(Cert.S 2,2)],1),(Cert.P 5464331 2 [(Cert.S 449,1),(Cert.S 5,1),(Cert.S 2,1)],1)],1)],1)]),
  (493,2,[(Cert.P 710002386026918623632457393 2 [(Cert.P 461963779 2 [(Cert.P 76993963 2 [(Cert.S 149,1),(Cert.S 71,1)],1)],1),(Cert.P 35251 3 [(Cert.S 5,3),(Cert.S 3,1)],1),(Cert.S 229,1)],1)]),
  (232,2,[(Cert.P 3508771929824562222807017543859697 11 [(Cert.P 1292723961890869 2 [(Cert.P 72481 11 [(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,5)],1),(Cert.S 13,2),(Cert.S 3,2)],1),(Cert.S 3,2),(Cert.S 2,4)],1)]),
  (1423,2,[(Cert.P 3191065017949741472676505783805389 2 [(Cert.P 8116125991159694708021 2 [(Cert.P 661242163649167 2 [(Cert.P 21193223 2 [(Cert.P 10596611 2 [(Cert.S 83,1),(Cert.S 17,1),(Cert.S 5,1)],1)],1),(Cert.S 11,1)],1)],1)],1)]),
  (282,2,[(Cert.P 698263070611853179366326263419753 2 [(Cert.P 13566010608943270523 2 [(Cert.P 7472989 5 [(Cert.S 61,1),(Cert.S 41,1),(Cert.S 3,2)],1),(Cert.S 79,1),(Cert.S 11,1)],1)],1)]),
  (1037,2,[(Cert.P 1000000000000000235000000000000013871 2 [(Cert.P 159633181593852973628628731 2 [(Cert.P 411386612295161 3 [(Cert.S 853,1),(Cert.S 257,1),(Cert.S 71,1),(Cert.S 2,3)],1)],1)],1)]),
  (1012,2,[(Cert.P 5997001499250376224887556221889139 2 [(Cert.P 8304264461300369 2 [(Cert.P 107089519 2 [(Cert.P 26759 2 [(Cert.S 787,1)],1)],1)],1),(Cert.S 173,1)],1)]),
  (1749,2,[(Cert.P 4978970075145107034164447913127 2 [(Cert.P 74045538133088055592701703 2 [(Cert.P 3049223426441 2 [(Cert.S 2221,1),(Cert.S 313,1),(Cert.S 53,1)],1),(Cert.S 317,1)],1)],1)]),
  (2240,2,[(Cert.P 3136202121954356456028878149139 2 [(Cert.P 86126807759723 2 [(Cert.P 812517054337 2 [(Cert.P 54254611 2 [(Cert.S 83,1),(Cert.S 3,5)],1)],1)],1),(Cert.S 619,1)],1)]),
  (25,2,[(Cert.P 14791213242795087978598593559 2 [(Cert.P 181577900696623 2 [(Cert.P 30262983449437 3 [(Cert.P 10273 2 [(Cert.S 107,1)],1),(Cert.S 347,1),(Cert.S 3,3)],1)],1)],1)]),
  (3378,2,[(Cert.P 584923594355487453388901074797113 2 [(Cert.P 1854756661479680582159 2 [(Cert.P 15932533998859 2 [(Cert.P 2655422333143 2 [(Cert.P 51336317 2 [(Cert.P 346867 2 [(Cert.S 4447,1)],1)],1)],1)],1)],1)],1)]),
  (403,2,[(Cert.P 5868266101488670173876427 2 [(Cert.P 37042643171 2 [(Cert.P 10079 2 [(Cert.S 5039,1)],1),(Cert.S 17,1),(Cert.S 13,1)],1),(Cert.S 947,1)],1)]),
  (1884,2,[(Cert.P 68783097636759411693680567 2 [(Cert.P 18480144448350191212703 2 [(Cert.P 442489639 2 [(Cert.P 73748273 2 [(Cert.P 18661 2 [(Cert.S 311,1)],1)],1)],1),(Cert.P 44210539 2 [(Cert.P 2456141 3 [(Cert.S 227,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (1003,2,[(Cert.P 14787430683918672665434380776340323 2 [(Cert.P 78726981235713761 3 [(Cert.P 387799 2 [(Cert.P 64633 2 [(Cert.S 2693,1)],1)],1),(Cert.S 59,1),(Cert.S 2,5)],1),(Cert.S 389,1)],1)]),
  (3692,2,[(Cert.P 173913043478260911217391304347828621 2 [(Cert.P 4805215259999749589 2 [(Cert.P 171614830714276771 2 [(Cert.P 227598671 3 [(Cert.S 73,1),(Cert.S 29,1),(Cert.S 13,1)],1),(Cert.S 739,1)],1)],1)],1)]),
  (249,2,[(Cert.P 5420054200542006720867208672086799 2 [(Cert.P 2275421578733 2 [(Cert.P 4928953 2 [(Cert.P 29339 2 [(Cert.P 14669 2 [(Cert.S 193,1)],1)],1)],1)],1),(Cert.S 433,1),(Cert.S 397,1)],1)]),
  (820,2,[(Cert.P 800000000000000192400000000000011609 2 [(Cert.P 12524452427808746106930518471 2 [(Cert.P 65415125742555233 2 [(Cert.P 33431929 7 [(Cert.S 67,1),(Cert.S 17,1),(Cert.S 2,3)],1),(Cert.S 19,2)],1)],1)],1)]),
  (1157,2,[(Cert.P 3539823008849558375221238938053149 2 [(Cert.P 6810015959 2 [(Cert.P 347131 11 [(Cert.S 7,1),(Cert.S 5,1),(Cert.S 3,2),(Cert.S 2,1)],1)],1),(Cert.P 18820651 2 [(Cert.P 125471 2 [(Cert.P 12547 2 [(Cert.S 17,1),(Cert.S 3,2)],1)],1)],1)],1)]),
  (1554,2,[(Cert.P 48320558585657261867227185146261 2 [(Cert.P 87175594012102579 2 [(Cert.P 1522505047541 2 [(Cert.P 1247954957 2 [(Cert.P 531497 2 [(Cert.S 9491,1)],1)],1)],1)],1)],1)]),
  (1945,2,[(Cert.P 295202952029520366642066420664211 2 [(Cert.P 797845816296000990924503839633 2 [(Cert.P 2906161 2 [(Cert.P 12109 2 [(Cert.S 1009,1)],1)],1),(Cert.S 661,1),(Cert.S 41,1),(Cert.S 31,1),(Cert.S 29,1),(Cert.S 3,3)],1)],1)]),
  (782,2,[(Cert.P 406731404748589249072143982917287 2 [(Cert.P 51549471751295057415943 2 [(Cert.P 25839593850523 2 [(Cert.P 128053 2 [(Cert.S 3557,1)],1),(Cert.S 983,1)],1)],1)],1)]),
  (2367,2,[(Cert.P 720136825996939593482761724727709 2 [(Cert.P 304300914785194942591 2 [(Cert.P 144405766049 2 [(Cert.P 4512680189 2 [(Cert.S 593,1),(Cert.S 307,1)],1)],1)],1)],1)]),
  (814,2,[(Cert.P 8000000000000001948000000000000118991 2 [(Cert.P 222656010611169546544841 2 [(Cert.P 559943921 2 [(Cert.P 6999299 2 [(Cert.P 32707 3 [(Cert.S 23,1),(Cert.S 3,2)],1)],1)],1),(Cert.P 8221223 2 [(Cert.P 4110611 2 [(Cert.S 8389,1)],1)],1)],1)],1)]),
  (1169,2,[(Cert.P 1934235976789168750483558994197321 2 [(Cert.P 73361659061747169671 2 [(Cert.P 1075284781499 2 [(Cert.P 537642390749 2 [(Cert.P 26839 2 [(Cert.S 7,1),(Cert.S 3,3)],1),(Cert.S 311,1)],1)],1)],1)],1)]),
  (1056,2,[(Cert.P 6802721088435375812925170068027313 2 [(Cert.P 1471623196404715811 2 [(Cert.P 74354143 2 [(Cert.P 12392357 2 [(Cert.P 3098089 13 [(Cert.S 7,1),(Cert.S 3,4),(Cert.S 2,3)],1)],1)],1),(Cert.S 593,1)],1)],1)]),
  (69,2,[(Cert.P 25022535501595879568535481 2 [(Cert.P 9929577579998364908149 2 [(Cert.P 1544121743 2 [(Cert.P 1516819 2 [(Cert.S 2503,1)],1)],1),(Cert.P 20886329 2 [(Cert.P 2610791 2 [(Cert.S 19,1),(Cert.S 13,1),(Cert.S 7,1)],1)],1)],1)],1)]),
  (190,2,[(Cert.P 9999712702816706748858521 2 [(Cert.P 13157516714232508880077 2 [(Cert.P 95655059 2 [(Cert.P 1017607 2 [(Cert.S 5471,1)],1)],1),(Cert.P 33451063 2 [(Cert.P 242399 2 [(Cert.S 9323,1)],1)],1)],1)],1)]),
  (3379,2,[(Cert.P 3214142225793492152671755725190889 2 [(Cert.P 74812679 2 [(Cert.P 16903 2 [(Cert.S 313,1)],1)],1),(Cert.S 433,1),(Cert.S 401,1),(Cert.S 103,1),(Cert.S 71,1)],1)]),
  (1020,2,[(Cert.P 3910068426197459419354838709677479 2 [(Cert.P 2815291397 2 [(Cert.P 703822849 23 [(Cert.S 17,1),(Cert.S 3,1),(Cert.S 2,10)],1)],1),(Cert.P 209267 2 [(Cert.S 5507,1)],1),(Cert.S 587,1)],1)]),
  (1513,2,[(Cert.P 10335917312661501260981912144703001 2 [(Cert.P 166666666666666687 2 [(Cert.P 268200343511 2 [(Cert.P 1006267 2 [(Cert.P 167711 2 [(Cert.S 541,1)],1)],1)],1)],1)],1)]),
  (3418,2,[(Cert.P 8000000000000001980000000000000124221 2 [(Cert.P 547195622435020655266757865937081 2 [(Cert.P 660314112240661917177941 2 [(Cert.P 1839026725607 2 [(Cert.P 5711263123 2 [(Cert.P 310361 2 [(Cert.S 7759,1)],1)],1)],1)],1)],1)],1)]),
  (625,2,[(Cert.P 9435297447752042723026843421239 2 [(Cert.P 5327738520171584612287 2 [(Cert.P 154996666817 3 [(Cert.P 225223 2 [(Cert.P 37537 5 [(Cert.S 17,1),(Cert.S 2,5)],1)],1),(Cert.S 2,6)],1)],1)],1)]),
  (284,2,[(Cert.P 15810276679841901162055335968379691 2 [(Cert.P 30303030303030307 2 [(Cert.P 1396060697 2 [(Cert.P 194113 5 [(Cert.S 3,2),(Cert.S 2,6)],1)],1)],1),(Cert.S 3,2)],1)]),
  (217,2,[(Cert.P 27586206896551731006896551724138359 2 [(Cert.P 2955467219 2 [(Cert.P 221317 2 [(Cert.P 18443 2 [(Cert.S 9221,1)],1)],1)],1),(Cert.P 2793107 2 [(Cert.P 48157 2 [(Cert.S 4013,1)],1)],1),(Cert.S 887,1)],1)]),
  (3150,2,[(Cert.P 705369404161238804663373473261 2 [(Cert.P 286400979227756287 2 [(Cert.P 556051747 2 [(Cert.P 201031 2 [(Cert.S 6701,1)],1)],1)],1)],1)]),
  (2011,2,[(Cert.P 533333333333333466666666666666675067 2 [(Cert.P 17673683959735993087 2 [(Cert.P 2945613993289332181 2 [(Cert.P 15699893365789 2 [(Cert.P 8510479 2 [(Cert.S 103,1),(Cert.S 47,1)],1)],1)],1)],1)],1)])
]

private lemma chunk4_len : chunk4.length = 100 := by decide

private lemma chunk4_ok : checkChunkAux 401 chunk4 = true := by
  decide +kernel

private def chunk5 : List Entry := [
  (1050,2,[(Cert.P 37811650714876530799952735436607 2 [(Cert.P 16377471127 2 [(Cert.P 24709 2 [(Cert.S 29,1),(Cert.S 3,1),(Cert.S 2,2)],1),(Cert.S 23,1)],1),(Cert.S 911,1),(Cert.S 443,1)],1)]),
  (2977,2,[(Cert.P 634417129262490246471054718477409 2 [(Cert.P 121145003846212350233 2 [(Cert.P 143523515287 2 [(Cert.P 4660157 3 [(Cert.S 71,1),(Cert.S 61,1)],1)],1)],1)],1)]),
  (380,2,[(Cert.P 4000000000000001006000000000000063347 2 [(Cert.P 13577185283441769919972743529 2 [(Cert.P 17393574032489 2 [(Cert.P 115931 2 [(Cert.P 11593 5 [(Cert.S 7,1),(Cert.S 3,2),(Cert.S 2,3)],1)],1),(Cert.S 577,1)],1),(Cert.S 167,1)],1)],1)]),
  (1171,2,[(Cert.P 13179571663920925891268533772652599 2 [(Cert.P 11905454300252863951 2 [(Cert.P 106015816727 3 [(Cert.P 52783 2 [(Cert.S 463,1)],1),(Cert.S 73,1)],1)],1)],1)]),
  (144,2,[(Cert.P 399528875549951598075549312251 2 [(Cert.P 691525531025446296971959 2 [(Cert.P 49094013472199 2 [(Cert.P 516377 2 [(Cert.S 9221,1)],1),(Cert.S 263,1)],1)],1)],1)]),
  (115,2,[(Cert.P 106666666666666693653333333333335041 11 [(Cert.P 2665472534971 2 [(Cert.P 16139 2 [(Cert.S 8069,1)],1),(Cert.S 419,1)],1),(Cert.S 977,1),(Cert.S 2,10)],1)]),
  (2952,2,[(Cert.P 266666666666666734266666666666671 2 [(Cert.P 1547484613 2 [(Cert.P 128957051 2 [(Cert.P 42281 11 [(Cert.S 7,1),(Cert.S 5,1),(Cert.S 2,3)],1)],1)],1),(Cert.P 46024399 2 [(Cert.P 11783 2 [(Cert.S 137,1)],1)],1)],1)]),
  (565,2,[(Cert.P 4000000000000001016000000000000064657 2 [(Cert.P 283954088699 2 [(Cert.P 79039 2 [(Cert.S 4391,1)],1),(Cert.S 7,3)],1),(Cert.P 20234281 2 [(Cert.P 15329 2 [(Cert.S 479,1)],1)],1)],1)]),
  (1042,2,[(Cert.P 1128508957539850759768655663704349 2 [(Cert.P 758720473050561451861 2 [(Cert.P 45238353423853 2 [(Cert.P 3769862785321 2 [(Cert.P 4006571 2 [(Cert.P 400657 10 [(Cert.S 17,1),(Cert.S 3,1),(Cert.S 2,4)],1)],1)],1)],1)],1)],1)]),
  (513,2,[(Cert.P 2599090318388564665367121507472427 2 [(Cert.P 3599069567212087601 2 [(Cert.P 94048080589 2 [(Cert.P 11309293 2 [(Cert.S 317,1),(Cert.S 3,2),(Cert.S 2,2)],1)],1)],1)],1)]),
  (582,2,[(Cert.P 28673835125448036000000000000000469 2 [(Cert.P 3175711001 3 [(Cert.S 11,1),(Cert.S 7,1),(Cert.S 5,3),(Cert.S 2,3)],1),(Cert.P 100889053 2 [(Cert.S 359,1),(Cert.S 11,1),(Cert.S 2,2)],1)],1)]),
  (3187,2,[(Cert.P 2141900937081660521552878179384239 2 [(Cert.P 422883471323 2 [(Cert.P 432907 2 [(Cert.S 3137,1)],1),(Cert.S 13,1)],1),(Cert.P 18695317 2 [(Cert.S 167,1),(Cert.S 19,1),(Cert.S 2,2)],1)],1)]),
  (3552,2,[(Cert.P 1638155323777186747347197 2 [(Cert.P 673753149960922217 2 [(Cert.P 31759337 3 [(Cert.S 19,2),(Cert.S 7,1),(Cert.S 2,3)],1),(Cert.P 299063 2 [(Cert.P 149531 2 [(Cert.S 787,1)],1)],1)],1)],1)]),
  (261,2,[(Cert.P 35087719298245623052631578947369001 2 [(Cert.P 4781477581 2 [(Cert.S 811,1),(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,2)],1),(Cert.S 409,1),(Cert.S 163,1),(Cert.S 7,3),(Cert.S 5,3)],1)]),
  (842,2,[(Cert.P 470588235294117768235294117647066649 2 [(Cert.P 49792301331133997499765331 2 [(Cert.P 1055145186080398336507 2 [(Cert.P 81225493 2 [(Cert.P 62099 2 [(Cert.S 509,1)],1)],1),(Cert.S 223,1),(Cert.S 163,1)],1)],1)],1)]),
  (2955,2,[(Cert.P 44753992895303639417079242538671 2 [(Cert.P 828931151978211509855144333 2 [(Cert.P 3340461907871093 2 [(Cert.P 110013895003 2 [(Cert.P 17184301 2 [(Cert.S 7,3),(Cert.S 5,2)],1)],1)],1)],1)],1)]),
  (1012,2,[(Cert.P 6956521739130436580869565217391421 2 [(Cert.P 819456360311605347590411 3 [(Cert.P 13283209 2 [(Cert.P 184489 2 [(Cert.S 7687,1)],1)],1),(Cert.S 617,1),(Cert.S 47,1),(Cert.S 5,1)],1)],1)]),
  (1417,2,[(Cert.P 54723305287639387591490526027773 2 [(Cert.P 1960284614115180813565357717 2 [(Cert.P 727813673379097558007 2 [(Cert.P 165638068588779599 13 [(Cert.S 227,1),(Cert.S 83,1),(Cert.S 71,1),(Cert.S 31,1),(Cert.S 7,1),(Cert.S 2,1)],1)],1)],1)],1)]),
  (2632,2,[(Cert.P 2000000000000000519000000000000033999 2 [(Cert.P 6585489532364390015739319982351 2 [(Cert.P 1659697541371361 2 [(Cert.P 1032047521 11 [(Cert.S 181,1),(Cert.S 7,1),(Cert.S 2,5)],1)],1),(Cert.S 571,1)],1)],1)]),
  (873,2,[(Cert.P 666666666666666840000000000000011303 2 [(Cert.P 4408011080427186445931 2 [(Cert.P 1133164802166371837 2 [(Cert.P 489389100677 2 [(Cert.P 169691089 2 [(Cert.P 505033 2 [(Cert.S 1913,1)],1)],1)],1)],1)],1)],1)]),
  (782,2,[(Cert.P 37244121248236733336747377781089 2 [(Cert.P 19365939837625605596377 2 [(Cert.P 79096774187 2 [(Cert.P 2609249 3 [(Cert.S 67,1),(Cert.S 2,5)],1)],1),(Cert.S 409,1)],1)],1)]),
  (459,2,[(Cert.P 379387191992729902259900428883 2 [(Cert.P 3682584224658130324201631 2 [(Cert.P 45408464297533009 2 [(Cert.P 9731708719 2 [(Cert.P 983597 2 [(Cert.P 245899 2 [(Cert.S 719,1)],1)],1)],1)],1)],1)],1)]),
  (1762,2,[(Cert.P 182223774667547007002973550333 2 [(Cert.P 22433847824735840450777 2 [(Cert.P 30815725033977802817 2 [(Cert.P 481495703655903169 2 [(Cert.P 302398423153 2 [(Cert.P 866213 2 [(Cert.P 216553 2 [(Cert.S 1289,1)],1)],1)],1)],1)],1)],1)],1)]),
  (3013,2,[(Cert.P 54335275819443892687830256598341 2 [(Cert.P 206337527850765882793 2 [(Cert.P 40638485087 2 [(Cert.P 82997 2 [(Cert.P 20749 2 [(Cert.S 13,1),(Cert.S 7,1),(Cert.S 2,2)],1)],1),(Cert.S 137,1)],1)],1)],1)]),
  (976,2,[(Cert.P 1335626158238309447885536838239 2 [(Cert.P 9728176483303 2 [(Cert.P 1621362747217 7 [(Cert.S 73,1),(Cert.S 47,1),(Cert.S 17,1),(Cert.S 3,1),(Cert.S 2,4)],1)],1),(Cert.S 83,1),(Cert.S 3,1)],1)]),
  (1677,2,[(Cert.P 20186115989422480530491128202023 2 [(Cert.P 675334211495240981 2 [(Cert.P 1669057909879 2 [(Cert.P 8973429623 2 [(Cert.P 1010749 2 [(Cert.P 84229 2 [(Cert.S 7019,1)],1)],1)],1)],1)],1)],1)]),
  (148,2,[(Cert.P 4028197381671702974823766364551933 2 [(Cert.P 43612201525179755909486015813 2 [(Cert.P 1541444420911 2 [(Cert.S 743,1),(Cert.S 113,1),(Cert.S 17,1)],1),(Cert.S 887,1)],1)],1)]),
  (3159,2,[(Cert.P 36158682377614169285911221395093 2 [(Cert.P 11010561016325873716781736113 3 [(Cert.P 11190493730701 2 [(Cert.P 731404819 3 [(Cert.S 5839,1),(Cert.S 3,2)],1)],1),(Cert.S 2,4)],1)],1)]),
  (1422,2,[(Cert.P 55065700263627054576992173787351 2 [(Cert.P 250697474453116569892975979 2 [(Cert.P 1791951354421631759 2 [(Cert.P 205410107417 2 [(Cert.P 25676263427 2 [(Cert.P 28163 2 [(Cert.P 14081 3 [(Cert.S 2,8)],1)],1),(Cert.S 29,1)],1)],1)],1)],1)],1)]),
  (2323,2,[(Cert.P 888888888888889124444444444444460179 2 [(Cert.P 112176198585348179444489 2 [(Cert.P 81428564735519 2 [(Cert.P 81838247 2 [(Cert.P 5845589 2 [(Cert.S 29,1),(Cert.S 23,1),(Cert.S 7,1)],1)],1)],1)],1)],1)]),
  (288,2,[(Cert.P 6814054669160612484710964836071 2 [(Cert.P 32703627692902085147 2 [(Cert.P 1645949349887 2 [(Cert.P 36712079 2 [(Cert.P 83059 2 [(Cert.S 109,1),(Cert.S 3,1)],1)],1)],1)],1)],1)]),
  (993,2,[(Cert.P 203511973275991349167581193 2 [(Cert.P 678624057027121 2 [(Cert.P 2827600237613 2 [(Cert.P 262217 3 [(Cert.S 73,1),(Cert.S 2,3)],1),(Cert.S 173,1)],1)],1)],1)]),
  (1328,2,[(Cert.P 1699235344095157632115548003398501 2 [(Cert.P 15895286144256399702637 2 [(Cert.P 1976346223 2 [(Cert.P 329391037 2 [(Cert.P 78203 2 [(Cert.S 641,1)],1)],1)],1),(Cert.S 113,1)],1)],1)]),
  (3763,2,[(Cert.P 9864364981504318293464858199753569 2 [(Cert.P 616522810727497 2 [(Cert.P 28322437097 2 [(Cert.P 370441 26 [(Cert.S 5,1),(Cert.S 3,3),(Cert.S 2,3)],1)],1)],1),(Cert.S 607,1)],1)]),
  (6,2,[(Cert.P 533333333333333476000000000000009541 2 [(Cert.P 658459369 11 [(Cert.S 17,1),(Cert.S 7,1),(Cert.S 3,4),(Cert.S 2,3)],1),(Cert.P 18820651 2 [(Cert.P 125471 2 [(Cert.P 12547 2 [(Cert.S 17,1),(Cert.S 3,2)],1)],1)],1),(Cert.S 113,1)],1)]),
  (2377,2,[(Cert.P 1576044129235619019700551615445261 2 [(Cert.P 2007872056691323631591 2 [(Cert.P 468716120774767 2 [(Cert.P 26039784487487 2 [(Cert.S 5737,1),(Cert.S 89,1),(Cert.S 7,2)],1)],1)],1)],1)]),
  (48,2,[(Cert.P 9803921568627453612745098039215863 2 [(Cert.P 10343440143824948814748961 2 [(Cert.P 12981277 14 [(Cert.S 7,2),(Cert.S 3,3),(Cert.S 2,2)],1),(Cert.P 3864827 2 [(Cert.S 113,1),(Cert.S 7,2)],1)],1)],1)]),
  (139,2,[(Cert.P 1142857142857143164571428571428592113 2 [(Cert.P 1455196076046894071575627 2 [(Cert.P 242532679341149011929271 2 [(Cert.P 16394309373401 2 [(Cert.P 11710220981 2 [(Cert.S 269,1),(Cert.S 109,1),(Cert.S 19,1)],1)],1)],1)],1)],1)]),
  (466,2,[(Cert.P 125071703216605040805503042377 2 [(Cert.P 114931753629429595093 2 [(Cert.P 641747 2 [(Cert.S 1993,1)],1),(Cert.S 251,1),(Cert.S 13,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1)]),
  (51,2,[(Cert.P 778588807785888288077858880778603 2 [(Cert.P 4511721590736597385949 2 [(Cert.P 757508661977266183 2 [(Cert.P 552529983601 13 [(Cert.S 37,1),(Cert.S 7,1),(Cert.S 5,2),(Cert.S 3,2),(Cert.S 2,4)],1)],1)],1)],1)]),
  (1512,2,[(Cert.P 5315219066753837697128187138233 2 [(Cert.P 5307420088919015827159 2 [(Cert.P 235609463 2 [(Cert.S 599,1),(Cert.S 19,1),(Cert.S 11,1)],1),(Cert.S 503,1)],1)],1)]),
  (2137,2,[(Cert.P 78449715938481715263814136933 2 [(Cert.P 19612428984620428815953534233 2 [(Cert.P 1405601730255276329 2 [(Cert.P 429534199 2 [(Cert.P 7954337 2 [(Cert.P 19121 2 [(Cert.S 239,1)],1)],1)],1),(Cert.S 827,1)],1)],1)],1)]),
  (1488,2,[(Cert.P 30303030303030311257575757575758137 2 [(Cert.P 1663501464925839779 2 [(Cert.P 1532468401 11 [(Cert.S 43,1),(Cert.S 17,1),(Cert.S 5,2),(Cert.S 2,4)],1)],1)],1)]),
  (345,2,[(Cert.P 7843137254901962917647058823529557 2 [(Cert.P 349314106225112733283 2 [(Cert.P 868719454199 2 [(Cert.P 985951 2 [(Cert.S 7,1),(Cert.S 5,2),(Cert.S 3,2)],1)],1)],1)],1)]),
  (346,2,[(Cert.P 3397027600849257825902335456475647 2 [(Cert.P 5089809322925911439 2 [(Cert.P 480031300621 5 [(Cert.P 611801 3 [(Cert.S 7,1),(Cert.S 5,2),(Cert.S 2,3)],1),(Cert.S 3,3)],1)],1)],1)]),
  (1641,2,[(Cert.P 23120906020909941013308734539 2 [(Cert.P 1878831953592551683187773 2 [(Cert.P 10819547 2 [(Cert.P 5409773 2 [(Cert.P 1352443 2 [(Cert.S 2477,1)],1)],1)],1),(Cert.P 384029 2 [(Cert.S 31,1),(Cert.S 19,1),(Cert.S 2,2)],1)],1)],1)]),
  (282,2,[(Cert.P 5707212846936120014125351796167 2 [(Cert.P 653175703426500389936657 2 [(Cert.P 362380327 2 [(Cert.P 784373 2 [(Cert.S 1249,1)],1)],1),(Cert.P 51169 7 [(Cert.S 13,1),(Cert.S 2,5)],1)],1)],1)]),
  (3085,2,[(Cert.P 102564102564102592205128205128207073 2 [(Cert.P 8492727682302848287 2 [(Cert.P 943007737319881 2 [(Cert.P 11831 2 [(Cert.S 13,2)],1),(Cert.S 643,1),(Cert.S 37,1)],1)],1)],1)]),
  (180,2,[(Cert.P 131947880587168104832591126505033 2 [(Cert.P 308907255134493531063508153 2 [(Cert.P 677428191084415638297167 2 [(Cert.P 813989261 2 [(Cert.P 306011 2 [(Cert.S 71,1),(Cert.S 5,1),(Cert.S 2,1)],1)],1),(Cert.P 3504673 5 [(Cert.S 43,1),(Cert.S 3,2),(Cert.S 2,5)],1)],1)],1)],1)]),
  (1153,2,[(Cert.P 1717475311292400644053241734650097 2 [(Cert.P 719775012611394126406144907 2 [(Cert.P 7587074639377151 2 [(Cert.P 12567419 2 [(Cert.S 191,1),(Cert.S 167,1)],1),(Cert.S 5,2)],1)],1)],1)]),
  (578,2,[(Cert.P 67226890756302539529411764705883631 2 [(Cert.P 141499012621114379171 2 [(Cert.P 410630060713063 2 [(Cert.P 119058613 2 [(Cert.P 51407 2 [(Cert.P 25703 2 [(Cert.S 181,1)],1)],1)],1)],1)],1)],1)]),
  (669,2,[(Cert.P 1829368405984413371402489861869 2 [(Cert.P 245608972889483678071 2 [(Cert.P 223963878581 2 [(Cert.P 1692337 2 [(Cert.P 35257 7 [(Cert.S 13,1),(Cert.S 3,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (18,2,[(Cert.P 220185506289048584262240937990261 2 [(Cert.P 15373553168165809 3 [(Cert.P 458719 2 [(Cert.S 5881,1)],1),(Cert.S 83,1),(Cert.S 7,2)],1)],1)]),
  (1391,2,[(Cert.P 593427787256138433053927750166913 2 [(Cert.P 32880528992472209278253975519 2 [(Cert.P 4903150759390427867320903 2 [(Cert.P 2190862716438975812029 2 [(Cert.P 174562778209549 2 [(Cert.P 34718134091 2 [(Cert.S 1901,1),(Cert.S 1049,1)],1)],1)],1)],1)],1)],1)]),
  (1366,2,[(Cert.P 123076923076923111076923076923079303 2 [(Cert.P 785832511448169760439551 2 [(Cert.P 3832253 2 [(Cert.P 958063 2 [(Cert.P 22811 2 [(Cert.S 2281,1)],1)],1)],1),(Cert.P 2153057 3 [(Cert.S 61,1),(Cert.S 2,5)],1)],1)],1)]),
  (117,2,[(Cert.P 7889546351084814816568047337278259 2 [(Cert.P 248016086281750116686287 2 [(Cert.P 2719780363477 2 [(Cert.P 3109159 2 [(Cert.S 43,1),(Cert.S 13,1),(Cert.S 3,3)],1)],1)],1)],1)]),
  (1394,2,[(Cert.P 17817371937639203180400890868597229 2 [(Cert.P 808172066870599333935373841 2 [(Cert.P 859923241549523 2 [(Cert.P 522432103007 2 [(Cert.S 733,1),(Cert.S 19,1),(Cert.S 11,2)],1)],1)],1)],1)]),
  (799,2,[(Cert.P 53691275167785249879194630872484269 2 [(Cert.P 19382507243437927 2 [(Cert.P 1111519069 6 [(Cert.S 23,1),(Cert.S 11,2),(Cert.S 3,1),(Cert.S 2,2)],1)],1),(Cert.S 863,1)],1)]),
  (360,2,[(Cert.P 214973400242891592442337 2 [(Cert.P 149985954723617 2 [(Cert.P 7221973937 2 [(Cert.P 15564599 2 [(Cert.P 1111757 2 [(Cert.S 6779,1)],1)],1)],1)],1)],1)]),
  (197,2,[(Cert.P 307692307692307778461538461538467573 2 [(Cert.P 28429304442485021 2 [(Cert.P 2245031 2 [(Cert.S 43,1),(Cert.S 23,1),(Cert.S 5,1)],1),(Cert.P 37907 2 [(Cert.S 1723,1)],1)],1),(Cert.S 89,1)],1)]),
  (1486,2,[(Cert.P 615384615384615557230769230769242931 2 [(Cert.P 1228373304192361531 2 [(Cert.P 1927541573 2 [(Cert.P 43807763 2 [(Cert.P 534241 13 [(Cert.S 5,1),(Cert.S 3,2),(Cert.S 2,5)],1)],1)],1)],1)],1)]),
  (3325,2,[(Cert.P 35714285714285724321428571428572141 2 [(Cert.P 2391109422857 5 [(Cert.S 229,1),(Cert.S 29,1),(Cert.S 11,1),(Cert.S 7,1),(Cert.S 2,3)],1),(Cert.S 107,1),(Cert.S 37,1),(Cert.S 13,1),(Cert.S 5,1)],1)]),
  (2914,2,[(Cert.P 205128205128205185948717948717952819 2 [(Cert.P 13439105159907306753356237 2 [(Cert.P 2710909602803 2 [(Cert.P 568801847 2 [(Cert.P 284400923 2 [(Cert.S 103,1),(Cert.S 17,1),(Cert.S 13,1)],1)],1)],1),(Cert.S 127,1)],1)],1)]),
  (3025,2,[(Cert.P 100000000000000028200000000000002007 2 [(Cert.P 704989918644163587270702028961 2 [(Cert.P 371798750445196390215331 2 [(Cert.P 12393291681506546340511 2 [(Cert.P 1083394721 2 [(Cert.P 6771217 2 [(Cert.P 141067 2 [(Cert.S 461,1)],1)],1)],1),(Cert.P 10934887 2 [(Cert.P 1822481 3 [(Cert.S 19,1),(Cert.S 11,1),(Cert.S 2,4)],1)],1)],1)],1)],1)],1)]),
  (958,2,[(Cert.P 3795446318393350691174496118919 2 [(Cert.P 33446198571354794301467 2 [(Cert.P 3431907683540177 2 [(Cert.P 154339 2 [(Cert.S 887,1)],1),(Cert.S 149,2)],1)],1)],1)]),
  (31,2,[(Cert.P 2696326255476913469497809234917479 2 [(Cert.P 194675732684000346958683143 2 [(Cert.P 20290666479449273 2 [(Cert.P 10946843 2 [(Cert.P 13001 2 [(Cert.S 5,3)],1)],1),(Cert.S 83,1)],1)],1)],1)]),
  (1438,2,[(Cert.P 21798365122615809994550408719346489 2 [(Cert.P 8548086888227 2 [(Cert.P 11129423 2 [(Cert.P 5564711 2 [(Cert.S 599,1),(Cert.S 5,1)],1)],1)],1),(Cert.P 73054181 2 [(Cert.S 9109,1)],1)],1)]),
  (943,2,[(Cert.P 23054755043227672253602305475504789 2 [(Cert.P 40746616298987 2 [(Cert.P 1567177549961 2 [(Cert.P 3561767159 2 [(Cert.P 998813 2 [(Cert.P 249703 2 [(Cert.P 41617 2 [(Cert.S 17,2)],1)],1)],1)],1)],1)],1),(Cert.P 4303973 2 [(Cert.S 5407,1)],1)],1)]),
  (2972,2,[(Cert.P 45603274315095836854286137744691 2 [(Cert.P 337476140100477463 2 [(Cert.P 9923743799 2 [(Cert.S 421,1),(Cert.S 197,1),(Cert.S 29,1)],1)],1)],1)]),
  (2199,2,[(Cert.P 380952380952381060952380952380960169 2 [(Cert.P 1431449826386910973637 2 [(Cert.P 217132552486321 7 [(Cert.P 298261 2 [(Cert.S 1657,1)],1),(Cert.S 29,1),(Cert.S 2,4)],1)],1)],1)]),
  (96,2,[(Cert.P 39057160153885222157126955299081 2 [(Cert.P 2524105568430341885471 2 [(Cert.P 245774641521941761 2 [(Cert.P 57713086471 2 [(Cert.S 47,1),(Cert.S 29,1),(Cert.S 13,1),(Cert.S 5,1),(Cert.S 3,1)],1)],1)],1)],1)]),
  (1135,2,[(Cert.P 181888456903803794375099470249873 2 [(Cert.P 8665375825040142167637187 2 [(Cert.P 8537162009 2 [(Cert.P 582821 6 [(Cert.S 23,1),(Cert.S 7,1),(Cert.S 5,1)],1)],1),(Cert.P 12295411 2 [(Cert.S 233,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)]),
  (354,2,[(Cert.P 496922527728121901307583304869 2 [(Cert.P 120814506343 2 [(Cert.P 1875361 2 [(Cert.S 3907,1)],1)],1),(Cert.S 977,1),(Cert.S 79,1)],1)]),
  (3181,2,[(Cert.P 97761266986020166878482745136379 2 [(Cert.P 603042875595508946221787 2 [(Cert.P 447574345938873667 2 [(Cert.P 12230812317289 7 [(Cert.S 337,1),(Cert.S 47,1),(Cert.S 29,1),(Cert.S 2,3)],1)],1)],1)],1)]),
  (1948,2,[(Cert.P 541785182175267662196938913720721 2 [(Cert.P 223846734266423 2 [(Cert.P 241735134197 2 [(Cert.P 60433783549 2 [(Cert.P 296244037 2 [(Cert.P 748091 2 [(Cert.P 10687 2 [(Cert.S 137,1)],1)],1)],1)],1)],1)],1),(Cert.S 151,1)],1)]),
  (1677,2,[(Cert.P 5625879043600564208157524613220933 2 [(Cert.P 468823253633380350679793717768411 2 [(Cert.P 85386336061215361231 2 [(Cert.P 13944263 2 [(Cert.P 69031 2 [(Cert.S 13,1),(Cert.S 5,1),(Cert.S 3,2)],1)],1),(Cert.P 1508833 5 [(Cert.S 13,2),(Cert.S 2,5)],1)],1)],1)],1)]),
  (232,2,[(Cert.P 383795022754247522267307476423 2 [(Cert.P 19404649709611819 2 [(Cert.P 14247173061389 2 [(Cert.P 44009159 2 [(Cert.S 509,1),(Cert.S 17,1)],1)],1)],1)],1)]),
  (493,2,[(Cert.P 9009009009009011612612612612612801 2 [(Cert.P 1291872656885481109 2 [(Cert.P 114714013 2 [(Cert.P 44053 2 [(Cert.S 3671,1)],1)],1),(Cert.S 3,3)],1)],1)]),
  (2512,2,[(Cert.P 2000000000000000579000000000000042219 2 [(Cert.P 10717851873891264341383 2 [(Cert.P 51130194099689 2 [(Cert.P 346601 2 [(Cert.S 1733,1)],1),(Cert.S 83,1)],1)],1)],1)]),
  (2893,2,[(Cert.P 10759443511790479721059490257 5 [(Cert.P 1152761 3 [(Cert.S 23,1),(Cert.S 7,1),(Cert.S 2,3)],1),(Cert.S 73,1),(Cert.S 29,2),(Cert.S 17,1),(Cert.S 13,1),(Cert.S 2,4)],1)]),
  (178,2,[(Cert.P 2666666666666667441333333333333389623 2 [(Cert.P 92871598817662550660837 2 [(Cert.P 1393782943897181 2 [(Cert.P 4279871473 2 [(Cert.P 89163989 2 [(Cert.P 22290997 2 [(Cert.S 137,1),(Cert.S 13,1),(Cert.S 7,1)],1)],1)],1)],1)],1)],1)]),
  (3087,2,[(Cert.P 177777777777777829511111111111114909 2 [(Cert.P 22874135071767605444044147080689 2 [(Cert.P 905509278140199491298079 2 [(Cert.P 2147181925607 2 [(Cert.P 1429817 2 [(Cert.S 6163,1)],1),(Cert.S 607,1)],1)],1)],1)],1)]),
  (852,2,[(Cert.P 515635685341057706207544652439 2 [(Cert.P 50660768777 2 [(Cert.P 1282681 19 [(Cert.S 7,1),(Cert.S 5,1),(Cert.S 3,2),(Cert.S 2,3)],1)],1),(Cert.P 253183757 2 [(Cert.P 170609 2 [(Cert.P 10663 2 [(Cert.S 1777,1)],1)],1)],1)],1)]),
  (1231,2,[(Cert.P 11157601115760114834030683403068579 2 [(Cert.P 19049185344297096815785787 2 [(Cert.P 1030849748501 2 [(Cert.S 17,1),(Cert.S 13,1),(Cert.S 11,1),(Cert.S 5,3),(Cert.S 2,2)],1),(Cert.S 41,1)],1)],1)]),
  (1194,2,[(Cert.P 46580865760006228444012934831 2 [(Cert.P 4658086576000622844401293483 2 [(Cert.P 55199035117969621 2 [(Cert.P 1395917959 2 [(Cert.P 8022517 2 [(Cert.P 668543 2 [(Cert.S 53,2)],1)],1)],1)],1)],1)],1)]),
  (447,2,[(Cert.P 292429725481595289834411667946053 2 [(Cert.P 445846296223809347 2 [(Cert.P 147278827621 2 [(Cert.P 82241 3 [(Cert.S 5,1),(Cert.S 2,6)],1),(Cert.S 3,2)],1)],1)],1)]),
  (2008,2,[(Cert.P 75227563379222169073948694801777 2 [(Cert.P 23650987 2 [(Cert.P 3941831 2 [(Cert.S 401,1),(Cert.S 5,1)],1)],1),(Cert.P 12717427 2 [(Cert.P 25537 5 [(Cert.S 3,1),(Cert.S 2,6)],1)],1),(Cert.S 283,1)],1)]),
  (699,2,[(Cert.P 137651722524617287380439370189 2 [(Cert.P 570505691633543539 2 [(Cert.P 17944903237 2 [(Cert.P 1620161 3 [(Cert.S 61,1),(Cert.S 2,6)],1)],1)],1)],1)]),
  (3418,2,[(Cert.P 37914691943127973251184834123223579 2 [(Cert.P 1711908338997357334372700221 2 [(Cert.P 19556719421 2 [(Cert.S 6287,1),(Cert.S 17,1),(Cert.S 7,1)],1),(Cert.S 151,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)]),
  (53,2,[(Cert.P 124231318715448201130505000310581 2 [(Cert.P 417216741629653762799 2 [(Cert.P 208608370814826881399 2 [(Cert.P 30872717281313 2 [(Cert.P 964772415041 11 [(Cert.S 73,1),(Cert.S 7,2),(Cert.S 5,1),(Cert.S 2,6)],1)],1)],1)],1)],1)]),
  (2532,2,[(Cert.P 1333333333333333727333333333333362651 2 [(Cert.P 1546535724394212080987 2 [(Cert.P 10521993850033 2 [(Cert.P 5220113 2 [(Cert.P 326257 2 [(Cert.S 971,1)],1)],1)],1)],1)],1)]),
  (37,2,[(Cert.P 76009501187648478555819477434681 2 [(Cert.P 1497891661924359256129 2 [(Cert.P 6317803 2 [(Cert.P 350989 2 [(Cert.S 2659,1)],1)],1),(Cert.P 520747 3 [(Cert.S 229,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)]),
  (322,2,[(Cert.P 188656997995519452234406320009437 2 [(Cert.P 195903424316811671 2 [(Cert.P 81287727932287 2 [(Cert.P 83519537 2 [(Cert.P 179999 2 [(Cert.S 23,1),(Cert.S 13,1),(Cert.S 7,1)],1)],1)],1)],1)],1)]),
  (3381,2,[(Cert.P 39057160153885222606284297068761 2 [(Cert.P 665367160780076487269 2 [(Cert.P 695990753954054903 2 [(Cert.P 77859901993 2 [(Cert.P 3244162583 2 [(Cert.P 218227 2 [(Cert.S 983,1)],1)],1)],1)],1)],1)],1)]),
  (1518,2,[(Cert.P 22408963585434180336134453781513103 2 [(Cert.P 277002689626865686866603052999 2 [(Cert.P 37374743827204837090417 2 [(Cert.P 895072410649843 2 [(Cert.P 10107645173 2 [(Cert.S 5087,1),(Cert.S 317,1)],1)],1)],1)],1)],1)]),
  (721,2,[(Cert.P 956189317835417154801313421647 2 [(Cert.P 72495598280754763 2 [(Cert.P 424437809 2 [(Cert.P 73483 2 [(Cert.S 331,1)],1)],1)],1)],1)]),
  (640,2,[(Cert.P 19801980198019807891089108910891531 2 [(Cert.P 3960396039603961 7 [(Cert.S 137,1),(Cert.S 73,1),(Cert.S 17,1),(Cert.S 11,1),(Cert.S 3,2),(Cert.S 2,3)],1),(Cert.S 277,1)],1)]),
  (1147,2,[(Cert.P 206574891467488724354856930749 2 [(Cert.P 162928350774826723 3 [(Cert.P 225919 2 [(Cert.S 11,1),(Cert.S 7,1),(Cert.S 3,2)],1),(Cert.S 109,1),(Cert.S 31,1)],1)],1)]),
  (2362,2,[(Cert.P 921765180320313676229980412489939 2 [(Cert.P 16345271087506166657 3 [(Cert.P 434249 3 [(Cert.S 31,1),(Cert.S 17,1),(Cert.S 2,3)],1),(Cert.S 107,1),(Cert.S 2,7)],1)],1)]),
  (1749,2,[(Cert.P 121212121212121248484848484848487589 2 [(Cert.P 366261236318326735483277927 2 [(Cert.P 2341186293452647 2 [(Cert.P 356996995037 2 [(Cert.P 2491117 2 [(Cert.P 207593 3 [(Cert.S 11,1),(Cert.S 7,1),(Cert.S 2,3)],1)],1)],1)],1)],1)],1)])
]

private lemma chunk5_len : chunk5.length = 100 := by decide

private lemma chunk5_ok : checkChunkAux 501 chunk5 = true := by
  decide +kernel

private def chunk6 : List Entry := [
  (906,2,[(Cert.P 375533962352720386987748204478251 2 [(Cert.P 1218500055780987641591 2 [(Cert.P 50289059407 2 [(Cert.P 69499 2 [(Cert.S 3,5),(Cert.S 2,1)],1),(Cert.S 83,1)],1)],1)],1)]),
  (2635,2,[(Cert.P 338796425697708991148943378647363 2 [(Cert.P 5136705671236224805791563 2 [(Cert.P 16141524043252967 2 [(Cert.P 1010755201 23 [(Cert.S 7,1),(Cert.S 5,2),(Cert.S 3,1),(Cert.S 2,7)],1)],1)],1)],1)]),
  (1710,2,[(Cert.P 201027658415511616069135824061 2 [(Cert.P 1823651086745077 2 [(Cert.S 643,1),(Cert.S 607,1),(Cert.S 239,1)],1)],1)]),
  (1723,2,[(Cert.P 9673518742442566403869407496977247 2 [(Cert.P 2171893931256805050460747 2 [(Cert.P 12524039783971704497 2 [(Cert.P 99828145198091 2 [(Cert.P 93729187 3 [(Cert.S 47,1),(Cert.S 23,1),(Cert.S 3,2)],1)],1)],1)],1)],1)]),
  (1888,2,[(Cert.P 60606060606060624393939393939395333 2 [(Cert.P 1123090539139152959657 2 [(Cert.P 85918639277 2 [(Cert.P 667547 2 [(Cert.S 1597,1)],1)],1)],1)],1)]),
  (907,2,[(Cert.P 82474226804123736329896907216496743 2 [(Cert.P 2966293554719529192734636729 2 [(Cert.P 65547192707 2 [(Cert.P 19087709 2 [(Cert.P 128971 2 [(Cert.S 1433,1)],1)],1)],1),(Cert.S 929,1)],1)],1)]),
  (1512,2,[(Cert.P 11874016682993443209546709413127 2 [(Cert.P 2484495551756287 3 [(Cert.P 4885633 2 [(Cert.S 4241,1)],1),(Cert.S 3,2),(Cert.S 2,1)],1),(Cert.S 3,8)],1)]),
  (997,2,[(Cert.P 1199704272896731320529489480843 2 [(Cert.P 1446183031725904051672187 2 [(Cert.P 222421259877868971343 2 [(Cert.P 650354561046400501 2 [(Cert.P 89046972143 2 [(Cert.P 5635171 2 [(Cert.S 5,1),(Cert.S 3,6)],1)],1)],1)],1)],1)],1)]),
  (738,2,[(Cert.P 87905754280980200364661 2 [(Cert.P 7016642024697937 2 [(Cert.P 11099899 2 [(Cert.S 5987,1)],1),(Cert.S 3,4)],1)],1)]),
  (1191,2,[(Cert.P 17227037127115038617663 2 [(Cert.P 495630911648623 5 [(Cert.P 18717113 2 [(Cert.P 2339639 2 [(Cert.P 167117 2 [(Cert.S 1019,1)],1)],1)],1),(Cert.S 3,1)],1)],1)]),
  (206,2,[(Cert.P 798998269741981301879045669 2 [(Cert.P 320854493293 2 [(Cert.P 504488197 2 [(Cert.P 36781 2 [(Cert.S 613,1)],1)],1)],1),(Cert.S 79,1),(Cert.S 2,2)],1)]),
  (2787,2,[(Cert.P 4010025062656642831077694235589067 2 [(Cert.P 25303354804178768226994877747 2 [(Cert.P 363057302953 2 [(Cert.S 757,1),(Cert.S 103,1),(Cert.S 3,3)],1),(Cert.S 191,1),(Cert.S 71,1)],1)],1)]),
  (282,2,[(Cert.P 1760786191034297353208207464633 2 [(Cert.P 1350699189176387368733 2 [(Cert.P 848358797622551 2 [(Cert.P 221796049 7 [(Cert.S 151,1),(Cert.S 71,1),(Cert.S 2,4)],1)],1)],1)],1)]),
  (1,2,[(Cert.S 443,2),(Cert.S 191,2),(Cert.S 97,2),(Cert.S 67,2),(Cert.S 3,2),(Cert.S 2,2)]),
  (1848,2,[(Cert.P 1768346595932803373121131741821439 2 [(Cert.P 8203728977113871109425627647 2 [(Cert.P 696626505181861 2 [(Cert.P 3213827 2 [(Cert.S 41,1),(Cert.S 11,1),(Cert.S 7,1)],1),(Cert.S 17,1)],1)],1)],1)]),
  (2115,2,[(Cert.P 6888742503110699908293615427339 2 [(Cert.P 3287451636568255759 2 [(Cert.P 67380644251 2 [(Cert.S 449,1),(Cert.S 5,3),(Cert.S 3,2)],1)],1)],1)]),
  (592,2,[(Cert.P 1199170174239426686932642611313 2 [(Cert.P 760166259102647 2 [(Cert.P 34553011777393 2 [(Cert.P 719854412029 2 [(Cert.P 2068547161 11 [(Cert.S 173,1),(Cert.S 37,1),(Cert.S 2,3)],1)],1)],1)],1),(Cert.S 43,1)],1)]),
  (1365,2,[(Cert.P 13605442176870752503401360544218013 2 [(Cert.P 722163272624285518696039 2 [(Cert.P 27720664085476939 2 [(Cert.P 714413279869 2 [(Cert.S 5189,1),(Cert.S 433,1)],1)],1)],1)],1)]),
  (1578,2,[(Cert.P 62015503875969011441860465116280561 2 [(Cert.P 29144027627539485394193 2 [(Cert.P 3934732859 2 [(Cert.S 863,1),(Cert.S 17,1),(Cert.S 7,1)],1),(Cert.S 283,1)],1)],1)]),
  (329,2,[(Cert.P 611807892321811141021719180177439 2 [(Cert.P 52856848088830045071811 2 [(Cert.P 241838119981417 2 [(Cert.P 248891 2 [(Cert.P 24889 11 [(Cert.S 17,1),(Cert.S 3,1),(Cert.S 2,3)],1)],1),(Cert.S 127,1)],1)],1)],1)]),
  (3058,2,[(Cert.P 8000000000000002484000000000000194349 2 [(Cert.P 128316294031188345871279567 2 [(Cert.P 60561686250960901 2 [(Cert.P 7946473 5 [(Cert.S 467,1),(Cert.S 2,3)],1),(Cert.S 193,1)],1)],1)],1)]),
  (739,2,[(Cert.P 1851423281647767296459152973848691 2 [(Cert.P 24401161994814947394755371 2 [(Cert.P 4470231688918740443 2 [(Cert.P 5105254591 2 [(Cert.P 2985529 22 [(Cert.S 13,1),(Cert.S 7,1),(Cert.S 3,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (590,2,[(Cert.P 41173059793797403564060486951 2 [(Cert.P 1347385086097951 2 [(Cert.P 83993971 15 [(Cert.S 563,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)]),
  (2445,2,[(Cert.P 88888888888888916622222222222224399 2 [(Cert.P 192661082823341523141017 2 [(Cert.P 24913333 2 [(Cert.S 19,2),(Cert.S 3,5)],1),(Cert.P 207569 2 [(Cert.P 12973 14 [(Cert.S 23,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (1138,2,[(Cert.P 3078106964217007502885725278953519 2 [(Cert.P 18895780463686088939 2 [(Cert.P 9447890231843044469 2 [(Cert.P 50906530579 2 [(Cert.S 1489,1),(Cert.S 743,1)],1)],1)],1)],1)]),
  (2417,2,[(Cert.P 7104795737122559950266429840142271 2 [(Cert.P 107615314862580247 2 [(Cert.P 3030299609 3 [(Cert.P 41593 2 [(Cert.S 1733,1)],1),(Cert.S 2,3)],1)],1)],1)]),
  (2704,2,[(Cert.P 1301236174365647772934287573194567 2 [(Cert.P 8916357839383417 2 [(Cert.P 165408931 2 [(Cert.P 27431 2 [(Cert.S 211,1)],1)],1)],1),(Cert.S 127,1)],1)]),
  (1329,2,[(Cert.P 61591525006159171840354767184037 2 [(Cert.P 1462465384945140382819 2 [(Cert.P 30210555616463 2 [(Cert.P 5741201 6 [(Cert.S 31,1),(Cert.S 5,2),(Cert.S 2,4)],1)],1)],1)],1)]),
  (352,2,[(Cert.P 619003404518725047663262147941829 3 [(Cert.P 1331886581 2 [(Cert.P 66594329 2 [(Cert.P 17093 2 [(Cert.S 4273,1)],1)],1)],1),(Cert.P 8869867 2 [(Cert.S 941,1),(Cert.S 3,1),(Cert.S 2,1)],1),(Cert.S 3,4)],1)]),
  (2983,2,[(Cert.P 8000000000000002520000000000000199941 2 [(Cert.P 57142857142857160857142857142858571 2 [(Cert.P 44295525201926342625579583 2 [(Cert.P 48891308169896625414547 2 [(Cert.P 208120740726111347 2 [(Cert.P 4988859023 2 [(Cert.P 15493351 2 [(Cert.P 103289 2 [(Cert.P 12911 2 [(Cert.S 1291,1)],1)],1)],1)],1)],1)],1)],1)],1)],1)]),
  (298,2,[(Cert.P 2817150940459029077199533 2 [(Cert.P 29695694689 13 [(Cert.S 29,1),(Cert.S 11,1),(Cert.S 3,3),(Cert.S 2,5)],1),(Cert.S 263,1)],1)]),
  (1993,2,[(Cert.P 2093085805006033981248044272951 2 [(Cert.P 27852106520373040335968653 2 [(Cert.P 437349479469008389 2 [(Cert.P 1824142553 3 [(Cert.S 229,1),(Cert.S 53,1),(Cert.S 2,3)],1)],1)],1)],1)]),
  (1662,2,[(Cert.P 30624940185663709568379749258303 2 [(Cert.P 96797919468083 2 [(Cert.P 10786485343 2 [(Cert.P 1797747557 2 [(Cert.P 869317 2 [(Cert.S 79,1),(Cert.S 7,1),(Cert.S 2,2)],1)],1)],1)],1),(Cert.S 829,1)],1)]),
  (483,2,[(Cert.P 4009054449474138610050799731193 5 [(Cert.P 1437776123801 2 [(Cert.P 9134537 2 [(Cert.P 39373 22 [(Cert.S 17,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1)],1),(Cert.S 7,1),(Cert.S 3,4),(Cert.S 2,3)],1)]),
  (454,2,[(Cert.P 4726649468480794755573969479 2 [(Cert.P 100945693777307381473 5 [(Cert.P 21901381 2 [(Cert.S 41,1),(Cert.S 29,1),(Cert.S 5,1)],1),(Cert.S 353,1),(Cert.S 2,5)],1)],1)]),
  (283,2,[(Cert.P 727272727272727504000000000000018399 2 [(Cert.P 2149673015295391724643587 2 [(Cert.P 51507005734567 2 [(Cert.P 31457849 2 [(Cert.P 38177 2 [(Cert.S 1193,1)],1)],1)],1)],1)],1)]),
  (1032,2,[(Cert.P 189909175936608377558432679571 2 [(Cert.P 123771831052391189 2 [(Cert.P 1695707927 2 [(Cert.P 77077633 2 [(Cert.P 200723 2 [(Cert.P 100361 3 [(Cert.S 13,1),(Cert.S 5,1),(Cert.S 2,3)],1)],1)],1)],1)],1)],1)]),
  (425,2,[(Cert.P 542228556656716493765794948409 2 [(Cert.P 154044654306067509530207 2 [(Cert.P 399079415300693029871 2 [(Cert.P 54972840673 2 [(Cert.P 1551853 2 [(Cert.P 14369 2 [(Cert.S 449,1)],1)],1)],1)],1)],1)],1)]),
  (312,2,[(Cert.P 55360929594156516558550923239 2 [(Cert.P 834152121811213 2 [(Cert.P 542519 23 [(Cert.S 487,1),(Cert.S 2,1)],1),(Cert.S 31,1),(Cert.S 2,2)],1)],1)]),
  (1987,2,[(Cert.P 3153330705557746377611351990540089 2 [(Cert.P 189233480476954366064792797 2 [(Cert.P 96727500872266541 2 [(Cert.P 132171451 2 [(Cert.P 881143 2 [(Cert.P 146857 5 [(Cert.S 29,1),(Cert.S 3,1),(Cert.S 2,3)],1)],1)],1),(Cert.S 103,1)],1)],1)],1)]),
  (2210,2,[(Cert.P 14678899082568812044036697247706801 2 [(Cert.P 53970776577642944612357 2 [(Cert.P 13413036433 5 [(Cert.P 85429 6 [(Cert.S 7,1),(Cert.S 3,3),(Cert.S 2,2)],1),(Cert.S 2,4)],1),(Cert.S 61,1)],1)],1)]),
  (415,2,[(Cert.P 4179795925967646081690200129 2 [(Cert.P 67839721218673 2 [(Cert.P 119549 2 [(Cert.S 11,2),(Cert.S 2,2)],1),(Cert.S 23,1),(Cert.S 19,1)],1)],1)]),
  (1870,2,[(Cert.P 275862068965517330068965517241386471 2 [(Cert.P 3168788472494127653 2 [(Cert.P 17747861 2 [(Cert.P 68261 2 [(Cert.S 3413,1)],1)],1),(Cert.P 568187 2 [(Cert.P 284093 2 [(Cert.P 71023 2 [(Cert.S 19,1),(Cert.S 7,1),(Cert.S 3,1)],1)],1)],1)],1)],1)]),
  (1681,2,[(Cert.P 15694562173658239904457713 2 [(Cert.P 340662521 2 [(Cert.P 774233 2 [(Cert.P 96779 2 [(Cert.S 53,1),(Cert.S 11,1)],1)],1)],1),(Cert.P 296287 5 [(Cert.S 23,1),(Cert.S 19,1),(Cert.S 3,1)],1)],1)]),
  (2844,2,[(Cert.P 26143790849673211045751633986928789 2 [(Cert.P 149398937899 2 [(Cert.S 293,1),(Cert.S 67,1),(Cert.S 7,1),(Cert.S 3,1)],1),(Cert.P 3779359 2 [(Cert.S 173,1),(Cert.S 11,1),(Cert.S 3,1)],1)],1)]),
  (1437,2,[(Cert.P 27777777777777786750000000000000727 2 [(Cert.P 65586228112200039311 2 [(Cert.P 46779388471 2 [(Cert.P 6262301 2 [(Cert.S 5693,1)],1)],1)],1)],1)]),
  (1544,2,[(Cert.P 285206739948637210467030314767 2 [(Cert.P 176387241053515171261 2 [(Cert.P 1880059725563 2 [(Cert.P 5815541 2 [(Cert.S 313,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (2289,2,[(Cert.P 15873015873015878158730158730159149 2 [(Cert.P 16708489875885823 2 [(Cert.P 382888534669 2 [(Cert.P 2534947 2 [(Cert.S 647,1),(Cert.S 3,1)],1)],1)],1),(Cert.S 523,1)],1)]),
  (2956,2,[(Cert.P 5044136191677176920554854981084623 2 [(Cert.P 4962934104791193919 2 [(Cert.P 3097961363789759 2 [(Cert.P 5889660387433 2 [(Cert.P 56207 5 [(Cert.S 157,1),(Cert.S 2,1)],1),(Cert.S 83,1)],1)],1)],1)],1)]),
  (793,2,[(Cert.P 444444444444444588888888888888900647 2 [(Cert.P 1658187161685702293768999 2 [(Cert.P 384017406596966719261 2 [(Cert.P 48519024735617 2 [(Cert.P 48903997 2 [(Cert.S 8167,1)],1)],1)],1)],1)],1)]),
  (532,2,[(Cert.P 4825090470446322439083232810615327 2 [(Cert.P 1608069866239617989553893 2 [(Cert.P 7691307490908619 2 [(Cert.P 45627487 2 [(Cert.P 7604581 2 [(Cert.P 126743 2 [(Cert.S 823,1)],1)],1)],1),(Cert.S 23,1)],1)],1)],1)]),
  (1915,2,[(Cert.P 4626951995373049513013302486986821 2 [(Cert.P 26236903925738468559863701 2 [(Cert.P 2608848356837 2 [(Cert.P 1167059 2 [(Cert.S 3373,1)],1),(Cert.S 151,1)],1),(Cert.S 5,2)],1)],1)]),
  (64,2,[(Cert.P 18093491840644869536560446923 2 [(Cert.P 237890712885493564602809 2 [(Cert.P 40021990727707531057 2 [(Cert.P 8736593 3 [(Cert.S 421,1),(Cert.S 2,4)],1),(Cert.S 113,1),(Cert.S 59,1)],1)],1)],1)]),
  (2931,2,[(Cert.P 37062969275970598743327211967 2 [(Cert.P 13724092223 2 [(Cert.P 6862046111 2 [(Cert.S 313,1),(Cert.S 239,1),(Cert.S 5,1)],1)],1),(Cert.P 298427 2 [(Cert.P 149213 2 [(Cert.S 73,2)],1)],1)],1)]),
  (366,2,[(Cert.P 132571049797000623415361670395231 2 [(Cert.P 541305172500104623802056553 2 [(Cert.P 563743145107 2 [(Cert.P 31319063617 2 [(Cert.P 444469 2 [(Cert.P 37039 2 [(Cert.S 6173,1)],1)],1)],1)],1),(Cert.S 353,1)],1)],1)]),
  (1355,2,[(Cert.P 228571428571428646400000000000006167 2 [(Cert.P 5260977567522916738423 2 [(Cert.P 80260199267701 2 [(Cert.P 1453681 14 [(Cert.S 5,1),(Cert.S 3,3),(Cert.S 2,4)],1),(Cert.S 5,2)],1)],1)],1)]),
  (90,2,[(Cert.P 6356304222254535523397953111133 2 [(Cert.P 90013624959724852889 2 [(Cert.P 38865253729 2 [(Cert.P 792263 2 [(Cert.P 20849 2 [(Cert.S 1303,1)],1)],1)],1)],1)],1)]),
  (609,2,[(Cert.P 28368794326241144085106382978724173 2 [(Cert.P 16001278310121644261916796009 2 [(Cert.P 4241193946529613960767 2 [(Cert.P 372884996178091609 2 [(Cert.P 675516297424079 2 [(Cert.P 30705286246549 2 [(Cert.P 74419 2 [(Cert.S 79,1),(Cert.S 3,1),(Cert.S 2,1)],1),(Cert.S 5743,1)],1)],1)],1)],1)],1)],1)]),
  (392,2,[(Cert.P 1000000000000000329500000000000027167 2 [(Cert.P 40093015796648237090048913479273 2 [(Cert.P 279356108791 2 [(Cert.S 677,2),(Cert.S 11,1)],1),(Cert.P 25819687 2 [(Cert.P 49463 2 [(Cert.S 3533,1)],1)],1)],1)],1)]),
  (1993,2,[(Cert.P 92984332140034434887721418940911 2 [(Cert.P 223054631897028882737 3 [(Cert.P 1100781907 2 [(Cert.P 24023 2 [(Cert.P 12011 2 [(Cert.S 1201,1)],1)],1),(Cert.S 7,1)],1),(Cert.S 2,4)],1)],1)]),
  (3796,2,[(Cert.P 500563133525216033287448379426869 2 [(Cert.P 17841894836010229 2 [(Cert.P 28122804851 2 [(Cert.P 1709593 2 [(Cert.P 71233 5 [(Cert.S 7,1),(Cert.S 2,6)],1)],1)],1)],1),(Cert.S 2,2)],1)]),
  (155,2,[(Cert.P 8000000000000002648000000000000219199 2 [(Cert.P 1079928818770259871649 2 [(Cert.P 784504801 2 [(Cert.P 108959 2 [(Cert.S 347,1)],1)],1),(Cert.S 47,1)],1)],1)]),
  (2410,2,[(Cert.P 976920258883868928074245939675201 2 [(Cert.P 107104266035953 2 [(Cert.P 655561 17 [(Cert.S 5,1),(Cert.S 3,3),(Cert.S 2,3)],1),(Cert.S 307,1)],1),(Cert.S 139,1),(Cert.S 3,4)],1)]),
  (877,2,[(Cert.P 5706134094151214447931526390870343 2 [(Cert.P 49394504827806428757091 5 [(Cert.P 3074499557 2 [(Cert.P 768624889 2 [(Cert.P 525017 2 [(Cert.S 31,1),(Cert.S 29,1)],1)],1)],1),(Cert.S 13,1),(Cert.S 5,1),(Cert.S 3,1)],1)],1)]),
  (2884,2,[(Cert.P 5979073243647236666666666666666833 3 [(Cert.P 590609742103 2 [(Cert.S 971,1),(Cert.S 89,1),(Cert.S 3,2)],1),(Cert.S 101,1),(Cert.S 59,1),(Cert.S 3,3)],1)]),
  (823,2,[(Cert.P 44077681117566106024459 2 [(Cert.P 5586851995334341 2 [(Cert.P 63891197 2 [(Cert.P 224969 3 [(Cert.S 61,1),(Cert.S 2,3)],1)],1),(Cert.S 397,1)],1)],1)]),
  (1908,2,[(Cert.P 7707129094412333976878612716763221 2 [(Cert.P 11033873993159 2 [(Cert.P 5516936996579 2 [(Cert.P 29327 3 [(Cert.S 31,1),(Cert.S 11,1)],1),(Cert.S 7639,1)],1)],1),(Cert.S 53,1),(Cert.S 23,1),(Cert.S 19,1)],1)]),
  (85,2,[(Cert.P 41535209028068127088228063021 2 [(Cert.P 4954328682367298027371 2 [(Cert.P 1833745297 2 [(Cert.S 331,1),(Cert.S 211,1)],1),(Cert.P 11562263 2 [(Cert.P 5781131 2 [(Cert.P 30427 2 [(Cert.S 461,1)],1)],1)],1)],1)],1)]),
  (52,2,[(Cert.P 4183719682413840307419722263769 2 [(Cert.P 9965318939 2 [(Cert.P 219917 2 [(Cert.P 54979 3 [(Cert.S 7,2),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1),(Cert.S 557,1),(Cert.S 13,2),(Cert.S 7,2)],1)]),
  (1573,2,[(Cert.P 7978712794264903916351175064927 2 [(Cert.P 3382439702144101 2 [(Cert.P 867292231319 2 [(Cert.P 433646115659 2 [(Cert.P 66733 2 [(Cert.S 67,1),(Cert.S 2,2)],1),(Cert.S 173,1)],1)],1)],1)],1)]),
  (440,2,[(Cert.P 1970443349753695242364532019704489 2 [(Cert.P 1676663804051719762760671 2 [(Cert.P 101355964005779099 2 [(Cert.P 30026717023 2 [(Cert.P 2632537 2 [(Cert.P 36563 2 [(Cert.S 101,1),(Cert.S 2,1)],1)],1)],1)],1)],1)],1)]),
  (595,2,[(Cert.P 470588235294117805176470588235307417 2 [(Cert.P 11670052185209629 2 [(Cert.P 15436576964563 2 [(Cert.P 411444559 2 [(Cert.P 3265433 2 [(Cert.S 5749,1)],1)],1)],1)],1),(Cert.S 569,1)],1)]),
  (2734,2,[(Cert.P 67226890756302543630252100840338049 7 [(Cert.P 28738486781 2 [(Cert.P 1436924339 2 [(Cert.P 23176199 2 [(Cert.P 11588099 2 [(Cert.P 14449 22 [(Cert.S 7,1),(Cert.S 3,1),(Cert.S 2,4)],1)],1)],1)],1)],1),(Cert.S 431,1),(Cert.S 101,1),(Cert.S 53,1),(Cert.S 2,7)],1)]),
  (227,2,[(Cert.P 4949239218424017757 2 [(Cert.P 412436601535334813 2 [(Cert.P 511192944001 7 [(Cert.S 5,3),(Cert.S 3,4),(Cert.S 2,7)],1)],1)],1)]),
  (2056,2,[(Cert.P 1337447652215302266212094067 2 [(Cert.P 272170869396683407857569 2 [(Cert.P 54174138016855773857 2 [(Cert.P 103410793 3 [(Cert.S 107,1),(Cert.S 31,1),(Cert.S 3,2)],1),(Cert.S 233,1)],1)],1)],1)]),
  (1645,2,[(Cert.P 339126748622297698346757100466309 2 [(Cert.P 14084697938634722334259 2 [(Cert.P 261116447356307 2 [(Cert.P 642673 2 [(Cert.S 4463,1)],1),(Cert.P 12647 2 [(Cert.S 6323,1)],1)],1)],1)],1)]),
  (88,2,[(Cert.P 1125561170367363090194971 2 [(Cert.P 83572633 5 [(Cert.S 13,1),(Cert.S 11,1),(Cert.S 3,2),(Cert.S 2,3)],1),(Cert.P 13321579 2 [(Cert.P 2220263 2 [(Cert.S 2347,1)],1)],1)],1)]),
  (2379,2,[(Cert.P 20245117763319396371568768869083 2 [(Cert.P 28994580305453722615453139 2 [(Cert.P 578981280164747 2 [(Cert.P 62087827 2 [(Cert.P 10347971 2 [(Cert.S 107,1),(Cert.S 19,1),(Cert.S 5,1)],1)],1)],1)],1)],1)]),
  (1998,2,[(Cert.P 38647342995169095246376811594204017 2 [(Cert.P 171227059359245658008033 2 [(Cert.P 411603508075109754827 2 [(Cert.P 11315565473 2 [(Cert.P 353611421 2 [(Cert.S 643,1),(Cert.S 31,1)],1)],1),(Cert.S 83,1)],1)],1)],1)]),
  (223,2,[(Cert.P 205128205128205197948717948717954649 2 [(Cert.P 1928655510925889091820093093 2 [(Cert.P 34209288534075541283 2 [(Cert.P 12744937367 2 [(Cert.S 311,1),(Cert.S 233,1),(Cert.S 17,1)],1)],1)],1)],1)]),
  (256,2,[(Cert.P 90909090909090940045454545454548091 2 [(Cert.P 198065581438502732474419 2 [(Cert.P 430264079418469 2 [(Cert.P 762879573437 2 [(Cert.P 2028223 2 [(Cert.P 16097 2 [(Cert.S 503,1)],1)],1)],1)],1)],1)],1)]),
  (1509,2,[(Cert.P 3710072661773082090922750722073 2 [(Cert.P 41117686730700118127 2 [(Cert.P 156948518335993 2 [(Cert.P 284327025971 2 [(Cert.P 52051 2 [(Cert.S 347,1)],1),(Cert.S 13,1)],1)],1)],1)],1)]),
  (1678,2,[(Cert.P 2666666666666667577333333333333411361 2 [(Cert.P 1145502691140927715481141257 2 [(Cert.P 61501424721313 2 [(Cert.P 640639840847 2 [(Cert.P 2617613 2 [(Cert.S 503,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (1051,2,[(Cert.P 8000000000000002736000000000000234453 2 [(Cert.P 4021769327886066651521993 2 [(Cert.P 45752381 2 [(Cert.P 120401 3 [(Cert.S 5,2),(Cert.S 2,4)],1)],1),(Cert.P 1016773 2 [(Cert.P 84731 2 [(Cert.S 37,1),(Cert.S 5,1),(Cert.S 2,1)],1)],1)],1)],1)]),
  (328,2,[(Cert.P 6211180124223604611801242236025027 2 [(Cert.P 98462230503661968737 2 [(Cert.P 451436501 2 [(Cert.P 902873 2 [(Cert.P 112859 2 [(Cert.S 773,1)],1)],1)],1),(Cert.S 179,1)],1)],1)]),
  (2893,2,[(Cert.P 1203369434416366237063778580024103 3 [(Cert.P 918273645546373 2 [(Cert.P 462119341 2 [(Cert.P 7701989 2 [(Cert.S 6397,1)],1)],1)],1),(Cert.S 11,2)],1)]),
  (1548,2,[(Cert.P 55026310211181505453540674121 2 [(Cert.P 48837537344323993 2 [(Cert.P 435593 2 [(Cert.P 54449 3 [(Cert.S 41,1),(Cert.S 2,4)],1)],1),(Cert.S 547,1)],1)],1)]),
  (3003,2,[(Cert.P 10692199639405570839163923449197 2 [(Cert.P 425765858492413 2 [(Cert.P 162011361679 2 [(Cert.P 15350707 2 [(Cert.S 5297,1)],1)],1)],1),(Cert.S 419,1)],1)]),
  (2720,2,[(Cert.P 2509536237703273299789198956033 3 [(Cert.P 79897168427 2 [(Cert.P 427381 10 [(Cert.S 17,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1),(Cert.S 23,1),(Cert.S 7,1),(Cert.S 2,9)],1)]),
  (3307,2,[(Cert.P 8000000000000002760000000000000239703 2 [(Cert.P 5569700195964738672816617 2 [(Cert.P 7699022816681971 2 [(Cert.P 144257500781 2 [(Cert.P 4119289 2 [(Cert.P 171637 2 [(Cert.P 14303 2 [(Cert.S 7151,1)],1)],1)],1)],1)],1)],1)],1)]),
  (496,2,[(Cert.P 27397260273972612205479452054795339 2 [(Cert.P 4554755923544051551 2 [(Cert.P 2335772268484129 2 [(Cert.P 1043323 2 [(Cert.P 24841 14 [(Cert.S 3,3),(Cert.S 2,3)],1)],1),(Cert.S 307,1)],1)],1)],1)]),
  (3359,2,[(Cert.P 1142857142857143252571428571428605873 2 [(Cert.P 211812598507055056501 2 [(Cert.P 117771809011429 2 [(Cert.P 68631590333 2 [(Cert.P 217188577 5 [(Cert.S 179,1),(Cert.S 11,1),(Cert.S 2,5)],1)],1)],1)],1)],1)]),
  (318,2,[(Cert.P 888888888888889196888888888888915587 2 [(Cert.P 7386291109070244505569327203 2 [(Cert.P 416936218106863806179 2 [(Cert.P 35253921707 2 [(Cert.P 2838023 2 [(Cert.P 129001 7 [(Cert.S 5,3),(Cert.S 2,3)],1)],1)],1)],1)],1)],1)]),
  (81,2,[(Cert.P 684080973980809371772527342289 2 [(Cert.P 5150591600265098871916993 2 [(Cert.P 965902060204061137 2 [(Cert.P 26063123 2 [(Cert.P 13031561 6 [(Cert.S 103,1),(Cert.S 5,1),(Cert.S 2,3)],1)],1),(Cert.S 619,1)],1)],1)],1)]),
  (1318,2,[(Cert.P 3847139218730865050263520693 2 [(Cert.P 520459261249373 2 [(Cert.P 488417143 2 [(Cert.S 103,2),(Cert.S 3,1)],1)],1)],1)]),
  (781,2,[(Cert.P 59701492537313453611940298507464497 2 [(Cert.P 202128428310566723209 2 [(Cert.P 34658509655446969 7 [(Cert.P 88184029 2 [(Cert.P 7348669 2 [(Cert.S 167,1),(Cert.S 19,1)],1)],1),(Cert.S 2,3)],1)],1)],1)]),
  (1590,2,[(Cert.P 133073839346607495184390438644647 2 [(Cert.P 23244121 2 [(Cert.P 64567 3 [(Cert.S 17,1),(Cert.S 3,2),(Cert.S 2,1)],1)],1),(Cert.P 1434373 2 [(Cert.S 5197,1)],1),(Cert.S 67,1),(Cert.S 31,1)],1)]),
  (1037,2,[(Cert.P 1197604790419162094610778443113809 2 [(Cert.P 24925174625773436867523693871 2 [(Cert.P 34778644849393127 2 [(Cert.P 766285745591 2 [(Cert.P 20181347 2 [(Cert.S 691,1),(Cert.S 17,1)],1)],1)],1)],1)],1)]),
  (1840,2,[(Cert.P 47693011531097112128535527657 2 [(Cert.P 134674282002104028194071 2 [(Cert.P 2816921759417 2 [(Cert.P 217220987 2 [(Cert.P 108610493 2 [(Cert.S 5323,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (2487,2,[(Cert.P 1979118812192263179261407702681 2 [(Cert.P 253085541638609811208933 2 [(Cert.P 328299897883961 2 [(Cert.P 3310809781 2 [(Cert.P 935257 5 [(Cert.S 19,1),(Cert.S 7,1),(Cert.S 2,3)],1)],1)],1)],1)],1)])
]

private lemma chunk6_len : chunk6.length = 100 := by decide

private lemma chunk6_ok : checkChunkAux 601 chunk6 = true := by
  decide +kernel

private def chunk7 : List Entry := [
  (466,2,[(Cert.P 351723133397637238475714594791 2 [(Cert.P 525913094629229 2 [(Cert.P 589588671109 2 [(Cert.P 49132389259 2 [(Cert.P 179897 3 [(Cert.S 113,1),(Cert.S 2,3)],1),(Cert.S 3,2)],1)],1)],1),(Cert.S 71,1)],1)]),
  (2289,2,[(Cert.P 420477241669294797014611584148021 2 [(Cert.P 9053537436934980176193131 2 [(Cert.P 642601186959013817 2 [(Cert.P 42458271707 2 [(Cert.P 7606283 2 [(Cert.P 3803141 3 [(Cert.S 59,1),(Cert.S 11,1),(Cert.S 5,1)],1)],1)],1)],1)],1)],1)]),
  (822,2,[(Cert.P 177777777777777840266666666666672167 2 [(Cert.P 9876543209876546681481481481481787 2 [(Cert.P 1525181131323463 2 [(Cert.P 26867863357 2 [(Cert.P 97347331 2 [(Cert.P 1081637 2 [(Cert.S 2393,1)],1)],1)],1)],1),(Cert.S 307,1)],1)],1)]),
  (217,2,[(Cert.P 39831909342574350321642667941289 2 [(Cert.P 346791836539553 2 [(Cert.P 200137489 7 [(Cert.S 31,1),(Cert.S 19,1),(Cert.S 3,1),(Cert.S 2,4)],1)],1),(Cert.S 631,1)],1)]),
  (376,2,[(Cert.P 479354406444110054666595139 2 [(Cert.P 58401339206801 2 [(Cert.P 1971127 2 [(Cert.P 109507 2 [(Cert.P 18251 2 [(Cert.S 5,3),(Cert.S 2,1)],1)],1)],1),(Cert.S 5,2)],1)],1)]),
  (1963,2,[(Cert.P 8000000000000002824000000000000250199 2 [(Cert.P 193248586376466183001 14 [(Cert.P 632101 2 [(Cert.S 7,2),(Cert.S 5,2)],1),(Cert.S 5,3),(Cert.S 3,3),(Cert.S 2,3)],1)],1)]),
  (2834,2,[(Cert.P 103896103896103932831168831168834433 2 [(Cert.P 54648105546913887783175553323 2 [(Cert.P 13398025003055759728229 2 [(Cert.P 4042627897937 2 [(Cert.P 4920529 2 [(Cert.S 4457,1)],1)],1)],1)],1)],1)]),
  (417,2,[(Cert.P 560224089635854540056022408963603 2 [(Cert.P 194465269 2 [(Cert.P 101921 6 [(Cert.S 7,2),(Cert.S 2,5)],1)],1),(Cert.P 16665043 2 [(Cert.P 89597 2 [(Cert.S 1723,1)],1)],1),(Cert.S 587,1)],1)]),
  (1626,2,[(Cert.P 26760059273531300358250293524401 2 [(Cert.P 27686344696226119916629 2 [(Cert.P 38464154699701193 2 [(Cert.P 62441809577437 2 [(Cert.P 668570491 3 [(Cert.S 31,1),(Cert.S 7,1),(Cert.S 5,1),(Cert.S 3,3)],1)],1)],1)],1)],1)]),
  (1501,2,[(Cert.P 833333333333333629166666666666693 2 [(Cert.P 55733660463489142661729 2 [(Cert.P 13990845971611 2 [(Cert.P 51817948043 2 [(Cert.P 3701282003 2 [(Cert.P 20287 2 [(Cert.S 7,2),(Cert.S 3,2)],1),(Cert.S 11,1)],1)],1)],1)],1)],1)]),
  (1440,2,[(Cert.P 611620795107033856574923547400631 2 [(Cert.P 212063752373691401 2 [(Cert.P 9025448897 3 [(Cert.S 311,1),(Cert.S 277,1),(Cert.S 2,6)],1)],1)],1)]),
  (1783,2,[(Cert.P 8000000000000002848000000000000254363 2 [(Cert.P 30119986788975386887 2 [(Cert.P 575292709 2 [(Cert.P 261973 2 [(Cert.S 19,1),(Cert.S 3,2),(Cert.S 2,2)],1)],1),(Cert.S 11,1)],1)],1)]),
  (2222,2,[(Cert.P 1600000000000000570400000000000051059 2 [(Cert.P 59443547466081347246392835507 2 [(Cert.P 782432318787515874391 2 [(Cert.P 333747646513 2 [(Cert.P 993296567 2 [(Cert.P 496648283 2 [(Cert.P 11243 5 [(Cert.S 11,1),(Cert.S 7,1),(Cert.S 2,1)],1),(Cert.S 13,1)],1)],1)],1)],1)],1)],1)]),
  (955,2,[(Cert.P 7265296855488707327505959813827 2 [(Cert.P 1953497762748018521 2 [(Cert.P 79839012437 2 [(Cert.S 9679,1),(Cert.S 109,1)],1)],1)],1)]),
  (2358,2,[(Cert.P 301420443841603664519046004295251 2 [(Cert.P 355508272279876741728251 2 [(Cert.P 197148632901636901 2 [(Cert.P 42899 2 [(Cert.S 241,1)],1),(Cert.S 761,1),(Cert.S 29,1)],1)],1)],1)]),
  (3427,2,[(Cert.P 2666666666666667621333333333333419347 2 [(Cert.P 15505787499728461921 2 [(Cert.P 7556697107 2 [(Cert.S 3557,1),(Cert.S 43,1)],1)],1)],1)]),
  (478,2,[(Cert.P 38886107452036430780298353659427 2 [(Cert.P 193671887678486861950727 2 [(Cert.P 255557515115171 2 [(Cert.P 2672357159 2 [(Cert.P 165103 2 [(Cert.S 3931,1)],1)],1)],1)],1)],1)]),
  (723,2,[(Cert.P 2911662701346026316335410440713 2 [(Cert.P 255225801719929666811 2 [(Cert.P 206863243923139 2 [(Cert.P 33150619 2 [(Cert.P 1841701 14 [(Cert.S 7,1),(Cert.S 5,2),(Cert.S 3,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (1666,2,[(Cert.P 61766999436376152348304109821727 2 [(Cert.P 285054357375744713 2 [(Cert.P 185929267 2 [(Cert.P 1068559 2 [(Cert.P 178093 2 [(Cert.S 17,1),(Cert.S 3,3)],1)],1)],1),(Cert.S 41,1)],1)],1)]),
  (2457,2,[(Cert.P 4089979550102250961145194274028763 2 [(Cert.P 2998776826190993 3 [(Cert.P 8000947 2 [(Cert.S 6089,1)],1),(Cert.S 2,4)],1),(Cert.S 593,1)],1)]),
  (616,2,[(Cert.P 1278237330763638749977636439 2 [(Cert.P 58101696852892670453528929 11 [(Cert.P 2946546271 2 [(Cert.P 78137 2 [(Cert.S 9767,1)],1)],1),(Cert.S 337,1),(Cert.S 2,5)],1)],1)]),
  (1087,2,[(Cert.P 597237775289287263008585293019803 2 [(Cert.P 1083881357599189 2 [(Cert.P 180814327 2 [(Cert.P 391373 2 [(Cert.P 97843 2 [(Cert.S 709,1)],1)],1)],1)],1),(Cert.S 631,1)],1)]),
  (1120,2,[(Cert.P 516017572462412821540224730813 2 [(Cert.P 382628732947371347 2 [(Cert.P 1088044733 2 [(Cert.P 2804239 2 [(Cert.S 1877,1)],1)],1)],1)],1)]),
  (1093,2,[(Cert.P 7680594785260173327982518966269 2 [(Cert.P 2786863129629961294623555503 2 [(Cert.P 59036138238327679213 2 [(Cert.P 3741197 2 [(Cert.S 6827,1)],1),(Cert.S 61,1),(Cert.S 43,1)],1)],1)],1)]),
  (2236,2,[(Cert.P 387612110746594362472558273847 2 [(Cert.P 6000601693277721979 2 [(Cert.P 10145232829 2 [(Cert.P 31312447 6 [(Cert.S 137,1),(Cert.S 11,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)],1)]),
  (1411,2,[(Cert.P 7011393514461001668711656441718023 2 [(Cert.P 3109451694497680951 2 [(Cert.P 2299553 2 [(Cert.P 71861 2 [(Cert.S 3593,1)],1)],1),(Cert.S 11,1),(Cert.S 5,2),(Cert.S 3,2)],1)],1)]),
  (2914,2,[(Cert.P 49079754601227011705521472392639667 2 [(Cert.P 1508557986732382938437 2 [(Cert.P 17013867197 2 [(Cert.P 543713 2 [(Cert.S 1307,1)],1)],1),(Cert.S 7,1)],1)],1)]),
  (275,2,[(Cert.P 347826086956521865739130434782620223 2 [(Cert.P 286037521098842774729987 2 [(Cert.P 2918750215294314027857 2 [(Cert.P 507870547693 2 [(Cert.P 2262149 2 [(Cert.S 173,1),(Cert.S 7,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (3816,2,[(Cert.P 2460024600246003356703567035670439 2 [(Cert.P 1158034659048473 2 [(Cert.P 637684283617 2 [(Cert.P 105667 2 [(Cert.S 1601,1)],1),(Cert.S 37,1)],1)],1),(Cert.S 797,1)],1)]),
  (3229,2,[(Cert.P 257706188144072284781831095241 2 [(Cert.P 133213536179350603 2 [(Cert.P 860910371 2 [(Cert.P 39079 3 [(Cert.S 13,1),(Cert.S 3,2),(Cert.S 2,1)],1)],1)],1)],1)]),
  (460,2,[(Cert.P 88888888888888921377777777777780749 2 [(Cert.P 3960082252836839667319 2 [(Cert.P 8355555807701383 2 [(Cert.P 248113109 2 [(Cert.S 379,1),(Cert.S 61,1)],1)],1)],1)],1)]),
  (805,2,[(Cert.P 571428571428571637714285714285733451 2 [(Cert.P 471825406529623238557 2 [(Cert.P 792190354753261 2 [(Cert.P 138181 2 [(Cert.S 7,2),(Cert.S 5,1),(Cert.S 2,2)],1),(Cert.S 19,2)],1)],1)],1)]),
  (3528,2,[(Cert.P 17831987018313457203231156047719 2 [(Cert.P 254026401147505527781 2 [(Cert.P 53592067752638297 2 [(Cert.P 1902586898347 2 [(Cert.P 317097816391 2 [(Cert.P 14866283 2 [(Cert.P 7433141 3 [(Cert.S 13,1),(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)],1)],1)],1)]),
  (473,2,[(Cert.P 2542911633820725663064208518754059 2 [(Cert.P 44174250561222131369 2 [(Cert.P 68473773601 2 [(Cert.P 607037 2 [(Cert.S 79,1),(Cert.S 17,1)],1)],1)],1)],1)]),
  (576,2,[(Cert.P 720564922899553514555411442571 2 [(Cert.P 2427601916304457 2 [(Cert.P 50752674283 2 [(Cert.S 7331,1),(Cert.S 977,1)],1)],1)],1)]),
  (225,2,[(Cert.P 421940928270042349367088607594951 6 [(Cert.P 1160061727067 2 [(Cert.P 320647 2 [(Cert.P 53441 3 [(Cert.S 5,1),(Cert.S 2,6)],1)],1),(Cert.S 11,1)],1),(Cert.S 397,1),(Cert.S 5,2),(Cert.S 3,1)],1)]),
  (3148,2,[(Cert.P 4956629491945478902106567534076997 2 [(Cert.P 50065084609993 2 [(Cert.P 5230189 2 [(Cert.P 145283 2 [(Cert.S 4273,1)],1)],1),(Cert.S 3,2)],1),(Cert.S 167,1),(Cert.S 23,1)],1)]),
  (2103,2,[(Cert.P 30052704931273231499742673714027 2 [(Cert.P 14378045994547 2 [(Cert.P 93904189 2 [(Cert.P 159701 2 [(Cert.S 1597,1)],1)],1)],1),(Cert.S 73,1),(Cert.S 3,1),(Cert.S 2,1)],1)]),
  (732,2,[(Cert.P 6995930117654057338643244292633 2 [(Cert.P 236050864599050217746723 2 [(Cert.P 7943185281583 3 [(Cert.S 257,1),(Cert.S 37,1),(Cert.S 3,8)],1)],1)],1)]),
  (583,2,[(Cert.P 2666666666666667653333333333333424697 2 [(Cert.P 356357186664980353453 2 [(Cert.P 504449408382709 2 [(Cert.P 2024263 2 [(Cert.P 112459 2 [(Cert.P 18743 2 [(Cert.S 9371,1)],1)],1)],1),(Cert.S 569,1)],1)],1)],1)]),
  (1170,2,[(Cert.P 14457895558421537500505461583 2 [(Cert.P 2877112471 2 [(Cert.S 5569,1),(Cert.S 17,1)],1),(Cert.S 431,1),(Cert.S 211,1)],1)]),
  (723,2,[(Cert.P 160227523082777603557051012437667 2 [(Cert.P 9382910768042862203093 2 [(Cert.P 19235001697490923 2 [(Cert.P 6013106507 2 [(Cert.S 433,1),(Cert.S 73,1),(Cert.S 11,1)],1)],1)],1)],1)]),
  (788,2,[(Cert.P 571428571428571640857142857142876887 2 [(Cert.P 315555359193870456017362877 2 [(Cert.P 4036245727 2 [(Cert.S 1259,1),(Cert.S 349,1)],1),(Cert.P 931267 3 [(Cert.S 19,1),(Cert.S 7,1),(Cert.S 3,2)],1)],1)],1)]),
  (2313,2,[(Cert.P 24691358024691367209876543209877401 2 [(Cert.P 24952974587215379825227 2 [(Cert.P 4742557 2 [(Cert.S 43,1),(Cert.S 13,1),(Cert.S 7,1)],1),(Cert.S 211,1),(Cert.S 31,2)],1)],1)]),
  (1768,2,[(Cert.P 7117437722419931476868327402135479 2 [(Cert.P 744657639926755751921775204241 7 [(Cert.P 262652737767481 2 [(Cert.P 822713 2 [(Cert.S 9349,1)],1),(Cert.S 23,1)],1),(Cert.S 2,4)],1)],1)]),
  (1775,2,[(Cert.P 27786943609871322081936749969609 2 [(Cert.P 24338961577221705553 2 [(Cert.P 41916318056167 2 [(Cert.S 457,1),(Cert.S 421,1),(Cert.S 367,1)],1)],1)],1)]),
  (202,2,[(Cert.P 423747778965743063606395519291 2 [(Cert.P 79892658803129575519 2 [(Cert.P 663838958071 5 [(Cert.S 127,1),(Cert.S 61,1),(Cert.S 19,1),(Cert.S 3,2)],1)],1)],1)]),
  (2005,2,[(Cert.P 1395186606208580919427973491454531 2 [(Cert.P 30190576862145601519799 2 [(Cert.P 235904427809042191 2 [(Cert.P 95923 2 [(Cert.S 73,2)],1),(Cert.P 30677 2 [(Cert.S 7669,1)],1)],1)],1)],1)]),
  (1388,2,[(Cert.P 75471698113207575433962264150946049 3 [(Cert.P 189607471289 2 [(Cert.S 617,1),(Cert.S 211,1),(Cert.S 17,1)],1),(Cert.S 571,1),(Cert.S 97,1),(Cert.S 2,8)],1)]),
  (93,2,[(Cert.P 35258444397433198469783513151401 2 [(Cert.P 13560940152858922488378274289 2 [(Cert.P 11538458945771663827 2 [(Cert.P 11034031973 2 [(Cert.P 120097 5 [(Cert.S 3,3),(Cert.S 2,5)],1)],1)],1)],1)],1)]),
  (796,2,[(Cert.P 1850233753906884905746779783791 2 [(Cert.P 20781560722007 2 [(Cert.P 180825581 2 [(Cert.P 16963 2 [(Cert.S 257,1)],1)],1)],1),(Cert.S 269,1)],1)]),
  (397,2,[(Cert.P 70827799911465276741921204072601 2 [(Cert.P 771544661344937655140753857 5 [(Cert.P 318817937059 2 [(Cert.P 53136322843 2 [(Cert.P 1734101 2 [(Cert.P 17341 2 [(Cert.S 17,2)],1)],1)],1)],1),(Cert.S 43,1),(Cert.S 2,6)],1)],1)]),
  (1038,2,[(Cert.P 6661853477529154362639659512669 2 [(Cert.P 560885163254983289 2 [(Cert.P 126443 2 [(Cert.S 191,1),(Cert.S 2,1)],1),(Cert.S 283,1),(Cert.S 257,1)],1)],1)]),
  (2085,2,[(Cert.P 8888888888888892240000000000000317 2 [(Cert.P 108585242036726688479 2 [(Cert.P 21215206930447 2 [(Cert.P 360324857 2 [(Cert.P 75193 7 [(Cert.S 13,1),(Cert.S 3,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (134,2,[(Cert.P 52980132450331145827814569536425729 3 [(Cert.P 3862372483 2 [(Cert.P 7399181 2 [(Cert.P 369959 2 [(Cert.S 1907,1)],1)],1)],1),(Cert.S 499,1),(Cert.S 367,1),(Cert.S 73,1),(Cert.S 2,8)],1)]),
  (225,2,[(Cert.P 5128205128205130143589743589743773 2 [(Cert.P 33568101965568917581 2 [(Cert.P 225526698547 2 [(Cert.P 1628093 2 [(Cert.P 407023 2 [(Cert.S 881,1)],1)],1)],1)],1)],1)]),
  (112,2,[(Cert.P 69966765786251557005422424348437 2 [(Cert.P 17491691446562889251355606087109 2 [(Cert.P 132512813989112797358754591569 2 [(Cert.P 1099801893005741 2 [(Cert.P 18287361041 2 [(Cert.P 1034353 5 [(Cert.S 11,1),(Cert.S 3,2),(Cert.S 2,4)],1)],1)],1)],1)],1)],1)]),
  (1565,2,[(Cert.P 11363636363636367943181818181818591 2 [(Cert.P 32179753528831784167818701843 2 [(Cert.P 600146813804371 2 [(Cert.P 3682117 2 [(Cert.S 4447,1)],1),(Cert.S 149,1)],1)],1)],1)]),
  (708,2,[(Cert.P 261284211901495951270494480371033 2 [(Cert.P 143031482469067 2 [(Cert.P 23838580411511 2 [(Cert.P 1421221 2 [(Cert.P 23687 2 [(Cert.S 911,1)],1)],1),(Cert.S 29,1)],1)],1),(Cert.S 617,1)],1)]),
  (1201,2,[(Cert.P 1668641434277408184360850051 2 [(Cert.P 4855137817416619 2 [(Cert.P 2205799 2 [(Cert.S 1811,1)],1),(Cert.S 151,1)],1)],1)]),
  (302,2,[(Cert.P 8000000000000003044000000000000289711 3 [(Cert.P 857148339413 2 [(Cert.P 78178433 2 [(Cert.P 21061 6 [(Cert.S 3,4),(Cert.S 2,2)],1)],1)],1),(Cert.P 1364917 2 [(Cert.P 16249 2 [(Cert.S 677,1)],1)],1),(Cert.S 5,1)],1)]),
  (2407,2,[(Cert.P 225193525686136609373680506685441 11 [(Cert.P 134698275862069 2 [(Cert.P 11224856321839 2 [(Cert.P 517267 2 [(Cert.S 31,1),(Cert.S 3,4)],1),(Cert.S 167,1)],1)],1),(Cert.S 2,11)],1)]),
  (622,2,[(Cert.P 3874092009685231502179176755448083 2 [(Cert.P 9603844974590051561 2 [(Cert.P 2658842364589 2 [(Cert.S 991,1),(Cert.S 499,1),(Cert.S 167,1)],1)],1)],1)]),
  (3731,2,[(Cert.P 16632016632016638370062370062370673 2 [(Cert.P 75337667794734617 2 [(Cert.P 579199733953 5 [(Cert.S 379,1),(Cert.S 223,1),(Cert.S 2,6)],1)],1),(Cert.S 883,1)],1)]),
  (3328,2,[(Cert.P 2000000000000000765000000000000073569 2 [(Cert.P 1533385425871267511 2 [(Cert.P 47567711 2 [(Cert.P 4756771 2 [(Cert.S 3109,1)],1)],1),(Cert.S 941,1)],1)],1)]),
  (493,2,[(Cert.P 11235955056179779584269662921348727 2 [(Cert.P 13940390888560520576016951515321 2 [(Cert.P 83846095243 2 [(Cert.P 153564277 2 [(Cert.P 154181 2 [(Cert.S 593,1)],1)],1)],1),(Cert.P 305305951 2 [(Cert.P 2035373 2 [(Cert.S 2557,1)],1)],1)],1)],1)]),
  (952,2,[(Cert.P 513288394934357027238931898179 2 [(Cert.P 2068226816778106952425001 2 [(Cert.P 2338529952193 5 [(Cert.S 1229,1),(Cert.S 881,1),(Cert.S 2,6)],1)],1)],1)]),
  (945,2,[(Cert.P 31080688918388618699280006517 2 [(Cert.P 4391647053831665909 2 [(Cert.P 11252062631 2 [(Cert.P 12642767 2 [(Cert.P 94349 2 [(Cert.S 103,1),(Cert.S 2,2)],1)],1)],1)],1)],1)]),
  (720,2,[(Cert.P 140861834964865590975263957471 2 [(Cert.P 54386808866743471419020833 2 [(Cert.P 26977583763265610822927 2 [(Cert.P 328371620921 2 [(Cert.P 1172755789 2 [(Cert.S 499,1),(Cert.S 139,1)],1)],1)],1)],1)],1)]),
  (889,2,[(Cert.P 274404884406942549221376140495311 2 [(Cert.P 16246588774833780297298764979 2 [(Cert.P 2459049851223937 5 [(Cert.P 36523 2 [(Cert.S 2029,1)],1),(Cert.S 257,1),(Cert.S 2,7)],1)],1)],1)]),
  (790,2,[(Cert.P 145454545454545510618181818181823593 2 [(Cert.P 87096567716557211747989 2 [(Cert.P 641818758937 2 [(Cert.P 173773 2 [(Cert.S 1609,1)],1),(Cert.S 23,1)],1)],1)],1)]),
  (2919,2,[(Cert.P 380952380952381099428571428571442831 2 [(Cert.P 1525774904980127399420026639 2 [(Cert.P 341018695494473 2 [(Cert.P 600385027279 2 [(Cert.P 33544811 3 [(Cert.S 23,1),(Cert.S 13,2),(Cert.S 5,1)],1)],1)],1)],1)],1)]),
  (1424,2,[(Cert.P 7434944237918218486988847583643401 2 [(Cert.P 1289733131 3 [(Cert.S 2687,1),(Cert.S 7,1),(Cert.S 5,1)],1),(Cert.P 6371537 2 [(Cert.P 20959 2 [(Cert.S 499,1)],1)],1),(Cert.S 167,1)],1)]),
  (1731,2,[(Cert.P 413244485768893181259362570380717 2 [(Cert.P 295663256771986050863827 2 [(Cert.P 34760537957 2 [(Cert.S 859,1),(Cert.S 307,1)],1),(Cert.P 48246241 11 [(Cert.S 83,1),(Cert.S 7,1),(Cert.S 2,5)],1)],1)],1)]),
  (564,2,[(Cert.P 30172056150196507207349912878189 2 [(Cert.P 13713861076376249263 2 [(Cert.P 4345916488213 2 [(Cert.S 1289,1),(Cert.S 227,1),(Cert.S 19,1)],1)],1)],1)]),
  (475,2,[(Cert.P 802005012531328631979949874686747 2 [(Cert.P 830981118574488311 2 [(Cert.P 3341579 2 [(Cert.P 72643 2 [(Cert.P 12107 2 [(Cert.S 6053,1)],1)],1)],1),(Cert.S 199,1),(Cert.S 13,1)],1)],1)]),
  (888,2,[(Cert.P 32164165902767738971711616088517 2 [(Cert.P 9081182141 2 [(Cert.P 454059107 2 [(Cert.S 601,1),(Cert.S 503,1)],1)],1),(Cert.P 1794733 2 [(Cert.P 149561 2 [(Cert.S 3739,1)],1)],1)],1)]),
  (1045,2,[(Cert.P 207318337306934879029750181403553 2 [(Cert.P 229970528574844636939 2 [(Cert.P 10697298752202281 2 [(Cert.P 458078989 2 [(Cert.P 38173249 2 [(Cert.P 22091 2 [(Cert.S 47,2)],1)],1)],1)],1)],1)],1)]),
  (2852,2,[(Cert.P 307692307692307812153846153846165571 2 [(Cert.P 1753204025863139149 2 [(Cert.P 6874436771 2 [(Cert.P 205391 2 [(Cert.S 23,1),(Cert.S 19,1),(Cert.S 5,1)],1)],1)],1)],1)]),
  (499,2,[(Cert.P 8000000000000003120000000000000304449 2 [(Cert.P 61943852794036398641369 2 [(Cert.P 920654297384357 2 [(Cert.P 37309705681 2 [(Cert.P 629381 2 [(Cert.P 31469 2 [(Cert.S 7867,1)],1)],1)],1)],1)],1)],1)]),
  (348,2,[(Cert.P 5521940741292936971187893697119 2 [(Cert.P 2265310009205969549591 2 [(Cert.P 28799702522699 2 [(Cert.P 2706230269 3 [(Cert.S 317,1),(Cert.S 19,1),(Cert.S 3,2)],1)],1)],1)],1)]),
  (317,2,[(Cert.P 568181818181818403977272727272749 2 [(Cert.P 70246468670681929831555487 2 [(Cert.P 151221047 2 [(Cert.P 238519 2 [(Cert.S 631,1)],1)],1),(Cert.P 42158581 2 [(Cert.S 661,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)]),
  (1752,2,[(Cert.P 2902525923184652579257098489961 2 [(Cert.P 1151796001263751023514721623 2 [(Cert.P 6523464852367729316131 2 [(Cert.P 12329633203 2 [(Cert.P 14831 2 [(Cert.S 1483,1)],1),(Cert.S 127,1)],1),(Cert.S 23,1)],1)],1)],1)]),
  (2017,2,[(Cert.P 169434090138936020332090816672321 19 [(Cert.P 6342307 2 [(Cert.P 1057051 2 [(Cert.S 3,6),(Cert.S 2,1)],1)],1),(Cert.S 283,1),(Cert.S 67,1),(Cert.S 11,1),(Cert.S 7,2),(Cert.S 5,1),(Cert.S 2,6)],1)]),
  (2122,2,[(Cert.P 2666666666666667713333333333333436391 2 [(Cert.P 122652137081093369971624031 2 [(Cert.P 18555542674900661115223 2 [(Cert.P 23539099609660277 2 [(Cert.P 1782239 2 [(Cert.P 46901 11 [(Cert.S 7,1),(Cert.S 5,2),(Cert.S 2,2)],1)],1),(Cert.S 701,1)],1)],1)],1)],1)]),
  (3613,2,[(Cert.P 500000000000000196500000000000019419 2 [(Cert.P 1895878846453429347833 2 [(Cert.P 85494693751 2 [(Cert.S 131,1),(Cert.S 5,5)],1)],1)],1)]),
  (214,2,[(Cert.P 445756951022455181813116398283853 2 [(Cert.P 145412513573780320249 2 [(Cert.P 35022281689253449 2 [(Cert.P 2788836977 2 [(Cert.P 76819 5 [(Cert.S 31,1),(Cert.S 7,1),(Cert.S 3,1)],1)],1)],1)],1)],1)]),
  (833,2,[(Cert.P 17796212919666818476685567 3 [(Cert.P 105356575969 2 [(Cert.P 156780619 2 [(Cert.P 19087 2 [(Cert.S 3181,1)],1)],1)],1),(Cert.S 19,1),(Cert.S 7,1)],1)]),
  (1306,2,[(Cert.P 5502511145589099167207112421 2 [(Cert.P 8337138099377422980616837 2 [(Cert.P 957432027629606953 2 [(Cert.P 25341938707 2 [(Cert.P 639851 5 [(Cert.S 67,1),(Cert.S 5,2)],1)],1)],1)],1)],1)]),
  (3381,2,[(Cert.P 110949402357175571604386606521 2 [(Cert.P 3116027786690227 2 [(Cert.P 57328398769 2 [(Cert.P 312083 2 [(Cert.P 156041 6 [(Cert.S 47,1),(Cert.S 5,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (632,2,[(Cert.P 164352042074122835976662010025481 2 [(Cert.P 8428097563 2 [(Cert.P 1473959 2 [(Cert.S 3163,1)],1)],1),(Cert.P 6342307 2 [(Cert.P 1057051 2 [(Cert.S 3,6),(Cert.S 2,1)],1)],1)],1)]),
  (2815,2,[(Cert.P 160600646417601894445225142031203 2 [(Cert.P 80300323208800947222612571015601 2 [(Cert.P 10677227502426913 5 [(Cert.S 151,2),(Cert.S 7,1),(Cert.S 3,4),(Cert.S 2,5)],1)],1)],1)]),
  (1018,2,[(Cert.P 123173566952532035473987282329217 2 [(Cert.P 191717791411043 2 [(Cert.P 315914537 2 [(Cert.P 331843 2 [(Cert.S 7901,1)],1)],1)],1),(Cert.S 163,1)],1)]),
  (1697,2,[(Cert.P 39603960396039619683168316831684733 2 [(Cert.P 10118023957 2 [(Cert.P 31228469 2 [(Cert.S 5471,1),(Cert.S 2,2)],1)],1),(Cert.P 553447 2 [(Cert.S 37,1),(Cert.S 3,3)],1),(Cert.P 131891 3 [(Cert.S 11,2),(Cert.S 5,1)],1)],1)]),
  (1086,2,[(Cert.P 221337400234312867628340403 2 [(Cert.P 3491911260842664337 2 [(Cert.P 72748151267555507 2 [(Cert.P 392477 3 [(Cert.S 107,1),(Cert.S 7,1)],1),(Cert.P 274831 2 [(Cert.S 9161,1)],1)],1)],1)],1)]),
  (2241,2,[(Cert.P 29368143511309874647659369241 2 [(Cert.P 4556000174710439687 2 [(Cert.P 43306077197 2 [(Cert.P 1684537 5 [(Cert.S 37,1),(Cert.S 7,1),(Cert.S 2,3)],1)],1)],1)],1)]),
  (158,2,[(Cert.P 5645730416372620457304163726182299 2 [(Cert.P 3274394368406455178385972283 2 [(Cert.P 162255058235139973889 2 [(Cert.P 188249067821 2 [(Cert.S 607,1),(Cert.S 11,2),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (1465,2,[(Cert.P 6482982171799030139384116693679351 2 [(Cert.P 807152745063494301487 3 [(Cert.P 1191561359 2 [(Cert.S 397,1),(Cert.S 241,1)],1),(Cert.S 17,1),(Cert.S 7,1)],1)],1)]),
  (1392,2,[(Cert.P 1019367991845056472477064220183527 2 [(Cert.P 888157004885327499644572889 2 [(Cert.P 583925604802523 2 [(Cert.P 24969223 2 [(Cert.S 83,1),(Cert.S 3,5)],1)],1)],1)],1)]),
  (1213,2,[(Cert.P 263403831098844529910804557 2 [(Cert.P 217044083120613886261 2 [(Cert.P 2784758572242929 2 [(Cert.P 7567278728921 2 [(Cert.P 859297 2 [(Cert.S 8951,1)],1),(Cert.S 137,1)],1)],1)],1)],1)])
]

private lemma chunk7_len : chunk7.length = 100 := by decide

private lemma chunk7_ok : checkChunkAux 701 chunk7 = true := by
  decide +kernel

private def chunk8 : List Entry := [
  (1432,2,[(Cert.P 2000000000000000801000000000000080379 2 [(Cert.P 1214720538860137999735893031 2 [(Cert.P 2131088664666908771466479 2 [(Cert.P 636262932941 2 [(Cert.P 44618719 2 [(Cert.P 7436453 2 [(Cert.P 80831 2 [(Cert.S 59,1),(Cert.S 5,1)],1)],1)],1)],1),(Cert.S 47,1)],1)],1)],1)]),
  (1005,2,[(Cert.P 14492753623188411608695652173913627 2 [(Cert.P 54103771032841 14 [(Cert.S 409,1),(Cert.S 241,1),(Cert.S 5,1),(Cert.S 3,2),(Cert.S 2,3)],1),(Cert.S 101,1),(Cert.S 61,1)],1)]),
  (2080,2,[(Cert.P 370569860478594829290508797977 2 [(Cert.P 728076745783 2 [(Cert.P 29167 2 [(Cert.S 4861,1)],1),(Cert.S 37,2)],1),(Cert.S 997,1)],1)]),
  (367,2,[(Cert.P 1220020525925219 2 [(Cert.P 14878299096649 2 [(Cert.P 6060091 2 [(Cert.S 2557,1)],1)],1)],1),(Cert.S 727,1),(Cert.S 127,1)]),
  (1276,2,[(Cert.P 1675796265069074901808812593609 2 [(Cert.P 209474533133634362726101574201 2 [(Cert.P 2242715194434760238261 2 [(Cert.P 2065884299099 2 [(Cert.P 454440013 2 [(Cert.S 2131,1),(Cert.S 13,1)],1)],1)],1)],1)],1)]),
  (1147,2,[(Cert.P 844581843834072524454075492737 2 [(Cert.P 50891818697 2 [(Cert.P 3670789 2 [(Cert.P 27809 3 [(Cert.S 11,1),(Cert.S 2,5)],1)],1)],1),(Cert.P 3642959 2 [(Cert.P 165589 2 [(Cert.P 13799 2 [(Cert.S 6899,1)],1)],1)],1)],1)]),
  (2832,2,[(Cert.P 5876821814762578769981194170193 2 [(Cert.P 874106795966010401 3 [(Cert.P 628936703 2 [(Cert.P 13672537 5 [(Cert.S 89,1),(Cert.S 37,1),(Cert.S 2,3)],1)],1),(Cert.S 2,5)],1)],1)]),
  (789,2,[(Cert.P 4255702947886333081 2 [(Cert.P 35464191232386109 2 [(Cert.P 2382594899 2 [(Cert.S 9833,1),(Cert.S 97,1)],1)],1)],1)]),
  (460,2,[(Cert.P 4678362573099417097076023391813057 2 [(Cert.P 4902381812398792310496470089 11 [(Cert.P 1054318488529 2 [(Cert.S 193,1),(Cert.S 89,1),(Cert.S 61,1)],1),(Cert.S 3,2),(Cert.S 2,3)],1)],1)]),
  (2931,2,[(Cert.P 1582591493570722698318496538081173 2 [(Cert.P 31108292023407103807721 2 [(Cert.P 31512025352707 2 [(Cert.P 123503 2 [(Cert.P 61751 7 [(Cert.S 5,3),(Cert.S 2,1)],1)],1),(Cert.S 277,1)],1)],1)],1)]),
  (2536,2,[(Cert.P 4672897196261684137850467289719819 2 [(Cert.P 8264266379916460874037407177 2 [(Cert.P 56856116465333 2 [(Cert.P 39153977 2 [(Cert.P 13633 5 [(Cert.S 3,1),(Cert.S 2,6)],1)],1)],1),(Cert.S 11,1)],1)],1)]),
  (2675,2,[(Cert.P 90691089111896550397780752773 2 [(Cert.P 22939050450150163559 2 [(Cert.P 6027409 7 [(Cert.S 19,1),(Cert.S 3,2),(Cert.S 2,4)],1),(Cert.S 659,1),(Cert.S 61,1)],1)],1)]),
  (868,2,[(Cert.P 42132316540094182854253784008681 2 [(Cert.P 125870624122925020049923 2 [(Cert.P 999568140762487 2 [(Cert.P 77925511 2 [(Cert.S 149,2)],1)],1)],1)],1)]),
  (1963,2,[(Cert.P 615384615384615635076923076923102483 2 [(Cert.P 37354899562013817838832285839693 2 [(Cert.P 8664120201757669127 2 [(Cert.P 21842797073947 2 [(Cert.P 12515311 2 [(Cert.P 15451 3 [(Cert.S 5,2),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)],1)],1)],1)]),
  (2374,2,[(Cert.P 34632034632034646147186147186148629 2 [(Cert.P 15317691612147269 2 [(Cert.P 587199439 10 [(Cert.S 151,1),(Cert.S 7,2),(Cert.S 3,2)],1)],1),(Cert.S 43,1)],1)]),
  (165,2,[(Cert.P 933768936542230664738433812707 2 [(Cert.P 1441799533935493 2 [(Cert.P 236095997 2 [(Cert.P 663191 2 [(Cert.S 6029,1)],1)],1)],1)],1)]),
  (3264,2,[(Cert.P 898622770741561849958753214823 2 [(Cert.P 1417623089572644401049313 2 [(Cert.P 5368724351172979 2 [(Cert.P 448619099 2 [(Cert.P 32789 2 [(Cert.S 1171,1)],1)],1)],1)],1)],1)]),
  (119,2,[(Cert.P 8000000000000003272000000000000334621 2 [(Cert.P 26218059764529234857 2 [(Cert.P 11837108860939 2 [(Cert.P 5346480967 2 [(Cert.P 624443 2 [(Cert.S 47,1),(Cert.S 13,1),(Cert.S 7,1)],1)],1)],1)],1)],1)]),
  (280,2,[(Cert.P 220264317180616830286343612334811 2 [(Cert.P 80000000000000011 3 [(Cert.S 409,1),(Cert.S 163,1),(Cert.S 43,1),(Cert.S 7,2),(Cert.S 3,2)],1)],1)]),
  (2637,2,[(Cert.P 78431372549019640000000000000003309 2 [(Cert.P 131990256982548412057 2 [(Cert.P 87295143506976463 2 [(Cert.P 4539883 2 [(Cert.P 10657 7 [(Cert.S 3,2),(Cert.S 2,5)],1)],1),(Cert.P 209201 2 [(Cert.S 523,1)],1)],1)],1)],1)]),
  (2656,2,[(Cert.P 743218134522482653660349312523257 2 [(Cert.P 5423683041351528501812345383 2 [(Cert.P 2353705579750998037 2 [(Cert.P 143855852081 2 [(Cert.P 33928267 2 [(Cert.S 47,1),(Cert.S 23,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)],1)],1)]),
  (25,2,[(Cert.P 835596406935450520994359724253221 2 [(Cert.P 33580727004153100543 2 [(Cert.P 20692547 3 [(Cert.S 43,1),(Cert.S 37,1),(Cert.S 7,1)],1),(Cert.S 631,1)],1)],1)]),
  (2238,2,[(Cert.P 10796221322537116453441295546559163 2 [(Cert.P 259030383305645346546181 2 [(Cert.P 182569269419 2 [(Cert.P 17137 5 [(Cert.S 3,2),(Cert.S 2,4)],1),(Cert.S 307,1)],1),(Cert.S 827,1)],1)],1)]),
  (865,2,[(Cert.P 124523541798194708994708994709 2 [(Cert.P 568673354575903352915939 2 [(Cert.P 569812980536977307531 2 [(Cert.P 4567308307 2 [(Cert.S 71,1),(Cert.S 31,1),(Cert.S 23,1),(Cert.S 11,1)],1),(Cert.S 401,1)],1)],1)],1)]),
  (792,2,[(Cert.P 2038735983690112971457696228338517 2 [(Cert.P 4143772324573400348491252496623 2 [(Cert.P 2343263636682439847 2 [(Cert.P 17282120227 2 [(Cert.S 641,1),(Cert.S 373,1)],1)],1)],1)],1)]),
  (885,2,[(Cert.P 1990049751243781916417910447761279 2 [(Cert.P 44131142751669444192529171237 2 [(Cert.P 6264116777 3 [(Cert.S 599,1),(Cert.S 41,1),(Cert.S 2,3)],1),(Cert.P 634681 7 [(Cert.S 41,1),(Cert.S 3,2),(Cert.S 2,3)],1)],1)],1)]),
  (182,2,[(Cert.P 161730516526837224461740624684127 2 [(Cert.P 5464223975033102848021 2 [(Cert.P 14677971612809 11 [(Cert.S 607,1),(Cert.S 421,1),(Cert.S 7,1),(Cert.S 2,3)],1)],1)],1)]),
  (1779,2,[(Cert.P 1107879795042238375848220468079261 2 [(Cert.P 411097261661 2 [(Cert.P 21319 2 [(Cert.S 17,1),(Cert.S 11,1)],1),(Cert.S 337,1)],1),(Cert.P 9668297 3 [(Cert.S 181,1),(Cert.S 11,1),(Cert.S 2,3)],1)],1)]),
  (2808,2,[(Cert.P 1435346262932470423972579144993 2 [(Cert.P 3685855645759951 2 [(Cert.P 121571 2 [(Cert.P 12157 2 [(Cert.S 1013,1)],1)],1),(Cert.S 443,1),(Cert.S 5,2)],1)],1)]),
  (1807,2,[(Cert.P 2666666666666667773333333333333448451 2 [(Cert.P 458984912029752021337 2 [(Cert.P 87337 2 [(Cert.S 1213,1)],1),(Cert.S 449,1),(Cert.S 347,1),(Cert.S 53,1)],1)],1)]),
  (2850,2,[(Cert.P 406814136791253665090261886600577 2 [(Cert.P 892857142857143 2 [(Cert.P 465893 2 [(Cert.S 2377,1)],1),(Cert.P 215767 2 [(Cert.P 11987 2 [(Cert.S 461,1)],1)],1)],1),(Cert.S 487,1)],1)]),
  (987,2,[(Cert.P 15399570736965713487136546068779 2 [(Cert.P 116259664294627982867 2 [(Cert.P 742465254202981 2 [(Cert.P 154674461 2 [(Cert.P 7733723 2 [(Cert.S 4733,1)],1)],1)],1)],1)],1)]),
  (1042,2,[(Cert.P 10962994432847542264176414259 2 [(Cert.P 1457786390111576509 2 [(Cert.P 1399741893281 2 [(Cert.P 105402251 2 [(Cert.P 421609 2 [(Cert.S 1597,1)],1)],1)],1)],1)],1)]),
  (3187,2,[(Cert.P 1898884405411821347258485639686767 2 [(Cert.P 159772935746151488373264889 2 [(Cert.P 4795759170570803 2 [(Cert.P 26156803 2 [(Cert.P 622781 2 [(Cert.P 31139 2 [(Cert.P 15569 2 [(Cert.S 139,1)],1)],1)],1)],1),(Cert.S 7,3)],1)],1)],1)]),
  (1482,2,[(Cert.P 296296296296296420000000000000012939 2 [(Cert.P 7054673721340390952380952380952689 2 [(Cert.P 1024835347391 2 [(Cert.P 3533914991 2 [(Cert.P 3970691 2 [(Cert.P 23357 2 [(Cert.S 5839,1)],1)],1)],1)],1),(Cert.P 548761 14 [(Cert.S 17,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,3)],1)],1)],1)]),
  (2537,2,[(Cert.P 2722603462334824189242721459969 2 [(Cert.P 98509249331260763207 2 [(Cert.P 1777629677 2 [(Cert.S 983,1),(Cert.S 47,1)],1),(Cert.S 71,1)],1)],1)]),
  (1302,2,[(Cert.P 22969694359504438457010781400291 2 [(Cert.P 933756951971627329151 2 [(Cert.P 4579301 2 [(Cert.S 23,1),(Cert.S 11,1),(Cert.S 5,2)],1),(Cert.P 1665067 2 [(Cert.P 21347 2 [(Cert.S 821,1)],1)],1)],1)],1)]),
  (1293,2,[(Cert.P 3058103975535169477064220183486373 2 [(Cert.P 4607107395418822737109 2 [(Cert.P 1366283331974739839 2 [(Cert.P 3889807 2 [(Cert.S 71,1),(Cert.S 23,1),(Cert.S 3,1)],1),(Cert.S 557,1)],1)],1)],1)]),
  (440,2,[(Cert.P 1091126958795086201955479 2 [(Cert.P 16843850715017 3 [(Cert.P 3573937 2 [(Cert.S 8273,1)],1),(Cert.S 13,1)],1)],1)]),
  (811,2,[(Cert.P 13471528765923773644637910565889 3 [(Cert.P 76311782905643 2 [(Cert.P 38155891452821 2 [(Cert.P 3132323 2 [(Cert.S 3617,1)],1),(Cert.S 5,1)],1)],1),(Cert.S 2,10)],1)]),
  (1698,2,[(Cert.P 380952380952381112571428571428588309 2 [(Cert.P 21922119495732830002021 2 [(Cert.P 118399123 2 [(Cert.P 6577729 2 [(Cert.P 34259 2 [(Cert.S 2447,1)],1)],1)],1),(Cert.S 157,1),(Cert.S 3,2)],1)],1)]),
  (2899,2,[(Cert.P 1848001848001848779856779856779939 2 [(Cert.P 29210949428315029369 2 [(Cert.P 15250387 2 [(Cert.P 24677 2 [(Cert.S 199,1)],1)],1),(Cert.P 374219 2 [(Cert.S 37,1),(Cert.S 13,1),(Cert.S 2,1)],1)],1)],1)]),
  (708,2,[(Cert.P 190476190476190556476190476190484659 2 [(Cert.P 1006646928688468477703 2 [(Cert.P 7781627747626571 2 [(Cert.P 13431391 2 [(Cert.S 9137,1)],1),(Cert.S 5,1),(Cert.S 2,1)],1)],1)],1)]),
  (183,2,[(Cert.P 70132989681683922678378875943511 2 [(Cert.P 153488662319145949323629 2 [(Cert.P 63108105933953 2 [(Cert.P 69745661 2 [(Cert.S 31,1),(Cert.S 23,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (3466,2,[(Cert.P 177777777777777852888888888888896861 2 [(Cert.P 10697011036200661 2 [(Cert.P 126976141 6 [(Cert.S 47,1),(Cert.S 5,1),(Cert.S 3,3),(Cert.S 2,2)],1)],1),(Cert.P 12801031 2 [(Cert.P 38791 2 [(Cert.S 431,1)],1)],1)],1)]),
  (1123,2,[(Cert.P 44198895027624328088397790055250599 2 [(Cert.P 82154079976996892357616710139871 2 [(Cert.P 224152355943894825127872937 2 [(Cert.P 1894121 2 [(Cert.P 47353 2 [(Cert.S 1973,1)],1)],1),(Cert.S 733,1),(Cert.S 97,1),(Cert.S 71,1),(Cert.S 53,1)],1)],1)],1)]),
  (1074,2,[(Cert.P 242666909333576103012103012103023 2 [(Cert.P 18563340517571 2 [(Cert.P 9618311149 2 [(Cert.P 2018957 2 [(Cert.S 7109,1)],1)],1)],1),(Cert.S 857,1)],1)]),
  (607,2,[(Cert.P 533333333333333559466666666666690657 2 [(Cert.P 69092114466187769161 2 [(Cert.P 929042761 2 [(Cert.P 7742023 2 [(Cert.S 9283,1)],1)],1),(Cert.S 103,1)],1)],1)]),
  (3196,2,[(Cert.P 4000000000000001698000000000000180999 5 [(Cert.P 822696916908382739 2 [(Cert.P 600202279 2 [(Cert.S 139,1),(Cert.S 13,1),(Cert.S 3,3)],1),(Cert.S 2,1)],1),(Cert.S 23,1)],1)]),
  (3313,2,[(Cert.P 307692307692307823076923076923090881 2 [(Cert.P 15448087965000749101 2 [(Cert.P 22110997 2 [(Cert.P 1842583 2 [(Cert.S 2309,1)],1)],1),(Cert.S 7,3)],1)],1)]),
  (1778,2,[(Cert.P 1142857142857143343428571428571480427 2 [(Cert.P 3223024641685192867751 2 [(Cert.P 106880982401 3 [(Cert.S 467,1),(Cert.S 37,1),(Cert.S 2,7)],1)],1)],1)]),
  (309,2,[(Cert.P 113453230139678843516767635787 2 [(Cert.P 145706861935506439 2 [(Cert.P 149348271491 3 [(Cert.S 349,1),(Cert.S 37,1),(Cert.S 11,1),(Cert.S 5,1)],1)],1)],1)]),
  (352,2,[(Cert.P 36363636363636379145454545454547109 2 [(Cert.P 42373727080456857145241 2 [(Cert.P 1059343177011421428631 2 [(Cert.P 22756453510811 2 [(Cert.P 104718851 2 [(Cert.P 2094377 3 [(Cert.S 389,1),(Cert.S 2,3)],1)],1)],1)],1)],1)],1)]),
  (833,2,[(Cert.P 307692307692307823692307692307706349 2 [(Cert.P 103835315429896567293019 2 [(Cert.P 5186865479 2 [(Cert.P 98869 2 [(Cert.S 11,1),(Cert.S 7,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1),(Cert.S 43,1),(Cert.S 3,3)],1)],1)]),
  (588,2,[(Cert.P 444444444444444634444444444444464767 2 [(Cert.P 30732767994846250876594583113 2 [(Cert.P 6667388665906104130457 2 [(Cert.P 20407992919 2 [(Cert.P 187639 2 [(Cert.S 2843,1)],1)],1),(Cert.S 173,1)],1)],1)],1)]),
  (3217,2,[(Cert.P 1000000000000000428000000000000045997 2 [(Cert.P 51040586309078496784999507 2 [(Cert.P 73465637626669 2 [(Cert.P 874590924127 2 [(Cert.P 145765154021 2 [(Cert.P 1153753 2 [(Cert.P 48073 2 [(Cert.S 2003,1)],1)],1)],1)],1)],1)],1)],1)]),
  (1490,2,[(Cert.P 16701461377870570830897703549061311 2 [(Cert.P 33953124991 2 [(Cert.P 1131770833 2 [(Cert.P 179989 2 [(Cert.S 53,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1)],1),(Cert.S 593,1),(Cert.S 281,1),(Cert.S 29,1)],1)]),
  (2929,2,[(Cert.P 4000000000000001716000000000000184773 2 [(Cert.P 515024431798239255161 2 [(Cert.P 5349235893209797 2 [(Cert.P 754937 3 [(Cert.S 17,1),(Cert.S 13,1),(Cert.S 2,3)],1),(Cert.S 829,1)],1)],1)],1)]),
  (480,2,[(Cert.P 7680853914325416078097232813 2 [(Cert.P 10046076247 2 [(Cert.P 229961 2 [(Cert.S 5749,1)],1)],1),(Cert.S 331,1),(Cert.S 83,1)],1)]),
  (1579,2,[(Cert.P 2666666666666667813333333333333456863 2 [(Cert.P 15215514623 2 [(Cert.S 167,1),(Cert.S 29,1),(Cert.S 23,1),(Cert.S 11,1)],1),(Cert.P 336562579 2 [(Cert.S 89,1),(Cert.S 71,1),(Cert.S 11,1)],1)],1)]),
  (2190,2,[(Cert.P 5676135381432316262472389 2 [(Cert.P 6781534597 2 [(Cert.P 586841 2 [(Cert.S 863,1)],1)],1),(Cert.S 101,1),(Cert.S 7,1)],1)]),
  (1303,2,[(Cert.P 8000000000000003448000000000000372173 2 [(Cert.P 7103604379467863 2 [(Cert.P 18540589499 2 [(Cert.P 45389 2 [(Cert.S 1621,1)],1),(Cert.S 167,1)],1)],1),(Cert.S 223,1),(Cert.S 11,2)],1)]),
  (1738,2,[(Cert.P 46783625730994172233918128654972943 2 [(Cert.P 4010792453 2 [(Cert.P 934481 2 [(Cert.P 11681 3 [(Cert.S 5,1),(Cert.S 2,5)],1)],1)],1),(Cert.P 61829087 2 [(Cert.P 2810413 2 [(Cert.S 47,1),(Cert.S 11,1),(Cert.S 3,2)],1)],1)],1)]),
  (475,2,[(Cert.P 4092071611253198698721227621483567 2 [(Cert.P 9824585429844822569 2 [(Cert.P 1228073178730602821 2 [(Cert.P 34671744176471 2 [(Cert.P 12251499709 2 [(Cert.S 2753,1),(Cert.S 31,1),(Cert.S 7,1)],1)],1)],1)],1)],1)]),
  (532,2,[(Cert.P 2562459961563101684817424727738749 2 [(Cert.P 1256445842189502049 2 [(Cert.P 1869711074686759 2 [(Cert.P 24992909 2 [(Cert.S 47,1),(Cert.S 37,1),(Cert.S 2,2)],1),(Cert.S 89,1)],1)],1)],1)]),
  (457,2,[(Cert.P 1333333333333333910666666666666729201 2 [(Cert.P 1237040462944915801 2 [(Cert.P 2061734104908193 2 [(Cert.P 390101 2 [(Cert.S 47,1),(Cert.S 5,2)],1),(Cert.S 11,2)],1)],1)],1)]),
  (1752,2,[(Cert.P 11111111111111115927777777777778301 2 [(Cert.P 647929961513200301079317 2 [(Cert.P 147872117009033 2 [(Cert.P 4368691 2 [(Cert.P 48541 2 [(Cert.S 809,1)],1)],1),(Cert.S 13,1)],1)],1)],1)]),
  (627,2,[(Cert.P 106666666666666712960000000000005027 2 [(Cert.P 5367214951155494940913504681 2 [(Cert.P 43414416852592117391 2 [(Cert.P 20355366503 5 [(Cert.S 761,1),(Cert.S 149,1),(Cert.S 2,1)],1)],1)],1)],1)]),
  (496,2,[(Cert.P 222222222222222318777777777777788273 2 [(Cert.P 1989007788460001313249871 2 [(Cert.P 153896401 22 [(Cert.S 7,1),(Cert.S 5,2),(Cert.S 3,2),(Cert.S 2,4)],1),(Cert.P 12534619 2 [(Cert.P 44449 2 [(Cert.S 463,1)],1)],1)],1)],1)]),
  (2829,2,[(Cert.P 1212504804550288557955910900297 3 [(Cert.P 172431617279 2 [(Cert.S 839,1),(Cert.S 239,1),(Cert.S 89,1)],1),(Cert.S 89,1),(Cert.S 23,1),(Cert.S 11,1)],1)]),
  (408,2,[(Cert.P 85494955733490544493007004217 2 [(Cert.P 1696241293 2 [(Cert.P 141353441 2 [(Cert.P 18797 3 [(Cert.S 37,1),(Cert.S 2,2)],1)],1)],1),(Cert.S 397,1),(Cert.S 61,1),(Cert.S 19,1)],1)]),
  (3347,2,[(Cert.P 34715835804251043001486033049 2 [(Cert.P 382568318858027 2 [(Cert.P 23138279839 2 [(Cert.P 3560831 2 [(Cert.S 13,2),(Cert.S 7,2)],1)],1)],1)],1)]),
  (630,2,[(Cert.P 559871229617188291133039400937811 2 [(Cert.P 123068646483426875293 2 [(Cert.P 173825771869246999 2 [(Cert.P 15484212708823 5 [(Cert.S 461,1),(Cert.S 23,1),(Cert.S 13,1),(Cert.S 3,5)],1)],1)],1)],1)]),
  (3531,2,[(Cert.P 310909020247950079514981928413213 2 [(Cert.P 75390160098920969814496102913 2 [(Cert.P 4635783976425558642727 2 [(Cert.P 62287209284827 2 [(Cert.P 8494817 2 [(Cert.P 24133 2 [(Cert.S 2011,1)],1)],1)],1)],1)],1)],1)]),
  (1112,2,[(Cert.P 142857142857142919642857142857149703 2 [(Cert.P 505827049251223596219151 2 [(Cert.P 1956460254327097 2 [(Cert.P 11645596751947 2 [(Cert.P 48397 5 [(Cert.S 37,1),(Cert.S 3,1),(Cert.S 2,2)],1),(Cert.S 269,1)],1)],1)],1)],1)]),
  (1173,2,[(Cert.P 25876401368861643746644154197477 2 [(Cert.P 21192585632951718530730373 2 [(Cert.P 2675127901 2 [(Cert.S 709,1),(Cert.S 5,2),(Cert.S 2,2)],1),(Cert.S 719,1),(Cert.S 11,1)],1)],1)]),
  (3052,2,[(Cert.P 114285714285714335828571428571434087 2 [(Cert.P 1060312631535924253195372063 2 [(Cert.P 39881875567 2 [(Cert.P 54181 2 [(Cert.S 7,1),(Cert.S 5,1),(Cert.S 3,2)],1),(Cert.S 13,1)],1),(Cert.S 43,1),(Cert.S 7,1),(Cert.S 3,1)],1)],1)]),
  (703,2,[(Cert.P 6723463121384565712187033297111 2 [(Cert.P 14218417580697793711140553 2 [(Cert.P 53921201 3 [(Cert.S 23,1),(Cert.S 5,2),(Cert.S 2,4)],1),(Cert.S 751,1),(Cert.S 199,1)],1)],1)]),
  (810,2,[(Cert.P 326197757390418084240570846075449 2 [(Cert.P 49046124704862472469 2 [(Cert.P 461143 2 [(Cert.S 17,1),(Cert.S 11,1),(Cert.S 3,2)],1),(Cert.S 47,1),(Cert.S 31,1),(Cert.S 29,1)],1)],1)]),
  (219,2,[(Cert.P 2365732273909039940588951 2 [(Cert.P 2986721 6 [(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,5)],1),(Cert.S 733,1),(Cert.S 23,2),(Cert.S 5,2)],1)]),
  (1142,2,[(Cert.P 31620553359683808395256916996048967 2 [(Cert.P 66880562048154694146385513 2 [(Cert.P 17553214480727 2 [(Cert.P 35281283 2 [(Cert.P 17640641 2 [(Cert.P 55127 2 [(Cert.S 641,1)],1)],1)],1)],1)],1)],1)]),
  (265,2,[(Cert.P 4499437570303714020247469066366923 2 [(Cert.P 2783773473114834141443 2 [(Cert.P 277102675006453727 2 [(Cert.P 489580697891261 2 [(Cert.P 184551043 2 [(Cert.S 37,1),(Cert.S 13,2),(Cert.S 3,1)],1)],1)],1)],1)],1)]),
  (232,2,[(Cert.P 4255319148936172091489361702127867 2 [(Cert.P 22740948891021116070115373 2 [(Cert.P 2779232569 2 [(Cert.P 2363293 2 [(Cert.P 65647 2 [(Cert.S 521,1)],1)],1)],1),(Cert.S 983,1),(Cert.S 397,1)],1)],1)]),
  (505,2,[(Cert.P 8198569349648489962901473692841 2 [(Cert.P 21045976623299 2 [(Cert.P 238943 2 [(Cert.P 10861 2 [(Cert.S 181,1)],1)],1),(Cert.S 61,1)],1),(Cert.S 173,1)],1)]),
  (2214,2,[(Cert.P 2666666666666667846666666666666797573 2 [(Cert.P 60045664738552351 2 [(Cert.P 2799331689443 2 [(Cert.P 2023981 2 [(Cert.S 61,1),(Cert.S 7,1),(Cert.S 5,1)],1)],1)],1),(Cert.S 11,2)],1)]),
  (907,2,[(Cert.P 33472803347280349556485355648537209 2 [(Cert.P 477366798338513227939 2 [(Cert.P 1749258473299 3 [(Cert.S 433,1),(Cert.S 211,1),(Cert.S 7,1),(Cert.S 3,1)],1)],1)],1)]),
  (884,2,[(Cert.P 85010520051856454933798057509621 2 [(Cert.P 3738369395420248677827531113 2 [(Cert.P 1556802328316824363 2 [(Cert.P 602376508093 2 [(Cert.P 50198042341 2 [(Cert.P 713243 2 [(Cert.P 356621 2 [(Cert.S 1621,1)],1)],1)],1)],1)],1)],1)],1)]),
  (1585,2,[(Cert.P 3021148036253777776435045317220693 2 [(Cert.P 153636624970362673457 2 [(Cert.P 167810577596471 2 [(Cert.P 16781057759647 2 [(Cert.P 64980901 2 [(Cert.S 41,1),(Cert.S 5,2),(Cert.S 3,3)],1)],1)],1)],1)],1)]),
  (186,2,[(Cert.P 296296296296296428000000000000014639 2 [(Cert.P 209544764000209637906647807637917 2 [(Cert.P 910953292643546167886725997 2 [(Cert.P 13526063025532252893727 2 [(Cert.P 61137066371 2 [(Cert.P 68693333 2 [(Cert.S 193,1),(Cert.S 101,1)],1)],1),(Cert.S 7,1)],1)],1)],1)],1)]),
  (601,2,[(Cert.P 75551847219054587248453666177 2 [(Cert.P 24987884211902257 2 [(Cert.P 177128588323 3 [(Cert.P 17551 3 [(Cert.S 5,2),(Cert.S 3,3)],1),(Cert.S 3,3)],1)],1)],1)]),
  (976,2,[(Cert.P 28887958054684917467103837765229 2 [(Cert.P 201830557038941387 2 [(Cert.P 856827071 2 [(Cert.P 7789337 3 [(Cert.S 389,1),(Cert.S 2,3)],1)],1)],1)],1)]),
  (1945,2,[(Cert.P 181818181818181899272727272727281791 2 [(Cert.P 85904883621045360641647 2 [(Cert.P 4122866381 2 [(Cert.S 2287,1),(Cert.S 23,1),(Cert.S 5,1)],1),(Cert.S 73,1)],1)],1)]),
  (1264,2,[(Cert.P 666666666666666964333333333333366613 2 [(Cert.P 373487309150323387 2 [(Cert.P 4206720673 2 [(Cert.P 189697 5 [(Cert.S 3,1),(Cert.S 2,8)],1)],1)],1),(Cert.S 41,1)],1)]),
  (667,2,[(Cert.P 2937148140426765334467289 2 [(Cert.P 231919144169 2 [(Cert.P 491354119 2 [(Cert.P 27297451 2 [(Cert.P 60661 2 [(Cert.S 337,1)],1)],1)],1)],1),(Cert.S 127,1)],1)]),
  (294,2,[(Cert.P 778134422721525491683688357163739 2 [(Cert.P 1194352789350862483 2 [(Cert.P 4182171107951 2 [(Cert.P 7603947469 2 [(Cert.S 31,1),(Cert.S 13,2),(Cert.S 3,3)],1)],1)],1)],1)]),
  (1841,2,[(Cert.P 9507420541732826727260626919311 2 [(Cert.P 2560114534068139260424493 2 [(Cert.P 4458607398985954727 2 [(Cert.P 90279439753 2 [(Cert.P 13691 2 [(Cert.S 37,2)],1),(Cert.S 31,1)],1)],1)],1)],1)]),
  (2988,2,[(Cert.P 55954229440317845118692909200277 2 [(Cert.P 23239945035310518751 3 [(Cert.S 107,1),(Cert.S 101,1),(Cert.S 61,1),(Cert.S 5,5),(Cert.S 3,1)],1)],1)]),
  (193,2,[(Cert.P 4000000000000001796000000000000201649 2 [(Cert.P 25619913128888672389 2 [(Cert.P 5199999011 2 [(Cert.P 901213 2 [(Cert.S 53,1),(Cert.S 13,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (2258,2,[(Cert.P 1663944384322899139387165123393 2 [(Cert.P 516403309 2 [(Cert.S 397,1),(Cert.S 61,1)],1),(Cert.S 809,1),(Cert.S 199,1),(Cert.S 149,1)],1)]),
  (3031,2,[(Cert.P 86277364146718794731106079583 2 [(Cert.P 45794045430053 2 [(Cert.P 101314259801 2 [(Cert.P 38967023 2 [(Cert.P 330229 2 [(Cert.S 9173,1)],1)],1)],1)],1),(Cert.S 499,1)],1)])
]

private lemma chunk8_len : chunk8.length = 100 := by decide

private lemma chunk8_ok : checkChunkAux 801 chunk8 = true := by
  decide +kernel

private def chunk9 : List Entry := [
  (466,2,[(Cert.P 1412678792159633339925834363411691 2 [(Cert.P 9757123200203 2 [(Cert.S 4801,1),(Cert.S 383,1),(Cert.S 269,1)],1),(Cert.P 660617 2 [(Cert.S 7507,1)],1)],1)]),
  (3469,2,[(Cert.P 31616554427898461886243637168423 2 [(Cert.P 1699043607621662355518191 2 [(Cert.P 1945076310084214669 2 [(Cert.P 56746223 2 [(Cert.S 137,1),(Cert.S 89,1)],1),(Cert.P 87881 2 [(Cert.S 13,3)],1)],1)],1)],1)]),
  (2664,2,[(Cert.P 16260162601626023601626016260163433 2 [(Cert.P 16157369032067155588162393 2 [(Cert.P 4266198534000673 2 [(Cert.P 5860313 2 [(Cert.S 5347,1)],1),(Cert.S 3,5)],1)],1)],1)]),
  (3091,2,[(Cert.P 267209993653762771502054176826227 2 [(Cert.P 132195761324680088551489 2 [(Cert.P 1948112508631 2 [(Cert.P 339984731 2 [(Cert.P 33998473 2 [(Cert.S 7741,1)],1)],1)],1)],1)],1)]),
  (728,2,[(Cert.P 377363403410346456397262530399 2 [(Cert.P 776467908251741679829758293 3 [(Cert.P 5929591 5 [(Cert.S 239,1),(Cert.S 5,1),(Cert.S 3,1)],1),(Cert.S 563,1),(Cert.S 43,1),(Cert.S 19,1),(Cert.S 13,1)],1)],1)]),
  (1593,2,[(Cert.P 23391812865497086619883040935673717 2 [(Cert.P 4281241834048242245453 2 [(Cert.P 119626600571 2 [(Cert.P 11962660057 5 [(Cert.P 81299 2 [(Cert.S 5807,1)],1),(Cert.S 2,3)],1)],1)],1)],1)]),
  (838,2,[(Cert.P 8000000000000003628000000000000411743 2 [(Cert.P 3280120040439355608851 2 [(Cert.P 22569661776679 2 [(Cert.P 48986317 2 [(Cert.P 26681 3 [(Cert.S 23,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (173,2,[(Cert.P 4000000000000001816000000000000206159 2 [(Cert.P 94055498798917 2 [(Cert.P 110393777933 2 [(Cert.P 27598444483 2 [(Cert.P 657105821 2 [(Cert.P 33767 2 [(Cert.P 16883 2 [(Cert.S 367,1)],1)],1)],1)],1)],1)],1),(Cert.P 6700079 2 [(Cert.S 139,1),(Cert.S 11,1),(Cert.S 7,1)],1)],1)]),
  (928,2,[(Cert.P 5305039787798410899204244031830513 2 [(Cert.P 19570467107037283 2 [(Cert.P 12679129 13 [(Cert.S 11,1),(Cert.S 7,1),(Cert.S 3,2),(Cert.S 2,3)],1),(Cert.S 61,1)],1),(Cert.S 331,1)],1)]),
  (807,2,[(Cert.P 655369891995861309640400997899 2 [(Cert.P 72421930372897469071 2 [(Cert.P 4094961599 2 [(Cert.S 61,1),(Cert.S 17,1),(Cert.S 13,2)],1),(Cert.S 3,2)],1)],1)]),
  (496,2,[(Cert.P 66602315509421493985844210657 2 [(Cert.P 854051029819212838349459 2 [(Cert.P 5278620612361 2 [(Cert.P 152461 6 [(Cert.S 7,1),(Cert.S 5,1),(Cert.S 3,2),(Cert.S 2,2)],1),(Cert.S 109,1)],1)],1)],1)]),
  (217,2,[(Cert.P 4219364774633180898935665235599 2 [(Cert.P 2380266103692749226463 2 [(Cert.P 21066911862467467 2 [(Cert.P 3511151977077911 2 [(Cert.P 40879 2 [(Cert.S 757,1)],1),(Cert.S 113,1),(Cert.S 11,1),(Cert.S 5,1)],1)],1)],1)],1)]),
  (694,2,[(Cert.P 4781829049611478572624028690974547 2 [(Cert.P 3898160353007 2 [(Cert.P 1949080176503 2 [(Cert.P 1857707 2 [(Cert.S 31,1),(Cert.S 19,2)],1)],1)],1),(Cert.P 589291 2 [(Cert.S 1511,1)],1)],1)]),
  (2485,2,[(Cert.P 3071701184908733482310840801407 2 [(Cert.P 880550986930907 2 [(Cert.P 228181 2 [(Cert.S 3803,1)],1),(Cert.P 212243 2 [(Cert.P 106121 2 [(Cert.S 379,1)],1)],1)],1),(Cert.S 37,1)],1)]),
  (924,2,[(Cert.P 1333333333333333943333333333333403179 2 [(Cert.P 803794876370319920408231341811 2 [(Cert.P 11482783948147427434403304883 2 [(Cert.P 1789510455056218371199 2 [(Cert.P 284805149 2 [(Cert.P 89113 5 [(Cert.S 47,1),(Cert.S 2,3)],1)],1),(Cert.S 647,1)],1)],1)],1)],1)]),
  (3073,2,[(Cert.P 2082548039176894666802726471893 2 [(Cert.P 862958826397301 2 [(Cert.P 8629588263973 2 [(Cert.P 26813 2 [(Cert.S 6703,1)],1),(Cert.S 13,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1),(Cert.S 809,1)],1)]),
  (2470,2,[(Cert.P 1318174328554951996704564178612691 2 [(Cert.P 134829938163891016655592317 2 [(Cert.P 20694327378623981 2 [(Cert.P 237509 2 [(Cert.P 59377 2 [(Cert.S 1237,1)],1)],1),(Cert.S 601,1),(Cert.S 43,1)],1)],1)],1)]),
  (1519,2,[(Cert.P 7850811037847782265606676329707 2 [(Cert.P 6827370609788531759219 2 [(Cert.P 1633912165963279 2 [(Cert.P 586493 2 [(Cert.S 7717,1)],1),(Cert.S 233,1)],1)],1)],1)]),
  (1992,2,[(Cert.P 13071895424836607313725490196079123 2 [(Cert.P 17471668579477399077871 2 [(Cert.P 250773866770087 2 [(Cert.P 6457859 2 [(Cert.S 31,1),(Cert.S 17,1),(Cert.S 11,1)],1),(Cert.S 43,1)],1)],1)],1)]),
  (1373,2,[(Cert.P 3549245785270631623779946761313409 2 [(Cert.P 1425301 2 [(Cert.S 4751,1)],1),(Cert.P 548761 14 [(Cert.S 17,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,3)],1),(Cert.S 547,1),(Cert.S 149,1)],1)]),
  (2926,2,[(Cert.P 103896103896103943948051948051953579 2 [(Cert.P 56640325308923458671281 2 [(Cert.P 149595138299 2 [(Cert.P 122018873 2 [(Cert.P 101009 3 [(Cert.S 59,1),(Cert.S 2,4)],1)],1)],1),(Cert.S 173,1)],1)],1)]),
  (2413,2,[(Cert.P 1000000000000000461000000000000053281 2 [(Cert.P 2257132538822680708288190682557 2 [(Cert.P 402414486921529 2 [(Cert.P 16767270288397 2 [(Cert.P 9909734213 2 [(Cert.P 16339 2 [(Cert.S 389,1)],1),(Cert.S 7,1)],1)],1)],1),(Cert.S 953,1)],1)],1)]),
  (1480,2,[(Cert.P 272776868521549498499727223131493 2 [(Cert.P 118267002122681459 2 [(Cert.P 18531338471119 2 [(Cert.P 364173613 2 [(Cert.P 2758891 2 [(Cert.S 2243,1)],1)],1)],1)],1)],1)]),
  (597,2,[(Cert.P 323157603324902276291 2 [(Cert.P 73949108312334617 2 [(Cert.P 1531164243671 2 [(Cert.P 2888989139 2 [(Cert.S 47,1),(Cert.S 31,1),(Cert.S 7,2)],1)],1)],1)],1)]),
  (2662,2,[(Cert.P 993315948301879110747023953 2 [(Cert.P 412076748965314883621 2 [(Cert.P 47849928121 2 [(Cert.S 9883,1),(Cert.S 3,3)],1)],1)],1)]),
  (1781,2,[(Cert.P 33898305084745778406779661016950973 2 [(Cert.P 11085310235706738739 2 [(Cert.P 17886179431 3 [(Cert.S 31,1),(Cert.S 7,2),(Cert.S 5,1),(Cert.S 3,4)],1)],1)],1)]),
  (1252,2,[(Cert.P 800000000000000370800000000000043029 2 [(Cert.P 5114141651364226282379 2 [(Cert.P 16282800206209 7 [(Cert.S 59,1),(Cert.S 3,7),(Cert.S 2,7)],1)],1)],1)]),
  (1213,2,[(Cert.P 84981622724085955852046994837371 2 [(Cert.P 6967064864614887587 2 [(Cert.P 39195149333 2 [(Cert.P 238994813 2 [(Cert.P 181607 2 [(Cert.P 90803 2 [(Cert.S 547,1)],1)],1)],1)],1)],1)],1)]),
  (1370,2,[(Cert.P 1717104832469594627178979202641 2 [(Cert.P 49133202590107 2 [(Cert.P 33699041557 2 [(Cert.P 16815889 7 [(Cert.S 31,1),(Cert.S 3,2),(Cert.S 2,4)],1)],1)],1),(Cert.S 353,1)],1)]),
  (2341,2,[(Cert.P 14482783591006198124479524964699 2 [(Cert.P 1511457273116906504328900539 2 [(Cert.P 10388534139880088557 2 [(Cert.P 102611701 2 [(Cert.P 114013 2 [(Cert.S 3167,1)],1)],1),(Cert.S 13,1),(Cert.S 7,1)],1)],1)],1)]),
  (1576,2,[(Cert.P 1000000000000000465500000000000054271 2 [(Cert.P 2137718183247930153313 2 [(Cert.P 12148334829332209 2 [(Cert.P 5102731 2 [(Cert.P 18899 2 [(Cert.S 859,1)],1)],1),(Cert.S 223,1)],1)],1)],1)]),
  (107,2,[(Cert.P 8376963350785344217801047120419303 2 [(Cert.P 172268938279192231749459431 2 [(Cert.P 826269549039245200007 2 [(Cert.P 31779598039970969231 2 [(Cert.P 83593124233819 2 [(Cert.P 207943095109 2 [(Cert.P 2549447 2 [(Cert.P 1274723 2 [(Cert.S 617,1),(Cert.S 2,1)],1)],1)],1)],1)],1)],1)],1)],1)]),
  (742,2,[(Cert.P 1217726869237972460073306503 2 [(Cert.P 101116998890832733 2 [(Cert.P 1142638243 2 [(Cert.P 190439707 2 [(Cert.P 598867 2 [(Cert.S 151,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)],1)],1)]),
  (3603,2,[(Cert.P 1766542919297326748874061907 2 [(Cert.P 3077600904699175520686519 2 [(Cert.P 8408745641254577925373 2 [(Cert.P 9293093 2 [(Cert.P 2323273 2 [(Cert.P 13829 2 [(Cert.S 3457,1)],1)],1)],1),(Cert.P 3945449 6 [(Cert.S 59,1),(Cert.S 13,1),(Cert.S 2,3)],1)],1)],1)],1)]),
  (2278,2,[(Cert.P 888888888888889304444444444444493139 2 [(Cert.P 914392701413 2 [(Cert.P 228598175353 2 [(Cert.P 12386117 2 [(Cert.P 3096529 2 [(Cert.S 2081,1)],1)],1)],1)],1),(Cert.P 138118177 5 [(Cert.S 41,1),(Cert.S 3,3),(Cert.S 2,5)],1)],1)]),
  (1465,2,[(Cert.P 242571255306246323347483323226211 2 [(Cert.P 5683455448092623 2 [(Cert.P 477842227013 2 [(Cert.P 91400579 2 [(Cert.P 471137 2 [(Cert.P 14723 2 [(Cert.S 433,1)],1)],1)],1)],1)],1),(Cert.S 11,2)],1)]),
  (1992,2,[(Cert.P 100326059694005564936042136945077 2 [(Cert.P 526027451678894973553627949 2 [(Cert.P 115783716619 2 [(Cert.P 338548879 2 [(Cert.P 989909 2 [(Cert.S 4057,1)],1)],1)],1),(Cert.S 19,1),(Cert.S 11,1)],1)],1)]),
  (797,2,[(Cert.P 742211881660312889364353119 2 [(Cert.P 166031560627015888703 2 [(Cert.P 101586618671 2 [(Cert.P 670583 2 [(Cert.S 17,1),(Cert.S 11,2)],1)],1)],1)],1)]),
  (1246,2,[(Cert.P 5551700208188760413601665510062763 2 [(Cert.P 1208467611708480716935495322173 2 [(Cert.P 625076933097301 2 [(Cert.P 1389986509 2 [(Cert.P 5036183 2 [(Cert.P 148123 2 [(Cert.S 13,1),(Cert.S 3,3),(Cert.S 2,1)],1)],1)],1)],1),(Cert.S 431,1)],1)],1)]),
  (693,2,[(Cert.P 484672240397431464921846601235941 2 [(Cert.P 139681847681345785690967 2 [(Cert.P 1900024705997861 2 [(Cert.P 151171621 2 [(Cert.S 503,1),(Cert.S 5,1),(Cert.S 3,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (1996,2,[(Cert.P 1108495984334735270928889151233 2 [(Cert.P 7395170303743529389 2 [(Cert.P 11157914081 2 [(Cert.P 350437 2 [(Cert.S 29,1),(Cert.S 19,1),(Cert.S 2,2)],1)],1)],1)],1)]),
  (259,2,[(Cert.P 8221993833504628744090441932169007 2 [(Cert.P 12340107946181 2 [(Cert.S 853,1),(Cert.S 151,1),(Cert.S 7,1),(Cert.S 5,1)],1),(Cert.P 9532687 2 [(Cert.S 53,1),(Cert.S 31,1),(Cert.S 3,1)],1)],1)]),
  (112,2,[(Cert.P 738007380073801085977859778597827 2 [(Cert.P 12377925275745736308245561 2 [(Cert.P 9923278237 2 [(Cert.P 183479 2 [(Cert.S 461,1)],1)],1),(Cert.S 479,1)],1)],1)]),
  (65,2,[(Cert.P 769230769230769593846153846153889 2 [(Cert.P 1289733131 3 [(Cert.S 2687,1),(Cert.S 7,1),(Cert.S 5,1)],1),(Cert.P 577547 2 [(Cert.P 288773 2 [(Cert.S 6563,1)],1)],1),(Cert.S 227,1)],1)]),
  (3756,2,[(Cert.P 88888888888888930888888888888893871 2 [(Cert.P 1361556071 7 [(Cert.S 23,2),(Cert.S 7,1),(Cert.S 5,1),(Cert.S 2,1)],1),(Cert.P 8644991 11 [(Cert.S 379,1),(Cert.S 5,1),(Cert.S 2,1)],1),(Cert.S 197,1)],1)]),
  (751,2,[(Cert.P 8000000000000003784000000000000447833 3 [(Cert.P 60549889839053 2 [(Cert.P 8574271 2 [(Cert.S 311,1),(Cert.S 5,1),(Cert.S 3,1)],1)],1),(Cert.S 241,1),(Cert.S 167,1),(Cert.S 2,3)],1)]),
  (862,2,[(Cert.P 10855471761942874596904954381 2 [(Cert.P 180924529365714576615082573 2 [(Cert.P 33898345331 2 [(Cert.P 72124139 2 [(Cert.P 65927 2 [(Cert.S 277,1)],1)],1)],1),(Cert.S 127,1),(Cert.S 13,2)],1)],1)]),
  (3753,2,[(Cert.P 198826921165125852271597574311573 2 [(Cert.P 46177263509462700481961621 2 [(Cert.P 348387113 2 [(Cert.P 43548389 2 [(Cert.P 13729 17 [(Cert.S 11,1),(Cert.S 2,5)],1)],1)],1),(Cert.S 449,1),(Cert.S 149,1)],1)],1)]),
  (2880,2,[(Cert.P 1557899407424529461118271801 2 [(Cert.P 598541250471011 2 [(Cert.P 777326299313 2 [(Cert.P 1184948627 2 [(Cert.P 63659 2 [(Cert.S 4547,1)],1)],1)],1)],1)],1)]),
  (347,2,[(Cert.P 21563342318059309433962264150944613 2 [(Cert.P 301553274769765165420171 2 [(Cert.P 3305417897289983179 2 [(Cert.P 163733 2 [(Cert.P 40933 2 [(Cert.S 379,1)],1)],1),(Cert.S 293,1),(Cert.S 83,1)],1)],1)],1)]),
  (400,2,[(Cert.P 20000000000000009510000000000001131 2 [(Cert.P 2794082162046608207 2 [(Cert.P 25936934092481 3 [(Cert.S 293,1),(Cert.S 71,1),(Cert.S 17,1),(Cert.S 2,6)],1)],1)],1)]),
  (855,2,[(Cert.P 156862745098039290352941176470597129 2 [(Cert.P 25081471447063639277271781 2 [(Cert.P 531660922357 2 [(Cert.P 1478857 2 [(Cert.S 1433,1)],1)],1),(Cert.S 31,1)],1)],1)]),
  (74,2,[(Cert.P 26578073089701009342192691029901841 2 [(Cert.P 404448938321537 2 [(Cert.P 101927655827 2 [(Cert.P 62801 3 [(Cert.S 5,2),(Cert.S 2,4)],1),(Cert.S 41,1)],1)],1),(Cert.S 547,1)],1)]),
  (1897,2,[(Cert.P 1491980604252145433793360686311163 2 [(Cert.P 277217848433380573 2 [(Cert.P 7881671779 2 [(Cert.P 1313611963 2 [(Cert.P 455167 2 [(Cert.S 8429,1)],1)],1)],1)],1)],1)]),
  (2274,2,[(Cert.P 12298931684046600375424889655523 2 [(Cert.P 14870427731333640318781 2 [(Cert.P 1587945319 2 [(Cert.P 264657553 5 [(Cert.S 877,1),(Cert.S 3,1),(Cert.S 2,4)],1)],1),(Cert.S 821,1)],1)],1)]),
  (1391,2,[(Cert.P 8000000000000003824000000000000457663 2 [(Cert.P 176443096646123 3 [(Cert.P 592357 2 [(Cert.P 49363 2 [(Cert.S 433,1)],1)],1),(Cert.S 23,2)],1),(Cert.S 293,1),(Cert.S 149,1)],1)]),
  (448,2,[(Cert.P 84285052046019678747524126596153 2 [(Cert.P 852190528654247338303042613 2 [(Cert.P 165931509345541193 2 [(Cert.P 6024234292243 2 [(Cert.P 8477983 2 [(Cert.P 470999 2 [(Cert.S 79,1),(Cert.S 11,1)],1)],1)],1)],1)],1)],1)]),
  (2715,2,[(Cert.P 417253429301622272570802691284643 2 [(Cert.P 1186894071255102299 2 [(Cert.P 972722551 2 [(Cert.S 1847,1),(Cert.S 5,2)],1),(Cert.S 11,1)],1)],1)]),
  (2380,2,[(Cert.P 10179282615057708689290122278633 2 [(Cert.P 241433502038565972945259 6 [(Cert.P 2566427623 2 [(Cert.S 673,1),(Cert.S 19,1),(Cert.S 11,1)],1),(Cert.S 97,1),(Cert.S 3,1)],1)],1)]),
  (141,2,[(Cert.P 266666666666666794666666666666682029 2 [(Cert.P 410104141019190260614061 2 [(Cert.P 7078083207096828799 2 [(Cert.P 393226844838712711 2 [(Cert.P 3968937061 2 [(Cert.P 6013541 2 [(Cert.S 101,1),(Cert.S 13,1),(Cert.S 5,1)],1)],1)],1)],1)],1)],1)]),
  (870,2,[(Cert.P 648712730946800596977890653793 2 [(Cert.P 17195984168177459971 2 [(Cert.P 4899140788654547 2 [(Cert.P 4793679832343 2 [(Cert.P 150963023 2 [(Cert.S 421,1),(Cert.S 7,2)],1)],1)],1)],1)],1)]),
  (2237,2,[(Cert.P 50000000000000024050000000000002899 2 [(Cert.P 3701432943138144735947916989 2 [(Cert.P 5313523403848434637 2 [(Cert.P 6220846274707 2 [(Cert.S 461,1),(Cert.S 89,1),(Cert.S 7,1),(Cert.S 3,3)],1)],1)],1)],1)]),
  (2362,2,[(Cert.P 298563164769546700951670087702947 2 [(Cert.P 3361337149478242713049 2 [(Cert.P 653622090071 3 [(Cert.P 238151 7 [(Cert.S 11,1),(Cert.S 5,2),(Cert.S 2,1)],1),(Cert.S 5,1)],1)],1)],1)]),
  (1345,2,[(Cert.P 286944045911047484074605451936889 2 [(Cert.P 1249886947725578823895378663 2 [(Cert.P 196279482187 2 [(Cert.P 10904415677 2 [(Cert.P 667999 2 [(Cert.S 37,1),(Cert.S 17,1),(Cert.S 3,2)],1)],1)],1),(Cert.P 470089 2 [(Cert.S 6529,1)],1)],1)],1)]),
  (568,2,[(Cert.P 820498682689365338115199656047 2 [(Cert.P 1890549960113745018698616719 2 [(Cert.P 92914204943431 2 [(Cert.P 110989 2 [(Cert.S 3083,1)],1),(Cert.S 31,1),(Cert.S 13,1)],1)],1)],1)]),
  (585,2,[(Cert.P 8602150537634412756989247311828459 2 [(Cert.P 4975856122338329508361 2 [(Cert.P 294081331107466283 2 [(Cert.P 7215537319 2 [(Cert.P 302843 2 [(Cert.S 2857,1)],1)],1)],1)],1)],1)]),
  (1500,2,[(Cert.P 1333333333333333978000000000000078049 2 [(Cert.P 1104291754007068768624643 2 [(Cert.P 1256874369376609 23 [(Cert.S 929,1),(Cert.S 149,1),(Cert.S 3,4),(Cert.S 2,5)],1)],1)],1)]),
  (3445,2,[(Cert.P 16877637130801695932489451476794241 2 [(Cert.P 446971322319960167703640134449 2 [(Cert.P 2087333111857229 2 [(Cert.P 17450867069 2 [(Cert.S 397,1),(Cert.S 61,1),(Cert.S 47,1)],1)],1)],1)],1)]),
  (766,2,[(Cert.P 8000000000000003876000000000000469863 2 [(Cert.P 50007180635211763583267 2 [(Cert.P 17702546689147477 2 [(Cert.P 43558433 2 [(Cert.P 14033 2 [(Cert.S 877,1)],1)],1),(Cert.S 13,2)],1)],1)],1)]),
  (273,2,[(Cert.P 3906162263933526825081077280491 2 [(Cert.P 4914128827 2 [(Cert.P 273007157 2 [(Cert.P 68251789 2 [(Cert.S 73,1),(Cert.S 11,1),(Cert.S 3,3)],1)],1)],1),(Cert.P 474581 3 [(Cert.S 61,1),(Cert.S 5,1),(Cert.S 2,2)],1)],1)]),
  (646,2,[(Cert.P 72072072072072107063063063063067313 2 [(Cert.P 667392770726417 2 [(Cert.P 5958864024343 2 [(Cert.P 966971 2 [(Cert.P 96697 7 [(Cert.S 17,1),(Cert.S 3,2),(Cert.S 2,3)],1)],1),(Cert.S 3,1)],1)],1),(Cert.S 59,1),(Cert.S 7,2)],1)]),
  (1449,2,[(Cert.P 130132084065326369444986661461391 2 [(Cert.P 148866090101160570559 2 [(Cert.P 8636701 2 [(Cert.P 28789 2 [(Cert.S 2399,1)],1)],1),(Cert.S 7,3),(Cert.S 3,2)],1)],1)]),
  (2190,2,[(Cert.P 3657482271497653904339465559547 2 [(Cert.P 1096083632720447656169 2 [(Cert.P 2932300510861 2 [(Cert.P 7265003 2 [(Cert.P 35267 2 [(Cert.S 229,1)],1)],1)],1)],1)],1)]),
  (1727,2,[(Cert.P 23460410557184762158357771260998461 2 [(Cert.P 19031381452187749 2 [(Cert.P 75521354968999 2 [(Cert.P 3037519 2 [(Cert.S 23,2),(Cert.S 11,1)],1),(Cert.S 313,1)],1)],1),(Cert.S 191,1)],1)]),
  (696,2,[(Cert.P 133333333333333398333333333333341261 2 [(Cert.P 5451076587626058803488689016081 17 [(Cert.P 6529853991613 2 [(Cert.P 77736357043 2 [(Cert.S 3547,1),(Cert.S 283,1)],1)],1),(Cert.S 43,1),(Cert.S 2,4)],1)],1)]),
  (2641,2,[(Cert.P 2814499173944493820767063604867 2 [(Cert.P 946115078301067 2 [(Cert.P 9510883 2 [(Cert.P 1585147 2 [(Cert.S 61,2)],1)],1),(Cert.S 179,1)],1),(Cert.S 7,1)],1)]),
  (112,2,[(Cert.P 328407224958949257307060755336637 2 [(Cert.P 92693591056783572017 2 [(Cert.P 9652613081 3 [(Cert.S 269,1),(Cert.S 11,1),(Cert.S 5,1),(Cert.S 2,3)],1)],1)],1)]),
  (505,2,[(Cert.P 65573770491803310754098360655741627 2 [(Cert.P 471851584159438518640882217 2 [(Cert.P 125745102765667951 2 [(Cert.P 3902747 2 [(Cert.P 12923 2 [(Cert.S 13,1),(Cert.S 7,1),(Cert.S 2,1)],1)],1),(Cert.S 503,1)],1)],1)],1)]),
  (1732,2,[(Cert.P 7104795737122561204262877442273961 2 [(Cert.P 33723861310773723744157 2 [(Cert.P 2810321775897810312013 2 [(Cert.P 197762441237 2 [(Cert.S 733,1),(Cert.S 421,1),(Cert.S 131,1)],1)],1)],1)],1)]),
  (3101,2,[(Cert.P 15451472718493488981168517624337 2 [(Cert.P 112541317434546446955253741 2 [(Cert.P 1256321918224452410753 2 [(Cert.P 435300612029 2 [(Cert.P 3752591483 2 [(Cert.P 23750579 2 [(Cert.P 11875289 2 [(Cert.P 13873 2 [(Cert.S 17,2)],1)],1)],1)],1)],1)],1)],1)],1)]),
  (3120,2,[(Cert.P 133333333333333398733333333333341379 2 [(Cert.P 36496560146924847825872567 2 [(Cert.P 49744406155891 2 [(Cert.P 993497227 2 [(Cert.P 165582871 2 [(Cert.P 5519429 2 [(Cert.P 1379857 5 [(Cert.S 19,1),(Cert.S 17,1),(Cert.S 2,4)],1)],1)],1)],1)],1)],1)],1)]),
  (1893,2,[(Cert.P 222222222222222331333333333333346753 2 [(Cert.P 2892636122279948542833077 2 [(Cert.P 26639242442513 2 [(Cert.P 237850378951 2 [(Cert.P 1585669193 5 [(Cert.S 683,1),(Cert.S 29,1),(Cert.S 2,3)],1)],1)],1)],1)],1)]),
  (274,2,[(Cert.P 16563146997929614766045548654245307 2 [(Cert.P 21290230489537 5 [(Cert.S 487,1),(Cert.S 139,1),(Cert.S 3,3),(Cert.S 2,6)],1),(Cert.S 61,2),(Cert.S 3,1)],1)]),
  (1353,2,[(Cert.P 3944773175542408252465483234714243 2 [(Cert.P 5841037121 3 [(Cert.S 347,1),(Cert.S 41,1),(Cert.S 2,6)],1),(Cert.P 29537 3 [(Cert.S 13,1),(Cert.S 2,5)],1),(Cert.S 479,1)],1)]),
  (184,2,[(Cert.P 10050251256281411984924623115578499 2 [(Cert.P 292645877171119657 2 [(Cert.P 2964843053 2 [(Cert.S 4423,1),(Cert.S 103,1)],1)],1)],1)]),
  (2093,2,[(Cert.P 1447178002894356719247467438495023 2 [(Cert.P 3724363504486075051 2 [(Cert.P 27335751067 2 [(Cert.S 727,1),(Cert.S 13,1),(Cert.S 3,2),(Cert.S 2,1)],1)],1)],1)]),
  (228,2,[(Cert.P 23200498703999853407648938777 2 [(Cert.P 2148227712137473 5 [(Cert.P 4053067 2 [(Cert.P 675511 2 [(Cert.S 23,1),(Cert.S 11,1),(Cert.S 5,1)],1)],1),(Cert.S 2,8)],1)],1)]),
  (547,2,[(Cert.P 6324110671936762017391304347826473 2 [(Cert.P 1993336606637642018353 2 [(Cert.P 7320573731 2 [(Cert.P 322919 2 [(Cert.P 161459 2 [(Cert.S 41,1),(Cert.S 11,1)],1)],1)],1),(Cert.S 593,1)],1)],1)]),
  (1610,2,[(Cert.P 69538006866878212490764483462997 2 [(Cert.P 2821701301204277409948242309 2 [(Cert.P 13108134816378688939 2 [(Cert.P 23398943267569 2 [(Cert.P 137201797 5 [(Cert.S 67,2),(Cert.S 3,3)],1)],1)],1)],1)],1)]),
  (349,2,[(Cert.P 12195121951219518231707317073171479 2 [(Cert.P 22215878577089750197 3 [(Cert.P 91431829 2 [(Cert.S 59,1),(Cert.S 3,4),(Cert.S 2,2)],1),(Cert.S 3,5)],1)],1)]),
  (498,2,[(Cert.P 368272597586369198342828551751 2 [(Cert.P 42052707099891721 2 [(Cert.P 803054257 2 [(Cert.P 539687 2 [(Cert.S 5507,1)],1)],1)],1)],1)]),
  (127,2,[(Cert.P 3118908382066278350097465886939763 2 [(Cert.P 3242108505266401611327927117401 2 [(Cert.P 16210542526332008056639635587 2 [(Cert.P 3646053128000743 2 [(Cert.P 19602436172047 2 [(Cert.P 14084699 2 [(Cert.P 7042349 2 [(Cert.S 137,1),(Cert.S 71,1)],1)],1)],1)],1)],1)],1)],1)]),
  (984,2,[(Cert.P 42633923813178167018396538125389 2 [(Cert.P 1184275661477171306066570503483 2 [(Cert.P 197379276912861884344428417247 2 [(Cert.P 520386035240788162799 2 [(Cert.P 344729081 3 [(Cert.S 3389,1),(Cert.S 2,3)],1),(Cert.S 331,1)],1)],1)],1)],1)]),
  (2745,2,[(Cert.P 305131512480942586149098659 2 [(Cert.P 123407496588504203 2 [(Cert.P 471539 2 [(Cert.S 5483,1)],1),(Cert.S 31,1),(Cert.S 19,1),(Cert.S 2,1)],1)],1)]),
  (992,2,[(Cert.P 2000000000000000995000000000000123877 2 [(Cert.P 319872869726655997040536209289 2 [(Cert.P 247311685851839591 2 [(Cert.P 5027682168161 3 [(Cert.S 197,1),(Cert.S 43,2),(Cert.S 2,5)],1)],1)],1)],1)]),
  (171,2,[(Cert.P 18912529550827432586288416075651291 2 [(Cert.P 234495866131 2 [(Cert.P 486617 2 [(Cert.S 4679,1)],1)],1),(Cert.S 487,1),(Cert.S 137,1),(Cert.S 19,2)],1)]),
  (4,2,[(Cert.P 935226012563359105980045550183 2 [(Cert.P 9839719846846359720346417 2 [(Cert.P 132292377286481 3 [(Cert.S 857,1),(Cert.S 181,1),(Cert.S 5,1),(Cert.S 2,4)],1)],1)],1)]),
  (907,2,[(Cert.P 460166810468795167788323267184383 2 [(Cert.P 166687937425026893 2 [(Cert.P 5953140622322389 2 [(Cert.P 567568369 2 [(Cert.P 3941447 2 [(Cert.P 10211 2 [(Cert.S 1021,1)],1)],1)],1)],1)],1)],1)]),
  (1498,2,[(Cert.P 8000000000000003996000000000000499749 2 [(Cert.P 3801836345756864672654591 2 [(Cert.P 24428685637453348793 2 [(Cert.P 2012910813896947 2 [(Cert.P 10285523 2 [(Cert.P 395597 2 [(Cert.P 98899 2 [(Cert.S 53,1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1),(Cert.S 3,1),(Cert.S 2,1)],1)],1)],1)],1)]),
  (2671,2,[(Cert.P 1065956029313791339107261825449767 2 [(Cert.P 2920006067535199 2 [(Cert.P 28075129 2 [(Cert.S 127,1),(Cert.S 61,1)],1),(Cert.S 3,3)],1),(Cert.S 691,1)],1)])
]

private lemma chunk9_len : chunk9.length = 100 := by decide

private lemma chunk9_ok : checkChunkAux 901 chunk9 = true := by
  decide +kernel

private lemma exists_small_prime {n : ℕ} (hlo : BASE < n) (hhi : n ≤ BASE + 1000) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 3818 ∧ (n ^ 2 + e).Prime := by
  set idx := n - BASE - 1
  have hidx : idx < 1000 := by omega
  have hn_eq : ∀ s i : ℕ, BASE + s + i = n →
      (∃ e : ℕ, 0 < e ∧ e ≤ 3818 ∧ ((BASE + s + i) ^ 2 + e).Prime) →
      ∃ e : ℕ, 0 < e ∧ e ≤ 3818 ∧ (n ^ 2 + e).Prime := by
    intro s i h; rw [h]; exact id
  by_cases h0 : idx < 100
  · exact hn_eq 1 idx (by omega)
      (checkChunkAux_sound 1 chunk0 chunk0_ok idx (by rw [chunk0_len]; omega))
  · by_cases h1 : idx < 200
    · exact hn_eq 101 (idx - 100) (by omega)
        (checkChunkAux_sound 101 chunk1 chunk1_ok (idx - 100) (by rw [chunk1_len]; omega))
    · by_cases h2 : idx < 300
      · exact hn_eq 201 (idx - 200) (by omega)
          (checkChunkAux_sound 201 chunk2 chunk2_ok (idx - 200) (by rw [chunk2_len]; omega))
      · by_cases h3 : idx < 400
        · exact hn_eq 301 (idx - 300) (by omega)
            (checkChunkAux_sound 301 chunk3 chunk3_ok (idx - 300) (by rw [chunk3_len]; omega))
        · by_cases h4 : idx < 500
          · exact hn_eq 401 (idx - 400) (by omega)
              (checkChunkAux_sound 401 chunk4 chunk4_ok (idx - 400) (by rw [chunk4_len]; omega))
          · by_cases h5 : idx < 600
            · exact hn_eq 501 (idx - 500) (by omega)
                (checkChunkAux_sound 501 chunk5 chunk5_ok (idx - 500) (by rw [chunk5_len]; omega))
            · by_cases h6 : idx < 700
              · exact hn_eq 601 (idx - 600) (by omega)
                  (checkChunkAux_sound 601 chunk6 chunk6_ok (idx - 600) (by rw [chunk6_len]; omega))
              · by_cases h7 : idx < 800
                · exact hn_eq 701 (idx - 700) (by omega)
                    (checkChunkAux_sound 701 chunk7 chunk7_ok (idx - 700) (by rw [chunk7_len]; omega))
                · by_cases h8 : idx < 900
                  · exact hn_eq 801 (idx - 800) (by omega)
                      (checkChunkAux_sound 801 chunk8 chunk8_ok (idx - 800) (by rw [chunk8_len]; omega))
                  · exact hn_eq 901 (idx - 900) (by omega)
                      (checkChunkAux_sound 901 chunk9 chunk9_ok (idx - 900) (by rw [chunk9_len]; omega))

end OMA.Proof_OeisA217317_R1_H2_R1_H2_R1_H1

open OMA.Proof_OeisA217317_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi d _ hd_log _
  have hd_gt : 3818 < d := lower_bound_d hlo hd_log
  obtain ⟨e, he0, hele, hprime⟩ := exists_small_prime hlo hhi
  exact ⟨e, he0, lt_of_le_of_lt hele hd_gt, hprime⟩
