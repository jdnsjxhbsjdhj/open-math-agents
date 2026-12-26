import OMAReductions.R_oeis_a187714_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a187714.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a187714.R1.H1.R1.H1.R1.H1.R1
-- Credit: @justinehler

namespace OEISA187714H1

private def force {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

private theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by
  cases x <;> rfl

-- Section 1: Trial division and Lucas (n - 1) certificates for small/medium primes

private def noDivisors (n d : ℕ) : ℕ → Bool
  | 0 => n < d * d
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else noDivisors n (d + 2) fuel

private theorem noDivisors_sound (n d fuel : ℕ) (hd : 2 ≤ d)
    (h : noDivisors n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → (k - d) % 2 = 0 → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hsq _
    simp only [noDivisors, decide_eq_true_eq] at h
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | succ f ih =>
    unfold noDivisors at h
    by_cases hlt : n < d * d
    · intro k hdk hsq _
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : n % d == 0
      · simp [hmod] at h
      · simp only [hmod] at h
        intro k hdk hsq hpar
        by_cases heq : k = d
        · subst heq
          intro hdvd
          exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · have hk2 : d + 2 ≤ k := by omega
          exact ih (d + 2) (by omega) h k hk2 hsq (by omega)

private def isSmallPrime (n : ℕ) : Bool :=
  n == 2 || (3 ≤ n && n % 2 == 1 && noDivisors n 3 100)

private theorem prime_of_isSmallPrime {n : ℕ} (h : isSmallPrime n = true) : n.Prime := by
  simp only [isSmallPrime, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · decide
  · by_contra hnp
    have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
    have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hne2 : Nat.minFac n ≠ 2 := by
      intro heq
      have h2dvd : 2 ∣ n := heq ▸ hdvd
      omega
    have hge3 : 3 ≤ Nat.minFac n := by
      have := hp.two_le
      omega
    have hmin_odd : Nat.minFac n % 2 = 1 := by
      rcases Nat.even_or_odd (Nat.minFac n) with he | ho
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp he)
        exact absurd this.symm hne2
      · exact Nat.odd_iff.mp ho
    exact noDivisors_sound n 3 100 (by omega) hnd (Nat.minFac n) hge3 hsq (by omega) hdvd

private def powModAcc (fuel base exp acc n : ℕ) : ℕ :=
  match fuel with
  | 0 => acc % n
  | fuel + 1 =>
    if exp == 0 then acc % n
    else
      let acc' := if exp % 2 == 1 then (acc * base) % n else acc
      force acc' fun a => force ((base * base) % n) fun b2 => powModAcc fuel b2 (exp / 2) a n

private theorem powModAcc_eq (fuel base exp acc n : ℕ) (h : exp < 2 ^ fuel) :
    powModAcc fuel base exp acc n = (acc * base ^ exp) % n := by
  induction fuel generalizing base exp acc with
  | zero =>
    have he : exp = 0 := by omega
    simp [powModAcc, he]
  | succ k ih =>
    unfold powModAcc
    by_cases he : exp = 0
    · simp [he]
    · have hhalf : exp / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      simp only [beq_iff_eq, he, ↓reduceIte]
      rw [force_eq, force_eq, ih ((base * base) % n) (exp / 2) _ hhalf]
      have hpow_mod : ((base * base) % n) ^ (exp / 2) % n = (base * base) ^ (exp / 2) % n := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hdecomp : exp = 2 * (exp / 2) + 1 := by omega
        calc (((acc * base) % n) * ((base * base) % n) ^ (exp / 2)) % n
            = (((acc * base) % n) * (((base * base) % n) ^ (exp / 2) % n)) % n := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((acc * base) % n) * ((base * base) ^ (exp / 2) % n)) % n := by
                rw [hpow_mod]
          _ = ((acc * base) * (base * base) ^ (exp / 2)) % n := by
                rw [← Nat.mul_mod]
          _ = (acc * base ^ (2 * (exp / 2) + 1)) % n := by
                congr 1; rw [pow_add, pow_one, pow_mul, sq]; ring
          _ = (acc * base ^ exp) % n := by rw [← hdecomp]
      · simp only [hodd, ↓reduceIte]
        have hdecomp : exp = 2 * (exp / 2) := by omega
        calc (acc * ((base * base) % n) ^ (exp / 2)) % n
            = (acc * (((base * base) % n) ^ (exp / 2) % n)) % n := by
                simp only [Nat.mul_mod, Nat.mod_mod]
          _ = (acc * ((base * base) ^ (exp / 2) % n)) % n := by
                rw [hpow_mod]
          _ = (acc * (base * base) ^ (exp / 2)) % n := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * base ^ (2 * (exp / 2))) % n := by
                congr 1; rw [pow_mul, sq]
          _ = (acc * base ^ exp) % n := by rw [← hdecomp]

private def powMod (a e n : ℕ) : ℕ :=
  powModAcc 48 (a % n) e 1 n

private theorem powMod_eq (a e n : ℕ) (he : e < 2 ^ 48) : powMod a e n = a ^ e % n := by
  unfold powMod
  rw [powModAcc_eq 48 (a % n) e 1 n he, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

private inductive Cert
  | small (p : ℕ)
  | lucas (p a : ℕ) (factors : List (Cert × ℕ))

private def Cert.p : Cert → ℕ
  | .small p => p
  | .lucas p _ _ => p

private def prodPowers : List (Cert × ℕ) → ℕ
  | [] => 1
  | (c, k) :: rest => c.p ^ k * prodPowers rest

mutual
private def checkCert : Cert → Bool
  | .small p => isSmallPrime p
  | .lucas p a fs =>
    2 ≤ p &&
    p < 2 ^ 48 &&
    a < p &&
    prodPowers fs == p - 1 &&
    powMod a (p - 1) p == 1 &&
    checkFactors p a fs

private def checkFactors (p a : ℕ) : List (Cert × ℕ) → Bool
  | [] => true
  | (c, k) :: rest =>
    checkCert c &&
    0 < k &&
    powMod a ((p - 1) / c.p) p != 1 &&
    checkFactors p a rest
end

private theorem prime_dvd_prodPowers {q : ℕ} (hq : q.Prime) :
    ∀ fs : List (Cert × ℕ),
      (∀ entry ∈ fs, entry.1.p.Prime) →
      q ∣ prodPowers fs →
      ∃ entry ∈ fs, q = entry.1.p
  | [], _, hd => absurd hd hq.not_dvd_one
  | (c, k) :: rest, hprimes, hd => by
    simp only [prodPowers] at hd
    rcases hq.dvd_mul.mp hd with hck | hrest
    · have hc : q ∣ c.p := hq.dvd_of_dvd_pow hck
      have heq : q = c.p :=
        (Nat.prime_dvd_prime_iff_eq hq (hprimes (c, k) (by simp))).mp hc
      exact ⟨(c, k), by simp, heq⟩
    · rcases prime_dvd_prodPowers hq rest (fun e he => hprimes e (by simp [he])) hrest with
        ⟨e, he, hqe⟩
      exact ⟨e, by simp [he], hqe⟩

mutual
private theorem checkCert_sound : ∀ c : Cert, checkCert c = true → c.p.Prime
  | .small p, h => by
    simp only [checkCert] at h
    exact prime_of_isSmallPrime h
  | .lucas p a fs, h => by
    simp only [checkCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hp2, hplt⟩, _⟩, hprod⟩, hpow1⟩, hfs⟩
    have hmod1 : a ^ (p - 1) % p = 1 := by
      rwa [powMod_eq a (p - 1) p (by omega)] at hpow1
    have hza : (a : ZMod p) ^ (p - 1) = 1 := by
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, hmod1, Nat.cast_one]
    have hdata := checkFactors_sound p a (by omega) fs hfs
    refine lucas_primality p (a : ZMod p) hza ?_
    intro q hq hdvd
    rw [← hprod] at hdvd
    rcases prime_dvd_prodPowers hq fs (fun e he => (hdata e he).1) hdvd with ⟨e, he, rfl⟩
    have hne1 : a ^ ((p - 1) / e.1.p) % p ≠ 1 := (hdata e he).2
    intro hzeq
    apply hne1
    have hm : a ^ ((p - 1) / e.1.p) % p = 1 % p := by
      have : ((a ^ ((p - 1) / e.1.p) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        simpa [Nat.cast_pow] using hzeq
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
    rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at hm

private theorem checkFactors_sound (p a : ℕ) (hplt : p - 1 < 2 ^ 48) :
    ∀ fs : List (Cert × ℕ),
      checkFactors p a fs = true →
      ∀ entry ∈ fs, entry.1.p.Prime ∧ a ^ ((p - 1) / entry.1.p) % p ≠ 1
  | [], _, _, he => by cases he
  | (c, k) :: rest, h, entry, he => by
    simp only [checkFactors, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hc, _⟩, hne⟩, hrest⟩
    simp only [List.mem_cons] at he
    rcases he with rfl | hmem
    · refine ⟨checkCert_sound c hc, ?_⟩
      have hdiv_lt : (p - 1) / c.p < 2 ^ 48 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) hplt
      rwa [powMod_eq a ((p - 1) / c.p) p hdiv_lt] at hne
    · exact checkFactors_sound p a hplt rest hrest entry hmem
end

-- Section 2: Elementary Lucas-Lehmer-Riesel (n + 1) primality test (no Jacobi symbols needed)

private def pow2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, k =>
    if k == 0 then 1
    else if k == 1 then 2
    else
      force (pow2Fuel fuel (k / 2)) fun t =>
      if k % 2 == 0 then t * t else 2 * (t * t)

private theorem pow2Fuel_eq : ∀ fuel k : ℕ, k < 2 ^ fuel → pow2Fuel fuel k = 2 ^ k
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | fuel + 1, k, hk => by
    unfold pow2Fuel
    by_cases h0 : k = 0
    · subst h0; rfl
    · by_cases h1 : k = 1
      · subst h1; rfl
      · simp only [beq_iff_eq, h0, h1, ↓reduceIte, force_eq]
        have hhalf : k / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        rw [pow2Fuel_eq fuel (k / 2) hhalf]
        by_cases hp : k % 2 = 0
        · simp only [hp, ↓reduceIte]
          rw [← pow_add, show k / 2 + k / 2 = k by omega]
        · simp only [hp, ↓reduceIte]
          rw [← pow_add, ← pow_succ', show k / 2 + k / 2 + 1 = k by omega]

private def pow2 (k : ℕ) : ℕ := pow2Fuel 12 k

private theorem pow2_eq (k : ℕ) (hk : k < 4096) : pow2 k = 2 ^ k :=
  pow2Fuel_eq 12 k (by omega)

private def lucasVPair (n P : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (2 % n, P % n)
  | fuel + 1, m =>
    if m == 0 then (2 % n, P % n)
    else
      let (v, v1) := lucasVPair n P fuel (m / 2)
      let c2 := n - 2
      let cP := n - P % n
      if m % 2 == 0 then
        force ((v * v + c2) % n) fun a => force ((v * v1 + cP) % n) fun b => (a, b)
      else
        force ((v * v1 + cP) % n) fun a => force ((v1 * v1 + c2) % n) fun b => (a, b)

-- Compute 2^k squarings of v mod n with recursion depth k (≤ 10)
private def lucasSqPow (n : ℕ) : ℕ → ℕ → ℕ
  | 0, v => force ((v * v + (n - 2)) % n) id
  | k + 1, v => force (lucasSqPow n k v) fun v' => lucasSqPow n k v'

-- Compute i squarings of v mod n with recursion depth ≤ fuel
private def lucasSqBin (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, v => v % n
  | fuel + 1, b, i, v =>
    if i == 0 then v % n
    else
      let v' := if i % 2 == 1 then lucasSqPow n b v else v
      force v' fun w => lucasSqBin n fuel (b + 1) (i / 2) w

private def checkLLR (k s P : ℕ) : Bool :=
  let p2 := pow2 s
  let n := k * p2 - 1
  2 ≤ s && s < 4096 && 1 ≤ k && k < 2 ^ 24 && k + 2 < p2 &&
  lucasSqBin n 12 0 (s - 2) (lucasVPair n P 24 k).1 == 0

private structure QElem (q : ℕ) (P : ZMod q) where
  a : ZMod q
  b : ZMod q

private theorem QElem.ext' {q : ℕ} {P : ZMod q} {x y : QElem q P}
    (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

namespace QElem

variable {q : ℕ} {P : ZMod q}

private instance : Zero (QElem q P) := ⟨⟨0, 0⟩⟩
private instance : One (QElem q P) := ⟨⟨1, 0⟩⟩
private instance : Add (QElem q P) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg (QElem q P) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Sub (QElem q P) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Mul (QElem q P) :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + P * x.b * y.b⟩⟩

private theorem zero_a : (0 : QElem q P).a = 0 := rfl
private theorem zero_b : (0 : QElem q P).b = 0 := rfl
private theorem one_a : (1 : QElem q P).a = 1 := rfl
private theorem one_b : (1 : QElem q P).b = 0 := rfl
private theorem add_a (x y : QElem q P) : (x + y).a = x.a + y.a := rfl
private theorem add_b (x y : QElem q P) : (x + y).b = x.b + y.b := rfl
private theorem neg_a (x : QElem q P) : (-x).a = -x.a := rfl
private theorem neg_b (x : QElem q P) : (-x).b = -x.b := rfl
private theorem sub_a (x y : QElem q P) : (x - y).a = x.a - y.a := rfl
private theorem sub_b (x y : QElem q P) : (x - y).b = x.b - y.b := rfl
private theorem mul_a (x y : QElem q P) : (x * y).a = x.a * y.a - x.b * y.b := rfl
private theorem mul_b (x y : QElem q P) : (x * y).b = x.a * y.b + x.b * y.a + P * x.b * y.b := rfl

private instance : CommRing (QElem q P) where
  add_assoc x y z := by apply ext' <;> simp only [add_a, add_b] <;> ring
  zero_add x := by apply ext' <;> simp only [add_a, add_b, zero_a, zero_b] <;> ring
  add_zero x := by apply ext' <;> simp only [add_a, add_b, zero_a, zero_b] <;> ring
  add_comm x y := by apply ext' <;> simp only [add_a, add_b] <;> ring
  neg_add_cancel x := by apply ext' <;> simp only [add_a, add_b, neg_a, neg_b, zero_a, zero_b] <;> ring
  sub_eq_add_neg x y := by apply ext' <;> simp only [add_a, add_b, neg_a, neg_b, sub_a, sub_b] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib x y z := by apply ext' <;> simp only [add_a, add_b, mul_a, mul_b] <;> ring
  right_distrib x y z := by apply ext' <;> simp only [add_a, add_b, mul_a, mul_b] <;> ring
  zero_mul x := by apply ext' <;> simp only [zero_a, zero_b, mul_a, mul_b] <;> ring
  mul_zero x := by apply ext' <;> simp only [zero_a, zero_b, mul_a, mul_b] <;> ring
  mul_assoc x y z := by apply ext' <;> simp only [mul_a, mul_b] <;> ring
  one_mul x := by apply ext' <;> simp only [one_a, one_b, mul_a, mul_b] <;> ring
  mul_one x := by apply ext' <;> simp only [one_a, one_b, mul_a, mul_b] <;> ring
  mul_comm x y := by apply ext' <;> simp only [mul_a, mul_b] <;> ring

private def ofZMod (z : ZMod q) : QElem q P := ⟨z, 0⟩

private def ofZModHom : ZMod q →+* QElem q P where
  toFun := ofZMod
  map_one' := rfl
  map_mul' x y := by
    apply ext'
    · rw [mul_a]; dsimp only [ofZMod]; ring
    · rw [mul_b]; dsimp only [ofZMod]; ring
  map_zero' := rfl
  map_add' x y := by
    apply ext'
    · rw [add_a]; dsimp only [ofZMod]
    · rw [add_b]; dsimp only [ofZMod]; ring

private theorem natCast_eq (m : ℕ) : ((m : ℕ) : QElem q P) = ⟨(m : ZMod q), 0⟩ :=
  (map_natCast (ofZModHom (q := q) (P := P)) m).symm

private instance [NeZero q] : CharP (QElem q P) q where
  cast_eq_zero_iff m := by
    rw [natCast_eq]
    constructor
    · intro h
      have : (m : ZMod q) = 0 := congrArg QElem.a h
      exact (ZMod.natCast_eq_zero_iff m q).mp this
    · intro h
      apply ext'
      · exact (ZMod.natCast_eq_zero_iff m q).mpr h
      · rfl

private def α : QElem q P := ⟨0, 1⟩
private def β : QElem q P := ⟨P, -1⟩

private theorem α_mul_β : (α (q := q) (P := P)) * β = 1 := by
  apply ext'
  · rw [mul_a, one_a]; dsimp only [α, β]; ring
  · rw [mul_b, one_b]; dsimp only [α, β]; ring

private theorem β_mul_α : (β (q := q) (P := P)) * α = 1 := by
  rw [mul_comm, α_mul_β]

private theorem α_add_β : (α (q := q) (P := P)) + β = ofZMod P := by
  apply ext'
  · rw [add_a]; dsimp only [α, β, ofZMod]; ring
  · rw [add_b]; dsimp only [α, β, ofZMod]; ring

private theorem α_quad : (α (q := q) (P := P)) ^ 2 - ofZMod P * α + 1 = 0 := by
  have h1 : α (q := q) (P := P) * α = ofZMod P * α - 1 := by
    apply ext'
    · rw [mul_a]; change 0 * 0 - 1 * 1 = (ofZMod P * α).a - 1; rw [mul_a]; dsimp only [α, ofZMod]; ring
    · rw [mul_b]; change 0 * 1 + 1 * 0 + P * 1 * 1 = (ofZMod P * α).b - 0; rw [mul_b]; dsimp only [α, ofZMod]; ring
  rw [sq, h1]; ring

private theorem mod_eq_zmod_of_dvd {n q a : ℕ} (hqn : q ∣ n) :
    ((a % n : ℕ) : ZMod q) = (a : ZMod q) := by
  have hq_eq : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
  calc ((a % n : ℕ) : ZMod q)
      = ((a % n : ℕ) : ZMod q) + (n : ZMod q) * ((a / n : ℕ) : ZMod q) := by rw [hq_eq, zero_mul, add_zero]
    _ = ((a % n + n * (a / n) : ℕ) : ZMod q) := by push_cast; rfl
    _ = (a : ZMod q) := by rw [Nat.mod_add_div]

private theorem mod_sub_eq_zmod {n q x c : ℕ} (hqn : q ∣ n) (hcn : c ≤ n) :
    (((x + (n - c)) % n : ℕ) : ZMod q) = (x : ZMod q) - (c : ZMod q) := by
  rw [mod_eq_zmod_of_dvd hqn]
  have hq_eq : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
  calc ((x + (n - c) : ℕ) : ZMod q)
      = (x : ZMod q) + ((n - c : ℕ) : ZMod q) := by push_cast; rfl
    _ = (x : ZMod q) + ((n : ZMod q) - (c : ZMod q)) := by rw [Nat.cast_sub hcn]
    _ = (x : ZMod q) - (c : ZMod q) := by rw [hq_eq]; ring

private theorem ofZMod_two : ofZMod (2 : ZMod q) = (2 : QElem q P) :=
  map_ofNat (ofZModHom (q := q) (P := P)) 2

private theorem lucasVPair_spec {n q P : ℕ} (hqn : q ∣ n) (hn2 : 2 ≤ n) :
    ∀ fuel m : ℕ, m < 2 ^ fuel →
      let p := lucasVPair n P fuel m
      ofZMod (p.1 : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ m + β ^ m ∧
      ofZMod (p.2 : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ (m + 1) + β ^ (m + 1)
  | 0, m, hm => by
    have h0 : m = 0 := by omega
    subst h0
    simp only [lucasVPair, zero_add, pow_zero, pow_one, mod_eq_zmod_of_dvd hqn]
    constructor
    · rw [Nat.cast_ofNat, ofZMod_two]; ring
    · rw [← α_add_β]
  | fuel + 1, m, hm => by
    unfold lucasVPair
    by_cases h0 : m = 0
    · subst h0
      simp only [beq_iff_eq, ↓reduceIte, zero_add, pow_zero, pow_one, mod_eq_zmod_of_dvd hqn]
      constructor
      · rw [Nat.cast_ofNat, ofZMod_two]; ring
      · rw [← α_add_β]
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hhalf : m / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih := lucasVPair_spec (P := P) hqn hn2 fuel (m / 2) hhalf
      set pair := lucasVPair n P fuel (m / 2)
      set v := pair.1
      set v1 := pair.2
      have hv : ofZMod (v : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ (m / 2) + β ^ (m / 2) := ih.1
      have hv1 : ofZMod (v1 : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ (m / 2 + 1) + β ^ (m / 2 + 1) := ih.2
      have hPm : ((P % n : ℕ) : ZMod q) = (P : ZMod q) := mod_eq_zmod_of_dvd hqn
      have hP_le : P % n ≤ n := le_of_lt (Nat.mod_lt P (by omega))
      have hab : (α (q := q) (P := (P : ZMod q))) * β = 1 := α_mul_β
      have hstep_sq : ∀ (x r : ℕ),
          ofZMod (x : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ r + β ^ r →
          ofZMod (((x * x + (n - 2)) % n : ℕ) : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ (2 * r) + β ^ (2 * r) := by
        intro x r hx
        rw [mod_sub_eq_zmod hqn hn2, Nat.cast_mul, Nat.cast_ofNat]
        change ofZModHom ((x : ZMod q) * (x : ZMod q) - 2) = _
        rw [map_sub, map_mul]
        change ofZMod (x : ZMod q) * ofZMod (x : ZMod q) - ofZMod 2 = _
        rw [hx, ofZMod_two, show 2 * r = r + r by ring, pow_add, pow_add]
        have hp : (α (q := q) (P := (P : ZMod q)) * β) ^ r = 1 := by rw [hab, one_pow]
        have : (α (q := q) (P := (P : ZMod q)) ^ r + β ^ r) * (α ^ r + β ^ r) - 2 =
            α ^ r * α ^ r + β ^ r * β ^ r + 2 * ((α * β) ^ r - 1) := by
          rw [mul_pow]; ring
        rw [this, hp]; ring
      have hstep_mul : ∀ (x y r : ℕ),
          ofZMod (x : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ r + β ^ r →
          ofZMod (y : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ (r + 1) + β ^ (r + 1) →
          ofZMod (((x * y + (n - P % n)) % n : ℕ) : ZMod q) =
            α (q := q) (P := (P : ZMod q)) ^ (2 * r + 1) + β ^ (2 * r + 1) := by
        intro x y r hx hy
        rw [mod_sub_eq_zmod hqn hP_le, hPm, Nat.cast_mul]
        change ofZModHom ((x : ZMod q) * (y : ZMod q) - (P : ZMod q)) = _
        rw [map_sub, map_mul]
        change ofZMod (x : ZMod q) * ofZMod (y : ZMod q) - ofZMod (P : ZMod q) = _
        rw [hx, hy, ← α_add_β, show 2 * r + 1 = r + (r + 1) by ring]
        have hp : (α (q := q) (P := (P : ZMod q)) * β) ^ r = 1 := by rw [hab, one_pow]
        have : (α (q := q) (P := (P : ZMod q)) ^ r + β ^ r) * (α ^ (r + 1) + β ^ (r + 1)) - (α + β) =
            α ^ r * α ^ (r + 1) + β ^ r * β ^ (r + 1) + (α + β) * ((α * β) ^ r - 1) := by
          rw [mul_pow, pow_succ, pow_succ]; ring
        rw [this, hp, pow_add α r (r + 1), pow_add β r (r + 1)]; ring
      by_cases hpar : m % 2 = 0
      · simp only [hpar, ↓reduceIte, force_eq]
        have hdecomp : m = 2 * (m / 2) := by omega
        rw [hdecomp]
        exact ⟨hstep_sq v (m / 2) hv, hstep_mul v v1 (m / 2) hv hv1⟩
      · simp only [hpar, ↓reduceIte, force_eq]
        have hdecomp : m = 2 * (m / 2) + 1 := by omega
        rw [hdecomp]
        refine ⟨hstep_mul v v1 (m / 2) hv hv1, ?_⟩
        have := hstep_sq v1 (m / 2 + 1) hv1
        rwa [show 2 * (m / 2 + 1) = 2 * (m / 2) + 1 + 1 by ring] at this

private theorem lucasSqPow_spec {n q P : ℕ} (hqn : q ∣ n) (hn2 : 2 ≤ n) :
    ∀ k x r : ℕ,
      ofZMod (x : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ r + β ^ r →
      ofZMod ((lucasSqPow n k x : ℕ) : ZMod q) =
        α (q := q) (P := (P : ZMod q)) ^ (r * 2 ^ (2 ^ k)) + β ^ (r * 2 ^ (2 ^ k))
  | 0, x, r, hx => by
    simp only [lucasSqPow, force_eq, id, pow_zero, pow_one]
    rw [mod_sub_eq_zmod hqn hn2, Nat.cast_mul, Nat.cast_ofNat]
    change ofZModHom ((x : ZMod q) * (x : ZMod q) - 2) = _
    rw [map_sub, map_mul]
    change ofZMod (x : ZMod q) * ofZMod (x : ZMod q) - ofZMod 2 = _
    rw [hx, ofZMod_two, show r * 2 = r + r by ring, pow_add, pow_add]
    have hp : (α (q := q) (P := (P : ZMod q)) * β) ^ r = 1 := by rw [α_mul_β, one_pow]
    have : (α (q := q) (P := (P : ZMod q)) ^ r + β ^ r) * (α ^ r + β ^ r) - 2 =
        α ^ r * α ^ r + β ^ r * β ^ r + 2 * ((α * β) ^ r - 1) := by
      rw [mul_pow]; ring
    rw [this, hp]; ring
  | k + 1, x, r, hx => by
    unfold lucasSqPow
    rw [force_eq]
    have h1 := lucasSqPow_spec hqn hn2 k x r hx
    have h2 := lucasSqPow_spec hqn hn2 k (lucasSqPow n k x) (r * 2 ^ (2 ^ k)) h1
    rwa [show r * 2 ^ (2 ^ k) * 2 ^ (2 ^ k) = r * 2 ^ (2 ^ (k + 1)) by
      rw [mul_assoc, ← pow_add, ← two_mul, ← pow_succ']] at h2

private theorem lucasSqBin_spec {n q P : ℕ} (hqn : q ∣ n) (hn2 : 2 ≤ n) :
    ∀ fuel b i x r : ℕ, i < 2 ^ fuel →
      ofZMod (x : ZMod q) = α (q := q) (P := (P : ZMod q)) ^ r + β ^ r →
      ofZMod ((lucasSqBin n fuel b i x : ℕ) : ZMod q) =
        α (q := q) (P := (P : ZMod q)) ^ (r * 2 ^ (i * 2 ^ b)) + β ^ (r * 2 ^ (i * 2 ^ b))
  | 0, b, i, x, r, hi, hx => by
    have h0 : i = 0 := by omega
    subst h0
    simp only [lucasSqBin, zero_mul, pow_zero, mul_one, mod_eq_zmod_of_dvd hqn]
    exact hx
  | fuel + 1, b, i, x, r, hi, hx => by
    unfold lucasSqBin
    by_cases h0 : i = 0
    · subst h0
      simp only [beq_iff_eq, ↓reduceIte, zero_mul, pow_zero, mul_one, mod_eq_zmod_of_dvd hqn]
      exact hx
    · simp only [beq_iff_eq, h0, ↓reduceIte, force_eq]
      have hhalf : i / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      by_cases hodd : i % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hx' := lucasSqPow_spec hqn hn2 b x r hx
        have hrec := lucasSqBin_spec hqn hn2 fuel (b + 1) (i / 2)
          (lucasSqPow n b x) (r * 2 ^ (2 ^ b)) hhalf hx'
        have hexp : r * 2 ^ (2 ^ b) * 2 ^ (i / 2 * 2 ^ (b + 1)) = r * 2 ^ (i * 2 ^ b) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          rw [pow_succ']
          have : i = 2 * (i / 2) + 1 := by omega
          calc 2 ^ b + i / 2 * (2 * 2 ^ b) = (2 * (i / 2) + 1) * 2 ^ b := by ring
            _ = i * 2 ^ b := by rw [← this]
        rwa [hexp] at hrec
      · simp only [hodd, ↓reduceIte]
        have hrec := lucasSqBin_spec hqn hn2 fuel (b + 1) (i / 2) x r hhalf hx
        have hexp : i / 2 * 2 ^ (b + 1) = i * 2 ^ b := by
          rw [pow_succ']
          have : i = 2 * (i / 2) := by omega
          calc i / 2 * (2 * 2 ^ b) = (2 * (i / 2)) * 2 ^ b := by ring
            _ = i * 2 ^ b := by rw [← this]
        rwa [hexp] at hrec

private theorem two_pow_dvd_of_pow_eq_neg_one {q : ℕ} [Fact q.Prime] (hqodd : q ≠ 2)
    {P : ZMod q} {k s : ℕ} (hs : 1 ≤ s)
    (hneg : (α (q := q) (P := P)) ^ (k * 2 ^ (s - 1)) = -1) :
    let u : (QElem q P)ˣ := ⟨α, β, α_mul_β, β_mul_α⟩
    2 ^ s ∣ orderOf u := by
  intro u
  have hu_neg : (u ^ (k * 2 ^ (s - 1)) : QElem q P) = -1 := by
    simpa [u] using hneg
  have hu_sq : u ^ (k * 2 ^ s) = 1 := by
    apply Units.ext
    have heq : k * 2 ^ s = (k * 2 ^ (s - 1)) * 2 := by
      have : 2 ^ s = 2 ^ (s - 1) * 2 := by
        cases s with
        | zero => omega
        | succ t => simp [pow_succ]
      rw [this]; ring
    rw [heq, pow_mul]
    simp [hu_neg]
  have hne1 : (-1 : QElem q P) ≠ 1 := by
    intro h
    have ha : (-1 : ZMod q) = 1 := congrArg QElem.a h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -ha
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ q := (Fact.out : q.Prime).two_le
    omega
  have hu_ne : u ^ (k * 2 ^ (s - 1)) ≠ 1 := by
    intro h
    apply hne1
    have : ((u ^ (k * 2 ^ (s - 1)) : (QElem q P)ˣ) : QElem q P) = 1 := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val] at this
    rwa [hu_neg] at this
  have hdvd : orderOf u ∣ k * 2 ^ s := orderOf_dvd_of_pow_eq_one hu_sq
  have hndvd : ¬ orderOf u ∣ k * 2 ^ (s - 1) := by
    intro h
    exact hu_ne (orderOf_dvd_iff_pow_eq_one.mp h)
  have hpos : orderOf u ≠ 0 := by
    intro h
    have := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k * 2 ^ s, by
      by_contra hk0
      have hmul0 : k * 2 ^ s = 0 := Nat.eq_zero_of_not_pos hk0
      have hk : k = 0 := (Nat.mul_eq_zero.mp hmul0).resolve_right (by positivity)
      subst hk; simp at hu_ne, hu_sq⟩)
    omega
  rcases Nat.exists_eq_two_pow_mul_odd hpos with ⟨a, b, hbodd, hab⟩
  rw [hab] at hdvd hndvd ⊢
  have hb_dvd_k : b ∣ k := by
    have hcop : Nat.Coprime b (2 ^ s) := by
      have : Nat.Coprime b 2 := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
        intro h2
        have := Nat.odd_iff.mp hbodd
        omega) |>.symm
      exact this.pow_right s
    exact hcop.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_left b (2 ^ a)) hdvd)
  have hsa : s ≤ a := by
    by_contra hlt
    have ha_le : a ≤ s - 1 := by omega
    have hpow : 2 ^ a ∣ 2 ^ (s - 1) := Nat.pow_dvd_pow 2 ha_le
    exact hndvd (by rw [mul_comm k (2 ^ (s - 1))]; exact mul_dvd_mul hpow hb_dvd_k)
  exact dvd_trans (Nat.pow_dvd_pow 2 hsa) (dvd_mul_right (2 ^ a) b)

private theorem llr_order_le {q : ℕ} [Fact q.Prime] (hqodd : q ≠ 2)
    {P : ZMod q} {k s : ℕ} (hs : 2 ≤ s)
    (hneg : (α (q := q) (P := P)) ^ (k * 2 ^ (s - 1)) = -1) :
    2 ^ s ≤ q + 1 := by
  set u : (QElem q P)ˣ := ⟨α, β, α_mul_β, β_mul_α⟩
  have h2dvd : 2 ^ s ∣ orderOf u := two_pow_dvd_of_pow_eq_neg_one hqodd (by omega) hneg
  have hq3 : 3 ≤ q := by have := (Fact.out : q.Prime).two_le; omega
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hq_frob : (α (q := q) (P := P)) ^ q * α ^ q - ofZMod P * α ^ q + 1 = 0 := by
    have hP_pow : (ofZMod (P : ZMod q) : QElem q P) ^ q = ofZMod P := by
      have : ∀ (m : ℕ) (z : ZMod q), (ofZMod z : QElem q P) ^ m = ofZMod (z ^ m) := by
        intro m z
        exact (map_pow (ofZModHom (q := q) (P := P)) z m).symm
      rw [this q P, ZMod.pow_card P]
    have h0 : ((α (q := q) (P := P)) ^ 2 - ofZMod P * α + 1) ^ q = 0 := by
      rw [α_quad]; exact zero_pow (by omega)
    have hsub : ((α (q := q) (P := P)) ^ 2 - ofZMod P * α + 1) ^ q =
        (α ^ 2) ^ q - (ofZMod P * α) ^ q + 1 ^ q := by
      rw [add_pow_char, sub_pow_char]
    rw [hsub, mul_pow, hP_pow, one_pow, ← pow_mul, mul_comm 2 q, pow_mul, sq] at h0
    exact h0
  set Δ : ZMod q := P ^ 2 - 4
  by_cases hΔ0 : Δ = 0
  · have hfac : (P - 2) * (P + 2) = 0 := by linear_combination hΔ0
    rcases mul_eq_zero.mp hfac with hP2 | hPm2
    · have hPeq : P = 2 := by linear_combination hP2
      subst hPeq
      have hsq0 : (α (q := q) (P := (2 : ZMod q)) - 1) ^ 2 = 0 := by
        have := α_quad (q := q) (P := (2 : ZMod q))
        rw [ofZMod_two] at this
        linear_combination this
      have hpowq : (α (q := q) (P := (2 : ZMod q)) - 1) ^ q = 0 := by
        calc (α - 1) ^ q = (α - 1) ^ 2 * (α - 1) ^ (q - 2) := by
              rw [← pow_add, show 2 + (q - 2) = q by omega]
          _ = 0 := by rw [hsq0, zero_mul]
      have hαq : (α (q := q) (P := (2 : ZMod q))) ^ q = 1 := by
        have : (1 + (α (q := q) (P := (2 : ZMod q)) - 1)) ^ q = 1 ^ q + (α - 1) ^ q := add_pow_char 1 (α - 1) q
        simpa [hpowq] using this
      have huq : u ^ q = 1 := Units.ext (by simpa [u] using hαq)
      have hd : 2 ^ s ∣ q := dvd_trans h2dvd (orderOf_dvd_of_pow_eq_one huq)
      have h2d : 2 ∣ q := dvd_trans (dvd_pow_self 2 (by omega)) hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp h2d
      exact absurd this.symm hqodd
    · have hPeq : P = -2 := by linear_combination hPm2
      subst hPeq
      have hsq0 : (α (q := q) (P := (-2 : ZMod q)) + 1) ^ 2 = 0 := by
        have := α_quad (q := q) (P := (-2 : ZMod q))
        have hneg2 : ofZMod (q := q) (P := (-2 : ZMod q)) (-2 : ZMod q) = (-2 : QElem q (-2 : ZMod q)) := by
          calc ofZMod (-2 : ZMod q) = -ofZMod 2 := map_neg (ofZModHom (q := q) (P := (-2 : ZMod q))) 2
            _ = -2 := by rw [ofZMod_two]
        rw [hneg2] at this
        linear_combination this
      have hpowq : (α (q := q) (P := (-2 : ZMod q)) + 1) ^ q = 0 := by
        calc (α + 1) ^ q = (α + 1) ^ 2 * (α + 1) ^ (q - 2) := by
              rw [← pow_add, show 2 + (q - 2) = q by omega]
          _ = 0 := by rw [hsq0, zero_mul]
      have hαq : (α (q := q) (P := (-2 : ZMod q))) ^ q = -1 := by
        have h1 : ((-1 : QElem q (-2 : ZMod q)) + (α (q := q) (P := (-2 : ZMod q)) + 1)) ^ q = (-1 : QElem q (-2 : ZMod q)) ^ q + (α + 1) ^ q :=
          add_pow_char (-1) (α + 1) q
        have hnegq : (-1 : QElem q (-2 : ZMod q)) ^ q = -1 :=
          ((Fact.out : q.Prime).odd_of_ne_two hqodd).neg_one_pow
        simpa [hpowq, hnegq] using h1
      have hu2q : u ^ (2 * q) = 1 := by
        apply Units.ext
        rw [mul_comm, pow_mul]
        simp [u, hαq]
      have hd : 2 ^ s ∣ 2 * q := dvd_trans h2dvd (orderOf_dvd_of_pow_eq_one hu2q)
      have h4d : 4 ∣ 2 * q := dvd_trans (Nat.pow_dvd_pow 2 hs) hd
      have h2d : 2 ∣ q := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp h2d
      exact absurd this.symm hqodd
  · by_cases hsq : ∃ d : ZMod q, d ^ 2 = Δ
    · rcases hsq with ⟨d, hd⟩
      have hd0 : d ≠ 0 := by intro h; apply hΔ0; rw [← hd, h]; ring
      let r1 : ZMod q := (P + d) * (2 : ZMod q)⁻¹
      let r2 : ZMod q := (P - d) * (2 : ZMod q)⁻¹
      have h2inv : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2_ne0
      have hr1_root : r1 ^ 2 - P * r1 + 1 = 0 := by
        change ((P + d) * (2 : ZMod q)⁻¹) ^ 2 - P * ((P + d) * (2 : ZMod q)⁻¹) + 1 = 0
        have h1 : (2 : ZMod q) ^ 2 * ((2 : ZMod q)⁻¹) ^ 2 = 1 := by
          rw [← mul_pow, h2inv, one_pow]
        have hstep : ((P + d) * (2 : ZMod q)⁻¹) ^ 2 - P * ((P + d) * (2 : ZMod q)⁻¹) + 1 =
            (d ^ 2 - (P ^ 2 - 4)) * ((2 : ZMod q)⁻¹) ^ 2 := by
          linear_combination P * (P + d) * (2 : ZMod q)⁻¹ * h2inv - h1
        rw [hstep, show d ^ 2 - (P ^ 2 - 4) = 0 by linear_combination hd, zero_mul]
      have hr2_root : r2 ^ 2 - P * r2 + 1 = 0 := by
        change ((P - d) * (2 : ZMod q)⁻¹) ^ 2 - P * ((P - d) * (2 : ZMod q)⁻¹) + 1 = 0
        have h1 : (2 : ZMod q) ^ 2 * ((2 : ZMod q)⁻¹) ^ 2 = 1 := by
          rw [← mul_pow, h2inv, one_pow]
        have hstep : ((P - d) * (2 : ZMod q)⁻¹) ^ 2 - P * ((P - d) * (2 : ZMod q)⁻¹) + 1 =
            (d ^ 2 - (P ^ 2 - 4)) * ((2 : ZMod q)⁻¹) ^ 2 := by
          linear_combination P * (P - d) * (2 : ZMod q)⁻¹ * h2inv - h1
        rw [hstep, show d ^ 2 - (P ^ 2 - 4) = 0 by linear_combination hd, zero_mul]
      have hr1_ne0 : r1 ≠ 0 := by intro h; rw [h] at hr1_root; norm_num at hr1_root
      have hr2_ne0 : r2 ≠ 0 := by intro h; rw [h] at hr2_root; norm_num at hr2_root
      have hdiff_ne0 : r1 - r2 ≠ 0 := by
        have : r1 - r2 = d := by
          change (P + d) * (2 : ZMod q)⁻¹ - (P - d) * (2 : ZMod q)⁻¹ = d
          linear_combination d * h2inv
        rw [this]; exact hd0
      let φ1 : QElem q P →+* ZMod q := {
        toFun := fun x => x.a + x.b * r1
        map_one' := by rw [one_a, one_b]; ring
        map_zero' := by rw [zero_a, zero_b]; ring
        map_add' := fun x y => by rw [add_a, add_b]; ring
        map_mul' := fun x y => by rw [mul_a, mul_b]; linear_combination -x.b * y.b * hr1_root
      }
      let φ2 : QElem q P →+* ZMod q := {
        toFun := fun x => x.a + x.b * r2
        map_one' := by rw [one_a, one_b]; ring
        map_zero' := by rw [zero_a, zero_b]; ring
        map_add' := fun x y => by rw [add_a, add_b]; ring
        map_mul' := fun x y => by rw [mul_a, mul_b]; linear_combination -x.b * y.b * hr2_root
      }
      have h1 : φ1 (α ^ (q - 1)) = 1 := by
        rw [map_pow]
        have : φ1 α = r1 := by change (0 : ZMod q) + 1 * r1 = r1; ring
        rw [this]
        exact ZMod.pow_card_sub_one_eq_one hr1_ne0
      have h2 : φ2 (α ^ (q - 1)) = 1 := by
        rw [map_pow]
        have : φ2 α = r2 := by change (0 : ZMod q) + 1 * r2 = r2; ring
        rw [this]
        exact ZMod.pow_card_sub_one_eq_one hr2_ne0
      have hα_qm1 : (α (q := q) (P := P)) ^ (q - 1) = 1 := by
        set x := (α (q := q) (P := P)) ^ (q - 1)
        have h1' : x.a + x.b * r1 = 1 := h1
        have h2' : x.a + x.b * r2 = 1 := h2
        have hsub : x.b * (r1 - r2) = 0 := by linear_combination h1' - h2'
        have hb0 : x.b = 0 := (mul_eq_zero.mp hsub).resolve_right hdiff_ne0
        have ha1 : x.a = 1 := by rw [hb0] at h1'; linear_combination h1'
        exact ext' ha1 hb0
      have huqm1 : u ^ (q - 1) = 1 := Units.ext (by simpa [u] using hα_qm1)
      have hd : 2 ^ s ∣ q - 1 := dvd_trans h2dvd (orderOf_dvd_of_pow_eq_one huqm1)
      have hle : 2 ^ s ≤ q - 1 := Nat.le_of_dvd (by omega) hd
      omega
    · push Not at hsq
      have hmul_eq_zero : ∀ x y : QElem q P, x * y = 0 → x = 0 ∨ y = 0 := by
        intro x y hxy
        by_contra hne
        push Not at hne
        have hinv : ∀ z : QElem q P, z ≠ 0 → ∃ w : QElem q P, w * z = 1 := by
          intro z hz
          let norm : ZMod q := z.a ^ 2 + P * z.a * z.b + z.b ^ 2
          have hnorm_ne0 : norm ≠ 0 := by
            intro hn0
            by_cases hb0 : z.b = 0
            · have ha0 : z.a = 0 := by
                have hza2 : z.a ^ 2 = 0 := by
                  change z.a ^ 2 + P * z.a * z.b + z.b ^ 2 = 0 at hn0
                  rw [hb0] at hn0; linear_combination hn0
                exact eq_zero_of_pow_eq_zero hza2
              exact hz (ext' ha0 hb0)
            · apply hsq ((2 * z.a + P * z.b) * z.b⁻¹)
              have hb_inv : z.b * z.b⁻¹ = 1 := mul_inv_cancel₀ hb0
              have hb2 : z.b ^ 2 * (z.b⁻¹) ^ 2 = 1 := by rw [← mul_pow, hb_inv, one_pow]
              have hdiff : ((2 * z.a + P * z.b) * z.b⁻¹) ^ 2 - Δ = 4 * norm * (z.b⁻¹) ^ 2 := by
                change ((2 * z.a + P * z.b) * z.b⁻¹) ^ 2 - (P ^ 2 - 4) =
                  4 * (z.a ^ 2 + P * z.a * z.b + z.b ^ 2) * (z.b⁻¹) ^ 2
                linear_combination (P ^ 2 - 4) * hb2
              exact sub_eq_zero.mp (by rw [hdiff, hn0]; ring)
          refine ⟨⟨(z.a + P * z.b) * norm⁻¹, (-z.b) * norm⁻¹⟩, ?_⟩
          apply ext'
          · rw [mul_a, one_a]
            have hni : norm * norm⁻¹ = 1 := mul_inv_cancel₀ hnorm_ne0
            change (z.a + P * z.b) * norm⁻¹ * z.a - (-z.b) * norm⁻¹ * z.b = 1
            change (z.a ^ 2 + P * z.a * z.b + z.b ^ 2) * norm⁻¹ = 1 at hni
            linear_combination hni
          · rw [mul_b, one_b]
            change (z.a + P * z.b) * norm⁻¹ * z.b + (-z.b) * norm⁻¹ * z.a +
              P * ((-z.b) * norm⁻¹) * z.b = 0
            ring
        rcases hinv x hne.1 with ⟨w, hw⟩
        have hy0 : y = 0 := by
          calc y = 1 * y := (one_mul y).symm
            _ = (w * x) * y := by rw [hw]
            _ = w * (x * y) := mul_assoc w x y
            _ = 0 := by rw [hxy, mul_zero]
        exact hne.2 hy0
      have hfac : (α (q := q) (P := P) ^ q - α) * (α ^ q - β) = 0 := by
        have hsum : α (q := q) (P := P) + β = ofZMod P := α_add_β
        have hprod : α (q := q) (P := P) * β = 1 := α_mul_β
        have : (α (q := q) (P := P) ^ q - α) * (α ^ q - β) =
            α ^ q * α ^ q - (α + β) * α ^ q + α * β := by ring
        rw [this, hsum, hprod, hq_frob]
      rcases hmul_eq_zero _ _ hfac with h1 | h2
      · have heq : (α (q := q) (P := P)) ^ q = α := sub_eq_zero.mp h1
        have hqm1 : (α (q := q) (P := P)) ^ (q - 1) = 1 := by
          have : α (q := q) (P := P) ^ (q - 1) * α = 1 * α := by
            rw [← pow_succ, show q - 1 + 1 = q by omega, heq, one_mul]
          calc α ^ (q - 1) = α ^ (q - 1) * (α * β) := by rw [α_mul_β, mul_one]
            _ = (α ^ (q - 1) * α) * β := by ring
            _ = (1 * α) * β := by rw [this]
            _ = 1 := by rw [one_mul, α_mul_β]
        have huqm1 : u ^ (q - 1) = 1 := Units.ext (by simpa [u] using hqm1)
        have hd : 2 ^ s ∣ q - 1 := dvd_trans h2dvd (orderOf_dvd_of_pow_eq_one huqm1)
        have hle : 2 ^ s ≤ q - 1 := Nat.le_of_dvd (by omega) hd
        omega
      · have heq : (α (q := q) (P := P)) ^ q = β := sub_eq_zero.mp h2
        have hqp1 : (α (q := q) (P := P)) ^ (q + 1) = 1 := by
          rw [pow_succ, heq, β_mul_α]
        have huqp1 : u ^ (q + 1) = 1 := Units.ext (by simpa [u] using hqp1)
        have hd : 2 ^ s ∣ q + 1 := dvd_trans h2dvd (orderOf_dvd_of_pow_eq_one huqp1)
        exact Nat.le_of_dvd (by omega) hd

end QElem

private theorem prime_of_checkLLR {k s P : ℕ} (h : checkLLR k s P = true) :
    Nat.Prime (k * 2 ^ s - 1) := by
  simp only [checkLLR, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hs, hs_lt⟩, hk1⟩, hk24⟩, hbound⟩, hzero⟩
  rw [pow2_eq s hs_lt] at hbound hzero
  set n := k * 2 ^ s - 1 with hn_def
  have h2s_ge4 : 4 ≤ 2 ^ s := by
    have : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
    omega
  have hn_ge3 : 3 ≤ n := by
    have : 4 ≤ k * 2 ^ s := by nlinarith
    omega
  have hn_odd : n % 2 = 1 := by
    have heven : 2 ∣ k * 2 ^ s := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
    omega
  by_contra hnp
  set q := n.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hq_odd : q ≠ 2 := by
    intro heq
    have : 2 ∣ n := heq ▸ hqn
    omega
  have hq_sq : q * q ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hvp := (QElem.lucasVPair_spec (n := n) (q := q) (P := P) hqn (by omega) 24 k hk24).1
  have hsq := QElem.lucasSqBin_spec (n := n) (q := q) (P := P) hqn (by omega) 12 0 (s - 2)
    (lucasVPair n P 24 k).1 k (by omega) hvp
  rw [pow_zero, mul_one, hzero] at hsq
  rw [Nat.cast_zero] at hsq
  have hsum0 : QElem.α (q := q) (P := (P : ZMod q)) ^ (k * 2 ^ (s - 2)) + QElem.β ^ (k * 2 ^ (s - 2)) = 0 :=
    hsq.symm
  have hneg : QElem.α (q := q) (P := (P : ZMod q)) ^ (k * 2 ^ (s - 1)) = -1 := by
    have hmul : (QElem.α (q := q) (P := (P : ZMod q)) ^ (k * 2 ^ (s - 2)) +
        QElem.β ^ (k * 2 ^ (s - 2))) * QElem.α ^ (k * 2 ^ (s - 2)) = 0 := by
      rw [hsum0, zero_mul]
    have hba : QElem.β (q := q) (P := (P : ZMod q)) * QElem.α = 1 := QElem.β_mul_α
    have h2 : k * 2 ^ (s - 1) = k * 2 ^ (s - 2) + k * 2 ^ (s - 2) := by
      have : 2 ^ (s - 1) = 2 ^ (s - 2) * 2 := by
        have : s - 1 = (s - 2) + 1 := by omega
        rw [this, pow_succ]
      rw [this]; ring
    have hstep : QElem.α (q := q) (P := (P : ZMod q)) ^ (k * 2 ^ (s - 1)) + 1 = 0 := by
      rw [h2, pow_add]
      calc QElem.α ^ (k * 2 ^ (s - 2)) * QElem.α ^ (k * 2 ^ (s - 2)) + 1
          = QElem.α ^ (k * 2 ^ (s - 2)) * QElem.α ^ (k * 2 ^ (s - 2)) +
            (QElem.β * QElem.α) ^ (k * 2 ^ (s - 2)) := by rw [hba, one_pow]
        _ = (QElem.α ^ (k * 2 ^ (s - 2)) + QElem.β ^ (k * 2 ^ (s - 2))) *
            QElem.α ^ (k * 2 ^ (s - 2)) := by rw [mul_pow]; ring
        _ = 0 := hmul
    linear_combination hstep
  have hle : 2 ^ s ≤ q + 1 := QElem.llr_order_le hq_odd hs hneg
  have hsub_le : 2 ^ s - 1 ≤ q := by omega
  have hsq_le : (2 ^ s - 1) * (2 ^ s - 1) ≤ k * 2 ^ s - 1 := by
    exact le_trans (Nat.mul_le_mul hsub_le hsub_le) hq_sq
  zify [show 1 ≤ 2 ^ s by omega, show 1 ≤ k * 2 ^ s by nlinarith] at hsq_le hbound
  nlinarith

-- Section 3: Witness table and dispatch for u ≤ 300

private inductive Witness
  | kill2 (c : Cert)
  | kill8 (c : Cert)
  | survC (j : ℕ) (c : Cert)
  | survL (j P : ℕ)

private def checkWitness (u : ℕ) : Witness → Bool
  | .kill2 c => c.p == (6 * u + 3) ^ 2 * 2 - 1 && checkCert c
  | .kill8 c => c.p == (6 * u + 3) ^ 2 * 8 - 1 && checkCert c
  | .survC j c => 2 ≤ j && c.p == 2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1 && checkCert c
  | .survL j P => 2 ≤ j && checkLLR ((6 * u + 3) ^ 2) (2 * j + 1) P

private theorem step_of_checkWitness (u : ℕ) (w : Witness)
    (hw : checkWitness u w = true)
    (h2 : ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1))
    (h8 : ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1)) :
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1) := by
  cases w with
  | kill2 c =>
    simp only [checkWitness, Bool.and_eq_true, beq_iff_eq] at hw
    exact absurd (hw.1 ▸ checkCert_sound c hw.2) h2
  | kill8 c =>
    simp only [checkWitness, Bool.and_eq_true, beq_iff_eq] at hw
    exact absurd (hw.1 ▸ checkCert_sound c hw.2) h8
  | survC j c =>
    simp only [checkWitness, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    exact ⟨j, hw.1.1, hw.1.2 ▸ checkCert_sound c hw.2⟩
  | survL j P =>
    simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hp := prime_of_checkLLR hw.2
    have heq : (6 * u + 3) ^ 2 * 2 ^ (2 * j + 1) - 1 = 2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1 := by
      congr 1; rw [pow_succ 2 (2 * j), mul_pow, ← pow_mul, mul_comm j 2]; ring
    exact ⟨j, hw.1, heq ▸ hp⟩

private def checkAll : ℕ → List Witness → Bool
  | _, [] => true
  | u, w :: rest => checkWitness u w && checkAll (u + 1) rest

private theorem checkAll_sound :
    ∀ (start : ℕ) (ws : List Witness),
      checkAll start ws = true →
      ∀ u, start ≤ u → u < start + ws.length → ∃ w, checkWitness u w = true
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | start, w :: rest, h, u, hlo, hhi => by
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases heq : u = start
    · subst heq; exact ⟨w, h.1⟩
    · exact checkAll_sound (start + 1) rest h.2 u (by omega) (by simp at hhi; omega)

private def witnesses_0 : List Witness :=
  [ .kill2 (.small 17),
  .kill8 (.small 647),
  .kill2 (.small 449),
  .kill2 (.small 881),
  .survC 2 (.small 23327),
  .survC 2 (.small 34847),
  .kill2 (.small 3041),
  .kill2 (.small 4049),
  .kill8 (.small 20807),
  .survC 2 (.lucas 103967 5 [(.small 2, 1), (.small 227, 1), (.small 229, 1)]),
  .kill2 (.small 7937),
  .kill2 (.small 9521),
  .survC 2 (.lucas 179999 7 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 23, 1), (.small 43, 1)]),
  .kill2 (.small 13121),
  .kill2 (.small 15137),
  .kill8 (.lucas 69191 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 37, 1)]),
  .survC 3 (.lucas 1254527 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 61, 1), (.small 113, 1)]),
  .survC 3 (.lucas 1411199 11 [(.small 2, 1), (.small 29, 2), (.small 839, 1)]),
  .survC 2 (.lucas 394271 11 [(.small 2, 1), (.small 5, 1), (.small 89, 1), (.small 443, 1)]),
  .survC 2 (.lucas 438047 7 [(.small 2, 1), (.small 7, 1), (.small 67, 1), (.small 467, 1)]),
  .survC 3 (.lucas 1936511 11 [(.small 2, 1), (.small 5, 1), (.small 197, 1), (.small 983, 1)]),
  .survC 3 (.lucas 2130047 5 [(.small 2, 1), (.small 1031, 1), (.small 1033, 1)]),
  .kill8 (.lucas 145799 11 [(.small 2, 1), (.small 269, 1), (.small 271, 1)]),
  .kill2 (.small 39761),
  .kill8 (.lucas 172871 19 [(.small 2, 1), (.small 5, 1), (.small 59, 1), (.small 293, 1)]) ]

private theorem check_chunk_0 : checkAll 0 witnesses_0 = true := by decide

private def witnesses_1 : List Witness :=
  [ .kill2 (.lucas 46817 3 [(.small 2, 5), (.small 7, 1), (.small 11, 1), (.small 19, 1)]),
  .survC 2 (.lucas 808991 7 [(.small 2, 1), (.small 5, 1), (.small 7, 2), (.small 13, 1), (.small 127, 1)]),
  .kill2 (.lucas 54449 3 [(.small 2, 4), (.small 41, 1), (.small 83, 1)]),
  .kill2 (.lucas 58481 6 [(.small 2, 4), (.small 5, 1), (.small 17, 1), (.small 43, 1)]),
  .survC 2 (.lucas 1002527 5 [(.small 2, 1), (.small 7, 1), (.small 101, 1), (.small 709, 1)]),
  .kill2 (.lucas 66977 5 [(.small 2, 5), (.small 7, 1), (.small 13, 1), (.small 23, 1)]),
  .kill8 (.lucas 285767 5 [(.small 2, 1), (.small 13, 1), (.small 29, 1), (.small 379, 1)]),
  .survC 2 (.lucas 1216799 11 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.small 41, 1), (.small 71, 1)]),
  .kill8 (.lucas 323207 5 [(.small 2, 1), (.small 13, 1), (.small 31, 1), (.small 401, 1)]),
  .kill8 (.lucas 342791 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 59, 1), (.small 83, 1)]),
  .kill8 (.lucas 362951 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 17, 1), (.small 61, 1)]),
  .survC 2 (.lucas 1534751 11 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.small 877, 1)]),
  .survC 3 (.lucas 6479999 7 [(.small 2, 1), (.small 7, 1), (.small 257, 1), (.small 1801, 1)]),
  .kill2 (.lucas 106721 3 [(.small 2, 5), (.small 5, 1), (.small 23, 1), (.small 29, 1)]),
  .kill2 (.lucas 112337 3 [(.small 2, 4), (.small 7, 1), (.small 17, 1), (.small 59, 1)]),
  .kill8 (.lucas 472391 17 [(.small 2, 1), (.small 5, 1), (.small 97, 1), (.small 487, 1)]),
  .kill2 (.lucas 124001 3 [(.small 2, 5), (.small 5, 3), (.small 31, 1)]),
  .survC 6 (.lucas 532684799 11 [(.small 2, 1), (.small 19, 1), (.small 859, 1), (.small 16319, 1)]),
  .survL 16 9,
  .survC 5 (.lucas 145999871 17 [(.small 2, 1), (.small 5, 1), (.small 1709, 1), (.small 8543, 1)]),
  .kill2 (.lucas 149057 3 [(.small 2, 6), (.small 17, 1), (.small 137, 1)]),
  .survL 18 5,
  .kill8 (.lucas 649799 13 [(.small 2, 1), (.small 569, 1), (.small 571, 1)]),
  .kill2 (.lucas 169361 3 [(.small 2, 4), (.small 5, 1), (.small 29, 1), (.small 73, 1)]),
  .kill2 (.lucas 176417 3 [(.small 2, 5), (.small 37, 1), (.small 149, 1)]) ]

private theorem check_chunk_1 : checkAll 25 witnesses_1 = true := by decide

private def witnesses_2 : List Witness :=
  [ .kill8 (.lucas 734471 17 [(.small 2, 1), (.small 5, 1), (.small 11, 2), (.small 607, 1)]),
  .survC 6 (.lucas 782180351 21 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 113, 1), (.small 19777, 1)]),
  .survC 3 (.lucas 12700799 11 [(.small 2, 1), (.small 11, 1), (.small 229, 1), (.small 2521, 1)]),
  .kill2 (.lucas 206081 3 [(.small 2, 8), (.small 5, 1), (.small 7, 1), (.small 23, 1)]),
  .kill8 (.lucas 855431 11 [(.small 2, 1), (.small 5, 1), (.small 131, 1), (.small 653, 1)]),
  .survC 7 (.lucas 3633610751 14 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.small 11, 1), (.small 31, 1), (.small 6089, 1)]),
  .kill2 (.lucas 229841 3 [(.small 2, 4), (.small 5, 1), (.small 13, 2), (.small 17, 1)]),
  .kill8 (.lucas 952199 17 [(.small 2, 1), (.small 13, 1), (.small 53, 1), (.small 691, 1)]),
  .survC 6 (.lucas 1009262591 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 3209, 1), (.small 4493, 1)]),
  .survC 2 (.lucas 4078367 5 [(.small 2, 1), (.small 1427, 1), (.small 1429, 1)]),
  .kill2 (.lucas 263537 3 [(.small 2, 4), (.small 7, 1), (.small 13, 1), (.small 181, 1)]),
  .survC 8 (.lucas 17846894591 13 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 2699, 1), (.lucas 94463 5 [(.small 2, 1), (.small 73, 1), (.small 647, 1)], 1)]),
  .kill2 (.lucas 281249 3 [(.small 2, 5), (.small 11, 1), (.small 17, 1), (.small 47, 1)]),
  .survC 3 (.lucas 18580607 5 [(.small 2, 1), (.small 11, 1), (.small 277, 1), (.small 3049, 1)]),
  .kill8 (.lucas 1198151 11 [(.small 2, 1), (.small 5, 2), (.small 31, 1), (.small 773, 1)]),
  .survC 6 (.lucas 1265246207 7 [(.small 2, 1), (.small 7, 1), (.small 3593, 1), (.small 25153, 1)]),
  .survC 8 (.lucas 20866793471 23 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 31, 1), (.small 659, 1), (.small 4441, 1)]),
  .survC 3 (.lucas 20995199 7 [(.small 2, 1), (.small 7, 1), (.small 41, 1), (.small 79, 1), (.small 463, 1)]),
  .survC 2 (.lucas 5405471 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 31, 1), (.small 47, 1), (.small 53, 1)]),
  .survL 15 9,
  .survC 4 (.lucas 91611647 5 [(.small 2, 1), (.small 7, 1), (.small 67, 1), (.small 101, 1), (.small 967, 1)]),
  .survC 4 (.lucas 94228991 17 [(.small 2, 1), (.small 5, 1), (.small 1373, 1), (.small 6863, 1)]),
  .kill2 (.lucas 378449 3 [(.small 2, 4), (.small 7, 1), (.small 31, 1), (.small 109, 1)]),
  .kill2 (.lucas 388961 3 [(.small 2, 5), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 17, 1)]),
  .kill2 (.lucas 399617 3 [(.small 2, 8), (.small 7, 1), (.small 223, 1)]) ]

private theorem check_chunk_2 : checkAll 50 witnesses_2 = true := by decide

private def witnesses_3 : List Witness :=
  [ .survL 14 3,
  .kill2 (.lucas 421361 3 [(.small 2, 4), (.small 5, 1), (.small 23, 1), (.small 229, 1)]),
  .kill2 (.lucas 432449 3 [(.small 2, 6), (.small 29, 1), (.small 233, 1)]),
  .survC 5 (.lucas 454330367 5 [(.small 2, 1), (.small 7, 1), (.small 2153, 1), (.small 15073, 1)]),
  .survC 2 (.lucas 7280927 5 [(.small 2, 1), (.small 23, 1), (.small 83, 1), (.small 1907, 1)]),
  .survC 8 (.lucas 30577655807 5 [(.small 2, 1), (.small 53, 1), (.small 61, 1), (.small 2027, 1), (.small 2333, 1)]),
  .kill2 (.lucas 478241 6 [(.small 2, 5), (.small 5, 1), (.small 7, 2), (.small 61, 1)]),
  .kill8 (.lucas 1960199 13 [(.small 2, 1), (.small 23, 1), (.small 43, 1), (.small 991, 1)]),
  .kill2 (.lucas 502001 3 [(.small 2, 4), (.small 5, 3), (.small 251, 1)]),
  .survL 19 5,
  .survC 2 (.lucas 8421407 5 [(.small 2, 1), (.small 7, 1), (.small 293, 1), (.small 2053, 1)]),
  .kill2 (.lucas 538721 3 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 37, 1)]),
  .survC 2 (.lucas 8819999 11 [(.small 2, 1), (.small 11, 1), (.small 191, 1), (.small 2099, 1)]),
  .survC 3 (.lucas 36091007 5 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.small 137, 1), (.small 607, 1)]),
  .survC 7 (.lucas 9449275391 43 [(.small 2, 1), (.small 5, 1), (.small 59, 1), (.small 233, 1), (.lucas 68737 5 [(.small 2, 7), (.small 3, 1), (.small 179, 1)], 1)]),
  .survC 4 (.lucas 150962687 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 73, 1), (.small 8689, 1)]),
  .kill2 (.lucas 602801 3 [(.small 2, 4), (.small 5, 2), (.small 11, 1), (.small 137, 1)]),
  .kill8 (.lucas 2464199 22 [(.small 2, 1), (.small 11, 1), (.small 101, 1), (.small 1109, 1)]),
  .survC 2 (.lucas 10071071 19 [(.small 2, 1), (.small 5, 1), (.small 449, 1), (.small 2243, 1)]),
  .kill2 (.lucas 642977 3 [(.small 2, 5), (.small 71, 1), (.small 283, 1)]),
  .kill2 (.lucas 656657 3 [(.small 2, 4), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 41, 1)]),
  .kill8 (.lucas 2681927 5 [(.small 2, 1), (.small 13, 1), (.small 19, 1), (.small 61, 1), (.small 89, 1)]),
  .survC 6 (.lucas 2803507199 11 [(.small 2, 1), (.small 29, 1), (.small 1291, 1), (.small 37441, 1)]),
  .survC 7 (.lucas 11445239807 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 23, 2), (.small 101, 1), (.small 107, 1)]),
  .survC 7 (.lucas 11678810111 19 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 29, 1), (.small 31, 1), (.small 6947, 1)]) ]

private theorem check_chunk_3 : checkAll 75 witnesses_3 = true := by decide

private def witnesses_4 : List Witness :=
  [ .survL 24 3,
  .survC 2 (.lucas 11868191 11 [(.small 2, 1), (.small 5, 1), (.small 487, 1), (.small 2437, 1)]),
  .survL 23 11,
  .survL 10 9,
  .survC 6 (.lucas 3220512767 5 [(.small 2, 1), (.small 40127, 1), (.small 40129, 1)]),
  .survL 10 3,
  .survC 4 (.lucas 209060351 13 [(.small 2, 1), (.small 5, 2), (.small 409, 1), (.small 10223, 1)]),
  .survC 3 (.lucas 53251199 11 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 67, 1), (.small 397, 1)]),
  .kill2 (.lucas 847601 3 [(.small 2, 4), (.small 5, 2), (.small 13, 1), (.small 163, 1)]),
  .survC 2 (.lucas 13812767 5 [(.small 2, 1), (.small 11, 1), (.small 37, 1), (.small 71, 1), (.small 239, 1)]),
  .kill8 (.lucas 3516551 11 [(.small 2, 1), (.small 5, 2), (.small 53, 1), (.small 1327, 1)]),
  .kill8 (.lucas 3580487 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 103, 1), (.small 191, 1)]),
  .kill2 (.lucas 911249 6 [(.small 2, 4), (.small 13, 2), (.small 337, 1)]),
  .survC 4 (.lucas 237445631 13 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 641, 1), (.small 2179, 1)]),
  .survC 2 (.lucas 15103007 5 [(.small 2, 1), (.small 41, 1), (.small 67, 1), (.small 2749, 1)]),
  .kill2 (.lucas 960497 3 [(.small 2, 4), (.small 173, 1), (.small 347, 1)]),
  .survC 3 (.lucas 62540927 10 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 47, 1), (.small 5591, 1)]),
  .kill8 (.lucas 3976199 13 [(.small 2, 1), (.small 17, 1), (.small 83, 1), (.small 1409, 1)]),
  .survC 3 (.lucas 64706687 5 [(.small 2, 1), (.small 11, 2), (.small 47, 1), (.small 5689, 1)]),
  .kill8 (.lucas 4112711 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 41, 1), (.small 1433, 1)]),
  .survL 16 3,
  .kill2 (.lucas 1062881 3 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 73, 1)]),
  .kill2 (.lucas 1080449 3 [(.small 2, 7), (.small 23, 1), (.small 367, 1)]),
  .survC 3 (.lucas 70282367 7 [(.small 2, 1), (.small 7, 2), (.small 11, 2), (.small 5927, 1)]),
  .kill8 (.lucas 4464071 17 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 23, 1), (.small 1493, 1)]) ]

private theorem check_chunk_4 : checkAll 100 witnesses_4 = true := by decide

private def witnesses_5 : List Witness :=
  [ .kill8 (.lucas 4536071 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 43, 1), (.small 137, 1)]),
  .kill2 (.lucas 1152161 6 [(.small 2, 5), (.small 5, 1), (.small 19, 1), (.small 379, 1)]),
  .survC 2 (.lucas 18727199 7 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.small 23, 1), (.small 3061, 1)]),
  .survL 21 3,
  .survC 4 (.lucas 309109247 5 [(.small 2, 1), (.small 31, 1), (.small 401, 1), (.small 12433, 1)]),
  .survC 8 (.lucas 80358801407 5 [(.small 2, 1), (.small 13, 1), (.small 17, 1), (.small 41, 1), (.small 907, 1), (.small 4889, 1)]),
  .survC 2 (.lucas 19920671 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 41, 1), (.small 631, 1)]),
  .kill2 (.lucas 1264049 3 [(.small 2, 4), (.small 199, 1), (.small 397, 1)]),
  .survC 6 (.lucas 5255995391 11 [(.small 2, 1), (.small 5, 1), (.small 10253, 1), (.lucas 51263 5 [(.small 2, 1), (.small 19, 2), (.small 71, 1)], 1)]),
  .survL 34 3,
  .survC 5 (.lucas 1353664511 11 [(.small 2, 1), (.small 5, 1), (.small 11, 2), (.small 43, 1), (.small 26017, 1)]),
  .survL 49 3,
  .survC 5 (.lucas 1393919999 19 [(.small 2, 1), (.small 17, 1), (.small 1553, 1), (.small 26399, 1)]),
  .survL 16 9,
  .survC 3 (.lucas 89672831 34 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 37, 1), (.small 103, 1), (.small 181, 1)]),
  .survC 4 (.lucas 363852287 7 [(.small 2, 1), (.small 7, 1), (.small 41, 1), (.small 47, 1), (.small 13487, 1)]),
  .survC 2 (.lucas 23065631 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 43, 1), (.small 79, 1), (.small 97, 1)]),
  .kill2 (.lucas 1462049 3 [(.small 2, 5), (.small 7, 1), (.small 61, 1), (.small 107, 1)]),
  .survC 2 (.lucas 23722271 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 53, 1), (.small 313, 1)]),
  .kill2 (.lucas 1503377 3 [(.small 2, 4), (.small 7, 1), (.small 31, 1), (.small 433, 1)]),
  .kill8 (.lucas 6097031 13 [(.small 2, 1), (.small 5, 1), (.small 349, 1), (.small 1747, 1)]),
  .kill8 (.lucas 6181127 5 [(.small 2, 1), (.small 7, 1), (.small 251, 1), (.small 1759, 1)]),
  .kill2 (.lucas 1566449 3 [(.small 2, 4), (.small 13, 1), (.small 17, 1), (.small 443, 1)]),
  .survC 8 (.lucas 104055570431 7 [(.small 2, 1), (.small 5, 1), (.small 7, 4), (.small 19, 1), (.lucas 228097 5 [(.small 2, 8), (.small 3, 4), (.small 11, 1)], 1)]),
  .survC 2 (.lucas 25747487 5 [(.small 2, 1), (.small 17, 1), (.small 37, 1), (.small 97, 1), (.small 211, 1)]) ]

private theorem check_chunk_5 : checkAll 125 witnesses_5 = true := by decide

private def witnesses_6 : List Witness :=
  [ .survC 4 (.lucas 417489407 5 [(.small 2, 1), (.small 14447, 1), (.small 14449, 1)]),
  .survC 9 (.lucas 433209212927 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 3911, 1), (.lucas 465407 5 [(.small 2, 1), (.small 97, 1), (.small 2399, 1)], 1)]),
  .kill8 (.lucas 6697799 11 [(.small 2, 1), (.small 31, 1), (.small 59, 1), (.small 1831, 1)]),
  .survL 22 5,
  .survC 7 (.lucas 28158492671 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1), (.small 23, 1), (.small 67, 1), (.small 1249, 1)]),
  .survC 4 (.lucas 445690367 5 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.small 59, 1), (.small 14929, 1)]),
  .survC 2 (.lucas 28215071 11 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 17, 2), (.small 751, 1)]),
  .survC 7 (.lucas 29262643199 11 [(.small 2, 1), (.small 29, 1), (.small 43, 1), (.small 73, 1), (.small 97, 1), (.small 1657, 1)]),
  .kill2 (.lucas 1808801 6 [(.small 2, 5), (.small 5, 2), (.small 7, 1), (.small 17, 1), (.small 19, 1)]),
  .survL 41 5,
  .survC 4 (.lucas 474812927 5 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.small 31, 1), (.small 71, 1), (.small 811, 1)]),
  .survC 3 (.lucas 120187007 5 [(.small 2, 1), (.small 23, 1), (.small 337, 1), (.small 7753, 1)]),
  .kill8 (.lucas 7604999 23 [(.small 2, 1), (.small 1949, 1), (.small 1951, 1)]),
  .kill2 (.lucas 1924721 3 [(.small 2, 4), (.small 5, 1), (.small 7, 2), (.small 491, 1)]),
  .kill2 (.lucas 1948337 5 [(.small 2, 4), (.small 13, 1), (.small 17, 1), (.small 19, 1), (.small 29, 1)]),
  .kill2 (.lucas 1972097 3 [(.small 2, 7), (.small 7, 1), (.small 31, 1), (.small 71, 1)]),
  .survL 10 11,
  .survC 4 (.lucas 517132799 7 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 1237, 1), (.small 2297, 1)]),
  .kill8 (.lucas 8176967 5 [(.small 2, 1), (.small 7, 1), (.small 17, 2), (.small 43, 1), (.small 47, 1)]),
  .survC 2 (.lucas 33097247 7 [(.small 2, 1), (.small 7, 2), (.small 13, 1), (.small 83, 1), (.small 313, 1)]),
  .survL 14 3,
  .survC 3 (.lucas 135531647 5 [(.small 2, 1), (.small 8231, 1), (.small 8233, 1)]),
  .kill2 (.lucas 2142449 3 [(.small 2, 4), (.small 7, 1), (.small 11, 1), (.small 37, 1), (.small 47, 1)]),
  .kill8 (.lucas 8669447 5 [(.small 2, 1), (.small 2081, 1), (.small 2083, 1)]),
  .kill2 (.lucas 2192417 3 [(.small 2, 5), (.small 131, 1), (.small 523, 1)]) ]

private theorem check_chunk_6 : checkAll 150 witnesses_6 = true := by decide

private def witnesses_7 : List Witness :=
  [ .kill2 (.lucas 2217617 3 [(.small 2, 4), (.small 17, 1), (.small 31, 1), (.small 263, 1)]),
  .survC 7 (.lucas 36748689407 5 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 10427, 1), (.small 12323, 1)]),
  .kill2 (.lucas 2268449 6 [(.small 2, 5), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.small 41, 1)]),
  .survC 2 (.lucas 36705311 11 [(.small 2, 1), (.small 5, 1), (.small 857, 1), (.small 4283, 1)]),
  .survC 2 (.lucas 37117727 5 [(.small 2, 1), (.small 31, 1), (.small 59, 1), (.small 73, 1), (.small 139, 1)]),
  .survL 20 3,
  .survC 7 (.lucas 38860259327 5 [(.small 2, 1), (.small 7, 1), (.small 19913, 1), (.lucas 139393 10 [(.small 2, 7), (.small 3, 2), (.small 11, 2)], 1)]),
  .survC 3 (.lucas 153475199 11 [(.small 2, 1), (.small 19, 1), (.small 461, 1), (.small 8761, 1)]),
  .survC 5 (.lucas 2482587647 5 [(.small 2, 1), (.small 7, 2), (.small 11, 1), (.small 719, 1), (.small 3203, 1)]),
  .survC 2 (.lucas 39214367 5 [(.small 2, 1), (.small 19, 1), (.small 43, 1), (.small 103, 1), (.small 233, 1)]),
  .survC 2 (.lucas 39640607 5 [(.small 2, 1), (.small 61, 1), (.small 73, 1), (.small 4451, 1)]),
  .survC 6 (.lucas 10257702911 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 787, 1), (.small 14323, 1)]),
  .kill8 (.lucas 10124999 11 [(.small 2, 1), (.small 13, 1), (.small 173, 1), (.small 2251, 1)]),
  .kill2 (.lucas 2558321 3 [(.small 2, 4), (.small 5, 1), (.small 113, 1), (.small 283, 1)]),
  .kill8 (.lucas 10342151 21 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 2273, 1)]),
  .survC 2 (.lucas 41806367 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 269, 1), (.small 653, 1)]),
  .survL 14 11,
  .survC 3 (.lucas 170755199 23 [(.small 2, 1), (.small 9239, 1), (.small 9241, 1)]),
  .survC 8 (.lucas 176674701311 19 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 15643, 1), (.lucas 59443 2 [(.small 2, 1), (.small 3, 1), (.small 9907, 1)], 1)]),
  .survC 2 (.lucas 43580447 7 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 23, 1), (.small 29, 1), (.small 359, 1)]),
  .kill2 (.lucas 2751857 3 [(.small 2, 4), (.small 293, 1), (.small 587, 1)]),
  .kill8 (.lucas 11120327 5 [(.small 2, 1), (.small 7, 1), (.small 337, 1), (.small 2357, 1)]),
  .survC 7 (.lucas 46013644799 11 [(.small 2, 1), (.small 11, 1), (.small 13789, 1), (.lucas 151681 11 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.small 79, 1)], 1)]),
  .kill2 (.lucas 2836961 6 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 149, 1)]),
  .kill2 (.lucas 2865617 3 [(.small 2, 4), (.small 13, 1), (.small 23, 1), (.small 599, 1)]) ]

private theorem check_chunk_7 : checkAll 175 witnesses_7 = true := by decide

private def witnesses_8 : List Witness :=
  [ .kill2 (.lucas 2894417 3 [(.small 2, 4), (.small 7, 1), (.small 43, 1), (.small 601, 1)]),
  .survC 5 (.lucas 2993522687 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 3517, 1), (.small 5527, 1)]),
  .kill8 (.lucas 11809799 7 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 17, 1), (.small 347, 1)]),
  .kill8 (.lucas 11926727 5 [(.small 2, 1), (.small 7, 1), (.small 349, 1), (.small 2441, 1)]),
  .kill8 (.lucas 12044231 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 223, 1), (.small 491, 1)]),
  .survC 3 (.lucas 194596991 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 1409, 1), (.small 1973, 1)]),
  .kill8 (.lucas 12280967 5 [(.small 2, 1), (.small 37, 1), (.small 67, 1), (.small 2477, 1)]),
  .survL 33 5,
  .survC 2 (.lucas 50080031 14 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 5003, 1)]),
  .survL 15 11,
  .kill8 (.lucas 12761351 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 19, 2), (.small 101, 1)]),
  .survC 2 (.lucas 51531551 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 29, 1), (.small 5077, 1)]),
  .survC 8 (.lucas 213073919999 13 [(.small 2, 1), (.small 19, 1), (.small 31, 1), (.small 41, 1), (.small 419, 1), (.small 10529, 1)]),
  .survC 8 (.lucas 215084040191 11 [(.small 2, 1), (.small 5, 1), (.small 353, 1), (.small 929, 1), (.lucas 65587 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 643, 1)], 1)]),
  .kill2 (.lucas 3312737 3 [(.small 2, 5), (.small 7, 1), (.small 23, 1), (.small 643, 1)]),
  .kill8 (.lucas 13374791 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 47, 1), (.small 199, 1)]),
  .survL 10 5,
  .kill2 (.lucas 3406049 3 [(.small 2, 5), (.small 163, 1), (.small 653, 1)]),
  .survL 11 3,
  .survC 2 (.lucas 55503647 5 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.small 229, 1), (.small 479, 1)]),
  .kill8 (.lucas 14002631 11 [(.small 2, 1), (.small 5, 1), (.small 23, 2), (.small 2647, 1)]),
  .survC 2 (.lucas 56519711 41 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 409, 1), (.small 1063, 1)]),
  .survC 2 (.lucas 57031199 7 [(.small 2, 1), (.small 7, 2), (.small 19, 1), (.small 109, 1), (.small 281, 1)]),
  .survC 6 (.lucas 14731517951 13 [(.small 2, 1), (.small 5, 2), (.small 19, 1), (.small 3433, 1), (.small 4517, 1)]),
  .survC 3 (.lucas 232244351 11 [(.small 2, 1), (.small 5, 2), (.small 13, 1), (.small 431, 1), (.small 829, 1)]) ]

private theorem check_chunk_8 : checkAll 200 witnesses_8 = true := by decide

private def witnesses_9 : List Witness :=
  [ .survC 2 (.lucas 58579487 5 [(.small 2, 1), (.small 7, 1), (.small 773, 1), (.small 5413, 1)]),
  .kill2 (.lucas 3693761 6 [(.small 2, 6), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 97, 1)]),
  .survL 11 15,
  .survC 6 (.lucas 15398019071 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 109, 1), (.lucas 87743 5 [(.small 2, 1), (.small 19, 1), (.small 2309, 1)], 1)]),
  .kill8 (.lucas 15169031 11 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 29, 1), (.small 2753, 1)]),
  .survL 10 3,
  .kill8 (.lucas 15434567 5 [(.small 2, 1), (.small 7, 1), (.small 397, 1), (.small 2777, 1)]),
  .survC 4 (.lucas 996364799 11 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 17, 1), (.small 101, 1), (.small 2029, 1)]),
  .survC 2 (.lucas 62809631 11 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 19, 1), (.small 59, 1), (.small 431, 1)]),
  .kill2 (.lucas 3959297 3 [(.small 2, 9), (.small 11, 1), (.small 19, 1), (.small 37, 1)]),
  .survL 21 5,
  .survC 4 (.lucas 1030943231 13 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 73, 1), (.small 239, 1), (.small 311, 1)]),
  .kill8 (.lucas 16244999 7 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 37, 1), (.small 2851, 1)]),
  .kill8 (.lucas 16382087 10 [(.small 2, 1), (.small 7, 1), (.small 409, 1), (.small 2861, 1)]),
  .kill8 (.lucas 16519751 19 [(.small 2, 1), (.small 5, 3), (.small 13, 2), (.small 17, 1), (.small 23, 1)]),
  .kill2 (.lucas 4164497 3 [(.small 2, 4), (.small 7, 1), (.small 19, 2), (.small 103, 1)]),
  .kill2 (.lucas 4199201 6 [(.small 2, 5), (.small 5, 2), (.small 29, 1), (.small 181, 1)]),
  .kill2 (.lucas 4234049 3 [(.small 2, 6), (.small 7, 1), (.small 13, 1), (.small 727, 1)]),
  .survL 14 5,
  .survC 7 (.lucas 70519652351 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 19, 1), (.small 29, 1), (.small 37, 1), (.small 9883, 1)]),
  .kill2 (.lucas 4339457 3 [(.small 2, 8), (.small 11, 1), (.small 23, 1), (.small 67, 1)]),
  .survC 4 (.lucas 1119969791 19 [(.small 2, 1), (.small 5, 1), (.small 4733, 1), (.small 23663, 1)]),
  .survC 6 (.lucas 18065203199 7 [(.small 2, 1), (.small 7, 1), (.small 101, 1), (.small 941, 1), (.small 13577, 1)]),
  .kill2 (.lucas 4446161 6 [(.small 2, 4), (.small 5, 1), (.small 149, 1), (.small 373, 1)]),
  .survC 3 (.lucas 286849151 14 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 29, 1), (.small 59, 1), (.small 479, 1)]) ]

private theorem check_chunk_9 : checkAll 225 witnesses_9 = true := by decide

private def witnesses_10 : List Witness :=
  [ .survC 4 (.lucas 1156612607 5 [(.small 2, 1), (.small 139, 1), (.small 173, 1), (.small 24049, 1)]),
  .survC 4 (.lucas 1165865471 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 439, 1), (.small 3449, 1)]),
  .survC 3 (.lucas 293788799 19 [(.small 2, 1), (.small 17, 1), (.small 23, 1), (.small 31, 1), (.small 12119, 1)]),
  .survC 4 (.lucas 1184481791 19 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 157, 1), (.small 24337, 1)]),
  .survC 5 (.lucas 4775380991 17 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.small 131, 1), (.small 337, 1), (.small 373, 1)]),
  .kill8 (.lucas 18800711 13 [(.small 2, 1), (.small 5, 1), (.small 613, 1), (.small 3067, 1)]),
  .survC 6 (.lucas 19402924031 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 14071, 1), (.small 19699, 1)]),
  .kill8 (.lucas 19096199 11 [(.small 2, 1), (.small 11, 1), (.small 281, 1), (.small 3089, 1)]),
  .kill8 (.lucas 19244807 5 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.small 107, 1), (.small 443, 1)]),
  .survC 4 (.lucas 1241215487 5 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.small 859, 1), (.small 3559, 1)]),
  .kill8 (.lucas 19543751 13 [(.small 2, 1), (.small 5, 5), (.small 53, 1), (.small 59, 1)]),
  .survC 3 (.lucas 315105407 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 163, 1), (.small 12553, 1)]),
  .kill2 (.lucas 4961249 3 [(.small 2, 5), (.small 197, 1), (.small 787, 1)]),
  .kill2 (.lucas 4999121 3 [(.small 2, 4), (.small 5, 1), (.small 7, 1), (.small 79, 1), (.small 113, 1)]),
  .survL 16 3,
  .survC 3 (.lucas 324819071 11 [(.small 2, 1), (.small 5, 1), (.small 2549, 1), (.small 12743, 1)]),
  .kill2 (.lucas 5113601 3 [(.small 2, 8), (.small 5, 2), (.small 17, 1), (.small 47, 1)]),
  .survC 2 (.lucas 82432799 7 [(.small 2, 1), (.small 7, 2), (.small 131, 1), (.small 6421, 1)]),
  .survC 3 (.lucas 332201087 5 [(.small 2, 1), (.small 7, 2), (.small 263, 1), (.small 12889, 1)]),
  .kill2 (.lucas 5229377 3 [(.small 2, 6), (.small 101, 1), (.small 809, 1)]),
  .kill2 (.lucas 5268257 3 [(.small 2, 5), (.small 7, 1), (.small 29, 1), (.small 811, 1)]),
  .survL 11 3,
  .survC 7 (.lucas 87596236799 7 [(.small 2, 1), (.small 7, 2), (.small 31, 1), (.small 43, 1), (.small 157, 1), (.small 4271, 1)]),
  .kill2 (.lucas 5385761 3 [(.small 2, 5), (.small 5, 1), (.small 41, 1), (.small 821, 1)]),
  .survL 136 3 ]

private theorem check_chunk_10 : checkAll 250 witnesses_10 = true := by decide

private def witnesses_11 : List Witness :=
  [ .kill2 (.lucas 5464817 3 [(.small 2, 4), (.small 7, 1), (.small 59, 1), (.small 827, 1)]),
  .survC 4 (.lucas 1409167871 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.small 127, 1), (.small 5309, 1)]),
  .survC 9 (.lucas 1453444300799 7 [(.small 2, 1), (.small 7, 1), (.small 193, 1), (.small 631, 1), (.small 733, 1), (.small 1163, 1)]),
  .survC 8 (.lucas 365984612351 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 23, 1), (.small 71, 1), (.small 241, 1), (.small 2657, 1)]),
  .kill2 (.lucas 5624657 3 [(.small 2, 4), (.small 419, 1), (.small 839, 1)]),
  .kill2 (.lucas 5664977 3 [(.small 2, 4), (.small 29, 2), (.small 421, 1)]),
  .survL 25 3,
  .survL 21 5,
  .survC 8 (.lucas 379243855871 29 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 31, 1), (.small 47, 1), (.small 109, 1), (.small 1277, 1)]),
  .kill2 (.lucas 5827697 3 [(.small 2, 4), (.small 7, 1), (.small 61, 1), (.small 853, 1)]),
  .kill8 (.lucas 23474951 11 [(.small 2, 1), (.small 5, 2), (.small 23, 1), (.small 137, 1), (.small 149, 1)]),
  .survC 3 (.lucas 378235007 5 [(.small 2, 1), (.small 17, 1), (.small 809, 1), (.small 13751, 1)]),
  .survC 3 (.lucas 380879999 11 [(.small 2, 1), (.small 37, 1), (.small 373, 1), (.small 13799, 1)]),
  .kill8 (.lucas 23970887 5 [(.small 2, 1), (.small 3461, 1), (.small 3463, 1)]),
  .survC 3 (.lucas 386197631 14 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 397, 1), (.small 1069, 1)]),
  .kill8 (.lucas 24304391 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 41, 1), (.small 317, 1)]),
  .kill2 (.lucas 6118001 11 [(.small 2, 4), (.small 5, 3), (.small 7, 1), (.small 19, 1), (.small 23, 1)]),
  .survC 5 (.lucas 6307891199 11 [(.small 2, 1), (.small 7, 1), (.small 71, 1), (.small 89, 1), (.small 113, 1), (.small 631, 1)]),
  .survC 4 (.lucas 1587773951 7 [(.small 2, 1), (.small 5, 2), (.small 7, 2), (.small 19, 1), (.small 23, 1), (.small 1483, 1)]),
  .kill2 (.lucas 6244577 5 [(.small 2, 5), (.small 13, 1), (.small 17, 1), (.small 883, 1)]),
  .kill8 (.lucas 25148231 11 [(.small 2, 1), (.small 5, 1), (.small 709, 1), (.small 3547, 1)]),
  .kill2 (.lucas 6329681 3 [(.small 2, 4), (.small 5, 1), (.small 7, 1), (.small 89, 1), (.small 127, 1)]),
  .survC 2 (.lucas 101959199 11 [(.small 2, 1), (.small 11, 2), (.small 37, 1), (.small 59, 1), (.small 193, 1)]),
  .kill2 (.lucas 6415361 3 [(.small 2, 10), (.small 5, 1), (.small 7, 1), (.small 179, 1)]),
  .kill8 (.lucas 25833671 17 [(.small 2, 1), (.small 5, 1), (.small 719, 1), (.small 3593, 1)]) ]

private theorem check_chunk_11 : checkAll 275 witnesses_11 = true := by decide

private def witnesses_12 : List Witness :=
  [ .kill8 (.lucas 26006471 14 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 103, 1), (.small 3607, 1)]) ]

private theorem check_chunk_12 : checkAll 300 witnesses_12 = true := by decide

private theorem exists_witness (u : ℕ) (hle : u ≤ 300) : ∃ w, checkWitness u w = true := by
  by_cases h0 : u < 25
  · exact checkAll_sound 0 witnesses_0 check_chunk_0 u (by omega) (by dsimp [witnesses_0]; omega)
  by_cases h1 : u < 50
  · exact checkAll_sound 25 witnesses_1 check_chunk_1 u (by omega) (by dsimp [witnesses_1]; omega)
  by_cases h2 : u < 75
  · exact checkAll_sound 50 witnesses_2 check_chunk_2 u (by omega) (by dsimp [witnesses_2]; omega)
  by_cases h3 : u < 100
  · exact checkAll_sound 75 witnesses_3 check_chunk_3 u (by omega) (by dsimp [witnesses_3]; omega)
  by_cases h4 : u < 125
  · exact checkAll_sound 100 witnesses_4 check_chunk_4 u (by omega) (by dsimp [witnesses_4]; omega)
  by_cases h5 : u < 150
  · exact checkAll_sound 125 witnesses_5 check_chunk_5 u (by omega) (by dsimp [witnesses_5]; omega)
  by_cases h6 : u < 175
  · exact checkAll_sound 150 witnesses_6 check_chunk_6 u (by omega) (by dsimp [witnesses_6]; omega)
  by_cases h7 : u < 200
  · exact checkAll_sound 175 witnesses_7 check_chunk_7 u (by omega) (by dsimp [witnesses_7]; omega)
  by_cases h8 : u < 225
  · exact checkAll_sound 200 witnesses_8 check_chunk_8 u (by omega) (by dsimp [witnesses_8]; omega)
  by_cases h9 : u < 250
  · exact checkAll_sound 225 witnesses_9 check_chunk_9 u (by omega) (by dsimp [witnesses_9]; omega)
  by_cases h10 : u < 275
  · exact checkAll_sound 250 witnesses_10 check_chunk_10 u (by omega) (by dsimp [witnesses_10]; omega)
  by_cases h11 : u < 300
  · exact checkAll_sound 275 witnesses_11 check_chunk_11 u (by omega) (by dsimp [witnesses_11]; omega)
  · exact checkAll_sound 300 witnesses_12 check_chunk_12 u (by omega) (by dsimp [witnesses_12]; omega)

end OEISA187714H1

theorem OMA.solution : OMA.R_oeis_a187714_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro u hle _ _ h2 h8
  rcases OEISA187714H1.exists_witness u hle with ⟨w, hw⟩
  exact OEISA187714H1.step_of_checkWitness u w hw h2 h8
