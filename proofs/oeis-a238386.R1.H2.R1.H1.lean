import OMAReductions.R_oeis_a238386_R1_H2_R1

-- Prime rank certificate adapted from SkylerIreland's proof of
-- oeis-a246810.R1.H1 in this repository.
namespace RankTable
open OMA.S_oeis_a238386


def wheel : ℕ := 0x5628da9dc960ba04d0efe0e71eb66ae0eba4032ef99e0395b390ee5e47e07a4ef89bfde0cf710a6253453c89dc1c94a0baf8bd26ea7e578b6e70f7efc204c57ddd1c844822ed27a0d951b8869713edaed299fc113ca07505dbb7ffb44bb7595a33890b6db909ead3b0964431f97e673668cac0000000000000000000000000000000000000000000

theorem wheel_eq : wheel = Nat.factorial 179 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 179 then if 2 ≤ n ∧ n.minFac = n then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 180^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 179
  · simp only [flag, if_pos h, Nat.prime_def_minFac]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 180^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 179 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 180^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]

/- Each word packs 64 consecutive primes, least-significant field first. -/
def primeAtBlock : ℕ → ℕ
  | 0 => 0x6380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | _ => 0

def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768

def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 180^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1

private instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem steps : ∀ i : Fin 45, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 45) :
    Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 180^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := Nat.add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 45) :
    Nat.nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := steps ⟨j, hj⟩
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 180^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime


private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : n.Prime := Nat.prime_def_minFac.mpr h

private def data : ℕ → ℕ
  | 0 => 0x007006006004003002002002002005001001003003005005001001003003006004001001002
  | 1 => 0x00800100100100100100100700600600400100100400a00a008007006006004004002002009
  | 2 => 0x008006005004004002002007007004003003003003003003008008001001003003003003010
  | 3 => 0x001008008008008003003003003003003003003009009007006006006003003003003009008
  | 4 => 0x00500500500500500500500500500500500502d02c00d00600600b003003011011001001001
  | 5 => 0x003005005001001003003003003003003003003006006001001002002002002002006005005
  | 6 => 0x002002002002002009007006006004004002002002002008001001001001001001003003003
  | 7 => 0x00300300300800e001001007006006006003003003003003003003003003003005005005002
  | 8 => 0x006018018018018018001001001001001001001001001001001001003003003003003003003
  | 9 => 0x01601500c00c01201101001000e00e004003002002008007007005004004004004006006006
  | 10 => 0x00300200200200200200200500100100500500b00b00b00b00b00b005005005005005005019
  | 11 => 0x00200200200200200200200200200200c00b00a00900900700600600c00c00c00c006006004
  | _ => 0

private abbrev fits (n r : ℕ) :=
  r-1 < 45 ∧
  let p := primeAt (r-1)
  let u := countInterval 0 (n-r+1)
  0 < r ∧ r < n ∧ n-r+1 ≤ 180^2 ∧ P (p^2+u^2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem tbl : ∀ i : Fin 12, ∀ j : Fin 25,
    fits (5+25*i.val+j.val) ((data i.val >>> (12*j.val)) % 4096) := by decide +kernel

theorem solve : OMA.R_oeis_a238386_R1_H2_R1.H1 := by
  intro n hl hu
  have t := tbl ⟨(n-5)/25,by omega⟩ ⟨(n-5)%25,by omega⟩
  dsimp only at t
  rw [show 5+25*((n-5)/25)+(n-5)%25 = n by omega] at t
  let r := (data ((n-5)/25) >>> (12*((n-5)%25))) % 4096
  change fits n r at t
  obtain ⟨hr,hh⟩ := t
  have eq : prime r = primeAt (r-1) := nth_eq _ hr
  obtain ⟨ha,hb,hc,hd⟩ := hh
  refine ⟨r,ha,hb,?_⟩
  have he : Nat.primeCounting (n-r) = countInterval 0 (n-r+1) := by
    simpa [Nat.primeCounting, Nat.primeCounting'] using
      count_add_interval 0 (n-r+1) (by simpa using hc)
  rw [eq, he]
  exact ok _ hd
end RankTable

theorem OMA.solution : OMA.R_oeis_a238386_R1_H2_R1.H1 := RankTable.solve
