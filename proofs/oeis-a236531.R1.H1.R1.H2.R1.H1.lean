import OMAReductions.R_oeis_a236531_R1_H1_R1_H2_R1

-- Prime rank certificate adapted from SkylerIreland's proof of
-- oeis-a246810.R1.H1 in this repository.
namespace RankTable
open OMA.S_oeis_a236531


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
  | 0 => 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | 1 => 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
  | 2 => 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7
  | 3 => 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493
  | 4 => 0x10a2210441f88331052209c4118821102a203c40287f70fda1fac3f087db0fa61f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655
  | 5 => 0x14c2295c5248a3d147228c45108a1f142627f44fb89f513de27ac4f189d9138e26b44d489a31336263c4c4898512ee25c44b5895f12b225544a7894d1292250c49a892f12562494491891d120e241447c88f511de23a447088dd11b6232c46188bf117a22b4452889f1136220c438886910be217442c8853
  | 6 => 0x15322a5c5498a8b150a2a0453f8a7b14ea29bc5338a63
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
theorem steps : ∀ i : Fin 395, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 395) :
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

theorem nth_eq (j : ℕ) (hj : j < 395) :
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
  | 0 => 0x01c00701a00503900303901a0ad0ce08c01110c05305900d0110ad02b03900d00706d005098
  | 1 => 0x0030390ad00700700500500300305902b09800d0d70c902b011045007045005059003062068
  | 2 => 0x00d01101a00d06d00d00701c0050070030050b000304500300702100501100300700d00501a
  | 3 => 0x00d00500d00303900500700300501100308c00300d04501a10901a007007005005003003011
  | 4 => 0x0ad12602100d04501a03901c02b00701c00501a00301110903902100d05902b01100d011007
  | 5 => 0x06206d05900d00705300504500300705300500d00305901a06d02b007039005059003021011
  | 6 => 0x00300705300500700300502b00303900d05900d01c06801a00702100501100304500300d011
  | 7 => 0x01c06d00d00701100504500300703900501100308c00700d00502100301100d00701a00501a
  | 8 => 0x00501100300d01100d01101c00d00700d00500d003007003005045003074003098003011074
  | 9 => 0x02b00501c00301a02b18b02b02100702100506800303901a06d00d01c0ce01a03901a007011
  | 10 => 0x00305900301104501a04500d01103906203900d00701100503900300705900504500302b007
  | 11 => 0x00306d00300d01a07406802b05300705300502100309800d0e100d0ad01a07400701c00501a
  | _ => 0

private abbrev fits (n r : ℕ) :=
  r-1 < 395 ∧
  let p := primeAt (r-1)
  0 < n-r ∧ 0 < r ∧ n = n-r+r ∧ P (6*(n-r)-1) ∧ P (6*(n-r)+1) ∧ P (p+2) ∧ P (3*p-10)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem tbl : ∀ i : Fin 12, ∀ j : Fin 25,
    fits (504+25*i.val+j.val) ((data i.val >>> (12*j.val)) % 4096) := by decide +kernel

theorem solve : OMA.R_oeis_a236531_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu _ _
  have t := tbl ⟨(n-504)/25,by omega⟩ ⟨(n-504)%25,by omega⟩
  dsimp only at t
  rw [show 504+25*((n-504)/25)+(n-504)%25 = n by omega] at t
  let r := (data ((n-504)/25) >>> (12*((n-504)%25))) % 4096
  change fits n r at t
  obtain ⟨hr,hh⟩ := t
  have eq : prime r = primeAt (r-1) := nth_eq _ hr
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := hh
  refine ⟨n-r,r,ha,hb,hc,ok _ hd,ok _ he,?_,?_⟩
  · rw [eq]
    exact ok _ hf
  · rw [eq]
    exact ok _ hg
end RankTable

theorem OMA.solution : OMA.R_oeis_a236531_R1_H1_R1_H2_R1.H1 := RankTable.solve
