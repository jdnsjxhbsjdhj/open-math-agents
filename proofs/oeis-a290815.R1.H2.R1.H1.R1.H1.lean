import OMAReductions.R_oeis_a290815_R1_H2_R1_H1_R1

/-
Proof of `oeis-a290815.R1.H2.R1.H1.R1.H1`: for `3 ≤ m ≤ 300`, `¬ 3 ∣ m`, `5 ≤ e`,
`(m : ℤ) ^ e ∣ (H 1 m).num → (m : ℤ) ^ (e - 1) ∣ (H 2 m).num`.
Method: Vacuous — for every `3 ≤ m ≤ 300` with `¬ 3 ∣ m`, `(m : ℤ) ^ 4 ∤ (H 1 m).num`.
Accumulating `(num, den) := ((num * k + den) % m^4, (den * k) % m^4)` over all totatives
`1 ≤ k ≤ m, gcd(k, m) = 1` tracks `(P * H 1 m, P) mod m^4` where `P = ∏ k` is coprime to `m`.
Since `(H 1 m).den ∣ P` is coprime to `m^4`, `m^4 ∣ (H 1 m).num` forces `num % m^4 = 0`,
which fails for every `3 ≤ m ≤ 300` with `¬ 3 ∣ m` (certified via `decide +kernel`).
-/

namespace OeisA290815R1H2R1H1R1H1Proof

open OMA.S_oeis_a290815

private def gcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | f + 1, a, b => if b == 0 then a else gcdAux f b (a % b)

private theorem gcdAux_eq_gcd :
    ∀ (k a b : ℕ), b < 2 ^ k → gcdAux (2 * k + 1) a b = Nat.gcd a b := by
  intro k
  induction k with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0; simp [gcdAux]
  | succ k ih =>
    intro a b hb
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [heq]
    unfold gcdAux
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hb_ne : (b == 0) = false := beq_false_of_ne hb0
      simp only [hb_ne, Bool.false_eq_true, ↓reduceIte]
      unfold gcdAux
      by_cases hr0 : a % b = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        rw [Nat.gcd_comm, Nat.gcd_rec, hr0, Nat.gcd_zero_left]
      · have hr_ne : (a % b == 0) = false := beq_false_of_ne hr0
        simp only [hr_ne, Bool.false_eq_true, ↓reduceIte]
        have hlt : b % (a % b) < 2 ^ k := by
          set r := a % b
          have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have hrb : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
          have h2k : b < 2 * 2 ^ k := by rw [pow_succ'] at hb; exact hb
          by_cases h2 : 2 * r ≤ b
          · have h1 : b % r < r := Nat.mod_lt b hrpos
            omega
          · have hdiv : b / r = 1 := by apply Nat.div_eq_of_lt_le <;> omega
            have hrem : b % r = b - r := by
              have h := Nat.div_add_mod b r; rw [hdiv, mul_one] at h; omega
            omega
        rw [ih (a % b) (b % (a % b)) hlt]
        have h1 : Nat.gcd (a % b) (b % (a % b)) = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
        have h2 : Nat.gcd b (a % b) = Nat.gcd a b := by
          rw [Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [h1, h2]

private def totList (m : ℕ) : List ℕ :=
  (List.range m).filterMap fun i =>
    let k := i + 1
    if gcdAux 19 k m == 1 then some k else none

private def harmFracExact : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | k :: ks =>
    let p := harmFracExact ks
    (p.1 * k + p.2, p.2 * k)

private def harmFracMod (M : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 1 % M)
  | k :: ks =>
    let p := harmFracMod M ks
    ((p.1 * k + p.2) % M, (p.2 * k) % M)

private theorem harmFracMod_eq (M : ℕ) :
    ∀ l : List ℕ,
      (harmFracMod M l).1 = (harmFracExact l).1 % M ∧
      (harmFracMod M l).2 = (harmFracExact l).2 % M := by
  intro l
  induction l with
  | nil => simp [harmFracMod, harmFracExact]
  | cons k ks ih =>
    simp only [harmFracMod, harmFracExact, ih.1, ih.2]
    constructor
    · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
    · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem harmFracExact_spec :
    ∀ (l : List ℕ), (∀ k ∈ l, 0 < k) →
      0 < (harmFracExact l).2 ∧
      ((harmFracExact l).1 : ℚ) / ((harmFracExact l).2 : ℚ) =
        (l.map fun (k : ℕ) => (1 : ℚ) / (k : ℚ)).sum := by
  intro l
  induction l with
  | nil => intro _; simp [harmFracExact]
  | cons k ks ih =>
    intro hpos
    have hk0 : 0 < k := hpos k List.mem_cons_self
    have hks := ih fun x hx => hpos x (List.mem_cons_of_mem k hx)
    have hq_den : ((harmFracExact ks).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_k : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨Nat.mul_pos hks.1 hk0, ?_⟩
    simp only [harmFracExact, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    rw [← hks.2]
    field_simp
    ring

private theorem harmFracExact_den_coprime (m : ℕ) :
    ∀ l : List ℕ, (∀ k ∈ l, Nat.Coprime k m) → Nat.Coprime (harmFracExact l).2 m := by
  intro l
  induction l with
  | nil => intro _; simp [harmFracExact]
  | cons k ks ih =>
    intro hcop
    simp only [harmFracExact]
    exact (ih fun x hx => hcop x (List.mem_cons_of_mem k hx)).mul_left
      (hcop k List.mem_cons_self)

private theorem totList_nodup (m : ℕ) : (totList m).Nodup := by
  unfold totList
  refine (List.nodup_range (n := m)).filterMap ?_
  intro a b c ha hb
  dsimp only at ha hb
  by_cases h1 : gcdAux 19 (a + 1) m = 1 <;> by_cases h2 : gcdAux 19 (b + 1) m = 1 <;>
    simp_all <;> omega

private theorem mem_totList_iff {m k : ℕ} (hm : m ≤ 300) :
    k ∈ totList m ↔ k ∈ (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m) := by
  unfold totList
  rw [List.mem_filterMap, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, hsome⟩
    rw [List.mem_range] at hi
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at hsome
    obtain ⟨hgcd, rfl⟩ := hsome
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [gcdAux_eq_gcd 9 (i + 1) m (by omega)] at hgcd
    exact hgcd
  · rintro ⟨⟨hk1, hkm⟩, hcop⟩
    refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq]
    have hgcd : gcdAux 19 k m = 1 := by
      rw [gcdAux_eq_gcd 9 k m (by omega)]
      exact hcop
    simp [hgcd]

private theorem H_one_eq_list_sum {m : ℕ} (hm : m ≤ 300) :
    H 1 m = ((totList m).map fun (k : ℕ) => (1 : ℚ) / (k : ℚ)).sum := by
  unfold H
  simp only [pow_one]
  have hfin : (totList m).toFinset = (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m) := by
    ext k
    rw [List.mem_toFinset, mem_totList_iff hm]
  rw [← hfin, List.sum_toFinset _ (totList_nodup m)]

private def checkAll : Bool :=
  (List.range 301).all fun m =>
    if m < 3 || m % 3 == 0 then true
    else
      let M := m * m * m * m
      (harmFracMod M (totList m)).1 != 0

private theorem checkAll_true : checkAll = true := by
  decide +kernel

end OeisA290815R1H2R1H1R1H1Proof

theorem OMA.solution : OMA.R_oeis_a290815_R1_H2_R1_H1_R1.H1 := by
  intro m e hm300 hm3 hnd3 he5 hdvd
  exfalso
  have hchk := List.all_eq_true.mp OeisA290815R1H2R1H1R1H1Proof.checkAll_true m
    (List.mem_range.mpr (by omega))
  have hcond : (m < 3 || m % 3 == 0) = false := by
    simp [show ¬ m < 3 by omega, Nat.dvd_iff_mod_eq_zero.mpr.mt hnd3]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hchk
  set M := m * m * m * m
  have hM_eq : M = m ^ 4 := by ring
  have hdvd4 : (M : ℤ) ∣ (OMA.S_oeis_a290815.H 1 m).num := by
    rw [hM_eq, Nat.cast_pow]
    exact (pow_dvd_pow (m : ℤ) (by omega : 4 ≤ e)).trans hdvd
  have htot_pos : ∀ k ∈ OeisA290815R1H2R1H1R1H1Proof.totList m, 0 < k := by
    intro k hk
    have hmem := (OeisA290815R1H2R1H1R1H1Proof.mem_totList_iff hm300).mp hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    omega
  have htot_cop : ∀ k ∈ OeisA290815R1H2R1H1R1H1Proof.totList m, Nat.Coprime k m := by
    intro k hk
    have hmem := (OeisA290815R1H2R1H1R1H1Proof.mem_totList_iff hm300).mp hk
    rw [Finset.mem_filter] at hmem
    exact hmem.2
  set num := (OeisA290815R1H2R1H1R1H1Proof.harmFracExact
    (OeisA290815R1H2R1H1R1H1Proof.totList m)).1
  set den := (OeisA290815R1H2R1H1R1H1Proof.harmFracExact
    (OeisA290815R1H2R1H1R1H1Proof.totList m)).2
  obtain ⟨hden_pos, hfrac_eq⟩ := OeisA290815R1H2R1H1R1H1Proof.harmFracExact_spec _ htot_pos
  have hH_eq : OMA.S_oeis_a290815.H 1 m = (num : ℚ) / (den : ℚ) := by
    rw [OeisA290815R1H2R1H1R1H1Proof.H_one_eq_list_sum hm300, ← hfrac_eq]
  have hnum_den : (num : ℤ) * ((OMA.S_oeis_a290815.H 1 m).den : ℤ) =
      (OMA.S_oeis_a290815.H 1 m).num * (den : ℤ) := by
    have hq1 : ((OMA.S_oeis_a290815.H 1 m).num : ℚ) / ((OMA.S_oeis_a290815.H 1 m).den : ℚ) =
        (num : ℚ) / (den : ℚ) := by
      rw [Rat.num_div_den, hH_eq]
    have hd1 : ((OMA.S_oeis_a290815.H 1 m).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (OMA.S_oeis_a290815.H 1 m).den_nz
    have hd2 : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq2 : (num : ℚ) * ((OMA.S_oeis_a290815.H 1 m).den : ℚ) =
        ((OMA.S_oeis_a290815.H 1 m).num : ℚ) * (den : ℚ) := by
      field_simp at hq1
      linarith
    exact_mod_cast hq2
  have hden_dvd : (OMA.S_oeis_a290815.H 1 m).den ∣ den := by
    have hcop_q : Nat.Coprime (OMA.S_oeis_a290815.H 1 m).num.natAbs (OMA.S_oeis_a290815.H 1 m).den :=
      (OMA.S_oeis_a290815.H 1 m).reduced
    have hdiv_z : ((OMA.S_oeis_a290815.H 1 m).den : ℤ) ∣
        (OMA.S_oeis_a290815.H 1 m).num * (den : ℤ) :=
      ⟨num, by linarith⟩
    have hdiv_n : (OMA.S_oeis_a290815.H 1 m).den ∣
        (OMA.S_oeis_a290815.H 1 m).num.natAbs * den := by
      have := Int.natAbs_dvd_natAbs.mpr hdiv_z
      simpa [Int.natAbs_mul] using this
    exact hcop_q.symm.dvd_of_dvd_mul_left hdiv_n
  have hden_cop_m : Nat.Coprime den m :=
    OeisA290815R1H2R1H1R1H1Proof.harmFracExact_den_coprime m _ htot_cop
  have hqden_cop_m : Nat.Coprime (OMA.S_oeis_a290815.H 1 m).den m :=
    hden_cop_m.coprime_dvd_left hden_dvd
  have hqden_cop_M : Nat.Coprime (OMA.S_oeis_a290815.H 1 m).den M := by
    rw [hM_eq]
    exact hqden_cop_m.pow_right 4
  have hM_dvd_prod : (M : ℤ) ∣ (num : ℤ) * ((OMA.S_oeis_a290815.H 1 m).den : ℤ) := by
    rw [hnum_den]
    exact dvd_mul_of_dvd_left hdvd4 _
  have hM_dvd_prod_n : M ∣ num * (OMA.S_oeis_a290815.H 1 m).den := by
    exact_mod_cast hM_dvd_prod
  have hM_dvd_num : M ∣ num := hqden_cop_M.symm.dvd_of_dvd_mul_right hM_dvd_prod_n
  have hmod0 : num % M = 0 := Nat.mod_eq_zero_of_dvd hM_dvd_num
  have hmod_eq := (OeisA290815R1H2R1H1R1H1Proof.harmFracMod_eq M
    (OeisA290815R1H2R1H1R1H1Proof.totList m)).1
  rw [hmod_eq] at hchk
  exact hchk hmod0
