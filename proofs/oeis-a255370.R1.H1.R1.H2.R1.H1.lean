import OMAReductions.R_oeis_a255370_R1_H1_R1_H2_R1

-- Step oeis-a255370.R1.H1.R1.H2.R1.H1: the first 23 terms are certified by the kernel. A computable checker recomputes
-- each greedy step from a table of spiral positions (checked against pos), the list of nearby
-- earlier cells, and a search over every smaller candidate; the strict-connection test uses
-- a | b^a for a, b > 1, which is equivalent to an inclusion of prime-factor sets.

open OMA.S_oeis_a255370

namespace OMA.A255370Cert

def cls (d : ℤ × ℤ) : ℕ :=
  if d.1.natAbs + d.2.natAbs = 1 then 0
  else if (d.1.natAbs = 2 ∧ d.2.natAbs = 0) ∨ (d.1.natAbs = 0 ∧ d.2.natAbs = 2) then 1
  else if (d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨ (d.1.natAbs = 2 ∧ d.2.natAbs = 1) then 2
  else 3

def sc (a b : ℕ) : Bool :=
  decide (1 < a) && decide (1 < b) && (b ^ a % a == 0 || a ^ b % b == 0)

def condB (t m w : ℕ) : Bool :=
  if t = 0 then Nat.gcd m w == 1
  else if t = 1 then !(Nat.gcd m w == 1)
  else if t = 2 then !(sc m w)
  else true

set_option maxHeartbeats 0 in
def posT : List (ℤ × ℤ) := [(0, 0), (1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0), (-1, 1), (0, 1), (1, 1), (2, 1), (2, 0), (2, -1), (2, -2), (1, -2), (0, -2), (-1, -2), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (3, 1), (3, 0), (3, -1), (3, -2)]

def T : List ℕ := [1, 2, 11, 4, 55, 6, 25, 8, 165, 14, 3, 16, 15, 26, 5, 12, 35, 18, 7, 22, 21, 32, 9]

def scan (pn : ℤ × ℤ) (n : ℕ) : List (ℤ × ℤ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | p :: ps, j =>
    if j ≠ n ∧ (j < n ∨ initVal j ≠ 0) ∧ cls (p - pn) ≠ 3 then
      (j, cls (p - pn)) :: scan pn n ps (j + 1)
    else scan pn n ps (j + 1)

def scanMap (L : List ℕ) (n : ℕ) (pn : ℤ × ℤ) : List (ℕ × ℕ) :=
  (scan pn n posT 0).map (fun q => (q.2, val L q.1))

def goodB (L : List ℕ) (NB : List (ℕ × ℕ)) (m : ℕ) : Bool :=
  decide (10 ≤ m) && NB.all (fun q => condB q.1 m q.2) && !(decide (m ∈ L))

def stepB (n : ℕ) (pn : ℤ × ℤ) (NB : List (ℕ × ℕ)) : Bool :=
  decide (initVal n = 0) && decide (posT[n]? = some pn) && decide (scanMap (T.take n) n pn = NB) &&
    goodB (T.take n) NB (T.getD n 0) &&
    (List.range (T.getD n 0)).all (fun m => !(goodB (T.take n) NB m))

theorem pos_eq : ∀ j < 30, posT[j]? = some (pos j) := by
  decide +kernel

theorem T_length : T.length = 23 := by
  decide +kernel

theorem pf_sub_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a.primeFactors ⊆ b.primeFactors ↔ a ∣ b ^ a := by
  constructor
  · intro h
    rw [← Nat.factorization_le_iff_dvd (by omega) (by positivity)]
    rw [Finsupp.le_def]
    intro p
    rw [Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ a.primeFactors
    · have hpb := h hp
      rw [Nat.mem_primeFactors] at hpb
      have h1 : 1 ≤ b.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hpb.1 (by omega)).mp hpb.2.1
      have h2 : a.factorization p < a := Nat.factorization_lt p (by omega)
      nlinarith
    · have h0 : a.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        rw [Nat.mem_primeFactors] at hp
        by_cases hpp : p.Prime
        · right; left; intro hd; exact hp ⟨hpp, hd, by omega⟩
        · left; exact hpp
      omega
  · intro h
    have := Nat.primeFactors_mono h (by positivity)
    rwa [Nat.primeFactors_pow _ (by omega)] at this

theorem sc_iff (a b : ℕ) : sc a b = true ↔ StrictConn a b := by
  unfold sc StrictConn
  by_cases ha : 1 < a
  · by_cases hb : 1 < b
    · rw [pf_sub_iff (by omega) (by omega), pf_sub_iff (by omega) (by omega)]
      simp [ha, hb, Nat.dvd_iff_mod_eq_zero]
    · simp [hb]
  · simp [ha]

theorem body_iff (d : ℤ × ℤ) (m w : ℕ) :
    ((d.1.natAbs + d.2.natAbs = 1 → Nat.Coprime m w) ∧
      ((d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2) → ¬ Nat.Coprime m w) ∧
      ((d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨ (d.1.natAbs = 2 ∧ d.2.natAbs = 1) →
        ¬ StrictConn m w)) ↔ condB (cls d) m w = true := by
  have e1 : d.2 = 0 ↔ d.2.natAbs = 0 := Int.natAbs_eq_zero.symm
  have e2 : d.1 = 0 ↔ d.1.natAbs = 0 := Int.natAbs_eq_zero.symm
  rw [e1, e2]
  have hs := sc_iff m w
  unfold cls
  generalize d.1.natAbs = a
  generalize d.2.natAbs = b
  by_cases h0 : a + b = 1
  · have n1 : ¬ ((a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2)) := by omega
    have n2 : ¬ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) := by omega
    simp only [h0, n1, n2, if_true, condB, Nat.coprime_iff_gcd_eq_one, beq_iff_eq]
    simp
  · by_cases h1 : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2)
    · have n2 : ¬ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) := by omega
      simp only [h0, h1, n2, if_true, if_false, condB, Nat.coprime_iff_gcd_eq_one]
      simp
    · by_cases h2 : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
      · have hc : condB 2 m w = !(sc m w) := rfl
        simp only [h0, h1, h2, if_true, if_false, hc]
        cases hb : sc m w
        · have hn : ¬ StrictConn m w := fun h => by
            rw [← hs, hb] at h
            exact absurd h (by decide)
          simp [hn]
        · have hy : StrictConn m w := hs.mp hb
          simp [hy]
      · simp only [h0, h1, h2, if_false, condB]
        simp

theorem lt23 {j : ℕ} (h : initVal j ≠ 0) : j < 23 := by
  by_contra hc
  apply h
  unfold initVal
  split_ifs <;> omega

theorem mem_scan (pn : ℤ × ℤ) (n j c : ℕ) : ∀ (ps : List (ℤ × ℤ)) (j0 : ℕ),
    (j, c) ∈ scan pn n ps j0 ↔ ∃ p, j0 ≤ j ∧ ps[j - j0]? = some p ∧
      (j ≠ n ∧ (j < n ∨ initVal j ≠ 0) ∧ cls (p - pn) ≠ 3) ∧ c = cls (p - pn)
  | [], j0 => by simp [scan]
  | p :: ps, j0 => by
    have ih := mem_scan pn n j c ps (j0 + 1)
    have key : (∃ q, j0 ≤ j ∧ (p :: ps)[j - j0]? = some q ∧
        (j ≠ n ∧ (j < n ∨ initVal j ≠ 0) ∧ cls (q - pn) ≠ 3) ∧ c = cls (q - pn)) ↔
        ((j = j0 ∧ (j ≠ n ∧ (j < n ∨ initVal j ≠ 0) ∧ cls (p - pn) ≠ 3) ∧ c = cls (p - pn)) ∨
         ∃ q, j0 + 1 ≤ j ∧ ps[j - (j0 + 1)]? = some q ∧
          (j ≠ n ∧ (j < n ∨ initVal j ≠ 0) ∧ cls (q - pn) ≠ 3) ∧ c = cls (q - pn)) := by
      constructor
      · rintro ⟨q, h1, h2, h3, h4⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h2
          subst h2
          exact Or.inl ⟨rfl, h3, h4⟩
        · right
          refine ⟨q, h, ?_, h3, h4⟩
          have e : j - j0 = (j - (j0 + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at h2
          exact h2
      · rintro (⟨h1, h3, h4⟩ | ⟨q, h1, h2, h3, h4⟩)
        · subst h1
          exact ⟨p, le_refl _, by simp, h3, h4⟩
        · refine ⟨q, by omega, ?_, h3, h4⟩
          have e : j - j0 = (j - (j0 + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact h2
    rw [key, ← ih]
    simp only [scan]
    split_ifs with hc
    · simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · left
          subst h1
          exact ⟨rfl, hc, h2⟩
        · right; exact h
      · rintro (⟨h1, _, h4⟩ | h)
        · left; exact ⟨h1, h4⟩
        · right; exact h
    · constructor
      · intro h; right; exact h
      · rintro (⟨h1, h3, _⟩ | h)
        · subst h1; exact absurd h3 hc
        · exact h

theorem ok_iff (L : List ℕ) (n : ℕ) (pn : ℤ × ℤ) (hlen : L.length = n) (hn : n ≤ 23)
    (hpn : posT[n]? = some pn) (m : ℕ) :
    Ok L m ↔ (scanMap L n pn).all (fun q => condB q.1 m q.2) = true := by
  have hpn' : pn = pos n := by
    rw [pos_eq n (by omega)] at hpn
    exact (Option.some.inj hpn).symm
  subst hpn'
  rw [List.all_eq_true]
  unfold Ok scanMap
  subst hlen
  constructor
  · rintro h ⟨c, w⟩ hq
    rw [List.mem_map] at hq
    obtain ⟨⟨j, c'⟩, hmem, heq⟩ := hq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [mem_scan] at hmem
    obtain ⟨p, -, hp, ⟨hjn, hpre, -⟩, hc'⟩ := hmem
    simp only [Nat.sub_zero] at hp
    have hj : j < 30 := by
      rcases hpre with h1 | h1
      · omega
      · have := lt23 h1
        omega
    rw [pos_eq j hj, Option.some.injEq] at hp
    subst hp
    have hb := h j hjn hpre
    rw [hc']
    exact (body_iff (pos j - pos L.length) m (val L j)).mp hb
  · intro h j hjn hpre
    have hj : j < 30 := by
      rcases hpre with h1 | h1
      · omega
      · have := lt23 h1
        omega
    show (_ ∧ _ ∧ _)
    apply (body_iff (pos j - pos L.length) m (val L j)).mpr
    by_cases h3 : cls (pos j - pos L.length) = 3
    · rw [h3]
      simp [condB]
    · have hmem : (j, cls (pos j - pos L.length)) ∈ scan (pos L.length) L.length posT 0 := by
        rw [mem_scan]
        exact ⟨pos j, Nat.zero_le _, by rw [Nat.sub_zero]; exact pos_eq j hj, ⟨hjn, hpre, h3⟩, rfl⟩
      exact h (cls (pos j - pos L.length), val L j) (List.mem_map.mpr ⟨_, hmem, rfl⟩)

theorem seed_hi {m : ℕ} (h : 10 ≤ m) : ∀ j : ℕ, initVal j ≠ m := by
  intro j
  unfold initVal
  split_ifs <;> omega

theorem seed_lo {m : ℕ} (h1 : 0 < m) (h2 : m < 10) : ∃ j : ℕ, initVal j = m := by
  interval_cases m
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨18, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨22, by decide⟩

theorem good_iff (L : List ℕ) (n : ℕ) (pn : ℤ × ℤ) (hlen : L.length = n) (hn : n ≤ 23)
    (hpn : posT[n]? = some pn) (NB : List (ℕ × ℕ)) (hNB : scanMap L n pn = NB) (m : ℕ) :
    (0 < m ∧ m ∉ L ∧ (∀ j : ℕ, initVal j ≠ m) ∧ Ok L m) ↔ goodB L NB m = true := by
  rw [ok_iff L n pn hlen hn hpn m, hNB]
  unfold goodB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, h4⟩, h2⟩
    by_contra hlt
    obtain ⟨j, hj⟩ := seed_lo h1 (by omega)
    exact h3 j hj
  · rintro ⟨⟨h1, h4⟩, h2⟩
    exact ⟨by omega, h2, seed_hi h1, h4⟩

theorem next_eq (L : List ℕ) (v : ℕ) (h0 : initVal L.length = 0)
    (hv : 0 < v ∧ v ∉ L ∧ (∀ j : ℕ, initVal j ≠ v) ∧ Ok L v)
    (hmin : ∀ m < v, ¬ (0 < m ∧ m ∉ L ∧ (∀ j : ℕ, initVal j ≠ m) ∧ Ok L m)) : next L = v := by
  have hv' : v ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ (∀ j : ℕ, initVal j ≠ m) ∧ Ok L m} := hv
  have hmem := Nat.sInf_mem ⟨v, hv'⟩
  unfold next
  rw [if_neg (by simp [h0])]
  apply le_antisymm (Nat.sInf_le hv')
  by_contra hlt
  exact hmin _ (not_le.mp hlt) hmem

theorem len_take (n : ℕ) (hn : n ≤ 23) : (T.take n).length = n := by
  rw [List.length_take, T_length]
  omega

theorem stepLemma (n : ℕ) (pn : ℤ × ℤ) (NB : List (ℕ × ℕ)) (hn : n ≤ 23)
    (h : stepB n pn NB = true) : next (T.take n) = T.getD n 0 := by
  unfold stepB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, hpn⟩, hNB⟩, hv⟩, hall⟩ := h
  have hlen := len_take n hn
  apply next_eq
  · rw [hlen]; exact h0
  · exact (good_iff (T.take n) n pn hlen hn hpn NB hNB _).mpr hv
  · intro m hm hg
    rw [good_iff (T.take n) n pn hlen hn hpn NB hNB m] at hg
    rw [List.all_eq_true] at hall
    have := hall m (List.mem_range.mpr hm)
    rw [hg] at this
    exact absurd this (by decide)

theorem initStep (n : ℕ) (hn : n ≤ 23) (h : initVal n ≠ 0 ∧ initVal n = T.getD n 0) :
    next (T.take n) = T.getD n 0 := by
  unfold next
  rw [len_take n hn, if_pos h.1]
  exact h.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stepAll : ∀ n < 23, next (T.take n) = T.getD n 0 := by
  intro n hn
  interval_cases n
  · exact initStep 0 (by norm_num) (by decide +kernel)
  · exact initStep 1 (by norm_num) (by decide +kernel)
  · exact stepLemma 2 (1, -1) [(0, 2), (0, 4), (2, 6), (2, 8)] (by norm_num) (by decide +kernel)
  · exact initStep 3 (by norm_num) (by decide +kernel)
  · exact stepLemma 4 (-1, -1) [(2, 2), (1, 11), (0, 4), (0, 6), (2, 8)] (by norm_num) (by decide +kernel)
  · exact initStep 5 (by norm_num) (by decide +kernel)
  · exact stepLemma 6 (-1, 1) [(2, 2), (2, 4), (1, 55), (0, 6), (0, 8)] (by norm_num) (by decide +kernel)
  · exact initStep 7 (by norm_num) (by decide +kernel)
  · exact stepLemma 8 (1, 1) [(0, 2), (1, 11), (2, 4), (2, 6), (1, 25), (0, 8)] (by norm_num) (by decide +kernel)
  · exact stepLemma 9 (2, 1) [(2, 1), (2, 11), (1, 8), (0, 165), (0, 3), (2, 9)] (by norm_num) (by decide +kernel)
  · exact initStep 10 (by norm_num) (by decide +kernel)
  · exact stepLemma 11 (2, -1) [(2, 1), (0, 11), (1, 4), (2, 165), (1, 14), (0, 3), (2, 5)] (by norm_num) (by decide +kernel)
  · exact stepLemma 12 (2, -2) [(2, 2), (2, 4), (1, 3), (0, 16), (1, 5)] (by norm_num) (by decide +kernel)
  · exact stepLemma 13 (1, -2) [(2, 1), (1, 2), (0, 11), (2, 55), (2, 3), (0, 15), (0, 5)] (by norm_num) (by decide +kernel)
  · exact initStep 14 (by norm_num) (by decide +kernel)
  · exact stepLemma 15 (-1, -2) [(2, 1), (2, 11), (0, 55), (1, 6), (1, 26), (0, 5), (2, 7)] (by norm_num) (by decide +kernel)
  · exact stepLemma 16 (-2, -2) [(2, 4), (2, 6), (1, 5), (0, 12), (1, 7)] (by norm_num) (by decide +kernel)
  · exact stepLemma 17 (-2, -1) [(2, 1), (1, 4), (0, 55), (2, 25), (2, 5), (0, 35), (0, 7)] (by norm_num) (by decide +kernel)
  · exact initStep 18 (by norm_num) (by decide +kernel)
  · exact stepLemma 19 (-2, 1) [(2, 1), (2, 55), (0, 25), (1, 8), (1, 18), (0, 7), (2, 9)] (by norm_num) (by decide +kernel)
  · exact stepLemma 20 (-2, 2) [(2, 6), (2, 8), (1, 7), (0, 22), (1, 9)] (by norm_num) (by decide +kernel)
  · exact stepLemma 21 (-1, 2) [(2, 1), (1, 6), (0, 25), (2, 165), (2, 7), (0, 21), (0, 9)] (by norm_num) (by decide +kernel)
  · exact initStep 22 (by norm_num) (by decide +kernel)

theorem take_succ (n : ℕ) (hn : n < 23) : T.take (n + 1) = T.take n ++ [T.getD n 0] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD]
  have h : n < T.length := by rw [T_length]; exact hn
  rw [List.getElem?_eq_getElem h]
  rfl

theorem tab_eq : ∀ n, n ≤ 23 → tab n = T.take n
  | 0, _ => rfl
  | n + 1, h => by
    show tab n ++ [next (tab n)] = T.take (n + 1)
    rw [tab_eq n (by omega), stepAll n (by omega), take_succ n (by omega)]

end OMA.A255370Cert

open OMA.A255370Cert in
theorem OMA.solution : OMA.R_oeis_a255370_R1_H1_R1_H2_R1.H1 := by
  show tab 23 = _
  rw [tab_eq 23 (le_refl _)]
  decide +kernel
