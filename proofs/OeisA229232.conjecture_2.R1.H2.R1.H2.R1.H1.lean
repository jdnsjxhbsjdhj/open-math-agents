import OMAReductions.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1

/-
Proves `H1` for `OeisA229232.conjecture_2.R1.H2.R1.H2.R1`: every odd `n ∈ [17, 299]`
admits a cyclic permutation of `{1, ..., n}` with `2 * u * v - 1` prime for all adjacent pairs.
We construct cycles for all `3 ≤ n ≤ 299` inductively from `[0, 1, 2]` by inserting vertex `n`
into a distinct existing edge `(a, b)` at each step, verified via a stateless edge-history check
and a 6-wheel kernel primality test (max prime ≤ 145,423).
-/

private def noDiv6 (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.blt n (d * d) then true
    else if (n % d == 0) || (n % (d + 2) == 0) then false
    else noDiv6 n (d + 6) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  if Nat.blt n 2 then false
  else if (n == 2) || (n == 3) then true
  else if (n % 2 == 0) || (n % 3 == 0) then false
  else Nat.blt n 156025 && noDiv6 n 5 65

private lemma noDiv6_sound (n : ℕ) :
    ∀ (fuel d : ℕ),
      d % 6 = 5 →
      (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
      n < (d + 6 * fuel) * (d + 6 * fuel) →
      noDiv6 n d fuel = true →
      ∀ k, 2 ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, d, _, hlow, hbound, _ => by
    intro k hk2 hksq
    apply hlow k hk2
    by_contra hge
    push Not at hge
    have hmul : d * d ≤ k * k := Nat.mul_le_mul hge hge
    simp at hbound
    omega
  | fuel + 1, d, hd6, hlow, hbound, hok => by
    unfold noDiv6 at hok
    by_cases hlt : n < d * d
    · intro k hk2 hksq
      apply hlow k hk2
      by_contra hge
      push Not at hge
      have hmul : d * d ≤ k * k := Nat.mul_le_mul hge hge
      omega
    · have hblt : Nat.blt n (d * d) = false :=
        Bool.eq_false_iff.mpr (by simpa [Nat.blt_eq] using hlt)
      rw [hblt] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have hmod_ne : ¬ ((n % d == 0) || (n % (d + 2) == 0)) = true := by
        intro hdiv
        rw [hdiv] at hok
        simp at hok
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hmod_ne
      have hd_ndvd : ¬ d ∣ n := fun hdvd => hmod_ne.1 (Nat.mod_eq_zero_of_dvd hdvd)
      have hd2_ndvd : ¬ (d + 2) ∣ n := fun hdvd => hmod_ne.2 (Nat.mod_eq_zero_of_dvd hdvd)
      have h2_ndvd : ¬ 2 ∣ n := hlow 2 (by omega) (by omega)
      have h3_ndvd : ¬ 3 ∣ n := hlow 3 (by omega) (by omega)
      have hok' : noDiv6 n (d + 6) fuel = true := by
        rw [if_neg (by simp [hmod_ne])] at hok
        exact hok
      apply noDiv6_sound n fuel (d + 6) (by omega) _ (by
        have heq : d + 6 + 6 * fuel = d + 6 * (fuel + 1) := by ring
        rwa [heq]) hok'
      intro k hk2 hkd
      by_cases hlt' : k < d
      · exact hlow k hk2 hlt'
      · have hcase : k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3 ∨ k = d + 4 ∨ k = d + 5 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hd_ndvd
        · intro hdvd; exact h2_ndvd (dvd_trans ⟨(d + 1) / 2, by omega⟩ hdvd)
        · exact hd2_ndvd
        · intro hdvd; exact h2_ndvd (dvd_trans ⟨(d + 3) / 2, by omega⟩ hdvd)
        · intro hdvd; exact h3_ndvd (dvd_trans ⟨(d + 4) / 3, by omega⟩ hdvd)
        · intro hdvd; exact h2_ndvd (dvd_trans ⟨(d + 5) / 2, by omega⟩ hdvd)

private lemma prime_of_isPrimeFast {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  by_cases hlt2 : n < 2
  · simp [Nat.blt_eq, hlt2] at h
  · rw [if_neg (by simp [Nat.blt_eq, hlt2])] at h
    by_cases h23 : n = 2 ∨ n = 3
    · rcases h23 with rfl | rfl <;> decide
    · have h23b : ((n == 2) || (n == 3)) = false := by
        cases h2 : (n == 2) <;> cases h3 : (n == 3) <;> simp_all
      rw [h23b] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hd23 : n % 2 = 0 ∨ n % 3 = 0
      · have hdb : ((n % 2 == 0) || (n % 3 == 0)) = true := by
          rcases hd23 with h2 | h3 <;> simp [*]
        rw [hdb] at h
        simp at h
      · push Not at hd23
        have hdb : ((n % 2 == 0) || (n % 3 == 0)) = false := by
          simp [hd23.1, hd23.2]
        rw [hdb] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        have hndvd := noDiv6_sound n 65 5 (by omega)
          (fun k hk2 hk5 => by
            have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
            rcases hk with rfl | rfl | rfl
            · intro hd; exact hd23.1 (Nat.mod_eq_zero_of_dvd hd)
            · intro hd; exact hd23.2 (Nat.mod_eq_zero_of_dvd hd)
            · intro hd; exact hd23.1 (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, by omega⟩ hd)))
          (by omega) h.2
        by_contra hnp
        have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
        have hmin_sq : n.minFac * n.minFac ≤ n := by
          simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
        exact hndvd n.minFac hmin_ge hmin_sq (Nat.minFac_dvd n)

private def edgePrime (a b : ℕ) : Prop := (2 * (a + 1) * (b + 1) - 1).Prime

private lemma edgePrime_symm {a b : ℕ} (h : edgePrime a b) : edgePrime b a := by
  unfold edgePrime at h ⊢
  have heq : 2 * (b + 1) * (a + 1) - 1 = 2 * (a + 1) * (b + 1) - 1 := by ring_nf
  rwa [heq]

private def edgeOK (a b : ℕ) : Bool := isPrimeFast (2 * (a + 1) * (b + 1) - 1)

private lemma edgePrime_of_edgeOK {a b : ℕ} (h : edgeOK a b = true) : edgePrime a b :=
  prime_of_isPrimeFast h

private def GoodCycle (n : ℕ) (L : List ℕ) : Prop :=
  L.length = n ∧
  L.Nodup ∧
  (∀ x ∈ L, x < n) ∧
  ∀ i (hi : i < L.length),
    edgePrime (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)))

private def hasEdge (L : List ℕ) (a b : ℕ) : Prop :=
  ∃ i : ℕ, ∃ hi : i < L.length,
    let x := L[i]'hi
    let y := L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private lemma GoodCycle_rotate {n : ℕ} {L : List ℕ} (h : GoodCycle n L) (r : ℕ) :
    GoodCycle n (L.rotate r) := by
  rcases h with ⟨hlen, hnd, hlt, hedge⟩
  refine ⟨by simp [hlen], List.nodup_rotate.mpr hnd, ?_, ?_⟩
  · intro x hx
    exact hlt x (List.mem_rotate.mp hx)
  · intro i hi
    have hiL : i < L.length := by simpa using hi
    have hpos : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hiL
    have hj : (i + r) % L.length < L.length := Nat.mod_lt _ hpos
    have he := hedge ((i + r) % L.length) hj
    have heq1 : (L.rotate r)[i]'hi = L[(i + r) % L.length]'hj := by
      simp [List.getElem_rotate]
    have hmod_idx : ((i + 1) % L.length + r) % L.length = ((i + r) % L.length + 1) % L.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega
    have heq2 : (L.rotate r)[(i + 1) % (L.rotate r).length]'(Nat.mod_lt _ (by simpa using hpos)) =
        L[((i + r) % L.length + 1) % L.length]'(Nat.mod_lt _ hpos) := by
      have hlenr : (L.rotate r).length = L.length := List.length_rotate L r
      simp only [List.getElem_rotate, hlenr]
      congr 1
    rw [heq1, heq2]
    exact he

private lemma GoodCycle_cons {n : ℕ} {L : List ℕ} (h : GoodCycle n L) (hn : 0 < n)
    (h1 : edgePrime n (L.headD 0)) (h2 : edgePrime (L.getLastD 0) n) :
    GoodCycle (n + 1) (n :: L) := by
  rcases h with ⟨hlen, hnd, hlt, hedge⟩
  have hLpos : 0 < L.length := by omega
  have hne : L ≠ [] := List.ne_nil_of_length_pos hLpos
  have hhead : L.headD 0 = L[0]'hLpos := by
    cases L with
    | nil => contradiction
    | cons a t => rfl
  have hlast : L.getLastD 0 = L[L.length - 1]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some,
        List.getLast_eq_getElem]
  have hnotmem : n ∉ L := fun hm => Nat.lt_irrefl n (hlt n hm)
  refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotmem, hnd⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact Nat.lt_trans (hlt x hmem) (Nat.lt_succ_self n)
  · intro i hi
    have hi_le : i ≤ L.length := by simpa using Nat.lt_succ_iff.mp hi
    by_cases h0 : i = 0
    · subst h0
      simp only [List.getElem_cons_zero]
      have hmod1 : (0 + 1) % (n :: L).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
      have hval : (n :: L)[(0 + 1) % (n :: L).length]'(Nat.mod_lt _ (by simp)) = L[0]'hLpos := by
        simp only [hmod1, List.getElem_cons_succ]
      rw [hval, ← hhead]
      exact h1
    · by_cases hlast_i : i = L.length
      · subst hlast_i
        have hmod0 : (L.length + 1) % (n :: L).length = 0 := by simp
        have hval1 : (n :: L)[L.length]'hi = L[L.length - 1]'(by omega) := by
          cases L with
          | nil => simp at hLpos
          | cons hd tl =>
            simp only [List.length_cons, Nat.add_sub_cancel]
            exact List.getElem_cons_succ n (hd :: tl) tl.length (by simp)
        have hval2 : (n :: L)[(L.length + 1) % (n :: L).length]'(Nat.mod_lt _ (by simp)) = n := by
          simp only [hmod0, List.getElem_cons_zero]
        rw [hval1, hval2, ← hlast]
        exact h2
      · have hlt_i : i < L.length := Nat.lt_of_le_of_ne hi_le hlast_i
        have hsub : i - 1 < L.length := by omega
        have hmod_s : (i + 1) % (n :: L).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
        have hval1 : (n :: L)[i]'hi = L[i - 1]'hsub := by
          cases i with
          | zero => contradiction
          | succ k =>
            exact List.getElem_cons_succ n L k (by omega)
        have hval2 : (n :: L)[(i + 1) % (n :: L).length]'(Nat.mod_lt _ (by simp)) = L[i]'hlt_i := by
          simp only [hmod_s, List.getElem_cons_succ]
        have hmod_sub : (i - 1 + 1) % L.length = i := by
          have : i - 1 + 1 = i := by omega
          rw [this, Nat.mod_eq_of_lt hlt_i]
        rw [hval1, hval2]
        have he := hedge (i - 1) hsub
        simpa [hmod_sub] using he

private def splitB0 : ℕ → ℕ × ℕ
  | 3 => (0, 2)
  | 4 => (1, 2)
  | 5 => (0, 3)
  | 6 => (0, 5)
  | 7 => (2, 4)
  | 8 => (3, 5)
  | 9 => (2, 3)
  | 10 => (5, 8)
  | 11 => (2, 9)
  | 12 => (3, 8)
  | 13 => (8, 10)
  | 14 => (4, 7)
  | 15 => (0, 6)
  | _ => (0, 0)

private def splitB1 : ℕ → ℕ × ℕ
  | 0 => (7, 14)
  | 1 => (9, 11)
  | 2 => (0, 15)
  | 3 => (1, 4)
  | 4 => (0, 1)
  | 5 => (5, 6)
  | 6 => (4, 19)
  | 7 => (4, 14)
  | 8 => (3, 9)
  | 9 => (1, 19)
  | 10 => (11, 17)
  | 11 => (3, 12)
  | 12 => (2, 7)
  | 13 => (10, 13)
  | 14 => (9, 24)
  | 15 => (19, 22)
  | _ => (0, 0)

private def splitB2 : ℕ → ℕ × ℕ
  | 0 => (9, 17)
  | 1 => (3, 24)
  | 2 => (11, 26)
  | 3 => (15, 18)
  | 4 => (9, 30)
  | 5 => (8, 13)
  | 6 => (5, 10)
  | 7 => (5, 21)
  | 8 => (1, 20)
  | 9 => (6, 21)
  | 10 => (2, 11)
  | 11 => (4, 23)
  | 12 => (0, 20)
  | 13 => (6, 41)
  | 14 => (20, 40)
  | 15 => (11, 34)
  | _ => (0, 0)

private def splitB3 : ℕ → ℕ × ℕ
  | 0 => (5, 38)
  | 1 => (14, 16)
  | 2 => (21, 39)
  | 3 => (6, 45)
  | 4 => (26, 34)
  | 5 => (24, 30)
  | 6 => (0, 18)
  | 7 => (1, 40)
  | 8 => (1, 25)
  | 9 => (21, 41)
  | 10 => (10, 29)
  | 11 => (3, 27)
  | 12 => (15, 35)
  | 13 => (4, 22)
  | 14 => (17, 32)
  | 15 => (2, 42)
  | _ => (0, 0)

private def splitB4 : ℕ → ℕ × ℕ
  | 0 => (7, 28)
  | 1 => (23, 43)
  | 2 => (30, 36)
  | 3 => (8, 37)
  | 4 => (13, 29)
  | 5 => (14, 23)
  | 6 => (40, 46)
  | 7 => (9, 32)
  | 8 => (6, 51)
  | 9 => (10, 58)
  | 10 => (19, 31)
  | 11 => (5, 39)
  | 12 => (16, 49)
  | 13 => (2, 28)
  | 14 => (0, 44)
  | 15 => (13, 37)
  | _ => (0, 0)

private def splitB5 : ℕ → ℕ × ℕ
  | 0 => (4, 43)
  | 1 => (21, 50)
  | 2 => (1, 56)
  | 3 => (38, 48)
  | 4 => (5, 48)
  | 5 => (14, 49)
  | 6 => (41, 57)
  | 7 => (11, 47)
  | 8 => (17, 62)
  | 9 => (6, 15)
  | 10 => (18, 54)
  | 11 => (1, 55)
  | 12 => (26, 52)
  | 13 => (38, 83)
  | 14 => (8, 67)
  | 15 => (0, 54)
  | _ => (0, 0)

private def splitB6 : ℕ → ℕ × ℕ
  | 0 => (41, 45)
  | 1 => (22, 31)
  | 2 => (29, 58)
  | 3 => (24, 53)
  | 4 => (10, 73)
  | 5 => (19, 25)
  | 6 => (2, 77)
  | 7 => (8, 94)
  | 8 => (17, 26)
  | 9 => (30, 53)
  | 10 => (20, 44)
  | 11 => (3, 59)
  | 12 => (24, 33)
  | 13 => (34, 47)
  | 14 => (46, 70)
  | 15 => (14, 69)
  | _ => (0, 0)

private def splitB7 : ℕ → ℕ × ℕ
  | 0 => (4, 61)
  | 1 => (42, 63)
  | 2 => (0, 78)
  | 3 => (58, 73)
  | 4 => (1, 82)
  | 5 => (27, 59)
  | 6 => (37, 67)
  | 7 => (20, 46)
  | 8 => (45, 51)
  | 9 => (25, 56)
  | 10 => (51, 72)
  | 11 => (59, 107)
  | 12 => (19, 74)
  | 13 => (43, 65)
  | 14 => (6, 72)
  | 15 => (56, 82)
  | _ => (0, 0)

private def splitB8 : ℕ → ℕ × ℕ
  | 0 => (15, 60)
  | 1 => (3, 33)
  | 2 => (49, 76)
  | 3 => (5, 75)
  | 4 => (11, 42)
  | 5 => (22, 97)
  | 6 => (28, 77)
  | 7 => (9, 71)
  | 8 => (32, 71)
  | 9 => (13, 79)
  | 10 => (18, 35)
  | 11 => (13, 68)
  | 12 => (14, 85)
  | 13 => (32, 62)
  | 14 => (31, 97)
  | 15 => (34, 52)
  | _ => (0, 0)

private def splitB9 : ℕ → ℕ × ℕ
  | 0 => (8, 12)
  | 1 => (94, 103)
  | 2 => (41, 96)
  | 3 => (69, 111)
  | 4 => (4, 80)
  | 5 => (10, 38)
  | 6 => (50, 81)
  | 7 => (1, 91)
  | 8 => (7, 64)
  | 9 => (12, 27)
  | 10 => (22, 61)
  | 11 => (40, 55)
  | 12 => (2, 102)
  | 13 => (29, 68)
  | 14 => (47, 87)
  | 15 => (39, 50)
  | _ => (0, 0)

private def splitB10 : ℕ → ℕ × ℕ
  | 0 => (28, 64)
  | 1 => (7, 16)
  | 2 => (6, 89)
  | 3 => (62, 88)
  | 4 => (43, 80)
  | 5 => (44, 78)
  | 6 => (17, 104)
  | 7 => (52, 92)
  | 8 => (23, 65)
  | 9 => (37, 118)
  | 10 => (29, 98)
  | 11 => (59, 117)
  | 12 => (31, 142)
  | 13 => (35, 60)
  | 14 => (54, 90)
  | 15 => (8, 103)
  | _ => (0, 0)

private def splitB11 : ℕ → ℕ × ℕ
  | 0 => (67, 94)
  | 1 => (23, 69)
  | 2 => (52, 143)
  | 3 => (21, 57)
  | 4 => (21, 81)
  | 5 => (47, 109)
  | 6 => (16, 76)
  | 7 => (83, 93)
  | 8 => (31, 74)
  | 9 => (9, 36)
  | 10 => (45, 96)
  | 11 => (4, 112)
  | 12 => (17, 88)
  | 13 => (0, 95)
  | 14 => (13, 139)
  | 15 => (55, 91)
  | _ => (0, 0)

private def splitB12 : ℕ → ℕ × ℕ
  | 0 => (48, 83)
  | 1 => (73, 115)
  | 2 => (25, 101)
  | 3 => (33, 108)
  | 4 => (20, 119)
  | 5 => (11, 87)
  | 6 => (18, 90)
  | 7 => (25, 121)
  | 8 => (70, 110)
  | 9 => (5, 131)
  | 10 => (37, 79)
  | 11 => (48, 84)
  | 12 => (54, 95)
  | 13 => (34, 109)
  | 14 => (26, 92)
  | 15 => (24, 108)
  | _ => (0, 0)

private def splitB13 : ℕ → ℕ × ℕ
  | 0 => (52, 167)
  | 1 => (53, 99)
  | 2 => (6, 126)
  | 3 => (41, 86)
  | 4 => (36, 66)
  | 5 => (38, 93)
  | 6 => (49, 85)
  | 7 => (49, 130)
  | 8 => (26, 104)
  | 9 => (97, 142)
  | 10 => (39, 75)
  | 11 => (0, 114)
  | 12 => (19, 101)
  | 13 => (14, 111)
  | 14 => (27, 153)
  | 15 => (4, 148)
  | _ => (0, 0)

private def splitB14 : ℕ → ℕ × ℕ
  | 0 => (74, 124)
  | 1 => (9, 135)
  | 2 => (10, 149)
  | 3 => (72, 122)
  | 4 => (14, 140)
  | 5 => (28, 134)
  | 6 => (24, 99)
  | 7 => (96, 146)
  | 8 => (32, 136)
  | 9 => (58, 115)
  | 10 => (51, 122)
  | 11 => (65, 125)
  | 12 => (1, 116)
  | 13 => (59, 123)
  | 14 => (7, 152)
  | 15 => (13, 137)
  | _ => (0, 0)

private def splitB15 : ℕ → ℕ × ℕ
  | 0 => (45, 120)
  | 1 => (41, 146)
  | 2 => (78, 114)
  | 3 => (3, 129)
  | 4 => (29, 157)
  | 5 => (60, 128)
  | 6 => (30, 105)
  | 7 => (62, 163)
  | 8 => (18, 138)
  | 9 => (5, 84)
  | 10 => (91, 151)
  | 11 => (44, 106)
  | 12 => (57, 86)
  | 13 => (68, 139)
  | 14 => (67, 118)
  | 15 => (15, 128)
  | _ => (0, 0)

private def splitB16 : ℕ → ℕ × ℕ
  | 0 => (16, 161)
  | 1 => (27, 117)
  | 2 => (63, 113)
  | 3 => (1, 151)
  | 4 => (46, 119)
  | 5 => (111, 147)
  | 6 => (31, 172)
  | 7 => (64, 152)
  | 8 => (11, 132)
  | 9 => (73, 100)
  | 10 => (77, 102)
  | 11 => (2, 63)
  | 12 => (29, 170)
  | 13 => (19, 124)
  | 14 => (21, 180)
  | 15 => (76, 130)
  | _ => (0, 0)

private def splitB17 : ℕ → ℕ × ℕ
  | 0 => (72, 126)
  | 1 => (0, 189)
  | 2 => (76, 182)
  | 3 => (55, 155)
  | 4 => (122, 227)
  | 5 => (61, 112)
  | 6 => (42, 113)
  | 7 => (69, 177)
  | 8 => (20, 106)
  | 9 => (142, 172)
  | 10 => (21, 179)
  | 11 => (10, 100)
  | 12 => (33, 129)
  | 13 => (108, 195)
  | 14 => (56, 127)
  | 15 => (42, 132)
  | _ => (0, 0)

private def splitB18 : ℕ → ℕ × ℕ
  | 0 => (3, 107)
  | 1 => (70, 200)
  | 2 => (8, 144)
  | 3 => (51, 234)
  | 4 => (41, 211)
  | 5 => (22, 133)
  | 6 => (47, 158)
  | 7 => (28, 160)
  | 8 => (71, 135)
  | 9 => (3, 243)
  | 10 => (82, 127)
  | _ => (0, 0)

private def splitEdge (n : ℕ) : ℕ × ℕ :=
  match n / 16 with
  | 0 => splitB0 (n % 16)
  | 1 => splitB1 (n % 16)
  | 2 => splitB2 (n % 16)
  | 3 => splitB3 (n % 16)
  | 4 => splitB4 (n % 16)
  | 5 => splitB5 (n % 16)
  | 6 => splitB6 (n % 16)
  | 7 => splitB7 (n % 16)
  | 8 => splitB8 (n % 16)
  | 9 => splitB9 (n % 16)
  | 10 => splitB10 (n % 16)
  | 11 => splitB11 (n % 16)
  | 12 => splitB12 (n % 16)
  | 13 => splitB13 (n % 16)
  | 14 => splitB14 (n % 16)
  | 15 => splitB15 (n % 16)
  | 16 => splitB16 (n % 16)
  | 17 => splitB17 (n % 16)
  | 18 => splitB18 (n % 16)
  | _ => (0, 0)

private def noRepeatFrom (a b : ℕ) (j : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    let p := splitEdge j
    if (p.1 == a) && (p.2 == b) then false
    else noRepeatFrom a b (j + 1) count

private lemma noRepeatFrom_sound (a b : ℕ) :
    ∀ (count j : ℕ), noRepeatFrom a b j count = true →
      ∀ k, j ≤ k → k < j + count → splitEdge k ≠ (a, b)
  | 0, j, _ => by intro k h1 h2; omega
  | count + 1, j, h => by
    unfold noRepeatFrom at h
    dsimp only at h
    by_cases heq : splitEdge j = (a, b)
    · simp [heq] at h
    · have hb : (((splitEdge j).1 == a) && ((splitEdge j).2 == b)) = false := by
        cases h1 : (splitEdge j).1 == a <;> cases h2 : (splitEdge j).2 == b <;> simp_all [Prod.ext_iff]
      rw [hb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      intro k hk1 hk2
      by_cases hkj : k = j
      · subst hkj; exact heq
      · exact noRepeatFrom_sound a b count (j + 1) h k (by omega) (by omega)

private def noRepeatChunked (a b lo hi : ℕ) : Bool :=
  let total := hi - lo
  let step := 40
  let c0 := min step total
  let c1 := min step (total - c0)
  let c2 := min step (total - c0 - c1)
  let c3 := min step (total - c0 - c1 - c2)
  let c4 := min step (total - c0 - c1 - c2 - c3)
  let c5 := min step (total - c0 - c1 - c2 - c3 - c4)
  let c6 := min step (total - c0 - c1 - c2 - c3 - c4 - c5)
  let c7 := total - c0 - c1 - c2 - c3 - c4 - c5 - c6
  noRepeatFrom a b lo c0 &&
  noRepeatFrom a b (lo + c0) c1 &&
  noRepeatFrom a b (lo + c0 + c1) c2 &&
  noRepeatFrom a b (lo + c0 + c1 + c2) c3 &&
  noRepeatFrom a b (lo + c0 + c1 + c2 + c3) c4 &&
  noRepeatFrom a b (lo + c0 + c1 + c2 + c3 + c4) c5 &&
  noRepeatFrom a b (lo + c0 + c1 + c2 + c3 + c4 + c5) c6 &&
  noRepeatFrom a b (lo + c0 + c1 + c2 + c3 + c4 + c5 + c6) c7

private lemma noRepeatChunked_sound (a b lo hi : ℕ) (h : noRepeatChunked a b lo hi = true) :
    ∀ k, lo ≤ k → k < hi → splitEdge k ≠ (a, b) := by
  unfold noRepeatChunked at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  intro k hk1 hk2
  by_cases b0 : k < lo + min 40 (hi - lo)
  · exact noRepeatFrom_sound a b _ _ h0 k hk1 b0
  · by_cases b1 : k < lo + min 40 (hi - lo) + min 40 (hi - lo - min 40 (hi - lo))
    · exact noRepeatFrom_sound a b _ _ h1 k (by omega) b1
    · by_cases b2 : k < lo + min 40 (hi - lo) + min 40 (hi - lo - min 40 (hi - lo)) + min 40 (hi - lo - min 40 (hi - lo) - min 40 (hi - lo - min 40 (hi - lo)))
      · exact noRepeatFrom_sound a b _ _ h2 k (by omega) b2
      · by_cases b3 : k < lo + min 40 (hi - lo) + min 40 (hi - lo - min 40 (hi - lo)) + min 40 (hi - lo - min 40 (hi - lo) - min 40 (hi - lo - min 40 (hi - lo))) + min 40 (hi - lo - min 40 (hi - lo) - min 40 (hi - lo - min 40 (hi - lo)) - min 40 (hi - lo - min 40 (hi - lo) - min 40 (hi - lo - min 40 (hi - lo))))
        · exact noRepeatFrom_sound a b _ _ h3 k (by omega) b3
        · set c0 := min 40 (hi - lo)
          set c1 := min 40 (hi - lo - c0)
          set c2 := min 40 (hi - lo - c0 - c1)
          set c3 := min 40 (hi - lo - c0 - c1 - c2)
          set c4 := min 40 (hi - lo - c0 - c1 - c2 - c3)
          set c5 := min 40 (hi - lo - c0 - c1 - c2 - c3 - c4)
          set c6 := min 40 (hi - lo - c0 - c1 - c2 - c3 - c4 - c5)
          by_cases b4 : k < lo + c0 + c1 + c2 + c3 + c4
          · exact noRepeatFrom_sound a b _ _ h4 k (by omega) b4
          · by_cases b5 : k < lo + c0 + c1 + c2 + c3 + c4 + c5
            · exact noRepeatFrom_sound a b _ _ h5 k (by omega) b5
            · by_cases b6 : k < lo + c0 + c1 + c2 + c3 + c4 + c5 + c6
              · exact noRepeatFrom_sound a b _ _ h6 k (by omega) b6
              · exact noRepeatFrom_sound a b _ _ h7 k (by omega) (by omega)

private def stepOK (n : ℕ) : Bool :=
  let (a, b) := splitEdge n
  let (pa, pb) := splitEdge b
  Nat.blt a b &&
  Nat.blt b n &&
  (Nat.ble b 2 || (a == pa) || (a == pb)) &&
  noRepeatChunked a b (max 3 (b + 1)) n &&
  edgeOK a n &&
  edgeOK b n

private lemma stepOK_sound (n : ℕ) (h : stepOK n = true) :
    let (a, b) := splitEdge n
    a < b ∧ b < n ∧
    (b ≤ 2 ∨ a = (splitEdge b).1 ∨ a = (splitEdge b).2) ∧
    (∀ k, max 3 (b + 1) ≤ k → k < n → splitEdge k ≠ (a, b)) ∧
    edgePrime a n ∧ edgePrime b n := by
  unfold stepOK at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hab, hbn⟩, hpar⟩, hnr⟩, hea⟩, heb⟩
  refine ⟨hab, hbn, ?_, noRepeatChunked_sound _ _ _ _ hnr, edgePrime_of_edgeOK hea, edgePrime_of_edgeOK heb⟩
  rcases hpar with (hb2 | ha1) | ha2
  · exact Or.inl hb2
  · exact Or.inr (Or.inl ha1)
  · exact Or.inr (Or.inr ha2)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => stepOK lo && checkRange (lo + 1) count

private lemma checkRange_sound :
    ∀ (count lo : ℕ), checkRange lo count = true →
      ∀ n, lo ≤ n → n < lo + count → stepOK n = true
  | 0, _, _ => by intro n h1 h2; omega
  | count + 1, lo, h => by
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    intro n h1 h2
    by_cases hnl : n = lo
    · subst hnl; exact h.1
    · exact checkRange_sound count (lo + 1) h.2 n (by omega) (by omega)

private lemma chk_0 : checkRange 3 50 = true := by decide
private lemma chk_1 : checkRange 53 50 = true := by decide
private lemma chk_2 : checkRange 103 50 = true := by decide
private lemma chk_3 : checkRange 153 50 = true := by decide
private lemma chk_4 : checkRange 203 50 = true := by decide
private lemma chk_5 : checkRange 253 46 = true := by decide

private lemma all_steps_ok (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 299) : stepOK n = true := by
  by_cases c0 : n < 53
  · exact checkRange_sound 50 3 chk_0 n h1 c0
  · by_cases c1 : n < 103
    · exact checkRange_sound 50 53 chk_1 n (by omega) c1
    · by_cases c2 : n < 153
      · exact checkRange_sound 50 103 chk_2 n (by omega) c2
      · by_cases c3 : n < 203
        · exact checkRange_sound 50 153 chk_3 n (by omega) c3
        · by_cases c4 : n < 253
          · exact checkRange_sound 50 203 chk_4 n (by omega) c4
          · exact checkRange_sound 46 253 chk_5 n (by omega) (by omega)

private def State (n : ℕ) : Prop :=
  ∃ L : List ℕ,
    GoodCycle n L ∧
    ∀ a b, a < b → b < n →
      (b ≤ 2 ∨ a = (splitEdge b).1 ∨ a = (splitEdge b).2) →
      (∀ j, max 3 (b + 1) ≤ j → j < n → splitEdge j ≠ (a, b)) →
      hasEdge L a b

private lemma base_state : State 3 := by
  refine ⟨[0, 1, 2], ?_, ?_⟩
  · refine ⟨rfl, by decide, by decide, ?_⟩
    intro i hi
    have hlen : [0, 1, 2].length = 3 := rfl
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact edgePrime_of_edgeOK (by change isPrimeFast 3 = true; decide)
    · exact edgePrime_of_edgeOK (by change isPrimeFast 11 = true; decide)
    · exact edgePrime_of_edgeOK (by change isPrimeFast 5 = true; decide)
  · intro a b hab hbn _ _
    have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩

private lemma step_state (n : ℕ) (h3 : 3 ≤ n) (hlt : n < 299) (hs : State n) : State (n + 1) := by
  rcases hs with ⟨L, hG, hE⟩
  have hok := stepOK_sound n (all_steps_ok n h3 hlt)
  dsimp only at hok
  set a := (splitEdge n).1
  set b := (splitEdge n).2
  rcases hok with ⟨hab, hbn, hpar, hnr, hea, heb⟩
  have hlen : L.length = n := hG.1
  have hLpos : 0 < L.length := by omega
  have hedge_ab : hasEdge L a b := hE a b hab hbn hpar hnr
  rcases hedge_ab with ⟨i, hi, hab_case⟩
  let s := (i + 1) % L.length
  let L' := L.rotate s
  have hL'len : L'.length = n := by simp [L', List.length_rotate, hlen]
  have hL'G : GoodCycle n L' := GoodCycle_rotate hG s
  have hhead_L' : ∀ {M : List ℕ} (hM : 0 < M.length), M.headD 0 = M[0]'hM := by
    intro M hM
    cases M with
    | nil => simp at hM
    | cons hd tl => rfl
  have hlast_L' : ∀ {M : List ℕ} (hM : 0 < M.length), M.getLastD 0 = M[M.length - 1]'(by omega) := by
    intro M hM
    have hne : M ≠ [] := List.ne_nil_of_length_pos hM
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some,
        List.getLast_eq_getElem]
  have hhead_eq : L'.headD 0 = L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos) := by
    rw [hhead_L' (by omega)]
    simp [L', s, List.getElem_rotate]
  have hlast_eq : L'.getLastD 0 = L[i]'hi := by
    rw [hlast_L' (by omega)]
    simp only [L', List.getElem_rotate, List.length_rotate, s]
    congr 1
    rw [Nat.add_mod_mod]
    have heq_idx : L.length - 1 + (i + 1) = L.length + i := by omega
    rw [heq_idx, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hG_new : GoodCycle (n + 1) (n :: L') := by
    apply GoodCycle_cons hL'G (by omega)
    · rw [hhead_eq]
      rcases hab_case with ⟨_, hy⟩ | ⟨_, hy⟩
      · rw [hy]; exact edgePrime_symm heb
      · rw [hy]; exact edgePrime_symm hea
    · rw [hlast_eq]
      rcases hab_case with ⟨hx, _⟩ | ⟨hx, _⟩
      · rw [hx]; exact hea
      · rw [hx]; exact heb
  have hget_last_new : (n :: L')[L'.length]'(by simp) = L'.getLastD 0 := by
    rw [hlast_L' (by omega)]
    have haux : ∀ (M : List ℕ) (hM : 0 < M.length),
        (n :: M)[M.length]'(by simp) = M[M.length - 1]'(by omega) := by
      intro M hM
      cases M with
      | nil => simp at hM
      | cons hd tl =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact List.getElem_cons_succ n (hd :: tl) tl.length (by simp)
    exact haux L' (by omega)
  have hget_next0_new : (n :: L')[(0 + 1) % (n :: L').length]'(Nat.mod_lt _ (by simp)) = L'.headD 0 := by
    have hmod1 : (0 + 1) % (n :: L').length = 1 := Nat.mod_eq_of_lt (by simp; omega)
    simp only [hmod1, List.getElem_cons_succ]
    rw [← hhead_L' (by omega)]
  have hget_nextlast_new : (n :: L')[(L'.length + 1) % (n :: L').length]'(Nat.mod_lt _ (by simp)) = n := by
    have hmod0 : (L'.length + 1) % (n :: L').length = 0 := by simp
    simp only [hmod0, List.getElem_cons_zero]
  refine ⟨n :: L', hG_new, ?_⟩
  intro p q hpq hqn hppar hpnr
  by_cases hq_eq : q = n
  · subst hq_eq
    have hp_ab : p = a ∨ p = b := by
      rcases hppar with hb2 | hp1 | hp2
      · omega
      · exact Or.inl hp1
      · exact Or.inr hp2
    rcases hab_case with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases hp_ab with rfl | rfl
      · refine ⟨L'.length, by simp, Or.inl ⟨?_, ?_⟩⟩
        · rw [hget_last_new, hlast_eq, hx]
        · rw [hget_nextlast_new]
      · refine ⟨0, by simp, Or.inr ⟨?_, ?_⟩⟩
        · simp
        · rw [hget_next0_new, hhead_eq, hy]
    · rcases hp_ab with rfl | rfl
      · refine ⟨0, by simp, Or.inr ⟨?_, ?_⟩⟩
        · simp
        · rw [hget_next0_new, hhead_eq, hy]
      · refine ⟨L'.length, by simp, Or.inl ⟨?_, ?_⟩⟩
        · rw [hget_last_new, hlast_eq, hx]
        · rw [hget_nextlast_new]
  · have hq_lt : q < n := by omega
    have hpnr_old : ∀ j, max 3 (q + 1) ≤ j → j < n → splitEdge j ≠ (p, q) :=
      fun j hj1 hj2 => hpnr j hj1 (by omega)
    have hpq_ne_ab : splitEdge n ≠ (p, q) := hpnr n (by omega) (by omega)
    rcases hE p q hpq hq_lt hppar hpnr_old with ⟨k, hk, hpq_case⟩
    have hki : k ≠ i := by
      intro heq
      subst heq
      apply hpq_ne_ab
      apply Prod.ext
      · rcases hab_case with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases hpq_case with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
          omega
      · rcases hab_case with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases hpq_case with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
          omega
    let m := (k + L.length - s) % L.length
    have hm_lt : m < L.length := Nat.mod_lt _ hLpos
    have hm_add_s : (m + s) % L.length = k := by
      simp only [m]
      rw [Nat.mod_add_mod]
      have hs_lt : s < L.length := Nat.mod_lt _ hLpos
      have heq_m : k + L.length - s + s = k + L.length := by omega
      rw [heq_m, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hm_ne_last : m ≠ L.length - 1 := by
      intro hlast_m
      apply hki
      rw [← hm_add_s, hlast_m]
      simp only [s]
      rw [Nat.add_mod_mod]
      have heq_idx : L.length - 1 + (i + 1) = L.length + i := by omega
      rw [heq_idx, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    have hm1_lt : m + 1 < L'.length := by omega
    have hval_m : L'[m]'(by omega) = L[k]'hk := by
      simp only [L', List.getElem_rotate]
      congr 1
    have hval_m1 : L'[m + 1]'hm1_lt = L[(k + 1) % L.length]'(Nat.mod_lt _ hLpos) := by
      simp only [L', List.getElem_rotate]
      congr 1
      have : m + 1 + s = (m + s) + 1 := by omega
      rw [this, ← Nat.mod_add_mod, hm_add_s]
    refine ⟨m + 1, by simp; omega, ?_⟩
    have hmod_m : (m + 1 + 1) % (n :: L').length = m + 2 :=
      Nat.mod_eq_of_lt (by rw [List.length_cons]; omega)
    have hget1 : (n :: L')[m + 1]'(by simp; omega) = L'[m]'(by omega) :=
      List.getElem_cons_succ n L' m (by simp; omega)
    have hget2 : (n :: L')[(m + 1 + 1) % (n :: L').length]'(Nat.mod_lt _ (by simp)) = L'[m + 1]'hm1_lt := by
      simp only [hmod_m, List.getElem_cons_succ]
    dsimp only
    rw [hget1, hget2, hval_m, hval_m1]
    exact hpq_case

private lemma state_all (n : ℕ) (h3 : 3 ≤ n) (hle : n ≤ 299) : State n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; exact base_state
    · exact step_state k (by omega) (by omega) (ih (by omega) (by omega))

private lemma exists_perm_of_goodCycle {n : ℕ} {L : List ℕ} (h : GoodCycle n L) (hn : 0 < n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) - 1).Prime := by
  rcases h with ⟨hlen, hnd, hlt, hedge⟩
  let f : Fin n → Fin n := fun i =>
    ⟨L[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hv : L[i.val]'(by omega) = L[j.val]'(by omega) := congrArg Fin.val hij
    have := (List.Nodup.getElem_inj_iff hnd).mp hv
    exact Fin.ext this
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
  have he := hedge i.val (by omega)
  simpa [edgePrime, f, Equiv.ofBijective_apply, hlen] using he

theorem OMA.solution : OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1.H1 := by
  intro n hle _ hgt hodd
  have hn_le : n ≤ 299 := by rcases hodd with ⟨k, rfl⟩; omega
  obtain ⟨L, hG, _⟩ := state_all n (by omega) hn_le
  exact exists_perm_of_goodCycle hG (by omega)
