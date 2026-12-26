import OMAReductions.R_oeis_a354732_R1_H4_R1

/-
Proof of `oeis-a354732.R1.H4.R1.H1`: for `1 ≤ i ≤ 300`, `i < j`,
`(a i).Prime → (a j).Prime → a i < a j`.
Method:
1. Certify `terms 300 = seq300Rev` via 300-step `decide +kernel` certificate using structural
   `gcdAux` for `badPairs` (`max term = 317`).
2. Prove the global invariant `Good (terms k)` (`all > 0`, `Nodup`, `badPairs3 ≤ 1`) by induction,
   which guarantees `{m | ...}` is nonempty at every step via `Nat.exists_infinite_primes`.
3. For `j ≤ 300`, directly verify `a i < a j` over all prime pairs in `seq300Rev`.
4. For `300 < j`, `a j = next (terms (j - 1)) ∉ terms 300 = seq300Rev`, while every prime `p ≤ 317`
   belongs to `seq300Rev` (certified via `decide +kernel`), forcing `a i ≤ 317 < a j`.
-/

namespace OeisA354732R1H4R1H1Proof

open OMA.S_oeis_a354732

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

private def badPairs4 (x0 x1 x2 x3 : ℕ) : ℕ :=
  (if 1 < Nat.gcd x0 x1 then 1 else 0) +
  (if 1 < Nat.gcd x0 x2 then 1 else 0) +
  (if 1 < Nat.gcd x0 x3 then 1 else 0) +
  (if 1 < Nat.gcd x1 x2 then 1 else 0) +
  (if 1 < Nat.gcd x1 x3 then 1 else 0) +
  (if 1 < Nat.gcd x2 x3 then 1 else 0)

private def badPairs3 (x0 x1 x2 : ℕ) : ℕ :=
  (if 1 < Nat.gcd x0 x1 then 1 else 0) +
  (if 1 < Nat.gcd x0 x2 then 1 else 0) +
  (if 1 < Nat.gcd x1 x2 then 1 else 0)

private def badPairsFast (x0 x1 x2 x3 : ℕ) : ℕ :=
  (if 1 < gcdAux 19 x0 x1 then 1 else 0) +
  (if 1 < gcdAux 19 x0 x2 then 1 else 0) +
  (if 1 < gcdAux 19 x0 x3 then 1 else 0) +
  (if 1 < gcdAux 19 x1 x2 then 1 else 0) +
  (if 1 < gcdAux 19 x1 x3 then 1 else 0) +
  (if 1 < gcdAux 19 x2 x3 then 1 else 0)

private theorem badPairs_eq_badPairs4 (x0 x1 x2 x3 : ℕ) :
    badPairs [x0, x1, x2, x3] = badPairs4 x0 x1 x2 x3 := by
  unfold badPairs badPairs4
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_four, Fintype.sum_prod_type]
  simp [Fin.lt_def]
  omega

private theorem badPairsFast_eq {x0 x1 x2 x3 : ℕ}
    (h1 : x1 < 512) (h2 : x2 < 512) (h3 : x3 < 512) :
    badPairsFast x0 x1 x2 x3 = badPairs [x0, x1, x2, x3] := by
  rw [badPairs_eq_badPairs4]
  unfold badPairsFast badPairs4
  rw [gcdAux_eq_gcd 9 x0 x1 (by omega),
      gcdAux_eq_gcd 9 x0 x2 (by omega),
      gcdAux_eq_gcd 9 x0 x3 (by omega),
      gcdAux_eq_gcd 9 x1 x2 (by omega),
      gcdAux_eq_gcd 9 x1 x3 (by omega),
      gcdAux_eq_gcd 9 x2 x3 (by omega)]

private def hasDivSmall (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivSmall n (d + 1) f

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && !hasDivSmall n 2 20

private theorem hasDivSmall_false_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ fuel d, 2 ≤ d → hasDivSmall p d fuel = false := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    unfold hasDivSmall
    by_cases hgt : d * d > p
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have hndvd : ¬ d ∣ p := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · rw [hself] at hgt
          have : p * p > p := by nlinarith [hp.two_le]
          exact hgt this
      have hrem : (p % d == 0) = false := by
        simp [Nat.dvd_iff_mod_eq_zero.mpr.mt hndvd]
      simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega)

private theorem hasDivSmall_true_of_not_prime {n : ℕ} (hn2 : 2 ≤ n) (hnlt : n < 400)
    (hnp : ¬ n.Prime) : hasDivSmall n 2 20 = true := by
  have hmf : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmsq : n.minFac * n.minFac ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : n.minFac < 20 := by nlinarith
  have hm_ge : 2 ≤ n.minFac := hmf.two_le
  suffices ∀ fuel d, 2 ≤ d → d ≤ n.minFac → n.minFac < d + fuel →
      hasDivSmall n d fuel = true from this 20 2 (by decide) hm_ge (by omega)
  intro fuel
  induction fuel with
  | zero => intro d _ _ h; omega
  | succ f ih =>
    intro d hd hle hlt
    unfold hasDivSmall
    have hnotgt : ¬ d * d > n := by nlinarith
    simp only [hnotgt, ↓reduceIte]
    by_cases hdiv : n % d == 0
    · simp [hdiv]
    · simp only [hdiv, Bool.false_eq_true, ↓reduceIte]
      have hdne : d ≠ n.minFac := by
        intro heq
        subst heq
        have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmdvd
        simp [h0] at hdiv
      exact ih (d + 1) (by omega) (by omega) (by omega)

private theorem isPrimeFast_iff {n : ℕ} (hnlt : n < 400) :
    isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hn2, hnd⟩
    by_contra hnp
    have ht := hasDivSmall_true_of_not_prime hn2 hnlt hnp
    rw [hnd] at ht
    simp at ht
  · intro hp
    exact ⟨hp.two_le, hasDivSmall_false_of_prime hp 20 2 (by decide)⟩

private def checkSmallerBad (l : List ℕ) (x1 x2 x3 : ℕ) (useWin : Bool) : ℕ → Bool
  | 0 => true
  | f + 1 =>
    (if f == 0 then true
     else l.contains f || (useWin && (badPairsFast f x1 x2 x3 != 1))) &&
    checkSmallerBad l x1 x2 x3 useWin f

private theorem checkSmallerBad_sound (l : List ℕ) (x1 x2 x3 : ℕ) (useWin : Bool) :
    ∀ f : ℕ, checkSmallerBad l x1 x2 x3 useWin f = true →
      ∀ m, 0 < m → m < f → m ∈ l ∨ (useWin = true ∧ badPairsFast m x1 x2 x3 ≠ 1) := by
  intro f
  induction f with
  | zero => intro _ m _ hlt; omega
  | succ f ih =>
    intro hchk m hm0 hlt
    unfold checkSmallerBad at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hcur, hrest⟩ := hchk
    by_cases heq : m = f
    · subst heq
      have hne0 : (m == 0) = false := beq_false_of_ne (by omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        Bool.and_eq_true, bne_iff_ne, ne_eq] at hcur
      rcases hcur with hmem | ⟨hu, hbad⟩
      · exact Or.inl (List.contains_iff_mem.mp hmem)
      · exact Or.inr ⟨hu, hbad⟩
    · exact ih hrest m hm0 (by omega)

private def checkStep (l : List ℕ) (cv : ℕ) : Bool :=
  let useWin := decide (3 ≤ l.length)
  let x1 := l.getD 0 0
  let x2 := l.getD 1 0
  let x3 := l.getD 2 0
  decide (0 < cv) &&
  decide (x1 < 512) && decide (x2 < 512) && decide (x3 < 512) &&
  !l.contains cv &&
  (!useWin || (badPairsFast cv x1 x2 x3 == 1)) &&
  checkSmallerBad l x1 x2 x3 useWin cv

private theorem take_three_eq {l : List ℕ} (hl : 3 ≤ l.length) :
    l.take 3 = [l.getD 0 0, l.getD 1 0, l.getD 2 0] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hl ⊢

private theorem checkStep_sound {l : List ℕ} {cv : ℕ} (h : checkStep l cv = true) :
    next l = cv := by
  unfold checkStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hcv0, hx1⟩, hx2⟩, hx3⟩, hnotmem⟩, hwin⟩, hsmall⟩ := h
  have hcv_notmem : cv ∉ l := fun hm => by
    have := List.contains_iff_mem.mpr hm
    rw [hnotmem] at this; simp at this
  have hcv_mem : cv ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ (3 ≤ l.length → badPairs (m :: l.take 3) = 1)} := by
    refine ⟨hcv0, hcv_notmem, ?_⟩
    intro hl3
    have hd : decide (3 ≤ l.length) = true := decide_eq_true hl3
    simp only [hd, Bool.not_true, Bool.false_or, beq_iff_eq] at hwin
    rw [take_three_eq hl3, ← badPairsFast_eq hx1 hx2 hx3, hwin]
  have hge : ∀ m ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ (3 ≤ l.length → badPairs (m :: l.take 3) = 1)}, cv ≤ m := by
    intro m ⟨hm0, hmnm, hmbad⟩
    by_contra hlt
    rcases checkSmallerBad_sound l (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)
        (decide (3 ≤ l.length)) cv hsmall m hm0 (by omega) with hmem | ⟨hu, hbad⟩
    · exact hmnm hmem
    · have hl3 : 3 ≤ l.length := decide_eq_true_eq.mp hu
      have hb1 := hmbad hl3
      rw [take_three_eq hl3, ← badPairsFast_eq hx1 hx2 hx3] at hb1
      exact hbad hb1
  unfold next
  exact le_antisymm (Nat.sInf_le hcv_mem) (le_csInf ⟨cv, hcv_mem⟩ hge)

private def checkAllSteps : List ℕ → List ℕ → List ℕ → Bool
  | l, [], target => l == target
  | l, cv :: rest, target =>
    checkStep l cv && checkAllSteps (cv :: l) rest target

private theorem checkAllSteps_sound :
    ∀ (steps : List ℕ) (k : ℕ) (target : List ℕ),
      checkAllSteps (terms k) steps target = true →
      terms (k + steps.length) = target := by
  intro steps
  induction steps with
  | nil =>
    intro k target h
    unfold checkAllSteps at h
    simpa using beq_iff_eq.mp h
  | cons cv rest ih =>
    intro k target h
    unfold checkAllSteps at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hstep, hrest⟩ := h
    have hnext : next (terms k) = cv := checkStep_sound hstep
    have htk1 : terms (k + 1) = cv :: terms k := by
      simp [terms, hnext]
    rw [← htk1] at hrest
    have hres := ih (k + 1) target hrest
    simpa [List.length_cons, show k + 1 + rest.length = k + (rest.length + 1) by omega] using hres

private def seq300Fwd : List ℕ :=
  [1, 2, 3, 4, 5, 8, 7, 6, 11, 9, 13, 12, 17, 10, 19, 14, 23, 16, 15, 21, 29, 22, 20, 27, 31, 25, 18, 24, 37, 35, 26, 32, 33, 41, 28, 34, 39, 43, 38, 40, 47, 49, 30, 36, 53, 59, 42, 44, 61, 65, 45, 46, 67, 51, 50, 52, 71, 57, 56, 58, 55, 69, 62, 63, 73, 64, 68, 75, 77, 74, 76, 79, 81, 70, 80, 83, 87, 82, 86, 85, 89, 48, 54, 91, 95, 66, 72, 97, 101, 60, 78, 103, 107, 84, 88, 109, 113, 90, 92, 119, 121, 94, 96, 115, 127, 93, 99, 98, 125, 104, 111, 106, 131, 100, 117, 110, 133, 116, 123, 118, 137, 105, 122, 124, 139, 129, 112, 128, 143, 135, 134, 136, 149, 141, 130, 140, 151, 153, 142, 146, 145, 147, 148, 152, 155, 157, 102, 108, 161, 163, 114, 120, 167, 169, 126, 132, 173, 179, 138, 144, 175, 181, 156, 158, 185, 187, 162, 159, 191, 193, 150, 154, 197, 199, 160, 164, 171, 203, 165, 166, 172, 211, 177, 170, 176, 217, 183, 178, 184, 205, 189, 188, 194, 209, 195, 196, 201, 223, 182, 190, 207, 227, 200, 202, 213, 221, 206, 212, 215, 219, 208, 214, 229, 225, 218, 224, 233, 235, 168, 174, 239, 241, 180, 186, 247, 251, 192, 198, 245, 257, 204, 216, 253, 259, 226, 228, 263, 265, 222, 231, 269, 271, 210, 220, 277, 281, 230, 232, 237, 283, 236, 238, 243, 275, 244, 248, 249, 287, 242, 250, 261, 289, 254, 256, 267, 293, 255, 262, 266, 299, 279, 268, 272, 295, 273, 274, 278, 305, 291, 284, 286, 301, 285, 292, 296, 307, 297, 260, 280, 311, 303, 290, 298, 313, 309, 302, 304, 317, 315, 314]

private def seq300Rev : List ℕ :=
  [314, 315, 317, 304, 302, 309, 313, 298, 290, 303, 311, 280, 260, 297, 307, 296, 292, 285, 301, 286, 284, 291, 305, 278, 274, 273, 295, 272, 268, 279, 299, 266, 262, 255, 293, 267, 256, 254, 289, 261, 250, 242, 287, 249, 248, 244, 275, 243, 238, 236, 283, 237, 232, 230, 281, 277, 220, 210, 271, 269, 231, 222, 265, 263, 228, 226, 259, 253, 216, 204, 257, 245, 198, 192, 251, 247, 186, 180, 241, 239, 174, 168, 235, 233, 224, 218, 225, 229, 214, 208, 219, 215, 212, 206, 221, 213, 202, 200, 227, 207, 190, 182, 223, 201, 196, 195, 209, 194, 188, 189, 205, 184, 178, 183, 217, 176, 170, 177, 211, 172, 166, 165, 203, 171, 164, 160, 199, 197, 154, 150, 193, 191, 159, 162, 187, 185, 158, 156, 181, 175, 144, 138, 179, 173, 132, 126, 169, 167, 120, 114, 163, 161, 108, 102, 157, 155, 152, 148, 147, 145, 146, 142, 153, 151, 140, 130, 141, 149, 136, 134, 135, 143, 128, 112, 129, 139, 124, 122, 105, 137, 118, 123, 116, 133, 110, 117, 100, 131, 106, 111, 104, 125, 98, 99, 93, 127, 115, 96, 94, 121, 119, 92, 90, 113, 109, 88, 84, 107, 103, 78, 60, 101, 97, 72, 66, 95, 91, 54, 48, 89, 85, 86, 82, 87, 83, 80, 70, 81, 79, 76, 74, 77, 75, 68, 64, 73, 63, 62, 69, 55, 58, 56, 57, 71, 52, 50, 51, 67, 46, 45, 65, 61, 44, 42, 59, 53, 36, 30, 49, 47, 40, 38, 43, 39, 34, 28, 41, 33, 32, 26, 35, 37, 24, 18, 25, 31, 27, 20, 22, 29, 21, 15, 16, 23, 14, 19, 10, 17, 12, 13, 9, 11, 6, 7, 8, 5, 4, 3, 2, 1]

private theorem checkAllSteps_true : checkAllSteps [] seq300Fwd seq300Rev = true := by
  decide +kernel

private theorem terms_300_eq : terms 300 = seq300Rev := by
  have hlen : seq300Fwd.length = 300 := by decide +kernel
  have h := checkAllSteps_sound seq300Fwd 0 seq300Rev (by simpa [terms] using checkAllSteps_true)
  simpa [hlen] using h

private theorem terms_length : ∀ k : ℕ, (terms k).length = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem terms_getD_add :
    ∀ (d k : ℕ), (terms (k + d)).getD d 0 = a k := by
  intro d
  induction d with
  | zero =>
    intro k
    unfold a
    cases h : terms k with
    | nil => rfl
    | cons x xs => rfl
  | succ d ih =>
    intro k
    have h1 : terms (k + (d + 1)) = next (terms (k + d)) :: terms (k + d) := rfl
    rw [h1, List.getD_cons_succ]
    exact ih k

private theorem a_eq_seq300 {n : ℕ} (hn1 : 1 ≤ n) (hn300 : n ≤ 300) :
    a n = seq300Rev.getD (300 - n) 0 := by
  have h := terms_getD_add (300 - n) n
  rw [show n + (300 - n) = 300 by omega, terms_300_eq] at h
  exact h.symm

private def Good (l : List ℕ) : Prop :=
  (∀ x ∈ l, 0 < x) ∧ l.Nodup ∧
  (∀ x y z rest, l = x :: y :: z :: rest → badPairs3 x y z ≤ 1)

private theorem mem_le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a as ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · simp
    · have := ih x hmem; simp; omega

private theorem coprime_of_prime_gt {p x : ℕ} (hp : p.Prime) (hx0 : 0 < x) (hgt : x < p) :
    Nat.gcd p x = 1 := by
  have hnd : ¬ p ∣ x := fun hd => by have := Nat.le_of_dvd hx0 hd; omega
  exact hp.coprime_iff_not_dvd.mpr hnd

private theorem next_set_nonempty {l : List ℕ} (hg : Good l) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ (3 ≤ l.length → badPairs (m :: l.take 3) = 1)}.Nonempty := by
  obtain ⟨hpos, hnd, hbp3⟩ := hg
  cases l with
  | nil => exact ⟨1, by decide, by simp, by simp⟩
  | cons x l1 =>
    cases l1 with
    | nil =>
      refine ⟨x + 1, by omega, ?_, by simp⟩
      simp
    | cons y l2 =>
      cases l2 with
      | nil =>
        refine ⟨x + y + 1, by omega, ?_, by simp⟩
        simp; omega
      | cons z rest =>
        set L := x :: y :: z :: rest
        have hx0 : 0 < x := hpos x (by simp [L])
        have hy0 : 0 < y := hpos y (by simp [L])
        have hz0 : 0 < z := hpos z (by simp [L])
        have hbp_le : badPairs3 x y z ≤ 1 := hbp3 x y z rest rfl
        obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (L.sum + x + y + z + 2)
        have hpx : Nat.gcd p x = 1 := coprime_of_prime_gt hp hx0 (by omega)
        have hpy : Nat.gcd p y = 1 := coprime_of_prime_gt hp hy0 (by omega)
        have hpz : Nat.gcd p z = 1 := coprime_of_prime_gt hp hz0 (by omega)
        by_cases hbp1 : badPairs3 x y z = 1
        · refine ⟨p, hp.pos, ?_, ?_⟩
          · intro hmem
            have := mem_le_sum L p hmem
            omega
          · intro _
            change badPairs [p, x, y, z] = 1
            rw [badPairs_eq_badPairs4]
            unfold badPairs4
            simp only [hpx, hpy, hpz, lt_self_iff_false, ↓reduceIte, zero_add]
            unfold badPairs3 at hbp1
            omega
        · have hbp0 : badPairs3 x y z = 0 := by omega
          unfold badPairs3 at hbp0
          have hgxy : Nat.gcd x y = 1 := by
            have h1 : ¬ 1 < Nat.gcd x y := by by_contra h; simp [h] at hbp0
            have hposg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx0
            omega
          have hgxz : Nat.gcd x z = 1 := by
            have h1 : ¬ 1 < Nat.gcd x z := by by_contra h; simp [h] at hbp0
            have hposg : 0 < Nat.gcd x z := Nat.gcd_pos_of_pos_left z hx0
            omega
          have hgyz : Nat.gcd y z = 1 := by
            have h1 : ¬ 1 < Nat.gcd y z := by by_contra h; simp [h] at hbp0
            have hposg : 0 < Nat.gcd y z := Nat.gcd_pos_of_pos_left z hy0
            omega
          have hxy_ne : x ≠ y := by
            have := List.nodup_cons.mp hnd
            exact fun h => this.1 (by simp [h])
          by_cases hx2 : 2 ≤ x
          · set r := x.minFac
            have hrp : r.Prime := Nat.minFac_prime (by omega)
            have hrx : r ∣ x := Nat.minFac_dvd x
            have hry : ¬ r ∣ y := fun h => by
              have hd := Nat.dvd_gcd hrx h
              rw [hgxy] at hd
              have := Nat.le_of_dvd (by decide) hd
              have := hrp.two_le; omega
            have hrz : ¬ r ∣ z := fun h => by
              have hd := Nat.dvd_gcd hrx h
              rw [hgxz] at hd
              have := Nat.le_of_dvd (by decide) hd
              have := hrp.two_le; omega
            refine ⟨r * p, Nat.mul_pos hrp.pos hp.pos, ?_, ?_⟩
            · intro hmem
              have h1 := mem_le_sum L (r * p) hmem
              have h2 : p ≤ r * p := Nat.le_mul_of_pos_left p hrp.pos
              omega
            · intro _
              change badPairs [r * p, x, y, z] = 1
              rw [badPairs_eq_badPairs4]
              unfold badPairs4
              have h1 : 1 < Nat.gcd (r * p) x := by
                have hd : r ∣ Nat.gcd (r * p) x := Nat.dvd_gcd (dvd_mul_right r p) hrx
                have hposg : 0 < Nat.gcd (r * p) x := Nat.gcd_pos_of_pos_right _ hx0
                have hle := Nat.le_of_dvd hposg hd
                have := hrp.two_le; omega
              have h2 : Nat.gcd (r * p) y = 1 :=
                (hrp.coprime_iff_not_dvd.mpr hry).mul_left hpy
              have h3 : Nat.gcd (r * p) z = 1 :=
                (hrp.coprime_iff_not_dvd.mpr hrz).mul_left hpz
              rw [h2, h3, hgxy, hgxz, hgyz]
              simp [h1]
          · have hy2 : 2 ≤ y := by omega
            set r := y.minFac
            have hrp : r.Prime := Nat.minFac_prime (by omega)
            have hry : r ∣ y := Nat.minFac_dvd y
            have hrx : ¬ r ∣ x := fun h => by
              have hd := Nat.dvd_gcd h hry
              rw [hgxy] at hd
              have := Nat.le_of_dvd (by decide) hd
              have := hrp.two_le; omega
            have hrz : ¬ r ∣ z := fun h => by
              have hd := Nat.dvd_gcd hry h
              rw [hgyz] at hd
              have := Nat.le_of_dvd (by decide) hd
              have := hrp.two_le; omega
            refine ⟨r * p, Nat.mul_pos hrp.pos hp.pos, ?_, ?_⟩
            · intro hmem
              have h1 := mem_le_sum L (r * p) hmem
              have h2 : p ≤ r * p := Nat.le_mul_of_pos_left p hrp.pos
              omega
            · intro _
              change badPairs [r * p, x, y, z] = 1
              rw [badPairs_eq_badPairs4]
              unfold badPairs4
              have h1 : Nat.gcd (r * p) x = 1 :=
                (hrp.coprime_iff_not_dvd.mpr hrx).mul_left hpx
              have h2 : 1 < Nat.gcd (r * p) y := by
                have hd : r ∣ Nat.gcd (r * p) y := Nat.dvd_gcd (dvd_mul_right r p) hry
                have hposg : 0 < Nat.gcd (r * p) y := Nat.gcd_pos_of_pos_right _ hy0
                have hle := Nat.le_of_dvd hposg hd
                have := hrp.two_le; omega
              have h3 : Nat.gcd (r * p) z = 1 :=
                (hrp.coprime_iff_not_dvd.mpr hrz).mul_left hpz
              rw [h1, h3, hgxy, hgxz, hgyz]
              simp [h2]

private theorem terms_good : ∀ k : ℕ, Good (terms k) := by
  intro k
  induction k with
  | zero => exact ⟨by simp [terms], by simp [terms], by simp [terms]⟩
  | succ k ih =>
    have hne := next_set_nonempty ih
    have hmem := Nat.sInf_mem hne
    obtain ⟨hm0, hmnm, hmbad⟩ := hmem
    change Good (next (terms k) :: terms k)
    refine ⟨?_, List.nodup_cons.mpr ⟨hmnm, ih.2.1⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hm0
      · exact ih.1 x htail
    · intro u v w rest heq
      have htail : terms k = v :: w :: rest := by
        injection heq with h1 h2
      have hu : u = next (terms k) := by
        injection heq with h1 _
        exact h1.symm
      subst hu
      cases rest with
      | nil =>
        have hk2 : k = 2 := by
          have := terms_length k
          rw [htail] at this; simp at this; exact this.symm
        subst hk2
        have h1 : terms 1 = [1] := by
          change next [] :: [] = [1]
          rw [checkStep_sound (by decide : checkStep [] 1 = true)]
        have h2 : terms 2 = [2, 1] := by
          change next (terms 1) :: terms 1 = [2, 1]
          rw [h1, checkStep_sound (by decide : checkStep [1] 2 = true)]
        have h3 : next (terms 2) = 3 := by
          rw [h2]; exact checkStep_sound (by decide : checkStep [2, 1] 3 = true)
        rw [h2] at htail
        injection htail with hv1 htail2
        injection htail2 with hw1 _
        rw [h3, ← hv1, ← hw1]
        decide
      | cons z rest' =>
        have hl3 : 3 ≤ (terms k).length := by rw [htail]; simp
        have hb1 : badPairs (next (terms k) :: (terms k).take 3) = 1 := hmbad hl3
        have htake : (terms k).take 3 = [v, w, z] := by rw [htail]; rfl
        rw [htake, badPairs_eq_badPairs4] at hb1
        unfold badPairs4 at hb1
        unfold badPairs3
        omega

private theorem terms_subset_add : ∀ (d k : ℕ) (x : ℕ), x ∈ terms k → x ∈ terms (k + d) := by
  intro d
  induction d with
  | zero => intro k x hx; exact hx
  | succ d ih =>
    intro k x hx
    change x ∈ next (terms (k + d)) :: terms (k + d)
    exact List.mem_cons_of_mem _ (ih k x hx)

private theorem a_not_mem_terms300 {j : ℕ} (hj : 300 < j) : a j ∉ seq300Rev := by
  rw [← terms_300_eq]
  have hne := next_set_nonempty (terms_good (j - 1))
  have hmem := Nat.sInf_mem hne
  have haj : a j = next (terms (j - 1)) := by
    have hj1 : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj1]
    rfl
  rw [haj]
  intro hm300
  have hsub := terms_subset_add (j - 1 - 300) 300 (next (terms (j - 1))) hm300
  rw [show 300 + (j - 1 - 300) = j - 1 by omega] at hsub
  exact hmem.2.1 hsub

private def checkOrder : Bool :=
  (List.range 300).all fun idxI =>
    let ai := seq300Rev.getD idxI 0
    if !isPrimeFast ai then true
    else (List.range 300).all fun idxJ =>
      if !(idxJ < idxI) then true
      else
        let aj := seq300Rev.getD idxJ 0
        if !isPrimeFast aj then true
        else ai < aj

private def checkAllLe317 : Bool :=
  seq300Rev.all fun x => x ≤ 317

private def checkAllPrimesPresent : Bool :=
  (List.range 318).all fun p =>
    !isPrimeFast p || seq300Rev.contains p

private theorem checkOrder_true : checkOrder = true := by
  decide +kernel

private theorem checkAllLe317_true : checkAllLe317 = true := by
  decide +kernel

private theorem checkAllPrimesPresent_true : checkAllPrimesPresent = true := by
  decide +kernel

end OeisA354732R1H4R1H1Proof

theorem OMA.solution : OMA.R_oeis_a354732_R1_H4_R1.H1 := by
  intro i j hi300 hi1 hij hip hjp
  have hlen : OeisA354732R1H4R1H1Proof.seq300Rev.length = 300 := by decide +kernel
  rw [OeisA354732R1H4R1H1Proof.a_eq_seq300 hi1 hi300] at hip ⊢
  have hi_le317 : OeisA354732R1H4R1H1Proof.seq300Rev.getD (300 - i) 0 ≤ 317 := by
    have hmem : OeisA354732R1H4R1H1Proof.seq300Rev.getD (300 - i) 0 ∈
        OeisA354732R1H4R1H1Proof.seq300Rev := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem (by omega)
    exact decide_eq_true_eq.mp (List.all_eq_true.mp OeisA354732R1H4R1H1Proof.checkAllLe317_true _ hmem)
  by_cases hj300 : j ≤ 300
  · rw [OeisA354732R1H4R1H1Proof.a_eq_seq300 (by omega) hj300] at hjp ⊢
    have hj_le317 : OeisA354732R1H4R1H1Proof.seq300Rev.getD (300 - j) 0 ≤ 317 := by
      have hmem : OeisA354732R1H4R1H1Proof.seq300Rev.getD (300 - j) 0 ∈
          OeisA354732R1H4R1H1Proof.seq300Rev := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem (by omega)
      exact decide_eq_true_eq.mp (List.all_eq_true.mp OeisA354732R1H4R1H1Proof.checkAllLe317_true _ hmem)
    have hip_b : OeisA354732R1H4R1H1Proof.isPrimeFast
        (OeisA354732R1H4R1H1Proof.seq300Rev.getD (300 - i) 0) = true :=
      (OeisA354732R1H4R1H1Proof.isPrimeFast_iff (by omega)).mpr hip
    have hjp_b : OeisA354732R1H4R1H1Proof.isPrimeFast
        (OeisA354732R1H4R1H1Proof.seq300Rev.getD (300 - j) 0) = true :=
      (OeisA354732R1H4R1H1Proof.isPrimeFast_iff (by omega)).mpr hjp
    have h1 := List.all_eq_true.mp OeisA354732R1H4R1H1Proof.checkOrder_true (300 - i)
      (List.mem_range.mpr (by omega))
    simp only [hip_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 (300 - j) (List.mem_range.mpr (by omega))
    have hidxlt : 300 - j < 300 - i := by omega
    simp only [hidxlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hjp_b,
      decide_eq_true_eq] at h2
    exact h2
  · have hnotmem : OMA.S_oeis_a354732.a j ∉ OeisA354732R1H4R1H1Proof.seq300Rev :=
      OeisA354732R1H4R1H1Proof.a_not_mem_terms300 (by omega)
    by_contra hnotlt
    have haj_le317 : OMA.S_oeis_a354732.a j ≤ 317 := by omega
    have hjp_b : OeisA354732R1H4R1H1Proof.isPrimeFast (OMA.S_oeis_a354732.a j) = true :=
      (OeisA354732R1H4R1H1Proof.isPrimeFast_iff (by omega)).mpr hjp
    have hpres := List.all_eq_true.mp OeisA354732R1H4R1H1Proof.checkAllPrimesPresent_true
      (OMA.S_oeis_a354732.a j) (List.mem_range.mpr (by omega))
    simp only [hjp_b, Bool.not_true, Bool.false_or] at hpres
    exact hnotmem (List.contains_iff_mem.mp hpres)
