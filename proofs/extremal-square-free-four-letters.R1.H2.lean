import OMAReductions.R_extremal_square_free_four_letters_R1

/-!
# `extremal-square-free-four-letters.R1.H2`: no short square-free word over four letters is extremal

We prove it for fewer than `105` letters (`short`); `H2` asks for fewer than `100`.

Let `w` be extremal: every insertion completes a square. Look at the gaps `0, …, 5` only.

* `left_end`: a square of half-length `l > B` completed by an insertion at a gap `b ≤ B` has no room
  on the left, so `w j = w (j + l)` on almost all of `[B, l)`. Two such runs overlap, and since `w` is
  square-free, the numbers `l - B` at least double from one insertion to the next. So if `k`
  insertions at these gaps need squares of half-length `≥ B + q`, then
  `2 ^ k * q + 2 * B ≤ |w| + 1`. (`B = 0`, `q = 1`, `k = 4` gives `|w| ≥ 15`.)
* `chk012`, `chk0102`: a finite search, evaluated by the kernel, shows that every square-free word
  with at least `13` letters has at least `5` insertions at the gaps `0, …, 5` that complete no square
  of half-length `≤ 7`, whatever comes later in the word. With `B = 5`, `q = 3` this gives
  `|w| ≥ 105`.
-/

namespace OMA_ExtremalSquareFree_R1_H2

open OMA.R_extremal_square_free_four_letters_R1 (sq_iff ins_get)

/-! ### The finite check

A word `w` of length `m` is coded by the number `∑ w i * 4 ^ i`, so that the kernel compares
factors with its fast arithmetic. -/

/-- In the word coded by `X` (length `n`), the factors of length `ℓ` at `a` and `a + ℓ` have a
visible mismatch. -/
def mis (X n a ℓ : ℕ) : Bool :=
  !(Nat.beq (X / 4 ^ a % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ) (X / 4 ^ (a + ℓ) % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ))

/-- No square of half-length `≤ k` that starts at `a` and contains position `b`. -/
def noSq (X n b a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (Nat.ble (a + 2 * (k + 1)) b || mis X n a (k + 1)) && noSq X n b a k

/-- The same for all starts `≤ a`. -/
def noSqs (X n b L : ℕ) : ℕ → Bool
  | 0 => noSq X n b 0 L
  | a + 1 => noSq X n b (a + 1) L && noSqs X n b L a

/-- Whatever follows the prefix coded by `W` (length `m`), inserting `c` at gap `b` completes no
square of half-length `≤ L`. -/
def sure (L W m b c : ℕ) : Bool :=
  Nat.ble b m && noSqs (W % 4 ^ b + 4 ^ b * (c + 4 * (W / 4 ^ b))) (m + 1) b L b

/-- The word coded by `W` (length `m`) ends with a square of half-length at most `k`. -/
def endsq (W m : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (Nat.ble (2 * (k + 1)) m &&
      Nat.beq (W / 4 ^ (m - 2 * (k + 1)) % 4 ^ (k + 1)) (W / 4 ^ (m - (k + 1)) % 4 ^ (k + 1))) ||
      endsq W m k

/-- Look for `k` pairs of `P` that are `sure`; continue with the others and the missing number. -/
def scan (L W m : ℕ) (K : List (ℕ × ℕ) → ℕ → Bool) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → Bool
  | [], rest, k => K rest k
  | p :: P, rest, k => bif sure L W m p.1 p.2 then
      (bif Nat.beq k 1 then true else scan L W m K P rest (k - 1))
    else scan L W m K P (p :: rest) k

/-- Every square-free continuation of the word coded by `W` gets `k` pairs of `P` that are
`sure`. -/
def chk (L : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, m, W, P, k => scan L W m (fun P' k' =>
      (endsq (W + 0 * 4 ^ m) (m + 1) 6 || chk L f (m + 1) (W + 0 * 4 ^ m) P' k') &&
      ((endsq (W + 1 * 4 ^ m) (m + 1) 6 || chk L f (m + 1) (W + 1 * 4 ^ m) P' k') &&
      ((endsq (W + 2 * 4 ^ m) (m + 1) 6 || chk L f (m + 1) (W + 2 * 4 ^ m) P' k') &&
      (endsq (W + 3 * 4 ^ m) (m + 1) 6 || chk L f (m + 1) (W + 3 * 4 ^ m) P' k')))) P [] k

/-! ### Digits in base 4 -/

/-- The `i`-th letter of the word coded by `W`. -/
def dig (W i : ℕ) : ℕ := W / 4 ^ i % 4

lemma dig_div (X a t : ℕ) : dig (X / 4 ^ a) t = dig X (a + t) := by
  simp only [dig, Nat.div_div_eq_div_mul, pow_add]

lemma dig_low (low h b j : ℕ) (hj : j < b) : dig (low + 4 ^ b * h) j = dig low j := by
  obtain ⟨k, rfl⟩ : ∃ k, b = j + (k + 1) := ⟨b - j - 1, by omega⟩
  simp only [dig]
  rw [show low + 4 ^ (j + (k + 1)) * h = low + 4 ^ j * (4 * (4 ^ k * h)) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

lemma dig_high (low h b j : ℕ) (hl : low < 4 ^ b) : dig (low + 4 ^ b * h) (b + j) = dig h j := by
  rw [← dig_div, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add]

lemma dig_mod (A p t : ℕ) (h : t < p) : dig (A % 4 ^ p) t = dig A t := by
  conv_rhs => rw [← Nat.mod_add_div A (4 ^ p)]
  rw [dig_low _ _ _ _ h]

lemma dig_mod' (A p t : ℕ) (h : p ≤ t) : dig (A % 4 ^ p) t = 0 := by
  have h1 : A % 4 ^ p < 4 ^ p := Nat.mod_lt _ (by positivity)
  have h2 : 4 ^ p ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) h
  simp [dig, Nat.div_eq_of_lt (lt_of_lt_of_le h1 h2)]

lemma mod_eq (A B : ℕ) : ∀ k, (∀ t, t < k → dig A t = dig B t) → A % 4 ^ k = B % 4 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.mod_one]
  | succ k ih =>
    intro h
    have h1 := ih (fun t ht => h t (by omega))
    have h2 := h k (by omega)
    simp only [dig] at h2
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]

lemma mis_spec (X n a ℓ : ℕ) (h : mis X n a ℓ = true) :
    ∃ t, t < ℓ ∧ a + ℓ + t < n ∧ dig X (a + t) ≠ dig X (a + ℓ + t) := by
  by_contra hno
  push Not at hno
  have : X / 4 ^ a % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ = X / 4 ^ (a + ℓ) % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ := by
    apply mod_eq
    intro t ht
    rcases Nat.lt_or_ge t (n - (a + ℓ)) with h1 | h1
    · rw [dig_mod _ _ _ h1, dig_mod _ _ _ h1, dig_div, dig_div]
      exact hno t ht (by omega)
    · rw [dig_mod' _ _ _ h1, dig_mod' _ _ _ h1]
  simp [mis, this] at h

lemma noSq_spec (X n b a : ℕ) : ∀ k, noSq X n b a k = true →
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → b < a + 2 * ℓ → mis X n a ℓ = true := by
  intro k
  induction k with
  | zero => intro _ ℓ h1 h2; omega
  | succ k ih =>
    intro h ℓ h1 h2 h3
    simp only [noSq, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.lt_or_ge ℓ (k + 1) with h4 | h4
    · exact ih h.2 ℓ h1 (by omega) h3
    · obtain rfl : ℓ = k + 1 := by omega
      rcases h.1 with h5 | h5
      · have := Nat.le_of_ble_eq_true h5
        omega
      · exact h5

lemma noSqs_spec (X n b L : ℕ) : ∀ a, noSqs X n b L a = true → ∀ a', a' ≤ a → noSq X n b a' L = true := by
  intro a
  induction a with
  | zero => intro h a' h1; obtain rfl : a' = 0 := by omega
            exact h
  | succ a ih =>
    intro h a' h1
    simp only [noSqs, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge a' (a + 1) with h4 | h4
    · exact ih h.2 a' (by omega)
    · obtain rfl : a' = a + 1 := by omega
      exact h.1

/-- `W` codes the first `m` letters of `w`. -/
def Code (w : List (Fin 4)) (m W : ℕ) : Prop :=
  m ≤ w.length ∧ W < 4 ^ m ∧ ∀ i, i < m → w[i]?.map Fin.val = some (dig W i)

lemma ins_dig (w : List (Fin 4)) (m W b : ℕ) (c : Fin 4) (hw : Code w m W) (hb : b ≤ m) (j : ℕ)
    (hj : j < m + 1) : (w.take b ++ c :: w.drop b)[j]?.map Fin.val =
      some (dig (W % 4 ^ b + 4 ^ b * (c.val + 4 * (W / 4 ^ b))) j) := by
  obtain ⟨h1, _, h3⟩ := hw
  rw [ins_get w b c (by omega)]
  have hlow : W % 4 ^ b < 4 ^ b := Nat.mod_lt _ (by positivity)
  split_ifs with h4 h5
  · rw [dig_low _ _ _ _ h4, dig_mod _ _ _ h4]
    exact h3 j (by omega)
  · subst h5
    have := dig_high (W % 4 ^ j) (c.val + 4 * (W / 4 ^ j)) j 0 hlow
    rw [add_zero] at this
    rw [this]
    have hc := c.isLt
    simp only [dig, pow_zero, Nat.div_one, Option.map_some]
    congr 1
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = b + (1 + i) := ⟨j - b - 1, by omega⟩
    rw [dig_high _ _ _ _ hlow, show b + (1 + i) - 1 = b + i by omega, h3 (b + i) (by omega),
      ← dig_div W b i, ← dig_div _ 1 i]
    have hc := c.isLt
    rw [show (c.val + 4 * (W / 4 ^ b)) / 4 ^ 1 = W / 4 ^ b by omega]

lemma sure_spec (w : List (Fin 4)) (L m W b : ℕ) (c : Fin 4) (hw : Code w m W)
    (h : sure L W m b c.val = true) (a ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ L) (h3 : a ≤ b)
    (h4 : b < a + 2 * ℓ)
    (hs : ∀ t, t < ℓ → (w.take b ++ c :: w.drop b)[a + t]? =
      (w.take b ++ c :: w.drop b)[a + ℓ + t]?) : False := by
  simp only [sure, Bool.and_eq_true] at h
  have hb := Nat.le_of_ble_eq_true h.1
  obtain ⟨t, ht, ht1, ht2⟩ := mis_spec _ _ _ _ (noSq_spec _ _ _ _ _ (noSqs_spec _ _ _ _ _ h.2 a h3) ℓ h1 h2 h4)
  have e1 := ins_dig w m W b c hw hb (a + t) (by omega)
  have e2 := ins_dig w m W b c hw hb (a + ℓ + t) (by omega)
  rw [hs t ht, e2] at e1
  exact ht2 (Option.some.inj e1).symm

lemma endsq_spec (w : List (Fin 4)) (m W : ℕ) (hw : Code w m W) : ∀ k, endsq W m k = true →
    ∃ i l, 1 ≤ l ∧ i + 2 * l ≤ w.length ∧ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]? := by
  intro k
  induction k with
  | zero => intro h; simp [endsq] at h
  | succ k ih =>
    intro h
    simp only [endsq, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · have h1 := Nat.le_of_ble_eq_true h1
      have h2 := Nat.eq_of_beq_eq_true h2
      refine ⟨m - 2 * (k + 1), k + 1, by omega, by have := hw.1; omega, fun j hj1 hj2 => ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t, j = m - 2 * (k + 1) + t := ⟨j - (m - 2 * (k + 1)), by omega⟩
      have e := congrArg (fun x => dig x t) h2
      simp only [dig_mod _ _ _ (show t < k + 1 by omega), dig_div] at e
      have e1 := hw.2.2 (m - 2 * (k + 1) + t) (by omega)
      have e2 := hw.2.2 (m - (k + 1) + t) (by omega)
      rw [e, ← e2] at e1
      rw [show m - 2 * (k + 1) + t + (k + 1) = m - (k + 1) + t by omega]
      exact Option.map_injective Fin.val_injective e1
    · exact ih h

lemma code_succ (w : List (Fin 4)) (m W : ℕ) (hw : Code w m W) (hm : m < w.length) :
    Code w (m + 1) (W + (w[m]).val * 4 ^ m) := by
  obtain ⟨_, h2, h3⟩ := hw
  have hc := (w[m]).isLt
  refine ⟨hm, ?_, fun i hi => ?_⟩
  · rw [pow_succ]; have : 0 < 4 ^ m := by positivity
    nlinarith
  · rw [mul_comm]
    rcases Nat.lt_or_ge i m with h | h
    · rw [dig_low _ _ _ _ h]; exact h3 i h
    · obtain rfl : i = m := by omega
      have := dig_high W (w[i]).val i 0 h2
      rw [add_zero] at this
      rw [this, List.getElem?_eq_getElem hm]
      simp only [dig, pow_zero, Nat.div_one, Option.map_some]
      congr 1
      omega

/-- The pair `p` is `sure` for some prefix of `w`. -/
def Good (L : ℕ) (w : List (Fin 4)) (p : ℕ × ℕ) : Prop :=
  ∃ m W, Code w m W ∧ sure L W m p.1 p.2 = true

lemma scan_spec (L : ℕ) (w : List (Fin 4)) (m W : ℕ) (hw : Code w m W)
    (K : List (ℕ × ℕ) → ℕ → Bool) : ∀ P rest k, 1 ≤ k → (P ++ rest).Nodup →
      scan L W m K P rest k = true →
      ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, p ∈ P ∧ Good L w p) ∧ (k ≤ S.card ∨
        ∃ P' k', K P' k' = true ∧ 1 ≤ k' ∧ k ≤ S.card + k' ∧ P'.Nodup ∧ (∀ p ∈ P', p ∈ P ++ rest) ∧
          ∀ p ∈ P', p ∉ S) := by
  intro P
  induction P with
  | nil =>
    intro rest k hk hnd h
    exact ⟨∅, by simp, Or.inr ⟨rest, k, h, hk, by simp, by simpa using hnd, by simp, by simp⟩⟩
  | cons p P ih =>
    intro rest k hk hnd h
    simp only [scan] at h
    have hnd' : p ∉ P ++ rest ∧ (P ++ rest).Nodup := by simpa using hnd
    cases hs : sure L W m p.1 p.2 with
    | false =>
      rw [hs, cond_false] at h
      obtain ⟨S, h1, h2⟩ := ih (p :: rest) k hk (List.nodup_middle.2 (by simpa using hnd)) h
      refine ⟨S, fun q hq => ⟨List.mem_cons_of_mem _ (h1 q hq).1, (h1 q hq).2⟩, ?_⟩
      rcases h2 with h2 | ⟨P', k', a1, a2, a3, a4, a5, a6⟩
      · exact Or.inl h2
      · refine Or.inr ⟨P', k', a1, a2, a3, a4, fun q hq => ?_, a6⟩
        have := a5 q hq
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
    | true =>
      rw [hs, cond_true] at h
      cases hk1 : Nat.beq k 1 with
      | true =>
        have := Nat.eq_of_beq_eq_true hk1
        exact ⟨{p}, by simpa using ⟨m, W, hw, hs⟩, Or.inl (by simp [this])⟩
      | false =>
        have hk2 := Nat.ne_of_beq_eq_false hk1
        rw [hk1, cond_false] at h
        obtain ⟨S, h1, h2⟩ := ih rest (k - 1) (by omega) hnd'.2 h
        have hpS : p ∉ S := fun hp => hnd'.1 (List.mem_append_left _ (h1 p hp).1)
        refine ⟨insert p S, fun q hq => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hq with rfl | hq
          · exact ⟨List.mem_cons_self, m, W, hw, hs⟩
          · exact ⟨List.mem_cons_of_mem _ (h1 q hq).1, (h1 q hq).2⟩
        · rw [Finset.card_insert_of_notMem hpS]
          rcases h2 with h2 | ⟨P', k', a1, a2, a3, a4, a5, a6⟩
          · exact Or.inl (by omega)
          · refine Or.inr ⟨P', k', a1, a2, by omega, a4, fun q hq => ?_, fun q hq hq' => ?_⟩
            · exact List.mem_cons_of_mem _ (a5 q hq)
            · rcases Finset.mem_insert.1 hq' with rfl | h9
              · exact hnd'.1 (a5 q hq)
              · exact a6 q hq h9

lemma chk_spec (L : ℕ) (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?) :
    ∀ f m W P k, 1 ≤ k → P.Nodup → Code w m W → chk L f m W P k = true →
      w.length < m + f ∨ ∃ S : Finset (ℕ × ℕ), k ≤ S.card ∧ ∀ p ∈ S, p ∈ P ∧ Good L w p := by
  intro f
  induction f with
  | zero => intro m W P k _ _ _ h; simp [chk] at h
  | succ f ih =>
    intro m W P k hk hnd hw h
    simp only [chk] at h
    obtain ⟨S, h1, h2⟩ := scan_spec L w m W hw _ P [] k hk (by simpa using hnd) h
    rcases h2 with h2 | ⟨P', k', a1, a2, a3, a4, a5, a6⟩
    · exact Or.inr ⟨S, h2, h1⟩
    rcases Nat.lt_or_ge m w.length with hm | hm
    swap
    · exact Or.inl (by omega)
    have hc := code_succ w m W hw hm
    have key : (endsq (W + (w[m]).val * 4 ^ m) (m + 1) 6 ||
        chk L f (m + 1) (W + (w[m]).val * 4 ^ m) P' k') = true := by
      simp only [Bool.and_eq_true] at a1
      generalize w[m] = c
      fin_cases c
      · exact a1.1
      · exact a1.2.1
      · exact a1.2.2.1
      · exact a1.2.2.2
    rcases Bool.or_eq_true_iff.1 key with h5 | h5
    · obtain ⟨i, l, b1, b2, b3⟩ := endsq_spec w _ _ hc 6 h5
      exact absurd b3 (hsq i l b1 b2)
    · rcases ih (m + 1) _ P' k' a2 a4 hc h5 with h6 | ⟨S', h6, h7⟩
      · exact Or.inl (by omega)
      · right
        refine ⟨S ∪ S', ?_, fun p hp => ?_⟩
        · rw [Finset.card_union_of_disjoint]
          · omega
          · exact Finset.disjoint_left.2 (fun p hp hp' => a6 p (h7 p hp').1 hp)
        · rcases Finset.mem_union.1 hp with hp | hp
          · exact h1 p hp
          · exact ⟨by simpa using a5 p (h7 p hp).1, (h7 p hp).2⟩

/-! ### Doubling at the left end -/

/-- A square of half-length `l > b` in the word with `c` inserted at gap `b`, read in `w`. -/
lemma exI (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (b : ℕ) (c : Fin 4) (hb : b ≤ w.length) (i l : ℕ) (hl : b < l) (hi : i + 2 * l ≤ w.length + 1)
    (h : ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?) :
    i ≤ b ∧ (∀ j, i ≤ j → j < b → w[j]? = w[j + l - 1]?) ∧
      (∀ j, b ≤ j → j + 1 < i + l → w[j]? = w[j + l]?) ∧ some c = w[b + l - 1]? := by
  have h' : ∀ j, i ≤ j → j < i + l → (if j < b then w[j]? else if j = b then some c else w[j - 1]?) =
      (if j + l < b then w[j + l]? else if j + l = b then some c else w[j + l - 1]?) := by
    intro j h1 h2
    have := h (j - i) (by omega)
    rwa [ins_get w b c hb, ins_get w b c hb, show i + (j - i) = j by omega,
      show i + l + (j - i) = j + l by omega] at this
  rcases Nat.lt_or_ge b i with h1 | h1
  · refine absurd (fun j hj1 hj2 => ?_) (hsq (i - 1) l (by omega) (by omega))
    have := h' (j + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show j + 1 - 1 = j by omega, show j + 1 + l - 1 = j + l by omega] at this
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    have := h' j hj1 (by omega)
    rwa [if_pos hj2, if_neg (by omega), if_neg (by omega)] at this
  · intro j hj1 hj2
    have := h' (j + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show j + 1 - 1 = j by omega, show j + 1 + l - 1 = j + l by omega] at this
  · have := h' b h1 (by omega)
    rwa [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)] at this

/-- Numbers `≥ B + q` whose distances to `B` at least double. -/
lemma dbl (B q : ℕ) (E : Finset ℕ) : (∀ x ∈ E, B + q ≤ x) →
    (∀ x ∈ E, ∀ y ∈ E, x < y → 2 * x ≤ y + B) →
    ∀ M, (∀ x ∈ E, x ≤ M) → E.Nonempty → 2 ^ E.card * q + 2 * B ≤ 2 * M := by
  induction E using Finset.induction_on_max with
  | empty => intro _ _ _ _ h; exact absurd h (by simp)
  | insert a s hs ih =>
    intro h1 h2 M hM _
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [Finset.card_insert_of_notMem ha]
    have hMa := hM a (Finset.mem_insert_self _ _)
    have h1a := h1 a (Finset.mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp; omega
    · obtain ⟨y, hy, hmax⟩ := s.exists_max_image id hne
      have h3 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
        (fun x hx z hz => h2 x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_of_mem hz))
        y hmax hne
      have h4 := h2 y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self _ _) (hs y hy)
      have : 2 ^ (s.card + 1) * q = 2 * (2 ^ s.card * q) := by ring
      omega

/-- If `|T|` insertions at the gaps `0, …, B` complete squares of half-length `≥ B + q`, then `w`
is exponentially long. -/
lemma left_end (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (B q : ℕ) (hq : 1 ≤ q) (T : Finset (ℕ × Fin 4)) (hne : T.Nonempty)
    (hT : ∀ p ∈ T, p.1 ≤ B ∧ p.1 ≤ w.length ∧ ∃ i l, B + q ≤ l ∧ i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?) :
    2 ^ T.card * q + 2 * B ≤ w.length + 1 := by
  classical
  have hT' : ∀ p ∈ T, ∃ i l, p.1 ≤ B ∧ B + q ≤ l ∧ i + 2 * l ≤ w.length + 1 ∧ i ≤ p.1 ∧
      (∀ j, i ≤ j → j < p.1 → w[j]? = w[j + l - 1]?) ∧
      (∀ j, p.1 ≤ j → j + 1 < i + l → w[j]? = w[j + l]?) ∧ some p.2 = w[p.1 + l - 1]? := by
    intro p hp
    obtain ⟨h1, h2, i, l, h3, h4, h5⟩ := hT p hp
    exact ⟨i, l, h1, h3, h4, exI w hsq p.1 p.2 h2 i l (by omega) h4 h5⟩
  choose! I F hF using hT'
  have hlt : ∀ x ∈ T, ∀ y ∈ T, F x = F y → ¬ x.1 < y.1 := by
    intro x hx y hy hxy hlt
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hF x hx
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hF y hy
    rw [← hxy] at b2 b3 b5 b6 b7
    rcases Nat.lt_or_ge (I y) y.1 with h | h
    · have e1 := b5 (y.1 - 1) (by omega) (by omega)
      have e2 := a6 (y.1 - 1) (by omega) (by omega)
      refine hsq (y.1 - 1 + F x - 1) 1 le_rfl (by omega) (fun j hj1 hj2 => ?_)
      obtain rfl : j = y.1 - 1 + F x - 1 := by omega
      rw [← e1, e2]
      congr 1
      omega
    · refine hsq (y.1 - 1) (F x) (by omega) (by omega) (fun j hj1 hj2 => ?_)
      rcases Nat.lt_or_ge j y.1 with h9 | h9
      · exact a6 j (by omega) (by omega)
      · exact b6 j h9 (by omega)
  have hinj : Set.InjOn F (T : Set (ℕ × Fin 4)) := by
    intro x hx y hy hxy
    have h1 : x.1 = y.1 := by
      have := hlt x hx y hy hxy
      have := hlt y hy x hx hxy.symm
      omega
    have e1 := (hF x hx).2.2.2.2.2.2
    have e2 := (hF y hy).2.2.2.2.2.2
    rw [← hxy, ← h1, ← e1] at e2
    exact Prod.ext h1 (Option.some.inj e2).symm
  have hsep : ∀ x ∈ T, ∀ y ∈ T, F x < F y → 2 * F x ≤ F y + B := by
    intro x hx y hy hxy
    by_contra hcon
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hF x hx
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hF y hy
    refine hsq (B + F x) (F y - F x) (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have e1 := a6 (j - F x) (by omega) (by omega)
    have e2 := b6 (j - F x) (by omega) (by omega)
    rw [show j - F x + F x = j by omega] at e1
    rw [show j - F x + F y = j + (F y - F x) by omega] at e2
    rw [← e1, e2]
  have := dbl B q (T.image F) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      exact (hF p hp).2.1) (by
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hy
      exact hsep p hp p' hp') ((w.length + 1) / 2) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      have := (hF p hp).2.2.1
      omega) (hne.image F)
  rw [Finset.card_image_of_injOn hinj] at this
  omega

/-- The pairs (gap, letter) with gap at most `5`. -/
def P5 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
  (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3),
  (5, 0), (5, 1), (5, 2), (5, 3)]

set_option maxRecDepth 100000 in
/-- Words that start with `0 1 2`. -/
lemma chk012 : chk 7 10 3 36 P5 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Words that start with `0 1 0 2`. -/
lemma chk0102 : chk 7 9 4 132 P5 5 = true := by decide +kernel

/-- Square-free words that start with `0 1 2` or `0 1 0 2` and have fewer than `105` letters. -/
lemma short_norm (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (hn : w.length < 105)
    (hex : ∀ b (c : Fin 4), b ≤ w.length → ∃ i l, 1 ≤ l ∧ i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?)
    (hst : (w[0]? = some 0 ∧ w[1]? = some 1) ∧
      (w[2]? = some 2 ∨ (w[2]? = some 0 ∧ w[3]? = some 2))) : False := by
  classical
  have h15 : 15 ≤ w.length := by
    have := left_end w hsq 0 1 le_rfl (({0} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin 4)))
      ⟨(0, 0), by simp⟩ (by
        rintro ⟨b, c⟩ hp
        obtain rfl : 0 = b := by simpa using hp
        obtain ⟨i, l, h1, h2, h3⟩ := hex 0 c (by omega)
        exact ⟨le_rfl, by omega, i, l, by omega, h2, h3⟩)
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hS : ∃ S : Finset (ℕ × ℕ), 5 ≤ S.card ∧ ∀ p ∈ S, p ∈ P5 ∧ Good 7 w p := by
    obtain ⟨⟨h0, h1⟩, h2 | ⟨h2, h3⟩⟩ := hst
    · have hc : Code w 3 36 := by
        refine ⟨by omega, by norm_num, fun i hi => ?_⟩
        interval_cases i
        · rw [h0]; rfl
        · rw [h1]; rfl
        · rw [h2]; rfl
      rcases chk_spec 7 w hsq 10 3 36 P5 5 (by norm_num) (by decide) hc chk012 with h | h
      · omega
      · exact h
    · have hc : Code w 4 132 := by
        refine ⟨by omega, by norm_num, fun i hi => ?_⟩
        interval_cases i
        · rw [h0]; rfl
        · rw [h1]; rfl
        · rw [h2]; rfl
        · rw [h3]; rfl
      rcases chk_spec 7 w hsq 9 4 132 P5 5 (by norm_num) (by decide) hc chk0102 with h | h
      · omega
      · exact h
  obtain ⟨S, hS1, hS2⟩ := hS
  have hP : ∀ p ∈ P5, p.1 ≤ 5 ∧ p.2 < 4 := by decide
  set T := (Finset.range 6 ×ˢ (Finset.univ : Finset (Fin 4))).filter
    (fun q => ((q.1, q.2.val) : ℕ × ℕ) ∈ S) with hTdef
  have hsub : S ⊆ T.image (fun q => (q.1, q.2.val)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hP p (hS2 p hp).1
    refine Finset.mem_image.2 ⟨(p.1, ⟨p.2, h2⟩), ?_, rfl⟩
    simp only [hTdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
    exact ⟨⟨by omega, trivial⟩, hp⟩
  have hTc : 5 ≤ T.card :=
    hS1.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have := left_end w hsq 5 3 (by norm_num) T (Finset.card_pos.1 (by omega)) (by
    rintro ⟨b, c⟩ hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    have hb : b < 6 := Finset.mem_range.1 (Finset.mem_product.1 hp1).1
    obtain ⟨m, W, hc, hs⟩ := (hS2 _ hp2).2
    obtain ⟨i, l, h1, h2, h3⟩ := hex b c (by omega)
    refine ⟨by simp only; omega, by simp only; omega, i, l, ?_, h2, h3⟩
    by_contra hl
    -- a short square meets the inserted letter, or it is a square of `w`
    rcases Nat.lt_or_ge b i with h4 | h4
    · refine hsq (i - 1) l h1 (by omega) (fun j hj1 hj2 => ?_)
      have := h3 (j + 1 - i) (by omega)
      rw [ins_get w b c (by omega), ins_get w b c (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
      rwa [show i + (j + 1 - i) - 1 = j by omega, show i + l + (j + 1 - i) - 1 = j + l by omega]
        at this
    rcases Nat.lt_or_ge b (i + 2 * l) with h5 | h5
    · exact sure_spec w 7 m W b c hc hs i l h1 (by omega) h4 h5 h3
    · refine hsq i l h1 (by omega) (fun j hj1 hj2 => ?_)
      have := h3 (j - i) (by omega)
      rw [ins_get w b c (by omega), ins_get w b c (by omega), if_pos (by omega),
        if_pos (by omega)] at this
      rwa [show i + (j - i) = j by omega, show i + l + (j - i) = j + l by omega] at this)
  have h2 : 2 ^ 5 ≤ 2 ^ T.card := Nat.pow_le_pow_right (by norm_num) hTc
  omega

/-- Renaming the letters so that a word starts with `0 1 2` or `0 1 0 2`. -/
lemma rename : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
    ∃ σ : Equiv.Perm (Fin 4), σ x = 0 ∧ σ y = 1 ∧ σ z = 2 := by decide

lemma short_all (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (hn : w.length < 105)
    (hex : ∀ b (c : Fin 4), b ≤ w.length → ∃ i l, 1 ≤ l ∧ i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?) :
    False := by
  classical
  have h15 : 15 ≤ w.length := by
    have := left_end w hsq 0 1 le_rfl (({0} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin 4)))
      ⟨(0, 0), by simp⟩ (by
        rintro ⟨b, c⟩ hp
        obtain rfl : 0 = b := by simpa using hp
        obtain ⟨i, l, h1, h2, h3⟩ := hex 0 c (by omega)
        exact ⟨le_rfl, by omega, i, l, by omega, h2, h3⟩)
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    omega
  have g : ∀ i (h : i < 4), w[i]? = some (w[i]'(by omega)) := fun i h =>
    List.getElem?_eq_getElem (by omega)
  have n1 : ∀ i (h : i < 3), w[i]'(by omega) ≠ w[i + 1]'(by omega) := by
    intro i h he
    refine hsq i 1 le_rfl (by omega) (fun j hj1 hj2 => ?_)
    obtain rfl : j = i := by omega
    rw [g j (by omega), g (j + 1) (by omega), he]
  -- the general step: rename by `σ`
  have key : ∀ σ : Equiv.Perm (Fin 4), ((σ w[0] = 0 ∧ σ w[1] = 1) ∧
      (σ w[2] = 2 ∨ (σ w[2] = 0 ∧ σ w[3] = 2))) → False := by
    intro σ hσ
    have hm : ∀ j : ℕ, (w.map σ)[j]? = w[j]?.map σ := fun j => List.getElem?_map
    refine short_norm (w.map σ) ?_ (by simpa using hn) ?_ ?_
    · intro i l h1 h2 h
      rw [List.length_map] at h2
      refine hsq i l h1 h2 (fun j hj1 hj2 => ?_)
      have := h j hj1 hj2
      rw [hm, hm] at this
      exact Option.map_injective σ.injective this
    · intro b c hb
      rw [List.length_map] at hb
      obtain ⟨i, l, h1, h2, h3⟩ := hex b (σ.symm c) hb
      refine ⟨i, l, h1, by simpa using h2, fun t ht => ?_⟩
      have e : (w.map σ).take b ++ c :: (w.map σ).drop b =
          (w.take b ++ σ.symm c :: w.drop b).map σ := by simp
      rw [e, List.getElem?_map, List.getElem?_map, h3 t ht]
    · simp only [hm, g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega),
        Option.map_some, Option.some.injEq]
      exact hσ
  by_cases h02 : w[0] = w[2]
  · have h13 : w[1] ≠ w[3] := by
      intro he
      refine hsq 0 2 (by omega) (by omega) (fun j hj1 hj2 => ?_)
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [g 0 (by omega), g 2 (by omega), h02]
      · rw [g 1 (by omega), g 3 (by omega), he]
    obtain ⟨σ, a1, a2, a3⟩ := rename w[0] w[1] w[3] (n1 0 (by omega))
      (h02 ▸ n1 2 (by omega)) h13
    exact key σ ⟨⟨a1, a2⟩, Or.inr ⟨h02 ▸ a1, a3⟩⟩
  · obtain ⟨σ, a1, a2, a3⟩ := rename w[0] w[1] w[2] (n1 0 (by omega)) h02 (n1 1 (by omega))
    exact key σ ⟨⟨a1, a2⟩, Or.inl a3⟩

open OMA.S_extremal_square_free_four_letters in
/-- No square-free word with fewer than `105` letters is extremal. -/
theorem short (w : List (Fin 4)) (hw : SquareFree w) (hn : w.length < 105) :
    ∃ u v : List (Fin 4), ∃ a : Fin 4, w = u ++ v ∧ SquareFree (u ++ a :: v) := by
  by_contra hcon
  have hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]? := by
    intro i l h1 h3 h
    refine hw i (Finset.mem_range.2 (by omega)) l (Finset.mem_Icc.2 ⟨h1, by omega⟩) h3 ?_
    rw [sq_iff]
    intro t ht
    have := h (i + t) (by omega) (by omega)
    rwa [show i + t + l = i + l + t by omega] at this
  refine short_all w hsq hn (fun b c hb => ?_)
  by_contra hno
  refine hcon ⟨w.take b, w.drop b, c, (List.take_append_drop _ _).symm, ?_⟩
  have hlen : (w.take b ++ c :: w.drop b).length = w.length + 1 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  intro i hi l hl hil heq
  rw [hlen] at hil
  exact hno ⟨i, l, (Finset.mem_Icc.1 hl).1, hil, (sq_iff _ _ _).1 heq⟩

end OMA_ExtremalSquareFree_R1_H2

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R1.H2 :=
  fun w hw hn => OMA_ExtremalSquareFree_R1_H2.short w hw (by omega)
