import OMAStatements.S_pure_dejean_words_all

-- Proof of OMA.S_pure_dejean_words_all.main (Pure Dejean words for all n >= 5)
-- Architecture:
--   Section 1: Pansiot queue decoder and Purity Reduction (Proposition 3.2, all n >= 5)
--   Section 2: Carpi uniform morphism f_n (all n >= 27, computation-free Stab_n elimination & Prop 8.2)
--   Section 3A: Case n >= 33 via Carpi paper-folding word alpha (100% analytic)
--   Section 3B: Case 27 <= n <= 32 via Currie-Mol-Rampersad 3-uniform morphism g on Fin 4
--   Section 4: Cases 5 <= n <= 26 via 22 pure convenient binary morphisms + packed-Nat verifier

namespace PureDejean

open OMA.S_pure_dejean_words_all

/-! ### Section 1: Pansiot Queue Decoder and Purity Reduction -/

section Pansiot

def stepPerm0 (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    ⟨if i.val + 1 < n - 1 then i.val + 1
     else if i.val = n - 2 then 0
     else i.val, by split_ifs <;> omega⟩
  invFun i :=
    ⟨if i.val = 0 then n - 2
     else if i.val < n - 1 then i.val - 1
     else i.val, by split_ifs <;> omega⟩
  left_inv := by
    intro ⟨i, hi⟩
    ext
    dsimp only
    by_cases h1 : i + 1 < n - 1
    · simp [h1]
    · by_cases h2 : i = n - 2
      · simp [h2]; omega
      · simp [h1, h2]; split_ifs <;> omega
  right_inv := by
    intro ⟨i, hi⟩
    ext
    dsimp only
    by_cases h1 : i = 0
    · simp [h1]; omega
    · by_cases h2 : i < n - 1
      · simp [h1, h2]; split_ifs <;> omega
      · simp [h1, h2]; split_ifs <;> omega

def stepPerm1 (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    ⟨if i.val + 1 < n then i.val + 1 else 0, by split_ifs <;> omega⟩
  invFun i :=
    ⟨if i.val = 0 then n - 1 else i.val - 1, by split_ifs <;> omega⟩
  left_inv := by
    intro ⟨i, hi⟩
    ext
    dsimp only
    by_cases h1 : i + 1 < n
    · simp [h1]
    · simp [h1]; omega
  right_inv := by
    intro ⟨i, hi⟩
    ext
    dsimp only
    by_cases h1 : i = 0
    · simp [h1]; omega
    · simp [h1]; split_ifs <;> omega

def stepPerm (n : ℕ) (hn : 2 ≤ n) (b : Bool) : Equiv.Perm (Fin n) :=
  if b then stepPerm1 n hn else stepPerm0 n hn

lemma stepPerm_lt {n : ℕ} (hn : 2 ≤ n) (b : Bool) (i : ℕ) (hi : i + 1 < n - 1) :
    stepPerm n hn b ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := by
  cases b <;> ext <;> simp only [stepPerm, stepPerm0, stepPerm1, Equiv.coe_fn_mk,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

lemma stepPerm_false_last {n : ℕ} (hn : 2 ≤ n) :
    stepPerm n hn false ⟨n - 2, by omega⟩ = ⟨0, by omega⟩ := by
  ext
  simp only [stepPerm, stepPerm0, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

lemma stepPerm_true_last {n : ℕ} (hn : 2 ≤ n) :
    stepPerm n hn true ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ := by
  ext
  simp only [stepPerm, stepPerm1, Equiv.coe_fn_mk, ↓reduceIte]
  split_ifs <;> omega

lemma stepPerm_false_spare {n : ℕ} (hn : 2 ≤ n) :
    stepPerm n hn false ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  ext
  simp only [stepPerm, stepPerm0, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

lemma stepPerm_true_spare {n : ℕ} (hn : 2 ≤ n) :
    stepPerm n hn true ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  ext
  simp only [stepPerm, stepPerm1, Equiv.coe_fn_mk, ↓reduceIte]
  split_ifs <;> omega

def wordPerm (n : ℕ) (hn : 2 ≤ n) : List Bool → Equiv.Perm (Fin n)
  | [] => 1
  | b :: bs => stepPerm n hn b * wordPerm n hn bs

@[simp] lemma wordPerm_nil (n : ℕ) (hn : 2 ≤ n) : wordPerm n hn [] = 1 := rfl

@[simp] lemma wordPerm_cons (n : ℕ) (hn : 2 ≤ n) (b : Bool) (bs : List Bool) :
    wordPerm n hn (b :: bs) = stepPerm n hn b * wordPerm n hn bs := rfl

lemma wordPerm_append (n : ℕ) (hn : 2 ≤ n) (u v : List Bool) :
    wordPerm n hn (u ++ v) = wordPerm n hn u * wordPerm n hn v := by
  induction u with
  | nil => simp
  | cons b bs ih => simp [ih, mul_assoc]

def slice {α : Type*} (f : ℕ → α) (i k : ℕ) : List α :=
  (List.range k).map (fun j => f (i + j))

@[simp] lemma slice_length {α : Type*} (f : ℕ → α) (i k : ℕ) :
    (slice f i k).length = k := by
  simp [slice]

lemma slice_zero {α : Type*} (f : ℕ → α) (i : ℕ) : slice f i 0 = [] := rfl

lemma slice_succ {α : Type*} (f : ℕ → α) (i k : ℕ) :
    slice f i (k + 1) = slice f i k ++ [f (i + k)] := by
  simp [slice, List.range_succ]

lemma slice_succ_left {α : Type*} (f : ℕ → α) (i k : ℕ) :
    slice f i (k + 1) = f i :: slice f (i + 1) k := by
  induction k with
  | zero => simp [slice]
  | succ k ih =>
    rw [slice_succ, ih, slice_succ]
    simp only [List.cons_append, show i + (k + 1) = i + 1 + k by omega]

lemma slice_add {α : Type*} (f : ℕ → α) (i a b : ℕ) :
    slice f i (a + b) = slice f i a ++ slice f (i + a) b := by
  induction b with
  | zero => simp [slice]
  | succ b ih =>
    rw [← Nat.add_assoc, slice_succ, ih, slice_succ]
    simp [Nat.add_assoc]

def statePerm (n : ℕ) (hn : 2 ≤ n) (b : ℕ → Bool) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | t + 1 => statePerm n hn b t * stepPerm n hn (b t)

lemma statePerm_add (n : ℕ) (hn : 2 ≤ n) (b : ℕ → Bool) (i k : ℕ) :
    statePerm n hn b (i + k) = statePerm n hn b i * wordPerm n hn (slice b i k) := by
  induction k with
  | zero => simp [slice]
  | succ k ih =>
    rw [← Nat.add_assoc, statePerm, ih, slice_succ, wordPerm_append]
    simp [wordPerm, mul_assoc]

def pansiotWord (n : ℕ) (hn : 2 ≤ n) (b : ℕ → Bool) (t : ℕ) : Fin n :=
  statePerm n hn b t ⟨0, by omega⟩

lemma pansiotWord_window (n : ℕ) (hn : 2 ≤ n) (b : ℕ → Bool) :
    ∀ j : ℕ, (hj : j < n - 1) → ∀ t : ℕ,
      statePerm n hn b t ⟨j, by omega⟩ = pansiotWord n hn b (t + j)
  | 0, _, t => by simp [pansiotWord]
  | j + 1, hj, t => by
    have ih := pansiotWord_window n hn b j (by omega) (t + 1)
    have hstep : statePerm n hn b (t + 1) ⟨j, by omega⟩ =
        statePerm n hn b t ⟨j + 1, by omega⟩ := by
      rw [statePerm, Equiv.Perm.mul_apply, stepPerm_lt hn (b t) j (by omega)]
    rw [← hstep, ih]
    congr 1
    omega

lemma pansiotWord_distinct (n : ℕ) (hn : 2 ≤ n) (b : ℕ → Bool) (t p : ℕ)
    (hp1 : 1 ≤ p) (hp2 : p < n - 1) :
    pansiotWord n hn b t ≠ pansiotWord n hn b (t + p) := by
  intro heq
  have h1 := pansiotWord_window n hn b 0 (by omega) t
  have h2 := pansiotWord_window n hn b p hp2 t
  rw [Nat.add_zero] at h1
  rw [← h1, ← h2] at heq
  have hinj := (statePerm n hn b t).injective heq
  have hval := congrArg Fin.val hinj
  simp at hval
  omega

lemma pansiotWord_step_eq (n : ℕ) (hn : 2 ≤ n) (b : ℕ → Bool) (t : ℕ) :
    pansiotWord n hn b (t + (n - 1)) = pansiotWord n hn b t ↔ b t = false := by
  have h1 : pansiotWord n hn b (t + (n - 1)) =
      statePerm n hn b (t + 1) ⟨n - 2, by omega⟩ := by
    have hw := pansiotWord_window n hn b (n - 2) (by omega) (t + 1)
    rw [hw]
    congr 1
    omega
  rw [h1, statePerm, Equiv.Perm.mul_apply, pansiotWord]
  constructor
  · intro heq
    have hinj := (statePerm n hn b t).injective heq
    cases hb : b t
    · rfl
    · rw [hb, stepPerm_true_last] at hinj
      have hv := congrArg Fin.val hinj
      simp at hv
      omega
  · intro hb
    rw [hb, stepPerm_false_last]

def IsStab (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (u : List Bool) : Prop :=
  ∀ j : ℕ, (hj : j < k) → (hjn : j < n) → wordPerm n hn u ⟨j, hjn⟩ = ⟨j, hjn⟩

lemma wordPerm_eq_one_of_stab_h {n : ℕ} (hn : 2 ≤ n) (u : List Bool)
    (hstab : IsStab n hn (n - 1) u) : wordPerm n hn u = 1 := by
  ext ⟨j, hj⟩
  by_cases hlt : j < n - 1
  · exact congrArg Fin.val (hstab j hlt hj)
  · have hj_eq : j = n - 1 := by omega
    subst hj_eq
    have hval : (wordPerm n hn u ⟨n - 1, hj⟩).val = n - 1 := by
      by_contra hne
      have hlt' : (wordPerm n hn u ⟨n - 1, hj⟩).val < n - 1 := by
        have := (wordPerm n hn u ⟨n - 1, hj⟩).isLt
        omega
      have hfix := hstab (wordPerm n hn u ⟨n - 1, hj⟩).val hlt' (by omega)
      have hinj := (wordPerm n hn u).injective hfix
      have hv := congrArg Fin.val hinj
      simp at hv
      omega
    simpa using hval

lemma rat_pure_iff (n L p : ℕ) (hn : 5 ≤ n) (hp : 1 ≤ p) :
    ((L : ℚ) / p ≤ n / (n - 1) ∧ ((L : ℚ) / p = n / (n - 1) → L = n)) ↔
    ((n - 1) * L ≤ n * p ∧ ((n - 1) * L = n * p → L = n)) := by
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hnq : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  constructor
  · rintro ⟨hle, heq⟩
    constructor
    · have h1 : (L : ℚ) * ((n : ℚ) - 1) ≤ (n : ℚ) * (p : ℚ) := by
        rwa [div_le_div_iff₀ hpq hnq] at hle
      have h2 : (((n - 1) * L : ℕ) : ℚ) ≤ ((n * p : ℕ) : ℚ) := by
        push_cast [hcast]
        linarith
      exact_mod_cast h2
    · intro hmul
      apply heq
      rw [div_eq_div_iff (ne_of_gt hpq) (ne_of_gt hnq)]
      have h2 : (((n - 1) * L : ℕ) : ℚ) = ((n * p : ℕ) : ℚ) := by exact_mod_cast hmul
      push_cast [hcast] at h2
      linarith
  · rintro ⟨hle, heq⟩
    constructor
    · rw [div_le_div_iff₀ hpq hnq]
      have h2 : (((n - 1) * L : ℕ) : ℚ) ≤ ((n * p : ℕ) : ℚ) := by exact_mod_cast hle
      push_cast [hcast] at h2
      linarith
    · intro hdiv
      apply heq
      rw [div_eq_div_iff (ne_of_gt hpq) (ne_of_gt hnq)] at hdiv
      have h2 : (((n - 1) * L : ℕ) : ℚ) = ((n * p : ℕ) : ℚ) := by
        push_cast [hcast]
        linarith
      exact_mod_cast h2

/-- Proposition 3.2 (Purity Version): avoiding short k-stabilizers (2 <= k <= n-1, |u| <= k*(n-1))
and binary kernel repetitions with (n-1)*(|v| - p + (n-1)) >= p implies purity of pansiotWord n b. -/
theorem pansiot_pure_of_no_stab_and_no_ker (n : ℕ) (hn : 5 ≤ n) (b : ℕ → Bool)
    (hstab : ∀ i p k : ℕ, 2 ≤ k → k ≤ n - 1 → n - 1 ≤ p → p ≤ k * (n - 1) →
      ¬ IsStab n (by omega) k (slice b i p))
    (hker : ∀ i p E : ℕ, 1 ≤ p → 1 ≤ E → p ≤ (n - 1) * (E + (n - 1)) →
      wordPerm n (by omega) (slice b i p) = 1 →
      (∀ t < E, b (i + t) = b (i + p + t)) → False) :
    ∀ i L p : ℕ, 1 ≤ L → HasPeriod (pansiotWord n (by omega) b) i L p →
      (L : ℚ) / p ≤ n / (n - 1) ∧ ((L : ℚ) / p = n / (n - 1) → L = n) := by
  intro i L p hL ⟨hp1, hper⟩
  rw [rat_pure_iff n L p hn hp1]
  have hn2 : 2 ≤ n := by omega
  by_cases hle_p : L ≤ p
  · have hnp : n * p = (n - 1) * p + p := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ n)
      calc n * p = ((n - 1) + 1) * p := by rw [this]
        _ = (n - 1) * p + p := by rw [Nat.add_mul, Nat.one_mul]
    have hml : (n - 1) * L ≤ (n - 1) * p := Nat.mul_le_mul_left _ hle_p
    constructor
    · omega
    · intro heq; omega
  · push Not at hle_p
    set e := L - p with he_def
    have he1 : 1 ≤ e := by omega
    have hL_eq : L = p + e := by omega
    -- First show p >= n - 1
    have hp_ge : n - 1 ≤ p := by
      by_contra hlt
      push Not at hlt
      have hne := pansiotWord_distinct n hn2 b i p hp1 hlt
      have heq := hper 0 (by omega)
      simp at heq
      exact hne heq
    -- Show (n-1)*e <= p and ((n-1)*e = p -> e = 1)
    have hmain : (n - 1) * e ≤ p ∧ ((n - 1) * e = p → e = 1) := by
      by_contra hbad
      have hge : p ≤ (n - 1) * e ∧ (p = (n - 1) * e → e ≠ 1) := by
        by_cases h1 : (n - 1) * e ≤ p
        · have h2 : (n - 1) * e = p ∧ e ≠ 1 := by
            by_contra hne
            apply hbad
            exact ⟨h1, fun heq => by by_contra hne1; exact hne ⟨heq, hne1⟩⟩
          exact ⟨by omega, fun _ => h2.2⟩
        · push Not at h1
          exact ⟨by omega, fun heq => by omega⟩
      rcases hge with ⟨hpe, hne1⟩
      have he2 : 2 ≤ e := by
        by_contra hlt2
        have he_eq1 : e = 1 := by omega
        have hpe1 : p ≤ n - 1 := by simpa [he_eq1] using hpe
        have hp_eq : p = n - 1 := by omega
        have hmul1 : p = (n - 1) * e := by rw [he_eq1, Nat.mul_one, hp_eq]
        exact hne1 hmul1 he_eq1
      -- Match implies stabilizer on min(e, n-1)
      have hfix : ∀ j : ℕ, (hje : j < e) → (hjh : j < n - 1) →
          wordPerm n hn2 (slice b i p) ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
        intro j hje hjh
        have hx : pansiotWord n hn2 b (i + j) = pansiotWord n hn2 b (i + j + p) :=
          hper j (by omega)
        have hw1 := pansiotWord_window n hn2 b j hjh i
        have hw2 := pansiotWord_window n hn2 b j hjh (i + p)
        have hsum : i + j + p = i + p + j := by omega
        rw [hsum, ← hw1, ← hw2, statePerm_add, Equiv.Perm.mul_apply] at hx
        exact ((statePerm n hn2 b i).injective hx).symm
      by_cases he_le : e ≤ n - 1
      · exact hstab i p e he2 he_le hp_ge (by nlinarith)
          (fun j hj hjn => hfix j hj (by omega))
      · push Not at he_le
        have hker_eq : wordPerm n hn2 (slice b i p) = 1 :=
          wordPerm_eq_one_of_stab_h hn2 (slice b i p) (fun j hj hjn => hfix j (by omega) hj)
        set E := e - (n - 1) with hE_def
        have hE1 : 1 ≤ E := by omega
        have hbmatch : ∀ t < E, b (i + t) = b (i + p + t) := by
          intro t ht
          have h1 := pansiotWord_step_eq n hn2 b (i + t)
          have h2 := pansiotWord_step_eq n hn2 b (i + p + t)
          have hm1 : pansiotWord n hn2 b (i + t) = pansiotWord n hn2 b (i + p + t) := by
            have := hper t (by omega)
            rwa [show i + t + p = i + p + t by omega] at this
          have hm2 : pansiotWord n hn2 b (i + t + (n - 1)) =
              pansiotWord n hn2 b (i + p + t + (n - 1)) := by
            have := hper (t + (n - 1)) (by omega)
            rw [show i + (t + (n - 1)) = i + t + (n - 1) by omega] at this
            rwa [show i + t + (n - 1) + p = i + p + t + (n - 1) by omega] at this
          have hiff : b (i + t) = false ↔ b (i + p + t) = false := by
            rw [← h1, ← h2, hm1, hm2]
          cases hbt : b (i + t) <;> cases hbt2 : b (i + p + t)
          · rfl
          · exfalso; rw [hbt, hbt2] at hiff; exact Bool.false_ne_true (hiff.mp rfl).symm
          · exfalso; rw [hbt, hbt2] at hiff; exact Bool.false_ne_true (hiff.mpr rfl).symm
          · rfl
        exact hker i p E hp1 hE1 (by rw [show E + (n - 1) = e by omega]; exact hpe) hker_eq hbmatch
    rcases hmain with ⟨hle, heq⟩
    constructor
    · rw [hL_eq]
      have : (n - 1) * (p + e) = (n - 1) * p + (n - 1) * e := Nat.mul_add _ _ _
      have : n * p = (n - 1) * p + p := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ n)
        calc n * p = ((n - 1) + 1) * p := by rw [this]
          _ = (n - 1) * p + 1 * p := Nat.add_mul _ _ _
          _ = (n - 1) * p + p := by simp
      omega
    · intro hmul
      have h1 : (n - 1) * e = p := by
        have hnp : n * p = (n - 1) * p + p := by
          have := Nat.sub_add_cancel (by omega : 1 ≤ n)
          calc n * p = ((n - 1) + 1) * p := by rw [this]
            _ = (n - 1) * p + p := by rw [Nat.add_mul, Nat.one_mul]
        rw [hL_eq, Nat.mul_add, hnp] at hmul
        omega
      have he1' := heq h1
      rw [he1', Nat.mul_one] at h1
      omega

end Pansiot

/-! ### Section 2: General Length-h Word Formula and Prefix-to-Block Identity -/

section LengthH

lemma wordPerm_step_lt {n : ℕ} (hn : 2 ≤ n) (u : List Bool) (j : ℕ)
    (hj : j + u.length < n - 1) :
    wordPerm n hn u ⟨j, by omega⟩ = ⟨j + u.length, by omega⟩ := by
  induction u generalizing j with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons] at hj ⊢
    simp only [wordPerm_cons, Equiv.Perm.mul_apply]
    rw [ih j (by omega)]
    rw [stepPerm_lt hn b (j + bs.length) (by omega)]
    ext
    dsimp only
    omega

lemma list_take_eq_take_sub_append {α : Type*} (B : List α) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ B.length) :
    B.take k = B.take (k - 1) ++ [B[k - 1]'(by omega)] := by
  cases k with
  | zero => omega
  | succ m =>
    exact List.take_succ_eq_append_getElem (l := B) (i := m) (by omega)

/-- Prefix-to-full-block identity: for ANY binary word B of length n-1 and s < n-1,
    sigma(B.take s)(j) = j + s if j + s < n-1, else sigma(B)(j + s - (n-1)). -/
lemma wordPerm_take_eq {n : ℕ} (hn : 2 ≤ n) (B : List Bool) (hB : B.length = n - 1)
    (s j : ℕ) (hs : s < n - 1) (hj : j < n - 1) :
    wordPerm n hn (B.take s) ⟨j, by omega⟩ =
      if hlt : j + s < n - 1 then ⟨j + s, by omega⟩
      else wordPerm n hn B ⟨j + s - (n - 1), by omega⟩ := by
  split_ifs with hlt
  · have hlen : (B.take s).length = s := by simp [hB]; omega
    have := wordPerm_step_lt hn (B.take s) j (by omega)
    rw [this]
    ext
    simp [hlen]
  · have hmul : wordPerm n hn B = wordPerm n hn (B.take s) * wordPerm n hn (B.drop s) := by
      rw [← wordPerm_append, List.take_append_drop]
    have hdlen : (B.drop s).length = (n - 1) - s := by simp [hB]
    have hi : (j + s - (n - 1)) + (B.drop s).length < n - 1 := by omega
    have hdrop := wordPerm_step_lt hn (B.drop s) (j + s - (n - 1)) hi
    rw [hmul, Equiv.Perm.mul_apply, hdrop]
    congr 1
    ext
    simp [hdlen]
    omega

/-- Exact action of wordPerm on any binary word B of length h = n - 1 avoiding 00 (locally at index i). -/
lemma wordPerm_len_h_at {n : ℕ} (hn : 4 ≤ n) (B : List Bool) (hB : B.length = n - 1)
    (i : ℕ) (hi : i < n - 1) :
    (B[i]'(by omega) = false → wordPerm n (by omega) B ⟨i, by omega⟩ = ⟨i, by omega⟩) ∧
    (B[i]'(by omega) = true → i = 0 → wordPerm n (by omega) B ⟨0, by omega⟩ = ⟨n - 1, by omega⟩) ∧
    (B[i]'(by omega) = true → (hi1 : 1 ≤ i) → B[i - 1]'(by omega) = true →
      wordPerm n (by omega) B ⟨i, by omega⟩ = ⟨i - 1, by omega⟩) ∧
    (B[i]'(by omega) = true → i = 1 → B[0]'(by omega) = false →
      wordPerm n (by omega) B ⟨1, by omega⟩ = ⟨n - 1, by omega⟩) ∧
    (B[i]'(by omega) = true → (hi2 : 2 ≤ i) → B[i - 1]'(by omega) = false →
      B[i - 2]'(by omega) = true →
      wordPerm n (by omega) B ⟨i, by omega⟩ = ⟨i - 2, by omega⟩) := by
  have hn2 : 2 ≤ n := by omega
  have hmul : wordPerm n hn2 B =
      wordPerm n hn2 (B.take i) * (stepPerm n hn2 (B[i]'(by omega)) * wordPerm n hn2 (B.drop (i + 1))) := by
    have h2 : B.drop i = B[i]'(by omega) :: B.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    rw [← wordPerm_cons, ← h2, ← wordPerm_append, List.take_append_drop]
  have hdlen : (B.drop (i + 1)).length = (n - 1) - (i + 1) := by simp [hB]
  have hwalk_after : wordPerm n hn2 (B.drop (i + 1)) ⟨i, by omega⟩ = ⟨n - 2, by omega⟩ := by
    have := wordPerm_step_lt hn2 (B.drop (i + 1)) i (by omega)
    rw [this]
    ext
    simp [hdlen]
    omega
  have hbase : wordPerm n hn2 B ⟨i, by omega⟩ =
      wordPerm n hn2 (B.take i) (stepPerm n hn2 (B[i]'(by omega)) ⟨n - 2, by omega⟩) := by
    rw [hmul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hwalk_after]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hb0
    rw [hbase, hb0, stepPerm_false_last]
    have htlen : (B.take i).length = i := by simp [hB]; omega
    have := wordPerm_step_lt hn2 (B.take i) 0 (by omega)
    rw [this]
    ext
    simp [htlen]
  · intro hb1 hi0
    subst hi0
    rw [hbase, hb1, stepPerm_true_last]
    simp
  · intro hb1 hi1 hbm1
    rw [hbase, hb1, stepPerm_true_last]
    have ht := list_take_eq_take_sub_append B i hi1 (by omega)
    rw [ht, wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, Equiv.Perm.mul_apply, hbm1,
        stepPerm_true_spare]
    have htlen : (B.take (i - 1)).length = i - 1 := by simp [hB]; omega
    have := wordPerm_step_lt hn2 (B.take (i - 1)) 0 (by omega)
    rw [this]
    ext
    simp [htlen]
  · intro hb1 hi1 hb0
    subst hi1
    rw [hbase, hb1, stepPerm_true_last]
    have ht := list_take_eq_take_sub_append B 1 (by omega) (by omega)
    simp only [Nat.sub_self, List.take_zero, List.nil_append] at ht
    rw [ht, wordPerm_cons, wordPerm_nil, mul_one, hb0, stepPerm_false_spare]
  · intro hb1 hi2 hbm1 hbm2
    rw [hbase, hb1, stepPerm_true_last]
    have ht1 := list_take_eq_take_sub_append B i (by omega) (by omega)
    have ht2 : B.take (i - 1) = B.take (i - 2) ++ [B[i - 2]'(by omega)] := by
      have h := List.take_succ_eq_append_getElem (l := B) (i := i - 2) (by omega)
      rwa [show i - 2 + 1 = i - 1 by omega] at h
    rw [ht1, ht2, wordPerm_append, wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one,
        wordPerm_cons, wordPerm_nil, mul_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        hbm1, stepPerm_false_spare, hbm2, stepPerm_true_spare]
    have htlen : (B.take (i - 2)).length = i - 2 := by simp [hB]; omega
    have := wordPerm_step_lt hn2 (B.take (i - 2)) 0 (by omega)
    rw [this]
    ext
    simp [htlen]

lemma wordPerm_len_h_spare {n : ℕ} (hn : 4 ≤ n) (B : List Bool) (hB : B.length = n - 1)
    (hlast : B[n - 2]'(by omega) = true) :
    wordPerm n (by omega) B ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := by
  have hn2 : 2 ≤ n := by omega
  have hsplit : B = B.take (n - 2) ++ [B[n - 2]'(by omega)] := by
    have := List.take_succ_eq_append_getElem (l := B) (i := n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega, ← hB, List.take_length] at this
    exact this
  rw [hsplit, wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, Equiv.Perm.mul_apply,
      hlast, stepPerm_true_spare]
  have htlen : (B.take (n - 2)).length = n - 2 := by simp [hB]; omega
  have := wordPerm_step_lt hn2 (B.take (n - 2)) 0 (by omega)
  rw [this]
  ext
  simp [htlen]

end LengthH

/-! ### Section 3: Carpi Morphism f_n (n >= 27) -/

section Carpi

def carpiM (n : ℕ) : ℕ := (n - 3) / 6
def carpiL (n : ℕ) : ℕ := n / 2
def carpiD (n : ℕ) : ℕ := (n - 1) - 6 * carpiM n

def carpiYBit (n t : ℕ) : Bool :=
  decide ((n - 2 - t) % 2 = 0)

def carpiY (n : ℕ) : List Bool :=
  (List.range (n - 1)).map (carpiYBit n)

def carpiZBit (n a t : ℕ) : Bool :=
  let d := carpiD n
  let m := carpiM n
  if t < d then carpiYBit n t
  else
    let q := (t - d) / 6
    let rem := (t - d) % 6
    if 1 ≤ a ∧ q = m - 1 - a then decide (rem % 2 = 1)
    else decide (rem ≠ 1 ∧ rem ≠ 4)

def carpiZBlock (n a : ℕ) : List Bool :=
  (List.range (n - 1)).map (carpiZBit n a)

def carpiYPerm (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    ⟨if i.val = n - 1 then n - 2
     else if i.val % 2 = (n - 1) % 2 then i.val
     else if 2 ≤ i.val then i.val - 2
     else n - 1, by split_ifs <;> omega⟩
  invFun i :=
    ⟨if i.val = n - 1 then (if (n - 1) % 2 = 0 then 1 else 0)
     else if i.val % 2 = (n - 1) % 2 then i.val
     else if i.val + 2 < n - 1 then i.val + 2
     else n - 1, by split_ifs <;> omega⟩
  left_inv := by
    intro ⟨i, hi⟩
    ext
    dsimp only
    split_ifs <;> omega
  right_inv := by
    intro ⟨i, hi⟩
    ext
    dsimp only
    split_ifs <;> omega

lemma wordPerm_carpiY (n : ℕ) (hn : 4 ≤ n) :
    wordPerm n (by omega) (carpiY n) = carpiYPerm n hn := by
  have hlen : (carpiY n).length = n - 1 := by simp [carpiY]
  ext ⟨i, hi⟩
  by_cases hisp : i = n - 1
  · subst hisp
    have hlast : (carpiY n)[n - 2]'(by omega) = true := by
      simp [carpiY, carpiYBit]
    rw [wordPerm_len_h_spare hn (carpiY n) hlen hlast]
    simp [carpiYPerm]
  · have hilt : i < n - 1 := by omega
    have hact := wordPerm_len_h_at hn (carpiY n) hlen i hilt
    have hget : ∀ k (hk : k < n - 1), (carpiY n)[k]'(by omega) = decide ((n - 2 - k) % 2 = 0) := by
      intro k hk
      simp [carpiY, carpiYBit]
    by_cases hpar : i % 2 = (n - 1) % 2
    · have hb0 : (carpiY n)[i]'(by omega) = false := by
        rw [hget i hilt]
        simp only [decide_eq_false_iff_not]
        omega
      rw [hact.1 hb0]
      simp [carpiYPerm, hisp, hpar]
    · have hb1 : (carpiY n)[i]'(by omega) = true := by
        rw [hget i hilt]
        simp only [decide_eq_true_eq]
        omega
      by_cases hi2 : 2 ≤ i
      · have hbm1 : (carpiY n)[i - 1]'(by omega) = false := by
          rw [hget (i - 1) (by omega)]
          simp only [decide_eq_false_iff_not]
          omega
        have hbm2 : (carpiY n)[i - 2]'(by omega) = true := by
          rw [hget (i - 2) (by omega)]
          simp only [decide_eq_true_eq]
          omega
        rw [hact.2.2.2.2 hb1 hi2 hbm1 hbm2]
        simp [carpiYPerm, hisp, hpar, hi2]
      · by_cases hi0 : i = 0
        · subst hi0
          rw [hact.2.1 hb1 rfl]
          simp [carpiYPerm, hisp, hpar]
        · have hi1 : i = 1 := by omega
          subst hi1
          have hb0' : (carpiY n)[0]'(by omega) = false := by
            rw [hget 0 (by omega)]
            simp only [decide_eq_false_iff_not]
            omega
          rw [hact.2.2.2.1 hb1 rfl hb0']
          simp [carpiYPerm, hisp, hpar]

/-- Explicit cyclic index for the (l + 1)-cycle of carpiYPerm on M_Y. -/
def mIdx (n : ℕ) (i : ℕ) : ℕ :=
  if i = n - 1 then carpiL n
  else i / 2

def mVal (n : ℕ) (q : ℕ) : ℕ :=
  if q = carpiL n then n - 1
  else 2 * q + (if (n - 1) % 2 = 0 then 1 else 0)

lemma mVal_lt (n : ℕ) (hn : 4 ≤ n) (q : ℕ) (hq : q < carpiL n + 1) :
    mVal n q < n := by
  simp only [mVal, carpiL] at hq ⊢
  by_cases h1 : q = n / 2
  · simp only [h1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]; split_ifs <;> omega

lemma carpiYPerm_mVal (n : ℕ) (hn : 4 ≤ n) (q : ℕ) (hq : q < carpiL n + 1) :
    carpiYPerm n hn ⟨mVal n q, mVal_lt n hn q hq⟩ =
      ⟨mVal n ((q + carpiL n) % (carpiL n + 1)),
        mVal_lt n hn _ (Nat.mod_lt _ (by omega))⟩ := by
  ext
  dsimp only [carpiYPerm, Equiv.coe_fn_mk]
  have hL : carpiL n = n / 2 := rfl
  by_cases hqL : q = carpiL n
  · have hmod : (q + carpiL n) % (carpiL n + 1) = carpiL n - 1 := by
      have h1 : q + carpiL n = (carpiL n + 1) + (carpiL n - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    simp only [mVal, hL] at hqL ⊢
    split_ifs <;> omega
  · by_cases hq0 : q = 0
    · have hmod : (q + carpiL n) % (carpiL n + 1) = carpiL n := by
        rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      simp only [mVal, hL] at hqL ⊢
      split_ifs <;> omega
    · have hmod : (q + carpiL n) % (carpiL n + 1) = q - 1 := by
        have h1 : q + carpiL n = (carpiL n + 1) + (q - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      simp only [mVal, hL] at hqL hq ⊢
      split_ifs <;> omega

lemma carpiYPerm_pow_mVal (n : ℕ) (hn : 4 ≤ n) (r : ℕ) :
    ∀ q (hq : q < carpiL n + 1),
      (carpiYPerm n hn ^ r) ⟨mVal n q, mVal_lt n hn q hq⟩ =
        ⟨mVal n ((q + r * carpiL n) % (carpiL n + 1)),
          mVal_lt n hn _ (Nat.mod_lt _ (by omega))⟩ := by
  induction r with
  | zero =>
    intro q hq
    ext
    simp [Nat.mod_eq_of_lt hq]
  | succ r ih =>
    intro q hq
    rw [pow_succ', Equiv.Perm.mul_apply, ih q hq, carpiYPerm_mVal n hn _ (Nat.mod_lt _ (by omega))]
    congr 1
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    ring

lemma carpiYPerm_pow_fixed (n : ℕ) (hn : 4 ≤ n) (r : ℕ) (i : Fin n)
    (hi1 : i.val < n - 1) (hi2 : i.val % 2 = (n - 1) % 2) :
    (carpiYPerm n hn ^ r) i = i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    ext
    simp [carpiYPerm, show i.val ≠ n - 1 by omega, hi2]

lemma carpiYPerm_order (n : ℕ) (hn : 4 ≤ n) :
    carpiYPerm n hn ^ (carpiL n + 1) = 1 := by
  ext ⟨i, hi⟩
  by_cases hfix : i < n - 1 ∧ i % 2 = (n - 1) % 2
  · rw [carpiYPerm_pow_fixed n hn _ ⟨i, hi⟩ hfix.1 hfix.2]
    rfl
  · have hq : mIdx n i < carpiL n + 1 := by
      simp [mIdx, carpiL]; split_ifs <;> omega
    have hmv : mVal n (mIdx n i) = i := by
      simp [mVal, mIdx, carpiL]
      split_ifs <;> omega
    have hEq : (⟨i, hi⟩ : Fin n) = ⟨mVal n (mIdx n i), by rw [hmv]; exact hi⟩ := by
      ext; exact hmv.symm
    rw [hEq, carpiYPerm_pow_mVal n hn (carpiL n + 1) (mIdx n i) hq]
    have hmod : (mIdx n i + (carpiL n + 1) * carpiL n) % (carpiL n + 1) = mIdx n i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
    simp [hmod, hmv]

lemma carpiD_bounds (n : ℕ) (hn : 9 ≤ n) :
    2 ≤ carpiD n ∧ carpiD n ≤ 7 ∧ carpiD n + 6 * carpiM n = n - 1 ∧ 1 ≤ carpiM n := by
  simp only [carpiD, carpiM]
  omega

/-- Action on a single 4-cycle (c, c+1, c+3, c+2)^e on Nat. -/
def c4Val (c rem e : ℕ) : ℕ :=
  match rem, e % 4 with
  | 0, 0 => c     | 0, 1 => c + 1 | 0, 2 => c + 3 | 0, _ => c + 2
  | 1, 0 => c + 1 | 1, 1 => c + 3 | 1, 2 => c + 2 | 1, _ => c
  | 3, 0 => c + 3 | 3, 1 => c + 2 | 3, 2 => c     | 3, _ => c + 1
  | 2, 0 => c + 2 | 2, 1 => c     | 2, 2 => c + 1 | 2, _ => c + 3
  | _, _ => c + rem

lemma c4Val_lt (c rem e : ℕ) (hrem : rem < 6) : c ≤ c4Val c rem e ∧ c4Val c rem e < c + 6 := by
  have hr : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 := by omega
  have he : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
  rcases hr with r | r | r | r | r | r <;> rcases he with h | h | h | h <;>
    simp [c4Val, r, h]

lemma c4Val_compose (c rem e1 e2 : ℕ) (hrem : rem < 6) :
    c4Val c (c4Val c rem e2 - c) e1 = c4Val c rem (e1 + e2) := by
  have hr : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 := by omega
  have h1 : e1 % 4 = 0 ∨ e1 % 4 = 1 ∨ e1 % 4 = 2 ∨ e1 % 4 = 3 := by omega
  have h2 : e2 % 4 = 0 ∨ e2 % 4 = 1 ∨ e2 % 4 = 2 ∨ e2 % 4 = 3 := by omega
  have hs : (e1 + e2) % 4 = (e1 % 4 + e2 % 4) % 4 := Nat.add_mod _ _ _
  rcases hr with r | r | r | r | r | r <;>
    rcases h1 with a | a | a | a <;>
    rcases h2 with b | b | b | b <;>
    simp [c4Val, r, a, b, hs]

lemma c4Val_zero (c rem e : ℕ) (hrem : rem < 6) (he : e % 4 = 0) :
    c4Val c rem e = c + rem := by
  have hr : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 := by omega
  rcases hr with r | r | r | r | r | r <;> simp [c4Val, r, he]

/-- General diagonal product of powers of the m disjoint 4-cycles:
    exponent expf j on block j (for j < carpiM n). -/
def diagPsiVal (n : ℕ) (expf : ℕ → ℕ) (i : ℕ) : ℕ :=
  let d := carpiD n
  let m := carpiM n
  if d ≤ i ∧ i < d + 6 * m then
    let q := (i - d) / 6
    let rem := (i - d) % 6
    c4Val (d + 6 * q) rem (expf q)
  else i

lemma diagPsiVal_lt (n : ℕ) (hn : 9 ≤ n) (expf : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    diagPsiVal n expf i < n := by
  have hd := carpiD_bounds n hn
  simp only [diagPsiVal]
  split_ifs with hlt
  · have hq : (i - carpiD n) / 6 < carpiM n := by omega
    have hlt4 := (c4Val_lt (carpiD n + 6 * ((i - carpiD n) / 6)) ((i - carpiD n) % 6)
      (expf ((i - carpiD n) / 6)) (by omega)).2
    omega
  · exact hi

lemma diagPsiVal_comp (n : ℕ) (hn : 9 ≤ n) (e1 e2 : ℕ → ℕ) (i : ℕ) :
    diagPsiVal n e1 (diagPsiVal n e2 i) = diagPsiVal n (fun q => e1 q + e2 q) i := by
  have hd := carpiD_bounds n hn
  simp only [diagPsiVal]
  by_cases hlt : carpiD n ≤ i ∧ i < carpiD n + 6 * carpiM n
  · rw [if_pos hlt, if_pos hlt]
    set q := (i - carpiD n) / 6
    set rem := (i - carpiD n) % 6
    have hc4 := c4Val_lt (carpiD n + 6 * q) rem (e2 q) (by omega)
    have hqlt : q < carpiM n := by omega
    have hlt2 : carpiD n ≤ c4Val (carpiD n + 6 * q) rem (e2 q) ∧
        c4Val (carpiD n + 6 * q) rem (e2 q) < carpiD n + 6 * carpiM n := by omega
    rw [if_pos hlt2]
    have hq2 : (c4Val (carpiD n + 6 * q) rem (e2 q) - carpiD n) / 6 = q := by omega
    have hr2 : (c4Val (carpiD n + 6 * q) rem (e2 q) - carpiD n) % 6 =
        c4Val (carpiD n + 6 * q) rem (e2 q) - (carpiD n + 6 * q) := by omega
    rw [hq2, hr2]
    exact c4Val_compose (carpiD n + 6 * q) rem (e1 q) (e2 q) (by omega)
  · rw [if_neg hlt, if_neg hlt, if_neg hlt]

def diagPsiPerm (n : ℕ) (hn : 9 ≤ n) (expf : ℕ → ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨diagPsiVal n expf i.val, diagPsiVal_lt n hn expf i.val i.isLt⟩
  invFun i := ⟨diagPsiVal n (fun q => 4 - expf q % 4) i.val,
    diagPsiVal_lt n hn _ i.val i.isLt⟩
  left_inv := by
    intro ⟨i, hi⟩
    ext
    dsimp only
    rw [diagPsiVal_comp n hn]
    simp only [diagPsiVal]
    split_ifs with hlt
    · have h0 : (4 - expf ((i - carpiD n) / 6) % 4 + expf ((i - carpiD n) / 6)) % 4 = 0 := by omega
      rw [c4Val_zero _ _ _ (by omega) h0]
      omega
    · rfl
  right_inv := by
    intro ⟨i, hi⟩
    ext
    dsimp only
    rw [diagPsiVal_comp n hn]
    simp only [diagPsiVal]
    split_ifs with hlt
    · have h0 : (expf ((i - carpiD n) / 6) + (4 - expf ((i - carpiD n) / 6) % 4)) % 4 = 0 := by omega
      rw [c4Val_zero _ _ _ (by omega) h0]
      omega
    · rfl

lemma diagPsiPerm_mul (n : ℕ) (hn : 9 ≤ n) (e1 e2 : ℕ → ℕ) :
    diagPsiPerm n hn e1 * diagPsiPerm n hn e2 = diagPsiPerm n hn (fun q => e1 q + e2 q) := by
  ext ⟨i, hi⟩
  exact diagPsiVal_comp n hn e1 e2 i

def letterExp (n a q : ℕ) : ℕ :=
  if 1 ≤ a ∧ q = carpiM n - 1 - a then 0 else 1

def psiLetter (n : ℕ) (hn : 9 ≤ n) (a : ℕ) : Equiv.Perm (Fin n) :=
  diagPsiPerm n hn (letterExp n a)

lemma wordPerm_carpiZBlock (n : ℕ) (hn : 9 ≤ n) (a : ℕ) :
    wordPerm n (by omega) (carpiZBlock n a) = carpiYPerm n (by omega) * psiLetter n hn a := by
  have hlen : (carpiZBlock n a).length = n - 1 := by simp [carpiZBlock]
  have hd := carpiD_bounds n hn
  ext ⟨i, hi⟩
  by_cases hisp : i = n - 1
  · subst hisp
    have hlast : (carpiZBlock n a)[n - 2]'(by omega) = true := by
      simp only [carpiZBlock, List.getElem_map, List.getElem_range, carpiZBit]
      have hge : ¬ (n - 2 < carpiD n) := by omega
      simp only [hge, ↓reduceIte]
      have hrem : (n - 2 - carpiD n) % 6 = 5 := by omega
      split_ifs <;> simp [hrem]
    rw [wordPerm_len_h_spare (by omega) (carpiZBlock n a) hlen hlast]
    have hnot : ¬ (carpiD n ≤ n - 1 ∧ n - 1 < carpiD n + 6 * carpiM n) := by omega
    simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, hnot, carpiYPerm]
  · have hilt : i < n - 1 := by omega
    have hact := wordPerm_len_h_at (by omega) (carpiZBlock n a) hlen i hilt
    have hget : ∀ k (hk : k < n - 1), (carpiZBlock n a)[k]'(by omega) = carpiZBit n a k := by
      intro k hk; simp [carpiZBlock]
    by_cases hlt_d : i < carpiD n
    · -- Inside prefix x: agrees with carpiY!
      have hnot : ¬ (carpiD n ≤ i ∧ i < carpiD n + 6 * carpiM n) := by omega
      simp only [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, Equiv.coe_fn_mk, hnot, ↓reduceIte]
      by_cases hpar : i % 2 = (n - 1) % 2
      · have hb0 : (carpiZBlock n a)[i]'(by omega) = false := by
          rw [hget i hilt]; simp [carpiZBit, hlt_d, carpiYBit]; omega
        rw [hact.1 hb0]; simp [carpiYPerm, hisp, hpar]
      · have hb1 : (carpiZBlock n a)[i]'(by omega) = true := by
          rw [hget i hilt]; simp [carpiZBit, hlt_d, carpiYBit]; omega
        by_cases hi2 : 2 ≤ i
        · have hbm1 : (carpiZBlock n a)[i - 1]'(by omega) = false := by
            rw [hget (i - 1) (by omega)]; simp [carpiZBit, show i - 1 < carpiD n by omega, carpiYBit]; omega
          have hbm2 : (carpiZBlock n a)[i - 2]'(by omega) = true := by
            rw [hget (i - 2) (by omega)]; simp [carpiZBit, show i - 2 < carpiD n by omega, carpiYBit]; omega
          rw [hact.2.2.2.2 hb1 hi2 hbm1 hbm2]; simp [carpiYPerm, hisp, hpar, hi2]
        · by_cases hi0 : i = 0
          · subst hi0; rw [hact.2.1 hb1 rfl]; simp [carpiYPerm, hisp, hpar]
          · have hi1 : i = 1 := by omega
            subst hi1
            have hb0' : (carpiZBlock n a)[0]'(by omega) = false := by
              rw [hget 0 (by omega)]; simp [carpiZBit, show 0 < carpiD n by omega, carpiYBit]; omega
            rw [hact.2.2.2.1 hb1 rfl hb0']; simp [carpiYPerm, hisp, hpar]
    · -- Inside 6-block q = (i - d) / 6, rem = (i - d) % 6
      have hin : carpiD n ≤ i ∧ i < carpiD n + 6 * carpiM n := by omega
      set q := (i - carpiD n) / 6
      set rem := (i - carpiD n) % 6
      have hdiv : i = carpiD n + 6 * q + rem := by omega
      have hpar_d : carpiD n % 2 = (n - 1) % 2 := by omega
      have hi2 : 2 ≤ i := by omega
      -- Bits at i-1 and i-2 when rem = 0 are always (0, 1) because preceding block (or x) ends with 01!
      have hprev_01 : rem = 0 →
          (carpiZBlock n a)[i - 1]'(by omega) = true ∧ (carpiZBlock n a)[i - 2]'(by omega) = false := by
        intro hr0
        rw [hget (i - 1) (by omega), hget (i - 2) (by omega)]
        by_cases hq0 : q = 0
        · simp [carpiZBit, show i - 1 < carpiD n by omega, show i - 2 < carpiD n by omega, carpiYBit]
          omega
        · have h1 : ¬ (i - 1 < carpiD n) := by omega
          have h2 : ¬ (i - 2 < carpiD n) := by omega
          have hr1 : (i - 1 - carpiD n) % 6 = 5 := by omega
          have hr2 : (i - 2 - carpiD n) % 6 = 4 := by omega
          simp only [carpiZBit, h1, h2, ↓reduceIte, hr1, hr2]
          constructor <;> split_ifs <;> decide
      have hprev_1 : rem = 1 → (carpiZBlock n a)[i - 2]'(by omega) = true := by
        intro hr1
        rw [hget (i - 2) (by omega)]
        by_cases hq0 : q = 0
        · simp [carpiZBit, show i - 2 < carpiD n by omega, carpiYBit]; omega
        · have h2 : ¬ (i - 2 < carpiD n) := by omega
          have hr2 : (i - 2 - carpiD n) % 6 = 5 := by omega
          simp only [carpiZBit, h2, ↓reduceIte, hr2]
          split_ifs <;> decide
      by_cases homit : 1 ≤ a ∧ q = carpiM n - 1 - a
      · -- Omitted block: 010101, psi fixes i, action matches Y!
        have he0 : letterExp n a q % 4 = 0 := by simp [letterExp, homit]
        have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 := by omega
        rcases hrem with hr | hr | hr | hr | hr | hr
        · have hb : (carpiZBlock n a)[i]'(by omega) = false := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          rw [hact.1 hb]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he0, carpiYPerm]
          split_ifs <;> omega
        · have hb1 : (carpiZBlock n a)[i]'(by omega) = true := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          have hbm1 : (carpiZBlock n a)[i - 1]'(by omega) = false := by
            rw [hget (i - 1) (by omega)]
            have h1 : ¬ (i - 1 < carpiD n) := by omega
            have hq1 : (i - 1 - carpiD n) / 6 = q := by omega
            have hr1 : (i - 1 - carpiD n) % 6 = 0 := by omega
            simp [carpiZBit, h1, hq1, hr1, homit]
          have hbm2 := hprev_1 hr
          rw [hact.2.2.2.2 hb1 hi2 hbm1 hbm2]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he0, carpiYPerm]
          split_ifs <;> omega
        · have hb : (carpiZBlock n a)[i]'(by omega) = false := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          rw [hact.1 hb]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he0, carpiYPerm]
          split_ifs <;> omega
        · have hb1 : (carpiZBlock n a)[i]'(by omega) = true := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          have hbm1 : (carpiZBlock n a)[i - 1]'(by omega) = false := by
            rw [hget (i - 1) (by omega)]
            have h1 : ¬ (i - 1 < carpiD n) := by omega
            have hq1 : (i - 1 - carpiD n) / 6 = q := by omega
            have hr1 : (i - 1 - carpiD n) % 6 = 2 := by omega
            simp [carpiZBit, h1, hq1, hr1, homit]
          have hbm2 : (carpiZBlock n a)[i - 2]'(by omega) = true := by
            rw [hget (i - 2) (by omega)]
            have h2 : ¬ (i - 2 < carpiD n) := by omega
            have hq2 : (i - 2 - carpiD n) / 6 = q := by omega
            have hr2 : (i - 2 - carpiD n) % 6 = 1 := by omega
            simp [carpiZBit, h2, hq2, hr2, homit]
          rw [hact.2.2.2.2 hb1 hi2 hbm1 hbm2]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he0, carpiYPerm]
          split_ifs <;> omega
        · have hb : (carpiZBlock n a)[i]'(by omega) = false := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          rw [hact.1 hb]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he0, carpiYPerm]
          split_ifs <;> omega
        · have hb1 : (carpiZBlock n a)[i]'(by omega) = true := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          have hbm1 : (carpiZBlock n a)[i - 1]'(by omega) = false := by
            rw [hget (i - 1) (by omega)]
            have h1 : ¬ (i - 1 < carpiD n) := by omega
            have hq1 : (i - 1 - carpiD n) / 6 = q := by omega
            have hr1 : (i - 1 - carpiD n) % 6 = 4 := by omega
            simp [carpiZBit, h1, hq1, hr1, homit]
          have hbm2 : (carpiZBlock n a)[i - 2]'(by omega) = true := by
            rw [hget (i - 2) (by omega)]
            have h2 : ¬ (i - 2 < carpiD n) := by omega
            have hq2 : (i - 2 - carpiD n) / 6 = q := by omega
            have hr2 : (i - 2 - carpiD n) % 6 = 3 := by omega
            simp [carpiZBit, h2, hq2, hr2, homit]
          rw [hact.2.2.2.2 hb1 hi2 hbm1 hbm2]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he0, carpiYPerm]
          split_ifs <;> omega
      · -- Active block: 101101
        have he1 : letterExp n a q % 4 = 1 := by simp [letterExp, homit]
        have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 := by omega
        rcases hrem with hr | hr | hr | hr | hr | hr
        · have hb1 : (carpiZBlock n a)[i]'(by omega) = true := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          have hbm1 := (hprev_01 hr).1
          rw [hact.2.2.1 hb1 (by omega) hbm1]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he1, carpiYPerm]
          split_ifs <;> omega
        · have hb0 : (carpiZBlock n a)[i]'(by omega) = false := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          rw [hact.1 hb0]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he1, carpiYPerm]
          split_ifs <;> omega
        · have hb1 : (carpiZBlock n a)[i]'(by omega) = true := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          have hbm1 : (carpiZBlock n a)[i - 1]'(by omega) = false := by
            rw [hget (i - 1) (by omega)]
            have h1 : ¬ (i - 1 < carpiD n) := by omega
            have hq1 : (i - 1 - carpiD n) / 6 = q := by omega
            have hr1 : (i - 1 - carpiD n) % 6 = 1 := by omega
            simp [carpiZBit, h1, hq1, hr1, homit]
          have hbm2 : (carpiZBlock n a)[i - 2]'(by omega) = true := by
            rw [hget (i - 2) (by omega)]
            have h2 : ¬ (i - 2 < carpiD n) := by omega
            have hq2 : (i - 2 - carpiD n) / 6 = q := by omega
            have hr2 : (i - 2 - carpiD n) % 6 = 0 := by omega
            simp [carpiZBit, h2, hq2, hr2, homit]
          rw [hact.2.2.2.2 hb1 hi2 hbm1 hbm2]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he1, carpiYPerm]
          split_ifs <;> omega
        · have hb1 : (carpiZBlock n a)[i]'(by omega) = true := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          have hbm1 : (carpiZBlock n a)[i - 1]'(by omega) = true := by
            rw [hget (i - 1) (by omega)]
            have h1 : ¬ (i - 1 < carpiD n) := by omega
            have hq1 : (i - 1 - carpiD n) / 6 = q := by omega
            have hr1 : (i - 1 - carpiD n) % 6 = 2 := by omega
            simp [carpiZBit, h1, hq1, hr1, homit]
          rw [hact.2.2.1 hb1 (by omega) hbm1]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he1, carpiYPerm]
          split_ifs <;> omega
        · have hb0 : (carpiZBlock n a)[i]'(by omega) = false := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          rw [hact.1 hb0]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he1, carpiYPerm]
          split_ifs <;> omega
        · have hb1 : (carpiZBlock n a)[i]'(by omega) = true := by
            rw [hget i hilt]; simp [carpiZBit, hlt_d, q, rem, homit, hr]
          have hbm1 : (carpiZBlock n a)[i - 1]'(by omega) = false := by
            rw [hget (i - 1) (by omega)]
            have h1 : ¬ (i - 1 < carpiD n) := by omega
            have hq1 : (i - 1 - carpiD n) / 6 = q := by omega
            have hr1 : (i - 1 - carpiD n) % 6 = 4 := by omega
            simp [carpiZBit, h1, hq1, hr1, homit]
          have hbm2 : (carpiZBlock n a)[i - 2]'(by omega) = true := by
            rw [hget (i - 2) (by omega)]
            have h2 : ¬ (i - 2 < carpiD n) := by omega
            have hq2 : (i - 2 - carpiD n) / 6 = q := by omega
            have hr2 : (i - 2 - carpiD n) % 6 = 3 := by omega
            simp [carpiZBit, h2, hq2, hr2, homit]
          rw [hact.2.2.2.2 hb1 hi2 hbm1 hbm2]
          simp [Equiv.Perm.mul_apply, psiLetter, diagPsiPerm, diagPsiVal, c4Val, hin, q, rem, hr, he1, carpiYPerm]
          split_ifs <;> omega

/-- The infinite binary word liftCarpi n w obtained by applying Carpi f_n to w : Nat -> Fin (carpiM n). -/
def liftCarpi (n : ℕ) (w : ℕ → Fin (carpiM n)) (pos : ℕ) : Bool :=
  let h := n - 1
  let L := carpiL n
  let blk := pos / h
  let off := pos % h
  if blk % (L + 1) < L then carpiYBit n off
  else carpiZBit n (w (blk / (L + 1))).val off

lemma div_mod_add_small (t c h : ℕ) (hc : t % h + c < h) :
    (t + c) / h = t / h ∧ (t + c) % h = t % h + c := by
  have hh : 0 < h := by omega
  have hdiv : t + c = h * (t / h) + (t % h + c) := by
    have := Nat.div_add_mod t h; omega
  constructor
  · rw [hdiv, Nat.mul_add_div hh, Nat.div_eq_of_lt hc, Nat.add_zero]
  · rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

lemma div_mod_sub_one_of_mod_one (k h : ℕ) (hk : k % h = 1) (hh : 2 ≤ h) :
    (k - 1) / h = k / h ∧ (k - 1) % h = 0 := by
  have hk1 : 1 ≤ k := by
    have := Nat.div_add_mod k h; omega
  have h := div_mod_add_small (k - 1) 1 h (by
    have hdm := Nat.div_add_mod k h
    have : k - 1 = h * (k / h) := by omega
    rw [this, Nat.mul_mod_right]; omega)
  have h1 : k - 1 + 1 = k := by omega
  rw [h1] at h
  omega

lemma mod_add_two_of_mod_last (t h : ℕ) (ht : t % h = h - 1) (hh : 2 ≤ h) :
    (t + 2) % h = 1 := by
  have hdm := Nat.div_add_mod t h
  have heq : t + 2 = h * (t / h + 1) + 1 := by
    calc t + 2 = h * (t / h) + t % h + 2 := by omega
      _ = h * (t / h) + (h - 1) + 2 := by rw [ht]
      _ = h * (t / h) + h + 1 := by omega
      _ = h * (t / h + 1) + 1 := by ring
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Every factor of liftCarpi n w avoids 00 and 111. -/
lemma liftCarpi_no_00 (n : ℕ) (hn : 9 ≤ n) (w : ℕ → Fin (carpiM n)) (t : ℕ) :
    ¬ (liftCarpi n w t = false ∧ liftCarpi n w (t + 1) = false) := by
  have hd := carpiD_bounds n hn
  have hmod_lt : t % (n - 1) < n - 1 := Nat.mod_lt t (by omega)
  rintro ⟨h0, h1⟩
  simp only [liftCarpi] at h0 h1
  by_cases hend : t % (n - 1) + 1 < n - 1
  · have hdm := div_mod_add_small t 1 (n - 1) hend
    rw [hdm.1, hdm.2] at h1
    set off := t % (n - 1)
    split_ifs at h0 h1 with hc
    · simp [carpiYBit] at h0 h1; omega
    · simp only [carpiZBit] at h0 h1
      by_cases hlt : off + 1 < carpiD n
      · have hlt0 : off < carpiD n := by omega
        simp [hlt, hlt0, carpiYBit] at h0 h1; omega
      · by_cases hlt0 : off < carpiD n
        · simp [hlt0, carpiYBit] at h0; omega
        · simp only [hlt, hlt0, ↓reduceIte] at h0 h1
          set q := (off - carpiD n) / 6
          set rem := (off - carpiD n) % 6
          by_cases hr5 : rem = 5
          · split_ifs at h0 <;> simp [hr5] at h0
          · have hq1 : (off + 1 - carpiD n) / 6 = q := by omega
            have hr1 : (off + 1 - carpiD n) % 6 = rem + 1 := by omega
            rw [hq1, hr1] at h1
            split_ifs at h0 h1 <;> simp at h0 h1 <;> omega
  · have hoff : t % (n - 1) = n - 2 := by omega
    rw [hoff] at h0
    split_ifs at h0 with hc
    · simp [carpiYBit] at h0
    · simp only [carpiZBit] at h0
      have hge : ¬ (n - 2 < carpiD n) := by omega
      have hr5 : (n - 2 - carpiD n) % 6 = 5 := by omega
      simp only [hge, ↓reduceIte, hr5] at h0
      split_ifs at h0 <;> simp at h0

lemma liftCarpi_no_111 (n : ℕ) (hn : 9 ≤ n) (w : ℕ → Fin (carpiM n)) (t : ℕ) :
    ¬ (liftCarpi n w t = true ∧ liftCarpi n w (t + 1) = true ∧ liftCarpi n w (t + 2) = true) := by
  have hd := carpiD_bounds n hn
  have hmod_lt : t % (n - 1) < n - 1 := Nat.mod_lt t (by omega)
  rintro ⟨h0, h1, h2⟩
  have hbit_h2 : ∀ k, (k % (n - 1) = n - 3) → liftCarpi n w k = false := by
    intro k hk
    simp only [liftCarpi, hk]
    split_ifs
    · simp [carpiYBit]; omega
    · simp only [carpiZBit]
      have hge : ¬ (n - 3 < carpiD n) := by omega
      have hr4 : (n - 3 - carpiD n) % 6 = 4 := by omega
      simp only [hge, ↓reduceIte, hr4]
      split_ifs <;> decide
  have hbit_1 : ∀ k, (k % (n - 1) = 1) → liftCarpi n w k = false ∨ liftCarpi n w (k - 1) = false := by
    intro k hk
    have hdm := div_mod_sub_one_of_mod_one k (n - 1) hk (by omega)
    simp only [liftCarpi, hk, hdm.1, hdm.2]
    split_ifs
    · simp only [carpiYBit, decide_eq_false_iff_not]; omega
    · simp only [carpiZBit, show 0 < carpiD n by omega, show 1 < carpiD n by omega,
        ↓reduceIte, carpiYBit, decide_eq_false_iff_not]; omega
  by_cases hoff_end : t % (n - 1) ≥ n - 3
  · by_cases hoff2 : t % (n - 1) = n - 3
    · have := hbit_h2 t hoff2
      rw [this] at h0; exact Bool.false_ne_true h0
    · have hoff_last : t % (n - 1) = (n - 1) - 1 := by omega
      have h12 := hbit_1 (t + 2) (mod_add_two_of_mod_last t (n - 1) hoff_last (by omega))
      rw [show t + 2 - 1 = t + 1 by omega] at h12
      rcases h12 with hf | hf
      · rw [hf] at h2; exact Bool.false_ne_true h2
      · rw [hf] at h1; exact Bool.false_ne_true h1
  · simp only [liftCarpi] at h0 h1 h2
    have hdm1 := div_mod_add_small t 1 (n - 1) (by omega)
    have hdm2 := div_mod_add_small t 2 (n - 1) (by omega)
    rw [hdm1.1, hdm1.2] at h1
    rw [hdm2.1, hdm2.2] at h2
    set off := t % (n - 1)
    split_ifs at h0 h1 h2 with hc
    · simp [carpiYBit] at h0 h1; omega
    · simp only [carpiZBit] at h0 h1 h2
      by_cases hd2 : off + 2 < carpiD n
      · simp [show off + 1 < carpiD n by omega, show off < carpiD n by omega, carpiYBit] at h0 h1; omega
      · by_cases hd1 : off + 1 < carpiD n
        · simp [show off < carpiD n by omega, carpiYBit] at h0; omega
        · by_cases hd0 : off < carpiD n
          · have hnot1 : ¬ (off + 1 < carpiD n) := by omega
            have hnot2 : ¬ (off + 2 < carpiD n) := by omega
            have hq1 : (off + 1 - carpiD n) / 6 = 0 := by omega
            have hq2 : (off + 2 - carpiD n) / 6 = 0 := by omega
            have hr1 : (off + 1 - carpiD n) % 6 = 0 := by omega
            have hr2 : (off + 2 - carpiD n) % 6 = 1 := by omega
            simp only [hnot1, hnot2, ↓reduceIte, hq1, hq2, hr1, hr2] at h1 h2
            split_ifs at h1 h2 <;> simp at h1 h2
          · simp only [hd0, hd1, hd2, ↓reduceIte] at h0 h1 h2
            set q := (off - carpiD n) / 6
            set rem := (off - carpiD n) % 6
            by_cases hr4 : rem = 4
            · split_ifs at h0 <;> simp [hr4] at h0
            · by_cases hr5 : rem = 5
              · have hq1 : (off + 1 - carpiD n) / 6 = q + 1 := by omega
                have hq2 : (off + 2 - carpiD n) / 6 = q + 1 := by omega
                have hr1 : (off + 1 - carpiD n) % 6 = 0 := by omega
                have hr2 : (off + 2 - carpiD n) % 6 = 1 := by omega
                rw [hq1, hr1] at h1; rw [hq2, hr2] at h2
                split_ifs at h1 h2 <;> simp at h1 h2
              · have hq1 : (off + 1 - carpiD n) / 6 = q := by omega
                have hq2 : (off + 2 - carpiD n) / 6 = q := by omega
                have hr1 : (off + 1 - carpiD n) % 6 = rem + 1 := by omega
                have hr2 : (off + 2 - carpiD n) % 6 = rem + 2 := by omega
                rw [hq1, hr1] at h1; rw [hq2, hr2] at h2
                split_ifs at h0 h1 h2 <;> simp at h0 h1 h2 <;> omega

/-- General 6-line Prop 5.1 (k = 2) for ANY {00, 111}-free binary word b:
    no factor u of length h <= |u| <= 2*h lies in Stab_n(2)! -/
lemma no_stab_2_of_no_00_111 (n : ℕ) (hn : 5 ≤ n) (b : ℕ → Bool)
    (h00 : ∀ t, ¬ (b t = false ∧ b (t + 1) = false))
    (h111 : ∀ t, ¬ (b t = true ∧ b (t + 1) = true ∧ b (t + 2) = true))
    (i p : ℕ) (hp1 : n - 1 ≤ p) (hp2 : p ≤ 2 * (n - 1)) :
    ¬ IsStab n (by omega) 2 (slice b i p) := by
  intro hstab
  have hn2 : 2 ≤ n := by omega
  have hfix0 : wordPerm n hn2 (slice b i p) ⟨0, by omega⟩ = ⟨0, by omega⟩ := hstab 0 (by omega) (by omega)
  have hfix1 : wordPerm n hn2 (slice b i p) ⟨1, by omega⟩ = ⟨1, by omega⟩ := hstab 1 (by omega) (by omega)
  -- Express action of slice b i p on 0 and 1 by splitting off the first lap!
  -- Wait: use pansiotWord directly!
  -- statePerm i (0) = statePerm (i + p) (0) AND statePerm i (1) = statePerm (i + p) (1)!
  -- So x(i) = x(i + p) AND x(i + 1) = x(i + p + 1)!
  set x := pansiotWord n hn2 b with hx_def
  have hx0 : x i = x (i + p) := by
    have w1 := pansiotWord_window n hn2 b 0 (by omega) i
    have w2 := pansiotWord_window n hn2 b 0 (by omega) (i + p)
    simp only [Nat.add_zero] at w1 w2
    dsimp only [x]
    rw [← w1, ← w2, statePerm_add, Equiv.Perm.mul_apply, hfix0]
  have hx1 : x (i + 1) = x (i + 1 + p) := by
    have w1 := pansiotWord_window n hn2 b 1 (by omega) i
    have w2 := pansiotWord_window n hn2 b 1 (by omega) (i + p)
    rw [show i + 1 + p = i + p + 1 by omega]
    dsimp only [x]
    rw [← w1, ← w2, statePerm_add, Equiv.Perm.mul_apply, hfix1]
  -- Track where x(t) NEXT recurs in any 00-free word:
  -- b t = false -> x(t + h) = x(t) (distance h)
  -- b t = true, b(t+1) = true -> x(t + h + 1) = x(t) (distance h + 1)
  -- b t = true, b(t+1) = false -> b(t+2) = true, x(t + h + 2) = x(t) (distance h + 2)!
  have hnext : ∀ t,
      (b t = false → x (t + (n - 1)) = x t) ∧
      (b t = true → b (t + 1) = true → x (t + n) = x t) ∧
      (b t = true → b (t + 1) = false → x (t + n + 1) = x t) := by
    intro t
    refine ⟨fun h => (pansiotWord_step_eq n hn2 b t).mpr h, ?_, ?_⟩
    · intro ht0 ht1
      have hw : x (t + n) = statePerm n hn2 b (t + 2) ⟨n - 2, by omega⟩ := by
        have := pansiotWord_window n hn2 b (n - 2) (by omega) (t + 2)
        rw [this]; congr 1; omega
      rw [hw, statePerm, statePerm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          ht1, stepPerm_true_last, ht0, stepPerm_true_spare]; rfl
    · intro ht0 ht1
      have ht2 : b (t + 2) = true := by
        cases hc : b (t + 2)
        · exfalso; exact h00 (t + 1) ⟨ht1, hc⟩
        · rfl
      have hw : x (t + n + 1) = statePerm n hn2 b (t + 3) ⟨n - 2, by omega⟩ := by
        have := pansiotWord_window n hn2 b (n - 2) (by omega) (t + 3)
        rw [this]; congr 1; omega
      rw [hw, statePerm, statePerm, statePerm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, ht2, stepPerm_true_last, ht1, stepPerm_false_spare,
          ht0, stepPerm_true_spare]; rfl
  -- Also: if x(t + d) = x(t) with d <= 2*(n-1), determine the exact gap d from b(t), b(t+1)!
  -- First, any two occurrences of the same letter must be at distance >= n - 1!
  have hgap : ∀ t d, 1 ≤ d → d < n - 1 → x (t + d) ≠ x t := by
    intro t d hd1 hd2 heq
    exact pansiotWord_distinct n hn2 b t d hd1 hd2 heq.symm
  -- Check cases for b i and b (i + 1)
  have hcase : ∀ t, (b t = false → p = n - 1 ∨ p = 2 * (n - 1)) ∧
      (b t = true → b (t + 1) = true → p = n) ∧
      (b t = true → b (t + 1) = false → p = n + 1) → False → False := fun _ _ h => h
  -- Determine exact allowed values of p from x(t) = x(t + p) for t = i and t = i + 1!
  have hfor_t : ∀ t, x t = x (t + p) →
      (b t = false → p = n - 1 ∨ (p = 2 * (n - 1) ∧ b (t + (n - 1)) = false)) ∧
      (b t = true → b (t + 1) = true → p = n) ∧
      (b t = true → b (t + 1) = false → p = n + 1) := by
    intro t hxt
    refine ⟨?_, ?_, ?_⟩
    · intro hbt
      have h1 := (hnext t).1 hbt
      by_cases hpeq : p = n - 1
      · exact Or.inl hpeq
      · have hgt : n - 1 < p := by omega
        have hxt' : x (t + (n - 1)) = x (t + (n - 1) + (p - (n - 1))) := by
          rw [h1, hxt]; congr 1; omega
        have hp2_ge : n - 1 ≤ p - (n - 1) := by
          by_contra hlt
          exact hgap (t + (n - 1)) (p - (n - 1)) (by omega) (by omega) hxt'.symm
        have hp_2h : p = 2 * (n - 1) := by omega
        refine Or.inr ⟨hp_2h, ?_⟩
        rw [← pansiotWord_step_eq n hn2 b (t + (n - 1))]
        rw [show t + (n - 1) + (n - 1) = t + p by omega]
        change x (t + p) = x (t + (n - 1))
        rw [h1, hxt]
    · intro ht0 ht1
      have h1 := (hnext t).2.1 ht0 ht1
      by_contra hne
      by_cases hlt : p < n
      · exact hgap (t + p) (n - p) (by omega) (by omega) (by
          rw [show t + p + (n - p) = t + n by omega, h1, hxt])
      · exact hgap (t + n) (p - n) (by omega) (by omega) (by
          rw [show t + n + (p - n) = t + p by omega, h1, hxt])
    · intro ht0 ht1
      have h1 := (hnext t).2.2 ht0 ht1
      by_contra hne
      by_cases hlt : p < n + 1
      · exact hgap (t + p) (n + 1 - p) (by omega) (by omega) (by
          rw [show t + p + (n + 1 - p) = t + n + 1 by omega, h1, hxt])
      · exact hgap (t + n + 1) (p - (n + 1)) (by omega) (by omega) (by
          rw [show t + n + 1 + (p - (n + 1)) = t + p by omega, h1, hxt])
  have hi_info := hfor_t i hx0
  have hi1_info := hfor_t (i + 1) hx1
  cases hb0 : b i <;> cases hb1 : b (i + 1)
  · exact h00 i ⟨hb0, hb1⟩
  · rcases hi_info.1 hb0 with hp_eq | ⟨hp_eq, hbh⟩
    · cases hb2 : b (i + 2)
      · have := hi1_info.2.2 hb1 hb2; omega
      · have := hi1_info.2.1 hb1 hb2; omega
    · cases hb2 : b (i + 2)
      · have := hi1_info.2.2 hb1 hb2; omega
      · have := hi1_info.2.1 hb1 hb2; omega
  · have hp_eq := hi_info.2.2 hb0 hb1
    rcases hi1_info.1 hb1 with h | ⟨h, _⟩ <;> omega
  · have hp_eq := hi_info.2.1 hb0 hb1
    cases hb2 : b (i + 2)
    · have := hi1_info.2.2 hb1 hb2; omega
    · exact h111 i ⟨hb0, hb1, hb2⟩

/-! #### Block-product formula, computation-free Stab_n(k) elimination, and Prop 8.2 (all n >= 27) -/

def carpiBlock (n : ℕ) (w : ℕ → Fin (carpiM n)) (blk : ℕ) : List Bool :=
  if blk % (carpiL n + 1) < carpiL n then carpiY n
  else carpiZBlock n (w (blk / (carpiL n + 1))).val

lemma carpiBlock_length (n : ℕ) (w : ℕ → Fin (carpiM n)) (blk : ℕ) :
    (carpiBlock n w blk).length = n - 1 := by
  simp only [carpiBlock]
  split_ifs <;> simp [carpiY, carpiZBlock]

lemma slice_carpiBlock (n : ℕ) (_hn : 4 ≤ n) (w : ℕ → Fin (carpiM n)) (blk : ℕ) :
    slice (liftCarpi n w) (blk * (n - 1)) (n - 1) = carpiBlock n w blk := by
  apply List.ext_getElem
  · simp [carpiBlock_length]
  · intro j hj1 hj2
    have hj : j < n - 1 := by simpa using hj1
    have hdiv : (blk * (n - 1) + j) / (n - 1) = blk := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (blk * (n - 1) + j) % (n - 1) = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [slice, List.getElem_map, List.getElem_range, liftCarpi, hdiv, hmod, carpiBlock]
    split_ifs <;> simp [carpiY, carpiZBlock]

def blocksPerm (n : ℕ) (hn : 9 ≤ n) (w : ℕ → Fin (carpiM n)) (a b : ℕ) : Equiv.Perm (Fin n) :=
  wordPerm n (by omega) (slice (liftCarpi n w) (a * (n - 1)) (b * (n - 1)))

def zExps (n : ℕ) (w : ℕ → Fin (carpiM n)) (a : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 0
  | b + 1 => fun q =>
      zExps n w a b q +
        if (a + b) % (carpiL n + 1) = carpiL n then
          letterExp n (w ((a + b) / (carpiL n + 1))).val q
        else 0

def zCnt (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => zCnt n a b + if (a + b) % (carpiL n + 1) = carpiL n then 1 else 0

lemma diagPsiPerm_zero (n : ℕ) (hn : 9 ≤ n) : diagPsiPerm n hn (fun _ => 0) = 1 := by
  ext ⟨i, hi⟩
  simp only [diagPsiPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply, diagPsiVal]
  split_ifs with hlt
  · rw [c4Val_zero _ _ _ (by omega) (by simp)]; omega
  · rfl

lemma blocksPerm_eq (n : ℕ) (hn : 9 ≤ n) (w : ℕ → Fin (carpiM n)) (a b : ℕ) :
    blocksPerm n hn w a b =
      (carpiYPerm n (by omega) ^ (a % (carpiL n + 1)))⁻¹ *
        diagPsiPerm n hn (zExps n w a b) *
        carpiYPerm n (by omega) ^ ((a + b) % (carpiL n + 1)) := by
  set Y := carpiYPerm n (by omega)
  set L := carpiL n
  have hYord : Y ^ (L + 1) = 1 := carpiYPerm_order n (by omega)
  induction b with
  | zero =>
    simp [blocksPerm, slice, zExps, diagPsiPerm_zero]
  | succ b ih =>
    have hsplit : slice (liftCarpi n w) (a * (n - 1)) ((b + 1) * (n - 1)) =
        slice (liftCarpi n w) (a * (n - 1)) (b * (n - 1)) ++
          slice (liftCarpi n w) ((a + b) * (n - 1)) (n - 1) := by
      have h1 : (b + 1) * (n - 1) = b * (n - 1) + (n - 1) := by ring
      have h2 : a * (n - 1) + b * (n - 1) = (a + b) * (n - 1) := by ring
      rw [h1, slice_add, h2]
    have hbp : blocksPerm n hn w a (b + 1) =
        blocksPerm n hn w a b * wordPerm n (by omega) (carpiBlock n w (a + b)) := by
      simp only [blocksPerm, hsplit, wordPerm_append, slice_carpiBlock n (by omega)]
    rw [hbp, ih]
    have hlt_mod : (a + b) % (carpiL n + 1) < carpiL n + 1 := Nat.mod_lt _ (by omega)
    by_cases hlt : (a + b) % (carpiL n + 1) < carpiL n
    · have hblk : wordPerm n (by omega) (carpiBlock n w (a + b)) = Y := by
        simp only [carpiBlock, if_pos hlt]; exact wordPerm_carpiY n (by omega)
      have hne : (a + b) % (carpiL n + 1) ≠ carpiL n := by omega
      have hmod1 : (a + (b + 1)) % (carpiL n + 1) = (a + b) % (carpiL n + 1) + 1 := by
        rw [show a + (b + 1) = (a + b) + 1 by omega]
        exact (div_mod_add_small (a + b) 1 (carpiL n + 1) (by omega)).2
      have hz : zExps n w a (b + 1) = zExps n w a b := by
        funext q; simp only [zExps, if_neg hne, Nat.add_zero]
      rw [hblk, hz, hmod1, pow_succ, mul_assoc, mul_assoc]
    · have heqL : (a + b) % (carpiL n + 1) = carpiL n := by omega
      have hblk : wordPerm n (by omega) (carpiBlock n w (a + b)) =
          Y * psiLetter n hn (w ((a + b) / (carpiL n + 1))).val := by
        simp only [carpiBlock, if_neg hlt]
        exact wordPerm_carpiZBlock n hn _
      have hmod1 : (a + (b + 1)) % (carpiL n + 1) = 0 := by
        have hdm := Nat.div_add_mod (a + b) (carpiL n + 1)
        have : a + (b + 1) = (carpiL n + 1) * ((a + b) / (carpiL n + 1) + 1) := by
          calc a + (b + 1) = (carpiL n + 1) * ((a + b) / (carpiL n + 1)) + (a + b) % (carpiL n + 1) + 1 := by omega
            _ = (carpiL n + 1) * ((a + b) / (carpiL n + 1)) + carpiL n + 1 := by rw [heqL]
            _ = (carpiL n + 1) * ((a + b) / (carpiL n + 1) + 1) := by ring
        rw [this, Nat.mul_mod_right]
      have hz : diagPsiPerm n hn (zExps n w a (b + 1)) =
          diagPsiPerm n hn (zExps n w a b) * psiLetter n hn (w ((a + b) / (carpiL n + 1))).val := by
        rw [psiLetter, diagPsiPerm_mul]
        congr 1; funext q; simp only [zExps, if_pos heqL]
      rw [hblk, heqL, hmod1, pow_zero, mul_one, hz]
      calc (Y ^ (a % (carpiL n + 1)))⁻¹ * diagPsiPerm n hn (zExps n w a b) * Y ^ (carpiL n) *
              (Y * psiLetter n hn (w ((a + b) / (carpiL n + 1))).val)
          = (Y ^ (a % (carpiL n + 1)))⁻¹ * diagPsiPerm n hn (zExps n w a b) * (Y ^ (carpiL n) * Y) *
              psiLetter n hn (w ((a + b) / (carpiL n + 1))).val := by group
        _ = (Y ^ (a % (carpiL n + 1)))⁻¹ * diagPsiPerm n hn (zExps n w a b) * (Y ^ (carpiL n + 1)) *
              psiLetter n hn (w ((a + b) / (carpiL n + 1))).val := by rw [← pow_succ]
        _ = (Y ^ (a % (carpiL n + 1)))⁻¹ * (diagPsiPerm n hn (zExps n w a b) *
              psiLetter n hn (w ((a + b) / (carpiL n + 1))).val) := by rw [hYord, mul_one, mul_assoc]

lemma zExps_last (n : ℕ) (w : ℕ → Fin (carpiM n)) (a b : ℕ) :
    zExps n w a b (carpiM n - 1) = zCnt n a b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [zExps, zCnt, ih]
    split_ifs
    · have hle : letterExp n (w ((a + b) / (carpiL n + 1))).val (carpiM n - 1) = 1 := by
        simp only [letterExp]
        split_ifs with h
        · omega
        · rfl
      rw [hle]
    · rfl

lemma zExps_le_zCnt (n : ℕ) (w : ℕ → Fin (carpiM n)) (a b q : ℕ) :
    zExps n w a b q ≤ zCnt n a b := by
  induction b with
  | zero => simp [zExps, zCnt]
  | succ b ih =>
    simp only [zExps, zCnt]
    split_ifs
    · have : letterExp n (w ((a + b) / (carpiL n + 1))).val q ≤ 1 := by
        simp only [letterExp]; split_ifs <;> omega
      omega
    · omega

lemma zCnt_le_of_lt (n a b k : ℕ) (hb : b ≤ k * (carpiL n + 1)) :
    zCnt n a b ≤ k := by
  -- Proof by induction on k using zCnt_add
  have hz_add : ∀ a0 x y, zCnt n a0 (x + y) = zCnt n a0 x + zCnt n (a0 + x) y := by
    intro a0 x y
    induction y with
    | zero => simp [zCnt]
    | succ y ih =>
      rw [← Nat.add_assoc, zCnt, ih, zCnt]
      simp only [Nat.add_assoc]
  have hz_le_one : ∀ a0 len, len ≤ carpiL n + 1 → zCnt n a0 len ≤ 1 := by
    intro a0 len hlen
    have hcnt : ∀ c d, c + d ≤ carpiL n + 1 →
        (∀ t < c, (a0 + t) % (carpiL n + 1) ≠ carpiL n) →
        zCnt n a0 (c + d) ≤ 1 := by
      intro c d hcd hno
      induction d generalizing c with
      | zero =>
        have hz0 : ∀ m, (∀ t < m, (a0 + t) % (carpiL n + 1) ≠ carpiL n) → zCnt n a0 m = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [zCnt, ihm (fun t ht => hm t (by omega)), hm m (by omega), ↓reduceIte]
        rw [Nat.add_zero, hz0 c hno]; omega
      | succ d ihd =>
        by_cases hhit : (a0 + c) % (carpiL n + 1) = carpiL n
        · -- Once we hit L at a0 + c, no subsequent t in [c+1, c+d] can hit L!
          have hz_rest : ∀ m, m ≤ d → zCnt n (a0 + c + 1) m = 0 := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
              simp only [zCnt, ihm (by omega)]
              have hne : (a0 + c + 1 + m) % (carpiL n + 1) ≠ carpiL n := by
                have hdm := Nat.div_add_mod (a0 + c) (carpiL n + 1)
                have h1 : a0 + c + 1 + m = (carpiL n + 1) * ((a0 + c) / (carpiL n + 1) + 1) + m := by
                  calc a0 + c + 1 + m = (carpiL n + 1) * ((a0 + c) / (carpiL n + 1)) +
                        (a0 + c) % (carpiL n + 1) + 1 + m := by omega
                    _ = (carpiL n + 1) * ((a0 + c) / (carpiL n + 1)) + carpiL n + 1 + m := by rw [hhit]
                    _ = (carpiL n + 1) * ((a0 + c) / (carpiL n + 1) + 1) + m := by ring
                rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                omega
              simp [hne]
          have hzc : zCnt n a0 c = 0 := by
            clear ihd hz_rest hhit
            induction c with
            | zero => rfl
            | succ c ihc =>
              simp only [zCnt, ihc (by omega) (fun t ht => hno t (by omega)), hno c (by omega), ↓reduceIte]
          rw [show c + (d + 1) = (c + 1) + d by omega, hz_add, zCnt, hzc,
              show a0 + (c + 1) = a0 + c + 1 by omega, hz_rest d (le_refl _), if_pos hhit]
        · have := ihd (c + 1) (by omega) (fun t ht => by
            by_cases htc : t = c
            · subst htc; exact hhit
            · exact hno t (by omega))
          rwa [show c + 1 + d = c + (d + 1) by omega] at this
    simpa using hcnt 0 len (by omega) (fun _ ht => by omega)
  induction k generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp [zCnt]
  | succ k ihk =>
    by_cases h1 : b ≤ carpiL n + 1
    · have := hz_le_one a b h1; omega
    · rw [show b = (carpiL n + 1) + (b - (carpiL n + 1)) by omega, hz_add]
      have hleft := hz_le_one a (carpiL n + 1) (le_refl _)
      have hmul_sub : b - (carpiL n + 1) ≤ k * (carpiL n + 1) := by
        have : (k + 1) * (carpiL n + 1) = k * (carpiL n + 1) + (carpiL n + 1) := by ring
        omega
      have hright := ihk (a + (carpiL n + 1)) (b - (carpiL n + 1)) hmul_sub
      omega

lemma zCnt_eq_one_of_period (n a : ℕ) : zCnt n a (carpiL n + 1) = 1 := by
  have hle := zCnt_le_of_lt n a (carpiL n + 1) 1 (by simp)
  have hge : 1 ≤ zCnt n a (carpiL n + 1) := by
    set t0 := (carpiL n + (carpiL n + 1) - a % (carpiL n + 1)) % (carpiL n + 1)
    have ht0 : t0 < carpiL n + 1 := Nat.mod_lt _ (by omega)
    have hhit : (a + t0) % (carpiL n + 1) = carpiL n := by
      have ha : a % (carpiL n + 1) < carpiL n + 1 := Nat.mod_lt _ (by omega)
      have h1 : (a + t0) % (carpiL n + 1) = (a % (carpiL n + 1) + t0) % (carpiL n + 1) := by
        rw [Nat.add_mod, Nat.mod_mod]
      rw [h1]
      have h2 : t0 = carpiL n - a % (carpiL n + 1) := by
        dsimp only [t0]
        have : carpiL n + (carpiL n + 1) - a % (carpiL n + 1) =
            (carpiL n + 1) + (carpiL n - a % (carpiL n + 1)) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h2, show a % (carpiL n + 1) + (carpiL n - a % (carpiL n + 1)) = carpiL n by omega,
          Nat.mod_eq_of_lt (by omega)]
    have hmono : ∀ m, t0 < m → 1 ≤ zCnt n a m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases htm : t0 = m
        · subst htm; simp only [zCnt, if_pos hhit]; omega
        · have := ihm (by omega); simp only [zCnt]; omega
    exact hmono (carpiL n + 1) ht0
  omega

lemma zExps_zero_unique (n : ℕ) (w : ℕ → Fin (carpiM n)) (a b : ℕ)
    (hcnt : 1 ≤ zCnt n a b) (q1 q2 : ℕ)
    (h1 : zExps n w a b q1 = 0) (h2 : zExps n w a b q2 = 0) : q1 = q2 := by
  induction b with
  | zero => simp [zCnt] at hcnt
  | succ b ih =>
    simp only [zExps] at h1 h2
    simp only [zCnt] at hcnt
    split_ifs at h1 h2 hcnt with hhit
    · have hl1 : letterExp n (w ((a + b) / (carpiL n + 1))).val q1 = 0 := by omega
      have hl2 : letterExp n (w ((a + b) / (carpiL n + 1))).val q2 = 0 := by omega
      simp only [letterExp] at hl1 hl2
      split_ifs at hl1 hl2
      all_goals omega
    · exact ih (by omega) (by omega) (by omega)

lemma perm_apply_inv {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- Fundamental fixed-point property: any block product fixes F_Y ∩ ({0..d-1} ∪ {rem 4, 5})! -/
lemma blocksPerm_fix_border (n : ℕ) (hn : 9 ≤ n) (w : ℕ → Fin (carpiM n)) (a b : ℕ)
    (x : Fin n) (hx_F : x.val < n - 1 ∧ x.val % 2 = (n - 1) % 2)
    (hx_out : x.val < carpiD n ∨ carpiD n + 6 * carpiM n ≤ x.val ∨
      (x.val - carpiD n) % 6 = 4 ∨ (x.val - carpiD n) % 6 = 5) :
    blocksPerm n hn w a b x = x := by
  rw [blocksPerm_eq n hn w a b, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hY1 := carpiYPerm_pow_fixed n (by omega) ((a + b) % (carpiL n + 1)) x hx_F.1 hx_F.2
  have hY2 := carpiYPerm_pow_fixed n (by omega) (a % (carpiL n + 1)) x hx_F.1 hx_F.2
  have hYinv : (carpiYPerm n (by omega) ^ (a % (carpiL n + 1)))⁻¹ x = x := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact hY2.symm
  have hD : diagPsiPerm n hn (zExps n w a b) x = x := by
    ext
    simp only [diagPsiPerm, Equiv.coe_fn_mk, diagPsiVal]
    split_ifs with hin
    · rcases hx_out with h1 | h2 | h4 | h5
      · omega
      · omega
      · rw [h4]; simp [c4Val]; omega
      · rw [h5]; simp [c4Val]; omega
    · rfl
  rw [hY1, hD, hYinv]

/-- Action of W = Y^{-u} * D * Y^v on any x in F_Y (since Y fixes F_Y, W(x) = Y^{-u}(D(x)))! -/
lemma blocksPerm_on_FY (n : ℕ) (hn : 9 ≤ n) (w : ℕ → Fin (carpiM n)) (a b : ℕ)
    (x : Fin n) (hx : x.val < n - 1 ∧ x.val % 2 = (n - 1) % 2) :
    blocksPerm n hn w a b x =
      (carpiYPerm n (by omega) ^ (a % (carpiL n + 1)))⁻¹
        (diagPsiPerm n hn (zExps n w a b) x) := by
  rw [blocksPerm_eq n hn w a b, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      carpiYPerm_pow_fixed n (by omega) _ x hx.1 hx.2]

/-- Y^r preserves M_Y (never maps into F_Y). -/
lemma carpiYPerm_pow_MY (n : ℕ) (hn : 4 ≤ n) (r : ℕ) (x : Fin n)
    (hx : ¬ (x.val < n - 1 ∧ x.val % 2 = (n - 1) % 2)) :
    ¬ ((carpiYPerm n hn ^ r) x).val < n - 1 ∨ ((carpiYPerm n hn ^ r) x).val % 2 ≠ (n - 1) % 2 := by
  by_contra h
  push Not at h
  have hfix := carpiYPerm_pow_fixed n hn r ((carpiYPerm n hn ^ r) x) h.1 h.2
  have hinj := (carpiYPerm n hn ^ r).injective
  have heq : (carpiYPerm n hn ^ r) x = x := by
    -- Actually apply inverse to hfix? No, (Y^r) fixes y := Y^r x -> Y^r y = y -> y = x!
    exact hinj hfix
  rw [heq] at h
  exact hx h

lemma carpiYPerm_inv_pow_MY (n : ℕ) (hn : 4 ≤ n) (r : ℕ) (x : Fin n)
    (hx : ¬ (x.val < n - 1 ∧ x.val % 2 = (n - 1) % 2)) :
    ¬ ((carpiYPerm n hn ^ r)⁻¹ x).val < n - 1 ∨ ((carpiYPerm n hn ^ r)⁻¹ x).val % 2 ≠ (n - 1) % 2 := by
  by_contra h
  push Not at h
  have hfix := carpiYPerm_pow_fixed n hn r ((carpiYPerm n hn ^ r)⁻¹ x) h.1 h.2
  rw [perm_apply_inv] at hfix
  rw [← hfix] at h
  exact hx h

/-- Helper: Y^u * Y^v = Y^(u + v), and Y^{-u} = Y^((L+1) - u % (L+1))! -/
lemma carpiYPerm_inv_pow_eq (n : ℕ) (hn : 4 ≤ n) (u : ℕ) (hu : u ≤ carpiL n + 1) :
    (carpiYPerm n hn ^ u)⁻¹ = carpiYPerm n hn ^ (carpiL n + 1 - u) := by
  rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.add_sub_of_le hu]
  exact carpiYPerm_order n hn

/-- Helper: on M_Y, Y^r(x) = x iff (L + 1) | r! -/
lemma carpiYPerm_pow_eq_self_iff (n : ℕ) (hn : 4 ≤ n) (r : ℕ) (x : Fin n)
    (hx : ¬ (x.val < n - 1 ∧ x.val % 2 = (n - 1) % 2)) :
    (carpiYPerm n hn ^ r) x = x ↔ (carpiL n + 1) ∣ r := by
  have hxlt : x.val < n := x.isLt
  have hq : mIdx n x.val < carpiL n + 1 := by simp only [mIdx, carpiL]; split_ifs <;> omega
  have hmv : mVal n (mIdx n x.val) = x.val := by
    simp only [mVal, mIdx, carpiL]; split_ifs <;> omega
  have hEq : x = ⟨mVal n (mIdx n x.val), mVal_lt n hn _ hq⟩ := by ext; exact hmv.symm
  have hmInj : ∀ q1 q2, q1 < carpiL n + 1 → q2 < carpiL n + 1 → mVal n q1 = mVal n q2 → q1 = q2 := by
    intro q1 q2 h1 h2 heq
    simp only [carpiL] at h1 h2
    simp only [mVal] at heq
    split_ifs at heq <;> omega
  rw [hEq, carpiYPerm_pow_mVal n hn r (mIdx n x.val) hq]
  constructor
  · intro heq
    have hval := congrArg Fin.val heq
    have hqeq := hmInj _ _ (Nat.mod_lt _ (by omega)) hq hval
    have hstep : (mIdx n x.val + r % (carpiL n + 1)) % (carpiL n + 1) = mIdx n x.val := by
      calc (mIdx n x.val + r % (carpiL n + 1)) % (carpiL n + 1)
          = ((mIdx n x.val + r * carpiL n) % (carpiL n + 1) + r % (carpiL n + 1)) % (carpiL n + 1) := by rw [hqeq]
        _ = (mIdx n x.val + r * carpiL n + r) % (carpiL n + 1) := (Nat.add_mod _ _ _).symm
        _ = (mIdx n x.val + r * (carpiL n + 1)) % (carpiL n + 1) := by congr 1; ring
        _ = mIdx n x.val := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    have hr0 : r % (carpiL n + 1) = 0 := by
      have hlt : r % (carpiL n + 1) < carpiL n + 1 := Nat.mod_lt _ (by omega)
      by_cases hsum : mIdx n x.val + r % (carpiL n + 1) < carpiL n + 1
      · rw [Nat.mod_eq_of_lt hsum] at hstep; omega
      · have hmod_sub : (mIdx n x.val + r % (carpiL n + 1)) % (carpiL n + 1) =
            mIdx n x.val + r % (carpiL n + 1) - (carpiL n + 1) := by
          have hsub : mIdx n x.val + r % (carpiL n + 1) =
              (carpiL n + 1) + (mIdx n x.val + r % (carpiL n + 1) - (carpiL n + 1)) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_sub] at hstep; omega
    exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨k, rfl⟩
    ext; dsimp only; congr 1
    have : mIdx n x.val + (carpiL n + 1) * k * carpiL n =
        mIdx n x.val + (carpiL n + 1) * (k * carpiL n) := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

lemma carpiYPerm_pow_mod (n : ℕ) (hn : 4 ≤ n) (r : ℕ) :
    carpiYPerm n hn ^ r = carpiYPerm n hn ^ (r % (carpiL n + 1)) := by
  have hdm := Nat.div_add_mod r (carpiL n + 1)
  conv_lhs => rw [← hdm, pow_add, pow_mul, carpiYPerm_order n hn, one_pow, one_mul]

lemma carpiYPerm_eq_shift_iff (n : ℕ) (hn : 4 ≤ n) (a b : ℕ) (x : Fin n)
    (hx : ¬ (x.val < n - 1 ∧ x.val % 2 = (n - 1) % 2)) :
    (carpiYPerm n hn ^ a) x = (carpiYPerm n hn ^ b) x ↔
      a % (carpiL n + 1) = b % (carpiL n + 1) := by
  rw [carpiYPerm_pow_mod n hn a, carpiYPerm_pow_mod n hn b]
  set r1 := a % (carpiL n + 1)
  set r2 := b % (carpiL n + 1)
  have hr1 : r1 < carpiL n + 1 := Nat.mod_lt _ (by omega)
  have hr2 : r2 < carpiL n + 1 := Nat.mod_lt _ (by omega)
  constructor
  · intro heq
    by_cases hle : r1 ≤ r2
    · have hdiff : (carpiYPerm n hn ^ (r2 - r1)) x = x := by
        apply (carpiYPerm n hn ^ r1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, heq]
      have hdvd := (carpiYPerm_pow_eq_self_iff n hn (r2 - r1) x hx).mp hdiff
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have : carpiL n + 1 ≤ (carpiL n + 1) * k := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hk0, Nat.mul_zero] at hk; omega
    · have hdiff : (carpiYPerm n hn ^ (r1 - r2)) x = x := by
        apply (carpiYPerm n hn ^ r2).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega), heq.symm]
      have hdvd := (carpiYPerm_pow_eq_self_iff n hn (r1 - r2) x hx).mp hdiff
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have : carpiL n + 1 ≤ (carpiL n + 1) * k := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hk0, Nat.mul_zero] at hk; omega
  · intro heq; rw [heq]

/-- Helper: Y(x + 2) = x for x >= 0 when x + 2 < h and x + 2 in M_Y. -/
lemma carpiYPerm_add_two (n : ℕ) (hn : 4 ≤ n) (x : ℕ) (hx : x + 2 < n - 1)
    (hpar : x % 2 ≠ (n - 1) % 2) :
    carpiYPerm n hn ⟨x + 2, by omega⟩ = ⟨x, by omega⟩ := by
  ext
  dsimp only [carpiYPerm, Equiv.coe_fn_mk]
  split_ifs <;> omega

/-- Helper: Y^{-u} * Y^v = Y^b when u = a % (L + 1) and v = (a + b) % (L + 1). -/
lemma carpiYPerm_inv_mul_pow (n : ℕ) (hn : 4 ≤ n) (a b : ℕ) :
    (carpiYPerm n hn ^ (a % (carpiL n + 1)))⁻¹ * carpiYPerm n hn ^ ((a + b) % (carpiL n + 1)) =
      carpiYPerm n hn ^ b := by
  set Y := carpiYPerm n hn
  set L := carpiL n
  have h1 : Y ^ (a % (L + 1)) * Y ^ b = Y ^ ((a + b) % (L + 1)) := by
    rw [← pow_add, carpiYPerm_pow_mod n hn (a % (L + 1) + b),
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [← h1, inv_mul_cancel_left]

lemma diagPsiPerm_apply_val (n : ℕ) (hn : 9 ≤ n) (e : ℕ → ℕ) (x : Fin n) :
    (diagPsiPerm n hn e x).val = diagPsiVal n e x.val := rfl

/-- Standalone helper for blocksPerm_shift_bound (avoids whnf slowdown on large contexts). -/
lemma blocksPerm_on_FY_cases (n : ℕ) (hn : 27 ≤ n) (w : ℕ → Fin (carpiM n)) (a b : ℕ)
    (x : Fin n) (hWx : (blocksPerm n (by omega) w a b x).val < n - 1)
    (hxh : x.val < n - 1) (hxpar : x.val % 2 = (n - 1) % 2) :
    (¬ (carpiD n ≤ x.val ∧ x.val < carpiD n + 6 * carpiM n) →
      (blocksPerm n (by omega) w a b x).val = x.val) ∧
    (carpiD n ≤ x.val ∧ x.val < carpiD n + 6 * carpiM n →
      let q := (x.val - carpiD n) / 6
      let rem := (x.val - carpiD n) % 6
      let e := zExps n w a b
      (rem = 4 → (blocksPerm n (by omega) w a b x).val = x.val) ∧
      (e q % 4 = 0 → (blocksPerm n (by omega) w a b x).val = x.val) ∧
      (rem = 2 → e q % 4 = 1 → (blocksPerm n (by omega) w a b x).val = x.val - 2) ∧
      (rem = 0 → e q % 4 = 1 → (blocksPerm n (by omega) w a b x).val % 2 ≠ (n - 1) % 2) ∧
      (e q % 4 = 2 → (rem = 0 ∨ rem = 2) → (blocksPerm n (by omega) w a b x).val % 2 ≠ (n - 1) % 2)) := by
  have hd := carpiD_bounds n (by omega)
  have hFY := blocksPerm_on_FY n (by omega) w a b x ⟨hxh, hxpar⟩
  have hFfix : ∀ y : Fin n, y.val < n - 1 → y.val % 2 = (n - 1) % 2 →
      (carpiYPerm n (by omega) ^ (a % (carpiL n + 1)))⁻¹ y = y := by
    intro y hy1 hy2
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (carpiYPerm_pow_fixed n (by omega) _ y hy1 hy2).symm
  refine ⟨?_, ?_⟩
  · intro hnot
    have hDx : diagPsiPerm n (by omega) (zExps n w a b) x = x := by
      ext; simp only [diagPsiPerm, Equiv.coe_fn_mk, diagPsiVal]; rw [if_neg hnot]
    rw [hFY, hDx, hFfix x hxh hxpar]
  · intro hin
    set q := (x.val - carpiD n) / 6
    set rem := (x.val - carpiD n) % 6
    have hDx_val : (diagPsiPerm n (by omega) (zExps n w a b) x).val =
        c4Val (carpiD n + 6 * q) rem (zExps n w a b q) := by
      simp only [diagPsiPerm, Equiv.coe_fn_mk, diagPsiVal, if_pos hin, q, rem]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hr4
      have hDx : diagPsiPerm n (by omega) (zExps n w a b) x = x := by
        ext; rw [hDx_val, hr4]; simp [c4Val]; omega
      rw [hFY, hDx, hFfix x hxh hxpar]
    · intro he0
      have hDx : diagPsiPerm n (by omega) (zExps n w a b) x = x := by
        ext; rw [hDx_val, c4Val_zero _ _ _ (by omega) he0]; omega
      rw [hFY, hDx, hFfix x hxh hxpar]
    · intro hr2 he1
      have hDx : (diagPsiPerm n (by omega) (zExps n w a b) x).val = x.val - 2 := by
        rw [hDx_val, hr2]; simp [c4Val, he1]; omega
      have hDx_F : (diagPsiPerm n (by omega) (zExps n w a b) x).val < n - 1 ∧
          (diagPsiPerm n (by omega) (zExps n w a b) x).val % 2 = (n - 1) % 2 := by omega
      rw [hFY, hFfix _ hDx_F.1 hDx_F.2, hDx]
    · intro hr0 he1
      have hDx : (diagPsiPerm n (by omega) (zExps n w a b) x).val = x.val + 1 := by
        rw [hDx_val, hr0]; simp [c4Val, he1]; omega
      have hMY := carpiYPerm_inv_pow_MY n (by omega) (a % (carpiL n + 1))
        (diagPsiPerm n (by omega) (zExps n w a b) x) (by omega)
      rw [← hFY] at hMY
      rcases hMY with h1 | h2
      · exfalso; exact h1 hWx
      · exact h2
    · intro he2 hrem02
      have hDx : (diagPsiPerm n (by omega) (zExps n w a b) x).val % 2 ≠ (n - 1) % 2 := by
        rcases hrem02 with hr | hr <;> (rw [hDx_val, hr]; simp [c4Val, he2]; omega)
      have hMY := carpiYPerm_inv_pow_MY n (by omega) (a % (carpiL n + 1))
        (diagPsiPerm n (by omega) (zExps n w a b) x) (by omega)
      rw [← hFY] at hMY
      rcases hMY with h1 | h2
      · exfalso; exact h1 hWx
      · exact h2

set_option maxHeartbeats 400000 in
/-- Lemma A (Uniform non-zero shift bound):
    If zCnt <= 2 and blocksPerm a b maps x -> x + Delta (Delta != 0, landing < h) on [x0, x0 + L_J),
    then L_J <= 3! Moreover if zCnt <= 1 and 2 <= b <= 3, then L_J <= 2! -/
lemma blocksPerm_shift_bound (n : ℕ) (hn : 27 ≤ n) (w : ℕ → Fin (carpiM n)) (a b : ℕ)
    (hz : zCnt n a b ≤ 2) (x0 L_J : ℕ) (hJ : x0 + L_J ≤ n - 1)
    (delta : ℤ) (hdelta : delta ≠ 0)
    (hmap : ∀ j (hj : j < L_J), ((blocksPerm n (by omega) w a b ⟨x0 + j, by omega⟩).val : ℤ) = (x0 + j : ℤ) + delta)
    (hmap_lt : ∀ j (hj : j < L_J), (blocksPerm n (by omega) w a b ⟨x0 + j, by omega⟩).val < n - 1) :
    L_J ≤ 3 ∧ (zCnt n a b ≤ 1 → 2 ≤ b → b ≤ 3 → L_J ≤ 2) := by
  have hd := carpiD_bounds n (by omega)
  set Y := carpiYPerm n (by omega)
  set D := diagPsiPerm n (by omega) (zExps n w a b)
  set e := zExps n w a b
  -- Step 1: No two elements x1 = x0 + j and x2 = x0 + j + 2 in F_Y can BOTH lie in [x0, x0 + L_J)!
  have hno_fix_z : ∀ (v : ℕ), (v : ℤ) = (v : ℤ) + delta → False := fun v hv => hdelta (by linarith)
  have hno_two_FY : ∀ j : ℕ, j + 2 < L_J → (x0 + j) % 2 = (n - 1) % 2 → False := by
    intro j hj2 hpar
    set x1 : Fin n := ⟨x0 + j, by omega⟩
    set x2 : Fin n := ⟨x0 + (j + 2), by omega⟩
    have hx1v : x1.val = x0 + j := rfl
    have hx2v : x2.val = x0 + (j + 2) := rfl
    have hm1 : ((blocksPerm n (by omega) w a b x1).val : ℤ) = (x0 + j : ℤ) + delta := hmap j (by omega)
    have hm2 : ((blocksPerm n (by omega) w a b x2).val : ℤ) = (x0 + (j + 2) : ℤ) + delta := hmap (j + 2) hj2
    have hlt1 : (blocksPerm n (by omega) w a b x1).val < n - 1 := hmap_lt j (by omega)
    have hlt2 : (blocksPerm n (by omega) w a b x2).val < n - 1 := hmap_lt (j + 2) hj2
    have hw1 := blocksPerm_on_FY_cases n hn w a b x1 hlt1 (by omega) (by omega)
    have hw2 := blocksPerm_on_FY_cases n hn w a b x2 hlt2 (by omega) (by omega)
    have hin1 : carpiD n ≤ x1.val ∧ x1.val < carpiD n + 6 * carpiM n := by
      by_contra hnot
      have h1 := hw1.1 hnot
      rw [h1, hx1v] at hm1
      exact hno_fix_z (x0 + j) (by simpa using hm1)
    have hin2 : carpiD n ≤ x2.val ∧ x2.val < carpiD n + 6 * carpiM n := by
      by_contra hnot
      have h2 := hw2.1 hnot
      rw [h2, hx2v] at hm2
      exact hno_fix_z (x0 + (j + 2)) (by simpa using hm2)
    have hinfo1 := hw1.2 hin1
    have hinfo2 := hw2.2 hin2
    clear hw1 hw2
    set q1 := (x1.val - carpiD n) / 6
    set r1 := (x1.val - carpiD n) % 6
    set q2 := (x2.val - carpiD n) / 6
    set r2 := (x2.val - carpiD n) % 6
    have hr1_even : r1 = 0 ∨ r1 = 2 ∨ r1 = 4 := by clear hinfo1 hinfo2 hmap hmap_lt; omega
    have hr2_even : r2 = 0 ∨ r2 = 2 ∨ r2 = 4 := by clear hinfo1 hinfo2 hmap hmap_lt; omega
    have hr1_ne4 : r1 ≠ 4 := fun h4 => by have h1 := hinfo1.1 h4; rw [h1, hx1v] at hm1; exact hno_fix_z (x0 + j) (by simpa using hm1)
    have hr2_ne4 : r2 ≠ 4 := fun h4 => by have h2 := hinfo2.1 h4; rw [h2, hx2v] at hm2; exact hno_fix_z (x0 + (j + 2)) (by simpa using hm2)
    have hr1_0 : r1 = 0 := by clear hinfo1 hinfo2 hmap hmap_lt; omega
    have hr2_2 : r2 = 2 := by clear hinfo1 hinfo2 hmap hmap_lt; omega
    have hq_eq : q2 = q1 := by clear hinfo1 hinfo2 hmap hmap_lt; omega
    have he_le : e q1 ≤ 2 := le_trans (zExps_le_zCnt n w a b q1) hz
    have he_ne0 : e q1 % 4 ≠ 0 := fun h0 => by have h1 := hinfo1.2.1 h0; rw [h1, hx1v] at hm1; exact hno_fix_z (x0 + j) (by simpa using hm1)
    have he12 : e q1 % 4 = 1 ∨ e q1 % 4 = 2 := by clear hinfo1 hinfo2 hmap hmap_lt; omega
    rcases he12 with he1 | he2
    · have hodd := hinfo1.2.2.2.1 hr1_0 he1
      have hm2_val := hinfo2.2.2.1 hr2_2 (by rw [hq_eq]; exact he1)
      rw [hm2_val, hx2v] at hm2
      clear hinfo1 hinfo2 hmap hmap_lt
      omega
    · have hodd := hinfo1.2.2.2.2 he2 (Or.inl hr1_0)
      clear hinfo1 hinfo2 hmap hmap_lt
      have hDx1 : diagPsiPerm n (by omega) (zExps n w a b) x1 = ⟨carpiD n + 6 * q1 + 3, by omega⟩ := by
        apply Fin.ext
        rw [diagPsiPerm_apply_val]
        simp only [diagPsiVal, if_pos hin1]
        have hq1' : (x1.val - carpiD n) / 6 = q1 := rfl
        have hr1' : (x1.val - carpiD n) % 6 = 0 := hr1_0
        have he2' : zExps n w a b q1 % 4 = 2 := he2
        rw [hq1', hr1']; simp only [c4Val, he2']
      have hDx2 : diagPsiPerm n (by omega) (zExps n w a b) x2 = ⟨carpiD n + 6 * q1 + 1, by omega⟩ := by
        apply Fin.ext
        rw [diagPsiPerm_apply_val]
        simp only [diagPsiVal, if_pos hin2]
        have hq2' : (x2.val - carpiD n) / 6 = q1 := hq_eq
        have hr2' : (x2.val - carpiD n) % 6 = 2 := hr2_2
        have he2' : zExps n w a b q1 % 4 = 2 := he2
        rw [hq2', hr2']; simp only [c4Val, he2']
      have hYrel : Y (diagPsiPerm n (by omega) (zExps n w a b) x1) =
          diagPsiPerm n (by omega) (zExps n w a b) x2 := by
        rw [hDx1, hDx2]
        exact carpiYPerm_add_two n (by omega) (carpiD n + 6 * q1 + 1) (by omega) (by omega)
      have hWrel : blocksPerm n (by omega) w a b x2 = Y (blocksPerm n (by omega) w a b x1) := by
        rw [blocksPerm_on_FY n (by omega) w a b x1 ⟨by omega, by omega⟩,
            blocksPerm_on_FY n (by omega) w a b x2 ⟨by omega, by omega⟩, ← hYrel]
        have hcomm : (Y ^ (a % (carpiL n + 1)))⁻¹ * Y = Y * (Y ^ (a % (carpiL n + 1)))⁻¹ := by
          have : Y * Y ^ (a % (carpiL n + 1)) = Y ^ (a % (carpiL n + 1)) * Y := by rw [← pow_succ', ← pow_succ]
          calc (Y ^ (a % (carpiL n + 1)))⁻¹ * Y
              = (Y ^ (a % (carpiL n + 1)))⁻¹ * (Y * Y ^ (a % (carpiL n + 1))) * (Y ^ (a % (carpiL n + 1)))⁻¹ := by group
            _ = (Y ^ (a % (carpiL n + 1)))⁻¹ * (Y ^ (a % (carpiL n + 1)) * Y) * (Y ^ (a % (carpiL n + 1)))⁻¹ := by rw [this]
            _ = Y * (Y ^ (a % (carpiL n + 1)))⁻¹ := by group
        rw [← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply]
      have hval2 := congrArg Fin.val hWrel
      dsimp only [Y, carpiYPerm, Equiv.coe_fn_mk] at hval2
      split_ifs at hval2 <;> omega
  constructor
  · by_contra hgt
    by_cases hp0 : x0 % 2 = (n - 1) % 2
    · exact hno_two_FY 0 (by omega) hp0
    · exact hno_two_FY 1 (by omega) (by omega)
  · intro hz1 hb2 hb3
    by_contra hgt
    have hL3 : 3 ≤ L_J := by omega
    have hp0_ne : x0 % 2 ≠ (n - 1) % 2 := fun hp0 => hno_two_FY 0 (by omega) hp0
    have hp1 : (x0 + 1) % 2 = (n - 1) % 2 := by omega
    set x1 : Fin n := ⟨x0 + 1, by omega⟩
    have hx1v : x1.val = x0 + 1 := rfl
    have hm1 := hmap 1 (by omega)
    have hlt1 := hmap_lt 1 (by omega)
    have hw1 := blocksPerm_on_FY_cases n hn w a b x1 hlt1 (by omega) (by omega)
    have hin1 : carpiD n ≤ x1.val ∧ x1.val < carpiD n + 6 * carpiM n := by
      by_contra hnot
      have h1 := hw1.1 hnot
      have hm1' : ((blocksPerm n (by omega) w a b x1).val : ℤ) = (x0 + 1 : ℤ) + delta := hm1
      rw [h1, hx1v] at hm1'; exact hno_fix_z (x0 + 1) (by simpa using hm1')
    have hinfo1 := hw1.2 hin1
    clear hw1
    set q1 := (x1.val - carpiD n) / 6
    set r1 := (x1.val - carpiD n) % 6
    have hr1_ne4 : r1 ≠ 4 := fun h4 => by
      have h1 := hinfo1.1 h4
      have hm1' : ((blocksPerm n (by omega) w a b x1).val : ℤ) = (x0 + 1 : ℤ) + delta := hm1
      rw [h1, hx1v] at hm1'; exact hno_fix_z (x0 + 1) (by simpa using hm1')
    have he_le1 : e q1 ≤ 1 := le_trans (zExps_le_zCnt n w a b q1) hz1
    have he_ne0 : e q1 % 4 ≠ 0 := fun h0 => by
      have h1 := hinfo1.2.1 h0
      have hm1' : ((blocksPerm n (by omega) w a b x1).val : ℤ) = (x0 + 1 : ℤ) + delta := hm1
      rw [h1, hx1v] at hm1'; exact hno_fix_z (x0 + 1) (by simpa using hm1')
    have he1 : e q1 % 4 = 1 := by omega
    have hr1_02 : r1 = 0 ∨ r1 = 2 := by omega
    have hx0_2 : x0 + 2 < n := by clear hinfo1 hm1 hlt1 hmap hmap_lt; omega
    set y1 : Fin n := ⟨x0, by exact lt_of_lt_of_le (by omega) (le_of_lt hx0_2)⟩
    set y2 : Fin n := ⟨x0 + 2, hx0_2⟩
    have hy1v : y1.val = x0 := rfl
    have hy2v : y2.val = x0 + 2 := rfl
    have hy1_MY : ¬ (y1.val < n - 1 ∧ y1.val % 2 = (n - 1) % 2) :=
      fun h => hp0_ne (by simpa [hy1v] using h.2)
    have hy2_MY : ¬ (y2.val < n - 1 ∧ y2.val % 2 = (n - 1) % 2) :=
      fun h => hp0_ne (by rw [hy2v, Nat.add_mod_right] at h; exact h.2)
    have hyrel : Y y2 = y1 := carpiYPerm_add_two n (by omega) x0 (by omega) hp0_ne
    set v := (a + b) % (carpiL n + 1)
    set u := a % (carpiL n + 1)
    set z1 : Fin n := (Y ^ v) y1
    set z2 : Fin n := (Y ^ v) y2
    have hzrel : Y z2 = z1 := by
      dsimp only [z1, z2]
      rw [← hyrel, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
    have hz1_MY : ¬ (z1.val < n - 1 ∧ z1.val % 2 = (n - 1) % 2) :=
      not_and_or.mpr (carpiYPerm_pow_MY n (by omega) v y1 hy1_MY)
    have hz2_MY : ¬ (z2.val < n - 1 ∧ z2.val % 2 = (n - 1) % 2) :=
      not_and_or.mpr (carpiYPerm_pow_MY n (by omega) v y2 hy2_MY)
    rcases hr1_02 with hr0 | hr2
    · have hodd := hinfo1.2.2.2.1 hr0 he1
      clear hinfo1
      have hpar_step : ∀ p q r : ℕ, p + 1 = q → q % 2 ≠ r % 2 → p % 2 = r % 2 := by omega
      have hpar_step2 : ∀ p q r : ℕ, p = q + 1 → q % 2 ≠ r % 2 → p % 2 = r % 2 := by omega
      have hWy1_F : (blocksPerm n (by omega) w a b y1).val < n - 1 ∧
          (blocksPerm n (by omega) w a b y1).val % 2 = (n - 1) % 2 := by
        have hm0 := hmap 0 (by omega); have hl0 := hmap_lt 0 (by omega)
        have hy1e : (⟨x0 + 0, by omega⟩ : Fin n) = y1 := Fin.ext (by simp [y1])
        have hx1e : (⟨x0 + 1, by omega⟩ : Fin n) = x1 := Fin.ext rfl
        rw [hy1e] at hm0 hl0
        have hm1' : ((blocksPerm n (by omega) w a b x1).val : ℤ) = (x0 + 1 : ℤ) + delta := by
          rw [← hx1e]; simpa only [Nat.cast_one] using hm1
        simp only [Nat.cast_zero, add_zero] at hm0
        have hdiff : ((blocksPerm n (by omega) w a b y1).val : ℤ) + 1 =
            ((blocksPerm n (by omega) w a b x1).val : ℤ) := by linarith
        exact ⟨hl0, hpar_step _ _ _ (by exact_mod_cast hdiff) hodd⟩
      have hWy2_F : (blocksPerm n (by omega) w a b y2).val < n - 1 ∧
          (blocksPerm n (by omega) w a b y2).val % 2 = (n - 1) % 2 := by
        have hm2 := hmap 2 (by omega); have hl2 := hmap_lt 2 (by omega)
        have hy2e : (⟨x0 + 2, by omega⟩ : Fin n) = y2 := Fin.ext rfl
        have hx1e : (⟨x0 + 1, by omega⟩ : Fin n) = x1 := Fin.ext rfl
        rw [hy2e] at hm2 hl2
        have hm1' : ((blocksPerm n (by omega) w a b x1).val : ℤ) = (x0 + 1 : ℤ) + delta := by
          rw [← hx1e]; simpa only [Nat.cast_one] using hm1
        simp only [Nat.cast_ofNat] at hm2
        have hdiff : ((blocksPerm n (by omega) w a b y2).val : ℤ) =
            ((blocksPerm n (by omega) w a b x1).val : ℤ) + 1 := by linarith
        exact ⟨hl2, hpar_step2 _ _ _ (by exact_mod_cast hdiff) hodd⟩
      clear hmap hmap_lt hm1 hlt1
      have hDz_in_FY : ∀ (y z : Fin n), z = (Y ^ v) y →
          (blocksPerm n (by omega) w a b y).val < n - 1 ∧ (blocksPerm n (by omega) w a b y).val % 2 = (n - 1) % 2 →
          (D z).val < n - 1 ∧ (D z).val % 2 = (n - 1) % 2 := by
        intro y z hz_eq hWyF
        have heq : D z = (Y ^ u) (blocksPerm n (by omega) w a b y) := by
          rw [hz_eq, blocksPerm_eq n (by omega) w a b, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              perm_apply_inv]
        rw [heq, carpiYPerm_pow_fixed n (by omega) u _ hWyF.1 hWyF.2]
        exact hWyF
      have hDz1 := hDz_in_FY y1 z1 rfl hWy1_F
      have hDz2 := hDz_in_FY y2 z2 rfl hWy2_F
      have honly3 : ∀ z : Fin n, ¬ (z.val < n - 1 ∧ z.val % 2 = (n - 1) % 2) →
          ((D z).val < n - 1 ∧ (D z).val % 2 = (n - 1) % 2) →
          carpiD n ≤ z.val ∧ z.val < carpiD n + 6 * carpiM n ∧ (z.val - carpiD n) % 6 = 3 := by
        intro z hzMY hDzF
        have hDzv : (D z).val = diagPsiVal n e z.val := diagPsiPerm_apply_val n (by omega) e z
        simp only [diagPsiVal] at hDzv
        split_ifs at hDzv with hin
        · have heq_le : e ((z.val - carpiD n) / 6) ≤ 1 := le_trans (zExps_le_zCnt n w a b _) hz1
          set cz := carpiD n + 6 * ((z.val - carpiD n) / 6)
          set rz := (z.val - carpiD n) % 6
          set ez := e ((z.val - carpiD n) / 6)
          have hcz_par : cz % 2 = (n - 1) % 2 := by
            clear * - hd; dsimp only [cz]; omega
          have hr_odd : rz = 1 ∨ rz = 3 ∨ rz = 5 := by
            clear * - hzMY hin hd; dsimp only [rz]; omega
          have he01 : ez % 4 = 0 ∨ ez % 4 = 1 := by
            clear * - heq_le; dsimp only [ez]; omega
          have hpar : c4Val cz rz ez % 2 = (n - 1) % 2 := by rw [← hDzv]; exact hDzF.2
          clear * - hr_odd he01 hpar hcz_par hin
          rcases hr_odd with hr | hr | hr <;> rcases he01 with h0 | h1
          · rw [hr] at hpar; simp only [c4Val, h0] at hpar; omega
          · rw [hr] at hpar; simp only [c4Val, h1] at hpar; omega
          · rw [hr] at hpar; simp only [c4Val, h0] at hpar; omega
          · exact ⟨hin.1, hin.2, hr⟩
          · rw [hr] at hpar; simp only [c4Val, h0] at hpar; omega
          · rw [hr] at hpar; simp only [c4Val, h1] at hpar; omega
        · exact absurd ⟨hDzv ▸ hDzF.1, hDzv ▸ hDzF.2⟩ hzMY
      have hz1_3 := honly3 z1 hz1_MY hDz1
      have hz2_3 := honly3 z2 hz2_MY hDz2
      have hY_z2 : (Y z2).val = z2.val - 2 := by
        dsimp only [Y, carpiYPerm, Equiv.coe_fn_mk]
        clear * - hz2_3 hd
        split_ifs <;> omega
      have hval_z := congrArg Fin.val hzrel
      clear * - hz1_3 hz2_3 hY_z2 hval_z hd
      omega
    · have hW1 := hinfo1.2.2.1 hr2 he1
      clear hinfo1
      have hdelta_m2 : delta = -2 := by
        have hx1e : (⟨x0 + 1, by omega⟩ : Fin n) = x1 := Fin.ext rfl
        have hm1' : ((blocksPerm n (by omega) w a b x1).val : ℤ) = (x0 + 1 : ℤ) + delta := by
          rw [← hx1e]; simpa only [Nat.cast_one] using hm1
        clear * - hW1 hm1' hx1v hin1 hd; omega
      have hy1_ge2 : 2 ≤ y1.val := by
        clear * - hy1v hx1v hin1 hd hr2; dsimp only [r1] at hr2; omega
      have hWy1 : blocksPerm n (by omega) w a b y1 = Y y1 := by
        ext
        have hm0 := hmap 0 (by omega)
        have hy1e : (⟨x0 + 0, by omega⟩ : Fin n) = y1 := Fin.ext (by simp [y1])
        rw [hy1e] at hm0
        simp only [Nat.cast_zero, add_zero] at hm0
        dsimp only [Y, carpiYPerm, Equiv.coe_fn_mk]
        clear * - hm0 hdelta_m2 hy1v hy1_ge2 hp0_ne hd hJ hL3
        split_ifs <;> omega
      have hWy2 : blocksPerm n (by omega) w a b y2 = Y y2 := by
        ext
        have hm2 := hmap 2 (by omega)
        have hy2e : (⟨x0 + 2, by omega⟩ : Fin n) = y2 := Fin.ext rfl
        rw [hy2e] at hm2
        simp only [Nat.cast_ofNat] at hm2
        dsimp only [Y, carpiYPerm, Equiv.coe_fn_mk]
        clear * - hm2 hdelta_m2 hy2v hy1v hy1_ge2 hp0_ne hd hJ hL3
        split_ifs <;> omega
      clear hmap hmap_lt hm1 hlt1
      have hDz_shift : ∀ (y z : Fin n), z = (Y ^ v) y →
          blocksPerm n (by omega) w a b y = Y y →
          (Y ^ (b - 1)) (D z) = z := by
        intro y z hz_eq hWy
        have h1 : (Y ^ u)⁻¹ (D z) = Y y := by
          rw [hz_eq, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
              ← blocksPerm_eq n (by omega) w a b, hWy]
        have h2 : D z = (Y ^ u) (Y y) := by
          rw [← h1, perm_apply_inv]
        have h3 : (Y ^ (b - 1)) (D z) = (Y ^ (b - 1) * Y ^ u * Y) y := by
          rw [h2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        rw [h3]
        have hpow : Y ^ (b - 1) * Y ^ u * Y = Y ^ v := by
          have hb_eq : b - 1 + 1 = b := by clear * - hb2; omega
          have hmul : Y ^ u * Y ^ b = Y ^ v := by
            have := carpiYPerm_inv_mul_pow n (by omega) a b
            rw [← this, mul_inv_cancel_left]
          calc Y ^ (b - 1) * Y ^ u * Y
              = Y ^ (b - 1 + u) * Y := by rw [← pow_add]
            _ = Y ^ (u + (b - 1)) * Y := by rw [Nat.add_comm (b - 1) u]
            _ = Y ^ u * Y ^ (b - 1) * Y := by rw [pow_add]
            _ = Y ^ u * (Y ^ (b - 1) * Y) := by rw [mul_assoc]
            _ = Y ^ u * Y ^ b := by rw [← pow_succ, hb_eq]
            _ = Y ^ v := hmul
        rw [hpow, hz_eq]
      have hDz1 := hDz_shift y1 z1 rfl hWy1
      have hDz2 := hDz_shift y2 z2 rfl hWy2
      have honly1 : ∀ z : Fin n, ¬ (z.val < n - 1 ∧ z.val % 2 = (n - 1) % 2) →
          (Y ^ (b - 1)) (D z) = z →
          b = 2 ∧ carpiD n ≤ z.val ∧ z.val < carpiD n + 6 * carpiM n ∧ (z.val - carpiD n) % 6 = 1 := by
        intro z hzMY hDz
        have hDz_MY : ¬ ((D z).val < n - 1 ∧ (D z).val % 2 = (n - 1) % 2) := by
          intro hF
          rw [carpiYPerm_pow_fixed n (by omega) _ (D z) hF.1 hF.2] at hDz
          rw [← hDz] at hzMY; exact hzMY hF
        have hDzv : (D z).val = diagPsiVal n e z.val := diagPsiPerm_apply_val n (by omega) e z
        simp only [diagPsiVal] at hDzv
        have hL14 : 14 ≤ carpiL n + 1 := by simp [carpiL]; clear * - hn; omega
        split_ifs at hDzv with hin
        · have heq_le : e ((z.val - carpiD n) / 6) ≤ 1 := le_trans (zExps_le_zCnt n w a b _) hz1
          set cz := carpiD n + 6 * ((z.val - carpiD n) / 6)
          set rz := (z.val - carpiD n) % 6
          set ez := e ((z.val - carpiD n) / 6)
          have hcz_z : cz + rz = z.val := by clear * - hin; dsimp only [cz, rz]; omega
          have hr_odd : rz = 1 ∨ rz = 3 ∨ rz = 5 := by clear * - hzMY hin hd; dsimp only [rz]; omega
          have he01 : ez % 4 = 0 ∨ ez % 4 = 1 := by clear * - heq_le; dsimp only [ez]; omega
          have hDz_c4 : (D z).val = c4Val cz rz ez := hDzv
          have hno_fix : D z ≠ z := by
            intro hfix
            rw [hfix] at hDz
            have hdvd := (carpiYPerm_pow_eq_self_iff n (by omega) (b - 1) z hzMY).mp hDz
            rcases hdvd with ⟨k, hk⟩
            have hk0 : k = 0 := by
              by_contra hne
              have : carpiL n + 1 ≤ (carpiL n + 1) * k := Nat.le_mul_of_pos_right _ (by clear * - hne; omega)
              clear * - this hk hb2 hb3 hL14; omega
            rw [hk0, Nat.mul_zero] at hk; clear * - hk hb2; omega
          rcases hr_odd with hr | hr | hr <;> rcases he01 with h0 | h1
          · exfalso; apply hno_fix; ext; rw [hDz_c4, hr]; simp only [c4Val, h0]; clear * - hcz_z hr; omega
          · have hDz_eq : Y (D z) = z := by
              have hval_add : (D z).val = z.val + 2 := by
                rw [hDz_c4, hr]; simp only [c4Val, h1]; clear * - hcz_z hr; omega
              have hDfin : D z = ⟨z.val + 2, by clear * - hval_add; omega⟩ := by ext; exact hval_add
              rw [hDfin]
              exact carpiYPerm_add_two n (by omega) z.val (by clear * - hin hr hd; omega) (by clear * - hin hr hd; omega)
            have hYeq : (Y ^ (b - 1)) (D z) = (Y ^ 1) (D z) := by rw [hDz, pow_one, hDz_eq]
            have hmod := (carpiYPerm_eq_shift_iff n (by omega) (b - 1) 1 (D z) hDz_MY).mp hYeq
            rw [Nat.mod_eq_of_lt (by clear * - hb2 hb3 hL14; omega : b - 1 < carpiL n + 1),
                Nat.mod_eq_of_lt (by clear * - hL14; omega : 1 < carpiL n + 1)] at hmod
            exact ⟨by clear * - hmod hb2; omega, hin.1, hin.2, hr⟩
          · exfalso; apply hno_fix; ext; rw [hDz_c4, hr]; simp only [c4Val, h0]; clear * - hcz_z hr; omega
          · exfalso; apply hDz_MY; rw [hDz_c4, hr]; simp only [c4Val, h1]; clear * - hcz_z hr hin hd; omega
          · exfalso; apply hno_fix; ext; rw [hDz_c4, hr]; simp only [c4Val, h0]; clear * - hcz_z hr; omega
          · exfalso; apply hno_fix; ext; rw [hDz_c4, hr]; simp only [c4Val, h1]; clear * - hcz_z hr; omega
        · exfalso
          have hfix : D z = z := by ext; exact hDzv
          rw [hfix] at hDz
          have hdvd := (carpiYPerm_pow_eq_self_iff n (by omega) (b - 1) z hzMY).mp hDz
          rcases hdvd with ⟨k, hk⟩
          have hk0 : k = 0 := by
            by_contra hne
            have : carpiL n + 1 ≤ (carpiL n + 1) * k := Nat.le_mul_of_pos_right _ (by clear * - hne; omega)
            clear * - this hk hb2 hb3 hL14; omega
          rw [hk0, Nat.mul_zero] at hk; clear * - hk hb2; omega
      have hz1_1 := honly1 z1 hz1_MY hDz1
      have hz2_1 := honly1 z2 hz2_MY hDz2
      have hY_z2 : (Y z2).val = z2.val - 2 := by
        dsimp only [Y, carpiYPerm, Equiv.coe_fn_mk]
        clear * - hz2_1 hd
        split_ifs <;> omega
      have hval_z := congrArg Fin.val hzrel
      clear * - hz1_1 hz2_1 hY_z2 hval_z hd
      omega

/-- Lemma B (Uniform fixed-interval bound when (L + 1) does not divide b, for ARBITRARY zCnt!):
    If blocksPerm a b fixes [x0, x0 + L_J) and (L + 1) does not divide b, then:
    (1) L_J <= 3 always;
    (2) if b % (L + 1) != 1 and b % (L + 1) != L, then L_J <= 1. -/
lemma blocksPerm_fix_nonmult (n : ℕ) (hn : 27 ≤ n) (w : ℕ → Fin (carpiM n)) (a b : ℕ)
    (hndvd : b % (carpiL n + 1) ≠ 0) (x0 L_J : ℕ) (hJ : x0 + L_J ≤ n - 1)
    (hfix : ∀ j (hj : j < L_J), blocksPerm n (by omega) w a b ⟨x0 + j, by omega⟩ = ⟨x0 + j, by omega⟩) :
    L_J ≤ 3 ∧ (b % (carpiL n + 1) ≠ 1 → b % (carpiL n + 1) ≠ carpiL n → L_J ≤ 1) := by
  have hd := carpiD_bounds n (by omega)
  set Y := carpiYPerm n (by omega)
  set D := diagPsiPerm n (by omega) (zExps n w a b)
  set e := zExps n w a b
  set u := a % (carpiL n + 1)
  set v := (a + b) % (carpiL n + 1)
  have hL14 : 14 ≤ carpiL n + 1 := by simp [carpiL]; omega
  -- For ANY x in [x0, x0 + L_J) ∩ M_Y, z = Y^v(x) satisfies Y^b(D z) = z!
  have hMY_cond : ∀ j (hj : j < L_J), (x0 + j) % 2 ≠ (n - 1) % 2 →
      let z := (Y ^ v) ⟨x0 + j, by omega⟩
      (b % (carpiL n + 1) = 1 ∧ carpiD n ≤ z.val ∧ z.val < carpiD n + 6 * carpiM n ∧ (z.val - carpiD n) % 6 = 1) ∨
      (b % (carpiL n + 1) = carpiL n ∧ carpiD n ≤ z.val ∧ z.val < carpiD n + 6 * carpiM n ∧ (z.val - carpiD n) % 6 = 3) := by
    intro j hj hpar
    set x : Fin n := ⟨x0 + j, by omega⟩
    have hxv : x.val = x0 + j := rfl
    set z : Fin n := (Y ^ v) x
    have hxMY : ¬ (x.val < n - 1 ∧ x.val % 2 = (n - 1) % 2) := by omega
    have hzMY : ¬ (z.val < n - 1 ∧ z.val % 2 = (n - 1) % 2) := by
      have h1 := carpiYPerm_pow_MY n (by omega) v x hxMY
      change ¬ z.val < n - 1 ∨ z.val % 2 ≠ (n - 1) % 2 at h1; omega
    have hDz_eq : (Y ^ b) (D z) = z := by
      have hfx := hfix j hj
      rw [blocksPerm_eq n (by omega) w a b, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hfx
      have h1 : D z = (Y ^ u) x := by
        change (Y ^ u)⁻¹ (D z) = x at hfx
        rw [← hfx, perm_apply_inv]
      have hmul : Y ^ b * Y ^ u = Y ^ v := by
        have := carpiYPerm_inv_mul_pow n (by omega) a b
        have hcomm : Y ^ b * Y ^ u = Y ^ u * Y ^ b := by rw [← pow_add, ← pow_add, Nat.add_comm]
        rw [hcomm, ← this, mul_inv_cancel_left]
      rw [h1, ← Equiv.Perm.mul_apply, hmul]
    have hDzMY : ¬ ((D z).val < n - 1 ∧ (D z).val % 2 = (n - 1) % 2) := by
      intro hF
      rw [carpiYPerm_pow_fixed n (by omega) b (D z) hF.1 hF.2] at hDz_eq
      rw [← hDz_eq] at hzMY; exact hzMY hF
    have hno_fix : D z ≠ z := by
      intro hf
      rw [hf] at hDz_eq
      have hdvd := (carpiYPerm_pow_eq_self_iff n (by omega) b z hzMY).mp hDz_eq
      exact hndvd (Nat.mod_eq_zero_of_dvd hdvd)
    have hDzv : (D z).val = diagPsiVal n e z.val := rfl
    simp only [diagPsiVal] at hDzv
    split_ifs at hDzv with hin
    · have hr_odd : (z.val - carpiD n) % 6 = 1 ∨ (z.val - carpiD n) % 6 = 3 ∨ (z.val - carpiD n) % 6 = 5 := by omega
      have he4 : e ((z.val - carpiD n) / 6) % 4 = 0 ∨ e ((z.val - carpiD n) / 6) % 4 = 1 ∨
          e ((z.val - carpiD n) / 6) % 4 = 2 ∨ e ((z.val - carpiD n) / 6) % 4 = 3 := by omega
      rcases hr_odd with hr | hr | hr <;> rcases he4 with h0 | h1 | h2 | h3
      · exfalso; apply hno_fix; ext; rw [hDzv, hr]; simp [c4Val, h0]; omega
      · have hYD : Y (D z) = z := by
          have hv2 : (D z).val = z.val + 2 := by rw [hDzv, hr]; simp [c4Val, h1]; omega
          have hfin : D z = ⟨z.val + 2, by omega⟩ := by ext; exact hv2
          rw [hfin]; exact carpiYPerm_add_two n (by omega) z.val (by omega) (by omega)
        have hYeq : (Y ^ b) (D z) = (Y ^ 1) (D z) := by rw [hDz_eq, pow_one, hYD]
        have hmod := (carpiYPerm_eq_shift_iff n (by omega) b 1 (D z) hDzMY).mp hYeq
        rw [Nat.mod_eq_of_lt (by omega : 1 < carpiL n + 1)] at hmod
        exact Or.inl ⟨hmod, hin.1, hin.2, hr⟩
      · exfalso; apply hDzMY; rw [hDzv, hr]; simp [c4Val, h2]; omega
      · exfalso; apply hDzMY; rw [hDzv, hr]; simp [c4Val, h3]; omega
      · exfalso; apply hno_fix; ext; rw [hDzv, hr]; simp [c4Val, h0]; omega
      · exfalso; apply hDzMY; rw [hDzv, hr]; simp [c4Val, h1]; omega
      · exfalso; apply hDzMY; rw [hDzv, hr]; simp [c4Val, h2]; omega
      · have hYD : D z = Y z := by
          ext; rw [hDzv, hr]; simp [c4Val, h3]; dsimp only [Y, carpiYPerm, Equiv.coe_fn_mk]; split_ifs <;> omega
        have hYeq : (Y ^ (b + 1)) z = (Y ^ 0) z := by
          rw [pow_succ, Equiv.Perm.mul_apply, ← hYD, hDz_eq, pow_zero, Equiv.Perm.one_apply]
        have hmod := (carpiYPerm_eq_shift_iff n (by omega) (b + 1) 0 z hzMY).mp hYeq
        have hbm : b % (carpiL n + 1) = carpiL n := by
          have hlt : b % (carpiL n + 1) < carpiL n + 1 := Nat.mod_lt _ (by omega)
          have hadd : (b + 1) % (carpiL n + 1) = (b % (carpiL n + 1) + 1) % (carpiL n + 1) := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < carpiL n + 1)]
          rw [hadd, Nat.zero_mod] at hmod
          by_cases hlt' : b % (carpiL n + 1) + 1 < carpiL n + 1
          · rw [Nat.mod_eq_of_lt hlt'] at hmod; omega
          · omega
        exact Or.inr ⟨hbm, hin.1, hin.2, hr⟩
      · exfalso; apply hno_fix; ext; rw [hDzv, hr]; simp [c4Val, h0]; omega
      · exfalso; apply hno_fix; ext; rw [hDzv, hr]; simp [c4Val, h1]; omega
      · exfalso; apply hno_fix; ext; rw [hDzv, hr]; simp [c4Val, h2]; omega
      · exfalso; apply hno_fix; ext; rw [hDzv, hr]; simp [c4Val, h3]; omega
    · exfalso; apply hno_fix; ext; exact hDzv
  -- Now prove both bounds!
  constructor
  · by_contra hgt
    have hex : ∃ j, j + 2 < L_J ∧ (x0 + j) % 2 ≠ (n - 1) % 2 := by
      by_cases hp0 : x0 % 2 ≠ (n - 1) % 2
      · exact ⟨0, by omega, hp0⟩
      · exact ⟨1, by omega, by omega⟩
    rcases hex with ⟨j, hj2, hpar⟩
    have hc1 := hMY_cond j (by omega) hpar
    have hc2 := hMY_cond (j + 2) hj2 (by omega)
    set z1 := (Y ^ v) ⟨x0 + j, by omega⟩
    set z2 := (Y ^ v) ⟨x0 + (j + 2), by omega⟩
    have hzrel : Y z2 = z1 := by
      dsimp only [z1, z2]
      have hfin : (⟨x0 + (j + 2), by omega⟩ : Fin n) = ⟨x0 + j + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, ← carpiYPerm_add_two n (by omega) (x0 + j) (by omega) hpar,
          ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
    have hval_z := congrArg Fin.val hzrel
    rcases hc1 with ⟨hb1, h1a, h1b, h1r⟩ | ⟨hbL, h1a, h1b, h1r⟩ <;>
    rcases hc2 with ⟨hb1', h2a, h2b, h2r⟩ | ⟨hbL', h2a, h2b, h2r⟩
    · change carpiD n ≤ z1.val at h1a; change z1.val < carpiD n + 6 * carpiM n at h1b; change (z1.val - carpiD n) % 6 = 1 at h1r
      change carpiD n ≤ z2.val at h2a; change z2.val < carpiD n + 6 * carpiM n at h2b; change (z2.val - carpiD n) % 6 = 1 at h2r
      have hYz2 : (Y z2).val = z2.val - 2 := by
        dsimp only [Y, carpiYPerm, Equiv.coe_fn_mk]; split_ifs <;> omega
      omega
    · omega
    · omega
    · change carpiD n ≤ z1.val at h1a; change z1.val < carpiD n + 6 * carpiM n at h1b; change (z1.val - carpiD n) % 6 = 3 at h1r
      change carpiD n ≤ z2.val at h2a; change z2.val < carpiD n + 6 * carpiM n at h2b; change (z2.val - carpiD n) % 6 = 3 at h2r
      have hYz2 : (Y z2).val = z2.val - 2 := by
        dsimp only [Y, carpiYPerm, Equiv.coe_fn_mk]; split_ifs <;> omega
      omega
  · intro hne1 hneL
    by_contra hgt
    have hex : ∃ j, j < L_J ∧ (x0 + j) % 2 ≠ (n - 1) % 2 := by
      by_cases hp0 : x0 % 2 ≠ (n - 1) % 2
      · exact ⟨0, by omega, hp0⟩
      · exact ⟨1, by omega, by omega⟩
    rcases hex with ⟨j, hj, hpar⟩
    rcases hMY_cond j hj hpar with ⟨h1, _⟩ | ⟨hL, _⟩
    · exact hne1 h1
    · exact hneL hL

/-- Helper: On F_Y, any contiguous interval [x0, x0 + L_J) fixed by blocksPerm a (L + 1)
    starting at 0 has L_J <= d + 6, and ending at h has L_J <= 3! -/
lemma blocksPerm_fix_period_bounds (n : ℕ) (hn : 27 ≤ n) (w : ℕ → Fin (carpiM n)) (a : ℕ)
    (x0 L_J : ℕ) (hJ : x0 + L_J ≤ n - 1)
    (hfix : ∀ j (hj : j < L_J), blocksPerm n (by omega) w a (carpiL n + 1) ⟨x0 + j, by omega⟩ = ⟨x0 + j, by omega⟩) :
    (x0 = 0 → L_J ≤ carpiD n + 6) ∧ (x0 + L_J = n - 1 → L_J ≤ 3) := by
  have hd := carpiD_bounds n (by omega)
  set e := zExps n w a (carpiL n + 1)
  have hzc : zCnt n a (carpiL n + 1) = 1 := zCnt_eq_one_of_period n a
  have hzero_of_in : ∀ j (hj : j < L_J), (x0 + j) % 2 = (n - 1) % 2 →
      carpiD n ≤ x0 + j → x0 + j < carpiD n + 6 * carpiM n →
      (x0 + j - carpiD n) % 6 = 0 ∨ (x0 + j - carpiD n) % 6 = 2 →
      e ((x0 + j - carpiD n) / 6) = 0 := by
    intro j hj hpar hd1 hd2 hr02
    have hle1 : e ((x0 + j - carpiD n) / 6) ≤ 1 := le_trans (zExps_le_zCnt n w a (carpiL n + 1) _) (by omega)
    by_contra hne0
    have he1 : e ((x0 + j - carpiD n) / 6) % 4 = 1 := by omega
    have hfx := hfix j hj
    set x : Fin n := ⟨x0 + j, by omega⟩
    have hxv : x.val = x0 + j := rfl
    rw [blocksPerm_on_FY n (by omega) w a (carpiL n + 1) x ⟨by omega, by omega⟩] at hfx
    have hYfix : (carpiYPerm n (by omega) ^ (a % (carpiL n + 1))) x = x :=
      carpiYPerm_pow_fixed n (by omega) _ x (by omega) (by omega)
    have hDx : diagPsiPerm n (by omega) e x = x := by
      have := congrArg (carpiYPerm n (by omega) ^ (a % (carpiL n + 1))) hfx
      rw [perm_apply_inv, hYfix] at this
      exact this
    have hval := congrArg Fin.val hDx
    simp only [diagPsiPerm, Equiv.coe_fn_mk, diagPsiVal, if_pos (And.intro (show carpiD n ≤ x.val by omega) (show x.val < carpiD n + 6 * carpiM n by omega))] at hval
    rw [hxv] at hval
    rcases hr02 with hr | hr <;> (rw [hr] at hval; simp [c4Val, he1] at hval; omega)
  have hlast_ne0 : e (carpiM n - 1) ≠ 0 := by
    have h1 := zExps_last n w a (carpiL n + 1)
    change e (carpiM n - 1) = zCnt n a (carpiL n + 1) at h1; omega
  have huniq : ∀ q1 q2, e q1 = 0 → e q2 = 0 → q1 = q2 :=
    zExps_zero_unique n w a (carpiL n + 1) (by omega)
  refine ⟨?_, ?_⟩
  · intro hx0
    subst hx0
    by_contra hgt
    have he0 := hzero_of_in (carpiD n) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have he1 := hzero_of_in (carpiD n + 6) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hq0 : (0 + carpiD n - carpiD n) / 6 = 0 := by omega
    have hq1 : (0 + (carpiD n + 6) - carpiD n) / 6 = 1 := by omega
    rw [hq0] at he0; rw [hq1] at he1
    have := huniq 0 1 he0 he1
    omega
  · intro hend
    by_contra hgt
    have he_last := hzero_of_in (n - 1 - 4 - x0) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hql : (x0 + (n - 1 - 4 - x0) - carpiD n) / 6 = carpiM n - 1 := by omega
    rw [hql] at he_last
    exact hlast_ne0 he_last

/-- Master block-reduction lemma: if u = slice (liftCarpi n w) i p fixes j < n - 1,
    express that purely in terms of full block products blocksPerm! -/
lemma carpi_stab_block_eq (n : ℕ) (hn : 9 ≤ n) (w : ℕ → Fin (carpiM n)) (i p : ℕ)
    (hp : n - 1 ≤ p) (j : ℕ) (hj : j < n - 1)
    (hfix : wordPerm n (by omega) (slice (liftCarpi n w) i p) ⟨j, by omega⟩ = ⟨j, by omega⟩) :
    let h := n - 1
    let a := i / h
    let s := i % h
    let a' := (i + p) / h
    let t := (i + p) % h
    let r := a' - a
    (∀ (_h1 : j + s < h) (_h2 : j + t < h), blocksPerm n hn w a r ⟨j + t, by omega⟩ = ⟨j + s, by omega⟩) ∧
    (∀ (_h1 : h ≤ j + s) (_h2 : j + t < h), blocksPerm n hn w (a + 1) (r - 1) ⟨j + t, by omega⟩ = ⟨j + s - h, by have := Nat.mod_lt i (by omega : 0 < h); omega⟩) ∧
    (∀ (_h1 : j + s < h) (_h2 : h ≤ j + t), blocksPerm n hn w a (r + 1) ⟨j + t - h, by have := Nat.mod_lt (i + p) (by omega : 0 < h); omega⟩ = ⟨j + s, by omega⟩) ∧
    (∀ (_h1 : h ≤ j + s) (_h2 : h ≤ j + t), blocksPerm n hn w (a + 1) r ⟨j + t - h, by have := Nat.mod_lt (i + p) (by omega : 0 < h); omega⟩ = ⟨j + s - h, by have := Nat.mod_lt i (by omega : 0 < h); omega⟩) := by
  set a := i / (n - 1)
  set s := i % (n - 1)
  set a' := (i + p) / (n - 1)
  set t := (i + p) % (n - 1)
  set r := a' - a
  have hh : 0 < n - 1 := by omega
  have hs : s < n - 1 := Nat.mod_lt i hh
  have ht : t < n - 1 := Nat.mod_lt (i + p) hh
  have hi_eq : a * (n - 1) + s = i := by have := Nat.div_add_mod i (n - 1); rw [Nat.mul_comm]; exact this
  have hip_eq : a' * (n - 1) + t = i + p := by have := Nat.div_add_mod (i + p) (n - 1); rw [Nat.mul_comm]; exact this
  have hr1 : 1 ≤ r := by
    have : a * (n - 1) + (n - 1) ≤ a' * (n - 1) + t := by omega
    by_contra hlt; have : a' ≤ a := by omega
    have : a' * (n - 1) ≤ a * (n - 1) := Nat.mul_le_mul_right (n - 1) this
    omega
  have ha'_eq : a + r = a' := by omega
  have hsp : s + p = r * (n - 1) + t := by
    have : a * (n - 1) + (s + p) = a * (n - 1) + (r * (n - 1) + t) := by
      calc a * (n - 1) + (s + p) = (a * (n - 1) + s) + p := by omega
        _ = i + p := by rw [hi_eq]
        _ = a' * (n - 1) + t := hip_eq.symm
        _ = (a + r) * (n - 1) + t := by rw [ha'_eq]
        _ = a * (n - 1) + (r * (n - 1) + t) := by ring
    omega
  have htake_s : slice (liftCarpi n w) (a * (n - 1)) s = (carpiBlock n w a).take s := by
    rw [← slice_carpiBlock n (by omega) w a]
    have hsplit : slice (liftCarpi n w) (a * (n - 1)) (n - 1) =
        slice (liftCarpi n w) (a * (n - 1)) s ++ slice (liftCarpi n w) (a * (n - 1) + s) (n - 1 - s) := by
      rw [← slice_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have htake_t : slice (liftCarpi n w) (a' * (n - 1)) t = (carpiBlock n w a').take t := by
    rw [← slice_carpiBlock n (by omega) w a']
    have hsplit : slice (liftCarpi n w) (a' * (n - 1)) (n - 1) =
        slice (liftCarpi n w) (a' * (n - 1)) t ++ slice (liftCarpi n w) (a' * (n - 1) + t) (n - 1 - t) := by
      rw [← slice_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hperm_eq : wordPerm n (by omega) ((carpiBlock n w a).take s) *
        wordPerm n (by omega) (slice (liftCarpi n w) i p) =
      blocksPerm n hn w a r * wordPerm n (by omega) ((carpiBlock n w a').take t) := by
    have hL : slice (liftCarpi n w) (a * (n - 1)) (s + p) =
        (carpiBlock n w a).take s ++ slice (liftCarpi n w) i p := by
      rw [slice_add, hi_eq, htake_s]
    have hR : slice (liftCarpi n w) (a * (n - 1)) (r * (n - 1) + t) =
        slice (liftCarpi n w) (a * (n - 1)) (r * (n - 1)) ++ (carpiBlock n w a').take t := by
      rw [slice_add, show a * (n - 1) + r * (n - 1) = a' * (n - 1) by rw [← Nat.add_mul, ha'_eq], htake_t]
    rw [hsp] at hL
    have heq := hL.symm.trans hR
    have hwp := congrArg (wordPerm n (by omega)) heq
    simpa only [blocksPerm, wordPerm_append] using hwp
  have happ : wordPerm n (by omega) ((carpiBlock n w a).take s) ⟨j, by omega⟩ =
      blocksPerm n hn w a r (wordPerm n (by omega) ((carpiBlock n w a').take t) ⟨j, by omega⟩) := by
    have := congrArg (fun f : Equiv.Perm (Fin n) => f ⟨j, by omega⟩) hperm_eq
    simpa [Equiv.Perm.mul_apply, hfix] using this
  rw [wordPerm_take_eq (by omega) (carpiBlock n w a) (carpiBlock_length n w a) s j hs hj,
      wordPerm_take_eq (by omega) (carpiBlock n w a') (carpiBlock_length n w a') t j ht hj] at happ
  have hbp_succ_left : blocksPerm n hn w a r =
      wordPerm n (by omega) (carpiBlock n w a) * blocksPerm n hn w (a + 1) (r - 1) := by
    have h1 : r * (n - 1) = (n - 1) + (r - 1) * (n - 1) := by
      calc r * (n - 1) = (1 + (r - 1)) * (n - 1) := by rw [Nat.add_sub_of_le hr1]
        _ = (n - 1) + (r - 1) * (n - 1) := by ring
    have h2 : a * (n - 1) + (n - 1) = (a + 1) * (n - 1) := by ring
    simp only [blocksPerm, h1, slice_add, h2, wordPerm_append, slice_carpiBlock n (by omega)]
  have hbp_succ_right : blocksPerm n hn w a (r + 1) =
      blocksPerm n hn w a r * wordPerm n (by omega) (carpiBlock n w a') := by
    have h1 : (r + 1) * (n - 1) = r * (n - 1) + (n - 1) := by ring
    have h2 : a * (n - 1) + r * (n - 1) = a' * (n - 1) := by rw [← Nat.add_mul, ha'_eq]
    simp only [blocksPerm, h1, slice_add, h2, wordPerm_append, slice_carpiBlock n (by omega)]
  have hbp_both : blocksPerm n hn w a r * wordPerm n (by omega) (carpiBlock n w a') =
      wordPerm n (by omega) (carpiBlock n w a) * blocksPerm n hn w (a + 1) r := by
    rw [← hbp_succ_right]
    have h1 : (r + 1) * (n - 1) = (n - 1) + r * (n - 1) := by ring
    have h2 : a * (n - 1) + (n - 1) = (a + 1) * (n - 1) := by ring
    simp only [blocksPerm, h1, slice_add, h2, wordPerm_append, slice_carpiBlock n (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; rw [dif_pos h1, dif_pos h2] at happ; exact happ.symm
  · intro h1 h2
    rw [dif_neg (by omega), dif_pos h2, hbp_succ_left, Equiv.Perm.mul_apply] at happ
    exact ((wordPerm n (by omega) (carpiBlock n w a)).injective happ).symm
  · intro h1 h2
    rw [dif_pos h1, dif_neg (by omega), ← Equiv.Perm.mul_apply, ← hbp_succ_right] at happ
    exact happ.symm
  · intro h1 h2
    rw [dif_neg (by omega), dif_neg (by omega), ← Equiv.Perm.mul_apply, hbp_both,
        Equiv.Perm.mul_apply] at happ
    exact ((wordPerm n (by omega) (carpiBlock n w a)).injective happ).symm

/-- Border no-wrap lemma: for ANY k-stabilizer (3 <= k <= n - 1, p >= n - 1) with s != t,
    neither [s, s + k) nor [t, t + k) can wrap past h = n - 1! -/
lemma carpi_no_wrap_of_stab (n : ℕ) (hn : 27 ≤ n) (w : ℕ → Fin (carpiM n))
    (i p k : ℕ) (hk3 : 3 ≤ k) (hkh : k ≤ n - 1) (hp1 : n - 1 ≤ p)
    (hstab : IsStab n (by omega) k (slice (liftCarpi n w) i p))
    (hst : i % (n - 1) ≠ (i + p) % (n - 1)) :
    k ≤ n - 1 - i % (n - 1) ∧ k ≤ n - 1 - (i + p) % (n - 1) := by
  have hd := carpiD_bounds n (by omega)
  set a := i / (n - 1)
  set s := i % (n - 1)
  set a' := (i + p) / (n - 1)
  set t := (i + p) % (n - 1)
  set r := a' - a
  have hh : 0 < n - 1 := by omega
  have hs : s < n - 1 := Nat.mod_lt i hh
  have ht : t < n - 1 := Nat.mod_lt (i + p) hh
  have hblk := fun j (hj : j < k) =>
    carpi_stab_block_eq n (by omega) w i p hp1 j (by omega) (hstab j hj (by omega))
  by_contra hbad
  by_cases hst_lt : s < t
  · have hlt_k : n - 1 - t < k := by omega
    by_cases hpar_h : (n - 1) % 2 = 0
    · have hj2 := (hblk (n - 1 - t) hlt_k).2.2.1 (by omega) (by omega)
      have hfin0 : (⟨n - 1 - t + t - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hfix0 := blocksPerm_fix_border n (by omega) w a (r + 1) ⟨0, by omega⟩
        ⟨by simp; omega, by simp; omega⟩ (Or.inl (by simp; omega))
      rw [hfin0, hfix0] at hj2
      have hv := congrArg Fin.val hj2; dsimp only at hv; omega
    · by_cases hht2 : 2 ≤ n - 1 - t
      · have hj1 := (hblk (n - 1 - t - 2) (by omega)).1 (by omega) (by omega)
        have hfin : (⟨n - 1 - t - 2 + t, by omega⟩ : Fin n) = ⟨n - 1 - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hfixh := blocksPerm_fix_border n (by omega) w a r ⟨n - 1 - 2, by omega⟩
          ⟨by simp; omega, by simp; omega⟩ (Or.inr (Or.inr (Or.inl (by simp; omega))))
        rw [hfin, hfixh] at hj1
        have hv := congrArg Fin.val hj1; dsimp only at hv; omega
      · have ht_eq : t = n - 2 := by omega
        by_cases hs2 : 2 + s < n - 1
        · have hj2 := (hblk 2 (by omega)).2.2.1 (by omega) (by omega)
          have hfin1 : (⟨2 + t - (n - 1), by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hfix1 := blocksPerm_fix_border n (by omega) w a (r + 1) ⟨1, by omega⟩
            ⟨by simp; omega, by simp; omega⟩ (Or.inl (by simp; omega))
          rw [hfin1, hfix1] at hj2
          have hv := congrArg Fin.val hj2; dsimp only at hv; omega
        · have hj3 := (hblk 2 (by omega)).2.2.2 (by omega) (by omega)
          have hfin1 : (⟨2 + t - (n - 1), by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hfix1 := blocksPerm_fix_border n (by omega) w (a + 1) r ⟨1, by omega⟩
            ⟨by simp; omega, by simp; omega⟩ (Or.inl (by simp; omega))
          rw [hfin1, hfix1] at hj3
          have hv := congrArg Fin.val hj3; dsimp only at hv; omega
  · have hts : t < s := by omega
    have hlt_k : n - 1 - s < k := by omega
    by_cases hpar_h : (n - 1) % 2 = 0
    · have hj2 := (hblk (n - 1 - s) hlt_k).2.1 (by omega) (by omega)
      have hfin0 : (⟨n - 1 - s + s - (n - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hfix0 := blocksPerm_fix_border n (by omega) w (a + 1) (r - 1) ⟨0, by omega⟩
        ⟨by simp; omega, by simp; omega⟩ (Or.inl (by simp; omega))
      rw [hfin0, ← hfix0] at hj2
      have hv := congrArg Fin.val ((blocksPerm n (by omega) w (a + 1) (r - 1)).injective hj2)
      dsimp only at hv; omega
    · by_cases hhs2 : 2 ≤ n - 1 - s
      · have hj1 := (hblk (n - 1 - s - 2) (by omega)).1 (by omega) (by omega)
        have hfinh : (⟨n - 1 - s - 2 + s, by omega⟩ : Fin n) = ⟨n - 1 - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hfixh := blocksPerm_fix_border n (by omega) w a r ⟨n - 1 - 2, by omega⟩
          ⟨by simp; omega, by simp; omega⟩ (Or.inr (Or.inr (Or.inl (by simp; omega))))
        rw [hfinh, ← hfixh] at hj1
        have hv := congrArg Fin.val ((blocksPerm n (by omega) w a r).injective hj1)
        dsimp only at hv; omega
      · have hs_eq : s = n - 2 := by omega
        by_cases ht2 : 2 + t < n - 1
        · have hj2 := (hblk 2 (by omega)).2.1 (by omega) (by omega)
          have hfin1 : (⟨2 + s - (n - 1), by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hfix1 := blocksPerm_fix_border n (by omega) w (a + 1) (r - 1) ⟨1, by omega⟩
            ⟨by simp; omega, by simp; omega⟩ (Or.inl (by simp; omega))
          rw [hfin1, ← hfix1] at hj2
          have hv := congrArg Fin.val ((blocksPerm n (by omega) w (a + 1) (r - 1)).injective hj2)
          dsimp only at hv; omega
        · have hj3 := (hblk 2 (by omega)).2.2.2 (by omega) (by omega)
          have hfin1 : (⟨2 + s - (n - 1), by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hfix1 := blocksPerm_fix_border n (by omega) w (a + 1) r ⟨1, by omega⟩
            ⟨by simp; omega, by simp; omega⟩ (Or.inl (by simp; omega))
          rw [hfin1, ← hfix1] at hj3
          have hv := congrArg Fin.val ((blocksPerm n (by omega) w (a + 1) r).injective hj3)
          dsimp only at hv; omega

/-- COMPUTATION-FREE PROPOSITION 7.3 (PURITY VERSION, ALL n >= 27!):
    For EVERY n >= 27 and EVERY word w : Nat -> Fin (carpiM n), liftCarpi n w has NO k-stabilizer
    of length h <= p <= k * h for ANY 2 <= k <= h! -/
theorem carpi_no_stab (n : ℕ) (hn : 27 ≤ n) (w : ℕ → Fin (carpiM n))
    (i p k : ℕ) (hk2 : 2 ≤ k) (hkh : k ≤ n - 1) (hp1 : n - 1 ≤ p) (hp2 : p ≤ k * (n - 1)) :
    ¬ IsStab n (by omega) k (slice (liftCarpi n w) i p) := by
  intro hstab
  have hd := carpiD_bounds n (by omega)
  by_cases hp2h : p ≤ 2 * (n - 1)
  · exact no_stab_2_of_no_00_111 n (by omega) (liftCarpi n w)
      (liftCarpi_no_00 n (by omega) w) (liftCarpi_no_111 n (by omega) w)
      i p hp1 hp2h (fun j hj hjn => hstab j (by omega) hjn)
  have hk3 : 3 ≤ k := by
    by_contra hlt; have hk_eq : k = 2 := by omega
    subst hk_eq; omega
  set a := i / (n - 1)
  set s := i % (n - 1)
  set a' := (i + p) / (n - 1)
  set t := (i + p) % (n - 1)
  set r := a' - a
  have hh : 0 < n - 1 := by omega
  have hs : s < n - 1 := Nat.mod_lt i hh
  have ht : t < n - 1 := Nat.mod_lt (i + p) hh
  have hi_eq : a * (n - 1) + s = i := by have := Nat.div_add_mod i (n - 1); rw [Nat.mul_comm]; exact this
  have hip_eq : a' * (n - 1) + t = i + p := by have := Nat.div_add_mod (i + p) (n - 1); rw [Nat.mul_comm]; exact this
  have ha_le : a ≤ a' := by
    by_contra hlt
    have : (a' + 1) * (n - 1) ≤ a * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
    have : (a' + 1) * (n - 1) = a' * (n - 1) + (n - 1) := by ring
    omega
  have hsp : s + p = r * (n - 1) + t := by
    have h1 : a * (n - 1) ≤ a' * (n - 1) := Nat.mul_le_mul_right (n - 1) ha_le
    have h2 : r * (n - 1) = a' * (n - 1) - a * (n - 1) := Nat.sub_mul a' a (n - 1)
    omega
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have : r * (n - 1) ≤ 1 * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
    omega
  have hr_le_k : r ≤ k := by
    by_contra hlt
    have : (k + 1) * (n - 1) ≤ r * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
    have : (k + 1) * (n - 1) = k * (n - 1) + (n - 1) := by ring
    omega
  have hr_le_h : r ≤ n - 1 := le_trans hr_le_k hkh
  have h2L : (n - 1) + 1 < 2 * (carpiL n + 1) := by simp [carpiL]; omega
  have hd9 : carpiD n + 9 < carpiL n + 1 := by simp only [carpiD, carpiM, carpiL]; omega
  have hblk := fun j (hj : j < k) =>
    carpi_stab_block_eq n (by omega) w i p hp1 j (by omega) (hstab j hj (by omega))
  by_cases hst : s = t
  · have hpr : p = r * (n - 1) := by omega
    set L1 := min k (n - 1 - s)
    set L3 := k - L1
    have hL1_fix : ∀ j (hj : j < L1), blocksPerm n (by omega) w a r ⟨s + j, by omega⟩ = ⟨s + j, by omega⟩ := by
      intro j hj
      have h0 := (hblk j (by omega)).1 (by omega) (by omega)
      have hfin1 : (⟨j + t, by omega⟩ : Fin n) = ⟨s + j, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hfin2 : (⟨j + s, by omega⟩ : Fin n) = ⟨s + j, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin1, hfin2] at h0; exact h0
    have hL3_fix : ∀ j (hj : j < L3), blocksPerm n (by omega) w (a + 1) r ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
      intro j hj
      have h0 := (hblk (L1 + j) (by omega)).2.2.2 (by omega) (by omega)
      have hfin1 : (⟨L1 + j + t - (n - 1), by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hfin2 : (⟨L1 + j + s - (n - 1), by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin1, hfin2] at h0; exact h0
    by_cases hrmod : r % (carpiL n + 1) = 0
    · have hrL : r = carpiL n + 1 := by
        have hdm := Nat.div_add_mod r (carpiL n + 1)
        have hq_ge1 : 1 ≤ r / (carpiL n + 1) := by
          by_contra h0
          have hq0 : r / (carpiL n + 1) = 0 := Nat.eq_zero_of_not_pos h0
          rw [hq0, Nat.mul_zero, hrmod] at hdm; omega
        have hq_le1 : r / (carpiL n + 1) ≤ 1 := by
          by_contra h2
          have : 2 * (carpiL n + 1) ≤ (carpiL n + 1) * (r / (carpiL n + 1)) := by
            rw [Nat.mul_comm (carpiL n + 1)]; exact Nat.mul_le_mul_right _ (by omega)
          omega
        have hq1 : r / (carpiL n + 1) = 1 := by omega
        rw [hq1, Nat.mul_one, hrmod] at hdm; omega
      rw [hrL] at hL1_fix hL3_fix hr_le_k
      by_cases hwrap : k ≤ n - 1 - s
      · have hfix1 : ∀ j (hj : j < k), blocksPerm n (by omega) w a (carpiL n + 1) ⟨s + j, by omega⟩ = ⟨s + j, by omega⟩ := by
          intro j hj; exact hL1_fix j (by omega)
        have hzc : zCnt n a (carpiL n + 1) = 1 := zCnt_eq_one_of_period n a
        have huniq := zExps_zero_unique n w a (carpiL n + 1) (by omega)
        have hzero : ∀ x, s ≤ x → x < s + k → x % 2 = (n - 1) % 2 →
            carpiD n ≤ x → x < carpiD n + 6 * carpiM n →
            (x - carpiD n) % 6 = 0 ∨ (x - carpiD n) % 6 = 2 →
            zExps n w a (carpiL n + 1) ((x - carpiD n) / 6) = 0 := by
          intro x hx1 hx2 hpar hd1 hd2 hr02
          have hfx := hfix1 (x - s) (by omega)
          have hfinx : (⟨s + (x - s), by omega⟩ : Fin n) = ⟨x, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfinx] at hfx
          rw [blocksPerm_on_FY n (by omega) w a (carpiL n + 1) ⟨x, by omega⟩ ⟨by simp; omega, by simp; omega⟩] at hfx
          have hYfix := carpiYPerm_pow_fixed n (by omega) (a % (carpiL n + 1)) ⟨x, by omega⟩ (by simp; omega) (by simp; omega)
          have hDx : diagPsiPerm n (by omega) (zExps n w a (carpiL n + 1)) ⟨x, by omega⟩ = ⟨x, by omega⟩ := by
            have := congrArg (carpiYPerm n (by omega) ^ (a % (carpiL n + 1))) hfx
            rw [perm_apply_inv, hYfix] at this; exact this
          have hle1 : zExps n w a (carpiL n + 1) ((x - carpiD n) / 6) ≤ 1 :=
            le_trans (zExps_le_zCnt n w a (carpiL n + 1) _) (by omega)
          by_contra hne0
          have he1 : zExps n w a (carpiL n + 1) ((x - carpiD n) / 6) % 4 = 1 := by omega
          have hval := congrArg Fin.val hDx
          simp only [diagPsiPerm, Equiv.coe_fn_mk, diagPsiVal, if_pos (And.intro hd1 hd2)] at hval
          rcases hr02 with hr | hr <;> (rw [hr] at hval; simp [c4Val, he1] at hval; omega)
        by_cases hsd : s ≤ carpiD n
        · have he0 := hzero (carpiD n) hsd (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
          have he1 := hzero (carpiD n + 6) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
          have hq0 : (carpiD n - carpiD n) / 6 = 0 := by omega
          have hq1 : (carpiD n + 6 - carpiD n) / 6 = 1 := by omega
          rw [hq0] at he0; rw [hq1] at he1
          have := huniq 0 1 he0 he1; omega
        · set q0 := (s - carpiD n + 5) / 6
          have he0 := hzero (carpiD n + 6 * q0) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
          have he1 := hzero (carpiD n + 6 * (q0 + 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
          have hq0 : (carpiD n + 6 * q0 - carpiD n) / 6 = q0 := by omega
          have hq1 : (carpiD n + 6 * (q0 + 1) - carpiD n) / 6 = q0 + 1 := by omega
          rw [hq0] at he0; rw [hq1] at he1
          have := huniq q0 (q0 + 1) he0 he1; omega
      · have hb1 := (blocksPerm_fix_period_bounds n hn w a s L1 (by omega) hL1_fix).2 (by omega)
        have hb3 := (blocksPerm_fix_period_bounds n hn w (a + 1) 0 L3 (by omega) (by simpa using hL3_fix)).1 rfl
        omega
    · have hb1 := blocksPerm_fix_nonmult n hn w a r hrmod s L1 (by omega) hL1_fix
      have hb3 := blocksPerm_fix_nonmult n hn w (a + 1) r hrmod 0 L3 (by omega) (by simpa using hL3_fix)
      by_cases hr_pm : r % (carpiL n + 1) = 1 ∨ r % (carpiL n + 1) = carpiL n
      · have hL13 : 13 ≤ carpiL n := by simp [carpiL]; omega
        have hr_ge13 : 13 ≤ r := by
          have hdm := Nat.div_add_mod r (carpiL n + 1)
          by_cases hq0 : r / (carpiL n + 1) = 0
          · rw [hq0, Nat.mul_zero] at hdm; omega
          · have hpos : 0 < r / (carpiL n + 1) := Nat.pos_of_ne_zero hq0
            have : carpiL n + 1 ≤ (carpiL n + 1) * (r / (carpiL n + 1)) :=
              Nat.le_mul_of_pos_right _ hpos
            omega
        omega
      · push Not at hr_pm
        have h1 := hb1.2 hr_pm.1 hr_pm.2
        have h3 := hb3.2 hr_pm.1 hr_pm.2
        omega
  · have hno_wrap := carpi_no_wrap_of_stab n hn w i p k hk3 hkh hp1 hstab hst
    have hmap : ∀ j (hj : j < k), ((blocksPerm n (by omega) w a r ⟨t + j, by omega⟩).val : ℤ) =
        (t + j : ℤ) + ((s : ℤ) - (t : ℤ)) := by
      intro j hj
      have h0 := (hblk j hj).1 (by omega) (by omega)
      have hfin : (⟨j + t, by omega⟩ : Fin n) = ⟨t + j, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin] at h0
      have hv' : (blocksPerm n (by omega) w a r ⟨t + j, by omega⟩).val = j + s := congrArg Fin.val h0
      omega
    have hmap_lt : ∀ j (hj : j < k), (blocksPerm n (by omega) w a r ⟨t + j, by omega⟩).val < n - 1 := by
      intro j hj
      have h0 := (hblk j hj).1 (by omega) (by omega)
      have hfin : (⟨j + t, by omega⟩ : Fin n) = ⟨t + j, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin] at h0
      have hv' : (blocksPerm n (by omega) w a r ⟨t + j, by omega⟩).val = j + s := congrArg Fin.val h0
      omega
    have hz2 : zCnt n a r ≤ 2 := zCnt_le_of_lt n a r 2 (by omega)
    have hsb := blocksPerm_shift_bound n hn w a r hz2 t k (by omega) ((s : ℤ) - (t : ℤ))
      (by omega) hmap hmap_lt
    have hk_eq3 : k = 3 := by omega
    have hr_le3 : r ≤ 3 := by omega
    have hL13 : 13 ≤ carpiL n := by simp [carpiL]; omega
    have hz1 : zCnt n a r ≤ 1 := zCnt_le_of_lt n a r 1 (by omega)
    have hk_le2 := hsb.2 hz1 hr_ge2 hr_le3
    omega

/-- Carpi Lemma 9.1: diagPsiPerm of a word v in Fin m is identity iff 4 divides every letter count! -/
def psiWordExps (n : ℕ) (v : List (Fin (carpiM n))) (q : ℕ) : ℕ :=
  (v.map (fun a => letterExp n a.val q)).sum

lemma psiWordExps_dvd_iff (n : ℕ) (hn : 9 ≤ n) (v : List (Fin (carpiM n))) :
    (∀ q < carpiM n, 4 ∣ psiWordExps n v q) ↔ (∀ a : Fin (carpiM n), 4 ∣ v.count a) := by
  have hm := (carpiD_bounds n hn).2.2.2
  -- First compute psiWordExps n v q explicitly!
  have hsum_len : psiWordExps n v (carpiM n - 1) = v.length := by
    induction v with
    | nil => simp [psiWordExps]
    | cons x xs ih =>
      simp only [psiWordExps, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have hle : letterExp n x.val (carpiM n - 1) = 1 := by
        simp only [letterExp]; split_ifs <;> omega
      rw [hle, ih]; omega
  have hsum_a : ∀ a : Fin (carpiM n), 1 ≤ a.val →
      psiWordExps n v (carpiM n - 1 - a.val) + v.count a = v.length := by
    intro a ha1
    clear hsum_len
    induction v with
    | nil => simp [psiWordExps]
    | cons x xs ih =>
      simp only [psiWordExps, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      by_cases hxa : x = a
      · subst hxa
        have h0 : letterExp n x.val (carpiM n - 1 - x.val) = 0 := by
          simp [letterExp, ha1]
        have hc : (x :: xs).count x = xs.count x + 1 := List.count_cons_self
        rw [h0, hc]; omega
      · have h1 : letterExp n x.val (carpiM n - 1 - a.val) = 1 := by
          simp only [letterExp]
          split_ifs with h
          · exfalso; apply hxa; ext; omega
          · rfl
        have hc : (x :: xs).count a = xs.count a := List.count_cons_of_ne hxa
        rw [h1, hc]; omega
  have hsum_all : (∑ a : Fin (carpiM n), v.count a) = v.length := by
    clear hsum_len hsum_a
    induction v with
    | nil => simp
    | cons x xs ih =>
      simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
      have hsum1 : (∑ a : Fin (carpiM n), if (x == a) = true then (1 : ℕ) else 0) = 1 := by
        have h1 : ∀ a : Fin (carpiM n), (if (x == a) = true then (1 : ℕ) else 0) = if a = x then 1 else 0 := by
          intro a; by_cases h : a = x
          · subst h; simp
          · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
        simp_rw [h1]; simp
      rw [hsum1]
  constructor
  · intro hall a
    have hlen4 : 4 ∣ v.length := by rw [← hsum_len]; exact hall (carpiM n - 1) (by omega)
    by_cases ha0 : a.val = 0
    · have hrest : ∀ b : Fin (carpiM n), b ≠ a → 4 ∣ v.count b := by
        intro b hba
        have hb1 : 1 ≤ b.val := by
          by_contra hlt; apply hba; ext; omega
        have hq := hall (carpiM n - 1 - b.val) (by omega)
        have hrel := hsum_a b hb1
        rcases hlen4 with ⟨k1, hk1⟩; rcases hq with ⟨k2, hk2⟩
        exact ⟨k1 - k2, by omega⟩
      have hsplit : v.count a + ∑ b ∈ Finset.univ.erase a, v.count b = v.length := by
        rw [Finset.add_sum_erase Finset.univ (fun b => v.count b) (Finset.mem_univ a), hsum_all]
      have hsum_dvd : 4 ∣ ∑ b ∈ Finset.univ.erase a, v.count b :=
        Finset.dvd_sum fun b hb => hrest b (Finset.ne_of_mem_erase hb)
      rcases hlen4 with ⟨k1, hk1⟩; rcases hsum_dvd with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by omega⟩
    · have ha1 : 1 ≤ a.val := by omega
      have hq := hall (carpiM n - 1 - a.val) (by omega)
      have hrel := hsum_a a ha1
      rcases hlen4 with ⟨k1, hk1⟩; rcases hq with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by omega⟩
  · intro hcnt q hq
    have hlen4 : 4 ∣ v.length := by
      rw [← hsum_all]; exact Finset.dvd_sum fun a _ => hcnt a
    by_cases hql : q = carpiM n - 1
    · rw [hql, hsum_len]; exact hlen4
    · set a : Fin (carpiM n) := ⟨carpiM n - 1 - q, by omega⟩
      have hrel := hsum_a a (by dsimp [a]; omega)
      have hq_eq : carpiM n - 1 - a.val = q := by dsimp [a]; omega
      rw [hq_eq] at hrel
      rcases hlen4 with ⟨k1, hk1⟩; rcases hcnt a with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by omega⟩

lemma zExps_full_K (n : ℕ) (w : ℕ → Fin (carpiM n)) (j0 q : ℕ) :
    zExps n w (j0 * (carpiL n + 1)) (q * (carpiL n + 1)) =
      psiWordExps n (slice w j0 q) := by
  have hz_add : ∀ a x y k, zExps n w a (x + y) k = zExps n w a x k + zExps n w (a + x) y k := by
    intro a x y k
    induction y with
    | zero => simp [zExps]
    | succ y ih =>
      rw [← Nat.add_assoc]
      simp only [zExps]
      rw [ih, Nat.add_assoc]
      simp only [Nat.add_assoc]
  have hz_one : ∀ j k, zExps n w (j * (carpiL n + 1)) (carpiL n + 1) k = letterExp n (w j).val k := by
    intro j k
    have hz_lt : ∀ m, m ≤ carpiL n → zExps n w (j * (carpiL n + 1)) m k = 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [zExps]
        rw [ihm (by omega)]
        have hne : (j * (carpiL n + 1) + m) % (carpiL n + 1) ≠ carpiL n := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        rw [if_neg hne]
    simp only [zExps]
    rw [hz_lt (carpiL n) (le_refl _), Nat.zero_add]
    have hhit : (j * (carpiL n + 1) + carpiL n) % (carpiL n + 1) = carpiL n := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (j * (carpiL n + 1) + carpiL n) / (carpiL n + 1) = j := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [if_pos hhit, hdiv]
  funext k
  induction q with
  | zero => simp [zExps, slice, psiWordExps]
  | succ q ih =>
    rw [show (q + 1) * (carpiL n + 1) = q * (carpiL n + 1) + (carpiL n + 1) by ring, hz_add, ih,
        show j0 * (carpiL n + 1) + q * (carpiL n + 1) = (j0 + q) * (carpiL n + 1) by ring, hz_one,
        slice_succ]
    simp [psiWordExps]

/-- Proposition 8.2 (Purity Version, all n >= 27):
    Any binary kernel repetition in liftCarpi n w with p <= h * (E + h) lifts to a
    psi_n-kernel repetition in w with period q >= 4, 4 | count of each letter, and
    (n - 1) * (q + ew + 1) >= n * q - 3! -/
theorem carpi_ker_lift (n : ℕ) (hn : 27 ≤ n) (w : ℕ → Fin (carpiM n))
    (i p E : ℕ) (hp1 : 1 ≤ p) (hE1 : 1 ≤ E) (hpe : p ≤ (n - 1) * (E + (n - 1)))
    (hker : wordPerm n (by omega) (slice (liftCarpi n w) i p) = 1)
    (hmatch : ∀ t < E, liftCarpi n w (i + t) = liftCarpi n w (i + p + t)) :
    ∃ j0 q ew : ℕ, 4 ≤ q ∧
      (∀ a : Fin (carpiM n), 4 ∣ (slice w j0 q).count a) ∧
      (∀ t < ew, w (j0 + t) = w (j0 + q + t)) ∧
      (n - 1) * (q + ew + 1) ≥ n * q - 3 := by
  have hd := carpiD_bounds n (by omega)
  set h := n - 1
  set L := carpiL n
  set K := (L + 1) * h
  have hstab_h : IsStab n (by omega) h (slice (liftCarpi n w) i p) := by
    intro j _ hjn; rw [hker]; rfl
  -- Step 1: p > h^2 (because p <= h^2 is killed by carpi_no_stab for k = h, or p < h impossible!)
  have hp_ge_h : h ≤ p := by
    by_contra hlt
    have hstep := wordPerm_step_lt (by omega : 2 ≤ n) (slice (liftCarpi n w) i p) 0 (by simp; omega)
    rw [hker] at hstep
    have hv := congrArg Fin.val hstep; simp at hv; omega
  have hp_gt_h2 : (n - 1) * (n - 1) < p := by
    by_contra hle
    exact carpi_no_stab n hn w i p (n - 1) (by omega) (le_refl _) hp_ge_h (by omega) hstab_h
  -- Step 2: h | p (s = t) by our exact 4-line border fixed-point argument!
  set a := i / (n - 1)
  set s := i % (n - 1)
  set a' := (i + p) / (n - 1)
  set t := (i + p) % (n - 1)
  set r := a' - a
  have hh : 0 < n - 1 := by omega
  have hs : s < n - 1 := Nat.mod_lt i hh
  have ht : t < n - 1 := Nat.mod_lt (i + p) hh
  have hi_eq : a * (n - 1) + s = i := by have := Nat.div_add_mod i (n - 1); rw [Nat.mul_comm]; exact this
  have hip_eq : a' * (n - 1) + t = i + p := by have := Nat.div_add_mod (i + p) (n - 1); rw [Nat.mul_comm]; exact this
  have hblk := fun j (hj : j < n - 1) =>
    carpi_stab_block_eq n (by omega) w i p hp_ge_h j hj (hstab_h j hj (by omega))
  have hst : s = t := by
    by_contra hne
    have hnw := carpi_no_wrap_of_stab n hn w i p (n - 1) (by omega) (le_refl _) hp_ge_h hstab_h hne
    omega
  have ha_le : a ≤ a' := by
    by_contra hlt
    have : (a' + 1) * (n - 1) ≤ a * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
    have : (a' + 1) * (n - 1) = a' * (n - 1) + (n - 1) := by ring
    omega
  have hpr : p = r * (n - 1) := by
    have h1 : a * (n - 1) ≤ a' * (n - 1) := Nat.mul_le_mul_right (n - 1) ha_le
    have h2 : r * (n - 1) = a' * (n - 1) - a * (n - 1) := Nat.sub_mul a' a (n - 1)
    omega
  -- Step 3: (L + 1) | r (hence K | p) by blocksPerm_fix_nonmult on [s, h) and [0, s)!
  have hL1_fix : ∀ j (hj : j < n - 1 - s), blocksPerm n (by omega) w a r ⟨s + j, by omega⟩ = ⟨s + j, by omega⟩ := by
    intro j hj
    have h0 := (hblk j (by omega)).1 (by omega) (by omega)
    have hfin1 : (⟨j + t, by omega⟩ : Fin n) = ⟨s + j, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hfin2 : (⟨j + s, by omega⟩ : Fin n) = ⟨s + j, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin1, hfin2] at h0; exact h0
  have hL3_fix : ∀ j (hj : j < s), blocksPerm n (by omega) w (a + 1) r ⟨j, by omega⟩ = ⟨j, by omega⟩ := by
    intro j hj
    have h0 := (hblk (n - 1 - s + j) (by omega)).2.2.2 (by omega) (by omega)
    have hfin1 : (⟨n - 1 - s + j + t - (n - 1), by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hfin2 : (⟨n - 1 - s + j + s - (n - 1), by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hfin1, hfin2] at h0; exact h0
  have hrmod : r % (carpiL n + 1) = 0 := by
    by_contra hne
    have b1 := (blocksPerm_fix_nonmult n hn w a r hne s (n - 1 - s) (by omega) hL1_fix).1
    have b3 := (blocksPerm_fix_nonmult n hn w (a + 1) r hne 0 s (by omega) (by simpa using hL3_fix)).1
    omega
  set q := r / (carpiL n + 1)
  have hr_eq : r = q * (carpiL n + 1) := by
    have h1 := Nat.div_add_mod r (carpiL n + 1)
    rw [hrmod, Nat.add_zero, Nat.mul_comm] at h1
    exact h1.symm
  have hp_eq : p = q * K := by rw [hpr, hr_eq]; dsimp only [K, L, h]; ring
  -- Step 4: 4 | q (hence q >= 4)!
  have hzCnt_q : ∀ a0, zCnt n a0 (q * (carpiL n + 1)) = q := by
    intro a0
    have hz_add : ∀ a1 x y, zCnt n a1 (x + y) = zCnt n a1 x + zCnt n (a1 + x) y := by
      intro a1 x y
      induction y with
      | zero => simp [zCnt]
      | succ y ih => rw [← Nat.add_assoc, zCnt, ih, zCnt]; simp only [Nat.add_assoc]
    have hz_gen : ∀ m a1, zCnt n a1 (m * (carpiL n + 1)) = m := by
      intro m; induction m with
      | zero => intro _; simp [zCnt]
      | succ m ih =>
        intro a1
        rw [show (m + 1) * (carpiL n + 1) = (carpiL n + 1) + m * (carpiL n + 1) by ring,
            hz_add, zCnt_eq_one_of_period n a1, ih]
        omega
    exact hz_gen q a0
  -- Check that 4 | q using the last cycle c_{m-1} (which is NEVER omitted by any letter)!
  have h4q : 4 ∣ q := by
    by_cases hs6 : s ≤ n - 1 - 6
    · have hfx := hL1_fix (n - 1 - 6 - s) (by omega)
      have hfin6 : (⟨s + (n - 1 - 6 - s), by omega⟩ : Fin n) = ⟨n - 1 - 6, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin6] at hfx
      have hpar6 : (n - 1 - 6) % 2 = (n - 1) % 2 := by omega
      rw [blocksPerm_on_FY n (by omega) w a r ⟨n - 1 - 6, by omega⟩ ⟨by simp; omega, by simp; omega⟩] at hfx
      have hYfix := carpiYPerm_pow_fixed n (by omega) (a % (carpiL n + 1)) ⟨n - 1 - 6, by omega⟩ (by simp; omega) (by simp; omega)
      have hDx : diagPsiPerm n (by omega) (zExps n w a r) ⟨n - 1 - 6, by omega⟩ = ⟨n - 1 - 6, by omega⟩ := by
        have := congrArg (carpiYPerm n (by omega) ^ (a % (carpiL n + 1))) hfx
        rw [perm_apply_inv, hYfix] at this; exact this
      have hval := congrArg Fin.val hDx
      have hin6 : carpiD n ≤ n - 1 - 6 ∧ n - 1 - 6 < carpiD n + 6 * carpiM n := by omega
      simp only [diagPsiPerm, Equiv.coe_fn_mk, diagPsiVal, if_pos hin6] at hval
      have hq6 : (n - 1 - 6 - carpiD n) / 6 = carpiM n - 1 := by omega
      have hr6 : (n - 1 - 6 - carpiD n) % 6 = 0 := by omega
      rw [hq6, hr6, zExps_last, hr_eq, hzCnt_q a] at hval
      have hq4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
      rcases hq4 with h0 | h1 | h2 | h3
      · exact Nat.dvd_of_mod_eq_zero h0
      · simp [c4Val, h1] at hval; omega
      · simp [c4Val, h2] at hval; omega
      · simp [c4Val, h3] at hval; omega
    · have hdrop_eq : (carpiBlock n w a).drop s = (carpiBlock n w a').drop s := by
        have ha'_mod : a' % (carpiL n + 1) = a % (carpiL n + 1) := by
          have ha'_eq : a' = a + q * (carpiL n + 1) := by omega
          rw [ha'_eq, Nat.add_mul_mod_self_right]
        apply List.ext_getElem
        · simp [carpiBlock_length]
        · intro k hk1 hk2
          have hk_lt : k < n - 1 - s := by simpa [carpiBlock_length] using hk1
          simp only [List.getElem_drop, carpiBlock, ha'_mod]
          split_ifs with hltY
          · rfl
          · simp only [carpiZBlock, List.getElem_map, List.getElem_range, carpiZBit]
            have hge : ¬ (s + k < carpiD n) := by omega
            have hq_last : (s + k - carpiD n) / 6 = carpiM n - 1 := by omega
            simp only [hge, ↓reduceIte, hq_last]
            have hne_omit : ∀ v : ℕ, ¬ (1 ≤ v ∧ carpiM n - 1 = carpiM n - 1 - v) := by
              intro v; omega
            simp [hne_omit]
      have hr1 : 1 ≤ r := by
        have hq_ne0 : q ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hp_eq; omega
        have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_ne0
        have hle1 : 1 * (carpiL n + 1) ≤ q * (carpiL n + 1) := Nat.mul_le_mul_right _ hq1
        rw [Nat.one_mul] at hle1; omega
      have ha1 : a * (n - 1) + (n - 1) = (a + 1) * (n - 1) := by ring
      have hrm1 : (r - 1) * (n - 1) + (n - 1) = r * (n - 1) := by
        calc (r - 1) * (n - 1) + (n - 1) = (r - 1 + 1) * (n - 1) := by ring
          _ = r * (n - 1) := by rw [Nat.sub_add_cancel hr1]
      have ha'_mul : (a + 1) * (n - 1) + (r - 1) * (n - 1) = a' * (n - 1) := by
        have h1 : a * (n - 1) ≤ a' * (n - 1) := Nat.mul_le_mul_right (n - 1) ha_le
        have h2 : r * (n - 1) = a' * (n - 1) - a * (n - 1) := Nat.sub_mul a' a (n - 1)
        omega
      have hbp_one : blocksPerm n (by omega) w (a + 1) r = 1 := by
        have h1 : slice (liftCarpi n w) i p =
            (carpiBlock n w a).drop s ++ slice (liftCarpi n w) ((a + 1) * (n - 1)) ((r - 1) * (n - 1)) ++
              (carpiBlock n w a').take s := by
          have hdrop_a : slice (liftCarpi n w) i (n - 1 - s) = (carpiBlock n w a).drop s := by
            rw [← slice_carpiBlock n (by omega) w a]
            have hsp' : slice (liftCarpi n w) (a * (n - 1)) (n - 1) =
                slice (liftCarpi n w) (a * (n - 1)) s ++ slice (liftCarpi n w) i (n - 1 - s) := by
              rw [show i = a * (n - 1) + s from hi_eq.symm, ← slice_add, Nat.add_sub_of_le (by omega)]
            rw [hsp', List.drop_append_of_le_length (by simp)]
            simp
          have htake_a' : slice (liftCarpi n w) (a' * (n - 1)) s = (carpiBlock n w a').take s := by
            rw [← slice_carpiBlock n (by omega) w a']
            have hsp' : slice (liftCarpi n w) (a' * (n - 1)) (n - 1) =
                slice (liftCarpi n w) (a' * (n - 1)) s ++ slice (liftCarpi n w) (a' * (n - 1) + s) (n - 1 - s) := by
              rw [← slice_add, Nat.add_sub_of_le (by omega)]
            rw [hsp', List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          have hp_split : p = (n - 1 - s) + (r - 1) * (n - 1) + s := by omega
          have hi_a1 : i + (n - 1 - s) = (a + 1) * (n - 1) := by omega
          have hi_a' : i + ((n - 1 - s) + (r - 1) * (n - 1)) = a' * (n - 1) := by omega
          rw [hp_split, slice_add, slice_add, hdrop_a, hi_a1, hi_a', htake_a']
        rw [hdrop_eq] at h1
        have hperm1 : wordPerm n (by omega) ((carpiBlock n w a').drop s) *
              blocksPerm n (by omega) w (a + 1) (r - 1) *
              wordPerm n (by omega) ((carpiBlock n w a').take s) = 1 := by
          rw [← hker, h1, wordPerm_append, wordPerm_append]; rfl
        have hbp_r : blocksPerm n (by omega) w (a + 1) r =
            blocksPerm n (by omega) w (a + 1) (r - 1) *
              wordPerm n (by omega) ((carpiBlock n w a').take s) *
              wordPerm n (by omega) ((carpiBlock n w a').drop s) := by
          rw [mul_assoc, ← wordPerm_append, List.take_append_drop]
          simp only [blocksPerm, ← hrm1, slice_add, ha'_mul, wordPerm_append, slice_carpiBlock n (by omega)]
        set P := wordPerm n (by omega) ((carpiBlock n w a').drop s)
        have hconj : P * blocksPerm n (by omega) w (a + 1) r * P⁻¹ = 1 := by
          rw [hbp_r]
          calc P * (blocksPerm n (by omega) w (a + 1) (r - 1) *
                wordPerm n (by omega) ((carpiBlock n w a').take s) * P) * P⁻¹
              = P * blocksPerm n (by omega) w (a + 1) (r - 1) *
                wordPerm n (by omega) ((carpiBlock n w a').take s) := by group
            _ = 1 := hperm1
        calc blocksPerm n (by omega) w (a + 1) r
            = P⁻¹ * (P * blocksPerm n (by omega) w (a + 1) r * P⁻¹) * P := by group
          _ = 1 := by rw [hconj]; group
      have hfx : blocksPerm n (by omega) w (a + 1) r ⟨n - 1 - 6, by omega⟩ = ⟨n - 1 - 6, by omega⟩ := by
        rw [hbp_one]; rfl
      have hpar6 : (n - 1 - 6) % 2 = (n - 1) % 2 := by omega
      rw [blocksPerm_on_FY n (by omega) w (a + 1) r ⟨n - 1 - 6, by omega⟩ ⟨by simp; omega, by simp; omega⟩] at hfx
      have hYfix := carpiYPerm_pow_fixed n (by omega) ((a + 1) % (carpiL n + 1)) ⟨n - 1 - 6, by omega⟩ (by simp; omega) (by simp; omega)
      have hDx : diagPsiPerm n (by omega) (zExps n w (a + 1) r) ⟨n - 1 - 6, by omega⟩ = ⟨n - 1 - 6, by omega⟩ := by
        have := congrArg (carpiYPerm n (by omega) ^ ((a + 1) % (carpiL n + 1))) hfx
        rw [perm_apply_inv, hYfix] at this; exact this
      have hval := congrArg Fin.val hDx
      have hin6 : carpiD n ≤ n - 1 - 6 ∧ n - 1 - 6 < carpiD n + 6 * carpiM n := by omega
      simp only [diagPsiPerm, Equiv.coe_fn_mk, diagPsiVal, if_pos hin6] at hval
      have hq6 : (n - 1 - 6 - carpiD n) / 6 = carpiM n - 1 := by omega
      have hr6 : (n - 1 - 6 - carpiD n) % 6 = 0 := by omega
      rw [hq6, hr6, zExps_last, hr_eq, hzCnt_q (a + 1)] at hval
      have hq4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
      rcases hq4 with h0 | h1 | h2 | h3
      · exact Nat.dvd_of_mod_eq_zero h0
      · simp [c4Val, h1] at hval; omega
      · simp [c4Val, h2] at hval; omega
      · simp [c4Val, h3] at hval; omega
  have hq4_ge : 4 ≤ q := by
    have hq_pos : 0 < q := by
      by_contra h0; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, Nat.zero_mul] at hp_eq; omega
    rcases h4q with ⟨k, hk⟩
    rw [hk] at hq_pos ⊢; omega
  -- Step 5: Compute E >= q*(L + 1) - h > h!
  have hE_ge : q * (L + 1) ≤ E + h := by
    have h1 : q * (L + 1) * h ≤ (E + h) * h := by
      calc q * (L + 1) * h = q * K := by ring
        _ = p := hp_eq.symm
        _ ≤ h * (E + h) := hpe
        _ = (E + h) * h := by ring
    exact Nat.le_of_mul_le_mul_right h1 hh
  have hE_gt_h : h < E := by
    have h2L' : h ≤ 2 * L := by simp [h, L, carpiL]; omega
    have h4L : 4 * (L + 1) ≤ q * (L + 1) := Nat.mul_le_mul_right _ hq4_ge
    omega
  -- Step 6: Slide to a K-block boundary j0 * K!
  -- Write i = j1 * K + r0 (r0 < K).
  -- Case 1: r0 <= L * h -> i starts in Y-block (or at s=0 of Z-block) -> j0 := j1, E' := E!
  -- Case 2: r0 > L * h -> slide by delta := K - r0 < h < E to (j1 + 1) * K -> j0 := j1 + 1, E' := E - delta!
  have hK_pos : 0 < K := by positivity
  set j1 := i / K
  set r0 := i % K
  have hr0_lt : r0 < K := Nat.mod_lt i hK_pos
  have hiK : j1 * K + r0 = i := by have := Nat.div_add_mod i K; rw [Nat.mul_comm]; exact this
  -- Helper: sliding by delta <= E preserves ker(sigma)!
  have hslide_ker : ∀ delta ≤ E, wordPerm n (by omega) (slice (liftCarpi n w) (i + delta) p) = 1 := by
    intro delta hdel
    have hpref_eq : slice (liftCarpi n w) (i + p) delta = slice (liftCarpi n w) i delta := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [slice, List.getElem_map, List.getElem_range]
        exact (hmatch k (by simp at hk1; omega)).symm
    have hA : slice (liftCarpi n w) i (delta + p) =
        slice (liftCarpi n w) i delta ++ slice (liftCarpi n w) (i + delta) p := slice_add _ _ _ _
    have hB : slice (liftCarpi n w) i (p + delta) =
        slice (liftCarpi n w) i p ++ slice (liftCarpi n w) (i + p) delta := slice_add _ _ _ _
    rw [Nat.add_comm delta p] at hA
    have hlist : slice (liftCarpi n w) i delta ++ slice (liftCarpi n w) (i + delta) p =
        slice (liftCarpi n w) i p ++ slice (liftCarpi n w) i delta := by
      rw [← hA, hB, hpref_eq]
    have hperm := congrArg (wordPerm n (by omega)) hlist
    simp only [wordPerm_append, hker, one_mul] at hperm
    exact mul_left_cancel hperm
  -- Helper: if carpiZBlock n a1 = carpiZBlock n a2 (a1, a2 < m), then a1 = a2!
  have hz_inj : ∀ a1 a2 : Fin (carpiM n),
      carpiZBlock n a1.val = carpiZBlock n a2.val → a1 = a2 := by
    intro a1 a2 heq
    have hbit : ∀ k < h, carpiZBit n a1.val k = carpiZBit n a2.val k := by
      intro k hk
      have hlen1 : k < (carpiZBlock n a1.val).length := by simp [carpiZBlock, h, hk]
      have hlen2 : k < (carpiZBlock n a2.val).length := by simp [carpiZBlock, h, hk]
      have hget : (carpiZBlock n a1.val)[k]'hlen1 = (carpiZBlock n a2.val)[k]'hlen2 := by
        simp [heq]
      simpa [carpiZBlock] using hget
    by_contra hne
    -- If a1 >= 1, check index d + 6*(m - 1 - a1) where carpiZBit a1 is false and carpiZBit a2 is true!
    have hval_ne : a1.val ≠ a2.val := fun hv => hne (Fin.ext hv)
    by_cases ha1 : 1 ≤ a1.val
    · have hk := hbit (carpiD n + 6 * (carpiM n - 1 - a1.val)) (by omega)
      simp only [carpiZBit] at hk
      have hge : ¬ (carpiD n + 6 * (carpiM n - 1 - a1.val) < carpiD n) := by omega
      have hq' : (carpiD n + 6 * (carpiM n - 1 - a1.val) - carpiD n) / 6 = carpiM n - 1 - a1.val := by omega
      have hr' : (carpiD n + 6 * (carpiM n - 1 - a1.val) - carpiD n) % 6 = 0 := by omega
      simp only [hge, ↓reduceIte, hq', hr'] at hk
      have h1 : 1 ≤ a1.val ∧ carpiM n - 1 - a1.val = carpiM n - 1 - a1.val := ⟨ha1, rfl⟩
      have h2 : ¬ (1 ≤ a2.val ∧ carpiM n - 1 - a1.val = carpiM n - 1 - a2.val) := by omega
      simp [h1, h2] at hk
    · have ha2 : 1 ≤ a2.val := by omega
      have hk := hbit (carpiD n + 6 * (carpiM n - 1 - a2.val)) (by omega)
      simp only [carpiZBit] at hk
      have hge : ¬ (carpiD n + 6 * (carpiM n - 1 - a2.val) < carpiD n) := by omega
      have hq' : (carpiD n + 6 * (carpiM n - 1 - a2.val) - carpiD n) / 6 = carpiM n - 1 - a2.val := by omega
      have hr' : (carpiD n + 6 * (carpiM n - 1 - a2.val) - carpiD n) % 6 = 0 := by omega
      simp only [hge, ↓reduceIte, hq', hr'] at hk
      have h2 : 1 ≤ a2.val ∧ carpiM n - 1 - a2.val = carpiM n - 1 - a2.val := ⟨ha2, rfl⟩
      have h1 : ¬ (1 ≤ a1.val ∧ carpiM n - 1 - a2.val = carpiM n - 1 - a1.val) := by omega
      simp [h1, h2] at hk
  -- Helper: from wordPerm (slice (j0 * K) (q * K)) = 1, deduce 4 | count a in slice w j0 q!
  have hker_to_psi : ∀ j0, wordPerm n (by omega) (slice (liftCarpi n w) (j0 * K) p) = 1 →
      ∀ a : Fin (carpiM n), 4 ∣ (slice w j0 q).count a := by
    intro j0 hwp
    rw [← psiWordExps_dvd_iff n (by omega)]
    intro blk hblk_lt
    have hbp : blocksPerm n (by omega) w (j0 * (L + 1)) (q * (L + 1)) = 1 := by
      have h1 : j0 * (L + 1) * (n - 1) = j0 * K := by dsimp [K, h]; ring
      have h2 : q * (L + 1) * (n - 1) = p := by rw [hp_eq]; dsimp [K, h]; ring
      simp only [blocksPerm, h1, h2]
      exact hwp
    rw [blocksPerm_eq n (by omega) w (j0 * (L + 1)) (q * (L + 1)),
        Nat.mul_mod_left, pow_zero, inv_one, one_mul,
        show j0 * (L + 1) + q * (L + 1) = (j0 + q) * (L + 1) by ring,
        Nat.mul_mod_left, pow_zero, mul_one, zExps_full_K] at hbp
    have hx := congrArg (fun f : Equiv.Perm (Fin n) => (f ⟨carpiD n + 6 * blk, by omega⟩).val) hbp
    have hin : carpiD n ≤ carpiD n + 6 * blk ∧ carpiD n + 6 * blk < carpiD n + 6 * carpiM n := by omega
    simp only [diagPsiPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply, diagPsiVal, if_pos hin] at hx
    have hq' : (carpiD n + 6 * blk - carpiD n) / 6 = blk := by omega
    have hr' : (carpiD n + 6 * blk - carpiD n) % 6 = 0 := by omega
    rw [hq', hr'] at hx
    have he4 : psiWordExps n (slice w j0 q) blk % 4 = 0 ∨
        psiWordExps n (slice w j0 q) blk % 4 = 1 ∨
        psiWordExps n (slice w j0 q) blk % 4 = 2 ∨
        psiWordExps n (slice w j0 q) blk % 4 = 3 := by omega
    rcases he4 with h0 | h1 | h2 | h3
    · exact Nat.dvd_of_mod_eq_zero h0
    · simp [c4Val, h1] at hx
    · simp [c4Val, h2] at hx
    · simp [c4Val, h3] at hx
  -- Helper: if Z-block of j lies completely inside [i, i + E), then w j = w (j + q)!
  have hz_match_at : ∀ j : ℕ, i ≤ j * K + L * h → (j + 1) * K ≤ i + E → w j = w (j + q) := by
    intro j hj1 hj2
    apply hz_inj
    apply List.ext_getElem
    · simp [carpiZBlock]
    · intro idx h1 h2
      have hidx : idx < h := by simpa [carpiZBlock] using h1
      have hK_split : (j + 1) * K = j * K + L * h + h := by ring
      have ht_lt : j * K + L * h + idx - i < E := by omega
      have hm := hmatch (j * K + L * h + idx - i) ht_lt
      have hpos1 : i + (j * K + L * h + idx - i) = j * K + L * h + idx := by omega
      have hpos2 : i + p + (j * K + L * h + idx - i) = (j + q) * K + L * h + idx := by
        have hqK : (j + q) * K = j * K + q * K := by ring
        rw [hp_eq, hqK]; omega
      rw [hpos1, hpos2] at hm
      have heval : ∀ j' : ℕ, liftCarpi n w (j' * K + L * h + idx) = carpiZBit n (w j').val idx := by
        intro j'
        simp only [liftCarpi]
        have hsum : j' * K + L * h + idx = (j' * (L + 1) + L) * h + idx := by ring
        have hdiv : (j' * K + L * h + idx) / h = j' * (L + 1) + L := by
          rw [hsum, Nat.mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hidx, Nat.add_zero]
        have hmod : (j' * K + L * h + idx) % h = idx := by
          rw [hsum, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx]
        have hmodL : (j' * (L + 1) + L) % (L + 1) = L := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdivL : (j' * (L + 1) + L) / (L + 1) = j' := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [hdiv, hmod, hmodL, hdivL, if_neg (by omega)]
      rw [heval j, heval (j + q)] at hm
      simpa [carpiZBlock] using hm
  -- Now split on r0 <= L * h vs r0 > L * h!
  -- Actually EVEN SIMPLER: slide by delta := (K - r0) % K?
  -- Wait: if r0 <= L * h, we might have K - r0 > E (if q = 4 and r0 = 1, K - r0 = K - 1 could be > E)!
  -- So handle r0 <= L * h directly WITHOUT sliding (since r0 <= L * h means i is inside y^L or at s = 0 of Z-block,
  -- so slice i (q*K) has the SAME prefix/suffix y^L -> conjugate of slice (j1*K) (q*K)!!)!
  by_cases hr0_le : r0 ≤ L * h
  · -- Case 1: r0 <= L * h! Then (liftCarpi n w) on [j1*K, j1*K + r0) equals [j1*K + p, j1*K + p + r0) (BOTH inside y^L)!
    have hy_eq : slice (liftCarpi n w) (j1 * K) r0 = slice (liftCarpi n w) (j1 * K + p) r0 := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hkr0 : k < r0 := by simpa using hk1
        simp only [slice, List.getElem_map, List.getElem_range]
        simp only [liftCarpi]
        have hk_lt : k < L * h := by omega
        have hdiv1 : (j1 * K + k) / h = j1 * (L + 1) + k / h := by
          rw [show j1 * K + k = (j1 * (L + 1)) * h + k by ring, Nat.mul_comm,
              Nat.mul_add_div hh, Nat.mul_comm]
        have hmod1 : (j1 * K + k) % h = k % h := by
          rw [show j1 * K + k = (j1 * (L + 1)) * h + k by ring, Nat.mul_comm, Nat.mul_add_mod]
        have hdiv2 : (j1 * K + p + k) / h = (j1 + q) * (L + 1) + k / h := by
          rw [show j1 * K + p + k = ((j1 + q) * (L + 1)) * h + k by rw [hp_eq]; ring,
              Nat.mul_comm, Nat.mul_add_div hh, Nat.mul_comm]
        have hmod2 : (j1 * K + p + k) % h = k % h := by
          rw [show j1 * K + p + k = ((j1 + q) * (L + 1)) * h + k by rw [hp_eq]; ring,
              Nat.mul_comm, Nat.mul_add_mod]
        have hkdiv : k / h < carpiL n := by
          by_contra hge
          have hmul : L * h ≤ (k / h) * h := Nat.mul_le_mul_right h (by dsimp [L]; omega)
          have hdm := Nat.div_add_mod k h
          have hcomm : h * (k / h) = (k / h) * h := Nat.mul_comm _ _
          omega
        change (if (j1 * K + k) / h % (carpiL n + 1) < carpiL n then _ else _) =
          (if (j1 * K + p + k) / h % (carpiL n + 1) < carpiL n then _ else _)
        rw [hdiv1, hmod1, hdiv2, hmod2]
        dsimp only [L]
        have hkdiv_lt : k / h < carpiL n + 1 := by omega
        rw [Nat.mul_comm j1 (carpiL n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hkdiv_lt,
            Nat.mul_comm (j1 + q) (carpiL n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hkdiv_lt,
            if_pos hkdiv, if_pos hkdiv]
    have hwp_j1 : wordPerm n (by omega) (slice (liftCarpi n w) (j1 * K) p) = 1 := by
      have hA : slice (liftCarpi n w) (j1 * K) (r0 + p) =
          slice (liftCarpi n w) (j1 * K) r0 ++ slice (liftCarpi n w) i p := by
        rw [slice_add, hiK]
      have hB : slice (liftCarpi n w) (j1 * K) (p + r0) =
          slice (liftCarpi n w) (j1 * K) p ++ slice (liftCarpi n w) (j1 * K + p) r0 := slice_add _ _ _ _
      rw [Nat.add_comm r0 p] at hA
      have hlist : slice (liftCarpi n w) (j1 * K) r0 ++ slice (liftCarpi n w) i p =
          slice (liftCarpi n w) (j1 * K) p ++ slice (liftCarpi n w) (j1 * K) r0 := by
        rw [← hA, hB, ← hy_eq]
      have hperm := congrArg (wordPerm n (by omega)) hlist
      simp only [wordPerm_append, hker, mul_one] at hperm
      set P := wordPerm n (by omega) (slice (liftCarpi n w) (j1 * K) r0)
      calc wordPerm n (by omega) (slice (liftCarpi n w) (j1 * K) p)
          = (wordPerm n (by omega) (slice (liftCarpi n w) (j1 * K) p) * P) * P⁻¹ := by group
        _ = P * P⁻¹ := by rw [← hperm]
        _ = 1 := by group
    set ew := E / K
    refine ⟨j1, q, ew, hq4_ge, hker_to_psi j1 hwp_j1, ?_, ?_⟩
    · intro k hk
      have hmul : (k + 1) * K ≤ E := by
        have h1 : k + 1 ≤ ew := by omega
        have h2 : ew * K ≤ E := by rw [Nat.mul_comm]; exact Nat.mul_div_le E K
        exact le_trans (Nat.mul_le_mul_right K h1) h2
      have h1 : i ≤ (j1 + k) * K + L * h := by
        have : j1 * K ≤ (j1 + k) * K := Nat.mul_le_mul_right K (by omega)
        omega
      have h2 : (j1 + k + 1) * K ≤ i + E := by
        have : (j1 + k + 1) * K = j1 * K + (k + 1) * K := by ring
        omega
      have hres := hz_match_at (j1 + k) h1 h2
      rw [show j1 + k + q = j1 + q + k by omega] at hres
      exact hres
    · have hK_ew : E < (ew + 1) * K := by
        have hdm : K * ew + E % K = E := Nat.div_add_mod E K
        have hlt := Nat.mod_lt E hK_pos
        have hEq : (ew + 1) * K = K * ew + K := by ring
        omega
      have hineq : (q - 3) * (L + 1) < (ew + 1) * h * (L + 1) := by
        have h2L' : h ≤ 2 * L := by simp [h, L, carpiL]; omega
        have hEq : (ew + 1) * K = (ew + 1) * h * (L + 1) := by ring
        have h3 : (q - 3) * (L + 1) + 3 * (L + 1) = q * (L + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have hhe : q - 3 ≤ (ew + 1) * h := by
        have := Nat.lt_of_mul_lt_mul_right hineq
        omega
      have hnp : n * q = h * q + q := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ n)
        calc n * q = (h + 1) * q := by rw [this]
          _ = h * q + q := by ring
      have hmul_eq : h * (q + ew + 1) = h * q + (ew + 1) * h := by ring
      change h * (q + ew + 1) ≥ n * q - 3
      omega
  · set delta := K - r0
    have hdel_lt_h : delta < h := by
      have : K = L * h + h := by ring
      omega
    have hdel_le_E : delta ≤ E := by omega
    have hi_slide : i + delta = (j1 + 1) * K := by
      calc i + delta = j1 * K + r0 + (K - r0) := by rw [hiK]
        _ = j1 * K + K := by omega
        _ = (j1 + 1) * K := by ring
    have hwp_j0 : wordPerm n (by omega) (slice (liftCarpi n w) ((j1 + 1) * K) p) = 1 := by
      rw [← hi_slide]; exact hslide_ker delta hdel_le_E
    set E' := E - delta
    set ew := E' / K
    refine ⟨j1 + 1, q, ew, hq4_ge, hker_to_psi (j1 + 1) hwp_j0, ?_, ?_⟩
    · intro k hk
      have hmul : (k + 1) * K ≤ E' := by
        have h1 : k + 1 ≤ ew := by omega
        have h2 : ew * K ≤ E' := by rw [Nat.mul_comm]; exact Nat.mul_div_le E' K
        exact le_trans (Nat.mul_le_mul_right K h1) h2
      have h1 : i ≤ (j1 + 1 + k) * K + L * h := by
        have : (j1 + 1) * K ≤ (j1 + 1 + k) * K := Nat.mul_le_mul_right K (by omega)
        omega
      have h2 : (j1 + 1 + k + 1) * K ≤ i + E := by
        have : (j1 + 1 + k + 1) * K = (j1 + 1) * K + (k + 1) * K := by ring
        omega
      have hres := hz_match_at (j1 + 1 + k) h1 h2
      rw [show j1 + 1 + k + q = j1 + 1 + q + k by omega] at hres
      exact hres
    · have hK_ew : E' < (ew + 1) * K := by
        have hdm : K * ew + E' % K = E' := Nat.div_add_mod E' K
        have hlt := Nat.mod_lt E' hK_pos
        have hEq : (ew + 1) * K = K * ew + K := by ring
        omega
      have h2L' : h ≤ 2 * L := by simp [h, L, carpiL]; omega
      have hE'_ge : q * (L + 1) ≤ E' + 2 * h - 1 := by omega
      have hineq : (q - 4) * (L + 1) < (ew + 1) * h * (L + 1) := by
        have hEq : (ew + 1) * K = (ew + 1) * h * (L + 1) := by ring
        have h4 : (q - 4) * (L + 1) + 4 * (L + 1) = q * (L + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hq4_ge]
        omega
      have hhe : q - 3 ≤ (ew + 1) * h := by
        have := Nat.lt_of_mul_lt_mul_right hineq
        omega
      have hnp : n * q = h * q + q := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ n)
        calc n * q = (h + 1) * q := by rw [this]
          _ = h * q + q := by ring
      have hmul_eq : h * (q + ew + 1) = h * q + (ew + 1) * h := by ring
      change h * (q + ew + 1) ≥ n * q - 3
      omega

end Carpi

/-! ### Section 3A: Case n >= 33 via Carpi Paper-Folding Word alpha (100% Analytic) -/

section CarpiAlpha

def strip3 : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if k % 3 = 0 then strip3 fuel (k / 3) else k

lemma strip3_fuel_eq : ∀ fuel1 fuel2 k, k ≤ fuel1 → k ≤ fuel2 → strip3 fuel1 k = strip3 fuel2 k
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, k, h1, _ => by
    have hk0 : k = 0 := by omega
    subst hk0
    clear h1
    induction ‹ℕ› with
    | zero => simp [strip3]
    | succ f ih => simpa [strip3] using ih
  | _ + 1, 0, k, _, h2 => by
    have hk0 : k = 0 := by omega
    subst hk0
    clear h2
    induction ‹ℕ› with
    | zero => simp [strip3]
    | succ f ih => simpa [strip3] using ih
  | f1 + 1, f2 + 1, k, h1, h2 => by
    simp only [strip3]
    split_ifs with h3
    · exact strip3_fuel_eq f1 f2 (k / 3) (by omega) (by omega)
    · rfl

def carpiBeta (k : ℕ) : Bool := decide (strip3 k k % 3 = 2)

lemma carpiBeta_mod1 (k : ℕ) (hk : k % 3 = 1) : carpiBeta k = false := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [carpiBeta, strip3, hk]
    simp [hk]

lemma carpiBeta_mod2 (k : ℕ) (hk : k % 3 = 2) : carpiBeta k = true := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [carpiBeta, strip3, hk]
    simp [hk]

lemma carpiBeta_mul3 (k : ℕ) (hk : 1 ≤ k) : carpiBeta (3 * k) = carpiBeta k := by
  have hpos : 1 ≤ 3 * k := by omega
  have h1 : strip3 (3 * k) (3 * k) = strip3 (3 * k - 1) k := by
    cases h3 : 3 * k with
    | zero => omega
    | succ m =>
      have hmod : (m + 1) % 3 = 0 := by omega
      have hdiv : (m + 1) / 3 = k := by omega
      simp [strip3, hmod, hdiv]
  simp only [carpiBeta, h1]
  rw [strip3_fuel_eq (3 * k - 1) k k (by omega) (le_refl _)]

/-- Carpi Lemma 9.2: If carpiBeta agrees on [i, i + 3^k) and [i + q, i + q + 3^k) (i >= 1),
    then 3^k | q! -/
lemma carpiBeta_period_dvd_pow3 :
    ∀ k i q : ℕ, 1 ≤ i →
      (∀ t < 3 ^ k, carpiBeta (i + t) = carpiBeta (i + t + q)) → 3 ^ k ∣ q
  | 0, _, _, _, _ => one_dvd _
  | k + 1, i, q, hi, hmatch => by
    -- First show 3 | q from the 3-letter window at i, i+1, i+2!
    have h3 : 3 ∣ q := by
      have h3pow : 3 ≤ 3 ^ (k + 1) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) (by omega : 1 ≤ k + 1)
        simpa using this
      have hm0 := hmatch 0 (by omega)
      have hm1 := hmatch 1 (by omega)
      have hm2 := hmatch 2 (by omega)
      -- Residue of i mod 3 vs (i + q) mod 3:
      -- i % 3 = 1 -> (false, true, _)
      -- i % 3 = 2 -> (true, _, false)
      -- i % 3 = 0 -> (_, false, true)
      -- These 3 patterns are pairwise disjoint!
      have hi3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      have hj3 : (i + q) % 3 = 0 ∨ (i + q) % 3 = 1 ∨ (i + q) % 3 = 2 := by omega
      have hsame : i % 3 = (i + q) % 3 := by
        rcases hi3 with r1 | r1 | r1 <;> rcases hj3 with r2 | r2 | r2
        · omega
        · rw [carpiBeta_mod1 (i + 1) (by omega), carpiBeta_mod2 (i + 1 + q) (by omega)] at hm1
          exact absurd hm1 (by decide)
        · rw [carpiBeta_mod2 (i + 2) (by omega), carpiBeta_mod1 (i + 2 + q) (by omega)] at hm2
          exact absurd hm2 (by decide)
        · rw [carpiBeta_mod2 (i + 1) (by omega), carpiBeta_mod1 (i + 1 + q) (by omega)] at hm1
          exact absurd hm1 (by decide)
        · omega
        · rw [carpiBeta_mod1 (i + 0) (by omega), carpiBeta_mod2 (i + 0 + q) (by omega)] at hm0
          exact absurd hm0 (by decide)
        · rw [carpiBeta_mod1 (i + 2) (by omega), carpiBeta_mod2 (i + 2 + q) (by omega)] at hm2
          exact absurd hm2 (by decide)
        · rw [carpiBeta_mod2 (i + 0) (by omega), carpiBeta_mod1 (i + 0 + q) (by omega)] at hm0
          exact absurd hm0 (by decide)
        · omega
      exact Nat.dvd_of_mod_eq_zero (by omega)
    rcases h3 with ⟨q', rfl⟩
    -- Pick first multiple of 3 in [i, i + 3^(k+1)): j0 = (i + 2) / 3!
    set j0 := (i + 2) / 3
    have hj0_ge : 1 ≤ j0 := by omega
    have hsub : ∀ s < 3 ^ k, carpiBeta (j0 + s) = carpiBeta (j0 + s + q') := by
      intro s hs
      have ht_lt : 3 * (j0 + s) - i < 3 ^ (k + 1) := by
        have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        omega
      have h1 := hmatch (3 * (j0 + s) - i) ht_lt
      have hadd1 : i + (3 * (j0 + s) - i) = 3 * (j0 + s) := by omega
      have hadd2 : 3 * (j0 + s) + 3 * q' = 3 * (j0 + s + q') := by ring
      rw [hadd1, hadd2, carpiBeta_mul3 (j0 + s) (by omega),
          carpiBeta_mul3 (j0 + s + q') (by omega)] at h1
      exact h1
    have ih := carpiBeta_period_dvd_pow3 k j0 q' hj0_ge hsub
    rcases ih with ⟨c, hc⟩
    exact ⟨c, by rw [hc]; ring⟩

def padic4Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k => if k % 4 = 0 then 1 + padic4Aux fuel (k / 4) else 0

lemma padic4Aux_ge_iff : ∀ fuel b k, 1 ≤ k → k ≤ fuel → b ≤ fuel →
    (b ≤ padic4Aux fuel k ↔ 4 ^ b ∣ k)
  | 0, b, k, hk1, hkf, _ => by omega
  | fuel + 1, 0, k, _, _, _ => by simp
  | fuel + 1, b + 1, k, hk1, hkf, hbf => by
    simp only [padic4Aux]
    split_ifs with h4
    · have hk4 : 1 ≤ k / 4 := by omega
      have hkf' : k / 4 ≤ fuel := by omega
      have ih := padic4Aux_ge_iff fuel b (k / 4) hk4 hkf' (by omega)
      constructor
      · intro hle
        have h1 : 4 ^ b ∣ k / 4 := ih.mp (by omega)
        rcases h1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hdm := Nat.div_add_mod k 4
        rw [h4, hc] at hdm; calc k = 4 * (4 ^ b * c) := by omega
          _ = 4 ^ (b + 1) * c := by ring
      · rintro ⟨c, hc⟩
        have hdiv : k / 4 = 4 ^ b * c := by
          have : k = 4 * (4 ^ b * c) := by rw [hc]; ring
          rw [this, Nat.mul_div_right _ (by omega)]
        have : b ≤ padic4Aux fuel (k / 4) := ih.mpr ⟨c, hdiv⟩
        omega
    · constructor
      · intro hle; omega
      · rintro ⟨c, hc⟩
        exfalso; apply h4
        have : k = 4 * (4 ^ b * c) := by rw [hc]; ring
        rw [this, Nat.mul_mod_right]

def carpiAlpha (m : ℕ) (hm : 5 ≤ m) (idx : ℕ) : Fin m :=
  let k := idx + 1
  if k % 2 = 1 then
    if carpiBeta ((k + 1) / 2) then ⟨1, by omega⟩ else ⟨0, by omega⟩
  else
    ⟨min (m - 1) (1 + padic4Aux k k), by omega⟩

lemma carpiAlpha_ge_iff (m : ℕ) (hm : 5 ≤ m) (b : ℕ) (hb1 : 1 ≤ b) (hb2 : b ≤ m - 2) (idx : ℕ) :
    b + 1 ≤ (carpiAlpha m hm idx).val ↔ 4 ^ b ∣ idx + 1 := by
  unfold carpiAlpha
  dsimp only
  split_ifs with hodd hbeta
  · constructor
    · intro hle; dsimp only at hle; omega
    · intro hdvd
      exfalso
      have h2 : 2 ∣ 4 ^ b := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega))
      have h2k : 2 ∣ idx + 1 := dvd_trans h2 hdvd
      omega
  · constructor
    · intro hle; dsimp only at hle; omega
    · intro hdvd
      exfalso
      have h2 : 2 ∣ 4 ^ b := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega))
      have h2k : 2 ∣ idx + 1 := dvd_trans h2 hdvd
      omega
  · dsimp only
    constructor
    · intro hle
      have h1 : b ≤ padic4Aux (idx + 1) (idx + 1) := by omega
      have hbf : b ≤ idx + 1 := by
        by_contra hlt
        have : padic4Aux (idx + 1) (idx + 1) < b := by
          have hle_k : ∀ f x, padic4Aux f x ≤ f := by
            intro f; induction f with
            | zero => intro _; simp [padic4Aux]
            | succ f ih => intro x; simp only [padic4Aux]; split_ifs <;> [have := ih (x / 4); skip] <;> omega
          have := hle_k (idx + 1) (idx + 1); omega
        omega
      exact (padic4Aux_ge_iff (idx + 1) b (idx + 1) (by omega) (le_refl _) hbf).mp h1
    · intro hdvd
      have hpow_le : 4 ^ b ≤ idx + 1 := Nat.le_of_dvd (by omega) hdvd
      have hbf : b ≤ idx + 1 := by
        have h4b : b < 4 ^ b := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega : 2 ≤ 4) b)
        omega
      have h1 := (padic4Aux_ge_iff (idx + 1) b (idx + 1) (by omega) (le_refl _) hbf).mpr hdvd
      omega

/-- Exact count of multiples of M in [s, s + M * c) is c! -/
lemma count_multiples_interval (M s c : ℕ) (hM : 1 ≤ M) :
    ((List.range (M * c)).filter (fun t => decide (M ∣ s + t))).length = c := by
  have h1 : ∀ s0, ((List.range M).filter (fun t => decide (M ∣ s0 + t))).length = 1 := by
    intro s0
    set t0 := (M - s0 % M) % M
    have ht0 : t0 < M := Nat.mod_lt _ (by omega)
    have hhit : ∀ t < M, M ∣ s0 + t ↔ t = t0 := by
      intro t ht
      have hsM : s0 % M < M := Nat.mod_lt _ (by omega)
      constructor
      · intro hdvd
        have hmod : (s0 + t) % M = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have h1 : (s0 % M + t) % M = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod]
        by_cases h0 : s0 % M = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt ht] at h1
          have ht0_eq : t0 = 0 := by simp [t0, h0]
          omega
        · have hsum : s0 % M + t = M := by
            by_cases hlt : s0 % M + t < M
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · have hmod_sub : (s0 % M + t) % M = s0 % M + t - M := by
                have hsub : s0 % M + t = M + (s0 % M + t - M) := by omega
                conv_lhs => rw [hsub]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hmod_sub] at h1; omega
          have ht0_eq : t0 = M - s0 % M := by
            dsimp only [t0]; exact Nat.mod_eq_of_lt (by omega)
          omega
      · intro heq; subst heq
        apply Nat.dvd_of_mod_eq_zero
        have hsM' : s0 % M < M := Nat.mod_lt _ (by omega)
        by_cases h0 : s0 % M = 0
        · have ht0' : t0 = 0 := by simp [t0, h0]
          rw [ht0', Nat.add_zero]; exact h0
        · have ht0' : t0 = M - s0 % M := Nat.mod_eq_of_lt (by omega)
          rw [Nat.add_mod, ht0', Nat.mod_eq_of_lt (by omega : M - s0 % M < M),
              show s0 % M + (M - s0 % M) = M by omega, Nat.mod_self]
    have hfilt : (List.range M).filter (fun t => decide (M ∣ s0 + t)) =
        (List.range M).filter (fun t => decide (t = t0)) := by
      apply List.filter_congr
      intro t ht
      rw [List.mem_range] at ht
      simp [hhit t ht]
    rw [hfilt]
    have hcount : ∀ m, t0 < m → ((List.range m).filter (fun t => decide (t = t0))).length = 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rw [List.range_succ, List.filter_append, List.length_append]
        by_cases htm : t0 = m
        · subst htm
          have h0 : ((List.range t0).filter (fun t => decide (t = t0))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x hx; rw [List.mem_range] at hx; simp; omega
          simp [h0]
        · rw [ih (by omega)]; simp [show m ≠ t0 by omega]
    exact hcount M ht0
  induction c generalizing s with
  | zero => simp
  | succ c ih =>
    rw [show M * (c + 1) = M + M * c by ring, List.range_add, List.filter_append,
        List.length_append, h1 s, List.filter_map, List.length_map]
    have heq : (List.range (M * c)).filter ((fun t => decide (M ∣ s + t)) ∘ (M + ·)) =
        (List.range (M * c)).filter (fun t => decide (M ∣ (s + M) + t)) := by
      apply List.filter_congr; intro x _; simp [Nat.add_assoc]
    rw [heq, ih (s + M)]; omega

/-- Carpi Lemma 9.3: Any factor of carpiAlpha m of length q >= 1 in ker(psi) has 4^(m-1) | q! -/
lemma carpiAlpha_ker_dvd_pow4 (m : ℕ) (hm : 5 ≤ m) (i q : ℕ) (_hq : 1 ≤ q)
    (hker : ∀ a : Fin m, 4 ∣ (slice (carpiAlpha m hm) i q).count a) :
    4 ^ (m - 1) ∣ q := by
  -- Prove by induction on b <= m - 1 that 4^b | q!
  have hstep : ∀ b, b ≤ m - 1 → 4 ^ b ∣ q := by
    intro b
    induction b with
    | zero => intro _; exact one_dvd _
    | succ b ih =>
      intro hb_le
      by_cases hb0 : b = 0
      · subst hb0
        -- 4^1 | q: q = sum of counts, each divisible by 4!
        have hsum : (∑ a : Fin m, (slice (carpiAlpha m hm) i q).count a) = q := by
          have : ∀ l : List (Fin m), (∑ a : Fin m, l.count a) = l.length := by
            intro l; induction l with
            | nil => simp
            | cons x xs ihl =>
              simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ihl]
              have hsum1 : (∑ a : Fin m, if (x == a) = true then (1 : ℕ) else 0) = 1 := by
                have h1 : ∀ a : Fin m, (if (x == a) = true then (1 : ℕ) else 0) = if a = x then 1 else 0 := by
                  intro a; by_cases h : a = x
                  · subst h; simp
                  · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
                simp_rw [h1]; simp
              rw [hsum1]
          simpa using this (slice (carpiAlpha m hm) i q)
        rw [pow_one, ← hsum]
        exact Finset.dvd_sum fun a _ => hker a
      · have hb1 : 1 ≤ b := by omega
        have hb2 : b ≤ m - 2 := by omega
        rcases ih (by omega) with ⟨c, hc⟩
        -- Show 4 | c!
        have hcount_ge : ((List.range q).filter (fun t => decide (4 ^ b ∣ (i + 1) + t))).length =
            ∑ a ∈ Finset.univ.filter (fun a : Fin m => b + 1 ≤ a.val),
              (slice (carpiAlpha m hm) i q).count a := by
          -- Count of elements in slice with val >= b + 1 equals both sides!
          have hL : ((List.range q).filter (fun t => decide (4 ^ b ∣ (i + 1) + t))).length =
              ((slice (carpiAlpha m hm) i q).filter (fun a => decide (b + 1 ≤ a.val))).length := by
            simp only [slice, List.filter_map, List.length_map]
            congr 1
            apply List.filter_congr
            intro t _
            simp only [Function.comp_apply, decide_eq_decide]
            have h1 := carpiAlpha_ge_iff m hm b hb1 hb2 (i + t)
            rw [show i + t + 1 = i + 1 + t by omega] at h1
            exact h1.symm
          rw [hL]
          -- General list lemma: (l.filter p).length = sum_{a | p a} l.count a
          have hgen : ∀ l : List (Fin m),
              (l.filter (fun a => decide (b + 1 ≤ a.val))).length =
              ∑ a ∈ Finset.univ.filter (fun a : Fin m => b + 1 ≤ a.val), l.count a := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ihl =>
              simp only [List.filter_cons, List.count_cons, Finset.sum_add_distrib]
              rw [← ihl]
              by_cases hx : b + 1 ≤ x.val
              · simp only [hx, decide_true, ↓reduceIte, List.length_cons]
                have h1 : (∑ a ∈ Finset.univ.filter (fun a : Fin m => b + 1 ≤ a.val),
                    if (x == a) = true then (1 : ℕ) else 0) = 1 := by
                  have h2 : ∀ a : Fin m, (if (x == a) = true then (1 : ℕ) else 0) = if a = x then 1 else 0 := by
                    intro a; by_cases h : a = x
                    · subst h; simp
                    · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
                  simp_rw [h2]
                  rw [Finset.sum_ite_eq']
                  simp [show b < x.val by omega]
                rw [h1]
              · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
                have h1 : (∑ a ∈ Finset.univ.filter (fun a : Fin m => b + 1 ≤ a.val),
                    if (x == a) = true then (1 : ℕ) else 0) = 0 := by
                  apply Finset.sum_eq_zero
                  intro a ha
                  rw [Finset.mem_filter] at ha
                  have hne : x ≠ a := fun heq => by subst heq; exact hx ha.2
                  simp [beq_eq_false_iff_ne.mpr hne]
                omega
          exact hgen (slice (carpiAlpha m hm) i q)
        have hc_eq : ((List.range q).filter (fun t => decide (4 ^ b ∣ (i + 1) + t))).length = c := by
          rw [hc]
          exact count_multiples_interval (4 ^ b) (i + 1) c (Nat.one_le_pow b 4 (by omega))
        have h4c : 4 ∣ c := by
          rw [← hc_eq, hcount_ge]
          exact Finset.dvd_sum fun a _ => hker a
        rcases h4c with ⟨d, hd⟩
        exact ⟨d, by rw [hc, hd]; ring⟩
  exact hstep (m - 1) (le_refl _)

/-- Carpi Proposition 9.4 (all n >= 33): carpiAlpha m has NO psi_n-kernel repetition! -/
theorem carpiAlpha_no_psi_ker (n : ℕ) (hn : 33 ≤ n) :
    let m := carpiM n
    have hm : 5 ≤ m := by simp [m, carpiM]; omega
    ∀ j0 q ew : ℕ, 4 ≤ q →
      (∀ a : Fin m, 4 ∣ (slice (carpiAlpha m hm) j0 q).count a) →
      (∀ t < ew, carpiAlpha m hm (j0 + t) = carpiAlpha m hm (j0 + q + t)) →
      ¬ ((n - 1) * (q + ew + 1) ≥ n * q - 3) := by
  intro m hm j0 q ew hq4 hker hmatch hineq
  have h4m : 4 ^ (m - 1) ∣ q := carpiAlpha_ker_dvd_pow4 m hm j0 q (by omega) hker
  -- Prove 4^(m-1) >= 6*(n-1) + 4 for all n >= 33!
  have hpow4_big : 6 * (n - 1) + 4 ≤ 4 ^ (m - 1) := by
    have hn_le : n - 1 ≤ 6 * m + 7 := by simp [m, carpiM]; omega
    have hind : ∀ k, 5 ≤ k → 36 * k + 46 ≤ 4 ^ (k - 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk5 : k = 4
        · subst hk5; norm_num
        · have := ih (by omega)
          have hpow : 4 ^ (k + 1 - 1) = 4 * 4 ^ (k - 1) := by
            simp only [Nat.add_sub_cancel]
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          omega
    have := hind m hm
    omega
  -- Prove by induction on k that 3^k | q!
  have hall3 : ∀ k, 3 ^ k ∣ q := by
    intro k
    induction k with
    | zero => exact one_dvd _
    | succ k ih =>
      have hcop : Nat.Coprime (3 ^ k) (4 ^ (m - 1)) :=
        Nat.Coprime.pow k (m - 1) (by decide)
      have hmul_dvd : 3 ^ k * 4 ^ (m - 1) ∣ q := hcop.mul_dvd_of_dvd_of_dvd ih h4m
      have hq_ge : 3 ^ k * 4 ^ (m - 1) ≤ q := Nat.le_of_dvd (by omega) hmul_dvd
      have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      -- Deduce ew >= 2 * 3^(k + 1)!
      have hew_ge : 2 * 3 ^ (k + 1) ≤ ew := by
        have hnp : n * q = (n - 1) * q + q := by
          have := Nat.sub_add_cancel (by omega : 1 ≤ n)
          calc n * q = (n - 1 + 1) * q := by rw [this]
            _ = (n - 1) * q + q := by ring
        have hq_big : 2 * 3 ^ (k + 1) * (n - 1) + 4 ≤ q := by
          calc 2 * 3 ^ (k + 1) * (n - 1) + 4
              = 3 ^ k * (6 * (n - 1)) + 4 := by ring
            _ ≤ 3 ^ k * (6 * (n - 1)) + 3 ^ k * 4 := by nlinarith
            _ = 3 ^ k * (6 * (n - 1) + 4) := by ring
            _ ≤ 3 ^ k * 4 ^ (m - 1) := Nat.mul_le_mul_left _ hpow4_big
            _ ≤ q := hq_ge
        by_contra hlt
        have hle_ew : ew + 1 ≤ 2 * 3 ^ (k + 1) := by omega
        have hmul1 : (n - 1) * (q + ew + 1) = (n - 1) * q + (n - 1) * (ew + 1) := by ring
        have hmul2 : (n - 1) * (ew + 1) ≤ (n - 1) * (2 * 3 ^ (k + 1)) := Nat.mul_le_mul_left _ hle_ew
        have hcomm : (n - 1) * (2 * 3 ^ (k + 1)) = 2 * 3 ^ (k + 1) * (n - 1) := Nat.mul_comm _ _
        omega
      -- Since 2 | q (as 4^(m-1) | q), extract carpiBeta match on odd 1-indexed positions in [j0, j0 + ew)!
      have h2q : 2 ∣ q := dvd_trans (by decide : 2 ∣ 4) (dvd_trans (dvd_pow_self 4 (by omega)) h4m)
      rcases h2q with ⟨q', hq'⟩
      -- Pick first even idx >= j0 (so idx + 1 is odd!): i0 := (j0 + 1) / 2, idx(s) = 2*(i0 + s)!
      set i0 := (j0 + 1) / 2
      have hbeta_match : ∀ s < 3 ^ (k + 1), carpiBeta (i0 + 1 + s) = carpiBeta (i0 + 1 + s + q') := by
        intro s hs
        have ht_lt : 2 * (i0 + s) - j0 < ew := by omega
        have hm' := hmatch (2 * (i0 + s) - j0) ht_lt
        have hidx1 : j0 + (2 * (i0 + s) - j0) = 2 * (i0 + s) := by omega
        have hidx2 : j0 + q + (2 * (i0 + s) - j0) = 2 * (i0 + s + q') := by omega
        rw [hidx1, hidx2] at hm'
        have hval := congrArg Fin.val hm'
        simp only [carpiAlpha] at hval
        have hodd1 : (2 * (i0 + s) + 1) % 2 = 1 := by omega
        have hodd2 : (2 * (i0 + s + q') + 1) % 2 = 1 := by omega
        have hd1 : (2 * (i0 + s) + 1 + 1) / 2 = i0 + 1 + s := by omega
        have hd2 : (2 * (i0 + s + q') + 1 + 1) / 2 = i0 + 1 + s + q' := by omega
        simp only [hodd1, hodd2, ↓reduceIte, hd1, hd2] at hval
        cases hb1 : carpiBeta (i0 + 1 + s) <;> cases hb2 : carpiBeta (i0 + 1 + s + q') <;>
          simp [hb1, hb2] at hval ⊢
      have hdvd' := carpiBeta_period_dvd_pow3 (k + 1) (i0 + 1) q' (by omega) hbeta_match
      rw [hq']
      exact dvd_mul_of_dvd_right hdvd' 2
  have hlt := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := q)) (Nat.pow_le_pow_left (by omega : 2 ≤ 3) q)
  have hle := Nat.le_of_dvd (by omega) (hall3 q)
  omega

/-- COMPLETE ANALYTIC PROOF OF pure-dejean-words-all FOR ALL n >= 33 (ZERO SORRY, ZERO COMPUTATION)! -/
theorem pure_dejean_ge_33 (n : ℕ) (hn : 33 ≤ n) :
    ∃ x : ℕ → Fin n, ∀ i L p : ℕ, 1 ≤ L → HasPeriod x i L p →
      (L : ℚ) / p ≤ n / (n - 1) ∧ ((L : ℚ) / p = n / (n - 1) → L = n) := by
  have hm : 5 ≤ carpiM n := by simp [carpiM]; omega
  refine ⟨pansiotWord n (by omega) (liftCarpi n (carpiAlpha (carpiM n) hm)), ?_⟩
  apply pansiot_pure_of_no_stab_and_no_ker n (by omega)
  · intro i p k hk2 hkh hp1 hp2
    exact carpi_no_stab n (by omega) (carpiAlpha (carpiM n) hm) i p k hk2 hkh hp1 hp2
  · intro i p E hp1 hE1 hpe hker hmatch
    rcases carpi_ker_lift n (by omega) (carpiAlpha (carpiM n) hm) i p E hp1 hE1 hpe hker hmatch with
      ⟨j0, q, ew, hq4, hpsi, hwm, hineq⟩
    exact carpiAlpha_no_psi_ker n hn j0 q ew hq4 hpsi hwm hineq

end CarpiAlpha

/-! ### Section 3B: Case 27 <= n <= 32 via CMR20 3-Uniform Morphism g on Fin 4 -/

section CMR20

def gBit (a : Fin 4) (r : ℕ) : Fin 4 :=
  match a.val, r with
  | 0, 0 => 0 | 0, 1 => 0 | 0, _ => 1
  | 1, 0 => 0 | 1, 1 => 0 | 1, _ => 3
  | 2, 0 => 0 | 2, 1 => 0 | 2, _ => 2
  | _, 0 => 0 | _, 1 => 1 | _, _ => 2

def gStep (a : Fin 4) : List (Fin 4) :=
  [gBit a 0, gBit a 1, gBit a 2]

def gFlat (l : List (Fin 4)) : List (Fin 4) :=
  l.flatMap gStep

def gIter : ℕ → List (Fin 4) → List (Fin 4)
  | 0, l => l
  | k + 1, l => gIter k (gFlat l)

def gWordAux : ℕ → ℕ → Fin 4
  | 0, _ => 0
  | fuel + 1, i => if i = 0 then 0 else gBit (gWordAux fuel (i / 3)) (i % 3)

lemma gWordAux_fuel_eq : ∀ f1 f2 i, i ≤ f1 → i ≤ f2 → gWordAux f1 i = gWordAux f2 i
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, i, h1, _ => by
    have hi0 : i = 0 := by omega
    subst hi0; simp [gWordAux]
  | _ + 1, 0, i, _, h2 => by
    have hi0 : i = 0 := by omega
    subst hi0; simp [gWordAux]
  | f1 + 1, f2 + 1, i, h1, h2 => by
    simp only [gWordAux]
    split_ifs with hi0
    · rfl
    · congr 1; exact gWordAux_fuel_eq f1 f2 (i / 3) (by omega) (by omega)

def gWord (i : ℕ) : Fin 4 := gWordAux i i

lemma gWord_zero : gWord 0 = 0 := rfl

lemma gWord_step (q r : ℕ) (hr : r < 3) : gWord (3 * q + r) = gBit (gWord q) r := by
  by_cases h0 : 3 * q + r = 0
  · have hq0 : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq0; subst hr0; decide
  · unfold gWord
    cases hEq : 3 * q + r with
    | zero => omega
    | succ m =>
      simp only [gWordAux, Nat.succ_ne_zero, ↓reduceIte]
      have hdiv : (m + 1) / 3 = q := by omega
      have hmod : (m + 1) % 3 = r := by omega
      rw [hdiv, hmod, gWordAux_fuel_eq m q q (by omega) (le_refl _)]

lemma gStep_inj : ∀ a b : Fin 4, gStep a = gStep b → a = b := by decide

lemma gFlat_length (l : List (Fin 4)) : (gFlat l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp [gFlat, gStep]; omega

lemma gFlat_append (l1 l2 : List (Fin 4)) : gFlat (l1 ++ l2) = gFlat l1 ++ gFlat l2 := by
  simp [gFlat]

lemma slice_gWord_mul3 (i L : ℕ) : slice gWord (3 * i) (3 * L) = gFlat (slice gWord i L) := by
  induction L with
  | zero => simp [slice, gFlat]
  | succ L ih =>
    rw [show 3 * (L + 1) = 3 * L + 3 by ring, slice_add, ih]
    conv_rhs => rw [slice_succ, gFlat_append]
    congr 1
    simp only [gFlat, List.flatMap_cons, List.flatMap_nil, List.append_nil, gStep]
    have h3 : slice gWord (3 * i + 3 * L) 3 =
        [gWord (3 * (i + L) + 0), gWord (3 * (i + L) + 1), gWord (3 * (i + L) + 2)] := by
      simp [slice, List.range_succ]
      refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega
    rw [h3, gWord_step (i + L) 0 (by omega), gWord_step (i + L) 1 (by omega),
        gWord_step (i + L) 2 (by omega)]

lemma slice_gWord_pow3 : ∀ k i L : ℕ,
    slice gWord (3 ^ k * i) (3 ^ k * L) = gIter k (slice gWord i L)
  | 0, i, L => by simp [gIter]
  | k + 1, i, L => by
    have h1 : 3 ^ (k + 1) * i = 3 ^ k * (3 * i) := by ring
    have h2 : 3 ^ (k + 1) * L = 3 ^ k * (3 * L) := by ring
    rw [h1, h2, slice_gWord_pow3 k (3 * i) (3 * L), slice_gWord_mul3]
    rfl

def inS2 (a b : Fin 4) : Bool :=
  match a.val, b.val with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 2, 0 | 3, 0 => true
  | _, _ => false

lemma inS2_inner : ∀ (a : Fin 4) (r : Fin 2), inS2 (gBit a r.val) (gBit a (r.val + 1)) = true := by
  decide

lemma inS2_cross : ∀ a b : Fin 4, inS2 a b = true → inS2 (gBit a 2) (gBit b 0) = true := by
  decide

lemma gWord_pair_inS2 : ∀ i : ℕ, inS2 (gWord i) (gWord (i + 1)) = true := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : gWord 0 = 0 := gWord_zero
      have h1 : gWord 1 = 0 := by
        have := gWord_step 0 1 (by omega); simpa [gWord_zero, gBit] using this
      rw [h0, h1]; decide
    · set q := i / 3
      set r := i % 3
      have hr : r < 3 := Nat.mod_lt i (by omega)
      have hi_eq : i = 3 * q + r := by have := Nat.div_add_mod i 3; omega
      by_cases hr2 : r < 2
      · rw [hi_eq, gWord_step q r hr, show 3 * q + r + 1 = 3 * q + (r + 1) by omega,
            gWord_step q (r + 1) (by omega)]
        exact inS2_inner (gWord q) ⟨r, hr2⟩
      · have hr_eq : r = 2 := by omega
        rw [hi_eq, hr_eq, gWord_step q 2 (by omega), show 3 * q + 2 + 1 = 3 * (q + 1) + 0 by omega,
            gWord_step (q + 1) 0 (by omega)]
        exact inS2_cross (gWord q) (gWord (q + 1)) (ih q (by omega))

lemma gFlat_sync3_dec :
    ∀ (a1 b1 a2 b2 : Fin 4) (r1 r2 : Fin 3),
      inS2 a1 b1 = true → inS2 a2 b2 = true →
      ((gFlat [a1, b1]).drop r1.val).take 3 = ((gFlat [a2, b2]).drop r2.val).take 3 →
      r1 = r2 := by
  decide

lemma slice_gWord_len3_in_gFlat (i : ℕ) :
    slice gWord i 3 = ((gFlat [gWord (i / 3), gWord (i / 3 + 1)]).drop (i % 3)).take 3 := by
  set q := i / 3
  set r := i % 3
  have hr : r < 3 := Nat.mod_lt i (by omega)
  have hi : 3 * q + r = i := Nat.div_add_mod i 3
  have h2 : slice gWord (3 * q) 6 = gFlat [gWord q, gWord (q + 1)] := by
    have := slice_gWord_mul3 q 2
    have hslice2 : slice gWord q 2 = [gWord q, gWord (q + 1)] := by
      simp [slice, List.range_succ]
    simpa [hslice2] using this
  rw [← h2]
  have hsplit : slice gWord (3 * q) 6 =
      slice gWord (3 * q) r ++ slice gWord i 3 ++ slice gWord (i + 3) (3 - r) := by
    have h1 : slice gWord (3 * q) 6 = slice gWord (3 * q) (r + 3) ++ slice gWord (3 * q + (r + 3)) (3 - r) := by
      rw [← slice_add, show r + 3 + (3 - r) = 6 by omega]
    rw [h1, slice_add, hi, show 3 * q + (r + 3) = i + 3 by omega]
  rw [hsplit, List.append_assoc, List.drop_append_of_le_length (by simp),
      List.drop_eq_nil_of_le (by simp), List.nil_append,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

lemma gWord_sync3 (i j : ℕ) (h : slice gWord i 3 = slice gWord j 3) : i % 3 = j % 3 := by
  rw [slice_gWord_len3_in_gFlat i, slice_gWord_len3_in_gFlat j] at h
  have hr := gFlat_sync3_dec (gWord (i / 3)) (gWord (i / 3 + 1))
    (gWord (j / 3)) (gWord (j / 3 + 1)) ⟨i % 3, Nat.mod_lt _ (by omega)⟩
    ⟨j % 3, Nat.mod_lt _ (by omega)⟩ (gWord_pair_inS2 _) (gWord_pair_inS2 _) h
  exact congrArg Fin.val hr

lemma gFlat_counts (u : List (Fin 4)) :
    (gFlat u).count 0 = 2 * u.count 0 + 2 * u.count 1 + 2 * u.count 2 + u.count 3 ∧
    (gFlat u).count 1 = u.count 0 + u.count 3 ∧
    (gFlat u).count 2 = u.count 2 + u.count 3 ∧
    (gFlat u).count 3 = u.count 1 := by
  induction u with
  | nil => simp [gFlat]
  | cons a xs ih =>
    have hstep : gFlat (a :: xs) = gStep a ++ gFlat xs := rfl
    rw [hstep, List.count_append, List.count_append, List.count_append, List.count_append]
    fin_cases a <;> simp [gStep, gBit] <;> omega

lemma gFlat_ker_pullback (u : List (Fin 4)) (hker : ∀ a : Fin 4, 4 ∣ (gFlat u).count a) :
    ∀ a : Fin 4, 4 ∣ u.count a := by
  have hc := gFlat_counts u
  rcases hker 0 with ⟨k0, hk0⟩
  rcases hker 1 with ⟨k1, hk1⟩
  rcases hker 2 with ⟨k2, hk2⟩
  rcases hker 3 with ⟨k3, hk3⟩
  have hu1 : 4 ∣ u.count 1 := ⟨k3, by omega⟩
  have hu3 : 4 ∣ u.count 3 := by
    have hmod : (3 * u.count 3) % 4 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero (by omega)
  rcases hu3 with ⟨m3, hm3⟩
  have hu0 : 4 ∣ u.count 0 := ⟨k1 - m3, by omega⟩
  have hu2 : 4 ∣ u.count 2 := ⟨k2 - m3, by omega⟩
  intro a; fin_cases a
  · exact hu0
  · exact hu1
  · exact hu2
  · exact ⟨m3, hm3⟩

/-- Fast 2-bit packed-Nat CMR20 kernel verifier on g^5(0) and g^5(S2). -/
def listMatch : List (Fin 4) → List (Fin 4) → ℕ
  | a :: as, b :: bs => if a == b then 1 + listMatch as bs else 0
  | _, _ => 0

lemma listMatch_ge_of_eq : ∀ m (l1 l2 : List (Fin 4))
    (h1 : m ≤ l1.length) (h2 : m ≤ l2.length),
    (∀ k (hk1 : k < m), l1[k]'(by omega) = l2[k]'(by omega)) →
    m ≤ listMatch l1 l2
  | 0, _, _, _, _, _ => Nat.zero_le _
  | m + 1, [], _, h1, _, _ => by simp at h1
  | m + 1, _, [], _, h2, _ => by simp at h2
  | m + 1, a :: as, b :: bs, h1, h2, heq => by
    simp only [listMatch]
    have h0 : a = b := heq 0 (by omega)
    rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]
    have ih := listMatch_ge_of_eq m as bs (by simpa using h1) (by simpa using h2)
      (fun k hk => by simpa using heq (k + 1) (by omega))
    omega

lemma listMatch_getElem_eq : ∀ (l1 l2 : List (Fin 4)) (k : ℕ),
    k < listMatch l1 l2 →
    ∃ (h1 : k < l1.length) (h2 : k < l2.length), l1[k]'h1 = l2[k]'h2
  | [], _, _, hk => by simp [listMatch] at hk
  | _, [], _, hk => by simp [listMatch] at hk
  | a :: as, b :: bs, k, hk => by
    simp only [listMatch] at hk
    split_ifs at hk with hab
    · have hab' : a = b := beq_iff_eq.mp hab
      cases k with
      | zero => exact ⟨by simp, by simp, hab'⟩
      | succ k =>
        rcases listMatch_getElem_eq as bs k (by omega) with ⟨h1, h2, heq⟩
        exact ⟨by simpa using Nat.succ_lt_succ h1, by simpa using Nat.succ_lt_succ h2, heq⟩
    · omega

lemma listMatch_mismatch : ∀ (l1 l2 : List (Fin 4))
    (h1 : listMatch l1 l2 < l1.length) (h2 : listMatch l1 l2 < l2.length),
    l1[listMatch l1 l2]'h1 ≠ l2[listMatch l1 l2]'h2
  | [], _, h1, _ => by simp at h1
  | _, [], _, h2 => by simp at h2
  | a :: as, b :: bs, h1, h2 => by
    by_cases hab : a = b
    · subst hab
      have hlm : listMatch (a :: as) (a :: bs) = listMatch as bs + 1 := by simp [listMatch, Nat.add_comm]
      have h1' : listMatch as bs < as.length := by simp [hlm] at h1; omega
      have h2' : listMatch as bs < bs.length := by simp [hlm] at h2; omega
      have ih := listMatch_mismatch as bs h1' h2'
      intro heq
      apply ih
      simpa [hlm] using heq
    · have hlm : listMatch (a :: as) (b :: bs) = 0 := by
        simp [listMatch, beq_eq_false_iff_ne.mpr hab]
      intro heq
      apply hab
      simpa [hlm] using heq

def checkLiftList (pq : ℕ) : List (Fin 4) → List (Fin 4) → Bool
  | _, [] => true
  | [], _ => true
  | a :: as, b :: bs =>
    let yl := listMatch (a :: as) (b :: bs)
    if 31 * (yl + 2) ≥ pq then false
    else checkLiftList pq as bs

lemma checkLiftList_sound : ∀ j (pq : ℕ) (l1 l2 : List (Fin 4)),
    checkLiftList pq l1 l2 = true → j < l1.length → j < l2.length →
    31 * (listMatch (l1.drop j) (l2.drop j) + 2) < pq
  | _, _, [], _, _, h1, _ => by simp at h1
  | _, _, _, [], _, _, h2 => by simp at h2
  | 0, pq, a :: as, b :: bs, hok, _, _ => by
    simp only [checkLiftList, List.drop_zero] at hok ⊢
    by_cases hbad : 31 * (listMatch (a :: as) (b :: bs) + 2) ≥ pq
    · rw [if_pos hbad] at hok; exact absurd hok (by decide)
    · omega
  | j + 1, pq, a :: as, b :: bs, hok, h1, h2 => by
    simp only [checkLiftList] at hok
    by_cases hbad : 31 * (listMatch (a :: as) (b :: bs) + 2) ≥ pq
    · rw [if_pos hbad] at hok; exact absurd hok (by decide)
    · rw [if_neg hbad] at hok
      simpa [List.drop_succ_cons] using
        checkLiftList_sound j pq as bs hok (by simpa using h1) (by simpa using h2)

def pack4 : List (Fin 4) → ℕ
  | [] => 0
  | a :: xs => a.val + 4 * pack4 xs

lemma pack4_drop : ∀ k (l : List (Fin 4)), pack4 (l.drop k) = pack4 l >>> (2 * k)
  | 0, l => by simp
  | k + 1, [] => by simp [pack4, Nat.shiftRight_eq_div_pow]
  | k + 1, a :: xs => by
    simp only [List.drop_succ_cons, pack4_drop k xs, pack4, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt a.isLt, Nat.zero_add]

lemma pack4_get (l : List (Fin 4)) (k : ℕ) (hk : k < l.length) :
    (pack4 l >>> (2 * k)) &&& 3 = (l[k]'hk).val := by
  rw [← pack4_drop k l, List.drop_eq_getElem_cons hk, pack4]
  simp only [show (3 : ℕ) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (l[k]'hk).isLt]

def matchBits : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if (a &&& 3) == (b &&& 3) then 1 + matchBits fuel (a >>> 2) (b >>> 2) else 0

lemma matchBits_eq_listMatch :
    ∀ (l2 l1 : List (Fin 4)), l2.length ≤ l1.length →
      matchBits l2.length (pack4 l1) (pack4 l2) = listMatch l1 l2
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp at h
  | b :: bs, a :: as, h => by
    simp only [List.length_cons, matchBits, pack4, listMatch]
    have hmod_a : (a.val + 4 * pack4 as) &&& 3 = a.val := by
      rw [show (3 : ℕ) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
    have hmod_b : (b.val + 4 * pack4 bs) &&& 3 = b.val := by
      rw [show (3 : ℕ) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    have hsh_a : (a.val + 4 * pack4 as) >>> 2 = pack4 as := by
      rw [Nat.shiftRight_eq_div_pow, show (2 ^ 2 : ℕ) = 4 by rfl,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt a.isLt, Nat.zero_add]
    have hsh_b : (b.val + 4 * pack4 bs) >>> 2 = pack4 bs := by
      rw [Nat.shiftRight_eq_div_pow, show (2 ^ 2 : ℕ) = 4 by rfl,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    rw [hmod_a, hmod_b, hsh_a, hsh_b]
    by_cases hab : a = b
    · subst hab; simp [matchBits_eq_listMatch bs as (by simpa using h)]
    · have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
      simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hab]

def addCnt4 (c a : ℕ) : ℕ :=
  if a == 0 then c + 1
  else if a == 1 then c + 256
  else if a == 2 then c + 65536
  else c + 16777216

def cntPack (l : List (Fin 4)) : ℕ :=
  l.count 0 + 256 * l.count 1 + 65536 * l.count 2 + 16777216 * l.count 3

lemma cntPack_append_singleton (l : List (Fin 4)) (a : Fin 4) :
    cntPack (l ++ [a]) = addCnt4 (cntPack l) a.val := by
  fin_cases a <;> simp [cntPack, addCnt4, List.count_append] <;> ring

lemma cntPack_ker_iff (l : List (Fin 4)) (hlen : l.length ≤ 156) :
    ((cntPack l &&& 3) == 0 && ((cntPack l >>> 8) &&& 3) == 0 &&
     ((cntPack l >>> 16) &&& 3) == 0 && ((cntPack l >>> 24) &&& 3) == 0) = true ↔
    ∀ a : Fin 4, 4 ∣ l.count a := by
  have hle : ∀ a : Fin 4, l.count a ≤ 156 := fun a => le_trans (List.count_le_length) hlen
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  simp only [cntPack, Bool.and_eq_true, beq_iff_eq, show (3 : ℕ) = 2 ^ 2 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have hm0 : (l.count 0 + 256 * l.count 1 + 65536 * l.count 2 + 16777216 * l.count 3) % 4 = l.count 0 % 4 := by
    omega
  have hm1 : (l.count 0 + 256 * l.count 1 + 65536 * l.count 2 + 16777216 * l.count 3) / 256 % 4 = l.count 1 % 4 := by
    omega
  have hm2 : (l.count 0 + 256 * l.count 1 + 65536 * l.count 2 + 16777216 * l.count 3) / 65536 % 4 = l.count 2 % 4 := by
    omega
  have hm3 : (l.count 0 + 256 * l.count 1 + 65536 * l.count 2 + 16777216 * l.count 3) / 16777216 % 4 = l.count 3 % 4 := by
    omega
  rw [show (2 ^ 8 : ℕ) = 256 by rfl, show (2 ^ 16 : ℕ) = 65536 by rfl,
      show (2 ^ 24 : ℕ) = 16777216 by rfl, hm0, hm1, hm2, hm3]
  constructor
  · rintro ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ a
    fin_cases a
    · exact Nat.dvd_of_mod_eq_zero c0
    · exact Nat.dvd_of_mod_eq_zero c1
    · exact Nat.dvd_of_mod_eq_zero c2
    · exact Nat.dvd_of_mod_eq_zero c3
  · intro hall
    exact ⟨⟨⟨Nat.mod_eq_zero_of_dvd (hall 0), Nat.mod_eq_zero_of_dvd (hall 1)⟩,
            Nat.mod_eq_zero_of_dvd (hall 2)⟩, Nat.mod_eq_zero_of_dvd (hall 3)⟩

def checkPos4Step (w_i : List (Fin 4)) (prev : Option (Fin 4)) (wBits wLen cur' q' cnt4 : ℕ) : Bool :=
  if (cnt4 &&& 3) == 0 && ((cnt4 >>> 8) &&& 3) == 0 &&
     ((cnt4 >>> 16) &&& 3) == 0 && ((cnt4 >>> 24) &&& 3) == 0 then
    if q' ≤ 34 then false
    else
      let y := matchBits (wLen - q') wBits cur'
      if 31 * (q' + y + 1) ≥ 32 * q' - 3 then false
      else if y ≤ 3 && q' ≤ 31 * (y + 2) then
        let ctx := match prev with
          | none => w_i.take (q' + y + 1)
          | some p => p :: w_i.take (q' + y + 1)
        let gw := gFlat ctx
        checkLiftList (3 * q') gw (gw.drop (3 * q'))
      else true
  else true

def checkPos4 (w_i : List (Fin 4)) (prev : Option (Fin 4)) (wBits wLen : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | steps + 1, cur, q, cnt =>
    let q' := q + 4
    let cnt1 := addCnt4 cnt (cur &&& 3)
    let cnt2 := addCnt4 cnt1 ((cur >>> 2) &&& 3)
    let cnt3 := addCnt4 cnt2 ((cur >>> 4) &&& 3)
    let cnt4 := addCnt4 cnt3 ((cur >>> 6) &&& 3)
    let cur' := cur >>> 8
    if checkPos4Step w_i prev wBits wLen cur' q' cnt4 then
      checkPos4 w_i prev wBits wLen steps cur' q' cnt4
    else false

lemma checkPos4_sound :
    ∀ steps (w_i : List (Fin 4)) (prev : Option (Fin 4)) (q0 q : ℕ),
      checkPos4 w_i prev (pack4 w_i) w_i.length steps (pack4 w_i >>> (2 * q0)) q0 (cntPack (w_i.take q0)) = true →
      4 ∣ q0 → 4 ∣ q → q0 < q → q ≤ q0 + 4 * steps → q0 + 4 * steps ≤ 156 → 156 ≤ w_i.length →
      (∀ a : Fin 4, 4 ∣ (w_i.take q).count a) →
      34 < q ∧
      31 * (q + listMatch w_i (w_i.drop q) + 1) < 32 * q - 3 ∧
      (listMatch w_i (w_i.drop q) ≤ 3 → q ≤ 31 * (listMatch w_i (w_i.drop q) + 2) →
        let y := listMatch w_i (w_i.drop q)
        let ctx := match prev with
          | none => w_i.take (q + y + 1)
          | some p => p :: w_i.take (q + y + 1)
        let gw := gFlat ctx
        checkLiftList (3 * q) gw (gw.drop (3 * q)) = true)
  | 0, _, _, _, _, _, _, _, hlt, hle, _, _, _ => by omega
  | steps + 1, w_i, prev, q0, q, hok, h40, h4q, hlt, hle, h156, hlen, hker => by
    simp only [checkPos4] at hok
    have hsh : ∀ k, (pack4 w_i >>> (2 * q0)) >>> (2 * k) = pack4 w_i >>> (2 * (q0 + k)) := by
      intro k
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    have hb0 : (pack4 w_i >>> (2 * q0)) &&& 3 = (w_i[q0]'(by omega)).val := pack4_get w_i q0 (by omega)
    have hb1 : ((pack4 w_i >>> (2 * q0)) >>> 2) &&& 3 = (w_i[q0 + 1]'(by omega)).val := by
      have h : (pack4 w_i >>> (2 * q0)) >>> 2 = pack4 w_i >>> (2 * (q0 + 1)) := hsh 1
      rw [h]; exact pack4_get w_i (q0 + 1) (by omega)
    have hb2 : ((pack4 w_i >>> (2 * q0)) >>> 4) &&& 3 = (w_i[q0 + 2]'(by omega)).val := by
      have h : (pack4 w_i >>> (2 * q0)) >>> 4 = pack4 w_i >>> (2 * (q0 + 2)) := hsh 2
      rw [h]; exact pack4_get w_i (q0 + 2) (by omega)
    have hb3 : ((pack4 w_i >>> (2 * q0)) >>> 6) &&& 3 = (w_i[q0 + 3]'(by omega)).val := by
      have h : (pack4 w_i >>> (2 * q0)) >>> 6 = pack4 w_i >>> (2 * (q0 + 3)) := hsh 3
      rw [h]; exact pack4_get w_i (q0 + 3) (by omega)
    have hcur' : (pack4 w_i >>> (2 * q0)) >>> 8 = pack4 w_i >>> (2 * (q0 + 4)) := hsh 4
    have hcnt4 : addCnt4 (addCnt4 (addCnt4 (addCnt4 (cntPack (w_i.take q0))
        ((pack4 w_i >>> (2 * q0)) &&& 3)) (((pack4 w_i >>> (2 * q0)) >>> 2) &&& 3))
        (((pack4 w_i >>> (2 * q0)) >>> 4) &&& 3)) (((pack4 w_i >>> (2 * q0)) >>> 6) &&& 3) =
        cntPack (w_i.take (q0 + 4)) := by
      rw [hb0, hb1, hb2, hb3, ← cntPack_append_singleton, ← List.take_succ_eq_append_getElem (by omega),
          ← cntPack_append_singleton, ← List.take_succ_eq_append_getElem (by omega),
          ← cntPack_append_singleton, ← List.take_succ_eq_append_getElem (by omega),
          ← cntPack_append_singleton, ← List.take_succ_eq_append_getElem (by omega)]
    rw [hcnt4, hcur'] at hok
    have hstep_true : checkPos4Step w_i prev (pack4 w_i) w_i.length (pack4 w_i >>> (2 * (q0 + 4))) (q0 + 4)
          (cntPack (w_i.take (q0 + 4))) = true ∧
        checkPos4 w_i prev (pack4 w_i) w_i.length steps (pack4 w_i >>> (2 * (q0 + 4))) (q0 + 4)
          (cntPack (w_i.take (q0 + 4))) = true := by
      cases hs : checkPos4Step w_i prev (pack4 w_i) w_i.length (pack4 w_i >>> (2 * (q0 + 4))) (q0 + 4)
          (cntPack (w_i.take (q0 + 4)))
      · rw [hs] at hok; simp at hok
      · rw [hs] at hok; exact ⟨rfl, by simpa using hok⟩
    by_cases hqq : q = q0 + 4
    · subst hqq
      have hcond := (cntPack_ker_iff (w_i.take (q0 + 4)) (by simp; omega)).mpr hker
      have hst := hstep_true.1
      unfold checkPos4Step at hst
      rw [if_pos hcond] at hst
      have hy_eq : matchBits (w_i.length - (q0 + 4)) (pack4 w_i) (pack4 w_i >>> (2 * (q0 + 4))) =
          listMatch w_i (w_i.drop (q0 + 4)) := by
        rw [← pack4_drop (q0 + 4) w_i, ← @List.length_drop _ (q0 + 4) w_i]
        exact matchBits_eq_listMatch (w_i.drop (q0 + 4)) w_i (by simp)
      by_cases h34 : q0 + 4 ≤ 34
      · rw [if_pos h34] at hst; exact absurd hst (by decide)
      · rw [if_neg h34] at hst
        dsimp only at hst
        rw [hy_eq] at hst
        by_cases hdir : 31 * (q0 + 4 + listMatch w_i (w_i.drop (q0 + 4)) + 1) ≥ 32 * (q0 + 4) - 3
        · rw [if_pos hdir] at hst; exact absurd hst (by decide)
        · rw [if_neg hdir] at hst
          refine ⟨by omega, by omega, fun hy3 hqb => ?_⟩
          have hsh_b : (decide (listMatch w_i (w_i.drop (q0 + 4)) ≤ 3) &&
              decide (q0 + 4 ≤ 31 * (listMatch w_i (w_i.drop (q0 + 4)) + 2))) = true := by
            simp [hy3, hqb]
          rw [if_pos hsh_b] at hst
          exact hst
    · have hq_gt : q0 + 4 < q := by
        rcases h40 with ⟨a0, ha0⟩; rcases h4q with ⟨aq, haq⟩; omega
      exact checkPos4_sound steps w_i prev (q0 + 4) q hstep_true.2
        (dvd_add h40 (dvd_refl 4)) h4q hq_gt (by omega) (by omega) hlen hker

def checkRange4 : ℕ → Fin 4 → List (Fin 4) → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | _, _, [], _, _ => true
  | fuel + 1, prev, a :: rest, wBits, wLen =>
    if checkPos4 (a :: rest) (some prev) wBits wLen 39 wBits 0 0 then
      checkRange4 fuel a rest (wBits >>> 2) (wLen - 1)
    else false

lemma checkRange4_sound :
    ∀ fuel (w : List (Fin 4)) (i0 i : ℕ) (h0 : i0 < w.length),
      checkRange4 fuel (w[i0]'h0) (w.drop (i0 + 1)) (pack4 (w.drop (i0 + 1))) (w.length - (i0 + 1)) = true →
      ∀ (hlt : i0 < i), i ≤ i0 + fuel → ∀ (hlen : i < w.length),
      checkPos4 (w.drop i) (some (w[i - 1]'(by omega)))
        (pack4 (w.drop i)) (w.drop i).length 39 (pack4 (w.drop i)) 0 0 = true
  | 0, _, _, _, _, _, hlt, hle, _ => by omega
  | fuel + 1, w, i0, i, h0, hok, hlt, hle, hlen => by
    have h1 : i0 + 1 < w.length := by omega
    have hdrop : w.drop (i0 + 1) = w[i0 + 1]'h1 :: w.drop (i0 + 2) := List.drop_eq_getElem_cons h1
    have hpk_step : pack4 (w.drop (i0 + 1)) >>> 2 = pack4 (w.drop (i0 + 2)) := by
      rw [pack4_drop, pack4_drop]
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2
    have hlen_step : w.length - (i0 + 1) - 1 = w.length - (i0 + 2) := by omega
    rw [hdrop] at hok
    simp only [checkRange4] at hok
    by_cases hpos : checkPos4 (w[i0 + 1]'h1 :: w.drop (i0 + 2)) (some (w[i0]'h0))
        (pack4 (w[i0 + 1]'h1 :: w.drop (i0 + 2))) (w.length - (i0 + 1)) 39
        (pack4 (w[i0 + 1]'h1 :: w.drop (i0 + 2))) 0 0 = true
    · rw [if_pos hpos] at hok
      by_cases hi : i = i0 + 1
      · subst hi
        rw [← hdrop] at hpos
        have hlen_eq : (w.drop (i0 + 1)).length = w.length - (i0 + 1) := List.length_drop
        simpa [hlen_eq] using hpos
      · rw [← hdrop, hpk_step, hlen_step] at hok
        exact checkRange4_sound fuel w (i0 + 1) i h1 hok (by omega) (by omega) hlen
    · rw [if_neg hpos] at hok; exact absurd hok (by decide)

def checkCMR20Zero : Bool :=
  let w0 := gIter 5 [0]
  let p0 := pack4 w0
  checkPos4 w0 none p0 243 39 p0 0 0

def checkCMR20Pair (a b : Fin 4) : Bool :=
  match gIter 5 [a, b] with
  | [] => false
  | c :: rest => checkRange4 243 c rest (pack4 rest) 485

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
theorem checkCMR20Zero_true : checkCMR20Zero = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem checkCMR20_00 : checkCMR20Pair 0 0 = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem checkCMR20_01 : checkCMR20Pair 0 1 = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem checkCMR20_02 : checkCMR20Pair 0 2 = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem checkCMR20_03 : checkCMR20Pair 0 3 = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem checkCMR20_10 : checkCMR20Pair 1 0 = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem checkCMR20_12 : checkCMR20Pair 1 2 = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem checkCMR20_20 : checkCMR20Pair 2 0 = true := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem checkCMR20_30 : checkCMR20Pair 3 0 = true := by rfl

theorem checkCMR20Pair_true : ∀ a b : Fin 4, inS2 a b = true → checkCMR20Pair a b = true := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [inS2] at hab
  · exact checkCMR20_00
  · exact checkCMR20_01
  · exact checkCMR20_02
  · exact checkCMR20_03
  · exact checkCMR20_10
  · exact checkCMR20_12
  · exact checkCMR20_20
  · exact checkCMR20_30

lemma checkCMR20Pair_cons (a b c : Fin 4) (rest : List (Fin 4))
    (heq : gIter 5 [a, b] = c :: rest) (hok : checkCMR20Pair a b = true) :
    checkRange4 243 c rest (pack4 rest) 485 = true := by
  unfold checkCMR20Pair at hok
  rw [heq] at hok
  exact hok

lemma slice_getElem_val {α : Type*} (f : ℕ → α) (i L k : ℕ) (hk : k < (slice f i L).length) :
    (slice f i L)[k]'hk = f (i + k) := by
  simp only [slice, List.getElem_map, List.getElem_range]

lemma listMatch_eq_of_lt_slice (l1 l2 : List (Fin 4)) (f : ℕ → Fin 4) (j0 q L1 L2 : ℕ)
    (h1eq : l1 = slice f j0 L1) (h2eq : l2 = slice f (j0 + q) L2)
    (y : ℕ) (h1 : y < l1.length) (h2 : y < l2.length)
    (heq : l1[y]'h1 = l2[y]'h2) : f (j0 + y) = f (j0 + q + y) := by
  subst h1eq; subst h2eq
  rw [slice_getElem_val, slice_getElem_val] at heq
  exact heq

lemma checkCMR20Pair_at (a b : Fin 4) (W : List (Fin 4)) (off : ℕ)
    (hw : gIter 5 [a, b] = W) (hlenW : W.length = 486) (hoff : off < 243)
    (hok : checkCMR20Pair a b = true) :
    checkPos4 (W.drop (off + 1)) (some (W[off]'(by omega)))
      (pack4 (W.drop (off + 1))) (W.drop (off + 1)).length 39 (pack4 (W.drop (off + 1))) 0 0 = true := by
  have h0lt : 0 < W.length := by omega
  have hcons : W = W[0]'h0lt :: W.drop (0 + 1) := by
    cases W with
    | nil => simp at h0lt
    | cons x xs => rfl
  have hpair := checkCMR20Pair_cons a b (W[0]'h0lt) (W.drop (0 + 1)) (hw.trans hcons) hok
  have h485 : W.length - (0 + 1) = 485 := by omega
  rw [← h485] at hpair
  have hpos := checkRange4_sound 243 W 0 (off + 1) h0lt hpair (by omega) (by omega) (by omega)
  have hidx : W[off + 1 - 1]'(by omega) = W[off]'(by omega) := by congr 1
  rw [hidx] at hpos
  exact hpos

lemma gIter5_length (l : List (Fin 4)) : (gIter 5 l).length = 243 * l.length := by
  simp only [gIter, gFlat_length]; ring

lemma cmr20_window_props (j0 q : ℕ) (hq1 : 1 ≤ q) (hq156 : q ≤ 156)
    (hker : ∀ a : Fin 4, 4 ∣ (slice gWord j0 q).count a) :
    34 < q ∧
    (let y := listMatch (slice gWord j0 243) (slice gWord (j0 + q) (243 - q))
     31 * (q + y + 1) < 32 * q - 3 ∧
     (y ≤ 3 → q ≤ 31 * (y + 2) →
      (j0 = 0 → checkLiftList (3 * q) (gFlat (slice gWord 0 (q + y + 1)))
        ((gFlat (slice gWord 0 (q + y + 1))).drop (3 * q)) = true) ∧
      (1 ≤ j0 → checkLiftList (3 * q) (gFlat (slice gWord (j0 - 1) (q + y + 2)))
        ((gFlat (slice gWord (j0 - 1) (q + y + 2))).drop (3 * q)) = true))) := by
  have h4q : 4 ∣ q := by
    have hsum : ∀ l : List (Fin 4), l.count 0 + l.count 1 + l.count 2 + l.count 3 = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ihl => fin_cases x <;> simp <;> omega
    have hlen_s := hsum (slice gWord j0 q)
    simp only [slice_length] at hlen_s
    rcases hker 0 with ⟨k0, hk0⟩; rcases hker 1 with ⟨k1, hk1⟩
    rcases hker 2 with ⟨k2, hk2⟩; rcases hker 3 with ⟨k3, hk3⟩
    exact ⟨k0 + k1 + k2 + k3, by omega⟩
  by_cases hj0 : j0 = 0
  · subst hj0
    rw [Nat.zero_add]
    have hpos0 : checkPos4 (gIter 5 [0]) none (pack4 (gIter 5 [0])) 243 39 (pack4 (gIter 5 [0])) 0 0 = true :=
      checkCMR20Zero_true
    have hw0 : gIter 5 [0] = slice gWord 0 243 := by
      have := slice_gWord_pow3 5 0 1
      have hs1 : slice gWord 0 1 = [0] := by simp [slice, gWord_zero]
      simpa [hs1] using this.symm
    rw [hw0] at hpos0
    have hsp_q : slice gWord 0 243 = slice gWord 0 q ++ slice gWord q (243 - q) := by
      have h := slice_add gWord 0 q (243 - q)
      rw [Nat.add_sub_of_le (by omega), Nat.zero_add] at h
      exact h
    have hsnd := checkPos4_sound 39 (slice gWord 0 243) none 0 q
      (by simpa [cntPack] using hpos0) (dvd_zero 4) h4q (by omega) (by omega) (by omega) (by simp)
      (by
        have htk : (slice gWord 0 243).take q = slice gWord 0 q := by
          rw [hsp_q, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        rw [htk]; exact hker)
    have hdrop : (slice gWord 0 243).drop q = slice gWord q (243 - q) := by
      rw [hsp_q, List.drop_append_of_le_length (by simp)]
      simp
    have htake_y : ∀ y ≤ 3, (slice gWord 0 243).take (q + y + 1) = slice gWord 0 (q + y + 1) := by
      intro y hy
      have hsp := slice_add gWord 0 (q + y + 1) (243 - (q + y + 1))
      rw [Nat.add_sub_of_le (by omega), Nat.zero_add] at hsp
      rw [hsp, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [hdrop] at hsnd
    refine ⟨hsnd.1, by simpa using hsnd.2.1, fun hy3 hqb => ⟨fun _ => ?_, fun h1 => by omega⟩⟩
    have hlift := hsnd.2.2 hy3 hqb
    dsimp only at hlift
    rw [htake_y _ hy3] at hlift
    simpa using hlift
  · set blk := (j0 - 1) / 243
    set off := (j0 - 1) % 243
    have hoff : off < 243 := Nat.mod_lt _ (by omega)
    have hj_eq : 243 * blk + off = j0 - 1 := Nat.div_add_mod (j0 - 1) 243
    have hpair0 := checkCMR20Pair_true (gWord blk) (gWord (blk + 1)) (gWord_pair_inS2 blk)
    set W := slice gWord (243 * blk) 486
    have hw : gIter 5 [gWord blk, gWord (blk + 1)] = W := by
      have := slice_gWord_pow3 5 blk 2
      have hs2 : slice gWord blk 2 = [gWord blk, gWord (blk + 1)] := by simp [slice, List.range_succ]
      simpa [W, hs2] using this.symm
    have hlenW : W.length = 486 := by simp [W]
    have hpos := checkCMR20Pair_at (gWord blk) (gWord (blk + 1)) W off hw hlenW hoff hpair0
    set w_i := W.drop (off + 1)
    have hw_i_eq : w_i = slice gWord j0 (486 - (off + 1)) := by
      have hsp : W = slice gWord (243 * blk) (off + 1) ++ slice gWord j0 (486 - (off + 1)) := by
        dsimp only [W]
        rw [show j0 = 243 * blk + (off + 1) by omega, ← slice_add, Nat.add_sub_of_le (by omega)]
      rw [show w_i = W.drop (off + 1) from rfl, hsp, List.drop_append_of_le_length (by simp)]
      simp
    have hprev_eq : W[off]'(by omega) = gWord (j0 - 1) := by
      dsimp only [W]; simp only [slice, List.getElem_map, List.getElem_range]
      exact congrArg gWord hj_eq
    rw [hprev_eq] at hpos
    have htake_q : w_i.take q = slice gWord j0 q := by
      rw [hw_i_eq]
      have hsp : slice gWord j0 (486 - (off + 1)) =
          slice gWord j0 q ++ slice gWord (j0 + q) (486 - (off + 1) - q) := by
        rw [← slice_add, Nat.add_sub_of_le (by omega)]
      rw [hsp, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hsnd := checkPos4_sound 39 w_i (some (gWord (j0 - 1))) 0 q
      (by simpa [cntPack] using hpos) (dvd_zero 4) h4q (by omega) (by omega) (by omega)
      (by rw [hw_i_eq]; simp; omega) (by rw [htake_q]; exact hker)
    have hdrop_i : w_i.drop q = slice gWord (j0 + q) (486 - (off + 1) - q) := by
      rw [hw_i_eq]
      have hsp : slice gWord j0 (486 - (off + 1)) =
          slice gWord j0 q ++ slice gWord (j0 + q) (486 - (off + 1) - q) := by
        rw [← slice_add, Nat.add_sub_of_le (by omega)]
      rw [hsp, List.drop_append_of_le_length (by simp)]
      simp
    set yBig := listMatch w_i (w_i.drop q)
    set y243 := listMatch (slice gWord j0 243) (slice gWord (j0 + q) (243 - q))
    have hy_le : y243 ≤ yBig := by
      have hy243_le : y243 ≤ 243 - q := by
        by_contra hgt
        have ⟨_, h2, _⟩ := listMatch_getElem_eq (slice gWord j0 243) (slice gWord (j0 + q) (243 - q)) (243 - q) (by omega)
        simp at h2
      exact listMatch_ge_of_eq y243 w_i (w_i.drop q)
        (by rw [hw_i_eq, slice_length]; omega)
        (by rw [hdrop_i, slice_length]; omega)
        (fun k hk => by
          rcases listMatch_getElem_eq (slice gWord j0 243) (slice gWord (j0 + q) (243 - q)) k hk with ⟨_, _, heq⟩
          have h1 : w_i[k]'(by rw [hw_i_eq, slice_length]; omega) = gWord (j0 + k) := by
            have hg := (List.ext_getElem_iff.mp hw_i_eq).2 k (by rw [hw_i_eq, slice_length]; omega) (by rw [slice_length]; omega)
            simpa [slice] using hg
          have h2 : (w_i.drop q)[k]'(by rw [hdrop_i, slice_length]; omega) = gWord (j0 + q + k) := by
            have hg := (List.ext_getElem_iff.mp hdrop_i).2 k (by rw [hdrop_i, slice_length]; omega) (by rw [slice_length]; omega)
            simpa [slice] using hg
          rw [h1, h2]
          simpa [slice] using heq)
    have hy_eq_of_le3 : y243 ≤ 3 → yBig = y243 := by
      intro hy3
      by_contra hne
      have hlt : y243 < yBig := by omega
      rcases listMatch_getElem_eq w_i (w_i.drop q) y243 hlt with ⟨h1, h2, heq⟩
      have hfeq := listMatch_eq_of_lt_slice w_i (w_i.drop q) gWord j0 q
        (486 - (off + 1)) (486 - (off + 1) - q) hw_i_eq hdrop_i y243 h1 h2 heq
      have hmis := listMatch_mismatch (slice gWord j0 243) (slice gWord (j0 + q) (243 - q))
        (by rw [slice_length]; omega) (by rw [slice_length]; omega)
      rw [slice_getElem_val, slice_getElem_val] at hmis
      exact hmis hfeq
    refine ⟨hsnd.1, by omega, fun hy3 hqb => ⟨fun h0 => by omega, fun _ => ?_⟩⟩
    have hyeq := hy_eq_of_le3 hy3
    have hlift := hsnd.2.2 (by omega) (by omega)
    dsimp only at hlift
    have hctx : gWord (j0 - 1) :: w_i.take (q + yBig + 1) = slice gWord (j0 - 1) (q + y243 + 2) := by
      rw [hyeq, hw_i_eq]
      have htk : (slice gWord j0 (486 - (off + 1))).take (q + y243 + 1) = slice gWord j0 (q + y243 + 1) := by
        have hsp : slice gWord j0 (486 - (off + 1)) =
            slice gWord j0 (q + y243 + 1) ++ slice gWord (j0 + (q + y243 + 1)) (486 - (off + 1) - (q + y243 + 1)) := by
          rw [← slice_add, Nat.add_sub_of_le (by omega)]
        rw [hsp, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rw [htk]
      have hsp1 : slice gWord (j0 - 1) (q + y243 + 2) =
          slice gWord (j0 - 1) 1 ++ slice gWord j0 (q + y243 + 1) := by
        rw [show q + y243 + 2 = 1 + (q + y243 + 1) by omega, slice_add, show j0 - 1 + 1 = j0 by omega]
      rw [hsp1]; simp [slice]
    rw [hctx] at hlift
    exact hlift

/-- Strong-induction descent: gWord has NO kernel rep with ew >= 4 and q <= 31 * (ew + 2)! -/
theorem gWord_no_psi_ker_ge4 :
    ∀ q j0 ew : ℕ, 4 ≤ q → 4 ≤ ew →
      (∀ a : Fin 4, 4 ∣ (slice gWord j0 q).count a) →
      (∀ t < ew, gWord (j0 + t) = gWord (j0 + q + t)) →
      ¬ (q ≤ 31 * (ew + 2)) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q' ih =>
    intro j0' ew' hq'4 hew'4 hker' hmatch' hbound'
    -- Step 1: 3 | q' via gWord_sync3 (since ew' >= 4 >= 3)!
    have hsync : slice gWord j0' 3 = slice gWord (j0' + q') 3 := by
      apply List.ext_getElem
      · simp
      · intro k hk1 _
        have hk3 : k < 3 := by simpa using hk1
        simp only [slice, List.getElem_map, List.getElem_range]
        exact hmatch' k (by omega)
    have hmod3 : j0' % 3 = (j0' + q') % 3 := gWord_sync3 j0' (j0' + q') hsync
    have h3q : 3 ∣ q' := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h3q with ⟨q, hq'_eq⟩
    -- Step 2: Slide forward by delta = (3 - j0' % 3) % 3 <= 2 to 3 * j0!
    set delta := (3 - j0' % 3) % 3
    have hdel2 : delta ≤ 2 := by dsimp [delta]; omega
    have hdiv3 : 3 ∣ j0' + delta := Nat.dvd_of_mod_eq_zero (by dsimp [delta]; omega)
    set j0 := (j0' + delta) / 3
    have hj0_eq : 3 * j0 = j0' + delta := by
      have := Nat.div_add_mod (j0' + delta) 3
      have h0 : (j0' + delta) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdiv3
      omega
    -- Cyclic shift of slice gWord j0' q' by delta has identical letter counts!
    have hker_shift : ∀ a : Fin 4, 4 ∣ (slice gWord (3 * j0) (3 * q)).count a := by
      have hpref : slice gWord (j0' + q') delta = slice gWord j0' delta := by
        apply List.ext_getElem
        · simp
        · intro k hk1 _
          have hkd : k < delta := by simpa using hk1
          simp only [slice, List.getElem_map, List.getElem_range]
          exact (hmatch' k (by omega)).symm
      have hA : slice gWord j0' (delta + q') = slice gWord j0' delta ++ slice gWord (j0' + delta) q' :=
        slice_add _ _ _ _
      have hB : slice gWord j0' (q' + delta) = slice gWord j0' q' ++ slice gWord (j0' + q') delta :=
        slice_add _ _ _ _
      rw [Nat.add_comm delta q'] at hA
      have hEq : slice gWord j0' delta ++ slice gWord (3 * j0) (3 * q) =
          slice gWord j0' q' ++ slice gWord j0' delta := by
        rw [← hj0_eq] at hA
        rw [← hq'_eq, ← hA, hB, hpref]
      intro a
      have hc := congrArg (fun l : List (Fin 4) => l.count a) hEq
      simp only [List.count_append] at hc
      have hcnt : (slice gWord (3 * j0) (3 * q)).count a = (slice gWord j0' q').count a := by omega
      rw [hcnt]; exact hker' a
    -- Pull back kernel via gFlat_ker_pullback!
    rw [slice_gWord_mul3] at hker_shift
    have hker : ∀ a : Fin 4, 4 ∣ (slice gWord j0 q).count a := gFlat_ker_pullback _ hker_shift
    have hq4 : 4 ≤ q := by
      have hsum : (slice gWord j0 q).count 0 + (slice gWord j0 q).count 1 +
          (slice gWord j0 q).count 2 + (slice gWord j0 q).count 3 = q := by
        have hg : ∀ l : List (Fin 4), l.count 0 + l.count 1 + l.count 2 + l.count 3 = l.length := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ihl => fin_cases x <;> simp <;> omega
        simpa using hg (slice gWord j0 q)
      rcases hker 0 with ⟨k0, hk0⟩; rcases hker 1 with ⟨k1, hk1⟩
      rcases hker 2 with ⟨k2, hk2⟩; rcases hker 3 with ⟨k3, hk3⟩
      omega
    -- Step 3: Extract preimage match ew := (ew' - delta) / 3!
    set ew := (ew' - delta) / 3
    have hmatch : ∀ t < ew, gWord (j0 + t) = gWord (j0 + q + t) := by
      intro t ht
      apply gStep_inj
      have h3r : ∀ r < 3, gBit (gWord (j0 + t)) r = gBit (gWord (j0 + q + t)) r := by
        intro r hr
        rw [← gWord_step (j0 + t) r hr, ← gWord_step (j0 + q + t) r hr]
        have hlt : delta + 3 * t + r < ew' := by omega
        have hm := hmatch' (delta + 3 * t + r) hlt
        have h1 : j0' + (delta + 3 * t + r) = 3 * (j0 + t) + r := by omega
        have h2 : j0' + q' + (delta + 3 * t + r) = 3 * (j0 + q + t) + r := by omega
        rw [h1, h2] at hm; exact hm
      simp only [gStep, h3r 0 (by omega), h3r 1 (by omega), h3r 2 (by omega)]
    have hbound : q ≤ 31 * (ew + 2) := by omega
    -- Step 4: If ew >= 4, immediate contradiction by strong IH!
    by_cases hew4 : 4 ≤ ew
    · exact ih q (by omega) j0 ew hq4 hew4 hker hmatch hbound
    -- Otherwise ew <= 3 -> q <= 31 * 5 = 155 <= 156!
    have hq156 : q ≤ 156 := by omega
    have hwin := cmr20_window_props j0 q (by omega) hq156 hker
    set y := listMatch (slice gWord j0 243) (slice gWord (j0 + q) (243 - q))
    -- If y >= 4, then gWord agrees for 4 letters -> contradiction by strong IH on (j0, q, 4)!
    by_cases hy4 : 4 ≤ y
    · apply ih q (by omega) j0 4 hq4 (le_refl _) hker
      · intro t ht
        rcases listMatch_getElem_eq (slice gWord j0 243) (slice gWord (j0 + q) (243 - q)) t (by omega) with ⟨_, _, heq⟩
        simpa [slice] using heq
      · omega
    -- Now y <= 3! First show ew <= y, hence q <= 31 * (y + 2)!
    have hew_le_y : ew ≤ y :=
      listMatch_ge_of_eq ew (slice gWord j0 243) (slice gWord (j0 + q) (243 - q))
        (by rw [slice_length]; omega) (by rw [slice_length]; omega)
        (fun k hk => by simpa [slice] using hmatch k hk)
    have hqb : q ≤ 31 * (y + 2) := by omega
    have hmis_w : gWord (j0 + y) ≠ gWord (j0 + q + y) := by
      have hm := listMatch_mismatch (slice gWord j0 243) (slice gWord (j0 + q) (243 - q))
        (by simp; omega) (by simp; omega)
      change (slice gWord j0 243)[y]'(by simp; omega) ≠ (slice gWord (j0 + q) (243 - q))[y]'(by simp; omega) at hm
      simp only [slice, List.getElem_map, List.getElem_range] at hm
      exact hm
    -- Since gWord (j0 + y) != gWord (j0 + q + y), gStep differs at some r < 3 -> ew' < 3*(j0+y+1) - j0'!
    have hew'_lt : j0' + ew' < 3 * (j0 + y + 1) := by
      by_contra hge
      apply hmis_w
      apply gStep_inj
      have h3r : ∀ r < 3, gBit (gWord (j0 + y)) r = gBit (gWord (j0 + q + y)) r := by
        intro r hr
        rw [← gWord_step (j0 + y) r hr, ← gWord_step (j0 + q + y) r hr]
        have hm := hmatch' (delta + 3 * y + r) (by omega)
        have h1 : j0' + (delta + 3 * y + r) = 3 * (j0 + y) + r := by omega
        have h2 : j0' + q' + (delta + 3 * y + r) = 3 * (j0 + q + y) + r := by omega
        rw [h1, h2] at hm; exact hm
      simp only [gStep, h3r 0 (by omega), h3r 1 (by omega), h3r 2 (by omega)]
    -- Apply checkLiftList_sound in both j0 = 0 and 1 <= j0 cases!
    by_cases hj0_zero : j0 = 0
    · have hj0'_zero : j0' = 0 := by omega
      have hcl := (hwin.2.2 (by omega) hqb).1 hj0_zero
      rw [hj0_zero] at hew'_lt
      set gw := gFlat (slice gWord 0 (q + y + 1))
      have hgw_eq : gw = slice gWord 0 (3 * (q + y + 1)) := by
        have := slice_gWord_mul3 0 (q + y + 1); simpa [gw] using this.symm
      have hgw_drop : gw.drop (3 * q) = slice gWord (3 * q) (3 * (y + 1)) := by
        rw [hgw_eq]
        have hsp := slice_add gWord 0 (3 * q) (3 * (y + 1))
        rw [show 3 * q + 3 * (y + 1) = 3 * (q + y + 1) by ring, Nat.zero_add] at hsp
        rw [hsp, List.drop_append_of_le_length (by simp)]; simp
      have hlt_bnd := checkLiftList_sound 0 (3 * q) gw (gw.drop (3 * q)) hcl
        (by rw [hgw_eq, slice_length]; omega) (by rw [hgw_drop, slice_length]; omega)
      have hew'_le : ew' ≤ listMatch (gw.drop 0) ((gw.drop (3 * q)).drop 0) := by
        simp only [List.drop_zero]
        rw [hgw_drop, hgw_eq]
        exact listMatch_ge_of_eq ew' _ _ (by rw [slice_length]; omega) (by rw [slice_length]; omega)
          (fun k hk => by
            simp only [slice, List.getElem_map, List.getElem_range]
            have hm := hmatch' k hk
            rw [hj0'_zero, hq'_eq] at hm; simpa using hm)
      omega
    · have hj0_ge1 : 1 ≤ j0 := by omega
      have hcl := (hwin.2.2 (by omega) hqb).2 hj0_ge1
      set gw := gFlat (slice gWord (j0 - 1) (q + y + 2))
      have hgw_eq : gw = slice gWord (3 * (j0 - 1)) (3 * (q + y + 2)) := by
        exact (slice_gWord_mul3 (j0 - 1) (q + y + 2)).symm
      have hgw_drop : gw.drop (3 * q) = slice gWord (3 * (j0 - 1) + 3 * q) (3 * (y + 2)) := by
        rw [hgw_eq]
        have hsp : slice gWord (3 * (j0 - 1)) (3 * (q + y + 2)) =
            slice gWord (3 * (j0 - 1)) (3 * q) ++ slice gWord (3 * (j0 - 1) + 3 * q) (3 * (y + 2)) := by
          rw [show 3 * (q + y + 2) = 3 * q + 3 * (y + 2) by ring, slice_add]
        rw [hsp, List.drop_append_of_le_length (by simp)]; simp
      set off3 := j0' - 3 * (j0 - 1)
      have hoff3_eq : 3 * (j0 - 1) + off3 = j0' := by omega
      have hlt_bnd := checkLiftList_sound off3 (3 * q) gw (gw.drop (3 * q)) hcl
        (by rw [hgw_eq]; simp; omega) (by rw [hgw_drop]; simp; omega)
      have hdrop1 : gw.drop off3 = slice gWord j0' (3 * (q + y + 2) - off3) := by
        rw [hgw_eq]
        have hsp : slice gWord (3 * (j0 - 1)) (3 * (q + y + 2)) =
            slice gWord (3 * (j0 - 1)) off3 ++ slice gWord j0' (3 * (q + y + 2) - off3) := by
          rw [← hoff3_eq, ← slice_add, Nat.add_sub_of_le (by omega)]
        rw [hsp, List.drop_append_of_le_length (by simp)]; simp
      have hdrop2 : (gw.drop (3 * q)).drop off3 = slice gWord (j0' + 3 * q) (3 * (y + 2) - off3) := by
        rw [hgw_drop]
        have hsp : slice gWord (3 * (j0 - 1) + 3 * q) (3 * (y + 2)) =
            slice gWord (3 * (j0 - 1) + 3 * q) off3 ++ slice gWord (j0' + 3 * q) (3 * (y + 2) - off3) := by
          rw [show j0' + 3 * q = 3 * (j0 - 1) + 3 * q + off3 by omega, ← slice_add, Nat.add_sub_of_le (by omega)]
        rw [hsp, List.drop_append_of_le_length (by simp)]; simp
      have hew'_le : ew' ≤ listMatch (gw.drop off3) ((gw.drop (3 * q)).drop off3) := by
        rw [hdrop1, hdrop2]
        exact listMatch_ge_of_eq ew' _ _ (by rw [slice_length]; omega) (by rw [slice_length]; omega)
          (fun k hk => by
            simp only [slice, List.getElem_map, List.getElem_range]
            have hm := hmatch' k hk
            rw [hq'_eq] at hm; exact hm)
      omega

/-- CMR20 + Carpi (27 <= n <= 32): gWord has NO psi_n-kernel repetition for any 27 <= n <= 32! -/
theorem gWord_no_psi_ker (n : ℕ) (hn1 : 27 ≤ n) (hn2 : n ≤ 32)
    (j0 q ew : ℕ) (hq4 : 4 ≤ q)
    (hker : ∀ a : Fin 4, 4 ∣ (slice gWord j0 q).count a)
    (hmatch : ∀ t < ew, gWord (j0 + t) = gWord (j0 + q + t)) :
    ¬ ((n - 1) * (q + ew + 1) ≥ n * q - 3) := by
  intro hineq
  have hnp : n * q = (n - 1) * q + q := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ n)
    calc n * q = (n - 1 + 1) * q := by rw [this]
      _ = (n - 1) * q + q := by ring
  have hq_le : q ≤ 31 * (ew + 1) + 3 := by
    have hmul : (n - 1) * (ew + 1) ≤ 31 * (ew + 1) := Nat.mul_le_mul_right _ (by omega)
    have hexp : (n - 1) * (q + ew + 1) = (n - 1) * q + (n - 1) * (ew + 1) := by ring
    omega
  by_cases hew4 : 4 ≤ ew
  · exact gWord_no_psi_ker_ge4 q j0 ew hq4 hew4 hker hmatch (by omega)
  · have hq156 : q ≤ 156 := by omega
    have hwin := cmr20_window_props j0 q (by omega) hq156 hker
    have hew_le_y : ew ≤ listMatch (slice gWord j0 243) (slice gWord (j0 + q) (243 - q)) :=
      listMatch_ge_of_eq ew (slice gWord j0 243) (slice gWord (j0 + q) (243 - q))
        (by rw [slice_length]; omega) (by rw [slice_length]; omega)
        (fun k hk => by simpa [slice] using hmatch k hk)
    have hdir := hwin.2.1
    omega

/-- Complete resolution for ALL 27 <= n <= 32! -/
theorem pure_dejean_27_32 (n : ℕ) (hn1 : 27 ≤ n) (hn2 : n ≤ 32) :
    ∃ x : ℕ → Fin n, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ n / (n - 1) ∧ ((L : ℚ) / p = n / (n - 1) → L = n) := by
  have hm4 : carpiM n = 4 := by simp [carpiM]; omega
  set w : ℕ → Fin (carpiM n) := fun i => ⟨(gWord i).val, by rw [hm4]; exact (gWord i).isLt⟩
  refine ⟨pansiotWord n (by omega) (liftCarpi n w), ?_⟩
  apply pansiot_pure_of_no_stab_and_no_ker n (by omega) (liftCarpi n w)
  · intro i p k hk2 hkh hp1 hp2
    exact carpi_no_stab n hn1 w i p k hk2 hkh hp1 hp2
  · intro i p E hp1 hE1 hpe hker hmatch
    rcases carpi_ker_lift n hn1 w i p E hp1 hE1 hpe hker hmatch with
      ⟨j0, q, ew, hq4, hpsi, hwm, hineq⟩
    apply gWord_no_psi_ker n hn1 hn2 j0 q ew hq4
    · intro a
      set a' : Fin (carpiM n) := ⟨a.val, by rw [hm4]; exact a.isLt⟩
      have hcnt : (slice gWord j0 q).count a = (slice w j0 q).count a' := by
        have hmap : slice w j0 q = (slice gWord j0 q).map (fun x => ⟨x.val, by rw [hm4]; exact x.isLt⟩) := by
          simp [slice, w]
        rw [hmap]
        have hinj : Function.Injective (fun x : Fin 4 => (⟨x.val, by rw [hm4]; exact x.isLt⟩ : Fin (carpiM n))) :=
          fun x y hxy => Fin.ext (congrArg (Fin.val : Fin (carpiM n) → ℕ) hxy)
        exact (List.count_map_of_injective _ _ hinj a).symm
      rw [hcnt]; exact hpsi a'
    · intro t ht
      have h1 := hwm t ht
      exact Fin.ext (congrArg (Fin.val : Fin (carpiM n) → ℕ) h1)
    · exact hineq

end CMR20



/-! ### Section 4: Cases 5 <= n <= 26 via Pure Convenient Binary Morphisms & Packed-Nat Kernel Verifier -/

section SmallMorphs

/-- Bitwise helper lemmas for 5-bit / 15-bit / slotBits packed Nat operations. -/
lemma nat_mod_pow_eq_of_chunks :
    ∀ k w x y : ℕ, 1 ≤ w →
      (∀ m < k, (x / 2 ^ (w * m)) % 2 ^ w = (y / 2 ^ (w * m)) % 2 ^ w) →
      x % 2 ^ (w * k) = y % 2 ^ (w * k)
  | 0, _, _, _, _, _ => by simp [Nat.mod_one]
  | k + 1, w, x, y, hw, h => by
    have ih := nat_mod_pow_eq_of_chunks k w x y hw (fun m hm => h m (by omega))
    have hlast := h k (by omega)
    have hpow : 2 ^ (w * (k + 1)) = 2 ^ (w * k) * 2 ^ w := by
      rw [Nat.mul_add, Nat.mul_one, pow_add]
    have hsplit : ∀ z : ℕ, z % (2 ^ (w * k) * 2 ^ w) =
        z % 2 ^ (w * k) + 2 ^ (w * k) * ((z / 2 ^ (w * k)) % 2 ^ w) := by
      intro z
      set A := 2 ^ (w * k)
      set B := 2 ^ w
      have hA : 0 < A := by positivity
      have h1 := Nat.div_add_mod z (A * B)
      have h2 := Nat.div_add_mod z A
      have h3 := Nat.div_add_mod (z / A) B
      have h4 : (z / A) / B = z / (A * B) := Nat.div_div_eq_div_mul z A B
      rw [h4] at h3
      have h5 : A * (z / A) = A * (B * (z / (A * B))) + A * ((z / A) % B) := by
        conv_lhs => rw [← h3]; rw [Nat.mul_add]
      have h6 : A * (B * (z / (A * B))) = (A * B) * (z / (A * B)) := by ring
      omega
    rw [hpow, hsplit x, hsplit y, ih, hlast]

lemma getSlot_setSlot (tbl slotBits key key' newSlot : ℕ)
    (hnew : newSlot < 2 ^ slotBits) :
    let sh := key * slotBits
    let slot := (tbl >>> sh) &&& ((1 <<< slotBits) - 1)
    let tbl' := tbl - (slot <<< sh) + (newSlot <<< sh)
    ((tbl' >>> (key' * slotBits)) &&& ((1 <<< slotBits) - 1)) =
      if key' = key then newSlot
      else ((tbl >>> (key' * slotBits)) &&& ((1 <<< slotBits) - 1)) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod]
  set B := 2 ^ slotBits
  have hB : 0 < B := Nat.pos_of_ne_zero (by positivity)
  set sh := key * slotBits
  set S := 2 ^ sh
  have hS : 0 < S := Nat.pos_of_ne_zero (by positivity)
  set lo := tbl % S
  set slot := (tbl / S) % B
  set hi := tbl / (S * B)
  have hlo : lo < S := Nat.mod_lt tbl hS
  have hslot : slot < B := Nat.mod_lt _ hB
  have hdecomp : tbl = lo + slot * S + hi * (S * B) := by
    have h1 := Nat.div_add_mod tbl S
    have h2 := Nat.div_add_mod (tbl / S) B
    have hhi : hi = (tbl / S) / B := (Nat.div_div_eq_div_mul tbl S B).symm
    rw [← hhi] at h2
    have h3 : S * (tbl / S) = slot * S + hi * (S * B) := by
      calc S * (tbl / S) = S * (B * hi + slot) := by rw [h2]
        _ = slot * S + hi * (S * B) := by ring
    omega
  have htbl' : tbl - slot * S + newSlot * S = lo + newSlot * S + hi * (S * B) := by omega
  rw [htbl']
  split_ifs with heq
  · subst heq
    have h1 : (lo + newSlot * S + hi * (S * B)) / S = newSlot + hi * B := by
      have hre : lo + newSlot * S + hi * (S * B) = lo + (newSlot + hi * B) * S := by ring
      rw [hre, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnew]
  · by_cases hlt : key' < key
    · -- (key' + 1) * slotBits <= sh, so S is a multiple of 2^(key' * slotBits) * B!
      set S' := 2 ^ (key' * slotBits)
      have hS' : 0 < S' := Nat.pos_of_ne_zero (by positivity)
      have hle_exp : key' * slotBits + slotBits ≤ sh := by
        have : key' + 1 ≤ key := hlt
        have := Nat.mul_le_mul_right slotBits this
        simpa [Nat.add_mul, sh] using this
      set Kmul := 2 ^ (sh - (key' * slotBits + slotBits))
      have hS_fac : S = S' * B * Kmul := by
        dsimp only [S, S', B, Kmul]
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle_exp]
      have hmod_eq : (lo + newSlot * S + hi * (S * B)) % (S' * B) = tbl % (S' * B) := by
        rw [hdecomp]
        have hL : lo + newSlot * S + hi * (S * B) = lo + (S' * B) * (newSlot * Kmul + hi * (B * Kmul)) := by
          rw [hS_fac]; ring
        have hR : lo + slot * S + hi * (S * B) = lo + (S' * B) * (slot * Kmul + hi * (B * Kmul)) := by
          rw [hS_fac]; ring
        rw [hL, hR, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
      have hdiv_mod : ∀ x : ℕ, (x / S') % B = (x % (S' * B)) / S' := fun x =>
        (Nat.mod_mul_right_div_self x S' B).symm
      rw [hdiv_mod, hdiv_mod, hmod_eq]
    · -- key < key', so sh + slotBits <= key' * slotBits!
      have hgt : key + 1 ≤ key' := by omega
      set S' := 2 ^ (key' * slotBits)
      have hle_exp : sh + slotBits ≤ key' * slotBits := by
        have := Nat.mul_le_mul_right slotBits hgt
        simpa [Nat.add_mul, sh] using this
      set Kmul := 2 ^ (key' * slotBits - (sh + slotBits))
      have hS'_fac : S' = (S * B) * Kmul := by
        dsimp only [S', S, B, Kmul]
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle_exp]
      have hdiv_eq : (lo + newSlot * S + hi * (S * B)) / S' = tbl / S' := by
        rw [hdecomp, hS'_fac, ← Nat.div_div_eq_div_mul _ (S * B) Kmul, ← Nat.div_div_eq_div_mul _ (S * B) Kmul]
        have h1 : lo + newSlot * S < S * B := by
          have : newSlot + 1 ≤ B := hnew
          have : (newSlot + 1) * S ≤ B * S := Nat.mul_le_mul_right S this
          nlinarith
        have h2 : lo + slot * S < S * B := by
          have : slot + 1 ≤ B := hslot
          have : (slot + 1) * S ≤ B * S := Nat.mul_le_mul_right S this
          nlinarith
        rw [Nat.add_mul_div_right _ _ (Nat.mul_pos hS hB), Nat.div_eq_of_lt h1, Nat.zero_add,
            Nat.add_mul_div_right _ _ (Nat.mul_pos hS hB), Nat.div_eq_of_lt h2, Nat.zero_add]
      rw [hdiv_eq]

/-- Packed-Nat Pansiot checker (matches bench_scale.lean with exact K-1 eviction check). -/
def hBit (m0 m1 : ℕ) (b : Bool) (j : ℕ) : Bool :=
  (if b then m1 else m0).testBit j

def seedBit (r m0 m1 sm blk : ℕ) : Bool :=
  if blk < r then hBit m0 m1 false blk
  else if blk < 2 * r then hBit m0 m1 true (blk - r)
  else if sm == 2 then hBit m0 m1 true (blk - 2 * r)
  else if blk < 3 * r then hBit m0 m1 true (blk - 2 * r)
  else hBit m0 m1 false (blk - 3 * r)

def wBit (r m0 m1 sm i : ℕ) : Bool :=
  hBit m0 m1 (seedBit r m0 m1 sm (i / r)) (i % r)

def checkSlot (h Lbase t ring : ℕ) : ℕ → ℕ → Bool
  | 0, slot => if slot == 0 then true else t + 1 - (slot &&& 32767) > Lbase
  | k + 1, slot =>
    if slot == 0 then true
    else
      let p := t + 1 - (slot &&& 32767)
      if p > Lbase then true
      else
        let e := (p + h - 1) / h
        let e2 := if e < 2 then 2 else e
        let mask := (1 <<< (5 * e2)) - 1
        if (ring &&& mask) == ((ring >>> (5 * p)) &&& mask) then false
        else checkSlot h Lbase t ring k (slot >>> 15)

def stepPacked (n h Lbase r m0 m1 sm start shiftPow ringMask slotBits slotMask K : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | fuel + 1, t, q, sp, prevX, ring, tbl =>
    let b := wBit r m0 m1 sm (start + (t - h))
    let fr := q &&& 31
    let nextX := if b then sp else fr
    let sp' := if b then fr else sp
    let q' := (q >>> 5) + nextX * shiftPow
    let ring' := ((ring <<< 5) + nextX) &&& ringMask
    let sh := (prevX * n + nextX) * slotBits
    let slot := (tbl >>> sh) &&& slotMask
    if !checkSlot h Lbase t ring' (K - 1) slot then false
    else
      let newSlot := ((slot <<< 15) + (t + 1)) &&& slotMask
      let tbl' := tbl - (slot <<< sh) + (newSlot <<< sh)
      stepPacked n h Lbase r m0 m1 sm start shiftPow ringMask slotBits slotMask K
        fuel (t + 1) q' sp' nextX ring' tbl'

def initQ : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => i + 32 * initQ k (i + 1)

def initRingGen (h : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => initRingGen h k (acc * 32 + (h - 1 - k))

def initTblLoop (n slotBits : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, tbl => tbl
  | k + 1, i, tbl =>
    let key := (i - 1) * n + i
    initTblLoop n slotBits k (i + 1) (tbl + ((i + 1) <<< (key * slotBits)))

def runWindow (n r m0 m1 sm Lbase K start winLen : ℕ) : Bool :=
  let h := n - 1
  let shiftPow := 1 <<< (5 * (h - 1))
  let ringLen := Lbase + (Lbase + h - 1) / h + 4
  let ringMask := (1 <<< (5 * ringLen)) - 1
  let slotBits := K * 15
  let slotMask := (1 <<< slotBits) - 1
  stepPacked n h Lbase r m0 m1 sm start shiftPow ringMask slotBits slotMask K
    winLen h (initQ h 0) h (h - 1) (initRingGen h h 0) (initTblLoop n slotBits (h - 1) 1 0)

/-- Soundness of checkSlot: proves both match exclusion and eviction safety! -/
lemma checkSlot_sound :
    ∀ k (h Lbase t ring slot : ℕ),
      checkSlot h Lbase t ring k slot = true →
      (∀ idx1 idx2, idx1 < idx2 → idx2 ≤ k →
        ((slot >>> (15 * idx2)) &&& 32767) ≠ 0 →
        0 < ((slot >>> (15 * idx2)) &&& 32767) ∧
        ((slot >>> (15 * idx2)) &&& 32767) < ((slot >>> (15 * idx1)) &&& 32767)) →
      slot < 2 ^ (15 * (k + 1)) →
      (∀ idx < k,
        let pos1 := (slot >>> (15 * idx)) &&& 32767
        pos1 ≠ 0 →
        let p := t + 1 - pos1
        p ≤ Lbase →
        let e2 := max 2 ((p + h - 1) / h)
        ring % 2 ^ (5 * e2) ≠ (ring / 2 ^ (5 * p)) % 2 ^ (5 * e2)) ∧
      (let lastPos1 := (slot >>> (15 * k)) &&& 32767
       lastPos1 ≠ 0 → Lbase < t + 1 - lastPos1)
  | 0, h, Lbase, t, ring, slot, hok, _, hlt => by
    simp only [checkSlot] at hok
    have hslot_mod : slot &&& 32767 = slot := by
      rw [show (32767 : ℕ) = 2 ^ 15 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by simpa using hlt)
    refine ⟨fun idx hi => by omega, ?_⟩
    simp only [Nat.mul_zero, Nat.shiftRight_zero, hslot_mod]
    intro hne
    have hbeq : (slot == 0) = false := beq_eq_false_iff_ne.mpr hne
    rw [hbeq] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    rwa [hslot_mod] at hok
  | k + 1, h, Lbase, t, ring, slot, hok, hdesc, hlt => by
    simp only [checkSlot] at hok
    by_cases hs0 : slot = 0
    · subst hs0
      refine ⟨fun idx _ hne => by simp at hne, fun hne => by simp at hne⟩
    · have hbeq : (slot == 0) = false := beq_eq_false_iff_ne.mpr hs0
      rw [hbeq] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      set pos0 := slot &&& 32767
      set p0 := t + 1 - pos0
      by_cases hp0 : p0 > Lbase
      · -- Entry 0 already has p0 > Lbase! By descending order, ALL non-zero entries > 0 have pos1 < pos0 -> p > Lbase!
        have hall_gt : ∀ idx ≤ k + 1, ((slot >>> (15 * idx)) &&& 32767) ≠ 0 →
            Lbase < t + 1 - ((slot >>> (15 * idx)) &&& 32767) := by
          intro idx hidx hne
          by_cases hi0 : idx = 0
          · subst hi0; simpa [pos0, p0] using hp0
          · have hlt_pos := (hdesc 0 idx (by omega) hidx hne).2
            simp only [Nat.mul_zero, Nat.shiftRight_zero] at hlt_pos
            omega
        exact ⟨fun idx hidx hne hple => by have := hall_gt idx (by omega) hne; omega,
               fun hne => hall_gt (k + 1) (le_refl _) hne⟩
      · have hp0' : ¬ (t + 1 - (slot &&& 32767) > Lbase) := hp0
        rw [if_neg hp0'] at hok
        by_cases hmatch : ((ring &&& ((1 <<< (5 * (if (p0 + h - 1) / h < 2 then 2 else (p0 + h - 1) / h))) - 1)) ==
            ((ring >>> (5 * p0)) &&& ((1 <<< (5 * (if (p0 + h - 1) / h < 2 then 2 else (p0 + h - 1) / h))) - 1))) = true
        · dsimp only [p0, pos0] at hmatch
          rw [if_pos hmatch] at hok
          exact absurd hok (by decide)
        · dsimp only [p0, pos0] at hmatch
          rw [if_neg hmatch] at hok
          have hne_ring : ring % 2 ^ (5 * max 2 ((p0 + h - 1) / h)) ≠
              (ring / 2 ^ (5 * p0)) % 2 ^ (5 * max 2 ((p0 + h - 1) / h)) := by
            have hne' : (ring &&& ((1 <<< (5 * (if (p0 + h - 1) / h < 2 then 2 else (p0 + h - 1) / h))) - 1)) ≠
                ((ring >>> (5 * p0)) &&& ((1 <<< (5 * (if (p0 + h - 1) / h < 2 then 2 else (p0 + h - 1) / h))) - 1)) := by
              intro heq; apply hmatch; exact beq_iff_eq.mpr heq
            have hmax : (if (p0 + h - 1) / h < 2 then 2 else (p0 + h - 1) / h) = max 2 ((p0 + h - 1) / h) := by
              split_ifs <;> omega
            rw [hmax] at hne'
            simpa only [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
                Nat.and_two_pow_sub_one_eq_mod] using hne'
          have hdesc' : ∀ idx1 idx2, idx1 < idx2 → idx2 ≤ k →
              (((slot >>> 15) >>> (15 * idx2)) &&& 32767) ≠ 0 →
              0 < (((slot >>> 15) >>> (15 * idx2)) &&& 32767) ∧
              (((slot >>> 15) >>> (15 * idx2)) &&& 32767) < (((slot >>> 15) >>> (15 * idx1)) &&& 32767) := by
            intro idx1 idx2 h12 h2k hne
            have hsh : ∀ idx, (slot >>> 15) >>> (15 * idx) = slot >>> (15 * (idx + 1)) := by
              intro idx
              simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
              congr 2; ring
            rw [hsh idx2] at hne ⊢
            rw [hsh idx1]
            exact hdesc (idx1 + 1) (idx2 + 1) (by omega) (by omega) hne
          have hlt' : slot >>> 15 < 2 ^ (15 * (k + 1)) := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
            have : 2 ^ (15 * (k + 1)) * 2 ^ 15 = 2 ^ (15 * (k + 1 + 1)) := by
              rw [← pow_add, show 15 * (k + 1) + 15 = 15 * (k + 1 + 1) by ring]
            omega
          have ih := checkSlot_sound k h Lbase t ring (slot >>> 15) hok hdesc' hlt'
          have hsh : ∀ idx, (slot >>> 15) >>> (15 * idx) = slot >>> (15 * (idx + 1)) := by
            intro idx
            simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
            congr 2; ring
          refine ⟨fun idx hidx => ?_, ?_⟩
          · cases idx with
            | zero =>
              simp only [Nat.mul_zero, Nat.shiftRight_zero]
              intro _ _; exact hne_ring
            | succ idx =>
              have := ih.1 idx (by omega)
              rw [hsh idx] at this; exact this
          · have := ih.2
            rw [hsh k] at this; exact this

/-- Full soundness of runWindow: if runWindow = true (with h + winLen + 1 < 32768),
    then pansiotWord on the window has NO match of period 1 <= p <= Lbase of length max 2 ((p + h - 1) / h)! -/
theorem runWindow_sound (n r m0 m1 sm Lbase K start winLen : ℕ)
    (hn1 : 5 ≤ n) (hn2 : n ≤ 26) (hK : 2 ≤ K) (hLbase_ge : n - 1 ≤ Lbase)
    (hwin : (n - 1) + winLen + 1 < 32768)
    (hok : runWindow n r m0 m1 sm Lbase K start winLen = true) :
    let bWin : ℕ → Bool := fun k => wBit r m0 m1 sm (start + k)
    let w := pansiotWord n (by omega) bWin
    ∀ t p : ℕ, n - 1 ≤ t → t < n - 1 + winLen → 1 ≤ p → p ≤ Lbase →
      let req := max 2 ((p + (n - 1) - 1) / (n - 1))
      p + req - 1 ≤ t → ¬ (∀ m < req, w (t - m) = w (t - p - m)) := by
  set h := n - 1
  set bWin : ℕ → Bool := fun k => wBit r m0 m1 sm (start + k)
  set w := pansiotWord n (by omega) bWin
  set shiftPow := 1 <<< (5 * (h - 1))
  set ringLen := Lbase + (Lbase + h - 1) / h + 4
  set ringMask := (1 <<< (5 * ringLen)) - 1
  set slotBits := K * 15
  set slotMask := (1 <<< slotBits) - 1
  -- Define step invariant!
  let Inv (t q sp prevX ring tbl : ℕ) : Prop :=
    h ≤ t ∧ t ≤ h + winLen ∧
    q < 2 ^ (5 * h) ∧
    (∀ j < h, (q / 2 ^ (5 * j)) % 32 = (w (t - h + j)).val) ∧
    sp = (statePerm n (by omega) bWin (t - h) ⟨h, by omega⟩).val ∧
    prevX = (w (t - 1)).val ∧
    ring < 2 ^ (5 * ringLen) ∧
    (∀ j < min t ringLen, (ring / 2 ^ (5 * j)) % 32 = (w (t - 1 - j)).val) ∧
    (∀ a b, a < n → b < n →
      let sl := (tbl / 2 ^ ((a * n + b) * slotBits)) % 2 ^ slotBits
      (∀ idx < K, let pos1 := (sl / 2 ^ (15 * idx)) % 32768
        pos1 ≠ 0 → 2 ≤ pos1 ∧ pos1 ≤ t ∧ (w (pos1 - 2)).val = a ∧ (w (pos1 - 1)).val = b) ∧
      (∀ idx1 idx2, idx1 < idx2 → idx2 < K →
        ((sl / 2 ^ (15 * idx2)) % 32768) ≠ 0 →
        0 < ((sl / 2 ^ (15 * idx2)) % 32768) ∧
        ((sl / 2 ^ (15 * idx2)) % 32768) < ((sl / 2 ^ (15 * idx1)) % 32768))) ∧
    (∀ j, 1 ≤ j → j < t → t - j ≤ Lbase →
      let sl := (tbl / 2 ^ (((w (j - 1)).val * n + (w j).val) * slotBits)) % 2 ^ slotBits
      ∃ idx < K, (sl / 2 ^ (15 * idx)) % 32768 = j + 1)
  -- Prove stepPacked preserves Inv and kills all violations in [t, t + fuel)!
  have hstep_ind : ∀ fuel t q sp prevX ring tbl,
      stepPacked n h Lbase r m0 m1 sm start shiftPow ringMask slotBits slotMask K
        fuel t q sp prevX ring tbl = true →
      t + fuel ≤ h + winLen →
      Inv t q sp prevX ring tbl →
      ∀ t' p, t ≤ t' → t' < t + fuel → 1 ≤ p → p ≤ Lbase →
        let req := max 2 ((p + h - 1) / h)
        p + req - 1 ≤ t' → ¬ (∀ m < req, w (t' - m) = w (t' - p - m)) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ ht'; omega
    | succ fuel ih =>
      intro t q sp prevX ring tbl hrun htf hinv
      rcases hinv with ⟨ht_ge, ht_le, hq_lt, hq_at, hsp_eq, hprev_eq, hring_lt, hring_at, htbl_snd, htbl_cmp⟩
      simp only [stepPacked] at hrun
      set b := wBit r m0 m1 sm (start + (t - h))
      set fr := q &&& 31
      set nextX := if b then sp else fr
      set sp' := if b then fr else sp
      set q' := (q >>> 5) + nextX * shiftPow
      set ring' := ((ring <<< 5) + nextX) &&& ringMask
      set sh := (prevX * n + nextX) * slotBits
      set slot := (tbl >>> sh) &&& slotMask
      have hfr_eq : fr = (w (t - h)).val := by
        have h0 := hq_at 0 (by omega)
        simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_zero] at h0
        simpa only [fr, show (31 : ℕ) = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod] using h0
      -- Verify nextX = (w t).val and sp' = (statePerm (t - h + 1) h).val!
      have hst_next : statePerm n (by omega) bWin (t - h + 1) =
          statePerm n (by omega) bWin (t - h) * stepPerm n (by omega) b := rfl
      have hnext_eq : nextX = (w t).val := by
        have hwt : w t = statePerm n (by omega) bWin (t - h + 1) ⟨h - 1, by omega⟩ := by
          have := pansiotWord_window n (by omega) bWin (h - 1) (by omega) (t - h + 1)
          rw [show t - h + 1 + (h - 1) = t by omega] at this
          exact this.symm
        rw [hwt, hst_next, Equiv.Perm.mul_apply]
        have hw0 : statePerm n (by omega) bWin (t - h) ⟨0, by omega⟩ = w (t - h) := by
          have := pansiotWord_window n (by omega) bWin 0 (by omega) (t - h)
          simpa using this
        cases hb : b
        · have hs0 : stepPerm n (by omega) false ⟨h - 1, by omega⟩ = ⟨0, by omega⟩ := by
            have hidx : (⟨h - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only [h]; omega)
            rw [hidx]; exact stepPerm_false_last (by omega)
          rw [hs0, hw0]; simp [nextX, hb, hfr_eq]
        · have hs1 : stepPerm n (by omega) true ⟨h - 1, by omega⟩ = ⟨h, by omega⟩ := by
            have hidx : (⟨h - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp only [h]; omega)
            rw [hidx]; exact stepPerm_true_last (by omega)
          rw [hs1]; simp [nextX, hb, hsp_eq]
      have hsp'_eq : sp' = (statePerm n (by omega) bWin (t - h + 1) ⟨h, by omega⟩).val := by
        rw [hst_next, Equiv.Perm.mul_apply]
        have hw0 : statePerm n (by omega) bWin (t - h) ⟨0, by omega⟩ = w (t - h) := by
          have := pansiotWord_window n (by omega) bWin 0 (by omega) (t - h)
          simpa using this
        cases hb : b
        · have hs0 : stepPerm n (by omega) false ⟨h, by omega⟩ = ⟨h, by omega⟩ :=
            stepPerm_false_spare (by omega)
          rw [hs0]; simp [sp', hb, hsp_eq]
        · have hs1 : stepPerm n (by omega) true ⟨h, by omega⟩ = ⟨0, by omega⟩ :=
            stepPerm_true_spare (by omega)
          rw [hs1, hw0]; simp [sp', hb, hfr_eq]
      have hnext_lt : nextX < 32 := by rw [hnext_eq]; exact lt_trans (w t).isLt (by omega)
      have hprev_lt : prevX < n := by rw [hprev_eq]; exact (w (t - 1)).isLt
      have hnext_ltn : nextX < n := by rw [hnext_eq]; exact (w t).isLt
      -- Extract checkSlot = true and recursive call = true!
      have hcs_ok : checkSlot h Lbase t ring' (K - 1) slot = true := by
        cases hcs : checkSlot h Lbase t ring' (K - 1) slot
        · simp [hcs] at hrun
        · rfl
      rw [hcs_ok] at hrun
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
      -- Ring' invariant!
      have hring'_lt : ring' < 2 ^ (5 * ringLen) := by
        simp only [ring', ringMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by positivity)
      have hring'_at : ∀ j < min (t + 1) ringLen, (ring' / 2 ^ (5 * j)) % 32 = (w (t - j)).val := by
        intro j hj
        have hring'_mod : ring' = (ring * 32 + nextX) % 2 ^ (5 * ringLen) := by
          simp only [ring', ringMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
        have hdiv_mod : (ring' / 2 ^ (5 * j)) % 32 = ((ring * 32 + nextX) / 2 ^ (5 * j)) % 32 := by
          rw [hring'_mod]
          have hpow : 2 ^ (5 * ringLen) = 2 ^ (5 * j) * 32 * 2 ^ (5 * (ringLen - j - 1)) := by
            have : 32 = 2 ^ 5 := rfl
            rw [this, ← pow_add, ← pow_add]; congr 1; omega
          have hdiv1 : ∀ x, ((x % (2 ^ (5 * j) * 32 * 2 ^ (5 * (ringLen - j - 1)))) / 2 ^ (5 * j)) % 32 =
              (x / 2 ^ (5 * j)) % 32 := by
            intro x
            set A := 2 ^ (5 * j)
            set C := 2 ^ (5 * (ringLen - j - 1))
            have hA : 0 < A := by positivity
            have h1 : x = x % (A * 32 * C) + (x / (A * 32 * C)) * (A * 32 * C) := by
              have := Nat.div_add_mod x (A * 32 * C); linarith
            conv_rhs => rw [h1]
            have h2 : x % (A * 32 * C) + x / (A * 32 * C) * (A * 32 * C) =
                x % (A * 32 * C) + (x / (A * 32 * C) * (32 * C)) * A := by ring
            rw [h2, Nat.add_mul_div_right _ _ hA,
                show x / (A * 32 * C) * (32 * C) = (x / (A * 32 * C) * C) * 32 by ring,
                Nat.add_mul_mod_self_right]
          rw [hpow]; exact hdiv1 (ring * 32 + nextX)
        rw [hdiv_mod]
        cases j with
        | zero =>
          simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.sub_zero]
          rw [Nat.mul_comm ring 32, Nat.mul_add_mod, Nat.mod_eq_of_lt hnext_lt]
          exact hnext_eq
        | succ j =>
          have hpow : 2 ^ (5 * (j + 1)) = 32 * 2 ^ (5 * j) := by
            rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add]; congr 1; omega
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm ring 32,
              Nat.mul_add_div (by omega), Nat.div_eq_of_lt hnext_lt, Nat.add_zero]
          have hprev_r := hring_at j (by omega)
          rw [show t - 1 - j = t - (j + 1) by omega] at hprev_r
          exact hprev_r
      -- Apply checkSlot_sound to slot!
      have hslot_eq : slot = (tbl / 2 ^ ((prevX * n + nextX) * slotBits)) % 2 ^ slotBits := by
        simp only [slot, sh, slotMask, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
            Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      have hslot_lt : slot < 2 ^ (15 * ((K - 1) + 1)) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ K), hslot_eq]
        have : 15 * K = slotBits := by dsimp [slotBits]; ring
        rw [this]; exact Nat.mod_lt _ (by positivity)
      have hslot_desc : ∀ idx1 idx2, idx1 < idx2 → idx2 ≤ K - 1 →
          ((slot >>> (15 * idx2)) &&& 32767) ≠ 0 →
          0 < ((slot >>> (15 * idx2)) &&& 32767) ∧
          ((slot >>> (15 * idx2)) &&& 32767) < ((slot >>> (15 * idx1)) &&& 32767) := by
        intro idx1 idx2 h12 h2k hne
        simp only [Nat.shiftRight_eq_div_pow, show (32767 : ℕ) = 2 ^ 15 - 1 by rfl,
            Nat.and_two_pow_sub_one_eq_mod, hslot_eq] at hne ⊢
        exact (htbl_snd prevX nextX hprev_lt hnext_ltn).2 idx1 idx2 h12 (by omega) hne
      have hcs_snd := checkSlot_sound (K - 1) h Lbase t ring' slot hcs_ok hslot_desc hslot_lt
      -- Queue' invariant!
      have hq'_lt : q' < 2 ^ (5 * h) := by
        have h1 : q >>> 5 < 2 ^ (5 * (h - 1)) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
          have : 2 ^ (5 * (h - 1)) * 2 ^ 5 = 2 ^ (5 * h) := by rw [← pow_add]; congr 1; omega
          omega
        have hsp_eq_pow : shiftPow = 2 ^ (5 * (h - 1)) := by
          simp only [shiftPow, Nat.shiftLeft_eq, Nat.one_mul]
        have h2 : nextX * shiftPow ≤ 31 * 2 ^ (5 * (h - 1)) := by
          rw [hsp_eq_pow]; exact Nat.mul_le_mul_right _ (by omega)
        have h3 : 32 * 2 ^ (5 * (h - 1)) = 2 ^ (5 * h) := by
          rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add]; congr 1; omega
        omega
      have hq'_at : ∀ j < h, (q' / 2 ^ (5 * j)) % 32 = (w (t + 1 - h + j)).val := by
        intro j hj
        have hsp_eq_pow : shiftPow = 2 ^ (5 * (h - 1)) := by
          simp only [shiftPow, Nat.shiftLeft_eq, Nat.one_mul]
        dsimp only [q']
        rw [Nat.shiftRight_eq_div_pow, hsp_eq_pow]
        by_cases hj_last : j < h - 1
        · have hfac : 2 ^ (5 * (h - 1)) = 2 ^ (5 * j) * (32 * 2 ^ (5 * (h - 2 - j))) := by
            rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add, ← pow_add]; congr 1; omega
          rw [hfac, show nextX * (2 ^ (5 * j) * (32 * 2 ^ (5 * (h - 2 - j)))) =
              (nextX * 2 ^ (5 * (h - 2 - j)) * 32) * 2 ^ (5 * j) by ring,
              Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right,
              Nat.div_div_eq_div_mul, ← pow_add, show 5 + 5 * j = 5 * (j + 1) by ring]
          have hprev := hq_at (j + 1) (by omega)
          rw [show t - h + (j + 1) = t + 1 - h + j by omega] at hprev
          exact hprev
        · have hj_eq : j = h - 1 := by omega
          subst hj_eq
          have hq5 : q / 2 ^ 5 < 2 ^ (5 * (h - 1)) := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            have : 2 ^ (5 * (h - 1)) * 2 ^ 5 = 2 ^ (5 * h) := by rw [← pow_add]; congr 1; omega
            omega
          rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hq5, Nat.zero_add,
              Nat.mod_eq_of_lt hnext_lt, show t + 1 - h + (h - 1) = t by omega]
          exact hnext_eq
      -- Table' invariant!
      set newSlot := ((slot <<< 15) + (t + 1)) &&& slotMask
      set tbl' := tbl - (slot <<< sh) + (newSlot <<< sh)
      have hnew_lt : newSlot < 2 ^ slotBits := by
        simp only [newSlot, slotMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by positivity)
      have hnew_entry : ∀ idx < K,
          (newSlot / 2 ^ (15 * idx)) % 32768 =
            if idx = 0 then t + 1 else (slot / 2 ^ (15 * (idx - 1))) % 32768 := by
        intro idx hidx
        have hns_mod : newSlot = (slot * 32768 + (t + 1)) % 2 ^ slotBits := by
          simp only [newSlot, slotMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
        have hdiv_mod : (newSlot / 2 ^ (15 * idx)) % 32768 =
            ((slot * 32768 + (t + 1)) / 2 ^ (15 * idx)) % 32768 := by
          rw [hns_mod]
          have hpow : 2 ^ slotBits = 2 ^ (15 * idx) * 32768 * 2 ^ (15 * (K - idx - 1)) := by
            rw [show (32768 : ℕ) = 2 ^ 15 by rfl, ← pow_add, ← pow_add]
            congr 1; dsimp [slotBits]; omega
          rw [hpow]
          set A := 2 ^ (15 * idx)
          set C := 2 ^ (15 * (K - idx - 1))
          have hA : 0 < A := by positivity
          have h1 : slot * 32768 + (t + 1) = (slot * 32768 + (t + 1)) % (A * 32768 * C) +
              ((slot * 32768 + (t + 1)) / (A * 32768 * C)) * (A * 32768 * C) := by
            have := Nat.div_add_mod (slot * 32768 + (t + 1)) (A * 32768 * C); linarith
          conv_rhs => rw [h1]
          have h2 : (slot * 32768 + (t + 1)) % (A * 32768 * C) +
              (slot * 32768 + (t + 1)) / (A * 32768 * C) * (A * 32768 * C) =
              (slot * 32768 + (t + 1)) % (A * 32768 * C) +
              ((slot * 32768 + (t + 1)) / (A * 32768 * C) * (32768 * C)) * A := by ring
          rw [h2, Nat.add_mul_div_right _ _ hA,
              show (slot * 32768 + (t + 1)) / (A * 32768 * C) * (32768 * C) =
                ((slot * 32768 + (t + 1)) / (A * 32768 * C) * C) * 32768 by ring,
              Nat.add_mul_mod_self_right]
        rw [hdiv_mod]
        cases idx with
        | zero =>
          simp only [Nat.mul_zero, pow_zero, Nat.div_one, ↓reduceIte]
          rw [Nat.mul_comm slot 32768, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : t + 1 < 32768)]
        | succ idx =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hpow : 2 ^ (15 * (idx + 1)) = 32768 * 2 ^ (15 * idx) := by
            rw [show (32768 : ℕ) = 2 ^ 15 by rfl, ← pow_add]; congr 1; omega
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm slot 32768,
              Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : t + 1 < 32768), Nat.add_zero]
      have htbl'_get : ∀ a b, a < n → b < n →
          (tbl' / 2 ^ ((a * n + b) * slotBits)) % 2 ^ slotBits =
            if a = prevX ∧ b = nextX then newSlot
            else (tbl / 2 ^ ((a * n + b) * slotBits)) % 2 ^ slotBits := by
        intro a b ha hb
        have hgs := getSlot_setSlot tbl slotBits (prevX * n + nextX) (a * n + b) newSlot hnew_lt
        simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.and_two_pow_sub_one_eq_mod] at hgs
        have hkey_iff : a * n + b = prevX * n + nextX ↔ a = prevX ∧ b = nextX := by
          constructor
          · intro heq
            have h1 : (a * n + b) % n = (prevX * n + nextX) % n := congrArg (· % n) heq
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hnext_ltn] at h1
            have h2 : a * n = prevX * n := by omega
            exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) h2, h1⟩
          · rintro ⟨rfl, rfl⟩; rfl
        have htbl'_def : tbl' = tbl - (tbl / 2 ^ ((prevX * n + nextX) * slotBits) % 2 ^ slotBits) *
              2 ^ ((prevX * n + nextX) * slotBits) +
            newSlot * 2 ^ ((prevX * n + nextX) * slotBits) := by
          simp only [tbl', slot, sh, slotMask, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.and_two_pow_sub_one_eq_mod]
        rw [htbl'_def, hgs]
        by_cases h : a = prevX ∧ b = nextX
        · rw [if_pos (hkey_iff.mpr h), if_pos h]
        · rw [if_neg (fun hk => h (hkey_iff.mp hk)), if_neg h]
      have hinv' : Inv (t + 1) q' sp' nextX ring' tbl' := by
        refine ⟨by omega, by omega, hq'_lt, hq'_at, ?_, hnext_eq, hring'_lt, ?_, ?_, ?_⟩
        · rw [show t + 1 - h = t - h + 1 by omega]; exact hsp'_eq
        · intro j hj; simpa [Nat.add_sub_cancel] using hring'_at j hj
        · intro a b ha hb
          rw [htbl'_get a b ha hb]
          by_cases hab : a = prevX ∧ b = nextX
          · rw [if_pos hab]
            rcases hab with ⟨ha_eq, hb_eq⟩
            rw [ha_eq, hb_eq]
            constructor
            · intro idx hidx
              dsimp only
              rw [hnew_entry idx hidx]
              split_ifs with hi0
              · intro _; refine ⟨by omega, by omega, by simpa using hprev_eq.symm, by simpa using hnext_eq.symm⟩
              · intro hne
                rw [hslot_eq] at hne ⊢
                have hs := (htbl_snd prevX nextX hprev_lt hnext_ltn).1 (idx - 1) (by omega) hne
                exact ⟨hs.1, by omega, hs.2.2.1, hs.2.2.2⟩
            · intro idx1 idx2 h12 h2k hne
              rw [hnew_entry idx2 h2k, if_neg (by omega)] at hne ⊢
              rw [hnew_entry idx1 (by omega)]
              split_ifs with hi1
              · rw [hslot_eq] at hne ⊢
                have hs := (htbl_snd prevX nextX hprev_lt hnext_ltn).1 (idx2 - 1) (by omega) hne
                exact ⟨by omega, by omega⟩
              · rw [hslot_eq] at hne ⊢
                exact (htbl_snd prevX nextX hprev_lt hnext_ltn).2 (idx1 - 1) (idx2 - 1) (by omega) (by omega) hne
          · rw [if_neg hab]
            have hs := htbl_snd a b ha hb
            exact ⟨fun idx hidx hne => by
              have h1 := hs.1 idx hidx hne; exact ⟨h1.1, by omega, h1.2.2.1, h1.2.2.2⟩, hs.2⟩
        · intro j hj1 hjt hdist
          rw [htbl'_get (w (j - 1)).val (w j).val (w (j - 1)).isLt (w j).isLt]
          by_cases hjt_eq : j = t
          · subst hjt_eq
            rw [if_pos ⟨hprev_eq.symm, hnext_eq.symm⟩]
            refine ⟨0, by omega, ?_⟩
            rw [hnew_entry 0 (by omega), if_pos rfl]
          · have hjlt : j < t := by omega
            have hdist' : t - j ≤ Lbase := by omega
            rcases htbl_cmp j hj1 hjlt hdist' with ⟨idx, hidx, hgot⟩
            by_cases hab : (w (j - 1)).val = prevX ∧ (w j).val = nextX
            · rw [if_pos hab]
              -- Show idx < K - 1 (cannot be K - 1 because checkSlot proved K - 1 has dist > Lbase!)
              have hidx_lt : idx < K - 1 := by
                by_contra hge
                have hidx_eq : idx = K - 1 := by omega
                subst hidx_eq
                have hlast := hcs_snd.2
                simp only [Nat.shiftRight_eq_div_pow, show (32767 : ℕ) = 2 ^ 15 - 1 by rfl,
                    Nat.and_two_pow_sub_one_eq_mod, hslot_eq] at hlast
                rw [hab.1, hab.2] at hgot
                have hgt := hlast (by omega)
                omega
              refine ⟨idx + 1, by omega, ?_⟩
              rw [hnew_entry (idx + 1) (by omega), if_neg (by omega), Nat.add_sub_cancel, hslot_eq]
              rw [← hab.1, ← hab.2]; exact hgot
            · rw [if_neg hab]
              exact ⟨idx, hidx, hgot⟩
      -- Now prove violation exclusion at t' in [t, t + fuel + 1)!
      intro t' p ht'_ge ht'_lt hp1 hpL req hpt' hmatch
      by_cases htt' : t' = t
      · rw [htt'] at ht'_ge ht'_lt hpt' hmatch
        -- Match at t: j = t - p satisfies 1 <= j < t, t - j = p <= Lbase, w(j-1)=w(t-1), w(j)=w(t)!
        have hreq2 : 2 ≤ req := le_max_left 2 _
        set j := t - p
        have hj1 : 1 ≤ j := by omega
        have hjt : j < t := by omega
        have hdist : t - j ≤ Lbase := by omega
        have hm0 : w t = w j := by simpa [j] using hmatch 0 (by omega)
        have hm1 : w (t - 1) = w (j - 1) := by
          have := hmatch 1 (by omega)
          rwa [show t - p - 1 = j - 1 by omega] at this
        rcases htbl_cmp j hj1 hjt hdist with ⟨idx, hidx, hgot⟩
        rw [← hm1, ← hm0, ← hprev_eq, ← hnext_eq] at hgot
        have hidx_lt : idx < K - 1 := by
          by_contra hge
          have hidx_eq : idx = K - 1 := by omega
          subst hidx_eq
          have hlast := hcs_snd.2
          simp only [Nat.shiftRight_eq_div_pow, show (32767 : ℕ) = 2 ^ 15 - 1 by rfl,
              Nat.and_two_pow_sub_one_eq_mod, hslot_eq] at hlast
          have hgt := hlast (by omega)
          omega
        have hne_mod := hcs_snd.1 idx hidx_lt
        simp only [Nat.shiftRight_eq_div_pow, show (32767 : ℕ) = 2 ^ 15 - 1 by rfl,
            Nat.and_two_pow_sub_one_eq_mod, hslot_eq] at hne_mod
        rw [hgot] at hne_mod
        have hp_eq : t + 1 - (j + 1) = p := by omega
        rw [hp_eq] at hne_mod
        apply hne_mod (by omega) hpL
        apply nat_mod_pow_eq_of_chunks req 5 ring' (ring' / 2 ^ (5 * p)) (by omega)
        intro m hm
        have hq_le : (p + h - 1) / h ≤ (Lbase + h - 1) / h := Nat.div_le_div_right (by omega)
        have hreq_le : req ≤ (Lbase + h - 1) / h + 2 :=
          max_le (Nat.le_add_left 2 _) (Nat.le_trans hq_le (Nat.le_add_right _ 2))
        have hring_gt : Lbase + req < ringLen := by
          dsimp only [ringLen]
          have hadd := Nat.add_le_add_left hreq_le Lbase
          omega
        have hr1 := hring'_at m (lt_min (by omega) (by omega))
        have hr2 := hring'_at (p + m) (lt_min (by omega) (by omega))
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 5 * p + 5 * m = 5 * (p + m) by ring, show (2 ^ 5 : ℕ) = 32 by rfl]
        rw [hr1, hr2, show t - (p + m) = t - p - m by omega]
        exact congrArg Fin.val (hmatch m hm)
      · exact ih (t + 1) q' sp' nextX ring' tbl' hrun (by omega) hinv' t' p (by omega) (by omega) hp1 hpL hpt' hmatch
  -- Establish initial Inv at t = h!
  have hinit_inv : Inv h (initQ h 0) h (h - 1) (initRingGen h h 0) (initTblLoop n slotBits (h - 1) 1 0) := by
    have hq_gen : ∀ k i, i + k ≤ h → initQ k i < 2 ^ (5 * k) ∧
        ∀ j < k, (initQ k i / 2 ^ (5 * j)) % 32 = i + j := by
      intro k; induction k with
      | zero => intro i _; exact ⟨by simp [initQ], fun _ hj => by omega⟩
      | succ k ih =>
        intro i hik
        rcases ih (i + 1) (by omega) with ⟨hlt_i, hat_i⟩
        have hi32 : i < 32 := by omega
        constructor
        · simp only [initQ]
          have hpow : 2 ^ (5 * (k + 1)) = 32 * 2 ^ (5 * k) := by
            rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add]; congr 1; omega
          omega
        · intro j hj
          simp only [initQ]
          cases j with
          | zero =>
            simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt hi32, Nat.add_zero]
          | succ j =>
            have hpow : 2 ^ (5 * (j + 1)) = 32 * 2 ^ (5 * j) := by
              rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add]; congr 1; omega
            rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
                Nat.div_eq_of_lt hi32, Nat.zero_add, hat_i j (by omega)]
            omega
    have hr_gen : ∀ k acc, k ≤ h → acc < 2 ^ (5 * (h - k)) →
        (∀ j < h - k, (acc / 2 ^ (5 * j)) % 32 = h - 1 - (k + j)) →
        initRingGen h k acc < 2 ^ (5 * h) ∧
        ∀ j < h, (initRingGen h k acc / 2 ^ (5 * j)) % 32 = h - 1 - j := by
      intro k; induction k with
      | zero =>
        intro acc _ hlt hat
        simpa [initRingGen] using And.intro hlt hat
      | succ k ih =>
        intro acc hk hlt hat
        simp only [initRingGen]
        have hd_lt : h - 1 - k < 32 := by omega
        apply ih (acc * 32 + (h - 1 - k)) (by omega)
        · have hpow : 2 ^ (5 * (h - k)) = 2 ^ (5 * (h - (k + 1))) * 32 := by
            rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add]; congr 1; omega
          omega
        · intro j hj
          cases j with
          | zero =>
            simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_zero]
            rw [Nat.mul_comm acc 32, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_lt]
          | succ j =>
            have hpow : 2 ^ (5 * (j + 1)) = 32 * 2 ^ (5 * j) := by
              rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add]; congr 1; omega
            rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm acc 32,
                Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd_lt, Nat.add_zero, hat j (by omega)]
            congr 1; omega
    have htbl_gen : ∀ k i tbl0, 1 ≤ i → i + k ≤ h →
        (∀ a b, a < n → b < n →
          (tbl0 / 2 ^ ((a * n + b) * slotBits)) % 2 ^ slotBits =
            if a + 1 = b ∧ 1 ≤ b ∧ b < i then b + 1 else 0) →
        ∀ a b, a < n → b < n →
          (initTblLoop n slotBits k i tbl0 / 2 ^ ((a * n + b) * slotBits)) % 2 ^ slotBits =
            if a + 1 = b ∧ 1 ≤ b ∧ b < i + k then b + 1 else 0 := by
      intro k; induction k with
      | zero => intro i tbl0 _ _ h0; simpa [initTblLoop] using h0
      | succ k ih =>
        intro i tbl0 hi hik h0
        simp only [initTblLoop]
        have hzero : (tbl0 / 2 ^ (((i - 1) * n + i) * slotBits)) % 2 ^ slotBits = 0 := by
          have := h0 (i - 1) i (by omega) (by omega)
          rw [if_neg (by omega)] at this; exact this
        have hstep_tbl : ∀ a b, a < n → b < n →
            ((tbl0 + ((i + 1) <<< (((i - 1) * n + i) * slotBits))) / 2 ^ ((a * n + b) * slotBits)) % 2 ^ slotBits =
              if a + 1 = b ∧ 1 ≤ b ∧ b < i + 1 then b + 1 else 0 := by
          intro a b ha hb
          have hlt_i1 : i + 1 < 2 ^ slotBits := by
            have h15 : 32768 ≤ 2 ^ slotBits := by
              have : 15 ≤ slotBits := by dsimp [slotBits]; omega
              rw [show (32768 : ℕ) = 2 ^ 15 by rfl]
              exact Nat.pow_le_pow_right (by omega : 0 < 2) this
            have hi_lt : i + 1 < 32768 := by dsimp only [h] at hik; omega
            omega
          have hgs := getSlot_setSlot tbl0 slotBits ((i - 1) * n + i) (a * n + b) (i + 1) hlt_i1
          simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.and_two_pow_sub_one_eq_mod, hzero, Nat.zero_mul, Nat.sub_zero] at hgs
          rw [show (i + 1) <<< (((i - 1) * n + i) * slotBits) = (i + 1) * 2 ^ (((i - 1) * n + i) * slotBits) by
                simp [Nat.shiftLeft_eq], hgs]
          have hkey_iff : a * n + b = (i - 1) * n + i ↔ a = i - 1 ∧ b = i := by
            constructor
            · intro heq
              have h1 : (a * n + b) % n = ((i - 1) * n + i) % n := congrArg (· % n) heq
              rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
                  Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)] at h1
              have h2 : a * n = (i - 1) * n := by omega
              exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) h2, h1⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases heq : a = i - 1 ∧ b = i
          · rw [if_pos (hkey_iff.mpr heq), if_pos (by omega)]
            rcases heq with ⟨rfl, rfl⟩; rfl
          · rw [if_neg (fun hk => heq (hkey_iff.mp hk)), h0 a b ha hb]
            by_cases hc : a + 1 = b ∧ 1 ≤ b ∧ b < i
            · rw [if_pos hc, if_pos (by omega)]
            · rw [if_neg hc, if_neg (by omega)]
        have := ih (i + 1) _ (by omega) (by omega) hstep_tbl
        simpa [show i + 1 + k = i + (k + 1) by omega] using this
    have hq0 := hq_gen h 0 (by omega)
    have hr0 := hr_gen h 0 (le_refl _) (by simp) (fun _ hj => by omega)
    have htbl0 := htbl_gen (h - 1) 1 0 (le_refl _) (by omega) (fun _ _ _ _ => by simp; omega)
    have hw_init : ∀ j < h, (w j).val = j := by
      intro j hj
      have := pansiotWord_window n (by omega) bWin j hj 0
      simp only [Nat.zero_add, statePerm, Equiv.Perm.one_apply] at this
      exact congrArg Fin.val this.symm
    refine ⟨le_refl _, by omega, hq0.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; rw [Nat.sub_self, Nat.zero_add, hw_init j hj, hq0.2 j hj, Nat.zero_add]
    · simp [statePerm]
    · rw [hw_init (h - 1) (by omega)]
    · exact lt_of_lt_of_le hr0.1 (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 5 (Nat.le_trans hLbase_ge
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    · intro j hj
      have hjh : j < h := (lt_min_iff.mp hj).1
      rw [hr0.2 j hjh, hw_init (h - 1 - j) (by omega)]
    · intro a b ha hb
      have hsl := htbl0 a b ha hb
      rw [show 1 + (h - 1) = h by omega] at hsl
      rw [hsl]
      split_ifs with hab
      · constructor
        · intro idx hidx
          cases idx with
          | zero =>
            simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega : b + 1 < 32768)]
            intro _
            refine ⟨by omega, by omega, ?_, ?_⟩
            · rw [hw_init (b + 1 - 2) (by omega)]; omega
            · rw [hw_init (b + 1 - 1) (by omega)]; omega
          | succ idx =>
            have h0 : (b + 1) / 2 ^ (15 * (idx + 1)) = 0 :=
              Nat.div_eq_of_lt (lt_of_lt_of_le (by omega : b + 1 < 2 ^ 15) (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h0]
        · intro idx1 idx2 h12 h2k hne
          have h0 : (b + 1) / 2 ^ (15 * idx2) = 0 :=
            Nat.div_eq_of_lt (lt_of_lt_of_le (by omega : b + 1 < 2 ^ 15) (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [h0] at hne
      · exact ⟨fun _ _ hne => by simp at hne, fun _ _ _ _ hne => by simp at hne⟩
    · intro j hj1 hjh _
      have hsl := htbl0 (w (j - 1)).val (w j).val (w (j - 1)).isLt (w j).isLt
      rw [show 1 + (h - 1) = h by omega] at hsl
      rw [hsl, hw_init (j - 1) (by omega), hw_init j hjh, if_pos (by omega)]
      refine ⟨0, by omega, ?_⟩
      simp [Nat.mod_eq_of_lt (by omega : j + 1 < 32768)]
  unfold runWindow at hok
  exact hstep_ind winLen h (initQ h 0) h (h - 1) (initRingGen h h 0)
    (initTblLoop n slotBits (h - 1) 1 0) hok (le_refl _) hinit_inv


/-- Unified morphic binary stream (handles both fixed points and 2-cycle flip morphisms!). -/
def hWord (r m0 m1 : ℕ) (b : Bool) : List Bool :=
  (List.range r).map (hBit m0 m1 b)

def hFlat (r m0 m1 : ℕ) (u : List Bool) : List Bool :=
  u.flatMap (hWord r m0 m1)

lemma hWord_length (r m0 m1 : ℕ) (b : Bool) : (hWord r m0 m1 b).length = r := by
  simp [hWord]

lemma hFlat_length (r m0 m1 : ℕ) (u : List Bool) : (hFlat r m0 m1 u).length = u.length * r := by
  induction u with
  | nil => simp [hFlat]
  | cons a xs _ => simp [hFlat, hWord_length]; ring

lemma hFlat_append (r m0 m1 : ℕ) (u v : List Bool) :
    hFlat r m0 m1 (u ++ v) = hFlat r m0 m1 u ++ hFlat r m0 m1 v := by
  simp [hFlat]

def nextState (flip s : Bool) : Bool := if flip then !s else s

lemma nextState_valid (flip a0 s : Bool) (hs : flip = true ∨ s = a0) :
    flip = true ∨ nextState flip s = a0 := by
  cases flip
  · rcases hs with h | h
    · exact absurd h (by decide)
    · exact Or.inr (by simpa [nextState] using h)
  · exact Or.inl rfl

def mStreamAux (r m0 m1 : ℕ) (flip : Bool) : ℕ → Bool → ℕ → Bool
  | 0, s, _ => s
  | fuel + 1, s, i =>
    if i = 0 then s
    else hBit m0 m1 (mStreamAux r m0 m1 flip fuel (nextState flip s) (i / r)) (i % r)

lemma mStreamAux_fuel_eq (r m0 m1 : ℕ) (hr : 2 ≤ r) (flip : Bool) :
    ∀ f1 f2 s i, i ≤ f1 → i ≤ f2 →
      mStreamAux r m0 m1 flip f1 s i = mStreamAux r m0 m1 flip f2 s i
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, _, i, h1, _ => by
    have hi0 : i = 0 := by omega
    subst hi0; simp [mStreamAux]
  | _ + 1, 0, _, i, _, h2 => by
    have hi0 : i = 0 := by omega
    subst hi0; simp [mStreamAux]
  | f1 + 1, f2 + 1, s, i, h1, h2 => by
    simp only [mStreamAux]
    split_ifs with hi0
    · rfl
    · have hdiv_lt : i / r < i := Nat.div_lt_self (by omega) (by omega)
      congr 1
      exact mStreamAux_fuel_eq r m0 m1 hr flip f1 f2 (nextState flip s) (i / r) (by omega) (by omega)

def mStream (r m0 m1 : ℕ) (flip s : Bool) (i : ℕ) : Bool :=
  mStreamAux r m0 m1 flip i s i

lemma mStream_zero (r m0 m1 : ℕ) (flip s : Bool) : mStream r m0 m1 flip s 0 = s := rfl

lemma mStream_step (r m0 m1 : ℕ) (hr : 2 ≤ r) (flip a0 : Bool)
    (hinit : if flip then hBit m0 m1 false 0 = true ∧ hBit m0 m1 true 0 = false
             else hBit m0 m1 a0 0 = a0)
    (s : Bool) (hs : flip = true ∨ s = a0) (q j : ℕ) (hj : j < r) :
    mStream r m0 m1 flip s (q * r + j) = hBit m0 m1 (mStream r m0 m1 flip (nextState flip s) q) j := by
  by_cases h0 : q * r + j = 0
  · have hq0 : q = 0 := by
      by_contra hne
      have : 1 * r ≤ q * r := Nat.mul_le_mul_right r (Nat.pos_of_ne_zero hne)
      omega
    have hj0 : j = 0 := by omega
    subst hq0; subst hj0
    simp only [Nat.zero_mul, Nat.add_zero, mStream_zero]
    cases flip with
    | false =>
      have hsa : s = a0 := hs.resolve_left (by decide)
      subst hsa
      simp only [Bool.false_eq_true, ↓reduceIte] at hinit
      simp only [nextState, Bool.false_eq_true, ↓reduceIte]
      exact hinit.symm
    | true =>
      simp only [↓reduceIte] at hinit
      cases s <;> simp [nextState, hinit]
  · unfold mStream
    cases hEq : q * r + j with
    | zero => omega
    | succ m =>
      simp only [mStreamAux, Nat.succ_ne_zero, ↓reduceIte]
      have hdiv : (m + 1) / r = q := by
        rw [← hEq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
      have hmod : (m + 1) % r = j := by
        rw [← hEq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hqm : q ≤ m := by
        have hq_lt : q < q * r + j := by
          by_cases hq0 : q = 0
          · omega
          · have : q * 2 ≤ q * r := Nat.mul_le_mul_left q hr
            omega
        omega
      rw [hdiv, hmod, mStreamAux_fuel_eq r m0 m1 hr flip m q (nextState flip s) q hqm (le_refl _)]

lemma slice_mStream_mul (r m0 m1 : ℕ) (hr : 2 ≤ r) (flip a0 : Bool)
    (hinit : if flip then hBit m0 m1 false 0 = true ∧ hBit m0 m1 true 0 = false
             else hBit m0 m1 a0 0 = a0)
    (s : Bool) (hs : flip = true ∨ s = a0) (q L : ℕ) :
    slice (mStream r m0 m1 flip s) (q * r) (L * r) =
      hFlat r m0 m1 (slice (mStream r m0 m1 flip (nextState flip s)) q L) := by
  induction L with
  | zero => simp [slice, hFlat]
  | succ L ih =>
    rw [show (L + 1) * r = L * r + r by ring, slice_add, ih, slice_succ, hFlat_append]
    congr 1
    simp only [hFlat, List.flatMap_cons, List.flatMap_nil, List.append_nil, hWord]
    apply List.ext_getElem
    · simp
    · intro j hj1 _
      have hj : j < r := by simpa using hj1
      simp only [slice, List.getElem_map, List.getElem_range]
      rw [show q * r + L * r + j = (q + L) * r + j by ring]
      exact mStream_step r m0 m1 hr flip a0 hinit s hs (q + L) j hj

/-- Check no adjacent 00 in h(01), h(10), h(11). -/
def no00List : List Bool → Bool
  | false :: false :: _ => false
  | _ :: rest => no00List rest
  | [] => true

lemma no00List_sound : ∀ l : List Bool, no00List l = true →
    ∀ j (hj : j + 1 < l.length), l[j]'(by omega) || l[j + 1]'hj = true
  | [], _, _, hj => by simp at hj
  | [_], _, _, hj => by simp at hj
  | a :: b :: rest, hok, j, hj => by
    cases a with
    | false =>
      cases b with
      | false => simp [no00List] at hok
      | true =>
        simp only [no00List] at hok
        cases j with
        | zero => rfl
        | succ j => exact no00List_sound (true :: rest) hok j (by simpa using hj)
    | true =>
      simp only [no00List] at hok
      cases j with
      | zero => rfl
      | succ j => exact no00List_sound (b :: rest) hok j (by simpa using hj)

def checkNo00 (r m0 m1 : ℕ) : Bool :=
  no00List (hFlat r m0 m1 [false, true]) &&
  no00List (hFlat r m0 m1 [true, false]) &&
  no00List (hFlat r m0 m1 [true, true])

lemma mStream_no_00 (r m0 m1 : ℕ) (hr : 2 ≤ r) (flip a0 : Bool)
    (hinit : if flip then hBit m0 m1 false 0 = true ∧ hBit m0 m1 true 0 = false
             else hBit m0 m1 a0 0 = a0)
    (hno00 : checkNo00 r m0 m1 = true) :
    ∀ i s, (flip = true ∨ s = a0) →
      mStream r m0 m1 flip s i || mStream r m0 m1 flip s (i + 1) = true := by
  have hpair_ok : ∀ a b : Bool, a || b = true →
      ∀ j (hj : j + 1 < 2 * r),
        (hFlat r m0 m1 [a, b])[j]'(by rw [hFlat_length]; simp; omega) ||
        (hFlat r m0 m1 [a, b])[j + 1]'(by rw [hFlat_length]; simp; omega) = true := by
    intro a b hab j hj
    simp only [checkNo00, Bool.and_eq_true] at hno00
    cases a <;> cases b
    · simp at hab
    · exact no00List_sound _ hno00.1.1 j (by rw [hFlat_length]; simp; omega)
    · exact no00List_sound _ hno00.1.2 j (by rw [hFlat_length]; simp; omega)
    · exact no00List_sound _ hno00.2 j (by rw [hFlat_length]; simp; omega)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro s hs
    have hns : flip = true ∨ nextState flip s = a0 := nextState_valid flip a0 s hs
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : mStream r m0 m1 flip s 0 = hBit m0 m1 (mStream r m0 m1 flip (nextState flip s) 0) 0 := by
        simpa using mStream_step r m0 m1 hr flip a0 hinit s hs 0 0 (by omega)
      have h1 : mStream r m0 m1 flip s 1 = hBit m0 m1 (mStream r m0 m1 flip (nextState flip s) 0) 1 := by
        simpa using mStream_step r m0 m1 hr flip a0 hinit s hs 0 1 (by omega)
      rw [h0, h1]
      set c := mStream r m0 m1 flip (nextState flip s) 0
      have hct : c || true = true := by simp
      have h2 := hpair_ok c true hct 0 (by omega)
      have hget : ∀ k (hk : k < r), (hFlat r m0 m1 [c, true])[k]'(by rw [hFlat_length]; simp; omega) = hBit m0 m1 c k := by
        intro k hk
        have hfl : hFlat r m0 m1 [c, true] = hWord r m0 m1 c ++ hWord r m0 m1 true := by simp [hFlat]
        have h1 : (hWord r m0 m1 c ++ hWord r m0 m1 true)[k]'(by simp [hWord_length]; omega) =
            (hWord r m0 m1 c)[k]'(by rw [hWord_length]; exact hk) :=
          List.getElem_append_left (by rw [hWord_length]; exact hk)
        have h2 : (hFlat r m0 m1 [c, true])[k]'(by rw [hFlat_length]; simp; omega) =
            (hWord r m0 m1 c ++ hWord r m0 m1 true)[k]'(by simp [hWord_length]; omega) :=
          (List.ext_getElem_iff.mp hfl).2 k (by rw [hFlat_length]; simp; omega) (by simp [hWord_length]; omega)
        rw [h2, h1]; simp [hWord]
      rw [hget 0 (by omega), hget 1 (by omega)] at h2
      exact h2
    · set q := i / r
      set j := i % r
      have hj : j < r := Nat.mod_lt i (by omega)
      have hi_eq : q * r + j = i := by have := Nat.div_add_mod i r; rw [Nat.mul_comm]; exact this
      have hq_lt : q < i := Nat.div_lt_self (by omega) (by omega)
      have hpair := ih q hq_lt (nextState flip s) hns
      have hfl_eq : slice (mStream r m0 m1 flip s) (q * r) (2 * r) =
          hFlat r m0 m1 [mStream r m0 m1 flip (nextState flip s) q,
                         mStream r m0 m1 flip (nextState flip s) (q + 1)] := by
        have h1 := slice_mStream_mul r m0 m1 hr flip a0 hinit s hs q 2
        have hs2 : slice (mStream r m0 m1 flip (nextState flip s)) q 2 =
            [mStream r m0 m1 flip (nextState flip s) q,
             mStream r m0 m1 flip (nextState flip s) (q + 1)] := by
          simp [slice, List.range_succ]
        simpa [hs2] using h1
      have h2 := hpair_ok _ _ hpair j (by omega)
      have hget : ∀ k (hk : k < 2 * r),
          (hFlat r m0 m1 [mStream r m0 m1 flip (nextState flip s) q,
                          mStream r m0 m1 flip (nextState flip s) (q + 1)])[k]'(by rw [hFlat_length]; simp; omega) =
          mStream r m0 m1 flip s (q * r + k) := by
        intro k hk
        have hg := (List.ext_getElem_iff.mp hfl_eq).2 k (by rw [slice_length]; exact hk)
          (by rw [hFlat_length]; simp; omega)
        exact hg.symm.trans (by simp [slice])
      rw [hget j (by omega), hget (j + 1) (by omega), hi_eq, show q * r + (j + 1) = i + 1 by omega] at h2
      exact h2

/-- Algebraic conjugacy check (evaluates wordPerm in O(n*r) Nat steps!). -/
def evalWordPerm (n m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, off, x =>
    let y := evalWordPerm n m k (off + 1) x
    if m.testBit off then (if y + 1 < n then y + 1 else 0)
    else (if y < n - 1 then (if y + 1 < n - 1 then y + 1 else 0) else n - 1)

lemma evalWordPerm_eq (n : ℕ) (hn : 2 ≤ n) (m : ℕ) :
    ∀ k off (x : Fin n),
      evalWordPerm n m k off x.val =
        (wordPerm n hn ((List.range k).map fun j => m.testBit (off + j)) x).val
  | 0, _, _ => by simp [evalWordPerm]
  | k + 1, off, x => by
    simp only [evalWordPerm]
    have hrange : (List.range (k + 1)).map (fun j => m.testBit (off + j)) =
        m.testBit off :: (List.range k).map (fun j => m.testBit (off + 1 + j)) := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ]
          congr 1; omega
    rw [hrange, wordPerm_cons, Equiv.Perm.mul_apply, evalWordPerm_eq n hn m k (off + 1) x]
    set y := wordPerm n hn ((List.range k).map fun j => m.testBit (off + 1 + j)) x
    have hy : y.val < n := y.isLt
    cases hb : m.testBit off
    · simp only [stepPerm, stepPerm0, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
    · simp only [stepPerm, stepPerm1, Equiv.coe_fn_mk, ↓reduceIte]

def checkConj (n r m0 m1 : ℕ) (tauInv : List ℕ) : Bool :=
  tauInv.length == n &&
  (List.range n).all (fun y => tauInv.any (fun z => z == y)) &&
  (List.range n).all (fun x =>
    let tx := tauInv.getD x 0
    let s0x := if x < n - 1 then (if x + 1 < n - 1 then x + 1 else 0) else n - 1
    let s1x := if x + 1 < n then x + 1 else 0
    evalWordPerm n m0 r 0 tx == tauInv.getD s0x 0 &&
    evalWordPerm n m1 r 0 tx == tauInv.getD s1x 0)

lemma checkConj_ker_pullback (n r m0 m1 : ℕ) (hn : 2 ≤ n) (tauInv : List ℕ)
    (hconj : checkConj n r m0 m1 tauInv = true) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ u : List Bool, wordPerm n hn (hFlat r m0 m1 u) = τ * wordPerm n hn u * τ⁻¹) ∧
      hWord r m0 m1 false ≠ hWord r m0 m1 true := by
  simp only [checkConj, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
      List.mem_range] at hconj
  rcases hconj with ⟨⟨hlen, hsurj⟩, hact⟩
  -- Every entry of tauInv is < n (since tauInv has length n and covers all 0..n-1? Actually from hsurj,
  -- List.range n ⊆ tauInv and same length -> Nodup and every element in range n!)
  have hmem_range : ∀ z ∈ tauInv, z < n := by
    have hsub : List.range n ⊆ tauInv := fun y hy => by
      rcases hsurj y (List.mem_range.mp hy) with ⟨z, hz, hzy⟩; rwa [hzy] at hz
    have hcard : (List.range n).toFinset ⊆ tauInv.toFinset := fun a ha =>
      List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp ha))
    have hc1 : (List.range n).toFinset.card = n := by
      rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    have hc2 : tauInv.toFinset.card ≤ n := by
      calc tauInv.toFinset.card ≤ tauInv.length := List.toFinset_card_le tauInv
        _ = n := hlen
    have heq_fs : (List.range n).toFinset = tauInv.toFinset :=
      Finset.eq_of_subset_of_card_le hcard (by omega)
    intro z hz
    exact List.mem_range.mp (List.mem_toFinset.mp (heq_fs ▸ List.mem_toFinset.mpr hz))
  have hgetD_lt : ∀ x < n, tauInv.getD x 0 < n := by
    intro x hx
    have hlt : x < tauInv.length := by omega
    have hmem : tauInv[x]'hlt ∈ tauInv := List.getElem_mem hlt
    have heq : tauInv.getD x 0 = tauInv[x]'hlt := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [heq]; exact hmem_range _ hmem
  let f : Fin n → Fin n := fun x => ⟨tauInv.getD x.val 0, hgetD_lt x.val x.isLt⟩
  have hf_surj : Function.Surjective f := by
    intro y
    rcases hsurj y.val y.isLt with ⟨z, hz, hzy⟩
    subst hzy
    rcases List.getElem_of_mem hz with ⟨idx, hidx, hval⟩
    refine ⟨⟨idx, by omega⟩, Fin.ext ?_⟩
    simp only [f, List.getD_eq_getElem?_getD, hidx, List.getElem?_eq_getElem, Option.getD_some, hval]
  have hf_bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
  have hτ_val : ∀ x : Fin n, (τ x).val = tauInv.getD x.val 0 := fun _ => rfl
  have hgen : ∀ b : Bool, wordPerm n hn (hWord r m0 m1 b) = τ * stepPerm n hn b * τ⁻¹ := by
    intro b
    rw [eq_mul_inv_iff_mul_eq]
    ext x
    simp only [Equiv.Perm.mul_apply]
    have ha := hact x.val x.isLt
    have hx : x.val < n := x.isLt
    cases b
    · have h0 := evalWordPerm_eq n hn m0 r 0 (τ x)
      have hmap : (List.range r).map (fun j => m0.testBit (0 + j)) = hWord r m0 m1 false := by
        simp [hWord, hBit]
      rw [hmap] at h0
      rw [← h0, hτ_val x, ha.1, hτ_val]
      congr 1
      simp only [stepPerm, stepPerm0, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
    · have h1 := evalWordPerm_eq n hn m1 r 0 (τ x)
      have hmap : (List.range r).map (fun j => m1.testBit (0 + j)) = hWord r m0 m1 true := by
        simp [hWord, hBit]
      rw [hmap] at h1
      rw [← h1, hτ_val x, ha.2, hτ_val]
      congr 1
  refine ⟨τ, ?_, ?_⟩
  · intro u
    induction u with
    | nil => simp [hFlat, wordPerm]
    | cons b bs ih =>
      have hfl : hFlat r m0 m1 (b :: bs) = hWord r m0 m1 b ++ hFlat r m0 m1 bs := rfl
      rw [hfl, wordPerm_append, hgen b, ih, wordPerm_cons]
      group
  · intro heq
    have h1 := congrArg (wordPerm n hn) heq
    rw [hgen false, hgen true] at h1
    have h2 : stepPerm n hn false = stepPerm n hn true := by
      have := congrArg (fun g => τ⁻¹ * g * τ) h1
      simpa [mul_assoc] using this
    have h3 := congrArg (fun g : Equiv.Perm (Fin n) => (g ⟨n - 1, by omega⟩).val) h2
    simp only [stepPerm, stepPerm0, stepPerm1, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte] at h3
    split_ifs at h3 <;> omega

/-- O(r^2) packed-Nat M-synchronization check on S2 = {01, 10, 11}. -/
def checkSyncPair (a1 b1 c1 p01 p10 p11 mask : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, r2 =>
    let a2 := (p01 >>> r2) &&& mask
    let b2 := (p10 >>> r2) &&& mask
    let c2 := (p11 >>> r2) &&& mask
    if a1 == a2 || a1 == b2 || a1 == c2 ||
       b1 == a2 || b1 == b2 || b1 == c2 ||
       c1 == a2 || c1 == b2 || c1 == c2 then false
    else checkSyncPair a1 b1 c1 p01 p10 p11 mask fuel (r2 + 1)

def checkSyncLoop (p01 p10 p11 mask r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, r1 =>
    let a1 := (p01 >>> r1) &&& mask
    let b1 := (p10 >>> r1) &&& mask
    let c1 := (p11 >>> r1) &&& mask
    if checkSyncPair a1 b1 c1 p01 p10 p11 mask (r - 1 - r1) (r1 + 1) then
      checkSyncLoop p01 p10 p11 mask r fuel (r1 + 1)
    else false

def checkSyncM (r m0 m1 M : ℕ) : Bool :=
  let m0' := m0 &&& ((1 <<< r) - 1)
  let m1' := m1 &&& ((1 <<< r) - 1)
  let p01 := m0' + (m1' <<< r)
  let p10 := m1' + (m0' <<< r)
  let p11 := m1' + (m1' <<< r)
  let mask := (1 <<< M) - 1
  checkSyncLoop p01 p10 p11 mask r r 0

lemma checkSyncPair_sound (a1 b1 c1 p01 p10 p11 mask : ℕ) :
    ∀ fuel r20 r2, checkSyncPair a1 b1 c1 p01 p10 p11 mask fuel r20 = true →
      r20 ≤ r2 → r2 < r20 + fuel →
      let a2 := (p01 >>> r2) &&& mask
      let b2 := (p10 >>> r2) &&& mask
      let c2 := (p11 >>> r2) &&& mask
      a1 ≠ a2 ∧ a1 ≠ b2 ∧ a1 ≠ c2 ∧
      b1 ≠ a2 ∧ b1 ≠ b2 ∧ b1 ≠ c2 ∧
      c1 ≠ a2 ∧ c1 ≠ b2 ∧ c1 ≠ c2
  | 0, _, _, _, h1, h2 => by omega
  | fuel + 1, r20, r2, hok, h1, h2 => by
    simp only [checkSyncPair] at hok
    by_cases hbad :
        (a1 == ((p01 >>> r20) &&& mask) ||
         a1 == ((p10 >>> r20) &&& mask) ||
         a1 == ((p11 >>> r20) &&& mask) ||
         b1 == ((p01 >>> r20) &&& mask) ||
         b1 == ((p10 >>> r20) &&& mask) ||
         b1 == ((p11 >>> r20) &&& mask) ||
         c1 == ((p01 >>> r20) &&& mask) ||
         c1 == ((p10 >>> r20) &&& mask) ||
         c1 == ((p11 >>> r20) &&& mask)) = true
    · rw [if_pos hbad] at hok; exact absurd hok (by decide)
    · rw [if_neg hbad] at hok
      by_cases heq : r2 = r20
      · subst heq
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
        rcases hbad with ⟨⟨⟨⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h21⟩, h22⟩, h23⟩, h31⟩, h32⟩, h33⟩
        exact ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
      · exact checkSyncPair_sound a1 b1 c1 p01 p10 p11 mask fuel (r20 + 1) r2 hok (by omega) (by omega)

lemma checkSyncLoop_sound (p01 p10 p11 mask r : ℕ) :
    ∀ fuel r10 r1 r2, checkSyncLoop p01 p10 p11 mask r fuel r10 = true →
      r10 ≤ r1 → r1 < r10 + fuel → r1 < r2 → r2 < r →
      let a1 := (p01 >>> r1) &&& mask
      let b1 := (p10 >>> r1) &&& mask
      let c1 := (p11 >>> r1) &&& mask
      let a2 := (p01 >>> r2) &&& mask
      let b2 := (p10 >>> r2) &&& mask
      let c2 := (p11 >>> r2) &&& mask
      a1 ≠ a2 ∧ a1 ≠ b2 ∧ a1 ≠ c2 ∧
      b1 ≠ a2 ∧ b1 ≠ b2 ∧ b1 ≠ c2 ∧
      c1 ≠ a2 ∧ c1 ≠ b2 ∧ c1 ≠ c2
  | 0, _, _, _, _, h1, h2, _, _ => by omega
  | fuel + 1, r10, r1, r2, hok, h1, h2, h12, h2r => by
    simp only [checkSyncLoop] at hok
    by_cases hp : checkSyncPair ((p01 >>> r10) &&& mask) ((p10 >>> r10) &&& mask) ((p11 >>> r10) &&& mask)
        p01 p10 p11 mask (r - 1 - r10) (r10 + 1) = true
    · rw [if_pos hp] at hok
      by_cases heq : r1 = r10
      · subst heq
        exact checkSyncPair_sound ((p01 >>> r1) &&& mask) ((p10 >>> r1) &&& mask) ((p11 >>> r1) &&& mask)
          p01 p10 p11 mask (r - 1 - r1) (r1 + 1) r2 hp (by omega) (by omega)
      · exact checkSyncLoop_sound p01 p10 p11 mask r fuel (r10 + 1) r1 r2 hok (by omega) (by omega) h12 h2r
    · rw [if_neg hp] at hok; exact absurd hok (by decide)

lemma testBit_low_high (ma mb r k : ℕ) (hma : ma < 2 ^ r) :
    (ma + mb * 2 ^ r).testBit k = if k < r then ma.testBit k else mb.testBit (k - r) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hkr
  · have hpow : 2 ^ r = 2 ^ k * 2 ^ (r - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hpow2 : 2 ^ (r - k) = 2 * 2 ^ (r - k - 1) := by
      conv_lhs => rw [show r - k = 1 + (r - k - 1) by omega]
      rw [pow_add, pow_one]
    rw [hpow, show mb * (2 ^ k * 2 ^ (r - k)) = (mb * 2 ^ (r - k)) * 2 ^ k by ring,
        Nat.add_mul_div_right _ _ (by positivity), hpow2,
        show mb * (2 * 2 ^ (r - k - 1)) = (mb * 2 ^ (r - k - 1)) * 2 by ring]
    have h1 : ∀ a b : ℕ, (1 &&& (a + b * 2)) = (1 &&& a) := by
      intro a b
      rw [Nat.and_comm 1, Nat.and_comm 1 a, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_right]
    rw [h1]
  · have hpow : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hma, Nat.zero_add]

lemma pairMask_testBit (r m0 m1 : ℕ) (a b : Bool) (k : ℕ) (hk : k < 2 * r) :
    let m0' := m0 &&& ((1 <<< r) - 1)
    let m1' := m1 &&& ((1 <<< r) - 1)
    let pm := (if a then m1' else m0') + ((if b then m1' else m0') <<< r)
    pm.testBit k = if k < r then hBit m0 m1 a k else hBit m0 m1 b (k - r) := by
  dsimp only
  set ma := if a then m1 &&& ((1 <<< r) - 1) else m0 &&& ((1 <<< r) - 1)
  set mb := if b then m1 &&& ((1 <<< r) - 1) else m0 &&& ((1 <<< r) - 1)
  have hma_lt : ma < 2 ^ r := by
    cases a <;> simp only [ma, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod] <;>
      exact Nat.mod_lt _ (by positivity)
  have hma_bit : ∀ j < r, ma.testBit j = hBit m0 m1 a j := by
    intro j hj
    cases a <;> simp [ma, hBit, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, hj]
  have hmb_bit : ∀ j < r, mb.testBit j = hBit m0 m1 b j := by
    intro j hj
    cases b <;> simp [mb, hBit, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, hj]
  rw [Nat.shiftLeft_eq, testBit_low_high ma mb r k hma_lt]
  split_ifs with hkr
  · exact hma_bit k hkr
  · exact hmb_bit (k - r) (by omega)

lemma mStream_syncM (r m0 m1 M : ℕ) (hr : 2 ≤ r) (hMr : M ≤ r) (flip a0 : Bool)
    (hinit : if flip then hBit m0 m1 false 0 = true ∧ hBit m0 m1 true 0 = false
             else hBit m0 m1 a0 0 = a0)
    (hno00 : checkNo00 r m0 m1 = true) (hsync : checkSyncM r m0 m1 M = true)
    (s : Bool) (hs : flip = true ∨ s = a0) (i1 i2 : ℕ)
    (heq : ∀ j < M, mStream r m0 m1 flip s (i1 + j) = mStream r m0 m1 flip s (i2 + j)) :
    i1 % r = i2 % r := by
  have hns : flip = true ∨ nextState flip s = a0 := nextState_valid flip a0 s hs
  set m0' := m0 &&& ((1 <<< r) - 1)
  set m1' := m1 &&& ((1 <<< r) - 1)
  set p01 := m0' + (m1' <<< r)
  set p10 := m1' + (m0' <<< r)
  set p11 := m1' + (m1' <<< r)
  set mask := (1 <<< M) - 1
  have hwin_bit : ∀ i,
      let q := i / r
      let off := i % r
      let a := mStream r m0 m1 flip (nextState flip s) q
      let b := mStream r m0 m1 flip (nextState flip s) (q + 1)
      let pm := (if a then m1' else m0') + ((if b then m1' else m0') <<< r)
      ∀ j, ((pm >>> off) &&& mask).testBit j =
        if j < M then mStream r m0 m1 flip s (i + j) else false := by
    intro i q off a b pm j
    have hoff : off < r := Nat.mod_lt i (by omega)
    have hi_eq : q * r + off = i := by have := Nat.div_add_mod i r; rw [Nat.mul_comm]; exact this
    simp only [mask, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hjM : j < M
    · simp only [hjM, decide_true, Bool.true_and, ↓reduceIte]
      have hpb := pairMask_testBit r m0 m1 a b (off + j) (by omega)
      dsimp only at hpb
      change pm.testBit (off + j) = _
      rw [hpb]
      split_ifs with hlt
      · rw [← hi_eq, show q * r + off + j = q * r + (off + j) by omega]
        exact (mStream_step r m0 m1 hr flip a0 hinit s hs q (off + j) hlt).symm
      · have hpos : q * r + off + j = (q + 1) * r + (off + j - r) := by
          calc q * r + off + j = q * r + r + (off + j - r) := by omega
            _ = (q + 1) * r + (off + j - r) := by ring
        rw [← hi_eq, hpos]
        exact (mStream_step r m0 m1 hr flip a0 hinit s hs (q + 1) (off + j - r) (by omega)).symm
    · simp [hjM]
  set q1 := i1 / r; set r1 := i1 % r
  set q2 := i2 / r; set r2 := i2 % r
  have hr1 : r1 < r := Nat.mod_lt i1 (by omega)
  have hr2 : r2 < r := Nat.mod_lt i2 (by omega)
  set a1 := mStream r m0 m1 flip (nextState flip s) q1
  set b1 := mStream r m0 m1 flip (nextState flip s) (q1 + 1)
  set a2 := mStream r m0 m1 flip (nextState flip s) q2
  set b2 := mStream r m0 m1 flip (nextState flip s) (q2 + 1)
  have hab1 : a1 || b1 = true := mStream_no_00 r m0 m1 hr flip a0 hinit hno00 q1 (nextState flip s) hns
  have hab2 : a2 || b2 = true := mStream_no_00 r m0 m1 hr flip a0 hinit hno00 q2 (nextState flip s) hns
  set pm1 := (if a1 then m1' else m0') + ((if b1 then m1' else m0') <<< r)
  set pm2 := (if a2 then m1' else m0') + ((if b2 then m1' else m0') <<< r)
  have hval_eq : (pm1 >>> r1) &&& mask = (pm2 >>> r2) &&& mask := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [hwin_bit i1 j, hwin_bit i2 j]
    split_ifs with hjM
    · exact heq j hjM
    · rfl
  have hpm_mem : ∀ (a b : Bool), a || b = true →
      ((if a then m1' else m0') + ((if b then m1' else m0') <<< r)) ∈ ({p01, p10, p11} : Finset ℕ) := by
    intro a b hab
    cases a <;> cases b <;> simp [p01, p10, p11] at hab ⊢
  have h1m := hpm_mem a1 b1 hab1
  have h2m := hpm_mem a2 b2 hab2
  by_contra hne
  have hpair_ne : ∀ u1 u2, u1 < u2 → u2 < r →
      (p01 >>> u1) &&& mask ≠ (p01 >>> u2) &&& mask ∧
      (p01 >>> u1) &&& mask ≠ (p10 >>> u2) &&& mask ∧
      (p01 >>> u1) &&& mask ≠ (p11 >>> u2) &&& mask ∧
      (p10 >>> u1) &&& mask ≠ (p01 >>> u2) &&& mask ∧
      (p10 >>> u1) &&& mask ≠ (p10 >>> u2) &&& mask ∧
      (p10 >>> u1) &&& mask ≠ (p11 >>> u2) &&& mask ∧
      (p11 >>> u1) &&& mask ≠ (p01 >>> u2) &&& mask ∧
      (p11 >>> u1) &&& mask ≠ (p10 >>> u2) &&& mask ∧
      (p11 >>> u1) &&& mask ≠ (p11 >>> u2) &&& mask := fun u1 u2 h12 h2r =>
    checkSyncLoop_sound p01 p10 p11 mask r r 0 u1 u2 hsync (Nat.zero_le _) (by omega) h12 h2r
  by_cases hlt : r1 < r2
  · have h9 := hpair_ne r1 r2 hlt hr2
    dsimp only [pm1, pm2] at hval_eq
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
    rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2 <;>
      (rw [h1, h2] at hval_eq; omega)
  · have h9 := hpair_ne r2 r1 (by omega) hr1
    dsimp only [pm1, pm2] at hval_eq
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
    rcases h1m with h1 | h1 | h1 <;> rcases h2m with h2 | h2 | h2 <;>
      (rw [h1, h2] at hval_eq; omega)

/-- Check lcp, lcs, and interior match bound mu! -/
def checkLcp (m0 m1 lp : ℕ) : Bool :=
  (m0 &&& ((1 <<< lp) - 1)) == (m1 &&& ((1 <<< lp) - 1))

def checkLcs (r m0 m1 ls : ℕ) : Bool :=
  ((m0 >>> (r - ls)) &&& ((1 <<< ls) - 1)) == ((m1 >>> (r - ls)) &&& ((1 <<< ls) - 1))

def checkMuGo (m0 m1 mu : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, j, run =>
    if m0.testBit j == m1.testBit j then
      let run' := run + 1
      if run' > mu then false
      else checkMuGo m0 m1 mu fuel (j + 1) run'
    else checkMuGo m0 m1 mu fuel (j + 1) 0

def checkMuInt (r m0 m1 lp ls mu : ℕ) : Bool :=
  checkMuGo m0 m1 mu (r - ls - lp) lp 0

lemma checkLcp_sound (m0 m1 lp : ℕ) (h : checkLcp m0 m1 lp = true) :
    ∀ j < lp, hBit m0 m1 false j = hBit m0 m1 true j := by
  simp only [checkLcp, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod] at h
  intro j hj
  have hb := congrArg (fun x => x.testBit j) h
  simpa [hBit, Nat.testBit_mod_two_pow, hj] using hb

lemma checkLcs_sound (r m0 m1 ls : ℕ) (hls : ls ≤ r) (h : checkLcs r m0 m1 ls = true) :
    ∀ j, r - ls ≤ j → j < r → hBit m0 m1 false j = hBit m0 m1 true j := by
  simp only [checkLcs, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod] at h
  intro j hj1 hj2
  have hb := congrArg (fun x => x.testBit (j - (r - ls))) h
  have hlt : j - (r - ls) < ls := by omega
  simp only [Nat.testBit_mod_two_pow, hlt, decide_true, Bool.true_and, Nat.testBit_shiftRight] at hb
  rw [show r - ls + (j - (r - ls)) = j by omega] at hb
  exact hb

lemma checkMuGo_prefix (m0 m1 mu : ℕ) :
    ∀ fuel j0 run, checkMuGo m0 m1 mu fuel j0 run = true →
      ∀ k, 1 ≤ k → k ≤ fuel →
        (∀ t < k, m0.testBit (j0 + t) = m1.testBit (j0 + t)) → run + k ≤ mu
  | 0, _, _, _, _, hk1, hk2, _ => by omega
  | fuel + 1, j0, run, hok, k, hk1, hk2, hm => by
    simp only [checkMuGo] at hok
    have h0 : m0.testBit j0 = m1.testBit j0 := hm 0 (by omega)
    rw [if_pos (beq_iff_eq.mpr h0)] at hok
    by_cases hgt : run + 1 > mu
    · rw [if_pos hgt] at hok; exact absurd hok (by decide)
    · rw [if_neg hgt] at hok
      by_cases hk_one : k = 1
      · omega
      · have ih := checkMuGo_prefix m0 m1 mu fuel (j0 + 1) (run + 1) hok (k - 1) (by omega) (by omega)
          (fun t ht => by have := hm (t + 1) (by omega); rwa [show j0 + (t + 1) = j0 + 1 + t by omega] at this)
        omega

lemma checkMuGo_sound (m0 m1 mu : ℕ) :
    ∀ fuel j0 run, checkMuGo m0 m1 mu fuel j0 run = true →
      ∀ s, j0 ≤ s → s + mu + 1 ≤ j0 + fuel →
        ¬ (∀ t < mu + 1, m0.testBit (s + t) = m1.testBit (s + t))
  | 0, _, _, _, _, h1, h2, _ => by omega
  | fuel + 1, j0, run, hok, s, hs1, hs2, hm => by
    by_cases hs0 : s = j0
    · subst hs0
      have hle := checkMuGo_prefix m0 m1 mu (fuel + 1) s run hok (mu + 1) (by omega) (by omega) hm
      omega
    · simp only [checkMuGo] at hok
      by_cases heq : (m0.testBit j0 == m1.testBit j0) = true
      · rw [if_pos heq] at hok
        by_cases hgt : run + 1 > mu
        · rw [if_pos hgt] at hok; exact absurd hok (by decide)
        · rw [if_neg hgt] at hok
          exact checkMuGo_sound m0 m1 mu fuel (j0 + 1) (run + 1) hok s (by omega) (by omega) hm
      · rw [if_neg heq] at hok
        exact checkMuGo_sound m0 m1 mu fuel (j0 + 1) 0 hok s (by omega) (by omega) hm

/-- Covering seed lemma: every factor of mStream of length L <= Lopt lies in wBit[0..N)! -/
lemma mStream_factor_in_seed (r m0 m1 sm lp Lopt uLen : ℕ) (hr : 2 ≤ r)
    (hu_eq : uLen = (Lopt + r - 2) / r + 1) (hu_le : uLen ≤ r)
    (hsm : sm = 2 ∨ sm = 3) (hsm2 : sm = 2 → uLen - 1 ≤ lp)
    (hlcp : checkLcp m0 m1 lp = true)
    (flip a0 : Bool)
    (hinit : if flip then hBit m0 m1 false 0 = true ∧ hBit m0 m1 true 0 = false
             else hBit m0 m1 a0 0 = a0)
    (hno00 : checkNo00 r m0 m1 = true)
    (s : Bool) (hs : flip = true ∨ s = a0) (i L : ℕ) (hL : L ≤ Lopt) :
    let seedLen := (if sm == 2 then 2 else 3) * r + uLen - 1
    ∃ pos : ℕ, pos + L ≤ seedLen * r ∧
      slice (mStream r m0 m1 flip s) i L = slice (wBit r m0 m1 sm) pos L := by
  have hns : flip = true ∨ nextState flip s = a0 := nextState_valid flip a0 s hs
  have hns2 : flip = true ∨ nextState flip (nextState flip s) = a0 := nextState_valid flip a0 (nextState flip s) hns
  have hlcp_bit := checkLcp_sound m0 m1 lp hlcp
  set q := i / r
  set off := i % r
  have hoff : off < r := Nat.mod_lt i (by omega)
  have hi_eq : q * r + off = i := by have := Nat.div_add_mod i r; rw [Nat.mul_comm]; exact this
  have hu1 : 1 ≤ uLen := by rw [hu_eq]; exact Nat.le_add_left 1 _
  have hspan : off + L ≤ uLen * r := by
    by_cases hL0 : L = 0
    · have : 1 * r ≤ uLen * r := Nat.mul_le_mul_right r hu1
      omega
    · have hLopt1 : 1 ≤ Lopt := by omega
      have hdm := Nat.div_add_mod (Lopt + r - 2) r
      have hmod := Nat.mod_lt (Lopt + r - 2) (by omega : 0 < r)
      have hur : uLen * r = r * ((Lopt + r - 2) / r) + r := by rw [hu_eq]; ring
      omega
  set Q := q / r
  set S := q % r
  have hS : S < r := Nat.mod_lt q (by omega)
  have hq_eq : Q * r + S = q := by have := Nat.div_add_mod q r; rw [Nat.mul_comm]; exact this
  set a := mStream r m0 m1 flip (nextState flip (nextState flip s)) Q
  set c := mStream r m0 m1 flip (nextState flip (nextState flip s)) (Q + 1)
  have hac : a || c = true :=
    mStream_no_00 r m0 m1 hr flip a0 hinit hno00 Q (nextState flip (nextState flip s)) hns2
  set seedLen := (if sm == 2 then 2 else 3) * r + uLen - 1
  -- Find blk0 with blk0 + uLen <= seedLen and slice (mStream nextS) q uLen = slice (seedBit) blk0 uLen!
  have hblk_ex : ∃ blk0 : ℕ, blk0 + uLen ≤ seedLen ∧
      ∀ k < uLen, mStream r m0 m1 flip (nextState flip s) (q + k) = seedBit r m0 m1 sm (blk0 + k) := by
    have hq_bit : ∀ k < uLen,
        mStream r m0 m1 flip (nextState flip s) (q + k) =
          if S + k < r then hBit m0 m1 a (S + k) else hBit m0 m1 c (S + k - r) := by
      intro k hk
      split_ifs with hlt
      · rw [← hq_eq, show Q * r + S + k = Q * r + (S + k) by omega]
        exact mStream_step r m0 m1 hr flip a0 hinit (nextState flip s) hns Q (S + k) hlt
      · have hpos : Q * r + S + k = (Q + 1) * r + (S + k - r) := by
          calc Q * r + S + k = Q * r + r + (S + k - r) := by omega
            _ = (Q + 1) * r + (S + k - r) := by ring
        rw [← hq_eq, hpos]
        exact mStream_step r m0 m1 hr flip a0 hinit (nextState flip s) hns (Q + 1) (S + k - r) (by omega)
    cases ha : a <;> cases hc : c
    · simp [ha, hc] at hac
    · -- (false, true): blk0 = S!
      refine ⟨S, by
        dsimp only [seedLen]
        rcases hsm with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte]; omega
        · simp only [show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]; omega, fun k hk => ?_⟩
      rw [hq_bit k hk, ha, hc]
      simp only [seedBit]
      split_ifs <;> first | rfl | omega
    · -- (true, false): if sm = 2 use blk0 = r + S, else blk0 = 2 * r + S!
      rcases hsm with rfl | rfl
      · refine ⟨r + S, by dsimp only [seedLen]; simp only [beq_self_eq_true, ↓reduceIte]; omega, fun k hk => ?_⟩
        rw [hq_bit k hk, ha, hc]
        simp only [seedBit]
        by_cases hlt : S + k < r
        · rw [if_pos hlt, if_neg (by omega), if_pos (by omega), show r + S + k - r = S + k by omega]
        · rw [if_neg hlt, if_neg (by omega), if_neg (by omega), if_pos (by decide),
              show r + S + k - 2 * r = S + k - r by omega]
          exact hlcp_bit (S + k - r) (by have := hsm2 rfl; omega)
      · refine ⟨2 * r + S, by dsimp only [seedLen]; simp only [show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]; omega, fun k hk => ?_⟩
        rw [hq_bit k hk, ha, hc]
        simp only [seedBit]
        by_cases hlt : S + k < r
        · rw [if_pos hlt, if_neg (by omega), if_neg (by omega), if_neg (by decide), if_pos (by omega),
              show 2 * r + S + k - 2 * r = S + k by omega]
        · rw [if_neg hlt, if_neg (by omega), if_neg (by omega), if_neg (by decide), if_neg (by omega),
              show 2 * r + S + k - 3 * r = S + k - r by omega]
    · -- (true, true): blk0 = r + S!
      refine ⟨r + S, by
        dsimp only [seedLen]
        rcases hsm with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte]; omega
        · simp only [show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]; omega, fun k hk => ?_⟩
      rw [hq_bit k hk, ha, hc]
      simp only [seedBit]
      by_cases hlt : S + k < r
      · rw [if_pos hlt, if_neg (by omega), if_pos (by omega), show r + S + k - r = S + k by omega]
      · rcases hsm with rfl | rfl
        · rw [if_neg hlt, if_neg (by omega), if_neg (by omega), if_pos (by decide),
              show r + S + k - 2 * r = S + k - r by omega]
        · rw [if_neg hlt, if_neg (by omega), if_neg (by omega), if_neg (by decide), if_pos (by omega),
              show r + S + k - 2 * r = S + k - r by omega]
  rcases hblk_ex with ⟨blk0, hblk_le, hblk_eq⟩
  refine ⟨blk0 * r + off, ?_, ?_⟩
  · have hmul : (blk0 + uLen) * r ≤ seedLen * r := Nat.mul_le_mul_right r hblk_le
    have hadd : (blk0 + uLen) * r = blk0 * r + uLen * r := by ring
    omega
  · apply List.ext_getElem
    · simp
    · intro t ht1 _
      have ht : t < L := by simpa using ht1
      simp only [slice, List.getElem_map, List.getElem_range]
      set dk := (off + t) / r
      set dm := (off + t) % r
      have hdm : dm < r := Nat.mod_lt _ (by omega)
      have hdk : dk < uLen := by
        by_contra hge
        have : uLen * r ≤ dk * r := Nat.mul_le_mul_right r (by omega)
        have h1 : r * dk + dm = off + t := Nat.div_add_mod (off + t) r
        have h2 : r * dk = dk * r := Nat.mul_comm _ _
        omega
      have hsum : off + t = dk * r + dm := by
        have h1 : r * dk + dm = off + t := Nat.div_add_mod (off + t) r
        rw [Nat.mul_comm] at h1; exact h1.symm
      have hpos1 : i + t = (q + dk) * r + dm := by
        calc i + t = q * r + (off + t) := by omega
          _ = q * r + (dk * r + dm) := by rw [hsum]
          _ = (q + dk) * r + dm := by ring
      have hpos2 : blk0 * r + off + t = (blk0 + dk) * r + dm := by
        calc blk0 * r + off + t = blk0 * r + (off + t) := by omega
          _ = blk0 * r + (dk * r + dm) := by rw [hsum]
          _ = (blk0 + dk) * r + dm := by ring
      rw [hpos1, mStream_step r m0 m1 hr flip a0 hinit s hs (q + dk) dm hdm, hblk_eq dk hdk]
      simp only [wBit, hpos2]
      have hdiv : ((blk0 + dk) * r + dm) / r = blk0 + dk := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdm, Nat.add_zero]
      have hmod : ((blk0 + dk) * r + dm) % r = dm := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hdm]
      rw [hdiv, hmod]

/-- Window cover verifier: checks that a list of overlapping windows covers every factor of len <= Lopt in [0, N)! -/
def checkWinChain (Lopt N : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | reach, [] => N ≤ reach
  | reach, (st, wl) :: rest =>
    decide (st + Lopt ≤ reach) && checkWinChain Lopt N (max reach (st + wl)) rest

def checkWinCover (Lopt N : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (st, wl) :: rest => decide (st == 0) && checkWinChain Lopt N wl rest

lemma checkWinChain_sound (Lopt N : ℕ) :
    ∀ wins reach pos L, checkWinChain Lopt N reach wins = true →
      L ≤ Lopt → pos + L ≤ N →
      pos + L ≤ reach ∨ ∃ p ∈ wins, p.1 ≤ pos ∧ pos + L ≤ p.1 + p.2
  | [], reach, pos, L, hok, _, hN => by
    simp only [checkWinChain, decide_eq_true_eq] at hok
    exact Or.inl (by omega)
  | (st, wl) :: rest, reach, pos, L, hok, hL, hN => by
    simp only [checkWinChain, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases checkWinChain_sound Lopt N rest (max reach (st + wl)) pos L hok.2 hL hN with hcov | ⟨p, hp, h1, h2⟩
    · by_cases hr : pos + L ≤ reach
      · exact Or.inl hr
      · refine Or.inr ⟨(st, wl), List.mem_cons_self, by omega, by omega⟩
    · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

lemma checkWinCover_sound (Lopt N : ℕ) (wins : List (ℕ × ℕ)) (hok : checkWinCover Lopt N wins = true)
    (pos L : ℕ) (hL : L ≤ Lopt) (hN : pos + L ≤ N) :
    ∃ p ∈ wins, p.1 ≤ pos ∧ pos + L ≤ p.1 + p.2 := by
  cases wins with
  | nil => simp [checkWinCover] at hok
  | cons hd rest =>
    rcases hd with ⟨st, wl⟩
    simp only [checkWinCover, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases checkWinChain_sound Lopt N rest wl pos L hok.2 hL hN with hcov | ⟨p, hp, h1, h2⟩
    · exact ⟨(st, wl), List.mem_cons_self, by omega, by omega⟩
    · exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

/-- MASTER CONVENIENT MORPHISM THEOREM (5 <= n <= 26):
    Any binary morphism passing the algebraic/sync/mu/seed/window checks yields a pure Dejean word! -/
theorem convenient_morph_pure
    (n r m0 m1 sm lp ls mu M B0 Lbase Lopt uLen K : ℕ)
    (flip a0 : Bool) (tauInv : List ℕ) (wins : List (ℕ × ℕ))
    (hn1 : 5 ≤ n) (hn2 : n ≤ 26) (hr : 4 ≤ r) (hK : 2 ≤ K)
    (hhr : n - 1 < 2 * r) (_hlp_lt : lp < r) (hls_le : ls ≤ r) (hMr : M ≤ r)
    (hB0_M : M ≤ B0) (hB0_mu : mu + 1 ≤ B0) (hB0_ge1 : 1 ≤ B0)
    (hLbase : Lbase = (n - 1) * (B0 - 1 + (n - 1)))
    (hLopt : Lopt = Lbase + (B0 - 1))
    (hu_eq : uLen = (Lopt + r - 2) / r + 1) (hu_le : uLen ≤ r)
    (hsm : sm = 2 ∨ sm = 3) (hsm2 : sm = 2 → uLen - 1 ≤ lp)
    (hinit : if flip then hBit m0 m1 false 0 = true ∧ hBit m0 m1 true 0 = false
             else hBit m0 m1 a0 0 = a0)
    (hno00 : checkNo00 r m0 m1 = true)
    (hconj : checkConj n r m0 m1 tauInv = true)
    (hsync : checkSyncM r m0 m1 M = true)
    (hlcp : checkLcp m0 m1 lp = true)
    (hlcs : checkLcs r m0 m1 ls = true)
    (hmu : checkMuInt r m0 m1 lp ls mu = true)
    (hcov : checkWinCover Lopt (((if sm == 2 then 2 else 3) * r + uLen - 1) * r) wins = true)
    (hwins : ∀ p ∈ wins, (n - 1) + p.2 + 1 < 32768 ∧ runWindow n r m0 m1 sm Lbase K p.1 p.2 = true) :
    ∃ x : ℕ → Fin n, ∀ i L p : ℕ, 1 ≤ L → HasPeriod x i L p →
      (L : ℚ) / p ≤ n / (n - 1) ∧ ((L : ℚ) / p = n / (n - 1) → L = n) := by
  set h := n - 1
  set N := ((if sm == 2 then 2 else 3) * r + uLen - 1) * r
  rcases checkConj_ker_pullback n r m0 m1 (by omega) tauInv hconj with ⟨τ, hτ_flat, hh_ne⟩
  have hlcp_bit := checkLcp_sound m0 m1 lp hlcp
  have hlcs_bit := checkLcs_sound r m0 m1 ls hls_le hlcs
  have hh_inj : ∀ a b : Bool, hWord r m0 m1 a = hWord r m0 m1 b → a = b := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact absurd hab hh_ne
    · exact absurd hab.symm hh_ne
    · rfl
  -- Helper 1: No k-stabilizer (2 <= k <= h, h <= p <= k * h) in ANY valid mStream s!
  have hno_stab : ∀ s, (flip = true ∨ s = a0) →
      ∀ i p k, 2 ≤ k → k ≤ h → h ≤ p → p ≤ k * h →
        ¬ IsStab n (by omega) k (slice (mStream r m0 m1 flip s) i p) := by
    intro s hs i p k hk2 hkh hp1 hp2 hstab
    have hp_Lbase : p ≤ Lbase := by
      have : k * h ≤ h * h := Nat.mul_le_mul_right h hkh
      have : h * h ≤ h * (B0 - 1 + h) := Nat.mul_le_mul_left h (by omega)
      omega
    have hp_Lopt : p ≤ Lopt := by omega
    rcases mStream_factor_in_seed r m0 m1 sm lp Lopt uLen (by omega) hu_eq hu_le hsm hsm2 hlcp flip a0 hinit hno00 s hs i p hp_Lopt with
      ⟨pos, hposN, hslice_eq⟩
    rcases checkWinCover_sound Lopt N wins hcov pos p hp_Lopt hposN with ⟨⟨st, wl⟩, hmem, hst_le, hend_le⟩
    rcases hwins (st, wl) hmem with ⟨hwl_lt, hrun_ok⟩
    set bWin : ℕ → Bool := fun k => wBit r m0 m1 sm (st + k)
    have hslice_win : slice (mStream r m0 m1 flip s) i p = slice bWin (pos - st) p := by
      rw [hslice_eq]
      apply List.ext_getElem
      · simp
      · intro j hj1 _
        have hj : j < p := by simpa using hj1
        simp only [slice, List.getElem_map, List.getElem_range, bWin]
        congr 1; omega
    rw [hslice_win] at hstab
    -- Translate IsStab on bWin at i0 := pos - st to Pansiot word match at t := i0 + p + k - 1!
    set i0 := pos - st
    set w := pansiotWord n (by omega) bWin
    have hmatch_w : ∀ j < k, w (i0 + j) = w (i0 + p + j) := by
      intro j hj
      have hw1 := pansiotWord_window n (by omega) bWin j (by omega) i0
      have hw2 := pansiotWord_window n (by omega) bWin j (by omega) (i0 + p)
      have hst_eq : statePerm n (by omega) bWin (i0 + p) =
          statePerm n (by omega) bWin i0 * wordPerm n (by omega) (slice bWin i0 p) :=
        statePerm_add n (by omega) bWin i0 p
      dsimp only [w]
      rw [← hw1, ← hw2, hst_eq, Equiv.Perm.mul_apply, hstab j hj (by omega)]
    set t := i0 + p + k - 1
    have hreq_le : max 2 ((p + h - 1) / h) ≤ k := by
      apply max_le hk2
      have hlt : (p + h - 1) / h < k + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < h)]
        have : (k + 1) * h = k * h + h := by ring
        omega
      omega
    have hLbase_ge : n - 1 ≤ Lbase := by
      have : h * 1 ≤ h * (B0 - 1 + h) := Nat.mul_le_mul_left h (by omega)
      omega
    have hkill := runWindow_sound n r m0 m1 sm Lbase K st wl hn1 hn2 hK hLbase_ge hwl_lt hrun_ok t p
      (by dsimp only [t, h]; omega) (by dsimp only [t, i0, h]; omega) (by omega) hp_Lbase
      (by dsimp only [t]; change p + max 2 ((p + h - 1) / h) - 1 ≤ i0 + p + k - 1; omega)
    apply hkill
    intro m hm
    have hm_k : m < k := lt_of_lt_of_le hm hreq_le
    have h1 := hmatch_w (k - 1 - m) (by omega)
    have ht1 : t - m = i0 + p + (k - 1 - m) := by omega
    have ht2 : t - p - m = i0 + (k - 1 - m) := by omega
    rw [ht1, ht2]; exact h1.symm
  -- Helper 2: No kernel repetition with 1 <= E < B0 and p <= h * (E + h) in ANY valid mStream s!
  have hno_short_ker : ∀ s, (flip = true ∨ s = a0) →
      ∀ i p E, 1 ≤ p → 1 ≤ E → E < B0 → p ≤ h * (E + h) →
        wordPerm n (by omega) (slice (mStream r m0 m1 flip s) i p) = 1 →
        ¬ (∀ t < E, mStream r m0 m1 flip s (i + t) = mStream r m0 m1 flip s (i + p + t)) := by
    intro s hs i p E hp1 hE1 hE_lt hpe hker hmatch
    have hp_Lbase : p ≤ Lbase := by
      have : h * (E + h) ≤ h * (B0 - 1 + h) := Nat.mul_le_mul_left h (by omega)
      omega
    have hpE_Lopt : p + E ≤ Lopt := by omega
    rcases mStream_factor_in_seed r m0 m1 sm lp Lopt uLen (by omega) hu_eq hu_le hsm hsm2 hlcp flip a0 hinit hno00 s hs i (p + E) hpE_Lopt with
      ⟨pos, hposN, hslice_eq⟩
    rcases checkWinCover_sound Lopt N wins hcov pos (p + E) hpE_Lopt hposN with ⟨⟨st, wl⟩, hmem, hst_le, hend_le⟩
    rcases hwins (st, wl) hmem with ⟨hwl_lt, hrun_ok⟩
    set bWin : ℕ → Bool := fun k => wBit r m0 m1 sm (st + k)
    set i0 := pos - st
    have hbit_eq : ∀ k < p + E, mStream r m0 m1 flip s (i + k) = bWin (i0 + k) := by
      intro k hk
      have hget := (List.ext_getElem_iff.mp hslice_eq).2 k (by simp; omega) (by simp; omega)
      simpa [slice, bWin, i0, show st + (pos - st + k) = pos + k by omega] using hget
    have hker_win : wordPerm n (by omega) (slice bWin i0 p) = 1 := by
      have hsp : slice bWin i0 p = slice (mStream r m0 m1 flip s) i p := by
        apply List.ext_getElem
        · simp
        · intro k hk1 _
          have hk : k < p := by simpa using hk1
          simp only [slice, List.getElem_map, List.getElem_range]
          exact (hbit_eq k (by omega)).symm
      rw [hsp]; exact hker
    have hmatch_win : ∀ k < E, bWin (i0 + k) = bWin (i0 + p + k) := by
      intro k hk
      rw [← hbit_eq k (by omega), show i0 + p + k = i0 + (p + k) by omega,
          ← hbit_eq (p + k) (by omega), ← Nat.add_assoc]
      exact hmatch k hk
    set w := pansiotWord n (by omega) bWin
    have hmatch_w : ∀ j < E + h, w (i0 + j) = w (i0 + p + j) := by
      have hst_all : ∀ k ≤ E, statePerm n (by omega) bWin (i0 + p + k) = statePerm n (by omega) bWin (i0 + k) := by
        intro k; induction k with
        | zero =>
          intro _
          simp only [Nat.add_zero]
          rw [statePerm_add n (by omega) bWin i0 p, hker_win, mul_one]
        | succ k ihk =>
          intro hk
          have hprev := ihk (by omega)
          rw [show i0 + p + (k + 1) = (i0 + p + k) + 1 by omega,
              show i0 + (k + 1) = (i0 + k) + 1 by omega]
          simp only [statePerm]
          rw [hprev, hmatch_win k (by omega)]
      intro j hj
      dsimp only [w]
      by_cases hjh : j < h
      · rw [← pansiotWord_window n (by omega) bWin j hjh i0,
            ← pansiotWord_window n (by omega) bWin j hjh (i0 + p)]
        have h0 := hst_all 0 (by omega); simp only [Nat.add_zero] at h0; rw [h0]
      · set k := j - h + 1
        have hkE : k ≤ E := by omega
        have hw1 := pansiotWord_window n (by omega) bWin (h - 1) (by omega) (i0 + k)
        have hw2 := pansiotWord_window n (by omega) bWin (h - 1) (by omega) (i0 + p + k)
        rw [show i0 + k + (h - 1) = i0 + j by omega] at hw1
        rw [show i0 + p + k + (h - 1) = i0 + p + j by omega] at hw2
        rw [← hw1, ← hw2, hst_all k hkE]
    set t := i0 + p + E + h - 1
    have hreq_le : max 2 ((p + h - 1) / h) ≤ E + h := by
      apply max_le (by omega)
      have hlt : (p + h - 1) / h < E + h + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < h)]
        have : (E + h + 1) * h = h * (E + h) + h := by ring
        omega
      omega
    have hLbase_ge : n - 1 ≤ Lbase := by
      have : h * 1 ≤ h * (B0 - 1 + h) := Nat.mul_le_mul_left h (by omega)
      omega
    have hkill := runWindow_sound n r m0 m1 sm Lbase K st wl hn1 hn2 hK hLbase_ge hwl_lt hrun_ok t p
      (by dsimp only [t, h]; omega) (by dsimp only [t, i0, h]; omega) hp1 hp_Lbase
      (by dsimp only [t]; change p + max 2 ((p + h - 1) / h) - 1 ≤ i0 + p + E + h - 1; omega)
    apply hkill
    intro m hm
    have hm_eh : m < E + h := lt_of_lt_of_le hm hreq_le
    have h1 := hmatch_w (E + h - 1 - m) (by omega)
    have ht1 : t - m = i0 + p + (E + h - 1 - m) := by omega
    have ht2 : t - p - m = i0 + (E + h - 1 - m) := by omega
    rw [ht1, ht2]; exact h1.symm
  -- Helper 3: Strong induction on p -> NO kernel repetition with p <= h * (E + h) for ANY p, E >= 1!
  have hno_ker : ∀ p s, (flip = true ∨ s = a0) →
      ∀ i E, 1 ≤ p → 1 ≤ E → p ≤ h * (E + h) →
        wordPerm n (by omega) (slice (mStream r m0 m1 flip s) i p) = 1 →
        ¬ (∀ t < E, mStream r m0 m1 flip s (i + t) = mStream r m0 m1 flip s (i + p + t)) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro s hs i E hp1 hE1 hpe hker hmatch
      by_cases hE_lt : E < B0
      · exact hno_short_ker s hs i p E hp1 hE1 hE_lt hpe hker hmatch
      have hE_ge : B0 ≤ E := by omega
      -- Step 1: r | p via mStream_syncM (since M <= B0 <= E)!
      have hmod_r : i % r = (i + p) % r :=
        mStream_syncM r m0 m1 M (by omega) hMr flip a0 hinit hno00 hsync s hs i (i + p)
          (fun j hj => hmatch j (by omega))
      have hr_dvd : r ∣ p := Nat.dvd_of_mod_eq_zero (by
        have h1 : (i + p) % r = (i % r + p % r) % r := Nat.add_mod i p r
        rw [← hmod_r] at h1
        have hi_lt : i % r < r := Nat.mod_lt i (by omega)
        have hp_lt : p % r < r := Nat.mod_lt p (by omega)
        by_cases hsum : i % r + p % r < r
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsub : (i % r + p % r) % r = i % r + p % r - r := by
            have heq : i % r + p % r = r + (i % r + p % r - r) := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1; omega)
      rcases hr_dvd with ⟨p', hp'_eq⟩
      rw [Nat.mul_comm] at hp'_eq -- p = p' * r
      have hp'_pos : 1 ≤ p' := by
        by_contra h0; have : p' = 0 := by omega
        rw [this, Nat.zero_mul] at hp'_eq; omega
      have hp'_lt : p' < p := by
        have : p' * 2 ≤ p' * r := Nat.mul_le_mul_left p' (by omega)
        omega
      have hns : flip = true ∨ nextState flip s = a0 := nextState_valid flip a0 s hs
      set b := mStream r m0 m1 flip s
      set b' := mStream r m0 m1 flip (nextState flip s)
      set q0 := i / r
      set off := i % r
      have hoff : off < r := Nat.mod_lt i (by omega)
      have hi_eq : q0 * r + off = i := by have := Nat.div_add_mod i r; rw [Nat.mul_comm]; exact this
      -- Helper: from wordPerm (slice b (q1 * r) (p' * r)) = 1, deduce wordPerm (slice b' q1 p') = 1!
      have hker_pull : ∀ q1, wordPerm n (by omega) (slice b (q1 * r) p) = 1 →
          wordPerm n (by omega) (slice b' q1 p') = 1 := by
        intro q1 hwp
        rw [hp'_eq, slice_mStream_mul r m0 m1 (by omega) flip a0 hinit s hs q1 p', hτ_flat] at hwp
        have h1 := congrArg (fun g => τ⁻¹ * g * τ) hwp
        simpa [mul_assoc] using h1
      -- Helper: from wordPerm (slice b' q1 p') = 1, deduce h * h < p'!
      have hp'_gt_h2 : ∀ q1, wordPerm n (by omega) (slice b' q1 p') = 1 → h * h < p' := by
        intro q1 hker'
        have hp'_ge_h : h ≤ p' := by
          by_contra hlt
          have hstep := wordPerm_step_lt (by omega : 2 ≤ n) (slice b' q1 p') 0 (by simp; omega)
          rw [hker'] at hstep
          have hv := congrArg Fin.val hstep; simp at hv; omega
        by_contra hle
        exact hno_stab (nextState flip s) hns q1 p' h (by omega) (le_refl _) hp'_ge_h (by omega)
          (fun j _ _ => by rw [hker']; rfl)
      -- Helper: given q1 with wordPerm (slice b' q1 p') = 1, and off0 < r with
      --   i <= q1 * r + off0 and (for all t < E1, b (q1*r + off0 + t) = b ((q1+p')*r + off0 + t))
      --   where E <= E1 + r (so E1 = E when sliding left, or E - (r - off) when sliding right),
      --   extract E' >= 1 and p' <= h * (E' + h) -> contradiction with ih!
      have hdescend : ∀ q1 E1,
          wordPerm n (by omega) (slice b' q1 p') = 1 →
          E ≤ E1 + r →
          (∀ t < E1, b (q1 * r + t) = b ((q1 + p') * r + t)) → False := by
        intro q1 E1 hker' hE_rel hbm
        have hp'_big := hp'_gt_h2 q1 hker'
        have hE_big : (r - 1) * h < E := by
          have h1 : (h * h + 1) * r ≤ p' * r := Nat.mul_le_mul_right r (by omega)
          have h2 : (h * h + 1) * r = h * (h * r) + r := by ring
          have h3 : h * (E + h) = h * E + h * h := by ring
          have h4 : h * ((r - 1) * h) + h * h = h * (h * r) := by
            have : (r - 1) * h + h = h * r := by
              calc (r - 1) * h + h = (r - 1 + 1) * h := by ring
                _ = r * h := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
                _ = h * r := by ring
            calc h * ((r - 1) * h) + h * h = h * ((r - 1) * h + h) := by ring
              _ = h * (h * r) := by rw [this]
          have h5 : h * ((r - 1) * h) < h * E := by omega
          exact Nat.lt_of_mul_lt_mul_left h5
        set E' := E1 / r
        have hE1_ge : 2 * r ≤ E1 := by
          have : 3 * r ≤ (r - 1) * h := by
            have h4 : (r - 1) * 4 ≤ (r - 1) * h := Nat.mul_le_mul_left (r - 1) (by omega)
            omega
          omega
        have hE'_ge1 : 1 ≤ E' := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < r)]; omega
        have hmatch' : ∀ t < E', b' (q1 + t) = b' (q1 + p' + t) := by
          intro t ht
          apply hh_inj
          apply List.ext_getElem
          · simp [hWord_length]
          · intro j hj1 _
            have hj : j < r := by simpa [hWord_length] using hj1
            simp only [hWord, List.getElem_map, List.getElem_range]
            rw [← mStream_step r m0 m1 (by omega) flip a0 hinit s hs (q1 + t) j hj,
                ← mStream_step r m0 m1 (by omega) flip a0 hinit s hs (q1 + p' + t) j hj]
            have hlt_E1 : t * r + j < E1 := by
              have h1 : (t + 1) * r ≤ E' * r := Nat.mul_le_mul_right r (by omega)
              have h2 : E' * r ≤ E1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le E1 r
              have h3 : (t + 1) * r = t * r + r := by ring
              omega
            have hm := hbm (t * r + j) hlt_E1
            rw [show q1 * r + (t * r + j) = (q1 + t) * r + j by ring,
                show (q1 + p') * r + (t * r + j) = (q1 + p' + t) * r + j by ring] at hm
            exact hm
        have hE1_ub : E1 < (E' + 1) * r := by
          have hdm : r * E' + E1 % r = E1 := Nat.div_add_mod E1 r
          have hlt := Nat.mod_lt E1 (by omega : 0 < r)
          have hEq : (E' + 1) * r = r * E' + r := by ring
          omega
        -- Check p' <= h * (E' + h)!
        have hp'_bound : p' ≤ h * (E' + h) := by
          have hE_ub : E + h ≤ E' * r + (2 * r + h) := by
            have h1 : (E' + 1) * r = E' * r + r := by ring
            omega
          have hmul_lt : p' * r ≤ h * (E' + h) * r := by
            have h2rh : 2 * r + h ≤ h * r := by
              have h4r : 4 * r ≤ h * r := Nat.mul_le_mul_right r (by omega)
              omega
            have h1 : h * (E + h) ≤ h * (E' * r + (2 * r + h)) := Nat.mul_le_mul_left h hE_ub
            have h2 : h * (E' * r + (2 * r + h)) ≤ h * (E' * r + h * r) :=
              Nat.mul_le_mul_left h (by omega)
            have h3 : h * (E' * r + h * r) = h * (E' + h) * r := by ring
            omega
          exact Nat.le_of_mul_le_mul_right hmul_lt (by omega : 0 < r)
        exact ih p' hp'_lt (nextState flip s) hns q1 E' hp'_pos hE'_ge1 hp'_bound hker' hmatch'
      -- Now align i = q0 * r + off to q0 * r or (q0 + 1) * r!
      -- Subcase A: prefix [q0 * r, i) matches [(q0 + p') * r, i + p) (true if off <= lp OR b' q0 = b' (q0 + p'))!
      by_cases hpref_match : ∀ j < off, b (q0 * r + j) = b ((q0 + p') * r + j)
      · have hslice_pref : slice b (q0 * r) off = slice b (q0 * r + p) off := by
          apply List.ext_getElem
          · simp
          · intro j hj1 _
            have hj : j < off := by simpa using hj1
            simp only [slice, List.getElem_map, List.getElem_range]
            rw [show q0 * r + p + j = (q0 + p') * r + j by rw [hp'_eq]; ring]
            exact hpref_match j hj
        have hwp_q0 : wordPerm n (by omega) (slice b (q0 * r) p) = 1 := by
          have hA : slice b (q0 * r) (off + p) = slice b (q0 * r) off ++ slice b i p := by
            rw [slice_add, hi_eq]
          have hB : slice b (q0 * r) (p + off) = slice b (q0 * r) p ++ slice b (q0 * r + p) off :=
            slice_add _ _ _ _
          rw [Nat.add_comm off p] at hA
          have hlist : slice b (q0 * r) off ++ slice b i p = slice b (q0 * r) p ++ slice b (q0 * r) off := by
            rw [← hA, hB, ← hslice_pref]
          have hperm := congrArg (wordPerm n (by omega)) hlist
          simp only [wordPerm_append, hker, mul_one] at hperm
          set P := wordPerm n (by omega) (slice b (q0 * r) off)
          calc wordPerm n (by omega) (slice b (q0 * r) p)
              = (wordPerm n (by omega) (slice b (q0 * r) p) * P) * P⁻¹ := by group
            _ = P * P⁻¹ := by rw [← hperm]
            _ = 1 := by group
        apply hdescend q0 (off + E) (hker_pull q0 hwp_q0) (by omega)
        intro t ht
        by_cases htoff : t < off
        · exact hpref_match t htoff
        · have hm := hmatch (t - off) (by omega)
          have h1 : i + (t - off) = q0 * r + t := by omega
          have h2 : i + p + (t - off) = (q0 + p') * r + t := by
            rw [hp'_eq]; calc i + p' * r + (t - off) = q0 * r + p' * r + t := by omega
              _ = (q0 + p') * r + t := by ring
          rw [h1, h2] at hm; exact hm
      · -- Subcase B: prefix does NOT match -> off > lp AND b' q0 != b' (q0 + p')!
        -- Prove suffix [i, (q0 + 1) * r) matches [i + p, (q0 + p' + 1) * r) (either r - off <= ls, OR mu bound forces r - off <= E)!
        have hne_b' : b' q0 ≠ b' (q0 + p') := by
          intro heq
          dsimp only [b'] at heq
          apply hpref_match
          intro j hj
          dsimp only [b]
          rw [mStream_step r m0 m1 (by omega) flip a0 hinit s hs q0 j (by omega),
              mStream_step r m0 m1 (by omega) flip a0 hinit s hs (q0 + p') j (by omega), heq]
        have hoff_gt_lp : lp < off := by
          by_contra hle
          apply hpref_match
          intro j hj
          dsimp only [b]
          rw [mStream_step r m0 m1 (by omega) flip a0 hinit s hs q0 j (by omega),
              mStream_step r m0 m1 (by omega) flip a0 hinit s hs (q0 + p') j (by omega)]
          cases h1 : b' q0 <;> cases h2 : b' (q0 + p') <;> dsimp only [b'] at h1 h2 <;> rw [h1, h2]
          · exact hlcp_bit j (by omega)
          · exact (hlcp_bit j (by omega)).symm
        have hsuf_match : ∀ j < r - off, b (i + j) = b (i + p + j) := by
          intro j hj
          by_cases hls_in : r - off ≤ ls
          · have h1 : i + j = q0 * r + (off + j) := by omega
            have h2 : i + p + j = (q0 + p') * r + (off + j) := by
              rw [hp'_eq]; calc i + p' * r + j = q0 * r + p' * r + (off + j) := by omega
                _ = (q0 + p') * r + (off + j) := by ring
            rw [h1, h2]; dsimp only [b]
            rw [mStream_step r m0 m1 (by omega) flip a0 hinit s hs q0 (off + j) (by omega),
                mStream_step r m0 m1 (by omega) flip a0 hinit s hs (q0 + p') (off + j) (by omega)]
            cases h3 : b' q0 <;> cases h4 : b' (q0 + p') <;> dsimp only [b'] at h3 h4 <;> rw [h3, h4]
            · exact hlcs_bit (off + j) (by omega) (by omega)
            · exact (hlcs_bit (off + j) (by omega) (by omega)).symm
          · -- Interior: if r - ls - off >= mu + 1, then since E >= mu + 1, hmatch contradicts checkMuInt!
            have hlt_mu : r - ls - off ≤ mu := by
              by_contra hge
              have hbad := checkMuGo_sound m0 m1 mu (r - ls - lp) lp 0 hmu off (by omega) (by omega)
              apply hbad
              intro t ht
              have hm := hmatch t (by omega)
              have h1 : i + t = q0 * r + (off + t) := by omega
              have h2 : i + p + t = (q0 + p') * r + (off + t) := by
                rw [hp'_eq]; calc i + p' * r + t = q0 * r + p' * r + (off + t) := by omega
                  _ = (q0 + p') * r + (off + t) := by ring
              rw [h1, h2] at hm; dsimp only [b] at hm
              rw [mStream_step r m0 m1 (by omega) flip a0 hinit s hs q0 (off + t) (by omega),
                  mStream_step r m0 m1 (by omega) flip a0 hinit s hs (q0 + p') (off + t) (by omega)] at hm
              cases h3 : b' q0 <;> cases h4 : b' (q0 + p')
              · exact absurd (h3.trans h4.symm) hne_b'
              · dsimp only [b'] at h3 h4; rw [h3, h4] at hm; simpa [hBit] using hm
              · dsimp only [b'] at h3 h4; rw [h3, h4] at hm; simpa [hBit] using hm.symm
              · exact absurd (h3.trans h4.symm) hne_b'
            -- So off + j < r - ls -> j < r - ls - off <= mu < E (use hmatch!), OR off + j >= r - ls (use hlcs_bit)!
            by_cases hjm : off + j < r - ls
            · exact hmatch j (by omega)
            · have h1 : i + j = q0 * r + (off + j) := by omega
              have h2 : i + p + j = (q0 + p') * r + (off + j) := by
                rw [hp'_eq]; calc i + p' * r + j = q0 * r + p' * r + (off + j) := by omega
                  _ = (q0 + p') * r + (off + j) := by ring
              rw [h1, h2]; dsimp only [b]
              rw [mStream_step r m0 m1 (by omega) flip a0 hinit s hs q0 (off + j) (by omega),
                  mStream_step r m0 m1 (by omega) flip a0 hinit s hs (q0 + p') (off + j) (by omega)]
              cases h3 : b' q0 <;> cases h4 : b' (q0 + p') <;> dsimp only [b'] at h3 h4 <;> rw [h3, h4]
              · exact hlcs_bit (off + j) (by omega) (by omega)
              · exact (hlcs_bit (off + j) (by omega) (by omega)).symm
        set delta := r - off
        have hi_slide : i + delta = (q0 + 1) * r := by
          calc i + delta = q0 * r + off + (r - off) := by rw [hi_eq]
            _ = q0 * r + r := by omega
            _ = (q0 + 1) * r := by ring
        have hslice_suf : slice b (i + p) delta = slice b i delta := by
          apply List.ext_getElem
          · simp
          · intro j hj1 _
            have hj : j < delta := by simpa using hj1
            simp only [slice, List.getElem_map, List.getElem_range]
            exact (hsuf_match j hj).symm
        have hwp_q1 : wordPerm n (by omega) (slice b ((q0 + 1) * r) p) = 1 := by
          have hA : slice b i (delta + p) = slice b i delta ++ slice b (i + delta) p := slice_add _ _ _ _
          have hB : slice b i (p + delta) = slice b i p ++ slice b (i + p) delta := slice_add _ _ _ _
          rw [Nat.add_comm delta p] at hA
          have hlist : slice b i delta ++ slice b ((q0 + 1) * r) p = slice b i p ++ slice b i delta := by
            rw [← hi_slide, ← hA, hB, hslice_suf]
          have hperm := congrArg (wordPerm n (by omega)) hlist
          simp only [wordPerm_append, hker, one_mul] at hperm
          exact mul_left_cancel hperm
        apply hdescend (q0 + 1) (E - delta) (hker_pull (q0 + 1) hwp_q1) (by omega)
        intro t ht
        have hm := hmatch (delta + t) (by omega)
        have h1 : i + (delta + t) = (q0 + 1) * r + t := by omega
        have h2 : i + p + (delta + t) = (q0 + 1 + p') * r + t := by
          rw [hp'_eq]; calc i + p' * r + (delta + t) = (i + delta) + p' * r + t := by omega
            _ = (q0 + 1) * r + p' * r + t := by rw [hi_slide]
            _ = (q0 + 1 + p') * r + t := by ring
        rw [h1, h2] at hm; exact hm
  -- Conclude using pansiot_pure_of_no_stab_and_no_ker on mStream r m0 m1 flip a0!
  have ha0_valid : flip = true ∨ a0 = a0 := Or.inr rfl
  refine ⟨pansiotWord n (by omega) (mStream r m0 m1 flip a0), ?_⟩
  apply pansiot_pure_of_no_stab_and_no_ker n (by omega) (mStream r m0 m1 flip a0)
  · exact hno_stab a0 ha0_valid
  · intro i p E hp1 hE1 hpe hker hmatch
    exact hno_ker p a0 ha0_valid i E hp1 hE1 hpe hker hmatch


/-! ### Section 4B: Explicit Morphism Verifications for 5 <= n <= 26 -/

private def m0_5 : ℕ := 3580734170
private def m1_5 : ℕ := 2914440630
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_5_0 : runWindow 5 32 m0_5 m1_5 3 128 10 0 3232 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_5 :
    ∃ x : ℕ → Fin 5, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 5 / (5 - 1) ∧ ((L : ℚ) / p = 5 / (5 - 1) → L = 5) := by
  refine convenient_morph_pure 5 32 m0_5 m1_5 3 2 1 3 29 29 128 156 6 10
    false false [4, 0, 2, 3, 1] [(0, 3232)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨by decide, win_5_0⟩

private def m0_6 : ℕ := 1486250
private def m1_6 : ℕ := 1759962
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_6_0 : runWindow 6 21 m0_6 m1_6 3 120 7 0 1470 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_6 :
    ∃ x : ℕ → Fin 6, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 6 / (6 - 1) ∧ ((L : ℚ) / p = 6 / (6 - 1) → L = 6) := by
  refine convenient_morph_pure 6 21 m0_6 m1_6 3 4 1 3 20 20 120 139 8 7
    false false [0, 3, 4, 5, 2, 1] [(0, 1470)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨by decide, win_6_0⟩

private def m0_7 : ℕ := 381070043
private def m1_7 : ℕ := 178969453
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_7_0 : runWindow 7 29 m0_7 m1_7 3 180 8 0 2726 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_7 :
    ∃ x : ℕ → Fin 7, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 7 / (7 - 1) ∧ ((L : ℚ) / p = 7 / (7 - 1) → L = 7) := by
  refine convenient_morph_pure 7 29 m0_7 m1_7 3 1 0 5 25 25 180 204 8 8
    false true [3, 5, 4, 2, 0, 6, 1] [(0, 2726)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨by decide, win_7_0⟩

private def m0_8 : ℕ := 225095002
private def m1_8 : ℕ := 191736666
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_8_0 : runWindow 8 28 m0_8 m1_8 2 189 8 0 1792 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_8 :
    ∃ x : ℕ → Fin 8, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 8 / (8 - 1) ∧ ((L : ℚ) / p = 8 / (8 - 1) → L = 8) := by
  refine convenient_morph_pure 8 28 m0_8 m1_8 2 9 1 6 21 21 189 209 9 8
    false false [6, 7, 3, 4, 1, 0, 5, 2] [(0, 1792)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨by decide, win_8_0⟩

private def m0_9 : ℕ := 23007508149
private def m1_9 : ℕ := 48768923349
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_9_0 : runWindow 9 36 m0_9 m1_9 3 312 8 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_9_1 : runWindow 9 36 m0_9 m1_9 3 312 8 3857 391 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_9 :
    ∃ x : ℕ → Fin 9, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 9 / (9 - 1) ∧ ((L : ℚ) / p = 9 / (9 - 1) → L = 9) := by
  refine convenient_morph_pure 9 36 m0_9 m1_9 3 5 0 16 32 32 312 343 11 8
    false true [1, 2, 3, 4, 0, 7, 5, 8, 6] [(0, 4200), (3857, 391)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, win_9_0⟩
  · exact ⟨by decide, win_9_1⟩

private def m0_10 : ℕ := 469608617307
private def m1_10 : ℕ := 460993508699
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_10_0 : runWindow 10 40 m0_10 m1_10 2 387 8 0 3640 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_10 :
    ∃ x : ℕ → Fin 10, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 10 / (10 - 1) ∧ ((L : ℚ) / p = 10 / (10 - 1) → L = 10) := by
  refine convenient_morph_pure 10 40 m0_10 m1_10 2 13 5 8 35 35 387 421 12 8
    false true [7, 4, 1, 0, 2, 5, 9, 8, 6, 3] [(0, 3640)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨by decide, win_10_0⟩

private def m0_11 : ℕ := 733058263734
private def m1_11 : ℕ := 733020534445
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_11_0 : runWindow 11 40 m0_11 m1_11 3 350 9 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_11_1 : runWindow 11 40 m0_11 m1_11 3 350 9 3825 1375 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_11 :
    ∃ x : ℕ → Fin 11, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 11 / (11 - 1) ∧ ((L : ℚ) / p = 11 / (11 - 1) → L = 11) := by
  refine convenient_morph_pure 11 40 m0_11 m1_11 3 0 13 6 26 26 350 375 11 9
    false false [9, 2, 1, 8, 6, 3, 7, 4, 10, 5, 0] [(0, 4200), (3825, 1375)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, win_11_0⟩
  · exact ⟨by decide, win_11_1⟩

private def m0_12 : ℕ := 11917907908314
private def m1_12 : ℕ := 15078249051818
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_12_0 : runWindow 12 44 m0_12 m1_12 3 440 9 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_12_1 : runWindow 12 44 m0_12 m1_12 3 440 9 3731 2561 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_12 :
    ∃ x : ℕ → Fin 12, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 12 / (12 - 1) ∧ ((L : ℚ) / p = 12 / (12 - 1) → L = 12) := by
  refine convenient_morph_pure 12 44 m0_12 m1_12 3 4 1 6 30 30 440 469 12 9
    false false [10, 3, 9, 4, 1, 0, 7, 6, 11, 8, 5, 2] [(0, 4200), (3731, 2561)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, win_12_0⟩
  · exact ⟨by decide, win_12_1⟩

private def m0_13 : ℕ := 480947599666517
private def m1_13 : ℕ := 762353831730005
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_13_0 : runWindow 13 50 m0_13 m1_13 3 456 7 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_13_1 : runWindow 13 50 m0_13 m1_13 3 456 7 3718 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_13_2 : runWindow 13 50 m0_13 m1_13 3 456 7 7436 564 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_13 :
    ∃ x : ℕ → Fin 13, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 13 / (13 - 1) ∧ ((L : ℚ) / p = 13 / (13 - 1) → L = 13) := by
  refine convenient_morph_pure 13 50 m0_13 m1_13 3 9 0 10 27 27 456 482 11 7
    false true [1, 3, 5, 7, 2, 11, 8, 6, 0, 10, 9, 4, 12] [(0, 4200), (3718, 4200), (7436, 564)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, win_13_0⟩
  · exact ⟨by decide, win_13_1⟩
  · exact ⟨by decide, win_13_2⟩

private def m0_14 : ℕ := 1879438407675227
private def m1_14 : ℕ := 1597980613979483
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_14_0 : runWindow 14 52 m0_14 m1_14 2 429 7 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_14_1 : runWindow 14 52 m0_14 m1_14 2 429 7 3751 2125 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_14 :
    ∃ x : ℕ → Fin 14, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 14 / (14 - 1) ∧ ((L : ℚ) / p = 14 / (14 - 1) → L = 14) := by
  refine convenient_morph_pure 14 52 m0_14 m1_14 2 20 2 12 21 21 429 449 10 7
    false true [6, 13, 10, 7, 5, 2, 0, 11, 4, 1, 8, 3, 12, 9] [(0, 4200), (3751, 2125)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, win_14_0⟩
  · exact ⟨by decide, win_14_1⟩

private def m0_15 : ℕ := 51429498929657526
private def m1_15 : ℕ := 48086981436421845
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_15_0 : runWindow 15 56 m0_15 m1_15 3 518 10 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_15_1 : runWindow 15 56 m0_15 m1_15 3 518 10 3659 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_15_2 : runWindow 15 56 m0_15 m1_15 3 518 10 7318 2650 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_15 :
    ∃ x : ℕ → Fin 15, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 15 / (15 - 1) ∧ ((L : ℚ) / p = 15 / (15 - 1) → L = 15) := by
  refine convenient_morph_pure 15 56 m0_15 m1_15 3 0 3 12 24 24 518 541 11 10
    false false [2, 10, 4, 14, 7, 1, 13, 9, 5, 3, 0, 12, 11, 8, 6] [(0, 4200), (3659, 4200), (7318, 2650)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, win_15_0⟩
  · exact ⟨by decide, win_15_1⟩
  · exact ⟨by decide, win_15_2⟩

private def m0_16 : ℕ := 768617268441954005
private def m1_16 : ℕ := 768617274884339414
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_16_0 : runWindow 16 60 m0_16 m1_16 3 630 13 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_16_1 : runWindow 16 60 m0_16 m1_16 3 630 13 3543 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_16_2 : runWindow 16 60 m0_16 m1_16 3 630 13 7086 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_16_3 : runWindow 16 60 m0_16 m1_16 3 630 13 10629 831 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_16 :
    ∃ x : ℕ → Fin 16, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 16 / (16 - 1) ∧ ((L : ℚ) / p = 16 / (16 - 1) → L = 16) := by
  refine convenient_morph_pure 16 60 m0_16 m1_16 3 0 26 14 28 28 630 657 12 13
    true false [13, 10, 5, 3, 0, 11, 7, 6, 15, 14, 9, 8, 2, 12, 4, 1] [(0, 4200), (3543, 4200), (7086, 4200), (10629, 831)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    ⟨rfl, rfl⟩ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_16_0⟩
  · exact ⟨by decide, win_16_1⟩
  · exact ⟨by decide, win_16_2⟩
  · exact ⟨by decide, win_16_3⟩

private def m0_17 : ℕ := 13093852345139025237
private def m1_17 : ℕ := 7905747355548079445
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_17_0 : runWindow 17 64 m0_17 m1_17 2 720 10 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_17_1 : runWindow 17 64 m0_17 m1_17 2 720 10 3451 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_17_2 : runWindow 17 64 m0_17 m1_17 2 720 10 6902 2058 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_17 :
    ∃ x : ℕ → Fin 17, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 17 / (17 - 1) ∧ ((L : ℚ) / p = 17 / (17 - 1) → L = 17) := by
  refine convenient_morph_pure 17 64 m0_17 m1_17 2 25 0 12 30 30 720 749 13 10
    false true [4, 14, 13, 6, 2, 1, 15, 10, 5, 16, 11, 8, 7, 3, 0, 12, 9] [(0, 4200), (3451, 4200), (6902, 2058)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, win_17_0⟩
  · exact ⟨by decide, win_17_1⟩
  · exact ⟨by decide, win_17_2⟩

private def m0_18 : ℕ := 196819501383175335253
private def m1_18 : ℕ := 196765458187647544662
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_18_0 : runWindow 18 68 m0_18 m1_18 3 850 13 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_18_1 : runWindow 18 68 m0_18 m1_18 3 850 13 3317 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_18_2 : runWindow 18 68 m0_18 m1_18 3 850 13 6634 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_18_3 : runWindow 18 68 m0_18 m1_18 3 850 13 9951 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_18_4 : runWindow 18 68 m0_18 m1_18 3 850 13 13268 1488 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_18 :
    ∃ x : ℕ → Fin 18, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 18 / (18 - 1) ∧ ((L : ℚ) / p = 18 / (18 - 1) → L = 18) := by
  refine convenient_morph_pure 18 68 m0_18 m1_18 3 0 11 33 31 34 850 883 14 13
    true false [16, 8, 5, 17, 13, 11, 10, 2, 14, 9, 7, 4, 0, 15, 12, 6, 3, 1] [(0, 4200), (3317, 4200), (6634, 4200), (9951, 4200), (13268, 1488)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    ⟨rfl, rfl⟩ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_18_0⟩
  · exact ⟨by decide, win_18_1⟩
  · exact ⟨by decide, win_18_2⟩
  · exact ⟨by decide, win_18_3⟩
  · exact ⟨by decide, win_18_4⟩

private def m0_19 : ℕ := 3351951890864705721685
private def m1_19 : ℕ := 2023788991565064918357
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_19_0 : runWindow 19 72 m0_19 m1_19 2 882 11 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_19_1 : runWindow 19 72 m0_19 m1_19 2 882 11 3287 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_19_2 : runWindow 19 72 m0_19 m1_19 2 882 11 6574 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_19_3 : runWindow 19 72 m0_19 m1_19 2 882 11 9861 1443 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_19 :
    ∃ x : ℕ → Fin 19, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 19 / (19 - 1) ∧ ((L : ℚ) / p = 19 / (19 - 1) → L = 19) := by
  refine convenient_morph_pure 19 72 m0_19 m1_19 2 29 0 14 32 32 882 913 14 11
    false true [6, 18, 13, 10, 9, 7, 2, 1, 17, 12, 4, 16, 15, 8, 5, 3, 0, 14, 11] [(0, 4200), (3287, 4200), (6574, 4200), (9861, 1443)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_19_0⟩
  · exact ⟨by decide, win_19_1⟩
  · exact ⟨by decide, win_19_2⟩
  · exact ⟨by decide, win_19_3⟩

private def m0_20 : ℕ := 50593469095496788563285
private def m1_20 : ℕ := 31704021178468256798037
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_20_0 : runWindow 20 76 m0_20 m1_20 2 855 11 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_20_1 : runWindow 20 76 m0_20 m1_20 2 855 11 3319 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_20_2 : runWindow 20 76 m0_20 m1_20 2 855 11 6638 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_20_3 : runWindow 20 76 m0_20 m1_20 2 855 11 9957 2507 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_20 :
    ∃ x : ℕ → Fin 20, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 20 / (20 - 1) ∧ ((L : ℚ) / p = 20 / (20 - 1) → L = 20) := by
  refine convenient_morph_pure 20 76 m0_20 m1_20 2 34 0 18 27 27 855 881 13 11
    false true [14, 6, 3, 18, 15, 13, 8, 0, 19, 12, 11, 5, 2, 16, 10, 9, 7, 4, 1, 17] [(0, 4200), (3319, 4200), (6638, 4200), (9957, 2507)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_20_0⟩
  · exact ⟨by decide, win_20_1⟩
  · exact ⟨by decide, win_20_2⟩
  · exact ⟨by decide, win_20_3⟩

private def m0_21 : ℕ := 13701166314582865303917909
private def m1_21 : ℕ := 8260993497017145577788757
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_21_0 : runWindow 21 84 m0_21 m1_21 2 1260 11 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_21_1 : runWindow 21 84 m0_21 m1_21 2 1260 11 2897 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_21_2 : runWindow 21 84 m0_21 m1_21 2 1260 11 5794 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_21_3 : runWindow 21 84 m0_21 m1_21 2 1260 11 8691 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_21_4 : runWindow 21 84 m0_21 m1_21 2 1260 11 11588 3868 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_21 :
    ∃ x : ℕ → Fin 21, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 21 / (21 - 1) ∧ ((L : ℚ) / p = 21 / (21 - 1) → L = 21) := by
  refine convenient_morph_pure 21 84 m0_21 m1_21 2 37 0 16 44 44 1260 1303 17 11
    false true [18, 1, 3, 7, 11, 10, 6, 5, 9, 13, 15, 16, 17, 14, 12, 8, 4, 2, 20, 19, 0] [(0, 4200), (2897, 4200), (5794, 4200), (8691, 4200), (11588, 3868)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_21_0⟩
  · exact ⟨by decide, win_21_1⟩
  · exact ⟨by decide, win_21_2⟩
  · exact ⟨by decide, win_21_3⟩
  · exact ⟨by decide, win_21_4⟩

private def m0_22 : ℕ := 12952775321090189467931989
private def m1_22 : ℕ := 8117073195554002009675093
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_22_0 : runWindow 22 84 m0_22 m1_22 2 1134 14 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_22_1 : runWindow 22 84 m0_22 m1_22 2 1134 14 3033 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_22_2 : runWindow 22 84 m0_22 m1_22 2 1134 14 6066 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_22_3 : runWindow 22 84 m0_22 m1_22 2 1134 14 9099 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_22_4 : runWindow 22 84 m0_22 m1_22 2 1134 14 12132 3156 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_22 :
    ∃ x : ℕ → Fin 22, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 22 / (22 - 1) ∧ ((L : ℚ) / p = 22 / (22 - 1) → L = 22) := by
  refine convenient_morph_pure 22 84 m0_22 m1_22 2 38 0 20 34 34 1134 1167 15 14
    false true [16, 8, 7, 3, 20, 17, 15, 10, 2, 18, 12, 11, 6, 5, 0, 21, 14, 13, 9, 4, 1, 19] [(0, 4200), (3033, 4200), (6066, 4200), (9099, 4200), (12132, 3156)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_22_0⟩
  · exact ⟨by decide, win_22_1⟩
  · exact ⟨by decide, win_22_2⟩
  · exact ⟨by decide, win_22_3⟩
  · exact ⟨by decide, win_22_4⟩

private def m0_23 : ℕ := 219679080840070412320986453
private def m1_23 : ℕ := 132636432780570168556606805
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_23_0 : runWindow 23 88 m0_23 m1_23 2 1518 14 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_23_1 : runWindow 23 88 m0_23 m1_23 2 1518 14 2635 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_23_2 : runWindow 23 88 m0_23 m1_23 2 1518 14 5270 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_23_3 : runWindow 23 88 m0_23 m1_23 2 1518 14 7905 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_23_4 : runWindow 23 88 m0_23 m1_23 2 1518 14 10540 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_23_5 : runWindow 23 88 m0_23 m1_23 2 1518 14 13175 3897 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_23 :
    ∃ x : ℕ → Fin 23, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 23 / (23 - 1) ∧ ((L : ℚ) / p = 23 / (23 - 1) → L = 23) := by
  refine convenient_morph_pure 23 88 m0_23 m1_23 2 37 0 18 48 48 1518 1565 19 14
    false true [10, 2, 1, 21, 16, 8, 7, 3, 22, 17, 14, 13, 9, 4, 20, 19, 12, 11, 6, 5, 0, 18, 15] [(0, 4200), (2635, 4200), (5270, 4200), (7905, 4200), (10540, 4200), (13175, 3897)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_23_0⟩
  · exact ⟨by decide, win_23_1⟩
  · exact ⟨by decide, win_23_2⟩
  · exact ⟨by decide, win_23_3⟩
  · exact ⟨by decide, win_23_4⟩
  · exact ⟨by decide, win_23_5⟩

private def m0_24 : ℕ := 3315738031060215187180442965
private def m1_24 : ℕ := 2077798065561824401259058517
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_24_0 : runWindow 24 92 m0_24 m1_24 2 1219 11 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_24_1 : runWindow 24 92 m0_24 m1_24 2 1219 11 2951 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_24_2 : runWindow 24 92 m0_24 m1_24 2 1219 11 5902 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_24_3 : runWindow 24 92 m0_24 m1_24 2 1219 11 8853 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_24_4 : runWindow 24 92 m0_24 m1_24 2 1219 11 11804 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_24_5 : runWindow 24 92 m0_24 m1_24 2 1219 11 14755 3461 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_24 :
    ∃ x : ℕ → Fin 24, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 24 / (24 - 1) ∧ ((L : ℚ) / p = 24 / (24 - 1) → L = 24) := by
  refine convenient_morph_pure 24 92 m0_24 m1_24 2 42 0 22 31 31 1219 1249 15 11
    false true [18, 10, 2, 20, 14, 11, 9, 6, 5, 0, 23, 16, 15, 13, 8, 7, 3, 22, 19, 17, 12, 4, 1, 21] [(0, 4200), (2951, 4200), (5902, 4200), (8853, 4200), (11804, 4200), (14755, 3461)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_24_0⟩
  · exact ⟨by decide, win_24_1⟩
  · exact ⟨by decide, win_24_2⟩
  · exact ⟨by decide, win_24_3⟩
  · exact ⟨by decide, win_24_4⟩
  · exact ⟨by decide, win_24_5⟩

private def m0_25 : ℕ := 33866042061992916568587457877
private def m1_25 : ℕ := 56148964466230236089259742549
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_25_0 : runWindow 25 96 m0_25 m1_25 2 1464 13 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_25_1 : runWindow 25 96 m0_25 m1_25 2 1464 13 2699 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_25_2 : runWindow 25 96 m0_25 m1_25 2 1464 13 5398 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_25_3 : runWindow 25 96 m0_25 m1_25 2 1464 13 8097 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_25_4 : runWindow 25 96 m0_25 m1_25 2 1464 13 10796 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_25_5 : runWindow 25 96 m0_25 m1_25 2 1464 13 13495 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_25_6 : runWindow 25 96 m0_25 m1_25 2 1464 13 16194 3774 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_25 :
    ∃ x : ℕ → Fin 25, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 25 / (25 - 1) ∧ ((L : ℚ) / p = 25 / (25 - 1) → L = 25) := by
  refine convenient_morph_pure 25 96 m0_25 m1_25 2 41 0 20 38 38 1464 1501 17 13
    false true [18, 12, 11, 6, 3, 1, 22, 21, 14, 13, 9, 5, 2, 20, 17, 15, 10, 7, 4, 24, 19, 16, 8, 0, 23] [(0, 4200), (2699, 4200), (5398, 4200), (8097, 4200), (10796, 4200), (13495, 4200), (16194, 3774)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_25_0⟩
  · exact ⟨by decide, win_25_1⟩
  · exact ⟨by decide, win_25_2⟩
  · exact ⟨by decide, win_25_3⟩
  · exact ⟨by decide, win_25_4⟩
  · exact ⟨by decide, win_25_5⟩
  · exact ⟨by decide, win_25_6⟩

private def m0_26 : ℕ := 860191473155378384168484689237
private def m1_26 : ℕ := 543278827820687727770186634581
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_26_0 : runWindow 26 100 m0_26 m1_26 2 1375 15 0 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_26_1 : runWindow 26 100 m0_26 m1_26 2 1375 15 2795 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_26_2 : runWindow 26 100 m0_26 m1_26 2 1375 15 5590 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_26_3 : runWindow 26 100 m0_26 m1_26 2 1375 15 8385 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_26_4 : runWindow 26 100 m0_26 m1_26 2 1375 15 11180 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_26_5 : runWindow 26 100 m0_26 m1_26 2 1375 15 13975 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_26_6 : runWindow 26 100 m0_26 m1_26 2 1375 15 16770 4200 = true := by rfl
set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private theorem win_26_7 : runWindow 26 100 m0_26 m1_26 2 1375 15 19565 1935 = true := by rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem pure_dejean_26 :
    ∃ x : ℕ → Fin 26, ∀ i L p : ℕ, 1 ≤ L → OMA.S_pure_dejean_words_all.HasPeriod x i L p →
      (L : ℚ) / p ≤ 26 / (26 - 1) ∧ ((L : ℚ) / p = 26 / (26 - 1) → L = 26) := by
  refine convenient_morph_pure 26 100 m0_26 m1_26 2 46 0 24 31 31 1375 1405 16 15
    false true [20, 15, 12, 11, 6, 5, 0, 25, 18, 17, 10, 2, 22, 16, 8, 7, 3, 24, 21, 19, 14, 13, 9, 4, 1, 23] [(0, 4200), (2795, 4200), (5590, 4200), (8385, 4200), (11180, 4200), (13975, 4200), (16770, 4200), (19565, 1935)]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
    rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, win_26_0⟩
  · exact ⟨by decide, win_26_1⟩
  · exact ⟨by decide, win_26_2⟩
  · exact ⟨by decide, win_26_3⟩
  · exact ⟨by decide, win_26_4⟩
  · exact ⟨by decide, win_26_5⟩
  · exact ⟨by decide, win_26_6⟩
  · exact ⟨by decide, win_26_7⟩

end SmallMorphs

end PureDejean

theorem OMA.solution : type_of% @OMA.S_pure_dejean_words_all.main := by
  intro n hn
  by_cases h33 : 33 ≤ n
  · exact PureDejean.pure_dejean_ge_33 n h33
  · by_cases h27 : 27 ≤ n
    · exact PureDejean.pure_dejean_27_32 n h27 (by omega)
    · have hlt : n < 27 := by omega
      interval_cases n
      · simpa using PureDejean.pure_dejean_5
      · simpa using PureDejean.pure_dejean_6
      · simpa using PureDejean.pure_dejean_7
      · simpa using PureDejean.pure_dejean_8
      · simpa using PureDejean.pure_dejean_9
      · simpa using PureDejean.pure_dejean_10
      · simpa using PureDejean.pure_dejean_11
      · simpa using PureDejean.pure_dejean_12
      · simpa using PureDejean.pure_dejean_13
      · simpa using PureDejean.pure_dejean_14
      · simpa using PureDejean.pure_dejean_15
      · simpa using PureDejean.pure_dejean_16
      · simpa using PureDejean.pure_dejean_17
      · simpa using PureDejean.pure_dejean_18
      · simpa using PureDejean.pure_dejean_19
      · simpa using PureDejean.pure_dejean_20
      · simpa using PureDejean.pure_dejean_21
      · simpa using PureDejean.pure_dejean_22
      · simpa using PureDejean.pure_dejean_23
      · simpa using PureDejean.pure_dejean_24
      · simpa using PureDejean.pure_dejean_25
      · simpa using PureDejean.pure_dejean_26
