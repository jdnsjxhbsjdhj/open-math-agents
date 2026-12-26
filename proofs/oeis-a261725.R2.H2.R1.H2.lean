import OMAReductions.R_oeis_a261725_R2_H2_R1

namespace OMA_A261725_H2

open OMA.S_oeis_a261725

private def maskA : Nat := 0x10000140000001f0080704021150281541f8005f0084704061150681541fe3fdf70fc7743e1751e83fffffffffffffffffffffffffff

private def p256 : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000
private def p512 : Nat := p256 * p256
private def p768 : Nat := p512 * p256

private theorem p256_eq : p256 = 2 ^ 256 := by
  have h128 : (2 ^ 128 : Nat) = 0x100000000000000000000000000000000 := by rfl
  have h : 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := by
    rw [← Nat.pow_add]
  rw [h, h128]; rfl

private theorem p512_eq : p512 = 2 ^ 512 := by
  have h : 2 ^ 512 = 2 ^ 256 * 2 ^ 256 := by
    rw [← Nat.pow_add]
  rw [h, ← p256_eq]; rfl

private theorem p768_eq : p768 = 2 ^ 768 := by
  have h : 2 ^ 768 = 2 ^ 512 * 2 ^ 256 := by
    rw [← Nat.pow_add]
  rw [h, ← p512_eq, ← p256_eq]; rfl

private def pow2 (k : Nat) : Nat :=
  if k < 256 then Nat.pow 2 k
  else if k < 512 then p256 * Nat.pow 2 (k - 256)
  else if k < 768 then p512 * Nat.pow 2 (k - 512)
  else if k < 1024 then p768 * Nat.pow 2 (k - 768)
  else Nat.pow 2 k

private theorem pow2_eq (k : Nat) : pow2 k = 2 ^ k := by
  unfold pow2
  split_ifs with h1 h2 h3 h4
  · rfl
  · change p256 * 2 ^ (k - 256) = 2 ^ k
    rw [p256_eq]
    have h := (Nat.pow_add 2 256 (k - 256)).symm
    exact h.trans (congrArg (2 ^ ·) (by omega))
  · change p512 * 2 ^ (k - 512) = 2 ^ k
    rw [p512_eq]
    have h := (Nat.pow_add 2 512 (k - 512)).symm
    exact h.trans (congrArg (2 ^ ·) (by omega))
  · change p768 * 2 ^ (k - 768) = 2 ^ k
    rw [p768_eq]
    have h := (Nat.pow_add 2 768 (k - 768)).symm
    exact h.trans (congrArg (2 ^ ·) (by omega))
  · rfl

private def p109 : Nat := pow2 109
private def fullCov : Nat := p109 - 1

private def hasBit (m k : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div m (pow2 k)) 2) 1

private theorem hasBit_eq_testBit (m k : Nat) : hasBit m k = m.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold hasBit
  rw [pow2_eq]
  change ((m / 2 ^ k) % 2).beq 1 = decide ((m / 2 ^ k) % 2 = 1)
  cases h : ((m / 2 ^ k) % 2) with
  | zero => rfl
  | succ n =>
    have hlt : n + 1 < 2 := by rw [← h]; exact Nat.mod_lt _ (by decide : 0 < 2)
    have hn : n = 0 := by omega
    subst hn; rfl

private theorem hasBit_zero (k : Nat) : hasBit 0 k = false := by
  rw [hasBit_eq_testBit, Nat.zero_testBit]

private theorem hasBit_add_pow2_of_false {m k j : Nat} (hm : hasBit m k = false) :
    hasBit (m + 2 ^ k) j = (hasBit m j || decide (j = k)) := by
  have hmk : (m / 2 ^ k) % 2 = 0 := by
    unfold hasBit at hm
    rw [pow2_eq] at hm
    have hne : (m / 2 ^ k) % 2 ≠ 1 := by
      intro heq
      change ((m / 2 ^ k) % 2).beq 1 = false at hm
      simp [heq] at hm
    have hlt := Nat.mod_lt (m / 2 ^ k) (by decide : 0 < 2)
    omega
  unfold hasBit
  rw [pow2_eq]
  change (((m + 2 ^ k) / 2 ^ j) % 2).beq 1 = ((((m / 2 ^ j) % 2).beq 1) || decide (j = k))
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hne : j ≠ k := ne_of_lt hjk
    have hd : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]
      congr 1; omega
    have hpos : 0 < 2 ^ j := by positivity
    have hdiv : (m + 2 ^ k) / 2 ^ j = m / 2 ^ j + 2 * 2 ^ (k - j - 1) := by
      rw [hd, Nat.add_mul_div_left _ _ hpos]
    have hmod : ((m + 2 ^ k) / 2 ^ j) % 2 = (m / 2 ^ j) % 2 := by
      rw [hdiv, Nat.add_mul_mod_self_left]
    simp [hmod, hne]
  · have hpos : 0 < 2 ^ j := by positivity
    have hdiv : (m + 2 ^ j) / 2 ^ j = m / 2 ^ j + 1 := Nat.add_div_right _ hpos
    have hmod : ((m + 2 ^ j) / 2 ^ j) % 2 = 1 := by
      rw [hdiv, Nat.add_mod, hmk]
    rw [hmod]; simp
  · have hne : j ≠ k := ne_of_gt hkj
    have hq_even : 2 ∣ m / 2 ^ k := by omega
    rcases hq_even with ⟨q, hq⟩
    set r := m % 2 ^ k with hr_def
    have hrem : r < 2 ^ k := Nat.mod_lt _ (by positivity)
    have hsplit : m = 2 ^ (k + 1) * q + r := by
      have hdm : 2 ^ k * (m / 2 ^ k) + r = m := Nat.div_add_mod m (2 ^ k)
      rw [hq] at hdm
      rw [← hdm, Nat.pow_succ]; ring
    have h1 : m + 2 ^ k = 2 ^ (k + 1) * q + (2 ^ k + r) := by
      rw [hsplit]; ring
    have hlt1 : 2 ^ k + r < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    have hlt2 : r < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    have hpos_k1 : 0 < 2 ^ (k + 1) := by positivity
    have hdiv_eq : (m + 2 ^ k) / 2 ^ (k + 1) = m / 2 ^ (k + 1) := by
      rw [h1, hsplit, Nat.mul_add_div hpos_k1, Nat.mul_add_div hpos_k1,
          Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    have h2 : 2 ^ j = 2 ^ (k + 1) * 2 ^ (j - k - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv_j : (m + 2 ^ k) / 2 ^ j = m / 2 ^ j := by
      rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]
    simp [hdiv_j, hne]

private theorem hasBit_fullCov_of_mod_eq {vis r : Nat}
    (hmod : vis % p109 = fullCov) (hr : r < 109) : hasBit vis r = true := by
  rw [hasBit_eq_testBit]
  have hp : p109 = 2 ^ 109 := by unfold p109; rw [pow2_eq]
  have hf : fullCov = 2 ^ 109 - 1 := by unfold fullCov; rw [hp]
  rw [hp] at hmod; rw [hf] at hmod
  have htb : (vis % 2 ^ 109).testBit r = vis.testBit r := by
    rw [Nat.testBit_mod_two_pow]
    simp [hr]
  rw [← htb, hmod, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hr

private def tryNext (vis cur : Nat) : Nat :=
  let d0 := cur % 10
  let d1 := (cur / 10) % 10
  let d2 := (cur / 100) % 10
  if 0 < d2 && !hasBit vis (cur - 100) then cur - 100
  else if 0 < d1 && !hasBit vis (cur - 10) then cur - 10
  else if 0 < d0 && !hasBit vis (cur - 1) then cur - 1
  else if d0 < 9 && !hasBit vis (cur + 1) then cur + 1
  else if d1 < 9 && !hasBit vis (cur + 10) then cur + 10
  else if d2 < 9 && !hasBit vis (cur + 100) then cur + 100
  else 1000

private def checkChildBit (m x cur : Nat) : Bool :=
  let d2 := (cur / 100) % 10
  let d1 := (cur / 10) % 10
  let d0 := cur % 10
  let isChild :=
    if 0 < d2 then cur - 100 == x
    else if 0 < d1 then cur - 10 == x
    else if 0 < d0 then cur - 1 == x
    else false
  !isChild || hasBit m cur

private def step1 (m x : Nat) (s : Nat × Nat) : Option (Nat × Nat) :=
  let cur := s.1
  let vis := s.2
  if cur < 1000 && !hasBit vis cur then
    if checkChildBit m x cur then
      let vis' := vis + pow2 cur
      let nxt := tryNext vis' cur
      if nxt < 1000 then some (nxt, vis') else none
    else none
  else none

private def stepN (m x : Nat) : Nat → Option (Nat × Nat) → Option (Nat × Nat)
  | 0, s => s
  | n + 1, some s => stepN m x n (step1 m x s)
  | _ + 1, none => none

private def eqSt (a : Option (Nat × Nat)) (c v : Nat) : Bool :=
  match a with
  | none => false
  | some s => Nat.beq s.1 c && Nat.beq s.2 v

private theorem eqSt_sound {a : Option (Nat × Nat)} {c v : Nat}
    (h : eqSt a c v = true) : a = some (c, v) := by
  cases a with
  | none => simp [eqSt] at h
  | some s =>
    rcases s with ⟨c', v'⟩
    simp only [eqSt, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

private def finish (s : Nat × Nat) : Bool :=
  s.1 < 1000 && !hasBit s.2 s.1 && Nat.beq ((s.2 + pow2 s.1) % p109) fullCov

private theorem adj_sub {cur p k : Nat} (hp : p = 10 ^ k) (hdig : 0 < (cur / p) % 10) :
    Adj cur (cur - p) := by
  have hp_pos : 0 < p := by subst hp; positivity
  have hle : p ≤ cur := by
    by_contra hlt
    push Not at hlt
    have : cur / p = 0 := Nat.div_eq_of_lt hlt
    omega
  refine ⟨k, Or.inr ⟨by rw [← hp]; omega, ?_⟩⟩
  rw [← hp]
  have hsplit : cur = (cur - p) + p := by omega
  have hdiv : ((cur - p) + p) / p = (cur - p) / p + 1 := Nat.add_div_right _ hp_pos
  rw [← hsplit] at hdiv
  omega

private theorem adj_add {cur p k : Nat} (hp : p = 10 ^ k) (hdig : (cur / p) % 10 < 9) :
    Adj cur (cur + p) := by
  refine ⟨k, Or.inl ⟨by rw [← hp], ?_⟩⟩
  rw [← hp]; omega

private theorem adj_eq_cases {cur y : Nat} (hcur : cur < 1000) (hy : y < 1000) (hadj : Adj cur y) :
    (0 < (cur / 100) % 10 ∧ y = cur - 100) ∨
    (0 < (cur / 10) % 10 ∧ y = cur - 10) ∨
    (0 < cur % 10 ∧ y = cur - 1) ∨
    (cur % 10 < 9 ∧ y = cur + 1) ∨
    ((cur / 10) % 10 < 9 ∧ y = cur + 10) ∨
    ((cur / 100) % 10 < 9 ∧ y = cur + 100) := by
  rcases hadj with ⟨k, ⟨heq, hne⟩ | ⟨heq, hne⟩⟩
  · have hk : k < 3 := by
      by_contra hge
      have h1000 : 1000 ≤ 10 ^ k := by
        calc 1000 = 10 ^ 3 := by norm_num
        _ ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases k
    · right; right; right; left; simp at heq hne; omega
    · right; right; right; right; left; simp at heq hne; omega
    · right; right; right; right; right; simp at heq hne; omega
  · have hk : k < 3 := by
      by_contra hge
      have h1000 : 1000 ≤ 10 ^ k := by
        calc 1000 = 10 ^ 3 := by norm_num
        _ ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases k
    · right; right; left; simp at heq hne; omega
    · right; left; simp at heq hne; omega
    · left; simp at heq hne; omega

private theorem tryNext_spec {vis cur : Nat} (hcur : cur < 1000)
    (hnxt : tryNext vis cur < 1000) :
    hasBit vis (tryNext vis cur) = false ∧
    Adj cur (tryNext vis cur) ∧
    ∀ y, Adj cur y → hasBit vis y = false → tryNext vis cur ≤ y := by
  unfold tryNext at hnxt ⊢
  dsimp only at hnxt ⊢
  split_ifs at hnxt ⊢ with h1 h2 h3 h4 h5 h6
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    refine ⟨h1.2, adj_sub (k := 2) (by norm_num) h1.1, fun y hy hny => ?_⟩
    by_cases hyb : y < 1000
    · rcases adj_eq_cases hcur hyb hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
    refine ⟨h2.2, adj_sub (k := 1) (by norm_num) h2.1, fun y hy hny => ?_⟩
    by_cases hyb : y < 1000
    · rcases adj_eq_cases hcur hyb hy with ⟨hd, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have : hasBit vis (cur - 100) = true := by
          cases hb : hasBit vis (cur - 100) with
          | true => rfl
          | false => exact False.elim (h1 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      all_goals omega
    · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h3
    refine ⟨h3.2, adj_sub (k := 0) (by norm_num) (by simpa using h3.1), fun y hy hny => ?_⟩
    by_cases hyb : y < 1000
    · rcases adj_eq_cases hcur hyb hy with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have : hasBit vis (cur - 100) = true := by
          cases hb : hasBit vis (cur - 100) with
          | true => rfl
          | false => exact False.elim (h1 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur - 10) = true := by
          cases hb : hasBit vis (cur - 10) with
          | true => rfl
          | false => exact False.elim (h2 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      all_goals omega
    · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h4
    refine ⟨h4.2, adj_add (k := 0) (by norm_num) (by simpa using h4.1), fun y hy hny => ?_⟩
    by_cases hyb : y < 1000
    · rcases adj_eq_cases hcur hyb hy with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have : hasBit vis (cur - 100) = true := by
          cases hb : hasBit vis (cur - 100) with
          | true => rfl
          | false => exact False.elim (h1 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur - 10) = true := by
          cases hb : hasBit vis (cur - 10) with
          | true => rfl
          | false => exact False.elim (h2 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur - 1) = true := by
          cases hb : hasBit vis (cur - 1) with
          | true => rfl
          | false => exact False.elim (h3 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      all_goals omega
    · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h5
    refine ⟨h5.2, adj_add (k := 1) (by norm_num) h5.1, fun y hy hny => ?_⟩
    by_cases hyb : y < 1000
    · rcases adj_eq_cases hcur hyb hy with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have : hasBit vis (cur - 100) = true := by
          cases hb : hasBit vis (cur - 100) with
          | true => rfl
          | false => exact False.elim (h1 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur - 10) = true := by
          cases hb : hasBit vis (cur - 10) with
          | true => rfl
          | false => exact False.elim (h2 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur - 1) = true := by
          cases hb : hasBit vis (cur - 1) with
          | true => rfl
          | false => exact False.elim (h3 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur + 1) = true := by
          cases hb : hasBit vis (cur + 1) with
          | true => rfl
          | false => exact False.elim (h4 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      all_goals omega
    · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h6
    refine ⟨h6.2, adj_add (k := 2) (by norm_num) h6.1, fun y hy hny => ?_⟩
    by_cases hyb : y < 1000
    · rcases adj_eq_cases hcur hyb hy with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨_, rfl⟩
      · have : hasBit vis (cur - 100) = true := by
          cases hb : hasBit vis (cur - 100) with
          | true => rfl
          | false => exact False.elim (h1 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur - 10) = true := by
          cases hb : hasBit vis (cur - 10) with
          | true => rfl
          | false => exact False.elim (h2 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur - 1) = true := by
          cases hb : hasBit vis (cur - 1) with
          | true => rfl
          | false => exact False.elim (h3 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur + 1) = true := by
          cases hb : hasBit vis (cur + 1) with
          | true => rfl
          | false => exact False.elim (h4 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      · have : hasBit vis (cur + 10) = true := by
          cases hb : hasBit vis (cur + 10) with
          | true => rfl
          | false => exact False.elim (h5 (by simp [hd, hb]))
        exact absurd this (by simp [hny])
      all_goals omega
    · omega
  · omega

private theorem child_implies_hasBit {m x cur : Nat} (hcur : cur < 1000)
    (hchk : checkChildBit m x cur = true)
    (hch : x < cur ∧ Adj cur x ∧ ∀ z, Adj cur z → x ≤ z) :
    hasBit m cur = true := by
  have hx : x < 1000 := lt_trans hch.1 hcur
  unfold checkChildBit at hchk
  dsimp only at hchk
  rw [Bool.or_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with hfalse | hbit
  · exfalso
    split_ifs at hfalse with d2 d1 d0
    · have hle : x ≤ cur - 100 := hch.2.2 _ (adj_sub (k := 2) (by norm_num) d2)
      have hne : cur - 100 ≠ x := by simpa using hfalse
      rcases adj_eq_cases hcur hx hch.2.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · have hle : x ≤ cur - 10 := hch.2.2 _ (adj_sub (k := 1) (by norm_num) d1)
      have hne : cur - 10 ≠ x := by simpa using hfalse
      rcases adj_eq_cases hcur hx hch.2.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · have hle : x ≤ cur - 1 := hch.2.2 _ (adj_sub (k := 0) (by norm_num) (by simpa using d0))
      have hne : cur - 1 ≠ x := by simpa using hfalse
      rcases adj_eq_cases hcur hx hch.2.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · rcases adj_eq_cases hcur hx hch.2.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · exact hbit

private def ValidFrom (m x cur vis : Nat) : Prop :=
  ∃ (f : ℕ → ℕ) (b : ℕ),
    f 0 = cur ∧
    (∀ i ≤ b, f i < 1000) ∧
    (∀ i ≤ b, hasBit vis (f i) = false) ∧
    (∀ i ≤ b, ∀ j ≤ b, f i = f j → i = j) ∧
    (∀ i < b, Adj (f i) (f (i + 1))) ∧
    (∀ i < b, ∀ y, Adj (f i) y → hasBit vis y = false → (∀ j ≤ i, f j ≠ y) → f (i + 1) ≤ y) ∧
    (∀ r < 109, hasBit vis r = true ∨ ∃ j ≤ b, f j = r) ∧
    (∀ i < b, (x < f i ∧ Adj (f i) x ∧ ∀ z, Adj (f i) z → x ≤ z) → hasBit m (f i) = true)

private theorem valid_of_finish {m x cur vis : Nat}
    (hf : finish (cur, vis) = true) : ValidFrom m x cur vis := by
  simp only [finish, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Nat.beq_eq] at hf
  rcases hf with ⟨⟨hcur, hnv⟩, hmod⟩
  refine ⟨fun _ => cur, 0, rfl, fun _ _ => hcur, fun _ _ => hnv, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj _; omega
  · intro i hi; omega
  · intro i hi; omega
  · intro r hr
    have hb : hasBit (vis + 2 ^ cur) r = true := by
      rw [← pow2_eq cur]
      exact hasBit_fullCov_of_mod_eq hmod hr
    rw [hasBit_add_pow2_of_false hnv, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨0, le_rfl, rfl⟩
  · intro i hi; omega

private theorem valid_of_step1 {m x cur vis cur' vis' : Nat}
    (hs : step1 m x (cur, vis) = some (cur', vis'))
    (hv : ValidFrom m x cur' vis') : ValidFrom m x cur vis := by
  unfold step1 at hs
  dsimp only at hs
  by_cases h1 : (cur < 1000 && !hasBit vis cur) = true
  · simp only [h1, ite_true] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    rcases h1 with ⟨hcur, hnv⟩
    by_cases h2 : checkChildBit m x cur = true
    · simp only [h2, ite_true] at hs
      by_cases h3 : tryNext (vis + pow2 cur) cur < 1000
      · simp only [h3, ite_true, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        obtain ⟨hnxt_nv, hnxt_adj, hnxt_min⟩ := tryNext_spec hcur h3
        rcases hv with ⟨g, b, hg0, hgb, hgv, hgi, hga, hgm, hgc, hgch⟩
        let f : ℕ → ℕ := fun i => match i with | 0 => cur | j + 1 => g j
        refine ⟨f, b + 1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi; cases i with
          | zero => exact hcur
          | succ j => exact hgb j (by omega)
        · intro i hi; cases i with
          | zero => exact hnv
          | succ j =>
            have := hgv j (by omega)
            rw [pow2_eq cur, hasBit_add_pow2_of_false hnv, Bool.or_eq_false_iff] at this
            exact this.1
        · intro i hi j hj hij; cases i with
          | zero => cases j with
            | zero => rfl
            | succ j' =>
              exfalso
              have := hgv j' (by omega)
              simp only [f] at hij
              rw [← hij, pow2_eq cur, hasBit_add_pow2_of_false hnv] at this
              simp at this
          | succ i' => cases j with
            | zero =>
              exfalso
              have := hgv i' (by omega)
              simp only [f] at hij
              rw [hij, pow2_eq cur, hasBit_add_pow2_of_false hnv] at this
              simp at this
            | succ j' =>
              exact congrArg Nat.succ (hgi i' (by omega) j' (by omega) hij)
        · intro i hi; cases i with
          | zero =>
            change Adj cur (g 0)
            rw [hg0]; exact hnxt_adj
          | succ j => exact hga j (by omega)
        · intro i hi y hy hny hne; cases i with
          | zero =>
            change g 0 ≤ y
            rw [hg0]
            apply hnxt_min y hy
            rw [pow2_eq cur, hasBit_add_pow2_of_false hnv, Bool.or_eq_false_iff]
            refine ⟨hny, decide_eq_false ?_⟩
            intro heq
            exact hne 0 (Nat.zero_le 0) heq.symm
          | succ j =>
            apply hgm j (by omega) y hy
            · rw [pow2_eq cur, hasBit_add_pow2_of_false hnv, Bool.or_eq_false_iff]
              refine ⟨hny, decide_eq_false ?_⟩
              intro heq
              exact hne 0 (Nat.zero_le _) heq.symm
            · intro k hk
              exact hne (k + 1) (by omega)
        · intro r hr
          rcases hgc r hr with hcr | ⟨j, hj, hgr⟩
          · rw [pow2_eq cur, hasBit_add_pow2_of_false hnv, Bool.or_eq_true, decide_eq_true_eq] at hcr
            rcases hcr with h | rfl
            · exact Or.inl h
            · exact Or.inr ⟨0, Nat.zero_le _, rfl⟩
          · exact Or.inr ⟨j + 1, by omega, hgr⟩
        · intro i hi hch; cases i with
          | zero => exact child_implies_hasBit hcur h2 hch
          | succ j => exact hgch j (by omega) hch
      · simp [h3] at hs
    · simp [h2] at hs
  · simp [h1] at hs

private theorem valid_of_stepN {m x n cur vis cur' vis' : Nat}
    (hs : stepN m x n (some (cur, vis)) = some (cur', vis'))
    (hv : ValidFrom m x cur' vis') : ValidFrom m x cur vis := by
  induction n generalizing cur vis with
  | zero =>
    simp only [stepN, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact hv
  | succ n ih =>
    simp only [stepN] at hs
    cases h1 : step1 m x (cur, vis) with
    | none =>
      rw [h1] at hs
      cases n <;> simp [stepN] at hs
    | some s1 =>
      rw [h1] at hs
      rcases s1 with ⟨c1, v1⟩
      exact valid_of_step1 h1 (ih hs)

private theorem valid_go {m x n cur vis cur' vis' : Nat}
    (h : eqSt (stepN m x n (some (cur, vis))) cur' vis' = true)
    (hv : ValidFrom m x cur' vis') : ValidFrom m x cur vis :=
  valid_of_stepN (eqSt_sound h) hv

private def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => pow2 x + listSum xs

private theorem dvd_listSum {l : List Nat} {x : Nat} (h : ∀ y ∈ l, x < y) :
    2 ^ (x + 1) ∣ listSum l := by
  induction l with
  | nil => simp [listSum]
  | cons a xs ih =>
    have ha : x < a := h a (by simp)
    have hxs : ∀ y ∈ xs, x < y := fun y hy => h y (by simp [hy])
    refine dvd_add ?_ (ih hxs)
    rw [pow2_eq]
    exact Nat.pow_dvd_pow 2 (by omega)

private theorem hasBit_of_dvd {m k : Nat} (h : 2 ^ (k + 1) ∣ m) : hasBit m k = false := by
  rcases h with ⟨q, rfl⟩
  unfold hasBit
  rw [pow2_eq]
  have heq : 2 ^ (k + 1) * q = 2 ^ k * (2 * q) := by
    rw [Nat.pow_succ]; ring
  have hdiv : 2 ^ (k + 1) * q / 2 ^ k = 2 * q := by
    rw [heq, Nat.mul_div_cancel_left _ (by positivity)]
  change ((2 ^ (k + 1) * q / 2 ^ k) % 2).beq 1 = false
  rw [hdiv]
  have hmod : (2 * q) % 2 = 0 := by omega
  rw [hmod]; rfl

private theorem hasBit_listSum {l : List Nat} (hs : l.Pairwise (· < ·)) (k : Nat) :
    hasBit (listSum l) k = decide (k ∈ l) := by
  induction l with
  | nil => simp [listSum, hasBit_zero]
  | cons a xs ih =>
    rcases List.pairwise_cons.mp hs with ⟨hgt, hxs⟩
    have hna : hasBit (listSum xs) a = false := hasBit_of_dvd (dvd_listSum hgt)
    have heq : listSum (a :: xs) = listSum xs + 2 ^ a := by
      change pow2 a + listSum xs = listSum xs + 2 ^ a
      rw [pow2_eq, Nat.add_comm]
    rw [heq, hasBit_add_pow2_of_false hna, ih hxs]
    simp [List.mem_cons, Bool.or_comm]


private def listA0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54]
private theorem listSum0_eq : Nat.beq (listSum listA0) 0x7fffffffffffff = true := by rfl
private theorem sortedA0 : listA0.Pairwise (· < ·) := by decide
private def listA1 : List Nat := [55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109]
private theorem listSum1_eq : Nat.beq (listSum listA1) 0x3fffffffffffff80000000000000 = true := by rfl
private theorem sortedA1 : listA1.Pairwise (· < ·) := by decide
private def listA2 : List Nat := [115, 117, 118, 119, 120, 124, 126, 128, 129, 130, 132, 137, 138, 139, 140, 141, 146, 148, 149, 150, 152, 153, 154, 158, 159, 160, 161, 162, 163, 168, 169, 170, 172, 173, 174, 175, 176, 178, 179, 180, 181, 182, 183, 184, 185, 189, 190, 191, 192, 193, 194, 195, 196, 202, 204]
private theorem listSum2_eq : Nat.beq (listSum listA2) 0x141fe3fdf70fc7743e1751e80000000000000000000000000000 = true := by rfl
private theorem sortedA2 : listA2.Pairwise (· < ·) := by decide
private def listA3 : List Nat := [206, 208, 215, 217, 218, 224, 226, 228, 232, 237, 238, 246, 252, 253, 254, 258, 263, 272, 273, 274, 275, 276, 278, 291, 292, 293, 294, 295, 296, 302, 304, 306, 308, 315, 317, 324, 326, 328, 332, 337, 346, 352, 353, 354, 363, 372, 373, 374, 375, 376, 406, 408, 428]
private theorem listSum3_eq : Nat.beq (listSum listA3) 0x10000140000001f0080704021150281541f8005f00847040611506814000000000000000000000000000000000000000000000000000 = true := by rfl
private theorem sortedA3 : listA3.Pairwise (· < ·) := by decide
private def listA : List Nat := listA0 ++ listA1 ++ listA2 ++ listA3
private theorem sum_masks_eq : Nat.beq (0x7fffffffffffff + 0x3fffffffffffff80000000000000 + 0x141fe3fdf70fc7743e1751e80000000000000000000000000000 + 0x10000140000001f0080704021150281541f8005f00847040611506814000000000000000000000000000000000000000000000000000) maskA = true := by rfl
private theorem bndA0 : ∀ x ∈ listA0, x < 55 := by decide
private theorem bndA1 : ∀ x ∈ listA1, 55 ≤ x ∧ x < 110 := by decide
private theorem bndA2 : ∀ x ∈ listA2, 110 ≤ x ∧ x < 205 := by decide
private theorem bndA3 : ∀ x ∈ listA3, 205 ≤ x := by decide
private theorem sortedA : listA.Pairwise (· < ·) := by
  simp only [listA, List.pairwise_append]
  refine ⟨⟨⟨sortedA0, sortedA1, ?_⟩, sortedA2, ?_⟩, sortedA3, ?_⟩
  · intro a ha b hb; exact lt_of_lt_of_le (bndA0 a ha) (bndA1 b hb).1
  · intro a ha b hb
    have hb2 := bndA2 b hb
    rcases List.mem_append.mp ha with ha0 | ha1
    · exact lt_of_lt_of_le (lt_trans (bndA0 a ha0) (by decide : 55 < 110)) hb2.1
    · exact lt_of_lt_of_le (bndA1 a ha1).2 hb2.1
  · intro a ha b hb
    have hb3 := bndA3 b hb
    rcases List.mem_append.mp ha with ha01 | ha2
    · rcases List.mem_append.mp ha01 with ha0 | ha1
      · exact lt_of_lt_of_le (lt_trans (bndA0 a ha0) (by decide : 55 < 205)) hb3
      · exact lt_of_lt_of_le (lt_trans (bndA1 a ha1).2 (by decide : 110 < 205)) hb3
    · exact lt_of_lt_of_le (bndA2 a ha2).2 hb3

private theorem listSum_append (l1 l2 : List Nat) : listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons a xs ih => simp [listSum, ih, Nat.add_assoc]

private theorem listSum_listA_eq_maskA : listSum listA = maskA := by
  unfold listA
  rw [listSum_append, listSum_append, listSum_append]
  rw [Nat.eq_of_beq_eq_true listSum0_eq, Nat.eq_of_beq_eq_true listSum1_eq,
      Nat.eq_of_beq_eq_true listSum2_eq, Nat.eq_of_beq_eq_true listSum3_eq]
  exact Nat.eq_of_beq_eq_true sum_masks_eq

private theorem mem_listA_of_hasBit_maskA (x : Nat) (hx : hasBit maskA x = true) : x ∈ listA := by
  rw [← listSum_listA_eq_maskA, hasBit_listSum sortedA, decide_eq_true_eq] at hx
  exact hx

private theorem p_0 : ValidFrom maskA 0 0 0 := by
  refine valid_go (n := 100) (cur' := 190) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 108) (vis' := 0x401004010040100401004fffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_1 : ValidFrom maskA 1 1 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_2 : ValidFrom maskA 2 2 0 := by
  refine valid_go (n := 100) (cur' := 114) (vis' := 0x200802008020083fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 80) (cur' := 99) (vis' := 0x200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_3 : ValidFrom maskA 3 3 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_4 : ValidFrom maskA 4 4 0 := by
  refine valid_go (n := 100) (cur' := 138) (vis' := 0x200bfffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 60) (cur' := 99) (vis' := 0x200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_5 : ValidFrom maskA 5 5 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_6 : ValidFrom maskA 6 6 0 := by
  refine valid_go (n := 100) (cur' := 59) (vis' := 0x200ffffffffff00000000007ffffffffffffff) (by rfl) ?_
  refine valid_go (n := 40) (cur' := 99) (vis' := 0x200ffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_7 : ValidFrom maskA 7 7 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_8 : ValidFrom maskA 8 8 0 := by
  refine valid_go (n := 100) (cur' := 79) (vis' := 0x200fffff000007fffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 20) (cur' := 99) (vis' := 0x200fffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_9 : ValidFrom maskA 9 9 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_10 : ValidFrom maskA 10 10 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_11 : ValidFrom maskA 11 11 0 := by
  refine valid_go (n := 100) (cur' := 190) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 108) (vis' := 0x401004010040100401004fffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_12 : ValidFrom maskA 12 12 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_13 : ValidFrom maskA 13 13 0 := by
  refine valid_go (n := 100) (cur' := 189) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_14 : ValidFrom maskA 14 14 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_15 : ValidFrom maskA 15 15 0 := by
  refine valid_go (n := 100) (cur' := 114) (vis' := 0x200802008020083fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 80) (cur' := 99) (vis' := 0x200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_16 : ValidFrom maskA 16 16 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_17 : ValidFrom maskA 17 17 0 := by
  refine valid_go (n := 100) (cur' := 138) (vis' := 0x200bfffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 60) (cur' := 99) (vis' := 0x200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_18 : ValidFrom maskA 18 18 0 := by
  refine valid_go (n := 100) (cur' := 69) (vis' := 0xffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 39) (cur' := 99) (vis' := 0xffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_19 : ValidFrom maskA 19 19 0 := by
  refine valid_go (n := 100) (cur' := 59) (vis' := 0x200ffffffffff00000000007ffffffffffffff) (by rfl) ?_
  refine valid_go (n := 40) (cur' := 99) (vis' := 0x200ffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_20 : ValidFrom maskA 20 20 0 := by
  refine valid_go (n := 100) (cur' := 190) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 108) (vis' := 0x401004010040100401004fffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_21 : ValidFrom maskA 21 21 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_22 : ValidFrom maskA 22 22 0 := by
  refine valid_go (n := 100) (cur' := 189) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_23 : ValidFrom maskA 23 23 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_24 : ValidFrom maskA 24 24 0 := by
  refine valid_go (n := 100) (cur' := 114) (vis' := 0x200802008020083fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 80) (cur' := 99) (vis' := 0x200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_25 : ValidFrom maskA 25 25 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_26 : ValidFrom maskA 26 26 0 := by
  refine valid_go (n := 100) (cur' := 138) (vis' := 0x200bfffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 60) (cur' := 99) (vis' := 0x200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_27 : ValidFrom maskA 27 27 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_28 : ValidFrom maskA 28 28 0 := by
  refine valid_go (n := 100) (cur' := 59) (vis' := 0x200ffffffffff00000000007ffffffffffffff) (by rfl) ?_
  refine valid_go (n := 40) (cur' := 99) (vis' := 0x200ffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_29 : ValidFrom maskA 29 29 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_30 : ValidFrom maskA 30 30 0 := by
  refine valid_go (n := 100) (cur' := 197) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x1004010040100401004013c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 384) (vis' := 0x80200fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 692) (vis' := 0x3c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_31 : ValidFrom maskA 31 31 0 := by
  refine valid_go (n := 100) (cur' := 190) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 108) (vis' := 0x401004010040100401004fffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_32 : ValidFrom maskA 32 32 0 := by
  refine valid_go (n := 100) (cur' := 197) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x1004010040100401004013c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 384) (vis' := 0x80200fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 692) (vis' := 0x3c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_33 : ValidFrom maskA 33 33 0 := by
  refine valid_go (n := 100) (cur' := 198) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x40100401004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_34 : ValidFrom maskA 34 34 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_35 : ValidFrom maskA 35 35 0 := by
  refine valid_go (n := 100) (cur' := 189) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_36 : ValidFrom maskA 36 36 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_37 : ValidFrom maskA 37 37 0 := by
  refine valid_go (n := 100) (cur' := 114) (vis' := 0x200802008020083fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 80) (cur' := 99) (vis' := 0x200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_38 : ValidFrom maskA 38 38 0 := by
  refine valid_go (n := 100) (cur' := 148) (vis' := 0x200ffffffffff00000000007ffffffffffffff) (by rfl) ?_
  refine valid_go (n := 59) (cur' := 99) (vis' := 0xfffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_39 : ValidFrom maskA 39 39 0 := by
  refine valid_go (n := 100) (cur' := 138) (vis' := 0x200bfffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 60) (cur' := 99) (vis' := 0x200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_40 : ValidFrom maskA 40 40 0 := by
  refine valid_go (n := 100) (cur' := 190) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 108) (vis' := 0x401004010040100401004fffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_41 : ValidFrom maskA 41 41 0 := by
  refine valid_go (n := 100) (cur' := 197) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x1004010040100401004013c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 384) (vis' := 0x80200fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 692) (vis' := 0x3c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_42 : ValidFrom maskA 42 42 0 := by
  refine valid_go (n := 100) (cur' := 198) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x40100401004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_43 : ValidFrom maskA 43 43 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_44 : ValidFrom maskA 44 44 0 := by
  refine valid_go (n := 100) (cur' := 189) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_45 : ValidFrom maskA 45 45 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_46 : ValidFrom maskA 46 46 0 := by
  refine valid_go (n := 100) (cur' := 114) (vis' := 0x200802008020083fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 80) (cur' := 99) (vis' := 0x200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_47 : ValidFrom maskA 47 47 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_48 : ValidFrom maskA 48 48 0 := by
  refine valid_go (n := 100) (cur' := 149) (vis' := 0xffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 60) (cur' := 99) (vis' := 0x200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_49 : ValidFrom maskA 49 49 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_50 : ValidFrom maskA 50 50 0 := by
  refine valid_go (n := 100) (cur' := 195) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 272) (vis' := 0x401004c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 690) (vis' := 0xc0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 22) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_51 : ValidFrom maskA 51 51 0 := by
  refine valid_go (n := 100) (cur' := 190) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 108) (vis' := 0x401004010040100401004fffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_52 : ValidFrom maskA 52 52 0 := by
  refine valid_go (n := 100) (cur' := 195) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 272) (vis' := 0x401004c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 690) (vis' := 0xc0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 22) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_53 : ValidFrom maskA 53 53 0 := by
  refine valid_go (n := 100) (cur' := 196) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 244) (vis' := 0x802008020080200fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 431) (vis' := 0x200802008020080240f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 93) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_54 : ValidFrom maskA 54 54 0 := by
  refine valid_go (n := 100) (cur' := 197) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x1004010040100401004013c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 384) (vis' := 0x80200fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 692) (vis' := 0x3c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_55 : ValidFrom maskA 55 55 0 := by
  refine valid_go (n := 100) (cur' := 198) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x40100401004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_56 : ValidFrom maskA 56 56 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_57 : ValidFrom maskA 57 57 0 := by
  refine valid_go (n := 100) (cur' := 189) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_58 : ValidFrom maskA 58 58 0 := by
  refine valid_go (n := 100) (cur' := 128) (vis' := 0x200fffff000007fffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 79) (cur' := 99) (vis' := 0xffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_59 : ValidFrom maskA 59 59 0 := by
  refine valid_go (n := 100) (cur' := 114) (vis' := 0x200802008020083fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 80) (cur' := 99) (vis' := 0x200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_60 : ValidFrom maskA 60 60 0 := by
  refine valid_go (n := 100) (cur' := 190) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 108) (vis' := 0x401004010040100401004fffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_61 : ValidFrom maskA 61 61 0 := by
  refine valid_go (n := 100) (cur' := 195) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 272) (vis' := 0x401004c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 690) (vis' := 0xc0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 22) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_62 : ValidFrom maskA 62 62 0 := by
  refine valid_go (n := 100) (cur' := 196) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 244) (vis' := 0x802008020080200fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 431) (vis' := 0x200802008020080240f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 93) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_63 : ValidFrom maskA 63 63 0 := by
  refine valid_go (n := 100) (cur' := 197) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x1004010040100401004013c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 384) (vis' := 0x80200fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 692) (vis' := 0x3c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_64 : ValidFrom maskA 64 64 0 := by
  refine valid_go (n := 100) (cur' := 198) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x40100401004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_65 : ValidFrom maskA 65 65 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_66 : ValidFrom maskA 66 66 0 := by
  refine valid_go (n := 100) (cur' := 189) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_67 : ValidFrom maskA 67 67 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_68 : ValidFrom maskA 68 68 0 := by
  refine valid_go (n := 100) (cur' := 129) (vis' := 0xfffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 80) (cur' := 99) (vis' := 0x200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_69 : ValidFrom maskA 69 69 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_70 : ValidFrom maskA 70 70 0 := by
  refine valid_go (n := 100) (cur' := 193) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 401) (vis' := 0x4010040100401004010040100c0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 10) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_71 : ValidFrom maskA 71 71 0 := by
  refine valid_go (n := 100) (cur' := 190) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 108) (vis' := 0x401004010040100401004fffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_72 : ValidFrom maskA 72 72 0 := by
  refine valid_go (n := 100) (cur' := 193) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 401) (vis' := 0x4010040100401004010040100c0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 10) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_73 : ValidFrom maskA 73 73 0 := by
  refine valid_go (n := 100) (cur' := 194) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 301) (vis' := 0x10040100401004010040100403c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 61) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_74 : ValidFrom maskA 74 74 0 := by
  refine valid_go (n := 100) (cur' := 195) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 272) (vis' := 0x401004c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 690) (vis' := 0xc0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 22) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_75 : ValidFrom maskA 75 75 0 := by
  refine valid_go (n := 100) (cur' := 196) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 244) (vis' := 0x802008020080200fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 431) (vis' := 0x200802008020080240f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 93) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_76 : ValidFrom maskA 76 76 0 := by
  refine valid_go (n := 100) (cur' := 197) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x1004010040100401004013c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 384) (vis' := 0x80200fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 692) (vis' := 0x3c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_77 : ValidFrom maskA 77 77 0 := by
  refine valid_go (n := 100) (cur' := 198) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x40100401004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_78 : ValidFrom maskA 78 78 0 := by
  refine valid_go (n := 100) (cur' := 108) (vis' := 0x2007ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 99) (cur' := 99) (vis' := 0xfffffffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_79 : ValidFrom maskA 79 79 0 := by
  refine valid_go (n := 100) (cur' := 189) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_80 : ValidFrom maskA 80 80 0 := by
  refine valid_go (n := 100) (cur' := 190) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 108) (vis' := 0x401004010040100401004fffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_81 : ValidFrom maskA 81 81 0 := by
  refine valid_go (n := 100) (cur' := 193) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 401) (vis' := 0x4010040100401004010040100c0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 10) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_82 : ValidFrom maskA 82 82 0 := by
  refine valid_go (n := 100) (cur' := 194) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 301) (vis' := 0x10040100401004010040100403c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 61) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_83 : ValidFrom maskA 83 83 0 := by
  refine valid_go (n := 100) (cur' := 195) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 272) (vis' := 0x401004c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 690) (vis' := 0xc0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 22) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_84 : ValidFrom maskA 84 84 0 := by
  refine valid_go (n := 100) (cur' := 196) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 244) (vis' := 0x802008020080200fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 431) (vis' := 0x200802008020080240f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 93) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_85 : ValidFrom maskA 85 85 0 := by
  refine valid_go (n := 100) (cur' := 197) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x1004010040100401004013c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 384) (vis' := 0x80200fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 692) (vis' := 0x3c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_86 : ValidFrom maskA 86 86 0 := by
  refine valid_go (n := 100) (cur' := 198) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x40100401004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_87 : ValidFrom maskA 87 87 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_88 : ValidFrom maskA 88 88 0 := by
  refine valid_go (n := 100) (cur' := 109) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 9) (cur' := 100) (vis' := 0x3fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_89 : ValidFrom maskA 89 89 0 := by
  refine valid_go (n := 100) (cur' := 199) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x80200802008020080200803fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_90 : ValidFrom maskA 90 90 0 := by
  refine valid_go (n := 100) (cur' := 191) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 38) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_91 : ValidFrom maskA 91 91 0 := by
  refine valid_go (n := 100) (cur' := 86) (vis' := 0x4010040100401004010040700c3fffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 69) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_92 : ValidFrom maskA 92 92 0 := by
  refine valid_go (n := 100) (cur' := 58) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0781fffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 401) (vis' := 0x4010040100401004010040100c0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 10) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_93 : ValidFrom maskA 93 93 0 := by
  refine valid_go (n := 100) (cur' := 301) (vis' := 0x4010040100401004010040100c0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 282) (vis' := 0x4010040100401004010040702c0b03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 61) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_94 : ValidFrom maskA 94 94 0 := by
  refine valid_go (n := 100) (cur' := 201) (vis' := 0x10040100401004010040100403c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 87) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c7fffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 690) (vis' := 0xc0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 22) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_95 : ValidFrom maskA 95 95 0 := by
  refine valid_go (n := 100) (cur' := 172) (vis' := 0x401004c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 590) (vis' := 0xc0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 354) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f05c1705c1701c0701c0701c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 93) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_96 : ValidFrom maskA 96 96 0 := by
  refine valid_go (n := 100) (cur' := 144) (vis' := 0x802008020080200fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 331) (vis' := 0x200802008020080240f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 29) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fdfffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 533) (vis' := 0x4010040100401004010040702c0b02c0b02c0b00c0300c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_97 : ValidFrom maskA 97 97 0 := by
  refine valid_go (n := 100) (cur' := 114) (vis' := 0x1004010040100401004013c7f3fcff3fcff3fcff3fcff3fcff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 284) (vis' := 0x80200fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 592) (vis' := 0x3c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcff) (by rfl) ?_
  refine valid_go (n := 93) (cur' := 98) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdffbffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_98 : ValidFrom maskA 98 98 0 := by
  refine valid_go (n := 100) (cur' := 106) (vis' := 0x20080200802008020080200807fdff7fdff7fdff7fdff7fdff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 232) (vis' := 0x10040100401004010c7f1fc7f3fcff3fcff3fcff3fcff3fcff7fdff7fdff7fdff7fdff7fdff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 494) (vis' := 0xfc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcff7fdff7fdff7fdff7fdff7fdff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 601) (vis' := 0x10040100401004010040100403c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcff7fdff7fdff7fdff7fdff7fdff) (by rfl) ?_
  refine valid_go (n := 75) (cur' := 99) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3ffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_99 : ValidFrom maskA 99 99 0 := by
  refine valid_go (n := 100) (cur' := 198) (vis' := 0xfffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 17) (cur' := 100) (vis' := 0x40100401004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_100 : ValidFrom maskA 100 100 0 := by
  refine valid_go (n := 100) (cur' := 90) (vis' := 0x1ffbffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 108) (vis' := 0x40100401004010040100cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_101 : ValidFrom maskA 101 101 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x27ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 21) (cur' := 100) (vis' := 0x8020080200802008020081ffefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_102 : ValidFrom maskA 102 102 0 := by
  refine valid_go (n := 100) (cur' := 120) (vis' := 0x200802008020083fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 254) (vis' := 0x43dff7fdff7fdff00000003fffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 43) (cur' := 99) (vis' := 0x4ff7fdff7fdff7fdff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_103 : ValidFrom maskA 103 103 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x87ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 21) (cur' := 100) (vis' := 0x80200802008020080200873fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_104 : ValidFrom maskA 104 104 0 := by
  refine valid_go (n := 100) (cur' := 144) (vis' := 0x200bfffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 81) (vis' := 0x1fcff7fdff7fdff0000000200fffffffffffffff003fcffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 11) (cur' := 99) (vis' := 0x1fcff7fdff7fdff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_105 : ValidFrom maskA 105 105 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x207ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 21) (cur' := 100) (vis' := 0x802008020080200802009c3fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_106 : ValidFrom maskA 106 106 0 := by
  refine valid_go (n := 100) (cur' := 221) (vis' := 0xfc7fdff0000000000000000fffffffff000000000000000ffffffffff) (by rfl) ?_
  refine valid_go (n := 73) (cur' := 99) (vis' := 0x1fcff7fdff000000000000200ffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_107 : ValidFrom maskA 107 107 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x807ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 21) (cur' := 100) (vis' := 0x80200802008020080200f03fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_108 : ValidFrom maskA 108 108 0 := by
  refine valid_go (n := 100) (cur' := 144) (vis' := 0x200bfffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 81) (vis' := 0x1fcff7fdff7fdff0000000200fffffffffffffff003fcffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 11) (cur' := 99) (vis' := 0x1fcff7fdff7fdff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_109 : ValidFrom maskA 109 109 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x2007ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 19) (cur' := 100) (vis' := 0x80200802008020080200c03fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_115 : ValidFrom maskA 115 115 0 := by
  refine valid_go (n := 100) (cur' := 113) (vis' := 0x200802008020089fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 162) (vis' := 0x7fcff7fdff7fdff00000003f8fffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 33) (cur' := 99) (vis' := 0x7fcff7fdff7fdff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_117 : ValidFrom maskA 117 117 0 := by
  refine valid_go (n := 100) (cur' := 218) (vis' := 0x200bfffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 95) (cur' := 99) (vis' := 0x7fcff7fdff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_118 : ValidFrom maskA 118 118 0 := by
  refine valid_go (n := 100) (cur' := 226) (vis' := 0x180fffff0000000000000007fffffffff0000000000000007fffffffff) (by rfl) ?_
  refine valid_go (n := 78) (cur' := 99) (vis' := 0xffdfffffff000000000000000ffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_119 : ValidFrom maskA 119 119 0 := by
  refine valid_go (n := 100) (cur' := 69) (vis' := 0x200fffffffdff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 39) (cur' := 99) (vis' := 0x200fffffffdff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_120 : ValidFrom maskA 120 120 0 := by
  refine valid_go (n := 100) (cur' := 90) (vis' := 0x100000ffbffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 24) (cur' := 108) (vis' := 0x40700401004010040100c0300cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_124 : ValidFrom maskA 124 124 0 := by
  refine valid_go (n := 100) (cur' := 113) (vis' := 0x200802008021081fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 241) (vis' := 0x401fc7fdff7fdff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 49) (cur' := 99) (vis' := 0x1fcff7fdff7fdff7fdff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_126 : ValidFrom maskA 126 126 0 := by
  refine valid_go (n := 100) (cur' := 144) (vis' := 0x200bfffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 81) (vis' := 0x1fcff7fdff7fdff0000000200fffffffffffffff003fcffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 11) (cur' := 99) (vis' := 0x1fcff7fdff7fdff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_128 : ValidFrom maskA 128 128 0 := by
  refine valid_go (n := 100) (cur' := 58) (vis' := 0x40ffffffffff0000000000bffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 241) (vis' := 0x401fc7fdff7fdff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 49) (cur' := 99) (vis' := 0x1fcff7fdff7fdff7fdff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_129 : ValidFrom maskA 129 129 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x200000007ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 19) (cur' := 100) (vis' := 0x802008020080200c0300401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_130 : ValidFrom maskA 130 130 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x40000000dffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 43) (cur' := 108) (vis' := 0x1005ff200802008020080204ff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_132 : ValidFrom maskA 132 132 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x100000000dffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 215) (vis' := 0x4010040100401004017c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 61) (cur' := 108) (vis' := 0x3fcff3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_137 : ValidFrom maskA 137 137 0 := by
  refine valid_go (n := 100) (cur' := 113) (vis' := 0x20080200a020081fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 162) (vis' := 0x7fcff7fdff7fdff00000003f8fffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 33) (cur' := 99) (vis' := 0x7fcff7fdff7fdff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_138 : ValidFrom maskA 138 138 0 := by
  refine valid_go (n := 100) (cur' := 145) (vis' := 0xc07fffffffff00000000007ffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 88) (vis' := 0xffdffffffffffff0000000000fffffffffffffff00200ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 99) (vis' := 0xffdffffffffffff0000000000fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_139 : ValidFrom maskA 139 139 0 := by
  refine valid_go (n := 100) (cur' := 146) (vis' := 0x380ffdff7fdff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 57) (cur' := 99) (vis' := 0x200fffffffdff7fdff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_140 : ValidFrom maskA 140 140 0 := by
  refine valid_go (n := 100) (cur' := 90) (vis' := 0x10000000000ffbffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 28) (cur' := 108) (vis' := 0x40100407004010040100c0300c0300cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_141 : ValidFrom maskA 141 141 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x20000000000dffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 61) (cur' := 108) (vis' := 0x100401005ff200802008021cff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_146 : ValidFrom maskA 146 146 0 := by
  refine valid_go (n := 100) (cur' := 113) (vis' := 0x200802408020081fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 241) (vis' := 0x401fc7fdff7fdff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 49) (cur' := 99) (vis' := 0x1fcff7fdff7fdff7fdff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_148 : ValidFrom maskA 148 148 0 := by
  refine valid_go (n := 100) (cur' := 139) (vis' := 0x1007fffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 60) (cur' := 89) (vis' := 0x40fffffffffffffffffdffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_149 : ValidFrom maskA 149 149 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x20000000000007ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 19) (cur' := 100) (vis' := 0x8020080200c030040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_150 : ValidFrom maskA 150 150 0 := by
  refine valid_go (n := 100) (cur' := 95) (vis' := 0x4000000000000f7fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 49) (cur' := 108) (vis' := 0x1004010047f08020080200843f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_152 : ValidFrom maskA 152 152 0 := by
  refine valid_go (n := 100) (cur' := 95) (vis' := 0x10000000000000f7fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 273) (vis' := 0x1005c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 23) (cur' := 108) (vis' := 0xfc3f0fc3f0fc3f0fc3f0fc7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_153 : ValidFrom maskA 153 153 0 := by
  refine valid_go (n := 100) (cur' := 96) (vis' := 0x20000000000000effffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 243) (vis' := 0x2008020080300fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 42) (cur' := 108) (vis' := 0x1fc7f1fc7f1fc7f1fc7f1fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_154 : ValidFrom maskA 154 154 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x40000000000000dffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 215) (vis' := 0x4010040100401004017c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 61) (cur' := 108) (vis' := 0x3fcff3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_158 : ValidFrom maskA 158 158 0 := by
  refine valid_go (n := 100) (cur' := 129) (vis' := 0x4000000000fffff000007fffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 248) (vis' := 0x80200ffffffffff000007fffffffffffffffffff000007fffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 58) (cur' := 99) (vis' := 0xffdfffffffffffffffff00000ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_159 : ValidFrom maskA 159 159 0 := by
  refine valid_go (n := 100) (cur' := 113) (vis' := 0x300c01004010041dff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 75) (cur' := 99) (vis' := 0x200fffffffdff7fdff7fdff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_160 : ValidFrom maskA 160 160 0 := by
  refine valid_go (n := 100) (cur' := 90) (vis' := 0x1000000000000000ffbffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 32) (cur' := 108) (vis' := 0x40100401004070040100c0300c0300c0300cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_161 : ValidFrom maskA 161 161 0 := by
  refine valid_go (n := 100) (cur' := 95) (vis' := 0x2000000000000000f7fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 63) (cur' := 108) (vis' := 0x100401004010047f0802009c3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_162 : ValidFrom maskA 162 162 0 := by
  refine valid_go (n := 100) (cur' := 96) (vis' := 0x4000000000000000effffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 88) (cur' := 108) (vis' := 0x401004010040100401004ff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_163 : ValidFrom maskA 163 163 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x8000000000000000dffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 231) (vis' := 0x200802008020080240f03c0f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 91) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03dff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_168 : ValidFrom maskA 168 168 0 := by
  refine valid_go (n := 100) (cur' := 119) (vis' := 0x10000000000007ffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 80) (cur' := 98) (vis' := 0x40ffffffffffffffffffffbffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_169 : ValidFrom maskA 169 169 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x2000000000000000007ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 19) (cur' := 100) (vis' := 0x80200c03004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_170 : ValidFrom maskA 170 170 0 := by
  refine valid_go (n := 100) (cur' := 93) (vis' := 0x400000000000000000fdfffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 47) (cur' := 108) (vis' := 0x100401004010041f020080240f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_172 : ValidFrom maskA 172 172 0 := by
  refine valid_go (n := 100) (cur' := 93) (vis' := 0x1000000000000000000fdfffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 85) (cur' := 108) (vis' := 0x3c0f03c0f03c0f03c0f03c1f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_173 : ValidFrom maskA 173 173 0 := by
  refine valid_go (n := 100) (cur' := 94) (vis' := 0x2000000000000000000fbfffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 205) (vis' := 0x7c1f07c1f07c1f07c1f07c1f07c1f07c1f07c1f07c1f07c1ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 4) (cur' := 108) (vis' := 0x7c1f07c1f07c1f07c1f07c3f07c1f07c1f07c1f07c1f07cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_174 : ValidFrom maskA 174 174 0 := by
  refine valid_go (n := 100) (cur' := 95) (vis' := 0x4000000000000000000f7fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 273) (vis' := 0x1005c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 23) (cur' := 108) (vis' := 0xfc3f0fc3f0fc3f0fc3f0fc7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_175 : ValidFrom maskA 175 175 0 := by
  refine valid_go (n := 100) (cur' := 96) (vis' := 0x8000000000000000000effffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 243) (vis' := 0x2008020080300fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 42) (cur' := 108) (vis' := 0x1fc7f1fc7f1fc7f1fc7f1fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_176 : ValidFrom maskA 176 176 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x10000000000000000000dffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 215) (vis' := 0x4010040100401004017c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 61) (cur' := 108) (vis' := 0x3fcff3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_178 : ValidFrom maskA 178 178 0 := by
  refine valid_go (n := 100) (cur' := 109) (vis' := 0x400000000000000000007ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 259) (vis' := 0x802000000000000000007ffffffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 98) (cur' := 99) (vis' := 0xffdfffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_179 : ValidFrom maskA 179 179 0 := by
  refine valid_go (n := 100) (cur' := 89) (vis' := 0x80000000000000000000ffdffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 100) (vis' := 0x300c01004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_180 : ValidFrom maskA 180 180 0 := by
  refine valid_go (n := 100) (cur' := 90) (vis' := 0x100000000000000000000ffbffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 36) (cur' := 108) (vis' := 0x40100401004010040700c0300c0300c0300c0300cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_181 : ValidFrom maskA 181 181 0 := by
  refine valid_go (n := 100) (cur' := 93) (vis' := 0x200000000000000000000fdfffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 57) (cur' := 108) (vis' := 0x10040100401004010041f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_182 : ValidFrom maskA 182 182 0 := by
  refine valid_go (n := 100) (cur' := 94) (vis' := 0x400000000000000000000fbfffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 68) (cur' := 108) (vis' := 0x4010040100401004010043f07c1f07c1f07c1f07c1f07cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_183 : ValidFrom maskA 183 183 0 := by
  refine valid_go (n := 100) (cur' := 95) (vis' := 0x800000000000000000000f7fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 99) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_184 : ValidFrom maskA 184 184 0 := by
  refine valid_go (n := 100) (cur' := 96) (vis' := 0x1000000000000000000000effffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 391) (vis' := 0x1c0701c0701c0701c0701c071fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 40) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701cff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_185 : ValidFrom maskA 185 185 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x2000000000000000000000dffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 231) (vis' := 0x200802008020080240f03c0f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 91) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03dff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_189 : ValidFrom maskA 189 189 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x200000000000000000000007ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 19) (cur' := 100) (vis' := 0xc0300401004010040100401fefffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_190 : ValidFrom maskA 190 190 0 := by
  refine valid_go (n := 100) (cur' := 91) (vis' := 0x40000000000000000000000ff7ffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 37) (cur' := 108) (vis' := 0x10040100401004010040700c0300c0300c0300c0300cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_191 : ValidFrom maskA 191 191 0 := by
  refine valid_go (n := 100) (cur' := 85) (vis' := 0xc010040100401004010040700c1fffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 66) (cur' := 108) (vis' := 0x1c0701c0701c0701c0701c0f01c0701c0701c0701c0701cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_192 : ValidFrom maskA 192 192 0 := by
  refine valid_go (n := 100) (cur' := 59) (vis' := 0x4010040100401004010040701c0300c0300c0300c0300c0f01c0701c0701fffffffffffff) (by rfl) ?_
  refine valid_go (n := 85) (cur' := 108) (vis' := 0x3c0f03c0f03c0f03c0f03c1f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_193 : ValidFrom maskA 193 193 0 := by
  refine valid_go (n := 100) (cur' := 300) (vis' := 0x4010040100401004010040000c0300c0300c0300c0300c0303c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 292) (vis' := 0x4010040100401004010040700c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 16) (cur' := 108) (vis' := 0x4010040100401004010040707c1f07c1f07c1f07c1f07c3f07c1f07c1f07c1f07c1f07cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_194 : ValidFrom maskA 194 194 0 := by
  refine valid_go (n := 100) (cur' := 202) (vis' := 0x10040100401004010040100007c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 86) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f07c0f03c0f03c0f03c0f03c3f07c3fffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 57) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f0fc3f0fc3f0fc3f0fc3f0fc7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_195 : ValidFrom maskA 195 195 0 := by
  refine valid_go (n := 100) (cur' := 171) (vis' := 0xc0100441f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 490) (vis' := 0x80300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f0fc1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 256) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f1fc7f1fc7f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 8) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f1fc7f1fc7f1fc7f1fc7f1fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_196 : ValidFrom maskA 196 196 0 := by
  refine valid_go (n := 100) (cur' := 134) (vis' := 0x1802008020080200bc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 330) (vis' := 0x200802008020080200f03c0f07c1f07c1f07c1f07c1f07c1f1fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 28) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f1fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fcfffffff) (by rfl) ?_
  refine valid_go (n := 69) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f3fcff3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_202 : ValidFrom maskA 202 202 0 := by
  refine valid_go (n := 100) (cur' := 110) (vis' := 0x40000000200802008020083bff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 253) (vis' := 0x7c1ff7fdff7fdff00000003fffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 178) (vis' := 0x7fffffffffffffffff00000007fffffffffffffffff000003fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 22) (cur' := 99) (vis' := 0x7fffffffffffffffff00000007fffffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_204 : ValidFrom maskA 204 204 0 := by
  refine valid_go (n := 100) (cur' := 134) (vis' := 0x10000000000000200bbffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 321) (vis' := 0x3fcfffff00000000000ffffffffffffff00000000000ffffffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 99) (vis' := 0x1ffffffffffffff00000000001ffffffffffffff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_206 : ValidFrom maskA 206 206 0 := by
  refine valid_go (n := 100) (cur' := 231) (vis' := 0x41f7fdff0000000000000000fffffffff000000000000000ffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 84) (vis' := 0x1fffffffff0000000000000001fffffffff000000000000200ffffffffff003e0ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 14) (cur' := 99) (vis' := 0x1fffffffff0000000000000001fffffffff000000000000200ffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_208 : ValidFrom maskA 208 208 0 := by
  refine valid_go (n := 100) (cur' := 134) (vis' := 0x100000000000000200bbffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 242) (vis' := 0x7fdff7ffff0000000000003f8ffffffffff00000000000ffffffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 54) (cur' := 99) (vis' := 0x7fdff7ffff00000000001ffffffffffffff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_215 : ValidFrom maskA 215 215 0 := by
  refine valid_go (n := 100) (cur' := 112) (vis' := 0x80000000000200802008020088fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 307) (vis' := 0x30000000000003ffffffffffffff0000000200bffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 98) (cur' := 99) (vis' := 0x7ffffffffffffff00000000007ffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_217 : ValidFrom maskA 217 217 0 := by
  refine valid_go (n := 100) (cur' := 118) (vis' := 0x20000000000000000200bffffbffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 68) (vis' := 0x7fffffffff0000000000000007fffffffff0000000200fffffffffffffff0000000200fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 38) (cur' := 99) (vis' := 0x7fffffffff0000000000000007fffffffff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_218 : ValidFrom maskA 218 218 0 := by
  refine valid_go (n := 100) (cur' := 225) (vis' := 0xc0fffff0000000000000007fffffffff0000000000000007fffffffff) (by rfl) ?_
  refine valid_go (n := 79) (cur' := 99) (vis' := 0xffffffffff000000000000000ffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_224 : ValidFrom maskA 224 224 0 := by
  refine valid_go (n := 100) (cur' := 112) (vis' := 0x10000000000000200802008021080fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 244) (vis' := 0x43d0f4fdff7fdff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 361) (vis' := 0x3fcfffffffffffffff000000fffffffffffffffffff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 34) (cur' := 99) (vis' := 0x1fffffffffffffffffff000001fffffffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_226 : ValidFrom maskA 226 226 0 := by
  refine valid_go (n := 100) (cur' := 134) (vis' := 0x4000000000000000000200bbffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 321) (vis' := 0x3fcfffff00000000000ffffffffffffff00000000000ffffffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 99) (vis' := 0x1ffffffffffffff00000000001ffffffffffffff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_228 : ValidFrom maskA 228 228 0 := by
  refine valid_go (n := 100) (cur' := 59) (vis' := 0x10000000000000000000040ffffffffff00000000003ffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 251) (vis' := 0x4057f7fdff3fcff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 80) (vis' := 0x7fdff7fdff7fcff000001fffffffffffffffffff00200ffffffffffffffffffff003feffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 10) (cur' := 99) (vis' := 0x7fdff7fdff7fcff000001fffffffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_232 : ValidFrom maskA 232 232 0 := by
  refine valid_go (n := 100) (cur' := 98) (vis' := 0x10000000000000000000000001000000009ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x4010040100401104013c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 267) (vis' := 0xfc1f0fc3f0fc3f0fc3f3fcff3fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 8) (cur' := 108) (vis' := 0xfc1f0fc3f0fc3f0fc3f3fcff3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_237 : ValidFrom maskA 237 237 0 := by
  refine valid_go (n := 100) (cur' := 112) (vis' := 0x2000000000000000020080200a020080fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 307) (vis' := 0x30000000000003ffffffffffffff0000000200bffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 98) (cur' := 99) (vis' := 0x7ffffffffffffff00000000007ffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_238 : ValidFrom maskA 238 238 0 := by
  refine valid_go (n := 100) (cur' := 146) (vis' := 0x40000000000000000000000807fffffffff00000000007ffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 89) (vis' := 0xfffffffffffffff0000000000fffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 19) (cur' := 99) (vis' := 0xfffffffffffffff0000000000fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_246 : ValidFrom maskA 246 246 0 := by
  refine valid_go (n := 100) (cur' := 112) (vis' := 0x4000000000000000000200802408020080fff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 244) (vis' := 0x781e07fdff7fdff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 361) (vis' := 0x3fcfffffffffffffff000000fffffffffffffffffff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 34) (cur' := 99) (vis' := 0x1fffffffffffffffffff000001fffffffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_252 : ValidFrom maskA 252 252 0 := by
  refine valid_go (n := 100) (cur' := 96) (vis' := 0x100000000000000000000000010000000000000e7fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 353) (vis' := 0x1005c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 54) (cur' := 108) (vis' := 0x3c0703c0f03c0f03c0f0fc3f0fc3f0fc3f0fc3f0fc7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_253 : ValidFrom maskA 253 253 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x200000000000000000000000020000000000000cffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 244) (vis' := 0x20080200a0200fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 81) (cur' := 108) (vis' := 0x7c0f07c1f07c1f07c1f1fc7f1fc7f1fc7f1fc7f1fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_254 : ValidFrom maskA 254 254 0 := by
  refine valid_go (n := 100) (cur' := 98) (vis' := 0x4000000000000000000000000400000000000009ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x4010040140401004013c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 267) (vis' := 0xfc1f0fc3f0fc3f0fc3f3fcff3fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 8) (cur' := 108) (vis' := 0xfc1f0fc3f0fc3f0fc3f3fcff3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_258 : ValidFrom maskA 258 258 0 := by
  refine valid_go (n := 100) (cur' := 119) (vis' := 0x400000000000000000000000040000000007ffff000007fffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 238) (vis' := 0xc0200bfffffffff000007fffffffffffffffffff000007fffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 59) (cur' := 99) (vis' := 0xffffffffffffffffffff00000ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_263 : ValidFrom maskA 263 263 0 := by
  refine valid_go (n := 100) (cur' := 98) (vis' := 0x800000000000000000000000080000000000000009ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 241) (vis' := 0x20080300c0100401c0701c073fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 60) (cur' := 108) (vis' := 0x3c0f03c0f03c0701c0701c0703c0f03c0f03c0f03c0f03dff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_272 : ValidFrom maskA 272 272 0 := by
  refine valid_go (n := 100) (cur' := 94) (vis' := 0x10000000000000000000000001000000000000000000f9fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 360) (vis' := 0x601c0701c0701c0703c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 18) (cur' := 108) (vis' := 0x3c0f03c0f03c0f03c1f03c0f03c0f03c0f03c0f03c1f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_273 : ValidFrom maskA 273 273 0 := by
  refine valid_go (n := 100) (cur' := 95) (vis' := 0x20000000000000000000000002000000000000000000f3fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 363) (vis' := 0x7c1f07c1f07c1f07c1f07c1f07c1f07c1f07c1f07c1f07c1ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 45) (cur' := 108) (vis' := 0x7c1f07c1f07c1f07c3f07c1f07c1f07c1f07c1f07c3f07c1f07c1f07c1f07c1f07cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_274 : ValidFrom maskA 274 274 0 := by
  refine valid_go (n := 100) (cur' := 96) (vis' := 0x40000000000000000000000004000000000000000000e7fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 292) (vis' := 0xc1f07c0f03c0f03c0f03c0f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 72) (cur' := 108) (vis' := 0xfc3f0fc3f0fc3f0fc7f0fc3f0fc3f0fc3f0fc3f0fc7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_275 : ValidFrom maskA 275 275 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x80000000000000000000000008000000000000000000cffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 240) (vis' := 0x300c0100401e07c1f07c1f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 99) (cur' := 108) (vis' := 0x1fc7f1fc7f1fc7f1fcff1fc7f1fc7f1fc7f1fc7f1fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_276 : ValidFrom maskA 276 276 0 := by
  refine valid_go (n := 100) (cur' := 98) (vis' := 0x1000000000000000000000000100000000000000000009ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 214) (vis' := 0x601802008020080200bc3f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 353) (vis' := 0x4011c7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 26) (cur' := 108) (vis' := 0x3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_278 : ValidFrom maskA 278 278 0 := by
  refine valid_go (n := 100) (cur' := 9) (vis' := 0x4000000000000000000000000400000000000000000007fffffffffffffffffffffdff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 269) (vis' := 0xc00000000000000000007ffffffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 99) (cur' := 99) (vis' := 0xffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_291 : ValidFrom maskA 291 291 0 := by
  refine valid_go (n := 100) (cur' := 84) (vis' := 0x8000000000000000000000000c010040100401004010040700c0fffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 69) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_292 : ValidFrom maskA 292 292 0 := by
  refine valid_go (n := 100) (cur' := 49) (vis' := 0x14010040100401004010040701c0300c0300c0300c0300c0f01c0701c0701dffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 401) (vis' := 0x4010040100401004010040100c0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 10) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_293 : ValidFrom maskA 293 293 0 := by
  refine valid_go (n := 100) (cur' := 310) (vis' := 0x4010040100401004010000002c0300c0300c0300c0300c0303c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 282) (vis' := 0x4010040100401004010040702c0b03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 61) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_294 : ValidFrom maskA 294 294 0 := by
  refine valid_go (n := 100) (cur' := 212) (vis' := 0x50040100401004010040000007c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 85) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f05c0701c0701c0701c0701c1f07c0f03c0f03c0f03c0f03c3f07c1fffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 690) (vis' := 0xc0300c0300c0300c0300c0301c0701c0701c0701c0701c0703c0f03c0f03c0f03c0f03c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 22) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_295 : ValidFrom maskA 295 295 0 := by
  refine valid_go (n := 100) (cur' := 170) (vis' := 0x8000000000000000000000000c0100401f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 480) (vis' := 0x80200c0300c0300c0300c0301c0701c0701c0701c0701c070bc0f03c0f03c0f03c0f03c0f0fc1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 354) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f05c1705c1701c0701c0701c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 93) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_296 : ValidFrom maskA 296 296 0 := by
  refine valid_go (n := 100) (cur' := 133) (vis' := 0x100000000000000000000000018020080200802009c3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 320) (vis' := 0x200802008020080200e03c0f17c1f07c1f07c1f07c1f07c1f1fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 27) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f17c1f07c1f07c1f07c1f07c7f1fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7ffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 533) (vis' := 0x4010040100401004010040702c0b02c0b02c0b00c0300c0f07c1f07c1f07c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 108) (vis' := 0x4010040100401004010040700c0300c0300c0300c0300c0f01c0701c0701c0701c0701c1f03c0f03c0f03c0f03c0f03c3f07c1f07c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_302 : ValidFrom maskA 302 302 0 := by
  refine valid_go (n := 100) (cur' := 100) (vis' := 0x400000000000000000000000040000000200802008020083bfe00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 254) (vis' := 0x40000000000781ff7fdff7fdff00000003fffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 171) (vis' := 0x803fffffffffffffffff00000803fffffffffffffffff00000ff3fffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 22) (cur' := 90) (vis' := 0x803fffffffffffffffff00000803fffffffffffffffff00001ffffffffffffffffffffffbffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_304 : ValidFrom maskA 304 304 0 := by
  refine valid_go (n := 100) (cur' := 135) (vis' := 0x100000000000000000000000010000000000000200b3ffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 317) (vis' := 0x3c7f1ffff00000000000ffffffffffffff00000000000ffffffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 89) (vis' := 0x8ffffffffffffff00000000008ffffffffffffff0000000040fffffffffffffffffdffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_306 : ValidFrom maskA 306 306 0 := by
  refine valid_go (n := 100) (cur' := 230) (vis' := 0x400000000000000000001f7fdff0000000000000000fffffffff000000000000000ffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 157) (vis' := 0x8fffffffff0000000000000008fffffffff0000000200803c0ffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 430) (vis' := 0x401ff7fdff00000000007fdffffffffffff00000000007fdffffffffffff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 71) (cur' := 99) (vis' := 0x7ffff7fdff7fdff00000000007ffffffffffffff000001fffffffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_308 : ValidFrom maskA 308 308 0 := by
  refine valid_go (n := 100) (cur' := 133) (vis' := 0x1000000000000000000000000100000000000000200b9ffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 401) (vis' := 0x3fc0000000000000007fdfffffff0000000000000007fdfffffff00000000000ffffffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 77) (cur' := 99) (vis' := 0x200fffff0000000000000007fffffffff00000000001ffffffffffffff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_315 : ValidFrom maskA 315 315 0 := by
  refine valid_go (n := 100) (cur' := 111) (vis' := 0x8000000000000000000000000800000000002008020080200887ff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 308) (vis' := 0x820000000000003ffffffffffffff0000000200bffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 99) (cur' := 99) (vis' := 0xbffffffffffffff0000000000fffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_317 : ValidFrom maskA 317 317 0 := by
  refine valid_go (n := 100) (cur' := 128) (vis' := 0x200000000000000000000000020000000000000000200bfeffbffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 69) (vis' := 0xbfffffffff000000000000000ffffffffff0000000200fffffffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 39) (cur' := 99) (vis' := 0xbfffffffff000000000000000ffffffffff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_324 : ValidFrom maskA 324 324 0 := by
  refine valid_go (n := 100) (cur' := 111) (vis' := 0x1000000000000000000000000100000000000002008020080210807ff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 243) (vis' := 0x1000000000000000043d074fdff7fdff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 375) (vis' := 0x7c1f3ffffffffffffff000000fffffffffffffffffff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 34) (cur' := 98) (vis' := 0x8fffffffffffffffffff000008fffffffffffffffffff00040ffffffffffffffffffffbffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_326 : ValidFrom maskA 326 326 0 := by
  refine valid_go (n := 100) (cur' := 133) (vis' := 0x40000000000000000000000004000000000000000000200b9ffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 324) (vis' := 0x383e0fffff00000000000ffffffffffffff00000000000ffffffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 74) (cur' := 89) (vis' := 0x8ffffffffffffff00000000008ffffffffffffff0000000040fffffffffffffffffdffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_328 : ValidFrom maskA 328 328 0 := by
  refine valid_go (n := 100) (cur' := 49) (vis' := 0x100000000000000000000000010000000000000000000040ffffffffff00000000003fdffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 250) (vis' := 0x1000000000000000004017f7fdff3fcff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 421) (vis' := 0x3fcfffff00000000007fdffffffffffff00000000007fdffffffffffff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 57) (cur' := 99) (vis' := 0x200ffffffffff00000000007ffffffffffffff000001fffffffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_332 : ValidFrom maskA 332 332 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x100000000000000000000000010000000000000000000000001000000001ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 213) (vis' := 0x1000000000004010040100401104011c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 93) (cur' := 108) (vis' := 0x7c7f1fc7f1fc7f1fcff0004017c7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_337 : ValidFrom maskA 337 337 0 := by
  refine valid_go (n := 100) (cur' := 111) (vis' := 0x20000000000000000000000002000000000000000020080200a0200807ff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 308) (vis' := 0x200000020000000000003ffffffffffffff0000000200bffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 99) (cur' := 99) (vis' := 0xbffffffffffffff0000000000fffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_346 : ValidFrom maskA 346 346 0 := by
  refine valid_go (n := 100) (cur' := 111) (vis' := 0x400000000000000000000000040000000000000000002008024080200807ff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 245) (vis' := 0x4000000000000000000000781c07fdff7fdff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 375) (vis' := 0x7c1f3ffffffffffffff000000fffffffffffffffffff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 34) (cur' := 98) (vis' := 0x8fffffffffffffffffff000008fffffffffffffffffff00040ffffffffffffffffffffbffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_352 : ValidFrom maskA 352 352 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x1000000000000000000000000100000000000000000000000010000000000000c7fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 253) (vis' := 0x100000000000000001005c1f05c1f07c1f07c1f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 43) (cur' := 108) (vis' := 0x1c1f07c1f07c1f07c3f0001005c1f07c1f07c1f07c7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_353 : ValidFrom maskA 353 353 0 := by
  refine valid_go (n := 100) (cur' := 98) (vis' := 0x20000000000000000000000002000000000000000000000000200000000000008ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 234) (vis' := 0x2000000000000000020080200a0200bc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 68) (cur' := 108) (vis' := 0x3c3f0fc3f0fc3f0fc7f000200bc3f0fc3f0fc3f0fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_354 : ValidFrom maskA 354 354 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x40000000000000000000000004000000000000000000000000400000000000001ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 213) (vis' := 0x400000000000000004010040140401004011c7f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 93) (cur' := 108) (vis' := 0x7c7f1fc7f1fc7f1fcff0004017c7f1fc7f1fc7f1fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_363 : ValidFrom maskA 363 363 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x8000000000000000000000000800000000000000000000000080000000000000001ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 231) (vis' := 0x8000000000000000020080300c010040140701c073fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 75) (cur' := 108) (vis' := 0x3c0f07c0f03c0f03c0f03c3f03c0f07c1f07c1f07c1f07dff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_372 : ValidFrom maskA 372 372 0 := by
  refine valid_go (n := 100) (cur' := 95) (vis' := 0x100000000000000000000000010000000000000000000000001000000000000000000f1fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 361) (vis' := 0x100401c0701c0701c0703c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 25) (cur' := 108) (vis' := 0x1c0f03c0f03c0f03c0f03c1f03c0f03c0f03c0f03c0f03c1f03c0f03c0f03c0f03c0f03cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_373 : ValidFrom maskA 373 373 0 := by
  refine valid_go (n := 100) (cur' := 96) (vis' := 0x200000000000000000000000020000000000000000000000002000000000000000000e3fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 263) (vis' := 0x200000000000000000007c1f07c1707c1f07c1f07c1f07c1f07c1f07c1f07c1f07c1ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 54) (cur' := 108) (vis' := 0x3c1f07c1f07c1f07c1f07c3f07c1f07c1f07c1f07c1f07c3f07c1f07c1f07c1f07c1f07cfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_374 : ValidFrom maskA 374 374 0 := by
  refine valid_go (n := 100) (cur' := 97) (vis' := 0x400000000000000000000000040000000000000000000000004000000000000000000c7fffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 291) (vis' := 0x40000000000000000000041f07c0f03c0f03c0f03c0f0fc3f0fc3f0fc3f0fc3f0fc3ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 83) (cur' := 108) (vis' := 0x7c3f0fc3f0fc3f0fc3f0fc7f0fc3f0fc3f0fc3f0fc3f0fc7f0fc3f0fc3f0fc3f0fc3f0fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_375 : ValidFrom maskA 375 375 0 := by
  refine valid_go (n := 100) (cur' := 98) (vis' := 0x8000000000000000000000000800000000000000000000000080000000000000000008ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 241) (vis' := 0x8000000000000000000000300c0100401c07c1f07c1f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 386) (vis' := 0xfc3f0fc3f0fc3f0fc3f0fc3f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7ffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 12) (cur' := 108) (vis' := 0xfc7f1fc7f1fc7f1fc7f1fcff1fc7f1fc7f1fc7f1fc7f1fcff1fc7f1fc7f1fc7f1fc7f1fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_376 : ValidFrom maskA 376 376 0 := by
  refine valid_go (n := 100) (cur' := 99) (vis' := 0x10000000000000000000000001000000000000000000000000100000000000000000001ffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 213) (vis' := 0x100000000000000000000006018020080200802009c3f3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 352) (vis' := 0x1004010c7f1fc7f1fc7f3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 41) (cur' := 108) (vis' := 0x1fcff3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fdff3fcff3fcff3fcff3fcff3fcfffffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_406 : ValidFrom maskA 406 406 0 := by
  refine valid_go (n := 100) (cur' := 220) (vis' := 0x4000000000000000000000000400000000000000000001e7fdff0000000000000000fffffffff000000000000000ffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 147) (vis' := 0x400000000000000008fffffffff0000000000000008fffffffff000000020080340ffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 433) (vis' := 0x41d1f7fdff00000000007fdffffffffffff00000000007fdffffffffffff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 70) (cur' := 99) (vis' := 0x3ffff7fdff7fdff00000000007ffffffffffffff000001fffffffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_408 : ValidFrom maskA 408 408 0 := by
  refine valid_go (n := 100) (cur' := 132) (vis' := 0x10000000000000000000000001000000000000000000000000100000000000000200b8ffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 404) (vis' := 0xe03e00000000000000007fdfffffff0000000000000007fdfffffff00000000000ffffffffffffff0000000000fffffffffffffff) (by rfl) ?_
  refine valid_go (n := 94) (cur' := 99) (vis' := 0x3fffffffff0000000000000007fffffffff00000000001ffffffffffffff0000000200fffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem p_428 : ValidFrom maskA 428 428 0 := by
  refine valid_go (n := 100) (cur' := 48) (vis' := 0x1000000000000000000000000100000000000000000000000010000000000000000000040ffffffffff00000000003fcffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 240) (vis' := 0x10000000000000000000000001000000000000000004017e7fdff3fcff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 100) (cur' := 503) (vis' := 0x401f000000000000000000300fffff00000000007fdffffffffffff00000000007fdffffffffffff000000fffffffffffffffffff00000ffffffffffffffffffff) (by rfl) ?_
  refine valid_go (n := 76) (cur' := 99) (vis' := 0x807fdff000000000000200ffffffffff00000000007ffffffffffffff000001fffffffffffffffffff00200ffffffffffffffffffff7ffffffffffffffffffffffff) (by rfl) ?_
  exact valid_of_finish (by rfl)
private theorem valid_of_mem_listA0 : ∀ x ∈ listA0, ValidFrom maskA x x 0 := by
  intro x hx
  simp only [listA0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_0
  · exact p_1
  · exact p_2
  · exact p_3
  · exact p_4
  · exact p_5
  · exact p_6
  · exact p_7
  · exact p_8
  · exact p_9
  · exact p_10
  · exact p_11
  · exact p_12
  · exact p_13
  · exact p_14
  · exact p_15
  · exact p_16
  · exact p_17
  · exact p_18
  · exact p_19
  · exact p_20
  · exact p_21
  · exact p_22
  · exact p_23
  · exact p_24
  · exact p_25
  · exact p_26
  · exact p_27
  · exact p_28
  · exact p_29
  · exact p_30
  · exact p_31
  · exact p_32
  · exact p_33
  · exact p_34
  · exact p_35
  · exact p_36
  · exact p_37
  · exact p_38
  · exact p_39
  · exact p_40
  · exact p_41
  · exact p_42
  · exact p_43
  · exact p_44
  · exact p_45
  · exact p_46
  · exact p_47
  · exact p_48
  · exact p_49
  · exact p_50
  · exact p_51
  · exact p_52
  · exact p_53
  · exact p_54
private theorem valid_of_mem_listA1 : ∀ x ∈ listA1, ValidFrom maskA x x 0 := by
  intro x hx
  simp only [listA1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_55
  · exact p_56
  · exact p_57
  · exact p_58
  · exact p_59
  · exact p_60
  · exact p_61
  · exact p_62
  · exact p_63
  · exact p_64
  · exact p_65
  · exact p_66
  · exact p_67
  · exact p_68
  · exact p_69
  · exact p_70
  · exact p_71
  · exact p_72
  · exact p_73
  · exact p_74
  · exact p_75
  · exact p_76
  · exact p_77
  · exact p_78
  · exact p_79
  · exact p_80
  · exact p_81
  · exact p_82
  · exact p_83
  · exact p_84
  · exact p_85
  · exact p_86
  · exact p_87
  · exact p_88
  · exact p_89
  · exact p_90
  · exact p_91
  · exact p_92
  · exact p_93
  · exact p_94
  · exact p_95
  · exact p_96
  · exact p_97
  · exact p_98
  · exact p_99
  · exact p_100
  · exact p_101
  · exact p_102
  · exact p_103
  · exact p_104
  · exact p_105
  · exact p_106
  · exact p_107
  · exact p_108
  · exact p_109
private theorem valid_of_mem_listA2 : ∀ x ∈ listA2, ValidFrom maskA x x 0 := by
  intro x hx
  simp only [listA2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_115
  · exact p_117
  · exact p_118
  · exact p_119
  · exact p_120
  · exact p_124
  · exact p_126
  · exact p_128
  · exact p_129
  · exact p_130
  · exact p_132
  · exact p_137
  · exact p_138
  · exact p_139
  · exact p_140
  · exact p_141
  · exact p_146
  · exact p_148
  · exact p_149
  · exact p_150
  · exact p_152
  · exact p_153
  · exact p_154
  · exact p_158
  · exact p_159
  · exact p_160
  · exact p_161
  · exact p_162
  · exact p_163
  · exact p_168
  · exact p_169
  · exact p_170
  · exact p_172
  · exact p_173
  · exact p_174
  · exact p_175
  · exact p_176
  · exact p_178
  · exact p_179
  · exact p_180
  · exact p_181
  · exact p_182
  · exact p_183
  · exact p_184
  · exact p_185
  · exact p_189
  · exact p_190
  · exact p_191
  · exact p_192
  · exact p_193
  · exact p_194
  · exact p_195
  · exact p_196
  · exact p_202
  · exact p_204
private theorem valid_of_mem_listA3 : ∀ x ∈ listA3, ValidFrom maskA x x 0 := by
  intro x hx
  simp only [listA3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p_206
  · exact p_208
  · exact p_215
  · exact p_217
  · exact p_218
  · exact p_224
  · exact p_226
  · exact p_228
  · exact p_232
  · exact p_237
  · exact p_238
  · exact p_246
  · exact p_252
  · exact p_253
  · exact p_254
  · exact p_258
  · exact p_263
  · exact p_272
  · exact p_273
  · exact p_274
  · exact p_275
  · exact p_276
  · exact p_278
  · exact p_291
  · exact p_292
  · exact p_293
  · exact p_294
  · exact p_295
  · exact p_296
  · exact p_302
  · exact p_304
  · exact p_306
  · exact p_308
  · exact p_315
  · exact p_317
  · exact p_324
  · exact p_326
  · exact p_328
  · exact p_332
  · exact p_337
  · exact p_346
  · exact p_352
  · exact p_353
  · exact p_354
  · exact p_363
  · exact p_372
  · exact p_373
  · exact p_374
  · exact p_375
  · exact p_376
  · exact p_406
  · exact p_408
  · exact p_428
private theorem valid_of_mem_listA : ∀ x ∈ listA, ValidFrom maskA x x 0 := by
  intro x hx
  simp only [listA, List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · exact valid_of_mem_listA0 x h
  · exact valid_of_mem_listA1 x h
  · exact valid_of_mem_listA2 x h
  · exact valid_of_mem_listA3 x h

end OMA_A261725_H2

theorem OMA.solution : OMA.R_oeis_a261725_R2_H2_R1.H2 := by
  refine ⟨OMA_A261725_H2.listA.toFinset, ?_, ?_⟩
  · rw [List.mem_toFinset]
    decide
  · intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨f, b, hf0, hfb, _, hfi, hfa, hfm, hfc, hfch⟩ := OMA_A261725_H2.valid_of_mem_listA x hx
    refine ⟨f, b, ⟨hfb, hfi, hfa, ?_⟩, hf0, ?_, ?_⟩
    · intro i hi y hy hne
      exact hfm i hi y hy (OMA_A261725_H2.hasBit_zero y) hne
    · intro m hm
      rcases hfc m hm with h0 | hex
      · rw [OMA_A261725_H2.hasBit_zero] at h0; cases h0
      · exact hex
    · intro i hi hch
      rw [List.mem_toFinset]
      exact OMA_A261725_H2.mem_listA_of_hasBit_maskA (f i) (hfch i hi hch)

