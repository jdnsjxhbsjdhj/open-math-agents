import OMAReductions.R_opg_p_vs_np_R11

/-!
# Head-oblivious single-tape Turing machine simulation via expanding sweeps

We prove `OMA.R_opg_p_vs_np_R11.H2`: every deterministic single-tape polynomial-time decider
`(s, a, δ, acc, p)` can be simulated in polynomial time `p' = 2 p² + 6 p + 4` by a head-oblivious
single-tape Turing machine whose head position at every step `t` is completely independent of the
input `x`.

Construction:
- Expand the tape alphabet to `5 * (a + 3)` storing `(sym, tag)` where `tag ∈ Fin 5` encodes
  `{NONE, HEAD, MR, LM, RM}` with `NONE = 0`, so `init' x i = encSym (init x i) 0`.
- Expand the state space to `10 * (s + 1)` storing `(phase, q)` where `phase ∈ Fin 10` controls
  a 4-step initialization followed by expanding sweeps `k = 0, 1, 2, ...` of exact length
  `4 * k + 8`.
- At the start of sweep `k` (step `2k² + 6k + 4`), the tape carries `LM` at `-(k+1)`, `RM` at
  `+(k+1)`, and `HEAD` at the simulated head `h_k ∈ [-k, k]`, while the physical head stands at
  `+(k+1)` in `(SCAN_L, q_k)`.
- Sweep `k` walks strictly left across `2k + 3` cells to `-(k+2)` (simulating `δ` at `HEAD`,
  handling leftward moves immediately and tagging rightward moves with `MR`), places `LM` at
  `-(k+2)` (1 step), walks strictly right across `2k + 3` cells to `+(k+2)` (completing any `MR`
  head move), and places `RM` at `+(k+2)` (1 step).
- After `T = p.eval |x|` sweeps (step `2T² + 6T + 4`), the machine is in `(SCAN_L, q_T)`, so
  `acc' (phase, q) = acc q` recovers `L x`, and the head trajectory depends only on `t`.
-/

namespace OMA.P_opg_p_vs_np_R11_H2

private abbrev tagNONE : Fin 5 := 0
private abbrev tagHEAD : Fin 5 := 1
private abbrev tagMR   : Fin 5 := 2
private abbrev tagLM   : Fin 5 := 3
private abbrev tagRM   : Fin 5 := 4

private abbrev phINIT0  : Fin 10 := 0
private abbrev phINIT1  : Fin 10 := 1
private abbrev phINIT2  : Fin 10 := 2
private abbrev phINIT3  : Fin 10 := 3
private abbrev phSCAN_L : Fin 10 := 4
private abbrev phPUT_L  : Fin 10 := 5
private abbrev phSET_LM : Fin 10 := 6
private abbrev phSCAN_R : Fin 10 := 7
private abbrev phPUT_R  : Fin 10 := 8
private abbrev phSET_RM : Fin 10 := 9

private abbrev dirL : Fin 3 := 0
private abbrev dirS : Fin 3 := 1
private abbrev dirR : Fin 3 := 2

private def encSym {a : ℕ} (sym : Fin (a + 3)) (tag : Fin 5) : Fin (5 * a + 12 + 3) :=
  ⟨tag.val * (a + 3) + sym.val, by
    have h1 := sym.isLt
    have h2 := tag.isLt
    have h3 : tag.val ≤ 4 := by omega
    have h4 : tag.val * (a + 3) ≤ 4 * (a + 3) := Nat.mul_le_mul_right (a + 3) h3
    omega⟩

private def decSym {a : ℕ} (c : Fin (5 * a + 12 + 3)) : Fin (a + 3) :=
  ⟨c.val % (a + 3), Nat.mod_lt _ (by omega)⟩

private def decTag {a : ℕ} (c : Fin (5 * a + 12 + 3)) : Fin 5 :=
  ⟨c.val / (a + 3), Nat.div_lt_of_lt_mul (by have := c.isLt; omega)⟩

private lemma decSym_encSym {a : ℕ} (sym : Fin (a + 3)) (tag : Fin 5) :
    decSym (encSym sym tag) = sym := by
  apply Fin.ext
  simp only [decSym, encSym]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt sym.isLt]

private lemma decTag_encSym {a : ℕ} (sym : Fin (a + 3)) (tag : Fin 5) :
    decTag (encSym sym tag) = tag := by
  apply Fin.ext
  simp only [decTag, encSym]
  rw [mul_comm tag.val (a + 3), Nat.mul_add_div (by omega : 0 < a + 3),
    Nat.div_eq_of_lt sym.isLt, add_zero]

private lemma encSym_zero_zero (a : ℕ) :
    encSym (0 : Fin (a + 3)) tagNONE = (0 : Fin (5 * a + 12 + 3)) := by
  apply Fin.ext
  simp [encSym]

private lemma encSym_one_zero (a : ℕ) :
    encSym (1 : Fin (a + 3)) tagNONE = (1 : Fin (5 * a + 12 + 3)) := by
  apply Fin.ext
  change 0 * (a + 3) + 1 % (a + 3) = 1 % (5 * a + 12 + 3)
  rw [zero_mul, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma encSym_two_zero (a : ℕ) :
    encSym (2 : Fin (a + 3)) tagNONE = (2 : Fin (5 * a + 12 + 3)) := by
  apply Fin.ext
  change 0 * (a + 3) + 2 % (a + 3) = 2 % (5 * a + 12 + 3)
  rw [zero_mul, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private def encSt {s : ℕ} (ph : Fin 10) (q : Fin (s + 1)) : Fin (10 * s + 9 + 1) :=
  ⟨ph.val * (s + 1) + q.val, by
    have h1 := q.isLt
    have h2 := ph.isLt
    have h3 : ph.val ≤ 9 := by omega
    have h4 : ph.val * (s + 1) ≤ 9 * (s + 1) := Nat.mul_le_mul_right (s + 1) h3
    omega⟩

private def decPh {s : ℕ} (st : Fin (10 * s + 9 + 1)) : Fin 10 :=
  ⟨st.val / (s + 1), Nat.div_lt_of_lt_mul (by have := st.isLt; omega)⟩

private def decQ {s : ℕ} (st : Fin (10 * s + 9 + 1)) : Fin (s + 1) :=
  ⟨st.val % (s + 1), Nat.mod_lt _ (by omega)⟩

private lemma decPh_encSt {s : ℕ} (ph : Fin 10) (q : Fin (s + 1)) :
    decPh (encSt ph q) = ph := by
  apply Fin.ext
  simp only [decPh, encSt]
  rw [mul_comm ph.val (s + 1), Nat.mul_add_div (by omega : 0 < s + 1),
    Nat.div_eq_of_lt q.isLt, add_zero]

private lemma decQ_encSt {s : ℕ} (ph : Fin 10) (q : Fin (s + 1)) :
    decQ (encSt ph q) = q := by
  apply Fin.ext
  simp only [decQ, encSt]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.isLt]

private lemma encSt_zero_zero (s : ℕ) :
    encSt phINIT0 (0 : Fin (s + 1)) = (0 : Fin (10 * s + 9 + 1)) := by
  apply Fin.ext
  simp [encSt]

private def mkTape {a : ℕ} (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) :
    ℤ → Fin (5 * a + 12 + 3) :=
  fun i => encSym (tp i) (tags i)

private lemma update_mkTape {a : ℕ} (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5)
    (i : ℤ) (sym' : Fin (a + 3)) (tag' : Fin 5) :
    Function.update (mkTape tp tags) i (encSym sym' tag') =
      mkTape (Function.update tp i sym') (Function.update tags i tag') := by
  ext j
  by_cases h : j = i
  · subst h; simp [mkTape]
  · simp [mkTape, h]

private lemma update_mkTape_same {a : ℕ} (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5)
    (i : ℤ) :
    Function.update (mkTape tp tags) i (encSym (tp i) (tags i)) = mkTape tp tags := by
  ext j
  by_cases h : j = i
  · subst h; simp [mkTape]
  · simp [mkTape, h]

private def simDelta {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (st : Fin (10 * s + 9 + 1)) (c : Fin (5 * a + 12 + 3)) :
    Fin (10 * s + 9 + 1) × Fin (5 * a + 12 + 3) × Fin 3 :=
  let ph := decPh st
  let q := decQ st
  let sym := decSym c
  let tag := decTag c
  if ph = phINIT0 then
    (encSt phINIT1 q, encSym sym tagHEAD, dirL)
  else if ph = phINIT1 then
    (encSt phINIT2 q, encSym sym tagLM, dirR)
  else if ph = phINIT2 then
    (encSt phINIT3 q, encSym sym tag, dirR)
  else if ph = phINIT3 then
    (encSt phSCAN_L q, encSym sym tagRM, dirS)
  else if ph = phSCAN_L then
    if tag = tagHEAD then
      let r := δ q sym
      if r.2.2 = dirL then
        (encSt phPUT_L r.1, encSym r.2.1 tagNONE, dirL)
      else if r.2.2 = dirS then
        (encSt phSCAN_L r.1, encSym r.2.1 tagHEAD, dirL)
      else
        (encSt phSCAN_L r.1, encSym r.2.1 tagMR, dirL)
    else if tag = tagLM then
      (encSt phSET_LM q, encSym sym tagNONE, dirL)
    else
      (encSt phSCAN_L q, encSym sym tag, dirL)
  else if ph = phPUT_L then
    if tag = tagLM then
      (encSt phSET_LM q, encSym sym tagHEAD, dirL)
    else
      (encSt phSCAN_L q, encSym sym tagHEAD, dirL)
  else if ph = phSET_LM then
    (encSt phSCAN_R q, encSym sym tagLM, dirR)
  else if ph = phSCAN_R then
    if tag = tagMR then
      (encSt phPUT_R q, encSym sym tagNONE, dirR)
    else if tag = tagRM then
      (encSt phSET_RM q, encSym sym tagNONE, dirR)
    else
      (encSt phSCAN_R q, encSym sym tag, dirR)
  else if ph = phPUT_R then
    if tag = tagRM then
      (encSt phSET_RM q, encSym sym tagHEAD, dirR)
    else
      (encSt phSCAN_R q, encSym sym tagHEAD, dirR)
  else
    (encSt phSCAN_L q, encSym sym tagRM, dirS)

private def simStep {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (c : Fin (10 * s + 9 + 1) × (ℤ → Fin (5 * a + 12 + 3)) × ℤ) :=
  let r := simDelta δ c.1 (c.2.1 c.2.2)
  (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)

private def origStep {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (c : Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ) :=
  let r := δ c.1 (c.2.1 c.2.2)
  (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)

private def readyTags (k : ℕ) (h : ℤ) : ℤ → Fin 5 :=
  fun i =>
    if i = -((k : ℤ) + 1) then tagLM
    else if i = (k : ℤ) + 1 then tagRM
    else if i = h then tagHEAD
    else tagNONE

private def sweepStart (k : ℕ) : ℕ :=
  2 * k ^ 2 + 6 * k + 4

private lemma sweepStart_succ (k : ℕ) :
    sweepStart (k + 1) = sweepStart k + (4 * k + 8) := by
  unfold sweepStart
  ring

private def sweepPos (k j : ℕ) : ℤ :=
  if j ≤ 2 * k + 3 then
    (k : ℤ) + 1 - (j : ℤ)
  else if j ≤ 4 * k + 7 then
    -((k : ℤ) + 2) + ((j - (2 * k + 3) : ℕ) : ℤ)
  else
    (k : ℤ) + 2

private lemma walk_const {α β : Type*} (f : α × β × ℤ → α × β × ℤ)
    (st : α) (tp : β) (p0 Δ : ℤ) (m : ℕ)
    (hstep : ∀ i : ℕ, i < m → f (st, tp, p0 + (i : ℤ) * Δ) = (st, tp, p0 + ((i + 1 : ℕ) : ℤ) * Δ)) :
    ∀ j : ℕ, j ≤ m → f^[j] (st, tp, p0) = (st, tp, p0 + (j : ℤ) * Δ) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact hstep j (by omega)

private lemma simStep_scanL_skip {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (h1 : tags pos ≠ tagHEAD) (h2 : tags pos ≠ tagLM) :
    simStep δ (encSt phSCAN_L q, mkTape tp tags, pos) =
      (encSt phSCAN_L q, mkTape tp tags, pos - 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym]
  have hp0 : phSCAN_L ≠ phINIT0 := by decide
  have hp1 : phSCAN_L ≠ phINIT1 := by decide
  have hp2 : phSCAN_L ≠ phINIT2 := by decide
  have hp3 : phSCAN_L ≠ phINIT3 := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, ↓reduceIte, if_neg h1, if_neg h2]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact update_mkTape_same tp tags pos
  · change pos + (0 : ℤ) - 1 = pos - 1; omega

private lemma simStep_scanR_skip {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (h1 : tags pos ≠ tagMR) (h2 : tags pos ≠ tagRM) :
    simStep δ (encSt phSCAN_R q, mkTape tp tags, pos) =
      (encSt phSCAN_R q, mkTape tp tags, pos + 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym]
  have hp0 : phSCAN_R ≠ phINIT0 := by decide
  have hp1 : phSCAN_R ≠ phINIT1 := by decide
  have hp2 : phSCAN_R ≠ phINIT2 := by decide
  have hp3 : phSCAN_R ≠ phINIT3 := by decide
  have hp4 : phSCAN_R ≠ phSCAN_L := by decide
  have hp5 : phSCAN_R ≠ phPUT_L := by decide
  have hp6 : phSCAN_R ≠ phSET_LM := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, if_neg hp4, if_neg hp5, if_neg hp6,
    ↓reduceIte, if_neg h1, if_neg h2]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact update_mkTape_same tp tags pos
  · change pos + (2 : ℤ) - 1 = pos + 1; omega

private lemma simStep_scanL_lm {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (hlm : tags pos = tagLM) :
    simStep δ (encSt phSCAN_L q, mkTape tp tags, pos) =
      (encSt phSET_LM q, mkTape tp (Function.update tags pos tagNONE), pos - 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym, hlm]
  have hp0 : phSCAN_L ≠ phINIT0 := by decide
  have hp1 : phSCAN_L ≠ phINIT1 := by decide
  have hp2 : phSCAN_L ≠ phINIT2 := by decide
  have hp3 : phSCAN_L ≠ phINIT3 := by decide
  have ht : tagLM ≠ tagHEAD := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, ↓reduceIte, if_neg ht]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [update_mkTape, Function.update_eq_self]
  · change pos + (0 : ℤ) - 1 = pos - 1; omega

private lemma simStep_setLM {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ) :
    simStep δ (encSt phSET_LM q, mkTape tp tags, pos) =
      (encSt phSCAN_R q, mkTape tp (Function.update tags pos tagLM), pos + 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym]
  have hp0 : phSET_LM ≠ phINIT0 := by decide
  have hp1 : phSET_LM ≠ phINIT1 := by decide
  have hp2 : phSET_LM ≠ phINIT2 := by decide
  have hp3 : phSET_LM ≠ phINIT3 := by decide
  have hp4 : phSET_LM ≠ phSCAN_L := by decide
  have hp5 : phSET_LM ≠ phPUT_L := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, if_neg hp4, if_neg hp5, ↓reduceIte]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [update_mkTape, Function.update_eq_self]
  · change pos + (2 : ℤ) - 1 = pos + 1; omega

private lemma simStep_scanR_rm {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (hrm : tags pos = tagRM) :
    simStep δ (encSt phSCAN_R q, mkTape tp tags, pos) =
      (encSt phSET_RM q, mkTape tp (Function.update tags pos tagNONE), pos + 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym, hrm]
  have hp0 : phSCAN_R ≠ phINIT0 := by decide
  have hp1 : phSCAN_R ≠ phINIT1 := by decide
  have hp2 : phSCAN_R ≠ phINIT2 := by decide
  have hp3 : phSCAN_R ≠ phINIT3 := by decide
  have hp4 : phSCAN_R ≠ phSCAN_L := by decide
  have hp5 : phSCAN_R ≠ phPUT_L := by decide
  have hp6 : phSCAN_R ≠ phSET_LM := by decide
  have ht : tagRM ≠ tagMR := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, if_neg hp4, if_neg hp5, if_neg hp6,
    ↓reduceIte, if_neg ht]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [update_mkTape, Function.update_eq_self]
  · change pos + (2 : ℤ) - 1 = pos + 1; omega

private lemma simStep_setRM {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ) :
    simStep δ (encSt phSET_RM q, mkTape tp tags, pos) =
      (encSt phSCAN_L q, mkTape tp (Function.update tags pos tagRM), pos) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym]
  have hp0 : phSET_RM ≠ phINIT0 := by decide
  have hp1 : phSET_RM ≠ phINIT1 := by decide
  have hp2 : phSET_RM ≠ phINIT2 := by decide
  have hp3 : phSET_RM ≠ phINIT3 := by decide
  have hp4 : phSET_RM ≠ phSCAN_L := by decide
  have hp5 : phSET_RM ≠ phPUT_L := by decide
  have hp6 : phSET_RM ≠ phSET_LM := by decide
  have hp7 : phSET_RM ≠ phSCAN_R := by decide
  have hp8 : phSET_RM ≠ phPUT_R := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, if_neg hp4, if_neg hp5, if_neg hp6,
    if_neg hp7, if_neg hp8]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [update_mkTape, Function.update_eq_self]
  · change pos + (1 : ℤ) - 1 = pos; omega

private lemma simStep_putL_lm {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (hlm : tags pos = tagLM) :
    simStep δ (encSt phPUT_L q, mkTape tp tags, pos) =
      (encSt phSET_LM q, mkTape tp (Function.update tags pos tagHEAD), pos - 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym, hlm]
  have hp0 : phPUT_L ≠ phINIT0 := by decide
  have hp1 : phPUT_L ≠ phINIT1 := by decide
  have hp2 : phPUT_L ≠ phINIT2 := by decide
  have hp3 : phPUT_L ≠ phINIT3 := by decide
  have hp4 : phPUT_L ≠ phSCAN_L := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, if_neg hp4, ↓reduceIte]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [update_mkTape, Function.update_eq_self]
  · change pos + (0 : ℤ) - 1 = pos - 1; omega

private lemma simStep_putL_other {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (hnot : tags pos ≠ tagLM) :
    simStep δ (encSt phPUT_L q, mkTape tp tags, pos) =
      (encSt phSCAN_L q, mkTape tp (Function.update tags pos tagHEAD), pos - 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym]
  have hp0 : phPUT_L ≠ phINIT0 := by decide
  have hp1 : phPUT_L ≠ phINIT1 := by decide
  have hp2 : phPUT_L ≠ phINIT2 := by decide
  have hp3 : phPUT_L ≠ phINIT3 := by decide
  have hp4 : phPUT_L ≠ phSCAN_L := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, if_neg hp4, ↓reduceIte, if_neg hnot]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [update_mkTape, Function.update_eq_self]
  · change pos + (0 : ℤ) - 1 = pos - 1; omega

private lemma simStep_scanR_mr {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (hmr : tags pos = tagMR) :
    simStep δ (encSt phSCAN_R q, mkTape tp tags, pos) =
      (encSt phPUT_R q, mkTape tp (Function.update tags pos tagNONE), pos + 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym, hmr]
  have hp0 : phSCAN_R ≠ phINIT0 := by decide
  have hp1 : phSCAN_R ≠ phINIT1 := by decide
  have hp2 : phSCAN_R ≠ phINIT2 := by decide
  have hp3 : phSCAN_R ≠ phINIT3 := by decide
  have hp4 : phSCAN_R ≠ phSCAN_L := by decide
  have hp5 : phSCAN_R ≠ phPUT_L := by decide
  have hp6 : phSCAN_R ≠ phSET_LM := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, if_neg hp4, if_neg hp5, if_neg hp6,
    ↓reduceIte]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [update_mkTape, Function.update_eq_self]
  · change pos + (2 : ℤ) - 1 = pos + 1; omega

private lemma simStep_putR_rm {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (hrm : tags pos = tagRM) :
    simStep δ (encSt phPUT_R q, mkTape tp tags, pos) =
      (encSt phSET_RM q, mkTape tp (Function.update tags pos tagHEAD), pos + 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym, hrm]
  have hp0 : phPUT_R ≠ phINIT0 := by decide
  have hp1 : phPUT_R ≠ phINIT1 := by decide
  have hp2 : phPUT_R ≠ phINIT2 := by decide
  have hp3 : phPUT_R ≠ phINIT3 := by decide
  have hp4 : phPUT_R ≠ phSCAN_L := by decide
  have hp5 : phPUT_R ≠ phPUT_L := by decide
  have hp6 : phPUT_R ≠ phSET_LM := by decide
  have hp7 : phPUT_R ≠ phSCAN_R := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, if_neg hp4, if_neg hp5, if_neg hp6,
    if_neg hp7, ↓reduceIte]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [update_mkTape, Function.update_eq_self]
  · change pos + (2 : ℤ) - 1 = pos + 1; omega

private lemma simStep_putR_other {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (hnot : tags pos ≠ tagRM) :
    simStep δ (encSt phPUT_R q, mkTape tp tags, pos) =
      (encSt phSCAN_R q, mkTape tp (Function.update tags pos tagHEAD), pos + 1) := by
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym]
  have hp0 : phPUT_R ≠ phINIT0 := by decide
  have hp1 : phPUT_R ≠ phINIT1 := by decide
  have hp2 : phPUT_R ≠ phINIT2 := by decide
  have hp3 : phPUT_R ≠ phINIT3 := by decide
  have hp4 : phPUT_R ≠ phSCAN_L := by decide
  have hp5 : phPUT_R ≠ phPUT_L := by decide
  have hp6 : phPUT_R ≠ phSET_LM := by decide
  have hp7 : phPUT_R ≠ phSCAN_R := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, if_neg hp4, if_neg hp5, if_neg hp6,
    if_neg hp7, ↓reduceIte, if_neg hnot]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [update_mkTape, Function.update_eq_self]
  · change pos + (2 : ℤ) - 1 = pos + 1; omega

private lemma simStep_scanL_head {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (tags : ℤ → Fin 5) (pos : ℤ)
    (hhead : tags pos = tagHEAD) :
    let r := δ q (tp pos)
    simStep δ (encSt phSCAN_L q, mkTape tp tags, pos) =
      if r.2.2 = dirL then
        (encSt phPUT_L r.1, mkTape (Function.update tp pos r.2.1) (Function.update tags pos tagNONE), pos - 1)
      else if r.2.2 = dirS then
        (encSt phSCAN_L r.1, mkTape (Function.update tp pos r.2.1) (Function.update tags pos tagHEAD), pos - 1)
      else
        (encSt phSCAN_L r.1, mkTape (Function.update tp pos r.2.1) (Function.update tags pos tagMR), pos - 1) := by
  dsimp only
  unfold simStep simDelta
  simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym, hhead]
  have hp0 : phSCAN_L ≠ phINIT0 := by decide
  have hp1 : phSCAN_L ≠ phINIT1 := by decide
  have hp2 : phSCAN_L ≠ phINIT2 := by decide
  have hp3 : phSCAN_L ≠ phINIT3 := by decide
  simp only [if_neg hp0, if_neg hp1, if_neg hp2, if_neg hp3, ↓reduceIte]
  split_ifs
  · refine Prod.ext rfl (Prod.ext (update_mkTape tp tags pos _ _) ?_)
    change pos + (0 : ℤ) - 1 = pos - 1; omega
  · refine Prod.ext rfl (Prod.ext (update_mkTape tp tags pos _ _) ?_)
    change pos + (0 : ℤ) - 1 = pos - 1; omega
  · refine Prod.ext rfl (Prod.ext (update_mkTape tp tags pos _ _) ?_)
    change pos + (0 : ℤ) - 1 = pos - 1; omega

private lemma left_sweep {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (k : ℕ) (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (h : ℤ)
    (hlo : -(k : ℤ) ≤ h) (hhi : h ≤ (k : ℤ)) :
    let r := δ q (tp h)
    let tp' := Function.update tp h r.2.1
    let h' := h + (r.2.2.val : ℤ) - 1
    let midTags : ℤ → Fin 5 :=
      if r.2.2 = dirR then
        fun i => if i = (k : ℤ) + 1 then tagRM else if i = h then tagMR else tagNONE
      else
        fun i => if i = (k : ℤ) + 1 then tagRM else if i = h' then tagHEAD else tagNONE
    (∀ j : ℕ, j ≤ 2 * k + 3 →
      ((simStep δ)^[j] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1)).2.2 =
        (k : ℤ) + 1 - (j : ℤ)) ∧
    (simStep δ)^[2 * k + 3] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
      (encSt phSET_LM r.1, mkTape tp' midTags, -((k : ℤ) + 2)) := by
  dsimp only
  set r := δ q (tp h)
  set tp' := Function.update tp h r.2.1
  set h' := h + (r.2.2.val : ℤ) - 1
  let d : ℕ := ((k : ℤ) + 1 - h).toNat
  have hd_eq : (d : ℤ) = (k : ℤ) + 1 - h := Int.toNat_of_nonneg (by omega)
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ 2 * k + 1 := by omega
  -- Segment 1: j ≤ d, walk from k+1 down to h
  have hseg1 : ∀ j : ℕ, j ≤ d →
      (simStep δ)^[j] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
        (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1 - (j : ℤ)) := by
    have hw := walk_const (simStep δ) (encSt phSCAN_L q) (mkTape tp (readyTags k h))
      ((k : ℤ) + 1) (-1) d (fun i hi => by
        have hpos : (k : ℤ) + 1 + (i : ℤ) * -1 = (k : ℤ) + 1 - (i : ℤ) := by ring
        have hpos1 : (k : ℤ) + 1 + ((i + 1 : ℕ) : ℤ) * -1 = (k : ℤ) + 1 - (i : ℤ) - 1 := by
          push_cast; ring
        rw [hpos, hpos1]
        apply simStep_scanL_skip
        · unfold readyTags
          split_ifs <;> first | decide | omega
        · unfold readyTags
          split_ifs <;> first | decide | omega)
    intro j hj
    have := hw j hj
    have hpos : (k : ℤ) + 1 + (j : ℤ) * -1 = (k : ℤ) + 1 - (j : ℤ) := by ring
    rwa [hpos] at this
  -- Step d → d + 1 at h
  have hready_h : readyTags k h h = tagHEAD := by
    unfold readyTags
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hstep_d :
      (simStep δ)^[d + 1] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
        simStep δ (encSt phSCAN_L q, mkTape tp (readyTags k h), h) := by
    rw [Function.iterate_succ_apply', hseg1 d le_rfl]
    have : (k : ℤ) + 1 - (d : ℤ) = h := by omega
    rw [this]
  have hhead_step := simStep_scanL_head δ q tp (readyTags k h) h hready_h
  dsimp only at hhead_step
  have hdir_cases : r.2.2 = dirL ∨ r.2.2 = dirS ∨ r.2.2 = dirR := by
    have hlt := r.2.2.isLt
    rcases (by omega : r.2.2.val = 0 ∨ r.2.2.val = 1 ∨ r.2.2.val = 2) with h0 | h1 | h2
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Fin.ext h2))
  -- Handle each of the 3 directions
  rcases hdir_cases with hdir | hdir | hdir
  · -- Case dirL: h' = h - 1
    have hdir_neR : r.2.2 ≠ dirR := by rw [hdir]; decide
    have hh'_eq : h' = h - 1 := by dsimp only [h']; rw [hdir]; change h + (0 : ℤ) - 1 = h - 1; omega
    have hst_d1 : (simStep δ)^[d + 1] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
        (encSt phPUT_L r.1, mkTape tp' (Function.update (readyTags k h) h tagNONE), h - 1) := by
      rw [hstep_d, hhead_step, if_pos (show (δ q (tp h)).2.2 = dirL from hdir)]
    let tags1 := Function.update (readyTags k h) h tagNONE
    by_cases hwall : h = -(k : ℤ)
    · -- d + 1 = 2 * k + 2, so h - 1 = -(k + 1) has tagLM!
      have hd_eq2 : d + 1 = 2 * k + 2 := by omega
      have htags1_lm : tags1 (h - 1) = tagLM := by
        dsimp only [tags1]
        rw [Function.update_of_ne (by omega)]
        unfold readyTags
        rw [if_pos (by omega)]
      have hst_end : (simStep δ)^[2 * k + 3] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
          (encSt phSET_LM r.1, mkTape tp' (Function.update tags1 (h - 1) tagHEAD), -((k : ℤ) + 2)) := by
        rw [show 2 * k + 3 = (d + 1) + 1 by omega, Function.iterate_succ_apply', hst_d1,
          simStep_putL_lm δ r.1 tp' tags1 (h - 1) htags1_lm]
        refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      have hmid_eq : Function.update tags1 (h - 1) tagHEAD =
          (fun i => if i = (k : ℤ) + 1 then tagRM else if i = h' then tagHEAD else tagNONE) := by
        ext i
        dsimp only [tags1]
        by_cases hi1 : i = h - 1
        · subst hi1
          rw [Function.update_self, if_neg (by omega), if_pos (by omega)]
        · rw [Function.update_of_ne hi1]
          by_cases hi2 : i = h
          · subst hi2
            rw [Function.update_self, if_neg (by omega), if_neg (by omega)]
          · rw [Function.update_of_ne hi2]
            unfold readyTags
            rw [if_neg (by omega)]
            by_cases hi3 : i = (k : ℤ) + 1
            · rw [if_pos hi3, if_pos hi3]
            · rw [if_neg hi3, if_neg hi3, if_neg hi2, if_neg (by omega)]
      constructor
      · intro j hj
        by_cases hj1 : j ≤ d
        · rw [hseg1 j hj1]
        · by_cases hj2 : j = d + 1
          · rw [hj2, hst_d1]; dsimp only; omega
          · have hj3 : j = 2 * k + 3 := by omega
            rw [hj3, hst_end]; dsimp only; omega
      · rw [if_neg hdir_neR, hst_end, hmid_eq]
    · -- h > -k, so d + 1 < 2 * k + 2 and cell h - 1 has tagNONE
      have htags1_notlm : tags1 (h - 1) ≠ tagLM := by
        dsimp only [tags1]
        rw [Function.update_of_ne (by omega)]
        unfold readyTags
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        decide
      let tags2 := Function.update tags1 (h - 1) tagHEAD
      have hst_d2 : (simStep δ)^[d + 2] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
          (encSt phSCAN_L r.1, mkTape tp' tags2, h - 2) := by
        rw [show d + 2 = (d + 1) + 1 by omega, Function.iterate_succ_apply', hst_d1,
          simStep_putL_other δ r.1 tp' tags1 (h - 1) htags1_notlm]
        refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      let rem : ℕ := 2 * k + 2 - (d + 2)
      have hseg2 : ∀ m : ℕ, m ≤ rem →
          (simStep δ)^[m] (encSt phSCAN_L r.1, mkTape tp' tags2, h - 2) =
            (encSt phSCAN_L r.1, mkTape tp' tags2, h - 2 - (m : ℤ)) := by
        have hw := walk_const (simStep δ) (encSt phSCAN_L r.1) (mkTape tp' tags2)
          (h - 2) (-1) rem (fun i hi => by
            have hpos : h - 2 + (i : ℤ) * -1 = h - 2 - (i : ℤ) := by ring
            have hpos1 : h - 2 + ((i + 1 : ℕ) : ℤ) * -1 = h - 2 - (i : ℤ) - 1 := by
              push_cast; ring
            rw [hpos, hpos1]
            have htag_none : tags2 (h - 2 - (i : ℤ)) = tagNONE := by
              dsimp only [tags2, tags1]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              unfold readyTags
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            apply simStep_scanL_skip
            · rw [htag_none]; decide
            · rw [htag_none]; decide)
        intro m hm
        have := hw m hm
        have hpos : h - 2 + (m : ℤ) * -1 = h - 2 - (m : ℤ) := by ring
        rwa [hpos] at this
      have htags2_lm : tags2 (-((k : ℤ) + 1)) = tagLM := by
        dsimp only [tags2, tags1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        unfold readyTags
        rw [if_pos rfl]
      have hst_2k2 : (simStep δ)^[2 * k + 2] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
          (encSt phSCAN_L r.1, mkTape tp' tags2, -((k : ℤ) + 1)) := by
        rw [show 2 * k + 2 = rem + (d + 2) by omega, Function.iterate_add_apply, hst_d2,
          hseg2 rem le_rfl]
        refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      have hst_end : (simStep δ)^[2 * k + 3] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
          (encSt phSET_LM r.1, mkTape tp' (Function.update tags2 (-((k : ℤ) + 1)) tagNONE), -((k : ℤ) + 2)) := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Function.iterate_succ_apply', hst_2k2,
          simStep_scanL_lm δ r.1 tp' tags2 (-((k : ℤ) + 1)) htags2_lm]
        refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      have hmid_eq : Function.update tags2 (-((k : ℤ) + 1)) tagNONE =
          (fun i => if i = (k : ℤ) + 1 then tagRM else if i = h' then tagHEAD else tagNONE) := by
        ext i
        dsimp only [tags2, tags1]
        by_cases hi0 : i = -((k : ℤ) + 1)
        · subst hi0
          rw [Function.update_self, if_neg (by omega), if_neg (by omega)]
        · rw [Function.update_of_ne hi0]
          by_cases hi1 : i = h - 1
          · subst hi1
            rw [Function.update_self, if_neg (by omega), if_pos (by omega)]
          · rw [Function.update_of_ne hi1]
            by_cases hi2 : i = h
            · subst hi2
              rw [Function.update_self, if_neg (by omega), if_neg (by omega)]
            · rw [Function.update_of_ne hi2]
              unfold readyTags
              rw [if_neg hi0]
              by_cases hi3 : i = (k : ℤ) + 1
              · rw [if_pos hi3, if_pos hi3]
              · rw [if_neg hi3, if_neg hi3, if_neg hi2, if_neg (by omega)]
      constructor
      · intro j hj
        by_cases hj1 : j ≤ d
        · rw [hseg1 j hj1]
        · by_cases hj2 : j = d + 1
          · rw [hj2, hst_d1]; dsimp only; omega
          · by_cases hj3 : j ≤ 2 * k + 2
            · rw [show j = (j - (d + 2)) + (d + 2) by omega, Function.iterate_add_apply, hst_d2,
                hseg2 (j - (d + 2)) (by omega)]
              dsimp only; omega
            · have hj4 : j = 2 * k + 3 := by omega
              rw [hj4, hst_end]; dsimp only; omega
      · rw [if_neg hdir_neR, hst_end, hmid_eq]
  · -- Case dirS: h' = h
    have hdir_neL : r.2.2 ≠ dirL := by rw [hdir]; decide
    have hdir_neR : r.2.2 ≠ dirR := by rw [hdir]; decide
    have hh'_eq : h' = h := by dsimp only [h']; rw [hdir]; change h + (1 : ℤ) - 1 = h; omega
    let tags1 := Function.update (readyTags k h) h tagHEAD
    have hst_d1 : (simStep δ)^[d + 1] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
        (encSt phSCAN_L r.1, mkTape tp' tags1, h - 1) := by
      rw [hstep_d, hhead_step,
        if_neg (show (δ q (tp h)).2.2 ≠ dirL from hdir_neL),
        if_pos (show (δ q (tp h)).2.2 = dirS from hdir)]
    let rem : ℕ := 2 * k + 2 - (d + 1)
    have hseg2 : ∀ m : ℕ, m ≤ rem →
        (simStep δ)^[m] (encSt phSCAN_L r.1, mkTape tp' tags1, h - 1) =
          (encSt phSCAN_L r.1, mkTape tp' tags1, h - 1 - (m : ℤ)) := by
      have hw := walk_const (simStep δ) (encSt phSCAN_L r.1) (mkTape tp' tags1)
        (h - 1) (-1) rem (fun i hi => by
          have hpos : h - 1 + (i : ℤ) * -1 = h - 1 - (i : ℤ) := by ring
          have hpos1 : h - 1 + ((i + 1 : ℕ) : ℤ) * -1 = h - 1 - (i : ℤ) - 1 := by
            push_cast; ring
          rw [hpos, hpos1]
          have htag_none : tags1 (h - 1 - (i : ℤ)) = tagNONE := by
            dsimp only [tags1]
            rw [Function.update_of_ne (by omega)]
            unfold readyTags
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          apply simStep_scanL_skip
          · rw [htag_none]; decide
          · rw [htag_none]; decide)
      intro m hm
      have := hw m hm
      have hpos : h - 1 + (m : ℤ) * -1 = h - 1 - (m : ℤ) := by ring
      rwa [hpos] at this
    have htags1_lm : tags1 (-((k : ℤ) + 1)) = tagLM := by
      dsimp only [tags1]
      rw [Function.update_of_ne (by omega)]
      unfold readyTags
      rw [if_pos rfl]
    have hst_2k2 : (simStep δ)^[2 * k + 2] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
        (encSt phSCAN_L r.1, mkTape tp' tags1, -((k : ℤ) + 1)) := by
      rw [show 2 * k + 2 = rem + (d + 1) by omega, Function.iterate_add_apply, hst_d1,
        hseg2 rem le_rfl]
      refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    have hst_end : (simStep δ)^[2 * k + 3] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
        (encSt phSET_LM r.1, mkTape tp' (Function.update tags1 (-((k : ℤ) + 1)) tagNONE), -((k : ℤ) + 2)) := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Function.iterate_succ_apply', hst_2k2,
        simStep_scanL_lm δ r.1 tp' tags1 (-((k : ℤ) + 1)) htags1_lm]
      refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    have hmid_eq : Function.update tags1 (-((k : ℤ) + 1)) tagNONE =
        (fun i => if i = (k : ℤ) + 1 then tagRM else if i = h' then tagHEAD else tagNONE) := by
      ext i
      dsimp only [tags1]
      by_cases hi0 : i = -((k : ℤ) + 1)
      · subst hi0
        rw [Function.update_self, if_neg (by omega), if_neg (by omega)]
      · rw [Function.update_of_ne hi0]
        by_cases hi2 : i = h
        · subst hi2
          rw [Function.update_self, if_neg (by omega), if_pos (by omega)]
        · rw [Function.update_of_ne hi2]
          unfold readyTags
          rw [if_neg hi0]
          by_cases hi3 : i = (k : ℤ) + 1
          · rw [if_pos hi3, if_pos hi3]
          · rw [if_neg hi3, if_neg hi3, if_neg hi2, if_neg (by omega)]
    constructor
    · intro j hj
      by_cases hj1 : j ≤ d
      · rw [hseg1 j hj1]
      · by_cases hj3 : j ≤ 2 * k + 2
        · rw [show j = (j - (d + 1)) + (d + 1) by omega, Function.iterate_add_apply, hst_d1,
            hseg2 (j - (d + 1)) (by omega)]
          dsimp only; omega
        · have hj4 : j = 2 * k + 3 := by omega
          rw [hj4, hst_end]; dsimp only; omega
    · rw [if_neg hdir_neR, hst_end, hmid_eq]
  · -- Case dirR: tagMR placed at h
    have hdir_neL : r.2.2 ≠ dirL := by rw [hdir]; decide
    have hdir_neS : r.2.2 ≠ dirS := by rw [hdir]; decide
    let tags1 := Function.update (readyTags k h) h tagMR
    have hst_d1 : (simStep δ)^[d + 1] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
        (encSt phSCAN_L r.1, mkTape tp' tags1, h - 1) := by
      rw [hstep_d, hhead_step,
        if_neg (show (δ q (tp h)).2.2 ≠ dirL from hdir_neL),
        if_neg (show (δ q (tp h)).2.2 ≠ dirS from hdir_neS)]
    let rem : ℕ := 2 * k + 2 - (d + 1)
    have hseg2 : ∀ m : ℕ, m ≤ rem →
        (simStep δ)^[m] (encSt phSCAN_L r.1, mkTape tp' tags1, h - 1) =
          (encSt phSCAN_L r.1, mkTape tp' tags1, h - 1 - (m : ℤ)) := by
      have hw := walk_const (simStep δ) (encSt phSCAN_L r.1) (mkTape tp' tags1)
        (h - 1) (-1) rem (fun i hi => by
          have hpos : h - 1 + (i : ℤ) * -1 = h - 1 - (i : ℤ) := by ring
          have hpos1 : h - 1 + ((i + 1 : ℕ) : ℤ) * -1 = h - 1 - (i : ℤ) - 1 := by
            push_cast; ring
          rw [hpos, hpos1]
          have htag_none : tags1 (h - 1 - (i : ℤ)) = tagNONE := by
            dsimp only [tags1]
            rw [Function.update_of_ne (by omega)]
            unfold readyTags
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          apply simStep_scanL_skip
          · rw [htag_none]; decide
          · rw [htag_none]; decide)
      intro m hm
      have := hw m hm
      have hpos : h - 1 + (m : ℤ) * -1 = h - 1 - (m : ℤ) := by ring
      rwa [hpos] at this
    have htags1_lm : tags1 (-((k : ℤ) + 1)) = tagLM := by
      dsimp only [tags1]
      rw [Function.update_of_ne (by omega)]
      unfold readyTags
      rw [if_pos rfl]
    have hst_2k2 : (simStep δ)^[2 * k + 2] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
        (encSt phSCAN_L r.1, mkTape tp' tags1, -((k : ℤ) + 1)) := by
      rw [show 2 * k + 2 = rem + (d + 1) by omega, Function.iterate_add_apply, hst_d1,
        hseg2 rem le_rfl]
      refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    have hst_end : (simStep δ)^[2 * k + 3] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
        (encSt phSET_LM r.1, mkTape tp' (Function.update tags1 (-((k : ℤ) + 1)) tagNONE), -((k : ℤ) + 2)) := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Function.iterate_succ_apply', hst_2k2,
        simStep_scanL_lm δ r.1 tp' tags1 (-((k : ℤ) + 1)) htags1_lm]
      refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    have hmid_eq : Function.update tags1 (-((k : ℤ) + 1)) tagNONE =
        (fun i => if i = (k : ℤ) + 1 then tagRM else if i = h then tagMR else tagNONE) := by
      ext i
      dsimp only [tags1]
      by_cases hi0 : i = -((k : ℤ) + 1)
      · subst hi0
        rw [Function.update_self, if_neg (by omega), if_neg (by omega)]
      · rw [Function.update_of_ne hi0]
        by_cases hi2 : i = h
        · subst hi2
          rw [Function.update_self, if_neg (by omega), if_pos rfl]
        · rw [Function.update_of_ne hi2]
          unfold readyTags
          rw [if_neg hi0]
          by_cases hi3 : i = (k : ℤ) + 1
          · rw [if_pos hi3, if_pos hi3]
          · rw [if_neg hi3, if_neg hi3, if_neg hi2, if_neg hi2]
    constructor
    · intro j hj
      by_cases hj1 : j ≤ d
      · rw [hseg1 j hj1]
      · by_cases hj3 : j ≤ 2 * k + 2
        · rw [show j = (j - (d + 1)) + (d + 1) by omega, Function.iterate_add_apply, hst_d1,
            hseg2 (j - (d + 1)) (by omega)]
          dsimp only; omega
        · have hj4 : j = 2 * k + 3 := by omega
          rw [hj4, hst_end]; dsimp only; omega
    · rw [if_pos hdir, hst_end, hmid_eq]

private lemma right_sweep_noMR {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (k : ℕ) (q' : Fin (s + 1)) (tp' : ℤ → Fin (a + 3)) (h' : ℤ)
    (_hlo : -((k : ℤ) + 1) ≤ h') (hhi : h' ≤ (k : ℤ)) :
    let tags0 : ℤ → Fin 5 :=
      fun i => if i = -((k : ℤ) + 2) then tagLM
        else if i = (k : ℤ) + 1 then tagRM
        else if i = h' then tagHEAD
        else tagNONE
    (∀ j : ℕ, j ≤ 2 * k + 4 →
      ((simStep δ)^[j] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1))).2.2 =
        if j ≤ 2 * k + 3 then -((k : ℤ) + 1) + (j : ℤ) else (k : ℤ) + 2) ∧
    (simStep δ)^[2 * k + 4] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
      (encSt phSCAN_L q', mkTape tp' (readyTags (k + 1) h'), (k : ℤ) + 2) := by
  dsimp only
  let tags0 : ℤ → Fin 5 :=
    fun i => if i = -((k : ℤ) + 2) then tagLM
      else if i = (k : ℤ) + 1 then tagRM
      else if i = h' then tagHEAD
      else tagNONE
  have hseg1 : ∀ j : ℕ, j ≤ 2 * k + 2 →
      (simStep δ)^[j] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
        (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1) + (j : ℤ)) := by
    have hw := walk_const (simStep δ) (encSt phSCAN_R q') (mkTape tp' tags0)
      (-((k : ℤ) + 1)) 1 (2 * k + 2) (fun i hi => by
        have hpos : -((k : ℤ) + 1) + (i : ℤ) * 1 = -((k : ℤ) + 1) + (i : ℤ) := by ring
        have hpos1 : -((k : ℤ) + 1) + ((i + 1 : ℕ) : ℤ) * 1 = -((k : ℤ) + 1) + (i : ℤ) + 1 := by
          push_cast; ring
        rw [hpos, hpos1]
        apply simStep_scanR_skip
        · dsimp only [tags0]; split_ifs <;> decide
        · dsimp only [tags0]; split_ifs <;> first | decide | omega)
    intro j hj
    have := hw j hj
    have hpos : -((k : ℤ) + 1) + (j : ℤ) * 1 = -((k : ℤ) + 1) + (j : ℤ) := by ring
    rwa [hpos] at this
  have hrm : tags0 ((k : ℤ) + 1) = tagRM := by
    dsimp only [tags0]; rw [if_neg (by omega), if_pos rfl]
  have hst_2k3 : (simStep δ)^[2 * k + 3] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
      (encSt phSET_RM q', mkTape tp' (Function.update tags0 ((k : ℤ) + 1) tagNONE), (k : ℤ) + 2) := by
    rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Function.iterate_succ_apply',
      hseg1 (2 * k + 2) le_rfl]
    have hpos : -((k : ℤ) + 1) + ((2 * k + 2 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hpos, simStep_scanR_rm δ q' tp' tags0 ((k : ℤ) + 1) hrm]
    refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  have hst_2k4 : (simStep δ)^[2 * k + 4] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
      (encSt phSCAN_L q',
        mkTape tp' (Function.update (Function.update tags0 ((k : ℤ) + 1) tagNONE) ((k : ℤ) + 2) tagRM),
        (k : ℤ) + 2) := by
    rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, Function.iterate_succ_apply', hst_2k3,
      simStep_setRM]
  have htags_eq : Function.update (Function.update tags0 ((k : ℤ) + 1) tagNONE) ((k : ℤ) + 2) tagRM =
      readyTags (k + 1) h' := by
    ext i
    unfold readyTags
    dsimp only [tags0]
    by_cases hi1 : i = (k : ℤ) + 2
    · subst hi1
      rw [Function.update_self, if_neg (by omega), if_pos (by push_cast; ring)]
    · rw [Function.update_of_ne hi1]
      by_cases hi2 : i = (k : ℤ) + 1
      · subst hi2
        rw [Function.update_self, if_neg (by omega), if_neg (by push_cast; omega), if_neg (by omega)]
      · rw [Function.update_of_ne hi2]
        by_cases hi3 : i = -((k : ℤ) + 2)
        · rw [if_pos hi3, if_pos (by push_cast; omega)]
        · have h1' : i ≠ -(((k + 1 : ℕ) : ℤ) + 1) := by push_cast; omega
          have h2' : i ≠ ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
          rw [if_neg hi3, if_neg hi2, if_neg h1', if_neg h2']
  constructor
  · intro j hj
    by_cases hj1 : j ≤ 2 * k + 2
    · rw [hseg1 j hj1, if_pos (by omega)]
    · by_cases hj2 : j = 2 * k + 3
      · rw [hj2, hst_2k3, if_pos (by omega)]; dsimp only; push_cast; ring
      · have hj3 : j = 2 * k + 4 := by omega
        rw [hj3, hst_2k4, if_neg (by omega)]
  · rw [hst_2k4, htags_eq]

private lemma right_sweep_MR {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (k : ℕ) (q' : Fin (s + 1)) (tp' : ℤ → Fin (a + 3)) (h : ℤ)
    (hlo : -(k : ℤ) ≤ h) (hhi : h ≤ (k : ℤ)) :
    let tags0 : ℤ → Fin 5 :=
      fun i => if i = -((k : ℤ) + 2) then tagLM
        else if i = (k : ℤ) + 1 then tagRM
        else if i = h then tagMR
        else tagNONE
    (∀ j : ℕ, j ≤ 2 * k + 4 →
      ((simStep δ)^[j] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1))).2.2 =
        if j ≤ 2 * k + 3 then -((k : ℤ) + 1) + (j : ℤ) else (k : ℤ) + 2) ∧
    (simStep δ)^[2 * k + 4] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
      (encSt phSCAN_L q', mkTape tp' (readyTags (k + 1) (h + 1)), (k : ℤ) + 2) := by
  dsimp only
  let tags0 : ℤ → Fin 5 :=
    fun i => if i = -((k : ℤ) + 2) then tagLM
      else if i = (k : ℤ) + 1 then tagRM
      else if i = h then tagMR
      else tagNONE
  let e : ℕ := (h + (k : ℤ) + 1).toNat
  have he_eq : (e : ℤ) = h + (k : ℤ) + 1 := Int.toNat_of_nonneg (by omega)
  have he_pos : 1 ≤ e := by omega
  have he_le : e ≤ 2 * k + 1 := by omega
  have hseg1 : ∀ j : ℕ, j ≤ e →
      (simStep δ)^[j] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
        (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1) + (j : ℤ)) := by
    have hw := walk_const (simStep δ) (encSt phSCAN_R q') (mkTape tp' tags0)
      (-((k : ℤ) + 1)) 1 e (fun i hi => by
        have hpos : -((k : ℤ) + 1) + (i : ℤ) * 1 = -((k : ℤ) + 1) + (i : ℤ) := by ring
        have hpos1 : -((k : ℤ) + 1) + ((i + 1 : ℕ) : ℤ) * 1 = -((k : ℤ) + 1) + (i : ℤ) + 1 := by
          push_cast; ring
        rw [hpos, hpos1]
        apply simStep_scanR_skip
        · dsimp only [tags0]; split_ifs <;> first | decide | omega
        · dsimp only [tags0]; split_ifs <;> first | decide | omega)
    intro j hj
    have := hw j hj
    have hpos : -((k : ℤ) + 1) + (j : ℤ) * 1 = -((k : ℤ) + 1) + (j : ℤ) := by ring
    rwa [hpos] at this
  have hmr : tags0 h = tagMR := by
    dsimp only [tags0]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  let tags1 := Function.update tags0 h tagNONE
  have hst_e1 : (simStep δ)^[e + 1] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
      (encSt phPUT_R q', mkTape tp' tags1, h + 1) := by
    rw [Function.iterate_succ_apply', hseg1 e le_rfl]
    have hpos : -((k : ℤ) + 1) + (e : ℤ) = h := by omega
    rw [hpos, simStep_scanR_mr δ q' tp' tags0 h hmr]
  by_cases hwall : h = (k : ℤ)
  · -- e + 1 = 2 * k + 2, so h + 1 = k + 1 has tagRM!
    have hrm1 : tags1 (h + 1) = tagRM := by
      dsimp only [tags1, tags0]
      rw [Function.update_of_ne (by omega), if_neg (by omega), if_pos (by omega)]
    have hst_2k3 : (simStep δ)^[2 * k + 3] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
        (encSt phSET_RM q', mkTape tp' (Function.update tags1 (h + 1) tagHEAD), (k : ℤ) + 2) := by
      rw [show 2 * k + 3 = (e + 1) + 1 by omega, Function.iterate_succ_apply', hst_e1,
        simStep_putR_rm δ q' tp' tags1 (h + 1) hrm1]
      refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    have hst_2k4 : (simStep δ)^[2 * k + 4] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
        (encSt phSCAN_L q',
          mkTape tp' (Function.update (Function.update tags1 (h + 1) tagHEAD) ((k : ℤ) + 2) tagRM),
          (k : ℤ) + 2) := by
      rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, Function.iterate_succ_apply', hst_2k3,
        simStep_setRM]
    have htags_eq :
        Function.update (Function.update tags1 (h + 1) tagHEAD) ((k : ℤ) + 2) tagRM =
          readyTags (k + 1) (h + 1) := by
      ext i
      unfold readyTags
      dsimp only [tags1, tags0]
      by_cases hi1 : i = (k : ℤ) + 2
      · subst hi1
        rw [Function.update_self, if_neg (by omega), if_pos (by push_cast; ring)]
      · rw [Function.update_of_ne hi1]
        by_cases hi2 : i = h + 1
        · subst hi2
          rw [Function.update_self, if_neg (by omega), if_neg (by push_cast; omega), if_pos rfl]
        · rw [Function.update_of_ne hi2]
          by_cases hi3 : i = h
          · subst hi3
            rw [Function.update_self, if_neg (by omega), if_neg (by push_cast; omega), if_neg (by omega)]
          · rw [Function.update_of_ne hi3]
            by_cases hi4 : i = -((k : ℤ) + 2)
            · rw [if_pos hi4, if_pos (by push_cast; omega)]
            · rw [if_neg hi4, if_neg (by omega), if_neg hi3, if_neg (by push_cast; omega),
                if_neg (by push_cast; omega), if_neg hi2]
    constructor
    · intro j hj
      by_cases hj1 : j ≤ e
      · rw [hseg1 j hj1, if_pos (by omega)]
      · by_cases hj2 : j = e + 1
        · rw [hj2, hst_e1, if_pos (by omega)]; dsimp only; omega
        · by_cases hj3 : j = 2 * k + 3
          · rw [hj3, hst_2k3, if_pos (by omega)]; dsimp only; push_cast; ring
          · have hj4 : j = 2 * k + 4 := by omega
            rw [hj4, hst_2k4, if_neg (by omega)]
    · rw [hst_2k4, htags_eq]
  · -- h < k, so e + 1 < 2 * k + 2 and cell h + 1 has tagNONE
    have hnotrm : tags1 (h + 1) ≠ tagRM := by
      dsimp only [tags1, tags0]
      rw [Function.update_of_ne (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      decide
    let tags2 := Function.update tags1 (h + 1) tagHEAD
    have hst_e2 : (simStep δ)^[e + 2] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
        (encSt phSCAN_R q', mkTape tp' tags2, h + 2) := by
      rw [show e + 2 = (e + 1) + 1 by omega, Function.iterate_succ_apply', hst_e1,
        simStep_putR_other δ q' tp' tags1 (h + 1) hnotrm]
      refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    let rem : ℕ := 2 * k + 2 - (e + 2)
    have hseg2 : ∀ m : ℕ, m ≤ rem →
        (simStep δ)^[m] (encSt phSCAN_R q', mkTape tp' tags2, h + 2) =
          (encSt phSCAN_R q', mkTape tp' tags2, h + 2 + (m : ℤ)) := by
      have hw := walk_const (simStep δ) (encSt phSCAN_R q') (mkTape tp' tags2)
        (h + 2) 1 rem (fun i hi => by
          have hpos : h + 2 + (i : ℤ) * 1 = h + 2 + (i : ℤ) := by ring
          have hpos1 : h + 2 + ((i + 1 : ℕ) : ℤ) * 1 = h + 2 + (i : ℤ) + 1 := by
            push_cast; ring
          rw [hpos, hpos1]
          have hnone : tags2 (h + 2 + (i : ℤ)) = tagNONE := by
            dsimp only [tags2, tags1, tags0]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          apply simStep_scanR_skip
          · rw [hnone]; decide
          · rw [hnone]; decide)
      intro m hm
      have := hw m hm
      have hpos : h + 2 + (m : ℤ) * 1 = h + 2 + (m : ℤ) := by ring
      rwa [hpos] at this
    have hrm2 : tags2 ((k : ℤ) + 1) = tagRM := by
      dsimp only [tags2, tags1, tags0]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        if_neg (by omega), if_pos rfl]
    have hst_2k2 : (simStep δ)^[2 * k + 2] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
        (encSt phSCAN_R q', mkTape tp' tags2, (k : ℤ) + 1) := by
      rw [show 2 * k + 2 = rem + (e + 2) by omega, Function.iterate_add_apply, hst_e2,
        hseg2 rem le_rfl]
      refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    have hst_2k3 : (simStep δ)^[2 * k + 3] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
        (encSt phSET_RM q', mkTape tp' (Function.update tags2 ((k : ℤ) + 1) tagNONE), (k : ℤ) + 2) := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Function.iterate_succ_apply', hst_2k2,
        simStep_scanR_rm δ q' tp' tags2 ((k : ℤ) + 1) hrm2]
      refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    have hst_2k4 : (simStep δ)^[2 * k + 4] (encSt phSCAN_R q', mkTape tp' tags0, -((k : ℤ) + 1)) =
        (encSt phSCAN_L q',
          mkTape tp' (Function.update (Function.update tags2 ((k : ℤ) + 1) tagNONE) ((k : ℤ) + 2) tagRM),
          (k : ℤ) + 2) := by
      rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, Function.iterate_succ_apply', hst_2k3,
        simStep_setRM]
    have htags_eq :
        Function.update (Function.update tags2 ((k : ℤ) + 1) tagNONE) ((k : ℤ) + 2) tagRM =
          readyTags (k + 1) (h + 1) := by
      ext i
      unfold readyTags
      dsimp only [tags2, tags1, tags0]
      by_cases hi1 : i = (k : ℤ) + 2
      · subst hi1
        rw [Function.update_self, if_neg (by omega), if_pos (by push_cast; ring)]
      · rw [Function.update_of_ne hi1]
        by_cases hi2 : i = (k : ℤ) + 1
        · subst hi2
          rw [Function.update_self, if_neg (by omega), if_neg (by push_cast; omega), if_neg (by omega)]
        · rw [Function.update_of_ne hi2]
          by_cases hi3 : i = h + 1
          · subst hi3
            rw [Function.update_self, if_neg (by omega), if_neg (by push_cast; omega), if_pos rfl]
          · rw [Function.update_of_ne hi3]
            by_cases hi4 : i = h
            · subst hi4
              rw [Function.update_self, if_neg (by omega), if_neg (by push_cast; omega), if_neg (by omega)]
            · rw [Function.update_of_ne hi4]
              by_cases hi5 : i = -((k : ℤ) + 2)
              · rw [if_pos hi5, if_pos (by push_cast; omega)]
              · rw [if_neg hi5, if_neg hi2, if_neg hi4, if_neg (by push_cast; omega),
                  if_neg (by push_cast; omega), if_neg hi3]
    constructor
    · intro j hj
      by_cases hj1 : j ≤ e
      · rw [hseg1 j hj1, if_pos (by omega)]
      · by_cases hj2 : j = e + 1
        · rw [hj2, hst_e1, if_pos (by omega)]; dsimp only; omega
        · by_cases hj3 : j ≤ 2 * k + 2
          · rw [show j = (j - (e + 2)) + (e + 2) by omega, Function.iterate_add_apply, hst_e2,
              hseg2 (j - (e + 2)) (by omega), if_pos (by omega)]
            dsimp only; omega
          · by_cases hj4 : j = 2 * k + 3
            · rw [hj4, hst_2k3, if_pos (by omega)]; dsimp only; push_cast; ring
            · have hj5 : j = 2 * k + 4 := by omega
              rw [hj5, hst_2k4, if_neg (by omega)]
    · rw [hst_2k4, htags_eq]

private lemma full_sweep {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (k : ℕ) (q : Fin (s + 1)) (tp : ℤ → Fin (a + 3)) (h : ℤ)
    (hlo : -(k : ℤ) ≤ h) (hhi : h ≤ (k : ℤ)) :
    let nxt := origStep δ (q, tp, h)
    (∀ j : ℕ, j ≤ 4 * k + 8 →
      ((simStep δ)^[j] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1)).2.2 =
        sweepPos k j) ∧
    (simStep δ)^[4 * k + 8] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
      (encSt phSCAN_L nxt.1, mkTape nxt.2.1 (readyTags (k + 1) nxt.2.2), (k : ℤ) + 2) := by
  dsimp only
  obtain ⟨hLpos, hLend⟩ := left_sweep δ k q tp h hlo hhi
  set r := δ q (tp h)
  set tp' := Function.update tp h r.2.1
  set h' := h + (r.2.2.val : ℤ) - 1
  have hnext : origStep δ (q, tp, h) = (r.1, tp', h') := rfl
  let midTags : ℤ → Fin 5 :=
    if r.2.2 = dirR then
      fun i => if i = (k : ℤ) + 1 then tagRM else if i = h then tagMR else tagNONE
    else
      fun i => if i = (k : ℤ) + 1 then tagRM else if i = h' then tagHEAD else tagNONE
  have hsetLM : (simStep δ)^[2 * k + 4] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
      (encSt phSCAN_R r.1, mkTape tp' (Function.update midTags (-((k : ℤ) + 2)) tagLM), -((k : ℤ) + 1)) := by
    rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, Function.iterate_succ_apply', hLend,
      simStep_setLM]
    refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  by_cases hdir : r.2.2 = dirR
  · have hh'_eq : h' = h + 1 := by dsimp only [h']; rw [hdir]; change h + (2 : ℤ) - 1 = h + 1; omega
    have htags_r : Function.update midTags (-((k : ℤ) + 2)) tagLM =
        (fun i => if i = -((k : ℤ) + 2) then tagLM
          else if i = (k : ℤ) + 1 then tagRM
          else if i = h then tagMR
          else tagNONE) := by
      ext i
      dsimp only [midTags]
      rw [if_pos hdir]
      by_cases hi : i = -((k : ℤ) + 2)
      · subst hi; simp
      · rw [Function.update_of_ne hi, if_neg hi]
    obtain ⟨hRpos, hRend⟩ := right_sweep_MR δ k r.1 tp' h hlo hhi
    rw [htags_r] at hsetLM
    constructor
    · intro j hj
      unfold sweepPos
      by_cases hj1 : j ≤ 2 * k + 3
      · rw [if_pos hj1]
        exact hLpos j hj1
      · rw [if_neg hj1]
        have hstep_j : (simStep δ)^[j] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
            (simStep δ)^[j - (2 * k + 4)]
              ((simStep δ)^[2 * k + 4] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1)) := by
          conv_lhs => rw [show j = (j - (2 * k + 4)) + (2 * k + 4) by omega]
          exact Function.iterate_add_apply (simStep δ) (j - (2 * k + 4)) (2 * k + 4) _
        rw [hstep_j, hsetLM, hRpos (j - (2 * k + 4)) (by omega)]
        by_cases hj2 : j ≤ 4 * k + 7
        · rw [if_pos hj2, if_pos (show j - (2 * k + 4) ≤ 2 * k + 3 by omega)]; omega
        · rw [if_neg hj2, if_neg (show ¬ j - (2 * k + 4) ≤ 2 * k + 3 by omega)]
    · rw [show 4 * k + 8 = (2 * k + 4) + (2 * k + 4) by omega, Function.iterate_add_apply,
        hsetLM, hRend, hnext, hh'_eq]
  · have hh'lo : -((k : ℤ) + 1) ≤ h' := by
      have := r.2.2.isLt; dsimp only [h']; omega
    have hh'hi : h' ≤ (k : ℤ) := by
      have hne2 : r.2.2.val ≠ 2 := fun h2 => hdir (Fin.ext h2)
      have := r.2.2.isLt; dsimp only [h']; omega
    have htags_r : Function.update midTags (-((k : ℤ) + 2)) tagLM =
        (fun i => if i = -((k : ℤ) + 2) then tagLM
          else if i = (k : ℤ) + 1 then tagRM
          else if i = h' then tagHEAD
          else tagNONE) := by
      ext i
      dsimp only [midTags]
      rw [if_neg hdir]
      by_cases hi : i = -((k : ℤ) + 2)
      · subst hi; simp
      · rw [Function.update_of_ne hi, if_neg hi]
    obtain ⟨hRpos, hRend⟩ := right_sweep_noMR δ k r.1 tp' h' hh'lo hh'hi
    rw [htags_r] at hsetLM
    constructor
    · intro j hj
      unfold sweepPos
      by_cases hj1 : j ≤ 2 * k + 3
      · rw [if_pos hj1]
        exact hLpos j hj1
      · rw [if_neg hj1]
        have hstep_j : (simStep δ)^[j] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1) =
            (simStep δ)^[j - (2 * k + 4)]
              ((simStep δ)^[2 * k + 4] (encSt phSCAN_L q, mkTape tp (readyTags k h), (k : ℤ) + 1)) := by
          conv_lhs => rw [show j = (j - (2 * k + 4)) + (2 * k + 4) by omega]
          exact Function.iterate_add_apply (simStep δ) (j - (2 * k + 4)) (2 * k + 4) _
        rw [hstep_j, hsetLM, hRpos (j - (2 * k + 4)) (by omega)]
        by_cases hj2 : j ≤ 4 * k + 7
        · rw [if_pos hj2, if_pos (show j - (2 * k + 4) ≤ 2 * k + 3 by omega)]; omega
        · rw [if_neg hj2, if_neg (show ¬ j - (2 * k + 4) ≤ 2 * k + 3 by omega)]
    · rw [show 4 * k + 8 = (2 * k + 4) + (2 * k + 4) by omega, Function.iterate_add_apply,
        hsetLM, hRend, hnext]

private lemma orig_head_bound {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (tp0 : ℤ → Fin (a + 3)) (k : ℕ) :
    -(k : ℤ) ≤ ((origStep δ)^[k] (0, tp0, 0)).2.2 ∧
      ((origStep δ)^[k] (0, tp0, 0)).2.2 ≤ (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [origStep]
    have hlt := (δ ((origStep δ)^[k] (0, tp0, 0)).1
      (((origStep δ)^[k] (0, tp0, 0)).2.1 ((origStep δ)^[k] (0, tp0, 0)).2.2)).2.2.isLt
    omega

private lemma init_four_steps {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (tp0 : ℤ → Fin (a + 3)) :
    let tags0 : ℤ → Fin 5 := fun _ => tagNONE
    (simStep δ)^[0] (0, mkTape tp0 tags0, 0) = (encSt phINIT0 0, mkTape tp0 tags0, 0) ∧
    ((simStep δ)^[1] (0, mkTape tp0 tags0, 0)).2.2 = -1 ∧
    ((simStep δ)^[2] (0, mkTape tp0 tags0, 0)).2.2 = 0 ∧
    ((simStep δ)^[3] (0, mkTape tp0 tags0, 0)).2.2 = 1 ∧
    (simStep δ)^[4] (0, mkTape tp0 tags0, 0) =
      (encSt phSCAN_L 0, mkTape tp0 (readyTags 0 0), 1) := by
  dsimp only
  let tags0 : ℤ → Fin 5 := fun _ => tagNONE
  have h0 : (0 : Fin (10 * s + 9 + 1)) = encSt phINIT0 0 := (encSt_zero_zero s).symm
  have h1 : simStep δ (encSt phINIT0 0, mkTape tp0 tags0, 0) =
      (encSt phINIT1 0, mkTape tp0 (Function.update tags0 0 tagHEAD), -1) := by
    unfold simStep simDelta
    simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, ↓reduceIte]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [update_mkTape, Function.update_eq_self]
    · change (0 : ℤ) + (0 : ℤ) - 1 = -1; omega
  let tags1 := Function.update tags0 0 tagHEAD
  have h2 : simStep δ (encSt phINIT1 0, mkTape tp0 tags1, -1) =
      (encSt phINIT2 0, mkTape tp0 (Function.update tags1 (-1) tagLM), 0) := by
    unfold simStep simDelta
    simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym]
    have hp0 : phINIT1 ≠ phINIT0 := by decide
    simp only [if_neg hp0, ↓reduceIte]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [update_mkTape, Function.update_eq_self]
    · change (-1 : ℤ) + (2 : ℤ) - 1 = 0; omega
  let tags2 := Function.update tags1 (-1) tagLM
  have h3 : simStep δ (encSt phINIT2 0, mkTape tp0 tags2, 0) =
      (encSt phINIT3 0, mkTape tp0 tags2, 1) := by
    unfold simStep simDelta
    simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym]
    have hp0 : phINIT2 ≠ phINIT0 := by decide
    have hp1 : phINIT2 ≠ phINIT1 := by decide
    simp only [if_neg hp0, if_neg hp1, ↓reduceIte]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact update_mkTape_same tp0 tags2 0
    · change (0 : ℤ) + (2 : ℤ) - 1 = 1; omega
  have h4 : simStep δ (encSt phINIT3 0, mkTape tp0 tags2, 1) =
      (encSt phSCAN_L 0, mkTape tp0 (Function.update tags2 1 tagRM), 1) := by
    unfold simStep simDelta
    simp only [mkTape, decPh_encSt, decQ_encSt, decSym_encSym, decTag_encSym]
    have hp0 : phINIT3 ≠ phINIT0 := by decide
    have hp1 : phINIT3 ≠ phINIT1 := by decide
    have hp2 : phINIT3 ≠ phINIT2 := by decide
    simp only [if_neg hp0, if_neg hp1, if_neg hp2, ↓reduceIte]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [update_mkTape, Function.update_eq_self]
    · change (1 : ℤ) + (1 : ℤ) - 1 = 1; omega
  have htags_eq : Function.update tags2 1 tagRM = readyTags 0 0 := by
    ext i
    unfold readyTags
    dsimp only [tags2, tags1, tags0]
    by_cases hi1 : i = 1
    · subst hi1; simp
    · rw [Function.update_of_ne hi1]
      by_cases hi2 : i = -1
      · subst hi2; simp
      · rw [Function.update_of_ne hi2]
        by_cases hi3 : i = 0
        · subst hi3; simp
        · rw [Function.update_of_ne hi3]; simp [hi1, hi2, hi3]
  refine ⟨by rw [Function.iterate_zero, id_eq, h0], ?_, ?_, ?_, ?_⟩
  · change (simStep δ (0, mkTape tp0 tags0, 0)).2.2 = -1
    rw [h0, h1]
  · change (simStep δ (simStep δ (0, mkTape tp0 tags0, 0))).2.2 = 0
    rw [h0, h1, h2]
  · change (simStep δ (simStep δ (simStep δ (0, mkTape tp0 tags0, 0)))).2.2 = 1
    rw [h0, h1, h2, h3]
  · change simStep δ (simStep δ (simStep δ (simStep δ (0, mkTape tp0 tags0, 0)))) = _
    rw [h0, h1, h2, h3, h4, htags_eq]

private lemma sim_at_sweepStart {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (tp0 : ℤ → Fin (a + 3)) (k : ℕ) :
    let cfg := (origStep δ)^[k] (0, tp0, 0)
    (simStep δ)^[sweepStart k] (0, mkTape tp0 (fun _ => tagNONE), 0) =
      (encSt phSCAN_L cfg.1, mkTape cfg.2.1 (readyTags k cfg.2.2), (k : ℤ) + 1) := by
  induction k with
  | zero =>
    dsimp only [sweepStart]
    have h4 := (init_four_steps δ tp0).2.2.2.2
    simpa using h4
  | succ k ih =>
    dsimp only at ih ⊢
    rw [sweepStart_succ, add_comm (sweepStart k) (4 * k + 8), Function.iterate_add_apply, ih]
    obtain ⟨hlo, hhi⟩ := orig_head_bound δ tp0 k
    have hs := (full_sweep δ k ((origStep δ)^[k] (0, tp0, 0)).1
      ((origStep δ)^[k] (0, tp0, 0)).2.1 ((origStep δ)^[k] (0, tp0, 0)).2.2 hlo hhi).2
    rw [hs, Function.iterate_succ_apply']
    refine Prod.ext rfl (Prod.ext rfl (by push_cast; ring))

private lemma sim_pos_independent {s a : ℕ}
    (δ : Fin (s + 1) → Fin (a + 3) → Fin (s + 1) × Fin (a + 3) × Fin 3)
    (tp1 tp2 : ℤ → Fin (a + 3)) (t : ℕ) :
    ((simStep δ)^[t] (0, mkTape tp1 (fun _ => tagNONE), 0)).2.2 =
      ((simStep δ)^[t] (0, mkTape tp2 (fun _ => tagNONE), 0)).2.2 := by
  by_cases ht4 : t < 4
  · interval_cases t
    · rfl
    · rw [(init_four_steps δ tp1).2.1, (init_four_steps δ tp2).2.1]
    · rw [(init_four_steps δ tp1).2.2.1, (init_four_steps δ tp2).2.2.1]
    · rw [(init_four_steps δ tp1).2.2.2.1, (init_four_steps δ tp2).2.2.2.1]
  · have hex : ∃ k : ℕ, t < sweepStart (k + 1) := by
      refine ⟨t, ?_⟩
      unfold sweepStart
      nlinarith
    let k : ℕ := Nat.find hex
    have hk_lt : t < sweepStart (k + 1) := Nat.find_spec hex
    have hk_ge : sweepStart k ≤ t := by
      by_cases hk0 : k = 0
      · rw [hk0]; unfold sweepStart; omega
      · have hprev := Nat.find_min hex (show k - 1 < k by omega)
        have hsucc : k - 1 + 1 = k := by omega
        rw [hsucc] at hprev
        omega
    let j : ℕ := t - sweepStart k
    have hj_le : j ≤ 4 * k + 8 := by
      have := sweepStart_succ k
      omega
    have ht_eq : t = j + sweepStart k := by omega
    have hpos_of : ∀ tp0 : ℤ → Fin (a + 3),
        ((simStep δ)^[t] (0, mkTape tp0 (fun _ => tagNONE), 0)).2.2 = sweepPos k j := by
      intro tp0
      rw [ht_eq, Function.iterate_add_apply, sim_at_sweepStart δ tp0 k]
      obtain ⟨hlo, hhi⟩ := orig_head_bound δ tp0 k
      exact (full_sweep δ k _ _ _ hlo hhi).1 j hj_le
    rw [hpos_of tp1, hpos_of tp2]

end OMA.P_opg_p_vs_np_R11_H2

theorem OMA.solution : OMA.R_opg_p_vs_np_R11.H2 := by
  open OMA.P_opg_p_vs_np_R11_H2 in
  intro L hTM
  obtain ⟨s, a, δ, acc, p, hdec⟩ := hTM
  let acc' : Fin (10 * s + 9 + 1) → Bool := fun st => acc (decQ st)
  let p' : Polynomial ℕ := Polynomial.C 2 * p ^ 2 + Polynomial.C 6 * p + Polynomial.C 4
  refine ⟨10 * s + 9, 5 * a + 12, simDelta δ, acc', p', ?_, ?_⟩
  · intro t x y _
    let initOrig (z : List Bool) : ℤ → Fin (a + 3) := fun i =>
      match i with
      | Int.ofNat k => match z[k]? with | some false => 1 | some true => 2 | none => 0
      | Int.negSucc _ => 0
    let initSim (z : List Bool) : ℤ → Fin (5 * a + 12 + 3) := fun i =>
      match i with
      | Int.ofNat k => match z[k]? with | some false => 1 | some true => 2 | none => 0
      | Int.negSucc _ => 0
    have hinit_eq : ∀ z : List Bool, initSim z = mkTape (initOrig z) (fun _ => tagNONE) := by
      intro z
      funext i
      cases i with
      | ofNat k =>
        dsimp only [initSim, mkTape, initOrig]
        cases hzk : z[k]? with
        | none => exact (encSym_zero_zero a).symm
        | some b =>
          cases b with
          | false => exact (encSym_one_zero a).symm
          | true => exact (encSym_two_zero a).symm
      | negSucc _ =>
        exact (encSym_zero_zero a).symm
    change ((simStep δ)^[t] (0, initSim x, 0)).2.2 = ((simStep δ)^[t] (0, initSim y, 0)).2.2
    rw [hinit_eq x, hinit_eq y]
    exact sim_pos_independent δ (initOrig x) (initOrig y) t
  · intro x
    let initOrig : ℤ → Fin (a + 3) := fun i =>
      match i with
      | Int.ofNat k => match x[k]? with | some false => 1 | some true => 2 | none => 0
      | Int.negSucc _ => 0
    let initSim : ℤ → Fin (5 * a + 12 + 3) := fun i =>
      match i with
      | Int.ofNat k => match x[k]? with | some false => 1 | some true => 2 | none => 0
      | Int.negSucc _ => 0
    have hinit_eq : initSim = mkTape initOrig (fun _ => tagNONE) := by
      funext i
      cases i with
      | ofNat k =>
        dsimp only [initSim, mkTape, initOrig]
        cases hxk : x[k]? with
        | none => exact (encSym_zero_zero a).symm
        | some b =>
          cases b with
          | false => exact (encSym_one_zero a).symm
          | true => exact (encSym_two_zero a).symm
      | negSucc _ =>
        exact (encSym_zero_zero a).symm
    have hp'_eval : p'.eval x.length = sweepStart (p.eval x.length) := by
      dsimp only [p', sweepStart]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    change acc' (((simStep δ)^[p'.eval x.length] (0, initSim, 0)).1) = L x
    rw [hinit_eq, hp'_eval, sim_at_sweepStart δ initOrig (p.eval x.length)]
    dsimp only [acc']
    rw [decQ_encSt]
    exact hdec x
