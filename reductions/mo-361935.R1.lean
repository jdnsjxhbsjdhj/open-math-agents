import OMAStatements.S_mo_361935
import Mathlib

/-!
# Reduction of the 2-angel polynomial-time strategy problem to an escape-forcing infinite strategy and grid-to-list wrapping

Credit: @bigdegenenergy

This reduction splits `OMA.S_mo_361935.main` into two independent parts:
1. `H1`: existence of a positional FP-computable 2-angel strategy `σ : Position → Square`
   whose restriction to every finite box `[-n, n]²` forces an exit (`ForcesExit n`).
2. `H2`: closure of `TuringInFP` under the explicit polynomial-time grid-to-list wrapper
   converting `encodeFin` inputs to `encodeOrdered` inputs and formatting the resulting
   angel move back into `encodeOutcome`.

Inside `main`, we prove both:
- Every infinite-board strategy whose box restrictions force exit for all `n` is winning
  on the infinite board (`IsWinning σ`), by embedding every finite reachable derivation
  into a sufficiently large box `[-M, M]²`.
- If `f` agrees with `σ` on `encodeOrdered`, then the wrapped function agrees with the
  restricted strategy on `encodeFin` for all `n` and all legal moves.
-/

open OMA.S_mo_361935

namespace OMA.R_mo_361935_R1

private lemma round_exited (n : ℕ) (σ : FinPos n → Square) (q : Square) :
    S_mo_361935.round n σ Status.exited q = Status.exited := rfl

private lemma round_stuck (n : ℕ) (σ : FinPos n → Square) (q : Square) :
    S_mo_361935.round n σ Status.stuck q = Status.stuck := rfl

private lemma play_exited_mono (n : ℕ) (σ : FinPos n → Square) (d : ℕ → Square)
    {t : ℕ} (h : play n σ d t = Status.exited) (k : ℕ) :
    play n σ d (t + k) = Status.exited := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [← Nat.add_assoc]
      simp only [play, ih, round_exited]

private lemma play_stuck_mono (n : ℕ) (σ : FinPos n → Square) (d : ℕ → Square)
    {t : ℕ} (h : play n σ d t = Status.stuck) (k : ℕ) :
    play n σ d (t + k) = Status.stuck := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [← Nat.add_assoc]
      simp only [play, ih, round_stuck]

private lemma play_congr_lt (n : ℕ) (σ : FinPos n → Square) (d1 d2 : ℕ → Square)
    (t : ℕ) (h : ∀ k < t, d1 k = d2 k) :
    play n σ d1 t = play n σ d2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [play]
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h t (Nat.lt_succ_self t)]

private lemma legalFin_iff_legalLanding {n : ℕ} (pos : FinPos n) (p : Square) :
    legalFin n pos p ↔ legalLanding ⟨pos.eaten, pos.angel, pos.safe⟩ p := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rcases h3 with hex | hne
    · intro hmem
      have hin := pos.eaten_in p hmem
      exact Nat.not_lt_of_ge hin hex
    · exact hne
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, Or.inr h3⟩

private lemma reachable_embed (σ : Position → Square) :
    ∀ {pl : Player} {pos : Position}, Reachable σ pl pos →
      match pl with
      | .angel =>
          ∃ (N t : ℕ) (d : ℕ → Square), ∀ M ≥ N,
            ∃ finPos : FinPos M,
              finPos.eaten = pos.eaten ∧ finPos.angel = pos.angel ∧
              play M (fun p : FinPos M => σ ⟨p.eaten, p.angel, p.safe⟩) d t = Status.inside finPos ∧
              ∀ k < t, devilWasLegal M (fun p : FinPos M => σ ⟨p.eaten, p.angel, p.safe⟩)
                (play M (fun p : FinPos M => σ ⟨p.eaten, p.angel, p.safe⟩) d k) (d k)
      | .devil =>
          ∃ (N t : ℕ) (d : ℕ → Square), ∀ M ≥ N,
            ∃ (prev finPos : FinPos M),
              finPos.eaten = pos.eaten ∧ finPos.angel = pos.angel ∧
              play M (fun p : FinPos M => σ ⟨p.eaten, p.angel, p.safe⟩) d t = Status.inside prev ∧
              reply M (fun p : FinPos M => σ ⟨p.eaten, p.angel, p.safe⟩) prev = AngelReply.stay finPos ∧
              ∀ k < t, devilWasLegal M (fun p : FinPos M => σ ⟨p.eaten, p.angel, p.safe⟩)
                (play M (fun p : FinPos M => σ ⟨p.eaten, p.angel, p.safe⟩) d k) (d k) := by
  intro pl pos h
  induction h with
  | start =>
      refine ⟨0, 0, fun _ => (0, 0), fun M _ => ?_⟩
      exact ⟨finInitial M, rfl, rfl, rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | @angelMoves pos h hl ih =>
      rcases ih with ⟨N, t, d, hN⟩
      refine ⟨max N (S_mo_361935.dist (0, 0) (σ pos)), t, d, fun M hM => ?_⟩
      have hMN : N ≤ M := le_trans (le_max_left _ _) hM
      have hMd : S_mo_361935.dist (0, 0) (σ pos) ≤ M := le_trans (le_max_right _ _) hM
      rcases hN M hMN with ⟨prev, he, ha, hplay, hleg⟩
      have hposEq : (⟨prev.eaten, prev.angel, prev.safe⟩ : Position) = pos := by
        cases pos
        simp only [Position.mk.injEq]
        exact ⟨he, ha⟩
      have hσ : σ ⟨prev.eaten, prev.angel, prev.safe⟩ = σ pos := congrArg σ hposEq
      have hlFin : legalFin M prev (σ ⟨prev.eaten, prev.angel, prev.safe⟩) := by
        rw [legalFin_iff_legalLanding, hposEq]
        exact hl
      have hne : ¬ Exits M (σ ⟨prev.eaten, prev.angel, prev.safe⟩) := by
        rw [hσ]
        exact Nat.not_lt_of_ge hMd
      let finPos : FinPos M := moveFin M prev (σ ⟨prev.eaten, prev.angel, prev.safe⟩) hlFin hne
      refine ⟨prev, finPos, he, ?_, hplay, ?_, hleg⟩
      · exact hσ
      · simp only [reply, dif_pos hlFin, dif_neg hne, finPos]
  | @devilEats pos q h hq ih =>
      rcases ih with ⟨N, t, d, hN⟩
      let d' : ℕ → Square := fun k => if k = t then q else d k
      refine ⟨max N (S_mo_361935.dist (0, 0) q), t + 1, d', fun M hM => ?_⟩
      have hMN : N ≤ M := le_trans (le_max_left _ _) hM
      have hMq : InBox M q := le_trans (le_max_right _ _) hM
      rcases hN M hMN with ⟨prev, finPos, he, ha, hplay, hrep, hleg⟩
      have hcongr : ∀ k ≤ t,
          play M (fun p : FinPos M => σ ⟨p.eaten, p.angel, p.safe⟩) d' k =
          play M (fun p : FinPos M => σ ⟨p.eaten, p.angel, p.safe⟩) d k := by
        intro k hk
        apply play_congr_lt
        intro j hj
        have hjt : j ≠ t := Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hk)
        simp [d', hjt]
      have hqA : q ≠ finPos.angel := by rw [ha]; exact hq
      refine ⟨eatFin M finPos q hqA hMq, ?_, ha, ?_, ?_⟩
      · simp [eatFin, eat, he]
      · simp only [play, hcongr t (le_refl t), hplay, S_mo_361935.round, hrep, d', ↓reduceIte]
        have hcond : q ≠ finPos.angel ∧ InBox M q := ⟨hqA, hMq⟩
        simp [hcond]
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
        · rw [hcongr k (le_of_lt hlt)]
          have hkt : k ≠ t := Nat.ne_of_lt hlt
          simpa [d', hkt] using hleg k hlt
        · rw [hkeq, hcongr t (le_refl t), hplay]
          simp only [devilWasLegal, hrep, d', ↓reduceIte]
          exact ⟨hqA, hMq⟩

private lemma forcesExit_implies_isWinning (σ : Position → Square)
    (hExit : ∀ n : ℕ, ForcesExit n (fun pos : FinPos n => σ ⟨pos.eaten, pos.angel, pos.safe⟩)) :
    IsWinning σ := by
  intro pos hreach
  rcases reachable_embed σ hreach with ⟨N, t, d, hN⟩
  let M : ℕ := max N 1
  have hMN : N ≤ M := le_max_left N 1
  have hM1 : 1 ≤ M := le_max_right N 1
  let σM : FinPos M → Square := fun p => σ ⟨p.eaten, p.angel, p.safe⟩
  rcases hN M hMN with ⟨finPos, he, ha, hplay, hleg⟩
  let pickQ : Status M → Square := fun s =>
    match s with
    | .inside p =>
        match reply M σM p with
        | .stay pA => if pA.angel = (0, 0) then (1, 0) else (0, 0)
        | _ => (0, 0)
    | _ => (0, 0)
  let seq : ℕ → Status M := Nat.rec (Status.inside (finInitial M)) fun k s =>
    S_mo_361935.round M σM s (if k < t then d k else pickQ s)
  let dFull : ℕ → Square := fun k => if k < t then d k else pickQ (seq k)
  have hseq_eq : ∀ k, play M σM dFull k = seq k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [play, seq, ih, dFull]
  have hd_eq : ∀ k ≤ t, play M σM dFull k = play M σM d k := by
    intro k hk
    apply play_congr_lt
    intro j hj
    have hjt : j < t := Nat.lt_of_lt_of_le hj hk
    simp [dFull, hjt]
  have hAlways : AlwaysLegal M σM dFull := by
    intro k
    by_cases hkt : k < t
    · rw [hd_eq k (le_of_lt hkt)]
      simpa [dFull, hkt] using hleg k hkt
    · rw [hseq_eq k]
      simp only [dFull, hkt, ↓reduceIte, pickQ]
      cases hs : seq k with
      | exited => trivial
      | stuck => trivial
      | inside p =>
          simp only [devilWasLegal]
          cases hr : reply M σM p with
          | exit => trivial
          | illegal => trivial
          | stay pA =>
              simp only []
              by_cases h0 : pA.angel = (0, 0)
              · simp only [h0, ↓reduceIte]
                refine ⟨by decide, ?_⟩
                show S_mo_361935.dist (0, 0) (1, 0) ≤ M
                have : S_mo_361935.dist (0, 0) (1, 0) = 1 := by decide
                omega
              · simp only [h0, ↓reduceIte]
                refine ⟨Ne.symm h0, ?_⟩
                show S_mo_361935.dist (0, 0) (0, 0) ≤ M
                simp [S_mo_361935.dist]
  obtain ⟨T, hT0⟩ := hExit M dFull hAlways
  have hT : play M σM dFull T = Status.exited := hT0
  have hplayM : play M σM d t = Status.inside finPos := hplay
  have hposEq : (⟨finPos.eaten, finPos.angel, finPos.safe⟩ : Position) = pos := by
    cases pos
    simp only [Position.mk.injEq]
    exact ⟨he, ha⟩
  by_contra hnot
  have hnotFin : ¬ legalFin M finPos (σM finPos) := by
    rw [legalFin_iff_legalLanding]
    dsimp only [σM]
    rw [hposEq]
    exact hnot
  have hrepIll : reply M σM finPos = AngelReply.illegal := by
    simp [reply, hnotFin]
  have hstuck : play M σM dFull (t + 1) = Status.stuck := by
    simp only [play, hd_eq t (le_refl t), hplayM, S_mo_361935.round, hrepIll]
  rcases le_or_gt T t with hle | hgt
  · have hEx : play M σM dFull t = Status.exited := by
      have := play_exited_mono M σM dFull hT (t - T)
      rwa [Nat.add_sub_cancel' hle] at this
    rw [hd_eq t (le_refl t), hplayM] at hEx
    cases hEx
  · have hSt : play M σM dFull T = Status.stuck := by
      have := play_stuck_mono M σM dFull hstuck (T - (t + 1))
      rwa [Nat.add_sub_cancel' hgt] at this
    rw [hT] at hSt
    cases hSt

private lemma bitsAux_no_sep (n : ℕ) (acc : List Glyph)
    (hacc : ∀ g ∈ acc, g = Glyph.zero ∨ g = Glyph.one) :
    ∀ g ∈ bitsAux n acc, g = Glyph.zero ∨ g = Glyph.one := by
  induction n using Nat.strong_induction_on generalizing acc with
  | _ n ih =>
      unfold bitsAux
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceDIte]
        exact hacc
      · simp only [h0, ↓reduceDIte]
        apply ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · split_ifs <;> simp
        · exact hacc g hg'

private lemma bits_zero_or_one (n : ℕ) :
    ∀ g ∈ bits n, g = Glyph.zero ∨ g = Glyph.one := by
  unfold bits
  split_ifs
  · intro g hg; cases hg
  · exact bitsAux_no_sep n [] (fun g hg => by cases hg)

private lemma encodeSquare_no_wordSep (p : Square) :
    ∀ g ∈ encodeSquare p, g ≠ Glyph.wordSep := by
  intro g hg
  simp only [encodeSquare, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hg | rfl) | hg
  · rcases bits_zero_or_one (natOfInt p.1) g hg with rfl | rfl <;> decide
  · decide
  · rcases bits_zero_or_one (natOfInt p.2) g hg with rfl | rfl <;> decide

private lemma gridBits_no_wordSep (n : ℕ) (eaten : Finset Square) :
    ∀ g ∈ gridBits n eaten, g ≠ Glyph.wordSep := by
  intro g hg
  simp only [gridBits, List.mem_flatMap, List.mem_map] at hg
  rcases hg with ⟨_, _, _, _, rfl⟩
  split_ifs <;> decide

private lemma takeWhile_append_of_forall {α : Type} (p : α → Bool) (l1 l2 : List α)
    (h1 : ∀ x ∈ l1, p x = true) :
    (l1 ++ l2).takeWhile p = l1 ++ l2.takeWhile p := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
      have ha : p a = true := h1 a (by simp)
      simp only [List.cons_append, List.takeWhile_cons, ha, ↓reduceIte]
      rw [ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))]

private lemma dropWhile_append_of_forall {α : Type} (p : α → Bool) (l1 l2 : List α)
    (h1 : ∀ x ∈ l1, p x = true) :
    (l1 ++ l2).dropWhile p = l2.dropWhile p := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
      have ha : p a = true := h1 a (by simp)
      simp only [List.cons_append, List.dropWhile_cons, ha, ↓reduceIte]
      exact ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))

private lemma foldl_bits_shift (init : ℕ) (l : List Glyph) :
    List.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) init l =
    init * 2 ^ l.length +
      List.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0 l := by
  induction l generalizing init with
  | nil => simp
  | cons g t ih =>
      cases g <;> simp only [List.foldl_cons, List.length_cons, Bool.false_eq_true, ↓reduceIte]
      · rw [ih (2 * init + 0), ih (2 * 0 + 0)]; ring
      · rw [ih (2 * init + 1), ih (2 * 0 + 1)]; ring
      · rw [ih (2 * init + 0), ih (2 * 0 + 0)]; ring
      · rw [ih (2 * init + 0), ih (2 * 0 + 0)]; ring

private lemma foldl_bitsAux (n : ℕ) (acc : List Glyph) :
    List.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0 (bitsAux n acc) =
    n * 2 ^ acc.length +
      List.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0 acc := by
  induction n using Nat.strong_induction_on generalizing acc with
  | _ n ih =>
      unfold bitsAux
      by_cases h0 : n = 0
      · subst h0; simp
      · simp only [h0, ↓reduceDIte]
        rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))]
        by_cases hm : n % 2 = 0
        · simp only [hm, ↓reduceIte, List.length_cons, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
          rw [foldl_bits_shift]
          have hdiv : 2 * (n / 2) = n := by omega
          have hpow : 2 ^ (acc.length + 1) = 2 * 2 ^ acc.length := by ring
          rw [hpow]
          have hmul : n / 2 * (2 * 2 ^ acc.length) = n * 2 ^ acc.length := by
            calc n / 2 * (2 * 2 ^ acc.length) = (2 * (n / 2)) * 2 ^ acc.length := by ring
              _ = n * 2 ^ acc.length := by rw [hdiv]
          simp [hmul]
        · simp only [hm, ↓reduceIte, List.length_cons, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
          rw [foldl_bits_shift]
          have hdiv : 2 * (n / 2) + 1 = n := by omega
          have hpow : 2 ^ (acc.length + 1) = 2 * 2 ^ acc.length := by ring
          rw [hpow]
          simp only [one_mul]
          calc n / 2 * (2 * 2 ^ acc.length) + (2 ^ acc.length +
                List.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0 acc)
              = (2 * (n / 2) + 1) * 2 ^ acc.length +
                List.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0 acc := by ring
            _ = n * 2 ^ acc.length +
                List.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0 acc := by rw [hdiv]

private lemma foldl_bits (n : ℕ) :
    List.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0 (bits n) = n := by
  unfold bits
  split_ifs with h0
  · subst h0; rfl
  · rw [foldl_bitsAux]
    simp

private lemma intOfNat_natOfInt (z : ℤ) :
    (let m := natOfInt z; if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)) = z := by
  cases z with
  | ofNat k =>
      simp only [natOfInt]
      have h2 : (2 * k) / 2 = k := by omega
      simp [h2]
  | negSucc k =>
      simp only [natOfInt]
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [h2]

private lemma decodeSquare_encodeSquare (p : Square) :
    (let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
     let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
     let w := encodeSquare p
     let xBits := w.takeWhile isNotCoordSep
     let yBits := (w.dropWhile isNotCoordSep).drop 1
     let natOfBits : List Glyph → ℕ :=
       List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
     let intOfNat : ℕ → ℤ := fun m =>
       if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
     (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))) = p := by
  dsimp only
  have hx : ∀ g ∈ bits (natOfInt p.1), (match g with | Glyph.coordSep => false | _ => true) = true := by
    intro g hg
    rcases bits_zero_or_one (natOfInt p.1) g hg with rfl | rfl <;> rfl
  have htw : (encodeSquare p).takeWhile (fun g => match g with | Glyph.coordSep => false | _ => true) =
      bits (natOfInt p.1) := by
    unfold encodeSquare
    rw [List.append_assoc, takeWhile_append_of_forall _ _ _ hx]
    simp
  have hdw : ((encodeSquare p).dropWhile (fun g => match g with | Glyph.coordSep => false | _ => true)).drop 1 =
      bits (natOfInt p.2) := by
    unfold encodeSquare
    rw [List.append_assoc, dropWhile_append_of_forall _ _ _ hx]
    simp
  rw [htw, hdw, foldl_bits, foldl_bits]
  exact Prod.ext (intOfNat_natOfInt p.1) (intOfNat_natOfInt p.2)

private lemma gridBits_length (n : ℕ) (eaten : Finset Square) :
    (gridBits n eaten).length = side n * side n := by
  unfold gridBits
  simp [List.length_flatMap]

private lemma zipIdx_gridBits (n : ℕ) (eaten : Finset Square) :
    (gridBits n eaten).zipIdx =
      (List.range (side n)).flatMap fun yShift =>
        (List.range (side n)).map fun xShift =>
          (if cell n xShift yShift ∈ eaten then Glyph.one else Glyph.zero, yShift * side n + xShift) := by
  have haux : ∀ k base : ℕ,
      (((List.range k).flatMap fun yShift =>
          (List.range (side n)).map fun xShift =>
            if cell n xShift yShift ∈ eaten then Glyph.one else Glyph.zero).zipIdx (base * side n)) =
      (List.range k).flatMap fun yShift =>
        (List.range (side n)).map fun xShift =>
          (if cell n xShift yShift ∈ eaten then Glyph.one else Glyph.zero, (base + yShift) * side n + xShift) := by
    intro k
    induction k with
    | zero => intro base; simp
    | succ k ih =>
        intro base
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.zipIdx_append]
        have hlen : ((List.range k).flatMap fun yShift =>
            (List.range (side n)).map fun xShift =>
              if cell n xShift yShift ∈ eaten then Glyph.one else Glyph.zero).length = k * side n := by
          simp [List.length_flatMap]
        rw [hlen, ih base]
        have hadd : base * side n + k * side n = (base + k) * side n := by ring
        rw [hadd]
        rw [List.flatMap_append, List.flatMap_singleton]
        congr 1
        rw [List.zipIdx_map]
        have hrz : ∀ m c : ℕ, (List.range m).zipIdx c = (List.range m).map (fun x => (x, c + x)) := by
          intro m
          induction m with
          | zero => intro c; simp
          | succ m ihm =>
              intro c
              rw [List.range_succ, List.zipIdx_append, ihm c, List.map_append]
              simp [Nat.add_assoc]
        rw [hrz]
        simp [Function.comp]
  have h0 := haux (side n) 0
  simpa [gridBits] using h0

private lemma cell_inj (n : ℕ) {x1 y1 x2 y2 : ℕ}
    (h : cell n x1 y1 = cell n x2 y2) : x1 = x2 ∧ y1 = y2 := by
  simp only [cell, Prod.mk.injEq] at h
  omega

private lemma validListing_finOrder (n : ℕ) (pos : FinPos n) :
    ValidListing pos.eaten
      (((List.range (side n)).flatMap fun yShift =>
        (List.range (side n)).map fun xShift => cell n xShift yShift).filter (fun q => decide (q ∈ pos.eaten))) := by
  let allCells := (List.range (side n)).flatMap fun yShift =>
    (List.range (side n)).map fun xShift => cell n xShift yShift
  have hnodup : allCells.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro y _
      exact List.Nodup.map (fun _ _ h => (cell_inj n h).1) List.nodup_range
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij q hqi hqj
      simp only [List.getElem_range, List.mem_map, List.mem_range] at hqi hqj
      rcases hqi with ⟨x1, _, rfl⟩
      rcases hqj with ⟨x2, _, hEq⟩
      have h12 := cell_inj n hEq
      omega
  refine ⟨hnodup.filter _, fun q => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro hq
  have hin : S_mo_361935.dist (0, 0) q ≤ n := pos.eaten_in q hq
  simp only [S_mo_361935.dist, zero_sub, Int.natAbs_neg, max_le_iff] at hin
  have hxlo : -(n : ℤ) ≤ q.1 := by omega
  have hxhi : q.1 ≤ (n : ℤ) := by omega
  have hylo : -(n : ℤ) ≤ q.2 := by omega
  have hyhi : q.2 ≤ (n : ℤ) := by omega
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, side]
  refine ⟨(q.2 + n).toNat, by omega, (q.1 + n).toNat, by omega, ?_⟩
  ext <;> simp only [cell] <;> omega

private lemma extractAngel_represents {u : List Glyph} {pos : Position} (h : Represents u pos) :
    u.takeWhile (fun g => match g with | Glyph.wordSep => false | _ => true) = encodeSquare pos.angel := by
  rcases h with ⟨order, _, rfl⟩
  unfold encodeOrdered
  have h1 : ∀ g ∈ encodeSquare pos.angel,
      (match g with | Glyph.wordSep => false | _ => true) = true := by
    intro g hg
    have hne := encodeSquare_no_wordSep pos.angel g hg
    cases g <;> simp_all
  rw [takeWhile_append_of_forall _ _ _ h1]
  cases order with
  | nil => simp
  | cons q qs => simp

def H1 : Prop :=
  ∃ σ : Position → Square,
    (∀ n : ℕ, ForcesExit n (fun pos : FinPos n => σ ⟨pos.eaten, pos.angel, pos.safe⟩)) ∧
    ∃ f : List Glyph → List Glyph, TuringInFP f ∧ Agrees σ f

def H2 : Prop :=
  ∀ f : List Glyph → List Glyph, TuringInFP f →
    TuringInFP (fun w : List Glyph =>
      let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
      let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
      let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
      let grid := w.takeWhile isNotWordSep
      let angelEnc := (w.dropWhile isNotWordSep).drop 1
      let s := Nat.sqrt grid.length
      let n := s / 2
      let eatenWords := (grid.zipIdx.filter (fun p => isOne p.1)).flatMap
        (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s)))
      let nextAngelEnc := (f (angelEnc ++ eatenWords)).takeWhile isNotWordSep
      let xBits := nextAngelEnc.takeWhile isNotCoordSep
      let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
      let natOfBits : List Glyph → ℕ :=
        List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
      let intOfNat : ℕ → ℤ := fun m =>
        if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
      let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
      if n < S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc else grid ++ Glyph.wordSep :: nextAngelEnc)

theorem main : H1 → H2 → type_of% @OMA.S_mo_361935.main := by
  rintro ⟨σ, hExit, f, hfFP, hfAgrees⟩ hWrapFP
  have hWin : IsWinning σ := forcesExit_implies_isWinning σ hExit
  refine ⟨⟨σ, hWin, f, hfFP, hfAgrees⟩, ?_⟩
  let σFin : (n : ℕ) → FinPos n → Square := fun n pos => σ ⟨pos.eaten, pos.angel, pos.safe⟩
  let fFin : List Glyph → List Glyph := fun w =>
    let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
    let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
    let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
    let grid := w.takeWhile isNotWordSep
    let angelEnc := (w.dropWhile isNotWordSep).drop 1
    let s := Nat.sqrt grid.length
    let n := s / 2
    let eatenWords := (grid.zipIdx.filter (fun p => isOne p.1)).flatMap
      (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s)))
    let nextAngelEnc := (f (angelEnc ++ eatenWords)).takeWhile isNotWordSep
    let xBits := nextAngelEnc.takeWhile isNotCoordSep
    let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
    let natOfBits : List Glyph → ℕ :=
      List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
    let intOfNat : ℕ → ℤ := fun m =>
      if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
    let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
    if n < S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc else grid ++ Glyph.wordSep :: nextAngelEnc
  refine ⟨σFin, hExit, fFin, hWrapFP f hfFP, ?_⟩
  intro n pos hl
  have hgrid_no : ∀ g ∈ gridBits n pos.eaten,
      (match g with | Glyph.wordSep => false | _ => true) = true := by
    intro g hg
    have hne := gridBits_no_wordSep n pos.eaten g hg
    cases g <;> simp_all
  have htw : (encodeFin n pos).takeWhile (fun g => match g with | Glyph.wordSep => false | _ => true) =
      gridBits n pos.eaten := by
    unfold encodeFin
    rw [takeWhile_append_of_forall _ _ _ hgrid_no]
    simp
  have hdw : ((encodeFin n pos).dropWhile (fun g => match g with | Glyph.wordSep => false | _ => true)).drop 1 =
      encodeSquare pos.angel := by
    unfold encodeFin
    rw [dropWhile_append_of_forall _ _ _ hgrid_no]
    simp
  have hsqrt : Nat.sqrt (gridBits n pos.eaten).length = side n := by
    rw [gridBits_length, Nat.sqrt_eq]
  have hdiv2 : side n / 2 = n := by
    unfold side
    omega
  let order : List Square :=
    ((List.range (side n)).flatMap fun yShift =>
      (List.range (side n)).map fun xShift => cell n xShift yShift).filter (fun q => decide (q ∈ pos.eaten))
  have heaten :
      ((gridBits n pos.eaten).zipIdx.filter (fun p => match p.1 with | Glyph.one => true | _ => false)).flatMap
        (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % side n) (p.2 / side n))) =
      order.flatMap fun q => Glyph.wordSep :: encodeSquare q := by
    rw [zipIdx_gridBits]
    simp only [order, List.filter_flatMap, List.flatMap_assoc]
    congr 1
    funext yShift
    rw [List.filter_map, List.filter_map, List.flatMap_map, List.flatMap_map]
    have hfilt :
        (List.range (side n)).filter
          ((fun p : Glyph × ℕ => match p.1 with | Glyph.one => true | _ => false) ∘
            fun xShift => (if cell n xShift yShift ∈ pos.eaten then Glyph.one else Glyph.zero, yShift * side n + xShift)) =
        (List.range (side n)).filter
          ((fun q => decide (q ∈ pos.eaten)) ∘ fun xShift => cell n xShift yShift) := by
      congr 1
      funext xShift
      simp only [Function.comp]
      by_cases hmem : cell n xShift yShift ∈ pos.eaten <;> simp [hmem]
    rw [hfilt]
    apply List.flatMap_congr
    intro xShift hx
    have hxlt : xShift < side n := List.mem_range.mp (List.mem_of_mem_filter hx)
    have hspos : 0 < side n := by unfold side; omega
    have hmod : (yShift * side n + xShift) % side n = xShift := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxlt]
    have hdiv : (yShift * side n + xShift) / side n = yShift := by
      rw [Nat.mul_comm, Nat.mul_add_div hspos, Nat.div_eq_of_lt hxlt, Nat.add_zero]
    simp [hmod, hdiv]
  have hRepIn : Represents (encodeOrdered pos.angel order) ⟨pos.eaten, pos.angel, pos.safe⟩ :=
    ⟨order, validListing_finOrder n pos, rfl⟩
  have hlLand : legalLanding ⟨pos.eaten, pos.angel, pos.safe⟩ (σFin n pos) :=
    (legalFin_iff_legalLanding pos (σFin n pos)).mp hl
  have hRepOut : Represents (f (encodeOrdered pos.angel order))
      (moveAngel ⟨pos.eaten, pos.angel, pos.safe⟩ (σFin n pos) hlLand.2.2) :=
    hfAgrees ⟨pos.eaten, pos.angel, pos.safe⟩ (encodeOrdered pos.angel order) hRepIn hlLand
  have hNextEnc : (f (encodeOrdered pos.angel order)).takeWhile
      (fun g => match g with | Glyph.wordSep => false | _ => true) = encodeSquare (σFin n pos) :=
    extractAngel_represents hRepOut
  change (let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
          let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
          let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
          let grid := (encodeFin n pos).takeWhile isNotWordSep
          let angelEnc := ((encodeFin n pos).dropWhile isNotWordSep).drop 1
          let s := Nat.sqrt grid.length
          let n' := s / 2
          let eatenWords := (grid.zipIdx.filter (fun p => isOne p.1)).flatMap
            (fun p => Glyph.wordSep :: encodeSquare (cell n' (p.2 % s) (p.2 / s)))
          let nextAngelEnc := (f (angelEnc ++ eatenWords)).takeWhile isNotWordSep
          let xBits := nextAngelEnc.takeWhile isNotCoordSep
          let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
          let natOfBits : List Glyph → ℕ :=
            List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
          let intOfNat : ℕ → ℤ := fun m =>
            if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
          let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
          if n' < S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc else grid ++ Glyph.wordSep :: nextAngelEnc) =
    encodeOutcome n pos (σFin n pos) hl
  dsimp only
  rw [htw, hdw, hsqrt, hdiv2, heaten]
  have hEO : encodeSquare pos.angel ++ order.flatMap (fun q => Glyph.wordSep :: encodeSquare q) =
      encodeOrdered pos.angel order := rfl
  rw [hEO, hNextEnc]
  have hDec := decodeSquare_encodeSquare (σFin n pos)
  dsimp only at hDec
  rw [hDec]
  unfold encodeOutcome Exits
  split_ifs with hex
  · rfl
  · rfl

end OMA.R_mo_361935_R1
