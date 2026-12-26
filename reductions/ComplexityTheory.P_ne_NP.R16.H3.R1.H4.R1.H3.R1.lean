import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1

-- Credit: @Zauberio

/-!
# Book's Theorem (1974): `NE ⊄ E` implies `SPARSE ∩ NP ⊄ P`

Combined with Hartmanis–Immerman–Sewelson (`R16.H3.R1.H4.R1`), this reduction extends the
tally/sparse separation chain inside `ComplexityTheory.P_ne_NP` to Ronald V. Book's classical
padding theorem (1974): if linear-exponential nondeterministic time `NE = NTIME(2^{O(n)})` is not
contained in deterministic linear-exponential time `E = DTIME(2^{O(n)})`, then there exists a
tally (hence sparse) language `S ∈ NP \ P`.

## Construction

Map every bitstring `x : List Bool` bijectively onto positive natural numbers via little-endian
binary with a leading `1`:

`idx x := x.foldr (fun b acc => 2 * acc + cond b 1 0) 1`

which satisfies `2 ^ x.length ≤ idx x < 2 ^ (x.length + 1)`, with exact inverse `decodeIdx : ℕ → List Bool`
given by iterating `(n % 2 = 1)` and `n / 2` until `n ≤ 1`. Given `L ∈ NE \ E` from `H3` with
verifier `R ∈ P` and witness bound `|w| ≤ 2 ^ (c * |x| + c)`, define the unary padded language

`S y := decide (∀ b ∈ y, b = true) && decide (1 ≤ y.length) && L (decodeIdx y.length)`.

## Proof of `main`

1. **Sparsity**: At every length `n`, `S` accepts at most the single all-`true` string
   `List.replicate n true`, so `{v : List.Vector Bool n // S v.toList = true}` is a `Subsingleton`
   of cardinality `≤ 1 ≤ n ^ 1 + 1`.
2. **`S ∈ NP`**: Since `2 ^ (decodeIdx m).length ≤ m` for every `m ≥ 1`, any witness `w` for
   `L (decodeIdx m)` has length `≤ 2 ^ (c * |decodeIdx m| + c) = 2 ^ c * (2 ^ |decodeIdx m|) ^ c
   ≤ 2 ^ c * m ^ c`. By `H1`, checking that `y` is non-empty all-`true`, checking
   `|w| ≤ 2 ^ (c * |decodeIdx |y|| + c)`, and running `R (decodeIdx |y|, w)` lies in `P`.
3. **`S ∉ P`**: If `S ∈ P`, then `H2` places `fun x => S (List.replicate (idx x) true)` in `E`.
   Since `idx x ≥ 1` and `decodeIdx (idx x) = x`, this language equals `L` pointwise, contradicting
   `L ∉ E`.

* `H1` (true, TM closure): unary-decoding and exponential-bound checking for `R ∈ P` lies in `P`.
* `H2` (true, TM closure): padding `x ↦ 1^(idx x)` before running `T ∈ P` runs in `E = DTIME(2^{O(n)})`.
* `H3` (open core): `NE ⊄ E` — some language in `NTIME(2^{O(n)})` is not in `DTIME(2^{O(n)})`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1

open ComplexityTheory BitstringEncoding

/-- Unary-decoding verifier closure for Book's padding theorem: given `c : ℕ` and a
polynomial-time verifier `R`, testing that `y` is non-empty all-`true`, decoding `x = decodeIdx |y|`,
checking `|w| ≤ 2 ^ (c * |x| + c)`, and running `R (x, w)` is computable in polynomial time. -/
def H1 : Prop :=
  let decodeIdxAux : ℕ → ℕ → List Bool :=
    Nat.rec (fun _ => [])
      (fun _ rec n => if n ≤ 1 then [] else decide (n % 2 = 1) :: rec (n / 2))
  let decodeIdx : ℕ → List Bool := fun n => decodeIdxAux n n
  ∀ (c : ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R →
    IsPolyTime (fun yw : List Bool × List Bool =>
      decide (∀ b ∈ yw.1, b = true) &&
      decide (1 ≤ yw.1.length) &&
      decide (yw.2.length ≤ 2 ^ (c * (decodeIdx yw.1.length).length + c)) &&
      R (decodeIdx yw.1.length, yw.2))

/-- Exponential-time padding closure: if a decision problem `T` is in `P`, then the language
`fun x => T (List.replicate (idx x) true)` is decidable in deterministic linear-exponential time
`E = DTIME(2^{O(n)})`. -/
def H2 : Prop :=
  ∀ (T : DecisionProblem), T ∈ P →
    ∃ (k : ℕ)
      (c : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
        (fun x : List Bool =>
          T (List.replicate (x.foldr (fun b acc => 2 * acc + cond b 1 0) 1) true))),
      ∀ n : ℕ, c.time n ≤ 2 ^ (k * n + k)

/-- `NE ⊄ E`: some language in linear-exponential nondeterministic time `NTIME(2^{O(n)})`
(polynomial-time verifier with witness length at most `2 ^ (c * |x| + c)`) is not decidable
in linear-exponential deterministic time `DTIME(2^{O(n)})`. -/
def H3 : Prop :=
  ∃ (L : DecisionProblem) (c : ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ (c * x.length + c) ∧ R (x, w) = true) ∧
    ¬ ∃ (k : ℕ)
      (m : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L),
      ∀ n : ℕ, m.time n ≤ 2 ^ (k * n + k)

lemma one_le_idx (x : List Bool) :
    1 ≤ x.foldr (fun b acc => 2 * acc + cond b 1 0) 1 := by
  induction x with
  | nil => exact le_refl 1
  | cons b t ih =>
    simp only [List.foldr_cons]
    cases b <;> simp only [cond_false, cond_true] <;> omega

lemma two_pow_len_le_idx (x : List Bool) :
    2 ^ x.length ≤ x.foldr (fun b acc => 2 * acc + cond b 1 0) 1 := by
  induction x with
  | nil => exact le_refl 1
  | cons b t ih =>
    simp only [List.length_cons, pow_succ', List.foldr_cons]
    cases b <;> simp only [cond_false, cond_true] <;> omega

lemma idx_lt_two_pow_succ (x : List Bool) :
    x.foldr (fun b acc => 2 * acc + cond b 1 0) 1 < 2 ^ (x.length + 1) := by
  induction x with
  | nil => decide
  | cons b t ih =>
    simp only [List.length_cons, pow_succ', List.foldr_cons]
    cases b <;> simp only [cond_false, cond_true] <;> omega

lemma decodeIdxAux_idx :
    ∀ (x : List Bool) (fuel : ℕ),
      x.foldr (fun b acc => 2 * acc + cond b 1 0) 1 ≤ fuel →
      (Nat.rec (motive := fun _ => ℕ → List Bool) (fun _ => [])
        (fun _ rec n => if n ≤ 1 then [] else decide (n % 2 = 1) :: rec (n / 2))
        fuel (x.foldr (fun b acc => 2 * acc + cond b 1 0) 1)) = x := by
  intro x
  induction x with
  | nil =>
    intro fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ fuel => simp
  | cons b t ih =>
    intro fuel hfuel
    have ht1 : 1 ≤ t.foldr (fun b acc => 2 * acc + cond b 1 0) 1 := one_le_idx t
    cases fuel with
    | zero =>
      simp only [List.foldr_cons] at hfuel
      cases b <;> simp only [cond_false, cond_true] at hfuel <;> omega
    | succ fuel =>
      dsimp only [List.foldr_cons] at hfuel ⊢
      have hge2 : ¬ (2 * t.foldr (fun b acc => 2 * acc + cond b 1 0) 1 + cond b 1 0 ≤ 1) := by
        cases b <;> simp only [cond_false, cond_true] <;> omega
      rw [if_neg hge2]
      have hmod : decide ((2 * t.foldr (fun b acc => 2 * acc + cond b 1 0) 1 + cond b 1 0) % 2 = 1) = b := by
        cases b <;> simp only [cond_false, cond_true, decide_eq_false_iff_not, decide_eq_true_eq] <;> omega
      have hdiv : (2 * t.foldr (fun b acc => 2 * acc + cond b 1 0) 1 + cond b 1 0) / 2 =
          t.foldr (fun b acc => 2 * acc + cond b 1 0) 1 := by
        cases b <;> simp only [cond_false, cond_true] <;> omega
      have hfuel' : t.foldr (fun b acc => 2 * acc + cond b 1 0) 1 ≤ fuel := by
        cases b <;> simp only [cond_false, cond_true] at hfuel <;> omega
      rw [hmod, hdiv, ih fuel hfuel']

lemma two_pow_decodeIdxAux_len_le :
    ∀ (fuel n : ℕ), 1 ≤ n →
      2 ^ (Nat.rec (motive := fun _ => ℕ → List Bool) (fun _ => [])
        (fun _ rec n => if n ≤ 1 then [] else decide (n % 2 = 1) :: rec (n / 2))
        fuel n).length ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    simpa using hn
  | succ fuel ih =>
    intro n hn
    dsimp only
    split_ifs with hle
    · simpa using hn
    · have hdiv1 : 1 ≤ n / 2 := by omega
      have hrec := ih (n / 2) hdiv1
      simp only [List.length_cons, pow_succ']
      omega

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1.H3 := by
  intro hVer hPad hSep
  rcases hSep with ⟨L, c, R, hR, hLspec, hLnotE⟩
  let decodeIdxAux : ℕ → ℕ → List Bool :=
    Nat.rec (fun _ => [])
      (fun _ rec n => if n ≤ 1 then [] else decide (n % 2 = 1) :: rec (n / 2))
  let decodeIdx : ℕ → List Bool := fun n => decodeIdxAux n n
  let S : DecisionProblem := fun y =>
    decide (∀ b ∈ y, b = true) && decide (1 ≤ y.length) && L (decodeIdx y.length)
  refine ⟨S, 1, ?_, ?_, ?_⟩
  · -- `S ∈ NP`
    let q : Polynomial ℕ := Polynomial.C (2 ^ c) * Polynomial.X ^ c
    let R' : List Bool × List Bool → Bool := fun yw =>
      decide (∀ b ∈ yw.1, b = true) &&
      decide (1 ≤ yw.1.length) &&
      decide (yw.2.length ≤ 2 ^ (c * (decodeIdx yw.1.length).length + c)) &&
      R (decodeIdx yw.1.length, yw.2)
    refine ⟨q, R', hVer c R hR, fun y => ?_⟩
    have hq_eval : q.eval y.length = 2 ^ c * y.length ^ c := by
      simp [q]
    constructor
    · intro hSy
      simp only [S, Bool.and_eq_true, decide_eq_true_eq] at hSy
      rcases hSy with ⟨⟨hall, hlen1⟩, hLx⟩
      obtain ⟨w, hwlen, hRw⟩ := (hLspec (decodeIdx y.length)).mp hLx
      have hpow_le : 2 ^ (decodeIdx y.length).length ≤ y.length :=
        two_pow_decodeIdxAux_len_le y.length y.length hlen1
      have hbound : 2 ^ (c * (decodeIdx y.length).length + c) ≤ 2 ^ c * y.length ^ c := by
        rw [pow_add, mul_comm c, pow_mul, mul_comm _ (2 ^ c)]
        exact Nat.mul_le_mul_left (2 ^ c) (Nat.pow_le_pow_left hpow_le c)
      refine ⟨w, ?_, ?_⟩
      · rw [hq_eval]; exact hwlen.trans hbound
      · simp only [R', Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hall, hlen1⟩, hwlen⟩, hRw⟩
    · rintro ⟨w, _, hR'w⟩
      simp only [R', Bool.and_eq_true, decide_eq_true_eq] at hR'w
      rcases hR'w with ⟨⟨⟨hall, hlen1⟩, hwlen⟩, hRw⟩
      simp only [S, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hall, hlen1⟩, (hLspec (decodeIdx y.length)).mpr ⟨w, hwlen, hRw⟩⟩
  · -- Sparsity: at most 1 accepted string per length (`≤ n ^ 1 + 1`)
    intro n
    have hsub : Subsingleton {v : List.Vector Bool n // S v.toList = true} := by
      constructor
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
      simp only [S, Bool.and_eq_true, decide_eq_true_eq] at hv₁ hv₂
      have h1 : v₁.toList = List.replicate n true :=
        List.eq_replicate_iff.mpr ⟨v₁.2, hv₁.1.1⟩
      have h2 : v₂.toList = List.replicate n true :=
        List.eq_replicate_iff.mpr ⟨v₂.2, hv₂.1.1⟩
      exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
    have hcard : Fintype.card {v : List.Vector Bool n // S v.toList = true} ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hge1 : 1 ≤ n ^ 1 + 1 := by simp
    exact hcard.trans hge1
  · -- `S ∉ P`
    intro hSP
    obtain ⟨k, m, htime⟩ := hPad S hSP
    have hSeq : (fun x : List Bool =>
        S (List.replicate (x.foldr (fun b acc => 2 * acc + cond b 1 0) 1) true)) = L := by
      funext x
      have h1 : 1 ≤ x.foldr (fun b acc => 2 * acc + cond b 1 0) 1 := one_le_idx x
      have hdec : decodeIdx (x.foldr (fun b acc => 2 * acc + cond b 1 0) 1) = x :=
        decodeIdxAux_idx x _ (le_refl _)
      dsimp only [S]
      simp only [List.length_replicate, h1, decide_true, hdec]
      have hall : decide (∀ b ∈ List.replicate (x.foldr (fun b acc => 2 * acc + cond b 1 0) 1) true,
          b = true) = true := by
        rw [decide_eq_true_eq]
        intro b hb
        exact List.eq_of_mem_replicate hb
      rw [hall]
      simp
    rw [← hSeq] at hLnotE
    exact hLnotE ⟨k, m, htime⟩

end OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1_H3_R1
