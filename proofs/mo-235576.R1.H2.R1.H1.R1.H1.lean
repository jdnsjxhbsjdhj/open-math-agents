import OMAReductions.R_mo_235576_R1_H2_R1_H1_R1

-- Step mo-235576.R1.H2.R1.H1.R1.H1
-- Credit: @ordinarybob

/-!
# Proof of `mo-235576.R1.H2.R1.H1.R1.H1` (four distinct prime factors above 3)

We show that no odd `b > 1` with `3 < b.minFac` and exactly four distinct prime factors
`5 ≤ p₁ < p₂ < p₃ < p₄` satisfies `σ(2b²) = 2(2b²) - 1`, equivalently `3 σ(b²) = 4b² - 1`.

1. From `3 σ(b²) + 1 = 4b²` and the strict upper bound `σ(p^(2e)) / p^(2e) < p / (p - 1)`,
   we derive `4(p₁ - 1)(p₂ - 1)(p₃ - 1)(p₄ - 1) ≤ 3 p₁ p₂ p₃ p₄` and
   `3 σ(p₁²) σ(p₂²) < 4 p₁² p₂²`. Combined with oddness `p₁ + 2 ≤ p₂`, `p₂ + 2 ≤ p₃`,
   `p₃ + 2 ≤ p₄`, this forces `p₁ ∈ {5, 7, 11}`, `p₂ ≤ 43`, and `p₃ ≤ 510` for all 13
   surviving pairs `(p₁, p₂)`.
2. For each surviving triple `(p₁, p₂, p₃)`, a pure `ℕ` branch-and-bound verifier `checkP4`
   tracks interval bounds on `p₄` and the four exponents `(e₁, e₂, e₃, e₄)`, pruning boxes
   whenever the lower ratio bound reaches `4 / 3`, the upper ratio bound falls below
   `4 / 3 - 1 / (3 b_min²)`, or a singleton `p₄` is divisible by `2, 3, 5`, or `7`.
3. Every branch splits a single integer variable cleanly into `x ≤ M` or `M + 1 ≤ x`,
   giving a compact soundness proof by induction on fuel. Small kernel evaluations
   (`decide +kernel`) discharge all 13 `(p₁, p₂)` pairs.
-/

namespace OMA.Proof_mo_235576_H1

open ArithmeticFunction Finset

/-- Horner evaluation of `1 + p + p^2 + ... + p^n`. -/
def sigmaPowAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => sigmaPowAux p n (acc * p + 1)

/-- Computable `σ(p^(2e)) = 1 + p + ... + p^(2e)`. -/
def sigmaPow (p e : ℕ) : ℕ := sigmaPowAux p (2 * e) 1

lemma sigmaPowAux_eq (p : ℕ) : ∀ (n acc : ℕ),
    sigmaPowAux p n acc = acc * p ^ n + ∑ i ∈ Finset.range n, p ^ i
  | 0, acc => by simp [sigmaPowAux]
  | n + 1, acc => by
      rw [sigmaPowAux, sigmaPowAux_eq p n (acc * p + 1), Finset.sum_range_succ]
      ring

lemma sigmaPow_eq_sum (p e : ℕ) :
    sigmaPow p e = ∑ i ∈ Finset.range (2 * e + 1), p ^ i := by
  unfold sigmaPow
  rw [sigmaPowAux_eq, one_mul, Finset.sum_range_succ]
  omega

lemma sigma_one_prime_pow_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (2 * e)) = sigmaPow p e := by
  rw [sigma_one_apply_prime_pow hp, sigmaPow_eq_sum]

lemma sigmaPow_pos (p e : ℕ) : 0 < sigmaPow p e := by
  rw [sigmaPow_eq_sum, Finset.sum_range_succ']
  simp

lemma pow_le_sigmaPow (p e : ℕ) : p ^ (2 * e) ≤ sigmaPow p e := by
  rw [sigmaPow_eq_sum, Finset.sum_range_succ]
  omega

lemma sigmaPow_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPow p e * (p - 1) + 1 = p ^ (2 * e + 1) := by
  have hz : ((sigmaPow p e : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ (2 * e + 1) - 1 := by
    rw [sigmaPow_eq_sum]
    push_cast
    exact geom_sum_mul (p : ℤ) (2 * e + 1)
  have h1 : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  zify [hp, h1]
  linarith

lemma sigmaPow_lt_ratio (p e : ℕ) (hp : 2 ≤ p) :
    sigmaPow p e * (p - 1) < p * p ^ (2 * e) := by
  have h := sigmaPow_mul_pred p e (by omega)
  rw [pow_succ'] at h
  omega

lemma sigmaPow_mono_e {p e₁ e₂ : ℕ} (hp : 2 ≤ p) (he : e₁ ≤ e₂) :
    sigmaPow p e₁ * p ^ (2 * e₂) ≤ sigmaPow p e₂ * p ^ (2 * e₁) := by
  have h1 := sigmaPow_mul_pred p e₁ (by omega)
  have h2 := sigmaPow_mul_pred p e₂ (by omega)
  have hpow : p ^ (2 * e₁) ≤ p ^ (2 * e₂) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : (sigmaPow p e₁ * p ^ (2 * e₂)) * (p - 1) ≤
      (sigmaPow p e₂ * p ^ (2 * e₁)) * (p - 1) := by
    have lhs_eq : (sigmaPow p e₁ * p ^ (2 * e₂)) * (p - 1) + p ^ (2 * e₂) =
        p ^ (2 * e₁ + 2 * e₂ + 1) := by
      have : (sigmaPow p e₁ * (p - 1) + 1) * p ^ (2 * e₂) =
          p ^ (2 * e₁ + 1) * p ^ (2 * e₂) := by rw [h1]
      rw [← pow_add] at this
      have hexp : 2 * e₁ + 1 + 2 * e₂ = 2 * e₁ + 2 * e₂ + 1 := by omega
      rw [hexp] at this
      linarith
    have rhs_eq : (sigmaPow p e₂ * p ^ (2 * e₁)) * (p - 1) + p ^ (2 * e₁) =
        p ^ (2 * e₁ + 2 * e₂ + 1) := by
      have : (sigmaPow p e₂ * (p - 1) + 1) * p ^ (2 * e₁) =
          p ^ (2 * e₂ + 1) * p ^ (2 * e₁) := by rw [h2]
      rw [← pow_add] at this
      have hexp : 2 * e₂ + 1 + 2 * e₁ = 2 * e₁ + 2 * e₂ + 1 := by omega
      rw [hexp] at this
      linarith
    omega
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

lemma sigmaPow_anti_p {p₁ p₂ e : ℕ} (hp : p₁ ≤ p₂) :
    sigmaPow p₂ e * p₁ ^ (2 * e) ≤ sigmaPow p₁ e * p₂ ^ (2 * e) := by
  rw [sigmaPow_eq_sum, sigmaPow_eq_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : 2 * e = i + (2 * e - i) := by omega
  conv_lhs => rw [hsub, pow_add]
  conv_rhs => rw [hsub, pow_add]
  have h1 : p₁ ^ (2 * e - i) ≤ p₂ ^ (2 * e - i) := Nat.pow_le_pow_left hp _
  have hcomm : p₂ ^ i * (p₁ ^ i * p₁ ^ (2 * e - i)) = (p₁ ^ i * p₂ ^ i) * p₁ ^ (2 * e - i) := by ring
  have hcomm2 : p₁ ^ i * (p₂ ^ i * p₂ ^ (2 * e - i)) = (p₁ ^ i * p₂ ^ i) * p₂ ^ (2 * e - i) := by ring
  rw [hcomm, hcomm2]
  exact Nat.mul_le_mul_left _ h1

/-- Interval bounds `(ln, ld, un, ud, strict)` for `σ(p^(2e)) / p^(2e)` on
`pl ≤ p (≤ pu if pu ≠ 0)` and `el ≤ e (≤ eu if eu ≠ 0)`. -/
def interval1 (pl pu el eu : ℕ) : ℕ × ℕ × ℕ × ℕ × Bool :=
  let (ln, ld) := if pu = 0 then (1, 1) else (sigmaPow pu el, pu ^ (2 * el))
  let (un, ud, sh) := if eu = 0 then (pl, pl - 1, true) else (sigmaPow pl eu, pl ^ (2 * eu), false)
  (ln, ld, un, ud, sh)

lemma interval1_sound {pl pu el eu p e : ℕ}
    (hpl2 : 2 ≤ pl) (hpl : pl ≤ p) (hpu : pu ≠ 0 → p ≤ pu)
    (hel : el ≤ e) (heu : eu ≠ 0 → e ≤ eu) :
    let r := interval1 pl pu el eu
    0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2.1 ∧ 0 < r.2.2.2.1 ∧
    r.1 * p ^ (2 * e) ≤ sigmaPow p e * r.2.1 ∧
    sigmaPow p e * r.2.2.2.1 ≤ r.2.2.1 * p ^ (2 * e) ∧
    (r.2.2.2.2 = true → sigmaPow p e * r.2.2.2.1 < r.2.2.1 * p ^ (2 * e)) := by
  have hp2 : 2 ≤ p := le_trans hpl2 hpl
  have hp0 : 0 < p := by omega
  dsimp only [interval1]
  have hlow : (if pu = 0 then (1, 1) else (sigmaPow pu el, pu ^ (2 * el))).1 * p ^ (2 * e) ≤
      sigmaPow p e * (if pu = 0 then (1, 1) else (sigmaPow pu el, pu ^ (2 * el))).2 ∧
      0 < (if pu = 0 then (1, 1) else (sigmaPow pu el, pu ^ (2 * el))).1 ∧
      0 < (if pu = 0 then (1, 1) else (sigmaPow pu el, pu ^ (2 * el))).2 := by
    split_ifs with h0
    · refine ⟨?_, by omega, by omega⟩
      simpa using pow_le_sigmaPow p e
    · have hppu : p ≤ pu := hpu h0
      have hpu0 : 0 < pu := by omega
      refine ⟨?_, sigmaPow_pos pu el, Nat.pow_pos hpu0⟩
      have h1 : sigmaPow pu el * p ^ (2 * el) ≤ sigmaPow p el * pu ^ (2 * el) :=
        sigmaPow_anti_p hppu
      have h2 : sigmaPow p el * p ^ (2 * e) ≤ sigmaPow p e * p ^ (2 * el) :=
        sigmaPow_mono_e hp2 hel
      have hchain : sigmaPow pu el * p ^ (2 * e) * p ^ (2 * el) ≤
          sigmaPow p e * pu ^ (2 * el) * p ^ (2 * el) := by
        calc sigmaPow pu el * p ^ (2 * e) * p ^ (2 * el)
            = (sigmaPow pu el * p ^ (2 * el)) * p ^ (2 * e) := by ring
          _ ≤ (sigmaPow p el * pu ^ (2 * el)) * p ^ (2 * e) :=
              Nat.mul_le_mul_right _ h1
          _ = (sigmaPow p el * p ^ (2 * e)) * pu ^ (2 * el) := by ring
          _ ≤ (sigmaPow p e * p ^ (2 * el)) * pu ^ (2 * el) :=
              Nat.mul_le_mul_right _ h2
          _ = sigmaPow p e * pu ^ (2 * el) * p ^ (2 * el) := by ring
      exact Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hp0)
  have hhi :
      0 < (if eu = 0 then (pl, pl - 1, true) else (sigmaPow pl eu, pl ^ (2 * eu), false)).1 ∧
      0 < (if eu = 0 then (pl, pl - 1, true) else (sigmaPow pl eu, pl ^ (2 * eu), false)).2.1 ∧
      sigmaPow p e * (if eu = 0 then (pl, pl - 1, true) else (sigmaPow pl eu, pl ^ (2 * eu), false)).2.1 ≤
        (if eu = 0 then (pl, pl - 1, true) else (sigmaPow pl eu, pl ^ (2 * eu), false)).1 * p ^ (2 * e) ∧
      ((if eu = 0 then (pl, pl - 1, true) else (sigmaPow pl eu, pl ^ (2 * eu), false)).2.2 = true →
        sigmaPow p e * (if eu = 0 then (pl, pl - 1, true) else (sigmaPow pl eu, pl ^ (2 * eu), false)).2.1 <
          (if eu = 0 then (pl, pl - 1, true) else (sigmaPow pl eu, pl ^ (2 * eu), false)).1 * p ^ (2 * e)) := by
    split_ifs with h0
    · have hrat : p * (pl - 1) ≤ pl * (p - 1) := by
        zify [show 1 ≤ pl by omega, show 1 ≤ p by omega]
        nlinarith
      have hlt : sigmaPow p e * (p - 1) < p * p ^ (2 * e) := sigmaPow_lt_ratio p e hp2
      have hstrict : sigmaPow p e * (pl - 1) < pl * p ^ (2 * e) := by
        have h6 : sigmaPow p e * (pl - 1) * (p - 1) < pl * p ^ (2 * e) * (p - 1) := by
          calc sigmaPow p e * (pl - 1) * (p - 1)
              = (sigmaPow p e * (p - 1)) * (pl - 1) := by ring
            _ < (p * p ^ (2 * e)) * (pl - 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
            _ = (p * (pl - 1)) * p ^ (2 * e) := by ring
            _ ≤ (pl * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hrat
            _ = pl * p ^ (2 * e) * (p - 1) := by ring
        exact Nat.lt_of_mul_lt_mul_right h6
      dsimp only
      exact ⟨by omega, by omega, hstrict.le, fun _ => hstrict⟩
    · have heeu : e ≤ eu := heu h0
      have hpl0 : 0 < pl := by omega
      refine ⟨sigmaPow_pos pl eu, Nat.pow_pos hpl0, ?_, by simp⟩
      have h1 : sigmaPow p e * p ^ (2 * eu) ≤ sigmaPow p eu * p ^ (2 * e) :=
        sigmaPow_mono_e hp2 heeu
      have h2 : sigmaPow p eu * pl ^ (2 * eu) ≤ sigmaPow pl eu * p ^ (2 * eu) :=
        sigmaPow_anti_p hpl
      have hchain : sigmaPow p e * pl ^ (2 * eu) * p ^ (2 * eu) ≤
          sigmaPow pl eu * p ^ (2 * e) * p ^ (2 * eu) := by
        calc sigmaPow p e * pl ^ (2 * eu) * p ^ (2 * eu)
            = (sigmaPow p e * p ^ (2 * eu)) * pl ^ (2 * eu) := by ring
          _ ≤ (sigmaPow p eu * p ^ (2 * e)) * pl ^ (2 * eu) :=
              Nat.mul_le_mul_right _ h1
          _ = (sigmaPow p eu * pl ^ (2 * eu)) * p ^ (2 * e) := by ring
          _ ≤ (sigmaPow pl eu * p ^ (2 * eu)) * p ^ (2 * e) :=
              Nat.mul_le_mul_right _ h2
          _ = sigmaPow pl eu * p ^ (2 * e) * p ^ (2 * eu) := by ring
      exact Nat.le_of_mul_le_mul_right hchain (Nat.pow_pos hp0)
  exact ⟨hlow.2.1, hlow.2.2, hhi.1, hhi.2.1, hlow.1, hhi.2.2.1, hhi.2.2.2⟩

/-- Search box over `p4` and exponents `(e1, e2, e3, e4)` (`0` upper bound means unbounded). -/
structure Box where
  p4l : ℕ
  p4u : ℕ
  e1l : ℕ
  e1u : ℕ
  e2l : ℕ
  e2u : ℕ
  e3l : ℕ
  e3u : ℕ
  e4l : ℕ
  e4u : ℕ

/-- Outcome of one non-recursive box step. -/
inductive Action
  | pass
  | fail
  | split (b1 b2 : Box)

/-- Heuristic choice of split coordinate (`4` for `p4`, `0..3` for `e1..e4`). -/
def pickCoord (p1 p2 p3 : ℕ) (b : Box) : ℕ :=
  let w (pr el eu : ℕ) : ℕ × ℕ :=
    if eu != 0 && el == eu then (0, 1)
    else
      let rln := sigmaPow pr el
      let rld := pr ^ (2 * el)
      let (run, rud) := if eu == 0 then (pr, pr - 1) else (sigmaPow pr eu, pr ^ (2 * eu))
      (run * rld - rln * rud, rln * rud)
  let w0 := w p1 b.e1l b.e1u
  let w1 := w p2 b.e2l b.e2u
  let w2 := w p3 b.e3l b.e3u
  let w3 := if b.p4u == 0 then (0, 1) else w b.p4l b.e4l b.e4u
  let w4 := if b.p4u != 0 && b.p4l < b.p4u then (b.p4u - b.p4l, (b.p4l - 1) * (b.p4u - 1)) else (0, 1)
  let pick (a : ℕ × ℕ × ℕ) (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    if c.1 * a.2.1 > a.1 * c.2.1 then c else a
  let best :=
    pick (pick (pick (pick (w0.1, w0.2, 0) (w1.1, w1.2, 1)) (w2.1, w2.2, 2))
      (w3.1, w3.2, 3)) (w4.1, w4.2, 4)
  best.2.2

/-- Split one coordinate of `b` using cutoff or heuristic `pickCoord`. -/
def chooseSplit (p1 p2 p3 : ℕ) (b : Box) (l3n l3d u3n u3d : ℕ) : Action :=
  if b.p4u == 0 && 3 * u3n < 4 * u3d then
    let m := max b.p4l ((3 * u3n) / (4 * u3d - 3 * u3n) + 2)
    .split { b with p4u := m } { b with p4l := m + 1, p4u := 0 }
  else if b.p4u != 0 && b.p4l < b.p4u && 3 * l3n < 4 * l3d &&
      (let m := (3 * l3n) / (4 * l3d - 3 * l3n); b.p4l <= m && m < b.p4u) then
    let m := (3 * l3n) / (4 * l3d - 3 * l3n)
    .split { b with p4u := m } { b with p4l := m + 1 }
  else if b.p4u != 0 && b.p4l < b.p4u && 3 * u3n < 4 * u3d &&
      (let m := (3 * u3n) / (4 * u3d - 3 * u3n) + 2; b.p4l <= m && m < b.p4u) then
    let m := (3 * u3n) / (4 * u3d - 3 * u3n) + 2
    .split { b with p4u := m } { b with p4l := m + 1 }
  else
    let k := pickCoord p1 p2 p3 b
    if k == 4 then
      let mid := (b.p4l + b.p4u) / 2
      .split { b with p4u := mid } { b with p4l := mid + 1 }
    else if k == 0 then
      .split { b with e1u := b.e1l } { b with e1l := b.e1l + 1 }
    else if k == 1 then
      .split { b with e2u := b.e2l } { b with e2l := b.e2l + 1 }
    else if k == 2 then
      .split { b with e3u := b.e3l } { b with e3l := b.e3l + 1 }
    else
      .split { b with e4u := b.e4l } { b with e4l := b.e4l + 1 }

/-- Upper-bound pruning condition for a box. -/
def pruneUpper (p1 p2 p3 : ℕ) (b : Box) (un ud : ℕ) (strict : Bool) : Bool :=
  3 * un < 4 * ud &&
    (let gap := 4 * ud - 3 * un
     let bmin := p1 ^ b.e1l * p2 ^ b.e2l * p3 ^ b.e3l * b.p4l ^ b.e4l
     let bmin2 := bmin * bmin
     if strict then ud <= gap * bmin2 else ud < gap * bmin2)

/-- Predicate checking whether all 5 box coordinates are pinned to singletons. -/
def isSingleton (b : Box) : Bool :=
  b.p4u != 0 && b.p4l == b.p4u &&
  b.e1u != 0 && b.e1l == b.e1u && b.e2u != 0 && b.e2l == b.e2u &&
  b.e3u != 0 && b.e3l == b.e3u && b.e4u != 0 && b.e4l == b.e4u

/-- Core interval pruning and branching step given precomputed factor intervals. -/
def stepBoxCore (p1 p2 p3 : ℕ) (b : Box)
    (r1 r2 r3 r4 : ℕ × ℕ × ℕ × ℕ × Bool) : Action :=
  let ln := r1.1 * r2.1 * r3.1 * r4.1
  let ld := r1.2.1 * r2.2.1 * r3.2.1 * r4.2.1
  if 3 * ln >= 4 * ld then .pass
  else
    let un := r1.2.2.1 * r2.2.2.1 * r3.2.2.1 * r4.2.2.1
    let ud := r1.2.2.2.1 * r2.2.2.2.1 * r3.2.2.2.1 * r4.2.2.2.1
    let strict := r1.2.2.2.2 || r2.2.2.2.2 || r3.2.2.2.2 || r4.2.2.2.2
    if pruneUpper p1 p2 p3 b un ud strict then .pass
    else if isSingleton b then
      if 3 * ln + 1 != 4 * ld then .pass else .fail
    else
      chooseSplit p1 p2 p3 b (r1.1 * r2.1 * r3.1) (r1.2.1 * r2.2.1 * r3.2.1)
        (r1.2.2.1 * r2.2.2.1 * r3.2.2.1) (r1.2.2.2.1 * r2.2.2.2.1 * r3.2.2.2.1)

/-- Single non-recursive step: prune by interval/modular bounds, or split one coordinate. -/
def stepBox (p1 p2 p3 : ℕ) (b : Box) : Action :=
  if b.p4u != 0 && b.p4l > b.p4u then .pass
  else if b.p4u != 0 && b.p4l == b.p4u &&
      (b.p4l % 2 == 0 || b.p4l % 3 == 0 || b.p4l % 5 == 0 || b.p4l % 7 == 0) then .pass
  else
    stepBoxCore p1 p2 p3 b
      (interval1 p1 p1 b.e1l b.e1u)
      (interval1 p2 p2 b.e2l b.e2u)
      (interval1 p3 p3 b.e3l b.e3u)
      (interval1 b.p4l b.p4u b.e4l b.e4u)

/-- Fuel-bounded branch-and-bound driver. -/
def checkP4 (p1 p2 p3 : ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
      match stepBox p1 p2 p3 b with
      | .pass => true
      | .fail => false
      | .split b1 b2 => checkP4 p1 p2 p3 fuel b1 && checkP4 p1 p2 p3 fuel b2

/-- Membership of `(p4, e1, e2, e3, e4)` in a search box `b`. -/
def InBox (p4 e1 e2 e3 e4 : ℕ) (b : Box) : Prop :=
  2 ≤ b.p4l ∧ b.p4l ≤ p4 ∧ (b.p4u ≠ 0 → p4 ≤ b.p4u) ∧
  b.e1l ≤ e1 ∧ (b.e1u ≠ 0 → e1 ≤ b.e1u) ∧
  b.e2l ≤ e2 ∧ (b.e2u ≠ 0 → e2 ≤ b.e2u) ∧
  b.e3l ≤ e3 ∧ (b.e3u ≠ 0 → e3 ≤ b.e3u) ∧
  b.e4l ≤ e4 ∧ (b.e4u ≠ 0 → e4 ≤ b.e4u)

private lemma prod4_le {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

private lemma prod4_lt_of_strict {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hb3 : 0 < b3)
    (hs : a1 < b1 ∨ a2 < b2 ∨ a3 < b3 ∨ a4 < b4) :
    a1 * a2 * a3 * a4 < b1 * b2 * b3 * b4 := by
  rcases hs with s1 | s2 | s3 | s4
  · have h12 : a1 * a2 < b1 * b2 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right s1 ha2) (Nat.mul_le_mul_left b1 h2)
    have h123 : a1 * a2 * a3 < b1 * b2 * b3 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h12 ha3) (Nat.mul_le_mul_left (b1 * b2) h3)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h123 ha4) (Nat.mul_le_mul_left _ h4)
  · have h12 : a1 * a2 < b1 * b2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right a2 h1) (Nat.mul_lt_mul_of_pos_left s2 hb1)
    have h123 : a1 * a2 * a3 < b1 * b2 * b3 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h12 ha3) (Nat.mul_le_mul_left (b1 * b2) h3)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h123 ha4) (Nat.mul_le_mul_left _ h4)
  · have h12 : a1 * a2 ≤ b1 * b2 := Nat.mul_le_mul h1 h2
    have h123 : a1 * a2 * a3 < b1 * b2 * b3 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right a3 h12) (Nat.mul_lt_mul_of_pos_left s3 (Nat.mul_pos hb1 hb2))
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h123 ha4) (Nat.mul_le_mul_left _ h4)
  · have h123 : a1 * a2 * a3 ≤ b1 * b2 * b3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact lt_of_le_of_lt (Nat.mul_le_mul_right a4 h123)
      (Nat.mul_lt_mul_of_pos_left s4 (Nat.mul_pos (Nat.mul_pos hb1 hb2) hb3))

private lemma inBox_split_p4 {p4 e1 e2 e3 e4 m : ℕ} {b : Box}
    (hb : InBox p4 e1 e2 e3 e4 b) (hm : 1 ≤ m) :
    InBox p4 e1 e2 e3 e4 { b with p4u := m } ∨
    InBox p4 e1 e2 e3 e4 { b with p4l := m + 1 } := by
  obtain ⟨h2, h4l, h4u, h1l, h1u, h2l, h2u, h3l, h3u, he4l, he4u⟩ := hb
  dsimp only [InBox]
  rcases le_or_gt p4 m with hle | hgt
  · exact Or.inl ⟨h2, h4l, fun _ => hle, h1l, h1u, h2l, h2u, h3l, h3u, he4l, he4u⟩
  · exact Or.inr ⟨by omega, by omega, h4u, h1l, h1u, h2l, h2u, h3l, h3u, he4l, he4u⟩

private lemma inBox_split_p4_unbounded {p4 e1 e2 e3 e4 m : ℕ} {b : Box}
    (hb : InBox p4 e1 e2 e3 e4 b) (hm : 1 ≤ m) :
    InBox p4 e1 e2 e3 e4 { b with p4u := m } ∨
    InBox p4 e1 e2 e3 e4 { b with p4l := m + 1, p4u := 0 } := by
  obtain ⟨h2, h4l, _, h1l, h1u, h2l, h2u, h3l, h3u, he4l, he4u⟩ := hb
  dsimp only [InBox]
  rcases le_or_gt p4 m with hle | hgt
  · exact Or.inl ⟨h2, h4l, fun _ => hle, h1l, h1u, h2l, h2u, h3l, h3u, he4l, he4u⟩
  · exact Or.inr ⟨by omega, by omega, fun h => absurd rfl h, h1l, h1u, h2l, h2u, h3l, h3u, he4l, he4u⟩

/-- Soundness predicate for a single box step. -/
def ActionSound (p4 e1 e2 e3 e4 : ℕ) : Action → Prop
  | .pass => False
  | .fail => True
  | .split b1 b2 => InBox p4 e1 e2 e3 e4 b1 ∨ InBox p4 e1 e2 e3 e4 b2

lemma chooseSplit_sound {p1 p2 p3 p4 e1 e2 e3 e4 l3n l3d u3n u3d : ℕ} {b : Box}
    (hb : InBox p4 e1 e2 e3 e4 b) :
    ActionSound p4 e1 e2 e3 e4 (chooseSplit p1 p2 p3 b l3n l3d u3n u3d) := by
  have hb0 := hb
  obtain ⟨hp4l2, hp4l, hp4u, he1l, he1u, he2l, he2u, he3l, he3u, he4l, he4u⟩ := hb
  unfold chooseSplit
  by_cases h6 : (b.p4u == 0 && decide (3 * u3n < 4 * u3d)) = true
  · rw [if_pos h6]
    exact inBox_split_p4_unbounded hb0 (by omega)
  · rw [if_neg h6]
    by_cases h7 : (b.p4u != 0 && decide (b.p4l < b.p4u) && decide (3 * l3n < 4 * l3d) &&
        (let m := 3 * l3n / (4 * l3d - 3 * l3n); decide (b.p4l ≤ m) && decide (m < b.p4u))) = true
    · rw [if_pos h7]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
      exact inBox_split_p4 hb0 (by omega)
    · rw [if_neg h7]
      by_cases h8 : (b.p4u != 0 && decide (b.p4l < b.p4u) && decide (3 * u3n < 4 * u3d) &&
          (let m := 3 * u3n / (4 * u3d - 3 * u3n) + 2; decide (b.p4l ≤ m) && decide (m < b.p4u))) = true
      · rw [if_pos h8]
        exact inBox_split_p4 hb0 (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _))
      · rw [if_neg h8]
        change ActionSound p4 e1 e2 e3 e4
          (let k := pickCoord p1 p2 p3 b
           if (k == 4) = true then
             let mid := (b.p4l + b.p4u) / 2
             .split { b with p4u := mid } { b with p4l := mid + 1 }
           else if (k == 0) = true then
             .split { b with e1u := b.e1l } { b with e1l := b.e1l + 1 }
           else if (k == 1) = true then
             .split { b with e2u := b.e2l } { b with e2l := b.e2l + 1 }
           else if (k == 2) = true then
             .split { b with e3u := b.e3l } { b with e3l := b.e3l + 1 }
           else
             .split { b with e4u := b.e4l } { b with e4l := b.e4l + 1 })
        generalize pickCoord p1 p2 p3 b = k
        dsimp only
        by_cases hk4 : (k == 4) = true
        · rw [if_pos hk4]
          exact inBox_split_p4 hb0 (by omega)
        · rw [if_neg hk4]
          by_cases hk0 : (k == 0) = true
          · rw [if_pos hk0]
            dsimp only [ActionSound, InBox]
            rcases eq_or_lt_of_le he1l with heq1 | hlt1
            · exact Or.inl ⟨hp4l2, hp4l, hp4u, he1l, fun _ => heq1.symm.le, he2l, he2u, he3l, he3u, he4l, he4u⟩
            · exact Or.inr ⟨hp4l2, hp4l, hp4u, hlt1, he1u, he2l, he2u, he3l, he3u, he4l, he4u⟩
          · rw [if_neg hk0]
            by_cases hk1 : (k == 1) = true
            · rw [if_pos hk1]
              dsimp only [ActionSound, InBox]
              rcases eq_or_lt_of_le he2l with heq2 | hlt2
              · exact Or.inl ⟨hp4l2, hp4l, hp4u, he1l, he1u, he2l, fun _ => heq2.symm.le, he3l, he3u, he4l, he4u⟩
              · exact Or.inr ⟨hp4l2, hp4l, hp4u, he1l, he1u, hlt2, he2u, he3l, he3u, he4l, he4u⟩
            · rw [if_neg hk1]
              by_cases hk2 : (k == 2) = true
              · rw [if_pos hk2]
                dsimp only [ActionSound, InBox]
                rcases eq_or_lt_of_le he3l with heq3 | hlt3
                · exact Or.inl ⟨hp4l2, hp4l, hp4u, he1l, he1u, he2l, he2u, he3l, fun _ => heq3.symm.le, he4l, he4u⟩
                · exact Or.inr ⟨hp4l2, hp4l, hp4u, he1l, he1u, he2l, he2u, hlt3, he3u, he4l, he4u⟩
              · rw [if_neg hk2]
                dsimp only [ActionSound, InBox]
                rcases eq_or_lt_of_le he4l with heq4 | hlt4
                · exact Or.inl ⟨hp4l2, hp4l, hp4u, he1l, he1u, he2l, he2u, he3l, he3u, he4l, fun _ => heq4.symm.le⟩
                · exact Or.inr ⟨hp4l2, hp4l, hp4u, he1l, he1u, he2l, he2u, he3l, he3u, hlt4, he4u⟩

private lemma interval1_singleton {p e : ℕ} (hp : p ≠ 0) :
    (interval1 p p e e).1 = sigmaPow p e ∧ (interval1 p p e e).2.1 = p ^ (2 * e) := by
  simp [interval1, hp]

private lemma pruneLower_sound {S B2 ln ld : ℕ}
    (heq : 3 * S + 1 = 4 * B2) (hld_pos : 0 < ld)
    (hln : ln * B2 ≤ S * ld) (h3 : 3 * ln ≥ 4 * ld) : False := by
  have hstep1 : 4 * ld * B2 ≤ 3 * ln * B2 := Nat.mul_le_mul_right B2 h3
  have hstep2 : 3 * ln * B2 ≤ 3 * S * ld := by
    calc 3 * ln * B2 = 3 * (ln * B2) := by ring
      _ ≤ 3 * (S * ld) := Nat.mul_le_mul_left 3 hln
      _ = 3 * S * ld := by ring
  have hstep3 : 3 * S * ld + ld = 4 * ld * B2 := by
    calc 3 * S * ld + ld = (3 * S + 1) * ld := by ring
      _ = (4 * B2) * ld := by rw [heq]
      _ = 4 * ld * B2 := by ring
  omega

private lemma pruneUpper_sound {p1 p2 p3 S B2 un ud : ℕ} {b : Box} {strict : Bool}
    (heq : 3 * S + 1 = 4 * B2)
    (hbmin_le : (p1 ^ b.e1l * p2 ^ b.e2l * p3 ^ b.e3l * b.p4l ^ b.e4l) *
        (p1 ^ b.e1l * p2 ^ b.e2l * p3 ^ b.e3l * b.p4l ^ b.e4l) ≤ B2)
    (hS_le : S * ud ≤ un * B2)
    (hS_lt : strict = true → S * ud < un * B2)
    (h4 : pruneUpper p1 p2 p3 b un ud strict = true) : False := by
  unfold pruneUpper at h4
  dsimp only at h4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  have hgap_eq : 3 * un + (4 * ud - 3 * un) = 4 * ud := by omega
  have hgap_bmin := Nat.mul_le_mul_left (4 * ud - 3 * un) hbmin_le
  have h4eq : 3 * S * ud + ud = 4 * ud * B2 := by
    calc 3 * S * ud + ud = (3 * S + 1) * ud := by ring
      _ = (4 * B2) * ud := by rw [heq]
      _ = 4 * ud * B2 := by ring
  have h4split : 4 * ud * B2 = 3 * un * B2 + (4 * ud - 3 * un) * B2 := by
    calc 4 * ud * B2 = (3 * un + (4 * ud - 3 * un)) * B2 := by rw [hgap_eq]
      _ = 3 * un * B2 + (4 * ud - 3 * un) * B2 := by ring
  cases strict with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h4
      have h3le : 3 * S * ud ≤ 3 * un * B2 := by
        calc 3 * S * ud = 3 * (S * ud) := by ring
          _ ≤ 3 * (un * B2) := Nat.mul_le_mul_left 3 hS_le
          _ = 3 * un * B2 := by ring
      omega
  | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at h4
      have h3lt : 3 * S * ud < 3 * un * B2 := by
        calc 3 * S * ud = 3 * (S * ud) := by ring
          _ < 3 * (un * B2) := Nat.mul_lt_mul_of_pos_left (hS_lt rfl) (by decide)
          _ = 3 * un * B2 := by ring
      omega

private lemma stepBoxCore_sound {p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : 2 ≤ p1) (hp2 : 2 ≤ p2) (hp3 : 2 ≤ p3)
    (heq : 3 * (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) + 1 =
      4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)))
    {b : Box} (hb : InBox p4 e1 e2 e3 e4 b)
    {r1 r2 r3 r4 : ℕ × ℕ × ℕ × ℕ × Bool}
    (hr1_eq : r1 = interval1 p1 p1 b.e1l b.e1u)
    (hr2_eq : r2 = interval1 p2 p2 b.e2l b.e2u)
    (hr3_eq : r3 = interval1 p3 p3 b.e3l b.e3u)
    (hr4_eq : r4 = interval1 b.p4l b.p4u b.e4l b.e4u) :
    ActionSound p4 e1 e2 e3 e4 (stepBoxCore p1 p2 p3 b r1 r2 r3 r4) := by
  have hb0 := hb
  obtain ⟨hp4l2, hp4l, hp4u, he1l, he1u, he2l, he2u, he3l, he3u, he4l, he4u⟩ := hb
  have hr1 : 0 < r1.1 ∧ 0 < r1.2.1 ∧ 0 < r1.2.2.1 ∧ 0 < r1.2.2.2.1 ∧
      r1.1 * p1 ^ (2 * e1) ≤ sigmaPow p1 e1 * r1.2.1 ∧
      sigmaPow p1 e1 * r1.2.2.2.1 ≤ r1.2.2.1 * p1 ^ (2 * e1) ∧
      (r1.2.2.2.2 = true → sigmaPow p1 e1 * r1.2.2.2.1 < r1.2.2.1 * p1 ^ (2 * e1)) := by
    rw [hr1_eq]
    exact interval1_sound (pl := p1) (pu := p1) (el := b.e1l) (eu := b.e1u)
      hp1 le_rfl (fun _ => le_rfl) he1l he1u
  have hr2 : 0 < r2.1 ∧ 0 < r2.2.1 ∧ 0 < r2.2.2.1 ∧ 0 < r2.2.2.2.1 ∧
      r2.1 * p2 ^ (2 * e2) ≤ sigmaPow p2 e2 * r2.2.1 ∧
      sigmaPow p2 e2 * r2.2.2.2.1 ≤ r2.2.2.1 * p2 ^ (2 * e2) ∧
      (r2.2.2.2.2 = true → sigmaPow p2 e2 * r2.2.2.2.1 < r2.2.2.1 * p2 ^ (2 * e2)) := by
    rw [hr2_eq]
    exact interval1_sound (pl := p2) (pu := p2) (el := b.e2l) (eu := b.e2u)
      hp2 le_rfl (fun _ => le_rfl) he2l he2u
  have hr3 : 0 < r3.1 ∧ 0 < r3.2.1 ∧ 0 < r3.2.2.1 ∧ 0 < r3.2.2.2.1 ∧
      r3.1 * p3 ^ (2 * e3) ≤ sigmaPow p3 e3 * r3.2.1 ∧
      sigmaPow p3 e3 * r3.2.2.2.1 ≤ r3.2.2.1 * p3 ^ (2 * e3) ∧
      (r3.2.2.2.2 = true → sigmaPow p3 e3 * r3.2.2.2.1 < r3.2.2.1 * p3 ^ (2 * e3)) := by
    rw [hr3_eq]
    exact interval1_sound (pl := p3) (pu := p3) (el := b.e3l) (eu := b.e3u)
      hp3 le_rfl (fun _ => le_rfl) he3l he3u
  have hr4 : 0 < r4.1 ∧ 0 < r4.2.1 ∧ 0 < r4.2.2.1 ∧ 0 < r4.2.2.2.1 ∧
      r4.1 * p4 ^ (2 * e4) ≤ sigmaPow p4 e4 * r4.2.1 ∧
      sigmaPow p4 e4 * r4.2.2.2.1 ≤ r4.2.2.1 * p4 ^ (2 * e4) ∧
      (r4.2.2.2.2 = true → sigmaPow p4 e4 * r4.2.2.2.1 < r4.2.2.1 * p4 ^ (2 * e4)) := by
    rw [hr4_eq]
    exact interval1_sound (pl := b.p4l) (pu := b.p4u) (el := b.e4l) (eu := b.e4u)
      hp4l2 hp4l hp4u he4l he4u
  unfold stepBoxCore
  dsimp only
  by_cases h3 : 3 * (r1.1 * r2.1 * r3.1 * r4.1) ≥ 4 * (r1.2.1 * r2.2.1 * r3.2.1 * r4.2.1)
  · rw [if_pos h3]
    dsimp only [ActionSound]
    have hld_pos : 0 < r1.2.1 * r2.2.1 * r3.2.1 * r4.2.1 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr1.2.1 hr2.2.1) hr3.2.1) hr4.2.1
    have hmul := prod4_le hr1.2.2.2.2.1 hr2.2.2.2.2.1 hr3.2.2.2.2.1 hr4.2.2.2.2.1
    have hln : (r1.1 * r2.1 * r3.1 * r4.1) *
        (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) ≤
        (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) *
        (r1.2.1 * r2.2.1 * r3.2.1 * r4.2.1) := by
      have hrew1 : r1.1 * p1 ^ (2 * e1) * (r2.1 * p2 ^ (2 * e2)) *
          (r3.1 * p3 ^ (2 * e3)) * (r4.1 * p4 ^ (2 * e4)) =
          (r1.1 * r2.1 * r3.1 * r4.1) *
          (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by ring
      have hrew2 : sigmaPow p1 e1 * r1.2.1 * (sigmaPow p2 e2 * r2.2.1) *
          (sigmaPow p3 e3 * r3.2.1) * (sigmaPow p4 e4 * r4.2.1) =
          (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) *
          (r1.2.1 * r2.2.1 * r3.2.1 * r4.2.1) := by ring
      linarith
    exact pruneLower_sound heq hld_pos hln h3
  · rw [if_neg h3]
    by_cases h4 : pruneUpper p1 p2 p3 b
        (r1.2.2.1 * r2.2.2.1 * r3.2.2.1 * r4.2.2.1)
        (r1.2.2.2.1 * r2.2.2.2.1 * r3.2.2.2.1 * r4.2.2.2.1)
        (r1.2.2.2.2 || r2.2.2.2.2 || r3.2.2.2.2 || r4.2.2.2.2) = true
    · rw [if_pos h4]
      dsimp only [ActionSound]
      have hbmin_le : (p1 ^ b.e1l * p2 ^ b.e2l * p3 ^ b.e3l * b.p4l ^ b.e4l) *
          (p1 ^ b.e1l * p2 ^ b.e2l * p3 ^ b.e3l * b.p4l ^ b.e4l) ≤
          p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
        have hb1 : p1 ^ b.e1l ≤ p1 ^ e1 := Nat.pow_le_pow_right (by omega) he1l
        have hb2 : p2 ^ b.e2l ≤ p2 ^ e2 := Nat.pow_le_pow_right (by omega) he2l
        have hb3 : p3 ^ b.e3l ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) he3l
        have hb4 : b.p4l ^ b.e4l ≤ p4 ^ e4 :=
          le_trans (Nat.pow_le_pow_left hp4l b.e4l) (Nat.pow_le_pow_right (by omega) he4l)
        have hb' := prod4_le hb1 hb2 hb3 hb4
        have hsq := Nat.mul_le_mul hb' hb'
        have hB2 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) *
            (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) =
            p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by ring
        linarith
      have hS_le : (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) *
          (r1.2.2.2.1 * r2.2.2.2.1 * r3.2.2.2.1 * r4.2.2.2.1) ≤
          (r1.2.2.1 * r2.2.2.1 * r3.2.2.1 * r4.2.2.1) *
          (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by
        have hle := prod4_le hr1.2.2.2.2.2.1 hr2.2.2.2.2.2.1 hr3.2.2.2.2.2.1 hr4.2.2.2.2.2.1
        have hrew1 : sigmaPow p1 e1 * r1.2.2.2.1 * (sigmaPow p2 e2 * r2.2.2.2.1) *
            (sigmaPow p3 e3 * r3.2.2.2.1) * (sigmaPow p4 e4 * r4.2.2.2.1) =
            (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) *
            (r1.2.2.2.1 * r2.2.2.2.1 * r3.2.2.2.1 * r4.2.2.2.1) := by ring
        have hrew2 : r1.2.2.1 * p1 ^ (2 * e1) * (r2.2.2.1 * p2 ^ (2 * e2)) *
            (r3.2.2.1 * p3 ^ (2 * e3)) * (r4.2.2.1 * p4 ^ (2 * e4)) =
            (r1.2.2.1 * r2.2.2.1 * r3.2.2.1 * r4.2.2.1) *
            (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by ring
        linarith
      have hS_lt : (r1.2.2.2.2 || r2.2.2.2.2 || r3.2.2.2.2 || r4.2.2.2.2) = true →
          (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) *
          (r1.2.2.2.1 * r2.2.2.2.1 * r3.2.2.2.1 * r4.2.2.2.1) <
          (r1.2.2.1 * r2.2.2.1 * r3.2.2.1 * r4.2.2.1) *
          (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by
        intro hst
        have hlt_or : sigmaPow p1 e1 * r1.2.2.2.1 < r1.2.2.1 * p1 ^ (2 * e1) ∨
            sigmaPow p2 e2 * r2.2.2.2.1 < r2.2.2.1 * p2 ^ (2 * e2) ∨
            sigmaPow p3 e3 * r3.2.2.2.1 < r3.2.2.1 * p3 ^ (2 * e3) ∨
            sigmaPow p4 e4 * r4.2.2.2.1 < r4.2.2.1 * p4 ^ (2 * e4) := by
          simp only [Bool.or_eq_true] at hst
          rcases hst with ((s1 | s2) | s3) | s4
          · exact Or.inl (hr1.2.2.2.2.2.2 s1)
          · exact Or.inr (Or.inl (hr2.2.2.2.2.2.2 s2))
          · exact Or.inr (Or.inr (Or.inl (hr3.2.2.2.2.2.2 s3)))
          · exact Or.inr (Or.inr (Or.inr (hr4.2.2.2.2.2.2 s4)))
        have hstrict := prod4_lt_of_strict
          hr1.2.2.2.2.2.1 hr2.2.2.2.2.2.1 hr3.2.2.2.2.2.1 hr4.2.2.2.2.2.1
          (Nat.mul_pos (sigmaPow_pos p2 e2) hr2.2.2.2.1)
          (Nat.mul_pos (sigmaPow_pos p3 e3) hr3.2.2.2.1)
          (Nat.mul_pos (sigmaPow_pos p4 e4) hr4.2.2.2.1)
          (Nat.mul_pos hr1.2.2.1 (Nat.pow_pos (by omega)))
          (Nat.mul_pos hr2.2.2.1 (Nat.pow_pos (by omega)))
          (Nat.mul_pos hr3.2.2.1 (Nat.pow_pos (by omega)))
          hlt_or
        have hrew1 : sigmaPow p1 e1 * r1.2.2.2.1 * (sigmaPow p2 e2 * r2.2.2.2.1) *
            (sigmaPow p3 e3 * r3.2.2.2.1) * (sigmaPow p4 e4 * r4.2.2.2.1) =
            (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) *
            (r1.2.2.2.1 * r2.2.2.2.1 * r3.2.2.2.1 * r4.2.2.2.1) := by ring
        have hrew2 : r1.2.2.1 * p1 ^ (2 * e1) * (r2.2.2.1 * p2 ^ (2 * e2)) *
            (r3.2.2.1 * p3 ^ (2 * e3)) * (r4.2.2.1 * p4 ^ (2 * e4)) =
            (r1.2.2.1 * r2.2.2.1 * r3.2.2.1 * r4.2.2.1) *
            (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by ring
        linarith
      exact pruneUpper_sound heq hbmin_le hS_le hS_lt h4
    · rw [if_neg h4]
      by_cases h5 : isSingleton b = true
      · rw [if_pos h5]
        by_cases h5b : (3 * (r1.1 * r2.1 * r3.1 * r4.1) + 1 !=
            4 * (r1.2.1 * r2.2.1 * r3.2.1 * r4.2.1)) = true
        · rw [if_pos h5b]
          dsimp only [ActionSound]
          simp only [isSingleton, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h5
          simp only [bne_iff_ne, ne_eq] at h5b
          rcases h5 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp4une, hp4lu⟩, he1une⟩, he1lu⟩, he2une⟩, he2lu⟩,
            he3une⟩, he3lu⟩, he4une⟩, he4lu⟩
          have hp4eq : p4 = b.p4l := le_antisymm (hp4lu ▸ hp4u hp4une) hp4l
          have he1eq : e1 = b.e1l := le_antisymm (he1lu ▸ he1u he1une) he1l
          have he2eq : e2 = b.e2l := le_antisymm (he2lu ▸ he2u he2une) he2l
          have he3eq : e3 = b.e3l := le_antisymm (he3lu ▸ he3u he3une) he3l
          have he4eq : e4 = b.e4l := le_antisymm (he4lu ▸ he4u he4une) he4l
          have h1s := interval1_singleton (p := p1) (e := b.e1l) (by omega)
          have h2s := interval1_singleton (p := p2) (e := b.e2l) (by omega)
          have h3s := interval1_singleton (p := p3) (e := b.e3l) (by omega)
          have h4s := interval1_singleton (p := b.p4l) (e := b.e4l) (by omega)
          rw [hr1_eq, hr2_eq, hr3_eq, hr4_eq, ← hp4lu, ← he1lu, ← he2lu, ← he3lu, ← he4lu] at h5b
          rw [h1s.1, h1s.2, h2s.1, h2s.2, h3s.1, h3s.2, h4s.1, h4s.2] at h5b
          rw [← hp4eq, ← he1eq, ← he2eq, ← he3eq, ← he4eq] at h5b
          exact h5b heq
        · rw [if_neg h5b]
          trivial
      · rw [if_neg h5]
        exact chooseSplit_sound hb0

lemma stepBox_sound {p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : 2 ≤ p1) (hp2 : 2 ≤ p2) (hp3 : 2 ≤ p3)
    (hp4_2 : p4 % 2 ≠ 0) (hp4_3 : p4 % 3 ≠ 0) (hp4_5 : p4 % 5 ≠ 0) (hp4_7 : p4 % 7 ≠ 0)
    (heq : 3 * (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) + 1 =
      4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)))
    {b : Box} (hb : InBox p4 e1 e2 e3 e4 b) :
    ActionSound p4 e1 e2 e3 e4 (stepBox p1 p2 p3 b) := by
  have hb0 := hb
  obtain ⟨hp4l2, hp4l, hp4u, he1l, he1u, he2l, he2u, he3l, he3u, he4l, he4u⟩ := hb
  unfold stepBox
  by_cases h1 : (b.p4u != 0 && decide (b.p4l > b.p4u)) = true
  · rw [if_pos h1]
    dsimp only [ActionSound]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h1
    exact absurd (le_trans hp4l (hp4u h1.1)) (not_le_of_gt h1.2)
  · rw [if_neg h1]
    by_cases h2 : (b.p4u != 0 && b.p4l == b.p4u &&
        (b.p4l % 2 == 0 || b.p4l % 3 == 0 || b.p4l % 5 == 0 || b.p4l % 7 == 0)) = true
    · rw [if_pos h2]
      dsimp only [ActionSound]
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h2
      have hp4eq : p4 = b.p4l := le_antisymm (h2.1.2 ▸ hp4u h2.1.1) hp4l
      rw [hp4eq] at hp4_2 hp4_3 hp4_5 hp4_7
      rcases h2.2 with ((h | h) | h) | h
      · exact hp4_2 h
      · exact hp4_3 h
      · exact hp4_5 h
      · exact hp4_7 h
    · rw [if_neg h2]
      exact stepBoxCore_sound hp1 hp2 hp3 heq hb0 rfl rfl rfl rfl

lemma checkP4_sound {p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : 2 ≤ p1) (hp2 : 2 ≤ p2) (hp3 : 2 ≤ p3)
    (hp4_2 : p4 % 2 ≠ 0) (hp4_3 : p4 % 3 ≠ 0) (hp4_5 : p4 % 5 ≠ 0) (hp4_7 : p4 % 7 ≠ 0)
    (heq : 3 * (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) + 1 =
      4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4))) :
    ∀ (fuel : ℕ) (b : Box), InBox p4 e1 e2 e3 e4 b → checkP4 p1 p2 p3 fuel b = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [checkP4] at h
  | succ fuel ih =>
      intro b hb hchk
      unfold checkP4 at hchk
      have hst := stepBox_sound hp1 hp2 hp3 hp4_2 hp4_3 hp4_5 hp4_7 heq hb
      cases hs : stepBox p1 p2 p3 b with
      | pass => rw [hs] at hst; exact hst
      | fail => rw [hs] at hchk; simp at hchk
      | split b1 b2 =>
          rw [hs] at hst hchk
          rw [Bool.and_eq_true] at hchk
          rcases hst with h1 | h2
          · exact ih b1 h1 hchk.1
          · exact ih b2 h2 hchk.2

/-- Small-divisor primality filter for `p ≤ 511`. -/
def passSmallPrimes (n : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19].all fun d => !(d < n && n % d == 0)

lemma passSmallPrimes_of_prime {p : ℕ} (hp : p.Prime) : passSmallPrimes p = true := by
  unfold passSmallPrimes
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_true_eq, beq_eq_false_iff_ne]
  intro d hd hdp hmod
  have h1 : 1 < d := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

/-- Check all `p3 ∈ [lo, hi)` for a fixed pair `(p1, p2)`. -/
def checkPairRange (p1 p2 lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun k =>
    let p3 := lo + k
    if p3 <= p2 || !passSmallPrimes p3 then true
    else if 3 * sigmaPow p1 1 * sigmaPow p2 1 * sigmaPow p3 1 >=
        4 * (p1 * p1) * (p2 * p2) * (p3 * p3) then true
    else if 3 * p1 * p2 * p3 * (p3 + 2) <
        4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p3 + 1) then true
    else checkP4 p1 p2 p3 35 ⟨p3 + 2, 0, 1, 0, 1, 0, 1, 0, 1, 0⟩

lemma ratio_upper_four {p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : 5 ≤ p1) (hp2 : p1 < p2) (hp3 : p2 < p3) (hp4 : p3 < p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (heq : 3 * (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) + 1 =
      4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4))) :
    4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) ≤ 3 * p1 * p2 * p3 * p4 := by
  set S := sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4
  set B2 := p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)
  set D := (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)
  have h1 := sigmaPow_lt_ratio p1 e1 (by omega)
  have h2 := sigmaPow_lt_ratio p2 e2 (by omega)
  have h3 := sigmaPow_lt_ratio p3 e3 (by omega)
  have h4 := sigmaPow_lt_ratio p4 e4 (by omega)
  have hlt := prod4_lt_of_strict h1.le h2.le h3.le h4.le
    (Nat.mul_pos (sigmaPow_pos p2 e2) (by omega))
    (Nat.mul_pos (sigmaPow_pos p3 e3) (by omega))
    (Nat.mul_pos (sigmaPow_pos p4 e4) (by omega))
    (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    (Or.inl h1)
  have hSD : S * D < p1 * p2 * p3 * p4 * B2 := by
    have r1 : sigmaPow p1 e1 * (p1 - 1) * (sigmaPow p2 e2 * (p2 - 1)) *
        (sigmaPow p3 e3 * (p3 - 1)) * (sigmaPow p4 e4 * (p4 - 1)) = S * D := by ring
    have r2 : p1 * p1 ^ (2 * e1) * (p2 * p2 ^ (2 * e2)) *
        (p3 * p3 ^ (2 * e3)) * (p4 * p4 ^ (2 * e4)) = p1 * p2 * p3 * p4 * B2 := by ring
    rw [r1, r2] at hlt
    exact hlt
  have hDB2 : D < B2 := by
    have lt_sq (x : ℕ) (hx : 2 ≤ x) : x - 1 < x ^ 2 := by
      have : x < x * x := by nlinarith
      rw [sq]; omega
    have d1 : p1 - 1 < p1 ^ (2 * e1) :=
      lt_of_lt_of_le (lt_sq p1 (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
    have d2 : p2 - 1 < p2 ^ (2 * e2) :=
      lt_of_lt_of_le (lt_sq p2 (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
    have d3 : p3 - 1 < p3 ^ (2 * e3) :=
      lt_of_lt_of_le (lt_sq p3 (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
    have d4 : p4 - 1 < p4 ^ (2 * e4) :=
      lt_of_lt_of_le (lt_sq p4 (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
    exact prod4_lt_of_strict d1.le d2.le d3.le d4.le
      (by omega) (by omega) (by omega)
      (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      (Nat.pow_pos (by omega)) (Or.inl d1)
  have h4eq : 4 * D * B2 = 3 * S * D + D := by
    calc 4 * D * B2 = (4 * B2) * D := by ring
      _ = (3 * S + 1) * D := by rw [← heq]
      _ = 3 * S * D + D := by ring
  by_contra hgt
  push Not at hgt
  have hgt' : 3 * p1 * p2 * p3 * p4 + 1 ≤ 4 * D := by
    have hDeq : 4 * D = 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by dsimp [D]; ring
    omega
  have hmul : (3 * p1 * p2 * p3 * p4 + 1) * B2 ≤ 4 * D * B2 :=
    Nat.mul_le_mul_right B2 hgt'
  have hSD3 : 3 * S * D < 3 * p1 * p2 * p3 * p4 * B2 := by
    calc 3 * S * D = 3 * (S * D) := by ring
      _ < 3 * (p1 * p2 * p3 * p4 * B2) := Nat.mul_lt_mul_of_pos_left hSD (by omega)
      _ = 3 * p1 * p2 * p3 * p4 * B2 := by ring
  have : (3 * p1 * p2 * p3 * p4 + 1) * B2 = 3 * p1 * p2 * p3 * p4 * B2 + B2 := by ring
  omega

lemma ratio_lower_pair {p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : 5 ≤ p1) (hp2 : p1 < p2) (_hp3 : p2 < p3) (_hp4 : p3 < p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (_he3 : 1 ≤ e3) (_he4 : 1 ≤ e4)
    (heq : 3 * (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) + 1 =
      4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4))) :
    3 * sigmaPow p1 1 * sigmaPow p2 1 < 4 * (p1 * p1) * (p2 * p2) := by
  have h1 := sigmaPow_mono_e (p := p1) (by omega) he1
  have h2 := sigmaPow_mono_e (p := p2) (by omega) he2
  have h3 := pow_le_sigmaPow p3 e3
  have h4 := pow_le_sigmaPow p4 e4
  have hmul := prod4_le h1 h2 h3 h4
  have hrew1 : sigmaPow p1 1 * p1 ^ (2 * e1) * (sigmaPow p2 1 * p2 ^ (2 * e2)) *
      p3 ^ (2 * e3) * p4 ^ (2 * e4) =
      (sigmaPow p1 1 * sigmaPow p2 1) *
        (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by ring
  have hrew2 : sigmaPow p1 e1 * p1 ^ (2 * 1) * (sigmaPow p2 e2 * p2 ^ (2 * 1)) *
      sigmaPow p3 e3 * sigmaPow p4 e4 =
      (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) *
        ((p1 * p1) * (p2 * p2)) := by ring
  rw [hrew1, hrew2] at hmul
  set B2 := p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)
  set S := sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4
  have hpos12 : 0 < (p1 * p1) * (p2 * p2) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have hlt : 3 * sigmaPow p1 1 * sigmaPow p2 1 * B2 < 4 * (p1 * p1) * (p2 * p2) * B2 := by
    have hS : 3 * S < 4 * B2 := by omega
    calc 3 * sigmaPow p1 1 * sigmaPow p2 1 * B2
        = 3 * ((sigmaPow p1 1 * sigmaPow p2 1) * B2) := by ring
      _ ≤ 3 * (S * ((p1 * p1) * (p2 * p2))) := Nat.mul_le_mul_left 3 hmul
      _ = (3 * S) * ((p1 * p1) * (p2 * p2)) := by ring
      _ < (4 * B2) * ((p1 * p1) * (p2 * p2)) :=
          Nat.mul_lt_mul_of_pos_right hS hpos12
      _ = 4 * (p1 * p1) * (p2 * p2) * B2 := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

lemma ratio_lower_triple {p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : 5 ≤ p1) (hp2 : p1 < p2) (hp3 : p2 < p3) (_hp4 : p3 < p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (_he4 : 1 ≤ e4)
    (heq : 3 * (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) + 1 =
      4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4))) :
    3 * sigmaPow p1 1 * sigmaPow p2 1 * sigmaPow p3 1 < 4 * (p1 * p1) * (p2 * p2) * (p3 * p3) := by
  have h1 := sigmaPow_mono_e (p := p1) (by omega) he1
  have h2 := sigmaPow_mono_e (p := p2) (by omega) he2
  have h3 := sigmaPow_mono_e (p := p3) (by omega) he3
  have h4 := pow_le_sigmaPow p4 e4
  have hmul := prod4_le h1 h2 h3 h4
  have hrew1 : sigmaPow p1 1 * p1 ^ (2 * e1) * (sigmaPow p2 1 * p2 ^ (2 * e2)) *
      (sigmaPow p3 1 * p3 ^ (2 * e3)) * p4 ^ (2 * e4) =
      (sigmaPow p1 1 * sigmaPow p2 1 * sigmaPow p3 1) *
        (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by ring
  have hrew2 : sigmaPow p1 e1 * p1 ^ (2 * 1) * (sigmaPow p2 e2 * p2 ^ (2 * 1)) *
      (sigmaPow p3 e3 * p3 ^ (2 * 1)) * sigmaPow p4 e4 =
      (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) *
        ((p1 * p1) * (p2 * p2) * (p3 * p3)) := by ring
  rw [hrew1, hrew2] at hmul
  set B2 := p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)
  set S := sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4
  have hpos123 : 0 < (p1 * p1) * (p2 * p2) * (p3 * p3) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)))
      (Nat.mul_pos (by omega) (by omega))
  have hlt : 3 * sigmaPow p1 1 * sigmaPow p2 1 * sigmaPow p3 1 * B2 <
      4 * (p1 * p1) * (p2 * p2) * (p3 * p3) * B2 := by
    have hS : 3 * S < 4 * B2 := by omega
    calc 3 * sigmaPow p1 1 * sigmaPow p2 1 * sigmaPow p3 1 * B2
        = 3 * ((sigmaPow p1 1 * sigmaPow p2 1 * sigmaPow p3 1) * B2) := by ring
      _ ≤ 3 * (S * ((p1 * p1) * (p2 * p2) * (p3 * p3))) := Nat.mul_le_mul_left 3 hmul
      _ = (3 * S) * ((p1 * p1) * (p2 * p2) * (p3 * p3)) := by ring
      _ < (4 * B2) * ((p1 * p1) * (p2 * p2) * (p3 * p3)) :=
          Nat.mul_lt_mul_of_pos_right hS hpos123
      _ = 4 * (p1 * p1) * (p2 * p2) * (p3 * p3) * B2 := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma ratio_step {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  nlinarith

lemma p1_le_11 {p1 p2 p3 p4 : ℕ} (hp1_odd : p1 % 2 = 1)
    (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hr : 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) ≤ 3 * p1 * p2 * p3 * p4) :
    p1 ≤ 11 := by
  by_contra h
  push Not at h
  have hp1_13 : 13 ≤ p1 := by omega
  have s1 := ratio_step (a := 13) (b := p1) (by omega) hp1_13
  have s2 := ratio_step (a := 15) (b := p2) (by omega) (by omega)
  have s3 := ratio_step (a := 17) (b := p3) (by omega) (by omega)
  have s4 := ratio_step (a := 19) (b := p4) (by omega) (by omega)
  have hmul := prod4_le s1 s2 s3 s4
  have hrew1 : p1 * (13 - 1) * (p2 * (15 - 1)) * (p3 * (17 - 1)) * (p4 * (19 - 1)) =
      (p1 * p2 * p3 * p4) * (12 * 14 * 16 * 18) := by ring
  have hrew2 : 13 * (p1 - 1) * (15 * (p2 - 1)) * (17 * (p3 - 1)) * (19 * (p4 - 1)) =
      ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (13 * 15 * 17 * 19) := by ring
  rw [hrew1, hrew2] at hmul
  have hp_pos : 0 < p1 * p2 * p3 * p4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have h1 : 4 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) ≤ 3 * (p1 * p2 * p3 * p4) := by linarith
  nlinarith only [hmul, h1, hp_pos]

lemma p2_le_45 {p1 p2 p3 p4 : ℕ} (hp1 : 5 ≤ p1) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hr : 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) ≤ 3 * p1 * p2 * p3 * p4) :
    p2 ≤ 45 := by
  by_contra h
  push Not at h
  have s1 := ratio_step (a := 5) (b := p1) (by omega) hp1
  have s2 := ratio_step (a := 46) (b := p2) (by omega) (by omega)
  have s3 := ratio_step (a := 48) (b := p3) (by omega) (by omega)
  have s4 := ratio_step (a := 50) (b := p4) (by omega) (by omega)
  have hmul := prod4_le s1 s2 s3 s4
  have hrew1 : p1 * (5 - 1) * (p2 * (46 - 1)) * (p3 * (48 - 1)) * (p4 * (50 - 1)) =
      (p1 * p2 * p3 * p4) * (4 * 45 * 47 * 49) := by ring
  have hrew2 : 5 * (p1 - 1) * (46 * (p2 - 1)) * (48 * (p3 - 1)) * (50 * (p4 - 1)) =
      ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (5 * 46 * 48 * 50) := by ring
  rw [hrew1, hrew2] at hmul
  have hp_pos : 0 < p1 * p2 * p3 * p4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have h1 : 4 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) ≤ 3 * (p1 * p2 * p3 * p4) := by linarith
  nlinarith only [hmul, h1, hp_pos]

lemma p3_upper_bound {p1 p2 p3 p4 : ℕ} (hp1 : 5 ≤ p1) (hp2 : p1 < p2) (hp3 : p2 < p3)
    (h34 : p3 + 2 ≤ p4)
    (hr : 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) ≤ 3 * p1 * p2 * p3 * p4) :
    4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p3 + 1) ≤ 3 * p1 * p2 * p3 * (p3 + 2) := by
  have s4 := ratio_step (a := p3 + 2) (b := p4) (by omega) h34
  have hmul : 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p3 + 1) * p4 ≤
      3 * p1 * p2 * p3 * (p3 + 2) * p4 := by
    have h1 : 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 * (p3 + 1)) ≤
        4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * ((p3 + 2) * (p4 - 1)) :=
      Nat.mul_le_mul_left _ (by simpa [show p3 + 2 - 1 = p3 + 1 by omega] using s4)
    have h2 : 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * ((p3 + 2) * (p4 - 1)) =
        (4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (p3 + 2) := by ring
    have h3 : (4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (p3 + 2) ≤
        (3 * p1 * p2 * p3 * p4) * (p3 + 2) := Nat.mul_le_mul_right _ hr
    have h4 : 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p3 + 1) * p4 =
        4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 * (p3 + 1)) := by ring
    have h5 : (3 * p1 * p2 * p3 * p4) * (p3 + 2) = 3 * p1 * p2 * p3 * (p3 + 2) * p4 := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

lemma p3_quad_bound {p1 p2 p3 : ℕ} (h1 : 5 ≤ p1) (h2 : p1 < p2) (h3 : p2 < p3)
    (h : 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p3 + 1) ≤ 3 * p1 * p2 * p3 * (p3 + 2)) :
    (4 * ((p1 : ℤ) - 1) * ((p2 : ℤ) - 1)) * ((p3 : ℤ) ^ 2 - 1) ≤
      (3 * (p1 : ℤ) * (p2 : ℤ)) * ((p3 : ℤ) ^ 2 + 2 * (p3 : ℤ)) := by
  have hz : ((4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p3 + 1) : ℕ) : ℤ) ≤
      ((3 * p1 * p2 * p3 * (p3 + 2) : ℕ) : ℤ) := by exact_mod_cast h
  have h1' : 1 ≤ p1 := by omega
  have h2' : 1 ≤ p2 := by omega
  have h3' : 1 ≤ p3 := by omega
  push_cast [h1', h2', h3'] at hz
  linarith

lemma p3_lt_of_bound {p1 p2 p3 N : ℕ}
    (h1 : 5 ≤ p1) (h2 : p1 < p2) (h3 : p2 < p3)
    (hup3 : 4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p3 + 1) ≤ 3 * p1 * p2 * p3 * (p3 + 2))
    (hcoef : 3 * p1 * p2 < 4 * (p1 - 1) * (p2 - 1))
    (hN : 3 * p1 * p2 * N * (N + 2) < 4 * (p1 - 1) * (p2 - 1) * (N - 1) * (N + 1)) :
    p3 < N := by
  by_contra hle
  push Not at hle
  have hz1 := p3_quad_bound h1 h2 h3 hup3
  have hzN : ((3 * p1 * p2 * N * (N + 2) : ℕ) : ℤ) <
      ((4 * (p1 - 1) * (p2 - 1) * (N - 1) * (N + 1) : ℕ) : ℤ) := by exact_mod_cast hN
  have hN1 : 1 ≤ N := by
    by_contra h0; push Not at h0
    have : N = 0 := by omega
    subst this; simp at hN
  have h1' : 1 ≤ p1 := by omega
  have h2' : 1 ≤ p2 := by omega
  push_cast [h1', h2', hN1] at hzN
  have hcoefZ : 3 * (p1 : ℤ) * (p2 : ℤ) < 4 * ((p1 : ℤ) - 1) * ((p2 : ℤ) - 1) := by
    have : ((3 * p1 * p2 : ℕ) : ℤ) < ((4 * (p1 - 1) * (p2 - 1) : ℕ) : ℤ) := by exact_mod_cast hcoef
    push_cast [h1', h2'] at this
    exact this
  set A : ℤ := 3 * (p1 : ℤ) * (p2 : ℤ)
  set B : ℤ := 4 * ((p1 : ℤ) - 1) * ((p2 : ℤ) - 1)
  have hBA : 0 < B - A := by linarith
  have hleZ : (N : ℤ) ≤ (p3 : ℤ) := by exact_mod_cast hle
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN1
  have hBpos : (0 : ℤ) < B := by
    have : 0 < (p1 : ℤ) - 1 := by omega
    have : 0 < (p2 : ℤ) - 1 := by omega
    nlinarith
  have hfN : 2 * A * (N : ℤ) + B < (B - A) * (N : ℤ) ^ 2 := by nlinarith only [hzN]
  have h2A : 2 * A < (B - A) * (N : ℤ) := by nlinarith only [hfN, hBpos, hNpos]
  have hdiff : 0 ≤ ((p3 : ℤ) - (N : ℤ)) * ((B - A) * ((p3 : ℤ) + (N : ℤ)) - 2 * A) := by
    have h1a : 0 ≤ (p3 : ℤ) - (N : ℤ) := by linarith
    have h2a : 0 ≤ (B - A) * ((p3 : ℤ) + (N : ℤ)) - 2 * A := by
      nlinarith only [h2A, hBA, hleZ, hNpos]
    exact mul_nonneg h1a h2a
  nlinarith only [hz1, hfN, hdiff]

lemma checkPairRange_sound {p1 p2 p3 p4 e1 e2 e3 e4 lo hi : ℕ}
    (hp1 : 5 ≤ p1) (hp2 : p1 < p2) (hp3 : p2 < p3) (hp3_prime : p3.Prime)
    (hlo : lo ≤ p3) (hhi : p3 < hi) (h34 : p3 + 2 ≤ p4)
    (hp4_2 : p4 % 2 ≠ 0) (hp4_3 : p4 % 3 ≠ 0) (hp4_5 : p4 % 5 ≠ 0) (hp4_7 : p4 % 7 ≠ 0)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (heq : 3 * (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) + 1 =
      4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)))
    (hchk : checkPairRange p1 p2 lo hi = true) : False := by
  unfold checkPairRange at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  have hitem := hchk (p3 - lo) (by omega)
  have hadd : lo + (p3 - lo) = p3 := by omega
  simp only [hadd] at hitem
  have hp3_gt : ¬ (p3 ≤ p2) := by omega
  have hp3_pass : passSmallPrimes p3 = true := passSmallPrimes_of_prime hp3_prime
  have hlow3 := ratio_lower_triple hp1 hp2 hp3 (by omega) he1 he2 he3 he4 heq
  have hup4 := ratio_upper_four hp1 hp2 hp3 (by omega) he1 he2 he3 he4 heq
  have hup3 := p3_upper_bound hp1 hp2 hp3 h34 hup4
  have hc1 : (p3 <= p2 || !passSmallPrimes p3) = false := by
    simp [hp3_pass, show decide (p3 ≤ p2) = false by simp [hp3_gt]]
  have hc2 : ¬ (3 * sigmaPow p1 1 * sigmaPow p2 1 * sigmaPow p3 1 ≥
      4 * (p1 * p1) * (p2 * p2) * (p3 * p3)) := by omega
  have hc3 : ¬ (3 * p1 * p2 * p3 * (p3 + 2) <
      4 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p3 + 1)) := by omega
  simp only [hc1, Bool.false_eq_true, ↓reduceIte, hc2, hc3] at hitem
  have hin : InBox p4 e1 e2 e3 e4 ⟨p3 + 2, 0, 1, 0, 1, 0, 1, 0, 1, 0⟩ := by
    dsimp only [InBox]
    exact ⟨by omega, h34, fun h => absurd rfl h,
      he1, fun h => absurd rfl h, he2, fun h => absurd rfl h,
      he3, fun h => absurd rfl h, he4, fun h => absurd rfl h⟩
  exact checkP4_sound (by omega) (by omega) (by omega) hp4_2 hp4_3 hp4_5 hp4_7 heq
    35 ⟨p3 + 2, 0, 1, 0, 1, 0, 1, 0, 1, 0⟩ hin hitem

-- Kernel-verified batches (each <= ~1,700 nodes)
private lemma batch_5_17_a : checkPairRange 5 17 19 200 = true := by decide +kernel
private lemma batch_5_17_b : checkPairRange 5 17 200 300 = true := by decide +kernel
private lemma batch_5_17_c : checkPairRange 5 17 300 512 = true := by decide +kernel
private lemma batch_5_19 : checkPairRange 5 19 21 200 = true := by decide +kernel
private lemma batch_5_23 : checkPairRange 5 23 25 110 = true := by decide +kernel
private lemma batch_5_29 : checkPairRange 5 29 31 75 = true := by decide +kernel
private lemma batch_5_31 : checkPairRange 5 31 33 70 = true := by decide +kernel
private lemma batch_5_37 : checkPairRange 5 37 39 55 = true := by decide +kernel
private lemma batch_5_41 : checkPairRange 5 41 43 52 = true := by decide +kernel
private lemma batch_5_43 : checkPairRange 5 43 45 50 = true := by decide +kernel
private lemma batch_7_11 : checkPairRange 7 11 13 60 = true := by decide +kernel
private lemma batch_7_13 : checkPairRange 7 13 15 45 = true := by decide +kernel
private lemma batch_7_17 : checkPairRange 7 17 19 30 = true := by decide +kernel
private lemma batch_7_19 : checkPairRange 7 19 21 26 = true := by decide +kernel
private lemma batch_11_13 : checkPairRange 11 13 15 20 = true := by decide +kernel

private lemma odd_prime_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 < p) (hpq : p < q) :
    p + 2 ≤ q := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  omega

private lemma p4_coprime_2357 {p4 : ℕ} (hp4 : p4.Prime) (h11 : 11 < p4) :
    p4 % 2 ≠ 0 ∧ p4 % 3 ≠ 0 ∧ p4 % 5 ≠ 0 ∧ p4 % 7 ≠ 0 := by
  have hnd (d : ℕ) (hd1 : 1 < d) (hdp : d < p4) : p4 % d ≠ 0 := by
    intro h0
    rcases hp4.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  exact ⟨hnd 2 (by omega) (by omega), hnd 3 (by omega) (by omega),
    hnd 5 (by omega) (by omega), hnd 7 (by omega) (by omega)⟩

private lemma small_primes_enum_11 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h11 : p ≤ 11) :
    p = 5 ∨ p = 7 ∨ p = 11 := by
  interval_cases p <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | norm_num at hp

private lemma small_primes_enum_45 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h45 : p ≤ 45) :
    p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 := by
  interval_cases p <;> first | (simp; done) | norm_num at hp

lemma omega4_sorted {p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_3 : 3 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (heq : 3 * (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) + 1 =
      4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4))) : False := by
  have hp1_5 : 5 ≤ p1 := by
    have : p1 ≠ 4 := by rintro rfl; norm_num at hp1
    omega
  have hp1_odd : p1 % 2 = 1 := Nat.odd_iff.mp (hp1.odd_of_ne_two (by omega))
  have hs12 : p1 + 2 ≤ p2 := odd_prime_step hp1 hp2 hp1_3 h12
  have hs23 : p2 + 2 ≤ p3 := odd_prime_step hp2 hp3 (by omega) h23
  have hs34 : p3 + 2 ≤ p4 := odd_prime_step hp3 hp4 (by omega) h34
  have hp3_ne9 : p3 ≠ 9 := by rintro rfl; norm_num at hp3
  have hup4 := ratio_upper_four hp1_5 h12 h23 h34 he1 he2 he3 he4 heq
  have hlow2 := ratio_lower_pair hp1_5 h12 h23 h34 he1 he2 he3 he4 heq
  have hup3 := p3_upper_bound hp1_5 h12 h23 hs34 hup4
  have hp1_le := p1_le_11 hp1_odd hs12 hs23 hs34 hup4
  have hp2_le := p2_le_45 hp1_5 hs23 hs34 hup4
  have h4c := p4_coprime_2357 hp4 (by omega)
  rcases small_primes_enum_11 hp1 hp1_5 hp1_le with rfl | rfl | rfl
  · rcases small_primes_enum_45 hp2 (by omega) hp2_le with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [sigmaPow, sigmaPowAux] at hlow2
    · norm_num [sigmaPow, sigmaPowAux] at hlow2
    · norm_num [sigmaPow, sigmaPowAux] at hlow2
    · have hp3_le : p3 < 512 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      by_cases h200 : p3 < 200
      · exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) h200 hs34
          h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_17_a
      · by_cases h300 : p3 < 300
        · exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) h300 hs34
            h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_17_b
        · exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
            h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_17_c
    · have hp3_le : p3 < 200 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_19
    · have hp3_le : p3 < 110 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_23
    · have hp3_le : p3 < 75 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_29
    · have hp3_le : p3 < 70 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_31
    · have hp3_le : p3 < 55 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_37
    · have hp3_le : p3 < 52 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_41
    · have hp3_le : p3 < 50 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_5_43
  · rcases small_primes_enum_45 hp2 (by omega) hp2_le with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · have hp3_le : p3 < 60 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_7_11
    · have hp3_le : p3 < 45 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_7_13
    · have hp3_le : p3 < 30 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_7_17
    · have hp3_le : p3 < 26 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_7_19
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (7 - 1) * (23 - 1) * (25 - 1) * (25 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (7 - 1) * (29 - 1) * (31 - 1) * (31 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (7 - 1) * (31 - 1) * (33 - 1) * (33 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (7 - 1) * (37 - 1) * (39 - 1) * (39 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (7 - 1) * (41 - 1) * (43 - 1) * (43 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (7 - 1) * (43 - 1) * (45 - 1) * (45 + 1)); omega
  · rcases small_primes_enum_45 hp2 (by omega) hp2_le with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · have hp3_le : p3 < 20 := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide)
      exact checkPairRange_sound hp1_5 h12 h23 hp3 (by omega) hp3_le hs34
        h4c.1 h4c.2.1 h4c.2.2.1 h4c.2.2.2 he1 he2 he3 he4 heq batch_11_13
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (11 - 1) * (17 - 1) * (19 - 1) * (19 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (11 - 1) * (19 - 1) * (21 - 1) * (21 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (11 - 1) * (23 - 1) * (25 - 1) * (25 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (11 - 1) * (29 - 1) * (31 - 1) * (31 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (11 - 1) * (31 - 1) * (33 - 1) * (33 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (11 - 1) * (37 - 1) * (39 - 1) * (39 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (11 - 1) * (41 - 1) * (43 - 1) * (43 + 1)); omega
    · have := p3_lt_of_bound hp1_5 h12 h23 hup3 (by decide) (by decide : _ < 4 * (11 - 1) * (43 - 1) * (45 - 1) * (45 + 1)); omega

end OMA.Proof_mo_235576_H1

open ArithmeticFunction OMA.R_mo_235576_R1_H2_R1_H1_R1 OMA.Proof_mo_235576_H1

theorem OMA.solution : OMA.R_mo_235576_R1_H2_R1_H1_R1.H1 := by
  intro b hodd hb hmin hcard heq
  have h3 := q3_form b hodd heq
  have hb0 : b ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hb0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hmem : ∀ x ∈ b.primeFactors, x.Prime ∧ 3 < x ∧ 1 ≤ b.factorization x := by
    intro x hx
    have hxp := Nat.prime_of_mem_primeFactors hx
    have hxd := Nat.dvd_of_mem_primeFactors hx
    exact ⟨hxp, lt_of_lt_of_le hmin (Nat.minFac_le_of_dvd hxp.two_le hxd),
      hxp.factorization_pos_of_dvd hb0 hxd⟩
  have hne0 : b.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  set p1 := b.primeFactors.min' hne0
  have hp1_mem : p1 ∈ b.primeFactors := Finset.min'_mem _ hne0
  set S1 := b.primeFactors.erase p1
  have hS1_card : S1.card = 3 := by
    rw [Finset.card_erase_of_mem hp1_mem, hcard]
  have hne1 : S1.Nonempty := Finset.card_pos.mp (by omega)
  set p2 := S1.min' hne1
  have hp2_mem1 : p2 ∈ S1 := Finset.min'_mem _ hne1
  have hp2_mem : p2 ∈ b.primeFactors := Finset.mem_of_mem_erase hp2_mem1
  have h12 : p1 < p2 := lt_of_le_of_ne (Finset.min'_le _ p2 hp2_mem)
    (Ne.symm (Finset.ne_of_mem_erase hp2_mem1))
  set S2 := S1.erase p2
  have hS2_card : S2.card = 2 := by
    rw [Finset.card_erase_of_mem hp2_mem1, hS1_card]
  have hne2 : S2.Nonempty := Finset.card_pos.mp (by omega)
  set p3 := S2.min' hne2
  have hp3_mem2 : p3 ∈ S2 := Finset.min'_mem _ hne2
  have hp3_mem1 : p3 ∈ S1 := Finset.mem_of_mem_erase hp3_mem2
  have hp3_mem : p3 ∈ b.primeFactors := Finset.mem_of_mem_erase hp3_mem1
  have h23 : p2 < p3 := lt_of_le_of_ne (Finset.min'_le _ p3 hp3_mem1)
    (Ne.symm (Finset.ne_of_mem_erase hp3_mem2))
  set S3 := S2.erase p3
  have hS3_card : S3.card = 1 := by
    rw [Finset.card_erase_of_mem hp3_mem2, hS2_card]
  obtain ⟨p4, hS3_eq⟩ := Finset.card_eq_one.mp hS3_card
  have hp4_mem3 : p4 ∈ S3 := by rw [hS3_eq]; simp
  have hp4_mem2 : p4 ∈ S2 := Finset.mem_of_mem_erase hp4_mem3
  have hp4_mem1 : p4 ∈ S1 := Finset.mem_of_mem_erase hp4_mem2
  have hp4_mem : p4 ∈ b.primeFactors := Finset.mem_of_mem_erase hp4_mem1
  have h34 : p3 < p4 := lt_of_le_of_ne (Finset.min'_le _ p4 hp4_mem2)
    (Ne.symm (Finset.ne_of_mem_erase hp4_mem3))
  have hset : b.primeFactors = {p1, p2, p3, p4} := by
    rw [← Finset.insert_erase hp1_mem]
    change insert p1 S1 = _
    rw [← Finset.insert_erase hp2_mem1]
    change insert p1 (insert p2 S2) = _
    rw [← Finset.insert_erase hp3_mem2]
    change insert p1 (insert p2 (insert p3 S3)) = _
    rw [hS3_eq]
  have hp1 := hmem p1 hp1_mem
  have hp2 := hmem p2 hp2_mem
  have hp3 := hmem p3 hp3_mem
  have hp4 := hmem p4 hp4_mem
  set e1 := b.factorization p1
  set e2 := b.factorization p2
  set e3 := b.factorization p3
  set e4 := b.factorization p4
  have hb_eq : b = p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    rw [hset] at hfac
    have h1not : p1 ∉ ({p2, p3, p4} : Finset ℕ) := by simp; omega
    have h2not : p2 ∉ ({p3, p4} : Finset ℕ) := by simp; omega
    have h3not : p3 ≠ p4 := by omega
    rw [Finset.prod_insert h1not, Finset.prod_insert h2not, Finset.prod_pair h3not] at hfac
    linarith [show p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * p4 ^ e4)) =
      p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 by ring]
  have hb2 : b ^ 2 = p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
    rw [hb_eq]; ring
  have hc12 : Nat.Coprime (p1 ^ (2 * e1)) (p2 ^ (2 * e2)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1.1 hp2.1).mpr (by omega))
  have hc13 : Nat.Coprime (p1 ^ (2 * e1)) (p3 ^ (2 * e3)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1.1 hp3.1).mpr (by omega))
  have hc14 : Nat.Coprime (p1 ^ (2 * e1)) (p4 ^ (2 * e4)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp1.1 hp4.1).mpr (by omega))
  have hc23 : Nat.Coprime (p2 ^ (2 * e2)) (p3 ^ (2 * e3)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2.1 hp3.1).mpr (by omega))
  have hc24 : Nat.Coprime (p2 ^ (2 * e2)) (p4 ^ (2 * e4)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp2.1 hp4.1).mpr (by omega))
  have hc34 : Nat.Coprime (p3 ^ (2 * e3)) (p4 ^ (2 * e4)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp3.1 hp4.1).mpr (by omega))
  have hsig : sigma 1 (b ^ 2) =
      sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4 := by
    rw [hb2,
      isMultiplicative_sigma.map_mul_of_coprime
        (Nat.Coprime.mul_left (Nat.Coprime.mul_left hc14 hc24) hc34),
      isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.mul_left hc13 hc23),
      isMultiplicative_sigma.map_mul_of_coprime hc12,
      sigma_one_prime_pow_eq hp1.1 e1, sigma_one_prime_pow_eq hp2.1 e2,
      sigma_one_prime_pow_eq hp3.1 e3, sigma_one_prime_pow_eq hp4.1 e4]
  have h4pos : 1 ≤ 4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by
    have : 0 < p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp1.1.pos) (Nat.pow_pos hp2.1.pos))
        (Nat.pow_pos hp3.1.pos)) (Nat.pow_pos hp4.1.pos)
    omega
  have heq_clean :
      3 * (sigmaPow p1 e1 * sigmaPow p2 e2 * sigmaPow p3 e3 * sigmaPow p4 e4) + 1 =
        4 * (p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4)) := by
    rw [hsig, hb2] at h3
    omega
  exact omega4_sorted hp1.1 hp2.1 hp3.1 hp4.1 hp1.2.1 h12 h23 h34
    hp1.2.2 hp2.2.2 hp3.2.2 hp4.2.2 heq_clean
