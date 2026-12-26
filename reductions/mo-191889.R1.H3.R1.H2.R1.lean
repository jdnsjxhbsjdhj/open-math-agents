import OMAReductions.R_mo_191889_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Large cofactor census for powerful sums of two coprime fourth powers (k >= 337)

We build a zero-table bit-parallel Gaussian grid sieve (`grid_sieve_fast`) that
computes quadratic-residue masks for primes 5 through 53 on the fly, shares one
bit-sheet per prime across all residue classes modulo 48 via a padded row stride,
and rules out surviving bits via binary bit-scanning, positivity, primes 59 through
101, and coprimality.

Using this engine we exclude the four largest remaining cofactors 337, 353, 401, 409
directly, reducing the squarefree norm bound from 30071232849 to 25443639690,
and split the remaining tail into four ranges:
- H1: 433 <= k <= 577
- H2: 593 <= k <= 769
- H3: 809 <= k <= 1049
- H4: 1097 <= k (with b <= 13690944693)
-/

open private OMA.R_mo_191889_R1_H3_R1.not_four
  OMA.R_mo_191889_R1_H3_R1.prime_residue
  OMA.R_mo_191889_R1_H3_R1.powerful_descent
  OMA.R_mo_191889_R1_H3_R1.signed_coordinate
  OMA.R_mo_191889_R1_H3_R1.multiplier_primitive
  OMA.R_mo_191889_R1_H3_R1.cubic_classes
  OMA.R_mo_191889_R1_H3_R1.exclude_fixed_cofactor
  from OMAReductions.R_mo_191889_R1_H3_R1

namespace OMA.R_mo_191889_R1_H3_R1_H2_R1

/-- Cofactors 433 through 577. -/
def H1 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 25443639690 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 433 ≤ k → k ≤ 577 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Cofactors 593 through 769. -/
def H2 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 20631685335 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 593 ≤ k → k ≤ 769 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Cofactors 809 through 1049. -/
def H3 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 16772796842 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 809 ≤ k → k ≤ 1049 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

/-- Remaining cofactors at least 1097. -/
def H4 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 13690944693 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 1097 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b ^ 3 * k ^ 2) % 5 ∈ [1, 2] ∧ (b ^ 3 * k ^ 2) % 13 ∈ [1, 2, 3, 4, 5, 6, 9, 10, 12] ∧
      (b ^ 3 * k ^ 2) % 29 ∈ [1, 2, 3, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a ^ 2 + d ^ 2 = c ^ 2 ∧ a * d = 4 * (b : ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2 → b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217 → False

section Engine

private theorem extend_bits (p : ℕ) (seed : ℕ) (k i : ℕ) (hi : i < p * 2 ^ k)
    (hit : seed.testBit (i % p) = true) :
    (Nat.rec (motive := fun _ => ℕ) seed (fun k w => w ||| (w <<< (p * 2 ^ k))) k).testBit i = true := by
  induction k generalizing i with
  | zero => simpa [Nat.mod_eq_of_lt (by simpa using hi : i < p)] using hit
  | succ k ih =>
    simp only [Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i < p * 2 ^ k
    · exact Or.inl (ih i h hit)
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      refine ⟨by simp; omega, ih _ ?_ ?_⟩
      · have eq : p * 2 ^ (k + 1) = p * 2 ^ k + p * 2 ^ k := by ring
        omega
      · have eq : (i - p * 2 ^ k) % p = i % p := by
          calc (i - p * 2 ^ k) % p = (i - p * 2 ^ k + p * 2 ^ k) % p := (Nat.add_mul_mod_self_left _ _ _).symm
               _ = i % p := by rw [Nat.sub_add_cancel (by omega)]
        rwa [eq]

private theorem period_bit (w : ℕ) (f : ℕ → ℕ) (n i j : ℕ) (hi : i < n) (hj : j < w)
    (h : (f i).testBit j = true) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun r v => v ||| (((f r) &&& ((1 <<< w) - 1)) <<< (w * r))) n).testBit
      (w * i + j) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact Or.inl (ih lt)
    · right
      have clip : ((1 <<< w) - 1).testBit j = true := by
        simpa only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one] using decide_eq_true hj
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega), by rw [show w * i + j - w * i = j by omega, Nat.testBit_and, h, clip]; rfl⟩

private theorem sheet_bit (w p k : ℕ) (f : ℕ → ℕ) (i j : ℕ) (hi : i < p * 2 ^ k) (hj : j < w)
    (h : (f (i % p)).testBit j = true) :
    let base := Nat.rec (motive := fun _ => ℕ) 0 (fun r v => v ||| (((f r) &&& ((1 <<< w) - 1)) <<< (w * r))) p
    (Nat.rec (motive := fun _ => ℕ) base (fun h v => v ||| (v <<< ((w * p) * 2 ^ h))) k).testBit (w * i + j) = true := by
  intro base
  have hp : 0 < p := by by_contra! e; simp [show p = 0 by omega] at hi
  have bound (t N : ℕ) (lt : t < N) : w * t + j < w * N := calc
    w * t + j < w * t + w := Nat.add_lt_add_left hj _
    _ = w * (t + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lt
  have eq : (w * i + j) % (w * p) = w * (i % p) + j := by
    have de : w * i + j = (w * (i % p) + j) + (w * p) * (i / p) := by
      calc w * i + j = w * (i % p + p * (i / p)) + j := by rw [Nat.mod_add_div]
           _ = _ := by ring
    rw [de, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound _ _ (Nat.mod_lt _ hp))]
  apply extend_bits
  · simpa only [Nat.mul_assoc] using bound _ _ hi
  · rw [eq]; exact period_bit w f p _ j (Nat.mod_lt _ hp) hj h

theorem grid_sieve_fast (realNeg cross : ℤ) (width stride origin height fuel : ℕ)
    (classes : List (ℤ × ℤ)) (primes : List (ℕ × ℕ × ℕ × ℕ)) :
    0 < height → width ≤ stride →
    primes.all (fun g =>
      let (p, inv, k, v) := g
      decide (1 < p ∧ width + p ≤ stride ∧ stride ≤ p * 2 ^ k ∧ height + p ≤ p * 2 ^ v ∧ (48 * inv) % p = 1)) = true →
    (let F (m n : ℤ) := (-realNeg) * (m ^ 3 - 3 * m * n ^ 2) - cross * (3 * m ^ 2 * n - n ^ 3)
     let G (m n : ℤ) := cross * (m ^ 3 - 3 * m * n ^ 2) - realNeg * (3 * m ^ 2 * n - n ^ 3)
     let res (a : ℤ) (p : ℕ) := (a % (p : ℤ)).toNat
     let sqMask (p : ℕ) : ℕ :=
       Nat.rec (motive := fun _ => ℕ) 0 (fun z acc => acc ||| (1 <<< (z * z % p))) p
     let cellPass (p sq r j : ℕ) : Bool :=
       let m : ℤ := 48 * (r : ℤ) - origin
       let n : ℤ := 48 * (j : ℤ) - origin
       let a := res (F m n) p
       let b := res (G m n) p
       (a != 0 || b != 0) && sq.testBit a && sq.testBit b
     let rowMask (p sq r : ℕ) : ℕ :=
       Nat.rec (motive := fun _ => ℕ) 0 (fun j acc =>
         if cellPass p sq r j then acc ||| (1 <<< j) else acc) p
     let extraPrimes : List (ℕ × ℕ) :=
       [59, 61, 67, 71, 73, 79, 83, 89, 97, 101].map (fun p => (p, sqMask p))
     let pointImpossible (c : ℤ × ℤ) (lo r j : ℕ) : Bool :=
       let i := lo + r
       if width ≤ i then true
       else
         let m : ℤ := 48 * (i : ℤ) + c.1 - origin
         let n : ℤ := 48 * (j : ℤ) + c.2 - origin
         let fv := F m n
         let gv := G m n
         if decide (fv < 0) || decide (gv < 0) then true
         else
           if extraPrimes.any (fun ps =>
               !(ps.2.testBit (res fv ps.1) && ps.2.testBit (res gv ps.1)))
           then true
           else decide (fv.toNat.gcd gv.toNat ≠ 1)
     let fastLog2 (b : ℕ) : ℕ :=
       (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
         (fun _ acc => acc)
         (fun k ih x acc =>
           let shift := 1 <<< k
           let hi := x >>> shift
           ih (if hi == 0 then x else hi) (if hi == 0 then acc else acc + shift))
         21) b 0
     let checkBits (c : ℤ × ℤ) (lo : ℕ) : ℕ → ℕ → Bool :=
       Nat.rec (motive := fun _ => ℕ → Bool)
         (fun b => b == 0)
         (fun _ ih b =>
           if b == 0 then true
           else
             let idx := fastLog2 b
             pointImpossible c lo (idx / stride) (idx % stride) && ih (b ^^^ (1 <<< idx)))
     let sheets := primes.map (fun g =>
       let (p, inv, k, v) := g
       let sq := sqMask p
       let wave (r : ℕ) :=
         let s := rowMask p sq r
         Nat.rec (motive := fun _ => ℕ) s (fun h t => t ||| (t <<< (p * 2 ^ h))) k
       let base := Nat.rec (motive := fun _ => ℕ) 0
         (fun r t => t ||| ((wave r &&& ((1 <<< stride) - 1)) <<< (stride * r))) p
       (p, inv, Nat.rec (motive := fun _ => ℕ) base (fun h t => t ||| (t <<< ((stride * p) * 2 ^ h))) v))
     let stripMask :=
       Nat.rec (motive := fun _ => ℕ) 0 (fun r t => t ||| (((1 <<< width) - 1) <<< (stride * r))) height
     let plane (c : ℤ × ℤ) (lo : ℕ) :=
       sheets.foldl (fun bits g =>
         if bits == 0 then 0
         else
           let (p, inv, sh) := g
           let off1 := res (c.1 * (inv : ℤ)) p
           let off2 := res (c.2 * (inv : ℤ)) p
           bits &&& (sh >>> (stride * ((lo + off1) % p) + off2))) stripMask
     classes.all (fun c =>
       (List.range (width / height + 1)).all (fun t =>
         checkBits c (height * t) fuel (plane c (height * t))))) = true →
    ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
    X ^ 2 = (-realNeg) * (m ^ 3 - 3 * m * n ^ 2) - cross * (3 * m ^ 2 * n - n ^ 3) →
    Y ^ 2 = cross * (m ^ 3 - 3 * m * n ^ 2) - realNeg * (3 * m ^ 2 * n - n ^ 3) →
    ∀ c ∈ classes, ∀ i j : ℕ, i < width → j < width →
    m = 48 * (i : ℤ) + c.1 - origin → n = 48 * (j : ℤ) + c.2 - origin → False := by
  intro tall hws good empty m n X Y cop ex ey c cm i j hi hj me ne
  let F (m n : ℤ) := (-realNeg) * (m ^ 3 - 3 * m * n ^ 2) - cross * (3 * m ^ 2 * n - n ^ 3)
  let G (m n : ℤ) := cross * (m ^ 3 - 3 * m * n ^ 2) - realNeg * (3 * m ^ 2 * n - n ^ 3)
  let res (a : ℤ) (p : ℕ) := (a % (p : ℤ)).toNat
  let sqMask (p : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) 0 (fun z acc => acc ||| (1 <<< (z * z % p))) p
  let cellPass (p sq r j : ℕ) : Bool :=
    let m : ℤ := 48 * (r : ℤ) - origin
    let n : ℤ := 48 * (j : ℤ) - origin
    let a := res (F m n) p
    let b := res (G m n) p
    (a != 0 || b != 0) && sq.testBit a && sq.testBit b
  let rowMask (p sq r : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) 0 (fun j acc =>
      if cellPass p sq r j then acc ||| (1 <<< j) else acc) p
  let extraPrimes : List (ℕ × ℕ) :=
    [59, 61, 67, 71, 73, 79, 83, 89, 97, 101].map (fun p => (p, sqMask p))
  let pointImpossible (c : ℤ × ℤ) (lo r j : ℕ) : Bool :=
    let i := lo + r
    if width ≤ i then true
    else
      let m : ℤ := 48 * (i : ℤ) + c.1 - origin
      let n : ℤ := 48 * (j : ℤ) + c.2 - origin
      let fv := F m n
      let gv := G m n
      if decide (fv < 0) || decide (gv < 0) then true
      else
        if extraPrimes.any (fun ps =>
            !(ps.2.testBit (res fv ps.1) && ps.2.testBit (res gv ps.1)))
        then true
        else decide (fv.toNat.gcd gv.toNat ≠ 1)
  let fastLog2 (b : ℕ) : ℕ :=
    (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
      (fun _ acc => acc)
      (fun k ih x acc =>
        let shift := 1 <<< k
        let hi := x >>> shift
        ih (if hi == 0 then x else hi) (if hi == 0 then acc else acc + shift))
      21) b 0
  let checkBits (c : ℤ × ℤ) (lo : ℕ) : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool)
      (fun b => b == 0)
      (fun _ ih b =>
        if b == 0 then true
        else
          let idx := fastLog2 b
          pointImpossible c lo (idx / stride) (idx % stride) && ih (b ^^^ (1 <<< idx)))
  let sheets := primes.map (fun g =>
    let (p, inv, k, v) := g
    let sq := sqMask p
    let wave (r : ℕ) :=
      let s := rowMask p sq r
      Nat.rec (motive := fun _ => ℕ) s (fun h t => t ||| (t <<< (p * 2 ^ h))) k
    let base := Nat.rec (motive := fun _ => ℕ) 0
      (fun r t => t ||| ((wave r &&& ((1 <<< stride) - 1)) <<< (stride * r))) p
    (p, inv, Nat.rec (motive := fun _ => ℕ) base (fun h t => t ||| (t <<< ((stride * p) * 2 ^ h))) v))
  let stripMask :=
    Nat.rec (motive := fun _ => ℕ) 0 (fun r t => t ||| (((1 <<< width) - 1) <<< (stride * r))) height
  let plane (c : ℤ × ℤ) (lo : ℕ) :=
    sheets.foldl (fun bits g =>
      if bits == 0 then 0
      else
        let (p, inv, sh) := g
        let off1 := res (c.1 * (inv : ℤ)) p
        let off2 := res (c.2 * (inv : ℤ)) p
        bits &&& (sh >>> (stride * ((lo + off1) % p) + off2))) stripMask
  have reduced (a : ℤ) {p : ℕ} (hp : 0 < p) : (res a p : ℤ) = a % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have small (a : ℤ) {p : ℕ} (hp : 0 < p) : res a p < p := by
    have := reduced a hp
    have := Int.emod_lt_of_pos a (by exact_mod_cast hp : (0 : ℤ) < p)
    omega
  have congr (a : ℤ) {p : ℕ} (hp : 0 < p) : (res a p : ℤ) ≡ a [ZMOD (p : ℤ)] := by
    rw [reduced a hp]; exact Int.mod_modEq _ _
  have sqMask_testBit (p z : ℕ) (hz : z < p) : (sqMask p).testBit (z * z % p) = true := by
    suffices ∀ u, z < u →
        (Nat.rec (motive := fun _ => ℕ) 0 (fun z acc => acc ||| (1 <<< (z * z % p))) u).testBit (z * z % p) = true from
      this p hz
    intro u
    induction u with
    | zero => omega
    | succ u ih =>
      intro h
      simp only [Nat.testBit_or, Bool.or_eq_true]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | rfl
      · exact Or.inl (ih lt)
      · right; simp [Nat.shiftLeft_eq]
  have rowMask_testBit (p sq r j : ℕ) (hj : j < p) (hpass : cellPass p sq r j = true) :
      (rowMask p sq r).testBit j = true := by
    suffices ∀ u, j < u →
        (Nat.rec (motive := fun _ => ℕ) 0 (fun j acc =>
          if cellPass p sq r j then acc ||| (1 <<< j) else acc) u).testBit j = true from
      this p hj
    intro u
    induction u with
    | zero => omega
    | succ u ih =>
      intro hlt
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with lt | rfl
      · dsimp only
        split_ifs
        · rw [Nat.testBit_or, ih lt]; rfl
        · exact ih lt
      · dsimp only
        rw [if_pos hpass, Nat.testBit_or]
        simp [Nat.shiftLeft_eq]
  let lo := height * (i / height)
  let r := i % height
  have split : r + lo = i := Nat.mod_add_div _ _
  have rh : r < height := Nat.mod_lt _ tall
  have hit : ∀ g ∈ sheets,
      let (p, inv, sh) := g
      let off1 := res (c.1 * (inv : ℤ)) p
      let off2 := res (c.2 * (inv : ℤ)) p
      (sh >>> (stride * ((lo + off1) % p) + off2)).testBit (stride * r + j) = true := by
    intro g member
    obtain ⟨⟨p, inv, k, v⟩, mem, rfl⟩ := List.mem_map.mp member
    dsimp only
    have test := List.all_eq_true.mp good _ mem
    simp only [decide_eq_true_eq] at test
    obtain ⟨pp, hstr, hcov, hv, hinv⟩ := test
    have hp : 0 < p := by omega
    let off1 := res (c.1 * (inv : ℤ)) p
    let off2 := res (c.2 * (inv : ℤ)) p
    have shift : (48 : ℤ) * (inv : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
      Int.natCast_modEq_iff.mpr (show 48 * inv ≡ 1 [MOD p] from hinv.trans (Nat.mod_eq_of_lt pp).symm)
    have shift_c (v0 : ℤ) : (48 : ℤ) * (res (v0 * (inv : ℤ)) p : ℤ) ≡ v0 [ZMOD (p : ℤ)] := by
      calc (48 : ℤ) * (res (v0 * (inv : ℤ)) p : ℤ)
          ≡ 48 * (v0 * (inv : ℤ)) [ZMOD (p : ℤ)] := (congr _ hp).mul_left 48
        _ = v0 * ((48 : ℤ) * (inv : ℤ)) := by ring
        _ ≡ v0 * 1 [ZMOD (p : ℤ)] := shift.mul_left v0
        _ = v0 := by ring
    let rowIdx := (lo + off1) % p + r
    let colIdx := j + off2
    have hrow_mod : rowIdx % p = (i + off1) % p := by
      dsimp only [rowIdx]
      rw [Nat.mod_add_mod, show lo + off1 + r = r + lo + off1 by omega, split]
    have hcol_lt : colIdx < stride := by
      have := small (c.2 * (inv : ℤ)) hp
      dsimp only [colIdx, off2]; omega
    have hrow_lt : rowIdx < p * 2 ^ v := by
      have := Nat.mod_lt (lo + off1) hp
      dsimp only [rowIdx]; omega
    have hleft : (48 : ℤ) * ((rowIdx % p : ℕ) : ℤ) - origin ≡ m [ZMOD (p : ℤ)] := by
      rw [hrow_mod]
      have b1 : (((i + off1) % p : ℕ) : ℤ) ≡ (i : ℤ) + (off1 : ℤ) [ZMOD (p : ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      calc (48 : ℤ) * (((i + off1) % p : ℕ) : ℤ) - origin
          ≡ 48 * ((i : ℤ) + (off1 : ℤ)) - origin [ZMOD (p : ℤ)] := (b1.mul_left 48).sub_right _
        _ = 48 * (i : ℤ) + 48 * (off1 : ℤ) - origin := by ring
        _ ≡ 48 * (i : ℤ) + c.1 - origin [ZMOD (p : ℤ)] := ((shift_c c.1).add_left _).sub_right _
        _ = m := me.symm
    have hright : (48 : ℤ) * ((colIdx % p : ℕ) : ℤ) - origin ≡ n [ZMOD (p : ℤ)] := by
      have b1 : ((colIdx % p : ℕ) : ℤ) ≡ (j : ℤ) + (off2 : ℤ) [ZMOD (p : ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      calc (48 : ℤ) * ((colIdx % p : ℕ) : ℤ) - origin
          ≡ 48 * ((j : ℤ) + (off2 : ℤ)) - origin [ZMOD (p : ℤ)] := (b1.mul_left 48).sub_right _
        _ = 48 * (j : ℤ) + 48 * (off2 : ℤ) - origin := by ring
        _ ≡ 48 * (j : ℤ) + c.2 - origin [ZMOD (p : ℤ)] := ((shift_c c.2).add_left _).sub_right _
        _ = n := ne.symm
    let m' : ℤ := 48 * ((rowIdx % p : ℕ) : ℤ) - origin
    let n' : ℤ := 48 * ((colIdx % p : ℕ) : ℤ) - origin
    have ucong := (hleft.pow 3).sub (((hleft.mul (hright.pow 2)).mul_left 3))
    have vcong := (((hleft.pow 2).mul hright).mul_left 3).sub (hright.pow 3)
    have hf : F m' n' ≡ X ^ 2 [ZMOD (p : ℤ)] := by
      rw [ex]; dsimp only [F, m', n']; convert (ucong.mul_left (-realNeg)).sub (vcong.mul_left cross) using 1 <;> ring
    have hg : G m' n' ≡ Y ^ 2 [ZMOD (p : ℤ)] := by
      rw [ey]; dsimp only [G, m', n']; convert (ucong.mul_left cross).sub (vcong.mul_left realNeg) using 1 <;> ring
    have sqhit (Z : ℤ) {a : ℤ} (he : a ≡ Z ^ 2 [ZMOD (p : ℤ)]) : (sqMask p).testBit (res a p) = true := by
      have hmod : (res Z p) * (res Z p) % p = res a p := by
        have w := ((congr Z hp).pow 2).trans he.symm
        dsimp only [Int.ModEq] at w
        apply Int.natCast_inj.mp
        simpa only [Int.natCast_mod, Nat.cast_mul, pow_two, reduced a hp] using w
      rw [← hmod]
      exact sqMask_testBit p (res Z p) (small Z hp)
    have hnz : (res (F m' n') p != 0 || res (G m' n') p != 0) = true := by
      by_contra h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at h
      have div {a Z : ℤ} (hz : res a p = 0) (e : a ≡ Z ^ 2 [ZMOD (p : ℤ)]) : p ∣ Z.natAbs ^ 2 := by
        have z : a % (p : ℤ) = 0 := by rw [← reduced a hp, hz]; rfl
        have d : (p : ℤ) ∣ Z ^ 2 := Int.dvd_of_emod_eq_zero (Eq.trans (show Z ^ 2 % (p : ℤ) = a % (p : ℤ) from e.symm) z)
        have dn := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
        simpa only [Int.natAbs_pow] using dn
      exact (Nat.not_coprime_of_dvd_of_dvd pp (div h.1 hf) (div h.2 hg)) ((cop.pow_left 2).pow_right 2)
    have hcell : (rowMask p (sqMask p) (rowIdx % p)).testBit (colIdx % p) = true := by
      apply rowMask_testBit p (sqMask p) (rowIdx % p) (colIdx % p) (Nat.mod_lt _ hp)
      dsimp only [cellPass]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hnz, sqhit X hf⟩, sqhit Y hg⟩
    have hwave :
        (Nat.rec (motive := fun _ => ℕ) (rowMask p (sqMask p) (rowIdx % p))
          (fun h t => t ||| (t <<< (p * 2 ^ h))) k).testBit colIdx = true :=
      extend_bits p _ k colIdx (by omega) hcell
    have hsh := sheet_bit stride p v
      (fun r => Nat.rec (motive := fun _ => ℕ) (rowMask p (sqMask p) r)
        (fun h t => t ||| (t <<< (p * 2 ^ h))) k)
      rowIdx colIdx hrow_lt hcol_lt hwave
    rw [Nat.testBit_shiftRight,
      show stride * ((lo + off1) % p) + off2 + (stride * r + j) = stride * rowIdx + colIdx by
        dsimp only [rowIdx, colIdx]; ring]
    exact hsh
  have hmask : stripMask.testBit (stride * r + j) = true := by
    have h1 := period_bit stride (fun _ => (1 <<< width) - 1) height r j rh (by omega)
      (by simpa only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one] using decide_eq_true hj)
    have hclip : (((1 <<< width) - 1) &&& ((1 <<< stride) - 1)) = (1 <<< width) - 1 := by
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      by_cases hb : b < width
      · simp [hb, show b < stride by omega]
      · simp [hb]
    simpa only [stripMask, hclip] using h1
  have all (gs : List (ℕ × ℕ × ℕ)) (v : ℕ) (hv : v.testBit (stride * r + j) = true)
      (h : ∀ g ∈ gs, (g.2.2 >>> (stride * ((lo + res (c.1 * (g.2.1 : ℤ)) g.1) % g.1) +
        res (c.2 * (g.2.1 : ℤ)) g.1)).testBit (stride * r + j) = true) :
      (gs.foldl (fun bits g =>
        if bits == 0 then 0
        else
          let (p, inv, sh) := g
          let off1 := res (c.1 * (inv : ℤ)) p
          let off2 := res (c.2 * (inv : ℤ)) p
          bits &&& (sh >>> (stride * ((lo + off1) % p) + off2))) v).testBit (stride * r + j) = true := by
    induction gs generalizing v with
    | nil => exact hv
    | cons g gs ih =>
      have hv0 : (v == 0) = false := by
        cases h0 : (v == 0)
        · rfl
        · rw [beq_iff_eq.mp h0] at hv; simp at hv
      apply ih
      · dsimp only
        rw [if_neg (by rw [hv0]; decide)]
        simp only [Nat.testBit_and, hv, h _ List.mem_cons_self, Bool.true_and]
      · exact fun g hg => h g (List.mem_cons_of_mem _ hg)
  have alive : (plane c lo).testBit (stride * r + j) = true := all sheets stripMask hmask hit
  have empty' : classes.all (fun c =>
      (List.range (width / height + 1)).all (fun t =>
        checkBits c (height * t) fuel (plane c (height * t)))) = true := empty
  have cleared := List.all_eq_true.mp (List.all_eq_true.mp empty' c cm) (i / height)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)))
  have checkBits_sound : ∀ (fl b pos : ℕ), b.testBit pos = true →
      checkBits c lo fl b = true → pointImpossible c lo (pos / stride) (pos % stride) = true := by
    intro fl
    induction fl with
    | zero =>
      intro b pos hpos hok
      dsimp only [checkBits] at hok
      rw [beq_iff_eq.mp hok] at hpos; simp at hpos
    | succ fl ih =>
      intro b pos hpos hok
      dsimp only [checkBits] at hok
      by_cases hb : b == 0
      · rw [beq_iff_eq.mp hb] at hpos; simp at hpos
      · rw [if_neg hb] at hok
        simp only [Bool.and_eq_true] at hok
        let idx := fastLog2 b
        by_cases heq : pos = idx
        · rw [heq]; exact hok.1
        · apply ih (b ^^^ (1 <<< idx)) pos
          · rw [Nat.testBit_xor, hpos]
            have h0 : ((1 : ℕ) <<< idx).testBit pos = false := by
              simp [Nat.shiftLeft_eq, Ne.symm heq]
            rw [h0]; rfl
          · exact hok.2
  have himp := checkBits_sound fuel (plane c lo) (stride * r + j) alive cleared
  have hdiv : (stride * r + j) / stride = r := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (stride * r + j) % stride = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv, hmod] at himp
  have hi_eq : lo + r = i := by omega
  have ex' : X ^ 2 = F m n := ex
  have ey' : Y ^ 2 = G m n := ey
  have hfalse : pointImpossible c lo r j = false := by
    dsimp only [pointImpossible]
    rw [hi_eq, if_neg (by omega), ← me, ← ne]
    have hfn : 0 ≤ F m n := by rw [← ex']; positivity
    have hgn : 0 ≤ G m n := by rw [← ey']; positivity
    have hlt : (decide (F m n < 0) || decide (G m n < 0)) = false := by
      simp [not_lt.mpr hfn, not_lt.mpr hgn]
    rw [if_neg (by rw [hlt]; decide)]
    have hextra : extraPrimes.any (fun ps =>
        !(ps.2.testBit (res (F m n) ps.1) && ps.2.testBit (res (G m n) ps.1))) = false := by
      rw [List.any_eq_false]
      intro ps hps
      have hps' : ∃ p ∈ ([59, 61, 67, 71, 73, 79, 83, 89, 97, 101] : List ℕ), ps = (p, sqMask p) := by
        simpa [extraPrimes] using hps
      rcases hps' with ⟨p, hp, rfl⟩
      have hp0 : 0 < p := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have sq_ok : ∀ (Z v : ℤ), Z ^ 2 = v → (sqMask p).testBit (res v p) = true := by
        intro Z v hv
        let z := res Z p
        have hz_eq : (z : ℤ) = Z % (p : ℤ) := reduced Z hp0
        have hz_lt : z < p := small Z hp0
        have hmod : z * z % p = res v p := by
          have h1 : ((z * z : ℕ) : ℤ) % (p : ℤ) = v % (p : ℤ) := by
            rw [Nat.cast_mul, hz_eq, ← Int.mul_emod, ← pow_two, hv]
          apply Int.natCast_inj.mp
          rw [Int.natCast_mod, reduced v hp0]
          exact h1
        rw [← hmod]
        exact sqMask_testBit p z hz_lt
      simp [sq_ok X _ ex', sq_ok Y _ ey']
    rw [if_neg (by rw [hextra]; decide)]
    have hfn_eq : (F m n).toNat = X.natAbs ^ 2 := by
      apply Int.natCast_inj.mp
      rw [Int.toNat_of_nonneg hfn, ← ex', Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    have hgn_eq : (G m n).toNat = Y.natAbs ^ 2 := by
      apply Int.natCast_inj.mp
      rw [Int.toNat_of_nonneg hgn, ← ey', Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    have hgcd : (F m n).toNat.gcd (G m n).toNat = 1 := by
      rw [hfn_eq, hgn_eq]
      exact (cop.pow_left 2).pow_right 2
    simp [hgcd]
  rw [hfalse] at himp
  contradiction

theorem cubic_classes_pub (A D : ℤ) (c16 c3 classes : List (ℤ × ℤ)) :
    let point (p : ℕ) (a c : ZMod p) : Prop :=
      (∃ X : ZMod p, X ^ 2 = (-A : ZMod p) * (a ^ 3 - 3 * a * c ^ 2) - (D : ZMod p) * (3 * a ^ 2 * c - c ^ 3)) ∧
      (∃ Y : ZMod p, Y ^ 2 = (D : ZMod p) * (a ^ 3 - 3 * a * c ^ 2) - (A : ZMod p) * (3 * a ^ 2 * c - c ^ 3))
    (∀ a c : ZMod 16, point 16 a c → (a ^ 2 + c ^ 2).val % 2 = 1 → ((a.val : ℤ), (c.val : ℤ)) ∈ c16) →
    (∀ a c : ZMod 9, point 9 a c → (a ^ 2 + c ^ 2).val % 3 ≠ 0 → ((a.val : ℤ) % 3, (c.val : ℤ) % 3) ∈ c3) →
    (∀ a c : Fin 48, ((a.val : ℤ) % 16, (c.val : ℤ) % 16) ∈ c16 → ((a.val : ℤ) % 3, (c.val : ℤ) % 3) ∈ c3 →
      ((a.val : ℤ), (c.val : ℤ)) ∈ classes) →
    ∀ {b : ℕ} {m n X Y : ℤ}, b % 2 = 1 → b % 3 ≠ 0 → m ^ 2 + n ^ 2 = (b : ℤ) →
      X ^ 2 = (-A) * (m ^ 3 - 3 * m * n ^ 2) - D * (3 * m ^ 2 * n - n ^ 3) →
      Y ^ 2 = D * (m ^ 3 - 3 * m * n ^ 2) - A * (3 * m ^ 2 * n - n ^ 3) → (m % 48, n % 48) ∈ classes :=
  OMA.R_mo_191889_R1_H3_R1.cubic_classes A D c16 c3 classes

theorem exclude_fixed_cofactor_pub (k B h width origin : ℕ) (A D : ℤ) (classes : List (ℤ × ℤ))
    (dims : 0 < k ∧ 0 < h ∧ (k : ℤ) < (h : ℤ) ^ 2 ∧ 0 < origin ∧ (B : ℤ) < (origin : ℤ) ^ 2 ∧
      (origin : ℤ) % 48 = 0 ∧ 2 * (origin : ℤ) = 48 * (width : ℤ))
    (forms : ∀ i j : Fin (2 * h + 1), let e := (i.val : ℤ) - h; let f := (j.val : ℤ) - h
      e ^ 2 + f ^ 2 = (k : ℤ) → e.natAbs.Coprime f.natAbs →
      (e ^ 2 - f ^ 2, 2 * e * f) ∈ [(-A, D), (A, -D), (-A, -D), (A, D)])
    (residues : ∀ {b : ℕ} {m n X Y : ℤ}, b % 2 = 1 → b % 3 ≠ 0 → m ^ 2 + n ^ 2 = (b : ℤ) →
      X ^ 2 = (-A) * (m ^ 3 - 3 * m * n ^ 2) - D * (3 * m ^ 2 * n - n ^ 3) →
      Y ^ 2 = D * (m ^ 3 - 3 * m * n ^ 2) - A * (3 * m ^ 2 * n - n ^ 3) → (m % 48, n % 48) ∈ classes)
    (grid : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X ^ 2 = (-A) * (m ^ 3 - 3 * m * n ^ 2) - D * (3 * m ^ 2 * n - n ^ 3) →
      Y ^ 2 = D * (m ^ 3 - 3 * m * n ^ 2) - A * (3 * m ^ 2 * n - n ^ 3) → ∀ c ∈ classes, ∀ i j : ℕ, i < width → j < width →
      m = 48 * (i : ℤ) + c.1 - origin → n = 48 * (j : ℤ) + c.2 - origin → False)
    {b x y : ℕ} (bound : b ≤ B) (cop : x.Coprime y) (he : x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2) : False :=
  OMA.R_mo_191889_R1_H3_R1.exclude_fixed_cofactor k B h width origin A D classes dims forms residues grid bound cop he

theorem exclude_fixed_cofactor_two (k B h width origin : ℕ)
    (A1 D1 A2 D2 : ℤ) (classes1 classes2 : List (ℤ × ℤ))
    (dims : 0 < k ∧ 0 < h ∧ (k : ℤ) < (h : ℤ) ^ 2 ∧ 0 < origin ∧ (B : ℤ) < (origin : ℤ) ^ 2 ∧
      (origin : ℤ) % 48 = 0 ∧ 2 * (origin : ℤ) = 48 * (width : ℤ))
    (forms : ∀ i j : Fin (2 * h + 1), let e := (i.val : ℤ) - h; let f := (j.val : ℤ) - h
      e ^ 2 + f ^ 2 = (k : ℤ) → e.natAbs.Coprime f.natAbs →
      (e ^ 2 - f ^ 2, 2 * e * f) ∈
        [(-A1, D1), (A1, -D1), (-A1, -D1), (A1, D1), (-A2, D2), (A2, -D2), (-A2, -D2), (A2, D2)])
    (residues1 : ∀ {b : ℕ} {m n X Y : ℤ}, b % 2 = 1 → b % 3 ≠ 0 → m ^ 2 + n ^ 2 = (b : ℤ) →
      X ^ 2 = (-A1) * (m ^ 3 - 3 * m * n ^ 2) - D1 * (3 * m ^ 2 * n - n ^ 3) →
      Y ^ 2 = D1 * (m ^ 3 - 3 * m * n ^ 2) - A1 * (3 * m ^ 2 * n - n ^ 3) → (m % 48, n % 48) ∈ classes1)
    (residues2 : ∀ {b : ℕ} {m n X Y : ℤ}, b % 2 = 1 → b % 3 ≠ 0 → m ^ 2 + n ^ 2 = (b : ℤ) →
      X ^ 2 = (-A2) * (m ^ 3 - 3 * m * n ^ 2) - D2 * (3 * m ^ 2 * n - n ^ 3) →
      Y ^ 2 = D2 * (m ^ 3 - 3 * m * n ^ 2) - A2 * (3 * m ^ 2 * n - n ^ 3) → (m % 48, n % 48) ∈ classes2)
    (grid1 : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X ^ 2 = (-A1) * (m ^ 3 - 3 * m * n ^ 2) - D1 * (3 * m ^ 2 * n - n ^ 3) →
      Y ^ 2 = D1 * (m ^ 3 - 3 * m * n ^ 2) - A1 * (3 * m ^ 2 * n - n ^ 3) → ∀ c ∈ classes1, ∀ i j : ℕ, i < width → j < width →
      m = 48 * (i : ℤ) + c.1 - origin → n = 48 * (j : ℤ) + c.2 - origin → False)
    (grid2 : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X ^ 2 = (-A2) * (m ^ 3 - 3 * m * n ^ 2) - D2 * (3 * m ^ 2 * n - n ^ 3) →
      Y ^ 2 = D2 * (m ^ 3 - 3 * m * n ^ 2) - A2 * (3 * m ^ 2 * n - n ^ 3) → ∀ c ∈ classes2, ∀ i j : ℕ, i < width → j < width →
      m = 48 * (i : ℤ) + c.1 - origin → n = 48 * (j : ℤ) + c.2 - origin → False)
    {b x y : ℕ} (bound : b ≤ B) (cop : x.Coprime y) (he : x ^ 4 + y ^ 4 = b ^ 3 * k ^ 2) : False := by
  obtain ⟨kp, hp, kh, op, bo, omod, wide⟩ := dims
  have odd : Odd b := by
    rcases Nat.even_or_odd b with ev | od
    · have d := even_iff_two_dvd.mp ev
      have q : 4 ∣ b ^ 3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2 ≤ 3))
      exact (OMA.R_mo_191889_R1_H3_R1.not_four cop (he ▸ dvd_mul_of_dvd_left q _)).elim
    · exact od
  have unit : b % 3 ≠ 0 := by
    intro z
    have d := dvd_pow (Nat.dvd_of_mod_eq_zero z) (by decide : 3 ≠ 0)
    exact (by decide : 3 % 8 ≠ 1) (OMA.R_mo_191889_R1_H3_R1.prime_residue cop (by decide : Nat.Prime 3) (by decide)
      (he ▸ dvd_mul_of_dvd_left d _))
  obtain ⟨⟨m, n⟩, ⟨e, f⟩, fac, bn, wn⟩ := OMA.R_mo_191889_R1_H3_R1.powerful_descent odd kp cop he
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have xx : (x : ℤ) ^ 2 = (e ^ 2 - f ^ 2) * (m ^ 3 - 3 * m * n ^ 2) - (2 * e * f) * (3 * m ^ 2 * n - n ^ 3) := by
    linear_combination ex
  have yy : (y : ℤ) ^ 2 = (2 * e * f) * (m ^ 3 - 3 * m * n ^ 2) + (e ^ 2 - f ^ 2) * (3 * m ^ 2 * n - n ^ 3) := by
    linear_combination ey
  have norm : m ^ 2 + n ^ 2 = (b : ℤ) := by simpa [Zsqrtd.norm, pow_two] using bn
  have qr : e ^ 2 + f ^ 2 = (k : ℤ) := by simpa [Zsqrtd.norm, pow_two] using wn
  have boundE := OMA.R_mo_191889_R1_H3_R1.signed_coordinate (by exact_mod_cast hp) (qr ▸ kh)
  have boundF := OMA.R_mo_191889_R1_H3_R1.signed_coordinate (u := f) (v := e) (h := (h : ℤ))
    (by exact_mod_cast hp) (by rw [add_comm, qr]; exact kh)
  let ie : Fin (2 * h + 1) := ⟨(e + h).toNat, by omega⟩
  let jf : Fin (2 * h + 1) := ⟨(f + h).toNat, by omega⟩
  have ei : (ie.val : ℤ) - h = e := by dsimp [ie]; omega
  have fj : (jf.val : ℤ) - h = f := by dsimp [jf]; omega
  have choices := forms ie jf
  dsimp only at choices
  rw [ei, fj] at choices
  have candidates := choices qr (OMA.R_mo_191889_R1_H3_R1.multiplier_primitive cop xx yy)
  have bb : (b : ℤ) < (origin : ℤ) ^ 2 := lt_of_le_of_lt (by exact_mod_cast bound) bo
  have index (v : ℤ) (hv : -(origin : ℤ) < v ∧ v < (origin : ℤ)) :
      ∃ idx : ℕ, idx < width ∧ v = 48 * (idx : ℤ) + v % 48 - origin := by
    let idx := ((v + origin) / 48).toNat
    have vi : (idx : ℤ) = (v + origin) / 48 := Int.toNat_of_nonneg (by omega)
    exact ⟨idx, by omega, by omega⟩
  have killChart (A D : ℤ) (cls : List (ℤ × ℤ))
      (res : ∀ {b : ℕ} {m n X Y : ℤ}, b % 2 = 1 → b % 3 ≠ 0 → m ^ 2 + n ^ 2 = (b : ℤ) →
        X ^ 2 = (-A) * (m ^ 3 - 3 * m * n ^ 2) - D * (3 * m ^ 2 * n - n ^ 3) →
        Y ^ 2 = D * (m ^ 3 - 3 * m * n ^ 2) - A * (3 * m ^ 2 * n - n ^ 3) → (m % 48, n % 48) ∈ cls)
      (gr : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
        X ^ 2 = (-A) * (m ^ 3 - 3 * m * n ^ 2) - D * (3 * m ^ 2 * n - n ^ 3) →
        Y ^ 2 = D * (m ^ 3 - 3 * m * n ^ 2) - A * (3 * m ^ 2 * n - n ^ 3) → ∀ c ∈ cls, ∀ i j : ℕ, i < width → j < width →
        m = 48 * (i : ℤ) + c.1 - origin → n = 48 * (j : ℤ) + c.2 - origin → False)
      (m0 n0 X0 Y0 : ℤ) (hnorm : m0 ^ 2 + n0 ^ 2 = (b : ℤ)) (hxy : X0.natAbs.Coprime Y0.natAbs)
      (hx0 : X0 ^ 2 = (-A) * (m0 ^ 3 - 3 * m0 * n0 ^ 2) - D * (3 * m0 ^ 2 * n0 - n0 ^ 3))
      (hy0 : Y0 ^ 2 = D * (m0 ^ 3 - 3 * m0 * n0 ^ 2) - A * (3 * m0 ^ 2 * n0 - n0 ^ 3)) : False := by
    have cs := res (Nat.odd_iff.mp odd) unit hnorm hx0 hy0
    obtain ⟨i0, hi0, mi0⟩ := index m0 (OMA.R_mo_191889_R1_H3_R1.signed_coordinate (by exact_mod_cast op) (hnorm ▸ bb))
    obtain ⟨j0, hj0, nj0⟩ := index n0 (OMA.R_mo_191889_R1_H3_R1.signed_coordinate (v := m0) (h := (origin : ℤ))
      (by exact_mod_cast op) (by rw [add_comm, hnorm]; exact bb))
    exact gr m0 n0 X0 Y0 hxy hx0 hy0 (m0 % 48, n0 % 48) cs i0 j0 hi0 hj0 mi0 nj0
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at candidates
  rcases candidates with ⟨er, fr⟩ | ⟨er, fr⟩ | ⟨er, fr⟩ | ⟨er, fr⟩ | ⟨er, fr⟩ | ⟨er, fr⟩ | ⟨er, fr⟩ | ⟨er, fr⟩ <;>
    rw [er, fr] at xx yy
  · exact killChart A1 D1 classes1 residues1 grid1 m n x y norm (by simpa using cop) xx (by linear_combination yy)
  · exact killChart A1 D1 classes1 residues1 grid1 (-m) (-n) x y (by linear_combination norm) (by simpa using cop)
      (by linear_combination xx) (by linear_combination yy)
  · exact killChart A1 D1 classes1 residues1 grid1 (-n) (-m) y x (by linear_combination norm) (by simpa using cop.symm)
      (by linear_combination yy) (by linear_combination xx)
  · exact killChart A1 D1 classes1 residues1 grid1 n m y x (by linear_combination norm) (by simpa using cop.symm)
      (by linear_combination yy) (by linear_combination xx)
  · exact killChart A2 D2 classes2 residues2 grid2 m n x y norm (by simpa using cop) xx (by linear_combination yy)
  · exact killChart A2 D2 classes2 residues2 grid2 (-m) (-n) x y (by linear_combination norm) (by simpa using cop)
      (by linear_combination xx) (by linear_combination yy)
  · exact killChart A2 D2 classes2 residues2 grid2 (-n) (-m) y x (by linear_combination norm) (by simpa using cop.symm)
      (by linear_combination yy) (by linear_combination xx)
  · exact killChart A2 D2 classes2 residues2 grid2 n m y x (by linear_combination norm) (by simpa using cop.symm)
      (by linear_combination yy) (by linear_combination xx)

theorem census_cap {b k B K : ℕ} (small : b ^ 3 * k ^ 2 < 3088257489493360278725196965477359217)
    (le : K ≤ k) (cut : 3088257489493360278725196965477359217 ≤ (B + 1) ^ 3 * K ^ 2) : b ≤ B := by
  by_contra! h
  have lower := Nat.mul_le_mul (Nat.pow_le_pow_left (show B + 1 ≤ b by omega) 3) (Nat.pow_le_pow_left le 2)
  omega

end Engine

section Cofactors337To409

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_337 {b x y : ℕ} (bound : b ≤ 30071232873) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 337 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 17), (0, 41), (7, 0), (7, 20), (7, 32), (7, 36), (12, 17), (12, 41), (15, 20), (15, 32), (16, 9), (16, 17), (16, 33), (16, 41), (28, 9), (28, 17), (28, 33), (28, 41), (31, 0), (31, 20), (31, 32), (31, 36), (39, 20), (39, 32)]
  refine exclude_fixed_cofactor_pub 337 30071232873 19 7226 173424 (-175) 288 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes_pub (-175) 288 [(0, 1), (0, 9), (7, 0), (7, 4), (12, 1), (12, 9), (15, 0), (15, 4)] [(0, 2), (1, 0), (1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 11, 6), (11, 3, 10, 5), (13, 3, 10, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 8, 3)]
    apply grid_sieve_fast (-175) 288 7226 7282 173424 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_353 {b x y : ℕ} (bound : b ≤ 29155558436) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 353 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(0, 23), (0, 47), (9, 32), (9, 44), (17, 0), (17, 12), (17, 32), (17, 44), (20, 15), (20, 23), (20, 39), (20, 47), (32, 15), (32, 23), (32, 39), (32, 47), (33, 32), (33, 44), (36, 23), (36, 47), (41, 0), (41, 12), (41, 32), (41, 44)]
  refine exclude_fixed_cofactor_pub 353 29155558436 19 7116 170784 (-225) 272 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes_pub (-225) 272 [(0, 7), (0, 15), (1, 0), (1, 12), (4, 7), (4, 15), (9, 0), (9, 12)] [(0, 2), (2, 0), (2, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 11, 6), (11, 3, 10, 5), (13, 3, 10, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 8, 3)]
    apply grid_sieve_fast (-225) 272 7116 7172 170784 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_401 {b x y : ℕ} (bound : b ≤ 26779856942) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 401 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 1), (4, 25), (7, 28), (7, 40), (31, 28), (31, 40), (40, 1), (40, 25)]
  refine exclude_fixed_cofactor_pub 401 26779856942 21 6820 163680 (-399) 40 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes_pub (-399) 40 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 1)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 10, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 8, 3)]
    apply grid_sieve_fast (-399) 40 6820 6876 163680 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem no_cofactor_409 {b x y : ℕ} (bound : b ≤ 26429500932) (cop : x.Coprime y)
    (he : x ^ 4 + y ^ 4 = b ^ 3 * 409 ^ 2) : False := by
  let classes : List (ℤ × ℤ) := [(4, 17), (4, 41), (7, 8), (7, 44), (31, 8), (31, 44), (40, 17), (40, 41)]
  refine exclude_fixed_cofactor_pub 409 26429500932 21 6774 162576 (-391) 120 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes_pub (-391) 120 [(4, 1), (4, 9), (7, 8), (7, 12), (8, 1), (8, 9), (15, 8), (15, 12)] [(1, 2)] classes <;> decide +kernel
  · let primes : List (ℕ × ℕ × ℕ × ℕ) := [(5, 2, 11, 6), (7, 6, 10, 6), (11, 3, 10, 5), (13, 3, 10, 5), (17, 11, 9, 5), (19, 2, 9, 4), (23, 12, 9, 4), (29, 26, 8, 4), (31, 11, 8, 4), (37, 27, 8, 3), (41, 6, 8, 3), (43, 26, 8, 3), (47, 1, 8, 3), (53, 21, 8, 3)]
    apply grid_sieve_fast (-391) 120 6774 6830 162576 256 16 classes primes (by decide) (by decide) (by decide)
    decide +kernel


end Cofactors337To409

set_option maxRecDepth 16000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 b k x y blo _ sq bpr k337 kpr _ filters tri hx hxy hy hc he cut
  by_cases hlt1 : k < 433
  · have tab : ∀ i : Fin 433, 337 ≤ i.val → (∀ p ∈ i.val.primeFactors, p % 8 = 1) →
        i.val ∈ [337, 353, 401, 409] := by decide +kernel
    have mem := tab ⟨k, hlt1⟩ k337 kpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact no_cofactor_337 (census_cap cut (le_refl 337) (by decide)) hc he
    · exact no_cofactor_353 (census_cap cut (le_refl 353) (by decide)) hc he
    · exact no_cofactor_401 (census_cap cut (le_refl 401) (by decide)) hc he
    · exact no_cofactor_409 (census_cap cut (le_refl 409) (by decide)) hc he
  by_cases hlt2 : k < 593
  · have kle : k ≤ 577 := by
      by_contra! hgt
      have gap : ∀ i : Fin 15, ¬ (∀ p ∈ (578 + i.val).primeFactors, p % 8 = 1) := by decide +kernel
      exact gap ⟨k - 578, by omega⟩ (by simpa [show 578 + (k - 578) = k by omega] using kpr)
    exact h1 b k x y blo (census_cap cut (show 433 ≤ k by omega) (by decide)) sq bpr
      (by omega) kle kpr filters tri hx hxy hy hc he cut
  by_cases hlt3 : k < 809
  · have kle : k ≤ 769 := by
      by_contra! hgt
      have gap : ∀ i : Fin 39, ¬ (∀ p ∈ (770 + i.val).primeFactors, p % 8 = 1) := by decide +kernel
      exact gap ⟨k - 770, by omega⟩ (by simpa [show 770 + (k - 770) = k by omega] using kpr)
    exact h2 b k x y blo (census_cap cut (show 593 ≤ k by omega) (by decide)) sq bpr
      (by omega) kle kpr filters tri hx hxy hy hc he cut
  by_cases hlt4 : k < 1097
  · have kle : k ≤ 1049 := by
      by_contra! hgt
      have gap : ∀ i : Fin 47, ¬ (∀ p ∈ (1050 + i.val).primeFactors, p % 8 = 1) := by decide +kernel
      exact gap ⟨k - 1050, by omega⟩ (by simpa [show 1050 + (k - 1050) = k by omega] using kpr)
    exact h3 b k x y blo (census_cap cut (show 809 ≤ k by omega) (by decide)) sq bpr
      (by omega) kle kpr filters tri hx hxy hy hc he cut
  exact h4 b k x y blo (census_cap cut (show 1097 ≤ k by omega) (by decide)) sq bpr
    (by omega) kpr filters tri hx hxy hy hc he cut

end OMA.R_mo_191889_R1_H3_R1_H2_R1
