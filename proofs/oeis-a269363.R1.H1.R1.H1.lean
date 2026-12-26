import OMAReductions.R_oeis_a269363_R1_H1_R1

/-!
# A269363, odd values congruent to 3 modulo 4 through 300

The first 278 terms cover all 75 requested values. The last of these to occur
is 255, at index 278. The numerical prefix is known from Antti Karttunen's table
https://oeis.org/A269363/b269363.txt. This checks the greedy rule for the prefix
and the asserted coverage directly in Lean.

The statement is by Sudharsan Rajendiran. The two reductions are by
perturbedmuffin (PR 121781) and walterreade (receipt 140669).

The certificate stores the proposed terms in 10-bit fields. To verify a choice
y following x, a second integer holds j*x in each 22-bit block j. Intersecting
it with its double detects adjacent ones, without any carry between blocks.
Adding 2^21 - 1 in each block sets the high bit exactly for rejected products.
Together with the mask of used values, this checks all smaller choices at once.
-/

namespace Greedy269363
open OMA.S_oeis_a269363

private def digits : ℕ := 0xffaad836ba6785e8765da79e20780e068324371e4c7323b77a478cddb92dfb899e6871ef859ec8adf684dee861eb96dcf8f1e788de3919c6958fe8bdd68c1d88b1df8b9d78e1ce93dbc961b654db35ed736718f53df08d9d346de09adaf61db8a8d866ad336b146659436c15f5dd636015b64d4b6314e6614735d5c5f18b5319b4fd9f4f1c05bd675b97e579786fd2f4791f97d0f4f8df5c166339575fd6c5ad76581a64dcd34e10740d0642cf644cf3438f74313670d2338d2b1fd583bd1c3b927399263ed163b1183ad3b3792c36d5630cd84c0dc318a7330a631cbc2ecb02f8ae3e12e3f1171f8ac2fcb739c8f1f0970fcab33c9f1b863300b632ca33589e1bc961ecaf178e024c732e0b319c5c17c6c26087270f026c8620c8e1dc8c1d88b1e05b1986b13c701384610c470f05618037130361602f0e0530cc570f84b07c2c0ec2309c1e0ac300b8170702606c13038180580f02c0c01c06

private def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n + f n * 2^(22*n)

private def ones := pack (fun _ => 1) 1024
private def indices := pack id 1024
private def selectBits (y : ℕ) := (ones * 2^21) % 2^(22*y)

private def rejectBits (x : ℕ) : ℕ :=
  let v := indices * x
  (v &&& (2*v)) + ones * (2^21 - 1)

private def valid (s x y : ℕ) : Bool :=
  let z := x*y
  (Nat.ble 1 y && !s.testBit (22*y+21) && Nat.beq (z &&& (2*z)) 0) &&
    Nat.beq ((s ||| rejectBits x) &&& selectBits y) (selectBits y)

private def required := pack (fun j => if j % 4 = 3 then 2^21 else 0) 301

private def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, s, _, _ => Nat.beq (s &&& required) required
  | k+1, s, x, w =>
    let y := w % 1024
    valid s x y && check k (s ||| 2^(22*y+21)) y (w/1024)

private theorem fib_iff (z : ℕ) : IsFibbinary z ↔ (z &&& (2*z)) = 0 := by
  have shift (i : ℕ) : (2*z).testBit (i+1) = z.testBit i := by
    rw [Nat.testBit_succ, show 2*z/2 = z by omega]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [shift]
      by_cases e : z.testBit i = true
      · have e' : z.testBit (i+1) ≠ true := fun h' => h i ⟨e,h'⟩
        simp only [Bool.not_eq_true] at e'
        rw [e']
        rfl
      · simp only [Bool.not_eq_true] at e
        rw [e, Bool.and_false]
  · intro h i he
    have p := congrArg (fun t : ℕ => t.testBit (i+1)) h
    rw [Nat.testBit_and, shift, he.1, he.2, Nat.zero_testBit] at p
    contradiction

private theorem pack_mul (f : ℕ → ℕ) (c n : ℕ) :
    pack f n * c = pack (fun i => f i * c) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, Nat.add_mul, ih]
    ac_rfl

private theorem pack_add (f g : ℕ → ℕ) (n : ℕ) :
    pack f n + pack g n = pack (fun i => f i + g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, pack, Nat.add_mul, ← ih]
    ac_rfl

private theorem pack_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2^22) :
    pack f n < 2^(22*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    rw [pack]
    calc
      _ < 2^(22*n) + f n * 2^(22*n) := Nat.add_lt_add_right hn _
      _ = (f n + 1) * 2^(22*n) := by rw [Nat.succ_mul (f n), Nat.add_comm]
      _ ≤ 2^22 * 2^(22*n) := Nat.mul_le_mul_right _ (h n (by omega))
      _ = _ := by rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

private theorem block {b p : ℕ} (hb : b < 2^p) (a i : ℕ) :
    (b + a * 2^p).testBit i =
      if i < p then b.testBit i else a.testBit (i-p) := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]

private theorem pack_top {f : ℕ → ℕ} {n j : ℕ} (h : ∀ i < n, f i < 2^22) (hj : j < n) :
    (pack f n).testBit (22*j+21) = (f j).testBit 21 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : ∀ i < n, f i < 2^22 := fun i hi => h i (by omega)
    rw [pack, block (pack_lt h')]
    split
    · exact ih h' (by omega)
    · rw [show j = n by omega, Nat.add_sub_cancel_left]

private theorem pack_and {f g : ℕ → ℕ} {n : ℕ}
    (hf : ∀ i < n, f i < 2^22) (hg : ∀ i < n, g i < 2^22) :
    (pack f n &&& pack g n) = pack (fun i => f i &&& g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h₁ : ∀ i < n, f i < 2^22 := fun i hi => hf i (by omega)
    have h₂ : ∀ i < n, g i < 2^22 := fun i hi => hg i (by omega)
    have h₃ : ∀ i < n, f i &&& g i < 2^22 := fun i hi => Nat.and_lt_two_pow _ (h₂ i hi)
    rw [pack, pack, pack]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, block (pack_lt h₁), block (pack_lt h₂), block (pack_lt h₃)]
    split
    · rw [← ih h₁ h₂, Nat.testBit_and]
    · rw [Nat.testBit_and]

private theorem select_top {j y : ℕ} (hj : j < y) (hy : y ≤ 1024) :
    (selectBits y).testBit (22*j+21) = true := by
  rw [selectBits, Nat.testBit_mod_two_pow, decide_eq_true (by omega : 22*j+21 < 22*y),
    ones, pack_mul, pack_top (by intro i _; decide) (by omega)]
  rfl

private theorem reject_clear {x j : ℕ} (hx : x < 1024) (hj : j < 1024)
    (hf : IsFibbinary (x*j)) : (rejectBits x).testBit (22*j+21) = false := by
  let f := fun i => i*x
  have low : ∀ i < 1024, f i < 2^20 := by
    intro i hi
    have := Nat.mul_le_mul (show i ≤ 1023 by omega) (show x ≤ 1023 by omega)
    unfold f
    omega
  have h₁ : ∀ i < 1024, f i < 2^22 := fun i hi => by have := low i hi; omega
  have h₂ : ∀ i < 1024, f i * 2 < 2^22 := fun i hi => by have := low i hi; omega
  have h₃ : ∀ i < 1024, (f i &&& (f i * 2)) + 1 * (2^21-1) < 2^22 := by
    intro i hi
    have : (f i &&& (f i * 2)) < 2^20 := lt_of_le_of_lt Nat.and_le_left (low i hi)
    omega
  have e : indices * x = pack f 1024 := pack_mul id x 1024
  unfold rejectBits
  dsimp only
  rw [e, Nat.mul_comm 2, pack_mul, pack_and h₁ h₂, ones, pack_mul, pack_add, pack_top h₃ hj]
  rw [Nat.mul_comm _ 2, show (f j &&& (2 * f j)) = 0 from
    (fib_iff _).mp (by unfold f; rw [Nat.mul_comm]; exact hf)]
  rfl


private theorem required_top {j : ℕ} (hj : j ≤ 300) (hr : j % 4 = 3) :
    required.testBit (22*j+21) = true := by
  rw [required, pack_top (by intro i _; split <;> decide) (by omega), if_pos hr]
  rfl

private def Aligned (k s x : ℕ) : Prop :=
  (terms k).headD 0 = x ∧ x < 1024 ∧
  ∀ i, 0 < i → (s.testBit (22*i+21) = true ↔ i ∈ terms k)

private theorem advance {s k x y : ℕ} (ha : Aligned k s x) (hy : y < 1024)
    (h : valid s x y = true) : Aligned (k+1) (s ||| 2^(22*y+21)) y := by
  obtain ⟨hx, hx', used⟩ := ha
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hy', free⟩, fib⟩, lower⟩ := h
  have eligible : 0 < y ∧ y ∉ terms k ∧ IsFibbinary ((terms k).headD 0 * y) := by
    rw [hx]
    refine ⟨hy', ?_, (fib_iff _).mpr fib⟩
    intro hm
    have := (used y hy').mpr hm
    rw [free] at this
    contradiction
  have eq : OMA.S_oeis_a269363.next (terms k) = y := by
    unfold OMA.S_oeis_a269363.next
    refine le_antisymm (Nat.sInf_le eligible) (le_csInf ⟨y,eligible⟩ ?_)
    rintro j ⟨hj, hu, hf⟩
    by_contra! hlt
    rw [hx] at hf
    apply hu
    apply (used j hj).mp
    have hit := congrArg (fun t : ℕ => t.testBit (22*j+21)) lower
    simpa only [Nat.testBit_and, Nat.testBit_or, select_top hlt hy.le,
      reject_clear hx' (hlt.trans hy) hf, Bool.or_false, Bool.and_true] using hit
  unfold Aligned
  rw [terms, eq]
  refine ⟨rfl, hy, ?_⟩
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
    used i hi, List.mem_cons, or_comm, show 22*y+21 = 22*i+21 ↔ i = y by omega]

private theorem covered {r s x k w j : ℕ} (ha : Aligned k s x)
    (h : check r s x w = true) (hj : j ≤ 300) (hr : j % 4 = 3) : j ∈ terms (k+r) := by
  induction r generalizing k s x w with
  | zero =>
    rw [check, Nat.beq_eq] at h
    have hit := congrArg (fun t : ℕ => t.testBit (22*j+21)) h
    apply (ha.2.2 j (by omega)).mp
    simpa only [Nat.testBit_and, required_top hj hr, Bool.and_true] using hit
  | succ r ih =>
    rw [check, Bool.and_eq_true] at h
    rw [show k + (r+1) = k+1+r by omega]
    exact ih (advance ha (Nat.mod_lt w (by decide)) h.1) h.2

private theorem occurs {m k : ℕ} (hm : m ∈ terms k) : ∃ n, 1 ≤ n ∧ a n = m := by
  induction k with
  | zero =>
    simp only [terms, List.mem_singleton] at hm
    exact ⟨1, by decide, hm.symm⟩
  | succ k ih =>
    rw [terms, List.mem_cons] at hm
    rcases hm with e | prev
    · refine ⟨k+2, by omega, ?_⟩
      rw [a, show k+2-1 = k+1 by omega, terms]
      exact e.symm
    · exact ih prev

private theorem initial : Aligned 0 (2^21 ||| 2^87) 3 := by
  refine ⟨rfl, by decide, ?_⟩
  intro i hi
  change ((2:ℕ)^21 ||| 2^87).testBit (22*i+21) = true ↔ i ∈ [3]
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, List.mem_singleton]
  omega

set_option maxHeartbeats 5000000 in
private theorem transcript : check 277 (2^21 ||| 2^87) 3 digits = true := by decide +kernel

end Greedy269363
open Greedy269363

theorem OMA.solution : OMA.R_oeis_a269363_R1_H1_R1.H1 := by
  intro m hm _ hr
  exact occurs (covered initial transcript hm hr)
