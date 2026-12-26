import OMAReductions.R_oeis_a266121_R1_H2_R1_H2_R1

/-!
# A266121, 16 ≤ m ≤ 316

The first 578 terms already contain every integer from 1 to 317. The last new
value needed is 271 at index 578. The induction premise in this step is thus
unnecessary.

The numerical data are known. See Antti Karttunen's table at
https://oeis.org/A266121/b266121.txt and the longer numerical test by nijv
(Left to Solve note 526074). The statement is by Sudharsan Rajendiran.
The reduction chain is by perturbedmuffin (PR 148423), josephabickel
(receipt 19592) and walterreade (receipt 132169). The complementary initial
segment through 16 was proved separately by leandromusser (PR 202479).

This certificate checks the greedy construction anew. The low ten bits of
the transcript supply a proposed next term y. For the previous value x,
the j-th 22-bit block of V is 1 + j*x. Each block of V &&& (2*V) is
zero exactly for an eligible product. Adding 2^21 - 1 in every block
marks the top bit of precisely the rejected blocks, without carrying.
We combine those flags with the previously used terms in s. This checks
minimality for all smaller positive candidates in a single comparison.
-/

namespace Fibbinary266121
open OMA.S_oeis_a266121
open OMA.R_oeis_a266121_R1

private def digits : ℕ := 0x10f9f1b69637b935cba558da8310a8b0aae992a4bf286a0a8ea147b6686e6b476a327ca247a23d74e557de1c7be3c8f9d88b1f6958feab986d5a666b2bb5f5735edcd92dfba25f98c5d78e20f846139eda5a1d9769e77756536f6507d2158360381604a159d4fe1d82e197c61084a7a74a34915c793207826477963376e297ae187ba267b2169d9d68c1e79bde1885e34edbcaad83ab1ff8060880a227aa2078a4272a546e92a8a1dd5758561daf585d4911c449600505cf925c1921c25299aa01d147dd9901c85e9746659b54db3981b74dda956df0479ce5b97e6c18f53d89685635d56568169792626c93a6a162689446d5775e5c95ad6c659467194e6314b64d51621553f5487411d4bcfc45df54acfb5658b5319851dc549dc0498e65d9605e15e3d9585fd57671663397059d6f5c5645c9685b5945698a609845a8c2549a4508d26414d68d4332d95515ad4d1193e531365396ad333952370d2d6d13236940435034151b78136458ec4f8dc319802d8f057d7c571e643906430f74d4f344d3d34d3841d09480ed4a0fa540ca6a89a4291a3c9223a8a2411113c52138cb53a0ba2c8d0550c137c99440f54511595cff405293ad1842cf84b87e558de4b0db4c0d8278d64f19f284e923ce7470ef2c4d1144d7524c933c9f374952348321508409123d08921c9c3b88e2188c1dcb72e4b4334a531c55310aa1e8a8314a7330ae2f8b82ccbd2ecbc2bcbf2b46b28c65354c32ac7b134e4490e1250e21290022888208a03509d22c782c05e380931cc911c4531f4a4320a91846f2b07f204841088024874124791104510c9b1b4633006e2606c13c7029866158600b85c19c691645f15c7c2583e160761184e0f047130360983825c3f104900e8481c85a1a8620a8680c852190290e45b1747512c3b08c2510022140350cc2b0f4540c437054340b42f07424048200841f0b01e0583005c1906c130702703c110a01a028100500d02c180380603007024080080401403

private def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n + f n * 2^(22*n)

private def ones := pack (fun _ => 1) 1024
private def indices := pack id 1024
private def selectBits (y : ℕ) := (ones * 2^21) % 2^(22*y)

private def rejectBits (x : ℕ) : ℕ :=
  let v := ones + indices * x
  (v &&& (2*v)) + ones * (2^21 - 1)

private def valid (s x y : ℕ) : Bool :=
  let z := 1 + y*x
  (Nat.ble 1 y && !s.testBit (22*y+21) && Nat.beq (z &&& (2*z)) 0) &&
    Nat.beq ((s ||| rejectBits x) &&& selectBits y) (selectBits y)

private def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, s, _, _ => Nat.beq (s &&& selectBits 318) (selectBits 318)
  | k+1, s, x, w =>
    let y := w % 1024
    valid s x y && check k (s ||| 2^(22*y+21)) y (w/1024)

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
    (hf : Fibbinary (1 + j*x)) : (rejectBits x).testBit (22*j+21) = false := by
  let f := fun i => 1 + i*x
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
  have e : ones + indices * x = pack f 1024 := by
    rw [ones, indices, pack_mul, pack_add]
    rfl
  unfold rejectBits
  dsimp only
  rw [e, Nat.mul_comm 2, pack_mul, pack_and h₁ h₂, ones, pack_mul, pack_add, pack_top h₃ hj]
  rw [Nat.mul_comm _ 2, show (f j &&& (2 * f j)) = 0 from hf]
  rfl

private def Aligned (k s x : ℕ) : Prop :=
  (terms k).headD 0 = x ∧ x < 1024 ∧
  ∀ i, 0 < i → (s.testBit (22*i+21) = true ↔ i ∈ terms k)

private theorem advance {s k x y : ℕ} (ha : Aligned k s x) (hy : y < 1024)
    (h : valid s x y = true) : Aligned (k+1) (s ||| 2^(22*y+21)) y := by
  obtain ⟨hx, hx', used⟩ := ha
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hy', free⟩, fib⟩, lower⟩ := h
  have eligible : 0 < y ∧ y ∉ terms k ∧ Fibbinary (1 + y * (terms k).headD 0) := by
    rw [hx]
    refine ⟨hy', ?_, fib⟩
    intro hm
    have := (used y hy').mpr hm
    rw [free] at this
    contradiction
  have eq : OMA.S_oeis_a266121.next (terms k) = y := by
    unfold OMA.S_oeis_a266121.next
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
    (h : check r s x w = true) (hj : 0 < j) (hb : j < 318) : j ∈ terms (k+r) := by
  induction r generalizing k s x w with
  | zero =>
    rw [check, Nat.beq_eq] at h
    have hit := congrArg (fun t : ℕ => t.testBit (22*j+21)) h
    apply (ha.2.2 j hj).mp
    simpa only [Nat.testBit_and, select_top hb (by decide), Bool.and_true] using hit
  | succ r ih =>
    rw [check, Bool.and_eq_true] at h
    rw [show k + (r+1) = k+1+r by omega]
    exact ih (advance ha (Nat.mod_lt w (by decide)) h.1) h.2

private theorem occurs {m k : ℕ} (hm : m ∈ terms k) : ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hm)
  have hk : i < k+1 := by simpa only [List.length_reverse, terms_length] using hi
  refine ⟨i+1, by omega, ?_⟩
  rw [a_eq (N := k+1) (by omega) (by omega), terms, List.reverse_cons,
    Nat.add_sub_cancel, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
  exact he

private theorem initial : Aligned 0 (2^21 ||| 2^43) 1 := by
  refine ⟨rfl, by decide, ?_⟩
  intro i hi
  change ((2:ℕ)^21 ||| 2^43).testBit (22*i+21) = true ↔ i ∈ [1]
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, List.mem_singleton]
  omega

set_option maxHeartbeats 6000000 in
private theorem transcript : check 577 (2^21 ||| 2^43) 1 digits = true := by decide +kernel

end Fibbinary266121
open Fibbinary266121

theorem OMA.solution : OMA.R_oeis_a266121_R1_H2_R1_H2_R1.H1 := by
  intro m _ hm _
  exact occurs (covered initial transcript (by omega) (by omega))
