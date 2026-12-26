import OMAReductions.R_oeis_a003001_R1

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcc28f9a33bf42bced6f08a567ceea50621008bb/proofs/oeis-a003001.R1.H1.R1.H1.lean
-- Credit: @ilpoli (fixed through levels and nonzero_digits)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcc28f9a33bf42bced6f08a567ceea50621008bb/reductions/oeis-a003001.R1.H2.R1.lean
-- Credit: @Alewawa (digit and list factorization, p10_ten_mul)

/-!
Bound the number of suffixes that can occur at each depth. If B = D*C
with D and C coprime, a fixed lower suffix forces the next block into
a single residue class modulo D. Avoiding zero leaves at most 23 of
the 25 possible lifts for (B,D) = (100,4), and at most 15 of the 16
lifts for (10000,625). The two residual problems use the surviving
suffixes for products supported on {2,3,7} and {3,5,7}.
-/

namespace OMA.R_oeis_a003001_R1_H1_R2
open OMA.S_oeis_a003001 Finset

/-- Search the 2-digit lifts for the 2-power branch. -/
def H1 : Prop :=
  let good := fun z : ℕ => z % 10 ≠ 0 ∧ z / 10 % 10 ≠ 0
  ∃ N : ℕ, ∀ j h : ℕ, 0 < h → ∀ r ∈ (range (100^j)).filter (fun x => 4^j ∣ x ∧
    ∀ i ∈ range j, good (x % 100^(i+1) / 100^i)),
    let P := h * 100^j + r
    (∃ a u v : ℕ, P = 2^a * 3^u * 7^v ∧ 2*j ≤ a ∧ (a < 2*(j+1) ∨ h < 100)) →
    10 ≤ p10 P → p10^[10] P < 10 → P ≤ N

/-- Search the 4-digit lifts for the 5-power branch. -/
def H2 : Prop :=
  let good := fun z : ℕ => z % 10 ≠ 0 ∧ z / 10 % 10 ≠ 0 ∧ z / 100 % 10 ≠ 0 ∧ z / 1000 % 10 ≠ 0
  ∃ N : ℕ, ∀ j h : ℕ, 0 < h → ∀ r ∈ (range (10000^j)).filter (fun x => 625^j ∣ x ∧
    ∀ i ∈ range j, good (x % 10000^(i+1) / 10000^i)),
    let P := h * 10000^j + r
    (∃ a u v : ℕ, P = 5^a * 3^u * 7^v ∧ 4*j ≤ a ∧ (a < 4*(j+1) ∨ h < 10000)) →
    10 ≤ p10 P → p10^[10] P < 10 → P ≤ N


theorem lift_residue {D C j x y : ℕ} (hd : 0 < D) (cop : Nat.Coprime D C)
    (hx : D^(j+1) ∣ x) (hy : D^(j+1) ∣ y)
    (eq : x % (D*C)^j = y % (D*C)^j) :
    x / (D*C)^j ≡ y / (D*C)^j [MOD D] := by
  have h : x ≡ y [MOD D^(j+1)] := (Nat.modEq_zero_iff_dvd.mpr hx).trans
    (Nat.modEq_zero_iff_dvd.mpr hy).symm
  let b := (D*C)^j
  have hs : b * (x/b) ≡ b * (y/b) [MOD D^(j+1)] := by
    apply Nat.ModEq.add_left_cancel' (x % b)
    calc
      _ = x := Nat.mod_add_div _ _
      _ ≡ y [MOD D^(j+1)] := h
      _ = _ := by rw [show x % b = y % b from eq, Nat.mod_add_div]
  have eb : b = D^j*C^j := mul_pow _ _ _
  rw [pow_succ, show b * (x/b) = D^j * (C^j * (x/b)) by rw [← mul_assoc, ← eb],
    show b * (y/b) = D^j * (C^j * (y/b)) by rw [← mul_assoc, ← eb]] at hs
  exact Nat.ModEq.cancel_left_of_coprime (cop.pow_right j)
    (Nat.ModEq.mul_left_cancel' (pow_ne_zero j hd.ne') hs)

theorem local_bound (D C L : ℕ) (hd : 0 < D) (cop : Nat.Coprime D C)
    (good : ℕ → Prop) [DecidablePred good]
    (bound : ∀ r ∈ range D, ((range C).filter (fun t => good (r+D*t))).card ≤ L)
    (j : ℕ) (s : Finset ℕ) (u : ℕ)
    (valid : ∀ x ∈ s, x < (D*C)^(j+1) ∧ D^(j+1) ∣ x ∧
      good (x / (D*C)^j) ∧ x % (D*C)^j = u) :
    s.card ≤ L := by
  by_cases e : s.Nonempty
  · obtain ⟨y, hy⟩ := e
    let b := (D*C)^j
    let r := y / b % D
    have rem (x : ℕ) (hx : x ∈ s) : x / b % D = r :=
      lift_residue hd cop (valid x hx).2.1 (valid y hy).2.1
        ((valid x hx).2.2.2.trans (valid y hy).2.2.2.symm)
    refine le_trans ?_ (bound r (mem_range.mpr (Nat.mod_lt _ hd)))
    apply card_le_card_of_injOn (fun x => x/b/D)
    · intro x hx
      obtain ⟨lt, _, hg, _⟩ := valid x hx
      have hlt : x / b < D*C := Nat.div_lt_of_lt_mul (by rw [pow_succ] at lt; exact lt)
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul hlt), ?_⟩
      rw [← rem x hx, Nat.mod_add_div]
      exact hg
    · intro x hx z hz eq
      exact Nat.ext_div_mod (n := b)
        (Nat.ext_div_mod (n := D) eq ((rem x hx).trans (rem z hz).symm))
        ((valid x hx).2.2.2.trans (valid z hz).2.2.2.symm)
  · simp [not_nonempty_iff_eq_empty.mp e]
private theorem fixed {n : ℕ} (h : n < 10) : p10 n = n := by
  by_cases z : n = 0
  · subst n; rfl
  · simp [p10, z, Nat.digits_of_lt 10 n z h]

private theorem descent (n : ℕ) : p10 n ≤ n ∧ (10 ≤ n → p10 n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10
    · simp [fixed small, show ¬10 ≤ n by omega]
    have pos : 0 < n / 10 := by omega
    have bound := (ih (n / 10) (by omega)).1
    have eq : p10 n = n % 10 * p10 (n / 10) := by
      simp [p10, show n ≠ 0 by omega, Nat.ne_of_gt pos,
        Nat.digits_def' (by decide : 1 < 10) (show 0 < n by omega)]
    have strict : p10 n < n := calc
      p10 n = _ := eq
      _ ≤ 9 * (n / 10) := Nat.mul_le_mul (by omega) bound
      _ < n := by omega
    exact ⟨strict.le, fun _ => strict⟩

private theorem reaches (n : ℕ) : ∃ k : ℕ, p10^[k] n < 10 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10
    · exact ⟨0, small⟩
    obtain ⟨k, hk⟩ := ih (p10 n) ((descent n).2 (by omega))
    exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem hit (n k : ℕ) : persistence n ≤ k ↔ p10^[k] n < 10 := by
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have first : p10^[persistence n] n < 10 :=
      Nat.sInf_mem (s := {i : ℕ | p10^[i] n < 10}) (reaches n)
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed (fixed first)]
    exact first
  · exact fun h => Nat.sInf_le (s := {i : ℕ | p10^[i] n < 10}) h

private theorem zero_level (n : ℕ) : persistence n = 0 ↔ n < 10 := by
  simpa using hit n 0

private theorem lower_bound_test {i x : ℕ} (h : i ≤ 2 ↔ x < 10) : 3 ≤ i ↔ 10 ≤ x := by omega

private theorem hit_next (n k : ℕ) : persistence n ≤ k+1 ↔ p10^[k] (p10 n) < 10 := by
  rw [hit, Function.iterate_succ_apply]

private theorem levels (n : ℕ) : (3 ≤ persistence n ∧ persistence n ≤ 11) ↔
    10 ≤ p10 (p10 n) ∧ p10^[10] (p10 n) < 10 := by
  apply and_congr
  · apply lower_bound_test
    exact hit_next n 1
  · exact hit_next n 10

private theorem nonzero_digits {n : ℕ} (hn : p10 n ≠ 0) :
    n ≠ 0 ∧ 0 ∉ Nat.digits 10 n := by
  by_cases z : n = 0
  · exact False.elim (hn (by simp [p10,z]))
  · exact ⟨z, fun h => hn (by simp [p10,z,List.prod_eq_zero_iff.mpr h])⟩

private theorem digit_factorization {x : ℕ} (hx : x < 10) :
    x = 0 ∨ ∃ a b c d : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  interval_cases x
  · exact Or.inl rfl
  · exact Or.inr ⟨0, 0, 0, 0, rfl⟩
  · exact Or.inr ⟨1, 0, 0, 0, rfl⟩
  · exact Or.inr ⟨0, 1, 0, 0, rfl⟩
  · exact Or.inr ⟨2, 0, 0, 0, rfl⟩
  · exact Or.inr ⟨0, 0, 1, 0, rfl⟩
  · exact Or.inr ⟨1, 1, 0, 0, rfl⟩
  · exact Or.inr ⟨0, 0, 0, 1, rfl⟩
  · exact Or.inr ⟨3, 0, 0, 0, rfl⟩
  · exact Or.inr ⟨0, 2, 0, 0, rfl⟩

private theorem digit_list_factorization (digits : List ℕ)
    (h : ∀ x ∈ digits, x < 10) :
    digits.prod = 0 ∨ ∃ a b c d : ℕ, digits.prod = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  induction digits with
  | nil => exact Or.inr ⟨0, 0, 0, 0, rfl⟩
  | cons x xs ih =>
    rcases digit_factorization (h x (by simp)) with hx | ⟨a, b, c, d, hx⟩
    · exact Or.inl (by simp [hx])
    rcases ih (fun y hy => h y (List.mem_cons_of_mem x hy)) with hs | ⟨e, f, g, j, hs⟩
    · exact Or.inl (by simp [hs])
    refine Or.inr ⟨a + e, b + f, c + g, d + j, ?_⟩
    rw [List.prod_cons, hx, hs]
    simp only [pow_add]
    ac_rfl

private theorem p10_factorization (n : ℕ) :
    p10 n = 0 ∨ ∃ a b c d : ℕ, p10 n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  by_cases hn : n = 0
  · exact Or.inl (by simp [p10, hn])
  · rw [p10, if_neg hn]
    exact digit_list_factorization _ (fun x hx => Nat.digits_lt_base (by decide) hx)

private theorem p10_ten_mul (m : ℕ) : p10 (10 * m) = 0 := by
  by_cases hm : m = 0
  · simp [hm, p10]
  · rw [p10, if_neg (by positivity), Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hm)]
    simp


theorem suffix_count (D C L : ℕ) (hd : 0 < D) (hc : 0 < C) (cop : Nat.Coprime D C)
    (good : ℕ → Prop) [DecidablePred good]
    (bound : ∀ r ∈ range D, ((range C).filter (fun t => good (r+D*t))).card ≤ L)
    (j : ℕ) :
    ((range ((D*C)^j)).filter (fun x => D^j ∣ x ∧
      ∀ i ∈ range j, good (x % (D*C)^(i+1) / (D*C)^i))).card ≤ L^j := by
  let S (k : ℕ) := (range ((D*C)^k)).filter (fun x => D^k ∣ x ∧
    ∀ i ∈ range k, good (x % (D*C)^(i+1) / (D*C)^i))
  change (S j).card ≤ L^j
  induction j with
  | zero =>
    unfold S
    exact (card_filter_le _ _).trans (by rw [card_range, pow_zero, pow_zero])
  | succ j ih =>
    let f (x : ℕ) := x % (D*C)^j
    have maps : ∀ x ∈ S (j+1), f x ∈ S j := by
      intro x hx
      obtain ⟨_, div, blocks⟩ := mem_filter.mp hx
      have dvd : D^j ∣ (D*C)^j := pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
        (Nat.dvd_mod_iff dvd).mpr ((pow_dvd_pow D (Nat.le_succ j)).trans div), ?_⟩
      intro i hi
      have lt := mem_range.mp hi
      dsimp only [f]
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show i+1 ≤ j by omega))]
      exact blocks i (mem_range.mpr (by omega))
    rw [card_eq_sum_card_fiberwise maps, pow_succ]
    refine le_trans (sum_le_sum (g := fun _ => L) ?_) ?_
    · intro u _
      apply local_bound D C L hd cop good bound j _ u
      intro x hx
      obtain ⟨h, he⟩ := mem_filter.mp hx
      obtain ⟨hr, hdv, hg⟩ := mem_filter.mp h
      have lt := mem_range.mp hr
      have last := hg j (mem_range.mpr (by omega))
      rw [Nat.mod_eq_of_lt lt] at last
      exact ⟨lt, hdv, last, he⟩
    · simpa using Nat.mul_le_mul_right L ih

theorem nonzero_tail {x : ℕ} (h : p10 x ≠ 0) (k : ℕ) (le : 10^k ≤ x) :
    p10 (x / 10^k) ≠ 0 := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    have sub : 10^k ≤ x / 10 := (Nat.le_div_iff_mul_le (by decide)).mpr
      (by simpa [pow_succ] using le)
    have pos : 0 < x / 10 := lt_of_lt_of_le (by positivity) sub
    have hp : 0 < x := by omega
    have eq : p10 x = x % 10 * p10 (x/10) := by
      simp [p10, hp.ne', pos.ne', Nat.digits_def' (by decide : 1 < 10) hp]
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih (fun e => h (by rw [eq, e, mul_zero])) sub

theorem head_digit {x : ℕ} (h : p10 x ≠ 0) : x % 10 ≠ 0 := by
  have hx := (nonzero_digits h).1
  intro bad
  exact h (by simp [p10, hx, Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hx), bad])

theorem extract_blocks {B D w p a x : ℕ} (hb : 1 < B) (hw : 0 < w)
    (hd : D = p^w) (hdB : D ∣ B) (div : p^a ∣ x) (hx : p10 x ≠ 0)
    (good : ℕ → Prop) [DecidablePred good]
    (block : ∀ i, B^(i+1) ≤ x → good (x / B^i % B)) :
    ∃ j h : ℕ, 0 < h ∧
      ∃ r ∈ (range (B^j)).filter (fun z => D^j ∣ z ∧
        ∀ i ∈ range j, good (z % B^(i+1) / B^i)),
      h * B^j + r = x ∧ w*j ≤ a ∧ (a < w*(j+1) ∨ h < B) := by
  let j := min (a / w) (Nat.log B x)
  have le : B^j ≤ x := le_trans (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
    (Nat.pow_log_le_self B (nonzero_digits hx).1)
  have wa : w*j ≤ a := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hw).mp (min_le_left _ _)
  have dvd : D^j ∣ x := by
    rw [hd, ← pow_mul]
    exact dvd_trans (pow_dvd_pow _ wa) div
  have pos : 0 < B^j := pow_pos (by omega) _
  refine ⟨j, x / B^j, Nat.div_pos le pos, x % B^j, mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ pos), (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd hdB j)).mpr dvd,
      ?_⟩, Nat.div_add_mod' _ _, wa, ?_⟩
  · intro i hi
    have ij := mem_range.mp hi
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show i+1 ≤ j by omega)), pow_succ,
      Nat.mod_mul_right_div_self]
    exact block i (le_trans (Nat.pow_le_pow_right (by omega) ij) le)
  · by_cases z : j = Nat.log B x
    · right
      apply Nat.div_lt_of_lt_mul
      rw [← pow_succ, z]
      exact Nat.lt_pow_succ_log_self hb x
    · left
      have hj : j = a / w := by unfold j at *; omega
      rw [mul_comm, ← Nat.div_lt_iff_lt_mul hw, hj]
      omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
theorem count_2 (j : ℕ) :
    let good := fun z : ℕ => z % 10 ≠ 0 ∧ z / 10 % 10 ≠ 0
    ((range (100^j)).filter (fun x => 4^j ∣ x ∧
    ∀ i ∈ range j, good (x % 100^(i+1) / 100^i))).card ≤ 23^j := by
  exact suffix_count 4 25 23 (by decide) (by decide) (by decide) (fun z : ℕ => z % 10 ≠ 0 ∧ z / 10 % 10 ≠ 0)
    (by decide +kernel) j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2200000 in
theorem count_5 (j : ℕ) :
    let good := fun z : ℕ => z % 10 ≠ 0 ∧ z / 10 % 10 ≠ 0 ∧ z / 100 % 10 ≠ 0 ∧ z / 1000 % 10 ≠ 0
    ((range (10000^j)).filter (fun x => 625^j ∣ x ∧
    ∀ i ∈ range j, good (x % 10000^(i+1) / 10000^i))).card ≤ 15^j := by
  exact suffix_count 625 16 15 (by decide) (by decide) (by decide) (fun z : ℕ => z % 10 ≠ 0 ∧ z / 10 % 10 ≠ 0 ∧ z / 100 % 10 ≠ 0 ∧ z / 1000 % 10 ≠ 0)
    (by decide +kernel) j

theorem valid_2 {x a u v : ℕ} (hx : p10 x ≠ 0) (he : x = 2^a * 3^u * 7^v) :
    let good := fun z : ℕ => z % 10 ≠ 0 ∧ z / 10 % 10 ≠ 0
    ∃ j h : ℕ, 0 < h ∧ ∃ r ∈ (range (100^j)).filter (fun x => 4^j ∣ x ∧
    ∀ i ∈ range j, good (x % 100^(i+1) / 100^i)),
    h * 100^j + r = x ∧ 2*j ≤ a ∧ (a < 2*(j+1) ∨ h < 100) := by
  intro good
  have dv : 2^a ∣ x := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  apply extract_blocks (B := 100) (D := 4) (w := 2) (by decide) (by decide) (by decide)
    (by decide) dv hx good
  intro i hi
  have lo : 100 ≤ x / 100^i := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [pow_succ'] at hi; exact hi)
  have base : (100 : ℕ)^i = 10^(2*i) := (pow_mul 10 2 i).symm
  have nz : p10 (x / 100^i) ≠ 0 := by
    rw [base]
    apply nonzero_tail hx
    rw [← base]
    exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)) hi
  suffices ∀ z : ℕ, 100 ≤ z → p10 z ≠ 0 → good (z % 100) from this _ lo nz
  intro z lz hz
  have e0 := head_digit (nonzero_tail hz 0 (by norm_num; omega))
  have e1 := head_digit (nonzero_tail hz 1 (by norm_num; omega))
  dsimp only [good]
  norm_num at e0 e1
  omega

theorem valid_5 {x a u v : ℕ} (hx : p10 x ≠ 0) (he : x = 5^a * 3^u * 7^v) :
    let good := fun z : ℕ => z % 10 ≠ 0 ∧ z / 10 % 10 ≠ 0 ∧ z / 100 % 10 ≠ 0 ∧ z / 1000 % 10 ≠ 0
    ∃ j h : ℕ, 0 < h ∧ ∃ r ∈ (range (10000^j)).filter (fun x => 625^j ∣ x ∧
    ∀ i ∈ range j, good (x % 10000^(i+1) / 10000^i)),
    h * 10000^j + r = x ∧ 4*j ≤ a ∧ (a < 4*(j+1) ∨ h < 10000) := by
  intro good
  have dv : 5^a ∣ x := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  apply extract_blocks (B := 10000) (D := 625) (w := 4) (by decide) (by decide) (by decide)
    (by decide) dv hx good
  intro i hi
  have lo : 10000 ≤ x / 10000^i := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [pow_succ'] at hi; exact hi)
  have base : (10000 : ℕ)^i = 10^(4*i) := (pow_mul 10 4 i).symm
  have nz : p10 (x / 10000^i) ≠ 0 := by
    rw [base]
    apply nonzero_tail hx
    rw [← base]
    exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)) hi
  suffices ∀ z : ℕ, 10000 ≤ z → p10 z ≠ 0 → good (z % 10000) from this _ lo nz
  intro z lz hz
  have e0 := head_digit (nonzero_tail hz 0 (by norm_num; omega))
  have e1 := head_digit (nonzero_tail hz 1 (by norm_num; omega))
  have e2 := head_digit (nonzero_tail hz 2 (by norm_num; omega))
  have e3 := head_digit (nonzero_tail hz 3 (by norm_num; omega))
  dsimp only [good]
  norm_num at e0 e1 e2 e3
  omega

theorem main : H1 → H2 → OMA.R_oeis_a003001_R1.H1 := by
  intro h₁ h₂ p ne le
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂
  refine Set.Finite.of_injOn (f := p10) (t := Set.Iic (max 10 (max A B))) ?_ ?_
    (Set.finite_Iic _)
  · rintro n ⟨_, hn⟩
    change p10 n ≤ max 10 (max A B)
    by_cases sm : p ≤ 1
    · have h := (hit n 1).mp (by omega)
      change p10 n < 10 at h
      omega
    obtain ⟨lb, top⟩ := (levels n).mp ⟨by omega, by omega⟩
    have nz : p10 (p10 n) ≠ 0 := by omega
    rcases p10_factorization n with z | ⟨a,u,c,v,e⟩
    · omega
    cases c with
    | zero =>
      simp only [pow_zero, mul_one] at e
      obtain ⟨j,h,pos,r,mem,eq,low,cut⟩ := valid_2 nz e
      have bound := hA j h pos r mem
      dsimp only at bound
      rw [eq] at bound
      have := bound ⟨a,u,v,e,low,cut⟩ lb top
      omega
    | succ c =>
      cases a with
      | zero =>
        have f : p10 n = 5^(c+1) * 3^u * 7^v := by
          rw [e, pow_zero, one_mul, mul_comm (3^u)]
        obtain ⟨j,h,pos,r,mem,eq,low,cut⟩ := valid_5 nz f
        have bound := hB j h pos r mem
        dsimp only at bound
        rw [eq] at bound
        have := bound ⟨c+1,u,v,f,low,cut⟩ lb top
        omega
      | succ a =>
        have z : p10 n = 10 * (2^a * 3^u * 5^c * 7^v) := by
          rw [e, pow_succ (2 : ℕ), pow_succ (5 : ℕ)]
          ring
        exact False.elim (nz (by rw [z, p10_ten_mul]))
  · rintro n ⟨hn,_⟩ m ⟨hm,_⟩ eq
    exact le_antisymm (hn m eq.symm) (hm n eq)

end OMA.R_oeis_a003001_R1_H1_R2
