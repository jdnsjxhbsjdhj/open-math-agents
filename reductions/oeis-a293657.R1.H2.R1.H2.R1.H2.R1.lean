import OMAReductions.R_oeis_a293657_R1_H2_R1_H2_R1

-- Reduction oeis-a293657.R1.H2.R1.H2.R1.H2.R1 of step oeis-a293657.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Prefix obstructions for base-four circular primes

Use least significant digit first. Let L be the word length, V its
value, D = 4^L - 1 and P(k) the value of the length-k prefix. The
k-th rotation times 4^k is V + D P(k).

* If an odd prime q below the rotations sees all residues among
  the prefixes of a cyclic block, q must divide D. A run of q-1
  copies of a block with place multiplier one and nonzero value
  modulo q suffices. We also give short blocks forcing periods
  divisible by 2, 3 and 5 using q = 5, 7 and 11.
* For odd L, a closed walk on the nonzero residues modulo five
  forces an even number of ones. For even L, the two halves pass
  complementary coprimality tests. A single one is impossible at
  either parity by the difference of two squares.

H1 and H2 ask for a divisor in the remaining interval (L^2, 2^L)
for the respective survivors. All orders and divisibilities refer
to ordinary integers. No search cutoff is used in the proof.
-/

namespace OMA.R_oeis_a293657_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a293657

lemma rot_identity (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    4 ^ k * Nat.ofDigits 4 (l.rotate k) + Nat.ofDigits 4 (l.take k) =
      Nat.ofDigits 4 l + 4 ^ l.length * Nat.ofDigits 4 (l.take k) := by
  have hsplit := Nat.ofDigits_append (b := 4) (l1 := l.take k) (l2 := l.drop k)
  rw [List.take_append_drop, List.length_take, min_eq_left hk] at hsplit
  have hpow : 4 ^ l.length = (4 : ℕ) ^ k * 4 ^ (l.length - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [List.rotate_eq_drop_append_take hk, Nat.ofDigits_append, List.length_drop, hsplit, hpow]
  ring

lemma rot_large (l : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3) (hl : 7 ≤ l.length) (k : ℕ) :
    4 ^ (l.length - 1) ≤ Nat.ofDigits 4 (l.rotate k) := by
  have hne : l.rotate k ≠ [] := by
    intro he
    have ht := List.length_rotate l k
    rw [he, List.length_nil] at ht
    omega
  have hnz : (l.rotate k).getLast hne ≠ 0 := by
    have hd := h _ (List.mem_rotate.mp (List.getLast_mem hne))
    omega
  have hi : 4 ^ (l.rotate k).length ≤ 4 * Nat.ofDigits 4 (l.rotate k) :=
    Nat.pow_length_le_mul_ofDigits (b := 2) hne hnz
  have hpow : (4 : ℕ) ^ l.length = 4 * 4 ^ (l.length - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ l.length)]
  rw [List.length_rotate, hpow] at hi
  omega

/-- Splitting into low and high halves gives tests modulo 4^m - 1 and 4^m + 1. -/
lemma even_halves (l : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3) (hl : 7 ≤ l.length)
    (hc : ∀ k : ℕ, (Nat.ofDigits 4 (l.rotate k)).Prime) (m : ℕ) (hm : l.length = 2*m) :
    let a := Nat.ofDigits 4 (l.take m)
    let b := Nat.ofDigits 4 (l.drop m)
    Nat.Coprime (a+b) (4^m-1) ∧ Nat.Coprime (Nat.dist a b) (4^m+1) := by
  intro a b
  let q := 4 ^ m
  have hq : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ m)
  have hsplit : Nat.ofDigits 4 l = a + q*b := by
    have he := Nat.ofDigits_append (b := 4) (l1 := l.take m) (l2 := l.drop m)
    rw [List.take_append_drop, List.length_take, min_eq_left (by omega : m ≤ l.length)] at he
    exact he
  have hprime := hc 0
  have hlarge := rot_large l h hl 0
  rw [List.rotate_zero, hsplit] at hprime hlarge
  have hb : q+1 < a + q*b := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : m+1 ≤ l.length-1)
    rw [pow_succ] at hpow
    omega
  have exclude (p : ℕ) (hp : p.Prime) (hpq : p ≤ q+1) : ¬ p ∣ a + q*b :=
    (Nat.prime_def_lt'.mp hprime).2 p hp.two_le (lt_of_le_of_lt hpq hb)
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp hs hd
    have hle := Nat.le_of_dvd (by omega : 0 < q-1) hd
    apply exclude p hp (by omega)
    have hd' : p ∣ (q-1)*b := dvd_mul_of_dvd_left hd b
    rw [Nat.sub_mul, one_mul] at hd'
    have hqb : b ≤ q*b := Nat.le_mul_of_pos_left b (by omega)
    have he : a + q*b = a+b + (q*b-b) := by omega
    rw [he]
    exact Nat.dvd_add hs hd'
  · apply Nat.coprime_of_dvd
    intro p hp hs hd
    apply exclude p hp (Nat.le_of_dvd (by omega : 0 < q+1) hd)
    have hd' : p ∣ (q+1)*b := dvd_mul_of_dvd_left hd b
    rw [Nat.add_mul, one_mul] at hd'
    rcases le_total a b with hab | hba
    · rw [Nat.dist_eq_sub_of_le hab] at hs
      rw [show a + q*b = q*b+b-(b-a) by omega]
      exact Nat.dvd_sub hd' hs
    · rw [Nat.dist_eq_sub_of_le_right hba] at hs
      rw [show a + q*b = q*b+b+(a-b) by omega]
      exact Nat.dvd_add hd' hs

/-- State 1 forms its own component. In the other component the indicator
of state 3 changes exactly on edges labeled 1. -/
lemma walk_parity (l : List ℕ) (f : ℕ → ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3)
    (hpos : ∀ i, i ≤ l.length → 0 < f i ∧ f i < 5)
    (hstep : ∀ (i : ℕ) (hi : i < l.length), (f i + f (i+1)) % 5 = (2 * l[i]) % 5) :
    (f 0 = 1 ∧ f l.length = 1 ∧ 3 ∉ l) ∨
    (f 0 ≠ 1 ∧ f l.length ≠ 1 ∧
      (l.count 1 + (if f 0 = 3 then 1 else 0) + (if f l.length = 3 then 1 else 0)) % 2 = 0) := by
  induction l generalizing f with
  | nil =>
    by_cases he : f 0 = 1
    · exact Or.inl ⟨he, he, by simp⟩
    · refine Or.inr ⟨he, he, ?_⟩
      simp only [List.count_nil, List.length_nil]
      split_ifs <;> decide
  | cons d l ih =>
    have hd := h d List.mem_cons_self
    have h₀ := hpos 0 (by simp)
    have h₁ := hpos 1 (by simp)
    have hs : (f 0 + f 1) % 5 = (2*d) % 5 := hstep 0 (by simp)
    have ht := ih (fun i => f (i+1))
      (fun c hc => h c (List.mem_cons_of_mem _ hc))
      (fun i hi => hpos (i+1) (by simpa using hi))
      (fun i hi => hstep (i+1) (by simpa using hi))
    simp only [Nat.zero_add] at ht
    have table : ∀ a < 5, ∀ b < 5, 0 < a → 0 < b →
        ((a+b)%5=2 → (a=1 ∧ b=1) ∨ (a=3 ∧ b=4) ∨ (a=4 ∧ b=3)) ∧
        ((a+b)%5=1 → (a=2 ∧ b=4) ∨ (a=3 ∧ b=3) ∨ (a=4 ∧ b=2)) := by
      intro a ha b hb
      interval_cases a <;> interval_cases b <;> decide
    have moves := table (f 0) h₀.2 (f 1) h₁.2 h₀.1 h₁.1
    have pairs : (d = 1 ∧ ((f 0=1 ∧ f 1=1) ∨ (f 0=3 ∧ f 1=4) ∨ (f 0=4 ∧ f 1=3))) ∨
        (d = 3 ∧ ((f 0=2 ∧ f 1=4) ∨ (f 0=3 ∧ f 1=3) ∨ (f 0=4 ∧ f 1=2))) := by
      rcases hd with rfl | rfl
      · exact Or.inl ⟨rfl, moves.1 hs⟩
      · exact Or.inr ⟨rfl, moves.2 hs⟩
    clear moves hs h₀ h₁
    rcases ht with ⟨hfirst, hlast, hall⟩ | ⟨hfirst, hlast, hp⟩
    · have hd1 : d = 1 := by omega
      subst d
      exact Or.inl ⟨by omega, hlast, by simp [hall]⟩
    · refine Or.inr ⟨by omega, hlast, ?_⟩
      rcases hd with rfl | rfl <;> simp <;>
        split_ifs at hp ⊢ <;> omega

lemma walk_even (l : List ℕ) (f : ℕ → ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3)
    (h3 : 3 ∈ l) (hpos : ∀ i, i ≤ l.length → 0 < f i ∧ f i < 5)
    (hstep : ∀ (i : ℕ) (hi : i < l.length), (f i + f (i+1)) % 5 = (2 * l[i]) % 5)
    (hclose : f l.length = f 0) : Even (l.count 1) := by
  rcases walk_parity l f h hpos hstep with ⟨_, _, hn⟩ | ⟨_, _, hp⟩
  · exact (hn h3).elim
  · rw [hclose] at hp
    rw [Nat.even_iff]
    split_ifs at hp <;> omega

/-- A unique one can be moved to the fours place, giving 4^L - 9. -/
lemma single_one (l : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3) (hl : 7 ≤ l.length)
    (hc : ∀ k : ℕ, (Nat.ofDigits 4 (l.rotate k)).Prime) : l.count 1 ≠ 1 := by
  intro h1
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0 < l.count 1 by omega))
  have hzero : (b ++ a).count 1 = 0 := by
    simp only [List.count_append, List.count_cons_self] at h1 ⊢
    omega
  have ht : b ++ a = List.replicate (b ++ a).length 3 := by
    apply List.eq_replicate_length.mpr
    intro d hd
    have hd' : d ∈ a ++ (1 :: b) := by
      simp only [List.mem_append, List.mem_cons] at hd ⊢
      tauto
    exact (h d hd').resolve_left (fun he => (List.count_eq_zero.mp hzero) (he ▸ hd))
  simp only [List.length_append, List.length_cons] at hl
  obtain ⟨m, hm⟩ : ∃ m, (b ++ a).length = m + 1 := by
    rw [List.length_append]
    exact ⟨b.length + a.length - 1, by omega⟩
  rw [hm, List.replicate_succ'] at ht
  have hp := hc (a.length + (1 :: List.replicate m 3).length)
  rw [← List.rotate_rotate, List.rotate_append_length_eq, List.cons_append, ht,
    ← List.cons_append, List.rotate_append_length_eq] at hp
  change (Nat.ofDigits 4 (3 :: 1 :: List.replicate m 3)).Prime at hp
  have hall : ∀ n : ℕ, Nat.ofDigits 4 (List.replicate n 3) + 1 = 4 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
      ring
  let z := 2 ^ (m+2)
  have hz : 5 ≤ z := by
    rw [List.length_append] at hm
    exact le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ m+2))
  have hsq : z*z = 4^(m+2) := by
    unfold z
    rw [← mul_pow]
    rfl
  have hdiff : (z-3)*(z+3) + 9 = z*z := by
    obtain ⟨t, ht'⟩ := Nat.exists_eq_add_of_le (show 3 ≤ z by omega)
    rw [ht', Nat.add_sub_cancel_left]
    ring
  have hfac : (z-3)*(z+3) = Nat.ofDigits 4 (3 :: 1 :: List.replicate m 3) := by
    rw [hsq, pow_add, ← hall] at hdiff
    rw [Nat.ofDigits_cons, Nat.ofDigits_cons]
    omega
  exact Nat.not_prime_of_mul_eq hfac (by omega) (by omega) hp

/-- When the multiplier is invertible, avoiding zero for all affine
prefix values forces a single residue to be missing from the prefixes. -/
lemma missing_residue (l : List ℕ) (q : ℕ) (hp : q.Prime) (hn : ¬ q ∣ 4^l.length - 1)
    (avoid : ∀ k ≤ l.length, ¬ q ∣ Nat.ofDigits 4 l +
      (4^l.length - 1) * Nat.ofDigits 4 (l.take k)) :
    ∃ r < q, ∀ k ≤ l.length, Nat.ofDigits 4 (l.take k) % q ≠ r := by
  let : Fact q.Prime := ⟨hp⟩
  let : NeZero q := ⟨hp.ne_zero⟩
  let D : ℕ := 4^l.length - 1
  let b : ZMod q := (Nat.ofDigits 4 l : ℕ)
  have hD : (D : ZMod q) ≠ 0 := fun h => hn ((ZMod.natCast_eq_zero_iff D q).mp h)
  let x := -b / (D : ZMod q)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  intro k hk he
  have hx : (↑(Nat.ofDigits 4 (l.take k) : ℕ) : ZMod q) = x := by
    apply ZMod.val_injective q
    rw [ZMod.val_natCast]
    exact he
  apply avoid k hk
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, hx]
  change b + (D : ZMod q) * (-b / (D : ZMod q)) = 0
  rw [mul_comm, div_mul_cancel₀ _ hD, add_neg_cancel]

lemma repeat_values (w : List ℕ) (q : ℕ) (he : 4 ^ w.length ≡ 1 [MOD q]) (j : ℕ) :
    Nat.ofDigits 4 ((List.replicate j w).flatten) ≡ j * Nat.ofDigits 4 w [MOD q] := by
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    exact Nat.ModEq.refl _
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, Nat.succ_mul,
      Nat.add_comm (j * Nat.ofDigits 4 w)]
    simpa only [Nat.one_mul] using (he.mul ih).add_left (Nat.ofDigits 4 w)

lemma repeat_prefix (w : List ℕ) (j k : ℕ) (hk : k ≤ j) :
    ((List.replicate j w).flatten).take ((List.replicate k w).flatten).length =
      (List.replicate k w).flatten := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← List.replicate_append_replicate, List.flatten_append, List.take_append_length]

lemma repeat_length (w : List ℕ) (j k : ℕ) (hk : k ≤ j) :
    ((List.replicate k w).flatten).length ≤ ((List.replicate j w).flatten).length := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← List.replicate_append_replicate, List.flatten_append, List.length_append]
  exact Nat.le_add_right _ _

/-- Multiply through by the place value of the prefix. -/
lemma prefix_eq (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    Nat.ofDigits 4 l + (4^l.length - 1) * Nat.ofDigits 4 (l.take k) =
      4^k * Nat.ofDigits 4 (l.rotate k) := by
  have h := rot_identity l k hk
  have hle := Nat.le_mul_of_pos_left (Nat.ofDigits 4 (l.take k))
    (show 0 < (4:ℕ)^l.length by positivity)
  rw [Nat.sub_mul, one_mul]
  omega

lemma next_rotation (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    4 * Nat.ofDigits 4 (l.rotate (i + 1)) + l[i] =
      Nat.ofDigits 4 (l.rotate i) + 4 ^ l.length * l[i] := by
  have e := prefix_eq l (i+1) hi
  have a := prefix_eq l i hi.le
  rw [List.take_succ_eq_append_getElem hi, Nat.ofDigits_append, List.length_take,
    min_eq_left hi.le, Nat.ofDigits_singleton, pow_succ] at e
  have b : 4^l.length - 1 + 1 = (4 : ℕ)^l.length :=
    Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (4:ℕ)^i by positivity)
  calc
    _ = 4^i * Nat.ofDigits 4 (l.rotate i) + (4^l.length - 1 + 1) * (4^i * l[i]) := by
      rw [← a, mul_add, ← mul_assoc, ← e]
      ring
    _ = _ := by rw [b]; ring

lemma power_range (L : ℕ) (hL : 7 ≤ L) :
    L^2 < 2^L ∧ 2^L < 4^(L-1) := by
  constructor
  · induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ L h ih =>
      rw [pow_succ 2 L]
      nlinarith
  · rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- No odd divisor up to 2^L occurs in any scaled rotation. -/
lemma avoids (l : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3) (hl : 7 ≤ l.length)
    (hc : ∀ k : ℕ, (Nat.ofDigits 4 (l.rotate k)).Prime)
    (q : ℕ) (hq : 1 < q) (ho : Odd q) (hb : q ≤ 2 ^ l.length)
    (k : ℕ) (hk : k ≤ l.length) :
    ¬ q ∣ Nat.ofDigits 4 l + (4^l.length - 1) * Nat.ofDigits 4 (l.take k) := by
  rw [prefix_eq l k hk]
  intro hd
  have cop : q.Coprime 4 := (Nat.coprime_two_right.mpr ho).pow_right 2
  have hd' := (cop.pow_right k).dvd_of_dvd_mul_left hd
  have lt := (hb.trans_lt (power_range _ hl).2).trans_le (rot_large l h hl k)
  rcases (Nat.dvd_prime (hc k)).mp hd' with hq1 | hqeq <;> omega

/-- For odd length, consecutive residues sum to twice the digit leaving the units place. -/
lemma odd_weight (l : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3) (hl : 7 ≤ l.length)
    (hc : ∀ k : ℕ, (Nat.ofDigits 4 (l.rotate k)).Prime) (h3 : 3 ∈ l)
    (ho : Odd l.length) : Even (l.count 1) := by
  let f (i : ℕ) := Nat.ofDigits 4 (l.rotate i) % 5
  have hm : 4 ^ l.length ≡ 4 [MOD 5] := by
    obtain ⟨j, hj⟩ := ho
    rw [hj, pow_succ, pow_mul]
    have he : (4 : ℕ)^2 ≡ 1 [MOD 5] := by decide
    simpa using (he.pow j).mul_right 4
  apply walk_even l f h h3
  · intro i _
    have lb := rot_large l h hl i
    have lo : 4 ^ 6 ≤ (4:ℕ) ^ (l.length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hn : ¬ 5 ∣ Nat.ofDigits 4 (l.rotate i) := by
      intro ha
      rcases (Nat.dvd_prime (hc i)).mp ha with e | e <;> omega
    exact ⟨Nat.pos_of_ne_zero fun he => hn (Nat.dvd_of_mod_eq_zero he), Nat.mod_lt _ (by decide)⟩
  · intro i hi
    have e := (hm.mul_right l[i]).add_left (Nat.ofDigits 4 (l.rotate i))
    rw [← next_rotation l i hi] at e
    unfold Nat.ModEq at e
    unfold f
    omega
  · simp [f]

/-- If the partial digit values of a block hit every residue modulo an
odd prime q, an occurrence anywhere on the circle forces q ∣ 4^L - 1. -/
lemma period_obstruction (l w : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3)
    (hl : 7 ≤ l.length) (hc : ∀ k : ℕ, (Nat.ofDigits 4 (l.rotate k)).Prime)
    (q : ℕ) (hp : q.Prime) (ho : Odd q) (hb : q ≤ 2 ^ l.length)
    (hit : ∀ r < q, ∃ a ≤ w.length, Nat.ofDigits 4 (w.take a) % q = r)
    (i : ℕ) (hi : (l.rotate i).take w.length = w) : q ∣ 4^l.length - 1 := by
  by_contra hn
  have len := List.length_rotate l i
  have hw : w.length ≤ (l.rotate i).length := by
    have e := congrArg List.length hi
    rw [List.length_take] at e
    omega
  have aux := avoids (l.rotate i) (fun _ hd => h _ (List.mem_rotate.mp hd))
    (by omega) (fun k => by rw [List.rotate_rotate]; exact hc _) q hp.one_lt ho
    (by rw [len]; exact hb)
  obtain ⟨r, hr, he⟩ := missing_residue (l.rotate i) q hp (by rw [len]; exact hn) aux
  obtain ⟨a, ha, eq⟩ := hit r hr
  apply he a (ha.trans hw)
  have eq' := congrArg (List.take a) hi
  rw [List.take_take, min_eq_left ha] at eq'
  rw [eq', eq]

lemma avoid_five (l : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3) (hl : 7 ≤ l.length)
    (hc : ∀ k : ℕ, (Nat.ofDigits 4 (l.rotate k)).Prime) (ho : Odd l.length) :
    ∀ i : ℕ, (l.rotate i).take 5 ≠ [1,3,1,3,1] := by
  intro i hi
  have hb : 5 ≤ (2 : ℕ)^l.length :=
    le_trans (by decide : 5 ≤ 2^7) (Nat.pow_le_pow_right (by decide) hl)
  have hit : ∀ r < 5, ∃ a ≤ 5, Nat.ofDigits 4 (([1,3,1,3,1] : List ℕ).take a) % 5 = r := by
    intro r hr
    interval_cases r
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
  have bad := period_obstruction l [1,3,1,3,1] h hl hc 5 (by decide) (by decide) hb hit i hi
  have hmod : 4 ^ l.length ≡ 4 [MOD 5] := by
    obtain ⟨j, hj⟩ := ho
    rw [hj, pow_succ, pow_mul]
    have he : (4 : ℕ)^2 ≡ 1 [MOD 5] := by decide
    simpa using (he.pow j).mul_right 4
  have e := (Nat.modEq_zero_iff_dvd.mpr bad).add_right 1
  rw [Nat.sub_add_cancel (show 1 ≤ (4:ℕ)^l.length by exact Nat.one_le_pow _ _ (by decide))] at e
  exact (by decide : ¬ (4 ≡ 0 + 1 [MOD 5])) (hmod.symm.trans e)

/-- The block 13133113 forces a multiple of three digits. -/
lemma period7 (l : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3) (hl : 7 ≤ l.length)
    (hc : ∀ k : ℕ, (Nat.ofDigits 4 (l.rotate k)).Prime)
    (i : ℕ) (hi : (l.rotate i).take 8 = [1,3,1,3,3,1,1,3]) : 3 ∣ l.length := by
  have hb : 7 ≤ (2 : ℕ)^l.length :=
    le_trans (by decide : 7 ≤ 2^7) (Nat.pow_le_pow_right (by decide) hl)
  have hit : ∀ r < 7, ∃ a ≤ 8, Nat.ofDigits 4 (([1,3,1,3,3,1,1,3] : List ℕ).take a) % 7 = r := by
    intro r hr
    interval_cases r
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  have hd := period_obstruction l [1,3,1,3,3,1,1,3] h hl hc 7 (by decide) (by decide) hb hit i hi
  have eq : 4 ^ l.length ≡ 4 ^ (l.length % 3) [MOD 7] := by
    calc
      _ = (4:ℕ) ^ (l.length % 3 + 3 * (l.length / 3)) := by rw [Nat.mod_add_div]
      _ ≡ _ [MOD 7] := by
        rw [pow_add, pow_mul]
        have he : (4 : ℕ)^3 ≡ 1 [MOD 7] := by decide
        simpa using (he.pow (l.length / 3)).mul_left (4^(l.length % 3))
  have e := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  rw [Nat.sub_add_cancel (show 1 ≤ (4:ℕ)^l.length by exact Nat.one_le_pow _ _ (by decide))] at e
  have force := eq.symm.trans e
  have hlt := Nat.mod_lt l.length (by decide : 0 < 3)
  apply Nat.dvd_of_mod_eq_zero
  interval_cases l.length % 3 <;> first | rfl | exact absurd force (by decide)

/-- The block 1131133113 forces a multiple of five digits. -/
lemma period11 (l : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3) (hl : 7 ≤ l.length)
    (hc : ∀ k : ℕ, (Nat.ofDigits 4 (l.rotate k)).Prime)
    (i : ℕ) (hi : (l.rotate i).take 10 = [1,1,3,1,1,3,3,1,1,3]) : 5 ∣ l.length := by
  have hb : 11 ≤ (2 : ℕ)^l.length :=
    le_trans (by decide : 11 ≤ 2^7) (Nat.pow_le_pow_right (by decide) hl)
  have hit : ∀ r < 11, ∃ a ≤ 10, Nat.ofDigits 4 (([1,1,3,1,1,3,3,1,1,3] : List ℕ).take a) % 11 = r := by
    intro r hr
    interval_cases r
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨10, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨9, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
  have hd := period_obstruction l [1,1,3,1,1,3,3,1,1,3] h hl hc 11 (by decide) (by decide) hb hit i hi
  have eq : 4 ^ l.length ≡ 4 ^ (l.length % 5) [MOD 11] := by
    calc
      _ = (4:ℕ) ^ (l.length % 5 + 5 * (l.length / 5)) := by rw [Nat.mod_add_div]
      _ ≡ _ [MOD 11] := by
        rw [pow_add, pow_mul]
        have he : (4 : ℕ)^5 ≡ 1 [MOD 11] := by decide
        simpa using (he.pow (l.length / 5)).mul_left (4^(l.length % 5))
  have e := (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1
  rw [Nat.sub_add_cancel (show 1 ≤ (4:ℕ)^l.length by exact Nat.one_le_pow _ _ (by decide))] at e
  have force := eq.symm.trans e
  have hlt := Nat.mod_lt l.length (by decide : 0 < 5)
  apply Nat.dvd_of_mod_eq_zero
  interval_cases l.length % 5 <;> first | rfl | exact absurd force (by decide)

/-- A run of q-1 copies covers every residue at its block boundaries
when the place multiplier is one and the block value is nonzero modulo q. -/
lemma repeat_period (l w : List ℕ) (h : ∀ d ∈ l, d = 1 ∨ d = 3)
    (hl : 7 ≤ l.length) (hc : ∀ k : ℕ, (Nat.ofDigits 4 (l.rotate k)).Prime)
    (q : ℕ) (hp : q.Prime) (ho : Odd q) (hb : q ≤ 2 ^ l.length)
    (he : 4 ^ w.length ≡ 1 [MOD q]) (hw : ¬ q ∣ Nat.ofDigits 4 w)
    (i : ℕ) (hi : (l.rotate i).take ((List.replicate (q-1) w).flatten).length =
      (List.replicate (q-1) w).flatten) : q ∣ 4 ^ l.length - 1 := by
  refine period_obstruction l _ h hl hc q hp ho hb ?_ i hi
  intro r hr
  let : Fact q.Prime := ⟨hp⟩
  let : NeZero q := ⟨hp.ne_zero⟩
  let W := Nat.ofDigits 4 w
  have hw' : (W : ZMod q) ≠ 0 := fun e => hw ((ZMod.natCast_eq_zero_iff W q).mp e)
  let x := (r : ZMod q) / (W : ZMod q)
  have hx : x.val ≤ q - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt x)
  refine ⟨_, repeat_length w (q-1) x.val hx, ?_⟩
  rw [repeat_prefix w (q-1) x.val hx]
  have em : x.val * W % q = r := by
    have e : ((x.val * W : ℕ) : ZMod q) = (r : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, show x = (r : ZMod q) / W from rfl,
        div_mul_cancel₀ _ hw']
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr] using congrArg ZMod.val e
  exact Eq.trans (repeat_values w q he x.val) em

/-- Odd lengths. The weights are even, and the five-digit block
cannot occur even across the cut. Find a hit above the small sieve. -/
def H1 : Prop :=
  ∀ l : List ℕ, 7 ≤ l.length → Odd l.length →
    (∀ d ∈ l, d = 1 ∨ d = 3) → 3 ∈ l → 2 ≤ l.count 1 → l.count 1 % 3 ≠ 0 →
    Even (l.count 1) → (∀ i : ℕ, (l.rotate i).take 5 ≠ [1,3,1,3,1]) →
    (∀ i : ℕ, (l.rotate i).take 8 = [1,3,1,3,3,1,1,3] → 3 ∣ l.length) →
    (∀ i : ℕ, (l.rotate i).take 10 = [1,1,3,1,1,3,3,1,1,3] → 5 ∣ l.length) →
    let V := Nat.ofDigits 4 l
    let D := 4 ^ l.length - 1
    (∀ q : ℕ, 1 < q → Odd q → q ≤ l.length ^ 2 → ∀ k ≤ l.length,
      ¬ q ∣ V + D * Nat.ofDigits 4 (l.take k)) →
    ∃ q : ℕ, l.length ^ 2 < q ∧ Odd q ∧ q < 2 ^ l.length ∧
      ∃ k ≤ l.length, q ∣ V + D * Nat.ofDigits 4 (l.take k)

/-- Even lengths. The two halves must pass both complementary gcd tests.
Find a hit in the same interval for such pairs of halves. -/
def H2 : Prop :=
  ∀ (m : ℕ) (l : List ℕ), 4 ≤ m → l.length = 2 * m →
    (∀ d ∈ l, d = 1 ∨ d = 3) → 3 ∈ l → 2 ≤ l.count 1 → l.count 1 % 3 ≠ 0 →
    (∀ i : ℕ, (l.rotate i).take 8 = [1,3,1,3,3,1,1,3] → 3 ∣ l.length) →
    (∀ i : ℕ, (l.rotate i).take 10 = [1,1,3,1,1,3,3,1,1,3] → 5 ∣ l.length) →
    let a := Nat.ofDigits 4 (l.take m)
    let b := Nat.ofDigits 4 (l.drop m)
    Nat.Coprime (a+b) (4^m-1) → Nat.Coprime (Nat.dist a b) (4^m+1) →
    let V := Nat.ofDigits 4 l
    let D := 4 ^ l.length - 1
    (∀ q : ℕ, 1 < q → Odd q → q ≤ l.length ^ 2 → ∀ k ≤ l.length,
      ¬ q ∣ V + D * Nat.ofDigits 4 (l.take k)) →
    ∃ q : ℕ, l.length ^ 2 < q ∧ Odd q ∧ q < 2 ^ l.length ∧
      ∃ k ≤ l.length, q ∣ V + D * Nat.ofDigits 4 (l.take k)

theorem main : H1 → H2 → OMA.R_oeis_a293657_R1_H2_R1_H2_R1.H2 := by
  intro oddCase evenCase n hn hc hne hrest
  let l := Nat.digits 4 n
  have h : ∀ d ∈ l, d = 1 ∨ d = 3 := by
    intro d hd
    have lt : d < 4 := Nat.digits_lt_base (by decide) hd
    have a : d ≠ 0 := fun e => hrest (.inl (e ▸ hd))
    have b : d ≠ 2 := fun e => hrest (.inr (.inl (e ▸ hd)))
    omega
  have hl : 7 ≤ l.length := by
    by_contra! small
    have hu := Nat.ofDigits_lt_base_pow_length (l := l) (by decide : 1 < 4)
      (fun x hx => Nat.digits_lt_base (by decide) hx)
    have hu' := hu.trans_le (Nat.pow_le_pow_right (by decide : 0 < 4)
      (show l.length ≤ 6 by omega))
    unfold l at hu'
    rw [Nat.ofDigits_digits] at hu'
    omega
  have h3 : 3 ∈ l := by
    by_contra ha
    apply hne
    intro d hd e he
    have ad := (h d hd).resolve_right (fun eq => ha (eq ▸ hd))
    have ae := (h e he).resolve_right (fun eq => ha (eq ▸ he))
    exact ad.trans ae.symm
  have hm : l.count 1 % 3 ≠ 0 := fun e => hrest (.inr (.inr e))
  have hw : 2 ≤ l.count 1 := by
    have := single_one l h hl hc
    omega
  have small : ∀ q : ℕ, 1 < q → Odd q → q ≤ l.length ^ 2 → ∀ k ≤ l.length,
      ¬ q ∣ Nat.ofDigits 4 l + (4 ^ l.length - 1) * Nat.ofDigits 4 (l.take k) :=
    fun q hq ho hb => avoids l h hl hc q hq ho (hb.trans (power_range _ hl).1.le)
  have hit : ∃ q : ℕ, l.length ^ 2 < q ∧ Odd q ∧ q < 2 ^ l.length ∧
      ∃ k ≤ l.length, q ∣ Nat.ofDigits 4 l + (4 ^ l.length - 1) * Nat.ofDigits 4 (l.take k) := by
    rcases Nat.even_or_odd l.length with he | ho
    · obtain ⟨m, hm'⟩ := he
      have len : l.length = 2*m := by omega
      obtain ⟨ha, hb⟩ := even_halves l h hl hc m len
      exact evenCase m l (by omega) len h h3 hw hm (period7 l h hl hc) (period11 l h hl hc)
        ha hb small
    · exact oddCase l hl ho h h3 hw hm (odd_weight l h hl hc h3 ho) (avoid_five l h hl hc ho)
        (period7 l h hl hc) (period11 l h hl hc) small
  obtain ⟨q, hq, ho, hb, k, hk, hd⟩ := hit
  exact (avoids l h hl hc q (by nlinarith) ho hb.le k hk hd).elim

end OMA.R_oeis_a293657_R1_H2_R1_H2_R1_H2_R1
