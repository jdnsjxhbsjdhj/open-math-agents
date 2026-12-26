import OMAReductions.R_oeis_a396607_R2

-- Reduction oeis-a396607.R2.H2.R1 of step oeis-a396607.R2.H2
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A396607

/-!
Consider the words of length 2r+1 seen before index 2^(3r). Greediness
makes this family closed under deleting any nonleading 1. The deletion
leaves the provisional next bit in place.

In this family let G be the words starting with i+1 ones, and let O be
the words with the next bit set. Deletion at that bit pairs O outside G
with distinct words outside both G and O. Thus
    |G| ≤ 2 |G ∩ O| + (number of zeros minus number of ones).
A small marginal deficit at each fixed position gives many words starting
with any fixed number of ones. No independence of the bits is assumed.

The layer size and the one-bit marginal estimates below remain open.
-/

namespace OMA.R_oeis_a396607_R2_H2_R1

open OMA.S_oeis_a396607 Finset

/-- A fixed positive fraction of a layer has appeared, at unbounded scales. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∃ c : ℕ, ∀ R : ℕ, ∃ r ≥ R,
      let D := (range (2^(3*r))).filter fun n => 0 < n ∧ bitLength (a n) = 2*r+1
      2^(2*r) ≤ c * D.card

/-- For a fixed bit after the leading bit, the excess of zeros is
eventually at most a 1/C fraction of the observed layer. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ i C : ℕ, ∃ R : ℕ, ∀ r ≥ R,
      let D := (range (2^(3*r))).filter fun n => 0 < n ∧ bitLength (a n) = 2*r+1
      let O := D.filter fun n => (a n).testBit (2*r-(i+1)) = true
      C * D.card ≤ C * (2 * O.card) + D.card

lemma erase_bit {x b : ℕ} (hx : 0 < x) (hb : b < x.log2)
    (h : x.testBit b = true) :
    let y := x ^^^ (2^b)
    0 < y ∧ y < x ∧ bitLength y = bitLength x ∧
    y.testBit b = false ∧ ∀ i, i ≠ b → y.testBit i = x.testBit i := by
  let y := x ^^^ (2^b)
  have same (i : ℕ) (hi : i ≠ b) : y.testBit i = x.testBit i := by
    simp [y, Nat.testBit_xor, Ne.symm hi]
  have off : y.testBit b = false := by
    simp [y, Nat.testBit_xor, h]
  have lt : y < x := Nat.lt_of_testBit b off h (fun i hi => same i (by omega))
  have top : y.testBit x.log2 = true := (same _ (by omega)).trans (Nat.testBit_log2 hx.ne')
  have low : 2^x.log2 ≤ y := by
    by_contra! small
    rw [Nat.testBit_lt_two_pow small] at top
    contradiction
  have pos : 0 < y := lt_of_lt_of_le (by positivity) low
  have eq : y.log2 = x.log2 :=
    (Nat.log2_eq_iff pos.ne').2 ⟨low,lt.trans ((Nat.log2_eq_iff hx.ne').1 rfl).2⟩
  exact ⟨pos, lt, by unfold bitLength; rw [eq], off, same⟩

/-- The earlier index is forced even at spiral turns. -/
lemma prior {a : ℕ → ℕ} {n b : ℕ}
    (hg : IsLeast {v | Eligible a n v} (a n))
    (hb : b < (a n).log2) (h : (a n).testBit b = true) :
    ∃ j < n, a j = a n ^^^ (2^b) := by
  let y := a n ^^^ (2^b)
  obtain ⟨pos, lt, eq, off, same⟩ := erase_bit hg.1.1 hb h
  by_contra! missing
  have sub (i : ℕ) (hi : OneAt (bitOffset a n) y i) :
      OneAt (bitOffset a n) (a n) i := by
    obtain ⟨d, hd, rfl, test⟩ := hi
    change bitLength y = bitLength (a n) at eq
    have ne : bitLength y - 1 - d ≠ b := by
      intro e
      rw [e] at test
      exact Bool.noConfusion (off.symm.trans test)
    rw [same _ ne, eq] at test
    exact ⟨d, eq ▸ hd, rfl, test⟩
  let occ := fun (v i : ℕ) => (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
    OneAt (bitOffset a n) v i ∨ i = bitOffset a n + bitLength v
  have incl (i : ℕ) (hi : occ y i) : occ (a n) i := by
    rcases hi with past | here | last
    · exact Or.inl past
    · exact Or.inr (Or.inl (sub _ here))
    · exact Or.inr (Or.inr (last.trans (congrArg (bitOffset a n + ·) eq)))
  exact lt.not_ge (hg.2 (show Eligible a n y from
    ⟨pos, missing, fun i hi j hj => hg.1.2.2 i (incl i hi) j (incl j hj)⟩))

lemma distinct {a : ℕ → ℕ}
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) :
    Function.Injective a := by
  intro x y h
  rcases lt_trichotomy x y with lt | eq | gt
  · exact ((hg y (by omega)).1.2.1 x lt h).elim
  · exact eq
  · exact ((hg x (by omega)).1.2.1 y gt h.symm).elim

set_option maxHeartbeats 900000 in
/-- Pair the words outside the current leading run, keeping that failure
intact. This is why a marginal bound controls a joint event. -/
lemma pairing {a : ℕ → ℕ} (ha : a 0 = 0)
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n))
    (m r i : ℕ) (hi : i < 2*r) :
    let D := (range m).filter fun n => 0 < n ∧ bitLength (a n) = 2*r+1
    let O := D.filter fun n => (a n).testBit (2*r-(i+1)) = true
    let G := fun t : ℕ => D.filter fun n => ∀ j < t, (a n).testBit (2*r-(j+1)) = true
    (G i).card + 2 * O.card ≤ D.card + 2 * (G (i+1)).card := by
  classical
  let D := (range m).filter fun n => 0 < n ∧ bitLength (a n) = 2*r+1
  let b := 2*r-(i+1)
  let O := D.filter fun n => (a n).testBit b = true
  let G := fun t : ℕ => D.filter fun n => ∀ j < t, (a n).testBit (2*r-(j+1)) = true
  let W := O \ G (i+1)
  let U := D \ G i
  have gsub : G i ⊆ D := filter_subset _ _
  have osub : G (i+1) ⊆ O := by
    intro n hn
    obtain ⟨hd, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hd, hp i (by omega)⟩
  have wsub : W ⊆ U := by
    intro n hn
    obtain ⟨ho, bad⟩ := mem_sdiff.mp hn
    obtain ⟨hd, bit⟩ := mem_filter.mp ho
    refine mem_sdiff.mpr ⟨hd, fun h => bad (mem_filter.mpr ⟨hd, ?_⟩)⟩
    intro j hj
    by_cases e : j = i
    · subst j; exact bit
    · exact (mem_filter.mp h).2 j (by omega)
  have pairs : ∀ n ∈ W, ∃ l ∈ U \ W, a l = a n ^^^ (2^b) := by
    intro n hn
    have bit := (mem_filter.mp (mem_sdiff.mp hn).1).2
    obtain ⟨hd, fail⟩ := mem_sdiff.mp (wsub hn)
    obtain ⟨hm, pos, len⟩ := mem_filter.mp hd
    have gn := hg n pos
    have hb : b < (a n).log2 := by unfold bitLength at len; dsimp [b]; omega
    obtain ⟨l, lt, eq⟩ := prior gn hb bit
    obtain ⟨yp, _, sameLen, off, same⟩ := erase_bit gn.1.1 hb bit
    have lp : 0 < l := by
      by_contra! le
      have e : l = 0 := by omega
      subst l
      exact (Nat.ne_of_gt yp) (eq.symm.trans ha)
    have ld : l ∈ D := mem_filter.mpr
      ⟨mem_range.mpr (lt.trans (mem_range.mp hm)), lp, by rw [eq, sameLen, len]⟩
    refine ⟨l, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ld, ?_⟩, ?_⟩, eq⟩
    · intro h
      apply fail
      refine mem_filter.mpr ⟨hd, ?_⟩
      intro j hj
      have e := (mem_filter.mp h).2 j hj
      rwa [eq, same _ (by dsimp [b]; omega)] at e
    · intro h
      have on := (mem_filter.mp (mem_sdiff.mp h).1).2
      rw [eq, off] at on
      contradiction
  choose! f hf he using pairs
  have inj : Set.InjOn f W := by
    intro n hn l hl e
    have h := congrArg a e
    rw [he n hn, he l hl] at h
    apply distinct hg
    have cancel (x : ℕ) : (x ^^^ (2^b)) ^^^ (2^b) = x := by
      exact (Nat.xor_assoc x (2^b) (2^b)).trans
        ((congrArg (fun z : ℕ => x ^^^ z) (Nat.xor_self (2^b))).trans (Nat.xor_zero x))
    exact (cancel (a n)).symm.trans
      ((congrArg (fun z : ℕ => z ^^^ (2^b)) h).trans (cancel (a l)))
  have small : W.card ≤ (U \ W).card := card_le_card_of_injOn f hf inj
  have ew : W.card = O.card - (G (i+1)).card := card_sdiff_of_subset osub
  have eu : U.card = D.card - (G i).card := card_sdiff_of_subset gsub
  rw [card_sdiff_of_subset wsub] at small
  have wg := card_le_card wsub
  have gg := card_le_card gsub
  change (G i).card + 2 * O.card ≤ D.card + 2 * (G (i+1)).card
  omega

/-- For each fixed leading run, eventually a 4^(-k) fraction suffices. -/
lemma runs (balance : H2) (a : ℕ → ℕ) (ha : a 0 = 0)
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) (k : ℕ) :
    ∃ R : ℕ, ∀ r ≥ R,
      let D := (range (2^(3*r))).filter fun n => 0 < n ∧ bitLength (a n) = 2*r+1
      let G := D.filter fun n => ∀ j < k, (a n).testBit (2*r-(j+1)) = true
      D.card ≤ 4^k * G.card := by
  induction k with
  | zero => exact ⟨0, by intro r _; simp⟩
  | succ i ih =>
    obtain ⟨R, prev⟩ := ih
    obtain ⟨T, marg⟩ := balance a ha hg i (2 * 4^i)
    refine ⟨R + T + i + 1, ?_⟩
    intro r hr
    have h := prev r (by omega)
    have b := marg r (by omega)
    have p := pairing ha hg (2^(3*r)) r i (by omega)
    dsimp only at h b p ⊢
    rw [pow_succ]
    linarith only [h, b, Nat.mul_le_mul_left (2 * 4^i) p]

lemma square_le_pow (r : ℕ) (h : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 2]
    nlinarith

/-- Exponential slack absorbs both the logarithmic term and the loss
of the single exceptional index 1. -/
lemma threshold (c r g s : ℕ) (hr : 400*c^2 + 4 ≤ r)
    (mass : 2^(2*r) ≤ c*g) (loss : g ≤ s+1) :
    4 * (2^(3*r) * (5 + 6 * (2^(3*r)).log2)) < s * (s - 4) := by
  rw [Nat.log2_two_pow]
  have big : 16 * c^2 * (5 + 6 * (3*r)) < 2^r := by
    calc
      _ ≤ 16 * c^2 * (23*r) := Nat.mul_le_mul_left _ (by omega)
      _ = (368*c^2)*r := by ring
      _ < r*r := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ 2^r := by rw [← sq]; exact square_le_pow r (by omega)
  let B := 2^(3*r) * (5 + 6 * (3*r))
  have growth : 16 * B < g*g := by
    apply Nat.lt_of_mul_lt_mul_left (a := c^2)
    calc
      c^2 * (16 * B) = 2^(3*r) * (16*c^2*(5 + 6*(3*r))) := by dsimp [B]; ring
      _ < 2^(3*r) * 2^r := Nat.mul_lt_mul_of_pos_left big (by positivity)
      _ = 2^(2*r) * 2^(2*r) := by rw [← pow_add, ← pow_add, show 3*r+r = 2*r+2*r by omega]
      _ ≤ (c*g) * (c*g) := Nat.mul_le_mul mass mass
      _ = c^2 * (g*g) := by ring
  have low : 5 ≤ B := le_trans (by omega : 5 ≤ 5 + 6 * (3*r))
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hs : 8 ≤ s := by
    by_contra! small
    have ub := Nat.mul_le_mul (by omega : g ≤ 8) (by omega : g ≤ 8)
    omega
  have cmp : g*g ≤ 4*(s*(s-4)) := by
    have he : s-4+4 = s := by omega
    nlinarith [Nat.mul_le_mul loss loss, congrArg (fun z => s*z) he]
  change 4 * B < s * (s-4)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a396607_R2.H2 := by
  intro supply balance a ha hg k
  obtain ⟨R, rich⟩ := runs balance a ha hg k
  obtain ⟨c, density⟩ := supply a ha hg
  obtain ⟨r, hr, mass⟩ := density (R + k + 400*(c*4^k)^2 + 4)
  let D := (range (2^(3*r))).filter fun n => 0 < n ∧ bitLength (a n) = 2*r+1
  let G := D.filter fun n => ∀ j < k, (a n).testBit (2*r-(j+1)) = true
  have plentiful : 2^(2*r) ≤ c*4^k*G.card := by
    rw [mul_assoc]
    exact le_trans mass (Nat.mul_le_mul_left c (rich r (by omega)))
  refine ⟨2^(3*r), G.erase 1, threshold (c*4^k) r G.card _ (by omega) plentiful ?_, ?_⟩
  · rw [card_erase_eq_ite]
    split <;> omega
  intro n hn
  obtain ⟨ne, hG⟩ := mem_erase.mp hn
  obtain ⟨hd, hbits⟩ := mem_filter.mp hG
  obtain ⟨hm, pos, len⟩ := mem_filter.mp hd
  refine ⟨by omega, mem_range.mp hm, by omega, ?_⟩
  intro onBit j hj
  refine Or.inl (Or.inr ?_)
  refine ⟨j, by omega, by omega, ?_⟩
  by_cases z : j = 0
  · subst j
    simpa [bitLength] using Nat.testBit_log2 (hg n pos).1.1.ne'
  · rw [len, show 2*r+1-1-j = 2*r-(j-1+1) by omega]
    exact hbits (j-1) (by omega)

end OMA.R_oeis_a396607_R2_H2_R1
