import OMAReductions.R_Erdos13_erdos_13_variants_general_R1

/-!
# Popular differences forced by slow growth modulo early elements

Take the first 3q elements, with q about m/(16r). Sparsity at the top
keeps these elements well below rm. If a is one of them, the later
elements must lose at least q values upon reduction modulo a, unless
a is the last multiple in A of some bounded divisor. Indeed, otherwise
a step of the iterated sumset has a large stabilizer by Kneser's bound,
and a later multiple of its index supplies the forbidden sum.

Discard the last multiples and elements below q. For each remaining a,
the lost values give pairs with difference ka and bounded k. Two
pigeonhole arguments give a single k working for many a.
-/

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R2

open Finset
open scoped Pointwise

/-- Cyclic two-set Kneser inequality in threshold form. If the deficit
exceeds q, the stabilizer has order greater than q. Its index d divides
the modulus, and the sumset is invariant under subtraction of multiples of d. -/
def H1 : Prop :=
  ∀ (a q : ℕ), 0 < a → ∀ X Y : Finset (ZMod a), X.Nonempty → Y.Nonempty →
    (X + Y).card + q < X.card + Y.card →
    ∃ d : ℕ, 0 < d ∧ d ∣ a ∧ d * q < a ∧
      ∀ z ∈ X + Y, ∀ k : ℕ, z - ↑(d * k) ∈ X + Y

/-- The case of many popular differences with a common bounded multiplier.
Both the number of divisors and the number of pairs per divisor must
grow linearly in m for fixed r. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r + 1) * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card) →
    2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m →
    let q := m / (16 * r)
    let D := 32 * r * (r + 1)
    ∀ k ∈ Icc 1 D, ∀ P : Finset ℕ, P ⊆ A → q / D ≤ P.card →
    (∀ a ∈ P, q ≤ a ∧ 2 * a < (r + 1) * m ∧
      q / D ≤ (A.filter fun x => a < x ∧ x + a * k ∈ A).card) →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

/-- A period at any stage also acts on the final sumset. -/
lemma growth (kn : H1) {a q D r : ℕ} (ha : 0 < a) (cap : a ≤ D * q)
    (S : Finset (ZMod a)) (hs : S.Nonempty)
    (covered : ∀ d : ℕ, 0 < d → d ∣ a → d ≤ D → ∃ u : ℕ, ↑(d * u) ∈ S)
    (miss : (0 : ZMod a) ∉ r • S) :
    r * S.card ≤ a + r * q := by
  have step (n : ℕ) (hn : n + 1 ≤ r) :
      (n • S).card + S.card ≤ ((n + 1) • S).card + q := by
    rw [succ_nsmul]
    by_contra! h
    obtain ⟨x, hx⟩ := hs
    obtain ⟨d, hd, hda, hdq, period⟩ :=
      kn a q ha (n • S) S ⟨n • x, nsmul_mem_nsmul hx⟩ ⟨x, hx⟩ h
    have small : d ≤ D := by
      by_contra! big
      exact (not_le_of_gt hdq) (cap.trans (Nat.mul_le_mul_right q big.le))
    obtain ⟨u, hu⟩ := covered d hd hda small
    let y : ZMod a := ↑(d * u)
    have hy : y ∈ S := hu
    have first : (n + 1) • y ∈ n • S + S := by
      rw [← succ_nsmul]
      exact nsmul_mem_nsmul hy
    have shift := period _ first (r * u)
    have last : (r - (n + 1)) • y ∈ (r - (n + 1)) • S := nsmul_mem_nsmul hy
    have sum := add_mem_add shift last
    rw [← succ_nsmul, ← add_nsmul, Nat.add_sub_of_le hn] at sum
    rw [sub_add_eq_add_sub, ← add_nsmul, Nat.add_sub_of_le hn] at sum
    have eq : r • y = (↑(d * (r * u)) : ZMod a) := by
      simp only [y, nsmul_eq_mul, Nat.cast_mul]
      ring
    rw [eq, sub_self] at sum
    exact miss sum
  have bound (n : ℕ) (hn : n ≤ r) : n * S.card ≤ (n • S).card + n * q := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := ih (by omega)
      have g := step n hn
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
  let _ : NeZero a := ⟨ha.ne'⟩
  have h : (r • S).card ≤ a := by simpa [ZMod.card] using card_le_univ (r • S)
  exact (bound r le_rfl).trans (Nat.add_le_add_right h _)

/-- Extract a forbidden sum in the original integers from a modular one. -/
lemma lift_sum {a r : ℕ} {A : Finset ℕ} (ha : a ∈ A)
    (hz : (0 : ZMod a) ∈ r • ((A.filter fun x => a < x).image
      (fun x : ℕ => (x : ZMod a)))) :
    ∃ c ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ c < b i) ∧ c ∣ ∑ i, b i := by
  obtain ⟨f, hf⟩ := mem_nsmul.mp hz
  have get (i : Fin r) : ∃ x ∈ A.filter (fun x => a < x), (x : ZMod a) = (f i).val :=
    mem_image.mp (f i).property
  choose b hb he using get
  refine ⟨a, ha, b, fun i => mem_filter.mp (hb i), ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simpa only [List.sum_ofFn, he] using hf

/-- Count each non-maximal element in a residue class once, then group
the resulting pairs by their positive difference divided by a. -/
lemma popular {a q D N : ℕ} (A : Finset ℕ) (sub : A ⊆ Icc 1 N)
    (ha : 0 < a) (cap : N ≤ D * a) (hq : D ≤ q) (hd : 0 < D)
    (loss : ((A.filter fun x => a < x).image (fun x : ℕ => (x : ZMod a))).card + q ≤
      (A.filter fun x => a < x).card) :
    2 * a < N ∧ ∃ k ∈ Icc 1 D, q / D ≤ (A.filter fun x => a < x ∧ x + a * k ∈ A).card := by
  classical
  let B := A.filter fun x => a < x
  let f := fun x : ℕ => (x : ZMod a)
  let C := B.filter fun x => ∃ y ∈ B, x < y ∧ f x = f y
  have inj : Set.InjOn f ↑(B \ C) := by
    intro x hx y hy he
    obtain ⟨hxB, hxC⟩ := mem_sdiff.mp hx
    obtain ⟨hyB, hyC⟩ := mem_sdiff.mp hy
    rcases lt_trichotomy x y with h | h | h
    · exact (hxC (mem_filter.mpr ⟨hxB, y, hyB, h, he⟩)).elim
    · exact h
    · exact (hyC (mem_filter.mpr ⟨hyB, x, hxB, h, he.symm⟩)).elim
  have hc : q ≤ C.card := by
    have hi : (B \ C).card ≤ (B.image f).card := by
      rw [← card_image_of_injOn inj]
      exact card_le_card (image_mono f sdiff_subset)
    rw [card_sdiff_of_subset (show C ⊆ B from filter_subset _ _)] at hi
    change (B.image f).card + q ≤ B.card at loss
    omega
  have pairs (x : ℕ) (hx : x ∈ C) : ∃ k ∈ Icc 1 D, a < x ∧ x + a * k ∈ A := by
    obtain ⟨hxB, y, hyB, hxy, he⟩ := mem_filter.mp hx
    have hy := (mem_filter.mp hyB).1
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hxy.le).mp
      ((ZMod.natCast_eq_natCast_iff x y a).mp he)
    have top := (mem_Icc.mp (sub hy)).2
    have lo : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hk; omega)
    have hi : k ≤ D := by
      apply Nat.le_of_mul_le_mul_left _ ha
      rw [← hk, mul_comm a D]
      omega
    exact ⟨k, mem_Icc.mpr ⟨lo, hi⟩, (mem_filter.mp hxB).2, by rwa [show x + a * k = y by omega]⟩
  choose! g hg hp using pairs
  obtain ⟨k, hk, count⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hg
    (nonempty_Icc.mpr hd) (n := q / D) (by
      rw [Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
      exact (Nat.div_mul_le_self q D).trans hc)
  have enough : q / D ≤ (A.filter fun x => a < x ∧ x + a * k ∈ A).card := by
    apply count.trans
    apply card_le_card
    intro x hx
    obtain ⟨hxc, rfl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hxc).1).1, hp x hxc⟩
  refine ⟨?_, k, hk, enough⟩
  obtain ⟨x, hx⟩ := card_pos.mp ((Nat.div_pos hq hd).trans_le enough)
  obtain ⟨_, hax, hsum⟩ := mem_filter.mp hx
  have top := (mem_Icc.mp (sub hsum)).2
  have := Nat.mul_le_mul_left a (mem_Icc.mp hk).1
  omega

/-- The first n elements all have at least |A| - n larger elements. -/
lemma early (n : ℕ) (A : Finset ℕ) (size : n ≤ A.card) :
    ∃ P ⊆ A, P.card = n ∧ ∀ a ∈ P, A.card ≤ (A.filter fun x => a < x).card + n := by
  induction n generalizing A with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ n ih =>
    have hA : A.Nonempty := card_pos.mp (by omega)
    let a := A.min' hA
    have ha : a ∈ A := min'_mem A hA
    have he := card_erase_add_one ha
    obtain ⟨P, hP, hc, tail⟩ := ih (A.erase a) (by omega)
    have hn : a ∉ P := fun h => notMem_erase _ _ (hP h)
    refine ⟨insert a P, insert_subset ha (hP.trans (erase_subset _ _)), by
      rw [card_insert_of_notMem hn, hc], ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hp
    · have sub : A.erase a ⊆ A.filter (fun y => a < y) := by
        intro y hy
        obtain ⟨hneq, hy'⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨hy', lt_of_le_of_ne (min'_le A y hy') (Ne.symm hneq)⟩
      have := card_le_card sub
      omega
    · have h := tail x hp
      have := card_le_card (filter_subset_filter (fun y => x < y) (erase_subset a A))
      omega

/-- A bounded divisor can have only one last multiple in A. -/
lemma discard (A P : Finset ℕ) (sub : P ⊆ A) {D q : ℕ} (hD : D ≤ q)
    (hp : P.card = 3 * q) :
    ∃ Q ⊆ P, q ≤ Q.card ∧ ∀ a ∈ Q, q ≤ a ∧
      ∀ d : ℕ, 0 < d → d ∣ a → d ≤ D → ∃ b ∈ A, a < b ∧ d ∣ b := by
  classical
  let M := fun d : ℕ => A.filter fun x => d ∣ x
  let last := fun d : ℕ => if h : (M d).Nonempty then (M d).max' h else 0
  let E := range q ∪ (Icc 1 D).image last
  have he : E.card ≤ q + D := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp
  refine ⟨P \ E, sdiff_subset, by have := le_card_sdiff E P; omega, ?_⟩
  intro a ha
  obtain ⟨hap, han⟩ := mem_sdiff.mp ha
  refine ⟨le_of_not_gt (fun h => han (mem_union_left _ (mem_range.mpr h))), ?_⟩
  intro d hd hda hle
  have hm : a ∈ M d := mem_filter.mpr ⟨sub hap, hda⟩
  have hne : (M d).Nonempty := ⟨a, hm⟩
  have hl : last d = (M d).max' hne := dif_pos hne
  have hlm : last d ∈ M d := hl.symm ▸ max'_mem (M d) hne
  have hlt : a < last d := by
    apply lt_of_le_of_ne (by rw [hl]; exact le_max' _ _ hm)
    intro h
    exact han (mem_union_right _ (mem_image.mpr ⟨d, mem_Icc.mpr ⟨hd, hle⟩, h.symm⟩))
  exact ⟨last d, (mem_filter.mp hlm).1, hlt, (mem_filter.mp hlm).2⟩

/-- The half-full terminal block gives a linear margin in the comparison
of the modulus with r times the size of the suffix. -/
lemma margin {r m q a s : ℕ} (hr : 2 ≤ r) (hq : 16 * r * q ≤ m)
    (A : Finset ℕ) (sub : A ⊆ Icc 1 ((r + 1) * m))
    (sparse : 2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m)
    (many : m < (A.filter fun x => a < x).card + 3 * q)
    (bound : r * s ≤ a + r * q) :
    s + q ≤ (A.filter fun x => a < x).card := by
  let B := A.filter fun x => a < x
  change m < B.card + 3 * q at many
  have cover : B ⊆ Ioc a (r * m) ∪ (Ioc (r * m) ((r + 1) * m) ∩ A) := by
    intro x hx
    obtain ⟨hxA, hax⟩ := mem_filter.mp hx
    rcases le_or_gt x (r * m) with h | h
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hax, h⟩)
    · exact mem_union_right _ (mem_inter.mpr
        ⟨mem_Ioc.mpr ⟨h, (mem_Icc.mp (sub hxA)).2⟩, hxA⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [Nat.card_Ioc] at count
  rw [mul_assoc] at hq
  have hqr := Nat.mul_le_mul_right q hr
  have hm := Nat.mul_le_mul_left r many.le
  rw [mul_add, mul_left_comm r 3] at hm
  change s + q ≤ B.card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
  rw [mul_add]
  omega

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R1.H1 := by
  classical
  intro kn structured r hr
  obtain ⟨K, solve⟩ := structured r hr
  let D := 32 * r * (r + 1)
  have hd : 0 < D := by dsimp [D]; positivity
  have h16 : 0 < 16 * r := by omega
  refine ⟨K + (r + 1) * (16 * r * D), ?_⟩
  intro m A sub large record sparse
  let q := m / (16 * r)
  have hD : D ≤ q := by
    have card := card_le_card sub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at card
    apply (Nat.le_div_iff_mul_le h16).mpr
    rw [mul_comm]
    exact Nat.le_of_mul_le_mul_left (by omega : (r + 1) * (16 * r * D) ≤ (r + 1) * m)
      (by omega)
  have hq : 16 * r * q ≤ m := Nat.mul_div_le m (16 * r)
  have cap : (r + 1) * m ≤ D * q := by
    have h : m < (q + 1) * (16 * r) := Nat.lt_div_mul_add h16 |>.trans_le (by
      rw [Nat.add_mul, one_mul])
    calc
      _ ≤ (r + 1) * ((2 * q) * (16 * r)) := Nat.mul_le_mul_left _ <|
        h.le.trans (Nat.mul_le_mul_right _ (by omega))
      _ = D * q := by dsimp [D]; ring
  have enough : 3 * q ≤ A.card := by
    have := Nat.mul_le_mul_right q (show 3 ≤ 16 * r by omega)
    omega
  obtain ⟨P, hp, hpc, tail⟩ := early (3 * q) A enough
  obtain ⟨Q, hQ, hQc, good⟩ := discard A P hp hD hpc
  by_contra free
  have rich (a : ℕ) (ha : a ∈ Q) :
      2 * a < (r + 1) * m ∧ ∃ k ∈ Icc 1 D,
        q / D ≤ (A.filter fun x => a < x ∧ x + a * k ∈ A).card := by
    have haP := hQ ha
    have haA := hp haP
    have pos := (mem_Icc.mp (sub haA)).1
    have up := (mem_Icc.mp (sub haA)).2
    obtain ⟨low, later⟩ := good a ha
    have many : m < (A.filter fun x => a < x).card + 3 * q :=
      lt_of_lt_of_le (by omega) (tail a haP)
    apply popular A sub pos (cap.trans (Nat.mul_le_mul_left D low)) hD hd
    apply margin hr hq A sub sparse many
    apply growth kn pos (up.trans cap)
    · obtain ⟨b, hb, hab, _⟩ := later 1 (by omega) (one_dvd a) hd
      exact ⟨↑b, mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hab⟩, rfl⟩⟩
    · intro d hd' hda hle
      obtain ⟨b, hb, hab, u, hu⟩ := later d hd' hda hle
      exact ⟨u, mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hab⟩, congrArg Nat.cast hu⟩⟩
    · exact fun hz => free (lift_sum haA hz)
  choose! f hf hfcard using fun a ha => (rich a ha).2
  obtain ⟨k, hk, cnt⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hf
    (nonempty_Icc.mpr hd) (n := q / D) (by
      rw [Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
      exact (Nat.div_mul_le_self q D).trans hQc)
  apply free
  refine solve m A sub (by omega) record sparse k hk (Q.filter fun a => f a = k)
    ((filter_subset _ _).trans (hQ.trans hp)) cnt ?_
  intro a ha
  obtain ⟨haQ, he⟩ := mem_filter.mp ha
  exact ⟨(good a haQ).1, (rich a haQ).1, he ▸ hfcard a haQ⟩

end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R2
