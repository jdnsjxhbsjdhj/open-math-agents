import OMAReductions.R_oeis_a261725_R2

-- Reduction oeis-a261725.R2.H2.R2 of step oeis-a261725.R2.H2
-- Credit: @Valdemar1703
-- Source: https://oeis.org/A261725

/-!
# Repeated upward moves and independent digit tests

The target from @a458312 asks for enough successful terminal offsets
in finite decimal boxes. As in that work it suffices to find one width
for each target that works for every start.

H1 asks for exponential growth from arbitrary starts. A proof by weighted
counting is available in the accompanying research note. H2 is a separate
combinatorial estimate with no walks. It asks for a linear number of
independent threshold tests in a large collection of decimal words.

We show why we can ask for all these patterns on the sources of a SINGLE
upward move, with a fixed suffix occupying a positive fraction of the
digits. Split after b low digits. There are at most 10^b visits per high
row. The high digit sum bounds the number of row changes by twice the
number of high rises plus 9d. Group the rises by their height and suffix.
Even after these two losses there is still an exponentially large class.

H3 is the open structural question. If a number m stays missing, can the
sources in one such class still realize every pattern on a positive
fraction of the digits? The test can use arbitrarily sparse widths. The
restriction to actual rises matters. In particular every cheaper low move
from any one of these sources must lead to a vertex visited earlier.
There is no assertion that growth of the total length alone gives coverage.
-/

namespace OMA.R_oeis_a261725_R2_H2_R2

open OMA.S_oeis_a261725 Finset
open scoped Classical

/-- Uniform growth in a box of d digits. -/
def H1 : Prop :=
  let scan := fun (B : ℕ) (u : ℕ → ℕ) (L : ℕ) =>
    (∀ i ≤ L, u i < B) ∧
    (∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) ∧
    (∀ i < L, Adj (u i) (u (i+1))) ∧
    ∀ i ≤ L, ∀ y < B, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
      i < L ∧ u (i+1) ≤ y
  ∀ d u L, scan (10^d) u L → 2^d ≤ (L+1)^10395

/-- A quantitative binary projection theorem for arbitrary sets of decimal
words. A single digit threshold works on all selected coordinates. -/
def H2 : Prop :=
  ∀ A M : ℕ, ∃ C D : ℕ, 0 < C ∧ ∀ d ≥ D, ∀ V : Finset ℕ,
    (∀ x ∈ V, x < 10^d) → 2^d ≤ (M * (d+1) * (V.card+1))^A →
    ∃ q ∈ Icc 1 9, ∃ I ⊆ range d, d ≤ C * I.card ∧
      ∀ J ⊆ I, ∃ x ∈ V, ∀ i ∈ I, (q ≤ x / 10^i % 10 ↔ i ∈ J)

/-- A missing m constrains the projections of sources of equal upward
moves sharing all of the low b digits. The test only needs arbitrarily
large widths, which can depend on the target and the density. -/
def H3 : Prop :=
  let scan := fun (B : ℕ) (u : ℕ → ℕ) (L : ℕ) =>
    (∀ i ≤ L, u i < B) ∧
    (∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) ∧
    (∀ i < L, Adj (u i) (u (i+1))) ∧
    ∀ i ≤ L, ∀ y < B, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
      i < L ∧ u (i+1) ≤ y
  ∀ m C D : ℕ, 0 < C → ∃ d ≥ D,
    let b := d / 200000
    ∀ u L, scan (10^d) u L → (∀ n ≤ L, u n ≠ m) →
      ∀ h ∈ Ico b d, ∀ r < 10^b, ∀ q ∈ Icc 1 9,
      ∀ I ⊆ range d, d ≤ C * I.card →
        ∃ J ⊆ I, ∀ n < L, u (n+1) = u n + 10^h → u n % 10^b = r →
          ¬ ∀ i ∈ I, (q ≤ u n / 10^i % 10 ↔ i ∈ J)

variable {x y i j s r d L b n m : ℕ} {u : ℕ → ℕ}

/- The lower-digit identity is from @a458312's proof of R2.H1. -/
lemma same_digit {j k : ℕ} (hj : j < k) (x : ℕ) :
    (10^k+x) / 10^j % 10 = x / 10^j % 10 := by
  obtain ⟨r, hr⟩ := pow_dvd_pow (10:ℕ) (show j+1 ≤ k by omega)
  rw [hr,pow_succ,mul_assoc,add_comm, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

lemma higher_same (h : x / 10^i % 10 ≠ 9) (hj : i < j) :
    (x+10^i) / 10^j = x / 10^j := by
  obtain ⟨r, hr⟩ := pow_dvd_pow (10:ℕ) (show i + 1 ≤ j by omega)
  rw [hr, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x,
    pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x, Nat.add_div_right _ (by positivity)]
  have he : (x/10^i+1)/10 = x/10^i/10 := by omega
  rw [he]

lemma rise_mass (h : y = x + 10^i) (ha : x / 10^i % 10 ≠ 9)
    (hy : y < 10^d) (b : ℕ) :
    (∑ j ∈ Ico b d, y / 10^j % 10) =
    (∑ j ∈ Ico b d, x / 10^j % 10) + if b ≤ i then 1 else 0 := by
  have hi : i < d := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 10) h'
    omega
  subst y
  calc
    _ = ∑ j ∈ Ico b d, (x / 10^j % 10 + if i = j then 1 else 0) := by
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with hj|rfl|hj
      · rw [if_neg hj.ne', add_zero, add_comm x, same_digit hj]
      · rw [if_pos rfl, Nat.add_div_right _ (by positivity)]
        omega
      rw [if_neg hj.ne, add_zero, higher_same ha hj]
    _ = _ := by simp [sum_add_distrib,hi]

lemma change_charge (ha : Adj x y) (hx : x < 10^d) (hy : y < 10^d) (b : ℕ) :
    (if x / 10^b ≠ y / 10^b then 1 else 0) + (∑ j ∈ Ico b d, y / 10^j % 10) ≤
    2 * (if x + 10^b ≤ y then 1 else 0) + (∑ j ∈ Ico b d, x / 10^j % 10) := by
  rcases ha with ⟨i,⟨he,h⟩|⟨he,h⟩⟩
  · rw [rise_mass he h hy]
    by_cases hi : b ≤ i
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 10) hi
      split_ifs <;> omega
    have hh := higher_same h (lt_of_not_ge hi)
    rw [← he] at hh
    split_ifs <;> omega
  rw [rise_mass he h hx]
  by_cases hi : b ≤ i
  · split_ifs <;> omega
  have hh := higher_same h (lt_of_not_ge hi)
  rw [← he] at hh
  split_ifs <;> omega

lemma changes_le (hb : ∀ i ≤ L, u i < 10^d)
    (ha : ∀ i < L, Adj (u i) (u (i+1))) (b : ℕ) :
    ((range L).filter (fun i => u i / 10^b ≠ u (i+1) / 10^b)).card ≤
    2 * ((range L).filter (fun i => u i + 10^b ≤ u (i+1))).card + 9 * d := by
  let v := fun i => ∑ j ∈ Ico b d, u i / 10^j % 10
  have hc := sum_le_sum (s := range L) fun i hi =>
    change_charge (ha i (mem_range.mp hi)) (hb i (mem_range.mp hi).le)
      (hb (i+1) (mem_range.mp hi)) b
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_boole] at hc
  have hv : v 0 ≤ 9 * d := by
    refine le_trans (sum_le_sum (s := Ico b d) (g := fun _ => 9) (fun _ _ => by omega)) ?_
    rw [sum_const_nat (fun _ _ => rfl), Nat.card_Ico]
    omega
  have he : (∑ i ∈ range L, v (i+1)) + v 0 = ∑ i ∈ range L, v i + v L := by
    rw [← sum_range_succ', ← sum_range_succ]
  unfold v at *
  simp only [Nat.cast_id] at hc
  omega

/-- A visit is identified by its high row and its low suffix. -/
lemma visits_le (hi : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) (b : ℕ) :
    L+1 ≤ (((range L).filter (fun i => u i / 10^b ≠ u (i+1) / 10^b)).card + 1) * 10^b := by
  let v := fun i => u i / 10^b
  let W := (range L).filter (fun i => v i ≠ v (i+1))
  let V := insert (v 0) (W.image fun i => v (i+1))
  have hv : ∀ n ≤ L, v n ∈ V := by
    intro n hn
    induction n with
    | zero => exact mem_insert_self ..
    | succ n ih =>
      by_cases h : v n = v (n+1)
      · rw [← h]
        exact ih (by omega)
      exact mem_insert_of_mem (mem_image.mpr
        ⟨n,mem_filter.mpr ⟨mem_range.mpr hn,h⟩,rfl⟩)
  let f := fun i => (v i, u i % 10^b)
  have hf : Set.MapsTo f (range (L+1)) (↑(V ×ˢ range (10^b)) : Set (ℕ × ℕ)) := by
    intro n hn
    exact mem_product.mpr ⟨hv _ (Nat.le_of_lt_succ (mem_range.mp hn)),
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  have hinj : Set.InjOn f (range (L+1)) := by
    intro i hi' j hj' h
    apply hi i (Nat.le_of_lt_succ (mem_range.mp hi')) j (Nat.le_of_lt_succ (mem_range.mp hj'))
    have e1 : u i / 10^b = u j / 10^b := congrArg Prod.fst h
    have e2 : u i % 10^b = u j % 10^b := congrArg Prod.snd h
    exact (Nat.div_add_mod (u i) (10^b)).symm.trans (by
      rw [e1,e2,Nat.div_add_mod])
  have hc := card_le_card_of_injOn f hf hinj
  rw [card_range,card_product,card_range] at hc
  exact hc.trans (Nat.mul_le_mul_right _ ((card_insert_le ..).trans
    (Nat.add_le_add_right card_image_le 1)))

lemma many_rises (hb : ∀ i ≤ L, u i < 10^d) (ha : ∀ i < L, Adj (u i) (u (i+1)))
    (hi : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) (b : ℕ) :
    L+1 ≤ (2 * ((range L).filter (fun i => u i + 10^b ≤ u (i+1))).card + 9 * d + 1) * 10^b :=
  (visits_le hi b).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (changes_le hb ha b) 1))

lemma select_class (hb : ∀ i ≤ L, u i < 10^d) (ha : ∀ i < L, Adj (u i) (u (i+1)))
    (hi : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) (hd : b < d) :
    ∃ h ∈ Ico b d, ∃ r < 10^b, ∃ V : Finset ℕ,
      (∀ x ∈ V, x < 10^d) ∧
      (∀ x ∈ V, ∃ n < L, u (n+1) = u n + 10^h ∧ u n % 10^b = r ∧ u n = x) ∧
      L+1 ≤ 11 * (d+1) * (V.card+1) * (10^b)^2 := by
  let S := (range L).filter (fun i => u i + 10^b ≤ u (i+1))
  have hx : ∀ n ∈ S, ∃ h ∈ Ico b d, u (n+1) = u n + 10^h := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    have hn' := mem_range.mp h1
    have hn'' := hb (n+1) hn'
    rcases ha n hn' with ⟨j,⟨he,_⟩|⟨he,_⟩⟩
    · refine ⟨j,mem_Ico.mpr ⟨?_,?_⟩,he⟩
      · by_contra! h
        have := Nat.pow_lt_pow_right (by decide : 1 < 10) h
        omega
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 10) h
      omega
    have : (0:ℕ) < 10^j := by positivity
    have := Nat.le_trans (Nat.le_add_right _ (10^b)) h2
    omega
  choose! p hp hp' using hx
  let f := fun n => (p n,u n % 10^b)
  let T := Ico b d ×ˢ range (10^b)
  let U := fun t => S.filter fun n => f n = t
  have hf : Set.MapsTo f S (↑T : Set (ℕ × ℕ)) :=
    fun n hn => mem_product.mpr ⟨hp n hn, mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  have htt : T.Nonempty := ⟨(b,0),mem_product.mpr
    ⟨mem_Ico.mpr ⟨le_rfl,hd⟩, mem_range.mpr (by positivity)⟩⟩
  obtain ⟨⟨h,r⟩,hm,hmax⟩ := T.exists_max_image (fun t => (U t).card) htt
  let W := U (h,r)
  let V := W.image u
  have hw : ∀ n ∈ W, n < L := fun n hn => mem_range.mp
    (mem_filter.mp (mem_filter.mp hn).1).1
  have hv : V.card = W.card := card_image_of_injOn
    (show Set.InjOn u W from fun i h1 j h2 => hi i (hw i h1).le j (hw j h2).le)
  have hs : S.card ≤ d * 10^b * V.card := by
    rw [hv,card_eq_sum_card_fiberwise hf]
    have hle : T.card ≤ d * 10^b := by
      unfold T
      rw [card_product,Nat.card_Ico,card_range]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
    exact (sum_le_sum hmax).trans ((sum_const_nat (fun _ _ => rfl)).le.trans
      (Nat.mul_le_mul_right _ hle))
  refine ⟨h,(mem_product.mp hm).1,r,mem_range.mp (mem_product.mp hm).2,V,?_,?_,?_⟩
  · intro x hx'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx'
    exact hb n (hw n hn).le
  · intro x hx'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx'
    obtain ⟨hn',ht⟩ := mem_filter.mp hn
    have e : p n = h := congrArg Prod.fst ht
    exact ⟨n,hw _ hn, e ▸ hp' n hn', congrArg Prod.snd ht,rfl⟩
  refine (many_rises hb ha hi b).trans ?_
  have h1 : 1 ≤ (10:ℕ)^b := Nat.one_le_pow _ _ (by decide)
  have h3 := Nat.mul_le_mul_left (9*d+1) h1
  calc
    _ ≤ (2 * (d * 10^b * V.card) + (9*d+1)*10^b) * 10^b := by
      apply Nat.mul_le_mul_right
      change 2 * S.card + 9*d + 1 ≤ _
      omega
    _ ≤ _ := by
      rw [sq]
      ring_nf
      omega

lemma remove_low {A N Q : ℕ} (h : 2^d ≤ N^A)
    (hu : N ≤ Q * (10^b)^2) (hb : 16*b*A ≤ d) : 2^d ≤ Q^(2*A) := by
  have hc : (10^b)^2 ≤ (2:ℕ)^(8*b) := by
    calc
      _ = ((10:ℕ)^2)^b := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ ((2:ℕ)^8)^b := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul _ _ _).symm
  have hh : 2^d ≤ Q^A * (2:ℕ)^(8*b*A) := by
    rw [pow_mul _ (8*b), ← mul_pow]
    exact h.trans (Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_left _ hc)) _)
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 2^d by positivity)
  calc
    _ = (2^d)^2 := (sq ..).symm
    _ ≤ (Q^A * 2^(8*b*A))^2 := Nat.pow_le_pow_left hh _
    _ = Q^(2*A) * 2^(16*b*A) := by
      rw [mul_pow,← pow_mul,← pow_mul,show A*2 = 2*A by ring,
        show 8*b*A*2 = 16*b*A by ring]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)

/-- For each m we obtain one width in which even arbitrary starts work. -/
theorem common_box (growth : H1) (patterns : H2) (miss : H3) (m : ℕ) :
  let scan := fun (B : ℕ) (u : ℕ → ℕ) (L : ℕ) =>
    (∀ i ≤ L, u i < B) ∧
    (∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) ∧
    (∀ i < L, Adj (u i) (u (i+1))) ∧
    ∀ i ≤ L, ∀ y < B, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
      i < L ∧ u (i+1) ≤ y
  ∃ d : ℕ, m < 10^d ∧ ∀ u L, scan (10^d) u L → ∃ n ≤ L, u n = m := by
  obtain ⟨C,D,hC,project⟩ := patterns (2*10395) 11
  obtain ⟨d,hd,barrier⟩ := miss m C (max D (m+1)) hC
  have hmd : m < d := le_trans (le_max_right ..) hd
  refine ⟨d,hmd.trans ((Nat.lt_two_pow_self (n := d)).trans_le
    (Nat.pow_le_pow_left (by decide) d)),?_⟩
  intro u L hu
  by_contra! h
  let b := d / 200000
  have hb : b < d := by unfold b; omega
  obtain ⟨a,ha,r,hr,V,hv,hv',hcost⟩ := select_class hu.1 hu.2.2.1 hu.2.1 hb
  have hs : 16*b*10395 ≤ d := by unfold b; omega
  have hg := remove_low (growth d u L hu) hcost hs
  obtain ⟨q,hq,I,hI,hsize,all⟩ := project d (le_trans (le_max_left ..) hd) V hv hg
  obtain ⟨J,hJ,hno⟩ := barrier u L hu h a ha r hr q hq I hI hsize
  obtain ⟨x,hx,matchJ⟩ := all J hJ
  obtain ⟨n,hn,step,res,rfl⟩ := hv' x hx
  exact hno n hn step res matchJ

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261725_R2.H2 := by
  intro growth patterns miss m
  obtain ⟨d,hd,univ⟩ := common_box growth patterns miss m
  refine ⟨d,Ico d (d + 10^d + 1),hd,?_,?_⟩
  · intro f L _ _
    rw [Nat.card_Ico]
    omega
  intro k hk
  exact ⟨(mem_Ico.mp hk).1,fun _ _ _ _ u L hu _ => univ u L hu⟩

end OMA.R_oeis_a261725_R2_H2_R2
