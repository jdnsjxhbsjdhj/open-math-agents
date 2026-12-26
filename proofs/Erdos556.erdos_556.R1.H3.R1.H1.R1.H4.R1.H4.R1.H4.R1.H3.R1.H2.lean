import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2` (`TradeoffAndZipperEngines`)

Self-contained Lean 4 formalization of:
1. **Cyclic Gap-Partition Sumset Theorem** (`alphaIv` gap-DP bound on `ZMod L`).
2. **Theorem H3-4 Divisor-Kneser Window Cap** (`kappaWin m d wa wb` via DeVos's Kneser theorem + exact coset caps `maxDfreeQR` + window residue bound `missBound`).
3. **Unified Zipper-Hall & Dropped-Zipper-Hall Common-Neighbor Path Engine** (`zhCheckOk` via exact pair-sum floor, alternating zipper permutation, and Mathlib Hall's Marriage Theorem).
-/

namespace Erdos556EvenH3R1H2

open Finset
open scoped Pointwise Classical

/- ### Local Mirrors of Reduction Private Helpers (Definitionally Equal) -/

private def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)

private def alphaIv (u d : ℕ) : ℕ :=
  2 * (u / (d + 3)) + min 2 (u % (d + 3))

private def maxDfreeQR (L d q r : ℕ) : ℕ :=
  let h := L / q
  let cap_all := dCSharp (L - d) d
  if r = q then cap_all
  else
    let base0 :=
      if q = 2 then L / 4
      else if q % 2 = 1 then min r ((q - 1) / 2) * h
      else
        let v0 := min r (2 * (q / 4)) * h
        if q / 2 ≤ r then max v0 (L / 4 + min (r - q / 2) (q / 4) * h)
        else v0
    let base1 := if 2 ≤ q ∧ q ≤ d + 1 ∧ 2 ≤ h then min base0 (r * (h / 2)) else base0
    min cap_all base1

private def minRForQ (L d q w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    match (List.range q).find? (fun k => decide (w ≤ maxDfreeQR L d q (k + 1))) with
    | some k => k + 1
    | none => q

private def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

private def kappaWin (m d wa wb : ℕ) : ℕ :=
  if wa = 0 ∨ wb = 0 then 0
  else
    let L := m + d
    let divs := (List.range L).filterMap fun k =>
      let q := k + 1
      if L % q = 0 then some q else none
    divs.foldl (fun best q =>
      let h := L / q
      let ra := minRForQ L d q wa
      let rb := minRForQ L d q wb
      let c_min := min q (max ((wa + h - 1) / h) (max ((wb + h - 1) / h) (ra + rb - 1)))
      min best (c_min * h - missBound q c_min d)) (m - 3)

private def maxPairSumFloor (i j cap S_tot : ℕ) : ℕ :=
  if i = j then
    if i = 0 then 2 * cap else 2 * min cap (S_tot / i)
  else
    let lo := min i j
    let hi := max i j
    let v1 := min (2 * cap) ((2 * S_tot) / hi)
    let x2 := min cap (S_tot / lo)
    let y2 := min x2 ((S_tot - lo * x2) / (hi - lo))
    max v1 (x2 + y2)

private def bestPathMaxPairFloor (i1 i2 : ℕ) (rem : List ℕ) (cap S_tot : ℕ) : ℕ :=
  let hi_e := max i1 i2
  let lo_e := min i1 i2
  let zipA : List ℕ → Bool → List ℕ := fun l startLeft =>
    ((List.range l.length).foldl (fun (st : List ℕ × List ℕ × Bool) _ =>
      match st.1 with
      | [] => st
      | x :: xs =>
        if st.2.2 then (xs, x :: st.2.1, false)
        else
          match (x :: xs).reverse with
          | [] => st
          | y :: ys => (ys.reverse, y :: st.2.1, true)) (l, [], startLeft)).2.1.reverse
  let seqA := hi_e :: (zipA rem true ++ [lo_e])
  let seqB := hi_e :: (zipA rem false ++ [lo_e])
  let evalSeq : List ℕ → ℕ := fun s =>
    (s.zip s.tail).foldl (fun acc p => max acc (maxPairSumFloor p.1 p.2 cap S_tot)) 0
  min (evalSeq seqA) (evalSeq seqB)

private def zhCheckOk (a t y0 S_tot r_drop : ℕ) : Bool :=
  let ap := a - r_drop
  if ¬ (2 ≤ t ∧ t ≤ a ∧ 2 * t > a ∧ r_drop + 2 ≤ t ∧ ap + 1 ≤ y0) then false
  else if a = t then true
  else
    let q := a - t
    let cap := y0 - t
    let Aprime := (List.range ap).map (fun j => r_drop + 1 + j)
    let i1s := (List.range (a - t + 1)).map (fun j => t + j)
    let i2s := (List.range (a - (t - 1) + 1)).map (fun j => (t - 1) + j)
    i1s.all fun i1 =>
      i2s.all fun i2 =>
        if i1 = i2 then true
        else
          let avail := Aprime.filter (fun x => decide (x ≠ i1 ∧ x ≠ i2))
          (List.range (ap - 1)).all fun k =>
            let rem := avail.drop (avail.length - k)
            let w := bestPathMaxPairFloor i1 i2 rem cap S_tot
            decide (w + 2 + min (2 * q) (k + 1) ≤ y0)

/- ### Part 1: Cyclic Gap-Partition Sumset Theorem -/

private lemma card_forb_interval_le_alphaIv {d : ℕ} (hd : 1 ≤ d) (a u : ℕ)
    (P : Finset ℕ) (hsub : P ⊆ Finset.Ico a (a + u))
    (hforb : ∀ x ∈ P, ∀ y ∈ P, x < y → ¬ (2 ≤ y - x ∧ y - x ≤ d + 1)) :
    P.card ≤ alphaIv u d := by
  unfold alphaIv
  -- Any sub-interval of length `<= d + 3` contains at most `2` elements of `P`.
  have hblock : ∀ b len : ℕ, len ≤ d + 3 → (P ∩ Finset.Ico b (b + len)).card ≤ 2 := by
    intro b len hlen
    by_contra hgt
    let Q := P ∩ Finset.Ico b (b + len)
    have h3 : 3 ≤ Q.card := by dsimp only [Q]; omega
    have hQ1 : Q.Nonempty := Finset.card_pos.mp (by omega)
    let x1 := Q.min' hQ1
    have hx1Q : x1 ∈ Q := Finset.min'_mem Q hQ1
    let Q1 := Q.erase x1
    have hQ1c : Q1.card = Q.card - 1 := Finset.card_erase_of_mem hx1Q
    have hQ2 : Q1.Nonempty := Finset.card_pos.mp (by omega)
    let x2 := Q1.min' hQ2
    have hx2Q1 : x2 ∈ Q1 := Finset.min'_mem Q1 hQ2
    have hx2Q : x2 ∈ Q := Finset.mem_of_mem_erase hx2Q1
    have hx12 : x1 < x2 := lt_of_le_of_ne (Finset.min'_le Q x2 hx2Q) (Finset.ne_of_mem_erase hx2Q1).symm
    let Q2 := Q1.erase x2
    have hQ2c : Q2.card = Q1.card - 1 := Finset.card_erase_of_mem hx2Q1
    obtain ⟨x3, hx3Q2⟩ := Finset.card_pos.mp (by omega : 0 < Q2.card)
    have hx3Q1 : x3 ∈ Q1 := Finset.mem_of_mem_erase hx3Q2
    have hx3Q : x3 ∈ Q := Finset.mem_of_mem_erase hx3Q1
    have hx23 : x2 < x3 := lt_of_le_of_ne (Finset.min'_le Q1 x3 hx3Q1) (Finset.ne_of_mem_erase hx3Q2).symm
    have h1P := (Finset.mem_inter.mp hx1Q).1; have h1I := Finset.mem_Ico.mp (Finset.mem_inter.mp hx1Q).2
    have h2P := (Finset.mem_inter.mp hx2Q).1
    have h3P := (Finset.mem_inter.mp hx3Q).1; have h3I := Finset.mem_Ico.mp (Finset.mem_inter.mp hx3Q).2
    have hspan : x3 - x1 ≤ d + 2 := by omega
    by_cases h12_1 : x2 - x1 = 1
    · by_cases h23_1 : x3 - x2 = 1
      · exact hforb x1 h1P x3 h3P (by omega) ⟨by omega, by omega⟩
      · exact hforb x2 h2P x3 h3P hx23 ⟨by omega, by omega⟩
    · exact hforb x1 h1P x2 h2P hx12 ⟨by omega, by omega⟩
  set B := d + 3
  set q := u / B
  set r := u % B
  have hu_eq : u = q * B + r := (Nat.div_add_mod u B).symm.trans (by rw [Nat.mul_comm])
  have hpart : P ⊆ ((Finset.range q).biUnion fun j => P ∩ Finset.Ico (a + j * B) (a + j * B + B)) ∪
      (P ∩ Finset.Ico (a + q * B) (a + q * B + r)) := by
    intro x hx
    have hxI := Finset.mem_Ico.mp (hsub hx)
    by_cases hlt : x < a + q * B
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(x - a) / B, Finset.mem_range.mpr ?_,
        Finset.mem_inter.mpr ⟨hx, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩⟩)
      · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr (by omega)
      · have := Nat.div_mul_le_self (x - a) B; omega
      · have hdm := Nat.div_add_mod (x - a) B
        have hrm := Nat.mod_lt (x - a) (by omega : 0 < B)
        rw [Nat.mul_comm] at hdm; omega
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩)
  have h1 := Finset.card_le_card hpart
  have h2 := Finset.card_union_le ((Finset.range q).biUnion fun j => P ∩ Finset.Ico (a + j * B) (a + j * B + B))
    (P ∩ Finset.Ico (a + q * B) (a + q * B + r))
  have h3 : ((Finset.range q).biUnion fun j => P ∩ Finset.Ico (a + j * B) (a + j * B + B)).card ≤
      ∑ j ∈ Finset.range q, (P ∩ Finset.Ico (a + j * B) (a + j * B + B)).card := Finset.card_biUnion_le
  have h4 : ∑ j ∈ Finset.range q, (P ∩ Finset.Ico (a + j * B) (a + j * B + B)).card ≤ 2 * q := by
    calc _ ≤ ∑ _j ∈ Finset.range q, 2 := Finset.sum_le_sum fun j _ => hblock (a + j * B) B le_rfl
      _ = q * 2 := by simp
      _ = 2 * q := Nat.mul_comm q 2
  have h5 : (P ∩ Finset.Ico (a + q * B) (a + q * B + r)).card ≤ min 2 r := by
    refine le_min (hblock (a + q * B) r (by have := Nat.mod_lt u (by omega : 0 < B); omega)) ?_
    calc _ ≤ (Finset.Ico (a + q * B) (a + q * B + r)).card := Finset.card_le_card Finset.inter_subset_right
      _ = r := by rw [Nat.card_Ico]; omega
  omega

private theorem engine_gap_partition :
    ∀ (L d k : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d → 1 ≤ k → k < L →
      ∀ (S T : Finset (ZMod L)), S.Nonempty →
        (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
        (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ (S ×ˢ T).image (fun p => p.1 - p.2)) →
        ∃ gaps : List ℕ,
          gaps.length = S.card ∧
          gaps.sum = L ∧
          (∀ g ∈ gaps, g = 1 ∨ d + 2 ≤ g) ∧
          (∀ i : Fin gaps.length,
            gaps[i.val] = 1 → gaps[(i.val + 1) % gaps.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ≠ 1) ∧
          T.card ≤ (gaps.map fun g => alphaIv (g - k) d).sum := by
  intro L d k _ hL hd hk hkL S T hSne hSforb hTforb ⟨a, ha⟩
  obtain ⟨s0, hs0⟩ := hSne
  -- Automatic bound `d + 2 <= L` (otherwise `t = L ∈ [2, d + 1]` violates `hSforb s0`).
  have hdL : d + 2 ≤ L := by
    by_contra hlt
    have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
    exact hSforb s0 hs0 L (by omega) (by omega) (by rw [hL0, add_zero]; exact hs0)
  -- Shift `S` by `-s0` (so `0 ∈ S1`) and `T` by `a - s0`.
  let S1 : Finset (ZMod L) := S.image (fun x => x - s0)
  let T1 : Finset (ZMod L) := T.image (fun y => y + a - s0)
  have hS1_card : S1.card = S.card := Finset.card_image_of_injective S (sub_left_injective)
  have hT1_card : T1.card = T.card := Finset.card_image_of_injective T (fun y1 y2 h => by linear_combination h)
  have h0S1 : (0 : ZMod L) ∈ S1 := Finset.mem_image.mpr ⟨s0, hs0, sub_self s0⟩
  have hS1_forb : ∀ x ∈ S1, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S1 := by
    intro x hx t ht1 ht2 hxt
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hxt
    have hvu : u + (t : ZMod L) = v := by linear_combination -hveq
    exact hSforb u hu t ht1 ht2 (hvu ▸ hv)
  have hT1_forb : ∀ y ∈ T1, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T1 := by
    intro y hy t ht1 ht2 hyt
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hyt
    have hvu : u + (t : ZMod L) = v := by linear_combination -hveq
    exact hTforb u hu t ht1 ht2 (hvu ▸ hv)
  have hno_diff : ∀ s ∈ S1, ∀ y ∈ T1, ∀ t : ℕ, t < k → s - y ≠ (t : ZMod L) := by
    intro s hs y hy t htk heq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    apply ha t htk
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
    linear_combination heq
  -- Sort `S1.image ZMod.val` into strictly increasing list `xs : List ℕ` with `xs[0] = 0`.
  let V : Finset ℕ := S1.image ZMod.val
  have hV_card : V.card = S.card := by
    rw [← hS1_card]; exact Finset.card_image_of_injective S1 (ZMod.val_injective L)
  have h0V : 0 ∈ V := Finset.mem_image.mpr ⟨0, h0S1, ZMod.val_zero⟩
  let xs : List ℕ := V.sort (· ≤ ·)
  have hxs_len : xs.length = S.card := by rw [Finset.length_sort, hV_card]
  have hxs_pos : 0 < xs.length := by rw [hxs_len]; exact Finset.card_pos.mpr ⟨s0, hs0⟩
  have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ V := fun x => Finset.mem_sort (· ≤ ·)
  have hxs_nodup : xs.Nodup := V.sort_nodup (· ≤ ·)
  have hxs_sorted : xs.Pairwise (· < ·) := by
    have hle := V.pairwise_sort (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have hle_ij := hle i j hi hj hij
    dsimp only [xs] at hle_ij ⊢
    have hne : xs[i] ≠ xs[j] := fun heq => by
      have := List.nodup_iff_injective_getElem.mp hxs_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      have hveq : i = j := Fin.mk.inj this
      omega
    dsimp only [xs] at hne
    omega
  have hxs_lt : ∀ i (hi : i < xs.length), xs[i] < L := by
    intro i hi
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp ((hxs_mem _).mp (List.getElem_mem hi))
    rw [← hz]; exact z.val_lt
  have hxs_in_S1 : ∀ i (hi : i < xs.length), ((xs[i] : ℕ) : ZMod L) ∈ S1 := by
    intro i hi
    obtain ⟨z, hzS, hz⟩ := Finset.mem_image.mp ((hxs_mem _).mp (List.getElem_mem hi))
    rw [← hz, ZMod.natCast_zmod_val]; exact hzS
  have hxs0 : xs[0]'hxs_pos = 0 := by
    have h0in : 0 ∈ xs := (hxs_mem 0).mpr h0V
    obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp h0in
    by_cases h0i : idx = 0
    · subst h0i; exact hval
    · have hlt := (List.pairwise_iff_getElem.mp hxs_sorted) 0 idx hxs_pos hidx (by omega)
      omega
  -- Define endpoint helper `ep i` (`xs[i]` for `i < r`, `L` for `i = r`) and `gaps`.
  set r := xs.length
  let ep : ℕ → ℕ := fun i => if h : i < r then xs[i] else L
  have hep_mono : ∀ i j, i < j → j ≤ r → ep i < ep j := by
    intro i j hij hjr
    dsimp only [ep]
    rw [dif_pos (by omega : i < r)]
    by_cases hjl : j < r
    · rw [dif_pos hjl]; exact (List.pairwise_iff_getElem.mp hxs_sorted) i j (by omega) hjl hij
    · rw [dif_neg hjl]; exact hxs_lt i (by omega)
  have hep_S1 : ∀ i ≤ r, ((ep i : ℕ) : ZMod L) ∈ S1 := by
    intro i hi; dsimp only [ep]
    by_cases hlt : i < r
    · rw [dif_pos hlt]; exact hxs_in_S1 i hlt
    · rw [dif_neg hlt, ZMod.natCast_self]; exact h0S1
  let gaps : List ℕ := (List.range r).map fun i => ep (i + 1) - ep i
  have hgaps_len : gaps.length = r := by simp [gaps]
  have hgaps_get : ∀ (i : ℕ) (hi : i < gaps.length), gaps[i] = ep (i + 1) - ep i := by
    intro i hi; simp [gaps]
  refine ⟨gaps, by rw [hgaps_len, hxs_len], ?_, ?_, ?_, ?_⟩
  · -- Sum of gaps telescopes to `ep r - ep 0 = L - 0 = L`.
    have htele : ∀ n ≤ r, ((List.range n).map fun i => ep (i + 1) - ep i).sum = ep n - ep 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), List.map_singleton, List.sum_singleton]
        have h0n : ep 0 ≤ ep n := by
          by_cases hn0 : n = 0
          · subst hn0; exact le_rfl
          · exact le_of_lt (hep_mono 0 n (by omega) (by omega))
        have hnn1 : ep n < ep (n + 1) := hep_mono n (n + 1) (by omega) hn
        omega
    have hsum := htele r le_rfl
    have hepr : ep r = L := by dsimp only [ep]; rw [dif_neg (by omega)]
    have hep0 : ep 0 = 0 := by dsimp only [ep]; rw [dif_pos hxs_pos]; exact hxs0
    change ((List.range r).map fun i => ep (i + 1) - ep i).sum = L
    rw [hsum, hepr, hep0, Nat.sub_zero]
  · -- Every gap is `= 1` or `>= d + 2`.
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hi
    have hlt := hep_mono i (i + 1) (by omega) (by omega)
    by_contra hbad
    have h2 : 2 ≤ ep (i + 1) - ep i := by omega
    have h3 : ep (i + 1) - ep i ≤ d + 1 := by omega
    have hsum : ((ep i : ℕ) : ZMod L) + ((ep (i + 1) - ep i : ℕ) : ZMod L) = ((ep (i + 1) : ℕ) : ZMod L) := by
      rw [← Nat.cast_add]; congr 1; omega
    exact hS1_forb _ (hep_S1 i (by omega)) (ep (i + 1) - ep i) h2 h3 (hsum ▸ hep_S1 (i + 1) (by omega))
  · -- No two cyclic-adjacent gaps are both `1`.
    intro i hi1 hnext1
    have hi_lt : i.val < r := by rw [← hgaps_len]; exact i.isLt
    have hg1 : ep (i.val + 1) - ep i.val = 1 := by rw [← hgaps_get i.val i.isLt]; exact hi1
    have hmod_lt : (i.val + 1) % r < r := Nat.mod_lt _ hxs_pos
    have hg2 : ep ((i.val + 1) % r + 1) - ep ((i.val + 1) % r) = 1 := by
      have h' := hgaps_get ((i.val + 1) % gaps.length) (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))
      rw [hnext1] at h'
      simpa [hgaps_len] using h'.symm
    by_cases hr1 : r = 1
    · have hi0 : i.val = 0 := by omega
      rw [hi0] at hg1; dsimp only [ep] at hg1
      rw [dif_neg (by omega), dif_pos hxs_pos, hxs0] at hg1; omega
    · by_cases hlast : i.val + 1 < r
      · rw [Nat.mod_eq_of_lt hlast] at hg2
        have hlt1 := hep_mono i.val (i.val + 1) (by omega) (by omega)
        have hlt2 := hep_mono (i.val + 1) (i.val + 2) (by omega) (by omega)
        have h11 : i.val + 1 + 1 = i.val + 2 := by omega
        rw [h11] at hg2
        have h2 : ep (i.val + 2) = ep i.val + 2 := by omega
        have hsum : ((ep i.val : ℕ) : ZMod L) + (2 : ZMod L) = ((ep (i.val + 2) : ℕ) : ZMod L) := by
          rw [h2]; push_cast; ring
        exact hS1_forb _ (hep_S1 i.val (by omega)) 2 le_rfl (by omega) (by simpa [hsum] using hep_S1 (i.val + 2) (by omega))
      · have hlast_eq : i.val + 1 = r := by omega
        rw [hlast_eq, Nat.mod_self] at hg2
        have hepr : ep r = L := by dsimp only [ep]; rw [dif_neg (by omega)]
        have hep0 : ep 0 = 0 := by dsimp only [ep]; rw [dif_pos hxs_pos]; exact hxs0
        rw [hlast_eq, hepr] at hg1; rw [hep0] at hg2
        have hepi_lt : ep i.val < L := by rw [← hepr]; exact hep_mono i.val r (by omega) le_rfl
        have hep1_eq : ep 1 = 1 := by omega
        have hepi_eq : ep i.val = L - 1 := by omega
        have hsum : ((ep i.val : ℕ) : ZMod L) + (2 : ZMod L) = ((ep 1 : ℕ) : ZMod L) := by
          rw [hepi_eq, hep1_eq]
          have hadd : (L - 1 : ℕ) + 2 = L + 1 := by omega
          have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
          calc ((L - 1 : ℕ) : ZMod L) + 2 = ((L - 1 : ℕ) : ZMod L) + ((2 : ℕ) : ZMod L) := by norm_num
            _ = (((L - 1) + 2 : ℕ) : ZMod L) := (Nat.cast_add _ _).symm
            _ = ((L + 1 : ℕ) : ZMod L) := by rw [hadd]
            _ = ((L : ℕ) : ZMod L) + 1 := by push_cast; rfl
            _ = 1 := by rw [hL0, zero_add]
            _ = ((1 : ℕ) : ZMod L) := by simp
        exact hS1_forb _ (hep_S1 i.val (by omega)) 2 le_rfl (by omega) (by simpa [hsum] using hep_S1 1 (by omega))
  · -- Partition `T1.image ZMod.val` into the `r` intervals `[ep i, ep (i+1))` and apply `card_forb_interval_le_alphaIv`!
    let TV : Finset ℕ := T1.image ZMod.val
    have hTV_card : TV.card = T.card := by
      rw [← hT1_card]; exact Finset.card_image_of_injective T1 (ZMod.val_injective L)
    rw [← hTV_card]
    have hTV_sub : TV ⊆ (Finset.range r).biUnion (fun i => TV ∩ Finset.Ico (ep i) (ep (i + 1))) := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      have hylt : y.val < L := y.val_lt
      have hex : ∃ i < r, ep i ≤ y.val ∧ y.val < ep (i + 1) := by
        -- Largest `i < r` with `ep i <= y.val`
        let Js := (Finset.range r).filter fun i => ep i ≤ y.val
        have hJs_ne : Js.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxs_pos, by
          dsimp only [ep]; rw [dif_pos hxs_pos, hxs0]; exact Nat.zero_le _⟩⟩
        let i0 := Js.max' hJs_ne
        have hi0 := Finset.mem_filter.mp (Finset.max'_mem Js hJs_ne)
        have hi0_lt : i0 < r := Finset.mem_range.mp hi0.1
        refine ⟨i0, hi0_lt, hi0.2, ?_⟩
        by_cases hlast : i0 + 1 < r
        · by_contra hge
          have hmem : i0 + 1 ∈ Js := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlast, by omega⟩
          have hle := Finset.le_max' Js (i0 + 1) hmem
          omega
        · have : i0 + 1 = r := by omega
          rw [this]; dsimp only [ep]; rw [dif_neg (by omega)]; exact hylt
      obtain ⟨i, hir, h1, h2⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hir, Finset.mem_inter.mpr ⟨hx, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩⟩
    have hsum_map : (gaps.map fun g => alphaIv (g - k) d).sum =
        ∑ i ∈ Finset.range r, alphaIv ((ep (i + 1) - ep i) - k) d := by
      dsimp only [gaps]; rw [List.map_map, ← List.sum_toFinset _ (List.nodup_range)]
      congr 1; ext i; simp
    rw [hsum_map]
    refine le_trans (le_trans (Finset.card_le_card hTV_sub) Finset.card_biUnion_le) (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.mem_range] at hi
    set g := ep (i + 1) - ep i
    have hlt_ep : ep i < ep (i + 1) := hep_mono i (i + 1) (by omega) (by omega)
    have hep_leL : ep (i + 1) ≤ L := by
      dsimp only [ep]; split_ifs with h
      · exact le_of_lt (hxs_lt (i + 1) h)
      · exact le_rfl
    -- Every `x ∈ TV ∩ [ep i, ep (i+1))` satisfies `ep i + 1 <= x < ep (i+1) - (k - 1)`.
    have hsub_inner : TV ∩ Finset.Ico (ep i) (ep (i + 1)) ⊆ Finset.Ico (ep i + 1) (ep i + 1 + (g - k)) := by
      intro x hx
      have hxTV := (Finset.mem_inter.mp hx).1
      have hxI := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
      obtain ⟨y, hyT1, hyval⟩ := Finset.mem_image.mp hxTV
      have hy_cast : ((x : ℕ) : ZMod L) = y := by rw [← hyval, ZMod.natCast_zmod_val]
      have hne_lo : x ≠ ep i := by
        rintro rfl
        exact hno_diff _ (hep_S1 i (by omega)) y hyT1 0 (by omega) (by rw [hy_cast, sub_self, Nat.cast_zero])
      have hlt_hi : x + k ≤ ep (i + 1) := by
        by_contra hgt
        have ht_lt : ep (i + 1) - x < k := by omega
        have hdiff : ((ep (i + 1) : ℕ) : ZMod L) - y = ((ep (i + 1) - x : ℕ) : ZMod L) := by
          rw [← hy_cast, ← Nat.cast_sub (by omega : x ≤ ep (i + 1))]
        exact hno_diff _ (hep_S1 (i + 1) (by omega)) y hyT1 (ep (i + 1) - x) ht_lt hdiff
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    refine card_forb_interval_le_alphaIv hd (ep i + 1) (g - k) (TV ∩ Finset.Ico (ep i) (ep (i + 1))) hsub_inner ?_
    intro x hx y hy hxy ⟨h2, h3⟩
    obtain ⟨ux, hux, huxv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
    obtain ⟨uy, huy, huyv⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
    have hux_c : ((x : ℕ) : ZMod L) = ux := by rw [← huxv, ZMod.natCast_zmod_val]
    have huy_c : ((y : ℕ) : ZMod L) = uy := by rw [← huyv, ZMod.natCast_zmod_val]
    have hsum : ux + ((y - x : ℕ) : ZMod L) = uy := by
      rw [← hux_c, ← huy_c, ← Nat.cast_add]; congr 1; omega
    exact hT1_forb ux hux (y - x) h2 h3 (hsum ▸ huy)

/- ### Part 3: Unified Zipper-Hall & Dropped-Zipper-Hall Common-Neighbor Path Engine -/

private lemma maxPairSumFloor_comm (i j cap S_tot : ℕ) :
    maxPairSumFloor i j cap S_tot = maxPairSumFloor j i cap S_tot := by
  unfold maxPairSumFloor
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [if_neg hij, if_neg hji, Nat.min_comm i j, Nat.max_comm i j]

private lemma miss_pair_le_maxPairSumFloor {a cap S_tot : ℕ}
    (m : Fin a → ℕ) (hmono : ∀ p q : Fin a, p.val ≤ q.val → m q ≤ m p)
    (hcap : ∀ p : Fin a, m p ≤ cap)
    (hsum : ∑ p : Fin a, m p ≤ S_tot)
    (i j : ℕ) (hi1 : 1 ≤ i) (hia : i ≤ a) (hj1 : 1 ≤ j) (hja : j ≤ a) :
    m ⟨i - 1, by omega⟩ + m ⟨j - 1, by omega⟩ ≤ maxPairSumFloor i j cap S_tot := by
  -- Helper: for any `1 <= p <= a`, `p * m(p-1) <= S_tot`.
  have hpref : ∀ (p : ℕ) (hp1 : 1 ≤ p) (hpa : p ≤ a), p * m ⟨p - 1, by omega⟩ ≤ S_tot := by
    intro p hp1 hpa
    have h1 : p * m ⟨p - 1, by omega⟩ ≤ ∑ r ∈ (Finset.univ : Finset (Fin a)).filter (fun r => r.val < p), m r := by
      have hle : ∑ _r ∈ (Finset.univ : Finset (Fin a)).filter (fun r => r.val < p), m ⟨p - 1, by omega⟩ ≤
          ∑ r ∈ (Finset.univ : Finset (Fin a)).filter (fun r => r.val < p), m r :=
        Finset.sum_le_sum fun r hr => hmono r ⟨p - 1, by omega⟩ (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)
      have hcard : ((Finset.univ : Finset (Fin a)).filter (fun r => r.val < p)).card = p := by
        conv_rhs => rw [← Finset.card_range p]
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        · intro r1 _ r2 _ h; exact Fin.ext h
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      rw [Finset.sum_const, smul_eq_mul, hcard] at hle; exact hle
    exact le_trans h1 (le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hsum)
  unfold maxPairSumFloor
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_neg (by omega : ¬ i = 0)]
    have hp := hpref i hi1 hia
    have hdiv : m ⟨i - 1, by omega⟩ ≤ S_tot / i :=
      (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by rw [Nat.mul_comm]; exact hp)
    have hle : m ⟨i - 1, by omega⟩ ≤ min cap (S_tot / i) := le_min (hcap _) hdiv
    omega
  · rw [if_neg hij]
    set lo := min i j
    set hi := max i j
    have hlo1 : 1 ≤ lo := by omega
    have hlo_lt_hi : lo < hi := by omega
    have hhi_a : hi ≤ a := by omega
    set x := m ⟨lo - 1, by omega⟩
    set y := m ⟨hi - 1, by omega⟩
    have hsum_xy : m ⟨i - 1, by omega⟩ + m ⟨j - 1, by omega⟩ = x + y := by
      by_cases hlt : i < j
      · have hlo_e : lo = i := min_eq_left (by omega)
        have hhi_e : hi = j := max_eq_right (by omega)
        simp only [x, y, hlo_e, hhi_e]
      · have hlo_e : lo = j := min_eq_right (by omega)
        have hhi_e : hi = i := max_eq_left (by omega)
        simp only [x, y, hlo_e, hhi_e]; omega
    rw [hsum_xy]
    have hyx : y ≤ x := hmono ⟨lo - 1, by omega⟩ ⟨hi - 1, by omega⟩ (by dsimp; omega)
    have hxcap : x ≤ cap := hcap _
    have hlin : lo * x + (hi - lo) * y ≤ S_tot := by
      let A1 := (Finset.univ : Finset (Fin a)).filter fun r => r.val < lo
      let A2 := (Finset.univ : Finset (Fin a)).filter fun r => lo ≤ r.val ∧ r.val < hi
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hc1 : A1.card = lo := by
        conv_rhs => rw [← Finset.card_range lo]
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
        · intro r1 _ r2 _ h; exact Fin.ext h
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      have hc2 : A2.card = hi - lo := by
        conv_rhs => rw [← Nat.card_Ico lo hi]
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2
        · intro r1 _ r2 _ h; exact Fin.ext h
        · intro r hr; rw [Finset.mem_Ico] at hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      have hs1 : lo * x ≤ ∑ r ∈ A1, m r := by
        have hle := Finset.sum_le_sum (s := A1) fun r hr =>
          hmono r ⟨lo - 1, by omega⟩ (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)
        rwa [Finset.sum_const, smul_eq_mul, hc1] at hle
      have hs2 : (hi - lo) * y ≤ ∑ r ∈ A2, m r := by
        have hle := Finset.sum_le_sum (s := A2) fun r hr =>
          hmono r ⟨hi - 1, by omega⟩ (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)
        rwa [Finset.sum_const, smul_eq_mul, hc2] at hle
      have htot : (∑ r ∈ A1, m r) + (∑ r ∈ A2, m r) ≤ S_tot := by
        rw [← Finset.sum_union hdisj]
        exact le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) hsum
      omega
    set x2 := min cap (S_tot / lo)
    have hx_le_x2 : x ≤ x2 := by
      have hlo_x : lo * x ≤ S_tot := by omega
      exact le_min hxcap ((Nat.le_div_iff_mul_le (by omega : 0 < lo)).mpr (by rw [Nat.mul_comm]; exact hlo_x))
    by_cases hcase : hi ≤ 2 * lo
    · -- Case `hi <= 2 * lo`: `hi * (x + y) <= 2 * (lo * x + (hi - lo) * y) <= 2 * S_tot`, so `x + y <= v1`!
      refine le_trans ?_ (le_max_left _ _)
      have hmul : (x + y) * hi ≤ 2 * S_tot := by
        zify [(by omega : lo ≤ hi)] at hlin ⊢
        nlinarith
      exact le_min (by omega) ((Nat.le_div_iff_mul_le (by omega : 0 < hi)).mpr hmul)
    · -- Case `2 * lo < hi`: `(hi - lo) * (x + y - x2) <= S_tot - lo * x2`, so `x + y <= x2 + y2`!
      refine le_trans ?_ (le_max_right _ _)
      change x + y ≤ x2 + min x2 ((S_tot - lo * x2) / (hi - lo))
      by_cases hle_x2 : x + y ≤ x2
      · exact le_trans hle_x2 (Nat.le_add_right x2 _)
      · have hlo_x2 : lo * x2 ≤ S_tot := by
          have : x2 ≤ S_tot / lo := min_le_right _ _
          have := Nat.mul_div_le S_tot lo
          nlinarith
        have hmul : (x + y - x2) * (hi - lo) ≤ S_tot - lo * x2 := by
          have h1 : (x + y - x2) * (hi - lo) + lo * x2 ≤ lo * x + (hi - lo) * y := by
            have h2 : x + y ≥ x2 := by omega
            zify [h2, hx_le_x2, (by omega : lo ≤ hi), (by omega : 2 * lo ≤ hi)] at hlin ⊢
            nlinarith
          omega
        have hdiv : x + y - x2 ≤ (S_tot - lo * x2) / (hi - lo) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < hi - lo)).mpr hmul
        have hle_y2 : x + y - x2 ≤ min x2 ((S_tot - lo * x2) / (hi - lo)) := le_min (by omega) hdiv
        omega

private lemma foldl_max_ge_of_mem_H2 {α : Type*} (f : α → ℕ) {l : List α} {init : ℕ} {x : α}
    (hx : x ∈ l) : f x ≤ l.foldl (fun acc p => max acc (f p)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hge : ∀ (ys : List α) (acc : ℕ), acc ≤ ys.foldl (fun a' p => max a' (f p)) acc := by
        intro ys; induction ys with
        | nil => intro acc; exact le_rfl
        | cons y ys' ih' => intro acc; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih' _)
      exact le_trans (le_max_right _ _) (hge as _)
    · exact ih hmem

private lemma mem_zip_tail_of_lt {α : Type*} (s : List α) (r : ℕ) (hr : r + 1 < s.length) :
    (s[r], s[r + 1]) ∈ s.zip s.tail := by
  induction s generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases as with
    | nil => simp at hr
    | cons b bs =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
      cases r with
      | zero => left; rfl
      | succ r' =>
        right
        exact ih r' (by simp only [List.length_cons] at hr ⊢; omega)

private lemma zipA_perm (l : List ℕ) (startLeft : Bool) :
    (((List.range l.length).foldl (fun (st : List ℕ × List ℕ × Bool) _ =>
      match st.1 with
      | [] => st
      | x :: xs =>
        if st.2.2 then (xs, x :: st.2.1, false)
        else
          match (x :: xs).reverse with
          | [] => st
          | y :: ys => (ys.reverse, y :: st.2.1, true)) (l, [], startLeft)).2.1.reverse).Perm l := by
  let step : (List ℕ × List ℕ × Bool) → ℕ → (List ℕ × List ℕ × Bool) := fun st _ =>
    match st.1 with
    | [] => st
    | x :: xs =>
      if st.2.2 then (xs, x :: st.2.1, false)
      else
        match (x :: xs).reverse with
        | [] => st
        | y :: ys => (ys.reverse, y :: st.2.1, true)
  have hinv : ∀ k ≤ l.length,
      let st := (List.range k).foldl step (l, [], startLeft)
      st.1.length + k = l.length ∧ (st.1 ++ st.2.1).Perm l := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hlen, hperm⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl step (l, [], startLeft)
      dsimp only [step]
      cases hst1 : st.1 with
      | nil => rw [hst1] at hlen; simp at hlen; omega
      | cons x xs =>
        rw [hst1] at hlen hperm
        cases st.2.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hrev : (x :: xs).reverse with
          | nil =>
            have : (x :: xs).reverse.length = (x :: xs).length := List.length_reverse
            rw [hrev] at this; simp at this
          | cons y ys =>
            have hxx : x :: xs = ys.reverse ++ [y] := by
              have := congrArg List.reverse hrev
              simpa [List.reverse_reverse, List.reverse_cons] using this
            have hlen' : ys.reverse.length + (k + 1) = l.length := by
              have h1 : (x :: xs).length = ys.reverse.length + 1 := by rw [hxx, List.length_append]; simp
              omega
            refine ⟨hlen', ?_⟩
            have hp1 : (ys.reverse ++ y :: st.2.1).Perm ((ys.reverse ++ [y]) ++ st.2.1) := by
              simp [List.append_assoc]
            rw [← hxx] at hp1
            exact hp1.trans hperm
        · simp only [↓reduceIte]
          refine ⟨by simp at hlen; omega, ?_⟩
          have hp1 : (xs ++ x :: st.2.1).Perm (x :: (xs ++ st.2.1)) := List.perm_middle
          exact hp1.trans hperm
  obtain ⟨hlen, hperm⟩ := hinv l.length le_rfl
  set st := (List.range l.length).foldl step (l, [], startLeft)
  have hnil : st.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil, List.nil_append] at hperm
  exact (List.reverse_perm _).trans hperm

/-- Build an explicit alternating bipartite walk of length `2 * k` from `y1` to `y2` using
distinct left vertices `v : Fin k → Fin a` and distinct internal right vertices `u : Fin (k - 1) → Fin y0`. -/
private lemma walk_of_bipartite_path {a y0 k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin a ⊕ Fin y0))
    (y1 y2 : Fin y0) (hy12 : y1 ≠ y2)
    (v : Fin k → Fin a) (hv_inj : Function.Injective v)
    (u : Fin (k - 1) → Fin y0) (hu_inj : Function.Injective u)
    (hu_ne1 : ∀ r, u r ≠ y1) (hu_ne2 : ∀ r, u r ≠ y2)
    (hfirst : G.Adj (Sum.inr y1) (Sum.inl (v ⟨0, by omega⟩)))
    (hlast : G.Adj (Sum.inl (v ⟨k - 1, by omega⟩)) (Sum.inr y2))
    (hmid1 : ∀ r : Fin (k - 1), G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr (u r)))
    (hmid2 : ∀ r : Fin (k - 1), G.Adj (Sum.inr (u r)) (Sum.inl (v ⟨r.val + 1, by omega⟩))) :
    ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k := by
  -- Build by induction on `n <= k - 1` a walk `W n` from `Sum.inl (v ⟨n, _⟩)` to `Sum.inr y2` of length `2*(k-1-n)+1`
  -- whose support consists ONLY of `{inl (v j) | n <= j < k} ∪ {inr (u r) | n <= r < k-1} ∪ {inr y2}`!
  have htail : ∀ (d : ℕ) (hd : d ≤ k - 1),
      ∃ W : G.Walk (Sum.inl (v ⟨k - 1 - d, by omega⟩)) (Sum.inr y2),
        W.IsPath ∧ W.length = 2 * d + 1 ∧
        (∀ x : Fin a, Sum.inl x ∈ W.support → ∃ j : Fin k, k - 1 - d ≤ j.val ∧ v j = x) ∧
        (∀ y : Fin y0, Sum.inr y ∈ W.support → y = y2 ∨ ∃ r : Fin (k - 1), k - 1 - d ≤ r.val ∧ u r = y) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hidx : (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp)
      refine ⟨SimpleGraph.Walk.cons (hidx ▸ hlast) SimpleGraph.Walk.nil, ?_, by simp, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]; simp
      · intro x hx; simp at hx; exact ⟨⟨k - 1, by omega⟩, by dsimp; omega, hx.symm⟩
      · intro y hy; simp at hy; exact Or.inl hy
    | succ d ih =>
      intro hd
      obtain ⟨W, hWpath, hWlen, hW_L, hW_R⟩ := ih (by omega)
      let r : Fin (k - 1) := ⟨k - 1 - (d + 1), by omega⟩
      have hr1 : (⟨r.val + 1, by omega⟩ : Fin k) = ⟨k - 1 - d, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      have he1 : G.Adj (Sum.inl (v ⟨k - 1 - (d + 1), by omega⟩)) (Sum.inr (u r)) := hmid1 r
      have he2 : G.Adj (Sum.inr (u r)) (Sum.inl (v ⟨k - 1 - d, by omega⟩)) := hr1 ▸ hmid2 r
      have hu_not_W : Sum.inr (u r) ∉ W.support := by
        intro hmem
        rcases hW_R (u r) hmem with heq | ⟨r', hr', hreq⟩
        · exact hu_ne2 r heq
        · have := hu_inj hreq; have : r'.val = r.val := congrArg Fin.val this; dsimp [r] at this; omega
      let W1 := SimpleGraph.Walk.cons he2 W
      have hW1_path : W1.IsPath := hWpath.cons hu_not_W
      have hv_not_W1 : Sum.inl (v ⟨k - 1 - (d + 1), by omega⟩) ∉ W1.support := by
        intro hmem
        simp only [W1, SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
        rcases hmem with h | h
        · cases h
        · obtain ⟨j, hj, hjeq⟩ := hW_L _ h
          have := hv_inj hjeq; have : j.val = k - 1 - (d + 1) := congrArg Fin.val this; omega
      let W2 := SimpleGraph.Walk.cons he1 W1
      refine ⟨W2, hW1_path.cons hv_not_W1, by simp [W2, W1, hWlen]; omega, ?_, ?_⟩
      · intro x hx
        simp only [W2, W1, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with h | h | h
        · exact ⟨⟨k - 1 - (d + 1), by omega⟩, le_rfl, (Sum.inl.inj h).symm⟩
        · cases h
        · obtain ⟨j, hj, hjeq⟩ := hW_L x h; exact ⟨j, by omega, hjeq⟩
      · intro y hy
        simp only [W2, W1, SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with h | h | h
        · cases h
        · exact Or.inr ⟨r, le_rfl, (Sum.inr.inj h).symm⟩
        · rcases hW_R y h with rfl | ⟨r', hr', hreq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨r', by omega, hreq⟩
  obtain ⟨W, hWpath, hWlen, _, hW_R⟩ := htail (k - 1) le_rfl
  have h0eq : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by simp)
  have he0 : G.Adj (Sum.inr y1) (Sum.inl (v ⟨k - 1 - (k - 1), by omega⟩)) := h0eq.symm ▸ hfirst
  have hy1_not_W : Sum.inr y1 ∉ W.support := by
    intro hmem
    rcases hW_R y1 hmem with heq | ⟨r, _, hreq⟩
    · exact hy12 heq
    · exact hu_ne1 r hreq
  exact ⟨SimpleGraph.Walk.cons he0 W, hWpath.cons hy1_not_W, by simp [hWlen]; omega⟩

private theorem engine_zipper_hall :
    ∀ (a y0 t S_tot r_drop : ℕ),
      zhCheckOk a t y0 S_tot r_drop = true →
      ∀ G : SimpleGraph (Fin a ⊕ Fin y0),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card) →
        (∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
        a * y0 ≤ (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_tot →
        ∀ (y1 y2 : Fin y0), y1 ≠ y2 →
          ∀ k : ℕ, 1 ≤ k → k ≤ a - r_drop →
            ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k := by
  intro a y0 t S_tot r_drop hok G _ hdegA hdegY hedge y1 y2 hy12 k hk1 hkap
  unfold zhCheckOk at hok
  set ap := a - r_drop
  have hcond : 2 ≤ t ∧ t ≤ a ∧ 2 * t > a ∧ r_drop + 2 ≤ t ∧ ap + 1 ≤ y0 := by
    by_contra hnot; rw [if_pos hnot] at hok; exact Bool.false_ne_true hok
  obtain ⟨ht2, hta, h2ta, hrdrop, hapy0⟩ := hcond
  rw [if_neg (not_not.mpr ⟨ht2, hta, h2ta, hrdrop, hapy0⟩)] at hok
  -- Easy case `a = t`: `G` is complete bipartite `K_{a, y0}`!
  by_cases hat : a = t
  · have hcomplete : ∀ (x : Fin a) (y : Fin y0), G.Adj (Sum.inl x) (Sum.inr y) := by
      intro x y
      have hcard := hdegY y
      have hfull : (Finset.univ.filter fun x' : Fin a => G.Adj (Sum.inl x') (Sum.inr y)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Fintype.card_fin]
          have := Finset.card_le_univ (Finset.univ.filter fun x' : Fin a => G.Adj (Sum.inl x') (Sum.inr y))
          rw [Fintype.card_fin] at this; omega)
      have hmem : x ∈ Finset.univ.filter fun x' : Fin a => G.Adj (Sum.inl x') (Sum.inr y) := by
        rw [hfull]; exact Finset.mem_univ x
      exact (Finset.mem_filter.mp hmem).2
    let Y' : Finset (Fin y0) := Finset.univ \ {y1, y2}
    have hY'card : Y'.card = y0 - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hy12]
    let ys : List (Fin y0) := Y'.toList
    have hys_len : ys.length = y0 - 2 := by rw [Finset.length_toList, hY'card]
    have hys_nodup : ys.Nodup := Finset.nodup_toList Y'
    refine walk_of_bipartite_path hk1 G y1 y2 hy12
      (fun j : Fin k => ⟨j.val, by omega⟩) (fun j1 j2 h => Fin.ext (Fin.mk.inj h))
      (fun r : Fin (k - 1) => ys[r.val]'(by omega))
      (fun r1 r2 h => Fin.ext (Fin.mk.inj
        (List.nodup_iff_injective_getElem.mp hys_nodup (a₁ := ⟨r1.val, by omega⟩) (a₂ := ⟨r2.val, by omega⟩) h)))
      (fun r heq => by
        have hmem : ys[r.val]'(by omega) ∈ Y' := Finset.mem_toList.mp (List.getElem_mem _)
        rw [heq] at hmem; exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _))
      (fun r heq => by
        have hmem : ys[r.val]'(by omega) ∈ Y' := Finset.mem_toList.mp (List.getElem_mem _)
        rw [heq] at hmem; exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (hcomplete _ _).symm (hcomplete _ _) (fun _ => hcomplete _ _) (fun _ => (hcomplete _ _).symm)
  -- General case `t < a`!
  rw [if_neg hat] at hok
  -- Handle `k = 1` immediately by pigeonhole `deg(y1) + deg(y2) >= 2*t > a`!
  by_cases hk_one : k = 1
  · subst hk_one
    let N1 := Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y1)
    let N2 := Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y2)
    have h1 : t ≤ N1.card := hdegY y1; have h2 : t ≤ N2.card := hdegY y2
    have hinter : (N1 ∩ N2).Nonempty := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hle : (N1 ∪ N2).card ≤ a := by simpa using Finset.card_le_univ (N1 ∪ N2)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hinter
    have hx1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
    have hx2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    exact walk_of_bipartite_path le_rfl G y1 y2 hy12
      (fun _ => x) (fun i j _ => Fin.ext (by omega))
      (fun r => Fin.elim0 (by exact ⟨r.val, by have := r.isLt; omega⟩))
      (fun r => by have := r.isLt; omega)
      (fun r => by have := r.isLt; omega)
      (fun r => by have := r.isLt; omega)
      hx1.symm hx2 (fun r => by have := r.isLt; omega) (fun r => by have := r.isLt; omega)
  have hk2 : 2 ≤ k := by omega
  set q := a - t
  set cap := y0 - t
  -- Missing degrees `miss(x) = y0 - deg(x) <= cap`, `sum miss <= S_tot`.
  let miss : Fin a → ℕ := fun x =>
    (Finset.univ.filter fun y : Fin y0 => ¬ G.Adj (Sum.inl x) (Sum.inr y)).card
  have hmiss_cap : ∀ x : Fin a, miss x ≤ cap := fun x => by
    have hd := hdegA x
    have hsplit : (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card + miss x = y0 := by
      rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)) ∪
            (Finset.univ.filter fun y : Fin y0 => ¬ G.Adj (Sum.inl x) (Sum.inr y)) = Finset.univ := by
          ext y; simp [em]
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro y h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    omega
  have hmiss_sum : ∑ x : Fin a, miss x ≤ S_tot := by
    have hpart : (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
        ∑ x : Fin a, miss x = a * y0 := by
      have hmiss_prod : ∑ x : Fin a, miss x =
          (Finset.univ.filter fun p : Fin a × Fin y0 => ¬ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
        have hbi : (Finset.univ.filter fun p : Fin a × Fin y0 => ¬ G.Adj (Sum.inl p.1) (Sum.inr p.2)) =
            Finset.univ.biUnion fun x : Fin a => (Finset.univ.filter fun y : Fin y0 => ¬ G.Adj (Sum.inl x) (Sum.inr y)).image (fun y => (x, y)) := by
          ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨fun h => ⟨x, y, h, rfl⟩, fun ⟨x', y', h, heq⟩ => by cases heq; exact h⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ => (Finset.card_image_of_injective _ (fun y1 y2 h => (Prod.mk.inj h).2)).symm
        · intro x1 _ x2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y2, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (Prod.mk.inj heq).1.symm
      rw [hmiss_prod, ← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)) ∪
            (Finset.univ.filter fun p : Fin a × Fin y0 => ¬ G.Adj (Sum.inl p.1) (Sum.inr p.2)) = Finset.univ := by
          ext p; simp [em]
        rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    omega
  -- Sort `Fin a` by non-increasing `miss` (using `Finset.sort` on `(miss x, x.val)` with `≥` or reversing `(miss x, x.val)` sorted by `≤`!).
  let leKey : Fin a → Fin a → Prop := fun x y => miss y < miss x ∨ (miss y = miss x ∧ x.val ≤ y.val)
  have hleKey_refl : ∀ x, leKey x x := fun x => Or.inr ⟨rfl, le_rfl⟩
  have hleKey_trans : ∀ x y z, leKey x y → leKey y z → leKey x z := by
    intro x y z h1 h2; rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, le_trans l1 l2⟩
  have hleKey_antisymm : ∀ x y, leKey x y → leKey y x → x = y := by
    intro x y h1 h2; rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · omega
    · omega
    · omega
    · exact Fin.ext (le_antisymm l1 l2)
  have hleKey_total : ∀ x y, leKey x y ∨ leKey y x := by
    intro x y; by_cases hlt : miss y < miss x
    · exact Or.inl (Or.inl hlt)
    · by_cases hgt : miss x < miss y
      · exact Or.inr (Or.inl hgt)
      · rcases le_total x.val y.val with h | h
        · exact Or.inl (Or.inr ⟨by omega, h⟩)
        · exact Or.inr (Or.inr ⟨by omega, h⟩)
  haveI : IsTrans (Fin a) leKey := ⟨hleKey_trans⟩
  haveI : IsAntisymm (Fin a) leKey := ⟨hleKey_antisymm⟩
  haveI : IsTotal (Fin a) leKey := ⟨hleKey_total⟩
  let sortedA : List (Fin a) := (Finset.univ : Finset (Fin a)).sort leKey
  have hsort_len : sortedA.length = a := by rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
  have hsort_nodup : sortedA.Nodup := Finset.sort_nodup _ leKey
  have hsort_sorted : sortedA.Pairwise leKey := Finset.pairwise_sort _ leKey
  let ord : Fin a → Fin a := fun p => sortedA[p.val]'(by omega)
  have hord_inj : Function.Injective ord := fun p1 p2 h =>
    Fin.ext (Fin.mk.inj
      (List.nodup_iff_injective_getElem.mp hsort_nodup (a₁ := ⟨p1.val, by omega⟩) (a₂ := ⟨p2.val, by omega⟩) h))
  have hord_bij : Function.Bijective ord :=
    (Fintype.bijective_iff_injective_and_card ord).mpr ⟨hord_inj, rfl⟩
  have hord_mono : ∀ p q : Fin a, p.val ≤ q.val → miss (ord q) ≤ miss (ord p) := by
    intro p q hpq
    by_cases heq : p.val = q.val
    · have : p = q := Fin.ext heq; subst this; exact le_rfl
    · have hrel := (List.pairwise_iff_getElem.mp hsort_sorted) p.val q.val (by omega) (by omega) (by omega)
      dsimp only [leKey, ord] at hrel ⊢
      rcases hrel with h | ⟨h, _⟩ <;> omega
  have hord_sum : ∑ p : Fin a, miss (ord p) ≤ S_tot := by
    have heq : ∑ p : Fin a, miss (ord p) = ∑ x : Fin a, miss x :=
      Fintype.sum_bijective ord hord_bij _ _ (fun _ => rfl)
    rw [heq]; exact hmiss_sum
  -- Pick `i1 ∈ [t, a]` with `ord (i1 - 1) ∈ N(y1)`, and `i2 ∈ [t - 1, a] \ {i1}` with `ord (i2 - 1) ∈ N(y2)`.
  have hex_i1 : ∃ i1 : ℕ, ∃ (_ : t ≤ i1) (_ : i1 ≤ a), G.Adj (Sum.inl (ord ⟨i1 - 1, by omega⟩)) (Sum.inr y1) := by
    by_contra hnot; push Not at hnot
    let N1 := Finset.univ.filter fun p : Fin a => G.Adj (Sum.inl (ord p)) (Sum.inr y1)
    have hN1_card : t ≤ N1.card := by
      have heq : N1.card = (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y1)).card := by
        refine Finset.card_bij (fun p _ => ord p) ?_ (fun p1 _ p2 _ h => hord_inj h) ?_
        · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · intro x hx; obtain ⟨p, rfl⟩ := hord_bij.2 x
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      rw [heq]; exact hdegY y1
    have hsub : N1 ⊆ Finset.univ.filter fun p : Fin a => p.val < t - 1 := by
      intro p hp; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hbad := hnot (p.val + 1) (by omega) (by omega)
      have hpeq : (⟨p.val + 1 - 1, by omega⟩ : Fin a) = p := Fin.ext (by simp)
      rw [hpeq] at hbad; exact hbad (Finset.mem_filter.mp hp).2
    have hle := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter fun p : Fin a => p.val < t - 1).card = t - 1 := by
      conv_rhs => rw [← Finset.card_range (t - 1)]
      refine Finset.card_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
      · intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
    omega
  obtain ⟨i1, hi1_lo, hi1_hi, hi1_adj⟩ := hex_i1
  have hex_i2 : ∃ i2 : ℕ, ∃ (_ : t - 1 ≤ i2) (_ : i2 ≤ a), i2 ≠ i1 ∧ G.Adj (Sum.inl (ord ⟨i2 - 1, by omega⟩)) (Sum.inr y2) := by
    by_contra hnot; push Not at hnot
    let S2 := Finset.univ.filter fun p : Fin a => G.Adj (Sum.inl (ord p)) (Sum.inr y2)
    let N2 := S2.erase ⟨i1 - 1, by omega⟩
    have hN2_card : t - 1 ≤ N2.card := by
      have heq : S2.card = (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y2)).card := by
        refine Finset.card_bij (fun p _ => ord p) ?_ (fun p1 _ p2 _ h => hord_inj h) ?_
        · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · intro x hx; obtain ⟨p, rfl⟩ := hord_bij.2 x
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      have hge := hdegY y2
      by_cases hm : (⟨i1 - 1, by omega⟩ : Fin a) ∈ S2
      · have hce : N2.card = S2.card - 1 := Finset.card_erase_of_mem hm; omega
      · have hce : N2 = S2 := Finset.erase_eq_of_notMem hm; rw [hce]; omega
    have hsub : N2 ⊆ Finset.univ.filter fun p : Fin a => p.val < t - 2 := by
      intro p hp; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hpne : p.val + 1 ≠ i1 := fun h => (Finset.ne_of_mem_erase hp) (Fin.ext (by dsimp; omega))
      have hbad := hnot (p.val + 1) (by omega) (by omega) hpne
      have hpeq : (⟨p.val + 1 - 1, by omega⟩ : Fin a) = p := Fin.ext (by simp)
      rw [hpeq] at hbad; exact hbad (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    have hle := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter fun p : Fin a => p.val < t - 2).card = t - 2 := by
      conv_rhs => rw [← Finset.card_range (t - 2)]
      refine Finset.card_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
      · intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
    omega
  obtain ⟨i2, hi2_lo, hi2_hi, hi2_ne, hi2_adj⟩ := hex_i2
  -- Extract the exact `zhCheckOk` inequality for `(i1, i2, k' = k - 2)`!
  let Aprime := (List.range ap).map (fun j => r_drop + 1 + j)
  let avail := Aprime.filter (fun x => decide (x ≠ i1 ∧ x ≠ i2))
  let k' := k - 2
  let rem := avail.drop (avail.length - k')
  let w := bestPathMaxPairFloor i1 i2 rem cap S_tot
  have hw_ok : w + 2 + min (2 * q) (k' + 1) ≤ y0 := by
    have hi1_mem : i1 ∈ (List.range (a - t + 1)).map (fun j => t + j) :=
      List.mem_map.mpr ⟨i1 - t, List.mem_range.mpr (by omega), by omega⟩
    have hi2_mem : i2 ∈ (List.range (a - (t - 1) + 1)).map (fun j => (t - 1) + j) :=
      List.mem_map.mpr ⟨i2 - (t - 1), List.mem_range.mpr (by omega), by omega⟩
    have hk'_mem : k' ∈ List.range (ap - 1) := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp hok i1 hi1_mem
    have h2 := List.all_eq_true.mp h1 i2 hi2_mem
    rw [if_neg hi2_ne.symm] at h2
    have h3 := List.all_eq_true.mp h2 k' hk'_mem
    exact of_decide_eq_true h3
  -- Properties of `Aprime`, `avail`, and `rem`: `Nodup`, all elements in `[r_drop + 1, a] \ {i1, i2}`, `rem.length = k'`.
  have hAp_nodup : Aprime.Nodup :=
    List.Nodup.map (fun j1 j2 h => by omega) List.nodup_range
  have hAp_mem : ∀ x, x ∈ Aprime ↔ r_drop + 1 ≤ x ∧ x ≤ a := fun x => by
    simp only [Aprime, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - (r_drop + 1), by omega, by omega⟩
  have havail_nodup : avail.Nodup := hAp_nodup.filter _
  have havail_len : avail.length = ap - 2 := by
    have h1 : avail.toFinset = Aprime.toFinset \ {i1, i2} := by
      ext x; simp only [avail, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hcard := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup havail_nodup,
      Finset.card_sdiff_of_subset (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset, hAp_mem]
        rcases hx with rfl | rfl <;> omega),
      List.toFinset_card_of_nodup hAp_nodup, Finset.card_pair hi2_ne.symm] at hcard
    have hlen_ap : Aprime.length = ap := by simp [Aprime]
    omega
  have hrem_nodup : rem.Nodup := havail_nodup.drop
  have hrem_len : rem.length = k' := by simp [rem, havail_len]; omega
  have hrem_mem : ∀ x ∈ rem, 1 ≤ x ∧ x ≤ a ∧ x ≠ i1 ∧ x ≠ i2 := fun x hx => by
    have ha' := List.mem_of_mem_drop hx
    have hmf := List.mem_filter.mp ha'
    have hAp := (hAp_mem x).mp hmf.1
    have hne := of_decide_eq_true hmf.2
    exact ⟨by omega, hAp.2, hne.1, hne.2⟩
  -- Pick whichever of `seqA` or `seqB` achieves `w`, and orient from `i1` to `i2`!
  let hi_e := max i1 i2
  let lo_e := min i1 i2
  let zipA : List ℕ → Bool → List ℕ := fun l startLeft =>
    ((List.range l.length).foldl (fun (st : List ℕ × List ℕ × Bool) _ =>
      match st.1 with
      | [] => st
      | x :: xs =>
        if st.2.2 then (xs, x :: st.2.1, false)
        else
          match (x :: xs).reverse with
          | [] => st
          | y :: ys => (ys.reverse, y :: st.2.1, true)) (l, [], startLeft)).2.1.reverse
  let seqA := hi_e :: (zipA rem true ++ [lo_e])
  let seqB := hi_e :: (zipA rem false ++ [lo_e])
  let evalSeq : List ℕ → ℕ := fun s =>
    (s.zip s.tail).foldl (fun acc p => max acc (maxPairSumFloor p.1 p.2 cap S_tot)) 0
  have hex_seq : ∃ raw : List ℕ, ∃ (hraw_l : raw.length = k), raw.Nodup ∧
      raw[0]'(by omega) = hi_e ∧ raw[k - 1]'(by omega) = lo_e ∧
      (∀ x ∈ raw, 1 ≤ x ∧ x ≤ a) ∧
      (∀ r : ℕ, ∀ hr : r + 1 < raw.length, maxPairSumFloor raw[r] raw[r + 1] cap S_tot ≤ w) := by
    have hbuild : ∀ (b : Bool),
        let s := hi_e :: (zipA rem b ++ [lo_e])
        ∃ (hsl : s.length = k), s.Nodup ∧
        s[0]'(by omega) = hi_e ∧
        s[k - 1]'(by omega) = lo_e ∧
        (∀ x ∈ s, 1 ≤ x ∧ x ≤ a) ∧
        (∀ r : ℕ, ∀ hr : r + 1 < s.length, maxPairSumFloor s[r] s[r + 1] cap S_tot ≤ evalSeq s) := by
      intro b; dsimp only
      have hperm := zipA_perm rem b
      have hlen_z : (zipA rem b).length = k' := by rw [hperm.length_eq, hrem_len]
      have hnod_z : (zipA rem b).Nodup := hperm.nodup_iff.mpr hrem_nodup
      have hmem_z : ∀ x ∈ zipA rem b, 1 ≤ x ∧ x ≤ a ∧ x ≠ i1 ∧ x ≠ i2 := fun x hx =>
        hrem_mem x (hperm.subset hx)
      have hslen : (hi_e :: (zipA rem b ++ [lo_e])).length = k := by simp [hlen_z, k']; omega
      have hhi_ne_lo : hi_e ≠ lo_e := by dsimp [hi_e, lo_e]; omega
      have hhi_not : hi_e ∉ zipA rem b ++ [lo_e] := by
        intro hmem; rcases List.mem_append.mp hmem with hz | hl
        · have := hmem_z hi_e hz; dsimp [hi_e] at this; omega
        · simp at hl; exact hhi_ne_lo hl
      have hlo_not : lo_e ∉ zipA rem b := fun hz => by
        have := hmem_z lo_e hz; dsimp [lo_e] at this; omega
      have hnod : (hi_e :: (zipA rem b ++ [lo_e])).Nodup := by
        rw [List.nodup_cons]; refine ⟨hhi_not, ?_⟩
        rw [List.nodup_append]; refine ⟨hnod_z, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
        simp at hy; subst hy; subst heq; exact hlo_not hx
      refine ⟨hslen, hnod, rfl, ?_, ?_, ?_⟩
      · have hget : (hi_e :: (zipA rem b ++ [lo_e]))[k - 1]'(by omega) =
            (hi_e :: (zipA rem b ++ [lo_e]))[(zipA rem b).length + 1]'(by simp) := by
          congr 1; omega
        rw [hget]
        simp [List.getElem_cons_succ, List.getElem_append_right]
      · intro x hx; simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hz | rfl
        · dsimp [hi_e]; omega
        · have := hmem_z x hz; exact ⟨this.1, this.2.1⟩
        · dsimp [lo_e]; omega
      · intro r hr
        exact foldl_max_ge_of_mem_H2 (fun p : ℕ × ℕ => maxPairSumFloor p.1 p.2 cap S_tot)
          (mem_zip_tail_of_lt _ r hr)
    by_cases hAB : evalSeq seqA ≤ evalSeq seqB
    · have hw_eq : w = evalSeq seqA := min_eq_left hAB
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbuild true
      exact ⟨seqA, h1, h2, h3, h4, h5, fun r hr => hw_eq ▸ h6 r hr⟩
    · have hw_eq : w = evalSeq seqB := min_eq_right (le_of_not_ge hAB)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbuild false
      exact ⟨seqB, h1, h2, h3, h4, h5, fun r hr => hw_eq ▸ h6 r hr⟩
  obtain ⟨raw, hraw_len, hraw_nodup, hraw_first, hraw_last, hraw_rng, hraw_pair⟩ := hex_seq
  -- Orient `seq` so `seq[0] = i1` and `seq[k - 1] = i2`!
  let seq : List ℕ := if i2 ≤ i1 then raw else raw.reverse
  have hseq_len : seq.length = k := by dsimp only [seq]; split_ifs <;> simp [hraw_len]
  have hseq_nodup : seq.Nodup := by dsimp only [seq]; split_ifs; exact hraw_nodup; exact List.nodup_reverse.mpr hraw_nodup
  have hseq_rng : ∀ x ∈ seq, 1 ≤ x ∧ x ≤ a := fun x hx => by
    dsimp only [seq] at hx; split_ifs at hx
    · exact hraw_rng x hx
    · exact hraw_rng x (List.mem_reverse.mp hx)
  have hseq_first : seq[0]'(by omega) = i1 := by
    dsimp only [seq]; split_ifs with h
    · rw [hraw_first]; exact max_eq_left h
    · simp only [List.getElem_reverse]
      have hidx : raw.length - 1 - 0 = k - 1 := by omega
      have hget : raw[raw.length - 1 - 0]'(by omega) = raw[k - 1]'(by omega) := by congr 1
      rw [hget, hraw_last]; exact min_eq_left (by omega)
  have hseq_last : seq[k - 1]'(by omega) = i2 := by
    dsimp only [seq]; split_ifs with h
    · rw [hraw_last]; exact min_eq_right h
    · simp only [List.getElem_reverse]
      have hidx : raw.length - 1 - (k - 1) = 0 := by omega
      have hget : raw[raw.length - 1 - (k - 1)]'(by omega) = raw[0]'(by omega) := by congr 1
      rw [hget, hraw_first]; exact max_eq_right (by omega)
  have hseq_pair : ∀ (r : ℕ) (hr : r + 1 < k),
      maxPairSumFloor (seq[r]'(by omega)) (seq[r + 1]'(by omega)) cap S_tot ≤ w := by
    intro r hr; dsimp only [seq]; split_ifs with h
    · exact hraw_pair r (by omega)
    · simp only [List.getElem_reverse]
      have hidx1 : raw.length - 1 - r = (raw.length - 2 - r) + 1 := by omega
      have hidx2 : raw.length - 1 - (r + 1) = raw.length - 2 - r := by omega
      rw [maxPairSumFloor_comm]
      convert hraw_pair (raw.length - 2 - r) (by omega) using 2 <;> congr 1 <;> omega
  -- Define left vertices `v : Fin k → Fin a` from `seq`!
  let v : Fin k → Fin a := fun j => ord ⟨(seq[j.val]'(by omega)) - 1, by
    have := hseq_rng (seq[j.val]'(by omega)) (List.getElem_mem _); omega⟩
  have hv_inj : Function.Injective v := fun j1 j2 heq => by
    have hfin := hord_inj heq
    have hval := congrArg Fin.val hfin; dsimp at hval
    have h1 := hseq_rng (seq[j1.val]'(by omega)) (List.getElem_mem _)
    have h2 := hseq_rng (seq[j2.val]'(by omega)) (List.getElem_mem _)
    have hs : seq[j1.val]'(by omega) = seq[j2.val]'(by omega) := by omega
    have := List.nodup_iff_injective_getElem.mp hseq_nodup (a₁ := ⟨j1.val, by omega⟩) (a₂ := ⟨j2.val, by omega⟩) hs
    exact Fin.ext (Fin.mk.inj this)
  -- Common-neighbor sets `C r ⊆ Y' = univ \ {y1, y2}` for each adjacent pair `r : Fin (k - 1)`!
  let Y' : Finset (Fin y0) := Finset.univ \ {y1, y2}
  have hY'card : Y'.card = y0 - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hy12]
  let C : Fin (k - 1) → Finset (Fin y0) := fun r =>
    Y'.filter fun y => G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr y) ∧
                       G.Adj (Sum.inl (v ⟨r.val + 1, by omega⟩)) (Sum.inr y)
  have hC_card : ∀ r : Fin (k - 1), min (2 * q) (k - 1) ≤ (C r).card := by
    intro r
    have hr := r.isLt
    have h1 := hseq_rng (seq[r.val]'(by omega)) (List.getElem_mem _)
    have h2 := hseq_rng (seq[r.val + 1]'(by omega)) (List.getElem_mem _)
    have hmp := miss_pair_le_maxPairSumFloor (fun p => miss (ord p)) hord_mono (fun p => hmiss_cap (ord p))
      hord_sum (seq[r.val]'(by omega)) (seq[r.val + 1]'(by omega)) h1.1 h1.2 h2.1 h2.2
    have hmw : miss (v ⟨r.val, by omega⟩) + miss (v ⟨r.val + 1, by omega⟩) ≤ w :=
      le_trans hmp (hseq_pair r.val (by omega))
    -- Every `y ∈ Y' \ C r` is a non-neighbor of `v r` or `v (r + 1)`!
    let M1 := Finset.univ.filter fun y : Fin y0 => ¬ G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr y)
    let M2 := Finset.univ.filter fun y : Fin y0 => ¬ G.Adj (Sum.inl (v ⟨r.val + 1, by omega⟩)) (Sum.inr y)
    have hsub : Y' ⊆ C r ∪ M1 ∪ M2 := by
      intro y hy; simp only [C, M1, M2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha1 : G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr y)
      · by_cases ha2 : G.Adj (Sum.inl (v ⟨r.val + 1, by omega⟩)) (Sum.inr y)
        · left; left; exact ⟨hy, ha1, ha2⟩
        · right; exact ha2
      · left; right; exact ha1
    have hle := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (C r ∪ M1) M2
    have hu2 := Finset.card_union_le (C r) M1
    have hM1 : M1.card = miss (v ⟨r.val, by omega⟩) := rfl
    have hM2 : M2.card = miss (v ⟨r.val + 1, by omega⟩) := rfl
    have : k' + 1 = k - 1 := by omega
    omega
  -- Verify Hall's Marriage Condition on `Fin (k - 1)`!
  have hHall : ∀ I : Finset (Fin (k - 1)), I.card ≤ (I.biUnion C).card := by
    intro I
    by_cases hI0 : I = ∅
    · subst hI0; simp
    · by_cases hsmall : I.card ≤ 2 * q
      · obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.mpr hI0
        have hI_le : I.card ≤ k - 1 := by simpa using Finset.card_le_univ I
        exact le_trans (le_min hsmall hI_le) (le_trans (hC_card r0)
          (Finset.card_le_card (Finset.subset_biUnion_of_mem C hr0)))
      · -- `I.card > 2 * q`: EVERY `y ∈ Y'` belongs to `I.biUnion C`!
        have hY'sub : Y' ⊆ I.biUnion C := by
          intro y hy
          let BadX : Finset (Fin a) := Finset.univ.filter fun x : Fin a => ¬ G.Adj (Sum.inl x) (Sum.inr y)
          have hBadX_le : BadX.card ≤ q := by
            have hd := hdegY y
            have hsplit : (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card + BadX.card = a := by
              rw [← Finset.card_union_of_disjoint]
              · have : (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)) ∪ BadX = Finset.univ := by
                  ext x; simp [BadX, em]
                rw [this, Finset.card_univ, Fintype.card_fin]
              · rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            omega
          let BadR1 := I.filter fun r => v ⟨r.val, by omega⟩ ∈ BadX
          let BadR2 := I.filter fun r => v ⟨r.val + 1, by omega⟩ ∈ BadX
          have hB1 : BadR1.card ≤ BadX.card :=
            Finset.card_le_card_of_injOn (fun r => v ⟨r.val, by omega⟩)
              (fun r hr => Finset.mem_coe.mpr (Finset.mem_filter.mp hr).2)
              (fun r1 _ r2 _ heq => Fin.ext (by have := congrArg Fin.val (hv_inj heq); simpa using this))
          have hB2 : BadR2.card ≤ BadX.card :=
            Finset.card_le_card_of_injOn (fun r => v ⟨r.val + 1, by omega⟩)
              (fun r hr => Finset.mem_coe.mpr (Finset.mem_filter.mp hr).2)
              (fun r1 _ r2 _ heq => Fin.ext (by have := congrArg Fin.val (hv_inj heq); dsimp at this; omega))
          have hne_good : (I \ (BadR1 ∪ BadR2)).Nonempty := by
            have hle_u : (BadR1 ∪ BadR2).card ≤ 2 * q := le_trans (Finset.card_union_le _ _) (by omega)
            have hle_s : I.card ≤ (I \ (BadR1 ∪ BadR2)).card + (BadR1 ∪ BadR2).card := by
              have := Finset.card_sdiff_add_card_inter I (BadR1 ∪ BadR2)
              have := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := BadR1 ∪ BadR2))
              omega
            exact Finset.card_pos.mp (by omega)
          obtain ⟨r, hr⟩ := hne_good
          have hrI := (Finset.mem_sdiff.mp hr).1
          have hrNot := (Finset.mem_sdiff.mp hr).2
          have h1 : G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr y) := by
            by_contra hna; apply hrNot; exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hrI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩⟩)
          have h2 : G.Adj (Sum.inl (v ⟨r.val + 1, by omega⟩)) (Sum.inr y) := by
            by_contra hna; apply hrNot; exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hrI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩⟩)
          exact Finset.mem_biUnion.mpr ⟨r, hrI, Finset.mem_filter.mpr ⟨hy, h1, h2⟩⟩
        have hI_le : I.card ≤ k - 1 := by simpa using Finset.card_le_univ I
        exact le_trans (by omega : I.card ≤ Y'.card) (Finset.card_le_card hY'sub)
  -- Apply Hall's Marriage Theorem!
  obtain ⟨u, hu_inj, hu_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective C).mp hHall
  refine walk_of_bipartite_path hk1 G y1 y2 hy12 v hv_inj u hu_inj ?_ ?_ ?_ ?_ ?_ ?_
  · intro r heq
    have hY := (Finset.mem_filter.mp (hu_mem r)).1
    rw [heq] at hY; exact (Finset.mem_sdiff.mp hY).2 (Finset.mem_insert_self _ _)
  · intro r heq
    have hY := (Finset.mem_filter.mp (hu_mem r)).1
    rw [heq] at hY; exact (Finset.mem_sdiff.mp hY).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · dsimp only [v]; simp only [hseq_first]; exact hi1_adj.symm
  · dsimp only [v]; simp only [hseq_last]; exact hi2_adj
  · intro r; exact (Finset.mem_filter.mp (hu_mem r)).2.1
  · intro r; exact (Finset.mem_filter.mp (hu_mem r)).2.2.symm


/-- The stabilizer subgroup `{g : G | g +ᵥ C = C}` of a finset `C` in an `AddCommGroup`. -/
private def stab {G : Type*} [AddCommGroup G] [DecidableEq G] (C : Finset G) : AddSubgroup G where
  carrier := {g : G | g +ᵥ C = C}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a + b) +ᵥ C = C
    rw [add_vadd, hb, ha]
  neg_mem' {a} ha := by
    change (-a) +ᵥ C = C
    calc (-a) +ᵥ C = (-a) +ᵥ (a +ᵥ C) := by rw [ha]
      _ = (-a + a) +ᵥ C := (add_vadd _ _ _).symm
      _ = C := by simp

private lemma mem_stab_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {C : Finset G} {g : G} :
    g ∈ stab C ↔ g +ᵥ C = C := Iff.rfl

private lemma mem_stab_iff_forall {G : Type*} [AddCommGroup G] [DecidableEq G] {C : Finset G} {g : G} :
    g ∈ stab C ↔ ∀ x ∈ C, g + x ∈ C := by
  constructor
  · intro hg x hx
    have hmem : g + x ∈ g +ᵥ C := Finset.mem_vadd_finset.mpr ⟨x, hx, rfl⟩
    rwa [hg] at hmem
  · intro h
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_vadd_finset])
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_vadd_finset.mp hy
    exact h x hx

private lemma stab_vadd {G : Type*} [AddCommGroup G] [DecidableEq G] (g : G) (C : Finset G) :
    stab (g +ᵥ C) = stab C := by
  ext x; simp only [mem_stab_iff]
  constructor
  · intro hx
    calc x +ᵥ C = (-g) +ᵥ (g +ᵥ (x +ᵥ C)) := by rw [← add_vadd, neg_add_cancel, zero_vadd]
      _ = (-g) +ᵥ (x +ᵥ (g +ᵥ C)) := by rw [vadd_comm g x]
      _ = (-g) +ᵥ (g +ᵥ C) := by rw [hx]
      _ = C := by rw [← add_vadd, neg_add_cancel, zero_vadd]
  · intro hx
    rw [vadd_comm x g, hx]

private lemma stab_union_ge {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G} :
    stab A ⊓ stab B ≤ stab (A ∪ B) := by
  intro g ⟨hA, hB⟩
  rw [mem_stab_iff, Finset.vadd_finset_union, hA, hB]

private noncomputable def subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) : Finset G :=
  Finset.univ.filter (fun x => x ∈ H)

private lemma mem_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (x : G) : x ∈ subgroupFinset H ↔ x ∈ H := by
  simp [subgroupFinset]

private lemma card_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    (subgroupFinset H).card = Fintype.card H := by
  unfold subgroupFinset
  rw [← Fintype.card_subtype]

private lemma card_pos_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    0 < (subgroupFinset H).card :=
  Finset.card_pos.mpr ⟨0, (mem_subgroupFinset H 0).mpr H.zero_mem⟩

private lemma vadd_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) (h : G) (hh : h ∈ H) :
    h +ᵥ (A + subgroupFinset H) = A + subgroupFinset H := by
  change h ∈ stab (A + subgroupFinset H)
  rw [mem_stab_iff_forall]
  intro x hx
  obtain ⟨a, ha, k, hk, rfl⟩ := Finset.mem_add.mp hx
  rw [mem_subgroupFinset] at hk
  refine Finset.mem_add.mpr ⟨a, ha, h + k, (mem_subgroupFinset H _).mpr (H.add_mem hh hk), ?_⟩
  abel

private lemma subset_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) : A ⊆ A + subgroupFinset H := by
  intro a ha
  exact Finset.mem_add.mpr ⟨a, ha, 0, (mem_subgroupFinset H 0).mpr H.zero_mem, add_zero a⟩

private lemma add_subgroupFinset_eq_of_le_stab {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C : Finset G} {H : AddSubgroup G} (hH : H ≤ stab C) :
    C + subgroupFinset H = C := by
  refine Finset.Subset.antisymm ?_ (subset_add_subgroupFinset C H)
  intro y hy
  obtain ⟨c, hc, k, hk, rfl⟩ := Finset.mem_add.mp hy
  rw [mem_subgroupFinset] at hk
  rw [add_comm]
  exact (mem_stab_iff_forall.mp (hH hk)) c hc

private lemma image_quot_add_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) :
    (A + subgroupFinset H).image (QuotientAddGroup.mk' H) = A.image (QuotientAddGroup.mk' H) := by
  ext q; simp only [Finset.mem_image, Finset.mem_add, mem_subgroupFinset]
  constructor
  · rintro ⟨_, ⟨a, ha, k, hk, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    have hk0 : (QuotientAddGroup.mk' H) k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr hk
    rw [map_add, hk0, add_zero]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨a, ha, 0, H.zero_mem, add_zero a⟩, rfl⟩

private lemma card_add_subgroupFinset_eq_quot {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) :
    (A + subgroupFinset H).card =
      (A.image (QuotientAddGroup.mk' H)).card * (subgroupFinset H).card := by
  let π := QuotientAddGroup.mk' H
  let S := A + subgroupFinset H
  have hpart : S = (A.image π).biUnion (fun q => Finset.univ.filter (fun x : G => π x = q)) := by
    ext x; simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_add, mem_subgroupFinset]
    constructor
    · rintro ⟨a, ha, k, hk, rfl⟩
      refine ⟨π a, ⟨a, ha, rfl⟩, ?_⟩
      have hk0 : π k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr hk
      rw [map_add, hk0, add_zero]
    · rintro ⟨q, ⟨a, ha, rfl⟩, hxa⟩
      have hsub : x - a ∈ H := by
        have h0 : QuotientAddGroup.mk (x - a) = (0 : G ⧸ H) := by
          change π (x - a) = 0; rw [map_sub, hxa, sub_self]
        exact (QuotientAddGroup.eq_zero_iff _).mp h0
      exact ⟨a, ha, x - a, hsub, add_sub_cancel a x⟩
  have hdisj : Set.PairwiseDisjoint (A.image π : Set (G ⧸ H))
      (fun q => Finset.univ.filter (fun x : G => π x = q)) := by
    intro q1 _ q2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)
  have hfiber : ∀ q ∈ A.image π,
      (Finset.univ.filter (fun x : G => π x = q)).card = (subgroupFinset H).card := by
    intro q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    have heq : Finset.univ.filter (fun x : G => π x = π a) = a +ᵥ subgroupFinset H := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_vadd_finset,
        mem_subgroupFinset]
      constructor
      · intro hx
        have hmem : x - a ∈ H := by
          have h0 : QuotientAddGroup.mk (x - a) = (0 : G ⧸ H) := by
            change π (x - a) = 0; rw [map_sub, hx, sub_self]
          exact (QuotientAddGroup.eq_zero_iff _).mp h0
        exact ⟨x - a, hmem, add_sub_cancel a x⟩
      · rintro ⟨k, hk, rfl⟩
        change π (a + k) = π a
        have hk0 : π k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr hk
        rw [map_add, hk0, add_zero]
    rw [heq, Finset.card_vadd_finset]
  change S.card = _
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

private lemma card_eq_quot_of_le_stab {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {C : Finset G} {H : AddSubgroup G} (hH : H ≤ stab C) :
    C.card = (C.image (QuotientAddGroup.mk' H)).card * (subgroupFinset H).card := by
  have h := card_add_subgroupFinset_eq_quot C H
  rwa [add_subgroupFinset_eq_of_le_stab hH] at h

private lemma stab_image_quot_trivial {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (C : Finset G) :
    stab (C.image (QuotientAddGroup.mk' (stab C))) = ⊥ := by
  let H := stab C
  let π := QuotientAddGroup.mk' H
  ext q; rw [AddSubgroup.mem_bot, mem_stab_iff_forall]
  constructor
  · intro hq
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    change QuotientAddGroup.mk g = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change g ∈ stab C
    rw [mem_stab_iff_forall]
    intro x hx
    have hmem : π g + π x ∈ C.image π := hq (π x) (Finset.mem_image_of_mem π hx)
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
    have hq' : π (g + x) = π y := by rw [map_add]; exact hy_eq.symm
    have hdiff : (g + x) - y ∈ H := by
      have h0 : QuotientAddGroup.mk ((g + x) - y) = (0 : G ⧸ H) := by
        change π ((g + x) - y) = 0
        rw [map_sub, hq', sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    have := (mem_stab_iff_forall.mp hdiff) y hy
    simpa [sub_add_cancel] using this
  · intro hq; subst hq; intro x hx; simpa using hx

private lemma image_quot_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H : AddSubgroup G) (A B : Finset G) :
    (A + B).image (QuotientAddGroup.mk' H) =
      A.image (QuotientAddGroup.mk' H) + B.image (QuotientAddGroup.mk' H) := by
  let π := QuotientAddGroup.mk' H
  ext q; simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, (map_add π a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add π a b⟩

private lemma card_sdiff_add_subgroupFinset_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U : Finset G) {L K : AddSubgroup G} (hLK : L ≤ K) :
    (U + subgroupFinset L).card ≤ (U + subgroupFinset K).card := by
  refine Finset.card_le_card ?_
  intro x hx
  obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hx
  exact Finset.mem_add.mpr ⟨u, hu, l, (mem_subgroupFinset K l).mpr (hLK ((mem_subgroupFinset L l).mp hl)), rfl⟩

/- ### The 6-Line Coset-Pair Lemma for DeVos's Proof -/

/-- If `D = (A1 + B2) ∪ (A2 + B1)` is a nonempty proper subset of a finite abelian group `G'`
with `stab D = ⊥`, and Kneser's theorem holds for `(A1, B2)` and `(A2, B1)`, then
`|(A1 ∪ B1)| + |(A2 ∪ B2)| <= |G'| + |D| + 1`. -/
private lemma coset_pair_bound {G' : Type*} [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    (A1 B1 A2 B2 : Finset G') (hA1 : A1.Nonempty) (hB2 : B2.Nonempty)
    (hD_ne_univ : (A1 + B2) ∪ (A2 + B1) ≠ Finset.univ)
    (hstabD : stab ((A1 + B2) ∪ (A2 + B1)) = ⊥)
    (hK1 : A1.card + B2.card ≤ (A1 + B2).card + (subgroupFinset (stab (A1 + B2))).card)
    (hK2 : A2.Nonempty → B1.Nonempty →
      A2.card + B1.card ≤ (A2 + B1).card + (subgroupFinset (stab (A2 + B1))).card) :
    (A1 ∪ B1).card + (A2 ∪ B2).card ≤ Fintype.card G' + ((A1 + B2) ∪ (A2 + B1)).card + 1 := by
  let D1 := A1 + B2
  let D2 := A2 + B1
  let D := D1 ∪ D2
  by_cases hB1 : B1 = ∅
  · subst hB1
    obtain ⟨b0, hb0⟩ := hB2
    have hA1_le : A1.card ≤ D.card := by
      calc A1.card = (b0 +ᵥ A1).card := (Finset.card_vadd_finset b0 A1).symm
        _ ≤ D.card := Finset.card_le_card fun x hx => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hx
            exact Finset.mem_union_left _ (Finset.mem_add.mpr ⟨a, ha, b0, hb0, add_comm a b0⟩)
    have h2_le : (A2 ∪ B2).card ≤ Fintype.card G' := Finset.card_le_univ _
    dsimp only [D, D1, D2] at hA1_le
    simp only [Finset.union_empty]; omega
  · by_cases hA2 : A2 = ∅
    · subst hA2
      obtain ⟨a0, ha0⟩ := hA1
      have hB2_le : B2.card ≤ D.card := by
        calc B2.card = (a0 +ᵥ B2).card := (Finset.card_vadd_finset a0 B2).symm
          _ ≤ D.card := Finset.card_le_card fun x hx => by
              obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
              exact Finset.mem_union_left _ (Finset.mem_add.mpr ⟨a0, ha0, b, hb, rfl⟩)
      have h1_le : (A1 ∪ B1).card ≤ Fintype.card G' := Finset.card_le_univ _
      dsimp only [D, D1, D2] at hB2_le
      simp only [Finset.empty_union]; omega
    · have hB1ne : B1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB1
      have hA2ne : A2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA2
      have hK2' := hK2 hA2ne hB1ne
      let L1 := subgroupFinset (stab D1)
      let L2 := subgroupFinset (stab D2)
      -- Pick `z ∉ D`
      have hex_z : ∃ z : G', z ∉ D := by
        by_contra hall; push Not at hall
        exact hD_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨z, hz⟩ := hex_z
      have hz1 : z ∉ D1 := fun h => hz (Finset.mem_union_left _ h)
      have hz2 : z ∉ D2 := fun h => hz (Finset.mem_union_right _ h)
      -- `(z +ᵥ L1) ∪ (z +ᵥ L2)` is disjoint from `D1 ∩ D2`
      have hdisj : Disjoint (D1 ∩ D2) ((z +ᵥ L1) ∪ (z +ᵥ L2)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_inter] at hx1
        rw [Finset.mem_union] at hx2
        rcases hx2 with h1 | h2
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_vadd_finset.mp h1
          have hlS : l ∈ stab D1 := (mem_subgroupFinset _ _).mp hl
          have hneg := (mem_stab_iff_forall.mp ((stab D1).neg_mem hlS)) (z + l) hx1.1
          have heq : -l + (z + l) = z := by abel
          exact hz1 (heq ▸ hneg)
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_vadd_finset.mp h2
          have hlS : l ∈ stab D2 := (mem_subgroupFinset _ _).mp hl
          have hneg := (mem_stab_iff_forall.mp ((stab D2).neg_mem hlS)) (z + l) hx1.2
          have heq : -l + (z + l) = z := by abel
          exact hz2 (heq ▸ hneg)
      -- `(z +ᵥ L1) ∩ (z +ᵥ L2) = {z}` because `stab D1 ⊓ stab D2 ≤ stab D = ⊥`
      have hinter : (z +ᵥ L1) ∩ (z +ᵥ L2) = {z} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_vadd_finset, Finset.mem_singleton,
          L1, L2, mem_subgroupFinset]
        constructor
        · rintro ⟨⟨l1, hl1, rfl⟩, ⟨l2, hl2, h12⟩⟩
          have hl1eq : l2 = l1 := add_left_cancel h12
          subst hl1eq
          have hbot : l2 ∈ stab D := stab_union_ge ⟨hl1, hl2⟩
          rw [hstabD, AddSubgroup.mem_bot] at hbot
          simp [hbot]
        · rintro rfl
          exact ⟨⟨0, (stab D1).zero_mem, add_zero x⟩, ⟨0, (stab D2).zero_mem, add_zero x⟩⟩
      have hun_card : ((z +ᵥ L1) ∪ (z +ᵥ L2)).card + 1 = L1.card + L2.card := by
        have h := Finset.card_union_add_card_inter (z +ᵥ L1) (z +ᵥ L2)
        rw [hinter, Finset.card_singleton, Finset.card_vadd_finset, Finset.card_vadd_finset] at h
        exact h
      have htot : (D1 ∩ D2).card + ((z +ᵥ L1) ∪ (z +ᵥ L2)).card ≤ Fintype.card G' := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hD_card : D.card + (D1 ∩ D2).card = D1.card + D2.card :=
        Finset.card_union_add_card_inter D1 D2
      have hU1 : (A1 ∪ B1).card ≤ A1.card + B1.card := Finset.card_union_le A1 B1
      have hU2 : (A2 ∪ B2).card ≤ A2.card + B2.card := Finset.card_union_le A2 B2
      dsimp only [D, D1, D2, L1, L2] at *
      omega

/- ### Kneser's Addition Theorem -/

/-- **Kneser's Addition Theorem** for all finite abelian groups:
for nonempty `A, B : Finset G` with `H = stab (A + B)`,
`|A + H| + |B + H| <= |A + B| + |H|`. -/
private theorem kneser_strong :
    ∀ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (A B : Finset G), (A + B).card + A.card ≤ N → A.Nonempty → B.Nonempty →
      (A + subgroupFinset (stab (A + B))).card + (B + subgroupFinset (stab (A + B))).card ≤
        (A + B).card + (subgroupFinset (stab (A + B))).card := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro G _ _ _ A B hN hAne hBne
    let H := stab (A + B)
    -- Case 1: `|A| = 1`
    by_cases hA1 : A.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
      have hAB : ({a} + B : Finset G) = a +ᵥ B := by
        ext x; simp [Finset.mem_add, Finset.mem_vadd_finset]
      have hH_eq : H = stab B := by dsimp [H]; rw [hAB, stab_vadd]
      have hAH : ({a} + subgroupFinset H).card = (subgroupFinset H).card := by
        have : ({a} + subgroupFinset H : Finset G) = a +ᵥ subgroupFinset H := by
          ext x; simp [Finset.mem_add, Finset.mem_vadd_finset]
        rw [this, Finset.card_vadd_finset]
      have hBH : B + subgroupFinset H = B :=
        add_subgroupFinset_eq_of_le_stab (le_of_eq hH_eq)
      change ({a} + subgroupFinset H).card + (B + subgroupFinset H).card ≤
        ({a} + B).card + (subgroupFinset H).card
      rw [hAH, hBH, hAB, Finset.card_vadd_finset]; omega
    -- Case 2: `H ≠ ⊥` -> quotient by `H`!
    by_cases hHbot : H ≠ ⊥
    · have hHge2 : 2 ≤ (subgroupFinset H).card := by
        by_contra hlt2
        have hpos := card_pos_subgroupFinset H
        have h1 : (subgroupFinset H).card = 1 := by omega
        apply hHbot; ext x; rw [AddSubgroup.mem_bot]
        constructor
        · intro hx
          have := Finset.card_le_one.mp (by omega : (subgroupFinset H).card ≤ 1)
            x ((mem_subgroupFinset H x).mpr hx) 0 ((mem_subgroupFinset H 0).mpr H.zero_mem)
          exact this
        · rintro rfl; exact H.zero_mem
      let π := QuotientAddGroup.mk' H
      let Aq := A.image π
      let Bq := B.image π
      have hAqne : Aq.Nonempty := hAne.image π
      have hBqne : Bq.Nonempty := hBne.image π
      have hAqBq : Aq + Bq = (A + B).image π := (image_quot_add H A B).symm
      have hAB_pos : 0 < (Aq + Bq).card := (hAqne.add hBqne).card_pos
      have hAB_eq : (A + B).card = (Aq + Bq).card * (subgroupFinset H).card := by
        rw [hAqBq]; exact card_eq_quot_of_le_stab (le_refl H)
      have hAq_le : Aq.card ≤ A.card := Finset.card_image_le
      have hltN : (Aq + Bq).card + Aq.card < N := by
        have h1 : (Aq + Bq).card * 2 ≤ (Aq + Bq).card * (subgroupFinset H).card :=
          Nat.mul_le_mul_left _ hHge2
        omega
      have hstab_q : stab (Aq + Bq) = ⊥ := by
        rw [hAqBq]; exact stab_image_quot_trivial (A + B)
      have hIH := ih ((Aq + Bq).card + Aq.card) hltN (G ⧸ H) Aq Bq (le_refl _) hAqne hBqne
      rw [hstab_q] at hIH
      have hbot_eq : subgroupFinset (⊥ : AddSubgroup (G ⧸ H)) = {0} := by
        ext x; simp [mem_subgroupFinset]
      rw [hbot_eq] at hIH
      have hadd0 : ∀ X : Finset (G ⧸ H), X + ({0} : Finset (G ⧸ H)) = X := fun X => by
        ext x; simp [Finset.mem_add]
      rw [hadd0 Aq, hadd0 Bq, Finset.card_singleton] at hIH
      have hAH_eq : (A + subgroupFinset H).card = Aq.card * (subgroupFinset H).card :=
        card_add_subgroupFinset_eq_quot A H
      have hBH_eq : (B + subgroupFinset H).card = Bq.card * (subgroupFinset H).card :=
        card_add_subgroupFinset_eq_quot B H
      rw [hAH_eq, hBH_eq, hAB_eq, ← Nat.add_mul]
      change (Aq.card + Bq.card) * (subgroupFinset H).card ≤
        (Aq + Bq).card * (subgroupFinset H).card + (subgroupFinset H).card
      calc (Aq.card + Bq.card) * (subgroupFinset H).card
          ≤ ((Aq + Bq).card + 1) * (subgroupFinset H).card := Nat.mul_le_mul_right _ hIH
        _ = (Aq + Bq).card * (subgroupFinset H).card + (subgroupFinset H).card := by ring
    -- Case 3: `H = ⊥` and `|A| >= 2`
    push Not at hHbot
    have hbot_eq : subgroupFinset H = {0} := by
      rw [hHbot]; ext x; simp [mem_subgroupFinset]
    have hadd0 : ∀ X : Finset G, X + ({0} : Finset G) = X := fun X => by
      ext x; simp [Finset.mem_add]
    rw [hbot_eq, hadd0 A, hadd0 B, Finset.card_singleton]
    -- Translate `B` so `0 < |A ∩ B'| < |A|`
    have hA2 : 2 ≤ A.card := by have := hAne.card_pos; omega
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hnot_stabB : a2 - a1 ∉ stab B := by
      intro hmem
      have hABmem : a2 - a1 ∈ H := by
        rw [mem_stab_iff_forall]
        intro x hx; obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
        refine Finset.mem_add.mpr ⟨a, ha, (a2 - a1) + b, mem_stab_iff_forall.mp hmem b hb, ?_⟩
        abel
      rw [hHbot, AddSubgroup.mem_bot] at hABmem
      exact ha12 (sub_eq_zero.mp hABmem).symm
    have hex_b : ∃ b ∈ B, (a2 - a1) + b ∉ B := by
      by_contra hall; push Not at hall
      exact hnot_stabB (mem_stab_iff_forall.mpr hall)
    obtain ⟨b0, hb0, hb0_not⟩ := hex_b
    let gshift := a1 - b0
    let B' := gshift +ᵥ B
    have hB'card : B'.card = B.card := Finset.card_vadd_finset gshift B
    have hAB'eq : A + B' = gshift +ᵥ (A + B) := by
      ext x; simp only [B', Finset.mem_add, Finset.mem_vadd_finset]
      constructor
      · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by change gshift + (a + b) = a + (gshift + b); abel⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨a, ha, gshift + b, ⟨b, hb, rfl⟩, by change a + (gshift + b) = gshift + (a + b); abel⟩
    have hAB'card : (A + B').card = (A + B).card := by rw [hAB'eq, Finset.card_vadd_finset]
    have hstabAB' : stab (A + B') = ⊥ := by rw [hAB'eq, stab_vadd]; exact hHbot
    have hAB'_ne : (A ∩ B').Nonempty :=
      ⟨a1, Finset.mem_inter.mpr ⟨ha1, Finset.mem_vadd_finset.mpr ⟨b0, hb0, by simp [gshift]⟩⟩⟩
    have ha2_notB' : a2 ∉ B' := by
      intro hm; obtain ⟨b, hb, hbeq⟩ := Finset.mem_vadd_finset.mp hm
      have hbe : b = (a2 - a1) + b0 := by
        have : gshift + b = a2 := hbeq
        dsimp [gshift] at this
        calc b = (a2 - a1) + b0 + (a1 - b0 + b - a2) := by abel
          _ = (a2 - a1) + b0 := by rw [this, sub_self, add_zero]
      exact hb0_not (hbe ▸ hb)
    have hAB'_ltA : (A ∩ B').card < A.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun heq => ha2_notB' (Finset.mem_inter.mp (heq ▸ ha2)).2⟩)
    -- Suffices to show `A.card + B'.card <= (A + B').card + 1`
    rw [← hB'card, ← hAB'card]
    -- Define DeVos convergents for `(A, B')`
    let isConv : Finset G → Prop := fun C =>
      C.Nonempty ∧ C ⊆ A + B' ∧
      (A ∩ B').card + ((A ∪ B') + subgroupFinset (stab C)).card ≤
        C.card + (subgroupFinset (stab C)).card
    -- `C0 = (A ∩ B') + (A ∪ B')` is a convergent!
    have hC0_conv : isConv ((A ∩ B') + (A ∪ B')) := by
      let C0 := (A ∩ B') + (A ∪ B')
      have hC0sub : C0 ⊆ A + B' := by
        intro x hx; obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
        rw [Finset.mem_inter] at hu; rw [Finset.mem_union] at hv
        rcases hv with hvA | hvB'
        · exact Finset.mem_add.mpr ⟨v, hvA, u, hu.2, add_comm v u⟩
        · exact Finset.mem_add.mpr ⟨u, hu.1, v, hvB', rfl⟩
      have hC0ne : C0.Nonempty := hAB'_ne.add (hAne.mono Finset.subset_union_left)
      have hlt0 : C0.card + (A ∩ B').card < N := by
        have : C0.card ≤ (A + B').card := Finset.card_le_card hC0sub
        omega
      have hIH0 := ih (C0.card + (A ∩ B').card) hlt0 G (A ∩ B') (A ∪ B') (le_refl _)
        hAB'_ne (hAne.mono Finset.subset_union_left)
      have hle_inter : (A ∩ B').card ≤ ((A ∩ B') + subgroupFinset (stab C0)).card :=
        Finset.card_le_card (subset_add_subgroupFinset _ _)
      exact ⟨hC0ne, hC0sub, le_trans (Nat.add_le_add_right hle_inter _) hIH0⟩
    -- Choose a convergent `C` with minimal `|(stab C)|`
    let P : ℕ → Prop := fun k => ∃ C : Finset G, isConv C ∧ (subgroupFinset (stab C)).card = k
    have hexP : ∃ k, P k := ⟨_, _, hC0_conv, rfl⟩
    obtain ⟨C, hCconv, hKcard_min⟩ := Nat.find_spec hexP
    have hmin_conv : ∀ C' : Finset G, isConv C' →
        (subgroupFinset (stab C)).card ≤ (subgroupFinset (stab C')).card := fun C' hC' => by
      rw [hKcard_min]; exact Nat.find_min' hexP ⟨C', hC', rfl⟩
    let K := stab C
    -- If `K = ⊥`, we are IMMEDIATELY done!
    by_cases hKbot : K = ⊥
    · have hK1 : subgroupFinset K = {0} := by rw [hKbot]; ext x; simp [mem_subgroupFinset]
      have hC_bound := hCconv.2.2
      change (A ∩ B').card + ((A ∪ B') + subgroupFinset K).card ≤ C.card + (subgroupFinset K).card at hC_bound
      rw [hK1, hadd0 (A ∪ B'), Finset.card_singleton] at hC_bound
      have hC_le : C.card ≤ (A + B').card := Finset.card_le_card hCconv.2.1
      have hiu : (A ∪ B').card + (A ∩ B').card = A.card + B'.card :=
        Finset.card_union_add_card_inter A B'
      omega
    -- Otherwise `K ≠ ⊥`: derive contradiction by building a convergent `C' = C ∪ D` with `stab C' = L < K`!
    · exfalso
      have hK_not_stab : ¬ (K ≤ stab (A + B')) := by
        rw [hstabAB']; intro hle; apply hKbot; exact le_antisymm hle bot_le
      -- Pick `a ∈ A, b ∈ B'` such that `(a + b) +ᵥ K ⊈ A + B'`
      have hex_ab : ∃ a ∈ A, ∃ b ∈ B', ∃ k ∈ K, k + (a + b) ∉ A + B' := by
        by_contra hall; push Not at hall
        apply hK_not_stab; intro k hk
        rw [mem_stab_iff_forall]
        intro x hx; obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
        exact hall a ha b hb k hk
      obtain ⟨a, ha, b, hb, k0, hk0, hnotAB⟩ := hex_ab
      let Kf := subgroupFinset K
      let cosA := a +ᵥ Kf
      let cosB := b +ᵥ Kf
      let cosAB := (a + b) +ᵥ Kf
      let Aa := A ∩ cosA
      let Ba := B' ∩ cosA
      let Ab := A ∩ cosB
      let Bb := B' ∩ cosB
      have hAa_ne : Aa.Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_vadd_finset.mpr ⟨0, (mem_subgroupFinset K 0).mpr K.zero_mem, add_zero a⟩⟩⟩
      have hBb_ne : Bb.Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hb, Finset.mem_vadd_finset.mpr ⟨0, (mem_subgroupFinset K 0).mpr K.zero_mem, add_zero b⟩⟩⟩
      let D := (Aa + Bb) ∪ (Ab + Ba)
      have hD_ne : D.Nonempty := (hAa_ne.add hBb_ne).mono Finset.subset_union_left
      have hD_sub_AB : D ⊆ A + B' := by
        intro x hx; rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp h1
          exact Finset.mem_add.mpr ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, rfl⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp h2
          exact Finset.mem_add.mpr ⟨u, (Finset.mem_inter.mp hu).1, v, (Finset.mem_inter.mp hv).1, rfl⟩
      have hD_sub_cosAB : D ⊆ cosAB := by
        intro x hx; rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp h1
          obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
          obtain ⟨kv, hkv, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hv).2
          refine Finset.mem_vadd_finset.mpr ⟨ku + kv, (mem_subgroupFinset K _).mpr
            (K.add_mem ((mem_subgroupFinset K _).mp hku) ((mem_subgroupFinset K _).mp hkv)),
            by change (a + b) + (ku + kv) = (a + ku) + (b + kv); abel⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp h2
          obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
          obtain ⟨kv, hkv, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hv).2
          refine Finset.mem_vadd_finset.mpr ⟨ku + kv, (mem_subgroupFinset K _).mpr
            (K.add_mem ((mem_subgroupFinset K _).mp hku) ((mem_subgroupFinset K _).mp hkv)),
            by change (a + b) + (ku + kv) = (b + ku) + (a + kv); abel⟩
      have hcosAB_not_sub : k0 + (a + b) ∈ cosAB ∧ k0 + (a + b) ∉ D :=
        ⟨Finset.mem_vadd_finset.mpr ⟨k0, (mem_subgroupFinset K _).mpr hk0, add_comm _ _⟩,
         fun hm => hnotAB (hD_sub_AB hm)⟩
      have hD_lt_K : D.card < Kf.card := by
        have hss : D ⊂ cosAB := Finset.ssubset_iff_subset_ne.mpr
          ⟨hD_sub_cosAB, fun heq => hcosAB_not_sub.2 (heq ▸ hcosAB_not_sub.1)⟩
        have hlt := Finset.card_lt_card hss
        rwa [Finset.card_vadd_finset] at hlt
      -- `C` is disjoint from `cosAB` (hence disjoint from `D`!)
      have hC_disj_cosAB : Disjoint C cosAB := by
        rw [Finset.disjoint_left]; intro x hxC hxcos
        obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.mp hxcos
        have hkK : k ∈ K := (mem_subgroupFinset K k).mp hk
        have hdiff : k0 - k ∈ K := K.sub_mem hk0 hkK
        have hinC : (k0 - k) + (a + b + k) ∈ C := (mem_stab_iff_forall.mp hdiff) (a + b + k) hxC
        have heq : (k0 - k) + (a + b + k) = k0 + (a + b) := by abel
        exact hnotAB (hCconv.2.1 (heq ▸ hinC))
      have hC_disj_D : Disjoint C D := Finset.disjoint_of_subset_right hD_sub_cosAB hC_disj_cosAB
      let C' := C ∪ D
      let L := stab D
      have hL_le_K : L ≤ K := by
        intro g hg
        obtain ⟨d, hd⟩ := hD_ne
        have hd_cos : d ∈ cosAB := hD_sub_cosAB hd
        have hgd_cos : g + d ∈ cosAB := hD_sub_cosAB (mem_stab_iff_forall.mp hg d hd)
        obtain ⟨k1, hk1, h1⟩ := Finset.mem_vadd_finset.mp hd_cos
        obtain ⟨k2, hk2, h2⟩ := Finset.mem_vadd_finset.mp hgd_cos
        have hg_eq : g = k2 - k1 := by
          have h1' : a + b + k1 = d := h1
          have h2' : a + b + k2 = g + d := h2
          have : g + (a + b + k1) = a + b + k2 := by rw [h1', h2']
          calc g = k2 - k1 + (g + (a + b + k1) - (a + b + k2)) := by abel
            _ = k2 - k1 := by rw [this, sub_self, add_zero]
        rw [hg_eq]
        exact K.sub_mem ((mem_subgroupFinset K _).mp hk2) ((mem_subgroupFinset K _).mp hk1)
      have hL_lt_K : (subgroupFinset L).card < Kf.card := by
        obtain ⟨d, hd⟩ := hD_ne
        have hsub : d +ᵥ subgroupFinset L ⊆ D := by
          intro x hx; obtain ⟨l, hl, rfl⟩ := Finset.mem_vadd_finset.mp hx
          change d + l ∈ D
          rw [add_comm]; exact (mem_stab_iff_forall.mp ((mem_subgroupFinset L l).mp hl)) d hd
        have hle := Finset.card_le_card hsub
        rw [Finset.card_vadd_finset] at hle; omega
      -- Prove `stab C' = L`!
      have hstabC' : stab C' = L := by
        apply le_antisymm
        · intro g hg
          -- Show `g ∈ K` because `cosAB` is the unique `K`-coset with `0 < |C' ∩ cos| < |K|`!
          have hgK : g ∈ K := by
            by_contra hgNotK
            have hdisj_cos : Disjoint cosAB (g +ᵥ cosAB) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              obtain ⟨k1, hk1, rfl⟩ := Finset.mem_vadd_finset.mp hx1
              obtain ⟨y, hy, hyx⟩ := Finset.mem_vadd_finset.mp hx2
              obtain ⟨k2, hk2, rfl⟩ := Finset.mem_vadd_finset.mp hy
              have hgeq : g = k1 - k2 := by
                have : g + (a + b + k2) = a + b + k1 := hyx
                calc g = k1 - k2 + (g + (a + b + k2) - (a + b + k1)) := by abel
                  _ = k1 - k2 := by rw [this, sub_self, add_zero]
              exact hgNotK (hgeq ▸ K.sub_mem ((mem_subgroupFinset K _).mp hk1) ((mem_subgroupFinset K _).mp hk2))
            -- `g +ᵥ D ⊆ C' ∩ (g +ᵥ cosAB) = C ∩ (g +ᵥ cosAB)`
            have hsubC : g +ᵥ D ⊆ C := by
              intro x hx
              have hxC' : x ∈ C' := by
                have : x ∈ g +ᵥ C' := Finset.vadd_finset_subset_vadd_finset Finset.subset_union_right hx
                rwa [mem_stab_iff.mp hg] at this
              have hxNotD : x ∉ D := fun hxD =>
                Finset.disjoint_left.mp hdisj_cos (hD_sub_cosAB hxD)
                  (Finset.vadd_finset_subset_vadd_finset hD_sub_cosAB hx)
              rcases Finset.mem_union.mp hxC' with hc | hd
              · exact hc
              · exact absurd hd hxNotD
            obtain ⟨d, hd⟩ := hD_ne
            have hgdC : g + d ∈ C := hsubC (Finset.mem_vadd_finset.mpr ⟨d, hd, rfl⟩)
            -- Since `C` is `K`-periodic, ALL of `g +ᵥ cosAB` lies in `C ⊆ C'`!
            have hall_cos : g +ᵥ cosAB ⊆ C := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := Finset.mem_vadd_finset.mp hx
              obtain ⟨ky, hky, rfl⟩ := Finset.mem_vadd_finset.mp hy
              obtain ⟨kd, hkd, hdeq⟩ := Finset.mem_vadd_finset.mp (hD_sub_cosAB hd)
              have hdiff : ky - kd ∈ K :=
                K.sub_mem ((mem_subgroupFinset K _).mp hky) ((mem_subgroupFinset K _).mp hkd)
              have hmem := (mem_stab_iff_forall.mp hdiff) (g + d) hgdC
              have hdeq' : a + b + kd = d := hdeq
              have heq : (ky - kd) + (g + d) = g + (a + b + ky) := by rw [← hdeq']; abel
              change g + (a + b + ky) ∈ C; exact heq ▸ hmem
            -- Then `cosAB = (-g) +ᵥ (g +ᵥ cosAB) ⊆ (-g) +ᵥ C' = C'`, so `cosAB ⊆ D`!
            have hcos_sub_C' : cosAB ⊆ C' := by
              intro x hx
              have hgx : g + x ∈ C' := Finset.mem_union_left _ (hall_cos (Finset.mem_vadd_finset.mpr ⟨x, hx, rfl⟩))
              have hneg := (mem_stab_iff_forall.mp ((stab C').neg_mem hg)) (g + x) hgx
              simpa using hneg
            have hcos_sub_D : cosAB ⊆ D := fun x hx =>
              (Finset.mem_union.mp (hcos_sub_C' hx)).resolve_left
                (fun hxC => Finset.disjoint_left.mp hC_disj_cosAB hxC hx)
            exact hcosAB_not_sub.2 (hcos_sub_D hcosAB_not_sub.1)
          -- Now `g ∈ K`, so `g` stabilizes `C`, hence `g` stabilizes `D = C' \ C`!
          rw [mem_stab_iff_forall]; intro d hd
          have hgdC' : g + d ∈ C' := (mem_stab_iff_forall.mp hg) d (Finset.mem_union_right _ hd)
          have hgdNotC : g + d ∉ C := fun hm =>
            Finset.disjoint_left.mp hC_disj_D
              (by simpa using (mem_stab_iff_forall.mp (K.neg_mem hgK)) (g + d) hm) hd
          exact (Finset.mem_union.mp hgdC').resolve_left hgdNotC
        · intro g hg
          exact stab_union_ge ⟨hL_le_K hg, hg⟩
      -- Now prove `C'` is a convergent!
      -- We need `((A ∪ B') + Lf).card + Kf.card <= ((A ∪ B') + Kf).card + D.card + Lf.card`!
      let Lf := subgroupFinset L
      let U := A ∪ B'
      have hcosA_sub_UK : cosA ⊆ U + Kf := by
        intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.mp hx
        exact Finset.mem_add.mpr ⟨a, Finset.mem_union_left _ ha, k, hk, rfl⟩
      have hcosB_sub_UK : cosB ⊆ U + Kf := by
        intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.mp hx
        exact Finset.mem_add.mpr ⟨b, Finset.mem_union_right _ hb, k, hk, rfl⟩
      have hUL_sub_UK : U + Lf ⊆ U + Kf := by
        intro x hx; obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hx
        exact Finset.mem_add.mpr ⟨u, hu, l, (mem_subgroupFinset K _).mpr (hL_le_K ((mem_subgroupFinset L _).mp hl)), rfl⟩
      have hUL_inter_cos : ∀ (c : G), (U + Lf) ∩ (c +ᵥ Kf) = (U ∩ (c +ᵥ Kf)) + Lf := by
        intro c; ext x; simp only [Finset.mem_inter, Finset.mem_add, Finset.mem_vadd_finset,
          Kf, Lf, mem_subgroupFinset]
        constructor
        · rintro ⟨⟨u, hu, l, hl, rfl⟩, ⟨k, hk, hceq⟩⟩
          have hceq' : c + k = u + l := hceq
          refine ⟨u, ⟨hu, k - l, K.sub_mem hk (hL_le_K hl), ?_⟩, l, hl, rfl⟩
          change c + (k - l) = u
          calc c + (k - l) = (c + k) - l := by abel
            _ = (u + l) - l := by rw [hceq']
            _ = u := add_sub_cancel_right u l
        · rintro ⟨u, ⟨hu, k, hk, rfl⟩, l, hl, rfl⟩
          exact ⟨⟨c +ᵥ k, hu, l, hl, rfl⟩, ⟨k + l, K.add_mem hk (hL_le_K hl),
            by change c + (k + l) = (c + k) + l; abel⟩⟩
      have hmain_gap : (U + Lf).card + Kf.card ≤ (U + Kf).card + D.card + Lf.card := by
        by_cases hsame : cosA = cosB
        · -- Subcase A: `cosA = cosB`, so `Aa = Ab`, `Ba = Bb`, `D = Aa + Bb`!
          have hD_eq : D = Aa + Bb := by
            have h1 : Ab = Aa := by dsimp [Ab, Aa]; rw [← hsame]
            have h2 : Ba = Bb := by dsimp [Ba, Bb]; rw [← hsame]
            dsimp [D]; rw [h1, h2, Finset.union_idempotent]
          have hlt_D : (Aa + Bb).card + Aa.card < N := by
            have h1 : (Aa + Bb).card ≤ D.card := Finset.card_le_card Finset.subset_union_left
            have hCpos := hCconv.1.card_pos
            have hCD : C.card + D.card ≤ (A + B').card := by
              rw [← Finset.card_union_of_disjoint hC_disj_D]
              exact Finset.card_le_card (Finset.union_subset hCconv.2.1 hD_sub_AB)
            have hAa_le : Aa.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
            omega
          have hIH_D := ih ((Aa + Bb).card + Aa.card) hlt_D G Aa Bb (le_refl _) hAa_ne hBb_ne
          rw [← hD_eq] at hIH_D
          have hUcos : (U ∩ cosA) + Lf = (Aa + Lf) ∪ (Bb + Lf) := by
            have h1 : U ∩ cosA = Aa ∪ Bb := by
              dsimp [U, Aa, Bb]; rw [← hsame, Finset.union_inter_distrib_right]
            rw [h1, Finset.union_add]
          have hsplit_UK : (U + Kf).card = ((U + Kf) \ cosA).card + Kf.card := by
            have h1 := Finset.card_sdiff_add_card_eq_card hcosA_sub_UK
            rw [Finset.card_vadd_finset] at h1; exact h1.symm
          have hsplit_UL : (U + Lf).card = ((U + Lf) \ cosA).card + ((U + Lf) ∩ cosA).card :=
            (Finset.card_sdiff_add_card_inter _ _).symm
          have hrest_le : ((U + Lf) \ cosA).card ≤ ((U + Kf) \ cosA).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff hUL_sub_UK (le_refl _))
          have hcos_le : ((U + Lf) ∩ cosA).card ≤ (Aa + Lf).card + (Bb + Lf).card := by
            rw [hUL_inter_cos, hUcos]; exact Finset.card_union_le _ _
          change (Aa + Lf).card + (Bb + Lf).card ≤ D.card + Lf.card at hIH_D
          omega
        · -- Subcase B: `cosA ≠ cosB` -> `cosA` and `cosB` are disjoint!
          have hdisjAB_cos : Disjoint cosA cosB := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            apply hsame
            obtain ⟨k1, hk1, h1⟩ := Finset.mem_vadd_finset.mp hx1
            obtain ⟨k2, hk2, h2⟩ := Finset.mem_vadd_finset.mp hx2
            have hab_K : a - b ∈ K := by
              have : a + k1 = b + k2 := h1.trans h2.symm
              have heq : a - b = k2 - k1 := by
                calc a - b = k2 - k1 + ((a + k1) - (b + k2)) := by abel
                  _ = k2 - k1 := by rw [this, sub_self, add_zero]
              rw [heq]; exact K.sub_mem ((mem_subgroupFinset K _).mp hk2) ((mem_subgroupFinset K _).mp hk1)
            ext y; simp only [cosA, cosB, Finset.mem_vadd_finset, Kf, mem_subgroupFinset]
            constructor
            · rintro ⟨k, hk, rfl⟩
              exact ⟨(a - b) + k, K.add_mem hab_K hk, by change b + ((a - b) + k) = a + k; abel⟩
            · rintro ⟨k, hk, rfl⟩
              exact ⟨k - (a - b), K.sub_mem hk hab_K, by change a + (k - (a - b)) = b + k; abel⟩
          -- Split `U + Kf` and `U + Lf` along `cosA ∪ cosB`!
          have hcosAB_sub_UK : cosA ∪ cosB ⊆ U + Kf := Finset.union_subset hcosA_sub_UK hcosB_sub_UK
          have hsplit_UK : (U + Kf).card = ((U + Kf) \ (cosA ∪ cosB)).card + 2 * Kf.card := by
            have h1 := Finset.card_sdiff_add_card_eq_card hcosAB_sub_UK
            rw [Finset.card_union_of_disjoint hdisjAB_cos, Finset.card_vadd_finset,
              Finset.card_vadd_finset, ← two_mul] at h1
            exact h1.symm
          have hsplit_UL : (U + Lf).card =
              ((U + Lf) \ (cosA ∪ cosB)).card + ((U + Lf) ∩ cosA).card + ((U + Lf) ∩ cosB).card := by
            have h1 := Finset.card_sdiff_add_card_inter (U + Lf) (cosA ∪ cosB)
            rw [Finset.inter_union_distrib_left,
              Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
                (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjAB_cos))] at h1
            omega
          have hrest_le : ((U + Lf) \ (cosA ∪ cosB)).card ≤ ((U + Kf) \ (cosA ∪ cosB)).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff hUL_sub_UK (le_refl _))
          -- Apply `coset_pair_bound` on the quotient group `K ⧸ L_in_K`!
          let L_in_K : AddSubgroup K := L.comap K.subtype
          let qK := QuotientAddGroup.mk' L_in_K
          -- Shift `Aa, Ba` into `K` via `-a`, `Ab, Bb` into `K` via `-b`, `D` into `K` via `-(a+b)`!
          let liftK : ∀ (c : G) (X : Finset G), X ⊆ c +ᵥ Kf → Finset K := fun c X hX =>
            Finset.univ.filter (fun k : K => c + k.val ∈ X)
          have hlift_card : ∀ (c : G) (X : Finset G) (hX : X ⊆ c +ᵥ Kf),
              (liftK c X hX).card = X.card := by
            intro c X hX
            refine Finset.card_bij (fun k _ => c + k.val) ?_ ?_ ?_
            · intro k hk; exact (Finset.mem_filter.mp hk).2
            · intro k1 _ k2 _ heq; exact Subtype.ext (add_left_cancel heq)
            · intro x hx
              obtain ⟨k, hk, rfl⟩ := Finset.mem_vadd_finset.mp (hX hx)
              exact ⟨⟨k, (mem_subgroupFinset K k).mp hk⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          have hlift_mem : ∀ (c : G) (X : Finset G) (hX : X ⊆ c +ᵥ Kf) (k : K),
              k ∈ liftK c X hX ↔ c + k.val ∈ X := fun c X hX k => by
            simp [liftK]
          let AaK := liftK a Aa Finset.inter_subset_right
          let BaK := liftK a Ba Finset.inter_subset_right
          let AbK := liftK b Ab Finset.inter_subset_right
          let BbK := liftK b Bb Finset.inter_subset_right
          let DK := liftK (a + b) D hD_sub_cosAB
          have hDK_eq : DK = (AaK + BbK) ∪ (AbK + BaK) := by
            ext k; dsimp only [DK, AaK, BaK, AbK, BbK]
            simp only [Finset.mem_union, Finset.mem_add, hlift_mem, D]
            constructor
            · rintro (h1 | h2)
              · left
                obtain ⟨u, hu, v, hv, huv⟩ := h1
                obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
                obtain ⟨kv, hkv, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hv).2
                refine ⟨⟨ku, (mem_subgroupFinset K _).mp hku⟩, hu,
                  ⟨kv, (mem_subgroupFinset K _).mp hkv⟩, hv, Subtype.ext ?_⟩
                change ku + kv = k.val
                have : a + ku + (b + kv) = a + b + k.val := huv
                calc ku + kv = k.val + ((a + ku + (b + kv)) - (a + b + k.val)) := by abel
                  _ = k.val := by rw [this, sub_self, add_zero]
              · right
                obtain ⟨u, hu, v, hv, huv⟩ := h2
                obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
                obtain ⟨kv, hkv, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hv).2
                refine ⟨⟨ku, (mem_subgroupFinset K _).mp hku⟩, hu,
                  ⟨kv, (mem_subgroupFinset K _).mp hkv⟩, hv, Subtype.ext ?_⟩
                change ku + kv = k.val
                have : b + ku + (a + kv) = a + b + k.val := huv
                calc ku + kv = k.val + ((b + ku + (a + kv)) - (a + b + k.val)) := by abel
                  _ = k.val := by rw [this, sub_self, add_zero]
            · rintro (⟨k1, hk1, k2, hk2, rfl⟩ | ⟨k1, hk1, k2, hk2, rfl⟩)
              · left; exact ⟨a + k1.val, hk1, b + k2.val, hk2, by change _ = a + b + (k1.val + k2.val); abel⟩
              · right; exact ⟨b + k1.val, hk1, a + k2.val, hk2, by change _ = a + b + (k1.val + k2.val); abel⟩
          have hstabDK : stab DK = L_in_K := by
            ext k; dsimp only [DK]
            simp only [L_in_K, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
              mem_stab_iff_forall, hlift_mem, L]
            constructor
            · intro hk x hx
              obtain ⟨kx, hkx, rfl⟩ := Finset.mem_vadd_finset.mp (hD_sub_cosAB hx)
              have h1 := hk ⟨kx, (mem_subgroupFinset K _).mp hkx⟩ hx
              change a + b + (k.val + kx) ∈ D at h1
              have heq : k.val + (a + b + kx) = a + b + (k.val + kx) := by abel
              exact heq ▸ h1
            · intro hk x hx
              have h1 := hk (a + b + x.val) hx
              have heq : k.val + (a + b + x.val) = a + b + (k + x).val := by
                change k.val + (a + b + x.val) = a + b + (k.val + x.val); abel
              exact heq ▸ h1
          have hLf_eq_LinK : (subgroupFinset L_in_K).card = Lf.card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; exact (mem_subgroupFinset L k.val).mpr ((mem_subgroupFinset L_in_K k).mp hk)
            · intro k1 _ k2 _ h; exact Subtype.ext h
            · intro l hl
              have hlL : l ∈ L := (mem_subgroupFinset L l).mp hl
              exact ⟨⟨l, hL_le_K hlL⟩, (mem_subgroupFinset L_in_K _).mpr hlL, rfl⟩
          -- Project into `G' := K ⧸ L_in_K`!
          let A1q := AaK.image qK
          let B1q := BaK.image qK
          let A2q := AbK.image qK
          let B2q := BbK.image qK
          have hA1q_ne : A1q.Nonempty := by
            have hpos : 0 < AaK.card := by rw [hlift_card a Aa Finset.inter_subset_right]; exact hAa_ne.card_pos
            exact (Finset.card_pos.mp hpos).image qK
          have hB2q_ne : B2q.Nonempty := by
            have hpos : 0 < BbK.card := by rw [hlift_card b Bb Finset.inter_subset_right]; exact hBb_ne.card_pos
            exact (Finset.card_pos.mp hpos).image qK
          have hDq_eq : (A1q + B2q) ∪ (A2q + B1q) = DK.image qK := by
            rw [hDK_eq, Finset.image_union, image_quot_add, image_quot_add]
          have hDq_ne_univ : (A1q + B2q) ∪ (A2q + B1q) ≠ Finset.univ := by
            rw [hDq_eq]; intro heq
            have h1 := card_eq_quot_of_le_stab (C := DK) (H := L_in_K) (le_of_eq hstabDK.symm)
            rw [heq, Finset.card_univ, card_subgroupFinset, ← Nat.card_eq_fintype_card,
              ← Nat.card_eq_fintype_card,
              ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L_in_K,
              Nat.card_eq_fintype_card, ← card_subgroupFinset K,
              hlift_card (a + b) D hD_sub_cosAB] at h1
            change D.card = Kf.card at h1; omega
          have hstabDq : stab ((A1q + B2q) ∪ (A2q + B1q)) = ⊥ := by
            rw [hDq_eq]
            ext q
            obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L_in_K q
            rw [AddSubgroup.mem_bot, mem_stab_iff_forall]
            constructor
            · intro hx
              have hx' : x ∈ stab DK := by
                rw [mem_stab_iff_forall]; intro y hy
                have hmem : qK x + qK y ∈ DK.image qK := hx (qK y) (Finset.mem_image_of_mem qK hy)
                obtain ⟨z, hz, hqz⟩ := Finset.mem_image.mp hmem
                have hdiff : x + y - z ∈ L_in_K := by
                  have hq' : qK (x + y) = qK z := by rw [map_add]; exact hqz.symm
                  have h1 : -z + (x + y) ∈ L_in_K := (QuotientAddGroup.eq).mp hq'.symm
                  convert h1 using 1; abel
                have hstab_in : x + y - z ∈ stab DK := hstabDK.symm ▸ hdiff
                have := (mem_stab_iff_forall (C := DK)).mp hstab_in z hz
                convert this using 1; abel
              have : x ∈ L_in_K := hstabDK ▸ hx'
              exact (QuotientAddGroup.eq_zero_iff x).mpr this
            · intro hx y hy
              rw [hx, zero_add]; exact hy
          have hDq_lt_AB : (DK.image qK).card < (A + B').card := by
            have h1 : (DK.image qK).card ≤ DK.card := Finset.card_image_le
            rw [hlift_card (a + b) D hD_sub_cosAB] at h1
            have hCpos := hCconv.1.card_pos
            have hCD : C.card + D.card ≤ (A + B').card := by
              rw [← Finset.card_union_of_disjoint hC_disj_D]
              exact Finset.card_le_card (Finset.union_subset hCconv.2.1 hD_sub_AB)
            omega
          have hK1q : A1q.card + B2q.card ≤ (A1q + B2q).card + (subgroupFinset (stab (A1q + B2q))).card := by
            have hlt1 : (A1q + B2q).card + A1q.card < N := by
              have h1 : (A1q + B2q).card ≤ (DK.image qK).card := by
                rw [← hDq_eq]; exact Finset.card_le_card Finset.subset_union_left
              have h2 : A1q.card ≤ A.card := by
                calc A1q.card ≤ AaK.card := Finset.card_image_le
                  _ = Aa.card := hlift_card a Aa Finset.inter_subset_right
                  _ ≤ A.card := Finset.card_le_card Finset.inter_subset_left
              omega
            have hIH1 := ih ((A1q + B2q).card + A1q.card) hlt1 (K ⧸ L_in_K) A1q B2q (le_refl _) hA1q_ne hB2q_ne
            have hle1 : A1q.card ≤ (A1q + subgroupFinset (stab (A1q + B2q))).card :=
              Finset.card_le_card (subset_add_subgroupFinset _ _)
            have hle2 : B2q.card ≤ (B2q + subgroupFinset (stab (A1q + B2q))).card :=
              Finset.card_le_card (subset_add_subgroupFinset _ _)
            omega
          have hK2q : A2q.Nonempty → B1q.Nonempty →
              A2q.card + B1q.card ≤ (A2q + B1q).card + (subgroupFinset (stab (A2q + B1q))).card := by
            intro hA2qne hB1qne
            have hlt2 : (A2q + B1q).card + A2q.card < N := by
              have h1 : (A2q + B1q).card ≤ (DK.image qK).card := by
                rw [← hDq_eq]; exact Finset.card_le_card Finset.subset_union_right
              have h2 : A2q.card ≤ A.card := by
                calc A2q.card ≤ AbK.card := Finset.card_image_le
                  _ = Ab.card := hlift_card b Ab Finset.inter_subset_right
                  _ ≤ A.card := Finset.card_le_card Finset.inter_subset_left
              omega
            have hIH2 := ih ((A2q + B1q).card + A2q.card) hlt2 (K ⧸ L_in_K) A2q B1q (le_refl _) hA2qne hB1qne
            have hle1 : A2q.card ≤ (A2q + subgroupFinset (stab (A2q + B1q))).card :=
              Finset.card_le_card (subset_add_subgroupFinset _ _)
            have hle2 : B1q.card ≤ (B1q + subgroupFinset (stab (A2q + B1q))).card :=
              Finset.card_le_card (subset_add_subgroupFinset _ _)
            omega
          have hpair := coset_pair_bound A1q B1q A2q B2q hA1q_ne hB2q_ne hDq_ne_univ hstabDq hK1q hK2q
          rw [hDq_eq] at hpair
          -- Multiply `hpair` by `|L|` and connect to `((U + Lf) ∩ cosA).card` and `((U + Lf) ∩ cosB).card`!
          have hcard_K_mul : Fintype.card (K ⧸ L_in_K) * Lf.card = Kf.card := by
            rw [← hLf_eq_LinK, card_subgroupFinset, ← Nat.card_eq_fintype_card,
              ← Nat.card_eq_fintype_card,
              ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L_in_K,
              Nat.card_eq_fintype_card, ← card_subgroupFinset K]
          have hcard_D_mul : (DK.image qK).card * Lf.card = D.card := by
            rw [← hLf_eq_LinK, ← card_eq_quot_of_le_stab (le_of_eq hstabDK.symm),
              hlift_card (a + b) D hD_sub_cosAB]
          have hcard_Ua_mul : ((U + Lf) ∩ cosA).card = (A1q ∪ B1q).card * Lf.card := by
            rw [hUL_inter_cos, ← hLf_eq_LinK]
            have hsubA : (U ∩ cosA) + Lf ⊆ cosA := by
              intro x hx; obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hx
              obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
              exact Finset.mem_vadd_finset.mpr ⟨ku + l, (mem_subgroupFinset K _).mpr
                (K.add_mem ((mem_subgroupFinset K _).mp hku) (hL_le_K ((mem_subgroupFinset L _).mp hl))),
                by change a + (ku + l) = (a + ku) + l; abel⟩
            rw [← hlift_card a ((U ∩ cosA) + Lf) hsubA]
            have hlift_eq : liftK a ((U ∩ cosA) + Lf) hsubA = (AaK ∪ BaK) + subgroupFinset L_in_K := by
              ext k; dsimp only [AaK, BaK]
              simp only [hlift_mem, Finset.mem_add, Finset.mem_union, mem_subgroupFinset,
                L_in_K, AddSubgroup.mem_comap, AddSubgroup.coe_subtype, Lf, U, Aa, Ba, Finset.mem_inter]
              constructor
              · rintro ⟨u, ⟨huAB, huCos⟩, l, hlL, hul⟩
                obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp huCos
                refine ⟨⟨ku, (mem_subgroupFinset K _).mp hku⟩, ?_, ⟨l, hL_le_K hlL⟩, hlL, Subtype.ext ?_⟩
                · rcases huAB with huA | huB
                  · left; exact ⟨huA, huCos⟩
                  · right; exact ⟨huB, huCos⟩
                · change ku + l = k.val
                  have : a + ku + l = a + k.val := hul
                  calc ku + l = k.val + ((a + ku + l) - (a + k.val)) := by abel
                    _ = k.val := by rw [this, sub_self, add_zero]
              · rintro ⟨k1, hk1, k2, hk2, rfl⟩
                refine ⟨a + k1.val, ?_, k2.val, hk2, by change _ = a + (k1.val + k2.val); abel⟩
                rcases hk1 with h1 | h1
                · exact ⟨Or.inl h1.1, h1.2⟩
                · exact ⟨Or.inr h1.1, h1.2⟩
            rw [hlift_eq, card_add_subgroupFinset_eq_quot, Finset.image_union]
          have hcard_Ub_mul : ((U + Lf) ∩ cosB).card = (A2q ∪ B2q).card * Lf.card := by
            rw [hUL_inter_cos, ← hLf_eq_LinK]
            have hsubB : (U ∩ cosB) + Lf ⊆ cosB := by
              intro x hx; obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hx
              obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hu).2
              exact Finset.mem_vadd_finset.mpr ⟨ku + l, (mem_subgroupFinset K _).mpr
                (K.add_mem ((mem_subgroupFinset K _).mp hku) (hL_le_K ((mem_subgroupFinset L _).mp hl))),
                by change b + (ku + l) = (b + ku) + l; abel⟩
            rw [← hlift_card b ((U ∩ cosB) + Lf) hsubB]
            have hlift_eq : liftK b ((U ∩ cosB) + Lf) hsubB = (AbK ∪ BbK) + subgroupFinset L_in_K := by
              ext k; dsimp only [AbK, BbK]
              simp only [hlift_mem, Finset.mem_add, Finset.mem_union, mem_subgroupFinset,
                L_in_K, AddSubgroup.mem_comap, AddSubgroup.coe_subtype, Lf, U, Ab, Bb, Finset.mem_inter]
              constructor
              · rintro ⟨u, ⟨huAB, huCos⟩, l, hlL, hul⟩
                obtain ⟨ku, hku, rfl⟩ := Finset.mem_vadd_finset.mp huCos
                refine ⟨⟨ku, (mem_subgroupFinset K _).mp hku⟩, ?_, ⟨l, hL_le_K hlL⟩, hlL, Subtype.ext ?_⟩
                · rcases huAB with huA | huB
                  · left; exact ⟨huA, huCos⟩
                  · right; exact ⟨huB, huCos⟩
                · change ku + l = k.val
                  have : b + ku + l = b + k.val := hul
                  calc ku + l = k.val + ((b + ku + l) - (b + k.val)) := by abel
                    _ = k.val := by rw [this, sub_self, add_zero]
              · rintro ⟨k1, hk1, k2, hk2, rfl⟩
                refine ⟨b + k1.val, ?_, k2.val, hk2, by change _ = b + (k1.val + k2.val); abel⟩
                rcases hk1 with h1 | h1
                · exact ⟨Or.inl h1.1, h1.2⟩
                · exact ⟨Or.inr h1.1, h1.2⟩
            rw [hlift_eq, card_add_subgroupFinset_eq_quot, Finset.image_union]
          have hmul_pair : ((U + Lf) ∩ cosA).card + ((U + Lf) ∩ cosB).card ≤
              Kf.card + D.card + Lf.card := by
            rw [hcard_Ua_mul, hcard_Ub_mul, ← Nat.add_mul]
            calc ((A1q ∪ B1q).card + (A2q ∪ B2q).card) * Lf.card
                ≤ (Fintype.card (K ⧸ L_in_K) + (DK.image qK).card + 1) * Lf.card :=
                  Nat.mul_le_mul_right _ hpair
              _ = Fintype.card (K ⧸ L_in_K) * Lf.card + (DK.image qK).card * Lf.card + Lf.card := by ring
              _ = Kf.card + D.card + Lf.card := by rw [hcard_K_mul, hcard_D_mul]
          omega
      have hC'conv : isConv C' := by
        refine ⟨hCconv.1.mono Finset.subset_union_left, Finset.union_subset hCconv.2.1 hD_sub_AB, ?_⟩
        rw [hstabC', Finset.card_union_of_disjoint hC_disj_D]
        have hC_bound := hCconv.2.2
        change (A ∩ B').card + (U + Kf).card ≤ C.card + Kf.card at hC_bound
        change (A ∩ B').card + (U + Lf).card ≤ C.card + D.card + Lf.card
        omega
      have hge := hmin_conv C' hC'conv
      rw [hstabC'] at hge
      exact absurd hge (not_le_of_gt hL_lt_K)

private lemma kneser_diff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S T : Finset G) (hS : S.Nonempty) (hT : T.Nonempty) :
    let D := (S ×ˢ T).image (fun p : G × G => p.1 - p.2)
    let H := stab D
    (S + subgroupFinset H).card + (T + subgroupFinset H).card ≤ D.card + (subgroupFinset H).card := by
  intro D H
  let negT := T.image (fun y => -y)
  have hnegT_ne : negT.Nonempty := hT.image _
  have hD_eq : D = S + negT := by
    ext x; simp only [D, negT, Finset.mem_image, Finset.mem_product, Finset.mem_add]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, ha, -b, ⟨b, hb, rfl⟩, (sub_eq_add_neg a b).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨(a, b), ⟨ha, hb⟩, sub_eq_add_neg a b⟩
  have hK := kneser_strong ((S + negT).card + S.card) G S negT (le_refl _) hS hnegT_ne
  rw [← hD_eq] at hK
  have hnegT_H : (negT + subgroupFinset H).card = (T + subgroupFinset H).card := by
    have heq : negT + subgroupFinset H = (T + subgroupFinset H).image (fun y => -y) := by
      ext x; simp only [negT, Finset.mem_add, Finset.mem_image, mem_subgroupFinset]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, k, hk, rfl⟩
        exact ⟨b - k, ⟨b, hb, -k, H.neg_mem hk, (sub_eq_add_neg b k).symm⟩, by abel⟩
      · rintro ⟨_, ⟨b, hb, k, hk, rfl⟩, rfl⟩
        exact ⟨-b, ⟨b, hb, rfl⟩, -k, H.neg_mem hk, by abel⟩
    rw [heq, Finset.card_image_of_injective _ neg_injective]
  rwa [hnegT_H] at hK

/- ### Cyclic Subgroup Generator in `ZMod L` -/

/-- Every subgroup `H <= ZMod L` of order `h` (with `q = L / h`) satisfies `(q : ZMod L) ∈ H`. -/
private lemma zmod_subgroup_index_mem {L : ℕ} [NeZero L] (H : AddSubgroup (ZMod L)) :
    let h := (subgroupFinset H).card
    let q := L / h
    q * h = L ∧ ((q : ℕ) : ZMod L) ∈ H := by
  intro h q
  have hL_pos : 0 < L := NeZero.pos L
  have h_pos : 0 < h := card_pos_subgroupFinset H
  have hdvd : h ∣ L := by
    have h1 := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, ← card_subgroupFinset H] at h1
  have hqh : q * h = L := Nat.div_mul_cancel hdvd
  refine ⟨hqh, ?_⟩
  -- Every `x ∈ H` satisfies `h • x = 0`, hence `q ∣ x.val`!
  let Sq : Finset (ZMod L) := (Finset.range h).image (fun j => ((j * q : ℕ) : ZMod L))
  have hsub : subgroupFinset H ⊆ Sq := by
    intro x hx
    have hxH : x ∈ H := (mem_subgroupFinset H x).mp hx
    have hnsmul : h • (⟨x, hxH⟩ : H) = 0 := by
      have : Fintype.card H • (⟨x, hxH⟩ : H) = 0 := card_nsmul_eq_zero
      rwa [← card_subgroupFinset H] at this
    have hx0 : h • x = 0 := congrArg Subtype.val hnsmul
    have hcast : ((h * x.val : ℕ) : ZMod L) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hx0
    have hdvdL : L ∣ h * x.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hq_dvd : q ∣ x.val := by
      obtain ⟨t, ht⟩ := hdvdL
      have ht' : h * x.val = h * (q * t) := by
        calc h * x.val = L * t := ht
        _ = (q * h) * t := by rw [hqh]
        _ = h * (q * t) := by ring
      exact ⟨t, Nat.eq_of_mul_eq_mul_left h_pos ht'⟩
    obtain ⟨j, hj⟩ := hq_dvd
    have hj_lt : j < h := by
      have hxlt : x.val < L := ZMod.val_lt x
      have : q * j < q * h := by omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le q)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    rw [mul_comm, ← hj, ZMod.natCast_zmod_val]
  have hSq_le : Sq.card ≤ h := le_trans Finset.card_image_le (by simp)
  have hHeq : subgroupFinset H = Sq := Finset.eq_of_subset_of_card_le hsub hSq_le
  by_cases hh1 : h = 1
  · have hqL : q = L := by rw [hh1, mul_one] at hqh; exact hqh
    rw [hqL, ZMod.natCast_self]; exact H.zero_mem
  · have h1lt : 1 < h := by omega
    have hmemSq : ((q : ℕ) : ZMod L) ∈ Sq :=
      Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr h1lt, by simp⟩
    exact (mem_subgroupFinset H _).mp (hHeq ▸ hmemSq)


private lemma zmod_forb_1_to_r_le_H2 {L r : ℕ} [NeZero L] (hr : 1 ≤ r) (hLr : r + 1 ≤ L)
    (S : Finset (ZMod L))
    (hforb : ∀ x ∈ S, ∀ j : ℕ, 1 ≤ j → j ≤ r → x + (j : ZMod L) ∉ S) :
    (r + 1) * S.card ≤ L := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ) (fun j => S.image (fun x => x + (j : ZMod L))) := by
    intro j1 hj1 j2 hj2 hne
    rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp hz2
    by_cases hlt : j1 < j2
    · have hx : x2 + ((j2 - j1 : ℕ) : ZMod L) = x1 := by
        rw [Nat.cast_sub (by omega)]; linear_combination heq
      exact hforb x2 hx2 (j2 - j1) (by omega) (by omega) (hx ▸ hx1)
    · have hx : x1 + ((j1 - j2 : ℕ) : ZMod L) = x2 := by
        rw [Nat.cast_sub (by omega)]; linear_combination -heq
      exact hforb x1 hx1 (j1 - j2) (by omega) (by omega) (hx ▸ hx2)
  have hcard : ((Finset.range (r + 1)).biUnion (fun j => S.image (fun x => x + (j : ZMod L)))).card =
      (r + 1) * S.card := by
    rw [Finset.card_biUnion hdisj]
    have heach : ∀ j ∈ Finset.range (r + 1), (S.image (fun x => x + (j : ZMod L))).card = S.card := fun j _ =>
      Finset.card_image_of_injective S (add_left_injective _)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hle : ((Finset.range (r + 1)).biUnion (fun j => S.image (fun x => x + (j : ZMod L)))).card ≤
      (Finset.univ : Finset (ZMod L)).card := Finset.card_le_card (Finset.subset_univ _)
  rw [hcard, Finset.card_univ, ZMod.card] at hle
  exact hle

private lemma zmod_forb2_sharp_H2 {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    (S : Finset (ZMod L)) (hforb : ∀ x ∈ S, x + 2 ∉ S) :
    S.card ≤ if L % 4 = 0 then L / 2 else if L % 2 = 1 then (L - 1) / 2 else (L - 2) / 2 := by
  by_cases hodd : L % 2 = 1
  · have hdisj : Disjoint S (S.image (fun x => x + 2)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2
      exact hforb x hx hz1
    have h2S : 2 * S.card ≤ L := by
      have h1 : (S ∪ S.image (fun x => x + 2)).card ≤ (Finset.univ : Finset (ZMod L)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S (add_left_injective _),
        Finset.card_univ, ZMod.card] at h1
      omega
    have h4 : L % 4 ≠ 0 := by omega
    rw [if_neg h4, if_pos hodd]; omega
  · set k := L / 2
    have hLk : L = 2 * k := by omega
    have hk : 2 ≤ k := by omega
    haveI : NeZero k := ⟨by omega⟩
    let S0 : Finset (ZMod k) := Finset.univ.filter fun j : ZMod k => ((2 * j.val : ℕ) : ZMod L) ∈ S
    let S1 : Finset (ZMod k) := Finset.univ.filter fun j : ZMod k => ((2 * j.val + 1 : ℕ) : ZMod L) ∈ S
    have hforb0 : ∀ j ∈ S0, j + 1 ∉ S0 := by
      intro j hj hj1
      have hj' := (Finset.mem_filter.mp hj).2
      have hj1' := (Finset.mem_filter.mp hj1).2
      have hval : (j + 1).val = (j.val + 1) % k := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]; simp [Nat.add_mod, Nat.mod_mod]
      have hcast : ((2 * (j + 1).val : ℕ) : ZMod L) = ((2 * j.val : ℕ) : ZMod L) + 2 := by
        rw [hval]
        by_cases hlt : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
        · have hjlt := j.val_lt
          have hjeq : j.val + 1 = k := by omega
          rw [hjeq, Nat.mod_self]
          have : (2 * j.val + 2 : ℕ) = L := by omega
          have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
          calc ((2 * 0 : ℕ) : ZMod L) = 0 := by simp
            _ = ((L : ℕ) : ZMod L) := hL0.symm
            _ = ((2 * j.val + 2 : ℕ) : ZMod L) := by rw [this]
            _ = ((2 * j.val : ℕ) : ZMod L) + 2 := by push_cast; ring
      rw [hcast] at hj1'; exact hforb _ hj' hj1'
    have hforb1 : ∀ j ∈ S1, j + 1 ∉ S1 := by
      intro j hj hj1
      have hj' := (Finset.mem_filter.mp hj).2
      have hj1' := (Finset.mem_filter.mp hj1).2
      have hval : (j + 1).val = (j.val + 1) % k := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]; simp [Nat.add_mod, Nat.mod_mod]
      have hcast : ((2 * (j + 1).val + 1 : ℕ) : ZMod L) = ((2 * j.val + 1 : ℕ) : ZMod L) + 2 := by
        rw [hval]
        by_cases hlt : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
        · have hjlt := j.val_lt
          have hjeq : j.val + 1 = k := by omega
          rw [hjeq, Nat.mod_self]
          have : (2 * j.val + 1 + 2 : ℕ) = L + 1 := by omega
          have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
          calc ((2 * 0 + 1 : ℕ) : ZMod L) = 1 := by simp
            _ = ((L : ℕ) : ZMod L) + 1 := by rw [hL0, zero_add]
            _ = ((L + 1 : ℕ) : ZMod L) := by push_cast; rfl
            _ = ((2 * j.val + 1 + 2 : ℕ) : ZMod L) := by rw [this]
            _ = ((2 * j.val + 1 : ℕ) : ZMod L) + 2 := by push_cast; ring
      rw [hcast] at hj1'; exact hforb _ hj' hj1'
    have hS0 : 2 * S0.card ≤ k := zmod_forb_1_to_r_le_H2 (r := 1) le_rfl hk S0 (fun x hx j hj1 hj2 => by
      have hj : j = 1 := by omega
      subst hj; simpa using hforb0 x hx)
    have hS1 : 2 * S1.card ≤ k := zmod_forb_1_to_r_le_H2 (r := 1) le_rfl hk S1 (fun x hx j hj1 hj2 => by
      have hj : j = 1 := by omega
      subst hj; simpa using hforb1 x hx)
    have hScard : S.card ≤ S0.card + S1.card := by
      have hsplit : S.card = (S.filter fun x => x.val % 2 = 0).card + (S.filter fun x => x.val % 2 ≠ 0).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun hx => if h : x.val % 2 = 0 then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩, fun h => h.elim And.left And.left⟩
        · rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have h0le : (S.filter fun x => x.val % 2 = 0).card ≤ S0.card := by
        refine Finset.card_le_card_of_injOn (fun x : ZMod L => ((x.val / 2 : ℕ) : ZMod k)) ?_ ?_
        · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hlt : x.val / 2 < k := by have := x.val_lt; omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [ZMod.val_natCast_of_lt hlt]
          have : 2 * (x.val / 2) = x.val := by omega
          rw [this, ZMod.natCast_zmod_val]; exact hx.1
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : x1.val / 2 < k := by have := x1.val_lt; omega
          have h2 : x2.val / 2 < k := by have := x2.val_lt; omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
          exact (ZMod.val_injective L) (by omega)
      have h1le : (S.filter fun x => x.val % 2 ≠ 0).card ≤ S1.card := by
        refine Finset.card_le_card_of_injOn (fun x : ZMod L => ((x.val / 2 : ℕ) : ZMod k)) ?_ ?_
        · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hlt : x.val / 2 < k := by have := x.val_lt; omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [ZMod.val_natCast_of_lt hlt]
          have : 2 * (x.val / 2) + 1 = x.val := by omega
          rw [this, ZMod.natCast_zmod_val]; exact hx.1
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : x1.val / 2 < k := by have := x1.val_lt; omega
          have h2 : x2.val / 2 < k := by have := x2.val_lt; omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
          exact (ZMod.val_injective L) (by omega)
      omega
    split_ifs <;> omega

/-- Cyclic `{2, 4}`-free bound on `ZMod L` (`L >= 6`): `2 * (L / 6)` if `L` even, `L / 3` if `L` odd. -/
private lemma zmod_forb24_sharp_H2 {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    (S : Finset (ZMod L)) (h2 : ∀ x ∈ S, x + 2 ∉ S) (h4 : ∀ x ∈ S, x + 4 ∉ S) :
    S.card ≤ if L % 2 = 0 then 2 * (L / 6) else L / 3 := by
  by_cases heven : L % 2 = 0
  · rw [if_pos heven]
    set k := L / 2
    have hLk : L = 2 * k := by omega
    have hk : 3 ≤ k := by omega
    haveI : NeZero k := ⟨by omega⟩
    let S0 : Finset (ZMod k) := Finset.univ.filter fun j : ZMod k => ((2 * j.val : ℕ) : ZMod L) ∈ S
    let S1 : Finset (ZMod k) := Finset.univ.filter fun j : ZMod k => ((2 * j.val + 1 : ℕ) : ZMod L) ∈ S
    have hshift : ∀ (j : ZMod k) (r : ℕ) (p : ℕ), r ≤ 2 →
        ((2 * (j + (r : ZMod k)).val + p : ℕ) : ZMod L) = ((2 * j.val + p : ℕ) : ZMod L) + ((2 * r : ℕ) : ZMod L) := by
      intro j r p hr
      have hval : (j + (r : ZMod k)).val = (j.val + r) % k := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
      by_cases hlt : j.val + r < k
      · rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
      · have hjlt := j.val_lt
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have heq : 2 * (j.val + r - k) + p + L = 2 * j.val + p + 2 * r := by omega
        have hcast : ((2 * (j.val + r - k) + p + L : ℕ) : ZMod L) = ((2 * j.val + p + 2 * r : ℕ) : ZMod L) :=
          congrArg Nat.cast heq
        push_cast at hcast; rw [hL0] at hcast; push_cast; linear_combination hcast
    have hS0 : 3 * S0.card ≤ k := zmod_forb_1_to_r_le_H2 (r := 2) (by omega) hk S0 (fun j hj r hr1 hr2 hjr => by
      have hj' := (Finset.mem_filter.mp hj).2
      have hjr' := (Finset.mem_filter.mp hjr).2
      have hs := hshift j r 0 hr2; simp only [add_zero] at hs
      rw [hs] at hjr'
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
      · exact h2 _ hj' (by simpa using hjr')
      · exact h4 _ hj' (by simpa using hjr'))
    have hS1 : 3 * S1.card ≤ k := zmod_forb_1_to_r_le_H2 (r := 2) (by omega) hk S1 (fun j hj r hr1 hr2 hjr => by
      have hj' := (Finset.mem_filter.mp hj).2
      have hjr' := (Finset.mem_filter.mp hjr).2
      have hs := hshift j r 1 hr2
      rw [hs] at hjr'
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
      · exact h2 _ hj' (by simpa using hjr')
      · exact h4 _ hj' (by simpa using hjr'))
    have hScard : S.card ≤ S0.card + S1.card := by
      have hsplit : S.card = (S.filter fun x => x.val % 2 = 0).card + (S.filter fun x => x.val % 2 ≠ 0).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun hx => if h : x.val % 2 = 0 then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩, fun h => h.elim And.left And.left⟩
        · rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have h0le : (S.filter fun x => x.val % 2 = 0).card ≤ S0.card := by
        refine Finset.card_le_card_of_injOn (fun x : ZMod L => ((x.val / 2 : ℕ) : ZMod k)) ?_ ?_
        · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hlt : x.val / 2 < k := by have := x.val_lt; omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [ZMod.val_natCast_of_lt hlt]
          have : 2 * (x.val / 2) = x.val := by omega
          rw [this, ZMod.natCast_zmod_val]; exact hx.1
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : x1.val / 2 < k := by have := x1.val_lt; omega
          have h2 : x2.val / 2 < k := by have := x2.val_lt; omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
          exact (ZMod.val_injective L) (by omega)
      have h1le : (S.filter fun x => x.val % 2 ≠ 0).card ≤ S1.card := by
        refine Finset.card_le_card_of_injOn (fun x : ZMod L => ((x.val / 2 : ℕ) : ZMod k)) ?_ ?_
        · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hlt : x.val / 2 < k := by have := x.val_lt; omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [ZMod.val_natCast_of_lt hlt]
          have : 2 * (x.val / 2) + 1 = x.val := by omega
          rw [this, ZMod.natCast_zmod_val]; exact hx.1
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : x1.val / 2 < k := by have := x1.val_lt; omega
          have h2 : x2.val / 2 < k := by have := x2.val_lt; omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
          exact (ZMod.val_injective L) (by omega)
      omega
    omega
  · rw [if_neg heven]
    -- `S`, `S + 2`, `S + 4` are pairwise disjoint in `ZMod L`!
    have h02 : Disjoint S (S.image (· + 2)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact h2 x hx hz1
    have h04 : Disjoint S (S.image (· + 4)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact h4 x hx hz1
    have h24 : Disjoint (S.image (· + 2)) (S.image (· + 4)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp hz2
      have : x2 + 2 = x1 := by linear_combination heq
      exact h2 x2 hx2 (this ▸ hx1)
    have h3S : 3 * S.card ≤ L := by
      have hu : (S ∪ S.image (· + 2) ∪ S.image (· + 4)).card ≤ (Finset.univ : Finset (ZMod L)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h04, h24⟩),
        Finset.card_union_of_disjoint h02,
        Finset.card_image_of_injective S (add_left_injective _),
        Finset.card_image_of_injective S (add_left_injective _),
        Finset.card_univ, ZMod.card] at hu
      omega
    omega

private lemma zmod_forb_d_ge2_sharp_H2 {m d : ℕ} [NeZero (m + d)] (hm : 5 ≤ m) (hd : 2 ≤ d)
    (S : Finset (ZMod (m + d)))
    (hforb : ∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S) :
    S.card ≤ if m - 3 ≤ d then 2 else (2 * (m + d)) / (d + 3) := by
  let L := m + d
  have hL : 7 ≤ L := by omega
  by_cases hle2 : S.card ≤ 2
  · split_ifs with hsmall
    · exact hle2
    · have : 2 * (d + 3) ≤ 2 * (m + d) := by omega
      exact le_trans hle2 ((Nat.le_div_iff_mul_le (by omega : 0 < d + 3)).mpr this)
  · push Not at hle2
    let S1 : Finset (ZMod L) := S.filter fun x => x + 1 ∈ S
    let Heads : Finset (ZMod L) := S.filter fun x => x - 1 ∉ S
    have hS1_sub : S1 ⊆ Heads := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hx1 := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hxS, fun hm1 => ?_⟩
      have heq : (x - 1) + (2 : ZMod L) = x + 1 := by ring
      exact hforb (x - 1) hm1 2 le_rfl (by omega) (heq ▸ hx1)
    have hS_sub : S ⊆ Heads ∪ S1.image (fun x => x + 1) := by
      intro x hx
      by_cases hm1 : x - 1 ∈ S
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x - 1, Finset.mem_filter.mpr ⟨hm1, by simpa using hx⟩, by ring⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hm1⟩)
    have hScard_le : S.card ≤ Heads.card + S1.card := by
      calc S.card ≤ (Heads ∪ S1.image (fun x => x + 1)).card := Finset.card_le_card hS_sub
        _ ≤ Heads.card + (S1.image (fun x => x + 1)).card := Finset.card_union_le _ _
        _ = Heads.card + S1.card := by rw [Finset.card_image_of_injective S1 (add_left_injective _)]
    let B : ZMod L → Finset (ZMod L) := fun h =>
      (Finset.range (if h ∈ S1 then d + 3 else d + 2)).image (fun j : ℕ => h + (j : ZMod L))
    have hB_card : ∀ h ∈ Heads, (B h).card = if h ∈ S1 then d + 3 else d + 2 := fun h _ => by
      dsimp only [B]; rw [Finset.card_image_of_injOn]
      · simp
      · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
        have hlt1 : j1 < L := by split_ifs at hj1 <;> omega
        have hlt2 : j2 < L := by split_ifs at hj2 <;> omega
        have hv := congrArg ZMod.val (add_left_cancel heq)
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    have hB_disj : (Heads : Set (ZMod L)).PairwiseDisjoint B := by
      intro h1 hh1 h2 hh2 hne
      rw [Finset.mem_coe] at hh1 hh2
      have hh1S := (Finset.mem_filter.mp hh1).1; have hh2S := (Finset.mem_filter.mp hh2).1
      have hh1m := (Finset.mem_filter.mp hh1).2; have hh2m := (Finset.mem_filter.mp hh2).2
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp hz2
      rw [Finset.mem_range] at hj1 hj2
      by_cases hlt : j1 < j2
      · have hdiff : h2 + ((j2 - j1 : ℕ) : ZMod L) = h1 := by
          rw [Nat.cast_sub (by omega)]; linear_combination heq
        by_cases h1eq : j2 - j1 = 1
        · have : h1 - 1 = h2 := by rw [h1eq] at hdiff; linear_combination -hdiff
          exact hh1m (this ▸ hh2S)
        · by_cases h2s1 : h2 ∈ S1
          · rw [if_pos h2s1] at hj2
            by_cases htop : j2 - j1 = d + 2
            · have h2p1 : h2 + 1 ∈ S := (Finset.mem_filter.mp h2s1).2
              have hstep : (h2 + 1) + ((d + 1 : ℕ) : ZMod L) = h1 := by
                rw [htop] at hdiff; push_cast at hdiff ⊢; linear_combination hdiff
              exact hforb (h2 + 1) h2p1 (d + 1) (by omega) le_rfl (hstep ▸ hh1S)
            · exact hforb h2 hh2S (j2 - j1) (by omega) (by omega) (hdiff ▸ hh1S)
          · rw [if_neg h2s1] at hj2
            exact hforb h2 hh2S (j2 - j1) (by omega) (by omega) (hdiff ▸ hh1S)
      · have hgt : j2 < j1 := by
          by_contra hle; have hjeq : j1 = j2 := by omega
          subst hjeq; exact hne (add_right_cancel heq).symm
        have hdiff : h1 + ((j1 - j2 : ℕ) : ZMod L) = h2 := by
          rw [Nat.cast_sub (by omega)]; linear_combination -heq
        by_cases h1eq : j1 - j2 = 1
        · have : h2 - 1 = h1 := by rw [h1eq] at hdiff; linear_combination -hdiff
          exact hh2m (this ▸ hh1S)
        · by_cases h1s1 : h1 ∈ S1
          · rw [if_pos h1s1] at hj1
            by_cases htop : j1 - j2 = d + 2
            · have h1p1 : h1 + 1 ∈ S := (Finset.mem_filter.mp h1s1).2
              have hstep : (h1 + 1) + ((d + 1 : ℕ) : ZMod L) = h2 := by
                rw [htop] at hdiff; push_cast at hdiff ⊢; linear_combination hdiff
              exact hforb (h1 + 1) h1p1 (d + 1) (by omega) le_rfl (hstep ▸ hh2S)
            · exact hforb h1 hh1S (j1 - j2) (by omega) (by omega) (hdiff ▸ hh2S)
          · rw [if_neg h1s1] at hj1
            exact hforb h1 hh1S (j1 - j2) (by omega) (by omega) (hdiff ▸ hh2S)
    have hsum_le : ∑ h ∈ Heads, (B h).card ≤ L := by
      have h1 : (Heads.biUnion B).card ≤ (Finset.univ : Finset (ZMod L)).card := Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_biUnion hB_disj, Finset.card_univ, ZMod.card] at h1; exact h1
    have hsum_eq : ∑ h ∈ Heads, (B h).card = Heads.card * (d + 2) + S1.card := by
      rw [Finset.sum_congr rfl hB_card]
      have hsplit : ∑ h ∈ Heads, (if h ∈ S1 then d + 3 else d + 2) =
          (∑ h ∈ Heads, (d + 2)) + (∑ h ∈ Heads, if h ∈ S1 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h _ => ?_; split_ifs <;> omega
      rw [hsplit, Finset.sum_const, smul_eq_mul, Finset.sum_boole]
      have hfilt : Heads.filter (fun h => h ∈ S1) = S1 := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS1_sub h, h⟩⟩
      rw [hfilt]; simp
    have hS1_le_H : S1.card ≤ Heads.card := Finset.card_le_card hS1_sub
    have hkey : Heads.card * (d + 2) + S1.card ≤ L := by omega
    split_ifs with hsmall
    · have : 2 * d + 5 ≤ Heads.card * (d + 2) + S1.card := by
        by_cases hH3 : 3 ≤ Heads.card
        · nlinarith
        · have : Heads.card = 2 := by omega
          have : 1 ≤ S1.card := by omega
          nlinarith
      omega
    · have hmul : S.card * (d + 3) ≤ 2 * L := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega : 0 < d + 3)).mpr hmul

private theorem engine_dCSharp_H2 :
    ∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
      ∀ S : Finset (ZMod (m + d)),
        (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S) →
        S.card ≤ dCSharp m d := by
  intro m d _ hm hd S hforb
  unfold dCSharp
  by_cases hd1 : d = 1
  · subst hd1; rw [if_pos rfl]
    have hle := zmod_forb2_sharp_H2 (by omega) S (fun x hx => by simpa using hforb x hx 2 le_rfl (by omega))
    split_ifs at hle ⊢ <;> omega
  · rw [if_neg hd1]; exact zmod_forb_d_ge2_sharp_H2 hm (by omega) S hforb




/- ### Part 2: Theorem H3-4 Divisor-Kneser Window Cap (`kappaWin`) -/

private lemma card_parity_class_le {L q h : ℕ} [NeZero L] [NeZero q]
    (hq4 : 4 ≤ q) (hqeven : q % 2 = 0) (hqh : q * h = L)
    (φ : ZMod L →+* ZMod q)
    (hφ_val : ∀ x : ZMod L, (φ x).val = x.val % q)
    (S : Finset (ZMod L))
    (w : ZMod q → ℕ) (hw_def : ∀ u, w u = (S.filter fun x => φ x = u).card)
    (hw_zero : ∀ u, u ∉ S.image φ → w u = 0)
    (hw_pair : ∀ u : ZMod q, w u + w (u + 2) ≤ h)
    (hpar_L4 : ∀ p : ℕ, p < 2 → (S.filter fun x => x.val % 2 = p).card ≤ L / 4)
    (p : ℕ) (hp : p < 2) :
    let k := q / 2
    let Ep : Finset (ZMod q) := Finset.univ.filter fun u => u.val % 2 = p
    let rp := ((S.image φ) ∩ Ep).card
    let sp := ∑ u ∈ Ep, w u
    Ep.card = k ∧ sp ≤ L / 4 ∧ ((k % 2 = 0 ∨ rp < k) → sp ≤ (q / 4) * h) := by
  intro k Ep rp sp
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hq2k : q = 2 * k := by dsimp [k]; omega
  have hEp_card : Ep.card = k := by
    conv_rhs => rw [← Finset.card_range k]
    refine Finset.card_bij (fun u _ => u.val / 2) ?_ ?_ ?_
    · intro u _; exact Finset.mem_range.mpr (by have := u.val_lt; omega)
    · intro u1 hu1 u2 hu2 heq
      have := (Finset.mem_filter.mp hu1).2; have := (Finset.mem_filter.mp hu2).2
      exact ZMod.val_injective q (by omega)
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨((2 * j + p : ℕ) : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · rw [ZMod.val_natCast_of_lt (by omega)]; omega
  refine ⟨hEp_card, ?_, ?_⟩
  · have hsp_eq : sp = (S.filter fun x => x.val % 2 = p).card := by
      have hbi : S.filter (fun x => x.val % 2 = p) = Ep.biUnion (fun u => S.filter fun x => φ x = u) := by
        ext x; simp only [Ep, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        have hpar : (x.val % q) % 2 = x.val % 2 :=
          Nat.mod_mod_of_dvd x.val (Nat.dvd_iff_mod_eq_zero.mpr hqeven)
        constructor
        · rintro ⟨hxS, hxp⟩; exact ⟨φ x, by rw [hφ_val, hpar]; exact hxp, hxS, rfl⟩
        · rintro ⟨u, hup, hxS, rfl⟩; exact ⟨hxS, by rw [← hpar, ← hφ_val]; exact hup⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun u _ => hw_def u
      · intro u1 _ u2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsp_eq]; exact hpar_L4 p hp
  · intro hcond
    have hsum_k : ∀ base : ℕ, sp = ∑ j ∈ Finset.range k, w (((2 * (base + j) + p : ℕ) : ZMod q)) := by
      intro base; symm
      refine Finset.sum_bij (fun j _ => ((2 * (base + j) + p : ℕ) : ZMod q)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (Nat.dvd_iff_mod_eq_zero.mpr hqeven)]; omega
      · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_range] at hj1 hj2
        have h2 : ((2 * j1 : ℕ) : ZMod q) = ((2 * j2 : ℕ) : ZMod q) := by
          have hdiff : ((2 * (base + j1) + p : ℕ) : ZMod q) = ((2 * (base + j2) + p : ℕ) : ZMod q) := heq
          push_cast at hdiff ⊢; linear_combination hdiff
        have hv := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      · intro u hu; have hup := (Finset.mem_filter.mp hu).2
        let idx : ℕ := (u.val / 2 + k - base % k) % k
        refine ⟨idx, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        apply ZMod.val_injective q; rw [ZMod.val_natCast]
        have hidx_mod : (base + idx) % k = u.val / 2 := by
          dsimp only [idx]; rw [Nat.add_mod_mod]
          have hlt : u.val / 2 < k := by have := u.val_lt; omega
          have hb_mod : base % k < k := Nat.mod_lt base (by omega)
          have hbase_dm := Nat.div_add_mod base k
          have heq1 : base + (u.val / 2 + k - base % k) = (base / k + 1) * k + u.val / 2 := by
            zify [show base % k ≤ u.val / 2 + k by omega]; linarith
          rw [heq1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
        have hdm := Nat.div_add_mod (base + idx) k
        have hu2 := Nat.div_add_mod u.val 2
        have heq2 : 2 * (base + idx) + p = q * ((base + idx) / k) + u.val := by nlinarith
        rw [heq2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt u.val_lt]
    rcases hcond with hkeven | hrlt
    · rw [hsum_k 0]
      have hk_eq : k = 2 * (q / 4) := by dsimp [k]; omega
      have hpair_ev : ∀ n : ℕ, ∑ j ∈ Finset.range (2 * n), w (((2 * (0 + j) + p : ℕ) : ZMod q)) ≤ n * h := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          have h1 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
          rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
          have hstep : ((2 * (0 + (2 * n + 1)) + p : ℕ) : ZMod q) = ((2 * (0 + 2 * n) + p : ℕ) : ZMod q) + 2 := by
            push_cast; ring
          have hp' := hw_pair ((2 * (0 + 2 * n) + p : ℕ) : ZMod q)
          rw [← hstep] at hp'; nlinarith
      rw [show Finset.range k = Finset.range (2 * (q / 4)) from congrArg Finset.range hk_eq]
      exact hpair_ev (q / 4)
    · have hex0 : ∃ u0 ∈ Ep, u0 ∉ S.image φ := by
        by_contra hall; push Not at hall
        have hsub : Ep ⊆ (S.image φ) ∩ Ep := fun u hu => Finset.mem_inter.mpr ⟨hall u hu, hu⟩
        have := Finset.card_le_card hsub; rw [hEp_card] at this; omega
      obtain ⟨u0, hu0E, hu0N⟩ := hex0
      rw [hsum_k (u0.val / 2)]
      have h0eq : ((2 * (u0.val / 2 + 0) + p : ℕ) : ZMod q) = u0 := by
        have hup := (Finset.mem_filter.mp hu0E).2
        have : 2 * (u0.val / 2 + 0) + p = u0.val := by omega
        rw [this, ZMod.natCast_zmod_val]
      by_cases hkeven : k % 2 = 0
      · have hk_eq : k = 2 * (q / 4) := by dsimp [k]; omega
        have hpair_ev : ∀ n : ℕ, ∑ j ∈ Finset.range (2 * n), w (((2 * (u0.val / 2 + j) + p : ℕ) : ZMod q)) ≤ n * h := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            have h1 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
            rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
            have hstep : ((2 * (u0.val / 2 + (2 * n + 1)) + p : ℕ) : ZMod q) =
                ((2 * (u0.val / 2 + 2 * n) + p : ℕ) : ZMod q) + 2 := by push_cast; ring
            have hp' := hw_pair ((2 * (u0.val / 2 + 2 * n) + p : ℕ) : ZMod q)
            rw [← hstep] at hp'; nlinarith
        rw [show Finset.range k = Finset.range (2 * (q / 4)) from congrArg Finset.range hk_eq]
        exact hpair_ev (q / 4)
      · have hk_eq : k = 1 + 2 * (q / 4) := by dsimp [k]; omega
        have hpair_od : ∀ n : ℕ, ∑ j ∈ Finset.range (1 + 2 * n), w (((2 * (u0.val / 2 + j) + p : ℕ) : ZMod q)) ≤ n * h := by
          intro n; induction n with
          | zero =>
            rw [show 1 + 2 * 0 = 1 from rfl, Finset.sum_range_one, h0eq, hw_zero u0 hu0N]
            exact Nat.zero_le _
          | succ n ih =>
            have h1 : 1 + 2 * (n + 1) = (1 + 2 * n) + 1 + 1 := by omega
            rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
            have hstep : ((2 * (u0.val / 2 + (1 + 2 * n + 1)) + p : ℕ) : ZMod q) =
                ((2 * (u0.val / 2 + (1 + 2 * n)) + p : ℕ) : ZMod q) + 2 := by push_cast; ring
            have hp' := hw_pair ((2 * (u0.val / 2 + (1 + 2 * n)) + p : ℕ) : ZMod q)
            rw [← hstep] at hp'; nlinarith
        rw [show Finset.range k = Finset.range (1 + 2 * (q / 4)) from congrArg Finset.range hk_eq]
        exact hpair_od (q / 4)

private lemma card_le_maxDfreeQR {m d q h : ℕ} [NeZero (m + d)] [NeZero q]
    (hm : 5 ≤ m) (hd : 1 ≤ d) (hq : 1 ≤ q) (hh : 1 ≤ h) (hqh : q * h = m + d)
    (S : Finset (ZMod (m + d)))
    (hforb : ∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S) :
    let φ : ZMod (m + d) →+* ZMod q := ZMod.castHom (dvd_of_mul_right_eq h hqh) (ZMod q)
    S.card ≤ maxDfreeQR (m + d) d q (S.image φ).card := by
  intro φ
  let L := m + d
  have hL : 6 ≤ L := by omega
  set r := (S.image φ).card
  have hr_le_q : r ≤ q := by
    calc r ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ _
      _ = q := ZMod.card q
  have hcap_all : S.card ≤ dCSharp (L - d) d := by
    have hLd : L - d = m := by dsimp [L]; omega
    rw [hLd]; exact engine_dCSharp_H2 m d hm hd S hforb
  have hdiv_h : L / q = h := by
    have : (q * h) / q = h := Nat.mul_div_right h (by omega)
    dsimp [L]; rw [← hqh, this]
  unfold maxDfreeQR
  change S.card ≤ (let h' := L / q; let cap_all := dCSharp (L - d) d;
    if r = q then cap_all else
      let base0 := if q = 2 then L / 4
        else if q % 2 = 1 then min r ((q - 1) / 2) * h'
        else let v0 := min r (2 * (q / 4)) * h'
          if q / 2 ≤ r then max v0 (L / 4 + min (r - q / 2) (q / 4) * h') else v0
      let base1 := if 2 ≤ q ∧ q ≤ d + 1 ∧ 2 ≤ h' then min base0 (r * (h' / 2)) else base0
      min cap_all base1)
  dsimp only
  rw [hdiv_h]
  by_cases hrq : r = q
  · rw [if_pos hrq]; exact hcap_all
  · rw [if_neg hrq]
    have hr_lt_q : r < q := by omega
    refine le_min hcap_all ?_
    -- Fiber function `w u = |(S ∩ φ⁻¹(u))|`
    let F (u : ZMod q) : Finset (ZMod L) := Finset.univ.filter fun x => φ x = u
    let w (u : ZMod q) : ℕ := (S.filter fun x => φ x = u).card
    have hF_card : ∀ u : ZMod q, (F u).card = h := by
      intro u
      haveI : NeZero h := ⟨by omega⟩
      conv_rhs => rw [← Fintype.card_fin h, ← Finset.card_univ]
      refine Finset.card_bij (fun x _ => (⟨x.val / q, (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr
        (by have := x.val_lt; dsimp [L] at this; rw [Nat.mul_comm]; omega)⟩ : Fin h)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 hx1 x2 hx2 heq
        have hdiv_eq : x1.val / q = x2.val / q := Fin.mk.inj heq
        have h1 : φ x1 = u := (Finset.mem_filter.mp hx1).2
        have h2 : φ x2 = u := (Finset.mem_filter.mp hx2).2
        have hmod_eq : x1.val % q = x2.val % q := by
          have hφ1 : (φ x1).val = x1.val % q := by
            have : φ x1 = ((x1.val : ℕ) : ZMod q) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val x1, map_natCast]
            rw [this, ZMod.val_natCast]
          have hφ2 : (φ x2).val = x2.val % q := by
            have : φ x2 = ((x2.val : ℕ) : ZMod q) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val x2, map_natCast]
            rw [this, ZMod.val_natCast]
          rw [← hφ1, ← hφ2, h1, h2]
        have hval : x1.val = x2.val := by
          rw [← Nat.div_add_mod x1.val q, ← Nat.div_add_mod x2.val q, hdiv_eq, hmod_eq]
        exact ZMod.val_injective L hval
      · intro j _
        have hlt : j.val * q + u.val < L := by
          have hj := j.isLt; have hu := u.val_lt; dsimp [L]; nlinarith
        refine ⟨((j.val * q + u.val : ℕ) : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
        · apply Fin.ext; dsimp
          rw [ZMod.val_natCast_of_lt hlt]
          have hu := u.val_lt
          have : (j.val * q + u.val) / q = j.val + u.val / q := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
          rw [this, Nat.div_eq_of_lt hu, add_zero]
    have hw_le_h : ∀ u : ZMod q, w u ≤ h := fun u => by
      calc w u ≤ (F u).card := Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        _ = h := hF_card u
    have hw_zero : ∀ u : ZMod q, u ∉ S.image φ → w u = 0 := fun u hu => by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; exact hu (Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
    have hS_sum_img : S.card = ∑ u ∈ S.image φ, w u := by
      have hbi : S = (S.image φ).biUnion fun u => S.filter fun x => φ x = u := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hx => ⟨φ x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro u1 _ u2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hS_sum_all : S.card = ∑ u : ZMod q, w u := by
      rw [hS_sum_img, ← Finset.sum_subset (Finset.subset_univ (S.image φ))]
      intro u _ hu; exact hw_zero u hu
    have hS_le_rh : S.card ≤ r * h := by
      rw [hS_sum_img]
      calc ∑ u ∈ S.image φ, w u ≤ ∑ _u ∈ S.image φ, h := Finset.sum_le_sum fun u _ => hw_le_h u
        _ = r * h := by simp [r]
    have hw_pair : ∀ u : ZMod q, w u + w (u + 2) ≤ h := by
      intro u
      let A := (S.filter fun x => φ x = u).image (· + 2)
      let B := S.filter fun x => φ x = u + 2
      have hAsub : A ⊆ F (u + 2) := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_add, (Finset.mem_filter.mp hx).2, map_ofNat]
      have hBsub : B ⊆ F (u + 2) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro y hA hB
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
        exact hforb x (Finset.mem_filter.mp hx).1 2 le_rfl (by omega) (by simpa using (Finset.mem_filter.mp hB).1)
      have hu_le : (A ∪ B).card ≤ (F (u + 2)).card := Finset.card_le_card (Finset.union_subset hAsub hBsub)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (add_left_injective _), hF_card] at hu_le
      exact hu_le
    -- Helper: parity half-set bound `|S ∩ {x | x.val % 2 = p}| <= L / 4` when `L` is even!
    have hpar_L4 : L % 2 = 0 → ∀ p : ℕ, p < 2 → (S.filter fun x => x.val % 2 = p).card ≤ L / 4 := by
      intro hLeven p hp
      set k := L / 2; haveI : NeZero k := ⟨by omega⟩
      let Xp : Finset (ZMod k) := (S.filter fun x => x.val % 2 = p).image fun x => ((x.val / 2 : ℕ) : ZMod k)
      have hXpc : Xp.card = (S.filter fun x => x.val % 2 = p).card := Finset.card_image_of_injOn fun a ha b hb heq => by
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by have := a.val_lt; omega), ZMod.val_natCast_of_lt (by have := b.val_lt; omega)] at hv
        exact ZMod.val_injective L (by omega)
      have hXpf : ∀ j ∈ Xp, ∀ t : ℕ, 1 ≤ t → t ≤ 1 → j + (t : ZMod k) ∉ Xp := by
        intro j hj t ht1 ht2 hjt
        have ht : t = 1 := by omega
        subst ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hjt
        have haf := Finset.mem_filter.mp ha; have hbf := Finset.mem_filter.mp hb
        have hab : a + 2 = b := by
          have hv := congrArg ZMod.val hbeq
          have h1k : ((1 : ℕ) : ZMod k).val = 1 := ZMod.val_natCast_of_lt (by omega : 1 < k)
          rw [ZMod.val_natCast_of_lt (by have := b.val_lt; omega), ZMod.val_add,
            ZMod.val_natCast_of_lt (by have := a.val_lt; omega), h1k] at hv
          apply ZMod.val_injective L
          have h2L : (2 : ZMod L).val = 2 := by simpa using ZMod.val_natCast_of_lt (by omega : 2 < L)
          rw [ZMod.val_add, h2L]
          have ha' := a.val_lt; have hb' := b.val_lt
          by_cases hlt : a.val / 2 + 1 < k
          · rw [Nat.mod_eq_of_lt hlt] at hv; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have htop : a.val / 2 + 1 = k := by omega
            rw [htop, Nat.mod_self] at hv
            have : a.val + 2 = L + p := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        exact hforb a haf.1 2 le_rfl (by omega) (by simpa [hab] using hbf.1)
      have hb := zmod_forb_1_to_r_le_H2 (r := 1) le_rfl (by omega : 2 ≤ k) Xp hXpf
      omega
    -- Step A: prove `S.card <= base0`!
    have hbase0 : S.card ≤
        (if q = 2 then L / 4
         else if q % 2 = 1 then min r ((q - 1) / 2) * h
         else
           let v0 := min r (2 * (q / 4)) * h
           if q / 2 ≤ r then max v0 (L / 4 + min (r - q / 2) (q / 4) * h) else v0) := by
      by_cases hq2 : q = 2
      · rw [if_pos hq2]
        have hLeven : L % 2 = 0 := by dsimp [L]; rw [← hqh, hq2]; omega
        by_cases hS0 : S = ∅
        · rw [hS0]; simp
        · have hr1 : r = 1 := by
            have hpos : 0 < r := Finset.card_pos.mpr ((Finset.nonempty_iff_ne_empty.mpr hS0).image φ)
            omega
          obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hr1
          have hsub : S ⊆ S.filter fun x => x.val % 2 = u0.val := by
            intro x hx; refine Finset.mem_filter.mpr ⟨hx, ?_⟩
            have hφx : φ x = u0 := Finset.mem_singleton.mp (hu0 ▸ Finset.mem_image_of_mem φ hx)
            have h1 : (φ x).val = x.val % 2 := by
              have : φ x = ((x.val : ℕ) : ZMod q) := by conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
              rw [this, ZMod.val_natCast, hq2]
            rw [← h1, hφx]
          exact le_trans (Finset.card_le_card hsub) (hpar_L4 hLeven u0.val (by have := u0.val_lt; omega))
      · rw [if_neg hq2]
        by_cases hqodd : q % 2 = 1
        · rw [if_pos hqodd]
          -- Find `u0 ∉ S.image φ`, so `w u0 = 0`, and pair up `(u0 + 2*(2j+1), u0 + 2*(2j+2))`!
          have hex0 : ∃ u0 : ZMod q, u0 ∉ S.image φ := by
            by_contra hall; push Not at hall
            have : S.image φ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
            have := congrArg Finset.card this; rw [Finset.card_univ, ZMod.card] at this; exact hrq this
          obtain ⟨u0, hu0⟩ := hex0
          have hu2 : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr (by
            rw [Nat.Coprime, Nat.gcd_comm]; exact Nat.Coprime.symm (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqodd)))
          have hbij_q : ∑ u : ZMod q, w u = ∑ j ∈ Finset.range q, w (u0 + ((2 * j : ℕ) : ZMod q)) := by
            symm; refine Finset.sum_bij (fun j _ => u0 + ((2 * j : ℕ) : ZMod q))
              (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
            · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_range] at hj1 hj2
              have h2 : (2 : ZMod q) * ((j1 : ZMod q) - (j2 : ZMod q)) = 0 := by
                have := add_left_cancel heq; push_cast at this; linear_combination this
              have hj : (j1 : ZMod q) = (j2 : ZMod q) := by
                have := hu2.mul_right_eq_zero.mp h2; linear_combination this
              have hv := congrArg ZMod.val hj
              rwa [ZMod.val_natCast_of_lt hj1, ZMod.val_natCast_of_lt hj2] at hv
            · intro u _
              let k : ZMod q := hu2.unit⁻¹ * (u - u0)
              refine ⟨k.val, Finset.mem_range.mpr k.val_lt, ?_⟩
              rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
              dsimp only [k]; rw [← mul_assoc]; simp [IsUnit.mul_val_inv]
          have hpair_odd : ∑ j ∈ Finset.range q, w (u0 + ((2 * j : ℕ) : ZMod q)) ≤ ((q - 1) / 2) * h := by
            have hq_eq : q = 1 + 2 * ((q - 1) / 2) := by omega
            have hsplit : ∑ j ∈ Finset.range q, w (u0 + ((2 * j : ℕ) : ZMod q)) =
                w (u0 + ((2 * 0 : ℕ) : ZMod q)) +
                ∑ t ∈ Finset.range ((q - 1) / 2),
                  (w (u0 + ((2 * (2 * t + 1) : ℕ) : ZMod q)) + w (u0 + ((2 * (2 * t + 2) : ℕ) : ZMod q))) := by
              have hrec : ∀ n : ℕ, ∑ j ∈ Finset.range (1 + 2 * n), w (u0 + ((2 * j : ℕ) : ZMod q)) =
                  w (u0 + ((2 * 0 : ℕ) : ZMod q)) +
                  ∑ t ∈ Finset.range n,
                    (w (u0 + ((2 * (2 * t + 1) : ℕ) : ZMod q)) + w (u0 + ((2 * (2 * t + 2) : ℕ) : ZMod q))) := by
                intro n; induction n with
                | zero => simp
                | succ n ih =>
                  have h1 : 1 + 2 * (n + 1) = (1 + 2 * n) + 1 + 1 := by omega
                  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
                  have he1 : 1 + 2 * n = 2 * n + 1 := by omega
                  have he2 : 1 + 2 * n + 1 = 2 * n + 2 := by omega
                  rw [he2, he1]; ring
              rw [show Finset.range q = Finset.range (1 + 2 * ((q - 1) / 2)) from congrArg Finset.range hq_eq]
              exact hrec ((q - 1) / 2)
            rw [hsplit]
            have h0 : w (u0 + ((2 * 0 : ℕ) : ZMod q)) = 0 := by simp [hw_zero u0 hu0]
            rw [h0, zero_add]
            calc _ ≤ ∑ _t ∈ Finset.range ((q - 1) / 2), h := Finset.sum_le_sum fun t _ => by
                  have hstep : u0 + ((2 * (2 * t + 2) : ℕ) : ZMod q) = (u0 + ((2 * (2 * t + 1) : ℕ) : ZMod q)) + 2 := by
                    push_cast; ring
                  rw [hstep]; exact hw_pair _
              _ = ((q - 1) / 2) * h := by simp
          rw [hS_sum_all, hbij_q]
          by_cases hle : r ≤ (q - 1) / 2
          · rw [min_eq_left hle]; rw [← hbij_q, ← hS_sum_all]; exact hS_le_rh
          · rw [min_eq_right (by omega)]; exact hpair_odd
        · -- Even `q >= 4`: split `ZMod q` into `E0` (even residues) and `E1` (odd residues), each of length `k = q / 2 >= 2`!
          rw [if_neg hqodd]
          have hq4 : 4 ≤ q := by omega
          have hLeven : L % 2 = 0 := by
            dsimp [L]; rw [← hqh]
            exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) h)
          set k := q / 2
          let E0 : Finset (ZMod q) := Finset.univ.filter fun u => u.val % 2 = 0
          let E1 : Finset (ZMod q) := Finset.univ.filter fun u => u.val % 2 = 1
          have hE_disj : Disjoint E0 E1 := by
            rw [Finset.disjoint_left]; intro u h0 h1
            have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
          have hE_union : E0 ∪ E1 = Finset.univ := by
            ext u; simp only [E0, E1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun _ => trivial, fun _ => by omega⟩
          let r0 := ((S.image φ) ∩ E0).card
          let r1 := ((S.image φ) ∩ E1).card
          have hr_split : r0 + r1 = r := by
            dsimp only [r0, r1]
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
              (Finset.disjoint_of_subset_right Finset.inter_subset_right hE_disj)),
              ← Finset.inter_union_distrib_left, hE_union, Finset.inter_univ]
          let s0 := ∑ u ∈ E0, w u
          let s1 := ∑ u ∈ E1, w u
          have hs_split : s0 + s1 = S.card := by
            rw [hS_sum_all, ← hE_union, Finset.sum_union hE_disj]
          have hs0_r : s0 ≤ r0 * h := by
            have h1 : s0 = ∑ u ∈ (S.image φ) ∩ E0, w u := by
              symm; refine Finset.sum_subset Finset.inter_subset_right fun u huE huNot => ?_
              exact hw_zero u (fun hmem => huNot (Finset.mem_inter.mpr ⟨hmem, huE⟩))
            rw [h1]
            calc _ ≤ ∑ _u ∈ (S.image φ) ∩ E0, h := Finset.sum_le_sum fun u _ => hw_le_h u
              _ = r0 * h := by simp [r0]
          have hs1_r : s1 ≤ r1 * h := by
            have h1 : s1 = ∑ u ∈ (S.image φ) ∩ E1, w u := by
              symm; refine Finset.sum_subset Finset.inter_subset_right fun u huE huNot => ?_
              exact hw_zero u (fun hmem => huNot (Finset.mem_inter.mpr ⟨hmem, huE⟩))
            rw [h1]
            calc _ ≤ ∑ _u ∈ (S.image φ) ∩ E1, h := Finset.sum_le_sum fun u _ => hw_le_h u
              _ = r1 * h := by simp [r1]
          have hφ_val : ∀ x : ZMod L, (φ x).val = x.val % q := fun x => by
            have : φ x = ((x.val : ℕ) : ZMod q) := by conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
            rw [this, ZMod.val_natCast]
          obtain ⟨hE0c, hs0_L4, hs0_q4⟩ := card_parity_class_le hq4 (by omega) hqh φ hφ_val S w
            (fun _ => rfl) hw_zero hw_pair (hpar_L4 hLeven) 0 (by omega)
          obtain ⟨hE1c, hs1_L4, hs1_q4⟩ := card_parity_class_le hq4 (by omega) hqh φ hφ_val S w
            (fun _ => rfl) hw_zero hw_pair (hpar_L4 hLeven) 1 (by omega)
          change E0.card = k at hE0c
          change s0 ≤ L / 4 at hs0_L4
          change (k % 2 = 0 ∨ r0 < k) → s0 ≤ (q / 4) * h at hs0_q4
          change E1.card = k at hE1c
          change s1 ≤ L / 4 at hs1_L4
          change (k % 2 = 0 ∨ r1 < k) → s1 ≤ (q / 4) * h at hs1_q4
          have hr0_le : r0 ≤ k := by
            have hc := Finset.card_le_card (Finset.inter_subset_right (s₁ := S.image φ) (s₂ := E0))
            omega
          have hr1_le : r1 ≤ k := by
            have hc := Finset.card_le_card (Finset.inter_subset_right (s₁ := S.image φ) (s₂ := E1))
            omega
          have hv0_of_both : s0 ≤ (q / 4) * h → s1 ≤ (q / 4) * h → S.card ≤ min r (2 * (q / 4)) * h := by
            intro h0 h1
            have h0' : s0 ≤ min r0 (q / 4) * h := by
              by_cases hc : r0 ≤ q / 4; · rw [min_eq_left hc]; exact hs0_r
              · rw [min_eq_right (by omega)]; exact h0
            have h1' : s1 ≤ min r1 (q / 4) * h := by
              by_cases hc : r1 ≤ q / 4; · rw [min_eq_left hc]; exact hs1_r
              · rw [min_eq_right (by omega)]; exact h1
            have hmin_add : min r0 (q / 4) + min r1 (q / 4) ≤ min r (2 * (q / 4)) := by omega
            have hmul := Nat.mul_le_mul_right h hmin_add
            rw [Nat.add_mul] at hmul; omega
          by_cases hfull0 : r0 = k
          · have hr1_lt : r1 < k := by omega
            have hkr : k ≤ r := by omega
            rw [if_pos hkr]; refine le_trans ?_ (le_max_right _ _)
            have h1 := hs1_q4 (Or.inr hr1_lt)
            have h1' : s1 ≤ min (r - k) (q / 4) * h := by
              have : r1 = r - k := by omega
              rw [← this]; by_cases hc : r1 ≤ q / 4
              · rw [min_eq_left hc]; exact hs1_r
              · rw [min_eq_right (by omega)]; exact h1
            omega
          · by_cases hfull1 : r1 = k
            · have hr0_lt : r0 < k := by omega
              have hkr : k ≤ r := by omega
              rw [if_pos hkr]; refine le_trans ?_ (le_max_right _ _)
              have h0 := hs0_q4 (Or.inr hr0_lt)
              have h0' : s0 ≤ min (r - k) (q / 4) * h := by
                have : r0 = r - k := by omega
                rw [← this]; by_cases hc : r0 ≤ q / 4
                · rw [min_eq_left hc]; exact hs0_r
                · rw [min_eq_right (by omega)]; exact h0
              omega
            · have hv := hv0_of_both (hs0_q4 (Or.inr (by omega))) (hs1_q4 (Or.inr (by omega)))
              split_ifs
              · exact le_trans hv (le_max_left _ _)
              · exact hv
    -- Step B: if `2 <= q <= d + 1` and `2 <= h`, also prove `S.card <= r * (h / 2)`!
    by_cases hq_forb : 2 ≤ q ∧ q ≤ d + 1 ∧ 2 ≤ h
    · rw [if_pos hq_forb]
      refine le_min hbase0 ?_
      haveI : NeZero h := ⟨by omega⟩
      rw [hS_sum_img]
      calc ∑ u ∈ S.image φ, w u
          ≤ ∑ _u ∈ S.image φ, (h / 2) := Finset.sum_le_sum fun u hu => by
            obtain ⟨x0, hx0S, rfl⟩ := Finset.mem_image.mp hu
            let Ju : Finset (ZMod h) := Finset.univ.filter fun j => x0 + ((j.val * q : ℕ) : ZMod L) ∈ S
            have hw_le_J : w (φ x0) ≤ Ju.card := by
              refine Finset.card_le_card_of_injOn (fun x => (((x - x0).val / q : ℕ) : ZMod h)) ?_ ?_
              · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
                refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                have hφ0 : φ (x - x0) = 0 := by rw [map_sub, hx.2, sub_self]
                have hq_dvd : q ∣ (x - x0).val := by
                  have h1 : (((x - x0).val : ℕ) : ZMod q) = 0 := by
                    have : φ (x - x0) = (((x - x0).val : ℕ) : ZMod q) := by
                      conv_lhs => rw [← ZMod.natCast_zmod_val (x - x0), map_natCast]
                    rw [← this, hφ0]
                  exact (ZMod.natCast_eq_zero_iff _ _).mp h1
                have hlt : (x - x0).val / q < h := by
                  have := (x - x0).val_lt
                  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by rw [Nat.mul_comm]; omega)
                rw [ZMod.val_natCast_of_lt hlt, Nat.div_mul_cancel hq_dvd, ZMod.natCast_zmod_val, add_sub_cancel]
                exact hx.1
              · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
                have hq1 : q ∣ (x1 - x0).val := by
                  have : (((x1 - x0).val : ℕ) : ZMod q) = 0 := by
                    have hφ0 : φ (x1 - x0) = 0 := by rw [map_sub, hx1.2, sub_self]
                    have h' : φ (x1 - x0) = (((x1 - x0).val : ℕ) : ZMod q) := by
                      conv_lhs => rw [← ZMod.natCast_zmod_val (x1 - x0), map_natCast]
                    rw [← h', hφ0]
                  exact (ZMod.natCast_eq_zero_iff _ _).mp this
                have hq2 : q ∣ (x2 - x0).val := by
                  have : (((x2 - x0).val : ℕ) : ZMod q) = 0 := by
                    have hφ0 : φ (x2 - x0) = 0 := by rw [map_sub, hx2.2, sub_self]
                    have h' : φ (x2 - x0) = (((x2 - x0).val : ℕ) : ZMod q) := by
                      conv_lhs => rw [← ZMod.natCast_zmod_val (x2 - x0), map_natCast]
                    rw [← h', hφ0]
                  exact (ZMod.natCast_eq_zero_iff _ _).mp this
                have hlt1 : (x1 - x0).val / q < h := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by have := (x1 - x0).val_lt; rw [Nat.mul_comm]; omega)
                have hlt2 : (x2 - x0).val / q < h := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by have := (x2 - x0).val_lt; rw [Nat.mul_comm]; omega)
                have hv := congrArg ZMod.val heq
                rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
                have hval : (x1 - x0).val = (x2 - x0).val := by
                  rw [← Nat.div_mul_cancel hq1, ← Nat.div_mul_cancel hq2, hv]
                have hsub := ZMod.val_injective L hval
                linear_combination hsub
            have hJu_forb : ∀ j ∈ Ju, ∀ t : ℕ, 1 ≤ t → t ≤ 1 → j + (t : ZMod h) ∉ Ju := by
              intro j hj t ht1 ht2 hjt
              have ht : t = 1 := by omega
              subst ht
              have hjS := (Finset.mem_filter.mp hj).2
              have hj1S := (Finset.mem_filter.mp hjt).2
              have hstep : (x0 + ((j.val * q : ℕ) : ZMod L)) + (q : ZMod L) =
                  x0 + (((j + 1).val * q : ℕ) : ZMod L) := by
                have hjlt := j.val_lt
                have h1h : (1 : ZMod h).val = 1 := by simpa using ZMod.val_natCast_of_lt (by omega : 1 < h)
                rw [ZMod.val_add, h1h]
                by_cases htop : j.val + 1 < h
                · rw [Nat.mod_eq_of_lt htop]; push_cast; ring
                · have hjeq : j.val + 1 = h := by omega
                  rw [hjeq, Nat.mod_self, Nat.zero_mul, Nat.cast_zero, add_zero]
                  have hhq : j.val * q + q = L := by dsimp [L]; rw [← hqh]; nlinarith
                  have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
                  have hcast : ((j.val * q : ℕ) : ZMod L) + (q : ZMod L) = 0 := by
                    rw [← Nat.cast_add, hhq, hL0]
                  linear_combination hcast
              rw [Nat.cast_one] at hj1S
              exact hforb _ hjS q hq_forb.1 hq_forb.2.1 (by rw [hstep]; exact hj1S)
            have hb := zmod_forb_1_to_r_le_H2 (r := 1) le_rfl hq_forb.2.2 Ju hJu_forb
            omega
        _ = r * (h / 2) := by simp [r]
    · rw [if_neg hq_forb]; exact hbase0

private lemma missBound_le {L d q : ℕ} [NeZero L] [NeZero q]
    (hLq : q ∣ L) (hq : 1 ≤ q) (hdL : d + 3 ≤ L) (base : ℕ)
    (C : Finset (ZMod q)) :
    let φ : ZMod L →+* ZMod q := ZMod.castHom hLq (ZMod q)
    ((Finset.range (d + 3)).filter fun j => φ ((base + j : ℕ) : ZMod L) ∈ C).card ≤
      missBound q C.card d := by
  intro φ
  unfold missBound
  set span := d + 3
  set nfull := span / q
  set rem := span % q
  have hspan : span = nfull * q + rem := (Nat.div_add_mod span q).symm.trans (by rw [Nat.mul_comm])
  have hpart : (Finset.range span).filter (fun j => φ ((base + j : ℕ) : ZMod L) ∈ C) ⊆
      ((Finset.range nfull).biUnion fun b =>
        (Finset.Ico (b * q) (b * q + q)).filter fun j => φ ((base + j : ℕ) : ZMod L) ∈ C) ∪
      ((Finset.Ico (nfull * q) (nfull * q + rem)).filter fun j => φ ((base + j : ℕ) : ZMod L) ∈ C) := by
    intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
    by_cases hlt : j < nfull * q
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j / q, Finset.mem_range.mpr ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hj.2⟩⟩)
      · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr hlt
      · have := Nat.div_mul_le_self j q; omega
      · have hdm := Nat.div_add_mod j q; have hrm := Nat.mod_lt j (by omega : 0 < q); rw [Nat.mul_comm] at hdm; omega
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj.2⟩)
  have hblock_le : ∀ (a len : ℕ), len ≤ q →
      ((Finset.Ico a (a + len)).filter fun j => φ ((base + j : ℕ) : ZMod L) ∈ C).card ≤ min C.card len := by
    intro a len hlen
    refine le_min ?_ ?_
    · refine Finset.card_le_card_of_injOn (fun j => φ ((base + j : ℕ) : ZMod L))
        (fun j hj => Finset.mem_coe.mpr (Finset.mem_filter.mp hj).2) ?_
      intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj1 hj2
      dsimp only at heq
      rw [map_natCast, map_natCast] at heq
      have hsub : ((j1 - a : ℕ) : ZMod q) = ((j2 - a : ℕ) : ZMod q) := by
        have h1 : ((base + a : ℕ) : ZMod q) + ((j1 - a : ℕ) : ZMod q) = ((base + j1 : ℕ) : ZMod q) := by
          rw [← Nat.cast_add]; congr 1; omega
        have h2 : ((base + a : ℕ) : ZMod q) + ((j2 - a : ℕ) : ZMod q) = ((base + j2 : ℕ) : ZMod q) := by
          rw [← Nat.cast_add]; congr 1; omega
        linear_combination h1 - h2 + heq
      have hv := congrArg ZMod.val hsub
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    · calc _ ≤ (Finset.Ico a (a + len)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = len := by rw [Nat.card_Ico]; omega
  have h1 := Finset.card_le_card hpart
  have h2 := Finset.card_union_le ((Finset.range nfull).biUnion fun b =>
      (Finset.Ico (b * q) (b * q + q)).filter fun j => φ ((base + j : ℕ) : ZMod L) ∈ C)
    ((Finset.Ico (nfull * q) (nfull * q + rem)).filter fun j => φ ((base + j : ℕ) : ZMod L) ∈ C)
  have h3 : ((Finset.range nfull).biUnion fun b =>
      (Finset.Ico (b * q) (b * q + q)).filter fun j => φ ((base + j : ℕ) : ZMod L) ∈ C).card ≤ nfull * C.card := by
    refine le_trans Finset.card_biUnion_le ?_
    calc _ ≤ ∑ _b ∈ Finset.range nfull, C.card :=
            Finset.sum_le_sum fun b _ => le_trans (hblock_le (b * q) q le_rfl) (min_le_left _ _)
      _ = nfull * C.card := by simp
  have h4 := hblock_le (nfull * q) rem (le_of_lt (Nat.mod_lt span (by omega : 0 < q)))
  have hmul : nfull * C.card = C.card * nfull := Nat.mul_comm _ _
  dsimp only [nfull, rem] at h1 h2 h3 h4 hmul ⊢
  omega

private lemma foldl_min_le_H2 {α : Type*} (f : α → ℕ) {l : List α} {init : ℕ} {x : α}
    (hx : x ∈ l) : l.foldl (fun acc y => min acc (f y)) init ≤ f x := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hle : ∀ (ys : List α) (acc : ℕ), ys.foldl (fun b y => min b (f y)) acc ≤ acc := by
        intro ys; induction ys with
        | nil => intro acc; exact le_rfl
        | cons y ys' ih' => intro acc; simp only [List.foldl_cons]; exact le_trans (ih' _) (min_le_left _ _)
      exact le_trans (hle as _) (min_le_right _ _)
    · exact ih hmem

private theorem engine_kappaWin :
    ∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
      let L := m + d
      ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
        (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
        (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
        let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
        kappaWin m d S.card T.card ≤
          ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card := by
  intro m d _ hm hd L S T hSne hTne hSforb hTforb D
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
  unfold kappaWin
  rw [if_neg (by omega : ¬ (S.card = 0 ∨ T.card = 0))]
  dsimp only
  -- Apply Kneser's theorem to `D = S - T` with stabilizer `H = stab D`!
  let H := stab D
  have hK := kneser_diff S T hSne hTne
  dsimp only at hK
  set h := (subgroupFinset H).card
  set q := L / h
  obtain ⟨hqh, hqH⟩ := zmod_subgroup_index_mem H
  change q * h = L at hqh
  have hh_pos : 0 < h := card_pos_subgroupFinset H
  have hq_pos : 0 < q := by
    by_contra h0; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, zero_mul] at hqh; dsimp [L] at hqh; omega
  have hq_le_L : q ≤ L := by
    rw [← hqh]; exact Nat.le_mul_of_pos_right q hh_pos
  haveI : NeZero q := ⟨by omega⟩
  have hq_dvd : q ∣ L := dvd_of_mul_right_eq h hqh
  have hL_mod_q : L % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
  have hL_div_q : L / q = h := by rw [← hqh, Nat.mul_div_right h hq_pos]
  -- `q ∈ divs`!
  let divs := (List.range L).filterMap fun k =>
    let q' := k + 1
    if L % q' = 0 then some q' else none
  have hq_mem_divs : q ∈ divs := by
    rw [List.mem_filterMap]
    refine ⟨q - 1, List.mem_range.mpr (by omega), ?_⟩
    have hq1 : q - 1 + 1 = q := by omega
    rw [hq1, if_pos hL_mod_q]
  -- Sufficient to prove `(c_min * h - missBound q c_min d) <= |D ∩ [1, m - 3]|`!
  refine le_trans (foldl_min_le_H2 (fun q' =>
    let h' := L / q'
    let ra := minRForQ L d q' S.card
    let rb := minRForQ L d q' T.card
    let c_min := min q' (max ((S.card + h' - 1) / h') (max ((T.card + h' - 1) / h') (ra + rb - 1)))
    c_min * h' - missBound q' c_min d) hq_mem_divs) ?_
  dsimp only; rw [hL_div_q]
  let φ : ZMod L →+* ZMod q := ZMod.castHom hq_dvd (ZMod q)
  -- Kernel of `φ` is `H`!
  have hker : ∀ z : ZMod L, φ z = 0 ↔ z ∈ H := by
    intro z
    have hSq_eq : subgroupFinset H = (Finset.range h).image (fun j => ((j * q : ℕ) : ZMod L)) := by
      have hsub : (Finset.range h).image (fun j => ((j * q : ℕ) : ZMod L)) ⊆ subgroupFinset H := by
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        rw [mem_subgroupFinset]
        have : ((j * q : ℕ) : ZMod L) = j • ((q : ℕ) : ZMod L) := by simp [nsmul_eq_mul]
        rw [this]; exact H.nsmul_mem hqH j
      have hcard_im : ((Finset.range h).image (fun j => ((j * q : ℕ) : ZMod L))).card = h := by
        rw [Finset.card_image_of_injOn]
        · simp
        · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by nlinarith), ZMod.val_natCast_of_lt (by nlinarith)] at hv
          exact Nat.eq_of_mul_eq_mul_right hq_pos hv
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_im])).symm
    constructor
    · intro hφ0
      have hq_dvd_z : q ∣ z.val := by
        have h1 : ((z.val : ℕ) : ZMod q) = 0 := by
          have : φ z = ((z.val : ℕ) : ZMod q) := by conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
          rw [← this, hφ0]
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      obtain ⟨j, hj⟩ := hq_dvd_z
      have hjlt : j < h := by have := z.val_lt; nlinarith
      have hmem : z ∈ (Finset.range h).image (fun j => ((j * q : ℕ) : ZMod L)) :=
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjlt, by rw [mul_comm, ← hj, ZMod.natCast_zmod_val]⟩
      exact (mem_subgroupFinset H z).mp (hSq_eq.symm ▸ hmem)
    · intro hzH
      have hmem := hSq_eq ▸ (mem_subgroupFinset H z).mpr hzH
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
      rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  -- Hence `φ x = φ y ↔ QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y`!
  have himg_eq_quot : ∀ X : Finset (ZMod L), (X.image φ).card = (X.image (QuotientAddGroup.mk' H)).card := by
    intro X
    have hbij : ∀ x1 x2 : ZMod L, φ x1 = φ x2 ↔ QuotientAddGroup.mk' H x1 = QuotientAddGroup.mk' H x2 := by
      intro x1 x2
      rw [← sub_eq_zero, ← map_sub, hker, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      constructor
      · intro h; convert H.neg_mem h using 1; abel
      · intro h; convert H.neg_mem h using 1; abel
    refine Finset.card_bij (fun u hu => QuotientAddGroup.mk' H (Finset.mem_image.mp hu).choose) ?_ ?_ ?_
    · intro u hu; exact Finset.mem_image_of_mem _ (Finset.mem_image.mp hu).choose_spec.1
    · intro u1 hu1 u2 hu2 heq
      have h1 := (Finset.mem_image.mp hu1).choose_spec.2
      have h2 := (Finset.mem_image.mp hu2).choose_spec.2
      rw [← h1, ← h2]; exact (hbij _ _).mpr heq
    · intro qv hqv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hqv
      refine ⟨φ x, Finset.mem_image_of_mem φ hx, ?_⟩
      exact (hbij _ _).mp (Finset.mem_image.mp (Finset.mem_image_of_mem φ hx)).choose_spec.2
  set rA := (S.image φ).card
  set rB := (T.image φ).card
  set c := (D.image φ).card
  have hc_le_q : c ≤ q := by
    calc c ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ _
      _ = q := ZMod.card q
  have hD_card : D.card = c * h := by
    rw [card_eq_quot_of_le_stab (C := D) (H := H) (le_refl H), ← himg_eq_quot D]
  have hSH_card : (S + subgroupFinset H).card = rA * h := by
    rw [card_add_subgroupFinset_eq_quot S H, ← himg_eq_quot S]
  have hTH_card : (T + subgroupFinset H).card = rB * h := by
    rw [card_add_subgroupFinset_eq_quot T H, ← himg_eq_quot T]
  have hc_ge_rAB : rA + rB - 1 ≤ c := by
    rw [hSH_card, hTH_card, hD_card] at hK
    have : (rA + rB) * h ≤ (c + 1) * h := by linarith
    have : rA + rB ≤ c + 1 := Nat.le_of_mul_le_mul_right this hh_pos
    omega
  have hc_ge_S : (S.card + h - 1) / h ≤ c := by
    have hScD : S.card ≤ c * h := by
      obtain ⟨t0, ht0⟩ := hTne
      rw [← hD_card]
      calc S.card = (S.image (fun x => x - t0)).card := (Finset.card_image_of_injective S sub_left_injective).symm
        _ ≤ D.card := Finset.card_le_card fun z hz => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_image.mpr ⟨(x, t0), Finset.mem_product.mpr ⟨hx, ht0⟩, rfl⟩
    rw [Nat.mul_comm c h] at hScD
    exact (Nat.div_le_iff_le_mul_add_pred hh_pos).mpr (by omega)
  have hc_ge_T : (T.card + h - 1) / h ≤ c := by
    have hTcD : T.card ≤ c * h := by
      obtain ⟨s0, hs0⟩ := hSne
      rw [← hD_card]
      calc T.card = (T.image (fun y => s0 - y)).card := (Finset.card_image_of_injective T (fun y1 y2 h => by linear_combination -h)).symm
        _ ≤ D.card := Finset.card_le_card fun z hz => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_image.mpr ⟨(s0, y), Finset.mem_product.mpr ⟨hs0, hy⟩, rfl⟩
    rw [Nat.mul_comm c h] at hTcD
    exact (Nat.div_le_iff_le_mul_add_pred hh_pos).mpr (by omega)
  -- `minRForQ L d q S.card <= rA` and `minRForQ L d q T.card <= rB`!
  have hminR_le : ∀ (X : Finset (ZMod L)), X.Nonempty →
      (∀ x ∈ X, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ X) →
      minRForQ L d q X.card ≤ (X.image φ).card := by
    intro X hXne hXforb
    have hXcap := card_le_maxDfreeQR hm hd hq_pos hh_pos hqh X hXforb
    have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
    have hrX_pos : 0 < (X.image φ).card := Finset.card_pos.mpr (hXne.image φ)
    have hrX_le : (X.image φ).card ≤ q := by
      calc _ ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ _
        _ = q := ZMod.card q
    unfold minRForQ
    rw [if_neg (by omega : ¬ X.card = 0)]
    cases hfind : (List.range q).find? (fun k => decide (X.card ≤ maxDfreeQR L d q (k + 1))) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind ((X.image φ).card - 1) (List.mem_range.mpr (by omega))
      have h1 : (X.image φ).card - 1 + 1 = (X.image φ).card := by omega
      rw [h1] at hnone
      exact hnone (decide_eq_true hXcap)
    | some k0 =>
      dsimp only
      by_contra hgt
      have hlt : (X.image φ).card - 1 < k0 := by omega
      have hmem := List.mem_of_find?_eq_some hfind
      have hk0_lt : k0 < q := List.mem_range.mp hmem
      have hidx := List.find?_eq_some_iff_getElem.mp hfind
      obtain ⟨_, i, hi, heqi, hprev⟩ := hidx
      have hi_eq : i = k0 := by simpa using heqi
      have hbad := hprev ((X.image φ).card - 1) (by omega)
      have h1 : (X.image φ).card - 1 + 1 = (X.image φ).card := by omega
      simp only [List.getElem_range, h1, Bool.not_eq_true', decide_eq_false_iff_not] at hbad
      exact hbad hXcap
  have hra_le : minRForQ L d q S.card ≤ rA := hminR_le S hSne hSforb
  have hrb_le : minRForQ L d q T.card ≤ rB := hminR_le T hTne hTforb
  set c_min := min q (max ((S.card + h - 1) / h) (max ((T.card + h - 1) / h) (minRForQ L d q S.card + minRForQ L d q T.card - 1)))
  have hc_min_le_c : c_min ≤ c := by
    refine le_trans (min_le_right _ _) ?_
    exact max_le hc_ge_S (max_le hc_ge_T (by omega))
  -- Monotonicity of `c ↦ c * h - missBound q c d`: since `d + 3 < L = q * h`, `(d + 3) / q + 1 <= h`!
  have hmono_c : c_min * h - missBound q c_min d ≤ c * h - missBound q c d := by
    have hd_lt : d + 3 < q * h := by rw [hqh]; dsimp [L]; omega
    have hstep : (d + 3) / q + 1 ≤ h := by
      have hlt := (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [Nat.mul_comm]; exact hd_lt)
      omega
    unfold missBound; dsimp only
    have hdiff_m : (c * ((d + 3) / q) + min c ((d + 3) % q)) -
        (c_min * ((d + 3) / q) + min c_min ((d + 3) % q)) ≤ (c - c_min) * h := by
      have hmin_diff : min c ((d + 3) % q) ≤ min c_min ((d + 3) % q) + (c - c_min) := by omega
      have hmul_sub : (c - c_min) * ((d + 3) / q) + (c - c_min) = (c - c_min) * ((d + 3) / q + 1) := by ring
      have hmul_le : (c - c_min) * ((d + 3) / q + 1) ≤ (c - c_min) * h := Nat.mul_le_mul_left _ hstep
      have hdist : c * ((d + 3) / q) = c_min * ((d + 3) / q) + (c - c_min) * ((d + 3) / q) := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hc_min_le_c]
      omega
    have hch : c * h = c_min * h + (c - c_min) * h := by rw [← Nat.add_mul, Nat.add_sub_of_le hc_min_le_c]
    omega
  -- Finally relate `c * h - missBound q c d` to `((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card`!
  refine le_trans hmono_c ?_
  have hD_inv : ∀ z : ZMod L, z ∈ D ↔ φ z ∈ D.image φ := by
    intro z; constructor
    · exact Finset.mem_image_of_mem φ
    · intro hmem; obtain ⟨d0, hd0, hφeq⟩ := Finset.mem_image.mp hmem
      have hz_sub : z - d0 ∈ H := (hker (z - d0)).mp (by rw [map_sub, hφeq, sub_self])
      have := (mem_stab_iff_forall.mp hz_sub) d0 hd0
      simpa [sub_add_cancel] using this
  let Win : Finset ℕ := (Finset.Icc (1 : ℕ) (m - 3)).filter fun r => (r : ZMod L) ∈ D
  let Out : Finset ℕ := (Finset.range (d + 3)).filter fun j => φ ((m - 2 + j : ℕ) : ZMod L) ∈ D.image φ
  have hD_split : D.card ≤ Win.card + Out.card := by
    have hsub : D ⊆ Win.image (fun r : ℕ => (r : ZMod L)) ∪
        Out.image (fun j : ℕ => ((m - 2 + j : ℕ) : ZMod L)) := by
      intro z hz
      have hzlt := z.val_lt
      by_cases h0 : z.val = 0
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d + 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩)
        · have heq : ((m - 2 + (d + 2) : ℕ) : ZMod L) = z := by
            have : m - 2 + (d + 2) = L := by dsimp [L]; omega
            rw [this, ZMod.natCast_self]; exact ZMod.val_injective L (by rw [ZMod.val_zero, h0])
          rw [heq]; exact (hD_inv z).mp hz
        · have : m - 2 + (d + 2) = L := by dsimp [L]; omega
          rw [this, ZMod.natCast_self]; exact ZMod.val_injective L (by rw [ZMod.val_zero, h0])
      · by_cases hmid : z.val ≤ m - 3
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z.val,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmid⟩, by rwa [ZMod.natCast_zmod_val]⟩,
            ZMod.natCast_zmod_val z⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z.val - (m - 2),
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩)
          · have heq : ((m - 2 + (z.val - (m - 2)) : ℕ) : ZMod L) = z := by
              have : m - 2 + (z.val - (m - 2)) = z.val := by omega
              rw [this, ZMod.natCast_zmod_val]
            rw [heq]; exact (hD_inv z).mp hz
          · have : m - 2 + (z.val - (m - 2)) = z.val := by omega
            rw [this, ZMod.natCast_zmod_val]
    calc D.card ≤ (Win.image (fun r : ℕ => (r : ZMod L)) ∪ Out.image (fun j : ℕ => ((m - 2 + j : ℕ) : ZMod L))).card :=
          Finset.card_le_card hsub
      _ ≤ (Win.image (fun r : ℕ => (r : ZMod L))).card + (Out.image (fun j : ℕ => ((m - 2 + j : ℕ) : ZMod L))).card :=
          Finset.card_union_le _ _
      _ ≤ Win.card + Out.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hOut_le : Out.card ≤ missBound q c d := missBound_le hq_dvd hq_pos (by dsimp [L]; omega) (m - 2) (D.image φ)
  have hWin_le : Win.card ≤ ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card := by
    refine Finset.card_le_card_of_injOn (fun r : ℕ => (r : ZMod L)) ?_ ?_
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, hr.2⟩
      simp only [Finset.bind_def, Finset.mem_sup, Finset.mem_Icc]
      exact ⟨r, hr.1, by simp [pure]⟩
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr1 hr2
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by dsimp [L]; omega), ZMod.val_natCast_of_lt (by dsimp [L]; omega)] at hv
      exact hv
  omega

end Erdos556EvenH3R1H2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2
  exact ⟨Erdos556EvenH3R1H2.engine_gap_partition,
   Erdos556EvenH3R1H2.engine_kappaWin,
   Erdos556EvenH3R1H2.engine_zipper_hall⟩
