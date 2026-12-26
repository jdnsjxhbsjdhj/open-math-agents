import OMAReductions.R_Green2_green_2_R3

/-!
# Compression of reflection-graph labels (`Green2.green_2.R3.H3`)

We prove `OMA.R_Green2_green_2_R3.H3` in four elementary combinatorial steps:
1. From `(B * (6 * r) + 1) * k < W.card` and independence number `≤ k` of the reflection graph
   on `W` with midpoint labels in `U`, greedy independent-set extraction produces a nonempty
   subset `W₀ ⊆ W` of minimum degree `> 6 * r * B`, so `∑_{z ∈ T₀} m₀(z) > 6 * r * B * |W₀|`.
2. Any label family `J ⊆ T₀` admitting no nonzero integer relation `∑_{w ∈ J} a_w w = 0` of
   `ℓ¹`-norm `≤ 2 * r` satisfies `∑_{z ∈ J} m₀(z) ≤ 6 * r * |W₀|`: otherwise pruning vertices of
   degree `≤ 3 * r` leaves a nonempty induced subgraph `V₀ ⊆ W₀` of minimum degree `> 3 * r`,
   where the length-`i` and length-`(i + 1)` walk-reachability sets `A_i, A_{i+1}` from a fixed
   `v₀ ∈ V₀` satisfy `2 * |A_i| ≤ |A_{i+1}|` for `i < r` (every edge label must appear in the
   chosen length-`i` or length-`(i + 1)` walk to avoid a short alternating relation), forcing
   `2^r ≤ |A_r| ≤ |W| < 2^r`, a contradiction.
3. Sorting `T₀` in nonincreasing order of multiplicity `m₀` and greedily forming prefix bases
   `J_t ⊆ T_t = {z_0, ..., z_{t-1}}` ensures every `z ∈ T_t` is covered by `J_t` and `J_M` has
   no nonzero relation of `ℓ¹`-norm `≤ 2 * r`.
4. By Abel summation on the nonincreasing sequence `m₀(z_s)`, some prefix `(T_t, J_t)` satisfies
   `B * J_t.card < T_t.card`.
-/

namespace Green2R3H3

open Finset
open scoped Pointwise Classical

/- ### Part 1: Sumset helpers for short signed integer linear combinations -/

private lemma zero_mem_sym (J : Finset ℤ) : (0 : ℤ) ∈ insert 0 (J ∪ -J) :=
  Finset.mem_insert_self 0 _

private lemma zero_mem_nsmul {V : Finset ℤ} (h0 : (0 : ℤ) ∈ V) : ∀ n : ℕ, (0 : ℤ) ∈ n • V
  | 0 => by simp
  | n + 1 => by
    rw [succ_nsmul]
    simpa using Finset.add_mem_add (zero_mem_nsmul h0 n) h0

private lemma nsmul_mono_of_zero_mem {V : Finset ℤ} (h0 : (0 : ℤ) ∈ V) {m n : ℕ}
    (hmn : m ≤ n) : m • V ⊆ n • V := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, succ_nsmul]
    exact (ih (Nat.le_add_right m d)).trans fun x hx => by
      simpa using Finset.add_mem_add hx h0

private lemma nsmul_subset_nsmul {V₁ V₂ : Finset ℤ} (h : V₁ ⊆ V₂) :
    ∀ n : ℕ, n • V₁ ⊆ n • V₂
  | 0 => by simp
  | n + 1 => by
    rw [succ_nsmul, succ_nsmul]
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact Finset.add_mem_add (nsmul_subset_nsmul h n ha) (h hb)

private lemma int_mul_mem_sym_nsmul {J : Finset ℤ} {z : ℤ} (hz : z ∈ J) (c : ℤ) :
    c * z ∈ c.natAbs • insert 0 (J ∪ -J) := by
  have hpos : ∀ n : ℕ, ∀ w ∈ insert (0 : ℤ) (J ∪ -J), (n : ℤ) * w ∈ n • insert 0 (J ∪ -J) := by
    intro n w hw
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact Finset.add_mem_add ih hw
  rcases le_or_gt 0 c with hc | hc
  · have hcEq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc
    rw [← hcEq]
    exact hpos c.natAbs z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
  · have hcEq : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos hc.le
    have hmul : c * z = (c.natAbs : ℤ) * (-z) := by rw [hcEq]; ring
    rw [hmul]
    have hneg : -z ∈ insert (0 : ℤ) (J ∪ -J) :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_neg.mpr (by simpa using hz)))
    exact hpos c.natAbs (-z) hneg

private lemma linear_comb_mem_nsmul {J : Finset ℤ} (a : ℤ → ℤ) {K : ℕ}
    (hK : ∑ z ∈ J, (a z).natAbs ≤ K) :
    (∑ z ∈ J, a z * z) ∈ K • insert 0 (J ∪ -J) := by
  have hstep : ∀ S ⊆ J, (∑ z ∈ S, a z * z) ∈ (∑ z ∈ S, (a z).natAbs) • insert 0 (J ∪ -J) := by
    intro S hSJ
    induction S using Finset.induction with
    | empty => simp
    | @insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, add_nsmul]
      have hxJ : x ∈ J := hSJ (Finset.mem_insert_self x S)
      have hSsub : S ⊆ J := fun y hy => hSJ (Finset.mem_insert_of_mem hy)
      exact Finset.add_mem_add (int_mul_mem_sym_nsmul hxJ (a x)) (ih hSsub)
  exact nsmul_mono_of_zero_mem (zero_mem_sym J) hK (hstep J Subset.rfl)

private def Covered (r : ℕ) (J : Finset ℤ) (z : ℤ) : Prop :=
  ∃ b : ℤ, b ≠ 0 ∧ b.natAbs ≤ 2 * r ∧ b * z ∈ (2 * r) • insert 0 (J ∪ -J)

private lemma covered_mono {r : ℕ} {J₁ J₂ : Finset ℤ} (hsub : J₁ ⊆ J₂) {z : ℤ}
    (hc : Covered r J₁ z) : Covered r J₂ z := by
  obtain ⟨b, hb0, hble, hmem⟩ := hc
  refine ⟨b, hb0, hble, nsmul_subset_nsmul ?_ (2 * r) hmem⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact Finset.mem_insert_self 0 _
  · refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_union.mp hx' with h1 | h2
    · exact Finset.mem_union_left _ (hsub h1)
    · rcases Finset.mem_neg.mp h2 with ⟨y, hy, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_neg.mpr ⟨y, hsub hy, rfl⟩)

private lemma covered_self {r : ℕ} (hr : 1 ≤ r) {J : Finset ℤ} {z : ℤ} (hz : z ∈ J) :
    Covered r J z := by
  refine ⟨1, one_ne_zero, by omega, ?_⟩
  have h1 : (1 : ℤ) * z ∈ (1 : ℤ).natAbs • insert 0 (J ∪ -J) := int_mul_mem_sym_nsmul hz 1
  exact nsmul_mono_of_zero_mem (zero_mem_sym J) (by omega) h1

/- ### Part 2: Graph pruning (greedy independent set and average-degree core) -/

private def adjSet (F : Finset ℤ) (V : Finset ℤ) (x : ℤ) : Finset ℤ :=
  V.filter fun y => y ≠ x ∧ ∃ z ∈ F, x + y = 2 * z

private lemma mem_adjSet {F V : Finset ℤ} {x y : ℤ} :
    y ∈ adjSet F V x ↔ y ∈ V ∧ y ≠ x ∧ ∃ z ∈ F, x + y = 2 * z := by
  simp [adjSet]

private lemma adjSet_symm {F V : Finset ℤ} {x y : ℤ} (hx : x ∈ V) :
    y ∈ adjSet F V x → x ∈ adjSet F V y := by
  intro h
  rcases mem_adjSet.mp h with ⟨_, hne, z, hz, hsum⟩
  exact mem_adjSet.mpr ⟨hx, hne.symm, z, hz, by omega⟩

private lemma exists_min_deg_of_alpha_le {W U : Finset ℤ} {k D : ℕ}
    (hbig : (D + 1) * k < W.card)
    (halpha : ∀ Y ⊆ W, k < Y.card → ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ ∃ z ∈ U, x + y = 2 * z) :
    ∃ W₀ ⊆ W, W₀.Nonempty ∧ ∀ x ∈ W₀, D < (adjSet U W₀ x).card := by
  by_contra hno
  push Not at hno
  -- Build an independent set Y ⊆ W with W.card ≤ (D + 1) * Y.card by strong induction
  have hbuild : ∀ V ⊆ W, ∃ Y ⊆ V,
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ z ∈ U, x + y ≠ 2 * z) ∧
      V.card ≤ (D + 1) * Y.card := by
    intro V
    induction hn : V.card using Nat.strong_induction_on generalizing V with
    | h m ih =>
      intro hVW
      by_cases hne : V.Nonempty
      · obtain ⟨v, hvV, hdeg⟩ := hno V hVW hne
        let Nv := insert v (adjSet U V v)
        let V' := V \ Nv
        have hvNv : v ∈ Nv := Finset.mem_insert_self v _
        have hV'sub : V' ⊆ V := Finset.sdiff_subset
        have hV'lt : V'.card < m := by
          rw [← hn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hV'sub, fun heq => ?_⟩
          have : v ∈ V' := heq ▸ hvV
          exact (Finset.mem_sdiff.mp this).2 hvNv
        obtain ⟨Y', hY'V', hY'ind, hV'le⟩ := ih V'.card hV'lt V' rfl (hV'sub.trans hVW)
        have hv_not_Y' : v ∉ Y' := fun hv => (Finset.mem_sdiff.mp (hY'V' hv)).2 hvNv
        refine ⟨insert v Y', ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hvV
          · exact hV'sub (hY'V' hx')
        · intro x hx y hy hxy z hz hsum
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hxy rfl
          · have hyV' := hY'V' hy'
            have hyV : y ∈ V := hV'sub hyV'
            have hyNot : y ∉ Nv := (Finset.mem_sdiff.mp hyV').2
            exact hyNot (Finset.mem_insert_of_mem (mem_adjSet.mpr ⟨hyV, hxy.symm, z, hz, hsum⟩))
          · have hxV' := hY'V' hx'
            have hxV : x ∈ V := hV'sub hxV'
            have hxNot : x ∉ Nv := (Finset.mem_sdiff.mp hxV').2
            exact hxNot (Finset.mem_insert_of_mem
              (mem_adjSet.mpr ⟨hxV, hxy, z, hz, by omega⟩))
          · exact hY'ind x hx' y hy' hxy z hz hsum
        · have hNv_card : Nv.card ≤ D + 1 := by
            have h1 : Nv.card ≤ (adjSet U V v).card + 1 := Finset.card_insert_le _ _
            omega
          have hV_le : V.card ≤ V'.card + Nv.card := by
            have hsub : V ⊆ V' ∪ Nv := by
              intro x hx
              by_cases hxN : x ∈ Nv
              · exact Finset.mem_union_right _ hxN
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxN⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [Finset.card_insert_of_notMem hv_not_Y']
          nlinarith
      · have hVe : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hVe
        simp only [Finset.card_empty] at hn
        subst hn
        exact ⟨∅, Subset.rfl, by simp, by simp⟩
  obtain ⟨Y, hYW, hYind, hWle⟩ := hbuild W Subset.rfl
  have hklt : k < Y.card := by nlinarith
  obtain ⟨x, hx, y, hy, hxy, z, hz, hsum⟩ := halpha Y hYW hklt
  exact hYind x hx y hy hxy z hz hsum

private lemma exists_core_of_avg_deg {W₀ F : Finset ℤ} {d : ℕ}
    (havg : 2 * d * W₀.card < ∑ x ∈ W₀, (adjSet F W₀ x).card) :
    ∃ V₀ ⊆ W₀, V₀.Nonempty ∧ ∀ x ∈ V₀, d < (adjSet F V₀ x).card := by
  have hrec : ∀ V ⊆ W₀, 2 * d * V.card < ∑ x ∈ V, (adjSet F V x).card →
      ∃ V₀ ⊆ V, V₀.Nonempty ∧ ∀ x ∈ V₀, d < (adjSet F V₀ x).card := by
    intro V
    induction hn : V.card using Nat.strong_induction_on generalizing V with
    | h m ih =>
      intro hVW hsum
      have hne : V.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp] at hsum
        simp at hsum
      by_cases hall : ∀ x ∈ V, d < (adjSet F V x).card
      · exact ⟨V, Subset.rfl, hne, hall⟩
      · push Not at hall
        obtain ⟨v, hvV, hdegv⟩ := hall
        let V' := V.erase v
        have hV'card : V'.card + 1 = V.card := by
          have := Finset.card_erase_add_one hvV
          omega
        have hV'lt : V'.card < m := by omega
        -- Relate degree sum in V' to degree sum in V
        have hdrop : ∑ x ∈ V, (adjSet F V x).card ≤
            (∑ x ∈ V', (adjSet F V' x).card) + 2 * (adjSet F V v).card := by
          have hsplit : ∑ x ∈ V, (adjSet F V x).card =
              (adjSet F V v).card + ∑ x ∈ V', (adjSet F V x).card := by
            rw [← Finset.add_sum_erase V (fun x => (adjSet F V x).card) hvV]
          rw [hsplit]
          have hdiff : ∀ x ∈ V', (adjSet F V x).card =
              (adjSet F V' x).card + (if x ∈ adjSet F V v then 1 else 0) := by
            intro x hx'
            have hxV : x ∈ V := Finset.mem_of_mem_erase hx'
            have hxv : x ≠ v := Finset.ne_of_mem_erase hx'
            have herase : adjSet F V' x = (adjSet F V x).erase v := by
              ext y
              simp only [mem_adjSet, Finset.mem_erase, V']
              tauto
            rw [herase]
            by_cases hxv_adj : x ∈ adjSet F V v
            · have hv_adj : v ∈ adjSet F V x := adjSet_symm hvV hxv_adj
              rw [if_pos hxv_adj, Finset.card_erase_add_one hv_adj]
            · have hv_not : v ∉ adjSet F V x := fun h => hxv_adj (adjSet_symm hxV h)
              rw [if_neg hxv_adj, Finset.erase_eq_of_notMem hv_not, Nat.add_zero]
          have hsum_eq : ∑ x ∈ V', (adjSet F V x).card =
              (∑ x ∈ V', (adjSet F V' x).card) +
                ∑ x ∈ V', (if x ∈ adjSet F V v then 1 else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl hdiff
          have hind_le : (∑ x ∈ V', (if x ∈ adjSet F V v then 1 else 0)) ≤ (adjSet F V v).card := by
            rw [← Finset.card_filter]
            exact Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
          omega
        have hsum' : 2 * d * V'.card < ∑ x ∈ V', (adjSet F V' x).card := by
          have hm : V'.card + 1 = m := by omega
          have : 2 * d * m = 2 * d * V'.card + 2 * d := by rw [← hm]; ring
          omega
        obtain ⟨V₀, hV₀V', hV₀ne, hV₀deg⟩ :=
          ih V'.card hV'lt V' rfl ((Finset.erase_subset v V).trans hVW) hsum'
        exact ⟨V₀, hV₀V'.trans (Finset.erase_subset v V), hV₀ne, hV₀deg⟩
  exact hrec W₀ Subset.rfl havg

/- ### Part 3: Alternating walks and doubling in a relation-free label family -/

private def altSum : List ℤ → ℤ
  | [] => 0
  | z :: L => z - altSum L

private def altCoeff (w : ℤ) : List ℤ → ℤ
  | [] => 0
  | z :: L => (if z = w then 1 else 0) - altCoeff w L

private lemma altCoeff_eq_zero_of_notMem {w : ℤ} :
    ∀ {L : List ℤ}, w ∉ L → altCoeff w L = 0
  | [], _ => rfl
  | z :: L, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [altCoeff, if_neg (Ne.symm hnot.1), altCoeff_eq_zero_of_notMem hnot.2, sub_self]

private lemma altSum_eq_sum_altCoeff {F : Finset ℤ} :
    ∀ {L : List ℤ}, (∀ z ∈ L, z ∈ F) →
      altSum L = ∑ w ∈ F, altCoeff w L * w
  | [], _ => by simp [altSum, altCoeff]
  | z :: L, hLF => by
    have hzF : z ∈ F := hLF z (by simp)
    have hL' : ∀ u ∈ L, u ∈ F := fun u hu => hLF u (by simp [hu])
    rw [altSum, altSum_eq_sum_altCoeff hL']
    have hcoeff : ∀ w ∈ F, altCoeff w (z :: L) * w =
        (if w = z then z else 0) - altCoeff w L * w := by
      intro w _
      dsimp only [altCoeff]
      by_cases hwz : w = z
      · subst hwz; simp; ring
      · have hzw : z ≠ w := Ne.symm hwz
        simp [hwz, hzw]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_sub_distrib, Finset.sum_ite_eq' F z, if_pos hzF]

private lemma sum_natAbs_altCoeff_le (F : Finset ℤ) :
    ∀ L : List ℤ, ∑ w ∈ F, (altCoeff w L).natAbs ≤ L.length
  | [] => by simp [altCoeff]
  | z :: L => by
    have hstep : ∀ w ∈ F, (altCoeff w (z :: L)).natAbs ≤
        (if w = z then 1 else 0) + (altCoeff w L).natAbs := by
      intro w _
      dsimp only [altCoeff]
      have htri := Int.natAbs_sub_le (if z = w then (1 : ℤ) else 0) (altCoeff w L)
      by_cases hwz : w = z
      · subst hwz; simpa using htri
      · have hzw : z ≠ w := Ne.symm hwz
        simp [hwz, hzw]
    calc ∑ w ∈ F, (altCoeff w (z :: L)).natAbs
        ≤ ∑ w ∈ F, ((if w = z then 1 else 0) + (altCoeff w L).natAbs) :=
          Finset.sum_le_sum hstep
      _ = (∑ w ∈ F, (if w = z then 1 else 0)) + ∑ w ∈ F, (altCoeff w L).natAbs :=
          Finset.sum_add_distrib
      _ ≤ 1 + L.length := by
          have h1 : (∑ w ∈ F, (if w = z then 1 else 0)) ≤ 1 := by
            rw [Finset.sum_ite_eq' F z]; split_ifs <;> omega
          exact Nat.add_le_add h1 (sum_natAbs_altCoeff_le F L)
      _ = (z :: L).length := by simp [Nat.add_comm]

private def RelationFree (r : ℕ) (F : Finset ℤ) : Prop :=
  ∀ a : ℤ → ℤ, (∑ w ∈ F, (a w).natAbs) ≤ 2 * r →
    (∑ w ∈ F, a w * w) = 0 → ∀ w ∈ F, a w = 0

private lemma relationFree_edge_sum_le {W₀ F : Finset ℤ} {r : ℕ}
    (hWlt : W₀.card < 2 ^ r) (hRF : RelationFree r F) :
    ∑ x ∈ W₀, (adjSet F W₀ x).card ≤ 6 * r * W₀.card := by
  by_contra hgt
  push Not at hgt
  have havg : 2 * (3 * r) * W₀.card < ∑ x ∈ W₀, (adjSet F W₀ x).card := by
    have : 2 * (3 * r) * W₀.card = 6 * r * W₀.card := by ring
    omega
  obtain ⟨V₀, hV₀W, hV₀ne, hV₀deg⟩ := exists_core_of_avg_deg havg
  obtain ⟨v₀, hv₀⟩ := hV₀ne
  -- Define walk-reachability sets A_i ⊆ V₀ by induction on i
  let A : ℕ → Finset ℤ := Nat.rec {v₀} fun _ S => S.biUnion fun u => adjSet F V₀ u
  have hA_sub : ∀ i : ℕ, A i ⊆ V₀ := by
    intro i
    induction i with
    | zero => exact Finset.singleton_subset_iff.mpr hv₀
    | succ i _ =>
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨u, _, huv⟩
      exact (mem_adjSet.mp huv).1
  have hA_walk : ∀ i : ℕ, ∀ v ∈ A i,
      ∃ L : List ℤ, L.length = i ∧ (∀ z ∈ L, z ∈ F) ∧
        v = (-1 : ℤ) ^ i * v₀ + 2 * altSum L := by
    intro i
    induction i with
    | zero =>
      intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact ⟨[], rfl, by simp, by simp [altSum]⟩
    | succ i ih =>
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨u, hu, huv⟩
      obtain ⟨L, hLlen, hLF, huEq⟩ := ih u hu
      obtain ⟨_, _, z, hzF, hsum⟩ := mem_adjSet.mp huv
      refine ⟨z :: L, by simp [hLlen], ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hwL
        · exact hzF
        · exact hLF w hwL
      · rw [altSum, pow_succ]
        linarith
  -- Choose one walk list per vertex in A i
  have hdouble : ∀ i < r, 2 * (A i).card ≤ (A (i + 1)).card := by
    classical
    intro i hi
    have hcho_i : ∀ u ∈ A i, ∃ L : List ℤ, L.length = i ∧ (∀ z ∈ L, z ∈ F) ∧
        u = (-1 : ℤ) ^ i * v₀ + 2 * altSum L := hA_walk i
    have hcho_i1 : ∀ v ∈ A (i + 1), ∃ L : List ℤ, L.length = i + 1 ∧ (∀ z ∈ L, z ∈ F) ∧
        v = (-1 : ℤ) ^ (i + 1) * v₀ + 2 * altSum L := hA_walk (i + 1)
    let p : ℤ → List ℤ := fun u =>
      @dite (List ℤ) (u ∈ A i) (Classical.propDecidable _)
        (fun h => (hcho_i u h).choose) (fun _ => [])
    let q : ℤ → List ℤ := fun v =>
      @dite (List ℤ) (v ∈ A (i + 1)) (Classical.propDecidable _)
        (fun h => (hcho_i1 v h).choose) (fun _ => [])
    have hp_spec : ∀ u (h : u ∈ A i),
        (p u).length = i ∧ (∀ z ∈ p u, z ∈ F) ∧ u = (-1 : ℤ) ^ i * v₀ + 2 * altSum (p u) := by
      intro u hu
      have hdef : p u = (hcho_i u hu).choose := @dif_pos _ (Classical.propDecidable _) hu _ _ _
      rw [hdef]
      exact (hcho_i u hu).choose_spec
    have hq_spec : ∀ v (h : v ∈ A (i + 1)),
        (q v).length = i + 1 ∧ (∀ z ∈ q v, z ∈ F) ∧
          v = (-1 : ℤ) ^ (i + 1) * v₀ + 2 * altSum (q v) := by
      intro v hv
      have hdef : q v = (hcho_i1 v hv).choose := @dif_pos _ (Classical.propDecidable _) hv _ _ _
      rw [hdef]
      exact (hcho_i1 v hv).choose_spec
    -- Directed edges from A i to A (i+1)
    let E : Finset (ℤ × ℤ) :=
      (A i ×ˢ A (i + 1)).filter fun e => e.2 ∈ adjSet F V₀ e.1
    -- Lower bound on E.card
    have hE_lb : (3 * r + 1) * (A i).card ≤ E.card := by
      have hfib : E.card = ∑ u ∈ A i, (E.filter fun e => e.1 = u).card :=
        Finset.card_eq_sum_card_fiberwise fun e he => (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
      rw [hfib]
      have hdeg_le : ∀ u ∈ A i, 3 * r + 1 ≤ (E.filter fun e => e.1 = u).card := by
        intro u hu
        have hdeg := hV₀deg u (hA_sub i hu)
        have hinj : (adjSet F V₀ u).card ≤ (E.filter fun e => e.1 = u).card := by
          apply Finset.card_le_card_of_injOn (fun v => (u, v))
          · intro v hv
            have hvA : v ∈ A (i + 1) := Finset.mem_biUnion.mpr ⟨u, hu, hv⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hvA⟩, hv⟩, rfl⟩
          · intro v₁ _ v₂ _ heq
            exact (Prod.mk.inj heq).2
        omega
      calc (3 * r + 1) * (A i).card
          = ∑ _u ∈ A i, (3 * r + 1) := by simp [mul_comm]
        _ ≤ ∑ u ∈ A i, (E.filter fun e => e.1 = u).card := Finset.sum_le_sum hdeg_le
    -- Every edge e = (u, v) ∈ E has its unique label z = (u + v) / 2 in p u or q v
    have hcover_E : E ⊆
        ((A i).biUnion fun u => (p u).toFinset.image fun z => (u, 2 * z - u)) ∪
        ((A (i + 1)).biUnion fun v => (q v).toFinset.image fun z => (2 * z - v, v)) := by
      intro e he
      rcases e with ⟨u, v⟩
      have hprod := (Finset.mem_filter.mp he).1
      have hu : u ∈ A i := (Finset.mem_product.mp hprod).1
      have hv : v ∈ A (i + 1) := (Finset.mem_product.mp hprod).2
      have hadj : v ∈ adjSet F V₀ u := (Finset.mem_filter.mp he).2
      obtain ⟨_, _, z, hzF, hsum⟩ := mem_adjSet.mp hadj
      by_cases hz_in : z ∈ p u ∨ z ∈ q v
      · rcases hz_in with hzp | hzq
        · apply Finset.mem_union_left
          refine Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨z, List.mem_toFinset.mpr hzp, ?_⟩⟩
          exact Prod.ext rfl (by omega)
        · apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨z, List.mem_toFinset.mpr hzq, ?_⟩⟩
          exact Prod.ext (by omega) rfl
      · exfalso
        push Not at hz_in
        obtain ⟨hp_len, hp_F, hu_eq⟩ := hp_spec u hu
        obtain ⟨hq_len, hq_F, hv_eq⟩ := hq_spec v hv
        have hcancel : (-1 : ℤ) ^ i * v₀ + (-1 : ℤ) ^ (i + 1) * v₀ = 0 := by
          rw [pow_succ]; ring
        have hz_eq : z = altSum (p u) + altSum (q v) := by
          have : 2 * z = 2 * (altSum (p u) + altSum (q v)) := by
            linarith [hsum, hu_eq, hv_eq, hcancel]
          omega
        let a : ℤ → ℤ := fun w =>
          (if w = z then 1 else 0) - altCoeff w (p u) - altCoeff w (q v)
        have ha_sum : ∑ w ∈ F, a w * w = 0 := by
          have h1 : ∀ w ∈ F, a w * w =
              (if w = z then z else 0) - altCoeff w (p u) * w - altCoeff w (q v) * w := by
            intro w _
            dsimp only [a]
            by_cases hwz : w = z
            · subst hwz; simp; ring
            · simp [hwz]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.sum_ite_eq' F z, if_pos hzF,
            ← altSum_eq_sum_altCoeff hp_F, ← altSum_eq_sum_altCoeff hq_F]
          omega
        have ha_norm : ∑ w ∈ F, (a w).natAbs ≤ 2 * r := by
          have hterm : ∀ w ∈ F, (a w).natAbs ≤
              (if w = z then 1 else 0) + (altCoeff w (p u)).natAbs + (altCoeff w (q v)).natAbs := by
            intro w _
            dsimp only [a]
            have h1 := Int.natAbs_sub_le ((if w = z then (1 : ℤ) else 0) - altCoeff w (p u))
              (altCoeff w (q v))
            have h2 := Int.natAbs_sub_le (if w = z then (1 : ℤ) else 0) (altCoeff w (p u))
            have h3 : (if w = z then (1 : ℤ) else 0).natAbs = if w = z then 1 else 0 := by
              split_ifs <;> rfl
            omega
          calc ∑ w ∈ F, (a w).natAbs
              ≤ ∑ w ∈ F, ((if w = z then 1 else 0) + (altCoeff w (p u)).natAbs +
                  (altCoeff w (q v)).natAbs) := Finset.sum_le_sum hterm
            _ = (∑ w ∈ F, (if w = z then 1 else 0)) +
                  (∑ w ∈ F, (altCoeff w (p u)).natAbs) +
                  (∑ w ∈ F, (altCoeff w (q v)).natAbs) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ ≤ 1 + (p u).length + (q v).length := by
                have h1 : (∑ w ∈ F, (if w = z then 1 else 0)) ≤ 1 := by
                  rw [Finset.sum_ite_eq' F z, if_pos hzF]
                have h2 := sum_natAbs_altCoeff_le F (p u)
                have h3 := sum_natAbs_altCoeff_le F (q v)
                omega
            _ = 2 * i + 2 := by rw [hp_len, hq_len]; ring
            _ ≤ 2 * r := by omega
        have haz0 : a z = 0 := hRF a ha_norm ha_sum z hzF
        have haz1 : a z = 1 := by
          dsimp only [a]
          rw [if_pos rfl, altCoeff_eq_zero_of_notMem hz_in.1, altCoeff_eq_zero_of_notMem hz_in.2]
          ring
        omega
    -- Upper bound on E.card
    have hE_ub : E.card ≤ i * (A i).card + (i + 1) * (A (i + 1)).card := by
      have h1 : ((A i).biUnion fun u => (p u).toFinset.image fun z => (u, 2 * z - u)).card ≤
          i * (A i).card := by
        calc _ ≤ ∑ u ∈ A i, ((p u).toFinset.image fun z => (u, 2 * z - u)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ u ∈ A i, i := Finset.sum_le_sum fun u hu => by
                calc ((p u).toFinset.image fun z => (u, 2 * z - u)).card
                    ≤ (p u).toFinset.card := Finset.card_image_le
                  _ ≤ (p u).length := List.toFinset_card_le (p u)
                  _ = i := (hp_spec u hu).1
          _ = i * (A i).card := by simp [mul_comm]
      have h2 : ((A (i + 1)).biUnion fun v => (q v).toFinset.image fun z => (2 * z - v, v)).card ≤
          (i + 1) * (A (i + 1)).card := by
        calc _ ≤ ∑ v ∈ A (i + 1), ((q v).toFinset.image fun z => (2 * z - v, v)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ v ∈ A (i + 1), (i + 1) := Finset.sum_le_sum fun v hv => by
                calc ((q v).toFinset.image fun z => (2 * z - v, v)).card
                    ≤ (q v).toFinset.card := Finset.card_image_le
                  _ ≤ (q v).length := List.toFinset_card_le (q v)
                  _ = i + 1 := (hq_spec v hv).1
          _ = (i + 1) * (A (i + 1)).card := by simp [mul_comm]
      exact (Finset.card_le_card hcover_E).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
    -- Combine: (3r + 1) |A_i| <= i |A_i| + (i + 1) |A_{i+1}| with i < r gives 2 |A_i| <= |A_{i+1}|
    nlinarith
  have hpow : ∀ t ≤ r, 2 ^ t ≤ (A t).card := by
    intro t ht
    induction t with
    | zero => simp [A]
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 := hdouble t (by omega)
      rw [pow_succ']
      omega
  have hAr : 2 ^ r ≤ (A r).card := hpow r le_rfl
  have hAr_le : (A r).card ≤ W₀.card := Finset.card_le_card ((hA_sub r).trans hV₀W)
  omega

/- ### Part 4: Greedy sorted prefix basis and Abel summation -/

private lemma abel_summation {M B : ℕ} (m a : ℕ → ℕ)
    (hanti : ∀ i j, i ≤ j → j < M → m j ≤ m i)
    (hpref : ∀ t, 1 ≤ t → t ≤ M → t ≤ B * ∑ s ∈ Finset.range t, a s) :
    ∑ s ∈ Finset.range M, m s ≤ B * ∑ s ∈ Finset.range M, m s * a s := by
  induction M generalizing m with
  | zero => simp
  | succ M ih =>
    -- Split off the baseline m M from every term s ≤ M
    let m' : ℕ → ℕ := fun s => m s - m M
    have hm_split : ∀ s ∈ Finset.range (M + 1), m s = m' s + m M := by
      intro s hs
      have hsM : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hle : m M ≤ m s := hanti s M hsM (Nat.lt_succ_self M)
      dsimp only [m']
      omega
    have hm'M : m' M = 0 := Nat.sub_self (m M)
    have hanti' : ∀ i j, i ≤ j → j < M → m' j ≤ m' i := by
      intro i j hij hjM
      have := hanti i j hij (Nat.lt_succ_of_lt hjM)
      dsimp only [m']
      omega
    have hih := ih m' hanti' (fun t ht1 htM => hpref t ht1 (htM.trans (Nat.le_succ M)))
    have hlast := hpref (M + 1) (Nat.succ_pos M) le_rfl
    have hL : ∑ s ∈ Finset.range (M + 1), m s =
        (∑ s ∈ Finset.range M, m' s) + (M + 1) * m M := by
      rw [Finset.sum_congr rfl hm_split, Finset.sum_add_distrib, Finset.sum_range_succ, hm'M,
        Nat.add_zero, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hR : ∑ s ∈ Finset.range (M + 1), m s * a s =
        (∑ s ∈ Finset.range M, m' s * a s) + (∑ s ∈ Finset.range (M + 1), a s) * m M := by
      have hterm : ∀ s ∈ Finset.range (M + 1), m s * a s = m' s * a s + a s * m M := by
        intro s hs
        rw [hm_split s hs, add_mul, mul_comm (m M) (a s)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ, hm'M,
        zero_mul, Nat.add_zero, Finset.sum_mul]
    rw [hL, hR, mul_add]
    have hterm2 : (M + 1) * m M ≤ B * ((∑ s ∈ Finset.range (M + 1), a s) * m M) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right (m M) hlast
    exact Nat.add_le_add hih hterm2

private noncomputable def greedyBasis (r : ℕ) : List ℤ → Finset ℤ
  | [] => ∅
  | z :: L =>
    let J := greedyBasis r L
    if Covered r J z then J else insert z J

private lemma greedyBasis_subset (r : ℕ) : ∀ L : List ℤ, greedyBasis r L ⊆ L.toFinset
  | [] => by simp [greedyBasis]
  | z :: L => by
    dsimp only [greedyBasis]
    split_ifs
    · exact (greedyBasis_subset r L).trans (by intro x hx; simp [hx])
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp
      · simp [greedyBasis_subset r L hx']

private lemma greedyBasis_covers {r : ℕ} (hr : 1 ≤ r) :
    ∀ L : List ℤ, ∀ z ∈ L, Covered r (greedyBasis r L) z
  | [], _, h => by simp at h
  | z :: L, w, hw => by
    dsimp only [greedyBasis]
    rcases List.mem_cons.mp hw with rfl | hwL
    · split_ifs with hc
      · exact hc
      · exact covered_self hr (Finset.mem_insert_self w _)
    · have ih := greedyBasis_covers hr L w hwL
      split_ifs
      · exact ih
      · exact covered_mono (Finset.subset_insert z _) ih

private lemma greedyBasis_relationFree {r : ℕ} :
    ∀ L : List ℤ, L.Nodup → RelationFree r (greedyBasis r L)
  | [], _ => by
    intro a _ _ w hw
    simp [greedyBasis] at hw
  | z :: L, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hznot, hLnd⟩
    have ih := greedyBasis_relationFree (r := r) L hLnd
    dsimp only [greedyBasis]
    split_ifs with hc
    · exact ih
    · intro a hnorm hsum w hw
      set J := greedyBasis r L
      have hzJ : z ∉ J := fun h => hznot (List.mem_toFinset.mp (greedyBasis_subset r L h))
      have haz : a z = 0 := by
        by_contra haz0
        apply hc
        refine ⟨-a z, neg_ne_zero.mpr haz0, ?_, ?_⟩
        · have hle : (a z).natAbs ≤ ∑ u ∈ insert z J, (a u).natAbs :=
            Finset.single_le_sum (f := fun u => (a u).natAbs) (fun _ _ => Nat.zero_le _)
              (Finset.mem_insert_self z J)
          rw [Int.natAbs_neg]
          exact hle.trans hnorm
        · have hsum_split : a z * z + ∑ u ∈ J, a u * u = 0 := by
            rwa [Finset.sum_insert hzJ] at hsum
          have heq : (-a z) * z = ∑ u ∈ J, a u * u := by linarith
          rw [heq]
          have hJnorm : ∑ u ∈ J, (a u).natAbs ≤ 2 * r := by
            have : (a z).natAbs + ∑ u ∈ J, (a u).natAbs ≤ 2 * r := by
              rwa [Finset.sum_insert hzJ] at hnorm
            omega
          exact linear_comb_mem_nsmul a hJnorm
      have hJnorm : ∑ u ∈ J, (a u).natAbs ≤ 2 * r := by
        have : (a z).natAbs + ∑ u ∈ J, (a u).natAbs ≤ 2 * r := by
          rwa [Finset.sum_insert hzJ] at hnorm
        omega
      have hJsum : ∑ u ∈ J, a u * u = 0 := by
        rw [Finset.sum_insert hzJ, haz, zero_mul, zero_add] at hsum
        exact hsum
      rcases Finset.mem_insert.mp hw with rfl | hwJ
      · exact haz
      · exact ih a hJnorm hJsum w hwJ

/- ### Part 5: Main assembly -/

private theorem h3_proof : OMA.R_Green2_green_2_R3.H3 := by
  intro W U r k B hWlt hWbig halpha
  -- Deduce r ≥ 1
  have hr : 1 ≤ r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    rw [pow_zero] at hWlt
    rw [mul_zero, mul_zero, zero_add, one_mul] at hWbig
    omega
  -- Extract nonempty core W₀ ⊆ W with minimum degree > 6 * r * B
  obtain ⟨W₀, hW₀W, hW₀ne, hW₀deg⟩ :=
    exists_min_deg_of_alpha_le (D := B * (6 * r)) hWbig halpha
  -- Set of midpoint labels T₀ ⊆ U occurring on edges inside W₀
  let T₀ : Finset ℤ := U.filter fun z => ∃ x ∈ W₀, ∃ y ∈ W₀, x ≠ y ∧ x + y = 2 * z
  have hT₀U : T₀ ⊆ U := Finset.filter_subset _ U
  have hT₀card : T₀.card ≤ W.card ^ 2 := by
    let mp : ℤ × ℤ → ℤ := fun p => (p.1 + p.2) / 2
    have hsub : T₀ ⊆ (W₀ ×ˢ W₀).image mp := by
      intro z hz
      obtain ⟨_, x, hx, y, hy, _, hsum⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
      dsimp only [mp]
      omega
    calc T₀.card
        ≤ ((W₀ ×ˢ W₀).image mp).card := Finset.card_le_card hsub
      _ ≤ (W₀ ×ˢ W₀).card := Finset.card_image_le
      _ = W₀.card * W₀.card := Finset.card_product W₀ W₀
      _ ≤ W.card * W.card := Nat.mul_le_mul (Finset.card_le_card hW₀W) (Finset.card_le_card hW₀W)
      _ = W.card ^ 2 := (sq W.card).symm
  -- Edge multiplicity m₀(z) = #{(x, y) ∈ W₀ × W₀ | x ≠ y ∧ x + y = 2*z}
  let m₀ : ℤ → ℕ := fun z => ((W₀ ×ˢ W₀).filter fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = 2 * z).card
  -- For any F ⊆ T₀, ∑ z ∈ F, m₀ z = ∑ x ∈ W₀, (adjSet F W₀ x).card
  have hsum_mult : ∀ F ⊆ T₀, ∑ z ∈ F, m₀ z = ∑ x ∈ W₀, (adjSet F W₀ x).card := by
    intro F _
    let E := (W₀ ×ˢ W₀).filter fun p => p.1 ≠ p.2 ∧ ∃ z ∈ F, p.1 + p.2 = 2 * z
    have hL : E.card = ∑ z ∈ F, m₀ z := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := E) (t := F)
        (f := fun p => (p.1 + p.2) / 2) (by
          intro p hp
          obtain ⟨_, _, z, hzF, hsum⟩ := Finset.mem_filter.mp hp
          have : (p.1 + p.2) / 2 = z := by omega
          dsimp only
          rwa [this])
      rw [hfib]
      refine Finset.sum_congr rfl fun z hz => ?_
      congr 1
      ext p
      simp only [E, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hp, hne, z', _, hsum⟩, hdiv⟩
        exact ⟨hp, hne, by omega⟩
      · rintro ⟨hp, hne, hsum⟩
        exact ⟨⟨hp, hne, z, hz, hsum⟩, by omega⟩
    have hR : E.card = ∑ x ∈ W₀, (adjSet F W₀ x).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := E) (t := W₀) (f := Prod.fst) (by
        intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      rw [hfib]
      refine Finset.sum_congr rfl fun x hx => ?_
      apply Finset.card_bij (fun p _ => p.2)
      · intro p hp
        have hpE := (Finset.mem_filter.mp hp).1
        have hp1 : p.1 = x := (Finset.mem_filter.mp hp).2
        have hprod := (Finset.mem_filter.mp hpE).1
        have hcond := (Finset.mem_filter.mp hpE).2
        rw [hp1] at hcond
        exact mem_adjSet.mpr ⟨(Finset.mem_product.mp hprod).2, hcond.1.symm, hcond.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 = x := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = x := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (h1.trans h2.symm) heq
      · intro y hy
        rcases mem_adjSet.mp hy with ⟨hyW, hyx, z, hzF, hsum⟩
        exact ⟨(x, y), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyW⟩, hyx.symm, z, hzF, hsum⟩, rfl⟩,
          rfl⟩
    exact hL.symm.trans hR
  -- Notice adjSet T₀ W₀ x = adjSet U W₀ x for x ∈ W₀
  have hT₀_deg : ∀ x ∈ W₀, B * (6 * r) < (adjSet T₀ W₀ x).card := by
    intro x hx
    have heq : adjSet T₀ W₀ x = adjSet U W₀ x := by
      ext y
      simp only [mem_adjSet, T₀, Finset.mem_filter]
      constructor
      · rintro ⟨hy, hne, z, ⟨hzU, _⟩, hsum⟩
        exact ⟨hy, hne, z, hzU, hsum⟩
      · rintro ⟨hy, hne, z, hzU, hsum⟩
        exact ⟨hy, hne, z, ⟨hzU, x, hx, y, hy, hne.symm, hsum⟩, hsum⟩
    rw [heq]
    exact hW₀deg x hx
  have hT₀_sum_gt : 6 * r * B * W₀.card < ∑ z ∈ T₀, m₀ z := by
    rw [hsum_mult T₀ Subset.rfl]
    have hne_pos : 0 < W₀.card := Finset.card_pos.mpr hW₀ne
    have hlt : ∑ _x ∈ W₀, (B * (6 * r)) < ∑ x ∈ W₀, (adjSet T₀ W₀ x).card :=
      Finset.sum_lt_sum_of_nonempty hW₀ne hT₀_deg
    simp only [Finset.sum_const, smul_eq_mul] at hlt
    have : W₀.card * (B * (6 * r)) = 6 * r * B * W₀.card := by ring
    omega
  -- Sort T₀ into a list L of length M = T₀.card in nonincreasing order of m₀
  let L : List ℤ := T₀.toList.mergeSort (fun a b => decide (m₀ b ≤ m₀ a))
  have hL_perm : L.Perm T₀.toList := List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList T₀)
  have hL_toFinset : L.toFinset = T₀ := by
    ext z
    rw [List.mem_toFinset, hL_perm.mem_iff, Finset.mem_toList]
  have hL_len : L.length = T₀.card := by
    rw [hL_perm.length_eq, Finset.length_toList]
  have hL_sorted : L.Pairwise (fun a b => m₀ b ≤ m₀ a) := by
    have hp := List.pairwise_mergeSort (le := fun a b => decide (m₀ b ≤ m₀ a))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
      (fun a b => by
        rcases le_total (m₀ b) (m₀ a) with h | h
        · simp [h]
        · simp [h])
      T₀.toList
    exact hp.imp fun h => of_decide_eq_true h
  -- Note greedyBasis operates from the right (cons = newest), so pass (L.take t).reverse!
  let Tpref : ℕ → Finset ℤ := fun t => (L.take t).toFinset
  let Jpref : ℕ → Finset ℤ := fun t => greedyBasis r (L.take t).reverse
  have hTpref_sub : ∀ t, Tpref t ⊆ T₀ := by
    intro t z hz
    rw [← hL_toFinset, List.mem_toFinset]
    exact List.mem_of_mem_take (List.mem_toFinset.mp hz)
  have hTpref_card : ∀ t ≤ L.length, (Tpref t).card = t := by
    intro t ht
    dsimp only [Tpref]
    rw [List.toFinset_card_of_nodup (hL_nodup.take), List.length_take, Nat.min_eq_left ht]
  have hJpref_sub : ∀ t, Jpref t ⊆ Tpref t := by
    intro t z hz
    have := greedyBasis_subset r (L.take t).reverse hz
    rwa [List.toFinset_reverse] at this
  have hJpref_cov : ∀ t, ∀ z ∈ Tpref t, Covered r (Jpref t) z := by
    intro t z hz
    apply greedyBasis_covers hr (L.take t).reverse z
    rw [List.mem_reverse]
    exact List.mem_toFinset.mp hz
  -- Suppose for contradiction that every prefix t (1 ≤ t ≤ L.length) has Tpref t.card ≤ B * Jpref t.card
  by_contra hno
  -- Check that Jpref t = (L.take t).toFinset ∩ Jpref L.length (actually Jpref is prefix-monotone!)
  have htake_rev_succ : ∀ t (ht : t < L.length),
      (L.take (t + 1)).reverse = L[t] :: (L.take t).reverse := by
    intro t ht
    rw [List.take_succ_eq_append_getElem ht, List.reverse_append]
    simp
  have hJ_step : ∀ t (ht : t < L.length),
      Jpref (t + 1) = if Covered r (Jpref t) L[t] then Jpref t else insert L[t] (Jpref t) := by
    intro t ht
    dsimp only [Jpref]
    rw [htake_rev_succ t ht]
    rfl
  let a : ℕ → ℕ := fun s =>
    if hs : s < L.length then if Covered r (Jpref s) L[s] then 0 else 1 else 0
  have hJ_card_eq : ∀ t ≤ L.length, (Jpref t).card = ∑ s ∈ Finset.range t, a s := by
    intro t ht
    induction t with
    | zero => simp [Jpref, greedyBasis]
    | succ t ih =>
      have htL : t < L.length := by omega
      rw [hJ_step t htL, Finset.sum_range_succ, ← ih (by omega)]
      dsimp only [a]
      rw [dif_pos htL]
      split_ifs with hc
      · omega
      · have hnot : L[t] ∉ Jpref t := by
          intro hmem
          have hin : L[t] ∈ L.take t := List.mem_toFinset.mp (hJpref_sub t hmem)
          have htake_get : ∃ j : ℕ, ∃ hj : j < (L.take t).length, (L.take t)[j] = L[t] :=
            List.mem_iff_getElem.mp hin
          obtain ⟨j, hj, hjEq⟩ := htake_get
          have hjt : j < t := by rw [List.length_take] at hj; omega
          have hjL : j < L.length := by omega
          rw [List.getElem_take] at hjEq
          have hfin := (List.nodup_iff_injective_getElem.mp hL_nodup)
            (a₁ := ⟨j, hjL⟩) (a₂ := ⟨t, htL⟩) hjEq
          simp only [Fin.mk.injEq] at hfin
          omega
        rw [Finset.card_insert_of_notMem hnot]
  have hpref_bound : ∀ t, 1 ≤ t → t ≤ L.length → t ≤ B * ∑ s ∈ Finset.range t, a s := by
    intro t ht1 htL
    have hTc : (Tpref t).card = t := hTpref_card t htL
    have hJc : (Jpref t).card = ∑ s ∈ Finset.range t, a s := hJ_card_eq t htL
    by_contra hlt
    have hlt' : B * (Jpref t).card < (Tpref t).card := by
      rw [hTc, hJc]; omega
    have hTsubU : Tpref t ⊆ U := (hTpref_sub t).trans hT₀U
    have hTcard : (Tpref t).card ≤ W.card ^ 2 :=
      (Finset.card_le_card (hTpref_sub t)).trans hT₀card
    exact hno ⟨Tpref t, hTsubU, hTcard, Jpref t, hJpref_sub t, hlt',
      fun z hzT => hJpref_cov t z hzT⟩
  -- Apply Abel summation to m(s) = m₀(L[s]) and a(s)
  let m : ℕ → ℕ := fun s => if hs : s < L.length then m₀ L[s] else 0
  have hanti : ∀ i j, i ≤ j → j < L.length → m j ≤ m i := by
    intro i j hij hjL
    have hiL : i < L.length := lt_of_le_of_lt hij hjL
    dsimp only [m]
    rw [dif_pos hiL, dif_pos hjL]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hL_sorted i j hiL hjL hlt
  have habel := abel_summation m a hanti hpref_bound
  -- Rewrite LHS of Abel summation = ∑ z ∈ T₀, m₀ z
  have hLHS : ∑ s ∈ Finset.range L.length, m s = ∑ z ∈ T₀, m₀ z := by
    have h1 : ∑ z ∈ T₀, m₀ z = (L.map m₀).sum := by
      rw [← hL_toFinset, List.sum_toFinset m₀ hL_nodup]
    rw [h1]
    have h2 : ∀ n ≤ L.length, ∑ s ∈ Finset.range n, m s = ((L.take n).map m₀).sum := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hnL : n < L.length := by omega
        rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem hnL,
          List.map_append, List.sum_append]
        dsimp only [m]
        rw [dif_pos hnL]
        simp
    simpa [List.take_length] using h2 L.length le_rfl
  -- Rewrite RHS of Abel summation = B * ∑ z ∈ Jpref L.length, m₀ z
  have hRHS : ∑ s ∈ Finset.range L.length, m s * a s = ∑ z ∈ Jpref L.length, m₀ z := by
    have hrec : ∀ t ≤ L.length, ∑ s ∈ Finset.range t, m s * a s = ∑ z ∈ Jpref t, m₀ z := by
      intro t ht
      induction t with
      | zero => simp [Jpref, greedyBasis]
      | succ t ih =>
        have htL : t < L.length := by omega
        rw [Finset.sum_range_succ, ih (by omega), hJ_step t htL]
        dsimp only [m, a]
        rw [dif_pos htL, dif_pos htL]
        split_ifs with hc
        · simp
        · have hnot : L[t] ∉ Jpref t := by
            intro hmem
            have hin : L[t] ∈ L.take t := List.mem_toFinset.mp (hJpref_sub t hmem)
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hin
            have hjt : j < t := by rw [List.length_take] at hj; omega
            have hjL : j < L.length := by omega
            rw [List.getElem_take] at hjEq
            have hfin := (List.nodup_iff_injective_getElem.mp hL_nodup)
              (a₁ := ⟨j, hjL⟩) (a₂ := ⟨t, htL⟩) hjEq
            simp only [Fin.mk.injEq] at hfin
            omega
          rw [Finset.sum_insert hnot]
          ring
    exact hrec L.length le_rfl
  -- Jpref L.length is RelationFree, hence ∑ z ∈ Jpref L.length, m₀ z ≤ 6 * r * W₀.card
  have hJ_RF : RelationFree r (Jpref L.length) := by
    dsimp only [Jpref]
    exact greedyBasis_relationFree (L.take L.length).reverse (List.nodup_reverse.mpr hL_nodup.take)
  have hJ_sum : ∑ z ∈ Jpref L.length, m₀ z ≤ 6 * r * W₀.card := by
    rw [hsum_mult (Jpref L.length) ((hJpref_sub L.length).trans (hTpref_sub L.length))]
    have hW₀lt : W₀.card < 2 ^ r := lt_of_le_of_lt (Finset.card_le_card hW₀W) hWlt
    exact relationFree_edge_sum_le hW₀lt hJ_RF
  rw [hLHS, hRHS] at habel
  have hcontra : ∑ z ∈ T₀, m₀ z ≤ 6 * r * B * W₀.card := by
    calc ∑ z ∈ T₀, m₀ z
        ≤ B * ∑ z ∈ Jpref L.length, m₀ z := habel
      _ ≤ B * (6 * r * W₀.card) := Nat.mul_le_mul_left B hJ_sum
      _ = 6 * r * B * W₀.card := by ring
  omega

end Green2R3H3

theorem OMA.solution : OMA.R_Green2_green_2_R3.H3 :=
  Green2R3H3.h3_proof
