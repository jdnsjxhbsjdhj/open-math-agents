-- Credit: @GusEllerm
import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1

namespace OMA.Sniper1_wide_two_val

open OMA.S_opg_wide_partition_conjecture Finset

/- Part 1: Basic partition facts and inequalities from IsWide -/

private lemma sortedParts_ab {a b r s : ℕ} (hba : b < a) :
    sortedParts (Multiset.replicate r a + Multiset.replicate s b) =
      List.replicate r a ++ List.replicate s b := by
  have hperm : List.Perm (sortedParts (Multiset.replicate r a + Multiset.replicate s b))
      (List.replicate r a ++ List.replicate s b) := by
    rw [← Multiset.coe_eq_coe]
    simp only [sortedParts, Multiset.sort_eq]
    rw [← Multiset.coe_add]
    rfl
  have hpair1 : (sortedParts (Multiset.replicate r a + Multiset.replicate s b)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ (· ≥ ·)
  have hpair2 : (List.replicate r a ++ List.replicate s b).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro x hx y hy
    rw [List.mem_replicate] at hx hy
    omega
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpair1 hpair2

private lemma rowLen_ab {a b r s : ℕ} (hba : b < a) (i : ℕ) :
    rowLen (Multiset.replicate r a + Multiset.replicate s b) i =
      if i < r then a else if i < r + s then b else 0 := by
  simp only [rowLen, sortedParts_ab hba]
  split_ifs with h1 h2
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp
  · exact List.getD_eq_default _ 0 (by simp; omega)

private lemma sup_replicate {x k : ℕ} (hk : 1 ≤ k) : (Multiset.replicate k x).sup = x := by
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Multiset.replicate_succ, Multiset.sup_cons, ih (by omega), max_self]

private lemma le_of_isWide_replicate {m : Multiset ℕ} {b s : ℕ} (hb : 0 < b) (hs : 1 ≤ s)
    (hsub : Multiset.replicate s b ≤ m) (hw : IsWide m) : s ≤ b := by
  have hdom := hw (Multiset.replicate s b) hsub 1
  have hsort : sortedParts (Multiset.replicate s b) = List.replicate s b := by
    have hperm : List.Perm (sortedParts (Multiset.replicate s b)) (List.replicate s b) := by
      rw [← Multiset.coe_eq_coe]
      simp only [sortedParts, Multiset.sort_eq]
      rfl
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
      (Multiset.pairwise_sort _ (· ≥ ·))
      (List.pairwise_replicate.mpr (Or.inr le_rfl))
  have hsup : (Multiset.replicate s b).sup = b := sup_replicate hs
  have hconj : conjugate (Multiset.replicate s b) = List.replicate b s := by
    simp only [conjugate, hsup]
    apply List.ext_getElem
    · simp
    · intro j hj1 _
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      rw [show Multiset.replicate s b = ↑(List.replicate s b) from rfl,
          Multiset.coe_countP, List.countP_replicate]
      simp only [List.length_map, List.length_range] at hj1
      simp [hj1]
  rw [hsort, hconj] at hdom
  have ht1 : (List.replicate s b).take 1 = [b] := by
    cases s with | zero => omega | succ _ => simp [List.replicate_succ]
  have ht2 : (List.replicate b s).take 1 = [s] := by
    cases b with | zero => omega | succ _ => simp [List.replicate_succ]
  rw [ht1, ht2] at hdom
  simpa using hdom

private lemma conjugate_ab {a b r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hba : b < a) :
    conjugate (Multiset.replicate r a + Multiset.replicate s b) =
      List.replicate b (r + s) ++ List.replicate (a - b) r := by
  have hsup : (Multiset.replicate r a + Multiset.replicate s b).sup = a := by
    rw [Multiset.sup_add, sup_replicate hr, sup_replicate hs]
    exact max_eq_left (by omega)
  simp only [conjugate, hsup]
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 _
    simp only [List.length_map, List.length_range] at hj1
    rw [List.getElem_map, List.getElem_range, Multiset.countP_add,
      show Multiset.replicate r a = ↑(List.replicate r a) from rfl,
      show Multiset.replicate s b = ↑(List.replicate s b) from rfl,
      Multiset.coe_countP, Multiset.coe_countP, List.countP_replicate, List.countP_replicate]
    by_cases hjb : j < b
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      simp [show j < a by omega, hjb]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      simp [show j < a by omega, hjb]

private lemma sum_take_replicate_append (k n1 v1 n2 v2 : ℕ) :
    ((List.replicate n1 v1 ++ List.replicate n2 v2).take k).sum =
      min k n1 * v1 + min (k - n1) n2 * v2 := by
  rw [List.take_append, List.take_replicate, List.take_replicate, List.length_replicate,
    List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]

private lemma wide_two_val_bounds {a b r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hb : 0 < b)
    (hba : b < a) (hw : IsWide (Multiset.replicate r a + Multiset.replicate s b)) :
    s ≤ b ∧ r + s ≤ a ∧ b * (r + s - b) ≤ (a - b) * r := by
  have hsb : s ≤ b :=
    le_of_isWide_replicate hb (by omega) (Multiset.le_add_left _ _) hw
  have hdom_all := hw _ le_rfl
  have hsort := sortedParts_ab (r := r) (s := s) hba
  have hconj := conjugate_ab (by omega : 1 ≤ r) (by omega : 1 ≤ s) hba
  have hdom1 := hdom_all 1
  rw [hsort, hconj, sum_take_replicate_append, sum_take_replicate_append] at hdom1
  have hrs : r + s ≤ a := by
    have h1 : min 1 b = 1 := Nat.min_eq_left (by omega)
    have h2 : min 1 r = 1 := Nat.min_eq_left (by omega)
    have h1b : 1 - b = 0 := by omega
    have h1r : 1 - r = 0 := by omega
    rw [h1, h2, h1b, h1r] at hdom1
    simp at hdom1
    exact hdom1
  refine ⟨hsb, hrs, ?_⟩
  by_cases h1 : r + s ≤ b
  · have : r + s - b = 0 := by omega
    rw [this]; simp
  · by_cases h2 : r < b
    · have hdomb := hdom_all b
      rw [hsort, hconj, sum_take_replicate_append, sum_take_replicate_append] at hdomb
      have hm1 : min b b = b := Nat.min_self b
      have hm2 : b - b = 0 := Nat.sub_self b
      have hm3 : min b r = r := Nat.min_eq_right (by omega)
      have hm4 : min (b - r) s = b - r := Nat.min_eq_left (by omega)
      rw [hm1, hm2, hm3, hm4] at hdomb
      simp only [Nat.zero_min, zero_mul, add_zero] at hdomb
      zify [show b ≤ r + s by omega, show b ≤ a by omega, show r ≤ b by omega] at hdomb ⊢
      nlinarith
    · have hdomr := hdom_all r
      rw [hsort, hconj, sum_take_replicate_append, sum_take_replicate_append] at hdomr
      have hm1 : min r b = b := Nat.min_eq_right (by omega)
      have hm2 : min (r - b) (a - b) = r - b := Nat.min_eq_left (by omega)
      have hm3 : min r r = r := Nat.min_self r
      have hm4 : r - r = 0 := Nat.sub_self r
      rw [hm1, hm2, hm3, hm4] at hdomr
      simp only [Nat.zero_min, zero_mul, add_zero] at hdomr
      zify [show b ≤ r + s by omega, show b ≤ a by omega, show b ≤ r by omega] at hdomr ⊢
      nlinarith [sq_nonneg ((r : ℤ) - (b : ℤ))]

/- Part 2: Balanced bipartite graph balBip n m E -/

private def balPref (n E i : ℕ) : ℕ := (E / n) * i + min i (E % n)

private lemma balPref_zero (n E : ℕ) : balPref n E 0 = 0 := by simp [balPref]

private lemma balPref_succ (n E i : ℕ) :
    balPref n E (i + 1) = balPref n E i + (E / n + if i < E % n then 1 else 0) := by
  simp only [balPref]
  by_cases h : i < E % n
  · have h1 : min i (E % n) = i := Nat.min_eq_left (by omega)
    have h2 : min (i + 1) (E % n) = i + 1 := Nat.min_eq_left (by omega)
    rw [if_pos h, h1, h2]; ring
  · have h1 : min i (E % n) = E % n := Nat.min_eq_right (by omega)
    have h2 : min (i + 1) (E % n) = E % n := Nat.min_eq_right (by omega)
    rw [if_neg h, h1, h2]; ring

private lemma balPref_eq_E {n E : ℕ} (hn : 0 < n) : balPref n E n = E := by
  simp only [balPref]
  have hm : E % n < n := Nat.mod_lt E hn
  rw [Nat.min_eq_right (le_of_lt hm), mul_comm, Nat.div_add_mod]

private lemma balStep_le {n m E : ℕ} (_hn : 0 < n) (hE : E ≤ n * m) (i : ℕ) :
    E / n + (if i < E % n then 1 else 0) ≤ m := by
  by_cases h : i < E % n
  · rw [if_pos h]
    have h1 : (E / n) * n + E % n = E := by rw [mul_comm]; exact Nat.div_add_mod E n
    have h2 : 0 < E % n := by omega
    have h3 : (E / n) * n < n * m := by omega
    have h4 : E / n < m := by nlinarith
    omega
  · rw [if_neg h, add_zero]
    exact Nat.div_le_of_le_mul hE

private def balBip (n m E : ℕ) (i : Fin n) (j : Fin m) : Prop :=
  ∃ t : ℕ, balPref n E i.val ≤ t ∧ t < balPref n E (i.val + 1) ∧ t % m = j.val

private lemma card_filter_mod_range {m : ℕ} (hm : 0 < m) (E : ℕ) (j : Fin m) :
    ((Finset.range E).filter (fun t => t % m = j.val)).card =
      E / m + if j.val < E % m then 1 else 0 := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : E ∉ (Finset.range E).filter (fun t => t % m = j.val) := by simp
    by_cases hmod : E % m = j.val
    · rw [if_pos hmod, Finset.card_insert_of_notMem hnot, ih]
      by_cases hwrap : E % m + 1 < m
      · have hd : (E + 1) / m = E / m := by
          have : E = m * (E / m) + E % m := (Nat.div_add_mod E m).symm
          have h1 : E + 1 = m * (E / m) + (E % m + 1) := by omega
          rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt hwrap, add_zero]
        have hr : (E + 1) % m = E % m + 1 := by
          have : E = m * (E / m) + E % m := (Nat.div_add_mod E m).symm
          have h1 : E + 1 = m * (E / m) + (E % m + 1) := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
        rw [hd, hr, if_neg (by omega), if_pos (by omega)]
      · have heq : E % m + 1 = m := by have := Nat.mod_lt E hm; omega
        have hd : (E + 1) / m = E / m + 1 := by
          have : E = m * (E / m) + E % m := (Nat.div_add_mod E m).symm
          have h1 : E + 1 = m * (E / m + 1) := by nlinarith
          rw [h1, Nat.mul_div_right _ hm]
        have hr : (E + 1) % m = 0 := by
          have : E = m * (E / m) + E % m := (Nat.div_add_mod E m).symm
          have h1 : E + 1 = m * (E / m + 1) := by nlinarith
          rw [h1, Nat.mul_mod_right]
        rw [hd, hr, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hmod, ih]
      by_cases hwrap : E % m + 1 < m
      · have hd : (E + 1) / m = E / m := by
          have : E = m * (E / m) + E % m := (Nat.div_add_mod E m).symm
          have h1 : E + 1 = m * (E / m) + (E % m + 1) := by omega
          rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt hwrap, add_zero]
        have hr : (E + 1) % m = E % m + 1 := by
          have : E = m * (E / m) + E % m := (Nat.div_add_mod E m).symm
          have h1 : E + 1 = m * (E / m) + (E % m + 1) := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
        rw [hd, hr]
        by_cases hlt : j.val < E % m
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      · have heq : E % m + 1 = m := by have := Nat.mod_lt E hm; omega
        have hd : (E + 1) / m = E / m + 1 := by
          have : E = m * (E / m) + E % m := (Nat.div_add_mod E m).symm
          have h1 : E + 1 = m * (E / m + 1) := by nlinarith
          rw [h1, Nat.mul_div_right _ hm]
        have hr : (E + 1) % m = 0 := by
          have : E = m * (E / m) + E % m := (Nat.div_add_mod E m).symm
          have h1 : E + 1 = m * (E / m + 1) := by nlinarith
          rw [h1, Nat.mul_mod_right]
        have hlt : j.val < E % m := by omega
        rw [hd, hr, if_pos hlt, if_neg (by omega)]

private lemma mod_inj_on_Ico {a b m : ℕ} (hlen : b - a ≤ m) {t₁ t₂ : ℕ}
    (h1 : t₁ ∈ Finset.Ico a b) (h2 : t₂ ∈ Finset.Ico a b) (hmod : t₁ % m = t₂ % m) :
    t₁ = t₂ := by
  simp only [Finset.mem_Ico] at h1 h2
  have hm : 0 < m := by omega
  have hba : b ≤ a + m := by omega
  have hq : t₁ / m = t₂ / m := by
    have e1 := Nat.div_add_mod t₁ m
    have e2 := Nat.div_add_mod t₂ m
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : m * (t₁ / m + 1) ≤ m * (t₂ / m) := Nat.mul_le_mul_left m hlt
      nlinarith
    · have : m * (t₂ / m + 1) ≤ m * (t₁ / m) := Nat.mul_le_mul_left m hgt
      nlinarith
  have e1 := Nat.div_add_mod t₁ m
  have e2 := Nat.div_add_mod t₂ m
  rw [← e1, ← e2, hq, hmod]

private lemma balBip_left_deg {n m E : ℕ} [DecidableRel (balBip n m E)]
    (hn : 0 < n) (hm : 0 < m) (hE : E ≤ n * m) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin m => balBip n m E i j)).card =
      E / n + if i.val < E % n then 1 else 0 := by
  have hstep : balPref n E (i.val + 1) - balPref n E i.val = E / n + if i.val < E % n then 1 else 0 := by
    rw [balPref_succ, Nat.add_sub_cancel_left]
  have hlen : balPref n E (i.val + 1) - balPref n E i.val ≤ m := by
    rw [hstep]; exact balStep_le hn hE i.val
  rw [← hstep, ← Nat.card_Ico (balPref n E i.val) (balPref n E (i.val + 1))]
  symm
  refine Finset.card_bij (fun t _ => (⟨t % m, Nat.mod_lt t hm⟩ : Fin m)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_Ico] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨t, ht.1, ht.2, rfl⟩
  · intro t₁ h1 t₂ h2 heq
    have hmod : t₁ % m = t₂ % m := congrArg Fin.val heq
    exact mod_inj_on_Ico hlen h1 h2 hmod
  · intro j hj
    obtain ⟨t, ht1, ht2, hmod⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨t, Finset.mem_Ico.mpr ⟨ht1, ht2⟩, Fin.ext hmod⟩

private lemma sum_card_Ico_filter {n E : ℕ} (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ∑ i ∈ Finset.range k, ((Finset.Ico (balPref n E i) (balPref n E (i + 1))).filter P).card =
      ((Finset.range (balPref n E k)).filter P).card := by
  induction k with
  | zero => simp [balPref_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : balPref n E k ≤ balPref n E (k + 1) := by rw [balPref_succ]; exact Nat.le_add_right _ _
    have hunion : Finset.range (balPref n E (k + 1)) =
        Finset.range (balPref n E k) ∪ Finset.Ico (balPref n E k) (balPref n E (k + 1)) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint ((Finset.range (balPref n E k)).filter P)
        ((Finset.Ico (balPref n E k) (balPref n E (k + 1))).filter P) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht1 ht2
      omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private lemma balBip_right_deg {n m E : ℕ} [DecidableRel (balBip n m E)]
    (hn : 0 < n) (hm : 0 < m) (hE : E ≤ n * m) (j : Fin m) :
    (Finset.univ.filter (fun i : Fin n => balBip n m E i j)).card =
      E / m + if j.val < E % m then 1 else 0 := by
  rw [← card_filter_mod_range hm E j]
  conv_rhs => rw [← balPref_eq_E (n := n) (E := E) hn]
  rw [← sum_card_Ico_filter (n := n) (E := E) (fun t => t % m = j.val) n]
  have hsum : (∑ i : Fin n, if balBip n m E i j then 1 else 0) =
      ∑ i ∈ Finset.range n, if h : i < n then
        if balBip n m E ⟨i, h⟩ j then 1 else 0 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  rw [Finset.card_filter, hsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := Finset.mem_range.mp hi
  rw [dif_pos hin]
  have hlen : balPref n E (i + 1) - balPref n E i ≤ m := by
    rw [balPref_succ]; have := balStep_le hn hE i; omega
  by_cases h : balBip n m E ⟨i, hin⟩ j
  · rw [if_pos h]
    obtain ⟨t₀, ht1, ht2, hmod⟩ := h
    have hcard : ((Finset.Ico (balPref n E i) (balPref n E (i + 1))).filter
        (fun t => t % m = j.val)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨t₀, ?_⟩
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨ht, htm⟩
        exact mod_inj_on_Ico hlen ht (Finset.mem_Ico.mpr ⟨ht1, ht2⟩) (htm.trans hmod.symm)
      · rintro rfl
        exact ⟨Finset.mem_Ico.mpr ⟨ht1, ht2⟩, hmod⟩
    exact hcard.symm
  · rw [if_neg h]
    have hempty : ((Finset.Ico (balPref n E i) (balPref n E (i + 1))).filter
        (fun t => t % m = j.val)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht hmod
      simp only [Finset.mem_Ico] at ht
      exact h ⟨t, ht.1, ht.2, hmod⟩
    rw [hempty, Finset.card_empty]

/- Part 3: Balanced circulant block balCirc and its right-side bijection -/

private def balCirc (n shift hi rem : ℕ) (i j : Fin n) : Prop :=
  ∃ t : ℕ, t < (if i.val < rem then hi - 1 else hi) ∧ (i.val + shift + t) % n = j.val

private def shiftLeftFin {n : ℕ} (hn : 0 < n) (k : ℕ) (j : Fin n) : Fin n :=
  ⟨(j.val + n - k % n) % n, Nat.mod_lt _ hn⟩

private lemma shiftLeftFin_spec {n : ℕ} (hn : 0 < n) (k : ℕ) (j : Fin n) :
    ((shiftLeftFin hn k j).val + k) % n = j.val := by
  simp only [shiftLeftFin]
  have hk : k % n < n := Nat.mod_lt k hn
  have h1 : ((j.val + n - k % n) % n + k) % n = ((j.val + n - k % n) + k % n) % n := by
    rw [Nat.add_mod ((j.val + n - k % n) % n) k, Nat.mod_mod,
      Nat.add_mod (j.val + n - k % n) (k % n), Nat.mod_mod]
  rw [h1, show j.val + n - k % n + k % n = j.val + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

private lemma shiftLeftFin_unique {n : ℕ} (hn : 0 < n) (k : ℕ) {i j : Fin n}
    (h : (i.val + k) % n = j.val) : i = shiftLeftFin hn k j := by
  ext
  simp only [shiftLeftFin]
  have hk : k % n < n := Nat.mod_lt k hn
  have h1 : (i.val + k % n) % n = j.val := by
    rwa [Nat.add_mod, ← Nat.mod_mod k n, ← Nat.add_mod] at h
  by_cases hlt : i.val + k % n < n
  · rw [Nat.mod_eq_of_lt hlt] at h1
    rw [show j.val + n - k % n = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have h2 : i.val + k % n - n < n := by omega
    have h3 : (i.val + k % n) % n = i.val + k % n - n := by
      have : i.val + k % n = (i.val + k % n - n) + n := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    rw [h3] at h1
    rw [show j.val + n - k % n = i.val by omega, Nat.mod_eq_of_lt i.isLt]

private def piCirc {n : ℕ} (hn : 0 < n) (shift hi : ℕ) : Fin n ≃ Fin n where
  toFun j := shiftLeftFin hn (shift + (hi - 1)) j
  invFun i := ⟨(i.val + (shift + (hi - 1))) % n, Nat.mod_lt _ hn⟩
  left_inv j := Fin.ext (shiftLeftFin_spec hn (shift + (hi - 1)) j)
  right_inv _ := (shiftLeftFin_unique hn (shift + (hi - 1)) rfl).symm

private lemma balCirc_left_deg {n shift hi rem : ℕ} [DecidableRel (balCirc n shift hi rem)]
    (hn : 0 < n) (hhi : hi ≤ n) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n => balCirc n shift hi rem i j)).card =
      if i.val < rem then hi - 1 else hi := by
  set lim := if i.val < rem then hi - 1 else hi
  have hlim : lim ≤ n := by dsimp [lim]; split_ifs <;> omega
  rw [← Finset.card_range lim]
  symm
  refine Finset.card_bij (fun t _ => (⟨(i.val + shift + t) % n, Nat.mod_lt _ hn⟩ : Fin n)) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, t, Finset.mem_range.mp ht, rfl⟩
  · intro t₁ h1 t₂ h2 heq
    have hmod : (i.val + shift + t₁) % n = (i.val + shift + t₂) % n := congrArg Fin.val heq
    have ht1 : i.val + shift + t₁ ∈ Finset.Ico (i.val + shift) (i.val + shift + lim) := by
      simp only [Finset.mem_Ico]; have := Finset.mem_range.mp h1; omega
    have ht2 : i.val + shift + t₂ ∈ Finset.Ico (i.val + shift) (i.val + shift + lim) := by
      simp only [Finset.mem_Ico]; have := Finset.mem_range.mp h2; omega
    have hlen : (i.val + shift + lim) - (i.val + shift) ≤ n := by omega
    have hsum := mod_inj_on_Ico hlen ht1 ht2 hmod
    omega
  · intro j hj
    obtain ⟨t, ht, hmod⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨t, Finset.mem_range.mpr ht, Fin.ext hmod⟩

private lemma balCirc_right_deg {n shift hi rem : ℕ} [DecidableRel (balCirc n shift hi rem)]
    (hn : 0 < n) (hhi : hi ≤ n)
    (hrem : rem > 0 → 1 ≤ hi) (j : Fin n) :
    (Finset.univ.filter (fun i : Fin n => balCirc n shift hi rem i j)).card =
      if (piCirc hn shift hi j).val < rem then hi - 1 else hi := by
  set lim := if (piCirc hn shift hi j).val < rem then hi - 1 else hi
  have hlim : lim ≤ n := by dsimp [lim]; split_ifs <;> omega
  rw [← Finset.card_range lim]
  symm
  refine Finset.card_bij (fun t _ => shiftLeftFin hn (shift + t) j) ?_ ?_ ?_
  · intro t ht
    have ht_lt : t < lim := Finset.mem_range.mp ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, t, ?_, ?_⟩
    · by_cases hlt : (shiftLeftFin hn (shift + t) j).val < rem
      · rw [if_pos hlt]
        have hrem_pos : rem > 0 := by omega
        have hhi1 : 1 ≤ hi := hrem hrem_pos
        by_cases hpi : (piCirc hn shift hi j).val < rem
        · dsimp [lim] at ht_lt; rw [if_pos hpi] at ht_lt; exact ht_lt
        · dsimp [lim] at ht_lt; rw [if_neg hpi] at ht_lt
          have hne : t ≠ hi - 1 := by
            intro heq; subst heq
            exact hpi hlt
          omega
      · rw [if_neg hlt]
        dsimp [lim] at ht_lt
        split_ifs at ht_lt <;> omega
    · have hspec := shiftLeftFin_spec hn (shift + t) j
      rwa [← add_assoc] at hspec
  · intro t₁ h1 t₂ h2 heq
    have ht1 : t₁ < lim := Finset.mem_range.mp h1
    have ht2 : t₂ < lim := Finset.mem_range.mp h2
    have hsp1 := shiftLeftFin_spec hn (shift + t₁) j
    have hsp2 := shiftLeftFin_spec hn (shift + t₂) j
    rw [heq] at hsp1
    have hmod : ((shiftLeftFin hn (shift + t₂) j).val + shift + t₁) % n =
        ((shiftLeftFin hn (shift + t₂) j).val + shift + t₂) % n := by
      rw [add_assoc, add_assoc, hsp1, hsp2]
    have hi1 : (shiftLeftFin hn (shift + t₂) j).val + shift + t₁ ∈
        Finset.Ico ((shiftLeftFin hn (shift + t₂) j).val + shift)
          ((shiftLeftFin hn (shift + t₂) j).val + shift + lim) := by
      simp only [Finset.mem_Ico]; omega
    have hi2 : (shiftLeftFin hn (shift + t₂) j).val + shift + t₂ ∈
        Finset.Ico ((shiftLeftFin hn (shift + t₂) j).val + shift)
          ((shiftLeftFin hn (shift + t₂) j).val + shift + lim) := by
      simp only [Finset.mem_Ico]; omega
    have hsum := mod_inj_on_Ico (by omega) hi1 hi2 hmod
    omega
  · intro i hi_mem
    obtain ⟨t, ht, hmod⟩ := (Finset.mem_filter.mp hi_mem).2
    have hi_eq : i = shiftLeftFin hn (shift + t) j :=
      shiftLeftFin_unique hn (shift + t) (by rwa [← add_assoc])
    refine ⟨t, Finset.mem_range.mpr ?_, hi_eq.symm⟩
    dsimp [lim]
    by_cases hpi : (piCirc hn shift hi j).val < rem
    · rw [if_pos hpi]
      have hrem_pos : rem > 0 := by omega
      have hhi1 : 1 ≤ hi := hrem hrem_pos
      by_cases hilt : i.val < rem
      · rw [if_pos hilt] at ht; exact ht
      · rw [if_neg hilt] at ht
        have hne : t ≠ hi - 1 := by
          intro heq; subst heq
          rw [hi_eq] at hilt
          exact hilt hpi
        omega
    · rw [if_neg hpi]
      split_ifs at ht <;> omega

/- Part 4: Hall decomposition of an r-regular bipartite graph on Fin a × Fin a -/

private lemma exists_regular_matchings {a r : ℕ} :
    ∀ (G : Fin a → Fin a → Prop) [DecidableRel G],
      (∀ i : Fin a, (Finset.univ.filter (fun j => G i j)).card = r) →
      (∀ j : Fin a, (Finset.univ.filter (fun i => G i j)).card = r) →
      ∃ M : Fin r → (Fin a → Fin a),
        (∀ t i, G i (M t i)) ∧
        (∀ t, Function.Bijective (M t)) ∧
        (∀ t₁ t₂ i, t₁ ≠ t₂ → M t₁ i ≠ M t₂ i) := by
  induction r with
  | zero =>
    intro G _ _ _
    exact ⟨Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  | succ k ih =>
    intro G _ hL hR
    have hHall : ∀ S : Finset (Fin a),
        S.card ≤ (S.biUnion (fun i => Finset.univ.filter (fun j => G i j))).card := by
      intro S
      set N := S.biUnion (fun i => Finset.univ.filter (fun j => G i j))
      have h1 : (k + 1) * S.card = ∑ i ∈ S, (Finset.univ.filter (fun j => G i j)).card := by
        simp [hL, mul_comm]
      have h2 : ∑ i ∈ S, (Finset.univ.filter (fun j => G i j)).card =
          ∑ i ∈ S, ∑ j ∈ N, (if G i j then 1 else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.card_filter]
        symm
        refine Finset.sum_subset (Finset.subset_univ N) ?_
        intro j _ hjN
        rw [if_neg]
        intro hGij
        exact hjN (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hGij⟩⟩)
      have h3 : ∑ i ∈ S, ∑ j ∈ N, (if G i j then 1 else 0) =
          ∑ j ∈ N, ∑ i ∈ S, (if G i j then 1 else 0) := Finset.sum_comm
      have h4 : ∑ j ∈ N, ∑ i ∈ S, (if G i j then 1 else 0) ≤
          ∑ j ∈ N, (Finset.univ.filter (fun i => G i j)).card := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.card_filter]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      have h5 : ∑ j ∈ N, (Finset.univ.filter (fun i => G i j)).card = (k + 1) * N.card := by
        simp [hR, mul_comm]
      have hmul : (k + 1) * S.card ≤ (k + 1) * N.card := by omega
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun i : Fin a => Finset.univ.filter (fun j => G i j))).mp hHall
    have hfG : ∀ i : Fin a, G i (f i) := fun i => (Finset.mem_filter.mp (hfmem i)).2
    have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
    let G' : Fin a → Fin a → Prop := fun i j => G i j ∧ j ≠ f i
    have hL' : ∀ i : Fin a, (Finset.univ.filter (fun j => G' i j)).card = k := by
      intro i
      have heq : Finset.univ.filter (fun j => G' i j) =
          (Finset.univ.filter (fun j => G i j)).erase (f i) := by
        ext j; simp [G', and_comm]
      rw [heq, Finset.card_erase_of_mem (hfmem i), hL i]
      omega
    have hR' : ∀ j : Fin a, (Finset.univ.filter (fun i => G' i j)).card = k := by
      intro j
      obtain ⟨i₀, hi₀⟩ := hfbij.2 j
      have heq : Finset.univ.filter (fun i => G' i j) =
          (Finset.univ.filter (fun i => G i j)).erase i₀ := by
        ext i
        simp only [G', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · intro ⟨hGij, hne⟩
          exact ⟨fun he => hne (by rw [he, hi₀]), hGij⟩
        · intro ⟨hne, hGij⟩
          exact ⟨hGij, fun he => hne (hfinj (hi₀.trans he)).symm⟩
      have hmem₀ : i₀ ∈ Finset.univ.filter (fun i => G i j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hi₀]; exact hfG i₀
      rw [heq, Finset.card_erase_of_mem hmem₀, hR j]
      omega
    obtain ⟨M', hM'G, hM'bij, hM'disj⟩ := ih G' hL' hR'
    refine ⟨Fin.cases f M', ?_, ?_, ?_⟩
    · intro t i
      refine Fin.cases ?_ ?_ t
      · exact hfG i
      · intro t'; exact (hM'G t' i).1
    · intro t
      refine Fin.cases ?_ ?_ t
      · exact hfbij
      · intro t'; exact hM'bij t'
    · intro t₁ t₂ i
      refine Fin.cases ?_ ?_ t₁
      · refine Fin.cases ?_ ?_ t₂
        · intro hne; exact (hne rfl).elim
        · intro t₂' _; exact (hM'G t₂' i).2.symm
      · intro t₁'
        refine Fin.cases ?_ ?_ t₂
        · intro _; exact (hM'G t₁' i).2
        · intro t₂' hne; exact hM'disj t₁' t₂' i (fun h => hne (congrArg Fin.succ h))

/- Part 5: Four-block r-regular construction avoiding bottom cyclic shift -/

private lemma card_filter_split_fin {a b : ℕ} (hba : b < a) (P : Fin a → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun i : Fin b => P ⟨i.val, by omega⟩)).card +
      (Finset.univ.filter (fun i : Fin (a - b) => P ⟨b + i.val, by omega⟩)).card := by
  have hunion : Finset.univ.filter P =
      (Finset.univ.filter (fun i : Fin a => P i ∧ i.val < b)) ∪
      (Finset.univ.filter (fun i : Fin a => P i ∧ b ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases h : i.val < b
    · simp [h, show ¬ b ≤ i.val by omega]
    · simp [h, show b ≤ i.val by omega]
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin a => P i ∧ i.val < b))
      (Finset.univ.filter (fun i : Fin a => P i ∧ b ≤ i.val)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2.2⟩ : Fin b)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    · intro i₁ _ i₂ _ heq
      have hv : i₁.val = i₂.val := congrArg (Fin.val : Fin b → ℕ) heq
      exact Fin.ext hv
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, i.isLt⟩, rfl⟩
  · refine Finset.card_bij (fun i hi => (⟨i.val - b, by
        have := (Finset.mem_filter.mp hi).2.2; omega⟩ : Fin (a - b))) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hbi : b + (i.val - b) = i.val := by omega
      have hfin : (⟨b + (i.val - b), by omega⟩ : Fin a) = i := Fin.ext hbi
      rw [hfin]
      exact hi.1
    · intro i₁ h1 i₂ h2 heq
      have h1b := (Finset.mem_filter.mp h1).2.2
      have h2b := (Finset.mem_filter.mp h2).2.2
      have hv : i₁.val - b = i₂.val - b := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨b + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, by dsimp; omega⟩, ?_⟩
      exact Fin.ext (by dsimp; omega)

private lemma exists_top_matchings {a b r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hb : 0 < b)
    (hba : b < a) (hsb : s ≤ b) (hrs : r + s ≤ a) (hwide : b * (r + s - b) ≤ (a - b) * r) :
    ∃ M : Fin r → (Fin a → Fin a),
      (∀ t, Function.Bijective (M t)) ∧
      (∀ t₁ t₂ j, t₁ ≠ t₂ → M t₁ j ≠ M t₂ j) ∧
      (∀ t (j : Fin a), j.val < b → ∀ k < s, (M t j).val ≠ (j.val + k) % b) := by
  classical
  set c := a - b
  have hc : 0 < c := by omega
  set E := max (b * (r + s - b)) (c * (r - c))
  have hE_bc : E ≤ b * c := by
    dsimp [E]; apply max_le
    · exact Nat.mul_le_mul_left b (by omega)
    · rw [mul_comm]; exact Nat.mul_le_mul_right c (by omega)
  have hE_br : E ≤ b * r := by
    dsimp [E]; apply max_le
    · exact Nat.mul_le_mul_left b (by omega)
    · by_cases hrc : r ≤ c
      · have : r - c = 0 := by omega
        rw [this]; simp
      · zify [show c ≤ r by omega, show b ≤ a by omega]
        by_cases hbc : (b : ℤ) ≤ c
        · nlinarith [show (r : ℤ) ≤ b + c by omega]
        · nlinarith
  have hE_cr : E ≤ c * r := by
    dsimp [E]; apply max_le
    · exact hwide
    · exact Nat.mul_le_mul_left c (by omega)
  set qB := E / b
  set remB := E % b
  set qC := E / c
  set remC := E % c
  set hiB := r - qB
  set hiC := r - qC
  have hqB_le_r : qB + (if remB > 0 then 1 else 0) ≤ r := by
    by_cases h : remB > 0
    · rw [if_pos h]
      have h1 : qB * b + remB = E := by rw [mul_comm]; exact Nat.div_add_mod E b
      have h2 : qB * b < b * r := by omega
      have h3 : qB < r := by nlinarith
      omega
    · rw [if_neg h, add_zero]
      exact Nat.div_le_of_le_mul hE_br
  have hqC_le_r : qC + (if remC > 0 then 1 else 0) ≤ r := by
    by_cases h : remC > 0
    · rw [if_pos h]
      have h1 : qC * c + remC = E := by rw [mul_comm]; exact Nat.div_add_mod E c
      have h2 : qC * c < c * r := by omega
      have h3 : qC < r := by nlinarith
      omega
    · rw [if_neg h, add_zero]
      exact Nat.div_le_of_le_mul hE_cr
  have hhiB_le : hiB ≤ b - s := by
    have h1 : b * (r + s - b) ≤ E := le_max_left _ _
    have h2 : r + s - b ≤ qB := (Nat.le_div_iff_mul_le hb).mpr (by rwa [mul_comm])
    omega
  have hhiB_le_b : hiB ≤ b := by omega
  have hhiC_le_c : hiC ≤ c := by
    have h1 : c * (r - c) ≤ E := le_max_right _ _
    have h2 : r - c ≤ qC := (Nat.le_div_iff_mul_le hc).mpr (by rwa [mul_comm])
    omega
  have hremB_hiB : remB > 0 → 1 ≤ hiB := by
    intro h; rw [if_pos h] at hqB_le_r; omega
  have hremC_hiC : remC > 0 → 1 ≤ hiC := by
    intro h; rw [if_pos h] at hqC_le_r; omega
  let H : Fin a → Fin a → Prop := fun i j =>
    if hi : i.val < b then
      if hj : j.val < b then
        balCirc b s hiB remB ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        balBip b c E ⟨i.val, hi⟩ (piCirc hc 0 hiC ⟨j.val - b, by omega⟩)
    else
      if hj : j.val < b then
        balBip c b E ⟨i.val - b, by omega⟩ (piCirc hb s hiB ⟨j.val, hj⟩)
      else
        balCirc c 0 hiC remC ⟨i.val - b, by omega⟩ ⟨j.val - b, by omega⟩
  have hL : ∀ i : Fin a, (Finset.univ.filter (fun j => H i j)).card = r := by
    intro i
    rw [card_filter_split_fin hba]
    by_cases hi : i.val < b
    · have h1 : (Finset.univ.filter (fun j : Fin b => H i ⟨j.val, by omega⟩)).card =
          if i.val < remB then hiB - 1 else hiB := by
        have hEq : Finset.univ.filter (fun j : Fin b => H i ⟨j.val, by omega⟩) =
            Finset.univ.filter (fun j : Fin b => balCirc b s hiB remB ⟨i.val, hi⟩ j) := by
          ext j; simp [H, hi]
        rw [hEq, balCirc_left_deg hb hhiB_le_b]
      have h2 : (Finset.univ.filter (fun j : Fin c => H i ⟨b + j.val, by omega⟩)).card =
          qB + if i.val < remB then 1 else 0 := by
        have hEq : (Finset.univ.filter (fun j : Fin c => H i ⟨b + j.val, by omega⟩)).card =
            (Finset.univ.filter (fun j : Fin c => balBip b c E ⟨i.val, hi⟩ j)).card := by
          refine Finset.card_bij (fun j _ => piCirc hc 0 hiC j) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, hi,
              show ¬ b + j.val < b by omega, ↓reduceDIte, show b + j.val - b = j.val by omega] at hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          · intro j₁ _ j₂ _ heq; exact (piCirc hc 0 hiC).injective heq
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨(piCirc hc 0 hiC).symm j, ?_, (piCirc hc 0 hiC).apply_symm_apply j⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, hi,
              show ¬ b + ((piCirc hc 0 hiC).symm j).val < b by omega, ↓reduceDIte,
              show b + ((piCirc hc 0 hiC).symm j).val - b = ((piCirc hc 0 hiC).symm j).val by omega,
              Fin.eta, (piCirc hc 0 hiC).apply_symm_apply j]
            exact hj
        rw [hEq, balBip_left_deg hb hc hE_bc]
      rw [h1, h2]
      by_cases hlt : i.val < remB
      · have hpos : remB > 0 := by omega
        have := hremB_hiB hpos
        rw [if_pos hlt, if_pos hlt]; omega
      · rw [if_neg hlt, if_neg hlt]; omega
    · have h1 : (Finset.univ.filter (fun j : Fin b => H i ⟨j.val, by omega⟩)).card =
          qC + if i.val - b < remC then 1 else 0 := by
        have hEq : (Finset.univ.filter (fun j : Fin b => H i ⟨j.val, by omega⟩)).card =
            (Finset.univ.filter (fun j : Fin b => balBip c b E ⟨i.val - b, by omega⟩ j)).card := by
          refine Finset.card_bij (fun j _ => piCirc hb s hiB j) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, hi, j.isLt,
              ↓reduceDIte] at hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          · intro j₁ _ j₂ _ heq; exact (piCirc hb s hiB).injective heq
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨(piCirc hb s hiB).symm j, ?_, (piCirc hb s hiB).apply_symm_apply j⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, hi,
              ((piCirc hb s hiB).symm j).isLt, ↓reduceDIte, Fin.eta,
              (piCirc hb s hiB).apply_symm_apply j]
            exact hj
        rw [hEq, balBip_left_deg hc hb (mul_comm b c ▸ hE_bc)]
      have h2 : (Finset.univ.filter (fun j : Fin c => H i ⟨b + j.val, by omega⟩)).card =
          if i.val - b < remC then hiC - 1 else hiC := by
        have hEq : Finset.univ.filter (fun j : Fin c => H i ⟨b + j.val, by omega⟩) =
            Finset.univ.filter (fun j : Fin c =>
              balCirc c 0 hiC remC ⟨i.val - b, by omega⟩ j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, hi,
            show ¬ b + j.val < b by omega, ↓reduceDIte, show b + j.val - b = j.val by omega]
        rw [hEq, balCirc_left_deg hc hhiC_le_c]
      rw [h1, h2]
      by_cases hlt : i.val - b < remC
      · have hpos : remC > 0 := by omega
        have := hremC_hiC hpos
        rw [if_pos hlt, if_pos hlt]; omega
      · rw [if_neg hlt, if_neg hlt]; omega
  have hR : ∀ j : Fin a, (Finset.univ.filter (fun i => H i j)).card = r := by
    intro j
    rw [card_filter_split_fin hba]
    by_cases hj : j.val < b
    · have h1 : (Finset.univ.filter (fun i : Fin b => H ⟨i.val, by omega⟩ j)).card =
          if (piCirc hb s hiB ⟨j.val, hj⟩).val < remB then hiB - 1 else hiB := by
        have hEq : Finset.univ.filter (fun i : Fin b => H ⟨i.val, by omega⟩ j) =
            Finset.univ.filter (fun i : Fin b => balCirc b s hiB remB i ⟨j.val, hj⟩) := by
          ext i; simp [H, hj]
        rw [hEq, balCirc_right_deg hb hhiB_le_b hremB_hiB]
      have h2 : (Finset.univ.filter (fun i : Fin c => H ⟨b + i.val, by omega⟩ j)).card =
          qB + if (piCirc hb s hiB ⟨j.val, hj⟩).val < remB then 1 else 0 := by
        have hEq : Finset.univ.filter (fun i : Fin c => H ⟨b + i.val, by omega⟩ j) =
            Finset.univ.filter (fun i : Fin c =>
              balBip c b E i (piCirc hb s hiB ⟨j.val, hj⟩)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, hj,
            show ¬ b + i.val < b by omega, ↓reduceDIte, show b + i.val - b = i.val by omega]
        rw [hEq, balBip_right_deg hc hb (mul_comm b c ▸ hE_bc)]
      rw [h1, h2]
      by_cases hlt : (piCirc hb s hiB ⟨j.val, hj⟩).val < remB
      · have hpos : remB > 0 := by omega
        have := hremB_hiB hpos
        rw [if_pos hlt, if_pos hlt]; omega
      · rw [if_neg hlt, if_neg hlt]; omega
    · have h1 : (Finset.univ.filter (fun i : Fin b => H ⟨i.val, by omega⟩ j)).card =
          qC + if (piCirc hc 0 hiC ⟨j.val - b, by omega⟩).val < remC then 1 else 0 := by
        have hEq : Finset.univ.filter (fun i : Fin b => H ⟨i.val, by omega⟩ j) =
            Finset.univ.filter (fun i : Fin b =>
              balBip b c E i (piCirc hc 0 hiC ⟨j.val - b, by omega⟩)) := by
          ext i; simp [H, hj]
        rw [hEq, balBip_right_deg hb hc hE_bc]
      have h2 : (Finset.univ.filter (fun i : Fin c => H ⟨b + i.val, by omega⟩ j)).card =
          if (piCirc hc 0 hiC ⟨j.val - b, by omega⟩).val < remC then hiC - 1 else hiC := by
        have hEq : Finset.univ.filter (fun i : Fin c => H ⟨b + i.val, by omega⟩ j) =
            Finset.univ.filter (fun i : Fin c =>
              balCirc c 0 hiC remC i ⟨j.val - b, by omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, hj,
            show ¬ b + i.val < b by omega, ↓reduceDIte, show b + i.val - b = i.val by omega]
        rw [hEq, balCirc_right_deg hc hhiC_le_c hremC_hiC]
      rw [h1, h2]
      by_cases hlt : (piCirc hc 0 hiC ⟨j.val - b, by omega⟩).val < remC
      · have hpos : remC > 0 := by omega
        have := hremC_hiC hpos
        rw [if_pos hlt, if_pos hlt]; omega
      · rw [if_neg hlt, if_neg hlt]; omega
  obtain ⟨M, hMG, hMbij, hMdisj⟩ := exists_regular_matchings H hL hR
  refine ⟨M, hMbij, hMdisj, ?_⟩
  intro t j hjb k hk heq
  have hH := hMG t j
  have hMlt : (M t j).val < b := by
    rw [heq]; exact Nat.mod_lt _ hb
  simp only [H, hjb, hMlt, ↓reduceDIte, balCirc] at hH
  obtain ⟨u, hu, hmod⟩ := hH
  have hu_lt : u < b - s := by split_ifs at hu <;> omega
  have hmod2 : (j.val + (s + u)) % b = (j.val + k) % b := by
    rw [← add_assoc, hmod, heq]
  have h1 : j.val + k ∈ Finset.Ico j.val (j.val + b) := by
    simp only [Finset.mem_Ico]; omega
  have h2 : j.val + (s + u) ∈ Finset.Ico j.val (j.val + b) := by
    simp only [Finset.mem_Ico]; omega
  have hsame := mod_inj_on_Ico (by omega) h1 h2 hmod2.symm
  omega

/- Part 6: Assemble the Latin tableau of shape (a^r, b^s) -/

theorem proof_H1 : OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1.H1 := by
  intro n lam _ htwo hwide
  obtain ⟨a, b, r, s, hr, hs, hba, hparts, _⟩ := htwo
  have hb_mem : b ∈ lam.parts := by
    rw [hparts]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  have hb : 0 < b := lam.parts_pos hb_mem
  rw [hparts] at hwide ⊢
  obtain ⟨hsb, hrs, hwide_bc⟩ := wide_two_val_bounds hr hs hb hba hwide
  obtain ⟨M, hMbij, hMdisj, hMavoid⟩ := exists_top_matchings hr hs hb hba hsb hrs hwide_bc
  let T : ℕ → ℕ → ℕ := fun i j =>
    if hi : i < r then
      if hj : j < a then (M ⟨i, hi⟩ ⟨j, hj⟩).val + 1 else 0
    else
      (j + (i - r)) % b + 1
  refine ⟨T, ?_, ?_⟩
  · intro i
    rw [rowLen_ab hba i]
    split_ifs with h1 h2
    · refine ⟨?_, ?_⟩
      · intro j hj
        simp only [T, dif_pos h1, dif_pos hj, Finset.mem_Icc]
        exact ⟨by omega, by have := (M ⟨i, h1⟩ ⟨j, hj⟩).isLt; omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Set.mem_Iio] at hj₁ hj₂
        simp only [T, dif_pos h1, dif_pos hj₁, dif_pos hj₂] at heq
        have hv : (M ⟨i, h1⟩ ⟨j₁, hj₁⟩).val = (M ⟨i, h1⟩ ⟨j₂, hj₂⟩).val := by omega
        exact congrArg Fin.val ((hMbij ⟨i, h1⟩).1 (Fin.ext hv))
    · refine ⟨?_, ?_⟩
      · intro j hj
        simp only [T, dif_neg h1, Finset.mem_Icc]
        exact ⟨by omega, by have := Nat.mod_lt (j + (i - r)) hb; omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Set.mem_Iio] at hj₁ hj₂
        simp only [T, dif_neg h1] at heq
        have hmod : (j₁ + (i - r)) % b = (j₂ + (i - r)) % b := by omega
        have hm1 : j₁ + (i - r) ∈ Finset.Ico (i - r) (i - r + b) := by
          simp only [Finset.mem_Ico]; omega
        have hm2 : j₂ + (i - r) ∈ Finset.Ico (i - r) (i - r + b) := by
          simp only [Finset.mem_Ico]; omega
        have hsum := mod_inj_on_Ico (by omega) hm1 hm2 hmod
        omega
    · refine ⟨fun j hj => by omega, fun j₁ hj₁ => by simp at hj₁⟩
  · intro i i' j hii' hj hj' heq
    rw [rowLen_ab hba i] at hj
    rw [rowLen_ab hba i'] at hj'
    by_cases hi : i < r <;> by_cases hi' : i' < r
    · rw [if_pos hi] at hj
      rw [if_pos hi'] at hj'
      simp only [T, dif_pos hi, dif_pos hi', dif_pos hj] at heq
      have hne : (⟨i, hi⟩ : Fin r) ≠ ⟨i', hi'⟩ := fun h => hii' (congrArg Fin.val h)
      exact hMdisj ⟨i, hi⟩ ⟨i', hi'⟩ ⟨j, hj⟩ hne (Fin.ext (by omega))
    · rw [if_pos hi] at hj
      rw [if_neg hi'] at hj'
      have hi's : i' < r + s := by split_ifs at hj' with h; exact h; omega
      rw [if_pos hi's] at hj'
      simp only [T, dif_pos hi, dif_pos hj, dif_neg hi'] at heq
      exact hMavoid ⟨i, hi⟩ ⟨j, hj⟩ hj' (i' - r) (by omega) (by dsimp only; omega)
    · rw [if_neg hi] at hj
      rw [if_pos hi'] at hj'
      have his : i < r + s := by split_ifs at hj with h; exact h; omega
      rw [if_pos his] at hj
      simp only [T, dif_neg hi, dif_pos hi', dif_pos hj'] at heq
      exact hMavoid ⟨i', hi'⟩ ⟨j, hj'⟩ hj (i - r) (by omega) (by dsimp only; omega)
    · rw [if_neg hi] at hj
      rw [if_neg hi'] at hj'
      have his : i < r + s := by split_ifs at hj with h; exact h; omega
      have hi's : i' < r + s := by split_ifs at hj' with h; exact h; omega
      rw [if_pos his] at hj
      rw [if_pos hi's] at hj'
      simp only [T, dif_neg hi, dif_neg hi'] at heq
      have hmod : (j + (i - r)) % b = (j + (i' - r)) % b := by omega
      have hm1 : j + (i - r) ∈ Finset.Ico j (j + b) := by
        simp only [Finset.mem_Ico]; omega
      have hm2 : j + (i' - r) ∈ Finset.Ico j (j + b) := by
        simp only [Finset.mem_Ico]; omega
      have hsum := mod_inj_on_Ico (by omega) hm1 hm2 hmod
      omega

end OMA.Sniper1_wide_two_val

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R1.H1 :=
  OMA.Sniper1_wide_two_val.proof_H1
