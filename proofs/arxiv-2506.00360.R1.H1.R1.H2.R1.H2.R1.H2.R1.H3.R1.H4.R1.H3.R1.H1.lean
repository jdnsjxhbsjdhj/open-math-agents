import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Proof of OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1:
For any permutation g in S_30719 outside the punctured radius-2 ball around 1
in the transposition graph, the number of a in {1} U transpositions with
(a * g).cycleType = {3} is 1 if g.cycleType = {2, 3}, 4 if g is a 4-cycle,
and 0 otherwise, hence congruent to (if g.cycleType = {2, 3} then 1 else 0) mod 4.
-/

namespace OMA.P_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1

open OMA.S_arxiv_2506_00360 Finset Equiv Perm

private lemma cycleType_swap_eq {α : Type*} [Fintype α] [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    (Equiv.swap x y).cycleType = {2} := by
  have hcyc : (Equiv.swap x y).IsCycle := Equiv.Perm.isCycle_swap hxy
  rw [hcyc.cycleType, Equiv.Perm.card_support_swap hxy]

private lemma three_cycle_decomp {α : Type*} [Fintype α] [DecidableEq α] {c : Equiv.Perm α}
    (hc : c.cycleType = {3}) :
    ∃ u v w : α, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ c = Equiv.swap u v * Equiv.swap v w := by
  have hcard : c.support.card = 3 := by
    have := c.sum_cycleType
    rw [hc] at this
    simpa using this.symm
  have hne : c.support.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hne
  have hcu : c u ≠ u := mem_support.mp hu
  set v := c u
  set w := c v
  have hv_mem : v ∈ c.support := by
    rw [mem_support]
    intro h
    exact hcu (c.injective h)
  have hvw : v ≠ w := by
    intro h
    exact hcu (c.injective h.symm)
  have huw : u ≠ w := by
    intro h
    have hcyc : c.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by rw [hc]; rfl)
    have hsub : c.support ⊆ {u, v} := by
      intro z hz
      obtain ⟨k, hk⟩ := hcyc.sameCycle (mem_support.mp hu) (mem_support.mp hz)
      have hpow : ∀ m : ℕ, (c ^ m) u = u ∨ (c ^ m) u = v := by
        intro m
        induction m with
        | zero => left; rfl
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with ih | ih
          · right; rw [ih]
          · left; rw [ih]; exact h.symm
      have hinv_u : c⁻¹ u = v := by
        apply c.injective
        rw [Perm.inv_def, Equiv.apply_symm_apply]
        exact h
      have hinv_v : c⁻¹ v = u := by
        apply c.injective
        rw [Perm.inv_def, Equiv.apply_symm_apply]
      have hzpow : ∀ k : ℤ, (c ^ k) u = u ∨ (c ^ k) u = v := by
        intro k
        cases k with
        | ofNat m => exact hpow m
        | negSucc m =>
          have hneg : ∀ j : ℕ, (c⁻¹ ^ j) u = u ∨ (c⁻¹ ^ j) u = v := by
            intro j
            induction j with
            | zero => left; rfl
            | succ j ihj =>
              rw [pow_succ', Perm.mul_apply]
              rcases ihj with ihj | ihj
              · right; rw [ihj, hinv_u]
              · left; rw [ihj, hinv_v]
          simpa [zpow_negSucc, inv_pow] using hneg (m + 1)
      rcases hzpow k with hk' | hk'
      · rw [← hk, hk']; simp
      · rw [← hk, hk']; simp
    have hle := Finset.card_le_card hsub
    have hle2 : ({u, v} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  have hw_mem : w ∈ c.support := by
    rw [mem_support]
    intro h
    exact hvw (c.injective h.symm)
  have hsub3 : ({u, v, w} : Finset α) ⊆ c.support := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({u, v, w} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hvw]
    · simp [hcu.symm, huw]
  have hsupp : c.support = {u, v, w} :=
    (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
  have hcw : c w = u := by
    have hcw_mem : c w ∈ c.support := by
      rw [mem_support]
      intro h
      exact (mem_support.mp hw_mem) (c.injective h)
    rw [hsupp] at hcw_mem
    simp only [mem_insert, mem_singleton] at hcw_mem
    rcases hcw_mem with h1 | h2 | h3
    · exact h1
    · exfalso; exact huw.symm (c.injective h2)
    · exfalso; exact hvw.symm (c.injective h3)
  refine ⟨u, v, w, hcu.symm, hvw, huw, ?_⟩
  ext z
  by_cases hzu : z = u
  · subst hzu
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcu.symm huw, Equiv.swap_apply_left]
  by_cases hzv : z = v
  · subst hzv
    rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]
  by_cases hzw : z = w
  · subst hzw
    rw [hcw, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hz_fix : c z = z := by
    by_contra hne'
    have hmem : z ∈ c.support := mem_support.mpr hne'
    rw [hsupp] at hmem
    simp [hzu, hzv, hzw] at hmem
  rw [hz_fix, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzv hzw,
    Equiv.swap_apply_of_ne_of_ne hzu hzv]

private lemma swap_mul_three_cycle_mem {α : Type*} [Fintype α] [DecidableEq α]
    {u v w : α} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (Equiv.swap u v * Equiv.swap v w).cycleType = {3} := by
  set c := Equiv.swap u v * Equiv.swap v w
  have hcu : c u = v := by
    simp [c, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv huw]
  have hcv : c v = w := by
    simp [c, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]
  have hcw : c w = u := by
    simp [c, Perm.mul_apply]
  have hsupp : c.support = {u, v, w} := by
    ext z
    simp only [mem_support, mem_insert, mem_singleton]
    constructor
    · intro hz
      by_contra h
      push Not at h
      obtain ⟨h1, h2, h3⟩ := h
      apply hz
      simp [c, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rintro (rfl | rfl | rfl)
      · rw [hcu]; exact huv.symm
      · rw [hcv]; exact hvw.symm
      · rw [hcw]; exact huw
  have hcyc : c.IsCycle := by
    refine ⟨u, by rw [hcu]; exact huv.symm, ?_⟩
    intro z hz
    have hz' : z ∈ c.support := mem_support.mpr hz
    rw [hsupp] at hz'
    simp only [mem_insert, mem_singleton] at hz'
    rcases hz' with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using hcu⟩
    · refine ⟨(2 : ℤ), ?_⟩
      change (c ^ (2 : ℕ)) u = _
      rw [sq, Perm.mul_apply, hcu, hcv]
  rw [hcyc.cycleType, hsupp, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [hvw]
  · simp [huv, huw]

private lemma swap_mul_card_three_of_card_five {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} (hg5 : g.support.card = 5) {p q : α}
    (h3 : (Equiv.swap p q * g).support.card = 3) :
    g p = q ∧ g q = p := by
  set t := Equiv.swap p q
  have hsub : g.support \ {g⁻¹ p, g⁻¹ q} ⊆ (t * g).support := by
    intro z hz
    simp only [mem_sdiff, mem_insert, mem_singleton, mem_support] at hz ⊢
    obtain ⟨hzg, hne⟩ := hz
    push Not at hne
    have hgp : g z ≠ p := fun h => hne.1 (by rw [← h, Perm.inv_def, Equiv.symm_apply_apply])
    have hgq : g z ≠ q := fun h => hne.2 (by rw [← h, Perm.inv_def, Equiv.symm_apply_apply])
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hgp hgq]
    exact hzg
  have hcard_sdiff : 3 ≤ (g.support \ {g⁻¹ p, g⁻¹ q}).card := by
    have h1 := Finset.card_sdiff_add_card_inter g.support {g⁻¹ p, g⁻¹ q}
    have h2 : (g.support ∩ {g⁻¹ p, g⁻¹ q}).card ≤ ({g⁻¹ p, g⁻¹ q} : Finset α).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3' : ({g⁻¹ p, g⁻¹ q} : Finset α).card ≤ 2 := Finset.card_le_two
    omega
  have heq : g.support \ {g⁻¹ p, g⁻¹ q} = (t * g).support :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hp_not : g⁻¹ p ∉ (t * g).support := by rw [← heq]; simp
  have hq_not : g⁻¹ q ∉ (t * g).support := by rw [← heq]; simp
  rw [mem_support, not_not, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply] at hp_not hq_not
  have h1 : q = g⁻¹ p := by simpa [t, Equiv.swap_apply_left] using hp_not
  have h2 : p = g⁻¹ q := by simpa [t, Equiv.swap_apply_right] using hq_not
  exact ⟨by rw [h2, Perm.inv_def, Equiv.apply_symm_apply],
    by rw [h1, Perm.inv_def, Equiv.apply_symm_apply]⟩

private lemma exists_swap_of_cycleType_two_three {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} (hg : g.cycleType = {2, 3}) :
    ∃ x y : α, x ≠ y ∧ (Equiv.swap x y * g).cycleType = {3} := by
  have h2mem : (2 : ℕ) ∈ g.cycleType := by rw [hg]; simp
  rw [Equiv.Perm.cycleType_def] at h2mem
  simp only [Multiset.mem_map, Finset.mem_val, Function.comp_apply] at h2mem
  obtain ⟨τ, hτ_mem, hτ_card⟩ := h2mem
  have hτ_swap : τ.IsSwap := Equiv.Perm.card_support_eq_two.mp hτ_card
  obtain ⟨x, y, hxy, rfl⟩ := hτ_swap
  refine ⟨x, y, hxy, ?_⟩
  have hdisj : (Equiv.swap x y).Disjoint (Equiv.swap x y * g) := by
    intro z
    by_cases hz : Equiv.swap x y z = z
    · left; exact hz
    · right
      have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ_mem).2 z (mem_support.mpr hz)
      rw [Perm.mul_apply, ← hsame, Equiv.swap_apply_self]
  have hmul : g = Equiv.swap x y * (Equiv.swap x y * g) := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hct := hdisj.cycleType_mul
  rw [← hmul, hg, cycleType_swap_eq hxy] at hct
  have hct' : ({2} : Multiset ℕ) + ({3} : Multiset ℕ) = {2} + (Equiv.swap x y * g).cycleType := by
    simpa using hct
  exact (add_left_cancel hct').symm

private lemma four_cycle_case {n : ℕ} {S A : Finset (Equiv.Perm (Fin n))} {g : Equiv.Perm (Fin n)}
    (hswapS : ∀ x y : Fin n, x ≠ y → Equiv.swap x y ∈ S)
    (hA_def : A = S.filter (fun a => (a * g).cycleType = {3}))
    (hA_swap : ∀ a ∈ A, ∃ x y : Fin n, x ≠ y ∧ a = Equiv.swap x y)
    {a b c d : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hgd : g = Equiv.swap a d * (Equiv.swap a b * Equiv.swap b c)) :
    A.card ≡ (if g.cycleType = {2, 3} then 1 else 0) [MOD 4] := by
  have hga : g a = b := by
    rw [hgd, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hdb.symm]
  have hgb : g b = c := by
    rw [hgd, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne hac.symm hdc.symm]
  have hgc' : g c = d := by
    rw [hgd, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right,
      Equiv.swap_apply_left]
  have hgd' : g d = a := by
    rw [hgd, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdb hdc,
      Equiv.swap_apply_of_ne_of_ne hda hdb, Equiv.swap_apply_right]
  have hgsupp : g.support = {a, b, c, d} := by
    ext z; simp only [mem_support, mem_insert, mem_singleton]
    constructor
    · intro hz; by_contra h; push Not at h; obtain ⟨h1, h2, h3, h4⟩ := h
      apply hz; rw [hgd, Perm.mul_apply, Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne h1 h4]
    · rintro (rfl | rfl | rfl | rfl)
      · rw [hga]; exact hab.symm
      · rw [hgb]; exact hbc.symm
      · rw [hgc']; exact hdc
      · rw [hgd']; exact hda.symm
  have hg_card4 : g.support.card = 4 := by
    rw [hgsupp, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hdc.symm]
    · simp [hbc, hdb.symm]
    · simp [hab, hac, hda.symm]
  have hne23 : g.cycleType ≠ {2, 3} := by
    intro h23; have hs := g.sum_cycleType; rw [h23, hg_card4] at hs; simp at hs
  rw [if_neg hne23]
  have hA_eq : A = {Equiv.swap a b, Equiv.swap b c, Equiv.swap c d, Equiv.swap d a} := by
    ext τ; simp only [mem_insert, mem_singleton]
    constructor
    · intro hτ
      obtain ⟨p, q, hpq, rfl⟩ := hA_swap τ hτ
      have h3ct : (Equiv.swap p q * g).cycleType = {3} := by
        rw [hA_def] at hτ; exact (mem_filter.mp hτ).2
      have h3card : (Equiv.swap p q * g).support.card = 3 := by
        have := (Equiv.swap p q * g).sum_cycleType; rw [h3ct] at this; simpa using this.symm
      have hmem_supp : ∀ r s : Fin n, r ≠ s → (Equiv.swap r s * g).support.card = 3 → r ∈ g.support := by
        intro r s hrs hcard3; by_contra hr
        have hgr : g r = r := by simpa [mem_support] using hr
        have hr_in : r ∈ (Equiv.swap r s * g).support := by
          rw [mem_support, Perm.mul_apply, hgr, Equiv.swap_apply_left]; exact hrs.symm
        have hsub : insert r (g.support \ {g⁻¹ s}) ⊆ (Equiv.swap r s * g).support := by
          intro z hz; simp only [mem_insert, mem_sdiff, mem_singleton] at hz
          rcases hz with rfl | ⟨hzg, hzs⟩
          · exact hr_in
          · have hzr : z ≠ r := fun h => hr (h ▸ hzg)
            have hgzr : g z ≠ r := fun h => hzr (g.injective (h.trans hgr.symm))
            have hgzs : g z ≠ s := fun h => hzs (by rw [← h, Perm.inv_def, Equiv.symm_apply_apply])
            rw [mem_support, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hgzr hgzs]
            exact mem_support.mp hzg
        have hr_not : r ∉ g.support \ {g⁻¹ s} := fun h => hr (mem_sdiff.mp h).1
        have hc1 := Finset.card_le_card hsub; rw [card_insert_of_notMem hr_not] at hc1
        have hc2 := Finset.card_sdiff_add_card_inter g.support {g⁻¹ s}
        have hc3 : (g.support ∩ {g⁻¹ s}).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
        omega
      have hp_in : p ∈ ({a, b, c, d} : Finset (Fin n)) := hgsupp ▸ hmem_supp p q hpq h3card
      have hq_in : q ∈ ({a, b, c, d} : Finset (Fin n)) := by
        rw [Equiv.swap_comm] at h3card; exact hgsupp ▸ hmem_supp q p hpq.symm h3card
      have hne_ac : (Equiv.swap a c * g).support.card ≠ 3 := by
        have h4 : ({a, b, c, d} : Finset (Fin n)) ⊆ (Equiv.swap a c * g).support := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rw [mem_support, Perm.mul_apply]
          rcases hz with rfl | rfl | rfl | rfl
          · rw [hga, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]; exact hab.symm
          · rw [hgb, Equiv.swap_apply_right]; exact hab
          · rw [hgc', Equiv.swap_apply_of_ne_of_ne hda hdc]; exact hdc
          · rw [hgd', Equiv.swap_apply_left]; exact hdc.symm
        have hle := Finset.card_le_card h4; rw [← hgsupp, hg_card4] at hle; omega
      have hne_bd : (Equiv.swap b d * g).support.card ≠ 3 := by
        have h4 : ({a, b, c, d} : Finset (Fin n)) ⊆ (Equiv.swap b d * g).support := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rw [mem_support, Perm.mul_apply]
          rcases hz with rfl | rfl | rfl | rfl
          · rw [hga, Equiv.swap_apply_left]; exact hda
          · rw [hgb, Equiv.swap_apply_of_ne_of_ne hbc.symm hdc.symm]; exact hbc.symm
          · rw [hgc', Equiv.swap_apply_right]; exact hbc
          · rw [hgd', Equiv.swap_apply_of_ne_of_ne hab hda.symm]; exact hda.symm
        have hle := Finset.card_le_card h4; rw [← hgsupp, hg_card4] at hle; omega
      simp only [mem_insert, mem_singleton] at hp_in hq_in
      rcases hp_in with rfl | rfl | rfl | rfl <;> rcases hq_in with rfl | rfl | rfl | rfl
      · exact absurd rfl hpq
      · left; rfl
      · exact absurd h3card hne_ac
      · right; right; right; exact Equiv.swap_comm _ _
      · left; exact Equiv.swap_comm _ _
      · exact absurd rfl hpq
      · right; left; rfl
      · exact absurd h3card hne_bd
      · rw [Equiv.swap_comm] at h3card; exact absurd h3card hne_ac
      · right; left; exact Equiv.swap_comm _ _
      · exact absurd rfl hpq
      · right; right; left; rfl
      · right; right; right; rfl
      · rw [Equiv.swap_comm] at h3card; exact absurd h3card hne_bd
      · right; right; left; exact Equiv.swap_comm _ _
      · exact absurd rfl hpq
    · rw [hA_def]
      rintro (rfl | rfl | rfl | rfl)
      · refine mem_filter.mpr ⟨hswapS a b hab, ?_⟩
        have heq3 : Equiv.swap a b * g = Equiv.swap b c * Equiv.swap c d := by
          ext z; rw [Perm.mul_apply, Perm.mul_apply]
          by_cases h1 : z = a
          · subst h1; rw [hga, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac hda.symm,
              Equiv.swap_apply_of_ne_of_ne hab hac]
          by_cases h2 : z = b
          · subst h2; rw [hgb, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
              Equiv.swap_apply_of_ne_of_ne hbc hdb.symm, Equiv.swap_apply_left]
          by_cases h3 : z = c
          · subst h3; rw [hgc', Equiv.swap_apply_of_ne_of_ne hda hdb,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hdb hdc]
          by_cases h4 : z = d
          · subst h4; rw [hgd', Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_right]
          have hgz : g z = z := by
            by_contra hn; have hm := mem_support.mpr hn; rw [hgsupp] at hm; simp [h1, h2, h3, h4] at hm
          rw [hgz, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4,
            Equiv.swap_apply_of_ne_of_ne h2 h3]
        rw [heq3]; exact swap_mul_three_cycle_mem hbc hdc.symm hdb.symm
      · refine mem_filter.mpr ⟨hswapS b c hbc, ?_⟩
        have heq3 : Equiv.swap b c * g = Equiv.swap c d * Equiv.swap d a := by
          ext z; rw [Perm.mul_apply, Perm.mul_apply]
          by_cases h1 : z = a
          · subst h1; rw [hga, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_right]
          by_cases h2 : z = b
          · subst h2; rw [hgb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hdb.symm hab.symm,
              Equiv.swap_apply_of_ne_of_ne hbc hdb.symm]
          by_cases h3 : z = c
          · subst h3; rw [hgc', Equiv.swap_apply_of_ne_of_ne hdb hdc,
              Equiv.swap_apply_of_ne_of_ne hdc.symm hac.symm, Equiv.swap_apply_left]
          by_cases h4 : z = d
          · subst h4; rw [hgd', Equiv.swap_apply_of_ne_of_ne hab hac,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac hda.symm]
          have hgz : g z = z := by
            by_contra hn; have hm := mem_support.mpr hn; rw [hgsupp] at hm; simp [h1, h2, h3, h4] at hm
          rw [hgz, Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h4 h1,
            Equiv.swap_apply_of_ne_of_ne h3 h4]
        rw [heq3]; exact swap_mul_three_cycle_mem hdc.symm hda hac.symm
      · refine mem_filter.mpr ⟨hswapS c d hdc.symm, ?_⟩
        have heq3 : Equiv.swap c d * g = Equiv.swap d a * Equiv.swap a b := by
          ext z; rw [Perm.mul_apply, Perm.mul_apply]
          by_cases h1 : z = a
          · subst h1; rw [hga, Equiv.swap_apply_of_ne_of_ne hbc hdb.symm,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hdb.symm hab.symm]
          by_cases h2 : z = b
          · subst h2; rw [hgb, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_right]
          by_cases h3 : z = c
          · subst h3; rw [hgc', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
              Equiv.swap_apply_of_ne_of_ne hdc.symm hac.symm]
          by_cases h4 : z = d
          · subst h4; rw [hgd', Equiv.swap_apply_of_ne_of_ne hac hda.symm,
              Equiv.swap_apply_of_ne_of_ne hda hdb, Equiv.swap_apply_left]
          have hgz : g z = z := by
            by_contra hn; have hm := mem_support.mpr hn; rw [hgsupp] at hm; simp [h1, h2, h3, h4] at hm
          rw [hgz, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne h4 h1]
        rw [heq3]; exact swap_mul_three_cycle_mem hda hab hdb
      · refine mem_filter.mpr ⟨hswapS d a hda, ?_⟩
        have heq3 : Equiv.swap d a * g = Equiv.swap a b * Equiv.swap b c := by
          rw [hgd, Equiv.swap_comm d a, ← mul_assoc, Equiv.swap_mul_self, one_mul]
        rw [heq3]; exact swap_mul_three_cycle_mem hab hbc hac
  have hsw_ne : ∀ r s t1 t2 : Fin n, r ≠ s → r ≠ t1 → r ≠ t2 → Equiv.swap r s ≠ Equiv.swap t1 t2 := by
    intro r s t1 t2 hrs h1 h2 heq
    have := congrArg (fun f => f r) heq
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2] at this
    exact hrs this.symm
  rw [hA_eq, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · rfl
  · simp only [mem_singleton]; exact hsw_ne c d d a hdc.symm hdc.symm hac.symm
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hsw_ne b c c d hbc hbc hdb.symm, hsw_ne b c d a hbc hdb.symm hab.symm⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hsw_ne a b b c hab hab hac, hsw_ne a b c d hab hac hda.symm,
      (hsw_ne d a a b hda hda hdb).symm⟩

private lemma three_cycle_rot {α : Type*} [DecidableEq α] {u v w : α}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    Equiv.swap u v * Equiv.swap v w = Equiv.swap v w * Equiv.swap w u := by
  ext z; rw [Perm.mul_apply, Perm.mul_apply]
  by_cases h1 : z = u
  · subst h1; rw [Equiv.swap_apply_of_ne_of_ne huv huw, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_right]
  by_cases h2 : z = v
  · subst h2; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm,
      Equiv.swap_apply_of_ne_of_ne hvw huv.symm, Equiv.swap_apply_left]
  by_cases h3 : z = w
  · subst h3; rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv huw]
  rw [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne h3 h1, Equiv.swap_apply_of_ne_of_ne h2 h3]

private lemma main_gen (n : ℕ) : by
    classical
    exact
      let S := (univ : Finset (Equiv.Perm (Fin n))).filter (fun g =>
        g ∈ insert 1 (transpositions n))
      ∀ g : Equiv.Perm (Fin n),
        (∀ a ∈ S, ∀ b ∈ S, a * g = b → g = 1) →
        (∑ a ∈ S, if (a * g).cycleType = {3} then 1 else 0) ≡
          (if g.cycleType = {2, 3} then 1 else 0) [MOD 4] := by
  classical
  dsimp only
  intro g hfar
  set S := (univ : Finset (Equiv.Perm (Fin n))).filter (fun g =>
    g ∈ insert 1 (transpositions n))
  have h1S : (1 : Equiv.Perm (Fin n)) ∈ S := by simp [S]
  have hswapS : ∀ x y : Fin n, x ≠ y → Equiv.swap x y ∈ S := by
    intro x y hxy
    simp only [S, mem_filter, mem_univ, true_and, Set.mem_insert_iff, transpositions, Set.mem_ofPred_eq]
    right; exact ⟨x, y, hxy, rfl⟩
  by_cases hg1 : g = 1
  · subst hg1
    have hne23 : (1 : Equiv.Perm (Fin n)).cycleType ≠ {2, 3} := by
      simp [Equiv.Perm.cycleType_one]
    rw [if_neg hne23]
    have hsum0 : (∑ a ∈ S, if (a * 1).cycleType = {3} then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [mul_one, if_neg]
      simp only [S, mem_filter, mem_univ, true_and, Set.mem_insert_iff, transpositions, Set.mem_ofPred_eq] at ha
      rcases ha with rfl | ⟨i, j, hij, rfl⟩
      · simp [Equiv.Perm.cycleType_one]
      · rw [cycleType_swap_eq hij]; decide
    rw [hsum0]
  have hno : ∀ a ∈ S, ∀ b ∈ S, a * g ≠ b := fun a ha b hb h => hg1 (hfar a ha b hb h)
  have hg_notS : g ∉ S := fun h => hno 1 h1S g h (one_mul g)
  have hg_ne3 : g.cycleType ≠ {3} := by
    intro h3
    obtain ⟨u, v, w, huv, hvw, _, hgc⟩ := three_cycle_decomp h3
    apply hno (Equiv.swap u v) (hswapS u v huv) (Equiv.swap v w) (hswapS v w hvw)
    rw [hgc, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  set A := S.filter (fun a => (a * g).cycleType = {3}) with hA_def
  have hsumA : (∑ a ∈ S, if (a * g).cycleType = {3} then 1 else 0) = A.card := by
    rw [Finset.card_filter]
  rw [hsumA]
  have hA_swap : ∀ a ∈ A, ∃ x y : Fin n, x ≠ y ∧ a = Equiv.swap x y := by
    intro a ha
    have haS : a ∈ S := (mem_filter.mp ha).1
    have ha3 : (a * g).cycleType = {3} := (mem_filter.mp ha).2
    simp only [S, mem_filter, mem_univ, true_and, Set.mem_insert_iff, transpositions, Set.mem_ofPred_eq] at haS
    rcases haS with rfl | ⟨x, y, hxy, rfl⟩
    · rw [one_mul] at ha3; exact absurd ha3 hg_ne3
    · exact ⟨x, y, hxy, rfl⟩
  by_cases hA : A = ∅
  · rw [hA, card_empty]
    have hne23 : g.cycleType ≠ {2, 3} := by
      intro h23
      obtain ⟨x, y, hxy, h3⟩ := exists_swap_of_cycleType_two_three h23
      have hmem : Equiv.swap x y ∈ A := mem_filter.mpr ⟨hswapS x y hxy, h3⟩
      rw [hA] at hmem; simp at hmem
    rw [if_neg hne23]
  obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  obtain ⟨x, y, hxy, rfl⟩ := hA_swap a0 ha0
  have ha03 : (Equiv.swap x y * g).cycleType = {3} := (mem_filter.mp ha0).2
  obtain ⟨u, v, w, huv, hvw, huw, hc⟩ := three_cycle_decomp ha03
  have hg_eq : g = Equiv.swap x y * (Equiv.swap u v * Equiv.swap v w) := by
    rw [← hc, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hrot1 := three_cycle_rot huv hvw huw
  have hrot2 := hrot1.trans (three_cycle_rot hvw huw.symm huv.symm)
  have hcase_2_in : ∀ p q : Fin n, p ≠ q → p ∈ ({u, v, w} : Finset (Fin n)) →
      q ∈ ({u, v, w} : Finset (Fin n)) → Equiv.swap p q * (Equiv.swap u v * Equiv.swap v w) ∈ S := by
    intro p q hpq hp hq
    simp only [mem_insert, mem_singleton] at hp hq
    have h12 : Equiv.swap u v * (Equiv.swap u v * Equiv.swap v w) = Equiv.swap v w := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have h23 : Equiv.swap v w * (Equiv.swap u v * Equiv.swap v w) = Equiv.swap w u := by
      rw [hrot1, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    have h31 : Equiv.swap w u * (Equiv.swap u v * Equiv.swap v w) = Equiv.swap u v := by
      rw [hrot2, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · rw [h12]; exact hswapS _ _ hvw
    · rw [Equiv.swap_comm, h31]; exact hswapS _ _ huv
    · rw [Equiv.swap_comm, h12]; exact hswapS _ _ hvw
    · exact absurd rfl hpq
    · rw [h23]; exact hswapS _ _ huw.symm
    · rw [h31]; exact hswapS _ _ huv
    · rw [Equiv.swap_comm, h23]; exact hswapS _ _ huw.symm
    · exact absurd rfl hpq
  by_cases hx : x ∈ ({u, v, w} : Finset (Fin n))
  · by_cases hy : y ∈ ({u, v, w} : Finset (Fin n))
    · exfalso; exact hg_notS (hg_eq ▸ hcase_2_in x y hxy hx hy)
    · simp only [mem_insert, mem_singleton, not_or] at hx hy
      obtain ⟨hyu, hyv, hyw⟩ := hy
      rcases hx with rfl | rfl | rfl
      · exact four_cycle_case hswapS hA_def hA_swap huv hvw huw hyu hyv hyw hg_eq
      · exact four_cycle_case hswapS hA_def hA_swap hvw huw.symm huv.symm hyv hyw hyu (by rw [hg_eq, hrot1])
      · exact four_cycle_case hswapS hA_def hA_swap huw.symm huv hvw.symm hyw hyu hyv (by rw [hg_eq, hrot2])
  · by_cases hy : y ∈ ({u, v, w} : Finset (Fin n))
    · rw [Equiv.swap_comm] at hg_eq
      simp only [mem_insert, mem_singleton, not_or] at hx hy
      obtain ⟨hxu, hxv, hxw⟩ := hx
      rcases hy with rfl | rfl | rfl
      · exact four_cycle_case hswapS hA_def hA_swap huv hvw huw hxu hxv hxw hg_eq
      · exact four_cycle_case hswapS hA_def hA_swap hvw huw.symm huv.symm hxv hxw hxu (by rw [hg_eq, hrot1])
      · exact four_cycle_case hswapS hA_def hA_swap huw.symm huv hvw.symm hxw hxu hxv (by rw [hg_eq, hrot2])
    · simp only [mem_insert, mem_singleton, not_or] at hx hy
      obtain ⟨hxu, hxv, hxw⟩ := hx
      obtain ⟨hyu, hyv, hyw⟩ := hy
      have hdisj : (Equiv.swap x y).Disjoint (Equiv.swap u v * Equiv.swap v w) := by
        intro z
        by_cases h1 : z = x
        · subst h1; right
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxv hxw, Equiv.swap_apply_of_ne_of_ne hxu hxv]
        by_cases h2 : z = y
        · subst h2; right
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyv hyw, Equiv.swap_apply_of_ne_of_ne hyu hyv]
        left; exact Equiv.swap_apply_of_ne_of_ne h1 h2
      have hct23 : g.cycleType = {2, 3} := by
        rw [hg_eq, hdisj.cycleType_mul, cycleType_swap_eq hxy, swap_mul_three_cycle_mem huv hvw huw]
        rfl
      rw [if_pos hct23]
      have hg_card5 : g.support.card = 5 := by
        have := g.sum_cycleType; rw [hct23] at this; simpa using this.symm
      have hA_eq : A = {Equiv.swap x y} := by
        ext τ; simp only [mem_singleton]
        constructor
        · intro hτ
          obtain ⟨p, q, hpq, rfl⟩ := hA_swap τ hτ
          have h3card : (Equiv.swap p q * g).support.card = 3 := by
            have := (Equiv.swap p q * g).sum_cycleType; rw [(mem_filter.mp hτ).2] at this; simpa using this.symm
          obtain ⟨hgp, hgq⟩ := swap_mul_card_three_of_card_five hg_card5 h3card
          have hgx : g x = y := by
            rw [hg_eq, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxv hxw,
              Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_left]
          have hgy : g y = x := by
            rw [hg_eq, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyv hyw,
              Equiv.swap_apply_of_ne_of_ne hyu hyv, Equiv.swap_apply_right]
          have hgu : g u = v := by
            rw [hg_eq, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv huw,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxv) (Ne.symm hyv)]
          have hgv : g v = w := by
            rw [hg_eq, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm,
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hxw) (Ne.symm hyw)]
          have hgw : g w = u := by
            rw [hg_eq, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hxu) (Ne.symm hyu)]
          have hp_xy : p = x ∨ p = y := by
            by_contra h
            push Not at h
            by_cases hpu : p = u
            · subst hpu; rw [hgu] at hgp; rw [← hgp, hgv] at hgq; exact huw.symm hgq
            by_cases hpv : p = v
            · subst hpv; rw [hgv] at hgp; rw [← hgp, hgw] at hgq; exact huv hgq
            by_cases hpw : p = w
            · subst hpw; rw [hgw] at hgp; rw [← hgp, hgu] at hgq; exact hvw hgq
            have hgp_fix : g p = p := by
              rw [hg_eq, Perm.mul_apply, Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne hpv hpw, Equiv.swap_apply_of_ne_of_ne hpu hpv,
                Equiv.swap_apply_of_ne_of_ne h.1 h.2]
            exact hpq (hgp_fix.symm.trans hgp)
          rcases hp_xy with rfl | rfl
          · have : q = y := hgp.symm.trans hgx; subst this; rfl
          · have : q = x := hgp.symm.trans hgy; subst this; exact Equiv.swap_comm _ _
        · rintro rfl; exact ha0
      rw [hA_eq, card_singleton]


end OMA.P_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 :=
  OMA.P_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1.main_gen 30719
