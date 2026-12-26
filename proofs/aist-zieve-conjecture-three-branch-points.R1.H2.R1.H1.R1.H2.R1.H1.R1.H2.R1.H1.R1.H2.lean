import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private def formPermProd {d : ℕ} : List (List (Fin d)) → Perm (Fin d)
  | [] => 1
  | l :: ls => l.formPerm * formPermProd ls

private lemma formPermProd_apply_ne {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
    (hne : formPermProd L x ≠ x) : ∃ l ∈ L, x ∈ l := by
  induction L with
  | nil => simp [formPermProd] at hne
  | cons l ls ih =>
    by_cases hls : formPermProd ls x = x
    · refine ⟨l, by simp, ?_⟩
      by_contra hnot
      have hl : l.formPerm x ≠ x := by
        simpa [formPermProd, Perm.mul_apply, hls] using hne
      exact hl (List.formPerm_apply_of_notMem hnot)
    · rcases ih hls with ⟨l', hl', hxl'⟩
      exact ⟨l', List.mem_cons_of_mem _ hl', hxl'⟩

private lemma cycleType_formPermProd {d : ℕ} (L : List (List (Fin d)))
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    (formPermProd L).cycleType = (L.map List.length : Multiset ℕ) := by
  induction L with
  | nil => simp [formPermProd]
  | cons l ls ih =>
    rw [List.pairwise_cons] at hdisj
    have hl_nd : l.Nodup := hnodup l (by simp)
    have hl_len : 2 ≤ l.length := hlen l (by simp)
    have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (formPermProd ls) := by
      intro x
      by_cases hx : x ∈ l
      · right; by_contra hne
        rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩
        exact hdisj.1 l' hl' x hx hxl'
      · left; exact List.formPerm_apply_of_notMem hx
    have hcyc : l.formPerm.cycleType = {l.length} := by
      have hc := (List.isCycle_formPerm hl_nd hl_len).cycleType
      have hcard : l.formPerm.support.card = l.length := by
        rw [List.support_formPerm_of_nodup l hl_nd
          (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
        exact List.toFinset_card_of_nodup hl_nd
      rw [hc, hcard]
    have hih := ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
    simp only [formPermProd, hdisj_perm.cycleType_mul, hcyc, hih, List.map_cons,
      Multiset.singleton_add]
    rfl

private def applyPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Perm (Fin d)
  | [] => 1
  | false :: ps => y * applyPath y z ps
  | true :: ps => z * applyPath y z ps

private def evalPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => y (evalPath y z ps v)
  | true :: ps, v => z (evalPath y z ps v)

private lemma applyPath_eq_evalPath {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) (v : Fin d) :
    applyPath y z ps v = evalPath y z ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [applyPath, evalPath, ih]

private lemma applyPath_mem {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
    applyPath y z ps ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
  induction ps with
  | nil => exact Subgroup.one_mem _
  | cons b ps ih =>
    cases b
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih

private def evalPathFun {d : ℕ} (fy fz : Fin d → Fin d) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => fy (evalPathFun fy fz ps v)
  | true :: ps, v => fz (evalPathFun fy fz ps v)

private lemma evalPath_eq_evalPathFun {d : ℕ} (y z : Perm (Fin d)) (fy fz : Fin d → Fin d)
    (hy : ∀ v, y v = fy v) (hz : ∀ v, z v = fz v) (ps : List Bool) (v : Fin d) :
    evalPath y z ps v = evalPathFun fy fz ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [evalPath, evalPathFun, hy, hz, ih]

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma multiset_gcd_eq_one_of_mem_two_odd {m : Multiset ℕ}
    (h2 : 2 ∈ m) {u : ℕ} (hu : u ∈ m) (hodd : Odd u) : m.gcd = 1 := by
  have hd2 : m.gcd ∣ 2 := Multiset.gcd_dvd h2
  have hdu : m.gcd ∣ u := Multiset.gcd_dvd hu
  have hle2 : m.gcd ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hne0 : m.gcd ≠ 0 := by
    intro h0; rw [h0] at hd2; exact absurd (zero_dvd_iff.mp hd2) (by decide)
  have hne2 : m.gcd ≠ 2 := by
    intro h2eq; rw [h2eq] at hdu
    rcases hodd with ⟨t, rfl⟩
    rcases hdu with ⟨r, hr⟩
    omega
  omega

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

private lemma fullCycleType_of_formPermProd {d : ℕ} (p : Perm (Fin d))
    (L : List (List (Fin d))) (hp : p = formPermProd L)
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    fullCycleType p = (L.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (L.map List.length).sum) 1 := by
  subst hp
  simp only [fullCycleType, cycleType_formPermProd L hnodup hlen hdisj, Multiset.sum_coe]

private def HasFaceB1 (d q p s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = q ::ₘ p ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = 1 ∧ oL x (y u) = p

private lemma HasFaceB1.toRealizable {d q p s : ℕ} {b c : Multiset ℕ}
    (h : HasFaceB1 d q p s b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩; exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩

private lemma glue_face_to_realizable {d₁ d₂ q₁ p₁ s₁ w₂ k₂ : ℕ}
    {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
    (hk₂ : b₂_rem.card + 1 + c₂.card - 1 = k₂)
    (h1 : HasFaceB1 d₁ q₁ p₁ s₁ (1 ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTree d₂ (w₂ ::ₘ b₂_rem) c₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = q₁ ::ₘ (p₁ + k₂) ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1 ∧
      fullCycleType y = (w₂ + 1) ::ₘ (b₁_rem + b₂_rem) ∧
      fullCycleType z = c₁ + c₂ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  have hk2_eq : (w₂ ::ₘ b₂_rem).card + c₂.card - 1 = k₂ := by simpa using hk₂
  rw [hk2_eq] at hgoL₂ hfx₂; have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw2_mem with ⟨v₂0, hv₂0⟩; rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
  have hyv₂ : oL y₂ v₂ = w₂ := by rw [← oL_of_sameCycle hyv₂_sc, hv₂0]
  have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_of_sameCycle hxv₂_sc, hgoL₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v₂
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ v₂)
  have hfy' : fullCycleType y' = (w₂ + 1) ::ₘ (b₁_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y; rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv₂] at h
    have h2 : fullCycleType y' + ({1} + {w₂}) =
        ((w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
      calc fullCycleType y' + ({1} + {w₂})
          = fullCycleType y' + {1, w₂} := by rfl
        _ = (1 ::ₘ b₁_rem) + (w₂ ::ₘ b₂_rem) + {1 + w₂} := h
        _ = ((w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
          rw [show 1 + w₂ = w₂ + 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = c₁ + c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
  have hfx' : fullCycleType x' = q₁ ::ₘ (p₁ + k₂) ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x; rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv₂] at h
    have h2 : fullCycleType x' + ({p₁} + {k₂}) =
        (q₁ ::ₘ (p₁ + k₂) ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1) + ({p₁} + {k₂}) := by
      calc fullCycleType x' + ({p₁} + {k₂})
          = fullCycleType x' + {p₁, k₂} := by rfl
        _ = (q₁ ::ₘ p₁ ::ₘ Multiset.replicate s₁ 1) +
            (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {p₁ + k₂} := h
        _ = (q₁ ::ₘ (p₁ + k₂) ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1) + ({p₁} + {k₂}) := by
          rw [Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

private lemma mkBaseOrbit {d : ℕ} (x : Perm (Fin d)) (fx : Fin d → Fin d)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (u : Fin d) (r : ℕ) (hr : 0 < r)
    (hcyc : (fx^[r]) u = u)
    (hmin : ∀ k : Fin r, 0 < k.val → (fx^[k.val]) u ≠ u) :
    oL x u = r ∧ orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
  have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
  have hcyc' : (x^[r]) u = u := by rw [hfx_iter]; exact hcyc
  have hmin' : ∀ k : Fin r, 0 < k.val → (x^[k.val]) u ≠ u := fun k hk => by rw [hfx_iter]; exact hmin k hk
  have hinj : Function.Injective (fun k : Fin r => (x^[k.val]) u) := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : (x^[b.val - a.val]) ((x^[a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab.symm
      have h2 : (x^[a.val]) ((x^[b.val - a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨b.val - a.val, by omega⟩ (show 0 < b.val - a.val by omega)
        ((x.bijective.iterate a.val).1 h2)
    · have h1 : (x^[a.val - b.val]) ((x^[b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab
      have h2 : (x^[b.val]) ((x^[a.val - b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨a.val - b.val, by omega⟩ (show 0 < a.val - b.val by omega)
        ((x.bijective.iterate b.val).1 h2)
  have horb : orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
    ext v; simp only [mem_orbSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq; refine ⟨⟨n % r, Nat.mod_lt n hr⟩, ?_⟩
      have hper : ∀ m : ℕ, (x ^ (r * m)) u = u := by
        have hrpow : (x ^ r) u = u := by rw [Equiv.Perm.coe_pow]; exact hcyc'
        intro m; induction m with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hrpow, ih]
      have hdiv : n = n % r + r * (n / r) := (Nat.mod_add_div n r).symm
      conv_rhs => rw [hdiv, pow_add, Perm.mul_apply, hper]
      rw [Equiv.Perm.coe_pow]
    · rintro ⟨k, rfl⟩
      exact ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  exact ⟨by rw [oL, horb, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], horb⟩

private lemma mkBaseTrans {d : ℕ} (hd : 0 < d) (x y z : Perm (Fin d))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
    (hfy_val : ∀ v : Fin d, y v = fy v)
    (hfz_val : ∀ v : Fin d, z v = fz v)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, hd⟩ = v) :
    x * y * z = 1 ∧ Transitive x y z := by
  have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => by
    change y (z (x v)) = v
    rw [hfx_val, hfz_val, hfy_val]; exact hx_eq v
  have hxyz : x * y * z = 1 := by
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx; rw [hx_inv, mul_assoc, inv_mul_cancel]
  refine ⟨hxyz, ?_⟩; rw [transitive_iff_yz hxyz]
  let u₀ : Fin d := ⟨0, hd⟩
  intro i j
  have hgi : applyPath y z (paths i) u₀ = i := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths i
  have hgj : applyPath y z (paths j) u₀ = j := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths j
  refine ⟨applyPath y z (paths j) * (applyPath y z (paths i))⁻¹,
    Subgroup.mul_mem _ (applyPath_mem y z (paths j))
      (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
  change applyPath y z (paths j) ((applyPath y z (paths i))⁻¹ i) = j
  have hinv : (applyPath y z (paths i))⁻¹ i = u₀ :=
    ((applyPath y z (paths i)).symm_apply_eq).mpr hgi.symm
  rw [hinv, hgj]

/-- A transitive genus-0 map with two disjoint `z`-2-cycle self-edges `(u₁, z u₁)` on the
    `p`-face and `(u₂, z u₂)` on the `q`-face, supporting independent `+5` face extensions. -/
private def HasTwoSelfEdges (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u₁ u₂ : Fin d,
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    x * y * z = 1 ∧ Transitive x y z ∧
    z u₁ ≠ u₁ ∧ z (z u₁) = u₁ ∧ x.SameCycle u₁ (z u₁) ∧ oL x u₁ = p ∧
    z u₂ ≠ u₂ ∧ z (z u₂) = u₂ ∧ x.SameCycle u₂ (z u₂) ∧ oL x u₂ = q ∧
    ¬ x.SameCycle u₁ u₂

private lemma HasTwoSelfEdges.swap_pq {d p q s : ℕ} {b c : Multiset ℕ}
    (h : HasTwoSelfEdges d p q s b c) : HasTwoSelfEdges d q p s b c := by
  rcases h with ⟨x, y, z, u₁, u₂, hx, hy, hz, hxyz, htr, h1, h2, h3, h4, h5, h6, h7, h8, hdisj⟩
  refine ⟨x, y, z, u₂, u₁, ?_, hy, hz, hxyz, htr, h5, h6, h7, h8, h1, h2, h3, h4, fun hs => hdisj hs.symm⟩
  rw [hx, Multiset.cons_swap]

private lemma HasTwoSelfEdges.cast {d d' p q s : ℕ} {b c : Multiset ℕ}
    (hd : d = d') (h : HasTwoSelfEdges d p q s b c) : HasTwoSelfEdges d' p q s b c := by
  subst hd; exact h

private lemma HasTwoSelfEdges.toRealizable {d p q s : ℕ} {b c : Multiset ℕ}
    (h : HasTwoSelfEdges d p q s b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, hx, hy, hz, hxyz, htr, _⟩
  exact ⟨x, y, z, hx, hy, hz, hxyz, htr⟩

/-- 6-dart gadget permutations on `Fin 6` for `splice_bridge_6`. -/
private def spliceY6 : Perm (Fin 6) := formPermProd [[0, 1, 2], [3, 4, 5]]

private def spliceZ6 : Perm (Fin 6) := formPermProd [[0, 2], [1, 3], [4, 5]]

private lemma spliceY6_fullCycleType : fullCycleType spliceY6 = {3, 3} := by
  have h := fullCycleType_of_formPermProd spliceY6 [[0, 1, 2], [3, 4, 5]] rfl
    (by decide) (by decide) (by decide)
  exact h

private lemma spliceZ6_fullCycleType : fullCycleType spliceZ6 = {2, 2, 2} := by
  have h := fullCycleType_of_formPermProd spliceZ6 [[0, 2], [1, 3], [4, 5]] rfl
    (by decide) (by decide) (by decide)
  exact h

private lemma spliceYZ6_eq :
    spliceY6 * spliceZ6 = formPermProd [[1, 4, 3, 2]] := by
  ext i; fin_cases i <;> decide

private lemma spliceYZ6_fullCycleType :
    fullCycleType (spliceY6 * spliceZ6) = {4, 1, 1} := by
  have h := fullCycleType_of_formPermProd (spliceY6 * spliceZ6) [[1, 4, 3, 2]] spliceYZ6_eq
    (by decide) (by decide) (by decide)
  exact h

private lemma spliceYZ6_oL_0 : oL (spliceY6 * spliceZ6) 0 = 1 :=
  (oL_eq_one_iff _ _).mpr (by decide)

private lemma spliceYZ6_oL_1 : oL (spliceY6 * spliceZ6) 1 = 4 := by
  have hne : (spliceY6 * spliceZ6) (1 : Fin 6) ≠ 1 := by decide
  have hmem_ct : oL (spliceY6 * spliceZ6) 1 ∈ fullCycleType (spliceY6 * spliceZ6) :=
    oL_mem_fullCycleType _ _
  rw [spliceYZ6_fullCycleType] at hmem_ct
  have hne1 : oL (spliceY6 * spliceZ6) 1 ≠ 1 := fun h => hne ((oL_eq_one_iff _ _).mp h)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem_ct
  omega

private lemma spliceYZ6_not_sameCycle_01 : ¬ (spliceY6 * spliceZ6).SameCycle 0 1 := by
  intro h
  have := oL_of_sameCycle h
  rw [spliceYZ6_oL_0, spliceYZ6_oL_1] at this
  omega

/-- Splice a 6-dart gadget onto the `z`-self-edge `(u₁, z u₁)` of the `p`-face, increasing `p`
    by `+5`, `s` by `+1`, `b` by `+(3, 3)`, and `c` by `+(2, 2, 2)`, while preserving both
    self-edges. -/
private lemma splice_bridge_6 {d p q s : ℕ} {b c : Multiset ℕ}
    (h : HasTwoSelfEdges d p q s b c) :
    HasTwoSelfEdges (d + 6) (p + 5) q (s + 1) (3 ::ₘ 3 ::ₘ b) (2 ::ₘ 2 ::ₘ 2 ::ₘ c) := by
  rcases h with ⟨x, y, z, u₁, u₂, hx, hy, hz, hxyz, htr,
    hzu1_ne, hzu1_inv, hsc1, hoL1, hzu2_ne, hzu2_inv, hsc2, hoL2, hdisj⟩
  set v₁ := z u₁
  set v₂ := z u₂
  let iL : Fin d → Fin (d + 6) := fun i => finSumFinEquiv (Sum.inl i)
  let iR : Fin 6 → Fin (d + 6) := fun j => finSumFinEquiv (Sum.inr j)
  have hiL_inj : Function.Injective iL := finSumFinEquiv.injective.comp Sum.inl_injective
  have hiR_inj : Function.Injective iR := finSumFinEquiv.injective.comp Sum.inr_injective
  have hiL_ne_iR : ∀ (a : Fin d) (j : Fin 6), iL a ≠ iR j := fun a j h =>
    Sum.inl_ne_inr (finSumFinEquiv.injective h)
  let τ : Perm (Fin (d + 6)) := swap (iL v₁) (iR 0)
  let y' : Perm (Fin (d + 6)) := permSum y spliceY6
  let z0 : Perm (Fin (d + 6)) := permSum z spliceZ6
  let z' : Perm (Fin (d + 6)) := τ * z0 * τ
  let w' : Perm (Fin (d + 6)) := y' * z'
  let x' : Perm (Fin (d + 6)) := w'⁻¹
  have hxyz' : x' * y' * z' = 1 := by
    show w'⁻¹ * y' * z' = 1
    rw [mul_assoc]; exact inv_mul_cancel w'
  have hw_eq_xinv : y * z = x⁻¹ := by
    have h1 : x * (y * z) = 1 := by rwa [← mul_assoc]
    exact eq_inv_of_mul_eq_one_right h1
  have hτ_inv : τ⁻¹ = τ := swap_inv _ _
  have hy'_ct : fullCycleType y' = 3 ::ₘ 3 ::ₘ b := by
    show fullCycleType (permSum y spliceY6) = _
    rw [permSum_fullCycleType, hy, spliceY6_fullCycleType]
    simp only [Multiset.insert_eq_cons, Multiset.add_cons, multiset_add_singleton]
  have hz'_ct : fullCycleType z' = 2 ::ₘ 2 ::ₘ 2 ::ₘ c := by
    have hc : fullCycleType z' = fullCycleType z0 := by
      show fullCycleType (τ * z0 * τ) = _
      conv_lhs => rw [← hτ_inv]
      exact fullCycleType_conj z0 τ
    rw [hc]
    show fullCycleType (permSum z spliceZ6) = _
    rw [permSum_fullCycleType, hz, spliceZ6_fullCycleType]
    simp only [Multiset.insert_eq_cons, Multiset.add_cons, multiset_add_singleton]
  -- Algebraic factorization of `w' = y' * z'`:
  -- `w' = swap (iL (y v₁)) (iR 1) * permSum (y * z) (spliceY6 * spliceZ6) * swap (iL v₁) (iR 0)`
  have hy'_v1 : y' (iL v₁) = iL (y v₁) := permSum_inl y spliceY6 v₁
  have hy'_r0 : y' (iR 0) = iR 1 := by
    show permSum y spliceY6 (finSumFinEquiv (Sum.inr 0)) = finSumFinEquiv (Sum.inr 1)
    rw [permSum_inr]; rfl
  let σ1 : Perm (Fin (d + 6)) := swap (iL (y v₁)) (iR 1)
  let w0 : Perm (Fin (d + 6)) := permSum (y * z) (spliceY6 * spliceZ6)
  have hw'_eq : w' = σ1 * (w0 * τ) := by
    have hconj : y' * τ = σ1 * y' := by
      ext a
      simp only [Perm.mul_apply, τ, σ1]
      by_cases h1 : a = iL v₁
      · subst h1; simp [hy'_v1, hy'_r0]
      · by_cases h2 : a = iR 0
        · subst h2; simp [hy'_v1, hy'_r0]
        · rw [swap_apply_of_ne_of_ne h1 h2]
          have h1' : y' a ≠ iL (y v₁) := fun h => h1 (y'.injective (h.trans hy'_v1.symm))
          have h2' : y' a ≠ iR 1 := fun h => h2 (y'.injective (h.trans hy'_r0.symm))
          rw [swap_apply_of_ne_of_ne h1' h2']
    calc w' = y' * (τ * z0 * τ) := rfl
      _ = (y' * τ) * z0 * τ := by group
      _ = (σ1 * y') * z0 * τ := by rw [hconj]
      _ = σ1 * ((y' * z0) * τ) := by group
      _ = σ1 * (w0 * τ) := by rw [show y' * z0 = w0 from (permSum_mul y z spliceY6 spliceZ6).symm]
  -- Step 1: `w1 = w0 * τ` merges `iL v₁` (len `p`) with `iR 0` (len `1`) into len `p + 1`
  let w1 : Perm (Fin (d + 6)) := w0 * τ
  have hnot0 : ¬ w0.SameCycle (iL v₁) (iR 0) := permSum_not_sameCycle_lr _ _ v₁ 0
  have hoL_w0_v1 : oL w0 (iL v₁) = p := by
    rw [permSum_oL_inl, hw_eq_xinv, oL_inv, ← oL_of_sameCycle hsc1, hoL1]
  have hoL_w0_r0 : oL w0 (iR 0) = 1 := by
    rw [permSum_oL_inr]; exact spliceYZ6_oL_0
  have hw1_ct : fullCycleType w1 + {p, 1} = fullCycleType w0 + {p + 1} := by
    have h := fullCycleType_mul_swap w0 hnot0
    rwa [hoL_w0_v1, hoL_w0_r0] at h
  -- Step 2: `w' = σ1 * w1` merges `iL (y v₁)` (in same `w1`-cycle as `iL v₁`, len `p + 1`)
  -- with `iR 1` (len `4`) into len `p + 5`.
  have hsc_w0_yv1 : w0.SameCycle (iL v₁) (iL (y v₁)) := by
    rw [permSum_sameCycle_inl]
    have h1 : (y * z).SameCycle u₁ v₁ := by
      rw [hw_eq_xinv, sameCycle_inv_iff]; exact hsc1
    have h2 : (y * z).SameCycle u₁ (y v₁) :=
      sameCycle_of_nat_pow (k := 1) (by simp [v₁])
    exact h1.symm.trans h2
  have hsc_w1_yv1 : w1.SameCycle (iL v₁) (iL (y v₁)) :=
    (sameCycle_mul_swap w0 hnot0 (iL (y v₁))).mpr (Or.inl hsc_w0_yv1)
  have hnot_w0_r1_v1 : ¬ w0.SameCycle (iL v₁) (iR 1) := permSum_not_sameCycle_lr _ _ v₁ 1
  have hnot_w0_r1_r0 : ¬ w0.SameCycle (iR 0) (iR 1) := by
    rw [permSum_sameCycle_inr]; exact spliceYZ6_not_sameCycle_01
  have hnot1 : ¬ w1.SameCycle (iL (y v₁)) (iR 1) := by
    intro hsc
    have hsc' : w1.SameCycle (iL v₁) (iR 1) := hsc_w1_yv1.trans hsc
    rcases (sameCycle_mul_swap w0 hnot0 (iR 1)).mp hsc' with h | h
    · exact hnot_w0_r1_v1 h
    · exact hnot_w0_r1_r0 h
  have hoL_w1_yv1 : oL w1 (iL (y v₁)) = p + 1 := by
    rw [← oL_of_sameCycle hsc_w1_yv1, oL_mul_swap_left w0 hnot0, hoL_w0_v1, hoL_w0_r0]
  have hoL_w1_r1 : oL w1 (iR 1) = 4 := by
    rw [oL_mul_swap_other w0 hnot_w0_r1_v1 hnot_w0_r1_r0, permSum_oL_inr]
    exact spliceYZ6_oL_1
  have hw'_ct_step : fullCycleType w' + {p + 1, 4} = fullCycleType w1 + {p + 5} := by
    rw [hw'_eq]
    have h := fullCycleType_swap_mul w1 hnot1
    rwa [hoL_w1_yv1, hoL_w1_r1] at h
  have hw0_ct : fullCycleType w0 = (p ::ₘ q ::ₘ Multiset.replicate s 1) + {4, 1, 1} := by
    show fullCycleType (permSum (y * z) (spliceY6 * spliceZ6)) = _
    rw [permSum_fullCycleType, hw_eq_xinv, fullCycleType_inv, hx, spliceYZ6_fullCycleType]
  have hx'_ct : fullCycleType x' = (p + 5) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1 := by
    show fullCycleType w'⁻¹ = _
    rw [fullCycleType_inv]
    have hsum1 : fullCycleType w' + {p + 1, 4} + {p, 1} =
        fullCycleType w0 + {p + 1} + {p + 5} := by
      calc fullCycleType w' + {p + 1, 4} + {p, 1}
          = fullCycleType w1 + {p + 5} + {p, 1} := by rw [hw'_ct_step]
        _ = (fullCycleType w1 + {p, 1}) + {p + 5} := by abel
        _ = fullCycleType w0 + {p + 1} + {p + 5} := by rw [hw1_ct]
    rw [hw0_ct] at hsum1
    have hcancel : fullCycleType w' + ({p + 1, 4, p, 1} : Multiset ℕ) =
        ((p + 5) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1) + ({p + 1, 4, p, 1} : Multiset ℕ) := by
      calc fullCycleType w' + ({p + 1, 4, p, 1} : Multiset ℕ)
          = fullCycleType w' + {p + 1, 4} + {p, 1} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
        _ = (p ::ₘ q ::ₘ Multiset.replicate s 1) + {4, 1, 1} + {p + 1} + {p + 5} := hsum1
        _ = ((p + 5) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1) + ({p + 1, 4, p, 1} : Multiset ℕ) := by
              rw [Multiset.replicate_succ]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  -- Check `z'` on `iL u₁` and `iL u₂`:
  have hne_u1_v1 : iL u₁ ≠ iL v₁ := fun h => hzu1_ne (hiL_inj h).symm
  have hne_u2_u1 : u₂ ≠ u₁ := fun h => hdisj (h ▸ Perm.SameCycle.refl x u₁)
  have hne_u2_v1 : u₂ ≠ v₁ := fun h => hdisj (h ▸ hsc1)
  have hne_v2_u1 : v₂ ≠ u₁ := fun h => hdisj (h ▸ hsc2.symm)
  have hne_v2_v1 : v₂ ≠ v₁ := fun h => hdisj (hsc1.trans (h ▸ hsc2.symm))
  have hz'_u1 : z' (iL u₁) = iR 0 := by
    show τ (z0 (τ (iL u₁))) = iR 0
    have hτ1 : τ (iL u₁) = iL u₁ := swap_apply_of_ne_of_ne hne_u1_v1 (hiL_ne_iR u₁ 0)
    rw [hτ1, show z0 (iL u₁) = iL v₁ from permSum_inl z spliceZ6 u₁]
    exact swap_apply_left _ _
  have hz'_r0 : z' (iR 0) = iL u₁ := by
    show τ (z0 (τ (iR 0))) = iL u₁
    rw [swap_apply_right, show z0 (iL v₁) = iL u₁ from by
      rw [permSum_inl]; exact congrArg iL hzu1_inv]
    exact swap_apply_of_ne_of_ne hne_u1_v1 (hiL_ne_iR u₁ 0)
  have hz'_u2 : z' (iL u₂) = iL v₂ := by
    show τ (z0 (τ (iL u₂))) = iL v₂
    have hτ1 : τ (iL u₂) = iL u₂ := swap_apply_of_ne_of_ne (fun h => hne_u2_v1 (hiL_inj h)) (hiL_ne_iR u₂ 0)
    rw [hτ1, show z0 (iL u₂) = iL v₂ from permSum_inl z spliceZ6 u₂]
    exact swap_apply_of_ne_of_ne (fun h => hne_v2_v1 (hiL_inj h)) (hiL_ne_iR v₂ 0)
  have hz'_v2 : z' (iL v₂) = iL u₂ := by
    show τ (z0 (τ (iL v₂))) = iL u₂
    have hτ1 : τ (iL v₂) = iL v₂ := swap_apply_of_ne_of_ne (fun h => hne_v2_v1 (hiL_inj h)) (hiL_ne_iR v₂ 0)
    rw [hτ1, show z0 (iL v₂) = iL u₂ from by
      rw [permSum_inl]; exact congrArg iL hzu2_inv]
    exact swap_apply_of_ne_of_ne (fun h => hne_u2_v1 (hiL_inj h)) (hiL_ne_iR u₂ 0)
  -- Orbits of `x'` (= `w'⁻¹`) on `iL u₁`, `iR 0`, `iL u₂`, `iL v₂`:
  have hsc_w0_u1_v1 : w0.SameCycle (iL v₁) (iL u₁) := by
    rw [permSum_sameCycle_inl, hw_eq_xinv, sameCycle_inv_iff]; exact hsc1.symm
  have hsc_w1_u1_yv1 : w1.SameCycle (iL (y v₁)) (iL u₁) :=
    hsc_w1_yv1.symm.trans ((sameCycle_mul_swap w0 hnot0 (iL u₁)).mpr (Or.inl hsc_w0_u1_v1))
  have hsc_w1_r0_yv1 : w1.SameCycle (iL (y v₁)) (iR 0) :=
    hsc_w1_yv1.symm.trans ((sameCycle_mul_swap w0 hnot0 (iR 0)).mpr (Or.inr (Perm.SameCycle.refl _ _)))
  have hsc_w'_u1 : w'.SameCycle (iL (y v₁)) (iL u₁) := by
    rw [hw'_eq]; exact (sameCycle_swap_mul w1 hnot1 (iL u₁)).mpr (Or.inl hsc_w1_u1_yv1)
  have hsc_w'_r0 : w'.SameCycle (iL (y v₁)) (iR 0) := by
    rw [hw'_eq]; exact (sameCycle_swap_mul w1 hnot1 (iR 0)).mpr (Or.inl hsc_w1_r0_yv1)
  have hoL_w'_yv1 : oL w' (iL (y v₁)) = p + 5 := by
    rw [hw'_eq, oL_swap_mul_left w1 hnot1, hoL_w1_yv1, hoL_w1_r1]
  have hsc_x'_1 : x'.SameCycle (iL u₁) (z' (iL u₁)) := by
    rw [hz'_u1]; show w'⁻¹.SameCycle _ _; rw [sameCycle_inv_iff]
    exact hsc_w'_u1.symm.trans hsc_w'_r0
  have hoL_x'_1 : oL x' (iL u₁) = p + 5 := by
    show oL w'⁻¹ (iL u₁) = p + 5
    rw [oL_inv, ← oL_of_sameCycle hsc_w'_u1, hoL_w'_yv1]
  -- Untouched cycle of `iL u₂`:
  have hnot_w0_u2_v1 : ¬ w0.SameCycle (iL v₁) (iL u₂) := by
    rw [permSum_sameCycle_inl, hw_eq_xinv, sameCycle_inv_iff]
    exact fun h => hdisj (hsc1.trans h)
  have hnot_w0_u2_r0 : ¬ w0.SameCycle (iR 0) (iL u₂) := fun h => permSum_not_sameCycle_lr _ _ u₂ 0 h.symm
  have hnot_w1_u2_yv1 : ¬ w1.SameCycle (iL (y v₁)) (iL u₂) := by
    intro h
    have h' := hsc_w1_yv1.trans h
    rcases (sameCycle_mul_swap w0 hnot0 (iL u₂)).mp h' with hc | hc
    · exact hnot_w0_u2_v1 hc
    · exact hnot_w0_u2_r0 hc
  have hnot_w1_u2_r1 : ¬ w1.SameCycle (iR 1) (iL u₂) := by
    intro h
    have heq := (sameCycle_mul_swap_other w0 hnot_w0_r1_v1 hnot_w0_r1_r0 (y := iL u₂)).mp h
    exact permSum_not_sameCycle_lr _ _ u₂ 1 heq.symm
  have hsc_x'_2 : x'.SameCycle (iL u₂) (z' (iL u₂)) := by
    rw [hz'_u2]; show w'⁻¹.SameCycle _ _; rw [sameCycle_inv_iff, hw'_eq]
    rw [sameCycle_swap_mul_other w1 hnot_w1_u2_yv1 hnot_w1_u2_r1]
    rw [sameCycle_mul_swap_other w0 hnot_w0_u2_v1 hnot_w0_u2_r0]
    rw [permSum_sameCycle_inl, hw_eq_xinv, sameCycle_inv_iff]; exact hsc2
  have hoL_x'_2 : oL x' (iL u₂) = q := by
    show oL w'⁻¹ (iL u₂) = q
    rw [oL_inv, hw'_eq, oL_swap_mul_other w1 hnot_w1_u2_yv1 hnot_w1_u2_r1,
      oL_mul_swap_other w0 hnot_w0_u2_v1 hnot_w0_u2_r0, permSum_oL_inl,
      hw_eq_xinv, oL_inv, hoL2]
  have hdisj' : ¬ x'.SameCycle (iL u₁) (iL u₂) := by
    intro h
    have h' : w'.SameCycle (iL (y v₁)) (iL u₂) := hsc_w'_u1.trans ((sameCycle_inv_iff w' _ _).mp h)
    rw [hw'_eq] at h'
    rcases (sameCycle_swap_mul w1 hnot1 (iL u₂)).mp h' with hc | hc
    · exact hnot_w1_u2_yv1 hc
    · exact hnot_w1_u2_r1 hc
  -- Transitivity of `(x', y', z')` via `{y', z'}`:
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 6))))
    have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
    -- Step A: every `iR j` is reachable from `iL u₁` in `G`
    have hstep_r : ∀ j : Fin 6, ∃ g ∈ G, g (iL u₁) = iR j := by
      have hr0 : ∃ g ∈ G, g (iL u₁) = iR 0 := ⟨z', hz'_mem, hz'_u1⟩
      have hr1 : ∃ g ∈ G, g (iL u₁) = iR 1 :=
        ⟨y' * z', G.mul_mem hy'_mem hz'_mem, by simp [hz'_u1, hy'_r0]⟩
      have hr2 : ∃ g ∈ G, g (iL u₁) = iR 2 := by
        refine ⟨y' * (y' * z'), G.mul_mem hy'_mem (G.mul_mem hy'_mem hz'_mem), ?_⟩
        simp only [Perm.mul_apply, hz'_u1, hy'_r0]
        show permSum y spliceY6 (finSumFinEquiv (Sum.inr 1)) = finSumFinEquiv (Sum.inr 2)
        rw [permSum_inr]; rfl
      have hz'_r1 : z' (iR 1) = iR 3 := by
        show τ (z0 (τ (iR 1))) = iR 3
        have h1 : τ (iR 1) = iR 1 := swap_apply_of_ne_of_ne (hiL_ne_iR v₁ 1).symm
          (fun h => absurd (hiR_inj h) (by decide))
        rw [h1]
        have h2 : z0 (iR 1) = iR 3 := by
          show permSum z spliceZ6 (finSumFinEquiv (Sum.inr 1)) = finSumFinEquiv (Sum.inr 3)
          rw [permSum_inr]; rfl
        rw [h2]
        exact swap_apply_of_ne_of_ne (hiL_ne_iR v₁ 3).symm
          (fun h => absurd (hiR_inj h) (by decide))
      have hr3 : ∃ g ∈ G, g (iL u₁) = iR 3 := by
        rcases hr1 with ⟨g1, hg1, h1⟩
        exact ⟨z' * g1, G.mul_mem hz'_mem hg1, by simp [h1, hz'_r1]⟩
      have hr4 : ∃ g ∈ G, g (iL u₁) = iR 4 := by
        rcases hr3 with ⟨g3, hg3, h3⟩
        refine ⟨y' * g3, G.mul_mem hy'_mem hg3, ?_⟩
        simp only [Perm.mul_apply, h3]
        show permSum y spliceY6 (finSumFinEquiv (Sum.inr 3)) = finSumFinEquiv (Sum.inr 4)
        rw [permSum_inr]; rfl
      have hr5 : ∃ g ∈ G, g (iL u₁) = iR 5 := by
        rcases hr4 with ⟨g4, hg4, h4⟩
        refine ⟨y' * g4, G.mul_mem hy'_mem hg4, ?_⟩
        simp only [Perm.mul_apply, h4]
        show permSum y spliceY6 (finSumFinEquiv (Sum.inr 4)) = finSumFinEquiv (Sum.inr 5)
        rw [permSum_inr]; rfl
      intro j; fin_cases j
      · exact hr0
      · exact hr1
      · exact hr2
      · exact hr3
      · exact hr4
      · exact hr5
    -- Step B: for every `a : Fin d`, `iL a` is reachable from `iL u₁` in `G`
    have hz'_r2 : z' (iR 2) = iL v₁ := by
      show τ (z0 (τ (iR 2))) = iL v₁
      have h1 : τ (iR 2) = iR 2 := swap_apply_of_ne_of_ne (hiL_ne_iR v₁ 2).symm
        (fun h => absurd (hiR_inj h) (by decide))
      rw [h1]
      have h2 : z0 (iR 2) = iR 0 := by
        show permSum z spliceZ6 (finSumFinEquiv (Sum.inr 2)) = finSumFinEquiv (Sum.inr 0)
        rw [permSum_inr]; rfl
      rw [h2]; exact swap_apply_right _ _
    have hu1_to_v1 : ∃ g ∈ G, g (iL u₁) = iL v₁ := by
      rcases hstep_r 2 with ⟨g2, hg2, h2⟩
      exact ⟨z' * g2, G.mul_mem hz'_mem hg2, by simp [h2, hz'_r2]⟩
    have hstep_l : ∀ a : Fin d, ∃ g ∈ G, g (iL u₁) = iL a := by
      -- Induct on generating elements `y, z` of `Subgroup.closure {y, z}`
      have htr_yz := (transitive_iff_yz hxyz).mp htr
      intro a
      rcases htr_yz u₁ a with ⟨g0, hg0, hga⟩
      suffices hlift : ∀ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
          ∀ b : Fin d, ∃ h ∈ G, h (iL b) = iL (g b) by
        rcases hlift g0 hg0 u₁ with ⟨h, hh, hha⟩
        exact ⟨h, hh, by rw [hha, hga]⟩
      intro g hg
      refine Subgroup.closure_induction (p := fun g _ => ∀ b : Fin d, ∃ h ∈ G, h (iL b) = iL (g b))
        ?_ ?_ ?_ ?_ hg
      · intro gen hgen b
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with hgen | hgen
        · rw [hgen]; exact ⟨y', hy'_mem, permSum_inl y spliceY6 b⟩
        · rw [hgen]
          by_cases hbu : b = u₁
          · subst hbu; exact hu1_to_v1
          · by_cases hbv : b = v₁
            · subst hbv
              rcases hu1_to_v1 with ⟨g1, hg1, h1⟩
              refine ⟨g1⁻¹, G.inv_mem hg1, ?_⟩
              rw [← h1, perm_inv_apply]; exact congrArg iL hzu1_inv.symm
            · refine ⟨z', hz'_mem, ?_⟩
              show τ (z0 (τ (iL b))) = iL (z b)
              have h1 : τ (iL b) = iL b :=
                swap_apply_of_ne_of_ne (fun h => hbv (hiL_inj h)) (hiL_ne_iR b 0)
              rw [h1, show z0 (iL b) = iL (z b) from permSum_inl z spliceZ6 b]
              have hzb_ne : z b ≠ v₁ := fun h => hbu (z.injective h)
              exact swap_apply_of_ne_of_ne (fun h => hzb_ne (hiL_inj h)) (hiL_ne_iR (z b) 0)
      · intro b; exact ⟨1, G.one_mem, rfl⟩
      · intro g₁ g₂ _ _ ih₁ ih₂ b
        rcases ih₂ b with ⟨h₂, hh₂, h2⟩
        rcases ih₁ (g₂ b) with ⟨h₁, hh₁, h1⟩
        exact ⟨h₁ * h₂, G.mul_mem hh₁ hh₂, by simp [h2, h1]⟩
      · intro g₁ _ ih₁ b
        rcases ih₁ (g₁⁻¹ b) with ⟨h₁, hh₁, h1⟩
        refine ⟨h₁⁻¹, G.inv_mem hh₁, ?_⟩
        rw [perm_apply_inv] at h1
        rw [← h1, perm_inv_apply]
    -- Combine: every `a : Fin (d + 6)` is reachable from `iL u₁`, hence any `i, j` are connected.
    have hall : ∀ a : Fin (d + 6), ∃ g ∈ G, g (iL u₁) = a := by
      intro a
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
      cases s with
      | inl i => exact hstep_l i
      | inr j => exact hstep_r j
    intro i j
    rcases hall i with ⟨gi, hgi, hi⟩
    rcases hall j with ⟨gj, hgj, hj⟩
    refine ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), ?_⟩
    simp [← hi, hj]
  refine ⟨x', y', z', iL u₁, iL u₂, hx'_ct, hy'_ct, hz'_ct, hxyz', htr',
    ?_, ?_, hsc_x'_1, hoL_x'_1, ?_, ?_, hsc_x'_2, hoL_x'_2, hdisj'⟩
  · rw [hz'_u1]; exact (hiL_ne_iR u₁ 0).symm
  · rw [hz'_u1, hz'_r0]
  · rw [hz'_u2]; exact fun h => hzu2_ne (hiL_inj h)
  · rw [hz'_u2, hz'_v2]

/-- Base `d = 13` map for the `M13` family: `a = (5, 6, 1, 1)`, `b = (3^4, 1)`, `c = (3, 2^5)`,
    with self-edge `(10, 12)` on the `5`-face and self-edge `(1, 5)` on the `6`-face. -/
private def m13X : Perm (Fin 13) := formPermProd [[0, 7, 11, 12, 10], [1, 9, 8, 2, 5, 3]]

private def m13Y : Perm (Fin 13) := formPermProd [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]]

private def m13Z : Perm (Fin 13) := formPermProd [[0, 9], [1, 5], [2, 7], [3, 4], [6, 8, 11], [10, 12]]

private def m13X_fn : Fin 13 → Fin 13
  | 0 => 7 | 7 => 11 | 11 => 12 | 12 => 10 | 10 => 0
  | 1 => 9 | 9 => 8 | 8 => 2 | 2 => 5 | 5 => 3 | 3 => 1
  | 4 => 4 | 6 => 6

private def m13Y_fn : Fin 13 → Fin 13
  | 0 => 1 | 1 => 2 | 2 => 0
  | 3 => 4 | 4 => 5 | 5 => 3
  | 6 => 7 | 7 => 8 | 8 => 6
  | 9 => 10 | 10 => 11 | 11 => 9
  | 12 => 12

private def m13Z_fn : Fin 13 → Fin 13
  | 0 => 9 | 9 => 0
  | 1 => 5 | 5 => 1
  | 2 => 7 | 7 => 2
  | 3 => 4 | 4 => 3
  | 6 => 8 | 8 => 11 | 11 => 6
  | 10 => 12 | 12 => 10

private def m13Path : Fin 13 → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [false, false]
  | 3 => [false, true, false]
  | 4 => [false, false, true, false]
  | 5 => [true, false]
  | 6 => [true, false, false, true]
  | 7 => [true, false, false]
  | 8 => [false, true, false, false]
  | 9 => [true]
  | 10 => [false, true]
  | 11 => [false, false, true]
  | 12 => [true, false, true]

private lemma base_M13 :
    HasTwoSelfEdges 13 5 6 2 (1 ::ₘ Multiset.replicate 4 3) (3 ::ₘ Multiset.replicate 5 2) := by
  have hfx : ∀ v : Fin 13, m13X v = m13X_fn v := fun v => by fin_cases v <;> decide
  have hfy : ∀ v : Fin 13, m13Y v = m13Y_fn v := fun v => by fin_cases v <;> decide
  have hfz : ∀ v : Fin 13, m13Z v = m13Z_fn v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 13) m13X m13Y m13Z m13Y_fn m13Z_fn m13X_fn m13Path
    hfy hfz hfx (by decide) (by decide)
  have hx : fullCycleType m13X = 5 ::ₘ 6 ::ₘ Multiset.replicate 2 1 := by
    have h := fullCycleType_of_formPermProd m13X [[0, 7, 11, 12, 10], [1, 9, 8, 2, 5, 3]] rfl
      (by decide) (by decide) (by decide)
    exact h
  have hy : fullCycleType m13Y = 1 ::ₘ Multiset.replicate 4 3 := by
    have h := fullCycleType_of_formPermProd m13Y [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {1} = 1 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ {3}
    simp only [← Multiset.singleton_add]
    abel
  have hz : fullCycleType m13Z = 3 ::ₘ Multiset.replicate 5 2 := by
    have h := fullCycleType_of_formPermProd m13Z [[0, 9], [1, 5], [2, 7], [3, 4], [6, 8, 11], [10, 12]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ {2} = 3 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2}
    simp only [← Multiset.singleton_add]
    abel
  have hsc1 : m13X.SameCycle 10 (m13Z 10) := by
    refine sameCycle_of_nat_pow (k := 4) ?_
    simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, hfx, hfz]
    decide
  have hsc2 : m13X.SameCycle 1 (m13Z 1) := by
    refine sameCycle_of_nat_pow (k := 4) ?_
    simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, hfx, hfz]
    decide
  have hoL1 : oL m13X 10 = 5 :=
    (mkBaseOrbit m13X m13X_fn hfx 10 5 (by omega) (by decide) (by decide)).1
  have hoL2 : oL m13X 1 = 6 :=
    (mkBaseOrbit m13X m13X_fn hfx 1 6 (by omega) (by decide) (by decide)).1
  have hdisj : ¬ m13X.SameCycle 10 1 := by
    intro h; have := oL_of_sameCycle h; rw [hoL1, hoL2] at this; omega
  exact ⟨m13X, m13Y, m13Z, 10, 1, hx, hy, hz, hxyz, htr,
    by rw [hfz]; decide, by rw [hfz, hfz]; decide, hsc1, hoL1,
    by rw [hfz]; decide, by rw [hfz, hfz]; decide, hsc2, hoL2, hdisj⟩

private lemma hasTwoSelfEdges_M13_aux (ka kb : ℕ) :
    HasTwoSelfEdges (13 + 6 * ka + 6 * kb) (5 * (ka + 1)) (5 * (kb + 1) + 1) (ka + kb + 2)
      (1 ::ₘ Multiset.replicate (4 + 2 * ka + 2 * kb) 3)
      (3 ::ₘ Multiset.replicate (5 + 3 * ka + 3 * kb) 2) := by
  induction kb with
  | zero =>
    induction ka with
    | zero => simpa using base_M13
    | succ ka ih =>
      have h := (splice_bridge_6 ih).cast
        (by omega : 13 + 6 * ka + 6 * 0 + 6 = 13 + 6 * (ka + 1) + 6 * 0)
      convert h using 1
      · ring
      · rw [show 4 + 2 * (ka + 1) + 2 * 0 = (4 + 2 * ka + 2 * 0) + 1 + 1 from by omega,
          Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
      · rw [show 5 + 3 * (ka + 1) + 3 * 0 = (5 + 3 * ka + 3 * 0) + 1 + 1 + 1 from by omega,
          Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
  | succ kb ih =>
    have h := ((splice_bridge_6 ih.swap_pq).swap_pq).cast
      (by omega : 13 + 6 * ka + 6 * kb + 6 = 13 + 6 * ka + 6 * (kb + 1))
    convert h using 1
    · ring
    · omega
    · rw [show 4 + 2 * ka + 2 * (kb + 1) = (4 + 2 * ka + 2 * kb) + 1 + 1 from by omega,
        Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    · rw [show 5 + 3 * ka + 3 * (kb + 1) = (5 + 3 * ka + 3 * kb) + 1 + 1 + 1 from by omega,
        Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel

/-- Realizes the full 2-parameter `M13` family: `d = 6*(a+b) + 1`, `a = (5a, 5b+1, 1^{a+b})`,
    `b = (3^{2(a+b)}, 1)`, `c = (3, 2^{3(a+b)-1})` for all `a ≥ 1, b ≥ 1`. -/
private lemma realizable_M13_family {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ x y z : Perm (Fin (6 * (a + b) + 1)),
      fullCycleType x = (5 * a) ::ₘ (5 * b + 1) ::ₘ Multiset.replicate (a + b) 1 ∧
      fullCycleType y = 1 ::ₘ Multiset.replicate (2 * (a + b)) 3 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate (3 * (a + b) - 1) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h := realizable_cast (by omega : 13 + 6 * (a - 1) + 6 * (b - 1) = 6 * (a + b) + 1)
    (hasTwoSelfEdges_M13_aux (a - 1) (b - 1)).toRealizable
  rw [show 5 * (a - 1 + 1) = 5 * a from by omega,
      show 5 * (b - 1 + 1) + 1 = 5 * b + 1 from by omega,
      show a - 1 + (b - 1) + 2 = a + b from by omega,
      show 4 + 2 * (a - 1) + 2 * (b - 1) = 2 * (a + b) from by omega,
      show 5 + 3 * (a - 1) + 3 * (b - 1) = 3 * (a + b) - 1 from by omega] at h
  exact h

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/
private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

/-- 2-vertex edge gluing of two multi-trees with marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private lemma glue_2edge_multiTree {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
        ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
      ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h1 : (w₁ ::ₘ b₁').card + (v₁ ::ₘ c₁').card - 1 = b₁'.card + c₁'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h1, h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hmerge
    have hcancel : fullCycleType y' + (w₁ ::ₘ {w₂}) =
        ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
      calc fullCycleType y' + (w₁ ::ₘ {w₂})
          = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hmerge
    have hcancel : fullCycleType z' + (v₁ ::ₘ {v₂}) =
        ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
      calc fullCycleType z' + (v₁ ::ₘ {v₂})
          = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
        have hB := lift_opB hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

private def maxGapOk (G : ℕ) (L : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + G

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma sum_finset_take {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val]) = minSum L k := by
  classical
  induction L generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [minSum]
  | cons a t ih =>
    cases k with
    | zero => simp [minSum]
    | succ k' =>
      have hk' : k' ≤ t.length := by simpa using hk
      have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
          (t.take k').sum := by
        simpa [minSum] using ih hk'
      rw [minSum, List.take_succ_cons, List.sum_cons, ← hih]
      have h0 : (0 : Fin (a :: t).length) ∈
          Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1) := by simp
      rw [← Finset.add_sum_erase _ (fun i : Fin (a :: t).length => (a :: t)[i.val]) h0]
      congr 1
      let e : Fin t.length ↪ Fin (a :: t).length :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin t.length => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.sum_map]
      rfl

private lemma sum_finset_drop {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)).sum (fun i => L[i.val]) =
      maxSum L k := by
  classical
  have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val]) = L.sum := by
    have h1 := sum_finset_take (L := L) (k := L.length) le_rfl
    have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length) = Finset.univ := by
      ext i; simp
    rw [h2, minSum, List.take_length] at h1; exact h1
  have hsum := Finset.sum_union hdisj (f := fun i : Fin L.length => L[i.val])
  rw [hcomp, htot, sum_finset_take (by omega : L.length - k ≤ L.length)] at hsum
  have htd := congrArg List.sum (List.take_append_drop (L.length - k) L)
  rw [List.sum_append] at htd
  rw [minSum] at hsum; rw [maxSum]; omega

private lemma finset_card_take {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' ≤ n := by omega
      have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1) := by simp
      rw [← Finset.card_erase_add_one h0]
      let e : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin n => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.card_map, ih hk']

private lemma finset_card_drop {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)).card = k := by
  have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < n - k))
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [hcomp, Finset.card_univ, Fintype.card_fin, finset_card_take (by omega : n - k ≤ n)] at h
  omega

private lemma finset_exists_adj_step {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hcard : S.card = k)
    (hne : S ≠ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), i ∈ S ∧ ⟨i.val + 1, hi⟩ ∉ S := by
  by_contra hall
  push Not at hall
  have hup : ∀ i : Fin n, i ∈ S → ∀ j : Fin n, i.val ≤ j.val → j ∈ S := by
    intro i hi j hij
    obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      exact this ▸ hi
    | succ d ih =>
      have hlt : i.val + d < n := by omega
      have hprev : (⟨i.val + d, hlt⟩ : Fin n) ∈ S := ih ⟨i.val + d, hlt⟩ (Nat.le_add_right _ _) rfl
      have hnext := hall ⟨i.val + d, hlt⟩ (by dsimp; omega) hprev
      have : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
      exact this ▸ hnext
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hge : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) ⊆ S := by
      intro j hj; exact hup i hi j (Finset.mem_filter.mp hj).2
    have hc1 := Finset.card_le_card hge
    have hc2 : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
      have := finset_card_drop (n := n) (k := n - i.val) (by omega)
      have heq : n - (n - i.val) = i.val := by omega
      rwa [heq] at this
    rw [hc2, hcard] at hc1; omega
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [finset_card_drop hk, hcard]))

private lemma multiset_split_of_finset {L : List ℕ} (S : Finset (Fin L.length)) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = S.card ∧ s₁.sum = S.sum (fun i => L[i.val]) := by
  classical
  let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val])
  let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val])
  refine ⟨s₁, s₂, ?_, ?_, ?_⟩
  · have hval : S.val + (Finset.univ \ S).val = (Finset.univ : Finset (Fin L.length)).val := by
      have hu : S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff = Finset.univ := by
        rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      exact congrArg Finset.val hu
    have hmap : s₁ + s₂ = ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) := by
      dsimp only [s₁, s₂]; rw [← Multiset.map_add, hval]
    rw [hmap]
    have hfl : ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) = (L : Multiset ℕ) := by
      have h1 : (Finset.univ : Finset (Fin L.length)).val = (List.finRange L.length : Multiset (Fin L.length)) := by
        simp [Fin.univ_def]
      have hmap_eq : (List.finRange L.length).map (fun i => L[i.val]) = L := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [h1, Multiset.map_coe, hmap_eq]
    exact hfl.symm
  · simp [s₁]
  · rfl

private lemma discrete_ivt_sorted {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hAB : A ≤ B)
    (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
    (hstep : A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
  classical
  rcases hstep with hlo | hhi | hG
  · let S := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_take hk], by rw [hsum, sum_finset_take hk]; exact hlo,
      by rw [hsum, sum_finset_take hk]; exact hmin_le⟩
  · let S := Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_drop hk], by rw [hsum, sum_finset_drop hk]; exact hmax_ge,
      by rw [hsum, sum_finset_drop hk]; exact hhi⟩
  · have hwalk : ∀ (rem : ℕ) (S : Finset (Fin L.length)),
        S.card = k → S.sum (fun i => L[i.val]) ≤ B →
        k * L.length - S.sum (fun i => i.val) ≤ rem →
        ∃ T : Finset (Fin L.length), T.card = k ∧
          A ≤ T.sum (fun i => L[i.val]) ∧ T.sum (fun i => L[i.val]) ≤ B := by
      intro rem
      induction rem with
      | zero =>
        intro S hcard hle hrem
        have hSmax : S.sum (fun i => i.val) < k * L.length ∨ k = 0 := by
          by_cases hk0 : k = 0
          · exact Or.inr hk0
          · left
            have : S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
            simpa [hcard] using this
        rcases hSmax with hlt | rfl
        · omega
        · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS0
          have hA0 : A = 0 := by
            have := hmax_ge; simp [maxSum] at this; omega
          exact ⟨∅, rfl, by simp [hA0], by simp⟩
      | succ rem ih =>
        intro S hcard hle hrem
        by_cases hge : A ≤ S.sum (fun i => L[i.val])
        · exact ⟨S, hcard, hge, hle⟩
        · have hne : S ≠ Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val) := by
            intro heq; rw [heq, sum_finset_drop hk] at hge; exact hge hmax_ge
          rcases finset_exists_adj_step hk S hcard hne with ⟨i, hi, hi_in, hj_not⟩
          let j : Fin L.length := ⟨i.val + 1, hi⟩
          let S' := insert j (S.erase i)
          have hj_ne_i : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          have hj_not_er : j ∉ S.erase i := fun h => hj_not (Finset.mem_of_mem_erase h)
          have hcard' : S'.card = k := by
            rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi_in, hcard]
            have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨i, hi_in⟩
            omega
          have hsum_er : (S.erase i).sum (fun x => L[x.val]) + L[i.val] = S.sum (fun x => L[x.val]) :=
            Finset.sum_erase_add S (fun x => L[x.val]) hi_in
          have hsum' : S'.sum (fun x => L[x.val]) = (S.erase i).sum (fun x => L[x.val]) + L[i.val + 1] := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hgap_ij : L[i.val + 1] ≤ L[i.val] + G := hgap i.val hi
          have hle' : S'.sum (fun x => L[x.val]) ≤ B := by omega
          have hidx_er : (S.erase i).sum (fun x => x.val) + i.val = S.sum (fun x => x.val) :=
            Finset.sum_erase_add S (fun x => x.val) hi_in
          have hidx' : S'.sum (fun x => x.val) = S.sum (fun x => x.val) + 1 := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hlt_tot : S.sum (fun x => x.val) < k * L.length := by
            have : S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty ⟨i, hi_in⟩ (fun x _ => x.isLt)
            simpa [hcard] using this
          exact ih S' hcard' hle' (by omega)
    let S0 := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases hwalk (k * L.length) S0 (finset_card_take hk) (by rw [sum_finset_take hk]; exact hmin_le) (by omega)
      with ⟨T, hTcard, hTge, hTle⟩
    rcases multiset_split_of_finset (L := L) T with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, hTcard], by rw [hsum]; exact hTge, by rw [hsum]; exact hTle⟩

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

private lemma minSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : minSum L j ≤ minSum L k := by
  rw [minSum, minSum]
  have h : (L.take k).take j = L.take j := by rw [List.take_take, Nat.min_eq_left hjk]
  rw [← h]
  have := congrArg List.sum (List.take_append_drop j (L.take k))
  rw [List.sum_append] at this; omega

private lemma maxSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : maxSum L j ≤ maxSum L k := by
  rw [maxSum, maxSum]
  have h : (L.drop (L.length - k)).drop (L.length - j - (L.length - k)) = L.drop (L.length - j) := by
    rw [List.drop_drop]; congr 1; omega
  rw [← h]
  have := congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)))
  rw [List.sum_append] at this; omega

private lemma minSum_le_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k ≤ maxSum L k := by
  have h1 : minSum L k = ((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum := by
    rw [minSum]
    have ht : L.take k = (List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [ht]
  have h2 : maxSum L k = ((List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega))).sum := by
    rw [maxSum]
    have hd : L.drop (L.length - k) = (List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_drop]; omega
      · intro i h1 h2; simp
    rw [hd]
  rw [h1, h2]
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have ht := ih (fun x hx => hfg x (by simp [hx]))
      omega
  exact hsum_le (List.finRange k) _ _ (fun i _ => by
    have hi := i.isLt
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega))

/-- 1D Helly theorem for 3 upward-closed predicates `P₁, P₂, P₃` and 3 downward-closed predicates
    `Q₁, Q₂, Q₃` on `[lo, hi]`. -/
private lemma helly_1d_3x3 {lo hi : ℕ} (hlohi : lo ≤ hi)
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
    (hP_hi : P₁ hi ∧ P₂ hi ∧ P₃ hi)
    (hQ_lo : Q₁ lo ∧ Q₂ lo ∧ Q₃ lo)
    (hnojump : ∀ k, lo ≤ k → k < hi →
      (¬ P₁ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₂ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₃ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1))) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P₁ k ∧ P₂ k ∧ P₃ k ∧ Q₁ k ∧ Q₂ k ∧ Q₃ k := by
  classical
  let P : ℕ → Prop := fun k => P₁ k ∧ P₂ k ∧ P₃ k
  have hex : ∃ n, n ≤ hi - lo ∧ P (lo + n) := ⟨hi - lo, le_rfl, by rwa [Nat.add_sub_of_le hlohi]⟩
  let n₀ := Nat.find hex
  have hn₀_spec : n₀ ≤ hi - lo ∧ P (lo + n₀) := Nat.find_spec hex
  have hk_hi : lo + n₀ ≤ hi := by omega
  by_cases hn0 : n₀ = 0
  · refine ⟨lo, le_rfl, hlohi, ?_, ?_, ?_, hQ_lo.1, hQ_lo.2.1, hQ_lo.2.2⟩
    · have := hn₀_spec.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.2; rwa [hn0, Nat.add_zero] at this
  · have hlt : n₀ - 1 < n₀ := by omega
    have hnot : ¬ (n₀ - 1 ≤ hi - lo ∧ P (lo + (n₀ - 1))) := Nat.find_min hex hlt
    have hnotP : ¬ P (lo + (n₀ - 1)) := fun h => hnot ⟨by omega, h⟩
    have hkm : lo + (n₀ - 1) + 1 = lo + n₀ := by omega
    have hnj := hnojump (lo + (n₀ - 1)) (by omega) (by omega)
    have hQ : Q₁ (lo + n₀) ∧ Q₂ (lo + n₀) ∧ Q₃ (lo + n₀) := by
      rw [← hkm]
      by_cases h1 : P₁ (lo + (n₀ - 1))
      · by_cases h2 : P₂ (lo + (n₀ - 1))
        · exact hnj.2.2 (fun h3 => hnotP ⟨h1, h2, h3⟩)
        · exact hnj.2.1 h2
      · exact hnj.1 h1
    exact ⟨lo + n₀, by omega, hk_hi, hn₀_spec.2.1, hn₀_spec.2.2.1, hn₀_spec.2.2.2,
      hQ.1, hQ.2.1, hQ.2.2⟩

private lemma exists_max_below {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
    (hab : a ≤ b) (ha : P a) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ P k ∧ (k < b → ¬ P (k + 1)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact ⟨0, le_rfl, le_rfl, ha, by omega⟩
  | succ b ih =>
    by_cases hPb : P (b + 1)
    · exact ⟨b + 1, hab, le_rfl, hPb, by omega⟩
    · by_cases heq : a = b + 1
      · subst heq; exact absurd ha hPb
      · rcases ih (by omega) with ⟨k, hak, hkb, hPk, hnext⟩
        refine ⟨k, hak, by omega, hPk, fun hlt => ?_⟩
        by_cases hkb' : k = b
        · subst hkb'; exact hPb
        · exact hnext (by omega)

/-- Head Golden Crossing for any sorted ascending list `L` bounded above by `w`. -/
private lemma minSum_succ_le_maxSum_add_max {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k w : ℕ} (hk : k < L.length) (hle : ∀ x ∈ L, x ≤ w) :
    minSum L (k + 1) ≤ maxSum L k + w := by
  cases L with
  | nil => simp at hk
  | cons a t =>
    have ha : a ≤ w := hle a (by simp)
    have hk' : k ≤ t.length := by simpa using Nat.lt_succ_iff.mp hk
    have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hmin : minSum (a :: t) (k + 1) = a + minSum t k := by simp [minSum]
    have hmax : maxSum (a :: t) k = maxSum t k := by
      rw [maxSum, maxSum, List.length_cons]
      have hpos : t.length + 1 - k = (t.length - k) + 1 := by omega
      rw [hpos, List.drop_succ_cons]
    rw [hmin, hmax]
    have := minSum_le_maxSum ht_sort hk'
    omega

/-- Lower bound `2 * k ≤ maxSum L k` when every element of `L` is `≥ 2`. -/
private lemma maxSum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ maxSum L k := by
  have haux : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha := hl a (by simp)
      have ht := ih (fun x hx => hl x (by simp [hx]))
      omega
  have hdrop := haux (L.drop (L.length - k)) (fun x hx => h2 x (List.mem_of_mem_drop hx))
  rw [List.length_drop, show L.length - (L.length - k) = k by omega] at hdrop
  exact hdrop

-- ============================================================================
-- Section 1: Multi-tree edge lifts and M12 family
-- ============================================================================

/-- Lift a multi-tree on `d - 1` darts to a marked `(1, v)` edge on `d` darts via `lift_opB`. -/
private lemma multiTree_to_edge_1v {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem)) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  rcases lift_opB hxyz₀ htr₀ u₁ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Symmetric lift of a multi-tree on `d - 1` darts to a marked `(w, 1)` edge on `d` darts. -/
private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

/-- Induction helper for `multiTree_edge_22_of_odd_twos`: constructs a marked `(2, 2)` edge
    together with a disjoint white `(2m + 1)`-cycle incident to the big face. -/
private lemma multiTree_edge_22_odd_aux :
    ∀ (m : ℕ) {d : ℕ} {b_rem c_rem : Multiset ℕ},
    c_rem ≠ 0 →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    2 + (2 * m + 1) + b_rem.sum = d →
    2 + 2 * m + c_rem.sum = d →
    b_rem.card + c_rem.card + 2 * m + 2 ≤ d →
    ∃ (x y z : Perm (Fin d)) (u_edge v_odd : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (b_rem.card + c_rem.card + m + 2) ::ₘ
        Multiset.replicate (d - (b_rem.card + c_rem.card + m + 2)) 1 ∧
      fullCycleType y = 2 ::ₘ (2 * m + 1) ::ₘ b_rem ∧
      fullCycleType z = 2 ::ₘ (Multiset.replicate m 2 + c_rem) ∧
      oL y u_edge = 2 ∧ oL z u_edge = 2 ∧
      oL y v_odd = 2 * m + 1 ∧ oL x (y v_odd) = b_rem.card + c_rem.card + m + 2 ∧
      ¬ y.SameCycle v_odd u_edge := by
  intro m
  induction m with
  | zero =>
    intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle
    have hcr_card : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
    have hmt := universal_multiTree_edgeAt d (w := 2) (v := 2) (b_rem := 1 ::ₘ b_rem) (c_rem := c_rem)
      (by simp only [Multiset.card_cons]; omega) (by omega) (by omega) (by omega)
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxb; exact Nat.one_pos; exact hbr_pos x hxb)
      hcr_pos
      (by simp only [Multiset.sum_cons]; omega)
      (by omega)
      (by simp only [Multiset.card_cons]; omega)
      (Or.inl (Multiset.mem_cons_self 1 b_rem))
    rcases hmt with ⟨x, y, z, u_edge, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    have hcard_eq : (2 ::ₘ 1 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 =
        b_rem.card + c_rem.card + 0 + 2 := by
      simp only [Multiset.card_cons]; omega
    rw [hcard_eq] at hfx
    rcases exists_mem_oL_of_mem_fullCycleType
      (hfy ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 b_rem)) with ⟨v_odd, hv_oL⟩
    have hv_fix : y v_odd = v_odd := (oL_eq_one_iff y v_odd).mp hv_oL
    have hv_ne_x : x v_odd ≠ v_odd := by
      intro hxfix
      have hzfix : z v_odd = v_odd := by
        have h1 : (x * y * z) v_odd = v_odd := by rw [hxyz]; rfl
        simp only [Perm.mul_apply] at h1
        exact y.injective (x.injective (by rw [hv_fix, hxfix]; exact h1))
      have hne_u : u_edge ≠ v_odd := by
        intro h; subst h; omega
      let K : Subgroup (Perm (Fin d)) := {
        carrier := { g | g v_odd = v_odd }
        mul_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Perm.mul_apply]; rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          calc a⁻¹ v_odd = a⁻¹ (a v_odd) := by rw [ha]
            _ = v_odd := perm_inv_apply a v_odd
      }
      have hK : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤ K := by
        rw [Subgroup.closure_le]
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with hg | hg | hg <;> rw [hg] <;> assumption
      rcases htr v_odd u_edge with ⟨g, hg, hgu⟩
      have : g v_odd = v_odd := hK hg
      exact hne_u (hgu.symm.trans this)
    have hxv_oL : oL x (y v_odd) = b_rem.card + c_rem.card + 0 + 2 := by
      rw [hv_fix]
      have hmem := oL_mem_fullCycleType x v_odd
      rw [hfx] at hmem
      rcases Multiset.mem_cons.mp hmem with heq | hrep
      · exact heq
      · have h1 : oL x v_odd = 1 := (Multiset.mem_replicate.mp hrep).2
        exact absurd ((oL_eq_one_iff x v_odd).mp h1) hv_ne_x
    have hnot_sc : ¬ y.SameCycle v_odd u_edge := by
      intro hsc; have := oL_of_sameCycle hsc; rw [hv_oL, hyu] at this; omega
    refine ⟨x, y, z, u_edge, v_odd, hxyz, htr, hfx, hfy, ?_, hyu, hzu, hv_oL, hxv_oL, hnot_sc⟩
    simpa using hfz
  | succ m ih =>
    intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle
    have hd2 : 2 ≤ d := by omega
    rcases ih (d := d - 2) hcr_ne hbr_pos hcr_pos (by omega) (by omega) (by omega) with
      ⟨x₀, y₀, z₀, u_edge, v_odd, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀, hv_oL₀, hxv_oL₀, hnot_y₀⟩
    set f₀ := b_rem.card + c_rem.card + m + 2
    -- Step 1: lift_opW at v_odd grows y-cycle (2m+1 -> 2m+2), adds black leaf 1 at 0, grows big face f₀ -> f₀+1
    rcases lift_opW hxyz₀ htr₀ v_odd with
      ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, hy1_other, _, hz1_pres⟩
    let x₁ := ext0 x₀ * swap (y₀ v_odd).succ 0
    let y₁ := ext0 y₀ * swap v_odd.succ 0
    let z₁ := ext0 z₀
    have hfx₁_eq : fullCycleType x₁ = (f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1 := by
      change fullCycleType x₁ + {oL x₀ (y₀ v_odd)} = fullCycleType x₀ + {oL x₀ (y₀ v_odd) + 1} at hfx₁
      rw [hxv_oL₀, hfx₀] at hfx₁
      have hrep : d - 2 - f₀ = d - 1 - (f₀ + 1) := by omega
      rw [hrep] at hfx₁
      have hcancel : fullCycleType x₁ + {f₀} =
          ((f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀} := by
        calc fullCycleType x₁ + {f₀}
            = (f₀ ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀ + 1} := hfx₁
          _ = ((f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀} :=
              multiset_cons_add_singleton _ _ _
      exact add_right_cancel hcancel
    have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ (2 * m + 2) ::ₘ b_rem := by
      change fullCycleType y₁ + {oL y₀ v_odd} = fullCycleType y₀ + {oL y₀ v_odd + 1} at hfy₁
      rw [hv_oL₀, hfy₀] at hfy₁
      have hcancel : fullCycleType y₁ + {2 * m + 1} = (2 ::ₘ (2 * m + 2) ::ₘ b_rem) + {2 * m + 1} := by
        rw [hfy₁, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ 2 ::ₘ (Multiset.replicate m 2 + c_rem) := by
      change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
      rw [hfz₁, hfz₀, multiset_add_singleton]
    have hy1_apply0 : y₁ 0 = (y₀ v_odd).succ := by
      simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ]
    have hx1_y10 : oL x₁ (y₁ 0) = f₀ + 1 := by
      rw [hy1_apply0]
      simp only [x₁]
      rw [oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ (y₀ v_odd)),
        ext0_oL_succ, ext0_oL_zero, hxv_oL₀]
    have hy1_u : oL y₁ u_edge.succ = 2 := by
      rw [(hy1_other u_edge hnot_y₀).1, hyu₀]
    have hz1_u : oL z₁ u_edge.succ = 2 := by
      rw [(hz1_pres u_edge).1, hzu₀]
    have hnot_y1 : ¬ y₁.SameCycle 0 u_edge.succ := by
      intro hsc
      have hsc_v : y₁.SameCycle v_odd.succ 0 :=
        (sameCycle_mul_swap (ext0 y₀) (ext0_not_sameCycle_zero y₀ v_odd) 0).mpr
          (Or.inr (SameCycle.refl _ _))
      have hsc_vu : y₁.SameCycle v_odd.succ u_edge.succ := hsc_v.trans hsc
      have hsc_orig : y₀.SameCycle v_odd u_edge :=
        (sameCycle_mul_swap_zero_iff y₀ v_odd v_odd u_edge).mp hsc_vu
      exact hnot_y₀ hsc_orig
    have hnot_z1 : ¬ z₁.SameCycle 0 u_edge.succ := by
      intro hsc
      exact ext0_not_sameCycle_zero z₀ u_edge hsc.symm
    -- Step 2: lift_opA at 0 grows y-cycle (2m+2 -> 2m+3) and z-cycle (1 -> 2), adds digon 1
    rcases lift_opA hxyz₁ htr₁ 0 with
      ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_other, hy2_same, hz2_other, _⟩
    let t := swap (0 : Fin (d - 2 + 1)).succ (0 : Fin (d - 2 + 1 + 1))
    let x₂ := t * ext0 x₁ * t
    let y₂ := t * ext0 y₁
    let z₂ := ext0 z₁ * t
    have hfx₂_eq : fullCycleType x₂ = (f₀ + 1) ::ₘ Multiset.replicate (d - (f₀ + 1)) 1 := by
      change fullCycleType x₂ = fullCycleType x₁ + {1} at hfx₂
      rw [hfx₂, hfx₁_eq, Multiset.cons_add]
      have hrep : Multiset.replicate (d - 1 - (f₀ + 1)) 1 + {1} =
          Multiset.replicate (d - (f₀ + 1)) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [hrep]
    have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem := by
      change fullCycleType y₂ + {oL y₁ 0} = fullCycleType y₁ + {oL y₁ 0 + 1} at hfy₂
      rw [hy1_0, hv_oL₀, hfy₁_eq] at hfy₂
      have hcancel : fullCycleType y₂ + {2 * m + 2} =
          (2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem) + {2 * m + 2} := by
        rw [hfy₂, show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem) := by
      change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
      rw [hz1_0, hfz₁_eq] at hfz₂
      have hcancel : fullCycleType z₂ + {1} =
          (2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem)) + {1} := by
        rw [hfz₂, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hy2_u : oL y₂ u_edge.succ.succ = 2 := by
      rw [(hy2_other u_edge.succ hnot_y1).1, hy1_u]
    have hz2_u : oL z₂ u_edge.succ.succ = 2 := by
      rw [(hz2_other u_edge.succ hnot_z1).1, hz1_u]
    have hy2_v : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 * (m + 1) + 1 := by
      rw [(hy2_same 0 (SameCycle.refl _ _)).1, hy1_0, hv_oL₀]; omega
    have hnot_y2 : ¬ y₂.SameCycle (0 : Fin (d - 2 + 1)).succ u_edge.succ.succ := by
      intro hsc
      exact hnot_y1 ((sameCycle_swap_zero_mul_iff y₁ 0 0 u_edge.succ).mp hsc)
    have hx2_v : oL x₂ (y₂ (0 : Fin (d - 2 + 1)).succ) = f₀ + 1 := by
      have hy10_ne0 : y₁ 0 ≠ 0 := by rw [hy1_apply0]; exact Fin.succ_ne_zero _
      have hy2_val : y₂ (0 : Fin (d - 2 + 1)).succ = (y₁ 0).succ := by
        show t (ext0 y₁ (0 : Fin (d - 2 + 1)).succ) = (y₁ 0).succ
        rw [ext0_succ]
        exact swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
      rw [hy2_val]
      have hconj : x₂ = t * ext0 x₁ * t⁻¹ := by simp [x₂, t]
      have hcard : (orbSet x₂ (y₁ 0).succ).card = (orbSet (ext0 x₁) (t (y₁ 0).succ)).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha
          rw [mem_orbSet] at ha ⊢
          rcases ha with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hconj, conj_zpow, Perm.mul_apply, Perm.mul_apply] at hk
          have h2 := congrArg t hk
          have hti : t⁻¹ (y₁ 0).succ = t (y₁ 0).succ := by simp [t]
          rw [hti] at h2
          simpa [t] using h2
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb
          rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet]
          rcases hb with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hconj, conj_zpow, Perm.mul_apply, Perm.mul_apply]
          have hti : t⁻¹ (y₁ 0).succ = t (y₁ 0).succ := by simp [t]
          rw [hti, hk]
      have ht_fix : t (y₁ 0).succ = (y₁ 0).succ :=
        swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
      rw [oL, hcard, ht_fix, ← oL, ext0_oL_succ, hx1_y10]
    have hdim : d - 2 + 1 + 1 = d := by omega
    have hf1_eq : b_rem.card + c_rem.card + (m + 1) + 2 = f₀ + 1 := by omega
    have hres : ∃ (x y z : Perm (Fin (d - 2 + 1 + 1))) (u_edge v_odd : Fin (d - 2 + 1 + 1)),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = (b_rem.card + c_rem.card + (m + 1) + 2) ::ₘ
          Multiset.replicate ((d - 2 + 1 + 1) - (b_rem.card + c_rem.card + (m + 1) + 2)) 1 ∧
        fullCycleType y = 2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem ∧
        fullCycleType z = 2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem) ∧
        oL y u_edge = 2 ∧ oL z u_edge = 2 ∧
        oL y v_odd = 2 * (m + 1) + 1 ∧
        oL x (y v_odd) = b_rem.card + c_rem.card + (m + 1) + 2 ∧
        ¬ y.SameCycle v_odd u_edge := by
      refine ⟨x₂, y₂, z₂, u_edge.succ.succ, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂,
        ?_, hfy₂_eq, hfz₂_eq, hy2_u, hz2_u, hy2_v, ?_, hnot_y2⟩
      · rw [hf1_eq, show d - 2 + 1 + 1 - (f₀ + 1) = d - (f₀ + 1) by omega]; exact hfx₂_eq
      · rw [hf1_eq]; exact hx2_v
    exact hdim ▸ hres

/-- Marked `(2, 2)` multi-tree edge whenever `b` contains an odd `2m + 1` and `c` contains
    at least `m` copies of `2`. -/
private lemma multiTree_edge_22_of_odd_twos {d m : ℕ} {b_rem c_rem : Multiset ℕ}
    (hcr_ne : c_rem ≠ 0)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + (2 * m + 1) + b_rem.sum = d)
    (hcsum : 2 + 2 * m + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 2 * m + 2 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ (2 * m + 1) ::ₘ b_rem) (2 ::ₘ (Multiset.replicate m 2 + c_rem)) 2 2 := by
  rcases multiTree_edge_22_odd_aux m hcr_ne hbr_pos hcr_pos hbsum hcsum hle with
    ⟨x, y, z, u_edge, _, hxyz, htr, hfx, hfy, hfz, hyu, hzu, _, _, _⟩
  refine ⟨x, y, z, u_edge, hxyz, htr, ?_, hfy, hfz, hyu, hzu⟩
  have hcard : (2 ::ₘ (2 * m + 1) ::ₘ b_rem).card +
      (2 ::ₘ (Multiset.replicate m 2 + c_rem)).card - 1 = b_rem.card + c_rem.card + m + 2 := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]; omega
  rw [hcard]; exact hfx

/-- Symmetric version: `c` contains `2m + 1` and `b` contains at least `m` copies of `2`. -/
private lemma multiTree_edge_22_of_twos_odd {d m : ℕ} {b_rem c_rem : Multiset ℕ}
    (hbr_ne : b_rem ≠ 0)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + 2 * m + b_rem.sum = d)
    (hcsum : 2 + (2 * m + 1) + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 2 * m + 2 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ (Multiset.replicate m 2 + b_rem)) (2 ::ₘ (2 * m + 1) ::ₘ c_rem) 2 2 :=
  edgeAt_symm (multiTree_edge_22_of_odd_twos hbr_ne hcr_pos hbr_pos hcsum hbsum (by omega))

/-- A transitive genus-0 map with a `z`-2-cycle self-edge `(u₁, z u₁)` on the `p`-face
    and a `z`-fixed leaf `u₂` on the `q`-face, supporting `+5` extensions of `p` via
    `splice_bridge_6_black_leaf` followed by a single face gluing on `q`. -/
private def HasSelfEdgeAndBlackLeaf (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u₁ u₂ : Fin d,
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    x * y * z = 1 ∧ Transitive x y z ∧
    z u₁ ≠ u₁ ∧ z (z u₁) = u₁ ∧ x.SameCycle u₁ (z u₁) ∧ oL x u₁ = p ∧
    z u₂ = u₂ ∧ oL x u₂ = q ∧ ¬ x.SameCycle u₁ u₂

private lemma HasSelfEdgeAndBlackLeaf.cast {d d' p q s : ℕ} {b c : Multiset ℕ}
    (hd : d = d') (h : HasSelfEdgeAndBlackLeaf d p q s b c) :
    HasSelfEdgeAndBlackLeaf d' p q s b c := by
  subst hd; exact h

/-- Splice the 6-dart bridge gadget onto the `z`-self-edge `(u₁, z u₁)` of the `p`-face,
    increasing `p` by `+5`, `s` by `+1`, `b` by `+(3, 3)`, and `c` by `+(2, 2, 2)`,
    while preserving the black leaf `u₂` on the `q`-face. -/
private lemma splice_bridge_6_black_leaf {d p q s : ℕ} {b c : Multiset ℕ}
    (h : HasSelfEdgeAndBlackLeaf d p q s b c) :
    HasSelfEdgeAndBlackLeaf (d + 6) (p + 5) q (s + 1) (3 ::ₘ 3 ::ₘ b) (2 ::ₘ 2 ::ₘ 2 ::ₘ c) := by
  rcases h with ⟨x, y, z, u₁, u₂, hx, hy, hz, hxyz, htr,
    hzu1_ne, hzu1_inv, hsc1, hoL1, hzu2_fix, hoL2, hdisj⟩
  set v₁ := z u₁
  let iL : Fin d → Fin (d + 6) := fun i => finSumFinEquiv (Sum.inl i)
  let iR : Fin 6 → Fin (d + 6) := fun j => finSumFinEquiv (Sum.inr j)
  have hiL_inj : Function.Injective iL := finSumFinEquiv.injective.comp Sum.inl_injective
  have hiR_inj : Function.Injective iR := finSumFinEquiv.injective.comp Sum.inr_injective
  have hiL_ne_iR : ∀ (a : Fin d) (j : Fin 6), iL a ≠ iR j := fun a j h =>
    Sum.inl_ne_inr (finSumFinEquiv.injective h)
  let τ : Perm (Fin (d + 6)) := swap (iL v₁) (iR 0)
  let y' : Perm (Fin (d + 6)) := permSum y spliceY6
  let z0 : Perm (Fin (d + 6)) := permSum z spliceZ6
  let z' : Perm (Fin (d + 6)) := τ * z0 * τ
  let w' : Perm (Fin (d + 6)) := y' * z'
  let x' : Perm (Fin (d + 6)) := w'⁻¹
  have hxyz' : x' * y' * z' = 1 := by
    show w'⁻¹ * y' * z' = 1; rw [mul_assoc]; exact inv_mul_cancel w'
  have hw_eq_xinv : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by rwa [← mul_assoc])
  have hτ_inv : τ⁻¹ = τ := swap_inv _ _
  have hy'_ct : fullCycleType y' = 3 ::ₘ 3 ::ₘ b := by
    show fullCycleType (permSum y spliceY6) = _
    rw [permSum_fullCycleType, hy, spliceY6_fullCycleType]
    simp only [Multiset.insert_eq_cons, Multiset.add_cons, multiset_add_singleton]
  have hz'_ct : fullCycleType z' = 2 ::ₘ 2 ::ₘ 2 ::ₘ c := by
    have hc : fullCycleType z' = fullCycleType z0 := by
      show fullCycleType (τ * z0 * τ) = _
      conv_lhs => rw [← hτ_inv]
      exact fullCycleType_conj z0 τ
    rw [hc]
    show fullCycleType (permSum z spliceZ6) = _
    rw [permSum_fullCycleType, hz, spliceZ6_fullCycleType]
    simp only [Multiset.insert_eq_cons, Multiset.add_cons, multiset_add_singleton]
  have hy'_v1 : y' (iL v₁) = iL (y v₁) := permSum_inl y spliceY6 v₁
  have hy'_r0 : y' (iR 0) = iR 1 := by
    show permSum y spliceY6 (finSumFinEquiv (Sum.inr 0)) = finSumFinEquiv (Sum.inr 1)
    rw [permSum_inr]; rfl
  let σ1 : Perm (Fin (d + 6)) := swap (iL (y v₁)) (iR 1)
  let w0 : Perm (Fin (d + 6)) := permSum (y * z) (spliceY6 * spliceZ6)
  have hw'_eq : w' = σ1 * (w0 * τ) := by
    have hconj : y' * τ = σ1 * y' := by
      ext a
      simp only [Perm.mul_apply, τ, σ1]
      by_cases h1 : a = iL v₁
      · subst h1; simp [hy'_v1, hy'_r0]
      · by_cases h2 : a = iR 0
        · subst h2; simp [hy'_v1, hy'_r0]
        · rw [swap_apply_of_ne_of_ne h1 h2]
          have h1' : y' a ≠ iL (y v₁) := fun h => h1 (y'.injective (h.trans hy'_v1.symm))
          have h2' : y' a ≠ iR 1 := fun h => h2 (y'.injective (h.trans hy'_r0.symm))
          rw [swap_apply_of_ne_of_ne h1' h2']
    calc w' = y' * (τ * z0 * τ) := rfl
      _ = (y' * τ) * z0 * τ := by group
      _ = (σ1 * y') * z0 * τ := by rw [hconj]
      _ = σ1 * ((y' * z0) * τ) := by group
      _ = σ1 * (w0 * τ) := by rw [show y' * z0 = w0 from (permSum_mul y z spliceY6 spliceZ6).symm]
  let w1 : Perm (Fin (d + 6)) := w0 * τ
  have hnot0 : ¬ w0.SameCycle (iL v₁) (iR 0) := permSum_not_sameCycle_lr _ _ v₁ 0
  have hoL_w0_v1 : oL w0 (iL v₁) = p := by
    rw [permSum_oL_inl, hw_eq_xinv, oL_inv, ← oL_of_sameCycle hsc1, hoL1]
  have hoL_w0_r0 : oL w0 (iR 0) = 1 := by
    rw [permSum_oL_inr]; exact spliceYZ6_oL_0
  have hw1_ct : fullCycleType w1 + {p, 1} = fullCycleType w0 + {p + 1} := by
    have h := fullCycleType_mul_swap w0 hnot0
    rwa [hoL_w0_v1, hoL_w0_r0] at h
  have hsc_w0_yv1 : w0.SameCycle (iL v₁) (iL (y v₁)) := by
    rw [permSum_sameCycle_inl]
    have h1 : (y * z).SameCycle u₁ v₁ := by rw [hw_eq_xinv, sameCycle_inv_iff]; exact hsc1
    have h2 : (y * z).SameCycle u₁ (y v₁) := sameCycle_of_nat_pow (k := 1) (by simp [v₁])
    exact h1.symm.trans h2
  have hsc_w1_yv1 : w1.SameCycle (iL v₁) (iL (y v₁)) :=
    (sameCycle_mul_swap w0 hnot0 (iL (y v₁))).mpr (Or.inl hsc_w0_yv1)
  have hnot_w0_r1_v1 : ¬ w0.SameCycle (iL v₁) (iR 1) := permSum_not_sameCycle_lr _ _ v₁ 1
  have hnot_w0_r1_r0 : ¬ w0.SameCycle (iR 0) (iR 1) := by
    rw [permSum_sameCycle_inr]; exact spliceYZ6_not_sameCycle_01
  have hnot1 : ¬ w1.SameCycle (iL (y v₁)) (iR 1) := by
    intro hsc
    rcases (sameCycle_mul_swap w0 hnot0 (iR 1)).mp (hsc_w1_yv1.trans hsc) with h | h
    · exact hnot_w0_r1_v1 h
    · exact hnot_w0_r1_r0 h
  have hoL_w1_yv1 : oL w1 (iL (y v₁)) = p + 1 := by
    rw [← oL_of_sameCycle hsc_w1_yv1, oL_mul_swap_left w0 hnot0, hoL_w0_v1, hoL_w0_r0]
  have hoL_w1_r1 : oL w1 (iR 1) = 4 := by
    rw [oL_mul_swap_other w0 hnot_w0_r1_v1 hnot_w0_r1_r0, permSum_oL_inr]
    exact spliceYZ6_oL_1
  have hw'_ct_step : fullCycleType w' + {p + 1, 4} = fullCycleType w1 + {p + 5} := by
    rw [hw'_eq]; have h := fullCycleType_swap_mul w1 hnot1; rwa [hoL_w1_yv1, hoL_w1_r1] at h
  have hw0_ct : fullCycleType w0 = (p ::ₘ q ::ₘ Multiset.replicate s 1) + {4, 1, 1} := by
    show fullCycleType (permSum (y * z) (spliceY6 * spliceZ6)) = _
    rw [permSum_fullCycleType, hw_eq_xinv, fullCycleType_inv, hx, spliceYZ6_fullCycleType]
  have hx'_ct : fullCycleType x' = (p + 5) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1 := by
    show fullCycleType w'⁻¹ = _
    rw [fullCycleType_inv]
    have hsum1 : fullCycleType w' + {p + 1, 4} + {p, 1} = fullCycleType w0 + {p + 1} + {p + 5} := by
      calc fullCycleType w' + {p + 1, 4} + {p, 1}
          = fullCycleType w1 + {p + 5} + {p, 1} := by rw [hw'_ct_step]
        _ = (fullCycleType w1 + {p, 1}) + {p + 5} := by abel
        _ = fullCycleType w0 + {p + 1} + {p + 5} := by rw [hw1_ct]
    rw [hw0_ct] at hsum1
    have hcancel : fullCycleType w' + ({p + 1, 4, p, 1} : Multiset ℕ) =
        ((p + 5) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1) + ({p + 1, 4, p, 1} : Multiset ℕ) := by
      calc fullCycleType w' + ({p + 1, 4, p, 1} : Multiset ℕ)
          = fullCycleType w' + {p + 1, 4} + {p, 1} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
        _ = (p ::ₘ q ::ₘ Multiset.replicate s 1) + {4, 1, 1} + {p + 1} + {p + 5} := hsum1
        _ = ((p + 5) ::ₘ q ::ₘ Multiset.replicate (s + 1) 1) + ({p + 1, 4, p, 1} : Multiset ℕ) := by
              rw [Multiset.replicate_succ]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hne_u1_v1 : iL u₁ ≠ iL v₁ := fun h => hzu1_ne (hiL_inj h).symm
  have hne_u2_v1 : u₂ ≠ v₁ := fun h => hdisj (h ▸ hsc1)
  have hz'_u1 : z' (iL u₁) = iR 0 := by
    show τ (z0 (τ (iL u₁))) = iR 0
    rw [swap_apply_of_ne_of_ne hne_u1_v1 (hiL_ne_iR u₁ 0),
      show z0 (iL u₁) = iL v₁ from permSum_inl z spliceZ6 u₁]
    exact swap_apply_left _ _
  have hz'_r0 : z' (iR 0) = iL u₁ := by
    show τ (z0 (τ (iR 0))) = iL u₁
    rw [swap_apply_right, show z0 (iL v₁) = iL u₁ from by rw [permSum_inl]; exact congrArg iL hzu1_inv]
    exact swap_apply_of_ne_of_ne hne_u1_v1 (hiL_ne_iR u₁ 0)
  have hz'_u2 : z' (iL u₂) = iL u₂ := by
    show τ (z0 (τ (iL u₂))) = iL u₂
    have hτ1 : τ (iL u₂) = iL u₂ :=
      swap_apply_of_ne_of_ne (fun h => hne_u2_v1 (hiL_inj h)) (hiL_ne_iR u₂ 0)
    rw [hτ1, show z0 (iL u₂) = iL u₂ from by rw [permSum_inl]; exact congrArg iL hzu2_fix, hτ1]
  have hsc_w0_u1_v1 : w0.SameCycle (iL v₁) (iL u₁) := by
    rw [permSum_sameCycle_inl, hw_eq_xinv, sameCycle_inv_iff]; exact hsc1.symm
  have hsc_w1_u1_yv1 : w1.SameCycle (iL (y v₁)) (iL u₁) :=
    hsc_w1_yv1.symm.trans ((sameCycle_mul_swap w0 hnot0 (iL u₁)).mpr (Or.inl hsc_w0_u1_v1))
  have hsc_w1_r0_yv1 : w1.SameCycle (iL (y v₁)) (iR 0) :=
    hsc_w1_yv1.symm.trans ((sameCycle_mul_swap w0 hnot0 (iR 0)).mpr (Or.inr (Perm.SameCycle.refl _ _)))
  have hsc_w'_u1 : w'.SameCycle (iL (y v₁)) (iL u₁) := by
    rw [hw'_eq]; exact (sameCycle_swap_mul w1 hnot1 (iL u₁)).mpr (Or.inl hsc_w1_u1_yv1)
  have hsc_w'_r0 : w'.SameCycle (iL (y v₁)) (iR 0) := by
    rw [hw'_eq]; exact (sameCycle_swap_mul w1 hnot1 (iR 0)).mpr (Or.inl hsc_w1_r0_yv1)
  have hoL_w'_yv1 : oL w' (iL (y v₁)) = p + 5 := by
    rw [hw'_eq, oL_swap_mul_left w1 hnot1, hoL_w1_yv1, hoL_w1_r1]
  have hsc_x'_1 : x'.SameCycle (iL u₁) (z' (iL u₁)) := by
    rw [hz'_u1]; show w'⁻¹.SameCycle _ _; rw [sameCycle_inv_iff]
    exact hsc_w'_u1.symm.trans hsc_w'_r0
  have hoL_x'_1 : oL x' (iL u₁) = p + 5 := by
    show oL w'⁻¹ (iL u₁) = p + 5
    rw [oL_inv, ← oL_of_sameCycle hsc_w'_u1, hoL_w'_yv1]
  have hnot_w0_u2_v1 : ¬ w0.SameCycle (iL v₁) (iL u₂) := by
    rw [permSum_sameCycle_inl, hw_eq_xinv, sameCycle_inv_iff]
    exact fun h => hdisj (hsc1.trans h)
  have hnot_w0_u2_r0 : ¬ w0.SameCycle (iR 0) (iL u₂) :=
    fun h => permSum_not_sameCycle_lr _ _ u₂ 0 h.symm
  have hnot_w1_u2_yv1 : ¬ w1.SameCycle (iL (y v₁)) (iL u₂) := by
    intro h
    rcases (sameCycle_mul_swap w0 hnot0 (iL u₂)).mp (hsc_w1_yv1.trans h) with hc | hc
    · exact hnot_w0_u2_v1 hc
    · exact hnot_w0_u2_r0 hc
  have hnot_w1_u2_r1 : ¬ w1.SameCycle (iR 1) (iL u₂) := by
    intro h
    have heq := (sameCycle_mul_swap_other w0 hnot_w0_r1_v1 hnot_w0_r1_r0 (y := iL u₂)).mp h
    exact permSum_not_sameCycle_lr _ _ u₂ 1 heq.symm
  have hoL_x'_2 : oL x' (iL u₂) = q := by
    show oL w'⁻¹ (iL u₂) = q
    rw [oL_inv, hw'_eq, oL_swap_mul_other w1 hnot_w1_u2_yv1 hnot_w1_u2_r1,
      oL_mul_swap_other w0 hnot_w0_u2_v1 hnot_w0_u2_r0, permSum_oL_inl,
      hw_eq_xinv, oL_inv, hoL2]
  have hdisj' : ¬ x'.SameCycle (iL u₁) (iL u₂) := by
    intro h
    have h' : w'.SameCycle (iL (y v₁)) (iL u₂) := hsc_w'_u1.trans ((sameCycle_inv_iff w' _ _).mp h)
    rw [hw'_eq] at h'
    rcases (sameCycle_swap_mul w1 hnot1 (iL u₂)).mp h' with hc | hc
    · exact hnot_w1_u2_yv1 hc
    · exact hnot_w1_u2_r1 hc
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 6))))
    have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
    have hstep_r : ∀ j : Fin 6, ∃ g ∈ G, g (iL u₁) = iR j := by
      have hr0 : ∃ g ∈ G, g (iL u₁) = iR 0 := ⟨z', hz'_mem, hz'_u1⟩
      have hr1 : ∃ g ∈ G, g (iL u₁) = iR 1 :=
        ⟨y' * z', G.mul_mem hy'_mem hz'_mem, by simp [hz'_u1, hy'_r0]⟩
      have hr2 : ∃ g ∈ G, g (iL u₁) = iR 2 := by
        refine ⟨y' * (y' * z'), G.mul_mem hy'_mem (G.mul_mem hy'_mem hz'_mem), ?_⟩
        simp only [Perm.mul_apply, hz'_u1, hy'_r0]
        show permSum y spliceY6 (finSumFinEquiv (Sum.inr 1)) = finSumFinEquiv (Sum.inr 2)
        rw [permSum_inr]; rfl
      have hz'_r1 : z' (iR 1) = iR 3 := by
        show τ (z0 (τ (iR 1))) = iR 3
        rw [swap_apply_of_ne_of_ne (hiL_ne_iR v₁ 1).symm (fun h => absurd (hiR_inj h) (by decide)),
          show z0 (iR 1) = iR 3 from by
            show permSum z spliceZ6 (finSumFinEquiv (Sum.inr 1)) = finSumFinEquiv (Sum.inr 3)
            rw [permSum_inr]; rfl]
        exact swap_apply_of_ne_of_ne (hiL_ne_iR v₁ 3).symm (fun h => absurd (hiR_inj h) (by decide))
      have hr3 : ∃ g ∈ G, g (iL u₁) = iR 3 := by
        rcases hr1 with ⟨g1, hg1, h1⟩
        exact ⟨z' * g1, G.mul_mem hz'_mem hg1, by simp [h1, hz'_r1]⟩
      have hr4 : ∃ g ∈ G, g (iL u₁) = iR 4 := by
        rcases hr3 with ⟨g3, hg3, h3⟩
        refine ⟨y' * g3, G.mul_mem hy'_mem hg3, ?_⟩
        simp only [Perm.mul_apply, h3]
        show permSum y spliceY6 (finSumFinEquiv (Sum.inr 3)) = finSumFinEquiv (Sum.inr 4)
        rw [permSum_inr]; rfl
      have hr5 : ∃ g ∈ G, g (iL u₁) = iR 5 := by
        rcases hr4 with ⟨g4, hg4, h4⟩
        refine ⟨y' * g4, G.mul_mem hy'_mem hg4, ?_⟩
        simp only [Perm.mul_apply, h4]
        show permSum y spliceY6 (finSumFinEquiv (Sum.inr 4)) = finSumFinEquiv (Sum.inr 5)
        rw [permSum_inr]; rfl
      intro j; fin_cases j
      · exact hr0
      · exact hr1
      · exact hr2
      · exact hr3
      · exact hr4
      · exact hr5
    have hz'_r2 : z' (iR 2) = iL v₁ := by
      show τ (z0 (τ (iR 2))) = iL v₁
      rw [swap_apply_of_ne_of_ne (hiL_ne_iR v₁ 2).symm (fun h => absurd (hiR_inj h) (by decide)),
        show z0 (iR 2) = iR 0 from by
          show permSum z spliceZ6 (finSumFinEquiv (Sum.inr 2)) = finSumFinEquiv (Sum.inr 0)
          rw [permSum_inr]; rfl]
      exact swap_apply_right _ _
    have hu1_to_v1 : ∃ g ∈ G, g (iL u₁) = iL v₁ := by
      rcases hstep_r 2 with ⟨g2, hg2, h2⟩
      exact ⟨z' * g2, G.mul_mem hz'_mem hg2, by simp [h2, hz'_r2]⟩
    have hstep_l : ∀ a : Fin d, ∃ g ∈ G, g (iL u₁) = iL a := by
      have htr_yz := (transitive_iff_yz hxyz).mp htr
      intro a
      rcases htr_yz u₁ a with ⟨g0, hg0, hga⟩
      suffices hlift : ∀ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
          ∀ b : Fin d, ∃ h ∈ G, h (iL b) = iL (g b) by
        rcases hlift g0 hg0 u₁ with ⟨h, hh, hha⟩
        exact ⟨h, hh, by rw [hha, hga]⟩
      intro g hg
      refine Subgroup.closure_induction (p := fun g _ => ∀ b : Fin d, ∃ h ∈ G, h (iL b) = iL (g b))
        ?_ ?_ ?_ ?_ hg
      · intro gen hgen b
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
        rcases hgen with hgen | hgen
        · rw [hgen]; exact ⟨y', hy'_mem, permSum_inl y spliceY6 b⟩
        · rw [hgen]
          by_cases hbu : b = u₁
          · subst hbu; exact hu1_to_v1
          · by_cases hbv : b = v₁
            · subst hbv
              rcases hu1_to_v1 with ⟨g1, hg1, h1⟩
              refine ⟨g1⁻¹, G.inv_mem hg1, ?_⟩
              rw [← h1, perm_inv_apply]; exact congrArg iL hzu1_inv.symm
            · refine ⟨z', hz'_mem, ?_⟩
              show τ (z0 (τ (iL b))) = iL (z b)
              rw [swap_apply_of_ne_of_ne (fun h => hbv (hiL_inj h)) (hiL_ne_iR b 0),
                show z0 (iL b) = iL (z b) from permSum_inl z spliceZ6 b]
              exact swap_apply_of_ne_of_ne (fun h => hbu (z.injective (hiL_inj h))) (hiL_ne_iR (z b) 0)
      · intro b; exact ⟨1, G.one_mem, rfl⟩
      · intro g₁ g₂ _ _ ih₁ ih₂ b
        rcases ih₂ b with ⟨h₂, hh₂, h2⟩
        rcases ih₁ (g₂ b) with ⟨h₁, hh₁, h1⟩
        exact ⟨h₁ * h₂, G.mul_mem hh₁ hh₂, by simp [h2, h1]⟩
      · intro g₁ _ ih₁ b
        rcases ih₁ (g₁⁻¹ b) with ⟨h₁, hh₁, h1⟩
        refine ⟨h₁⁻¹, G.inv_mem hh₁, ?_⟩
        rw [perm_apply_inv] at h1; rw [← h1, perm_inv_apply]
    have hall : ∀ a : Fin (d + 6), ∃ g ∈ G, g (iL u₁) = a := by
      intro a
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
      cases s with
      | inl i => exact hstep_l i
      | inr j => exact hstep_r j
    intro i j
    rcases hall i with ⟨gi, hgi, hi⟩
    rcases hall j with ⟨gj, hgj, hj⟩
    refine ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), ?_⟩
    simp [← hi, hj]
  refine ⟨x', y', z', iL u₁, iL u₂, hx'_ct, hy'_ct, hz'_ct, hxyz', htr',
    ?_, ?_, hsc_x'_1, hoL_x'_1, hz'_u2, hoL_x'_2, hdisj'⟩
  · rw [hz'_u1]; exact (hiL_ne_iR u₁ 0).symm
  · rw [hz'_u1, hz'_r0]

/-- Concrete `d = 12` base map for `M12`: `a = (5, 5, 1, 1)`, `b = (3^4)`, `c = (3, 1, 2^4)`,
    with `z`-self-edge `(1, 4)` on face `[1, 9, 2, 4, 5]` and `z`-leaf `6` on face `[0, 11, 7, 6, 10]`. -/
private def m12X : Perm (Fin 12) := formPermProd [[0, 11, 7, 6, 10], [1, 9, 2, 4, 5]]

private def m12Y : Perm (Fin 12) := formPermProd [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]]

private def m12Z : Perm (Fin 12) := formPermProd [[0, 9], [1, 4], [2, 11], [3, 5], [7, 10, 8]]

private def m12X_fn : Fin 12 → Fin 12
  | 0 => 11 | 11 => 7 | 7 => 6 | 6 => 10 | 10 => 0
  | 1 => 9 | 9 => 2 | 2 => 4 | 4 => 5 | 5 => 1
  | 3 => 3 | 8 => 8

private def m12Y_fn : Fin 12 → Fin 12
  | 0 => 1 | 1 => 2 | 2 => 0
  | 3 => 4 | 4 => 5 | 5 => 3
  | 6 => 7 | 7 => 8 | 8 => 6
  | 9 => 10 | 10 => 11 | 11 => 9

private def m12Z_fn : Fin 12 → Fin 12
  | 0 => 9 | 9 => 0
  | 1 => 4 | 4 => 1
  | 2 => 11 | 11 => 2
  | 3 => 5 | 5 => 3
  | 7 => 10 | 10 => 8 | 8 => 7
  | 6 => 6

private def m12Path : Fin 12 → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [false, false]
  | 3 => [false, false, true, false]
  | 4 => [true, false]
  | 5 => [false, true, false]
  | 6 => [false, true, false, true]
  | 7 => [true, true, false, true]
  | 8 => [true, false, true]
  | 9 => [true]
  | 10 => [false, true]
  | 11 => [true, false, false]

private lemma base_M12 :
    HasSelfEdgeAndBlackLeaf 12 5 5 2 (Multiset.replicate 4 3) (3 ::ₘ 1 ::ₘ Multiset.replicate 4 2) := by
  have hfx : ∀ v : Fin 12, m12X v = m12X_fn v := fun v => by fin_cases v <;> decide
  have hfy : ∀ v : Fin 12, m12Y v = m12Y_fn v := fun v => by fin_cases v <;> decide
  have hfz : ∀ v : Fin 12, m12Z v = m12Z_fn v := fun v => by fin_cases v <;> decide
  have ⟨hxyz, htr⟩ := mkBaseTrans (by omega : 0 < 12) m12X m12Y m12Z m12Y_fn m12Z_fn m12X_fn m12Path
    hfy hfz hfx (by decide) (by decide)
  have hm12X : fullCycleType m12X = 5 ::ₘ 5 ::ₘ Multiset.replicate 2 1 := by
    have h := fullCycleType_of_formPermProd m12X [[0, 11, 7, 6, 10], [1, 9, 2, 4, 5]] rfl
      (by decide) (by decide) (by decide)
    exact h
  have hm12Y : fullCycleType m12Y = Multiset.replicate 4 3 := by
    have h := fullCycleType_of_formPermProd m12Y [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 3 ::ₘ 3 ::ₘ 3 ::ₘ {3} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    abel
  have hm12Z : fullCycleType m12Z = 3 ::ₘ 1 ::ₘ Multiset.replicate 4 2 := by
    have h := fullCycleType_of_formPermProd m12Z [[0, 9], [1, 4], [2, 11], [3, 5], [7, 10, 8]] rfl
      (by decide) (by decide) (by decide)
    rw [h]
    change 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ {1} = _
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]
    abel
  have hsc1 : m12X.SameCycle 1 (m12Z 1) := by
    refine sameCycle_of_nat_pow (k := 3) ?_
    simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, hfx, hfz]
    decide
  have h1orb := mkBaseOrbit m12X m12X_fn hfx 1 5 (by omega) (by decide) (by decide)
  have h6orb := mkBaseOrbit m12X m12X_fn hfx 6 5 (by omega) (by decide) (by decide)
  have hdisj : ¬ m12X.SameCycle 1 6 := by
    intro hsc
    have h6mem : (6 : Fin 12) ∈ orbSet m12X 1 := mem_orbSet.mpr hsc
    rw [h1orb.2] at h6mem
    rcases Finset.mem_image.mp h6mem with ⟨k, _, hk⟩
    have hiter : ∀ n v, (m12X^[n]) v = (m12X_fn^[n]) v := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx _
    rw [hiter] at hk
    fin_cases k <;> simp_all [m12X_fn]
  exact ⟨m12X, m12Y, m12Z, 1, 6, hm12X, hm12Y, hm12Z, hxyz, htr,
    by rw [hfz]; decide, by rw [hfz, hfz]; decide, hsc1, h1orb.1,
    by rw [hfz]; decide, h6orb.1, hdisj⟩

private lemma hasSelfEdge_M12_aux (kb : ℕ) :
    HasSelfEdgeAndBlackLeaf (12 + 6 * kb) (5 * (kb + 1)) 5 (kb + 2)
      (Multiset.replicate (4 + 2 * kb) 3)
      (3 ::ₘ 1 ::ₘ Multiset.replicate (4 + 3 * kb) 2) := by
  induction kb with
  | zero => simpa using base_M12
  | succ kb ih =>
    have h := (splice_bridge_6_black_leaf ih).cast
      (by omega : 12 + 6 * kb + 6 = 12 + 6 * (kb + 1))
    convert h using 1
    · ring
    · rw [show 4 + 2 * (kb + 1) = (4 + 2 * kb) + 1 + 1 from by omega,
        Multiset.replicate_succ, Multiset.replicate_succ]
    · rw [show 4 + 3 * (kb + 1) = (4 + 3 * kb) + 1 + 1 + 1 from by omega,
        Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel

/-- Realizes the full 2-parameter `M12` family: `d = 6*(a+b)`, `a = (5a, 5b, 1^{a+b})`,
    `b = (3, 1, 2^{3(a+b)-2})`, `c = (3^{2(a+b)})` for all `a ≥ 1, b ≥ 1`. -/
private lemma realizable_M12_family {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ x y z : Perm (Fin (6 * (a + b))),
      fullCycleType x = (5 * a) ::ₘ (5 * b) ::ₘ Multiset.replicate (a + b) 1 ∧
      fullCycleType y = 3 ::ₘ 1 ::ₘ Multiset.replicate (3 * (a + b) - 2) 2 ∧
      fullCycleType z = Multiset.replicate (2 * (a + b)) 3 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbase := hasSelfEdge_M12_aux (b - 1)
  have hdim1 : 12 + 6 * (b - 1) = 6 * (b + 1) := by omega
  have hbase' : HasSelfEdgeAndBlackLeaf (6 * (b + 1)) (5 * b) 5 (b + 1)
      (Multiset.replicate (2 * (b + 1)) 3)
      (3 ::ₘ 1 ::ₘ Multiset.replicate (3 * (b + 1) - 2) 2) := by
    have h := hbase.cast hdim1
    rw [show 5 * (b - 1 + 1) = 5 * b from by omega,
        show b - 1 + 2 = b + 1 from by omega,
        show 4 + 2 * (b - 1) = 2 * (b + 1) from by omega,
        show 4 + 3 * (b - 1) = 3 * (b + 1) - 2 from by omega] at h
    exact h
  rcases hbase' with ⟨x₁, y₁, z₁, _, u₂, hx₁, hy₁, hz₁, hxyz₁, htr₁, _, _, _, _, hzu2, hoL2, _⟩
  -- Swap (y₁, z₁) -> (z₁⁻¹, y₁⁻¹) so u₂ becomes a white leaf (HasFaceB1)
  have hxyz1s : x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1 := by
    calc x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = (y₁ * z₁ * x₁)⁻¹ := by group
      _ = (x₁⁻¹ * (x₁ * y₁ * z₁) * x₁)⁻¹ := by group
      _ = 1 := by rw [hxyz₁]; group
  have htr1s : Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
    have hsub : Subgroup.closure ({x₁, y₁, z₁} : Set (Perm (Fin (6 * (b + 1))))) ≤
        Subgroup.closure ({x₁⁻¹, z₁⁻¹, y₁⁻¹} : Set (Perm (Fin (6 * (b + 1))))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg <;> rw [hg]
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x₁⁻¹ ∈ ({x₁⁻¹, z₁⁻¹, y₁⁻¹} : Set (Perm (Fin (6 * (b + 1)))))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y₁⁻¹ ∈ ({x₁⁻¹, z₁⁻¹, y₁⁻¹} : Set (Perm (Fin (6 * (b + 1)))))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z₁⁻¹ ∈ ({x₁⁻¹, z₁⁻¹, y₁⁻¹} : Set (Perm (Fin (6 * (b + 1)))))))
    intro i j
    rcases htr₁ i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  have hfx1s : fullCycleType x₁⁻¹ = (5 * b) ::ₘ 5 ::ₘ Multiset.replicate (b + 1) 1 := by
    rw [fullCycleType_inv, hx₁]
  have hfz1s : fullCycleType z₁⁻¹ = 1 ::ₘ 3 ::ₘ Multiset.replicate (3 * (b + 1) - 2) 2 := by
    rw [fullCycleType_inv, hz₁, Multiset.cons_swap]
  have hfy1s : fullCycleType y₁⁻¹ = Multiset.replicate (2 * (b + 1)) 3 := by
    rw [fullCycleType_inv, hy₁]
  by_cases ha1 : a = 1
  · subst ha1
    have hdim_eq : 6 * (b + 1) = 6 * (1 + b) := by omega
    apply realizable_cast hdim_eq
    refine ⟨x₁⁻¹, z₁⁻¹, y₁⁻¹, ?_, ?_, ?_, hxyz1s, htr1s⟩
    · rw [hfx1s, Multiset.cons_swap, show 5 * 1 = 5 by omega, show b + 1 = 1 + b by omega]
    · rw [hfz1s, Multiset.cons_swap, show 3 * (b + 1) - 2 = 3 * (1 + b) - 2 by omega]
    · rw [hfy1s, show 2 * (b + 1) = 2 * (1 + b) by omega]
  · have ha2 : 2 ≤ a := by omega
    have hface : HasFaceB1 (6 * (b + 1)) (5 * b) 5 (b + 1)
        (1 ::ₘ 3 ::ₘ Multiset.replicate (3 * (b + 1) - 2) 2)
        (Multiset.replicate (2 * (b + 1)) 3) := by
      refine ⟨x₁⁻¹, z₁⁻¹, y₁⁻¹, u₂, hxyz1s, htr1s, hfx1s, hfz1s, hfy1s, ?_, ?_⟩
      · rw [oL_inv, (oL_eq_one_iff z₁ u₂).mpr hzu2]
      · have hzinv : z₁⁻¹ u₂ = u₂ := (z₁.symm_apply_eq).mpr hzu2.symm
        rw [hzinv, oL_inv, hoL2]
    set k := a - 1
    have hk1 : 1 ≤ k := by omega
    let b₂_rem : Multiset ℕ := 1 ::ₘ Multiset.replicate (3 * k - 1) 2
    let c₂ : Multiset ℕ := Multiset.replicate (2 * k) 3
    have hmt₂ : HasMultiTree (6 * k) (1 ::ₘ b₂_rem) c₂ := by
      apply universal_multiTree ((1 ::ₘ b₂_rem).card + c₂.card) rfl (by simp)
        (by intro h; have := congrArg Multiset.card h; simp [c₂] at this; omega)
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx1
        · omega
        · rcases Multiset.mem_cons.mp hx1 with rfl | hx2
          · omega
          · rw [(Multiset.mem_replicate.mp hx2).2]; omega
      · intro y hy
        rw [(Multiset.mem_replicate.mp hy).2]; omega
      · simp only [b₂_rem, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
      · simp only [c₂, Multiset.sum_replicate, smul_eq_mul]; omega
      · have hgcd : ((1 ::ₘ b₂_rem) + c₂).gcd = 1 :=
          multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b₂_rem)))
        rw [hgcd, one_mul]
        simp only [b₂_rem, c₂, Multiset.card_cons, Multiset.card_replicate]; omega
    have hglue := glue_face_to_realizable (k₂ := 5 * k)
      (by simp only [b₂_rem, c₂, Multiset.card_cons, Multiset.card_replicate]; omega)
      hface hmt₂
    have hdim_eq : 6 * (b + 1) + 6 * k = 6 * (a + b) := by omega
    apply realizable_cast hdim_eq
    rcases hglue with ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
    refine ⟨x', y', z', ?_, ?_, ?_, hxyz', htr'⟩
    · rw [hfx', Multiset.cons_swap, show 5 + 5 * k = 5 * a by omega,
        show b + 1 + (6 * k - 5 * k) = a + b by omega]
    · rw [hfy']
      dsimp only [b₂_rem]
      rw [show 3 * (a + b) - 2 = (3 * (b + 1) - 2) + (3 * k - 1) + 1 by omega,
        Multiset.replicate_succ, Multiset.replicate_add]
      simp only [← Multiset.singleton_add]; abel
    · rw [hfz']
      dsimp only [c₂]
      rw [← Multiset.replicate_add, show 2 * (b + 1) + 2 * k = 2 * (a + b) by omega]

-- ============================================================================
-- Section 2: The (3, 3) branch (max(L') = 3 and max(F) = 3)
-- ============================================================================

/-- 2-edge gluing in mode `(1, 2)` for `L = (1, 3^a, 2^b₂)` and `F = (3^c₃, 2^e₂)`. -/
private lemma glue_33_mode12 {d f1 f2 s a b2 c3 e2 kb x y : ℕ}
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c3) (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2)
    (hdb : 3 * a + 2 * b2 + 1 = d) (hdc : 3 * c3 + 2 * e2 = d)
    (hsum : (a + b2 + 1) + (c3 + e2) = f1 + f2) (hds : f1 + f2 + s = d)
    (hkb_le : kb ≤ f1 - 2) (hkb_b : kb + 1 ≤ a - 1 + b2) (hkc_c : f1 - 2 - kb ≤ c3 - 1 + e2)
    (hx_le : x ≤ kb) (hx_a : x ≤ a - 1) (hxb : kb ≤ x + b2)
    (hy_le : y ≤ f1 - 2 - kb) (hy_c : y ≤ c3 - 1) (hye : f1 - 2 - kb ≤ y + e2)
    (hmatch : 4 * kb + x + 6 = 2 * f1 + y) :
    ∃ x_p y_p z_p : Perm (Fin d),
      fullCycleType x_p = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y_p = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
      fullCycleType z_p = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
      x_p * y_p * z_p = 1 ∧ Transitive x_p y_p z_p := by
  set kc := f1 - 2 - kb
  set d1 := 3 + 2 * kb + x
  set d2 := d - d1
  have hd1_eq : d1 = 1 + 2 * kc + y := by omega
  have hd1_ge : f1 ≤ d1 := by omega
  have hd2_ge : f2 + 1 ≤ d2 := by omega
  have hd12 : d1 + d2 = d := by omega
  let B1 : Multiset ℕ := Multiset.replicate x 3 + Multiset.replicate (kb - x) 2
  let B2 : Multiset ℕ := Multiset.replicate (a - 1 - x) 3 + Multiset.replicate (b2 - (kb - x)) 2
  let C1 : Multiset ℕ := Multiset.replicate y 3 + Multiset.replicate (kc - y) 2
  let C2 : Multiset ℕ := Multiset.replicate (c3 - 1 - y) 3 + Multiset.replicate (e2 - (kc - y)) 2
  have hB1_pos : ∀ t ∈ B1, 0 < t := by
    intro t ht; rcases Multiset.mem_add.mp ht with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hB2_pos : ∀ t ∈ B2, 0 < t := by
    intro t ht; rcases Multiset.mem_add.mp ht with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hC1_pos : ∀ t ∈ C1, 0 < t := by
    intro t ht; rcases Multiset.mem_add.mp ht with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hC2_pos : ∀ t ∈ C2, 0 < t := by
    intro t ht; rcases Multiset.mem_add.mp ht with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hB1_card : B1.card = kb := by
    rw [show B1.card = x + (kb - x) from by simp only [B1, Multiset.card_add, Multiset.card_replicate]]
    clear * - hx_le; omega
  have hB2_card : B2.card = a - 1 + b2 - kb := by
    rw [show B2.card = (a - 1 - x) + (b2 - (kb - x)) from by simp only [B2, Multiset.card_add, Multiset.card_replicate]]
    clear * - hx_le hx_a hxb; omega
  have hC1_card : C1.card = kc := by
    rw [show C1.card = y + (kc - y) from by simp only [C1, Multiset.card_add, Multiset.card_replicate]]
    clear * - hy_le; omega
  have hC2_card : C2.card = c3 - 1 + e2 - kc := by
    rw [show C2.card = (c3 - 1 - y) + (e2 - (kc - y)) from by simp only [C2, Multiset.card_add, Multiset.card_replicate]]
    clear * - hy_le hy_c hye; omega
  have hB1_sum : B1.sum = 2 * kb + x := by
    rw [show B1.sum = x * 3 + (kb - x) * 2 from by simp only [B1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]]
    clear * - hx_le; omega
  have hB2_sum : B2.sum = d2 - 1 := by
    rw [show B2.sum = (a - 1 - x) * 3 + (b2 - (kb - x)) * 2 from by simp only [B2, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]]
    clear * - ha1 hdb hx_le hx_a hxb hd12 d1 d2; omega
  have hC1_sum : C1.sum = 2 * kc + y := by
    rw [show C1.sum = y * 3 + (kc - y) * 2 from by simp only [C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]]
    clear * - hy_le; omega
  have hC2_sum : C2.sum = d2 - 2 := by
    rw [show C2.sum = (c3 - 1 - y) * 3 + (e2 - (kc - y)) * 2 from by simp only [C2, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]]
    clear * - hc1 hdc hy_le hy_c hye hd1_eq hd12 d1 d2 kc; omega
  have hB2_ne : B2 ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; rw [hB2_card, Multiset.card_zero] at this
    clear * - this hkb_b; omega
  have hT1 : HasMultiTreeEdgeAt d1 (2 ::ₘ 1 ::ₘ B1) (1 ::ₘ C1) 2 1 := by
    apply universal_multiTree_edgeAt d1
      (by simp only [Multiset.card_cons, hB1_card, hC1_card]; clear * - hf1 hkb_le kc; omega)
      (by decide) (by decide) (by decide)
    · intro t ht; rcases Multiset.mem_cons.mp ht with rfl | htb; exact Nat.one_pos; exact hB1_pos t htb
    · exact hC1_pos
    · simp only [Multiset.sum_cons, hB1_sum]; clear * - d1; omega
    · rw [hC1_sum]; clear * - hd1_eq; omega
    · simp only [Multiset.card_cons, hB1_card, hC1_card]; clear * - hf1 hkb_le hd1_ge kc; omega
    · exact Or.inl (Multiset.mem_cons_self 1 B1)
  have hT2_mt : HasMultiTree (d2 - 1) B2 (1 ::ₘ C2) := by
    apply universal_multiTree (B2.card + (1 ::ₘ C2).card) rfl hB2_ne Multiset.cons_ne_zero hB2_pos
    · intro t ht; rcases Multiset.mem_cons.mp ht with rfl | htc; exact Nat.one_pos; exact hC2_pos t htc
    · exact hB2_sum
    · simp only [Multiset.sum_cons, hC2_sum]; clear * - hd2_ge hf2; omega
    · have hgcd : (B2 + (1 ::ₘ C2)).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 1 C2)))
      rw [hgcd, one_mul]; simp only [Multiset.card_cons, hB2_card, hC2_card]
      clear * - ha1 hc1 hf1 hf2 hsum hkb_le hkb_b hkc_c hd2_ge kc; omega
  have hT2 : HasMultiTreeEdgeAt d2 (1 ::ₘ B2) (2 ::ₘ C2) 1 2 :=
    multiTree_to_edge_1v (by decide) (by clear * - hd2_ge hf2; omega)
      (by rw [hB2_card, hC2_card]; clear * - ha1 hc1 hf1 hf2 hsum hkb_le hkb_b hkc_c hd2_ge kc; omega) hT2_mt
  rcases glue_2edge_multiTree hT1 hT2 with ⟨x_p, y_p, z_p, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast hd12
  refine ⟨x_p, y_p, z_p, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have h1 : (1 ::ₘ B1).card + C1.card + 1 = f1 := by
      simp only [Multiset.card_cons, hB1_card, hC1_card]; clear * - hkb_le hf1 kc; omega
    have h2 : B2.card + C2.card + 1 = f2 := by
      rw [hB2_card, hC2_card]; clear * - ha1 hc1 hf1 hf2 hsum hkb_le hkb_b hkc_c kc; omega
    rw [h1, h2]
    have hs_eq : (d1 - f1) + (d2 - f2) = s := by clear * - hd1_ge hd2_ge hd12 hds; omega
    rw [← hs_eq, Multiset.replicate_add]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfy]
    have hb_eq : B1 + B2 = Multiset.replicate (a - 1) 3 + Multiset.replicate b2 2 := by
      dsimp only [B1, B2]
      calc (Multiset.replicate x 3 + Multiset.replicate (kb - x) 2) +
            (Multiset.replicate (a - 1 - x) 3 + Multiset.replicate (b2 - (kb - x)) 2)
          = (Multiset.replicate x 3 + Multiset.replicate (a - 1 - x) 3) +
            (Multiset.replicate (kb - x) 2 + Multiset.replicate (b2 - (kb - x)) 2) := by abel
        _ = Multiset.replicate (a - 1) 3 + Multiset.replicate b2 2 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add,
              show x + (a - 1 - x) = a - 1 by clear * - hx_a; omega,
              show kb - x + (b2 - (kb - x)) = b2 by clear * - hx_le hxb; omega]
    have ha_rep : Multiset.replicate a 3 = 3 ::ₘ Multiset.replicate (a - 1) 3 := by
      rw [← Multiset.replicate_succ, show a - 1 + 1 = a by clear * - ha1; omega]
    rw [Multiset.cons_add, hb_eq, show (2 + 1 : ℕ) = 3 from rfl, ha_rep]
    simp only [← Multiset.singleton_add]; ac_rfl
  · rw [hfz]
    have hc_eq : C1 + C2 = Multiset.replicate (c3 - 1) 3 + Multiset.replicate e2 2 := by
      dsimp only [C1, C2]
      calc (Multiset.replicate y 3 + Multiset.replicate (kc - y) 2) +
            (Multiset.replicate (c3 - 1 - y) 3 + Multiset.replicate (e2 - (kc - y)) 2)
          = (Multiset.replicate y 3 + Multiset.replicate (c3 - 1 - y) 3) +
            (Multiset.replicate (kc - y) 2 + Multiset.replicate (e2 - (kc - y)) 2) := by abel
        _ = Multiset.replicate (c3 - 1) 3 + Multiset.replicate e2 2 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add,
              show y + (c3 - 1 - y) = c3 - 1 by clear * - hy_c; omega,
              show kc - y + (e2 - (kc - y)) = e2 by clear * - hy_le hye kc; omega]
    have hc_rep : Multiset.replicate c3 3 = 3 ::ₘ Multiset.replicate (c3 - 1) 3 := by
      rw [← Multiset.replicate_succ, show c3 - 1 + 1 = c3 by clear * - hc1; omega]
    rw [hc_eq, show (1 + 2 : ℕ) = 3 from rfl, hc_rep]
    simp only [← Multiset.singleton_add]; ac_rfl

/-- 2-edge gluing in mode `(2, 1)` for `L = (1, 3^a, 2^b₂)` and `F = (3^c₃, 2^e₂)`. -/
private lemma glue_33_mode21 {d f1 f2 s a b2 c3 e2 kb x y : ℕ}
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c3) (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2)
    (hdb : 3 * a + 2 * b2 + 1 = d) (hdc : 3 * c3 + 2 * e2 = d)
    (hsum : (a + b2 + 1) + (c3 + e2) = f1 + f2) (hds : f1 + f2 + s = d)
    (hkb_le : kb ≤ f1 - 2) (hkb_b : kb ≤ a - 1 + b2) (hkc_c : f1 - 2 - kb + 1 ≤ c3 - 1 + e2)
    (hx_le : x ≤ kb) (hx_a : x ≤ a - 1) (hxb : kb ≤ x + b2)
    (hy_le : y ≤ f1 - 2 - kb) (hy_c : y ≤ c3 - 1) (hye : f1 - 2 - kb ≤ y + e2)
    (hmatch : 4 * kb + x + 4 = 2 * f1 + y) :
    ∃ x_p y_p z_p : Perm (Fin d),
      fullCycleType x_p = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y_p = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
      fullCycleType z_p = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
      x_p * y_p * z_p = 1 ∧ Transitive x_p y_p z_p := by
  set kc := f1 - 2 - kb
  set d1 := 2 + 2 * kb + x
  set d2 := d - d1
  have hd1_eq : d1 = 2 + 2 * kc + y := by omega
  have hd1_ge : f1 ≤ d1 := by omega
  have hd2_ge : f2 + 1 ≤ d2 := by omega
  have hd12 : d1 + d2 = d := by omega
  let B1 : Multiset ℕ := Multiset.replicate x 3 + Multiset.replicate (kb - x) 2
  let B2 : Multiset ℕ := Multiset.replicate (a - 1 - x) 3 + Multiset.replicate (b2 - (kb - x)) 2
  let C1 : Multiset ℕ := Multiset.replicate y 3 + Multiset.replicate (kc - y) 2
  let C2 : Multiset ℕ := Multiset.replicate (c3 - 1 - y) 3 + Multiset.replicate (e2 - (kc - y)) 2
  have hB1_pos : ∀ t ∈ B1, 0 < t := by
    intro t ht; rcases Multiset.mem_add.mp ht with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hB2_pos : ∀ t ∈ B2, 0 < t := by
    intro t ht; rcases Multiset.mem_add.mp ht with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hC1_pos : ∀ t ∈ C1, 0 < t := by
    intro t ht; rcases Multiset.mem_add.mp ht with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hC2_pos : ∀ t ∈ C2, 0 < t := by
    intro t ht; rcases Multiset.mem_add.mp ht with h | h <;> rw [(Multiset.mem_replicate.mp h).2] <;> decide
  have hB1_card : B1.card = kb := by
    rw [show B1.card = x + (kb - x) from by simp only [B1, Multiset.card_add, Multiset.card_replicate]]
    clear * - hx_le; omega
  have hB2_card : B2.card = a - 1 + b2 - kb := by
    rw [show B2.card = (a - 1 - x) + (b2 - (kb - x)) from by simp only [B2, Multiset.card_add, Multiset.card_replicate]]
    clear * - hx_le hx_a hxb; omega
  have hC1_card : C1.card = kc := by
    rw [show C1.card = y + (kc - y) from by simp only [C1, Multiset.card_add, Multiset.card_replicate]]
    clear * - hy_le; omega
  have hC2_card : C2.card = c3 - 1 + e2 - kc := by
    rw [show C2.card = (c3 - 1 - y) + (e2 - (kc - y)) from by simp only [C2, Multiset.card_add, Multiset.card_replicate]]
    clear * - hy_le hy_c hye; omega
  have hB1_sum : B1.sum = 2 * kb + x := by
    rw [show B1.sum = x * 3 + (kb - x) * 2 from by simp only [B1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]]
    clear * - hx_le; omega
  have hB2_sum : B2.sum = d2 - 2 := by
    rw [show B2.sum = (a - 1 - x) * 3 + (b2 - (kb - x)) * 2 from by simp only [B2, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]]
    clear * - ha1 hdb hx_le hx_a hxb hd12 d1 d2; omega
  have hC1_sum : C1.sum = 2 * kc + y := by
    rw [show C1.sum = y * 3 + (kc - y) * 2 from by simp only [C1, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]]
    clear * - hy_le; omega
  have hC2_sum : C2.sum = d2 - 1 := by
    rw [show C2.sum = (c3 - 1 - y) * 3 + (e2 - (kc - y)) * 2 from by simp only [C2, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]]
    clear * - hc1 hdc hy_le hy_c hye hd1_eq hd12 d1 d2 kc; omega
  have hC2_ne : C2 ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; rw [hC2_card, Multiset.card_zero] at this
    clear * - this hkc_c kc; omega
  have hT1 : HasMultiTreeEdgeAt d1 (1 ::ₘ 1 ::ₘ B1) (2 ::ₘ C1) 1 2 := by
    apply universal_multiTree_edgeAt d1
      (by simp only [Multiset.card_cons, hB1_card, hC1_card]; clear * - hf1 hkb_le kc; omega)
      (by decide) (by decide) (by decide)
    · intro t ht; rcases Multiset.mem_cons.mp ht with rfl | htb; exact Nat.one_pos; exact hB1_pos t htb
    · exact hC1_pos
    · simp only [Multiset.sum_cons, hB1_sum]; clear * - d1; omega
    · rw [hC1_sum]; clear * - hd1_eq; omega
    · simp only [Multiset.card_cons, hB1_card, hC1_card]; clear * - hf1 hkb_le hd1_ge kc; omega
    · exact Or.inl (Multiset.mem_cons_self 1 B1)
  have hT2_mt : HasMultiTree (d2 - 1) (1 ::ₘ B2) C2 := by
    apply universal_multiTree ((1 ::ₘ B2).card + C2.card) rfl Multiset.cons_ne_zero hC2_ne
    · intro t ht; rcases Multiset.mem_cons.mp ht with rfl | htb; exact Nat.one_pos; exact hB2_pos t htb
    · exact hC2_pos
    · simp only [Multiset.sum_cons, hB2_sum]; clear * - hd2_ge hf2; omega
    · exact hC2_sum
    · have hgcd : ((1 ::ₘ B2) + C2).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 B2)))
      rw [hgcd, one_mul]; simp only [Multiset.card_cons, hB2_card, hC2_card]
      clear * - ha1 hc1 hf1 hf2 hsum hkb_le hkb_b hkc_c hd2_ge kc; omega
  have hT2 : HasMultiTreeEdgeAt d2 (2 ::ₘ B2) (1 ::ₘ C2) 2 1 :=
    multiTree_to_edge_w1 (by decide) (by clear * - hd2_ge hf2; omega)
      (by rw [hB2_card, hC2_card]; clear * - ha1 hc1 hf1 hf2 hsum hkb_le hkb_b hkc_c hd2_ge kc; omega) hT2_mt
  rcases glue_2edge_multiTree hT1 hT2 with ⟨x_p, y_p, z_p, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast hd12
  refine ⟨x_p, y_p, z_p, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have h1 : (1 ::ₘ B1).card + C1.card + 1 = f1 := by
      simp only [Multiset.card_cons, hB1_card, hC1_card]; clear * - hkb_le hf1 kc; omega
    have h2 : B2.card + C2.card + 1 = f2 := by
      rw [hB2_card, hC2_card]; clear * - ha1 hc1 hf1 hf2 hsum hkb_le hkb_b hkc_c kc; omega
    rw [h1, h2]
    have hs_eq : (d1 - f1) + (d2 - f2) = s := by clear * - hd1_ge hd2_ge hd12 hds; omega
    rw [← hs_eq, Multiset.replicate_add]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfy]
    have hb_eq : B1 + B2 = Multiset.replicate (a - 1) 3 + Multiset.replicate b2 2 := by
      dsimp only [B1, B2]
      calc (Multiset.replicate x 3 + Multiset.replicate (kb - x) 2) +
            (Multiset.replicate (a - 1 - x) 3 + Multiset.replicate (b2 - (kb - x)) 2)
          = (Multiset.replicate x 3 + Multiset.replicate (a - 1 - x) 3) +
            (Multiset.replicate (kb - x) 2 + Multiset.replicate (b2 - (kb - x)) 2) := by abel
        _ = Multiset.replicate (a - 1) 3 + Multiset.replicate b2 2 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add,
              show x + (a - 1 - x) = a - 1 by clear * - hx_a; omega,
              show kb - x + (b2 - (kb - x)) = b2 by clear * - hx_le hxb; omega]
    have ha_rep : Multiset.replicate a 3 = 3 ::ₘ Multiset.replicate (a - 1) 3 := by
      rw [← Multiset.replicate_succ, show a - 1 + 1 = a by clear * - ha1; omega]
    rw [Multiset.cons_add, hb_eq, show (1 + 2 : ℕ) = 3 from rfl, ha_rep]
    simp only [← Multiset.singleton_add]; ac_rfl
  · rw [hfz]
    have hc_eq : C1 + C2 = Multiset.replicate (c3 - 1) 3 + Multiset.replicate e2 2 := by
      dsimp only [C1, C2]
      calc (Multiset.replicate y 3 + Multiset.replicate (kc - y) 2) +
            (Multiset.replicate (c3 - 1 - y) 3 + Multiset.replicate (e2 - (kc - y)) 2)
          = (Multiset.replicate y 3 + Multiset.replicate (c3 - 1 - y) 3) +
            (Multiset.replicate (kc - y) 2 + Multiset.replicate (e2 - (kc - y)) 2) := by abel
        _ = Multiset.replicate (c3 - 1) 3 + Multiset.replicate e2 2 := by
            rw [← Multiset.replicate_add, ← Multiset.replicate_add,
              show y + (c3 - 1 - y) = c3 - 1 by clear * - hy_c; omega,
              show kc - y + (e2 - (kc - y)) = e2 by clear * - hy_le hye kc; omega]
    have hc_rep : Multiset.replicate c3 3 = 3 ::ₘ Multiset.replicate (c3 - 1) 3 := by
      rw [← Multiset.replicate_succ, show c3 - 1 + 1 = c3 by clear * - hc1; omega]
    rw [hc_eq, show (2 + 1 : ℕ) = 3 from rfl, hc_rep]
    simp only [← Multiset.singleton_add]; ac_rfl

/-- Helper to extract `(x, y)` from `[L(kb), R(kb)]` containing target `T`. -/
private lemma extract_33_xy {a b2 c3 e2 f1 kb T : ℕ}
    (_hkb : kb ≤ f1 - 2) (hkb_b : kb ≤ a - 1 + b2) (hkc_c : f1 - 2 - kb ≤ c3 - 1 + e2)
    (hL : 4 * kb + (kb - b2) + c3 - min (f1 - 2 - kb) (c3 - 1) ≤ T + c3)
    (hR : T + c3 ≤ 4 * kb + min kb (a - 1) + c3 - (f1 - 2 - kb - e2)) :
    ∃ x y : ℕ, x ≤ kb ∧ x ≤ a - 1 ∧ kb ≤ x + b2 ∧
      y ≤ f1 - 2 - kb ∧ y ≤ c3 - 1 ∧ f1 - 2 - kb ≤ y + e2 ∧
      4 * kb + x + c3 = T + c3 + y := by
  set kc := f1 - 2 - kb
  set xlo := kb - b2
  set xhi := min kb (a - 1)
  set ylo := kc - e2
  set yhi := min kc (c3 - 1)
  have hxlo_le : xlo ≤ xhi := by omega
  have hylo_le : ylo ≤ yhi := by omega
  -- Pick x := min xhi (T + yhi - 4 * kb) when 4*kb + xhi <= T + yhi, else pick y := 4*kb + xlo - T
  by_cases h1 : 4 * kb + xhi ≤ T + yhi
  · refine ⟨xhi, 4 * kb + xhi - T, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · refine ⟨T + yhi - 4 * kb, yhi, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Pure arithmetic `(3, 3)` Case 1 (`b2 = 0, c3 = 1`): `M13` or explicit mod-5 2-edge gluing. -/
private lemma realizable_H2_33_case1 {d p q s a b2 c3 e2 : ℕ}
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c3) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s)
    (hdb : 3 * a + 2 * b2 + 1 = d) (hdc : 3 * c3 + 2 * e2 = d)
    (hsum : (a + b2 + 1) + (c3 + e2) = p + q) (hd_eq : p + q + s = d)
    (_hs_b : s + 2 ≤ a + b2 + 1) (_hs_c : s + 2 ≤ c3 + e2)
    (hb20 : b2 = 0) (hc31 : c3 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ha_eq : a = 2 * s := by omega
  have he_eq : e2 = 3 * s - 1 := by omega
  have hpq5 : p + q = 5 * s + 1 := by omega
  by_cases hm13a : p % 5 = 0 ∧ q % 5 = 1
  · have hdim : 6 * (p / 5 + q / 5) + 1 = d := by omega
    have h := realizable_cast hdim (realizable_M13_family (a := p / 5) (b := q / 5) (by omega) (by omega))
    rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, show 5 * (p / 5) = p by omega, show 5 * (q / 5) + 1 = q by omega,
        show p / 5 + q / 5 = s by omega]
    · rw [hfy, hb20, Multiset.replicate_zero, add_zero, show 2 * (p / 5 + q / 5) = a by omega]
    · rw [hfz, hc31, Multiset.replicate_one, Multiset.singleton_add,
        show 3 * (p / 5 + q / 5) - 1 = e2 by omega]
  by_cases hm13b : p % 5 = 1 ∧ q % 5 = 0
  · have hdim : 6 * (q / 5 + p / 5) + 1 = d := by omega
    have h := realizable_cast hdim (realizable_M13_family (a := q / 5) (b := p / 5) (by omega) (by omega))
    rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, Multiset.cons_swap, show 5 * (q / 5) = q by omega, show 5 * (p / 5) + 1 = p by omega,
        show q / 5 + p / 5 = s by omega]
    · rw [hfy, hb20, Multiset.replicate_zero, add_zero, show 2 * (q / 5 + p / 5) = a by omega]
    · rw [hfz, hc31, Multiset.replicate_one, Multiset.singleton_add,
        show 3 * (q / 5 + p / 5) - 1 = e2 by omega]
  have h12 : ∀ {f1 f2 : ℕ}, f1 + f2 = p + q → 3 ≤ f1 → 3 ≤ f2 → f1 % 5 = 3 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
        fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro f1 f2 hff hf1 hf2 hm
    set m := f1 / 5
    have hf1_eq : f1 = 5 * m + 3 := by omega
    exact glue_33_mode12 ha1 hc1 hf1 hf2 hdb hdc (by omega) (by omega)
      (kb := 2 * m) (x := 2 * m) (y := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have h21 : ∀ {f1 f2 : ℕ}, f1 + f2 = p + q → 3 ≤ f1 → 3 ≤ f2 → f1 % 5 = 2 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
        fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro f1 f2 hff hf1 hf2 hm
    set m := f1 / 5
    have hf1_eq : f1 = 5 * m + 2 := by omega
    exact glue_33_mode21 ha1 hc1 hf1 hf2 hdb hdc (by omega) (by omega)
      (kb := 2 * m) (x := 2 * m) (y := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  by_cases hp3m : p % 5 = 3
  · exact h12 rfl hp3 (by omega) hp3m
  by_cases hp2m : p % 5 = 2
  · exact h21 rfl hp3 (by omega) hp2m
  by_cases hq3m : q % 5 = 3
  · rcases h12 (by omega) (by omega) hp3 hq3m with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  · have hq2m : q % 5 = 2 := by omega
    rcases h21 (by omega) (by omega) hp3 hq2m with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩

/-- Pure arithmetic `(3, 3)` Case 2 (`e2 = 0, a = 1`): `M12` or explicit mod-5 2-edge gluing. -/
private lemma realizable_H2_33_case2 {d p q s a b2 c3 e2 : ℕ}
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c3) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s)
    (hdb : 3 * a + 2 * b2 + 1 = d) (hdc : 3 * c3 + 2 * e2 = d)
    (hsum : (a + b2 + 1) + (c3 + e2) = p + q) (hd_eq : p + q + s = d)
    (_hs_b : s + 2 ≤ a + b2 + 1) (_hs_c : s + 2 ≤ c3 + e2)
    (he20 : e2 = 0) (ha1eq : a = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hc_eq : c3 = 2 * s := by omega
  have hb_eq : b2 = 3 * s - 2 := by omega
  have hpq5 : p + q = 5 * s := by omega
  by_cases hm12 : p % 5 = 0 ∧ q % 5 = 0
  · have hdim : 6 * (p / 5 + q / 5) = d := by omega
    have h := realizable_cast hdim (realizable_M12_family (a := p / 5) (b := q / 5) (by omega) (by omega))
    rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, show 5 * (p / 5) = p by omega, show 5 * (q / 5) = q by omega,
        show p / 5 + q / 5 = s by omega]
    · rw [hfy, ha1eq, Multiset.replicate_one, Multiset.singleton_add,
        show 3 * (p / 5 + q / 5) - 2 = b2 by omega, Multiset.cons_swap]
    · rw [hfz, he20, Multiset.replicate_zero, add_zero, show 2 * (p / 5 + q / 5) = c3 by omega]
  have h12 : ∀ {f1 f2 : ℕ}, f1 + f2 = p + q → 3 ≤ f1 → 3 ≤ f2 → f1 % 5 = 1 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
        fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro f1 f2 hff hf1 hf2 hm
    set m := f1 / 5
    have hf1_eq : f1 = 5 * m + 1 := by omega
    have hm1 : 1 ≤ m := by omega
    exact glue_33_mode12 ha1 hc1 hf1 hf2 hdb hdc (by omega) (by omega)
      (kb := 3 * m - 1) (x := 0) (y := 2 * m)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have h21 : ∀ {f1 f2 : ℕ}, f1 + f2 = p + q → 3 ≤ f1 → 3 ≤ f2 → f1 % 5 = 2 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
        fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro f1 f2 hff hf1 hf2 hm
    set m := f1 / 5
    have hf1_eq : f1 = 5 * m + 2 := by omega
    have hm1 : 1 ≤ m := by omega
    exact glue_33_mode21 ha1 hc1 hf1 hf2 hdb hdc (by omega) (by omega)
      (kb := 3 * m) (x := 0) (y := 2 * m)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  by_cases hp1m : p % 5 = 1
  · exact h12 rfl hp3 (by omega) hp1m
  by_cases hp2m : p % 5 = 2
  · exact h21 rfl hp3 (by omega) hp2m
  by_cases hq1m : q % 5 = 1
  · rcases h12 (by omega) (by omega) hp3 hq1m with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  · have hq2m : q % 5 = 2 := by omega
    rcases h21 (by omega) (by omega) hp3 hq2m with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩

/-- Pure arithmetic `(3, 3)` Case 3a (`b2 + c3 - 1 = 1`): explicit mod-5 witnesses. -/
private lemma realizable_H2_33_case3a {d f1 f2 s a b2 c3 e2 : ℕ}
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c3) (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (_hs2 : 2 ≤ s)
    (hdb : 3 * a + 2 * b2 + 1 = d) (hdc : 3 * c3 + 2 * e2 = d)
    (hsum : (a + b2 + 1) + (c3 + e2) = f1 + f2) (hds : f1 + f2 + s = d)
    (hs_b : s + 2 ≤ a + b2 + 1) (_hs_c : s + 2 ≤ c3 + e2)
    (hslack : b2 + c3 - 1 = 1) (hmod : f1 % 5 ≠ 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set m := f1 / 5
  by_cases hr0 : f1 % 5 = 0
  · have hf1_eq : f1 = 5 * m := by omega
    exact glue_33_mode12 ha1 hc1 hf1 hf2 hdb hdc hsum hds
      (kb := 2 * m - 1) (x := 2 * m - 1 - b2) (y := c3 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  by_cases hr3 : f1 % 5 = 3
  · have hf1_eq : f1 = 5 * m + 3 := by omega
    exact glue_33_mode12 ha1 hc1 hf1 hf2 hdb hdc hsum hds
      (kb := 2 * m) (x := 2 * m) (y := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  by_cases hr2 : f1 % 5 = 2
  · have hf1_eq : f1 = 5 * m + 2 := by omega
    exact glue_33_mode21 ha1 hc1 hf1 hf2 hdb hdc hsum hds
      (kb := 2 * m) (x := 2 * m) (y := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · have hf1_eq : f1 = 5 * m + 4 := by omega
    exact glue_33_mode21 ha1 hc1 hf1 hf2 hdb hdc hsum hds
      (kb := 2 * m + 1) (x := 2 * m + 1 - b2) (y := c3 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-- Pure arithmetic `(3, 3)` Case 3b (`a - 1 + e2 = 1`): explicit mod-5 witnesses (`4 ≤ f1`). -/
private lemma realizable_H2_33_case3b {d f1 f2 s a b2 c3 e2 : ℕ}
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c3) (hf1 : 4 ≤ f1) (hf2 : 3 ≤ f2) (_hs2 : 2 ≤ s)
    (hdb : 3 * a + 2 * b2 + 1 = d) (hdc : 3 * c3 + 2 * e2 = d)
    (hsum : (a + b2 + 1) + (c3 + e2) = f1 + f2) (hds : f1 + f2 + s = d)
    (hs_b : s + 2 ≤ a + b2 + 1) (_hs_c : s + 2 ≤ c3 + e2)
    (hslack : a - 1 + e2 = 1) (hmod : f1 % 5 ≠ 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set m := f1 / 5
  by_cases hr1 : f1 % 5 = 1
  · have hf1_eq : f1 = 5 * m + 1 := by omega
    exact glue_33_mode12 ha1 hc1 (by omega) hf2 hdb hdc hsum hds
      (kb := 3 * m - 1) (x := 0) (y := 2 * m)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  by_cases hr3 : f1 % 5 = 3
  · have hf1_eq : f1 = 5 * m + 3 := by omega
    exact glue_33_mode12 ha1 hc1 (by omega) hf2 hdb hdc hsum hds
      (kb := 3 * m) (x := a - 1) (y := 2 * m + 1 - e2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  by_cases hr2 : f1 % 5 = 2
  · have hf1_eq : f1 = 5 * m + 2 := by omega
    exact glue_33_mode21 ha1 hc1 (by omega) hf2 hdb hdc hsum hds
      (kb := 3 * m) (x := 0) (y := 2 * m)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · have hf1_eq : f1 = 5 * m + 4 := by omega
    exact glue_33_mode21 ha1 hc1 (by omega) hf2 hdb hdc hsum hds
      (kb := 3 * m + 1) (x := a - 1) (y := 2 * m + 1 - e2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-- Helper: in Case 4 of `(3, 3)`, `Lf (t + 1) = Rf (t + 1)` cannot occur at an interior point
    `t + 1 < a - 1 + b2` when `2 * q - 6 ≤ Rf (t + 1) < 2 * q - 4`. -/
private lemma case4_no_odd_pin {d p q s a b2 c3 e2 t : ℕ}
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c3) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s)
    (hdb : 3 * a + 2 * b2 + 1 = d) (hdc : 3 * c3 + 2 * e2 = d)
    (hsum : (a + b2 + 1) + (c3 + e2) = p + q) (hd_eq : p + q + s = d)
    (hs_b : s + 2 ≤ a + b2 + 1) (hs_c : s + 2 ≤ c3 + e2)
    (hslack1 : 2 ≤ b2 + c3 - 1) (hslack2 : 2 ≤ a - 1 + e2)
    (ht1_lt_B : t + 1 < a - 1 + b2) (_ht1_le_q : t + 1 ≤ q - 2)
    (hkc_lt_C : q - 2 - (t + 1) < c3 - 1 + e2)
    (hR_ge : 2 * q - 6 + c3 ≤ 4 * (t + 1) + min (t + 1) (a - 1) + c3 - (q - 2 - (t + 1) - e2))
    (hR_lt : 4 * (t + 1) + min (t + 1) (a - 1) + c3 - (q - 2 - (t + 1) - e2) < 2 * q - 4 + c3) :
    4 * (t + 1) + (t + 1 - b2) + c3 - min (q - 2 - (t + 1)) (c3 - 1) ≤ 2 * q - 6 + c3 := by
  omega

/-- Helper: in Case 4 of `(3, 3)`, no crossing gap `Rf t < 2 * q - 6` and `2 * q - 4 < Lf (t + 1)`
    can occur when both slacks `b2 + c3 - 1 ≥ 2` and `a - 1 + e2 ≥ 2`. -/
private lemma case4_no_gap {d p q s a b2 c3 e2 t : ℕ}
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c3) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s)
    (hdb : 3 * a + 2 * b2 + 1 = d) (hdc : 3 * c3 + 2 * e2 = d)
    (hsum : (a + b2 + 1) + (c3 + e2) = p + q) (hd_eq : p + q + s = d)
    (hs_b : s + 2 ≤ a + b2 + 1) (hs_c : s + 2 ≤ c3 + e2)
    (hslack1 : 2 ≤ b2 + c3 - 1) (hslack2 : 2 ≤ a - 1 + e2)
    (ht1_le_B : t + 1 ≤ a - 1 + b2) (ht1_le_q : t + 1 ≤ q - 2)
    (hkc_le_C : q - 2 - t ≤ c3 - 1 + e2)
    (hRt : 4 * t + min t (a - 1) + c3 - (q - 2 - t - e2) < 2 * q - 6 + c3)
    (hLt1 : 2 * q - 4 + c3 < 4 * (t + 1) + (t + 1 - b2) + c3 - min (q - 2 - (t + 1)) (c3 - 1)) :
    False := by
  have hq4 : 4 ≤ q := by clear * - hp3 hpq hs2 hdb hdc hsum hd_eq hs_b hs_c; omega
  set kc1 := q - 2 - (t + 1)
  have hq_kc1 : kc1 + t + 3 = q := by clear * - hq4 ht1_le_q kc1; omega
  have hq2t : q - 2 - t = kc1 + 1 := by clear * - hq_kc1; omega
  rw [hq2t] at hRt hkc_le_C
  have hs1 : 3 ≤ b2 + c3 := by clear * - hc1 hslack1; omega
  have hs2' : 3 ≤ a + e2 := by clear * - ha1 hslack2; omega
  have hB' : t + 2 ≤ a + b2 := by clear * - ha1 ht1_le_B; omega
  have hC' : kc1 + 2 ≤ c3 + e2 := by clear * - hc1 hkc_le_C; omega
  clear hslack1 hslack2 ht1_le_B ht1_le_q hkc_le_C hq2t
  rcases le_total t (a - 1) with h1 | h1 <;>
  rcases le_total kc1 (c3 - 1) with h2 | h2 <;>
  rcases le_total (t + 1) b2 with h3 | h3 <;>
  rcases le_total (kc1 + 1) e2 with h4 | h4
  all_goals
    try rw [Nat.min_eq_left h1] at hRt
    try rw [Nat.min_eq_right h1] at hRt
    try rw [Nat.min_eq_left h2] at hLt1
    try rw [Nat.min_eq_right h2] at hLt1
    try rw [Nat.sub_eq_zero_of_le h3, add_zero] at hLt1
    try rw [Nat.sub_eq_zero_of_le h4, Nat.sub_zero] at hRt
    omega

/-- Pure arithmetic `(3, 3)` Case 4 (`b2 + c3 - 1 ≥ 2` and `a - 1 + e2 ≥ 2`): 1D discrete walk. -/
private lemma realizable_H2_33_case4 {d p q s a b2 c3 e2 : ℕ}
    (ha1 : 1 ≤ a) (hc1 : 1 ≤ c3) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s)
    (hdb : 3 * a + 2 * b2 + 1 = d) (hdc : 3 * c3 + 2 * e2 = d)
    (hsum : (a + b2 + 1) + (c3 + e2) = p + q) (hd_eq : p + q + s = d)
    (hs_b : s + 2 ≤ a + b2 + 1) (hs_c : s + 2 ≤ c3 + e2)
    (hslack1 : 2 ≤ b2 + c3 - 1) (hslack2 : 2 ≤ a - 1 + e2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) ∧
      fullCycleType z = Multiset.replicate c3 3 + Multiset.replicate e2 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hq4 : 4 ≤ q := by omega
  set B0 := a - 1 + b2
  set C0 := c3 - 1 + e2
  set lo := max 0 (q - 2 - C0)
  set hi := min B0 (q - 2)
  have hlohi : lo ≤ hi := by omega
  let Lf : ℕ → ℕ := fun t => 4 * t + (t - b2) + c3 - min (q - 2 - t) (c3 - 1)
  let Rf : ℕ → ℕ := fun t => 4 * t + min t (a - 1) + c3 - (q - 2 - t - e2)
  set T12 := 2 * q - 6
  set T21 := 2 * q - 4
  have hL_lo : Lf lo ≤ T12 + c3 := by dsimp only [Lf]; omega
  have hR_hi : T21 + c3 ≤ Rf hi := by dsimp only [Rf]; omega
  by_cases hlo_ok : T12 + c3 ≤ Rf lo
  · rcases extract_33_xy (a := a) (b2 := b2) (c3 := c3) (e2 := e2) (f1 := q) (kb := lo) (T := T12)
      (by omega) (by omega) (by omega) hL_lo hlo_ok with
      ⟨x, y, hx1, hx2, hx3, hy1, hy2, hy3, hxy⟩
    rcases glue_33_mode12 (f1 := q) (f2 := p) (s := s) ha1 hc1 (by omega) hp3 hdb hdc (by omega) (by omega)
        (by omega) (by omega) (by omega) hx1 hx2 hx3 hy1 hy2 hy3 (by clear * - hq4 hxy; omega) with
      ⟨x_p, y_p, z_p, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x_p, y_p, z_p, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  · push Not at hlo_ok
    rcases exists_max_below (P := fun t => Rf t < T12 + c3) hlohi hlo_ok with
      ⟨t, hlo_t, ht_hi, hRt_lt, hmax_t⟩
    have ht_lt : t < hi := by
      by_contra hge
      have hteq : t = hi := by omega
      rw [hteq] at hRt_lt; omega
    have hRt1_ge : T12 + c3 ≤ Rf (t + 1) := by have := hmax_t ht_lt; omega
    have ht1_le_B : t + 1 ≤ a - 1 + b2 := by omega
    have ht1_le_q : t + 1 ≤ q - 2 := by omega
    have hkc_le_C : q - 2 - t ≤ c3 - 1 + e2 := by omega
    have hkc_lt : q - 2 - (t + 1) + 1 ≤ c3 - 1 + e2 := by omega
    by_cases hL1_21 : Lf (t + 1) ≤ T21 + c3
    · by_cases hR1_21 : T21 + c3 ≤ Rf (t + 1)
      · rcases extract_33_xy (a := a) (b2 := b2) (c3 := c3) (e2 := e2) (f1 := q) (kb := t + 1) (T := T21)
          ht1_le_q ht1_le_B (by omega) hL1_21 hR1_21 with
          ⟨x, y, hx1, hx2, hx3, hy1, hy2, hy3, hxy⟩
        rcases glue_33_mode21 (f1 := q) (f2 := p) (s := s) ha1 hc1 (by omega) hp3 hdb hdc (by omega) (by omega)
            ht1_le_q ht1_le_B hkc_lt
            hx1 hx2 hx3 hy1 hy2 hy3 (by clear * - hq4 hxy; omega) with
          ⟨x_p, y_p, z_p, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x_p, y_p, z_p, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
      · have ht1_lt_B0 : t + 1 < a - 1 + b2 := by
          by_contra hge
          have heq : t + 1 = hi := by omega
          rw [heq] at hR1_21; exact hR1_21 hR_hi
        have hL1_12 : Lf (t + 1) ≤ T12 + c3 :=
          case4_no_odd_pin ha1 hc1 hp3 hpq hs2 hdb hdc hsum hd_eq hs_b hs_c hslack1 hslack2
            ht1_lt_B0 ht1_le_q (by omega)
            (by simpa only [Rf, T12] using hRt1_ge) (by simp only [Rf, T21] at hR1_21; omega)
        rcases extract_33_xy (a := a) (b2 := b2) (c3 := c3) (e2 := e2) (f1 := q) (kb := t + 1) (T := T12)
          ht1_le_q ht1_le_B (by omega) hL1_12 hRt1_ge with
          ⟨x, y, hx1, hx2, hx3, hy1, hy2, hy3, hxy⟩
        rcases glue_33_mode12 (f1 := q) (f2 := p) (s := s) ha1 hc1 (by omega) hp3 hdb hdc (by omega) (by omega)
            ht1_le_q (by omega) (by omega)
            hx1 hx2 hx3 hy1 hy2 hy3 (by clear * - hq4 hxy; omega) with
          ⟨x_p, y_p, z_p, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x_p, y_p, z_p, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
    · exact False.elim (case4_no_gap ha1 hc1 hp3 hpq hs2 hdb hdc hsum hd_eq hs_b hs_c hslack1 hslack2
        ht1_le_B ht1_le_q hkc_le_C
        (by simpa only [Rf, T12] using hRt_lt) (by simp only [Lf, T21] at hL1_21; omega))

/-- Full `(3, 3)` branch solver: dispatches `M13`, `M12`, slack-1 mod-5 families, and the
    slack `≥ 2` 1D discrete walk into `glue_33_mode12` / `glue_33_mode21`. -/
private lemma realizable_H2_33 {d p q s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hsum : b.card + c.card = p + q)
    (hs_b : s + 2 ≤ b.card) (hs_c : s + 2 ≤ c.card)
    (_h1b : 1 ∈ b) (hb1 : b.count 1 = 1) (h1nc : 1 ∉ c)
    (hex_b3 : 3 ∈ b) (hex_c3 : 3 ∈ c)
    (hmax_b : ∀ x ∈ b, x ≤ 3) (hmax_c : ∀ y ∈ c, y ≤ 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set a := b.count 3
  set b2 := b.count 2
  set c3 := c.count 3
  set e2 := c.count 2
  have hb_form : b = 1 ::ₘ (Multiset.replicate a 3 + Multiset.replicate b2 2) := by
    ext k
    simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate]
    by_cases hk1 : k = 1
    · subst hk1; simp [hb1]
    · by_cases hk2 : k = 2
      · subst hk2; simp [b2]
      · by_cases hk3 : k = 3
        · subst hk3; simp [a]
        · have hk0 : b.count k = 0 := Multiset.count_eq_zero.mpr (fun hm => by
            have h1 := hb.1 k hm; have h2 := hmax_b k hm; omega)
          rw [hk0]; simp [hk1, Ne.symm hk2, Ne.symm hk3]
  have hc_form : c = Multiset.replicate c3 3 + Multiset.replicate e2 2 := by
    ext k
    simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases hk2 : k = 2
    · subst hk2; simp [e2]
    · by_cases hk3 : k = 3
      · subst hk3; simp [c3]
      · have hk0 : c.count k = 0 := Multiset.count_eq_zero.mpr (fun hm => by
          have h1 := hc.1 k hm; have h2 := hmax_c k hm
          have hne1 : k ≠ 1 := fun h => h1nc (h ▸ hm)
          omega)
        rw [hk0]; simp [Ne.symm hk2, Ne.symm hk3]
  rw [hb_form, hc_form]
  have ha1 : 1 ≤ a := Multiset.count_pos.mpr hex_b3
  have hc1 : 1 ≤ c3 := Multiset.count_pos.mpr hex_c3
  have hb_card : a + b2 + 1 = b.card := by
    have := congrArg Multiset.card hb_form
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate] at this; omega
  have hc_card : c3 + e2 = c.card := by
    have := congrArg Multiset.card hc_form
    simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
  have hdb : 3 * a + 2 * b2 + 1 = d := by
    have := congrArg Multiset.sum hb_form
    rw [hb.2.1] at this
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
  have hdc : 3 * c3 + 2 * e2 = d := by
    have := congrArg Multiset.sum hc_form
    rw [hc.2.1] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
  have hsum' : (a + b2 + 1) + (c3 + e2) = p + q := by omega
  have hs_b' : s + 2 ≤ a + b2 + 1 := by omega
  have hs_c' : s + 2 ≤ c3 + e2 := by omega
  by_cases hcase1 : b2 = 0 ∧ c3 = 1
  · exact realizable_H2_33_case1 ha1 hc1 hp3 hpq hs2 hdb hdc hsum' hd_eq hs_b' hs_c' hcase1.1 hcase1.2
  by_cases hcase2 : e2 = 0 ∧ a = 1
  · exact realizable_H2_33_case2 ha1 hc1 hp3 hpq hs2 hdb hdc hsum' hd_eq hs_b' hs_c' hcase2.1 hcase2.2
  by_cases hcase3a : b2 + c3 - 1 = 1
  · have hpq_mod : (p + q) % 5 = 3 := by
      rcases (by omega : (b2 = 1 ∧ c3 = 1) ∨ (b2 = 0 ∧ c3 = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    by_cases hp1 : p % 5 ≠ 1
    · exact realizable_H2_33_case3a (f1 := p) (f2 := q) ha1 hc1 hp3 (by omega) hs2 hdb hdc hsum' hd_eq hs_b' hs_c' hcase3a hp1
    · rcases realizable_H2_33_case3a (f1 := q) (f2 := p) ha1 hc1 (by omega) hp3 hs2 hdb hdc (by omega) (by omega) hs_b' hs_c'
          hcase3a (by omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  by_cases hcase3b : a - 1 + e2 = 1
  · have hpq_mod : (p + q) % 5 = 2 := by
      rcases (by omega : (a = 1 ∧ e2 = 1) ∨ (a = 2 ∧ e2 = 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    by_cases hp_ok : 4 ≤ p ∧ p % 5 ≠ 0
    · exact realizable_H2_33_case3b (f1 := p) (f2 := q) ha1 hc1 hp_ok.1 (by omega) hs2 hdb hdc hsum' hd_eq hs_b' hs_c' hcase3b hp_ok.2
    · rcases realizable_H2_33_case3b (f1 := q) (f2 := p) ha1 hc1 (by omega) hp3 hs2 hdb hdc (by omega) (by omega) hs_b' hs_c'
          hcase3b (by omega) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  · exact realizable_H2_33_case4 ha1 hc1 hp3 hpq hs2 hdb hdc hsum' hd_eq hs_b' hs_c' (by omega) (by omega)

-- ============================================================================
-- Section 3: The max ≥ 4 branch (w + v ≥ 7) via opposite-side coprime 2-edge Helly
-- ============================================================================

/-- Sum of a multiset `M` whose non-`2` elements are all `≥ m` (`2 ≤ m`):
    `M.sum ≥ m * M.card - (m - 2) * M.count 2`, written without subtraction. -/
private lemma multiset_sum_ge_of_non2 {M : Multiset ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hge2 : ∀ x ∈ M, 2 ≤ x) (hnon2 : ∀ x ∈ M, x ≠ 2 → m ≤ x) :
    m * M.card ≤ M.sum + (m - 2) * M.count 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
    have ht := ih (fun x hx => hge2 x (Multiset.mem_cons_of_mem hx))
      (fun x hx hne => hnon2 x (Multiset.mem_cons_of_mem hx) hne)
    by_cases ha2 : a = 2
    · subst ha2; simp only [ite_true]; rw [Nat.mul_succ, Nat.mul_succ]; omega
    · have ham : m ≤ a := hnon2 a (Multiset.mem_cons_self a t) ha2
      have hne' : (2 : ℕ) ≠ a := Ne.symm ha2
      simp only [hne', ite_false, add_zero]; rw [Nat.mul_succ]; omega

/-- Parity of a multiset sum equals parity of its odd-element count. -/
private lemma multiset_sum_mod2_eq_odd_card (M : Multiset ℕ) :
    M.sum % 2 = (M.filter Odd).card % 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.filter_cons]
    by_cases ha : Odd a
    · simp only [ha, ite_true, Multiset.card_add, Multiset.card_singleton]
      rcases ha with ⟨k, rfl⟩; omega
    · simp only [ha, ite_false, zero_add]
      have hev : a % 2 = 0 := by
        rcases Nat.even_or_odd a with ⟨k, hk⟩ | ho
        · omega
        · exact absurd ho ha
      omega

/-- Pointwise comparison of equal-length lists implies sum comparison. -/
private lemma list_sum_le_of_getElem_le {A B : List ℕ} (hAB : A.length = B.length)
    (hle : ∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(hAB ▸ hi)) : A.sum ≤ B.sum := by
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      simp only [List.sum_cons]
      have h0 : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have htl : as.sum ≤ bs.sum := ih (Nat.succ.inj hAB) (fun i hi => hle (i + 1) (Nat.succ_lt_succ hi))
      omega

/-- Head Golden Crossing for sorted lists: `minSum L (k + 1) ≤ maxSum L k + L[0]`. -/
private lemma head_golden_crossing {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) ≤ maxSum L k + L[0]'(by omega) := by
  have htake : L.take (k + 1) = L[0]'(by omega) :: (L.tail).take k := by
    cases L with
    | nil => simp at hk
    | cons a t => simp
  rw [minSum, htake, List.sum_cons, maxSum]
  suffices h : ((L.tail).take k).sum ≤ (L.drop (L.length - k)).sum by omega
  have hlen1 : ((L.tail).take k).length = k := by
    rw [List.length_take, List.length_tail]; omega
  have hlen2 : (L.drop (L.length - k)).length = k := by
    rw [List.length_drop]; omega
  apply list_sum_le_of_getElem_le (by omega)
  intro i hi
  rw [hlen1] at hi
  rw [List.getElem_take, List.getElem_tail, List.getElem_drop]
  exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)

/-- Complementary `minSum` bound: when `k1 + k2 + 1 = L.length`,
    `minSum L (k1 + 1) + minSum L (k2 + 1) ≤ L.sum + L[0]`. -/
private lemma minSum_add_minSum_compl_succ {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k1 k2 : ℕ} (hsum_k : k1 + k2 + 1 = L.length) :
    minSum L (k1 + 1) + minSum L (k2 + 1) ≤ L.sum + L[0]'(by omega) := by
  have hk1_lt : k1 < L.length := by omega
  have htake1 : minSum L (k1 + 1) = minSum L k1 + L[k1]'hk1_lt := by
    rw [minSum, minSum, List.take_succ_eq_append_getElem hk1_lt, List.sum_append, List.sum_singleton]
  have hcompl : minSum L k1 + maxSum L (k2 + 1) = L.sum := by
    have h := minSum_add_maxSum_compl L (k := k1) (by omega)
    rwa [show L.length - k1 = k2 + 1 by omega] at h
  -- Compare `L.take (k2 + 1)` vs `L.drop k1`: entry 0 is `L[0]` vs `L[k1]`, entries `1..k2` are `≤`.
  have hstep : minSum L (k2 + 1) + L[k1]'hk1_lt ≤ maxSum L (k2 + 1) + L[0]'(by omega) := by
    rw [minSum, maxSum, show L.length - (k2 + 1) = k1 by omega]
    have hA : L.take (k2 + 1) = L[0]'(by omega) :: (L.tail).take k2 := by
      cases L with
      | nil => simp at hk1_lt
      | cons a t => simp
    have hB : L.drop k1 = L[k1]'hk1_lt :: L.drop (k1 + 1) := by
      rw [List.drop_eq_getElem_cons hk1_lt]
    rw [hA, hB, List.sum_cons, List.sum_cons]
    suffices h : ((L.tail).take k2).sum ≤ (L.drop (k1 + 1)).sum by omega
    have hlen1 : ((L.tail).take k2).length = k2 := by
      rw [List.length_take, List.length_tail]; omega
    have hlen2 : (L.drop (k1 + 1)).length = k2 := by
      rw [List.length_drop]; omega
    apply list_sum_le_of_getElem_le (by omega)
    intro i hi
    rw [hlen1] at hi
    rw [List.getElem_take, List.getElem_tail, List.getElem_drop]
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
  omega

/-- Lower bound on `minSum L k` for lists with elements `≥ 2`. -/
private lemma minSum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ minSum L k := by
  have hlen : (L.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  have htake2 : ∀ x ∈ L.take k, 2 ≤ x := fun x hx => h2 x (List.mem_of_mem_take hx)
  have hsum : ∀ (A : List ℕ), (∀ x ∈ A, 2 ≤ x) → 2 * A.length ≤ A.sum := by
    intro A hA
    induction A with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have := hA a (by simp)
      have := ih (fun x hx => hA x (by simp [hx]))
      omega
  have := hsum (L.take k) htake2
  rw [hlen] at this; exact this

/-- Sorted prefix of length `r` contains `Multiset.replicate t 2` whenever `t ≤ r` and
    `t ≤ L.count 2` and all elements of `L` are `≥ 2`. -/
private lemma replicate_two_le_take_sorted {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (h2 : ∀ x ∈ L, 2 ≤ x) {r t : ℕ} (hr : r ≤ L.length) (ht_r : t ≤ r) (ht_c : t ≤ L.count 2) :
    Multiset.replicate t 2 ≤ ((L.take r : List ℕ) : Multiset ℕ) := by
  have htake_eq : L.take t = List.replicate t 2 := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_replicate, Nat.min_eq_left (by omega)]
    · intro i hi1 hi2
      rw [List.getElem_take, List.getElem_replicate]
      have hi_lt : i < L.length := by rw [List.length_replicate] at hi2; omega
      have hge : 2 ≤ L[i]'hi_lt := h2 _ (List.getElem_mem hi_lt)
      by_contra hne
      have hgt : 3 ≤ L[i]'hi_lt := by omega
      have hdrop_ne2 : ∀ x ∈ L.drop i, x ≠ 2 := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        rw [List.length_drop] at hj
        rw [List.getElem_drop]
        have := list_getElem_mono_of_pairwise hsort (show i ≤ i + j by omega) (by omega)
        omega
      have hcnt_drop : (L.drop i).count 2 = 0 := List.count_eq_zero.mpr (fun hm => hdrop_ne2 2 hm rfl)
      have hcnt_split : L.count 2 = (L.take i).count 2 + (L.drop i).count 2 := by
        conv_lhs => rw [← List.take_append_drop i L]
        exact List.count_append
      have hcnt_take : (L.take i).count 2 ≤ i := by
        calc (L.take i).count 2 ≤ (L.take i).length := List.count_le_length
          _ = i := by rw [List.length_take, Nat.min_eq_left (by omega)]
      rw [List.length_replicate] at hi2
      omega
  have hsub : (L.take t : Multiset ℕ) ≤ (L.take r : Multiset ℕ) := by
    have hsplit : L.take r = L.take t ++ (L.take r).drop t := by
      have ht_eq : (L.take r).take t = L.take t := by rw [List.take_take, Nat.min_eq_left ht_r]
      rw [← ht_eq]
      exact (List.take_append_drop t (L.take r)).symm
    rw [hsplit, ← Multiset.coe_add]
    exact Multiset.le_add_right _ _
  rwa [htake_eq, Multiset.coe_replicate] at hsub

/-- Opposite-side coprime reservation `(rB, rC)` with R1-preferring min-odd selection. -/
private lemma exists_opposite_coprime_res {d p q s w v : ℕ} {Bp0 Cp0 : Multiset ℕ}
    (hp3 : 3 ≤ p) (_hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hBp_bounds : ∀ x ∈ Bp0, 2 ≤ x ∧ x ≤ w) (hCp_bounds : ∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + Bp0.sum = d) (hC_sum : v + Cp0.sum = d)
    (hsum : (Bp0.card + 2) + (Cp0.card + 1) = p + q)
    (hs_b : s + 2 ≤ Bp0.card + 2) (hs_c : s + 2 ≤ Cp0.card + 1)
    (hodd3 : 3 ≤ ((1 ::ₘ w ::ₘ Bp0).filter Odd).card + ((v ::ₘ Cp0).filter Odd).card)
    (hp_cond : (1 ::ₘ w ::ₘ Bp0).count 2 + (v ::ₘ Cp0).count 2 + 2 ≤ p ∨
      2 * (1 ::ₘ w ::ₘ Bp0).count 2 + 4 ≤ p ∨
      (Odd p ∧ 2 * (v ::ₘ Cp0).count 2 + 2 ≤ p) ∨
      (Even p ∧ 2 * (v ::ₘ Cp0).count 2 + 4 ≤ p)) :
    ∃ (rB rC : ℕ) (Bp Cp : Multiset ℕ),
      Bp0 = rB ::ₘ Bp ∧ Cp0 = rC ::ₘ Cp ∧
      2 ≤ rB ∧ rB ≤ w ∧ 2 ≤ rC ∧ rC ≤ v ∧
      rB ≤ s + 2 ∧ rC ≤ s + 2 ∧
      rB ≤ v + 2 * (p - 3) ∧ rC ≤ w + 2 * (p - 3) ∧
      ((Odd rB ∧ rC = 2 ∧ (5 ≤ rB → rB - 2 ≤ Cp.count 2)) ∨
       (rB = 2 ∧ Odd rC ∧ (5 ≤ rC → rC - 3 ≤ Bp.count 2) ∧
        (∀ x ∈ Bp, Odd x → 2 ∈ Cp → rC < x))) := by
  have hd_ge_3s4 : 3 * s + 4 ≤ d := by omega
  -- Step 1: `2 ∈ Bp0 ∨ 2 ∈ Cp0`
  have h2_mem : 2 ∈ Bp0 ∨ 2 ∈ Cp0 := by
    by_contra hno2
    push Not at hno2
    have hB3 : 3 * Bp0.card ≤ Bp0.sum := by
      have := multiset_sum_ge_mul_card (s := Bp0) (m := 3) (fun x hx => by
        have := hBp_bounds x hx; have hne : x ≠ 2 := fun h => hno2.1 (h ▸ hx); omega)
      omega
    have hC3 : 3 * Cp0.card ≤ Cp0.sum := by
      have := multiset_sum_ge_mul_card (s := Cp0) (m := 3) (fun y hy => by
        have := hCp_bounds y hy; have hne : y ≠ 2 := fun h => hno2.2 (h ▸ hy); omega)
      omega
    omega
  -- Step 2: `∃ u ∈ Bp0, Odd u` or `∃ u ∈ Cp0, Odd u`
  have hodd_mem : (∃ x ∈ Bp0, Odd x) ∨ (∃ y ∈ Cp0, Odd y) := by
    by_contra hno_odd
    push Not at hno_odd
    have hB_filt : Bp0.filter Odd = 0 := Multiset.filter_eq_nil.mpr (fun x hx => by
      simp [hno_odd.1 x hx])
    have hC_filt : Cp0.filter Odd = 0 := Multiset.filter_eq_nil.mpr (fun y hy => by
      simp [hno_odd.2 y hy])
    have hmod_b := multiset_sum_mod2_eq_odd_card (1 ::ₘ w ::ₘ Bp0)
    have hmod_c := multiset_sum_mod2_eq_odd_card (v ::ₘ Cp0)
    have hsb_d : (1 ::ₘ w ::ₘ Bp0).sum = d := by simp only [Multiset.sum_cons]; omega
    have hsc_d : (v ::ₘ Cp0).sum = d := by simp only [Multiset.sum_cons]; omega
    rw [hsb_d] at hmod_b; rw [hsc_d] at hmod_c
    simp only [Multiset.filter_cons, hB_filt, hC_filt] at hodd3 hmod_b hmod_c
    have ho1 : Odd (1 : ℕ) := ⟨0, rfl⟩
    by_cases hw_o : Odd w <;> by_cases hv_o : Odd v <;>
      simp only [ho1, hw_o, hv_o, ite_true, ite_false,
        Multiset.card_add, Multiset.card_singleton, Multiset.card_zero] at hodd3 hmod_b hmod_c <;> omega
  -- Step 3: Kill both same-side cases (`∀ x ∈ Bp0, 4 ≤ x` and `∀ y ∈ Cp0, 4 ≤ y`)
  have hnot_B4 : ¬ (∀ x ∈ Bp0, 4 ≤ x) := by
    intro hB4
    have hBp_ne : Bp0 ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hs_b; omega
    rcases Multiset.exists_mem_of_ne_zero hBp_ne with ⟨x0, hx0⟩
    have hw4 : 4 ≤ w := by have := hB4 x0 hx0; have := (hBp_bounds x0 hx0).2; omega
    have hB_sum4 : 4 * Bp0.card ≤ Bp0.sum := by
      have := multiset_sum_ge_mul_card hB4; omega
    have hC_sum2 : 2 * Cp0.card ≤ Cp0.sum := by
      have := multiset_sum_ge_mul_card (fun y hy => (hCp_bounds y hy).1); omega
    omega
  have hnot_C4 : ¬ (∀ y ∈ Cp0, 4 ≤ y) := by
    intro hC4
    have hCp_ne : Cp0 ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hs_c; omega
    rcases Multiset.exists_mem_of_ne_zero hCp_ne with ⟨y0, hy0⟩
    have hv4 : 4 ≤ v := by have := hC4 y0 hy0; have := (hCp_bounds y0 hy0).2; omega
    have hC_sum4 : 4 * Cp0.card ≤ Cp0.sum := by
      have := multiset_sum_ge_mul_card hC4; omega
    have hB_sum2 : 2 * Bp0.card ≤ Bp0.sum := by
      have := multiset_sum_ge_mul_card (fun x hx => (hBp_bounds x hx).1); omega
    omega
  -- Helper: minimum odd element of a multiset when nonempty
  have hmin_odd : ∀ (M : Multiset ℕ), (∃ x ∈ M, Odd x) →
      ∃ u ∈ M, Odd u ∧ ∀ x ∈ M, Odd x → u ≤ x := by
    intro M ⟨x, hx, hxo⟩
    have hne : M.filter Odd ≠ 0 :=
      multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hx, hxo⟩)
    rcases multiset_min_exists hne with ⟨u, hu, humin⟩
    rcases Multiset.mem_filter.mp hu with ⟨huM, huo⟩
    exact ⟨u, huM, huo, fun y hy hyo => humin y (Multiset.mem_filter.mpr ⟨hy, hyo⟩)⟩
  -- Helper: count 2 simplifications
  have hcnt_b : (1 ::ₘ w ::ₘ Bp0).count 2 = Bp0.count 2 := by
    simp only [Multiset.count_cons, show (2 : ℕ) ≠ 1 by omega,
      show (2 : ℕ) ≠ w by omega, ite_false, add_zero]
  have hcnt_c : (v ::ₘ Cp0).count 2 = Cp0.count 2 := by
    simp only [Multiset.count_cons, show (2 : ℕ) ≠ v by omega, ite_false, add_zero]
  rw [hcnt_b, hcnt_c] at hp_cond
  -- Step 4: Construct opposite-side reservation (prefer R1 when both available and uB ≤ uC)
  have hex_opp : (2 ∈ Cp0 ∧ ∃ x ∈ Bp0, Odd x) ∨ (2 ∈ Bp0 ∧ ∃ y ∈ Cp0, Odd y) := by
    by_contra hneither
    push Not at hneither
    rcases h2_mem with h2B | h2C
    · have hnoC : ∀ y ∈ Cp0, ¬ Odd y := hneither.2 h2B
      rcases hodd_mem with ⟨xB, hxB, hxBo⟩ | ⟨yC, hyC, hyCo⟩
      · have hno2C : 2 ∉ Cp0 := fun h => hneither.1 h xB hxB hxBo
        exact hnot_C4 (fun y hy => by
          have hy2 := (hCp_bounds y hy).1
          have hne2 : y ≠ 2 := fun h => hno2C (h ▸ hy)
          have hev : Even y := Nat.even_or_odd y |>.resolve_right (hnoC y hy)
          rcases hev with ⟨k, hk⟩; omega)
      · exact hnoC yC hyC hyCo
    · have hnoB : ∀ x ∈ Bp0, ¬ Odd x := hneither.1 h2C
      rcases hodd_mem with ⟨xB, hxB, hxBo⟩ | ⟨yC, hyC, hyCo⟩
      · exact hnoB xB hxB hxBo
      · have hno2B : 2 ∉ Bp0 := fun h => hneither.2 h yC hyC hyCo
        exact hnot_B4 (fun x hx => by
          have hx2 := (hBp_bounds x hx).1
          have hne2 : x ≠ 2 := fun h => hno2B (h ▸ hx)
          have hev : Even x := Nat.even_or_odd x |>.resolve_right (hnoB x hx)
          rcases hev with ⟨k, hk⟩; omega)
  -- R1 constructor: rB = uB (min odd in Bp0), rC = 2 ∈ Cp0, with all odds in Bp0 ∪ Cp0 ≥ uB (if 2 ∈ Bp0)
  have hbuild_R1 : ∀ (h2C : 2 ∈ Cp0) (uB : ℕ) (huB_mem : uB ∈ Bp0) (huB_odd : Odd uB)
      (huB_minB : ∀ x ∈ Bp0, Odd x → uB ≤ x)
      (huB_minC : 2 ∈ Bp0 → ∀ y ∈ Cp0, Odd y → uB ≤ y),
      ∃ (rB rC : ℕ) (Bp Cp : Multiset ℕ),
        Bp0 = rB ::ₘ Bp ∧ Cp0 = rC ::ₘ Cp ∧
        2 ≤ rB ∧ rB ≤ w ∧ 2 ≤ rC ∧ rC ≤ v ∧
        rB ≤ s + 2 ∧ rC ≤ s + 2 ∧
        rB ≤ v + 2 * (p - 3) ∧ rC ≤ w + 2 * (p - 3) ∧
        ((Odd rB ∧ rC = 2 ∧ (5 ≤ rB → rB - 2 ≤ Cp.count 2)) ∨
         (rB = 2 ∧ Odd rC ∧ (5 ≤ rC → rC - 3 ≤ Bp.count 2) ∧
          (∀ x ∈ Bp, Odd x → 2 ∈ Cp → rC < x))) := by
    intro h2C uB huB_mem huB_odd huB_minB huB_minC
    set Bp := Bp0.erase uB
    set Cp := Cp0.erase 2
    have hBp_eq : Bp0 = uB ::ₘ Bp := (Multiset.cons_erase huB_mem).symm
    have hCp_eq : Cp0 = 2 ::ₘ Cp := (Multiset.cons_erase h2C).symm
    have huB_bd := hBp_bounds uB huB_mem
    have hBp_card : Bp.card + 1 = Bp0.card := by
      have := congrArg Multiset.card hBp_eq; simp only [Multiset.card_cons] at this; omega
    have hCp_card : Cp.card + 1 = Cp0.card := by
      have := congrArg Multiset.card hCp_eq; simp only [Multiset.card_cons] at this; omega
    have hBp_sum : uB + Bp.sum = Bp0.sum := by
      have := congrArg Multiset.sum hBp_eq; simp only [Multiset.sum_cons] at this; omega
    have hCp_sum : 2 + Cp.sum = Cp0.sum := by
      have := congrArg Multiset.sum hCp_eq; simp only [Multiset.sum_cons] at this; omega
    have hB_ge2 : 2 * Bp.card ≤ Bp.sum := by
      have := multiset_sum_ge_mul_card (s := Bp) (m := 2) (fun x hx => (hBp_bounds x (Multiset.mem_of_mem_erase hx)).1)
      omega
    have hC_ge2 : 2 * Cp.card ≤ Cp.sum := by
      have := multiset_sum_ge_mul_card (s := Cp) (m := 2) (fun y hy => (hCp_bounds y (Multiset.mem_of_mem_erase hy)).1)
      omega
    have huB_le_s2 : uB ≤ s + 2 := by omega
    have hcntB_eq : Bp0.count 2 = Bp.count 2 := by
      rw [hBp_eq, Multiset.count_cons, if_neg (show (2 : ℕ) ≠ uB by rcases huB_odd with ⟨k, rfl⟩; omega), add_zero]
    have hcntC_eq : Cp0.count 2 = Cp.count 2 + 1 := by
      rw [hCp_eq, Multiset.count_cons_self]
    have hbound5 : 5 ≤ uB → uB ≤ v + 2 * (p - 3) ∧ uB - 2 ≤ Cp.count 2 := by
      intro huB5
      have hBp_non2 : ∀ x ∈ Bp, x ≠ 2 → 4 ≤ x := by
        intro x hx hne2
        have hx2 := (hBp_bounds x (Multiset.mem_of_mem_erase hx)).1
        rcases Nat.even_or_odd x with ⟨k, hk⟩ | hxo
        · omega
        · have := huB_minB x (Multiset.mem_of_mem_erase hx) hxo; omega
      have hBp_sum4 := multiset_sum_ge_of_non2 (M := Bp) (m := 4) (by omega)
        (fun x hx => (hBp_bounds x (Multiset.mem_of_mem_erase hx)).1) hBp_non2
      have hBp_sum3 := multiset_sum_ge_of_non2 (M := Bp) (m := 3) (by omega)
        (fun x hx => (hBp_bounds x (Multiset.mem_of_mem_erase hx)).1)
        (fun x hx hne2 => by have := hBp_non2 x hx hne2; omega)
      -- First rule out 2 ∉ Bp0: then Bp.count 2 = 0 => 4*Bp.card ≤ Bp.sum => 4*uB + 2*v ≤ 18, impossible!
      have h2B_must : 2 ∈ Bp0 := by
        by_contra hno2B
        have hcnt0 : Bp.count 2 = 0 := by
          have h0 : Bp0.count 2 = 0 := Multiset.count_eq_zero.mpr hno2B
          omega
        rw [hcnt0] at hBp_sum4; omega
      have hCp_non2 : ∀ y ∈ Cp, y ≠ 2 → 4 ≤ y := by
        intro y hy hne2
        have hy2 := (hCp_bounds y (Multiset.mem_of_mem_erase hy)).1
        rcases Nat.even_or_odd y with ⟨k, hk⟩ | hyo
        · omega
        · have := huB_minC h2B_must y (Multiset.mem_of_mem_erase hy) hyo; omega
      have hCp_sum4 := multiset_sum_ge_of_non2 (M := Cp) (m := 4) (by omega)
        (fun y hy => (hCp_bounds y (Multiset.mem_of_mem_erase hy)).1) hCp_non2
      have hCp_sum3 := multiset_sum_ge_of_non2 (M := Cp) (m := 3) (by omega)
        (fun y hy => (hCp_bounds y (Multiset.mem_of_mem_erase hy)).1)
        (fun y hy hne2 => by have := hCp_non2 y hy hne2; omega)
      -- From 2*L + F (with Cp_sum4 and Cp.card ≥ s): 2*uB + v ≤ 2*Cp.count 2 + 7
      have h_uB_f2 : 2 * uB + v ≤ 2 * Cp.count 2 + 7 := by omega
      -- From L (with Bp_sum4 and Bp.card ≥ s - 1) + 2*F: 4*uB + 2*v ≤ 4*Bp.count 2 + 18
      have h_uB_l2 : 4 * uB + 2 * v ≤ 4 * Bp.count 2 + 18 := by omega
      -- From L (Bp_sum3) + F (Cp_sum3): 2*uB + v ≤ Bp.count 2 + Cp.count 2 + 8
      have h_uB_sum : 2 * uB + v ≤ Bp.count 2 + Cp.count 2 + 8 := by omega
      have h2u_p : 2 * uB + v ≤ p + 5 := by
        rcases hp_cond with h1 | h2 | ⟨_, h3⟩ | ⟨_, h4⟩ <;> omega
      exact ⟨by omega, by omega⟩
    have huB_vp : uB ≤ v + 2 * (p - 3) := by
      by_cases huB5 : 5 ≤ uB
      · exact (hbound5 huB5).1
      · rcases huB_odd with ⟨k, rfl⟩; omega
    refine ⟨uB, 2, Bp, Cp, hBp_eq, hCp_eq, huB_bd.1, huB_bd.2, by omega, by omega,
      huB_le_s2, by omega, huB_vp, by omega, Or.inl ⟨huB_odd, rfl, fun h5 => (hbound5 h5).2⟩⟩
  -- R2 constructor: rB = 2 ∈ Bp0, rC = uC (min odd in Cp0), with all odds in Bp0 strictly > uC when 2 ∈ Cp0
  have hbuild_R2 : ∀ (h2B : 2 ∈ Bp0) (uC : ℕ) (huC_mem : uC ∈ Cp0) (huC_odd : Odd uC)
      (huC_minC : ∀ y ∈ Cp0, Odd y → uC ≤ y)
      (huC_ltB : 2 ∈ Cp0 → ∀ x ∈ Bp0, Odd x → uC < x),
      ∃ (rB rC : ℕ) (Bp Cp : Multiset ℕ),
        Bp0 = rB ::ₘ Bp ∧ Cp0 = rC ::ₘ Cp ∧
        2 ≤ rB ∧ rB ≤ w ∧ 2 ≤ rC ∧ rC ≤ v ∧
        rB ≤ s + 2 ∧ rC ≤ s + 2 ∧
        rB ≤ v + 2 * (p - 3) ∧ rC ≤ w + 2 * (p - 3) ∧
        ((Odd rB ∧ rC = 2 ∧ (5 ≤ rB → rB - 2 ≤ Cp.count 2)) ∨
         (rB = 2 ∧ Odd rC ∧ (5 ≤ rC → rC - 3 ≤ Bp.count 2) ∧
          (∀ x ∈ Bp, Odd x → 2 ∈ Cp → rC < x))) := by
    intro h2B uC huC_mem huC_odd huC_minC huC_ltB
    set Bp := Bp0.erase 2
    set Cp := Cp0.erase uC
    have hBp_eq : Bp0 = 2 ::ₘ Bp := (Multiset.cons_erase h2B).symm
    have hCp_eq : Cp0 = uC ::ₘ Cp := (Multiset.cons_erase huC_mem).symm
    have huC_bd := hCp_bounds uC huC_mem
    have hBp_card : Bp.card + 1 = Bp0.card := by
      have := congrArg Multiset.card hBp_eq; simp only [Multiset.card_cons] at this; omega
    have hCp_card : Cp.card + 1 = Cp0.card := by
      have := congrArg Multiset.card hCp_eq; simp only [Multiset.card_cons] at this; omega
    have hBp_sum : 2 + Bp.sum = Bp0.sum := by
      have := congrArg Multiset.sum hBp_eq; simp only [Multiset.sum_cons] at this; omega
    have hCp_sum : uC + Cp.sum = Cp0.sum := by
      have := congrArg Multiset.sum hCp_eq; simp only [Multiset.sum_cons] at this; omega
    have hB_ge2 : 2 * Bp.card ≤ Bp.sum := by
      have := multiset_sum_ge_mul_card (s := Bp) (m := 2) (fun x hx => (hBp_bounds x (Multiset.mem_of_mem_erase hx)).1)
      omega
    have hC_ge2 : 2 * Cp.card ≤ Cp.sum := by
      have := multiset_sum_ge_mul_card (s := Cp) (m := 2) (fun y hy => (hCp_bounds y (Multiset.mem_of_mem_erase hy)).1)
      omega
    have huC_le_s2 : uC ≤ s + 2 := by omega
    have hcntB_eq : Bp0.count 2 = Bp.count 2 + 1 := by
      rw [hBp_eq, Multiset.count_cons_self]
    have hcntC_eq : Cp0.count 2 = Cp.count 2 := by
      rw [hCp_eq, Multiset.count_cons, if_neg (show (2 : ℕ) ≠ uC by rcases huC_odd with ⟨k, rfl⟩; omega), add_zero]
    have hbound5 : 5 ≤ uC → uC ≤ w + 2 * (p - 3) ∧ uC - 3 ≤ Bp.count 2 := by
      intro huC5
      have hCp_non2 : ∀ y ∈ Cp, y ≠ 2 → 4 ≤ y := by
        intro y hy hne2
        have hy2 := (hCp_bounds y (Multiset.mem_of_mem_erase hy)).1
        rcases Nat.even_or_odd y with ⟨k, hk⟩ | hyo
        · omega
        · have := huC_minC y (Multiset.mem_of_mem_erase hy) hyo; omega
      have hCp_sum4 := multiset_sum_ge_of_non2 (M := Cp) (m := 4) (by omega)
        (fun y hy => (hCp_bounds y (Multiset.mem_of_mem_erase hy)).1) hCp_non2
      have hCp_sum3 := multiset_sum_ge_of_non2 (M := Cp) (m := 3) (by omega)
        (fun y hy => (hCp_bounds y (Multiset.mem_of_mem_erase hy)).1)
        (fun y hy hne2 => by have := hCp_non2 y hy hne2; omega)
      have h2C_must : 2 ∈ Cp0 := by
        by_contra hno2C
        have hcnt0 : Cp.count 2 = 0 := by
          have h0 : Cp0.count 2 = 0 := Multiset.count_eq_zero.mpr hno2C
          omega
        rw [hcnt0] at hCp_sum4; omega
      have hBp_non2 : ∀ x ∈ Bp, x ≠ 2 → 4 ≤ x := by
        intro x hx hne2
        have hx2 := (hBp_bounds x (Multiset.mem_of_mem_erase hx)).1
        rcases Nat.even_or_odd x with ⟨k, hk⟩ | hxo
        · omega
        · have := huC_ltB h2C_must x (Multiset.mem_of_mem_erase hx) hxo; omega
      have hBp_sum4 := multiset_sum_ge_of_non2 (M := Bp) (m := 4) (by omega)
        (fun x hx => (hBp_bounds x (Multiset.mem_of_mem_erase hx)).1) hBp_non2
      have hBp_sum3 := multiset_sum_ge_of_non2 (M := Bp) (m := 3) (by omega)
        (fun x hx => (hBp_bounds x (Multiset.mem_of_mem_erase hx)).1)
        (fun x hx hne2 => by have := hBp_non2 x hx hne2; omega)
      have h_uC_l2 : 4 * uC + 2 * w ≤ 4 * Bp.count 2 + 18 := by omega
      have h_uC_f2 : 4 * uC + 2 * w ≤ 4 * Cp.count 2 + 14 := by omega
      have h_uC_sum : 2 * uC + w ≤ Bp.count 2 + Cp.count 2 + 8 := by omega
      have h2u_p : 2 * uC + w ≤ p + 5 := by
        rcases hp_cond with h1 | h2 | ⟨_, h3⟩ | ⟨_, h4⟩ <;> omega
      exact ⟨by omega, by omega⟩
    have huC_wp : uC ≤ w + 2 * (p - 3) := by
      by_cases huC5 : 5 ≤ uC
      · exact (hbound5 huC5).1
      · rcases huC_odd with ⟨k, rfl⟩; omega
    refine ⟨2, uC, Bp, Cp, hBp_eq, hCp_eq, by omega, by omega, huC_bd.1, huC_bd.2,
      by omega, huC_le_s2, by omega, huC_wp,
      Or.inr ⟨rfl, huC_odd, fun h5 => (hbound5 h5).2, fun x hx hxo h2c =>
        huC_ltB (Multiset.mem_of_mem_erase h2c) x (Multiset.mem_of_mem_erase hx) hxo⟩⟩
  -- Step 5: Dispatch between R1 and R2
  by_cases hR1_avail : 2 ∈ Cp0 ∧ ∃ x ∈ Bp0, Odd x
  · rcases hmin_odd Bp0 hR1_avail.2 with ⟨uB, huB_mem, huB_odd, huB_minB⟩
    by_cases hR2_avail : 2 ∈ Bp0 ∧ ∃ y ∈ Cp0, Odd y
    · rcases hmin_odd Cp0 hR2_avail.2 with ⟨uC, huC_mem, huC_odd, huC_minC⟩
      by_cases hle : uB ≤ uC
      · exact hbuild_R1 hR1_avail.1 uB huB_mem huB_odd huB_minB
          (fun _ y hy hyo => le_trans hle (huC_minC y hy hyo))
      · exact hbuild_R2 hR2_avail.1 uC huC_mem huC_odd huC_minC
          (fun _ x hx hxo => by have := huB_minB x hx hxo; omega)
    · exact hbuild_R1 hR1_avail.1 uB huB_mem huB_odd huB_minB (fun h2B y hy hyo =>
        False.elim (hR2_avail ⟨h2B, y, hy, hyo⟩))
  · have hR2_avail : 2 ∈ Bp0 ∧ ∃ y ∈ Cp0, Odd y := hex_opp.resolve_left hR1_avail
    rcases hmin_odd Cp0 hR2_avail.2 with ⟨uC, huC_mem, huC_odd, huC_minC⟩
    exact hbuild_R2 hR2_avail.1 uC huC_mem huC_odd huC_minC (fun h2C x hx hxo =>
      False.elim (hR1_avail ⟨h2C, x, hx, hxo⟩))

/-- Step check for `helly_2edge_ge4`: rules out all 8 non-`J(1,1)` Helly jumps. -/
private lemma helly_2edge_ge4_step {d f1 f2 s w v rB rC k : ℕ} {Lb Lc : List ℕ}
    (hsort_b : Lb.Pairwise (· ≤ ·)) (hsort_c : Lc.Pairwise (· ≤ ·))
    (hf1 : 3 ≤ f1) (_hf2 : 3 ≤ f2) (hs2 : 2 ≤ s) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hrB2 : 2 ≤ rB) (hrC2 : 2 ≤ rC) (hrBC5 : 5 ≤ rB + rC)
    (hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w) (hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v)
    (hLb_sum : 1 + w + rB + Lb.sum = d) (hLc_sum : v + rC + Lc.sum = d)
    (hBC : Lb.length + Lc.length = f1 + f2 - 5)
    (hk_lt_B : k < Lb.length) (hkc_pos : 1 ≤ f1 - 2 - k) (hkc_le_C : f1 - 2 - k ≤ Lc.length)
    (hno_j11 : w + maxSum Lb k < 1 + minSum Lc (f1 - 2 - k) →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (f1 - 2 - k - 1)) :
    (¬ (1 + minSum Lc (f1 - 2 - k) ≤ w + maxSum Lb k) →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1)) ∧
      2 + minSum Lb (k + 1) ≤ d - f2 ∧ f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1))) ∧
    (¬ (f1 ≤ w + maxSum Lb k) →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1)) ∧
      2 + minSum Lb (k + 1) ≤ d - f2 ∧ f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1))) ∧
    (¬ (1 + minSum Lc (f1 - 2 - k) ≤ d - f2) →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1)) ∧
      2 + minSum Lb (k + 1) ≤ d - f2 ∧ f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1))) := by
  have hLb2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => (hLb_bd x hx).1
  have hLc2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => (hLc_bd y hy).1
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx => (hLb_bd x hx).2
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy => (hLc_bd y hy).2
  set kc := f1 - 2 - k
  have hkc1_eq : f1 - 2 - (k + 1) = kc - 1 := by omega
  have hstep_b := minSum_succ_le_maxSum_add_max hsort_b hk_lt_B hLb_le
  have hstep_c : minSum Lc kc ≤ maxSum Lc (kc - 1) + v := by
    have h := minSum_succ_le_maxSum_add_max hsort_c (k := kc - 1) (by omega) hLc_le
    rwa [show kc - 1 + 1 = kc by omega] at h
  have hmax_b_2 := maxSum_ge_two_mul hLb2 (k := k) (by omega)
  have hmax_c_2 := maxSum_ge_two_mul hLc2 (k := kc - 1) (by omega)
  have hcompl_b := minSum_add_maxSum_compl Lb (k := k + 1) (by omega)
  have hcompl_c := minSum_add_maxSum_compl Lc (k := kc) hkc_le_C
  have hrem_b := maxSum_ge_two_mul hLb2 (k := Lb.length - (k + 1)) (by omega)
  have hrem_c := maxSum_ge_two_mul hLc2 (k := Lc.length - kc) (by omega)
  rw [hkc1_eq]
  have hj11 : w + maxSum Lb k < 1 + minSum Lc kc →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (kc - 1) := hno_j11
  clear hsort_b hsort_c hLb_bd hLc_bd hLb2 hLc2 hLb_le hLc_le hno_j11 hkc1_eq
  refine ⟨fun hnp1 => ⟨hj11 (by omega), by omega, by omega⟩,
    fun hnp2 => ⟨by omega, by omega, by omega⟩,
    fun hnp3 => ⟨by omega, by omega, by omega⟩⟩

/-- 3-interval Helly theorem for Section 3 (`max ≥ 4`) at any `(f1, f2)`: either some `k`
    gives 3-way overlap, or a `J(1, 1)` jump occurs at some `k`. -/
private lemma helly_2edge_ge4 {d f1 f2 s w v rB rC : ℕ} {Lb Lc : List ℕ}
    (hsort_b : Lb.Pairwise (· ≤ ·)) (hsort_c : Lc.Pairwise (· ≤ ·))
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hs2 : 2 ≤ s) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hrB2 : 2 ≤ rB) (hrC2 : 2 ≤ rC) (hrBC5 : 5 ≤ rB + rC)
    (hrB_s : rB ≤ s + 2) (hrC_s : rC ≤ s + 2)
    (hrB_v : rB ≤ v + 2 * (f2 - 3)) (hrC_w : rC ≤ w + 2 * (f2 - 3))
    (hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w) (hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v)
    (hLb_sum : 1 + w + rB + Lb.sum = d) (hLc_sum : v + rC + Lc.sum = d)
    (hBC : Lb.length + Lc.length = f1 + f2 - 5) :
    (∃ k, k ≤ Lb.length ∧ k ≤ f1 - 2 ∧ f1 - 2 - k ≤ Lc.length ∧
      max (max (2 + minSum Lb k) (1 + minSum Lc (f1 - 2 - k))) f1 ≤
      min (min (w + maxSum Lb k) ((v - 1) + maxSum Lc (f1 - 2 - k))) (d - f2)) ∨
    (∃ k, k < Lb.length ∧ 1 ≤ f1 - 2 - k ∧ f1 - 2 - k ≤ Lc.length ∧
      w + maxSum Lb k < 1 + minSum Lc (f1 - 2 - k) ∧
      (v - 1) + maxSum Lc (f1 - 2 - k - 1) < 2 + minSum Lb (k + 1)) := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hno_ov, hno_j11⟩
  have hlohi : max 0 (f1 - 2 - Lc.length) ≤ min Lb.length (f1 - 2) := by omega
  have hLb2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => (hLb_bd x hx).1
  have hLc2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => (hLc_bd y hy).1
  have hP_hi :
      (1 + minSum Lc (f1 - 2 - min Lb.length (f1 - 2)) ≤ w + maxSum Lb (min Lb.length (f1 - 2))) ∧
      (f1 ≤ w + maxSum Lb (min Lb.length (f1 - 2))) ∧
      (1 + minSum Lc (f1 - 2 - min Lb.length (f1 - 2)) ≤ d - f2) := by
    by_cases hhiB : f1 - 2 ≤ Lb.length
    · rw [Nat.min_eq_right hhiB, Nat.sub_self]
      have hmin0 : minSum Lc 0 = 0 := rfl
      have hmax_ge := maxSum_ge_two_mul hLb2 (k := f1 - 2) hhiB
      rw [hmin0]; exact ⟨by omega, by omega, by omega⟩
    · rw [Nat.min_eq_left (by omega)]
      have hmax_all : maxSum Lb Lb.length = Lb.sum := by simp [maxSum]
      have hcompl := minSum_add_maxSum_compl Lc (k := f1 - 2 - Lb.length) (by omega)
      have hmax_c := maxSum_ge_two_mul hLc2 (k := Lc.length - (f1 - 2 - Lb.length)) (by omega)
      rw [hmax_all]; exact ⟨by omega, by omega, by omega⟩
  have hQ_lo :
      (2 + minSum Lb (max 0 (f1 - 2 - Lc.length)) ≤ (v - 1) + maxSum Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length))) ∧
      (2 + minSum Lb (max 0 (f1 - 2 - Lc.length)) ≤ d - f2) ∧
      (f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length))) := by
    by_cases hloC : f1 - 2 ≤ Lc.length
    · rw [show max 0 (f1 - 2 - Lc.length) = 0 by omega, Nat.sub_zero]
      have hmin0 : minSum Lb 0 = 0 := rfl
      have hmax_ge := maxSum_ge_two_mul hLc2 (k := f1 - 2) hloC
      rw [hmin0]; exact ⟨by omega, by omega, by omega⟩
    · rw [show max 0 (f1 - 2 - Lc.length) = f1 - 2 - Lc.length by omega,
        show f1 - 2 - (f1 - 2 - Lc.length) = Lc.length by omega]
      have hmax_all : maxSum Lc Lc.length = Lc.sum := by simp [maxSum]
      have hcompl := minSum_add_maxSum_compl Lb (k := f1 - 2 - Lc.length) (by omega)
      have hmax_b := maxSum_ge_two_mul hLb2 (k := Lb.length - (f1 - 2 - Lc.length)) (by omega)
      rw [hmax_all]; exact ⟨by omega, by omega, by omega⟩
  have hnojump := fun k (hlo_k : max 0 (f1 - 2 - Lc.length) ≤ k) (hk_hi : k < min Lb.length (f1 - 2)) =>
    helly_2edge_ge4_step hsort_b hsort_c hf1 hf2 hs2 hd_eq hw3 hv3 hwv7 hrB2 hrC2 hrBC5
      hLb_bd hLc_bd hLb_sum hLc_sum hBC (by omega) (by omega) (by omega)
      (hno_j11 k (by omega) (by omega) (by omega))
  rcases helly_1d_3x3 hlohi
    (fun k => 1 + minSum Lc (f1 - 2 - k) ≤ w + maxSum Lb k)
    (fun k => f1 ≤ w + maxSum Lb k)
    (fun k => 1 + minSum Lc (f1 - 2 - k) ≤ d - f2)
    (fun k => 2 + minSum Lb k ≤ (v - 1) + maxSum Lc (f1 - 2 - k))
    (fun k => 2 + minSum Lb k ≤ d - f2)
    (fun k => f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - k))
    hP_hi hQ_lo hnojump with ⟨k, hlo_k, hk_hi, hp1, hp2, hp3', hq1, hq2, hq3⟩
  have hle_b := minSum_le_maxSum hsort_b (k := k) (by omega)
  have hle_c := minSum_le_maxSum hsort_c (k := f1 - 2 - k) (by omega)
  exact absurd (by omega) (not_le.mpr (hno_ov k (by omega) (by omega) (by omega)))

/-- `J(1, 1)` cannot occur simultaneously at `f1 = q` and `f1 = p` under R1-preferring min-odd reservation. -/
private lemma no_double_J11 {d p q s w v rB rC : ℕ} {Lb Lc : List ℕ}
    (hsort_b : Lb.Pairwise (· ≤ ·)) (hsort_c : Lc.Pairwise (· ≤ ·))
    (_hp3 : 3 ≤ p) (_hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hrB2 : 2 ≤ rB) (hrB_w : rB ≤ w) (hrC2 : 2 ≤ rC) (hrC_v : rC ≤ v)
    (hres : (Odd rB ∧ rC = 2) ∨ (rB = 2 ∧ Odd rC ∧ ∀ x ∈ Lb, Odd x → 2 ∈ Lc → rC < x))
    (hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w) (hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v)
    (hLb_sum : 1 + w + rB + Lb.sum = d) (hLc_sum : v + rC + Lc.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 5)
    (hs_b : s + 2 ≤ Lb.length + 3) (hs_c : s + 2 ≤ Lc.length + 2)
    {k1 k2 : ℕ}
    (hk1_lt : k1 < Lb.length) (hkc1_pos : 1 ≤ q - 2 - k1) (hkc1_le : q - 2 - k1 ≤ Lc.length)
    (hj1_p : w + maxSum Lb k1 < 1 + minSum Lc (q - 2 - k1))
    (hj1_q : (v - 1) + maxSum Lc (q - 2 - k1 - 1) < 2 + minSum Lb (k1 + 1))
    (hk2_lt : k2 < Lb.length) (hkc2_pos : 1 ≤ p - 2 - k2) (hkc2_le : p - 2 - k2 ≤ Lc.length)
    (hj2_p : w + maxSum Lb k2 < 1 + minSum Lc (p - 2 - k2))
    (hj2_q : (v - 1) + maxSum Lc (p - 2 - k2 - 1) < 2 + minSum Lb (k2 + 1)) :
    False := by
  set B := Lb.length
  set C := Lc.length
  set kc1 := q - 2 - k1
  set kc2 := p - 2 - k2
  have hsum_idx : (k1 + k2) + (kc1 + kc2) = B + C + 1 := by omega
  have hLb2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => (hLb_bd x hx).1
  have hLc2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => (hLc_bd y hy).1
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx => (hLb_bd x hx).2
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy => (hLc_bd y hy).2
  -- Case 1: k1 + k2 ≥ B => ¬P1(k1) + ¬P1(k2) gives w + rC ≤ rB + 1, impossible!
  by_cases hge_B : B ≤ k1 + k2
  · have hmax_b_sum : Lb.sum ≤ maxSum Lb k1 + maxSum Lb k2 := by
      have h1 := maxSum_mono Lb (show Lb.length - k2 ≤ k1 by omega)
      have h2 := minSum_le_maxSum hsort_b (k := k2) (by omega)
      have h3 := minSum_add_maxSum_compl Lb (k := k2) (by omega)
      omega
    have hmin_c_sum : minSum Lc kc1 + minSum Lc kc2 ≤ Lc.sum + v := by
      have h1 := minSum_mono Lc (show kc1 - 1 ≤ Lc.length - kc2 by omega)
      have h2' : minSum Lc kc1 ≤ minSum Lc (kc1 - 1) + v := by
        have hkc_eq : kc1 = (kc1 - 1) + 1 := by omega
        have htake : minSum Lc ((kc1 - 1) + 1) = minSum Lc (kc1 - 1) + Lc[kc1 - 1]'(by omega) := by
          rw [minSum, minSum, List.take_succ_eq_append_getElem (by omega : kc1 - 1 < Lc.length),
            List.sum_append, List.sum_singleton]
        have hle := hLc_le _ (List.getElem_mem (by omega : kc1 - 1 < Lc.length))
        calc minSum Lc kc1 = minSum Lc ((kc1 - 1) + 1) := congrArg (minSum Lc) hkc_eq
          _ = minSum Lc (kc1 - 1) + Lc[kc1 - 1]'(by omega) := htake
          _ ≤ minSum Lc (kc1 - 1) + v := by omega
      have h3 := minSum_le_maxSum hsort_c (k := kc2) (by omega)
      have h4 := minSum_add_maxSum_compl Lc (k := Lc.length - kc2) (by omega)
      rw [show Lc.length - (Lc.length - kc2) = kc2 by omega] at h4
      omega
    omega
  -- Case 2: k1 + k2 ≤ B - 2 => ¬Q1(k1+1) + ¬Q1(k2+1) with (k1+1)+(k2+1) ≤ B gives rB + w ≤ 3, impossible!
  by_cases hle_B2 : k1 + k2 + 2 ≤ B
  · have hmax_c_sum : Lc.sum ≤ maxSum Lc (kc1 - 1) + maxSum Lc (kc2 - 1) := by
      have h1 := maxSum_mono Lc (show Lc.length - (kc2 - 1) ≤ kc1 - 1 by omega)
      have h2 := minSum_le_maxSum hsort_c (k := kc2 - 1) (by omega)
      have h3 := minSum_add_maxSum_compl Lc (k := kc2 - 1) (by omega)
      omega
    have hmin_b_sum : minSum Lb (k1 + 1) + minSum Lb (k2 + 1) ≤ Lb.sum := by
      have h1 := minSum_mono Lb (show k1 + 1 ≤ Lb.length - (k2 + 1) by omega)
      have h2 := minSum_le_maxSum hsort_b (k := k2 + 1) (by omega)
      have h3 := minSum_add_maxSum_compl Lb (k := Lb.length - (k2 + 1)) (by omega)
      rw [show Lb.length - (Lb.length - (k2 + 1)) = k2 + 1 by omega] at h3
      omega
    omega
  -- Case 3: k1 + k2 + 1 = B and (kc1 - 1) + (kc2 - 1) = C
  have hsum_B : k1 + k2 + 1 = B := by omega
  have hmax_c_sum : Lc.sum ≤ maxSum Lc (kc1 - 1) + maxSum Lc (kc2 - 1) := by
    have h1 := minSum_le_maxSum hsort_c (k := kc2 - 1) (by omega)
    have h2 := minSum_add_maxSum_compl Lc (k := kc2 - 1) (by omega)
    rw [show Lc.length - (kc2 - 1) = kc1 - 1 by omega] at h2
    omega
  have hB_pos : 0 < B := by omega
  have hC_pos : 0 < C := by omega
  set b0 := Lb[0]'hB_pos
  set c0 := Lc[0]'hC_pos
  have hb0_mem : b0 ∈ Lb := List.getElem_mem hB_pos
  have hc0_mem : c0 ∈ Lc := List.getElem_mem hC_pos
  have hb0_bd := hLb_bd b0 hb0_mem
  have hc0_bd := hLc_bd c0 hc0_mem
  have hmin_b_succ := minSum_add_minSum_compl_succ hsort_b hsum_B
  have htight : (v - rC) + (w - b0) + rB ≤ 3 := by omega
  -- Head Golden Crossing at (k1, kc1) gives (w - b0) + (v - c0) ≤ 2
  have hgc_b := head_golden_crossing hsort_b hk1_lt
  have hgc_c : minSum Lc kc1 ≤ maxSum Lc (kc1 - 1) + c0 := by
    have h := head_golden_crossing hsort_c (k := kc1 - 1) (by omega)
    rwa [show kc1 - 1 + 1 = kc1 by omega] at h
  have hgc : (w - b0) + (v - c0) ≤ 2 := by omega
  -- Also universal sum bounds Lb.sum ≥ B * b0 and Lc.sum ≥ C * c0
  have hLb_ge_b0 : B * b0 ≤ Lb.sum := by
    have h1 : ∀ x ∈ Lb, b0 ≤ x := by
      intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      exact list_getElem_mono_of_pairwise hsort_b (Nat.zero_le i) hi
    have h2 : ∀ (A : List ℕ), (∀ x ∈ A, b0 ≤ x) → A.length * b0 ≤ A.sum := by
      intro A hA; induction A with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.sum_cons]
        have ha := hA a (by simp); have ht := ih (fun x hx => hA x (by simp [hx]))
        nlinarith only [ha, ht]
    exact h2 Lb h1
  have hLc_ge_c0 : C * c0 ≤ Lc.sum := by
    have h1 : ∀ y ∈ Lc, c0 ≤ y := by
      intro y hy; rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      exact list_getElem_mono_of_pairwise hsort_c (Nat.zero_le i) hi
    have h2 : ∀ (A : List ℕ), (∀ y ∈ A, c0 ≤ y) → A.length * c0 ≤ A.sum := by
      intro A hA; induction A with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.sum_cons]
        have ha := hA a (by simp); have ht := ih (fun y hy => hA y (by simp [hy]))
        nlinarith only [ha, ht]
    exact h2 Lc h1
  -- From htight and hres, R1 is impossible (rC = 2, rB ≥ 3 => v - 2 + 3 ≤ 3 => v ≤ 2)
  rcases hres with ⟨hrB_odd, hrC_eq2⟩ | ⟨hrB_eq2, hrC_odd, htie⟩
  · have : 3 ≤ rB := by rcases hrB_odd with ⟨k, rfl⟩; omega
    omega
  · -- R2: rB = 2, Odd rC, (v - rC) + (w - b0) ≤ 1
    by_cases hb0_2 : b0 = 2
    · -- Forces w = 3, v = rC ≥ 5, c0 ≥ 4 => 4*C ≤ Lc.sum and 2*B ≤ Lb.sum => contradiction!
      have hc0_4 : 4 ≤ c0 := by rcases hrC_odd with ⟨k, rfl⟩; omega
      have hC4 : 4 * C ≤ Lc.sum := by nlinarith only [hLc_ge_c0, hc0_4]
      have hB2 : 2 * B ≤ Lb.sum := by nlinarith only [hLb_ge_b0, hb0_2]
      omega
    · -- b0 ≥ 3: first prove c0 = 2 (since b0 ≥ 3 and c0 ≥ 3 gives 3*s + 4 ≤ d ≤ 3*s + 3)
      have hb0_3 : 3 ≤ b0 := by omega
      have hc0_2 : c0 = 2 := by
        by_contra hne
        have hc0_3 : 3 ≤ c0 := by omega
        have hB3 : 3 * B ≤ Lb.sum := by nlinarith only [hLb_ge_b0, hb0_3]
        have hC3 : 3 * C ≤ Lc.sum := by nlinarith only [hLc_ge_c0, hc0_3]
        omega
      have h2_in_Lc : 2 ∈ Lc := hc0_2 ▸ hc0_mem
      have hrC_eq3 : rC = 3 := by rcases hrC_odd with ⟨k, rfl⟩; omega
      by_cases hb0_4 : 4 ≤ b0
      · have hB4 : 4 * B ≤ Lb.sum := by nlinarith only [hLb_ge_b0, hb0_4]
        have hC2 : 2 * C ≤ Lc.sum := by nlinarith only [hLc_ge_c0, hc0_2]
        omega
      · have hb0_eq3 : b0 = 3 := by omega
        have := htie b0 hb0_mem (hb0_eq3 ▸ ⟨1, rfl⟩) h2_in_Lc
        omega

/-- Shared 2-edge gluing finisher for Section 3 (`max ≥ 4`). -/
private lemma glue_2edge_ge4_finish {d f1 f2 s w v rB rC k : ℕ}
    {Bp Cp B1 B2_rem C1 C2_rem : Multiset ℕ} {d1 w1 v1 w2 v2 : ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hBC : Bp.card + Cp.card = f1 + f2 - 5)
    (hBp_sp : Bp = B1 + B2_rem) (hCp_sp : Cp = C1 + C2_rem)
    (hB1c : B1.card = k) (hC1c : C1.card = f1 - 2 - k) (hk_f : k ≤ f1 - 2)
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hwv1 : 3 ≤ w1 + v1) (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hB1s : w1 + 1 + B1.sum = d1) (hC1s : v1 + C1.sum = d1) (hd1_lo : f1 ≤ d1) (hd1_hi : d1 + f2 ≤ d)
    (hT2 : HasMultiTreeEdgeAt (d - d1) (w2 ::ₘ rB ::ₘ B2_rem) (v2 ::ₘ rC ::ₘ C2_rem) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ rB ::ₘ Bp ∧
      fullCycleType z = v ::ₘ rC ::ₘ Cp ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_pos : ∀ x ∈ B1, 0 < x := fun x hx => by
    have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inl hx))).1; omega
  have hC1_pos : ∀ y ∈ C1, 0 < y := fun y hy => by
    have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inl hy))).1; omega
  have hB2c : B2_rem.card + k = Bp.card := by
    have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
  have hC2c : C2_rem.card + (f1 - 2 - k) = Cp.card := by
    have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
  have hT1 : HasMultiTreeEdgeAt d1 (w1 ::ₘ 1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
    apply universal_multiTree_edgeAt d1 (by simp only [Multiset.card_cons, hB1c, hC1c]; omega)
      hw1 hv1 hwv1
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb; exact Nat.one_pos; exact hB1_pos x hxb
    · exact hC1_pos
    · simp only [Multiset.sum_cons]; omega
    · omega
    · simp only [Multiset.card_cons, hB1c, hC1c]; omega
    · exact Or.inl (Multiset.mem_cons_self 1 B1)
  rcases glue_2edge_multiTree hT1 hT2 with ⟨x_p, y_p, z_p, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast (show d1 + (d - d1) = d by omega)
  refine ⟨x_p, y_p, z_p, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have h1 : (1 ::ₘ B1).card + C1.card + 1 = f1 := by simp only [Multiset.card_cons, hB1c, hC1c]; omega
    have h2 : (rB ::ₘ B2_rem).card + (rC ::ₘ C2_rem).card + 1 = f2 := by
      simp only [Multiset.card_cons]; omega
    rw [h1, h2]
    have hs_eq : (d1 - f1) + (d - d1 - f2) = s := by omega
    rw [← hs_eq, Multiset.replicate_add]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfy, hww, hBp_sp]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hvv, hCp_sp]
    simp only [← Multiset.singleton_add]; abel

/-- Case 1 of `realizable_of_overlap_ge4`: `w + maxSum Lb k < (v - 1) + maxSum Lc kc` (`w2 = 1, v2 ≥ 2`). -/
private lemma realizable_of_overlap_ge4_lt {d f1 f2 s w v rB rC k : ℕ} {Bp Cp : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hrB2 : 2 ≤ rB) (hrC2 : 2 ≤ rC)
    (hgcd_rBC : ∀ (M : Multiset ℕ), rB ∈ M → rC ∈ M → M.gcd = 1)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + rB + Bp.sum = d) (hC_sum : v + rC + Cp.sum = d)
    (hBC : Bp.card + Cp.card = f1 + f2 - 5)
    (hk_le : k ≤ Bp.card) (hk_f : k ≤ f1 - 2) (hkc_le : f1 - 2 - k ≤ Cp.card)
    (hsum_top_ub : (w + maxSum (Bp.sort (· ≤ ·)) k) + ((v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k)) ≤ 2 * (d - f2) - 1)
    (hov_lo1 : 1 + minSum (Cp.sort (· ≤ ·)) (f1 - 2 - k) ≤ w + maxSum (Bp.sort (· ≤ ·)) k)
    (hov_f1 : f1 ≤ w + maxSum (Bp.sort (· ≤ ·)) k)
    (hlt1 : w + maxSum (Bp.sort (· ≤ ·)) k < (v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ rB ::ₘ Bp ∧
      fullCycleType z = v ::ₘ rC ::ₘ Cp ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := Bp.sort (· ≤ ·)
  set Lc := Cp.sort (· ≤ ·)
  set kc := f1 - 2 - k
  have hsort_c : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort Cp (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = Bp := Multiset.sort_eq Bp (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = Cp := Multiset.sort_eq Cp (· ≤ ·)
  have hLb_len : Lb.length = Bp.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = Cp.card := Multiset.length_sort (· ≤ ·)
  have hgap_c : maxGapOk (v - 2) Lc := by
    intro i hi
    have hi' : i < Lc.length := by omega
    have h1 := hCp_bd Lc[i] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))
    have h2 := hCp_bd Lc[i + 1] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    omega
  set d1 := w + maxSum Lb k
  have hd1_le : d1 + f2 + 1 ≤ d := by omega
  have hstep_c : d1 + 1 - (v - 1) ≤ minSum Lc kc ∨ maxSum Lc kc ≤ d1 - 1 ∨
      v - 2 ≤ (d1 - 1) - (d1 + 1 - (v - 1)) + 1 := by
    by_cases h0 : d1 + 1 - (v - 1) = 0
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
  rcases discrete_ivt_sorted hsort_c hgap_c (by omega : kc ≤ Lc.length) (by omega) (by omega)
    (by omega) hstep_c with ⟨C1, C2_rem, hCp_sp, hC1c, hSC_lo, hSC_hi⟩
  rw [hLc_coe] at hCp_sp
  set B1 := ((Lb.drop (Lb.length - k) : List ℕ) : Multiset ℕ)
  set B2_rem := ((Lb.take (Lb.length - k) : List ℕ) : Multiset ℕ)
  have hBp_sp : Bp = B1 + B2_rem := by
    dsimp only [B1, B2_rem]
    rw [← hLb_coe, add_comm, Multiset.coe_add, List.take_append_drop]
  have hB1c : B1.card = k := by simp only [B1, Multiset.coe_card, List.length_drop]; omega
  have hB1s : B1.sum = maxSum Lb k := by rw [Multiset.sum_coe]; rfl
  set v1 := d1 - C1.sum
  set v2 := v - v1
  have hB2_card : B2_rem.card = Bp.card - k := by
    have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
  have hC2_card : C2_rem.card = Cp.card - kc := by
    have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
  have hB2_sum : maxSum Lb k + B2_rem.sum = Bp.sum := by
    have := congrArg Multiset.sum hBp_sp; simp only [Multiset.sum_add, hB1s] at this; omega
  have hC2_sum : C1.sum + C2_rem.sum = Cp.sum := by
    have := congrArg Multiset.sum hCp_sp; simp only [Multiset.sum_add] at this; omega
  have hT2_mt : HasMultiTree (d - d1 - 1) (rB ::ₘ B2_rem) ((v2 - 1) ::ₘ rC ::ₘ C2_rem) := by
    apply universal_multiTree ((rB ::ₘ B2_rem).card + ((v2 - 1) ::ₘ rC ::ₘ C2_rem).card) rfl
      Multiset.cons_ne_zero Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hxb))).1; omega
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy1
      · clear * - hSC_lo hSC_hi hv3 v1 v2; omega
      · rcases Multiset.mem_cons.mp hy1 with rfl | hyc
        · omega
        · have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hyc))).1; omega
    · simp only [Multiset.sum_cons]; clear * - hB_sum hB2_sum hd1_le d1; omega
    · simp only [Multiset.sum_cons]; clear * - hC_sum hC2_sum hSC_lo hSC_hi hv3 hd1_le v1 v2 d1; omega
    · have hgcd : ((rB ::ₘ B2_rem) + ((v2 - 1) ::ₘ rC ::ₘ C2_rem)).gcd = 1 :=
        hgcd_rBC _ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
      rw [hgcd, one_mul]; simp only [Multiset.card_cons, hB2_card, hC2_card]
      clear * - hBC hk_le hk_f hkc_le hd1_le hf1 hf2 kc; omega
  have hT2 : HasMultiTreeEdgeAt (d - d1) (1 ::ₘ rB ::ₘ B2_rem) (v2 ::ₘ rC ::ₘ C2_rem) 1 v2 :=
    multiTree_to_edge_1v (by clear * - hSC_lo hSC_hi hv3 v1 v2; omega)
      (by clear * - hd1_le hf2; omega)
      (by simp only [Multiset.card_cons, hB2_card, hC2_card]; clear * - hBC hk_le hk_f hkc_le hd1_le hf1 hf2 kc; omega) hT2_mt
  exact glue_2edge_ge4_finish (w1 := w - 1) (v1 := v1) (w2 := 1) (v2 := v2)
    hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
    (by clear * - hw3; omega) (by clear * - hSC_hi hw3 v1 d1; omega)
    (by clear * - hw3 hSC_hi v1 d1; omega) (by clear * - hw3; omega)
    (by clear * - hSC_lo hSC_hi hw3 hv3 v1 v2 d1; omega) (by clear * - hB1s hw3 d1; omega)
    (by clear * - hSC_hi hw3 v1 d1; omega) hov_f1 (by clear * - hd1_le; omega) hT2

/-- Case 2 of `realizable_of_overlap_ge4`: `(v - 1) + maxSum Lc kc < w + maxSum Lb k` (`v2 = 1, w2 ≥ 2`). -/
private lemma realizable_of_overlap_ge4_gt {d f1 f2 s w v rB rC k : ℕ} {Bp Cp : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hrB2 : 2 ≤ rB) (hrC2 : 2 ≤ rC)
    (hgcd_rBC : ∀ (M : Multiset ℕ), rB ∈ M → rC ∈ M → M.gcd = 1)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + rB + Bp.sum = d) (hC_sum : v + rC + Cp.sum = d)
    (hBC : Bp.card + Cp.card = f1 + f2 - 5)
    (hk_le : k ≤ Bp.card) (hk_f : k ≤ f1 - 2) (hkc_le : f1 - 2 - k ≤ Cp.card)
    (hsum_top_ub : (w + maxSum (Bp.sort (· ≤ ·)) k) + ((v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k)) ≤ 2 * (d - f2) - 1)
    (hov_lo2 : 2 + minSum (Bp.sort (· ≤ ·)) k ≤ (v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k))
    (hov_f1 : f1 ≤ (v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k))
    (hlt2 : (v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k) < w + maxSum (Bp.sort (· ≤ ·)) k) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ rB ::ₘ Bp ∧
      fullCycleType z = v ::ₘ rC ::ₘ Cp ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := Bp.sort (· ≤ ·)
  set Lc := Cp.sort (· ≤ ·)
  set kc := f1 - 2 - k
  have hsort_b : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort Bp (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = Bp := Multiset.sort_eq Bp (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = Cp := Multiset.sort_eq Cp (· ≤ ·)
  have hLb_len : Lb.length = Bp.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = Cp.card := Multiset.length_sort (· ≤ ·)
  have hgap_b : maxGapOk (w - 2) Lb := by
    intro i hi
    have hi' : i < Lb.length := by omega
    have h1 := hBp_bd Lb[i] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))
    have h2 := hBp_bd Lb[i + 1] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    omega
  set d1 := (v - 1) + maxSum Lc kc
  have hd1_le : d1 + f2 + 1 ≤ d := by omega
  have hstep_b : d1 + 1 - w ≤ minSum Lb k ∨ maxSum Lb k ≤ d1 - 2 ∨
      w - 2 ≤ (d1 - 2) - (d1 + 1 - w) + 1 := by
    by_cases h0 : d1 + 1 - w = 0
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
  rcases discrete_ivt_sorted hsort_b hgap_b (by omega : k ≤ Lb.length) (by omega) (by omega)
    (by omega) hstep_b with ⟨B1, B2_rem, hBp_sp, hB1c, hSB_lo, hSB_hi⟩
  rw [hLb_coe] at hBp_sp
  set C1 := ((Lc.drop (Lc.length - kc) : List ℕ) : Multiset ℕ)
  set C2_rem := ((Lc.take (Lc.length - kc) : List ℕ) : Multiset ℕ)
  have hCp_sp : Cp = C1 + C2_rem := by
    dsimp only [C1, C2_rem]
    rw [← hLc_coe, add_comm, Multiset.coe_add, List.take_append_drop]
  have hC1c : C1.card = kc := by simp only [C1, Multiset.coe_card, List.length_drop]; omega
  have hC1s : C1.sum = maxSum Lc kc := by rw [Multiset.sum_coe]; rfl
  set w1 := d1 - 1 - B1.sum
  set w2 := w - w1
  have hB2_card : B2_rem.card = Bp.card - k := by
    have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
  have hC2_card : C2_rem.card = Cp.card - kc := by
    have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
  have hB2_sum : B1.sum + B2_rem.sum = Bp.sum := by
    have := congrArg Multiset.sum hBp_sp; simp only [Multiset.sum_add] at this; omega
  have hC2_sum : maxSum Lc kc + C2_rem.sum = Cp.sum := by
    have := congrArg Multiset.sum hCp_sp; simp only [Multiset.sum_add, hC1s] at this; omega
  have hT2_mt : HasMultiTree (d - d1 - 1) ((w2 - 1) ::ₘ rB ::ₘ B2_rem) (rC ::ₘ C2_rem) := by
    apply universal_multiTree (((w2 - 1) ::ₘ rB ::ₘ B2_rem).card + (rC ::ₘ C2_rem).card) rfl
      Multiset.cons_ne_zero Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx1
      · clear * - hSB_lo hSB_hi hw3 w1 w2; omega
      · rcases Multiset.mem_cons.mp hx1 with rfl | hxb
        · omega
        · have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hxb))).1; omega
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hyc))).1; omega
    · simp only [Multiset.sum_cons]; clear * - hB_sum hB2_sum hSB_lo hSB_hi hw3 hv3 hd1_le w1 w2 d1; omega
    · simp only [Multiset.sum_cons]; clear * - hC_sum hC2_sum hv3 hd1_le d1; omega
    · have hgcd : (((w2 - 1) ::ₘ rB ::ₘ B2_rem) + (rC ::ₘ C2_rem)).gcd = 1 :=
        hgcd_rBC _ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      rw [hgcd, one_mul]; simp only [Multiset.card_cons, hB2_card, hC2_card]
      clear * - hBC hk_le hk_f hkc_le hd1_le hf1 hf2 kc; omega
  have hT2 : HasMultiTreeEdgeAt (d - d1) (w2 ::ₘ rB ::ₘ B2_rem) (1 ::ₘ rC ::ₘ C2_rem) w2 1 :=
    multiTree_to_edge_w1 (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1; omega)
      (by clear * - hd1_le hf2; omega)
      (by simp only [Multiset.card_cons, hB2_card, hC2_card]; clear * - hBC hk_le hk_f hkc_le hd1_le hf1 hf2 kc; omega) hT2_mt
  exact glue_2edge_ge4_finish (w1 := w1) (v1 := v - 1) (w2 := w2) (v2 := 1)
    hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
    (by clear * - hSB_hi hv3 w1 d1; omega) (by clear * - hv3; omega)
    (by clear * - hSB_hi hv3 w1 d1; omega) (by clear * - hSB_lo hSB_hi hw3 hv3 w1 w2 d1; omega)
    (by clear * - hv3; omega) (by clear * - hSB_hi hv3 w1 d1; omega)
    (by clear * - hC1s hv3 d1; omega) hov_f1 (by clear * - hd1_le; omega) hT2

/-- Case 3 of `realizable_of_overlap_ge4`: exact tie `w + maxSum Lb k = (v - 1) + maxSum Lc kc` (`w2 = v2 = 2`). -/
private lemma realizable_of_overlap_ge4_eq {d f1 f2 s w v rB rC k : ℕ} {Bp Cp : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hrB2 : 2 ≤ rB) (hrC2 : 2 ≤ rC)
    (hres : (Odd rB ∧ rC = 2 ∧ (5 ≤ rB → rB - 2 ≤ Cp.count 2)) ∨
      (rB = 2 ∧ Odd rC ∧ (5 ≤ rC → rC - 3 ≤ Bp.count 2)))
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + rB + Bp.sum = d) (hC_sum : v + rC + Cp.sum = d)
    (hBC : Bp.card + Cp.card = f1 + f2 - 5)
    (hk_le : k ≤ Bp.card) (hk_f : k ≤ f1 - 2) (hkc_le : f1 - 2 - k ≤ Cp.card)
    (hsum_top_ub : (w + maxSum (Bp.sort (· ≤ ·)) k) + ((v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k)) ≤ 2 * (d - f2) - 1)
    (htie : w + maxSum (Bp.sort (· ≤ ·)) k = (v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ rB ::ₘ Bp ∧
      fullCycleType z = v ::ₘ rC ::ₘ Cp ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := Bp.sort (· ≤ ·)
  set Lc := Cp.sort (· ≤ ·)
  set kc := f1 - 2 - k
  have hsort_b : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort Bp (· ≤ ·)
  have hsort_c : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort Cp (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = Bp := Multiset.sort_eq Bp (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = Cp := Multiset.sort_eq Cp (· ≤ ·)
  have hLb_len : Lb.length = Bp.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = Cp.card := Multiset.length_sort (· ≤ ·)
  have hLb2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => (hBp_bd x ((Multiset.mem_sort (· ≤ ·)).mp hx)).1
  have hLc2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => (hCp_bd y ((Multiset.mem_sort (· ≤ ·)).mp hy)).1
  have hmax_b2 := maxSum_ge_two_mul hLb2 (k := k) (by omega)
  have hmax_c2 := maxSum_ge_two_mul hLc2 (k := kc) (by omega)
  set d1 := w + maxSum Lb k - 1
  have hd1_ge : f1 ≤ d1 := by clear * - hmax_b2 hmax_c2 htie hwv7 hw3 hv3 hk_f hf1 d1 kc; omega
  have hd1_le : d1 + f2 + 2 ≤ d := by clear * - hsum_top_ub htie hw3 d1; omega
  set B1 := ((Lb.drop (Lb.length - k) : List ℕ) : Multiset ℕ)
  set B2_rem := ((Lb.take (Lb.length - k) : List ℕ) : Multiset ℕ)
  set C1 := ((Lc.drop (Lc.length - kc) : List ℕ) : Multiset ℕ)
  set C2_rem := ((Lc.take (Lc.length - kc) : List ℕ) : Multiset ℕ)
  have hBp_sp : Bp = B1 + B2_rem := by dsimp only [B1, B2_rem]; rw [← hLb_coe, add_comm, Multiset.coe_add, List.take_append_drop]
  have hCp_sp : Cp = C1 + C2_rem := by dsimp only [C1, C2_rem]; rw [← hLc_coe, add_comm, Multiset.coe_add, List.take_append_drop]
  have hB1c : B1.card = k := by simp only [B1, Multiset.coe_card, List.length_drop]; omega
  have hC1c : C1.card = kc := by simp only [C1, Multiset.coe_card, List.length_drop]; omega
  have hB1s : B1.sum = maxSum Lb k := by rw [Multiset.sum_coe]; rfl
  have hC1s : C1.sum = maxSum Lc kc := by rw [Multiset.sum_coe]; rfl
  have hB2_card : B2_rem.card = Bp.card - k := by
    have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
  have hC2_card : C2_rem.card = Cp.card - kc := by
    have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
  have hB2_sum : maxSum Lb k + B2_rem.sum = Bp.sum := by
    have := congrArg Multiset.sum hBp_sp; simp only [Multiset.sum_add, hB1s] at this; omega
  have hC2_sum : maxSum Lc kc + C2_rem.sum = Cp.sum := by
    have := congrArg Multiset.sum hCp_sp; simp only [Multiset.sum_add, hC1s] at this; omega
  have hB2_ge2 : ∀ x ∈ B2_rem, 2 ≤ x := fun x hx =>
    (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hx))).1
  have hC2_ge2 : ∀ y ∈ C2_rem, 2 ≤ y := fun y hy =>
    (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hy))).1
  have hT2 : HasMultiTreeEdgeAt (d - d1) (2 ::ₘ rB ::ₘ B2_rem) (2 ::ₘ rC ::ₘ C2_rem) 2 2 := by
    rcases hres with ⟨⟨m, hrB_eq⟩, rfl, hcnt2⟩ | ⟨rfl, ⟨m, hrC_eq⟩, hcnt2⟩
    · have hm1 : 1 ≤ m := by omega
      have hLc_cnt2 : Cp.count 2 = Lc.count 2 := by rw [← hLc_coe, Multiset.coe_count]
      have hC2_ge_m : m - 1 ≤ Cp.card - kc := by
        by_contra hlt
        have h5 : 5 ≤ rB := by omega
        have htake_all2 : Multiset.replicate (Cp.card - kc) 2 ≤ C2_rem :=
          replicate_two_le_take_sorted hsort_c hLc2 (by omega) (by omega) (by have := hcnt2 h5; omega)
        have heq_rep : C2_rem = Multiset.replicate (Cp.card - kc) 2 :=
          (Multiset.eq_of_le_of_card_le htake_all2 (by simp [hC2_card])).symm
        have hsum_rep : C2_rem.sum = 2 * (Cp.card - kc) := by
          rw [heq_rep, Multiset.sum_replicate, smul_eq_mul]; omega
        clear * - hsum_rep hC2_sum hC_sum hB2_sum hB_sum htie hlt hrB_eq hw3 hv3; omega
      have hrep_le : Multiset.replicate (m - 1) 2 ≤ C2_rem := by
        by_cases hm1eq : m = 1
        · rw [hm1eq]; simp
        · have h5 : 5 ≤ rB := by omega
          exact replicate_two_le_take_sorted hsort_c hLc2 (by omega) (by omega) (by have := hcnt2 h5; omega)
      rcases Multiset.le_iff_exists_add.mp hrep_le with ⟨C_rest, hC_rest⟩
      have hC_rest_sum : 2 * (m - 1) + C_rest.sum = C2_rem.sum := by
        have := congrArg Multiset.sum hC_rest
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hC_rest_ne : C_rest ≠ 0 := by
        intro h0; subst h0; simp only [Multiset.sum_zero, add_zero] at hC_rest_sum
        clear * - hC_rest_sum hC2_sum hC_sum hB2_sum hB_sum htie hw3 hv3 hrB_eq hm1; omega
      have hC2_full : 2 ::ₘ C2_rem = Multiset.replicate m 2 + C_rest := by
        rw [hC_rest, ← Multiset.cons_add, ← Multiset.replicate_succ, show m - 1 + 1 = m by omega]
      have hB2_sum2 := multiset_sum_ge_mul_card hB2_ge2
      have hC_rest_sum2 := multiset_sum_ge_mul_card
        (fun y hy => hC2_ge2 y (hC_rest ▸ Multiset.mem_add.mpr (Or.inr hy)))
      rw [hrB_eq, hC2_full]
      exact multiTree_edge_22_of_odd_twos (d := d - d1) (m := m) (b_rem := B2_rem) (c_rem := C_rest)
        hC_rest_ne (fun x hx => by have := hB2_ge2 x hx; omega)
        (fun y hy => by have := hC2_ge2 y (hC_rest ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
        (by clear * - hB_sum hB2_sum hrB_eq hw3 hd1_le d1; omega)
        (by clear * - hC_sum hC2_sum hC_rest_sum htie hv3 hw3 hm1 hd1_le d1; omega)
        (by clear * - hB2_sum2 hC_rest_sum2 hB_sum hB2_sum hC_sum hC2_sum hC_rest_sum hrB_eq htie hw3 hv3 hm1 hd1_le d1; omega)
    · have hm1 : 1 ≤ m := by omega
      have hLb_cnt2 : Bp.count 2 = Lb.count 2 := by rw [← hLb_coe, Multiset.coe_count]
      have hB2_ge_m : m - 1 ≤ Bp.card - k := by
        by_contra hlt
        have h5 : 5 ≤ rC := by omega
        have htake_all2 : Multiset.replicate (Bp.card - k) 2 ≤ B2_rem :=
          replicate_two_le_take_sorted hsort_b hLb2 (by omega) (by omega) (by have := hcnt2 h5; omega)
        have heq_rep : B2_rem = Multiset.replicate (Bp.card - k) 2 :=
          (Multiset.eq_of_le_of_card_le htake_all2 (by simp [hB2_card])).symm
        have hsum_rep : B2_rem.sum = 2 * (Bp.card - k) := by
          rw [heq_rep, Multiset.sum_replicate, smul_eq_mul]; omega
        clear * - hsum_rep hB2_sum hB_sum hC2_sum hC_sum htie hlt hrC_eq hw3 hv3; omega
      have hrep_le : Multiset.replicate (m - 1) 2 ≤ B2_rem := by
        by_cases hm1eq : m = 1
        · rw [hm1eq]; simp
        · have h5 : 5 ≤ rC := by omega
          exact replicate_two_le_take_sorted hsort_b hLb2 (by omega) (by omega) (by have := hcnt2 h5; omega)
      rcases Multiset.le_iff_exists_add.mp hrep_le with ⟨B_rest, hB_rest⟩
      have hB_rest_sum : 2 * (m - 1) + B_rest.sum = B2_rem.sum := by
        have := congrArg Multiset.sum hB_rest
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hB_rest_ne : B_rest ≠ 0 := by
        intro h0; subst h0; simp only [Multiset.sum_zero, add_zero] at hB_rest_sum
        clear * - hB_rest_sum hB2_sum hB_sum hC2_sum hC_sum htie hw3 hv3 hrC_eq hm1; omega
      have hB2_full : 2 ::ₘ B2_rem = Multiset.replicate m 2 + B_rest := by
        rw [hB_rest, ← Multiset.cons_add, ← Multiset.replicate_succ, show m - 1 + 1 = m by omega]
      have hC2_sum2 := multiset_sum_ge_mul_card hC2_ge2
      have hB_rest_sum2 := multiset_sum_ge_mul_card
        (fun x hx => hB2_ge2 x (hB_rest ▸ Multiset.mem_add.mpr (Or.inr hx)))
      rw [hrC_eq, hB2_full]
      exact multiTree_edge_22_of_twos_odd (d := d - d1) (m := m) (b_rem := B_rest) (c_rem := C2_rem)
        hB_rest_ne (fun x hx => by have := hB2_ge2 x (hB_rest ▸ Multiset.mem_add.mpr (Or.inr hx)); omega)
        (fun y hy => by have := hC2_ge2 y hy; omega)
        (by clear * - hB_sum hB2_sum hB_rest_sum hw3 hm1 hd1_le d1; omega)
        (by clear * - hC_sum hC2_sum hrC_eq htie hv3 hw3 hd1_le d1; omega)
        (by clear * - hC2_sum2 hB_rest_sum2 hB_sum hB2_sum hB_rest_sum hC_sum hC2_sum hrC_eq htie hw3 hv3 hm1 hd1_le d1; omega)
  exact glue_2edge_ge4_finish (w1 := w - 2) (v1 := v - 2) (w2 := 2) (v2 := 2)
    hf1 hf2 hd_eq hBp_bd hCp_bd hBC hBp_sp hCp_sp hB1c hC1c hk_f
    (by clear * - hw3; omega) (by clear * - hv3; omega)
    (by clear * - hwv7 hw3 hv3; omega) (by clear * - hw3; omega) (by clear * - hv3; omega)
    (by clear * - hB1s hw3 d1; omega) (by clear * - hC1s htie hv3 hw3 d1; omega)
    hd1_ge (by clear * - hd1_le; omega) hT2

/-- Given a 3-way overlapping `(f1, f2, k)` for Section 3 (`max ≥ 4`), construct the
    realization via 2-edge gluing (`multiTree_to_edge_1v`, `multiTree_to_edge_w1`, or
    `multiTree_edge_22_of_odd_twos` / `multiTree_edge_22_of_twos_odd` on exact tie). -/
private lemma realizable_of_overlap_ge4 {d f1 f2 s w v rB rC : ℕ} {Bp Cp : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hs2 : 2 ≤ s) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hrB2 : 2 ≤ rB) (hrB_w : rB ≤ w) (hrC2 : 2 ≤ rC) (hrC_v : rC ≤ v)
    (hres : (Odd rB ∧ rC = 2 ∧ (5 ≤ rB → rB - 2 ≤ Cp.count 2)) ∨
      (rB = 2 ∧ Odd rC ∧ (5 ≤ rC → rC - 3 ≤ Bp.count 2)))
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hB_sum : 1 + w + rB + Bp.sum = d) (hC_sum : v + rC + Cp.sum = d)
    (hBC : Bp.card + Cp.card = f1 + f2 - 5)
    {k : ℕ} (hk_le : k ≤ Bp.card) (hk_f : k ≤ f1 - 2) (hkc_le : f1 - 2 - k ≤ Cp.card)
    (hov : max (max (2 + minSum (Bp.sort (· ≤ ·)) k) (1 + minSum (Cp.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
      min (min (w + maxSum (Bp.sort (· ≤ ·)) k) ((v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ rB ::ₘ Bp ∧
      fullCycleType z = v ::ₘ rC ::ₘ Cp ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgcd_rBC : ∀ (M : Multiset ℕ), rB ∈ M → rC ∈ M → M.gcd = 1 := by
    intro M hB hC
    rcases hres with ⟨hrBo, rfl, _⟩ | ⟨rfl, hrCo, _⟩
    · exact multiset_gcd_eq_one_of_mem_two_odd hC hB hrBo
    · exact multiset_gcd_eq_one_of_mem_two_odd hB hC hrCo
  have hsum_top_ub : (w + maxSum (Bp.sort (· ≤ ·)) k) +
      ((v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k)) ≤ 2 * (d - f2) - 1 := by
    set Lb := Bp.sort (· ≤ ·)
    set Lc := Cp.sort (· ≤ ·)
    have hLb_len : Lb.length = Bp.card := Multiset.length_sort (· ≤ ·)
    have hLc_len : Lc.length = Cp.card := Multiset.length_sort (· ≤ ·)
    have hLb_sum : Lb.sum = Bp.sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]
    have hLc_sum : Lc.sum = Cp.sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]
    have hcb := minSum_add_maxSum_compl Lb (k := Bp.card - k) (by omega)
    have hcc := minSum_add_maxSum_compl Lc (k := Cp.card - (f1 - 2 - k)) (by omega)
    rw [show Lb.length - (Bp.card - k) = k by omega] at hcb
    rw [show Lc.length - (Cp.card - (f1 - 2 - k)) = f1 - 2 - k by omega] at hcc
    have hmb := minSum_ge_two_mul (L := Lb) (fun x hx => (hBp_bd x ((Multiset.mem_sort (· ≤ ·)).mp hx)).1)
      (k := Bp.card - k) (by omega)
    have hmc := minSum_ge_two_mul (L := Lc) (fun y hy => (hCp_bd y ((Multiset.mem_sort (· ≤ ·)).mp hy)).1)
      (k := Cp.card - (f1 - 2 - k)) (by omega)
    have hrBC5 : 5 ≤ rB + rC := by
      rcases hres with ⟨⟨m, rfl⟩, rfl, _⟩ | ⟨rfl, ⟨m, rfl⟩, _⟩ <;> omega
    omega
  by_cases hlt1 : w + maxSum (Bp.sort (· ≤ ·)) k < (v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k)
  · exact realizable_of_overlap_ge4_lt hf1 hf2 hd_eq hw3 hv3 hrB2 hrC2 hgcd_rBC hBp_bd hCp_bd
      hB_sum hC_sum hBC hk_le hk_f hkc_le hsum_top_ub (by omega) (by omega) hlt1
  by_cases hlt2 : (v - 1) + maxSum (Cp.sort (· ≤ ·)) (f1 - 2 - k) < w + maxSum (Bp.sort (· ≤ ·)) k
  · exact realizable_of_overlap_ge4_gt hf1 hf2 hd_eq hw3 hv3 hrB2 hrC2 hgcd_rBC hBp_bd hCp_bd
      hB_sum hC_sum hBC hk_le hk_f hkc_le hsum_top_ub (by omega) (by omega) hlt2
  exact realizable_of_overlap_ge4_eq hf1 hf2 hd_eq hw3 hv3 hwv7 hrB2 hrC2 hres hBp_bd hCp_bd
    hB_sum hC_sum hBC hk_le hk_f hkc_le hsum_top_ub (by omega)

/-- Full Section 3 (`max ≥ 4`) solver: combines `exists_opposite_coprime_res`, `helly_2edge_ge4`,
    `no_double_J11`, and `realizable_of_overlap_ge4`. -/
private lemma realizable_H2_ge4 {d p q s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hsum : b.card + c.card = p + q)
    (hs_b : s + 2 ≤ b.card) (hs_c : s + 2 ≤ c.card)
    (h1b : 1 ∈ b) (hb1 : b.count 1 = 1) (h1nc : 1 ∉ c)
    (hodd3 : 3 ≤ (b.filter Odd).card + (c.filter Odd).card)
    (hmax_b3 : ∃ x ∈ b, 3 ≤ x) (hmax_c3 : ∃ y ∈ c, 3 ≤ y)
    (hge4 : (∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y))
    (hp_cond : b.count 2 + c.count 2 + 2 ≤ p ∨ 2 * b.count 2 + 4 ≤ p ∨
      (Odd p ∧ 2 * c.count 2 + 2 ≤ p) ∨ (Even p ∧ 2 * c.count 2 + 4 ≤ p)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set b' := b.erase 1
  have hb_eq1 : b = 1 ::ₘ b' := (Multiset.cons_erase h1b).symm
  have h1nb' : 1 ∉ b' := by
    intro hmem
    have h2 : 2 ≤ b.count 1 := by
      rw [hb_eq1, Multiset.count_cons_self]
      have := Multiset.count_pos.mpr hmem; omega
    omega
  have hb'_ne : b' ≠ 0 := by
    intro h0; rw [hb_eq1, h0] at hs_b; simp only [Multiset.card_cons, Multiset.card_zero] at hs_b; omega
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hs_c; omega
  rcases multiset_max_exists hb'_ne with ⟨w, hw_mem, hw_max⟩
  rcases multiset_max_exists hc_ne with ⟨v, hv_mem, hv_max⟩
  set Bp0 := b'.erase w
  set Cp0 := c.erase v
  have hb_form : b = 1 ::ₘ w ::ₘ Bp0 := by rw [hb_eq1, Multiset.cons_erase hw_mem]
  have hc_form : c = v ::ₘ Cp0 := (Multiset.cons_erase hv_mem).symm
  have hw3 : 3 ≤ w := by
    rcases hmax_b3 with ⟨x, hxb, hx3⟩
    have hx_b' : x ∈ b' := by
      rw [hb_eq1] at hxb; rcases Multiset.mem_cons.mp hxb with rfl | h'
      · omega
      · exact h'
    exact le_trans hx3 (hw_max x hx_b')
  have hv3 : 3 ≤ v := by
    rcases hmax_c3 with ⟨y, hyc, hy3⟩; exact le_trans hy3 (hv_max y hyc)
  have hwv7 : 7 ≤ w + v := by
    rcases hge4 with ⟨x, hxb, hx4⟩ | ⟨y, hyc, hy4⟩
    · have hx_b' : x ∈ b' := by
        rw [hb_eq1] at hxb; rcases Multiset.mem_cons.mp hxb with rfl | h'
        · omega
        · exact h'
      have := hw_max x hx_b'; omega
    · have := hv_max y hyc; omega
  have hBp_bd : ∀ x ∈ Bp0, 2 ≤ x ∧ x ≤ w := by
    intro x hx
    have hxb' : x ∈ b' := Multiset.mem_of_mem_erase hx
    have hxb : x ∈ b := hb_eq1 ▸ Multiset.mem_cons_of_mem hxb'
    have hne1 : x ≠ 1 := fun h => h1nb' (h ▸ hxb')
    exact ⟨by have := hb.1 x hxb; omega, hw_max x hxb'⟩
  have hCp_bd : ∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v := by
    intro y hy
    have hyc : y ∈ c := Multiset.mem_of_mem_erase hy
    have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hyc)
    exact ⟨by have := hc.1 y hyc; omega, hv_max y hyc⟩
  have hB_sum : 1 + w + Bp0.sum = d := by
    have := congrArg Multiset.sum hb_form; rw [hb.2.1] at this; simp only [Multiset.sum_cons] at this; omega
  have hC_sum : v + Cp0.sum = d := by
    have := congrArg Multiset.sum hc_form; rw [hc.2.1] at this; simp only [Multiset.sum_cons] at this; omega
  have hB_card : Bp0.card + 2 = b.card := by
    have := congrArg Multiset.card hb_form; simp only [Multiset.card_cons] at this; omega
  have hC_card : Cp0.card + 1 = c.card := by
    have := congrArg Multiset.card hc_form; simp only [Multiset.card_cons] at this; omega
  rw [hb_form, hc_form] at hodd3 hp_cond
  rcases exists_opposite_coprime_res hp3 hpq hs2 hd_eq hw3 hv3 hwv7 hBp_bd hCp_bd hB_sum hC_sum
      (by omega) (by omega) (by omega) hodd3 hp_cond with
    ⟨rB, rC, Bp, Cp, hBp_eq, hCp_eq, hrB2, hrB_w, hrC2, hrC_v, hrB_s, hrC_s, hrB_v, hrC_w, hres⟩
  have hb_full : b = 1 ::ₘ w ::ₘ rB ::ₘ Bp := by rw [hb_form, hBp_eq]
  have hc_full : c = v ::ₘ rC ::ₘ Cp := by rw [hc_form, hCp_eq]
  rw [hb_full, hc_full]
  have hBp_bd' : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w := fun x hx => hBp_bd x (hBp_eq ▸ Multiset.mem_cons_of_mem hx)
  have hCp_bd' : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v := fun y hy => hCp_bd y (hCp_eq ▸ Multiset.mem_cons_of_mem hy)
  have hBp_c : Bp.card + 1 = Bp0.card := by
    have := congrArg Multiset.card hBp_eq; simp only [Multiset.card_cons] at this; omega
  have hCp_c : Cp.card + 1 = Cp0.card := by
    have := congrArg Multiset.card hCp_eq; simp only [Multiset.card_cons] at this; omega
  have hBp_s : rB + Bp.sum = Bp0.sum := by
    have := congrArg Multiset.sum hBp_eq; simp only [Multiset.sum_cons] at this; omega
  have hCp_s : rC + Cp.sum = Cp0.sum := by
    have := congrArg Multiset.sum hCp_eq; simp only [Multiset.sum_cons] at this; omega
  set Lb := Bp.sort (· ≤ ·)
  set Lc := Cp.sort (· ≤ ·)
  have hsort_b : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort Bp (· ≤ ·)
  have hsort_c : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort Cp (· ≤ ·)
  have hLb_len : Lb.length = Bp.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = Cp.card := Multiset.length_sort (· ≤ ·)
  have hLb_sum : Lb.sum = Bp.sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]
  have hLc_sum : Lc.sum = Cp.sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]
  have hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w := fun x hx => hBp_bd' x ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v := fun y hy => hCp_bd' y ((Multiset.mem_sort (· ≤ ·)).mp hy)
  have hrBC5 : 5 ≤ rB + rC := by
    rcases hres with ⟨⟨m, rfl⟩, rfl, _⟩ | ⟨rfl, ⟨m, rfl⟩, _, _⟩ <;> omega
  have hres_short : (Odd rB ∧ rC = 2 ∧ (5 ≤ rB → rB - 2 ≤ Cp.count 2)) ∨
      (rB = 2 ∧ Odd rC ∧ (5 ≤ rC → rC - 3 ≤ Bp.count 2)) := by
    rcases hres with h | ⟨h1, h2, h3, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3⟩
  -- Run Helly at f1 = q first; if J(1, 1), run Helly at f1 = p; double J(1, 1) is impossible!
  rcases helly_2edge_ge4 (d := d) (f1 := q) (f2 := p) hsort_b hsort_c (by omega) hp3 hs2 (by omega)
      hw3 hv3 hwv7 hrB2 hrC2 hrBC5 hrB_s hrC_s hrB_v hrC_w hLb_bd hLc_bd
      (by omega) (by omega) (by omega) with
    ⟨k1, hk1_le, hk1_f, hkc1_le, hov1⟩ | ⟨k1, hk1_lt, hkc1_pos, hkc1_le, hj1_p, hj1_q⟩
  · rcases realizable_of_overlap_ge4 (d := d) (f1 := q) (f2 := p) (by omega) hp3 hs2 (by omega)
        hw3 hv3 hwv7 hrB2 hrB_w hrC2 hrC_v hres_short hBp_bd' hCp_bd'
        (by omega) (by omega) (by omega) (by omega) hk1_f (by omega) hov1 with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  · rcases helly_2edge_ge4 (d := d) (f1 := p) (f2 := q) hsort_b hsort_c hp3 (by omega) hs2 hd_eq
        hw3 hv3 hwv7 hrB2 hrC2 hrBC5 hrB_s hrC_s (by omega) (by omega) hLb_bd hLc_bd
        (by omega) (by omega) (by omega) with
      ⟨k2, hk2_le, hk2_f, hkc2_le, hov2⟩ | ⟨k2, hk2_lt, hkc2_pos, hkc2_le, hj2_p, hj2_q⟩
    · exact realizable_of_overlap_ge4 (d := d) (f1 := p) (f2 := q) hp3 (by omega) hs2 hd_eq
        hw3 hv3 hwv7 hrB2 hrB_w hrC2 hrC_v hres_short hBp_bd' hCp_bd'
        (by omega) (by omega) (by omega) (by omega) hk2_f (by omega) hov2
    · have hres_nod : (Odd rB ∧ rC = 2) ∨ (rB = 2 ∧ Odd rC ∧ ∀ x ∈ Lb, Odd x → 2 ∈ Lc → rC < x) := by
        rcases hres with ⟨h1, h2, _⟩ | ⟨h1, h2, _, h4⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2, fun x hx hxo h2c =>
            h4 x ((Multiset.mem_sort (· ≤ ·)).mp hx) hxo ((Multiset.mem_sort (· ≤ ·)).mp h2c)⟩
      exact False.elim (no_double_J11 hsort_b hsort_c hp3 hpq hs2 hd_eq hw3 hv3 hwv7
        hrB2 hrB_w hrC2 hrC_v hres_nod hLb_bd hLc_bd (by omega) (by omega) (by omega)
        (by omega) (by omega) hk1_lt hkc1_pos hkc1_le hj1_p hj1_q
        hk2_lt hkc2_pos hkc2_le hj2_p hj2_q)

/-- Split `a` with `(a.filter (2 ≤ ·)).card = 2` into `p ::ₘ q ::ₘ replicate (a.count 1) 1`. -/
private lemma a_split_r2_local {d : ℕ} {a : Multiset ℕ} (ha : Branch d a)
    (hr2 : (a.filter (2 ≤ ·)).card = 2) :
    ∃ p q : ℕ, 2 ≤ p ∧ p ≤ q ∧ a = p ::ₘ q ::ₘ Multiset.replicate (a.count 1) 1 := by
  have hlen2 : (a.filter (2 ≤ ·)).card = 2 := hr2
  rcases Multiset.card_eq_two.mp hlen2 with ⟨u, v, huv⟩
  have hu2 : 2 ≤ u := (Multiset.mem_filter.mp (show u ∈ a.filter (2 ≤ ·) by rw [huv]; simp)).2
  have hv2 : 2 ≤ v := (Multiset.mem_filter.mp (show v ∈ a.filter (2 ≤ ·) by rw [huv]; simp)).2
  have hones : a.filter (fun x => ¬ (2 ≤ x)) = Multiset.replicate (a.count 1) 1 := by
    ext k
    rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · by_cases hlt : 2 ≤ k
      · simp [hlt, Ne.symm hk1]
      · have hc0 : a.count k = 0 :=
          Multiset.count_eq_zero.mpr (fun hm => by have := ha.1 k hm; omega)
        simp [hlt, hc0, Ne.symm hk1]
  have hpart : a = a.filter (2 ≤ ·) + a.filter (fun x => ¬ (2 ≤ x)) :=
    (Multiset.filter_add_not (2 ≤ ·) a).symm
  rw [huv, hones] at hpart
  rcases le_total u v with hle | hle
  · refine ⟨u, v, hu2, hle, ?_⟩
    conv_lhs => rw [hpart]
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  · refine ⟨v, u, hv2, hle, ?_⟩
    conv_lhs => rw [hpart]
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rw [Multiset.cons_swap]

/-- Unified normalized solver for `H2` (with unique leaf `1 ∈ b`, `1 ∉ c`). -/
private lemma realizable_H2_norm {d p q s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hsum : b.card + c.card = p + q)
    (hs_b : s + 2 ≤ b.card) (hs_c : s + 2 ≤ c.card)
    (h1b : 1 ∈ b) (hb1 : b.count 1 = 1) (h1nc : 1 ∉ c)
    (hmax_b3 : ∃ x ∈ b, 3 ≤ x) (hmax_c3 : ∃ y ∈ c, 3 ≤ y)
    (hodd3 : 3 ≤ (b.filter Odd).card + (c.filter Odd).card)
    (hp_cond : b.count 2 + c.count 2 + 2 ≤ p ∨ 2 * b.count 2 + 4 ≤ p ∨
      (Odd p ∧ 2 * c.count 2 + 2 ≤ p) ∨ (Even p ∧ 2 * c.count 2 + 4 ≤ p)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hge4 : (∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)
  · exact realizable_H2_ge4 hb hc hp3 hpq hs2 hd_eq hsum hs_b hs_c h1b hb1 h1nc hodd3 hmax_b3 hmax_c3 hge4 hp_cond
  · push Not at hge4
    have hmax_b : ∀ x ∈ b, x ≤ 3 := fun x hx => by have := hge4.1 x hx; omega
    have hmax_c : ∀ y ∈ c, y ≤ 3 := fun y hy => by have := hge4.2 y hy; omega
    have hex_b3 : 3 ∈ b := by
      rcases hmax_b3 with ⟨x, hxb, hx3⟩
      have := hmax_b x hxb; exact (show x = 3 by omega) ▸ hxb
    have hex_c3 : 3 ∈ c := by
      rcases hmax_c3 with ⟨y, hyc, hy3⟩
      have := hmax_c y hyc; exact (show y = 3 by omega) ▸ hyc
    exact realizable_H2_33 hb hc hp3 hpq hs2 hd_eq hsum hs_b hs_c h1b hb1 h1nc hex_b3 hex_c3 hmax_b hmax_c

/-- Main theorem proving `H2` of the parent reduction. -/
private theorem h2_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hr2 h2a hone hmax_odd hfew _ _ _ _
  rcases a_split_r2_local ha hr2 with ⟨p, q, hp2, hpq, ha_eq⟩
  set s := a.count 1
  have ha_card : a.card = 2 + s := by
    have := congrArg Multiset.card ha_eq; simp only [Multiset.card_cons, Multiset.card_replicate] at this; omega
  have hd_eq : p + q + s = d := by
    have := congrArg Multiset.sum ha_eq; rw [ha.2.1] at this
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this; omega
  have hs2 : 2 ≤ s := by omega
  have hp3 : 3 ≤ p := by
    have hne2 : p ≠ 2 := fun h => h2a (by rw [ha_eq, h]; exact Multiset.mem_cons_self 2 _)
    omega
  have hbc_sum : b.card + c.card = p + q := by omega
  have hs_b : s + 2 ≤ b.card := by omega
  have hs_c : s + 2 ≤ c.card := by omega
  rcases hfew with ⟨p', hp'_mem, _, hp'_min, hp'_cond⟩
  have hp'_eq : p' = p := by
    have hle1 : p' ≤ p := hp'_min p (ha_eq ▸ Multiset.mem_cons_self p _) (by omega)
    rw [ha_eq] at hp'_mem
    rcases Multiset.mem_cons.mp hp'_mem with rfl | h1
    · rfl
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · omega
      · have := (Multiset.mem_replicate.mp h2).2; omega
  rw [hp'_eq] at hp'_cond
  rw [ha_eq]
  rcases hmax_odd with ⟨hmax_b3, hmax_c3, hodd3⟩
  rcases hone with ⟨h1b, h1nc, hb1⟩ | ⟨h1nb, h1c, hc1⟩
  · have hpc : b.count 2 + c.count 2 + 2 ≤ p ∨ 2 * b.count 2 + 4 ≤ p ∨
        (Odd p ∧ 2 * c.count 2 + 2 ≤ p) ∨ (Even p ∧ 2 * c.count 2 + 4 ≤ p) := by
      rcases hp'_cond with h | ⟨_, h⟩ | ⟨⟨_, h1c', _⟩, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h1c' h1nc
    exact realizable_H2_norm hb hc hp3 hpq hs2 hd_eq hbc_sum hs_b hs_c h1b hb1 h1nc hmax_b3 hmax_c3 hodd3 hpc
  · have hpc : c.count 2 + b.count 2 + 2 ≤ p ∨ 2 * c.count 2 + 4 ≤ p ∨
        (Odd p ∧ 2 * b.count 2 + 2 ≤ p) ∨ (Even p ∧ 2 * b.count 2 + 4 ≤ p) := by
      rcases hp'_cond with h | ⟨⟨h1b', _, _⟩, _⟩ | ⟨_, h⟩
      · exact Or.inl (by omega)
      · exact absurd h1b' h1nb
      · exact Or.inr h
    exact realizable_swap_bc (realizable_H2_norm hc hb hp3 hpq hs2 hd_eq (by omega) hs_c hs_b
      h1c hc1 h1nb hmax_c3 hmax_b3 (by omega) hpc)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2.h2_main
