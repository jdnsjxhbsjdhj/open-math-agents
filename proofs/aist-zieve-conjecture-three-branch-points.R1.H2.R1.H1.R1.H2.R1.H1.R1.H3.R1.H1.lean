import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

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

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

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

private lemma perm_swap_alg {d : ℕ} {x y z : Perm (Fin d)} (h : x * y * z = 1) :
    x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
  have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h)
  have h2 : z⁻¹ * y⁻¹ = x := by
    have := congrArg Inv.inv h1
    simpa [mul_inv_rev] using this
  rw [mul_assoc, h2, inv_mul_cancel]

private lemma perm_swap_tr {d : ℕ} {x y z : Perm (Fin d)} (htr : Transitive x y z) :
    Transitive x⁻¹ z⁻¹ y⁻¹ := by
  have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
      Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
    rw [Subgroup.closure_le]
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using Subgroup.inv_mem _
        (Subgroup.subset_closure (by simp : s⁻¹ ∈ ({s⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    · simpa using Subgroup.inv_mem _
        (Subgroup.subset_closure (by simp : s⁻¹ ∈ ({x⁻¹, z⁻¹, s⁻¹} : Set (Perm (Fin d)))))
    · simpa using Subgroup.inv_mem _
        (Subgroup.subset_closure (by simp : s⁻¹ ∈ ({x⁻¹, s⁻¹, y⁻¹} : Set (Perm (Fin d)))))
  intro i j
  rcases htr i j with ⟨g, hg, hgj⟩
  exact ⟨g, hsub hg, hgj⟩

private lemma realizable_swap {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hfx], by rw [fullCycleType_inv, hfz],
    by rw [fullCycleType_inv, hfy], perm_swap_alg hxyz, perm_swap_tr htr⟩

private lemma base_cycle_one :
    ∃ (x y z : Perm (Fin 2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      x = 1 ∧ y = swap (0 : Fin 2) 1 ∧ z = swap (0 : Fin 2) 1 ∧
      fullCycleType x = {1, 1} ∧ fullCycleType y = {2} ∧ fullCycleType z = {2} ∧
      oL y 0 = 2 ∧ oL y 1 = 2 ∧ oL z 0 = 2 ∧ oL z 1 = 2 := by
  have hsw_fct : fullCycleType (swap (0 : Fin 2) 1) = {2} := by
    have hnot : ¬ (1 : Perm (Fin 2)).SameCycle 0 1 := fun h => by
      exact absurd (h.eq_of_left rfl) (by decide)
    have h := fullCycleType_mul_swap (1 : Perm (Fin 2)) hnot
    have ho0 : oL (1 : Perm (Fin 2)) 0 = 1 := (oL_eq_one_iff 1 0).mpr rfl
    have ho1 : oL (1 : Perm (Fin 2)) 1 = 1 := (oL_eq_one_iff 1 1).mpr rfl
    rw [one_mul, ho0, ho1] at h
    have hf1 : fullCycleType (1 : Perm (Fin 2)) = {1, 1} := by simp [fullCycleType]
    rw [hf1] at h
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at h
    exact add_right_cancel (by simpa [add_comm] using h :
      fullCycleType (swap (0 : Fin 2) 1) + ({1} + {1}) = {2} + ({1} + {1}))
  have hoL_sw0 : oL (swap (0 : Fin 2) 1) 0 = 2 := by
    have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1 := ⟨1, by decide⟩
    have hset : orbSet (swap (0 : Fin 2) 1) 0 = Finset.univ := by
      ext w; fin_cases w
      · exact ⟨fun _ => Finset.mem_univ _, fun _ => mem_orbSet.mpr (SameCycle.refl _ _)⟩
      · exact ⟨fun _ => Finset.mem_univ _, fun _ => mem_orbSet.mpr h01⟩
    simp [oL, hset]
  have hoL_sw1 : oL (swap (0 : Fin 2) 1) 1 = 2 := by
    have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1 := ⟨1, by decide⟩
    rw [← oL_of_sameCycle h01, hoL_sw0]
  refine ⟨1, swap (0 : Fin 2) 1, swap (0 : Fin 2) 1, by simp, ?_, rfl, rfl, rfl, ?_, hsw_fct, hsw_fct,
    hoL_sw0, hoL_sw1, hoL_sw0, hoL_sw1⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  · simp [fullCycleType]

/-- Subdividing an `(f1, f2)`-edge `u` adds a fresh white 2-vertex `{0, 1}` and black 2-vertex `{0, u''}`,
    increments both `f1` and `f2` by 1, and preserves `u''` as an `(f1 + 1, f2 + 1)`-edge. -/
private lemma lift_subdiv {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hnx : ¬ x.SameCycle u (y u)) :
    let u2 : Fin (d + 2) := u.succ.succ
    let yu2 : Fin (d + 2) := (y u).succ.succ
    let x0 : Perm (Fin (d + 2)) := ext0 (ext0 x)
    let y0 : Perm (Fin (d + 2)) := ext0 (ext0 y)
    let z0 : Perm (Fin (d + 2)) := ext0 (ext0 z)
    let x' : Perm (Fin (d + 2)) := swap u2 1 * x0 * swap yu2 0
    let y' : Perm (Fin (d + 2)) := y0 * swap 0 1
    let z' : Perm (Fin (d + 2)) := (swap u2 1 * z0 * swap u2 1) * swap u2 0
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x u, oL x (y u)} = fullCycleType x + {oL x u + 1, oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    oL x' u2 = oL x u + 1 ∧ oL x' yu2 = oL x (y u) + 1 ∧ ¬ x'.SameCycle u2 yu2 ∧
    y' u2 = yu2 ∧ oL y' u2 = oL y u ∧ ¬ y'.SameCycle 0 u2 ∧
    y' 0 = 1 ∧ y' 1 = 0 ∧ oL y' 0 = 2 ∧
    x'.SameCycle u2 1 ∧ x'.SameCycle yu2 0 ∧
    z' 0 = u2 ∧ z' u2 = 0 ∧ oL z' 0 = 2 := by
  intro u2 yu2 x0 y0 z0 x' y' z'
  have hu2_ne0 : u2 ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
  have hu2_ne1 : u2 ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have hyu2_ne0 : yu2 ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
  have hyu2_ne1 : yu2 ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero (y u) (Fin.succ_injective _ h)
  have h01 : (0 : Fin (d + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hy0_0 : y0 0 = 0 := ext0_zero _
  have hy0_1 : y0 1 = 1 := by change ext0 (ext0 y) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ; rw [ext0_succ, ext0_zero]
  have hz0_0 : z0 0 = 0 := ext0_zero _
  have hz0_1 : z0 1 = 1 := by change ext0 (ext0 z) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ; rw [ext0_succ, ext0_zero]
  have hx0_0 : x0 0 = 0 := ext0_zero _
  have hx0_1 : x0 1 = 1 := by change ext0 (ext0 x) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ; rw [ext0_succ, ext0_zero]
  have hy0_u2 : y0 u2 = yu2 := by simp [y0, u2, yu2, ext0_succ]
  have hcomm_y : swap yu2 0 * y0 = y0 * swap u2 0 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0; simp [hy0_0, hy0_u2]
    · by_cases hvu : v = u2
      · subst hvu; simp [hy0_0, hy0_u2]
      · have hyv0 : y0 v ≠ 0 := fun h => hv0 (y0.injective (h.trans hy0_0.symm))
        have hyvu : y0 v ≠ yu2 := fun h => hvu (y0.injective (h.trans hy0_u2.symm))
        rw [swap_apply_of_ne_of_ne hvu hv0, swap_apply_of_ne_of_ne hyvu hyv0]
  have hsw1 : swap u2 0 * swap 0 1 * swap u2 1 = swap 0 1 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0
      rw [swap_apply_of_ne_of_ne hu2_ne0.symm h01, swap_apply_left,
        swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm]
    · by_cases hv1 : v = 1
      · subst hv1
        rw [swap_apply_right, swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1, swap_apply_left, swap_apply_right]
      · by_cases hvu : v = u2
        · subst hvu
          rw [swap_apply_left, swap_apply_right, swap_apply_right,
            swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1]
        · rw [swap_apply_of_ne_of_ne hvu hv1, swap_apply_of_ne_of_ne hv0 hv1,
            swap_apply_of_ne_of_ne hvu hv0]
  have hsw2 : swap 0 1 * swap u2 1 * swap u2 0 = swap u2 1 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0
      rw [swap_apply_right, swap_apply_left, swap_apply_right,
        swap_apply_of_ne_of_ne hu2_ne0.symm h01]
    · by_cases hv1 : v = 1
      · subst hv1
        rw [swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm, swap_apply_right,
          swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1]
      · by_cases hvu : v = u2
        · subst hvu
          rw [swap_apply_left, swap_apply_of_ne_of_ne hu2_ne0.symm h01, swap_apply_left,
            swap_apply_left]
        · rw [swap_apply_of_ne_of_ne hvu hv0, swap_apply_of_ne_of_ne hvu hv1,
            swap_apply_of_ne_of_ne hv0 hv1]
  have hcomm_z : swap 0 1 * z0 = z0 * swap 0 1 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0; simp [hz0_0, hz0_1]
    · by_cases hv1 : v = 1
      · subst hv1; simp [hz0_0, hz0_1]
      · have hzv0 : z0 v ≠ 0 := fun h => hv0 (z0.injective (h.trans hz0_0.symm))
        have hzv1 : z0 v ≠ 1 := fun h => hv1 (z0.injective (h.trans hz0_1.symm))
        rw [swap_apply_of_ne_of_ne hv0 hv1, swap_apply_of_ne_of_ne hzv0 hzv1]
  have hxyz0 : x0 * y0 * z0 = 1 := by
    simp only [x0, y0, z0, ← ext0_mul, hxyz, ext0_one]
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z'
        = swap u2 1 * x0 * (swap yu2 0 * y0) * swap 0 1 * (swap u2 1 * z0 * swap u2 1) * swap u2 0 := by
            simp only [x', y', z']; group
      _ = swap u2 1 * x0 * (y0 * swap u2 0) * swap 0 1 * (swap u2 1 * z0 * swap u2 1) * swap u2 0 := by
            rw [hcomm_y]
      _ = swap u2 1 * x0 * y0 * (swap u2 0 * swap 0 1 * swap u2 1) * z0 * swap u2 1 * swap u2 0 := by
            group
      _ = swap u2 1 * x0 * y0 * (swap 0 1 * z0) * swap u2 1 * swap u2 0 := by
            rw [hsw1]; group
      _ = swap u2 1 * x0 * y0 * (z0 * swap 0 1) * swap u2 1 * swap u2 0 := by
            rw [hcomm_z]
      _ = swap u2 1 * (x0 * y0 * z0) * (swap 0 1 * swap u2 1 * swap u2 0) := by group
      _ = swap u2 1 * 1 * swap u2 1 := by rw [hxyz0, hsw2]
      _ = 1 := by simp
  -- Basic action values of y' and z'
  have hy'_0 : y' 0 = 1 := by simp [y', hy0_1]
  have hy'_1 : y' 1 = 0 := by simp [y', hy0_0]
  have hy'_u2 : y' u2 = yu2 := by
    simp only [y', Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1, hy0_u2]
  have hz'_0 : z' 0 = u2 := by
    simp only [z', Perm.mul_apply]
    rw [swap_apply_right, swap_apply_left, hz0_1, swap_apply_right]
  have hz'_u2 : z' u2 = 0 := by
    simp only [z', Perm.mul_apply]
    rw [swap_apply_left, swap_apply_of_ne_of_ne hu2_ne0.symm h01, hz0_0,
      swap_apply_of_ne_of_ne hu2_ne0.symm h01]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hy'G : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz'G : z' ∈ G := Subgroup.subset_closure (by simp)
    have hstep_y : ∀ a : Fin d, y' a.succ.succ = (y a).succ.succ := by
      intro a
      have ha0 : a.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
      have ha1 : a.succ.succ ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
      simp only [y', Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne ha0 ha1]; simp [y0, ext0_succ]
    have hstep_z : ∀ a : Fin d, ∃ g ∈ G, g a.succ.succ = (z a).succ.succ := by
      intro a
      by_cases hau : a = u
      · rw [hau]
        by_cases hzu : z u = u
        · exact ⟨1, G.one_mem, by rw [hzu]; rfl⟩
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz'G hy'G) hz'G, ?_⟩
          simp only [Perm.mul_apply]
          rw [show u.succ.succ = u2 from rfl, hz'_u2, hy'_0]
          have hz'_1 : z' 1 = (z u).succ.succ := by
            simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm, swap_apply_right]
            have hzu2 : z0 u2 = (z u).succ.succ := by simp [z0, u2, ext0_succ]
            rw [hzu2]
            have hne_u : (z u).succ.succ ≠ u2 := fun h =>
              hzu (Fin.succ_injective _ (Fin.succ_injective _ h))
            have hne_1 : (z u).succ.succ ≠ (1 : Fin (d + 2)) := fun h =>
              Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
            exact swap_apply_of_ne_of_ne hne_u hne_1
          exact hz'_1
      · have ha0 : a.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
        have ha1 : a.succ.succ ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
        have hau2 : a.succ.succ ≠ u2 := fun h => hau (Fin.succ_injective _ (Fin.succ_injective _ h))
        have hza : z0 a.succ.succ = (z a).succ.succ := by simp [z0, ext0_succ]
        by_cases hza_u : z a = u
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz'G hy'G) hz'G, ?_⟩
          simp only [Perm.mul_apply]
          have hz_a : z' a.succ.succ = 1 := by
            simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hau2 ha0,
              swap_apply_of_ne_of_ne hau2 ha1, hza, hza_u]
            exact swap_apply_left u2 1
          rw [hz_a, hy'_1, hz'_0, hza_u]
        · refine ⟨z', hz'G, ?_⟩
          simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hau2 ha0,
            swap_apply_of_ne_of_ne hau2 ha1, hza]
          have hne_u : (z a).succ.succ ≠ u2 := fun h =>
            hza_u (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hne_1 : (z a).succ.succ ≠ (1 : Fin (d + 2)) := fun h =>
            Fin.succ_ne_zero (z a) (Fin.succ_injective _ h)
          exact swap_apply_of_ne_of_ne hne_u hne_1
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ a : Fin d, ∃ g ∈ G, g a.succ.succ = (g0 a).succ.succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact ⟨y', hy'G, hstep_y a⟩
        · exact hstep_z a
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
        have h' : g (f⁻¹ a).succ.succ = a.succ.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ v : Fin (d + 2), ∃ g ∈ G, g 0 = v := by
      intro v
      refine Fin.cases ⟨1, G.one_mem, rfl⟩ (Fin.cases ⟨y', hy'G, hy'_0⟩ (fun a => ?_)) v
      rcases htr_yz u a with ⟨g0, hg0, hga⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgu⟩
      exact ⟨g * z', G.mul_mem hg hz'G, by rw [Perm.mul_apply, hz'_0, hgu, hga]⟩
    intro i j
    rcases hreach0 i with ⟨gi, hgi, hi⟩
    rcases hreach0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  -- Cycle types of y' and z'
  have hny01 : ¬ y0.SameCycle 0 1 := fun h => h01 (h.eq_of_left hy0_0)
  have hfy' : fullCycleType y' = fullCycleType y + {2} := by
    have h := fullCycleType_mul_swap y0 hny01
    have hfy0 : fullCycleType y0 = fullCycleType y + {1} + {1} := by
      simp [y0, ext0_fullCycleType]
    have ho0 : oL y0 0 = 1 := (oL_eq_one_iff y0 0).mpr hy0_0
    have ho1 : oL y0 1 = 1 := (oL_eq_one_iff y0 1).mpr hy0_1
    rw [hfy0, ho0, ho1] at h
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at h
    have hcancel : fullCycleType y' + ({1} + {1}) = (fullCycleType y + {2}) + ({1} + {1}) := by
      dsimp only [y']; rw [h]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = fullCycleType z + {2} := by
    let zc := swap u2 1 * z0 * swap u2 1
    have hzc_u2 : zc u2 = u2 := by simp [zc, hz0_1]
    have hzc_0 : zc 0 = 0 := by
      simp [zc, swap_apply_of_ne_of_ne hu2_ne0.symm h01, hz0_0]
    have hnz : ¬ zc.SameCycle u2 0 := fun h => hu2_ne0 (h.eq_of_left hzc_u2)
    have h := fullCycleType_mul_swap zc hnz
    have hfzc : fullCycleType zc = fullCycleType z + {1} + {1} := by
      have hconj : zc = swap u2 1 * z0 * (swap u2 1)⁻¹ := by simp [zc]
      rw [hconj, fullCycleType_conj]
      simp [z0, ext0_fullCycleType]
    have ho_u2 : oL zc u2 = 1 := (oL_eq_one_iff zc u2).mpr hzc_u2
    have ho_0 : oL zc 0 = 1 := (oL_eq_one_iff zc 0).mpr hzc_0
    rw [hfzc, ho_u2, ho_0] at h
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at h
    have hcancel : fullCycleType z' + ({1} + {1}) = (fullCycleType z + {2}) + ({1} + {1}) := by
      dsimp only [z']; rw [show swap u2 1 * z0 * swap u2 1 = zc from rfl, h]; abel
    exact add_right_cancel hcancel
  -- Cycle type and orbits of x' = swap u2 1 * (x0 * swap yu2 0)
  let x1 := x0 * swap yu2 0
  have hnx0_yu : ¬ x0.SameCycle yu2 0 := fun h => hyu2_ne0 (h.symm.eq_of_left hx0_0).symm
  have hoL_x0_u2 : oL x0 u2 = oL x u := by simp [x0, u2, ext0_oL_succ]
  have hoL_x0_yu2 : oL x0 yu2 = oL x (y u) := by simp [x0, yu2, ext0_oL_succ]
  have hoL_x0_0 : oL x0 0 = 1 := (oL_eq_one_iff x0 0).mpr hx0_0
  have hoL_x0_1 : oL x0 1 = 1 := (oL_eq_one_iff x0 1).mpr hx0_1
  have hnx0_u_yu : ¬ x0.SameCycle yu2 u2 := by
    intro hsc
    have h1 : (ext0 x).SameCycle (y u).succ u.succ := (ext0_sameCycle_succ (ext0 x) (y u).succ u.succ).mp hsc
    exact hnx ((ext0_sameCycle_succ x (y u) u).mp h1).symm
  have hnx0_0_u : ¬ x0.SameCycle 0 u2 := fun h => hu2_ne0 (h.eq_of_left hx0_0).symm
  have hnx0_yu_1 : ¬ x0.SameCycle yu2 1 := fun h => hyu2_ne1 (h.symm.eq_of_left hx0_1).symm
  have hnx0_0_1 : ¬ x0.SameCycle 0 1 := fun h => h01 (h.eq_of_left hx0_0)
  have hnx0_u_1 : ¬ x0.SameCycle u2 1 := fun h => hu2_ne1 (h.symm.eq_of_left hx0_1).symm
  have hnx1_u_1 : ¬ x1.SameCycle u2 1 := by
    rw [sameCycle_mul_swap_other x0 hnx0_u_yu hnx0_0_u]; exact hnx0_u_1
  have hoL_x1_u2 : oL x1 u2 = oL x u := by
    rw [oL_mul_swap_other x0 hnx0_u_yu hnx0_0_u, hoL_x0_u2]
  have hoL_x1_1 : oL x1 1 = 1 := by
    rw [oL_mul_swap_other x0 hnx0_yu_1 hnx0_0_1, hoL_x0_1]
  have hoL_x1_yu2 : oL x1 yu2 = oL x (y u) + 1 := by
    rw [oL_mul_swap_left x0 hnx0_yu, hoL_x0_yu2, hoL_x0_0]
  have hfx1 : fullCycleType x1 + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} + {1} := by
    have h := fullCycleType_mul_swap x0 hnx0_yu
    have hfx0 : fullCycleType x0 = fullCycleType x + {1} + {1} := by simp [x0, ext0_fullCycleType]
    rw [hfx0, hoL_x0_yu2, hoL_x0_0] at h
    have hp : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hp] at h
    have hc : (fullCycleType x1 + {oL x (y u)}) + {1} =
        (fullCycleType x + {oL x (y u) + 1} + {1}) + {1} := by
      calc (fullCycleType x1 + {oL x (y u)}) + {1}
          = fullCycleType x1 + ({oL x (y u)} + {1}) := by abel
        _ = fullCycleType x + {1} + {1} + {oL x (y u) + 1} := h
        _ = (fullCycleType x + {oL x (y u) + 1} + {1}) + {1} := by abel
    exact add_right_cancel hc
  -- Notice x' = swap u2 1 * x1 = swap u2 1 * (x1 * swap u2 1) * (swap u2 1)⁻¹!
  have hx'_conj : x' = swap u2 1 * (x1 * swap u2 1) * (swap u2 1)⁻¹ := by
    simp [x', x1, mul_assoc]
  have hfx' : fullCycleType x' + {oL x u, oL x (y u)} =
      fullCycleType x + {oL x u + 1, oL x (y u) + 1} := by
    rw [hx'_conj, fullCycleType_conj]
    have h := fullCycleType_mul_swap x1 hnx1_u_1
    rw [hoL_x1_u2, hoL_x1_1] at h
    have hp1 : ({oL x u, 1} : Multiset ℕ) = {oL x u} + {1} := rfl
    have hp2 : ({oL x u, oL x (y u)} : Multiset ℕ) = {oL x u} + {oL x (y u)} := rfl
    have hp3 : ({oL x u + 1, oL x (y u) + 1} : Multiset ℕ) = {oL x u + 1} + {oL x (y u) + 1} := rfl
    rw [hp1] at h; rw [hp2, hp3]
    have hc : (fullCycleType (x1 * swap u2 1) + {oL x u} + {oL x (y u)}) + {1} =
        (fullCycleType x + {oL x u + 1} + {oL x (y u) + 1}) + {1} := by
      calc (fullCycleType (x1 * swap u2 1) + {oL x u} + {oL x (y u)}) + {1}
          = (fullCycleType (x1 * swap u2 1) + ({oL x u} + {1})) + {oL x (y u)} := by abel
        _ = (fullCycleType x1 + {oL x u + 1}) + {oL x (y u)} := by rw [h]
        _ = (fullCycleType x1 + {oL x (y u)}) + {oL x u + 1} := by abel
        _ = (fullCycleType x + {oL x (y u) + 1} + {1}) + {oL x u + 1} := by rw [hfx1]
        _ = (fullCycleType x + {oL x u + 1} + {oL x (y u) + 1}) + {1} := by abel
    have hc' : fullCycleType (x1 * swap u2 1) + {oL x u} + {oL x (y u)} =
        fullCycleType x + {oL x u + 1} + {oL x (y u) + 1} := add_right_cancel hc
    simpa [add_assoc] using hc'
  -- Orbits of x' at u2, 1, yu2, 0
  have hsc_x'_iff : ∀ a b : Fin (d + 2),
      x'.SameCycle a b ↔ (x1 * swap u2 1).SameCycle (swap u2 1 a) (swap u2 1 b) := by
    intro a b
    rw [hx'_conj]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [conj_zpow, Perm.mul_apply, Perm.mul_apply] at hn
      have h1 := congrArg (swap u2 1) hn
      simpa using h1
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [conj_zpow, Perm.mul_apply, Perm.mul_apply]
      simpa using congrArg (swap u2 1) hn
  have hoL_x'_eq : ∀ a : Fin (d + 2), oL x' a = oL (x1 * swap u2 1) (swap u2 1 a) := by
    intro a
    simp only [oL]
    refine Finset.card_bij (fun b _ => swap u2 1 b) ?_ ?_ ?_
    · intro b hb; rw [mem_orbSet] at hb ⊢; exact (hsc_x'_iff a b).mp hb
    · intro b1 _ b2 _ h; exact (swap u2 1).injective h
    · intro b hb; refine ⟨swap u2 1 b, ?_, by simp⟩
      rw [mem_orbSet] at hb ⊢; exact (hsc_x'_iff a (swap u2 1 b)).mpr (by simpa using hb)
  have hsc_x'_u2_1 : x'.SameCycle u2 1 := by
    rw [hsc_x'_iff, swap_apply_left, swap_apply_right]
    exact ((sameCycle_mul_swap x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).symm
  have hoL_x'_u2 : oL x' u2 = oL x u + 1 := by
    rw [oL_of_sameCycle hsc_x'_u2_1, hoL_x'_eq, swap_apply_right,
      oL_mul_swap_left x1 hnx1_u_1, hoL_x1_u2, hoL_x1_1]
  have hnx1_u_yu : ¬ x1.SameCycle u2 yu2 := by
    rw [sameCycle_mul_swap_other x0 hnx0_u_yu hnx0_0_u]
    exact fun h => hnx0_u_yu h.symm
  have hnx1_1_yu : ¬ x1.SameCycle 1 yu2 := by
    rw [sameCycle_mul_swap_other x0 hnx0_yu_1 hnx0_0_1]
    exact fun h => hnx0_yu_1 h.symm
  have hsw_yu2 : swap u2 1 yu2 = yu2 := by
    have hne : yu2 ≠ u2 := fun h => hnx0_u_yu (h ▸ SameCycle.refl _ _)
    exact swap_apply_of_ne_of_ne hne hyu2_ne1
  have hsw_0 : swap u2 1 0 = 0 := swap_apply_of_ne_of_ne hu2_ne0.symm h01
  have hoL_x'_yu2 : oL x' yu2 = oL x (y u) + 1 := by
    rw [hoL_x'_eq, hsw_yu2, oL_mul_swap_other x1 hnx1_u_yu hnx1_1_yu, hoL_x1_yu2]
  have hnx'_u2_yu2 : ¬ x'.SameCycle u2 yu2 := by
    rw [hsc_x'_iff, swap_apply_left, hsw_yu2]
    intro hsc
    have h1 := ((sameCycle_mul_swap x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).trans hsc
    rcases (sameCycle_mul_swap x1 hnx1_u_1 yu2).mp h1 with h | h
    · exact hnx1_u_yu h
    · exact hnx1_1_yu h
  have hsc_x'_yu2_0 : x'.SameCycle yu2 0 := by
    rw [hsc_x'_iff, hsw_yu2, hsw_0, sameCycle_mul_swap_other x1 hnx1_u_yu hnx1_1_yu]
    exact (sameCycle_mul_swap x0 hnx0_yu 0).mpr (Or.inr (SameCycle.refl _ 0))
  -- Orbits of y' at u2, 0 and z' at 0
  have hny0_0_u2 : ¬ y0.SameCycle 0 u2 := fun h => hu2_ne0 (h.eq_of_left hy0_0).symm
  have hny0_1_u2 : ¬ y0.SameCycle 1 u2 := fun h => hu2_ne1 (h.eq_of_left hy0_1).symm
  have hoL_y'_u2 : oL y' u2 = oL y u := by
    rw [oL_mul_swap_other y0 hny0_0_u2 hny0_1_u2]; simp [y0, u2, ext0_oL_succ]
  have hny'_0_u2 : ¬ y'.SameCycle 0 u2 := by
    intro hsc
    rcases (sameCycle_mul_swap y0 hny01 u2).mp hsc with h | h
    · exact hny0_0_u2 h
    · exact hny0_1_u2 h
  have hoL_y'_0 : oL y' 0 = 2 := by
    rw [oL_mul_swap_left y0 hny01, (oL_eq_one_iff y0 0).mpr hy0_0, (oL_eq_one_iff y0 1).mpr hy0_1]
  have hoL_z'_0 : oL z' 0 = 2 := by
    let zc := swap u2 1 * z0 * swap u2 1
    have hzc_u2 : zc u2 = u2 := by simp [zc, hz0_1]
    have hzc_0 : zc 0 = 0 := by simp [zc, swap_apply_of_ne_of_ne hu2_ne0.symm h01, hz0_0]
    have hnz : ¬ zc.SameCycle u2 0 := fun h => hu2_ne0 (h.eq_of_left hzc_u2)
    have hsc0 : z'.SameCycle u2 0 := (sameCycle_mul_swap zc hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
    rw [← oL_of_sameCycle hsc0, oL_mul_swap_left zc hnz,
      (oL_eq_one_iff zc u2).mpr hzc_u2, (oL_eq_one_iff zc 0).mpr hzc_0]
  exact ⟨hxyz', htr', hfx', hfy', hfz', hoL_x'_u2, hoL_x'_yu2, hnx'_u2_yu2,
    hy'_u2, hoL_y'_u2, hny'_0_u2, hy'_0, hy'_1, hoL_y'_0,
    hsc_x'_u2_1, hsc_x'_yu2_0, hz'_0, hz'_u2, hoL_z'_0⟩

/-- A cycle-edge map that also tracks the degree `w₀` of the white vertex at `u`. -/
private def HasCycleEdgeAt (d f₁ f₂ s w₀ : ℕ) (b_rem c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = w₀ ::ₘ b_rem ∧ fullCycleType z = c ∧
    oL y u = w₀ ∧ oL x u = f₁ ∧ oL x (y u) = f₂ ∧ ¬ x.SameCycle u (y u)

private lemma hasCycleEdgeAt_cast {d d' f₁ f₂ s w₀ : ℕ} (hd : d = d') {b_rem c : Multiset ℕ}
    (h : HasCycleEdgeAt d f₁ f₂ s w₀ b_rem c) : HasCycleEdgeAt d' f₁ f₂ s w₀ b_rem c := by
  subst hd; exact h

/-- Glue a multi-tree `T` onto the tracked white vertex `u` (on Face 2) of a `HasCycleEdgeAt` map. -/
private lemma glue_cycleEdgeAt_multiTree {d₁ d₂ f₁ f₂ s w₀ w_T k_T : ℕ}
    {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
    (hk : (w_T ::ₘ b₂_rem).card + c₂.card - 1 = k_T)
    (h1 : HasCycleEdgeAt d₁ f₁ f₂ s w₀ b₁_rem c₁)
    (h2 : HasMultiTree d₂ (w_T ::ₘ b₂_rem) c₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = f₁ ::ₘ (f₂ + k_T) ::ₘ Multiset.replicate (s + (d₂ - k_T)) 1 ∧
      fullCycleType y = (w₀ + w_T) ::ₘ (b₁_rem + b₂_rem) ∧
      fullCycleType z = c₁ + c₂ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, _, hxyu₁, _⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  rw [hk] at hgoL₂ hfx₂
  have hw_mem : w_T ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw_mem with ⟨v₂0, hv₂0⟩
  rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
  have hyv₂ : oL y₂ v₂ = w_T := by rw [← oL_of_sameCycle hyv₂_sc, hv₂0]
  have hxv₂ : oL x₂ (y₂ v₂) = k_T := by rw [← oL_of_sameCycle hxv₂_sc, hgoL₂]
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
  have hfy' : fullCycleType y' = (w₀ + w_T) ::ₘ (b₁_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv₂] at h
    have hp : ({w₀, w_T} : Multiset ℕ) = {w₀} + {w_T} := rfl
    rw [hp] at h
    have hc : fullCycleType y' + ({w₀} + {w_T}) = ((w₀ + w_T) ::ₘ (b₁_rem + b₂_rem)) + ({w₀} + {w_T}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz' : fullCycleType z' = c₁ + c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
  have hfx' : fullCycleType x' = f₁ ::ₘ (f₂ + k_T) ::ₘ Multiset.replicate (s + (d₂ - k_T)) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxyu₁, hxv₂] at h
    have hp : ({f₂, k_T} : Multiset ℕ) = {f₂} + {k_T} := rfl
    rw [hp] at h
    have hc : fullCycleType x' + ({f₂} + {k_T}) =
        (f₁ ::ₘ (f₂ + k_T) ::ₘ Multiset.replicate (s + (d₂ - k_T)) 1) + ({f₂} + {k_T}) := by
      rw [h, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Bundle-2 WB engine: glue `T₁` at white dart 0 (Face 1) and `T₂` at black dart 1 (Face 2)
    of `base_cycle_one`, yielding `a = {k1 + 1, k2 + 1, 1^(s1 + s2)}`, `b = (w1 + 2) ::ₘ (b1 + b2)`,
    `c = (v2 + 2) ::ₘ (c1 + c2)`. -/
private lemma glue_bundle2_WB {d₁ d₂ w₁ v₂ k₁ k₂ : ℕ}
    {b₁ b₂ c₁ c₂ : Multiset ℕ}
    (hk₁ : (w₁ ::ₘ b₁).card + c₁.card - 1 = k₁)
    (hk₂ : (v₂ ::ₘ c₂).card + b₂.card - 1 = k₂)
    (hT₁ : HasMultiTree d₁ (w₁ ::ₘ b₁) c₁)
    (hT₂ : HasMultiTree d₂ (v₂ ::ₘ c₂) b₂) :
    ∃ x y z : Perm (Fin (2 + d₁ + d₂)),
      fullCycleType x = (k₁ + 1) ::ₘ (k₂ + 1) ::ₘ Multiset.replicate ((d₁ - k₁) + (d₂ - k₂)) 1 ∧
      fullCycleType y = (w₁ + 2) ::ₘ (b₁ + b₂) ∧
      fullCycleType z = (v₂ + 2) ::ₘ (c₁ + c₂) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases base_cycle_one with ⟨x0, y0, z0, hxyz0, htr0, hx0, hy0, hz0, hfx0, hfy0, hfz0, hoL_y0_0, _, _, hoL_z0_1⟩
  rcases hT₁ with ⟨x₁, y₁, z₁, g₁, hxyz₁, htr₁, hgoL₁, hfx₁, hfy₁, hfz₁, hyf₁, _⟩
  rw [hk₁] at hgoL₁ hfx₁
  have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw₁_mem with ⟨v₁0, hv₁0⟩
  rcases hyf₁ v₁0 with ⟨v₁, hyv₁_sc, hxv₁_sc⟩
  have hyv₁ : oL y₁ v₁ = w₁ := by rw [← oL_of_sameCycle hyv₁_sc, hv₁0]
  have hxv₁ : oL x₁ (y₁ v₁) = k₁ := by rw [← oL_of_sameCycle hxv₁_sc, hgoL₁]
  -- Step 1: glue T1 at white dart 0 of base_cycle_one (y0 0 = 1, x0 1 = 1)
  let i₁ : Fin (2 + d₁) := finSumFinEquiv (Sum.inl (0 : Fin 2))
  let i₂ : Fin (2 + d₁) := finSumFinEquiv (Sum.inr v₁)
  let j₁ : Fin (2 + d₁) := finSumFinEquiv (Sum.inl (y0 0))
  let j₂ : Fin (2 + d₁) := finSumFinEquiv (Sum.inr (y₁ v₁))
  let xm := permSum x0 x₁ * swap j₁ j₂
  let ym := permSum y0 y₁ * swap i₁ i₂
  let zm := permSum z0 z₁
  have hxyzm : xm * ym * zm = 1 := permSum_glue_alg hxyz0 hxyz₁ 0 v₁
  have htrm : Transitive xm ym zm := permSum_glue_transitive hxyz0 hxyz₁ htr0 htr₁ 0 v₁
  have hnot_ym : ¬ (permSum y0 y₁).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y0 y₁ 0 v₁
  have hnot_xm : ¬ (permSum x0 x₁).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x0 x₁ (y0 0) (y₁ v₁)
  have hoL_x0_0 : oL x0 0 = 1 := (oL_eq_one_iff x0 0).mpr (by simp [hx0])
  have hoL_x0_1 : oL x0 1 = 1 := (oL_eq_one_iff x0 1).mpr (by simp [hx0])
  have hy0_0 : y0 0 = 1 := by simp [hy0]
  have hfxm : fullCycleType xm = (k₁ + 1) ::ₘ 1 ::ₘ Multiset.replicate (d₁ - k₁) 1 := by
    have h := fullCycleType_mul_swap (permSum x0 x₁) hnot_xm
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx0, hfx₁, hy0_0, hoL_x0_1, hxv₁] at h
    have hp1 : ({1, k₁} : Multiset ℕ) = {1} + {k₁} := rfl
    have hp2 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp1, hp2] at h
    have hc : fullCycleType xm + ({1} + {k₁}) =
        ((k₁ + 1) ::ₘ 1 ::ₘ Multiset.replicate (d₁ - k₁) 1) + ({1} + {k₁}) := by
      rw [h, show 1 + k₁ = k₁ + 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfym : fullCycleType ym = (w₁ + 2) ::ₘ b₁ := by
    have h := fullCycleType_mul_swap (permSum y0 y₁) hnot_ym
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy0, hfy₁, hoL_y0_0, hyv₁] at h
    have hp : ({2, w₁} : Multiset ℕ) = {2} + {w₁} := rfl
    rw [hp] at h
    have hc : fullCycleType ym + ({2} + {w₁}) = ((w₁ + 2) ::ₘ b₁) + ({2} + {w₁}) := by
      rw [h, show 2 + w₁ = w₁ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfzm : fullCycleType zm = 2 ::ₘ c₁ := by
    rw [show zm = permSum z0 z₁ from rfl, permSum_fullCycleType, hfz0, hfz₁]
    simp only [← Multiset.singleton_add]
  -- Step 2: color-swap (xm⁻¹, zm⁻¹, ym⁻¹), then glue T2 at white dart (inl 1) (where zm⁻¹ (inl 1) = inl 0 -> Face 2 of length 1!)
  let u_m : Fin (2 + d₁) := finSumFinEquiv (Sum.inl (1 : Fin 2))
  have hzm_inv_u : zm⁻¹ u_m = finSumFinEquiv (Sum.inl (0 : Fin 2)) := by
    have h1 : zm (finSumFinEquiv (Sum.inl (0 : Fin 2))) = u_m := by
      change permSum z0 z₁ (finSumFinEquiv (Sum.inl 0)) = finSumFinEquiv (Sum.inl 1)
      rw [permSum_inl]; simp [hz0]
    exact (Perm.inv_eq_iff_eq).mpr h1.symm
  have hoL_zm_u : oL zm⁻¹ u_m = 2 := by rw [oL_inv, permSum_oL_inl, hoL_z0_1]
  have hnxm_0 : oL xm⁻¹ (zm⁻¹ u_m) = 1 := by
    rw [hzm_inv_u, oL_inv]
    have h1 : ¬ (permSum x0 x₁).SameCycle j₁ (finSumFinEquiv (Sum.inl 0)) := by
      rw [permSum_sameCycle_inl, hy0_0]
      intro hsc; exact absurd (hsc.eq_of_left (by simp [hx0] : x0 1 = 1)) (by decide)
    have h2 : ¬ (permSum x0 x₁).SameCycle j₂ (finSumFinEquiv (Sum.inl 0)) := fun h =>
      permSum_not_sameCycle_lr x0 x₁ 0 (y₁ v₁) h.symm
    rw [oL_mul_swap_other (permSum x0 x₁) h1 h2, permSum_oL_inl, hoL_x0_0]
  have h_edge_m : HasCycleEdgeAt (2 + d₁) (k₁ + 1) 1 (d₁ - k₁) 2 c₁ ((w₁ + 2) ::ₘ b₁) := by
    refine ⟨xm⁻¹, zm⁻¹, ym⁻¹, u_m, perm_swap_alg hxyzm, perm_swap_tr htrm,
      by rw [fullCycleType_inv, hfxm], by rw [fullCycleType_inv, hfzm],
      by rw [fullCycleType_inv, hfym], hoL_zm_u, ?_, hnxm_0, ?_⟩
    · rw [oL_inv]
      have hu_j1 : u_m = j₁ := by simp [u_m, j₁, hy0_0]
      rw [hu_j1, oL_mul_swap_left (permSum x0 x₁) hnot_xm, permSum_oL_inl, permSum_oL_inr,
        hy0_0, hoL_x0_1, hxv₁, add_comm]
    · rw [hzm_inv_u, sameCycle_inv_iff]
      have hu_j1 : u_m = j₁ := by simp [u_m, j₁, hy0_0]
      rw [hu_j1]
      intro hsc
      rcases (sameCycle_mul_swap (permSum x0 x₁) hnot_xm _).mp hsc with h | h
      · rw [permSum_sameCycle_inl, hy0_0] at h
        exact absurd (h.eq_of_left (by simp [hx0] : x0 1 = 1)) (by decide)
      · exact permSum_not_sameCycle_lr x0 x₁ 0 (y₁ v₁) h.symm
  have hres := glue_cycleEdgeAt_multiTree hk₂ h_edge_m hT₂
  rcases realizable_swap hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 1 + k₂ = k₂ + 1 by omega]
  · rw [hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, show 2 + v₂ = v₂ + 2 by omega]

private lemma exists_odd_mem_of_gcd_one {m : Multiset ℕ} (hgcd : m.gcd = 1) :
    ∃ w ∈ m, ¬ 2 ∣ w := by
  by_contra h
  push Not at h
  have hdvd : 2 ∣ m.gcd := Multiset.dvd_gcd.mpr h
  rw [hgcd] at hdvd
  omega

/-- Decompose `a` with `Branch d a`, `5 ≤ a.card`, `(a.filter (2 ≤ ·)).card = 2`, `2 ∉ a`
    into `a = p ::ₘ q ::ₘ replicate s 1` with `3 ≤ p ≤ q` and `3 ≤ s`. -/
private lemma decompose_a_r2 {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha5 : 5 ≤ a.card) (hr2 : (a.filter (2 ≤ ·)).card = 2) (h2a : 2 ∉ a) :
    ∃ p q s : ℕ,
      3 ≤ p ∧ p ≤ q ∧ 3 ≤ s ∧ a.card = s + 2 ∧ p + q + s = d ∧
      a = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
  have hpart := Multiset.filter_add_not (2 ≤ ·) a
  have h1s : a.filter (fun n => ¬ 2 ≤ n) = Multiset.replicate (a.filter (fun n => ¬ 2 ≤ n)).card 1 :=
    multiset_eq_replicate_of_all_eq (fun x hx => by
      rw [Multiset.mem_filter] at hx
      have := ha.1 x hx.1; omega)
  have hge2_card : (a.filter (2 ≤ ·)).card = 2 := hr2
  rcases Multiset.card_eq_two.mp hge2_card with ⟨p0, q0, hpair⟩
  have hp0_mem : p0 ∈ a.filter (2 ≤ ·) := by rw [hpair]; exact Multiset.mem_cons_self _ _
  have hq0_mem : q0 ∈ a.filter (2 ≤ ·) := by rw [hpair]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
  rw [Multiset.mem_filter] at hp0_mem hq0_mem
  have hp0_ge3 : 3 ≤ p0 := by
    have : p0 ≠ 2 := fun h => h2a (h ▸ hp0_mem.1)
    omega
  have hq0_ge3 : 3 ≤ q0 := by
    have : q0 ≠ 2 := fun h => h2a (h ▸ hq0_mem.1)
    omega
  set s := (a.filter (fun n => ¬ 2 ≤ n)).card
  have ha_eq0 : a = p0 ::ₘ q0 ::ₘ Multiset.replicate s 1 := by
    rw [← hpart, hpair, h1s]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hcard : a.card = s + 2 := by
    have := congrArg Multiset.card ha_eq0; simp at this; omega
  have hsum : p0 + q0 + s = d := by
    have := congrArg Multiset.sum ha_eq0; simp [ha.2.1] at this; omega
  by_cases hle : p0 ≤ q0
  · exact ⟨p0, q0, s, hp0_ge3, hle, by omega, hcard, hsum, ha_eq0⟩
  · exact ⟨q0, p0, s, hq0_ge3, by omega, by omega, hcard, by omega,
      by rw [ha_eq0, Multiset.cons_swap]⟩

/-! ### Section 1: `HasBaseCycleWW` engine and realizability wrappers -/

private lemma apply_apply_of_oL_eq_two {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : oL p a = 2) : p (p a) = a := by
  have hne : p a ≠ a := by
    intro heq
    have := (oL_eq_one_iff p a).mpr heq
    omega
  have ha : a ∈ orbSet p a := self_mem_orbSet p a
  have hpa : p a ∈ orbSet p a := mem_orbSet.mpr ⟨1, by simp⟩
  have hppa : p (p a) ∈ orbSet p a :=
    mem_orbSet.mpr (sameCycle_of_nat_pow (k := 2) (by rw [sq]; rfl))
  have hsub : ({a, p a} : Finset α) ⊆ orbSet p a := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, p a} : Finset α).card = (orbSet p a).card := by
    rw [Finset.card_pair hne.symm]
    exact h.symm
  have heq_set : ({a, p a} : Finset α) = orbSet p a := Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [← heq_set] at hppa
  simp only [Finset.mem_insert, Finset.mem_singleton] at hppa
  rcases hppa with h1 | h2
  · exact h1
  · exact absurd (p.injective h2) hne

private lemma multiset_gcd_eq_one_of_odd_two {m : Multiset ℕ} {v : ℕ}
    (hv : v ∈ m) (hodd : ¬ 2 ∣ v) (h2 : 2 ∈ m) : m.gcd = 1 := by
  have hd2 : m.gcd ∣ 2 := Multiset.gcd_dvd h2
  have hdv : m.gcd ∣ v := Multiset.gcd_dvd hv
  rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2eq
  · exact h1
  · rw [h2eq] at hdv; exact absurd hdv hodd

/-- A genus-0 r = 2 constellation with two distinct white degree-2 roots `u₁, u₂` on opposite faces,
    with `(u₁, y u₁)` forming a cycle edge (`u₁` on Face 2, `y u₁` on Face 1) and `u₂` on Face 1. -/
private def HasBaseCycleWW (d f₁ f₂ s : ℕ) (b_rem c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u₁ u₂ : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = 2 ::ₘ 2 ::ₘ b_rem ∧
    fullCycleType z = c ∧
    oL y u₁ = 2 ∧ oL y u₂ = 2 ∧ ¬ y.SameCycle u₁ u₂ ∧
    oL x (y u₁) = f₁ ∧ oL x (y u₂) = f₂ ∧ ¬ x.SameCycle (y u₁) (y u₂) ∧
    x.SameCycle u₁ (y u₂) ∧ x.SameCycle u₂ (y u₁)

private lemma hasBaseCycleWW_cast {d d' f₁ f₂ s : ℕ} (hd : d = d') {b_rem c : Multiset ℕ}
    (h : HasBaseCycleWW d f₁ f₂ s b_rem c) : HasBaseCycleWW d' f₁ f₂ s b_rem c := by
  subst hd; exact h

private lemma tree_32 : HasMultiTree 4 (1 ::ₘ {3}) {2, 2} := by
  apply universal_multiTree 4 rfl (by simp) (by simp)
  · intro x hx; simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  · intro y hy; simp at hy; omega
  · decide
  · decide
  · rw [multiset_gcd_eq_one_of_mem_one (by simp)]
    decide

private lemma baseCycleWW_zero :
    HasBaseCycleWW 4 2 2 0 0 (Multiset.replicate 2 2) := by
  rcases base_cycle_one with ⟨x0, y0, z0, hxyz0, htr0, hx0, hy0, _, hfx0, hfy0, hfz0, hoL_y0_0, _, _, _⟩
  have hnx0 : ¬ x0.SameCycle 0 (y0 0) := by
    rw [show y0 0 = 1 by simp [hy0]]
    intro h; exact absurd (h.eq_of_left (by simp [hx0] : x0 0 = 0)) (by decide)
  let u2 : Fin 4 := (0 : Fin 2).succ.succ
  let yu2 : Fin 4 := (y0 0).succ.succ
  let x2 : Perm (Fin 4) := swap u2 1 * ext0 (ext0 x0) * swap yu2 0
  let y2 : Perm (Fin 4) := ext0 (ext0 y0) * swap 0 1
  let z2 : Perm (Fin 4) := (swap u2 1 * ext0 (ext0 z0) * swap u2 1) * swap u2 0
  rcases lift_subdiv hxyz0 htr0 (0 : Fin 2) hnx0 with
    ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hoL_x2_u2, hoL_x2_yu2, hnx2_u2_yu2,
     hy2_u2, hoL_y2_u2, hny2_0_u2, hy2_0, _, hoL_y2_0, hsc_x2_u2_1, hsc_x2_yu2_0, _, _, _⟩
  have hoL_x0_0 : oL x0 0 = 1 := (oL_eq_one_iff x0 0).mpr (by simp [hx0])
  have hoL_x0_y0 : oL x0 (y0 0) = 1 := (oL_eq_one_iff x0 (y0 0)).mpr (by simp [hx0])
  have hfx2_eq : fullCycleType x2 = 2 ::ₘ 2 ::ₘ Multiset.replicate 0 1 := by
    have h : fullCycleType x2 + {oL x0 0, oL x0 (y0 0)} =
        fullCycleType x0 + {oL x0 0 + 1, oL x0 (y0 0) + 1} := hfx2
    rw [hoL_x0_0, hoL_x0_y0, hfx0] at h
    have hp1 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    have hp2 : ({2, 2} : Multiset ℕ) = {2} + {2} := rfl
    rw [hp1, hp2] at h
    exact add_right_cancel (by simpa [add_comm] using h :
      fullCycleType x2 + ({1} + {1}) = (2 ::ₘ 2 ::ₘ Multiset.replicate 0 1) + ({1} + {1}))
  have hfy2_eq : fullCycleType y2 = 2 ::ₘ 2 ::ₘ 0 := by
    have h : fullCycleType y2 = fullCycleType y0 + {2} := hfy2
    rw [h, hfy0]; rfl
  have hfz2_eq : fullCycleType z2 = Multiset.replicate 2 2 := by
    have h : fullCycleType z2 = fullCycleType z0 + {2} := hfz2
    rw [h, hfz0]; decide
  refine ⟨x2, y2, z2, 0, u2, hxyz2, htr2, hfx2_eq, hfy2_eq, hfz2_eq,
    hoL_y2_0, by rw [hoL_y2_u2, hoL_y0_0], hny2_0_u2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy2_0, ← oL_of_sameCycle hsc_x2_u2_1, hoL_x2_u2, hoL_x0_0]
  · rw [hy2_u2, hoL_x2_yu2, hoL_x0_y0]
  · rw [hy2_0, hy2_u2]
    intro hsc; exact hnx2_u2_yu2 (hsc_x2_u2_1.trans hsc)
  · rw [hy2_u2]; exact hsc_x2_yu2_0.symm
  · rw [hy2_0]; exact hsc_x2_u2_1

private lemma baseCycleWW_step {d f₁ f₂ s : ℕ} {b_rem c : Multiset ℕ}
    (h : HasBaseCycleWW d f₁ f₂ s b_rem c) :
    HasBaseCycleWW (d + 6) (f₁ + 1) (f₂ + 4) (s + 1) (3 ::ₘ 3 ::ₘ b_rem) (2 ::ₘ 2 ::ₘ 2 ::ₘ c) := by
  rcases h with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz,
    hoL_y_u1, hoL_y_u2, hny12, hoL_x_yu1, hoL_x_yu2, hnx12, hsc_u1_yu2, hsc_u2_yu1⟩
  have hoL_x_u1 : oL x u₁ = f₂ := by rw [oL_of_sameCycle hsc_u1_yu2, hoL_x_yu2]
  have hnx_u1 : ¬ x.SameCycle u₁ (y u₁) := fun hsc => hnx12 (hsc.symm.trans hsc_u1_yu2)
  let u1s : Fin (d + 2) := u₁.succ.succ
  let yu1s : Fin (d + 2) := (y u₁).succ.succ
  let u2s : Fin (d + 2) := u₂.succ.succ
  let yu2s : Fin (d + 2) := (y u₂).succ.succ
  let x0 : Perm (Fin (d + 2)) := ext0 (ext0 x)
  let y0 : Perm (Fin (d + 2)) := ext0 (ext0 y)
  let z0 : Perm (Fin (d + 2)) := ext0 (ext0 z)
  let x' : Perm (Fin (d + 2)) := swap u1s 1 * x0 * swap yu1s 0
  let y' : Perm (Fin (d + 2)) := y0 * swap 0 1
  let z' : Perm (Fin (d + 2)) := (swap u1s 1 * z0 * swap u1s 1) * swap u1s 0
  rcases lift_subdiv hxyz htr u₁ hnx_u1 with
    ⟨hxyz', htr', hfx', hfy', hfz', hoL_x'_u1s, hoL_x'_yu1s, hnx'_u1s_yu1s,
     hy'_u1s, hoL_y'_u1s, hny'_0_u1s, hy'_0, _, hoL_y'_0, hsc_x'_u1s_1, _, _, _, _⟩
  have hfx'_eq : fullCycleType x' = (f₁ + 1) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate s 1 := by
    have h1 : fullCycleType x' + {oL x u₁, oL x (y u₁)} =
        fullCycleType x + {oL x u₁ + 1, oL x (y u₁) + 1} := hfx'
    rw [hoL_x_u1, hoL_x_yu1, hfx] at h1
    have hp1 : ({f₂, f₁} : Multiset ℕ) = {f₂} + {f₁} := rfl
    have hp2 : ({f₂ + 1, f₁ + 1} : Multiset ℕ) = {f₂ + 1} + {f₁ + 1} := rfl
    rw [hp1, hp2] at h1
    have hc : fullCycleType x' + ({f₂} + {f₁}) =
        ((f₁ + 1) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate s 1) + ({f₂} + {f₁}) := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy'_eq : fullCycleType y' = 2 ::ₘ 2 ::ₘ 2 ::ₘ b_rem := by
    have h1 : fullCycleType y' = fullCycleType y + {2} := hfy'
    rw [h1, hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz'_eq : fullCycleType z' = 2 ::ₘ c := by
    have h1 : fullCycleType z' = fullCycleType z + {2} := hfz'
    rw [h1, hfz]; simp only [← Multiset.singleton_add]; abel
  have hy0_0 : y0 0 = 0 := ext0_zero _
  have hy0_1 : y0 1 = 1 := by
    change ext0 (ext0 y) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ
    rw [ext0_succ, ext0_zero]
  have hx0_0 : x0 0 = 0 := ext0_zero _
  have hx0_1 : x0 1 = 1 := by
    change ext0 (ext0 x) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ
    rw [ext0_succ, ext0_zero]
  have hy'_u2s : y' u2s = yu2s := by
    have hne0 : u2s ≠ 0 := Fin.succ_ne_zero _
    have hne1 : u2s ≠ 1 := fun h => Fin.succ_ne_zero u₂ (Fin.succ_injective _ h)
    have hsw : swap (0 : Fin (d + 2)) 1 u2s = u2s := swap_apply_of_ne_of_ne hne0 hne1
    show y0 (swap 0 1 u2s) = yu2s
    rw [hsw]; simp [y0, u2s, yu2s, ext0_succ]
  have hny0_01 : ¬ y0.SameCycle 0 1 := fun h =>
    absurd (h.eq_of_left hy0_0) Fin.zero_ne_one
  have hny0_0_u2s : ¬ y0.SameCycle 0 u2s := fun h =>
    absurd (h.eq_of_left hy0_0) (Fin.succ_ne_zero _).symm
  have hny0_1_u2s : ¬ y0.SameCycle 1 u2s := fun h =>
    absurd (h.eq_of_left hy0_1) (fun heq => Fin.succ_ne_zero u₂ (Fin.succ_injective _ heq.symm))
  have hoL_y'_u2s : oL y' u2s = 2 := by
    rw [show y' = y0 * swap 0 1 from rfl, oL_mul_swap_other y0 hny0_0_u2s hny0_1_u2s]
    simp only [y0, u2s, ext0_oL_succ, hoL_y_u2]
  have hny'_0_u2s : ¬ y'.SameCycle 0 u2s := by
    rw [show y' = y0 * swap 0 1 from rfl, sameCycle_mul_swap y0 hny0_01]
    rintro (h | h)
    · exact hny0_0_u2s h
    · exact hny0_1_u2s h
  have hny'_u1s_u2s : ¬ y'.SameCycle u1s u2s := by
    have h0 : ¬ y0.SameCycle 0 u1s := fun h => absurd (h.eq_of_left hy0_0) (Fin.succ_ne_zero _).symm
    have h1 : ¬ y0.SameCycle 1 u1s := fun h =>
      absurd (h.eq_of_left hy0_1) (fun heq => Fin.succ_ne_zero u₁ (Fin.succ_injective _ heq.symm))
    rw [show y' = y0 * swap 0 1 from rfl, sameCycle_mul_swap_other y0 h0 h1]
    simp only [y0, u1s, u2s, ext0_sameCycle_succ]
    exact hny12
  let x1 : Perm (Fin (d + 2)) := swap u1s 1 * x0
  have hnx0_u1s_1 : ¬ x0⁻¹.SameCycle u1s 1 := by
    rw [sameCycle_inv_iff]
    intro hsc
    exact Fin.succ_ne_zero u₁ (Fin.succ_injective _ (hsc.symm.eq_of_left hx0_1).symm)
  have hx1_sc_iff : ∀ a b : Fin (d + 2), x1.SameCycle a b ↔ (x0⁻¹ * swap u1s 1).SameCycle a b := by
    intro a b
    rw [← sameCycle_inv_iff]
    have hinv : x1⁻¹ = x0⁻¹ * swap u1s 1 := by simp [x1, mul_inv_rev]
    rw [hinv]
  have hx1_sc_u1s_yu2s : x1.SameCycle u1s yu2s := by
    rw [hx1_sc_iff, sameCycle_mul_swap x0⁻¹ hnx0_u1s_1]
    left
    rw [sameCycle_inv_iff]
    simp only [x0, u1s, yu2s, ext0_sameCycle_succ]
    exact hsc_u1_yu2
  have hnx1_yu1s_u1s : ¬ x1.SameCycle yu1s u1s := by
    rw [hx1_sc_iff]
    intro hsc
    rcases (sameCycle_mul_swap x0⁻¹ hnx0_u1s_1 yu1s).mp hsc.symm with h1 | h2
    · rw [sameCycle_inv_iff] at h1
      simp only [x0, u1s, yu1s, ext0_sameCycle_succ] at h1
      exact hnx_u1 h1
    · rw [sameCycle_inv_iff] at h2
      exact Fin.succ_ne_zero (y u₁) (Fin.succ_injective _ (h2.eq_of_left hx0_1).symm)
  have hnx1_0_u1s : ¬ x1.SameCycle 0 u1s := by
    rw [hx1_sc_iff]
    intro hsc
    rcases (sameCycle_mul_swap x0⁻¹ hnx0_u1s_1 0).mp hsc.symm with h1 | h2
    · rw [sameCycle_inv_iff] at h1
      exact Fin.succ_ne_zero _ (h1.symm.eq_of_left hx0_0).symm
    · rw [sameCycle_inv_iff] at h2
      exact Fin.zero_ne_one (h2.symm.eq_of_left hx0_0)
  have hsc_x'_u1s_yu2s : x'.SameCycle u1s yu2s := by
    rw [show x' = x1 * swap yu1s 0 from rfl,
      sameCycle_mul_swap_other x1 hnx1_yu1s_u1s hnx1_0_u1s]
    exact hx1_sc_u1s_yu2s
  have hnx1_yu1s_0 : ¬ x1.SameCycle yu1s 0 := by
    rw [hx1_sc_iff]
    have h0a : ¬ x0⁻¹.SameCycle u1s 0 := by
      rw [sameCycle_inv_iff]
      intro h; exact Fin.succ_ne_zero _ (h.symm.eq_of_left hx0_0).symm
    have h0b : ¬ x0⁻¹.SameCycle 1 0 := by
      rw [sameCycle_inv_iff]
      intro h; exact Fin.zero_ne_one (h.symm.eq_of_left hx0_0)
    intro hsc
    have := (sameCycle_mul_swap_other x0⁻¹ h0a h0b).mp hsc.symm
    rw [sameCycle_inv_iff] at this
    exact Fin.succ_ne_zero _ (this.eq_of_left hx0_0).symm
  have hx1_sc_yu1s_u2s : x1.SameCycle yu1s u2s := by
    rw [hx1_sc_iff]
    have ha : ¬ x0⁻¹.SameCycle u1s yu1s := by
      rw [sameCycle_inv_iff]; simp only [x0, u1s, yu1s, ext0_sameCycle_succ]; exact hnx_u1
    have hb : ¬ x0⁻¹.SameCycle 1 yu1s := by
      rw [sameCycle_inv_iff]
      intro h; exact Fin.succ_ne_zero (y u₁) (Fin.succ_injective _ (h.eq_of_left hx0_1).symm)
    rw [sameCycle_mul_swap_other x0⁻¹ ha hb, sameCycle_inv_iff]
    simp only [x0, yu1s, u2s, ext0_sameCycle_succ]
    exact hsc_u2_yu1.symm
  have hsc_x'_u2s_yu1s : x'.SameCycle u2s yu1s := by
    rw [show x' = x1 * swap yu1s 0 from rfl]
    exact ((sameCycle_mul_swap x1 hnx1_yu1s_0 u2s).mpr (Or.inl hx1_sc_yu1s_u2s)).symm
  rcases tree_32 with ⟨xT, yT, zT, gT, hxyzT, htrT, hgoLT, hfxT, hfyT, hfzT, hyfT, _⟩
  have hkT : ((1 ::ₘ ({3} : Multiset ℕ)).card + ({2, 2} : Multiset ℕ).card - 1) = 3 := by decide
  rw [hkT] at hgoLT hfxT
  have h1_mem : (1 : ℕ) ∈ fullCycleType yT := by rw [hfyT]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType h1_mem with ⟨vT0, hvT0⟩
  rcases hyfT vT0 with ⟨vT, hyvT_sc, hxvT_sc⟩
  have hyvT : oL yT vT = 1 := by rw [← oL_of_sameCycle hyvT_sc, hvT0]
  have hxvT : oL xT (yT vT) = 3 := by rw [← oL_of_sameCycle hxvT_sc, hgoLT]
  let i₁ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inl (0 : Fin (d + 2)))
  let i₂ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inr vT)
  let j₁ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inl (y' 0))
  let j₂ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inr (yT vT))
  let xm := permSum x' xT * swap j₁ j₂
  let ym := permSum y' yT * swap i₁ i₂
  let zm := permSum z' zT
  have hxyzm : xm * ym * zm = 1 := permSum_glue_alg hxyz' hxyzT 0 vT
  have htrm : Transitive xm ym zm := permSum_glue_transitive hxyz' hxyzT htr' htrT 0 vT
  have hnot_ym : ¬ (permSum y' yT).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y' yT 0 vT
  have hnot_xm : ¬ (permSum x' xT).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x' xT (y' 0) (yT vT)
  have hoL_x'_y'0 : oL x' (y' 0) = f₂ + 1 := by
    rw [hy'_0, ← oL_of_sameCycle hsc_x'_u1s_1, hoL_x'_u1s, hoL_x_u1]
  have hfxm : fullCycleType xm = (f₁ + 1) ::ₘ (f₂ + 4) ::ₘ Multiset.replicate (s + 1) 1 := by
    have h1 := fullCycleType_mul_swap (permSum x' xT) hnot_xm
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx'_eq, hfxT, hoL_x'_y'0, hxvT] at h1
    have hp : ({f₂ + 1, 3} : Multiset ℕ) = {f₂ + 1} + {3} := rfl
    rw [hp] at h1
    have hrep : Multiset.replicate (s + 1) 1 = Multiset.replicate s 1 + Multiset.replicate (4 - 3) 1 := by
      rw [show (4 - 3 : ℕ) = 1 from rfl, Multiset.replicate_add]
    have hc : fullCycleType xm + ({f₂ + 1} + {3}) =
        ((f₁ + 1) ::ₘ (f₂ + 4) ::ₘ Multiset.replicate (s + 1) 1) + ({f₂ + 1} + {3}) := by
      rw [h1, hrep, show f₂ + 1 + 3 = f₂ + 4 by omega]
      simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfym : fullCycleType ym = 2 ::ₘ 2 ::ₘ (3 ::ₘ 3 ::ₘ b_rem) := by
    have h1 := fullCycleType_mul_swap (permSum y' yT) hnot_ym
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy'_eq, hfyT, hoL_y'_0, hyvT] at h1
    have hp : ({2, 1} : Multiset ℕ) = {2} + {1} := rfl
    rw [hp] at h1
    have hc : fullCycleType ym + ({2} + {1}) = (2 ::ₘ 2 ::ₘ (3 ::ₘ 3 ::ₘ b_rem)) + ({2} + {1}) := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfzm : fullCycleType zm = 2 ::ₘ 2 ::ₘ 2 ::ₘ c := by
    rw [show zm = permSum z' zT from rfl, permSum_fullCycleType, hfz'_eq, hfzT]
    have hp : ({2, 2} : Multiset ℕ) = {2} + {2} := rfl
    rw [hp]; simp only [← Multiset.singleton_add]; abel
  let w₁ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inl u1s)
  let w₂ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inl u2s)
  have hny_i1_w1 : ¬ (permSum y' yT).SameCycle i₁ w₁ := by
    rw [permSum_sameCycle_inl]; exact hny'_0_u1s
  have hny_i2_w1 : ¬ (permSum y' yT).SameCycle i₂ w₁ := fun h =>
    permSum_not_sameCycle_lr y' yT u1s vT h.symm
  have hny_i1_w2 : ¬ (permSum y' yT).SameCycle i₁ w₂ := by
    rw [permSum_sameCycle_inl]; exact hny'_0_u2s
  have hny_i2_w2 : ¬ (permSum y' yT).SameCycle i₂ w₂ := fun h =>
    permSum_not_sameCycle_lr y' yT u2s vT h.symm
  have hym_w1 : ym w₁ = finSumFinEquiv (Sum.inl yu1s) := by
    have hne1 : w₁ ≠ i₁ := fun h => hny_i1_w1 (h ▸ SameCycle.refl _ _)
    have hne2 : w₁ ≠ i₂ := fun h => hny_i2_w1 (h ▸ SameCycle.refl _ _)
    show permSum y' yT (swap i₁ i₂ w₁) = finSumFinEquiv (Sum.inl yu1s)
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl, hy'_u1s]
  have hym_w2 : ym w₂ = finSumFinEquiv (Sum.inl yu2s) := by
    have hne1 : w₂ ≠ i₁ := fun h => hny_i1_w2 (h ▸ SameCycle.refl _ _)
    have hne2 : w₂ ≠ i₂ := fun h => hny_i2_w2 (h ▸ SameCycle.refl _ _)
    show permSum y' yT (swap i₁ i₂ w₂) = finSumFinEquiv (Sum.inl yu2s)
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl, hy'_u2s]
  have hnx_j1_yw1 : ¬ (permSum x' xT).SameCycle j₁ (ym w₁) := by
    rw [hym_w1, permSum_sameCycle_inl, hy'_0]
    exact fun h => hnx'_u1s_yu1s (hsc_x'_u1s_1.trans h)
  have hnx_j2_yw1 : ¬ (permSum x' xT).SameCycle j₂ (ym w₁) := by
    rw [hym_w1]; exact fun h => permSum_not_sameCycle_lr x' xT yu1s (yT vT) h.symm
  have hsc_j1_w1 : (permSum x' xT).SameCycle j₁ w₁ := by
    rw [permSum_sameCycle_inl, hy'_0]; exact hsc_x'_u1s_1.symm
  have hsc_j1_yw2 : (permSum x' xT).SameCycle j₁ (ym w₂) := by
    rw [hym_w2, permSum_sameCycle_inl, hy'_0]; exact hsc_x'_u1s_1.symm.trans hsc_x'_u1s_yu2s
  have hsc_xm_j1_w1 : xm.SameCycle j₁ w₁ :=
    (sameCycle_mul_swap (permSum x' xT) hnot_xm w₁).mpr (Or.inl hsc_j1_w1)
  have hsc_xm_j1_yw2 : xm.SameCycle j₁ (ym w₂) :=
    (sameCycle_mul_swap (permSum x' xT) hnot_xm (ym w₂)).mpr (Or.inl hsc_j1_yw2)
  refine hasBaseCycleWW_cast (by omega) ⟨xm, ym, zm, w₁, w₂, hxyzm, htrm, hfxm, hfym, hfzm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oL_mul_swap_other (permSum y' yT) hny_i1_w1 hny_i2_w1, permSum_oL_inl, hoL_y'_u1s, hoL_y_u1]
  · rw [oL_mul_swap_other (permSum y' yT) hny_i1_w2 hny_i2_w2, permSum_oL_inl, hoL_y'_u2s]
  · rw [sameCycle_mul_swap_other (permSum y' yT) hny_i1_w1 hny_i2_w1, permSum_sameCycle_inl]
    exact hny'_u1s_u2s
  · rw [oL_mul_swap_other (permSum x' xT) hnx_j1_yw1 hnx_j2_yw1, hym_w1, permSum_oL_inl,
      hoL_x'_yu1s, hoL_x_yu1]
  · rw [← oL_of_sameCycle hsc_xm_j1_yw2, oL_mul_swap_left (permSum x' xT) hnot_xm,
      permSum_oL_inl, permSum_oL_inr, hoL_x'_y'0, hxvT]
  · intro hsc
    have h1 := hsc_xm_j1_yw2.trans hsc.symm
    rcases (sameCycle_mul_swap (permSum x' xT) hnot_xm (ym w₁)).mp h1 with h2 | h2
    · exact hnx_j1_yw1 h2
    · exact hnx_j2_yw1 h2
  · exact hsc_xm_j1_w1.symm.trans hsc_xm_j1_yw2
  · have hnx_j1_w2 : ¬ (permSum x' xT).SameCycle j₁ w₂ := by
      rw [permSum_sameCycle_inl, hy'_0]
      exact fun h => hnx'_u1s_yu1s (hsc_x'_u1s_1.trans (h.trans hsc_x'_u2s_yu1s))
    have hnx_j2_w2 : ¬ (permSum x' xT).SameCycle j₂ w₂ := fun h =>
      permSum_not_sameCycle_lr x' xT u2s (yT vT) h.symm
    rw [sameCycle_mul_swap_other (permSum x' xT) hnx_j1_w2 hnx_j2_w2, hym_w1, permSum_sameCycle_inl]
    exact hsc_x'_u2s_yu1s

private lemma baseCycleWW_iter (r : ℕ) :
    HasBaseCycleWW (4 + 6 * r) (2 + r) (2 + 4 * r) r
      (Multiset.replicate (2 * r) 3) (Multiset.replicate (2 + 3 * r) 2) := by
  induction r with
  | zero => simpa using baseCycleWW_zero
  | succ r ih =>
    have h := baseCycleWW_step ih
    have hb : 3 ::ₘ 3 ::ₘ Multiset.replicate (2 * r) 3 = Multiset.replicate (2 * (r + 1)) 3 := by
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
      simp only [Multiset.replicate_succ]
    have hc : 2 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate (2 + 3 * r) 2 =
        Multiset.replicate (2 + 3 * (r + 1)) 2 := by
      rw [show 2 + 3 * (r + 1) = (2 + 3 * r) + 1 + 1 + 1 by omega]
      simp only [Multiset.replicate_succ]
    rw [hb, hc, show 2 + r + 1 = 2 + (r + 1) by omega,
      show 2 + 4 * r + 4 = 2 + 4 * (r + 1) by omega] at h
    exact hasBaseCycleWW_cast (by omega) h

/-- Glue `T₁` at `u₁` (Face 1) and `T₂` at `u₂` (Face 2) of `HasBaseCycleWW`. -/
private lemma glue_baseCycleWW {d d₁ d₂ f₁ f₂ s w₁ w₂ k₁ k₂ : ℕ}
    {b_rem c b₁ b₂ c₁ c₂ : Multiset ℕ}
    (hk₁ : (w₁ ::ₘ b₁).card + c₁.card - 1 = k₁)
    (hk₂ : (w₂ ::ₘ b₂).card + c₂.card - 1 = k₂)
    (hB : HasBaseCycleWW d f₁ f₂ s b_rem c)
    (hT₁ : HasMultiTree d₁ (w₁ ::ₘ b₁) c₁)
    (hT₂ : HasMultiTree d₂ (w₂ ::ₘ b₂) c₂) :
    ∃ x y z : Perm (Fin (d + d₁ + d₂)),
      fullCycleType x = (f₁ + k₁) ::ₘ (f₂ + k₂) ::ₘ Multiset.replicate (s + (d₁ - k₁) + (d₂ - k₂)) 1 ∧
      fullCycleType y = (w₁ + 2) ::ₘ (w₂ + 2) ::ₘ (b_rem + b₁ + b₂) ∧
      fullCycleType z = c + c₁ + c₂ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hB with ⟨x0, y0, z0, u₁, u₂, hxyz0, htr0, hfx0, hfy0, hfz0,
    hoL_y0_u1, hoL_y0_u2, hny0_12, hoL_x0_yu1, hoL_x0_yu2, hnx0_12, _, hsc_u2_yu1⟩
  rcases hT₁ with ⟨x₁, y₁, z₁, g₁, hxyz₁, htr₁, hgoL₁, hfx₁, hfy₁, hfz₁, hyf₁, _⟩
  rw [hk₁] at hgoL₁ hfx₁
  have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw₁_mem with ⟨v₁0, hv₁0⟩
  rcases hyf₁ v₁0 with ⟨v₁, hyv₁_sc, hxv₁_sc⟩
  have hyv₁ : oL y₁ v₁ = w₁ := by rw [← oL_of_sameCycle hyv₁_sc, hv₁0]
  have hxv₁ : oL x₁ (y₁ v₁) = k₁ := by rw [← oL_of_sameCycle hxv₁_sc, hgoL₁]
  let i₁ : Fin (d + d₁) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d + d₁) := finSumFinEquiv (Sum.inr v₁)
  let j₁ : Fin (d + d₁) := finSumFinEquiv (Sum.inl (y0 u₁))
  let j₂ : Fin (d + d₁) := finSumFinEquiv (Sum.inr (y₁ v₁))
  let xm := permSum x0 x₁ * swap j₁ j₂
  let ym := permSum y0 y₁ * swap i₁ i₂
  let zm := permSum z0 z₁
  have hxyzm : xm * ym * zm = 1 := permSum_glue_alg hxyz0 hxyz₁ u₁ v₁
  have htrm : Transitive xm ym zm := permSum_glue_transitive hxyz0 hxyz₁ htr0 htr₁ u₁ v₁
  have hnot_ym : ¬ (permSum y0 y₁).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y0 y₁ u₁ v₁
  have hnot_xm : ¬ (permSum x0 x₁).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x0 x₁ (y0 u₁) (y₁ v₁)
  have hfxm : fullCycleType xm = (f₁ + k₁) ::ₘ f₂ ::ₘ Multiset.replicate (s + (d₁ - k₁)) 1 := by
    have h1 := fullCycleType_mul_swap (permSum x0 x₁) hnot_xm
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx0, hfx₁, hoL_x0_yu1, hxv₁] at h1
    have hp : ({f₁, k₁} : Multiset ℕ) = {f₁} + {k₁} := rfl
    rw [hp] at h1
    have hc : fullCycleType xm + ({f₁} + {k₁}) =
        ((f₁ + k₁) ::ₘ f₂ ::ₘ Multiset.replicate (s + (d₁ - k₁)) 1) + ({f₁} + {k₁}) := by
      rw [h1, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfym : fullCycleType ym = 2 ::ₘ (w₁ + 2) ::ₘ (b_rem + b₁) := by
    have h1 := fullCycleType_mul_swap (permSum y0 y₁) hnot_ym
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy0, hfy₁, hoL_y0_u1, hyv₁] at h1
    have hp : ({2, w₁} : Multiset ℕ) = {2} + {w₁} := rfl
    rw [hp] at h1
    have hc : fullCycleType ym + ({2} + {w₁}) = (2 ::ₘ (w₁ + 2) ::ₘ (b_rem + b₁)) + ({2} + {w₁}) := by
      rw [h1, show 2 + w₁ = w₁ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfzm : fullCycleType zm = c + c₁ := by
    rw [show zm = permSum z0 z₁ from rfl, permSum_fullCycleType, hfz0, hfz₁]
  let u_m : Fin (d + d₁) := finSumFinEquiv (Sum.inl u₂)
  have hny_u2_1 : ¬ (permSum y0 y₁).SameCycle i₁ u_m := by
    rw [permSum_sameCycle_inl]; exact hny0_12
  have hny_u2_2 : ¬ (permSum y0 y₁).SameCycle i₂ u_m := fun h =>
    permSum_not_sameCycle_lr y0 y₁ u₂ v₁ h.symm
  have hym_u2 : ym u_m = finSumFinEquiv (Sum.inl (y0 u₂)) := by
    have hne1 : u_m ≠ i₁ := fun h => hny_u2_1 (h ▸ SameCycle.refl _ _)
    have hne2 : u_m ≠ i₂ := fun h => hny_u2_2 (h ▸ SameCycle.refl _ _)
    show permSum y0 y₁ (swap i₁ i₂ u_m) = finSumFinEquiv (Sum.inl (y0 u₂))
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
  have hnx_yu2_1 : ¬ (permSum x0 x₁).SameCycle j₁ (ym u_m) := by
    rw [hym_u2, permSum_sameCycle_inl]; exact hnx0_12
  have hnx_yu2_2 : ¬ (permSum x0 x₁).SameCycle j₂ (ym u_m) := by
    rw [hym_u2]; exact fun h => permSum_not_sameCycle_lr x0 x₁ (y0 u₂) (y₁ v₁) h.symm
  have hsc_xm_j1_um : xm.SameCycle j₁ u_m :=
    (sameCycle_mul_swap (permSum x0 x₁) hnot_xm u_m).mpr
      (Or.inl ((permSum_sameCycle_inl x0 x₁ (y0 u₁) u₂).mpr hsc_u2_yu1.symm))
  have h_edge : HasCycleEdgeAt (d + d₁) (f₁ + k₁) f₂ (s + (d₁ - k₁)) 2 ((w₁ + 2) ::ₘ (b_rem + b₁)) (c + c₁) := by
    refine ⟨xm, ym, zm, u_m, hxyzm, htrm, hfxm, hfym, hfzm, ?_, ?_, ?_, ?_⟩
    · rw [oL_mul_swap_other (permSum y0 y₁) hny_u2_1 hny_u2_2, permSum_oL_inl, hoL_y0_u2]
    · rw [← oL_of_sameCycle hsc_xm_j1_um, oL_mul_swap_left (permSum x0 x₁) hnot_xm,
        permSum_oL_inl, permSum_oL_inr, hoL_x0_yu1, hxv₁]
    · rw [oL_mul_swap_other (permSum x0 x₁) hnx_yu2_1 hnx_yu2_2, hym_u2, permSum_oL_inl, hoL_x0_yu2]
    · intro hsc
      rcases (sameCycle_mul_swap (permSum x0 x₁) hnot_xm (ym u_m)).mp (hsc_xm_j1_um.trans hsc) with h1 | h1
      · exact hnx_yu2_1 h1
      · exact hnx_yu2_2 h1
  rcases glue_cycleEdgeAt_multiTree hk₂ h_edge hT₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show 2 + w₂ = w₂ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
  · exact hfz

/-- Unconditional `p = 3` base: `HasCycleEdgeAt 14 3 9 2 2 (replicate 4 3) (replicate 7 2)`. -/
private lemma base_p3_cycleEdgeAt :
    HasCycleEdgeAt 14 3 9 2 2 (Multiset.replicate 4 3) (Multiset.replicate 7 2) := by
  rcases baseCycleWW_iter 1 with ⟨x0, y0, z0, u₁, u₂, hxyz0, htr0, hfx0, hfy0, hfz0,
    hoL_y0_u1, hoL_y0_u2, hny0_12, hoL_x0_yu1, hoL_x0_yu2, hnx0_12, hsc_u1_yu2, hsc_u2_yu1⟩
  rcases tree_32 with ⟨xT, yT, zT, gT, hxyzT, htrT, hgoLT, hfxT, hfyT, hfzT, hyfT, _⟩
  have hkT : ((1 ::ₘ ({3} : Multiset ℕ)).card + ({2, 2} : Multiset ℕ).card - 1) = 3 := by decide
  rw [hkT] at hgoLT hfxT
  have h1_mem : (1 : ℕ) ∈ fullCycleType yT := by rw [hfyT]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType h1_mem with ⟨vT0, hvT0⟩
  rcases hyfT vT0 with ⟨vT, hyvT_sc, hxvT_sc⟩
  have hyvT : oL yT vT = 1 := by rw [← oL_of_sameCycle hyvT_sc, hvT0]
  have hxvT : oL xT (yT vT) = 3 := by rw [← oL_of_sameCycle hxvT_sc, hgoLT]
  have hyy_u1 : y0 (y0 u₁) = u₁ := apply_apply_of_oL_eq_two hoL_y0_u1
  let i₁ : Fin ((4 + 6 * 1) + 4) := finSumFinEquiv (Sum.inl (y0 u₁))
  let i₂ : Fin ((4 + 6 * 1) + 4) := finSumFinEquiv (Sum.inr vT)
  let j₁ : Fin ((4 + 6 * 1) + 4) := finSumFinEquiv (Sum.inl (y0 (y0 u₁)))
  let j₂ : Fin ((4 + 6 * 1) + 4) := finSumFinEquiv (Sum.inr (yT vT))
  let xm := permSum x0 xT * swap j₁ j₂
  let ym := permSum y0 yT * swap i₁ i₂
  let zm := permSum z0 zT
  have hxyzm : xm * ym * zm = 1 := permSum_glue_alg hxyz0 hxyzT (y0 u₁) vT
  have htrm : Transitive xm ym zm := permSum_glue_transitive hxyz0 hxyzT htr0 htrT (y0 u₁) vT
  have hnot_ym : ¬ (permSum y0 yT).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y0 yT (y0 u₁) vT
  have hnot_xm : ¬ (permSum x0 xT).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x0 xT (y0 (y0 u₁)) (yT vT)
  have hoL_x0_u1 : oL x0 (y0 (y0 u₁)) = 6 := by
    rw [hyy_u1, oL_of_sameCycle hsc_u1_yu2, hoL_x0_yu2]
  have hoL_y0_yu1 : oL y0 (y0 u₁) = 2 := by
    rw [← oL_of_sameCycle (⟨1, by simp⟩ : y0.SameCycle u₁ (y0 u₁)), hoL_y0_u1]
  have hfxm : fullCycleType xm = 3 ::ₘ 9 ::ₘ Multiset.replicate 2 1 := by
    have h1 := fullCycleType_mul_swap (permSum x0 xT) hnot_xm
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx0, hfxT, hoL_x0_u1, hxvT] at h1
    have hp : ({6, 3} : Multiset ℕ) = {6} + {3} := rfl
    rw [hp] at h1
    have hc : fullCycleType xm + ({6} + {3}) = (3 ::ₘ 9 ::ₘ Multiset.replicate 2 1) + ({6} + {3}) := by
      rw [h1]; simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfym : fullCycleType ym = 2 ::ₘ Multiset.replicate 4 3 := by
    have h1 := fullCycleType_mul_swap (permSum y0 yT) hnot_ym
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy0, hfyT, hoL_y0_yu1, hyvT] at h1
    have hp : ({2, 1} : Multiset ℕ) = {2} + {1} := rfl
    rw [hp] at h1
    have hc : fullCycleType ym + ({2} + {1}) = (2 ::ₘ Multiset.replicate 4 3) + ({2} + {1}) := by
      rw [h1]; simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfzm : fullCycleType zm = Multiset.replicate 7 2 := by
    rw [show zm = permSum z0 zT from rfl, permSum_fullCycleType, hfz0, hfzT]
    decide
  let u_m : Fin ((4 + 6 * 1) + 4) := finSumFinEquiv (Sum.inl u₂)
  have hny_u2_1 : ¬ (permSum y0 yT).SameCycle i₁ u_m := by
    rw [permSum_sameCycle_inl]
    intro h
    have hsc_u1 : y0.SameCycle u₁ (y0 u₁) := ⟨1, by simp⟩
    exact hny0_12 (hsc_u1.trans h)
  have hny_u2_2 : ¬ (permSum y0 yT).SameCycle i₂ u_m := fun h =>
    permSum_not_sameCycle_lr y0 yT u₂ vT h.symm
  have hym_u2 : ym u_m = finSumFinEquiv (Sum.inl (y0 u₂)) := by
    have hne1 : u_m ≠ i₁ := fun h => hny_u2_1 (h ▸ SameCycle.refl _ _)
    have hne2 : u_m ≠ i₂ := fun h => hny_u2_2 (h ▸ SameCycle.refl _ _)
    show permSum y0 yT (swap i₁ i₂ u_m) = finSumFinEquiv (Sum.inl (y0 u₂))
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
  have hnx_u2_1 : ¬ (permSum x0 xT).SameCycle j₁ u_m := by
    rw [permSum_sameCycle_inl, hyy_u1]
    exact fun h => hnx0_12 ((h.trans hsc_u2_yu1).symm.trans hsc_u1_yu2)
  have hnx_u2_2 : ¬ (permSum x0 xT).SameCycle j₂ u_m := fun h =>
    permSum_not_sameCycle_lr x0 xT u₂ (yT vT) h.symm
  have hsc_j1_yum : (permSum x0 xT).SameCycle j₁ (ym u_m) := by
    rw [hym_u2, permSum_sameCycle_inl, hyy_u1]; exact hsc_u1_yu2
  have hsc_xm_j1_yum : xm.SameCycle j₁ (ym u_m) :=
    (sameCycle_mul_swap (permSum x0 xT) hnot_xm (ym u_m)).mpr (Or.inl hsc_j1_yum)
  refine hasCycleEdgeAt_cast (by decide) ⟨xm, ym, zm, u_m, hxyzm, htrm, hfxm, hfym, hfzm, ?_, ?_, ?_, ?_⟩
  · rw [oL_mul_swap_other (permSum y0 yT) hny_u2_1 hny_u2_2, permSum_oL_inl, hoL_y0_u2]
  · rw [oL_mul_swap_other (permSum x0 xT) hnx_u2_1 hnx_u2_2, permSum_oL_inl,
      oL_of_sameCycle hsc_u2_yu1, hoL_x0_yu1]
  · rw [← oL_of_sameCycle hsc_xm_j1_yum, oL_mul_swap_left (permSum x0 xT) hnot_xm,
      permSum_oL_inl, permSum_oL_inr, hoL_x0_u1, hxvT]
  · intro hsc
    rcases (sameCycle_mul_swap (permSum x0 xT) hnot_xm u_m).mp (hsc_xm_j1_yum.trans hsc.symm) with h1 | h1
    · exact hnx_u2_1 h1
    · exact hnx_u2_2 h1

private lemma h1_sum_ge_mul_card {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m, k ≤ x) :
    k * m.card ≤ m.sum := by
  simpa [mul_comm] using multiset_sum_ge_mul_card h

private lemma h1_sum_le_sum_of_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  rw [← tsub_add_cancel_of_le h, Multiset.sum_add]; omega

private lemma realizable_p3 {d q s : ℕ} {b c : Multiset ℕ}
    (hq12 : 12 ≤ q) (hs4 : 4 ≤ s) (hd : 3 + q + s = d)
    (hcard : b.card + c.card = 3 + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (h5b3 : 5 ≤ b.count 3) (h7c2 : 7 ≤ c.count 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_sub : Multiset.replicate 5 3 ≤ b := Multiset.le_count_iff_replicate_le.mp h5b3
  have hc_sub : Multiset.replicate 7 2 ≤ c := Multiset.le_count_iff_replicate_le.mp h7c2
  let b_rem := b - Multiset.replicate 5 3
  let c_rem := c - Multiset.replicate 7 2
  have hb_eq : b_rem + Multiset.replicate 5 3 = b := tsub_add_cancel_of_le hb_sub
  have hc_eq : c_rem + Multiset.replicate 7 2 = c := tsub_add_cancel_of_le hc_sub
  have hb_rem_card : b_rem.card + 5 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; exact this
  have hc_rem_card : c_rem.card + 7 = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; exact this
  have hb_rem_sum : b_rem.sum + 15 = d := by
    have := congrArg Multiset.sum hb_eq; simp [hbsum] at this; clear * - this; omega
  have hc_rem_sum : c_rem.sum + 14 = d := by
    have := congrArg Multiset.sum hc_eq; simp [hcsum] at this; clear * - this; omega
  have hc_rem_ne : c_rem ≠ 0 := by
    intro h0; rw [h0] at hc_rem_sum; simp at hc_rem_sum; clear * - hc_rem_sum hq12 hs4 hd; omega
  have hT : HasMultiTree (d - 14) (1 ::ₘ b_rem) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_rem).card + c_rem.card) rfl (by simp) hc_rem_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · have := hb3 x (Multiset.mem_of_le (Multiset.sub_le_self b _) hx'); omega
    · intro y hy; have := hc2 y (Multiset.mem_of_le (Multiset.sub_le_self c _) hy); omega
    · simp only [Multiset.sum_cons]; clear * - hb_rem_sum hq12 hs4 hd; omega
    · clear * - hc_rem_sum hq12 hs4 hd; omega
    · rw [multiset_gcd_eq_one_of_mem_one (by simp)]
      simp only [Multiset.card_cons]; clear * - hb_rem_card hc_rem_card hcard hq12 hs4 hd; omega
  have hk : (1 ::ₘ b_rem).card + c_rem.card - 1 = q - 9 := by
    simp only [Multiset.card_cons]; clear * - hb_rem_card hc_rem_card hcard hq12; omega
  rcases glue_cycleEdgeAt_multiTree hk base_p3_cycleEdgeAt hT with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast (show 14 + (d - 14) = d by clear * - hq12 hs4 hd; omega) ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 9 + (q - 9) = q by clear * - hq12; omega,
      show 2 + (d - 14 - (q - 9)) = s by clear * - hq12 hs4 hd; omega]
  · rw [hfy, ← hb_eq]
    have hrep5 : Multiset.replicate 5 3 = 3 ::ₘ Multiset.replicate 4 3 := rfl
    rw [hrep5]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, ← hc_eq, add_comm]

/-- WB1 wrapper (`w = 3`, `v ∈ c` odd, `S + (k3 + 1)*3 ≤ b`, `v ::ₘ (Sc + (k2 + 1)*2) ≤ c`). -/
private lemma realizable_WB1 {d p q s v k3 k2 : ℕ} {b c S Sc : Multiset ℕ}
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hv_odd : ¬ 2 ∣ v) (hv3 : 3 ≤ v)
    (hS_sub : S + Multiset.replicate (k3 + 1) 3 ≤ b)
    (hSc_sub : v ::ₘ (Sc + Multiset.replicate (k2 + 1) 2) ≤ c)
    (hSc_ne : 1 ≤ Sc.card + k2)
    (hp_eq : S.card + k3 + Sc.card + k2 + 1 = p)
    (hbal : 1 + S.sum + 3 * k3 = Sc.sum + 2 * k2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b₁ := S + Multiset.replicate k3 3
  let c₁ := Sc + Multiset.replicate k2 2
  let b₂ := b - (S + Multiset.replicate (k3 + 1) 3)
  let c₂ := c - (v ::ₘ c₁)
  have hc1_sub : v ::ₘ c₁ ≤ c := le_trans (Multiset.cons_le_cons v (add_le_add le_rfl
    ((Multiset.replicate_le_replicate 2).mpr (Nat.le_succ k2)))) hSc_sub
  have hb_eq : b₂ + (S + Multiset.replicate (k3 + 1) 3) = b := tsub_add_cancel_of_le hS_sub
  have hc_eq : c₂ + (v ::ₘ c₁) = c := tsub_add_cancel_of_le hc1_sub
  have h2_in_c2 : 2 ∈ c₂ := by
    have hle : 2 ::ₘ (v ::ₘ c₁) ≤ c := by
      have heq : 2 ::ₘ (v ::ₘ c₁) = v ::ₘ (Sc + Multiset.replicate (k2 + 1) 2) := by
        simp only [c₁, Multiset.replicate_succ, ← Multiset.singleton_add]; abel
      rw [heq]; exact hSc_sub
    have hsub : ({2} : Multiset ℕ) ≤ c₂ := by
      have h1 : ({2} : Multiset ℕ) + (v ::ₘ c₁) ≤ c₂ + (v ::ₘ c₁) := by
        rw [hc_eq, Multiset.singleton_add]; exact hle
      exact le_of_add_le_add_right h1
    exact Multiset.singleton_le.mp hsub
  have hS_ge3 : ∀ x ∈ S, 3 ≤ x := fun x hx =>
    hb3 x (Multiset.mem_of_le (le_trans (Multiset.le_add_right S _) hS_sub) hx)
  have hSc_ge2 : ∀ y ∈ Sc, 2 ≤ y := fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans (Multiset.le_add_right Sc _) (le_trans (Multiset.le_cons_self _ v) hSc_sub)) hy)
  have hb2_ge3 : ∀ x ∈ b₂, 3 ≤ x := fun x hx => hb3 x (Multiset.mem_of_le (Multiset.sub_le_self b _) hx)
  have hc2_ge2 : ∀ y ∈ c₂, 2 ≤ y := fun y hy => hc2 y (Multiset.mem_of_le (Multiset.sub_le_self c _) hy)
  have hS_sum : 3 * S.card ≤ S.sum := h1_sum_ge_mul_card hS_ge3
  have hSc_sum : 2 * Sc.card ≤ Sc.sum := h1_sum_ge_mul_card hSc_ge2
  have hb2_sum_ge : 3 * b₂.card ≤ b₂.sum := h1_sum_ge_mul_card hb2_ge3
  have hc2_sum_ge : 2 * c₂.card ≤ c₂.sum := h1_sum_ge_mul_card hc2_ge2
  have hb2_card : b₂.card + S.card + k3 + 1 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; clear * - this; omega
  have hc2_card : c₂.card + 1 + Sc.card + k2 = c.card := by
    have := congrArg Multiset.card hc_eq; simp [c₁] at this; clear * - this; omega
  have hb2_sum : b₂.sum + S.sum + 3 * k3 + 3 = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; clear * - this hbsum; omega
  have hc2_sum : c₂.sum + v + Sc.sum + 2 * k2 = d := by
    have := congrArg Multiset.sum hc_eq; simp [c₁] at this; clear * - this hcsum; omega
  let d₁ := Sc.sum + 2 * k2
  let d₂ := b₂.sum
  have hd1_ge : p - 1 ≤ d₁ := by clear * - hS_sum hSc_sum hp_eq hbal hp3; omega
  have hd2_eq : d₂ = (v - 2) + c₂.sum := by clear * - hb2_sum hc2_sum hbal hv3; omega
  have hd2_ge : q - 1 ≤ d₂ := by
    clear * - hb2_sum_ge hc2_sum_ge hb2_card hc2_card hcard hp_eq hd2_eq hv3 hq3; omega
  have hc1_ne : c₁ ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0
    simp only [c₁, Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
    clear * - this hSc_ne; omega
  have hb2_ne : b₂ ≠ 0 := by
    intro h0; dsimp only [d₂] at hd2_ge; rw [h0] at hd2_ge; simp at hd2_ge; clear * - hd2_ge hq3; omega
  have hT1 : HasMultiTree d₁ (1 ::ₘ b₁) c₁ := by
    apply universal_multiTree ((1 ::ₘ b₁).card + c₁.card) rfl (by simp) hc1_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · rcases Multiset.mem_add.mp hx' with h1 | h2
        · have := hS_ge3 x h1; omega
        · rw [Multiset.eq_of_mem_replicate h2]; omega
    · intro y hy; rcases Multiset.mem_add.mp hy with h1 | h2
      · have := hSc_ge2 y h1; omega
      · rw [Multiset.eq_of_mem_replicate h2]; omega
    · simp only [Multiset.sum_cons, b₁, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      clear * - hbal; omega
    · simp only [c₁, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, d₁]; omega
    · rw [multiset_gcd_eq_one_of_mem_one (by simp)]
      simp only [Multiset.card_cons, b₁, c₁, Multiset.card_add, Multiset.card_replicate]
      clear * - hd1_ge hp_eq hp3; omega
  have hT2 : HasMultiTree d₂ ((v - 2) ::ₘ c₂) b₂ := by
    apply universal_multiTree (((v - 2) ::ₘ c₂).card + b₂.card) rfl (by simp) hb2_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · clear * - hv3; omega
      · have := hc2_ge2 x hx'; omega
    · intro y hy; have := hb2_ge3 y hy; omega
    · simp only [Multiset.sum_cons]; clear * - hd2_eq; omega
    · rfl
    · have hv2_odd : ¬ 2 ∣ (v - 2) := by clear * - hv_odd hv3; omega
      have hgcd : (((v - 2) ::ₘ c₂) + b₂).gcd = 1 :=
        multiset_gcd_eq_one_of_odd_two
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) hv2_odd
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2_in_c2)))
      rw [hgcd]
      simp only [Multiset.card_cons]
      clear * - hd2_ge hb2_card hc2_card hcard hp_eq hq3; omega
  have hk1 : (1 ::ₘ b₁).card + c₁.card - 1 = p - 1 := by
    simp only [Multiset.card_cons, b₁, c₁, Multiset.card_add, Multiset.card_replicate]
    clear * - hp_eq hp3; omega
  have hk2 : ((v - 2) ::ₘ c₂).card + b₂.card - 1 = q - 1 := by
    simp only [Multiset.card_cons]
    clear * - hb2_card hc2_card hcard hp_eq hq3; omega
  rcases glue_bundle2_WB hk1 hk2 hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast (show 2 + d₁ + d₂ = d by clear * - hb2_sum hbal; omega)
    ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show p - 1 + 1 = p by clear * - hp3; omega,
      show q - 1 + 1 = q by clear * - hq3; omega,
      show (d₁ - (p - 1)) + (d₂ - (q - 1)) = s by clear * - hd1_ge hd2_ge hb2_sum hbal hd hp3 hq3; omega]
  · rw [hfy, ← hb_eq]
    simp only [b₁, Multiset.replicate_succ, ← Multiset.singleton_add]; abel
  · rw [hfz, ← hc_eq, show v - 2 + 2 = v by clear * - hv3; omega]
    simp only [← Multiset.singleton_add]; abel

/-- WB2 wrapper (`w = 3` in big tree `T₁`, `v ∈ c` odd in small tree `T₂`, `1 ≤ k2`). -/
private lemma realizable_WB2 {d p q s v k3 k2 : ℕ} {b c S Sc : Multiset ℕ}
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hv_odd : ¬ 2 ∣ v) (hv3 : 3 ≤ v)
    (hS_sub : S + Multiset.replicate (k3 + 1) 3 ≤ b)
    (hSc_sub : v ::ₘ (Sc + Multiset.replicate k2 2) ≤ c)
    (hk2_pos : 1 ≤ k2)
    (hp_eq : S.card + k3 + Sc.card + k2 + 1 = p)
    (hbal : S.sum + 3 * k3 = (v - 2) + Sc.sum + 2 * k2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b₂ := S + Multiset.replicate k3 3
  let c₂ := Sc + Multiset.replicate k2 2
  let b₁ := b - (S + Multiset.replicate (k3 + 1) 3)
  let c₁ := c - (v ::ₘ c₂)
  have hb_eq : b₁ + (S + Multiset.replicate (k3 + 1) 3) = b := tsub_add_cancel_of_le hS_sub
  have hc_eq : c₁ + (v ::ₘ c₂) = c := tsub_add_cancel_of_le hSc_sub
  have hS_ge3 : ∀ x ∈ S, 3 ≤ x := fun x hx =>
    hb3 x (Multiset.mem_of_le (le_trans (Multiset.le_add_right S _) hS_sub) hx)
  have hSc_ge2 : ∀ y ∈ Sc, 2 ≤ y := fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans (Multiset.le_add_right Sc _) (le_trans (Multiset.le_cons_self _ v) hSc_sub)) hy)
  have hb1_ge3 : ∀ x ∈ b₁, 3 ≤ x := fun x hx => hb3 x (Multiset.mem_of_le (Multiset.sub_le_self b _) hx)
  have hc1_ge2 : ∀ y ∈ c₁, 2 ≤ y := fun y hy => hc2 y (Multiset.mem_of_le (Multiset.sub_le_self c _) hy)
  have hS_sum : 3 * S.card ≤ S.sum := h1_sum_ge_mul_card hS_ge3
  have hSc_sum : 2 * Sc.card ≤ Sc.sum := h1_sum_ge_mul_card hSc_ge2
  have hb1_sum_ge : 3 * b₁.card ≤ b₁.sum := h1_sum_ge_mul_card hb1_ge3
  have hc1_sum_ge : 2 * c₁.card ≤ c₁.sum := h1_sum_ge_mul_card hc1_ge2
  have hb1_card : b₁.card + S.card + k3 + 1 = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; clear * - this; omega
  have hc1_card : c₁.card + 1 + Sc.card + k2 = c.card := by
    have := congrArg Multiset.card hc_eq; simp [c₂] at this; clear * - this; omega
  have hb1_sum : b₁.sum + S.sum + 3 * k3 + 3 = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; clear * - this hbsum; omega
  have hc1_sum : c₁.sum + v + Sc.sum + 2 * k2 = d := by
    have := congrArg Multiset.sum hc_eq; simp [c₂] at this; clear * - this hcsum; omega
  let d₁ := c₁.sum
  let d₂ := S.sum + 3 * k3
  have hd1_eq : d₁ = 1 + b₁.sum := by clear * - hb1_sum hc1_sum hbal hv3; omega
  have hd1_ge : q - 1 ≤ d₁ := by
    clear * - hb1_sum_ge hc1_sum_ge hb1_card hc1_card hcard hp_eq hd1_eq hq3; omega
  have hd2_ge : p - 1 ≤ d₂ := by clear * - hS_sum hSc_sum hp_eq hbal hv3 hp3; omega
  have hc1_ne : c₁ ≠ 0 := by
    intro h0; dsimp only [d₁] at hd1_ge; rw [h0] at hd1_ge; simp at hd1_ge; clear * - hd1_ge hq3; omega
  have hb2_ne : b₂ ≠ 0 := by
    intro h0; have := congrArg Multiset.sum h0; simp [b₂] at this
    clear * - this hbal hk2_pos hv3; omega
  have hT1 : HasMultiTree d₁ (1 ::ₘ b₁) c₁ := by
    apply universal_multiTree ((1 ::ₘ b₁).card + c₁.card) rfl (by simp) hc1_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · have := hb1_ge3 x hx'; omega
    · intro y hy; have := hc1_ge2 y hy; omega
    · simp only [Multiset.sum_cons]; clear * - hd1_eq; omega
    · rfl
    · rw [multiset_gcd_eq_one_of_mem_one (by simp)]
      simp only [Multiset.card_cons]
      clear * - hd1_ge hb1_card hc1_card hcard hp_eq hq3; omega
  have hT2 : HasMultiTree d₂ ((v - 2) ::ₘ c₂) b₂ := by
    apply universal_multiTree (((v - 2) ::ₘ c₂).card + b₂.card) rfl (by simp) hb2_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · clear * - hv3; omega
      · rcases Multiset.mem_add.mp hx' with h1 | h2
        · have := hSc_ge2 x h1; omega
        · rw [Multiset.eq_of_mem_replicate h2]; omega
    · intro y hy; rcases Multiset.mem_add.mp hy with h1 | h2
      · have := hS_ge3 y h1; omega
      · rw [Multiset.eq_of_mem_replicate h2]; omega
    · simp only [Multiset.sum_cons, c₂, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      clear * - hbal; omega
    · simp only [b₂, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, d₂]; omega
    · have hv2_odd : ¬ 2 ∣ (v - 2) := by clear * - hv_odd hv3; omega
      have h2_c2 : 2 ∈ c₂ := Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_replicate.mpr ⟨by clear * - hk2_pos; omega, rfl⟩))
      have hgcd : (((v - 2) ::ₘ c₂) + b₂).gcd = 1 :=
        multiset_gcd_eq_one_of_odd_two
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) hv2_odd
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2_c2)))
      rw [hgcd]
      simp only [Multiset.card_cons, c₂, b₂, Multiset.card_add, Multiset.card_replicate]
      clear * - hd2_ge hp_eq hp3; omega
  have hk1 : (1 ::ₘ b₁).card + c₁.card - 1 = q - 1 := by
    simp only [Multiset.card_cons]
    clear * - hb1_card hc1_card hcard hp_eq hq3; omega
  have hk2 : ((v - 2) ::ₘ c₂).card + b₂.card - 1 = p - 1 := by
    simp only [Multiset.card_cons, c₂, b₂, Multiset.card_add, Multiset.card_replicate]
    clear * - hp_eq hp3; omega
  rcases glue_bundle2_WB hk1 hk2 hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast (show 2 + d₁ + d₂ = d by clear * - hb1_sum hd1_eq; omega)
    ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show q - 1 + 1 = q by clear * - hq3; omega,
      show p - 1 + 1 = p by clear * - hp3; omega,
      show (d₁ - (q - 1)) + (d₂ - (p - 1)) = s by clear * - hd1_ge hd2_ge hb1_sum hd1_eq hd hp3 hq3; omega]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfy, ← hb_eq]
    simp only [b₂, Multiset.replicate_succ, ← Multiset.singleton_add]; abel
  · rw [hfz, ← hc_eq, show v - 2 + 2 = v by clear * - hv3; omega]
    simp only [← Multiset.singleton_add]; abel

/-- WW(r) wrapper using `baseCycleWW_iter r` (`w1 = w2 = 3`). -/
private lemma realizable_WW {d p q s r k3 k2 : ℕ} {b c S Sc : Multiset ℕ}
    (hp_lo : 2 + r + 1 ≤ p) (hq_lo : 4 * r + 3 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hS_sub : S + Multiset.replicate (2 * r + 2 + k3) 3 ≤ b)
    (hSc_sub : Sc + Multiset.replicate (2 + 3 * r + k2) 2 ≤ c)
    (hSc_ne : 1 ≤ Sc.card + k2)
    (hp_eq : S.card + k3 + Sc.card + k2 + 2 + r = p)
    (hbal : 1 + S.sum + 3 * k3 = Sc.sum + 2 * k2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b₁ := S + Multiset.replicate k3 3
  let c₁ := Sc + Multiset.replicate k2 2
  let b₂ := b - (S + Multiset.replicate (2 * r + 2 + k3) 3)
  let c₂ := c - (Sc + Multiset.replicate (2 + 3 * r + k2) 2)
  have hb_eq : b₂ + (S + Multiset.replicate (2 * r + 2 + k3) 3) = b := tsub_add_cancel_of_le hS_sub
  have hc_eq : c₂ + (Sc + Multiset.replicate (2 + 3 * r + k2) 2) = c := tsub_add_cancel_of_le hSc_sub
  have hS_ge3 : ∀ x ∈ S, 3 ≤ x := fun x hx =>
    hb3 x (Multiset.mem_of_le (le_trans (Multiset.le_add_right S _) hS_sub) hx)
  have hSc_ge2 : ∀ y ∈ Sc, 2 ≤ y := fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans (Multiset.le_add_right Sc _) hSc_sub) hy)
  have hb2_ge3 : ∀ x ∈ b₂, 3 ≤ x := fun x hx => hb3 x (Multiset.mem_of_le (Multiset.sub_le_self b _) hx)
  have hc2_ge2 : ∀ y ∈ c₂, 2 ≤ y := fun y hy => hc2 y (Multiset.mem_of_le (Multiset.sub_le_self c _) hy)
  have hS_sum : 3 * S.card ≤ S.sum := h1_sum_ge_mul_card hS_ge3
  have hSc_sum : 2 * Sc.card ≤ Sc.sum := h1_sum_ge_mul_card hSc_ge2
  have hb2_sum_ge : 3 * b₂.card ≤ b₂.sum := h1_sum_ge_mul_card hb2_ge3
  have hc2_sum_ge : 2 * c₂.card ≤ c₂.sum := h1_sum_ge_mul_card hc2_ge2
  have hb2_card : b₂.card + S.card + (2 * r + 2 + k3) = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; clear * - this; omega
  have hc2_card : c₂.card + Sc.card + (2 + 3 * r + k2) = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; clear * - this; omega
  have hb2_sum : b₂.sum + S.sum + 3 * (2 * r + 2 + k3) = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; clear * - this hbsum; omega
  have hc2_sum : c₂.sum + Sc.sum + 2 * (2 + 3 * r + k2) = d := by
    have := congrArg Multiset.sum hc_eq; simp at this; clear * - this hcsum; omega
  let d₁ := Sc.sum + 2 * k2
  let d₂ := c₂.sum
  have hd1_ge : p - (2 + r) ≤ d₁ := by clear * - hS_sum hSc_sum hp_eq hbal hp_lo; omega
  have hd2_eq : d₂ = 1 + b₂.sum := by clear * - hb2_sum hc2_sum hbal; omega
  have hd2_ge : q - (2 + 4 * r) ≤ d₂ := by
    clear * - hb2_sum_ge hc2_sum_ge hb2_card hc2_card hcard hp_eq hd2_eq hq_lo; omega
  have hc1_ne : c₁ ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0
    simp only [c₁, Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
    clear * - this hSc_ne; omega
  have hc2_ne : c₂ ≠ 0 := by
    intro h0; dsimp only [d₂] at hd2_ge; rw [h0] at hd2_ge; simp at hd2_ge; clear * - hd2_ge hq_lo; omega
  have hT1 : HasMultiTree d₁ (1 ::ₘ b₁) c₁ := by
    apply universal_multiTree ((1 ::ₘ b₁).card + c₁.card) rfl (by simp) hc1_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · rcases Multiset.mem_add.mp hx' with h1 | h2
        · have := hS_ge3 x h1; omega
        · rw [Multiset.eq_of_mem_replicate h2]; omega
    · intro y hy; rcases Multiset.mem_add.mp hy with h1 | h2
      · have := hSc_ge2 y h1; omega
      · rw [Multiset.eq_of_mem_replicate h2]; omega
    · simp only [Multiset.sum_cons, b₁, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      clear * - hbal; omega
    · simp only [c₁, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, d₁]; omega
    · rw [multiset_gcd_eq_one_of_mem_one (by simp)]
      simp only [Multiset.card_cons, b₁, c₁, Multiset.card_add, Multiset.card_replicate]
      clear * - hd1_ge hp_eq hp_lo; omega
  have hT2 : HasMultiTree d₂ (1 ::ₘ b₂) c₂ := by
    apply universal_multiTree ((1 ::ₘ b₂).card + c₂.card) rfl (by simp) hc2_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · have := hb2_ge3 x hx'; omega
    · intro y hy; have := hc2_ge2 y hy; omega
    · simp only [Multiset.sum_cons]; clear * - hd2_eq; omega
    · rfl
    · rw [multiset_gcd_eq_one_of_mem_one (by simp)]
      simp only [Multiset.card_cons]
      clear * - hd2_ge hb2_card hc2_card hcard hp_eq hq_lo; omega
  have hk1 : (1 ::ₘ b₁).card + c₁.card - 1 = p - (2 + r) := by
    simp only [Multiset.card_cons, b₁, c₁, Multiset.card_add, Multiset.card_replicate]
    clear * - hp_eq hp_lo; omega
  have hk2 : (1 ::ₘ b₂).card + c₂.card - 1 = q - (2 + 4 * r) := by
    simp only [Multiset.card_cons]
    clear * - hb2_card hc2_card hcard hp_eq hq_lo; omega
  rcases glue_baseCycleWW hk1 hk2 (baseCycleWW_iter r) hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast (show (4 + 6 * r) + d₁ + d₂ = d by clear * - hc2_sum; omega)
    ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show (2 + r) + (p - (2 + r)) = p by clear * - hp_lo; omega,
      show (2 + 4 * r) + (q - (2 + 4 * r)) = q by clear * - hq_lo; omega,
      show r + (d₁ - (p - (2 + r))) + (d₂ - (q - (2 + 4 * r))) = s by
        clear * - hd1_ge hd2_ge hc2_sum hd hp_lo hq_lo; omega]
  · rw [hfy, ← hb_eq]
    have hrep : Multiset.replicate (2 * r + 2 + k3) 3 =
        3 ::ₘ 3 ::ₘ (Multiset.replicate (2 * r) 3 + Multiset.replicate k3 3) := by
      rw [show 2 * r + 2 + k3 = 2 + (2 * r + k3) by omega, Multiset.replicate_add,
        Multiset.replicate_add]
      simp only [Multiset.replicate_succ, Multiset.replicate_zero, ← Multiset.singleton_add]; abel
    rw [hrep]; simp only [b₁, ← Multiset.singleton_add]; abel
  · rw [hfz, ← hc_eq]
    have hrep : Multiset.replicate (2 + 3 * r + k2) 2 =
        Multiset.replicate (2 + 3 * r) 2 + Multiset.replicate k2 2 := Multiset.replicate_add _ _ _
    rw [hrep]; simp only [c₁]; abel

/-! ### Section 2: Unsorted prefix-window lemma and universal `H1` invariants -/

private lemma firstPrefix_in_window (L R M : ℕ) (l : List ℕ)
    (hstep : ∀ x ∈ l, x ≤ M)
    (hLR : L ≤ R) (hsum : L ≤ l.sum)
    (hwin : L = 0 ∨ l.sum ≤ R ∨ M ≤ R - L + 1) :
    ∃ l₁ l₂ : List ℕ, l = l₁ ++ l₂ ∧ L ≤ l₁.sum ∧ l₁.sum ≤ R := by
  by_cases hL0 : L = 0
  · exact ⟨[], l, rfl, by simp [hL0], by simp⟩
  · by_cases hsR : l.sum ≤ R
    · exact ⟨l, [], by simp, hsum, hsR⟩
    · have hM : M ≤ R - L + 1 := by
        rcases hwin with h | h | h
        · exact absurd h hL0
        · exact absurd h hsR
        · exact h
      clear hwin hsR
      induction l generalizing L R with
      | nil => simp at hsum; omega
      | cons a t ih =>
        have ha : a ≤ M := hstep a (by simp)
        by_cases hLa : L ≤ a
        · exact ⟨[a], t, rfl, by simp; omega, by simp; omega⟩
        · have hL' : L - a ≠ 0 := by omega
          have hLR' : L - a ≤ R - a := by omega
          have hsum' : L - a ≤ t.sum := by simp at hsum; omega
          have hM' : M ≤ (R - a) - (L - a) + 1 := by omega
          rcases ih (L - a) (R - a) (fun x hx => hstep x (by simp [hx])) hLR' hsum' hL' hM' with
            ⟨t₁, t₂, ht, h1, h2⟩
          exact ⟨a :: t₁, t₂, by simp [ht], by simp; omega, by simp; omega⟩

private lemma multiset_sub_in_window (m : Multiset ℕ) (w : ℕ → ℕ) (L R M : ℕ)
    (hstep : ∀ x ∈ m, w x ≤ M)
    (hLR : L ≤ R) (hsum : L ≤ (m.map w).sum)
    (hwin : L = 0 ∨ (m.map w).sum ≤ R ∨ M ≤ R - L + 1) :
    ∃ S : Multiset ℕ, S ≤ m ∧ L ≤ (S.map w).sum ∧ (S.map w).sum ≤ R := by
  induction m using Quotient.inductionOn with
  | h l =>
    have hstep' : ∀ y ∈ l.map w, y ≤ M := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hstep x hx
    have hsum' : L ≤ (l.map w).sum := by simpa using hsum
    have hwin' : L = 0 ∨ (l.map w).sum ≤ R ∨ M ≤ R - L + 1 := by simpa using hwin
    rcases firstPrefix_in_window L R M (l.map w) hstep' hLR hsum' hwin' with
      ⟨u₁, u₂, hu, h1, h2⟩
    let l₁ := l.take u₁.length
    have hmap_l1 : l₁.map w = u₁ := by
      have htake : (l.map w).take u₁.length = u₁ := by rw [hu, List.take_left]
      rw [← List.map_take] at htake
      exact htake
    refine ⟨(l₁ : Multiset ℕ), ?_, ?_, ?_⟩
    · change (l₁ : Multiset ℕ) ≤ (l : Multiset ℕ)
      rw [Multiset.coe_le]
      exact (List.take_prefix u₁.length l).sublist.subperm
    · change L ≤ (l₁.map w).sum; rw [hmap_l1]; exact h1
    · change (l₁.map w).sum ≤ R; rw [hmap_l1]; exact h2

private lemma multiset_filter_add_replicate {m : Multiset ℕ} (k : ℕ) :
    m.filter (· ≠ k) + Multiset.replicate (m.count k) k = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : a = k
    · subst h
      rw [Multiset.filter_cons_of_neg t (by simp), Multiset.count_cons_self,
        Multiset.replicate_succ, Multiset.add_cons, ih]
    · rw [Multiset.filter_cons_of_pos t h, Multiset.count_cons_of_ne (Ne.symm h),
        Multiset.cons_add, ih]

private lemma multiset_map_sub_sum {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m, k ≤ x) :
    (m.map (· - k)).sum + k * m.card = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.mul_add, mul_one]
    clear * - ha ht; omega

private lemma multiset_map_add_sum (m : Multiset ℕ) (k : ℕ) :
    (m.map (· + k)).sum = m.sum + k * m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, Nat.mul_add, mul_one]
    omega

private lemma multiset_excess_lower_bound {m : Multiset ℕ} {k : ℕ}
    (hge : ∀ x ∈ m, k + 1 ≤ x) :
    2 * m.card ≤ (m.map (· - k)).sum + m.count (k + 1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hge a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hge x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases h1 : a = k + 1
    · subst h1; simp only [Multiset.count_cons_self]; clear * - ht; omega
    · simp only [Multiset.count_cons_of_ne (Ne.symm h1)]; clear * - ha h1 ht; omega

private lemma multiset_mem_bound_of_excess {m : Multiset ℕ} {k x : ℕ}
    (hge : ∀ u ∈ m, k + 1 ≤ u) (hx : x ∈ m) :
    (x - k) + (m.card - 1) ≤ (m.map (· - k)).sum := by
  have heq : x ::ₘ m.erase x = m := Multiset.cons_erase hx
  have hsum : (m.map (· - k)).sum = (x - k) + ((m.erase x).map (· - k)).sum := by
    have := congrArg (fun s => (s.map (· - k)).sum) heq.symm
    simpa only [Multiset.map_cons, Multiset.sum_cons] using this
  have h1 : ∀ u ∈ m.erase x, 1 ≤ u - k := fun u hu => by
    have := hge u (Multiset.mem_of_mem_erase hu); omega
  have hge1 : 1 * (m.erase x).card ≤ ((m.erase x).map (· - k)).sum := by
    have := h1_sum_ge_mul_card (m := (m.erase x).map (· - k)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; exact h1 u hu)
    simpa using this
  have hcard : (m.erase x).card = m.card - 1 := Multiset.card_erase_of_mem hx
  clear * - hsum hge1 hcard; omega

/-! ### Section 3: Uniform dispatchers and the 6 closure regimes -/

private lemma wb1_of_params {d p q s v : ℕ} {b c S Sc : Multiset ℕ}
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hS : S ≤ b.filter (· ≠ 3)) (hSc : Sc ≤ (c.filter (· ≠ 2)).erase v)
    (k3 k2 : ℕ)
    (hk3_le : k3 + 1 ≤ b.count 3) (hk2_le : k2 + 1 ≤ c.count 2)
    (hSc_ne : 1 ≤ Sc.card + k2)
    (hp_eq : S.card + k3 + Sc.card + k2 + 1 = p)
    (hbal : 1 + S.sum + 3 * k3 = Sc.sum + 2 * k2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hv_c : v ∈ c := (Multiset.mem_filter.mp hv_mem).1
  have hv_ne2 : v ≠ 2 := (Multiset.mem_filter.mp hv_mem).2
  have hv3 : 3 ≤ v := by have := hc2 v hv_c; omega
  have hS_sub : S + Multiset.replicate (k3 + 1) 3 ≤ b := by
    calc S + Multiset.replicate (k3 + 1) 3
        ≤ b.filter (· ≠ 3) + Multiset.replicate (b.count 3) 3 :=
          add_le_add hS ((Multiset.replicate_le_replicate 3).mpr hk3_le)
      _ = b := multiset_filter_add_replicate 3
  have hSc_sub : v ::ₘ (Sc + Multiset.replicate (k2 + 1) 2) ≤ c := by
    calc v ::ₘ (Sc + Multiset.replicate (k2 + 1) 2)
        = (v ::ₘ Sc) + Multiset.replicate (k2 + 1) 2 := (Multiset.cons_add v Sc _).symm
      _ ≤ c.filter (· ≠ 2) + Multiset.replicate (c.count 2) 2 := by
          apply add_le_add
          · rw [← Multiset.cons_erase hv_mem]; exact Multiset.cons_le_cons v hSc
          · exact (Multiset.replicate_le_replicate 2).mpr hk2_le
      _ = c := multiset_filter_add_replicate 2
  exact realizable_WB1 hp3 hq3 hd hcard hbsum hcsum hb3 hc2 hv_odd hv3
    hS_sub hSc_sub hSc_ne hp_eq hbal

private lemma wb2_of_params {d p q s v : ℕ} {b c S Sc : Multiset ℕ}
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hS : S ≤ b.filter (· ≠ 3)) (hSc : Sc ≤ (c.filter (· ≠ 2)).erase v)
    (k3 k2 : ℕ)
    (hk3_le : k3 + 1 ≤ b.count 3) (hk2_le : k2 ≤ c.count 2)
    (hk2_pos : 1 ≤ k2)
    (hp_eq : S.card + k3 + Sc.card + k2 + 1 = p)
    (hbal : S.sum + 3 * k3 = (v - 2) + Sc.sum + 2 * k2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hv_c : v ∈ c := (Multiset.mem_filter.mp hv_mem).1
  have hv_ne2 : v ≠ 2 := (Multiset.mem_filter.mp hv_mem).2
  have hv3 : 3 ≤ v := by have := hc2 v hv_c; omega
  have hS_sub : S + Multiset.replicate (k3 + 1) 3 ≤ b := by
    calc S + Multiset.replicate (k3 + 1) 3
        ≤ b.filter (· ≠ 3) + Multiset.replicate (b.count 3) 3 :=
          add_le_add hS ((Multiset.replicate_le_replicate 3).mpr hk3_le)
      _ = b := multiset_filter_add_replicate 3
  have hSc_sub : v ::ₘ (Sc + Multiset.replicate k2 2) ≤ c := by
    calc v ::ₘ (Sc + Multiset.replicate k2 2)
        = (v ::ₘ Sc) + Multiset.replicate k2 2 := (Multiset.cons_add v Sc _).symm
      _ ≤ c.filter (· ≠ 2) + Multiset.replicate (c.count 2) 2 := by
          apply add_le_add
          · rw [← Multiset.cons_erase hv_mem]; exact Multiset.cons_le_cons v hSc
          · exact (Multiset.replicate_le_replicate 2).mpr hk2_le
      _ = c := multiset_filter_add_replicate 2
  exact realizable_WB2 hp3 hq3 hd hcard hbsum hcsum hb3 hc2 hv_odd hv3
    hS_sub hSc_sub hk2_pos hp_eq hbal

private lemma ww_of_params {d p q s : ℕ} {b c S Sc : Multiset ℕ}
    (hd : p + q + s = d) (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hS : S ≤ b.filter (· ≠ 3)) (hSc : Sc ≤ c.filter (· ≠ 2))
    (r k3 k2 : ℕ)
    (hp_lo : 2 + r + 1 ≤ p) (hq_lo : 4 * r + 3 ≤ q)
    (hk3_le : 2 * r + 2 + k3 ≤ b.count 3) (hk2_le : 2 + 3 * r + k2 ≤ c.count 2)
    (hSc_ne : 1 ≤ Sc.card + k2)
    (hp_eq : S.card + k3 + Sc.card + k2 + 2 + r = p)
    (hbal : 1 + S.sum + 3 * k3 = Sc.sum + 2 * k2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hS_sub : S + Multiset.replicate (2 * r + 2 + k3) 3 ≤ b := by
    calc S + Multiset.replicate (2 * r + 2 + k3) 3
        ≤ b.filter (· ≠ 3) + Multiset.replicate (b.count 3) 3 :=
          add_le_add hS ((Multiset.replicate_le_replicate 3).mpr hk3_le)
      _ = b := multiset_filter_add_replicate 3
  have hSc_sub : Sc + Multiset.replicate (2 + 3 * r + k2) 2 ≤ c := by
    calc Sc + Multiset.replicate (2 + 3 * r + k2) 2
        ≤ c.filter (· ≠ 2) + Multiset.replicate (c.count 2) 2 :=
          add_le_add hSc ((Multiset.replicate_le_replicate 2).mpr hk2_le)
      _ = c := multiset_filter_add_replicate 2
  exact realizable_WW hp_lo hq_lo hd hcard hbsum hcsum hb3 hc2
    hS_sub hSc_sub hSc_ne hp_eq hbal

/-- Mode A dispatcher (`15 ≤ q`, `{WB1, WW0, WW1, WW2, WW3}` covering all 5 residues mod 5). -/
private lemma modeA_dispatch {d p q s v : ℕ} {b c S Sc : Multiset ℕ}
    (hp7 : 7 ≤ p) (hq15 : 15 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hS : S ≤ b.filter (· ≠ 3)) (hSc : Sc ≤ (c.filter (· ≠ 2)).erase v)
    (hN_lo : S.sum + 2 * S.card + 11 ≤ 2 * p + (Sc.sum - 2 * Sc.card))
    (hN_hi : 2 * p + (Sc.sum - 2 * Sc.card) + 29 ≤ 5 * b.count 3 + S.sum + 2 * S.card)
    (hM_lo : Sc.sum + 3 * Sc.card + 14 ≤ 3 * p + (S.sum - 3 * S.card))
    (hM_hi : 3 * p + (S.sum - 3 * S.card) + 41 ≤ 5 * c.count 2 + Sc.sum + 3 * Sc.card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hS_sum : 3 * S.card ≤ S.sum := h1_sum_ge_mul_card (fun x hx =>
    hb3 x (Multiset.mem_of_le (le_trans hS (Multiset.filter_le _ _)) hx))
  have hSc_sum : 2 * Sc.card ≤ Sc.sum := h1_sum_ge_mul_card (fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans hSc (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _))) hy))
  have hSc_f : Sc ≤ c.filter (· ≠ 2) := le_trans hSc (Multiset.erase_le _ _)
  let N := 2 * p + (Sc.sum - 2 * Sc.card) - (3 + (S.sum + 2 * S.card))
  let M := 3 * p + (S.sum - 3 * S.card) - (2 + (Sc.sum + 3 * Sc.card))
  have hNM : N + M = 5 * (p - 1 - S.card - Sc.card) := by
    clear * - hS_sum hSc_sum hN_lo hM_lo hp7; omega
  have hrem : N % 5 = 0 ∨ N % 5 = 2 ∨ N % 5 = 4 ∨ N % 5 = 1 ∨ N % 5 = 3 := by omega
  rcases hrem with hr | hr | hr | hr | hr
  · exact wb1_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd hS hSc
      (N / 5) (M / 5) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega)
      (by clear * - hM_lo hS_sum hSc_sum hr; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
  · exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 0 ((N - 2) / 5) ((M - 3) / 5)
      (by omega) (by omega) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega)
      (by clear * - hM_lo hS_sum hSc_sum hr; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
  · exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 1 ((N - 4) / 5) ((M - 6) / 5)
      (by omega) (by omega) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega)
      (by clear * - hM_lo hS_sum hSc_sum hr; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
  · exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 2 ((N - 6) / 5) ((M - 9) / 5)
      (by omega) (by omega) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega)
      (by clear * - hM_lo hS_sum hSc_sum hr; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
  · have hSc_pos : 1 ≤ Sc.card + (M - 12) / 5 := by
      by_cases h0 : Sc.card = 0
      · have hSc0 : Sc = 0 := Multiset.card_eq_zero.mp h0
        dsimp only [M]; rw [hSc0]; simp only [Multiset.sum_zero, Multiset.card_zero]
        clear * - hS_sum hp7; omega
      · omega
    exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 3 ((N - 8) / 5) ((M - 12) / 5)
      (by omega) (by omega) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega) hSc_pos
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)

/-- Mode B dispatcher (`v = 3`, `11 ≤ q`, `{WB1, WB2(3), WW0, WW1, WW2}` covering all 5 residues mod 5). -/
private lemma modeB_dispatch {d p q s : ℕ} {b c S Sc : Multiset ℕ}
    (hp7 : 7 ≤ p) (hq11 : 11 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hv_mem : (3 : ℕ) ∈ c.filter (· ≠ 2))
    (hS : S ≤ b.filter (· ≠ 3)) (hSc : Sc ≤ (c.filter (· ≠ 2)).erase 3)
    (hN_lo : S.sum + 2 * S.card + 9 ≤ 2 * p + (Sc.sum - 2 * Sc.card))
    (hN_hi : 2 * p + (Sc.sum - 2 * Sc.card) + 21 ≤ 5 * b.count 3 + S.sum + 2 * S.card)
    (hM_lo : Sc.sum + 3 * Sc.card + 11 ≤ 3 * p + (S.sum - 3 * S.card))
    (hM_hi : 3 * p + (S.sum - 3 * S.card) + 29 ≤ 5 * c.count 2 + Sc.sum + 3 * Sc.card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hS_sum : 3 * S.card ≤ S.sum := h1_sum_ge_mul_card (fun x hx =>
    hb3 x (Multiset.mem_of_le (le_trans hS (Multiset.filter_le _ _)) hx))
  have hSc_sum : 2 * Sc.card ≤ Sc.sum := h1_sum_ge_mul_card (fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans hSc (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _))) hy))
  have hSc_f : Sc ≤ c.filter (· ≠ 2) := le_trans hSc (Multiset.erase_le _ _)
  let N := 2 * p + (Sc.sum - 2 * Sc.card) - (3 + (S.sum + 2 * S.card))
  let M := 3 * p + (S.sum - 3 * S.card) - (2 + (Sc.sum + 3 * Sc.card))
  have hNM : N + M = 5 * (p - 1 - S.card - Sc.card) := by
    clear * - hS_sum hSc_sum hN_lo hM_lo hp7; omega
  have hrem : N % 5 = 0 ∨ N % 5 = 3 ∨ N % 5 = 2 ∨ N % 5 = 4 ∨ N % 5 = 1 := by omega
  rcases hrem with hr | hr | hr | hr | hr
  · exact wb1_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem (by decide) hS hSc
      (N / 5) (M / 5) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega)
      (by clear * - hM_lo hS_sum hSc_sum hr; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
  · exact wb2_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem (by decide) hS hSc
      ((N + 2) / 5) ((M - 2) / 5) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega)
      (by clear * - hM_lo hS_sum hSc_sum hr; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
  · exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 0 ((N - 2) / 5) ((M - 3) / 5)
      (by omega) (by omega) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega)
      (by clear * - hM_lo hS_sum hSc_sum hr; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
  · exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 1 ((N - 4) / 5) ((M - 6) / 5)
      (by omega) (by omega) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega)
      (by clear * - hM_lo hS_sum hSc_sum hr; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
  · have hSc_pos : 1 ≤ Sc.card + (M - 9) / 5 := by
      by_cases h0 : Sc.card = 0
      · have hSc0 : Sc = 0 := Multiset.card_eq_zero.mp h0
        dsimp only [M]; rw [hSc0]; simp only [Multiset.sum_zero, Multiset.card_zero]
        clear * - hS_sum hp7; omega
      · omega
    exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 2 ((N - 6) / 5) ((M - 9) / 5)
      (by omega) (by omega) (by clear * - hN_hi hr hS_sum hSc_sum hN_lo; omega)
      (by clear * - hM_hi hr hS_sum hSc_sum hM_lo; omega) hSc_pos
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)
      (by clear * - hNM hr hN_lo hM_lo hS_sum hSc_sum hp7; omega)

/-- Case 1: `p ∈ {3, 4, 5, 6}`. -/
private lemma h1_p_le6 {d p q s v : ℕ} {b c : Multiset ℕ}
    (hp3 : 3 ≤ p) (hp6 : p ≤ 6) (hpq : p ≤ q) (hs4 : 4 ≤ s)
    (hd : p + q + s = d) (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (h5b3 : 5 ≤ b.count 3) (h8c2 : 8 ≤ c.count 2)
    (hq15 : 15 ≤ p + q)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hp_cases : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl
  · exact realizable_p3 (by omega) hs4 hd hcard hbsum hcsum hb3 hc2 h5b3 (by omega)
  · exact wb1_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
      (Multiset.zero_le _) (Multiset.zero_le _) 1 2 (by omega) (by omega) (by simp)
      (by simp) (by simp)
  · exact ww_of_params hd hcard hbsum hcsum hb3 hc2 (Multiset.zero_le _) (Multiset.zero_le _)
      0 1 2 (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)
  · exact ww_of_params hd hcard hbsum hcsum hb3 hc2 (Multiset.zero_le _) (Multiset.zero_le _)
      1 1 2 (by omega) (by omega) (by omega) (by omega) (by simp) (by simp) (by simp)

/-- Case 2: `b.count 3 = 5` and `7 ≤ p`. Forces `b = (s-3)*4 + 5*3`, `c = 3 ::ₘ (2*s)*2`. -/
private lemma h1_b3_eq5 {d p q s : ℕ} {b c : Multiset ℕ}
    (hp7 : 7 ≤ p) (hpq : p ≤ q) (hs4 : 4 ≤ s)
    (hd : p + q + s = d) (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb_s2 : s + 2 ≤ b.card)
    (hb3_eq : b.count 3 = 5)
    (hbn3_hi : ∀ x ∈ b.filter (· ≠ 3), x ≤ 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bn3 := b.filter (· ≠ 3)
  let cn2 := c.filter (· ≠ 2)
  have hb_dec : bn3 + Multiset.replicate 5 3 = b := by
    rw [← hb3_eq]; exact multiset_filter_add_replicate 3
  have hbn3_eq4 : ∀ x ∈ bn3, x = 4 := fun x hx => by
    have h1 := hb3 x (Multiset.mem_filter.mp hx).1
    have h2 := (Multiset.mem_filter.mp hx).2
    have h3 := hbn3_hi x hx
    omega
  have hbn3_rep : bn3 = Multiset.replicate bn3.card 4 :=
    Multiset.eq_replicate.mpr ⟨rfl, hbn3_eq4⟩
  have hb_card : bn3.card + 5 = b.card := by
    have := congrArg Multiset.card hb_dec; simp at this; exact this
  have hb_sum : 4 * bn3.card + 15 = d := by
    have := congrArg Multiset.sum hb_dec
    rw [hbn3_rep] at this; simp [hbsum] at this; clear * - this; omega
  have hc_dec : cn2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hc_card : cn2.card + c.count 2 = c.card := by
    have := congrArg Multiset.card hc_dec; simp at this; exact this
  have hcn2_ge3 : ∀ y ∈ cn2, 3 ≤ y := fun y hy => by
    have h1 := hc2 y (Multiset.mem_filter.mp hy).1
    have h2 := (Multiset.mem_filter.mp hy).2
    omega
  have hEc_eq : (cn2.map (· - 2)).sum + 2 * c.card = d := by
    have h1 := multiset_map_sub_sum (m := cn2) (k := 2) (fun y hy => by have := hcn2_ge3 y hy; omega)
    have h2 := congrArg Multiset.sum hc_dec
    simp [hcsum] at h2; clear * - h1 h2 hc_card; omega
  have hEc_ge : cn2.card ≤ (cn2.map (· - 2)).sum := by
    have := h1_sum_ge_mul_card (m := cn2.map (· - 2)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; have := hcn2_ge3 u hu; omega)
    simpa using this
  have hEc_pos : 1 ≤ (cn2.map (· - 2)).sum := by
    by_contra h0
    have h0' : (cn2.map (· - 2)).sum = 0 := by omega
    clear * - h0' hEc_eq hb_sum hb_card hb_s2 hcard hd hs4; omega
  have hforce0 : bn3.card = s - 3 ∧ (cn2.map (· - 2)).sum = 1 ∧ c.card = 2 * s + 1 ∧
      p + q = 3 * s + 3 := by
    clear * - hb_card hb_sum hEc_eq hEc_pos hb_s2 hcard hd hs4; omega
  have hcn2_card : cn2.card = 1 := by
    have : cn2.card ≠ 0 := by
      intro h0; rw [Multiset.card_eq_zero.mp h0] at hforce0; simp at hforce0
    clear * - hEc_ge hforce0 this; omega
  have hforce : bn3.card = s - 3 ∧ (cn2.map (· - 2)).sum = 1 ∧ c.count 2 = 2 * s ∧
      p + q = 3 * s + 3 := by
    clear * - hforce0 hc_card hcn2_card; omega
  rcases Multiset.card_eq_one.mp hcn2_card with ⟨v, hv_eq⟩
  have hv3 : v = 3 := by
    have hsum : (cn2.map (· - 2)).sum = 1 := hforce.2.1
    rw [hv_eq] at hsum; simp at hsum
    have hv_ge := hcn2_ge3 v (by rw [hv_eq]; exact Multiset.mem_singleton_self v)
    omega
  have hv_mem : (3 : ℕ) ∈ cn2 := by rw [hv_eq, hv3]; exact Multiset.mem_singleton_self 3
  have hrem : p % 3 = 1 ∨ p % 3 = 0 ∨ p % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · let k4 := (p - 4) / 3
    have hS : Multiset.replicate k4 4 ≤ bn3 := by
      rw [hbn3_rep]; exact (Multiset.replicate_le_replicate 4).mpr (by clear * - hforce hp7 hpq hr; omega)
    exact wb1_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem (by decide)
      hS (Multiset.zero_le _) 1 (2 * k4 + 2)
      (by omega) (by clear * - hforce hp7 hpq hr; omega) (by simp)
      (by simp; clear * - hp7 hr; omega) (by simp; clear * - hp7 hr; omega)
  · let k4 := (p - 9) / 3
    have hS : Multiset.replicate k4 4 ≤ bn3 := by
      rw [hbn3_rep]; exact (Multiset.replicate_le_replicate 4).mpr (by clear * - hforce hp7 hpq hr; omega)
    exact wb1_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem (by decide)
      hS (Multiset.zero_le _) 3 (2 * k4 + 5)
      (by omega) (by clear * - hforce hp7 hpq hr; omega) (by simp)
      (by simp; clear * - hp7 hr; omega) (by simp; clear * - hp7 hr; omega)
  · let k4 := (p - 5) / 3
    have hS : Multiset.replicate k4 4 ≤ bn3 := by
      rw [hbn3_rep]; exact (Multiset.replicate_le_replicate 4).mpr (by clear * - hforce hp7 hpq hr; omega)
    exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS (Multiset.zero_le _)
      0 1 (2 * k4 + 2) (by omega) (by clear * - hp7 hpq; omega)
      (by omega) (by clear * - hforce hp7 hpq hr; omega) (by simp)
      (by simp; clear * - hp7 hr; omega) (by simp; clear * - hp7 hr; omega)

/-- Regime 1 dispatcher: given 4 reserved fours in `b`, any `(S0, Sc0)` with
    `11 ≤ N ≤ 5 * b3 - 5` and `2 ≤ M ≤ 5 * c2 - 9` closes via `WB1` or `WW0`. -/
private lemma regime1_dispatch {d p q s v : ℕ} {b c S0 Sc0 : Multiset ℕ}
    (hp7 : 7 ≤ p) (hq8 : 8 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (h6b3 : 6 ≤ b.count 3)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hS0 : S0 + Multiset.replicate 4 4 ≤ b.filter (· ≠ 3))
    (hSc0 : Sc0 ≤ (c.filter (· ≠ 2)).erase v)
    (hN_lo : S0.sum + 2 * S0.card + 14 ≤ 2 * p + (Sc0.sum - 2 * Sc0.card))
    (hN_hi : 2 * p + (Sc0.sum - 2 * Sc0.card) + 2 ≤ 5 * b.count 3 + S0.sum + 2 * S0.card)
    (hM_lo : Sc0.sum + 3 * Sc0.card + 4 ≤ 3 * p + (S0.sum - 3 * S0.card))
    (hM_hi : 3 * p + (S0.sum - 3 * S0.card) + 7 ≤ 5 * c.count 2 + Sc0.sum + 3 * Sc0.card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hS0_f : S0 ≤ b.filter (· ≠ 3) := le_trans (Multiset.le_add_right S0 _) hS0
  have hS0_sum : 3 * S0.card ≤ S0.sum := h1_sum_ge_mul_card (fun x hx =>
    hb3 x (Multiset.mem_of_le (le_trans hS0_f (Multiset.filter_le _ _)) hx))
  have hSc0_sum : 2 * Sc0.card ≤ Sc0.sum := h1_sum_ge_mul_card (fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans hSc0 (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _))) hy))
  have hSc0_f : Sc0 ≤ c.filter (· ≠ 2) := le_trans hSc0 (Multiset.erase_le _ _)
  let N := 2 * p + (Sc0.sum - 2 * Sc0.card) - (3 + S0.sum + 2 * S0.card)
  let M := 3 * p + (S0.sum - 3 * S0.card) - (2 + Sc0.sum + 3 * Sc0.card)
  have hNM : N + M = 5 * (p - 1 - S0.card - Sc0.card) := by
    clear * - hS0_sum hSc0_sum hN_lo hM_lo hp7; omega
  have hS_t : ∀ t : ℕ, t ≤ 4 → S0 + Multiset.replicate t 4 ≤ b.filter (· ≠ 3) := fun t ht =>
    le_trans (add_le_add le_rfl ((Multiset.replicate_le_replicate 4).mpr ht)) hS0
  by_cases h13 : N = 13
  · exact ww_of_params hd hcard hbsum hcsum hb3 hc2 (hS_t 1 (by omega)) hSc0_f
      0 1 ((M - 2) / 5) (by omega) (by omega) (by omega)
      (by clear * - hM_hi hS0_sum hSc0_sum hM_lo h13 hNM; omega)
      (by by_cases h0 : Sc0.card = 0
          · have hSc00 : Sc0 = 0 := Multiset.card_eq_zero.mp h0
            dsimp only [M]; rw [hSc00]; simp only [Multiset.sum_zero, Multiset.card_zero]
            clear * - hS0_sum hp7; omega
          · omega)
      (by simp; clear * - hNM h13 hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)
      (by simp; clear * - hNM h13 hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)
  · by_cases h14 : N = 14 ∨ N = 19
    · exact ww_of_params hd hcard hbsum hcsum hb3 hc2 (hS_t 2 (by omega)) hSc0_f
        0 ((N - 14) / 5) ((M - 1) / 5) (by omega) (by omega) (by clear * - h6b3 h14; omega)
        (by clear * - hM_hi hS0_sum hSc0_sum hM_lo h14 hNM; omega)
        (by by_cases h0 : Sc0.card = 0
            · have hSc00 : Sc0 = 0 := Multiset.card_eq_zero.mp h0
              dsimp only [M]; rw [hSc00]; simp only [Multiset.sum_zero, Multiset.card_zero]
              clear * - hS0_sum hp7; omega
            · omega)
        (by simp; clear * - hNM h14 hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)
        (by simp; clear * - hNM h14 hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)
    · let t := N % 5
      have ht4 : t ≤ 4 := by clear * -; omega
      have hN_ge : 6 * t ≤ N := by clear * - hN_lo h13 h14 hS0_sum hSc0_sum; omega
      exact wb1_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
        (hS_t t ht4) hSc0 ((N - 6 * t) / 5) ((M + t) / 5)
        (by clear * - hN_hi hN_ge hS0_sum hSc0_sum hN_lo; omega)
        (by clear * - hM_hi ht4 hS0_sum hSc0_sum hM_lo; omega)
        (by by_cases h0 : Sc0.card = 0
            · have hSc00 : Sc0 = 0 := Multiset.card_eq_zero.mp h0
              dsimp only [M]; rw [hSc00]; simp only [Multiset.sum_zero, Multiset.card_zero]
              clear * - hS0_sum hp7; omega
            · omega)
        (by simp; clear * - hNM hN_ge hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)
        (by simp; clear * - hNM hN_ge hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)

/-- Case 3 (Regime 1): `4 ≤ b.count 4`, `6 ≤ b.count 3`, `7 ≤ p`. -/
private lemma h1_regime1 {d p q s v : ℕ} {b c : Multiset ℕ}
    (hp7 : 7 ≤ p) (hpq : p ≤ q) (_hs4 : 4 ≤ s)
    (hd : p + q + s = d) (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb_s2 : s + 2 ≤ b.card) (_hbc : b.card ≤ c.card)
    (h6b3 : 6 ≤ b.count 3) (h8c2 : 8 ≤ c.count 2)
    (hb4 : 4 ≤ b.count 4)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hbn3_hi : ∀ x ∈ b.filter (· ≠ 3), x ≤ b.count 3 - 1)
    (hcn2_hi : ∀ y ∈ c.filter (· ≠ 2), y ≤ c.count 2 - 5) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bn3 := b.filter (· ≠ 3)
  let cn2 := c.filter (· ≠ 2)
  let b3 := b.count 3
  let c2 := c.count 2
  have hb_dec : bn3 + Multiset.replicate b3 3 = b := multiset_filter_add_replicate 3
  have hc_dec : cn2 + Multiset.replicate c2 2 = c := multiset_filter_add_replicate 2
  have hb_card : bn3.card + b3 = b.card := by
    have := congrArg Multiset.card hb_dec; simp at this; exact this
  have hc_card : cn2.card + c2 = c.card := by
    have := congrArg Multiset.card hc_dec; simp at this; exact this
  have hbn3_ge4 : ∀ x ∈ bn3, 4 ≤ x := fun x hx => by
    have h1 := hb3 x (Multiset.mem_filter.mp hx).1
    have h2 := (Multiset.mem_filter.mp hx).2; omega
  have hcn2_ge3 : ∀ y ∈ cn2, 3 ≤ y := fun y hy => by
    have h1 := hc2 y (Multiset.mem_filter.mp hy).1
    have h2 := (Multiset.mem_filter.mp hy).2; omega
  let Eb := (bn3.map (· - 3)).sum
  let Ec := (cn2.map (· - 2)).sum
  have hEb_eq : Eb + 3 * b.card = d := by
    have h1 := multiset_map_sub_sum (m := bn3) (k := 3) (fun x hx => by have := hbn3_ge4 x hx; omega)
    have h2 := congrArg Multiset.sum hb_dec; simp [hbsum] at h2; clear * - h1 h2 hb_card; omega
  have hEc_eq : Ec + 2 * c.card = d := by
    have h1 := multiset_map_sub_sum (m := cn2) (k := 2) (fun y hy => by have := hcn2_ge3 y hy; omega)
    have h2 := congrArg Multiset.sum hc_dec; simp [hcsum] at h2; clear * - h1 h2 hc_card; omega
  have hEb_ge : bn3.card ≤ Eb := by
    have := h1_sum_ge_mul_card (m := bn3.map (· - 3)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; have := hbn3_ge4 u hu; omega)
    simpa [Eb] using this
  have hEc_ge : cn2.card ≤ Ec := by
    have := h1_sum_ge_mul_card (m := cn2.map (· - 2)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; have := hcn2_ge3 u hu; omega)
    simpa [Ec] using this
  have h4_le_bn3 : Multiset.replicate 4 4 ≤ bn3 := by
    rw [Multiset.le_count_iff_replicate_le.symm]
    rw [Multiset.count_filter_of_pos (p := (· ≠ 3)) (by decide)]; exact hb4
  let bn3_rem := bn3 - Multiset.replicate 4 4
  have hbn3_rem_eq : bn3_rem + Multiset.replicate 4 4 = bn3 := tsub_add_cancel_of_le h4_le_bn3
  have hbn3_rem_card : bn3_rem.card + 4 = bn3.card := by
    have := congrArg Multiset.card hbn3_rem_eq; simp at this; exact this
  have hbn3_rem_sum : bn3_rem.sum + 16 = bn3.sum := by
    have := congrArg Multiset.sum hbn3_rem_eq; simp at this; clear * - this; omega
  have hbn3_sum : bn3.sum = Eb + 3 * bn3.card := by
    have := multiset_map_sub_sum (m := bn3) (k := 3) (fun x hx => by have := hbn3_ge4 x hx; omega)
    clear * - this; omega
  have hq8 : 8 ≤ q := by clear * - hpq hcard hb_card hc_card h6b3 h8c2 hbn3_rem_card; omega
  by_cases h1a : 2 * p + 2 ≤ 5 * b3 ∧ 3 * p + 7 ≤ 5 * c2
  · exact regime1_dispatch hp7 hq8 hd hcard hbsum hcsum hb3 hc2 h6b3 hv_mem hv_odd
      (show (0 : Multiset ℕ) + Multiset.replicate 4 4 ≤ b.filter (· ≠ 3) by simpa using h4_le_bn3)
      (Multiset.zero_le _)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  · by_cases h1b : 5 * b3 < 2 * p + 2
    · let L := 2 * p + 2 - 5 * b3
      let R := if Eb + 3 * p + 3 ≤ 5 * c2 then 2 * p - 14 else min (2 * p - 14) (5 * c2 - 3 * p - 2)
      have htot : (bn3_rem.map (· + 2)).sum = bn3_rem.sum + 2 * bn3_rem.card :=
        multiset_map_add_sum bn3_rem 2
      have hLR : L ≤ R := by
        dsimp only [L, R]
        split_ifs <;>
          (clear * - hp7 hpq hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
             hb_s2 h6b3 h8c2 hbn3_rem_card h1b; omega)
      have hL_tot : L ≤ (bn3_rem.map (· + 2)).sum := by
        rw [htot]; clear * - hp7 hpq hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
          hb_s2 h6b3 h8c2 hbn3_rem_card hbn3_rem_sum hbn3_sum h1b; omega
      have hwin : L = 0 ∨ (bn3_rem.map (· + 2)).sum ≤ R ∨ b3 + 1 ≤ R - L + 1 := by
        right; right
        dsimp only [L, R]
        split_ifs <;>
          (clear * - hp7 hpq hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
             hb_s2 h6b3 h8c2 hbn3_rem_card h1b; omega)
      have hstep : ∀ x ∈ bn3_rem, x + 2 ≤ b3 + 1 := fun x hx => by
        have := hbn3_hi x (Multiset.mem_of_le (Multiset.sub_le_self bn3 _) hx); omega
      rcases multiset_sub_in_window bn3_rem (· + 2) L R (b3 + 1) hstep hLR hL_tot hwin with
        ⟨S0, hS0_le, hS0_lo, hS0_hi⟩
      rw [multiset_map_add_sum] at hS0_lo hS0_hi
      have hS0_sub : S0 + Multiset.replicate 4 4 ≤ bn3 := by
        calc S0 + Multiset.replicate 4 4 ≤ bn3_rem + Multiset.replicate 4 4 := add_le_add hS0_le le_rfl
          _ = bn3 := hbn3_rem_eq
      have hS0_ex_le : S0.sum - 3 * S0.card ≤ Eb - 4 := by
        have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 3)) hS0_le)
        have h2 := multiset_map_sub_sum (m := S0) (k := 3) (fun x hx => by
          have := hbn3_ge4 x (Multiset.mem_of_le (le_trans hS0_le (Multiset.sub_le_self bn3 _)) hx); omega)
        have h3 := multiset_map_sub_sum (m := bn3_rem) (k := 3) (fun x hx => by
          have := hbn3_ge4 x (Multiset.mem_of_le (Multiset.sub_le_self bn3 _) hx); omega)
        clear * - h1 h2 h3 hbn3_rem_card hbn3_rem_sum hbn3_sum; omega
      have hS0_ex_lt : S0.sum - 3 * S0.card + 5 * S0.card = S0.sum + 2 * S0.card := by
        have hge3 := h1_sum_ge_mul_card (fun x hx =>
          hb3 x (Multiset.mem_of_le (le_trans hS0_le (le_trans (Multiset.sub_le_self bn3 _) (Multiset.filter_le _ _))) hx))
        clear * - hge3; omega
      have hM_hi : 3 * p + (S0.sum - 3 * S0.card) + 7 ≤ 5 * c2 := by
        by_cases hEc2 : Eb + 3 * p + 3 ≤ 5 * c2
        · clear * - hEc2 hS0_ex_le hbn3_rem_card hEb_ge; omega
        · have hR_eq : R = min (2 * p - 14) (5 * c2 - 3 * p - 2) := if_neg hEc2
          rw [hR_eq] at hS0_hi
          have hS0_pos : S0.card = 0 ∨ 1 ≤ S0.card := by omega
          rcases hS0_pos with h0 | h1
          · have hS00 : S0 = 0 := Multiset.card_eq_zero.mp h0
            subst hS00; simp at hS0_lo; clear * - hS0_lo h1b; omega
          · clear * - hS0_hi hS0_ex_lt h1; omega
      exact regime1_dispatch hp7 hq8 hd hcard hbsum hcsum hb3 hc2 h6b3 hv_mem hv_odd
        hS0_sub (Multiset.zero_le _)
        (by simp; clear * - hS0_hi hp7; dsimp only [R] at hS0_hi; split_ifs at hS0_hi <;> omega)
        (by simp; clear * - hS0_lo h1b; dsimp only [L] at hS0_lo; omega)
        (by simp; clear * - hp7; omega)
        (by simp; exact hM_hi)
    · -- Case 1c: 5 * c2 < 3 * p + 7, walk Sc0 <= cn2.erase v
      have h1c : 5 * c2 < 3 * p + 7 := by omega
      let cn2_rem := cn2.erase v
      have hv_bound : (v - 2) + (cn2.card - 1) ≤ Ec := multiset_mem_bound_of_excess hcn2_ge3 hv_mem
      have hv_hi : v ≤ c2 - 5 := hcn2_hi v hv_mem
      have hv_ge3 : 3 ≤ v := hcn2_ge3 v hv_mem
      have hcn2_rem_card : cn2_rem.card + 1 = cn2.card := by
        have h1 : cn2_rem.card = cn2.card - 1 := Multiset.card_erase_of_mem hv_mem
        have h2 : 1 ≤ cn2.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hv_mem)
        clear * - h1 h2; omega
      have hcn2_rem_sum : cn2_rem.sum + v = cn2.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hv_mem)
        simp only [Multiset.sum_cons] at this
        change v + cn2_rem.sum = cn2.sum at this
        omega
      have hcn2_sum : cn2.sum = Ec + 2 * cn2.card := by
        have := multiset_map_sub_sum (m := cn2) (k := 2) (fun y hy => by have := hcn2_ge3 y hy; omega)
        clear * - this; omega
      let Ec_rem := Ec - (v - 2)
      let L := 3 * p + 7 - 5 * c2
      let R := if Ec_rem + 2 * p + 2 ≤ 5 * b3 then 3 * p - 4 else min (3 * p - 4) (5 * b3 + 3 - 2 * p)
      have htot : (cn2_rem.map (· + 3)).sum = cn2_rem.sum + 3 * cn2_rem.card :=
        multiset_map_add_sum cn2_rem 3
      have hLR : L ≤ R := by
        dsimp only [L, R]
        split_ifs <;>
          (clear * - hp7 hpq hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
             hb_s2 h6b3 h8c2 hbn3_rem_card h1c hv_bound hv_hi hv_ge3; omega)
      have hL_tot : L ≤ (cn2_rem.map (· + 3)).sum := by
        rw [htot]; clear * - hp7 hpq hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
          hb_s2 h6b3 h8c2 hbn3_rem_card h1c hv_bound hv_hi hv_ge3 hcn2_rem_card hcn2_rem_sum hcn2_sum; omega
      have hwin : L = 0 ∨ (cn2_rem.map (· + 3)).sum ≤ R ∨ c2 - 2 ≤ R - L + 1 := by
        right; right
        dsimp only [L, R]
        split_ifs <;>
          (clear * - hp7 hpq hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
             hb_s2 h6b3 h8c2 hbn3_rem_card h1c hv_bound hv_hi hv_ge3; omega)
      have hstep : ∀ y ∈ cn2_rem, y + 3 ≤ c2 - 2 := fun y hy => by
        have := hcn2_hi y (Multiset.mem_of_mem_erase hy); clear * - this h8c2; omega
      rcases multiset_sub_in_window cn2_rem (· + 3) L R (c2 - 2) hstep hLR hL_tot hwin with
        ⟨Sc0, hSc0_le, hSc0_lo, hSc0_hi⟩
      rw [multiset_map_add_sum] at hSc0_lo hSc0_hi
      have hSc0_ex_le : Sc0.sum - 2 * Sc0.card ≤ Ec_rem := by
        have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 2)) hSc0_le)
        have h2 := multiset_map_sub_sum (m := Sc0) (k := 2) (fun y hy => by
          have := hcn2_ge3 y (Multiset.mem_of_mem_erase (Multiset.mem_of_le hSc0_le hy)); omega)
        have h3 := multiset_map_sub_sum (m := cn2_rem) (k := 2) (fun y hy => by
          have := hcn2_ge3 y (Multiset.mem_of_mem_erase hy); omega)
        clear * - h1 h2 h3 hcn2_rem_card hcn2_rem_sum hcn2_sum hv_ge3 hv_bound; omega
      have hSc0_ex_lt : Sc0.sum - 2 * Sc0.card + 5 * Sc0.card = Sc0.sum + 3 * Sc0.card := by
        have hge2 := h1_sum_ge_mul_card (fun y hy =>
          hc2 y (Multiset.mem_of_le (le_trans hSc0_le (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _))) hy))
        clear * - hge2; omega
      have hN_hi : 2 * p + (Sc0.sum - 2 * Sc0.card) + 2 ≤ 5 * b3 := by
        by_cases hEb3 : Ec_rem + 2 * p + 2 ≤ 5 * b3
        · clear * - hEb3 hSc0_ex_le; omega
        · have hR_eq : R = min (3 * p - 4) (5 * b3 + 3 - 2 * p) := if_neg hEb3
          rw [hR_eq] at hSc0_hi
          have hSc0_pos : Sc0.card = 0 ∨ 1 ≤ Sc0.card := by omega
          rcases hSc0_pos with h0 | h1
          · have hSc00 : Sc0 = 0 := Multiset.card_eq_zero.mp h0
            subst hSc00; simp at hSc0_lo; clear * - hSc0_lo h1c; omega
          · clear * - hSc0_hi hSc0_ex_lt h1; omega
      exact regime1_dispatch hp7 hq8 hd hcard hbsum hcsum hb3 hc2 h6b3 hv_mem hv_odd
        (show (0 : Multiset ℕ) + Multiset.replicate 4 4 ≤ b.filter (· ≠ 3) by simpa using h4_le_bn3)
        hSc0_le
        (by simp; clear * - hp7; omega)
        (by simp; exact hN_hi)
        (by simp; clear * - hSc0_hi hp7; dsimp only [R] at hSc0_hi; split_ifs at hSc0_hi <;> omega)
        (by simp; clear * - hSc0_lo h1c; dsimp only [L] at hSc0_lo; omega)

/-- Regime 2 dispatcher: given `v = 3` and 4 reserved threes in `c`, any `(S0, Sc0)` with
    `0 ≤ N ≤ 5 * b3 - 9` and `15 ≤ M ≤ 5 * c2 - 5` closes via `WB1` or `WB2(3)`. -/
private lemma regime2_dispatch {d p q s : ℕ} {b c S0 Sc0 : Multiset ℕ}
    (hp7 : 7 ≤ p) (hq8 : 8 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hv_mem : (3 : ℕ) ∈ c.filter (· ≠ 2))
    (hS0 : S0 ≤ b.filter (· ≠ 3))
    (hSc0 : Sc0 + Multiset.replicate 4 3 ≤ (c.filter (· ≠ 2)).erase 3)
    (hN_lo : S0.sum + 2 * S0.card + 3 ≤ 2 * p + (Sc0.sum - 2 * Sc0.card))
    (hN_hi : 2 * p + (Sc0.sum - 2 * Sc0.card) + 6 ≤ 5 * b.count 3 + S0.sum + 2 * S0.card)
    (hM_lo : Sc0.sum + 3 * Sc0.card + 17 ≤ 3 * p + (S0.sum - 3 * S0.card))
    (hM_hi : 3 * p + (S0.sum - 3 * S0.card) + 3 ≤ 5 * c.count 2 + Sc0.sum + 3 * Sc0.card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hS0_sum : 3 * S0.card ≤ S0.sum := h1_sum_ge_mul_card (fun x hx =>
    hb3 x (Multiset.mem_of_le (le_trans hS0 (Multiset.filter_le _ _)) hx))
  have hSc0_e : Sc0 ≤ (c.filter (· ≠ 2)).erase 3 := le_trans (Multiset.le_add_right Sc0 _) hSc0
  have hSc0_sum : 2 * Sc0.card ≤ Sc0.sum := h1_sum_ge_mul_card (fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans hSc0_e (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _))) hy))
  let N := 2 * p + (Sc0.sum - 2 * Sc0.card) - (3 + S0.sum + 2 * S0.card)
  let M := 3 * p + (S0.sum - 3 * S0.card) - (2 + Sc0.sum + 3 * Sc0.card)
  have hNM : N + M = 5 * (p - 1 - S0.card - Sc0.card) := by
    clear * - hS0_sum hSc0_sum hN_lo hM_lo hp7; omega
  have hSc_t : ∀ t : ℕ, t ≤ 4 → Sc0 + Multiset.replicate t 3 ≤ (c.filter (· ≠ 2)).erase 3 := fun t ht =>
    le_trans (add_le_add le_rfl ((Multiset.replicate_le_replicate 3).mpr ht)) hSc0
  by_cases h19 : M = 19
  · exact wb2_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem (by decide)
      hS0 (hSc_t 2 (by omega)) ((N + 4) / 5) 1
      (by clear * - hN_hi hS0_sum hSc0_sum hN_lo h19 hNM; omega)
      (by clear * - hM_hi hS0_sum hSc0_sum h19; omega) (by omega)
      (by simp; clear * - hNM h19 hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)
      (by simp; clear * - hNM h19 hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)
  · let t := M % 5
    have ht4 : t ≤ 4 := by clear * -; omega
    have hM_ge : 6 * t ≤ M := by clear * - hM_lo h19 hS0_sum hSc0_sum; omega
    exact wb1_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem (by decide)
      hS0 (hSc_t t ht4) ((N + t) / 5) ((M - 6 * t) / 5)
      (by clear * - hN_hi ht4 hS0_sum hSc0_sum hN_lo; omega)
      (by clear * - hM_hi hM_ge hS0_sum hSc0_sum hM_lo; omega)
      (by simp; clear * - hM_lo h19 hM_ge hS0_sum hSc0_sum; omega)
      (by simp; clear * - hNM hM_ge hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)
      (by simp; clear * - hNM hM_ge hS0_sum hSc0_sum hN_lo hM_lo hp7; omega)

/-- Case 4 (Regime 2): `5 ≤ c.count 3`, `5 ≤ b.count 3`, `7 ≤ p`. -/
private lemma h1_regime2 {d p q s : ℕ} {b c : Multiset ℕ}
    (hp7 : 7 ≤ p) (hpq : p ≤ q) (hs4 : 4 ≤ s)
    (hd : p + q + s = d) (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb_s2 : s + 2 ≤ b.card) (_hbc : b.card ≤ c.card)
    (h5b3 : 5 ≤ b.count 3) (h8c2 : 8 ≤ c.count 2)
    (hc3 : 5 ≤ c.count 3)
    (hbn3_hi : ∀ x ∈ b.filter (· ≠ 3), x ≤ b.count 3 - 1)
    (hcn2_hi : ∀ y ∈ c.filter (· ≠ 2), y ≤ c.count 2 - 5) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bn3 := b.filter (· ≠ 3)
  let cn2 := c.filter (· ≠ 2)
  let b3 := b.count 3
  let c2 := c.count 2
  have hb_dec : bn3 + Multiset.replicate b3 3 = b := multiset_filter_add_replicate 3
  have hc_dec : cn2 + Multiset.replicate c2 2 = c := multiset_filter_add_replicate 2
  have hb_card : bn3.card + b3 = b.card := by
    have := congrArg Multiset.card hb_dec; simp at this; exact this
  have hc_card : cn2.card + c2 = c.card := by
    have := congrArg Multiset.card hc_dec; simp at this; exact this
  have hbn3_ge4 : ∀ x ∈ bn3, 4 ≤ x := fun x hx => by
    have h1 := hb3 x (Multiset.mem_filter.mp hx).1
    have h2 := (Multiset.mem_filter.mp hx).2; omega
  have hcn2_ge3 : ∀ y ∈ cn2, 3 ≤ y := fun y hy => by
    have h1 := hc2 y (Multiset.mem_filter.mp hy).1
    have h2 := (Multiset.mem_filter.mp hy).2; omega
  let Eb := (bn3.map (· - 3)).sum
  let Ec := (cn2.map (· - 2)).sum
  have hEb_eq : Eb + 3 * b.card = d := by
    have h1 := multiset_map_sub_sum (m := bn3) (k := 3) (fun x hx => by have := hbn3_ge4 x hx; omega)
    have h2 := congrArg Multiset.sum hb_dec; simp [hbsum] at h2; clear * - h1 h2 hb_card; omega
  have hEc_eq : Ec + 2 * c.card = d := by
    have h1 := multiset_map_sub_sum (m := cn2) (k := 2) (fun y hy => by have := hcn2_ge3 y hy; omega)
    have h2 := congrArg Multiset.sum hc_dec; simp [hcsum] at h2; clear * - h1 h2 hc_card; omega
  have hEb_ge : bn3.card ≤ Eb := by
    have := h1_sum_ge_mul_card (m := bn3.map (· - 3)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; have := hbn3_ge4 u hu; omega)
    simpa [Eb] using this
  have hEc_ge : cn2.card ≤ Ec := by
    have := h1_sum_ge_mul_card (m := cn2.map (· - 2)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; have := hcn2_ge3 u hu; omega)
    simpa [Ec] using this
  have h3_cnt : 5 ≤ cn2.count 3 := by
    rw [Multiset.count_filter_of_pos (p := (· ≠ 2)) (by decide)]; exact hc3
  have hv_mem : (3 : ℕ) ∈ cn2 := Multiset.count_pos.mp (by omega)
  have h4_le_er : Multiset.replicate 4 3 ≤ cn2.erase 3 := by
    rw [Multiset.le_count_iff_replicate_le.symm, Multiset.count_erase_self]; omega
  let cn2_rem := (cn2.erase 3) - Multiset.replicate 4 3
  have hcn2_rem_eq : cn2_rem + Multiset.replicate 4 3 = cn2.erase 3 := tsub_add_cancel_of_le h4_le_er
  have hcn2_rem_card : cn2_rem.card + 5 = cn2.card := by
    have h1 := congrArg Multiset.card hcn2_rem_eq
    have h2 : (cn2.erase 3).card = cn2.card - 1 := Multiset.card_erase_of_mem hv_mem
    have h3 : 5 ≤ cn2.card := le_trans h3_cnt (Multiset.count_le_card 3 cn2)
    simp only [Multiset.card_add, Multiset.card_replicate] at h1
    clear * - h1 h2 h3; omega
  have hcn2_rem_sum : cn2_rem.sum + 15 = cn2.sum := by
    have h1 := congrArg Multiset.sum hcn2_rem_eq
    have h2 := congrArg Multiset.sum (Multiset.cons_erase hv_mem)
    simp at h1 h2; clear * - h1 h2; omega
  have hcn2_sum : cn2.sum = Ec + 2 * cn2.card := by
    have := multiset_map_sub_sum (m := cn2) (k := 2) (fun y hy => by have := hcn2_ge3 y hy; omega)
    clear * - this; omega
  have hbn3_sum : bn3.sum = Eb + 3 * bn3.card := by
    have := multiset_map_sub_sum (m := bn3) (k := 3) (fun x hx => by have := hbn3_ge4 x hx; omega)
    clear * - this; omega
  have hq8 : 8 ≤ q := by clear * - hpq hcard hb_card hc_card h5b3 h8c2 hcn2_rem_card; omega
  by_cases h2a : 2 * p + 6 ≤ 5 * b3 ∧ 3 * p + 3 ≤ 5 * c2
  · exact regime2_dispatch hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem
      (Multiset.zero_le _)
      (show (0 : Multiset ℕ) + Multiset.replicate 4 3 ≤ (c.filter (· ≠ 2)).erase 3 by simpa using h4_le_er)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  · by_cases h2b : 5 * c2 < 3 * p + 3
    · let L := 3 * p + 3 - 5 * c2
      let R := if Ec + 2 * p + 1 ≤ 5 * b3 then 3 * p - 17 else min (3 * p - 17) (5 * b3 - 1 - 2 * p)
      have htot : (cn2_rem.map (· + 3)).sum = cn2_rem.sum + 3 * cn2_rem.card :=
        multiset_map_add_sum cn2_rem 3
      have hLR : L ≤ R := by
        dsimp only [L, R]
        split_ifs <;>
          (clear * - hp7 hpq hs4 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
             hb_s2 h5b3 h8c2 hcn2_rem_card h2b; omega)
      have hL_tot : L ≤ (cn2_rem.map (· + 3)).sum := by
        rw [htot]; clear * - hp7 hpq hs4 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
          hb_s2 h5b3 h8c2 hcn2_rem_card hcn2_rem_sum hcn2_sum h2b; omega
      have hwin : L = 0 ∨ (cn2_rem.map (· + 3)).sum ≤ R ∨ c2 - 2 ≤ R - L + 1 := by
        right; right
        dsimp only [L, R]
        split_ifs <;>
          (clear * - hp7 hpq hs4 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
             hb_s2 h5b3 h8c2 hcn2_rem_card h2b; omega)
      have hstep : ∀ y ∈ cn2_rem, y + 3 ≤ c2 - 2 := fun y hy => by
        have := hcn2_hi y (Multiset.mem_of_mem_erase (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy))
        clear * - this h8c2; omega
      rcases multiset_sub_in_window cn2_rem (· + 3) L R (c2 - 2) hstep hLR hL_tot hwin with
        ⟨Sc0, hSc0_le, hSc0_lo, hSc0_hi⟩
      rw [multiset_map_add_sum] at hSc0_lo hSc0_hi
      have hSc0_sub : Sc0 + Multiset.replicate 4 3 ≤ cn2.erase 3 := by
        calc Sc0 + Multiset.replicate 4 3 ≤ cn2_rem + Multiset.replicate 4 3 := add_le_add hSc0_le le_rfl
          _ = cn2.erase 3 := hcn2_rem_eq
      have hSc0_ex_le : Sc0.sum - 2 * Sc0.card ≤ Ec - 5 := by
        have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 2)) hSc0_le)
        have h2 := multiset_map_sub_sum (m := Sc0) (k := 2) (fun y hy => by
          have := hcn2_ge3 y (Multiset.mem_of_mem_erase (Multiset.mem_of_le (le_trans hSc0_le (Multiset.sub_le_self _ _)) hy)); omega)
        have h3 := multiset_map_sub_sum (m := cn2_rem) (k := 2) (fun y hy => by
          have := hcn2_ge3 y (Multiset.mem_of_mem_erase (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy)); omega)
        clear * - h1 h2 h3 hcn2_rem_card hcn2_rem_sum hcn2_sum; omega
      have hSc0_ex_lt : Sc0.sum - 2 * Sc0.card + 5 * Sc0.card = Sc0.sum + 3 * Sc0.card := by
        have hge2 := h1_sum_ge_mul_card (fun y hy =>
          hc2 y (Multiset.mem_of_le (le_trans hSc0_le (le_trans (Multiset.sub_le_self _ _) (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _)))) hy))
        clear * - hge2; omega
      have hN_hi : 2 * p + (Sc0.sum - 2 * Sc0.card) + 6 ≤ 5 * b3 := by
        by_cases hEb3 : Ec + 2 * p + 1 ≤ 5 * b3
        · clear * - hEb3 hSc0_ex_le hcn2_rem_card hEc_ge; omega
        · have hR_eq : R = min (3 * p - 17) (5 * b3 - 1 - 2 * p) := if_neg hEb3
          rw [hR_eq] at hSc0_hi
          have hSc0_pos : Sc0.card = 0 ∨ 1 ≤ Sc0.card := by omega
          rcases hSc0_pos with h0 | h1
          · have hSc00 : Sc0 = 0 := Multiset.card_eq_zero.mp h0
            subst hSc00; simp at hSc0_lo; clear * - hSc0_lo h2b; omega
          · clear * - hSc0_hi hSc0_ex_lt h1; omega
      exact regime2_dispatch hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem
        (Multiset.zero_le _) hSc0_sub
        (by simp; clear * - hp7; omega)
        (by simp; exact hN_hi)
        (by simp; clear * - hSc0_hi hp7; dsimp only [R] at hSc0_hi; split_ifs at hSc0_hi <;> omega)
        (by simp; clear * - hSc0_lo h2b; dsimp only [L] at hSc0_lo; omega)
    · -- Case 2c: 5 * b3 < 2 * p + 6, walk S0 <= bn3
      have h2c : 5 * b3 < 2 * p + 6 := by omega
      let L := 2 * p + 6 - 5 * b3
      let R := if Eb + 3 * p + 3 ≤ 5 * c2 then 2 * p - 3 else min (2 * p - 3) (5 * c2 + 2 - 3 * p)
      have htot : (bn3.map (· + 2)).sum = bn3.sum + 2 * bn3.card := multiset_map_add_sum bn3 2
      have hLR : L ≤ R := by
        dsimp only [L, R]
        split_ifs <;>
          (clear * - hp7 hpq hs4 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
             hb_s2 h5b3 h8c2 hcn2_rem_card h2c; omega)
      have hL_tot : L ≤ (bn3.map (· + 2)).sum := by
        rw [htot]; clear * - hp7 hpq hs4 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
          hb_s2 h5b3 h8c2 hcn2_rem_card hbn3_sum h2c; omega
      have hwin : L = 0 ∨ (bn3.map (· + 2)).sum ≤ R ∨ b3 + 1 ≤ R - L + 1 := by
        right; right
        dsimp only [L, R]
        split_ifs <;>
          (clear * - hp7 hpq hs4 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge
             hb_s2 h5b3 h8c2 hcn2_rem_card h2c; omega)
      have hstep : ∀ x ∈ bn3, x + 2 ≤ b3 + 1 := fun x hx => by have := hbn3_hi x hx; omega
      rcases multiset_sub_in_window bn3 (· + 2) L R (b3 + 1) hstep hLR hL_tot hwin with
        ⟨S0, hS0_le, hS0_lo, hS0_hi⟩
      rw [multiset_map_add_sum] at hS0_lo hS0_hi
      have hS0_ex_le : S0.sum - 3 * S0.card ≤ Eb := by
        have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 3)) hS0_le)
        have h2 := multiset_map_sub_sum (m := S0) (k := 3) (fun x hx => by
          have := hbn3_ge4 x (Multiset.mem_of_le hS0_le hx); omega)
        clear * - h1 h2; omega
      have hS0_ex_lt : S0.sum - 3 * S0.card + 5 * S0.card = S0.sum + 2 * S0.card := by
        have hge3 := h1_sum_ge_mul_card (fun x hx =>
          hb3 x (Multiset.mem_of_le (le_trans hS0_le (Multiset.filter_le _ _)) hx))
        clear * - hge3; omega
      have hM_hi : 3 * p + (S0.sum - 3 * S0.card) + 3 ≤ 5 * c2 := by
        by_cases hEc2 : Eb + 3 * p + 3 ≤ 5 * c2
        · clear * - hEc2 hS0_ex_le; omega
        · have hR_eq : R = min (2 * p - 3) (5 * c2 + 2 - 3 * p) := if_neg hEc2
          rw [hR_eq] at hS0_hi
          have hS0_pos : S0.card = 0 ∨ 1 ≤ S0.card := by omega
          rcases hS0_pos with h0 | h1
          · have hS00 : S0 = 0 := Multiset.card_eq_zero.mp h0
            subst hS00; simp at hS0_lo; clear * - hS0_lo h2c; omega
          · clear * - hS0_hi hS0_ex_lt h1; omega
      exact regime2_dispatch hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem
        hS0_le
        (show (0 : Multiset ℕ) + Multiset.replicate 4 3 ≤ (c.filter (· ≠ 2)).erase 3 by simpa using h4_le_er)
        (by simp; clear * - hS0_hi hp7; dsimp only [R] at hS0_hi; split_ifs at hS0_hi <;> omega)
        (by simp; clear * - hS0_lo h2c; dsimp only [L] at hS0_lo; omega)
        (by simp; clear * - hp7; omega)
        (by simp; exact hM_hi)

/-- Case 5 (Regime 3A): `b.count 4 ≤ 3`, `c.count 3 ≤ 4`, `25 ≤ s`, `6 ≤ b.count 3`, `7 ≤ p`. -/
private lemma h1_regime3A {d p q s v : ℕ} {b c : Multiset ℕ}
    (hp7 : 7 ≤ p) (hpq : p ≤ q) (hs25 : 25 ≤ s)
    (hd : p + q + s = d) (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb_s2 : s + 2 ≤ b.card) (_hbc : b.card ≤ c.card)
    (h6b3 : 6 ≤ b.count 3) (h8c2 : 8 ≤ c.count 2)
    (hb4_le : b.count 4 ≤ 3) (hc3_le : c.count 3 ≤ 4)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hbn3_hi : ∀ x ∈ b.filter (· ≠ 3), x ≤ b.count 3 - 1)
    (hcn2_hi : ∀ y ∈ c.filter (· ≠ 2), y ≤ c.count 2 - 5) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bn3 := b.filter (· ≠ 3)
  let cn2 := c.filter (· ≠ 2)
  let b3 := b.count 3
  let c2 := c.count 2
  have hb_dec : bn3 + Multiset.replicate b3 3 = b := multiset_filter_add_replicate 3
  have hc_dec : cn2 + Multiset.replicate c2 2 = c := multiset_filter_add_replicate 2
  have hb_card : bn3.card + b3 = b.card := by
    have := congrArg Multiset.card hb_dec; simp at this; exact this
  have hc_card : cn2.card + c2 = c.card := by
    have := congrArg Multiset.card hc_dec; simp at this; exact this
  have hbn3_ge4 : ∀ x ∈ bn3, 4 ≤ x := fun x hx => by
    have h1 := hb3 x (Multiset.mem_filter.mp hx).1
    have h2 := (Multiset.mem_filter.mp hx).2; omega
  have hcn2_ge3 : ∀ y ∈ cn2, 3 ≤ y := fun y hy => by
    have h1 := hc2 y (Multiset.mem_filter.mp hy).1
    have h2 := (Multiset.mem_filter.mp hy).2; omega
  let Eb := (bn3.map (· - 3)).sum
  let Ec := (cn2.map (· - 2)).sum
  have hEb_eq : Eb + 3 * b.card = d := by
    have h1 := multiset_map_sub_sum (m := bn3) (k := 3) (fun x hx => by have := hbn3_ge4 x hx; omega)
    have h2 := congrArg Multiset.sum hb_dec; simp [hbsum] at h2; clear * - h1 h2 hb_card; omega
  have hEc_eq : Ec + 2 * c.card = d := by
    have h1 := multiset_map_sub_sum (m := cn2) (k := 2) (fun y hy => by have := hcn2_ge3 y hy; omega)
    have h2 := congrArg Multiset.sum hc_dec; simp [hcsum] at h2; clear * - h1 h2 hc_card; omega
  have hEb_lb : 2 * bn3.card ≤ Eb + 3 := by
    have h1 := multiset_excess_lower_bound (m := bn3) (k := 3) hbn3_ge4
    rw [show (3 + 1 : ℕ) = 4 from rfl] at h1
    have h2 : bn3.count 4 = b.count 4 := Multiset.count_filter_of_pos (p := (· ≠ 3)) (by decide)
    clear * - h1 h2 hb4_le; omega
  have hEc_lb : 2 * cn2.card ≤ Ec + 4 := by
    have h1 := multiset_excess_lower_bound (m := cn2) (k := 2) hcn2_ge3
    rw [show (2 + 1 : ℕ) = 3 from rfl] at h1
    have h2 : cn2.count 3 = c.count 3 := Multiset.count_filter_of_pos (p := (· ≠ 2)) (by decide)
    clear * - h1 h2 hc3_le; omega
  have hbn3_sum : bn3.sum = Eb + 3 * bn3.card := by
    have := multiset_map_sub_sum (m := bn3) (k := 3) (fun x hx => by have := hbn3_ge4 x hx; omega)
    clear * - this; omega
  have hcn2_sum : cn2.sum = Ec + 2 * cn2.card := by
    have := multiset_map_sub_sum (m := cn2) (k := 2) (fun y hy => by have := hcn2_ge3 y hy; omega)
    clear * - this; omega
  have hq15 : 15 ≤ q := by
    clear * - hp7 hpq hs25 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_lb hEc_lb hb_s2; omega
  by_cases ha : 2 * p + 29 ≤ 5 * b3 ∧ 3 * p + 41 ≤ 5 * c2
  · exact modeA_dispatch hp7 hq15 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
      (Multiset.zero_le _) (Multiset.zero_le _)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  · by_cases hb_tight : 5 * b3 < 2 * p + 29
    · have hEb_safe : Eb + 3 * p + 41 ≤ 5 * c2 := by
        clear * - hp7 hpq hs25 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_lb hEc_lb
          hb_s2 h6b3 h8c2 hb_tight; omega
      let L := 2 * p + 29 - 5 * b3
      let R := 2 * p - 11
      have htot : (bn3.map (· + 2)).sum = bn3.sum + 2 * bn3.card := multiset_map_add_sum bn3 2
      have hstep : ∀ x ∈ bn3, x + 2 ≤ b3 + 1 := fun x hx => by have := hbn3_hi x hx; omega
      have hLR_b : L ≤ R := by
        clear * - hp7 hpq hs25 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_lb hEc_lb
          hb_s2 h6b3 h8c2 hb_tight; omega
      have hLtot_b : L ≤ (bn3.map (· + 2)).sum := by
        rw [htot]; clear * - hp7 hpq hs25 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_lb hEc_lb
          hb_s2 h6b3 h8c2 hbn3_sum hb_tight; omega
      have hwin_b : L = 0 ∨ (bn3.map (· + 2)).sum ≤ R ∨ b3 + 1 ≤ R - L + 1 := by
        right; right
        clear * - hp7 hpq hs25 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_lb hEc_lb
          hb_s2 h6b3 h8c2 hb_tight; omega
      rcases multiset_sub_in_window bn3 (· + 2) L R (b3 + 1) hstep hLR_b hLtot_b hwin_b with
        ⟨S, hS_le, hS_lo, hS_hi⟩
      rw [multiset_map_add_sum] at hS_lo hS_hi
      have hS_ex_le : S.sum - 3 * S.card ≤ Eb := by
        have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 3)) hS_le)
        have h2 := multiset_map_sub_sum (m := S) (k := 3) (fun x hx => by
          have := hbn3_ge4 x (Multiset.mem_of_le hS_le hx); omega)
        clear * - h1 h2; omega
      exact modeA_dispatch hp7 hq15 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
        hS_le (Multiset.zero_le _)
        (by simp; clear * - hS_hi hp7; omega)
        (by simp; clear * - hS_lo hb_tight; omega)
        (by simp; clear * - hp7; omega)
        (by simp; clear * - hEb_safe hS_ex_le; omega)
    · have hc_tight : 5 * c2 < 3 * p + 41 := by omega
      have hEc_safe : Ec + 2 * p + 29 ≤ 5 * b3 := by
        clear * - hp7 hpq hs25 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_lb hEc_lb
          hb_s2 h6b3 h8c2 hc_tight; omega
      let cn2_rem := cn2.erase v
      have hv_bound : (v - 2) + (cn2.card - 1) ≤ Ec := multiset_mem_bound_of_excess hcn2_ge3 hv_mem
      have hv_hi : v ≤ c2 - 5 := hcn2_hi v hv_mem
      have hv_ge3 : 3 ≤ v := hcn2_ge3 v hv_mem
      have hcn2_rem_card : cn2_rem.card + 1 = cn2.card := by
        have h1 : cn2_rem.card = cn2.card - 1 := Multiset.card_erase_of_mem hv_mem
        have h2 : 1 ≤ cn2.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hv_mem)
        clear * - h1 h2; omega
      have hcn2_rem_sum : cn2_rem.sum + v = cn2.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hv_mem)
        simp only [Multiset.sum_cons] at this
        change v + cn2_rem.sum = cn2.sum at this
        omega
      let L := 3 * p + 41 - 5 * c2
      let R := 3 * p - 14
      have htot : (cn2_rem.map (· + 3)).sum = cn2_rem.sum + 3 * cn2_rem.card :=
        multiset_map_add_sum cn2_rem 3
      have hstep : ∀ y ∈ cn2_rem, y + 3 ≤ c2 - 2 := fun y hy => by
        have := hcn2_hi y (Multiset.mem_of_mem_erase hy); clear * - this h8c2; omega
      have hLR_c : L ≤ R := by
        clear * - hp7 hpq hs25 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_lb hEc_lb
          hb_s2 h6b3 h8c2 hc_tight; omega
      have hLtot_c : L ≤ (cn2_rem.map (· + 3)).sum := by
        rw [htot]; clear * - hp7 hpq hs25 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_lb hEc_lb
          hb_s2 h6b3 h8c2 hcn2_rem_card hcn2_rem_sum hcn2_sum hv_bound hv_hi hv_ge3 hc_tight; omega
      have hwin_c : L = 0 ∨ (cn2_rem.map (· + 3)).sum ≤ R ∨ c2 - 2 ≤ R - L + 1 := by
        right; right
        clear * - hp7 hpq hs25 hd hcard hb_card hc_card hEb_eq hEc_eq hEb_lb hEc_lb
          hb_s2 h6b3 h8c2 hc_tight; omega
      rcases multiset_sub_in_window cn2_rem (· + 3) L R (c2 - 2) hstep hLR_c hLtot_c hwin_c with
        ⟨Sc, hSc_le, hSc_lo, hSc_hi⟩
      rw [multiset_map_add_sum] at hSc_lo hSc_hi
      have hSc_ex_le : Sc.sum - 2 * Sc.card ≤ Ec := by
        have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 2))
          (le_trans hSc_le (Multiset.erase_le v cn2)))
        have h2 := multiset_map_sub_sum (m := Sc) (k := 2) (fun y hy => by
          have := hcn2_ge3 y (Multiset.mem_of_mem_erase (Multiset.mem_of_le hSc_le hy)); omega)
        clear * - h1 h2; omega
      exact modeA_dispatch hp7 hq15 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
        (Multiset.zero_le _) hSc_le
        (by simp; clear * - hp7; omega)
        (by simp; clear * - hEc_safe hSc_ex_le; omega)
        (by simp; clear * - hSc_hi hp7; omega)
        (by simp; clear * - hSc_lo hc_tight; omega)

/-! ### Section 3B: Kernel-verified finite closure for Regime 3B (`s ≤ 24`) -/

private def withNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

private lemma withNat_eq (n : ℕ) (f : ℕ → Bool) : withNat n f = f n := by
  cases n <;> rfl

private def minB (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

private def maxB (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

private lemma minB_eq (a b : ℕ) : minB a b = min a b := by
  unfold minB
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, cond_true, min_eq_left h]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · rw [Nat.ble_eq] at hb; omega
    rw [hf, cond_false, min_eq_right (by omega)]

private lemma maxB_eq (a b : ℕ) : maxB a b = max a b := by
  unfold maxB
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, cond_true, max_eq_right h]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · rw [Nat.ble_eq] at hb; omega
    rw [hf, cond_false, max_eq_left (by omega)]

private lemma cond_ble_eq_ite {α : Type*} (a b : ℕ) (x y : α) :
    cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, cond_true, if_pos h]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · rw [Nat.ble_eq] at hb; omega
    rw [hf, cond_false, if_neg h]

private lemma cond_beq_eq_ite {α : Type*} (a b : ℕ) (x y : α) :
    cond (Nat.beq a b) x y = if a = b then x else y := by
  by_cases h : a = b
  · rw [Nat.beq_eq.mpr h, cond_true, if_pos h]
  · have hf : Nat.beq a b = false := by cases hb : Nat.beq a b <;> simp_all [Nat.beq_eq]
    rw [hf, cond_false, if_neg h]

private def r3b_wb1_b (p b3 c2 EbS EcSc nS nSc : ℕ) : Bool :=
  withNat (2 * p + EcSc) fun num3 =>
  withNat (3 + EbS) fun sub3 =>
    Nat.ble (sub3 + 5 * nS) num3 &&
    withNat (num3 - sub3) fun d3 =>
      Nat.beq (d3 % 5) 0 &&
      Nat.ble (d3 / 5 - nS + 1) b3 &&
      withNat (3 * p + EbS) fun num2 =>
      withNat (2 + EcSc) fun sub2 =>
        Nat.ble (sub2 + 5 * nSc) num2 &&
        withNat ((num2 - sub2) / 5 - nSc) fun k2 =>
          Nat.ble (k2 + 1) c2 &&
          Nat.ble 1 (nSc + k2)

private def r3b_wb2_b (p b3 c2 v EbS EcSc nS nSc : ℕ) : Bool :=
  withNat (2 * p + v + EcSc) fun num3 =>
  withNat (4 + EbS) fun sub3 =>
    Nat.ble (sub3 + 5 * nS) num3 &&
    withNat (num3 - sub3) fun d3 =>
      Nat.beq (d3 % 5) 0 &&
      Nat.ble (d3 / 5 - nS + 1) b3 &&
      withNat (3 * p + EbS) fun num2 =>
      withNat (1 + v + EcSc) fun sub2 =>
        Nat.ble (sub2 + 5 * nSc + 5) num2 &&
        Nat.ble ((num2 - sub2) / 5 - nSc) c2

private def r3b_ww_b (r p q b3 c2 EbS EcSc nS nSc : ℕ) : Bool :=
  Nat.ble (4 * r + 3) q &&
  Nat.ble (3 + r) p &&
  withNat (2 * p + EcSc) fun num3 =>
  withNat (5 + 2 * r + EbS) fun sub3 =>
    Nat.ble (sub3 + 5 * nS) num3 &&
    withNat (num3 - sub3) fun d3 =>
      Nat.beq (d3 % 5) 0 &&
      Nat.ble (2 * r + 2 + (d3 / 5 - nS)) b3 &&
      withNat (3 * p + EbS) fun num2 =>
      withNat (5 + 3 * r + EcSc) fun sub2 =>
        Nat.ble (sub2 + 5 * nSc) num2 &&
        withNat ((num2 - sub2) / 5 - nSc) fun k2 =>
          Nat.ble (2 + 3 * r + k2) c2 &&
          Nat.ble 1 (nSc + k2)

private def r3b_any_base (p q b3 c2 EbS EcSc nS nSc : ℕ) : Bool :=
  match (2 * p + EcSc - (3 + EbS)) % 5 with
  | 0 => r3b_wb1_b p b3 c2 EbS EcSc nS nSc
  | 1 => r3b_ww_b 2 p q b3 c2 EbS EcSc nS nSc
  | 2 => r3b_ww_b 0 p q b3 c2 EbS EcSc nS nSc
  | 3 => r3b_ww_b 3 p q b3 c2 EbS EcSc nS nSc
  | _ => r3b_ww_b 1 p q b3 c2 EbS EcSc nS nSc

private def r3b_any_with_v (p q b3 c2 v EbS EcSc nS nSc : ℕ) : Bool :=
  r3b_any_base p q b3 c2 EbS EcSc nS nSc ||
  r3b_wb2_b p b3 c2 v EbS EcSc nS nSc

private def r3b_walk_b_A (p q b3 bn3_c Eb c2 : ℕ) : Bool :=
  Nat.ble 15 q && Nat.ble 11 (2 * p) && Nat.ble (3 * p + 41) (5 * c2) &&
  withNat (2 * p + 29 - 5 * b3) fun L =>
  withNat (Eb + 5 * bn3_c) fun tot =>
    Nat.ble L tot &&
    withNat (cond (Nat.ble (Eb + 3 * p + 41) (5 * c2)) (2 * p - 11) (minB (2 * p - 11) (5 * c2 - 3 * p - 36))) fun R =>
      Nat.ble L R &&
      (Nat.beq L 0 || Nat.ble tot R || Nat.ble (b3 + 1) (R - L + 1))

private def r3b_walk_b_B (p q b3 bn3_c Eb c2 v : ℕ) : Bool :=
  Nat.beq v 3 && Nat.ble 11 q && Nat.ble 9 (2 * p) && Nat.ble (3 * p + 29) (5 * c2) &&
  withNat (2 * p + 21 - 5 * b3) fun L =>
  withNat (Eb + 5 * bn3_c) fun tot =>
    Nat.ble L tot &&
    withNat (cond (Nat.ble (Eb + 3 * p + 29) (5 * c2)) (2 * p - 9) (minB (2 * p - 9) (5 * c2 - 3 * p - 24))) fun R =>
      Nat.ble L R &&
      (Nat.beq L 0 || Nat.ble tot R || Nat.ble (b3 + 1) (R - L + 1))

private def r3b_walk_c_A (p q b3 c2 cn2_c Ec v : ℕ) : Bool :=
  Nat.ble 15 q && Nat.ble 2 cn2_c && Nat.ble 14 (3 * p) && Nat.ble v (Ec + 2) &&
  Nat.ble (2 * p + 29) (5 * b3) &&
  withNat (3 * p + 41 - 5 * c2) fun L =>
  withNat (Ec + 2 - v + 5 * (cn2_c - 1)) fun tot =>
    Nat.ble L tot &&
    withNat (cond (Nat.ble (Ec + 2 * p + 29) (5 * b3)) (3 * p - 14) (minB (3 * p - 14) (5 * b3 - 2 * p - 24))) fun R =>
      Nat.ble L R &&
      (Nat.beq L 0 || Nat.ble tot R || Nat.ble (c2 - 2) (R - L + 1))

private def r3b_walk_c_B (p q b3 c2 cn2_c Ec v : ℕ) : Bool :=
  Nat.beq v 3 && Nat.ble 11 q && Nat.ble 2 cn2_c && Nat.ble 11 (3 * p) && Nat.ble v (Ec + 2) &&
  Nat.ble (2 * p + 21) (5 * b3) &&
  withNat (3 * p + 29 - 5 * c2) fun L =>
  withNat (Ec + 2 - v + 5 * (cn2_c - 1)) fun tot =>
    Nat.ble L tot &&
    withNat (cond (Nat.ble (Ec + 2 * p + 21) (5 * b3)) (3 * p - 11) (minB (3 * p - 11) (5 * b3 - 2 * p - 16))) fun R =>
      Nat.ble L R &&
      (Nat.beq L 0 || Nat.ble tot R || Nat.ble (c2 - 2) (R - L + 1))

private def r3b_witness_ok (p q b3 bn3_c Eb c2 cn2_c Ec x v y : ℕ) : Bool :=
  r3b_any_with_v p q b3 c2 v 0 0 0 0 ||
  r3b_walk_b_A p q b3 bn3_c Eb c2 ||
  r3b_walk_b_B p q b3 bn3_c Eb c2 v ||
  r3b_walk_c_A p q b3 c2 cn2_c Ec v ||
  r3b_walk_c_B p q b3 c2 cn2_c Ec v ||
  r3b_any_with_v p q b3 c2 v (x - 3) 0 1 0 ||
  (Nat.ble 2 cn2_c &&
    (r3b_any_with_v p q b3 c2 v 0 (y - 2) 0 1 ||
     r3b_any_with_v p q b3 c2 v (x - 3) (y - 2) 1 1))

private def natAllFrom (lo : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => Nat.ble 1 lo || f 0
  | k + 1 => Nat.ble (k + 2) lo || (f (Nat.succ k) && natAllFrom lo f k)

private def natAll (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  withNat lo fun lo' => natAllFrom lo' f hi

private lemma natAllFrom_spec (lo : ℕ) (f : ℕ → Bool) (hi : ℕ)
    (h : natAllFrom lo f hi = true) : ∀ n, lo ≤ n → n ≤ hi → f n = true := by
  induction hi with
  | zero =>
    intro n hlo hhi
    have hn : n = 0 := by omega
    subst hn
    unfold natAllFrom at h
    rcases (Bool.or_eq_true _ _).mp h with hbad | hok
    · rw [Nat.ble_eq] at hbad; omega
    · exact hok
  | succ k ih =>
    intro n hlo hhi
    unfold natAllFrom at h
    rcases (Bool.or_eq_true _ _).mp h with hbad | hrest
    · rw [Nat.ble_eq] at hbad; omega
    · rcases (Bool.and_eq_true _ _).mp hrest with ⟨hfk, hrec⟩
      by_cases hnk : n = k + 1
      · rw [hnk]; exact hfk
      · exact ih hrec n hlo (by omega)

private lemma natAll_spec (lo hi : ℕ) (f : ℕ → Bool) (h : natAll lo hi f = true) :
    ∀ n, lo ≤ n → n ≤ hi → f n = true := by
  unfold natAll at h
  rw [withNat_eq] at h
  exact natAllFrom_spec lo f hi h

private def r3b_check_inner (p q b3 bn3_c Eb c2 cn2_c Ec : ℕ) : Bool :=
  r3b_any_base p q b3 c2 0 0 0 0 || r3b_walk_b_A p q b3 bn3_c Eb c2 ||
  (withNat (cond (Nat.beq cn2_c 1) (Ec + 2) 3) fun v_lo =>
   withNat (cond (Nat.beq cn2_c 1) (Ec + 2) (minB (c2 - 5) (Ec + 3 - cn2_c))) fun v_hi =>
   withNat (cond (Nat.beq bn3_c 1) (Eb + 3) 4) fun x_lo =>
   withNat (cond (Nat.beq bn3_c 1) (Eb + 3) (minB (b3 - 1) (Eb + 4 - bn3_c))) fun x_hi =>
   natAll ((v_lo - 1) / 2) ((v_hi - 1) / 2) fun vk =>
     withNat (2 * vk + 1) fun v =>
     Nat.ble (c2 - 5 + 1) v || Nat.ble (Ec + 3 + 1) (v + cn2_c) ||
     r3b_any_with_v p q b3 c2 v 0 0 0 0 ||
     r3b_walk_b_B p q b3 bn3_c Eb c2 v ||
     r3b_walk_c_A p q b3 c2 cn2_c Ec v ||
     r3b_walk_c_B p q b3 c2 cn2_c Ec v ||
     natAll x_lo x_hi fun x =>
       let x_ok :=
         cond (Nat.beq bn3_c 1)
           (Nat.ble 4 x && Nat.ble x (b3 - 1) && Nat.beq x (Eb + 3))
           (cond (Nat.beq x 4)
             (Nat.ble (2 * (bn3_c - 1)) (Eb + 1) && Nat.ble x (b3 - 1))
             (Nat.ble 5 x && Nat.ble x (b3 - 1) && Nat.ble (2 * (bn3_c - 1) + (x - 3)) (Eb + 3)))
       !x_ok ||
       r3b_any_with_v p q b3 c2 v (x - 3) 0 1 0 ||
       (!(Nat.beq cn2_c 1) &&
         withNat (cond (Nat.beq cn2_c 2) (Ec + 4 - v) 3) fun y_lo =>
         withNat (cond (Nat.beq cn2_c 2) (Ec + 4 - v) (minB (c2 - 5) (Ec + 6 - v - cn2_c))) fun y_hi =>
         natAll y_lo y_hi fun y =>
           Nat.ble (c2 - 5 + 1) y || Nat.ble (y + 1) 3 || Nat.ble (Ec + 6 + 1) (v + y + cn2_c) ||
           r3b_witness_ok p q b3 bn3_c Eb c2 cn2_c Ec x v y))

private def r3b_check_all : Bool :=
  natAll 4 24 fun s =>
    natAll (s + 2) (2 * s - 2) fun B =>
      natAll 1 (2 * s - B - 1) fun Eb =>
        withNat (2 * s - B - Eb) fun Ec =>
        withNat (3 * B + Eb) fun d =>
          !(Nat.beq ((d - Ec) % 2) 0) ||
          withNat ((d - Ec) / 2) fun C =>
            Nat.ble (C + 1) B ||
            withNat (B + C) fun pq =>
            withNat (pq / 2) fun p_hi =>
            withNat (maxB 6 (maxB (B - Eb) (B - (Eb + 3) / 2))) fun b3_lo =>
            withNat (maxB 8 (maxB (C - Ec) (C - (Ec + 4) / 2))) fun c2_lo =>
              natAll b3_lo (B - 1) fun b3 =>
                withNat (B - b3) fun bn3_c =>
                  Nat.ble (bn3_c * (b3 - 4) + 1) Eb ||
                  withNat (cond (Nat.ble (2 * p_hi + 29) (5 * b3) && Nat.ble 15 (pq - p_hi))
                    (minB (C - 1) ((3 * p_hi + 40) / 5)) (C - 1)) fun c2_hi =>
                  natAll c2_lo c2_hi fun c2 =>
                    withNat (C - c2) fun cn2_c =>
                      Nat.ble (cn2_c * (c2 - 7) + 1) Ec ||
                      (Nat.beq cn2_c 1 && Nat.beq (Ec % 2) 0) ||
                      withNat ((5 * b3 - 29) / 2) fun p_b0 =>
                      withNat ((5 * c2 - 41) / 3) fun p_c0 =>
                      withNat (pq - 15) fun p_q0 =>
                      withNat (cond (Nat.ble 10 b3)
                        (minB ((5 * c2 - Eb - 41) / 3) ((5 * B + Eb - 29) / 2)) p_b0) fun p_b =>
                      withNat (minB (c2 - 5) (Ec + 3 - cn2_c)) fun v_max =>
                      withNat (cond (Nat.ble 13 c2 && Nat.ble 2 cn2_c)
                        (minB ((5 * b3 - Ec - 29) / 2)
                          ((5 * c2 + Ec + 2 + 5 * (cn2_c - 1) - 41 - v_max) / 3)) p_c0) fun p_c =>
                      withNat (maxB 7 (minB (maxB p_b0 p_b) (minB (maxB p_c0 p_c) p_q0) + 1)) fun p_lo =>
                        Nat.ble (p_hi + 1) p_lo ||
                        natAll p_lo p_hi fun p =>
                          withNat (pq - p) fun q =>
                            r3b_check_inner p q b3 bn3_c Eb c2 cn2_c Ec

private theorem r3b_check_all_true : r3b_check_all = true := by decide +kernel

private lemma r3b_dispatch_pair {d p q s v : ℕ} {b c S Sc : Multiset ℕ}
    (hp7 : 7 ≤ p) (hq8 : 8 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hS : S ≤ b.filter (· ≠ 3)) (hSc : Sc ≤ (c.filter (· ≠ 2)).erase v)
    (h_ok : r3b_any_with_v p q (b.count 3) (c.count 2) v
      (S.sum - 3 * S.card) (Sc.sum - 2 * Sc.card) S.card Sc.card = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hS_sum : 3 * S.card ≤ S.sum := h1_sum_ge_mul_card (fun x hx =>
    hb3 x (Multiset.mem_of_le (le_trans hS (Multiset.filter_le _ _)) hx))
  have hSc_sum : 2 * Sc.card ≤ Sc.sum := h1_sum_ge_mul_card (fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans hSc (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _))) hy))
  have hSc_f : Sc ≤ c.filter (· ≠ 2) := le_trans hSc (Multiset.erase_le _ _)
  have hv_ge3 : 3 ≤ v := by
    have h1 := hc2 v (Multiset.mem_filter.mp hv_mem).1
    have h2 := (Multiset.mem_filter.mp hv_mem).2; omega
  unfold r3b_any_with_v at h_ok
  rcases (Bool.or_eq_true _ _).mp h_ok with hbase | h6
  · unfold r3b_any_base at hbase
    split at hbase
    · unfold r3b_wb1_b at hbase
      simp only [withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] at hbase
      rcases hbase with ⟨h1a, h1b, h1d, h1c, h1e, h1f⟩
      let k3 := (2 * p + (Sc.sum - 2 * Sc.card) - (3 + (S.sum - 3 * S.card))) / 5 - S.card
      let k2 := (3 * p + (S.sum - 3 * S.card) - (2 + (Sc.sum - 2 * Sc.card))) / 5 - Sc.card
      exact wb1_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd hS hSc
        k3 k2 h1d h1e h1f
        (by clear * - h1a h1b h1c hS_sum hSc_sum hp7; omega)
        (by clear * - h1a h1b h1c hS_sum hSc_sum hp7; omega)
    · unfold r3b_ww_b at hbase
      simp only [withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] at hbase
      rcases hbase with ⟨ha, hb_, hc_, hd_, hf, he, hg, hh⟩
      let k3 := (2 * p + (Sc.sum - 2 * Sc.card) - (5 + 2 * 2 + (S.sum - 3 * S.card))) / 5 - S.card
      let k2 := (3 * p + (S.sum - 3 * S.card) - (5 + 3 * 2 + (Sc.sum - 2 * Sc.card))) / 5 - Sc.card
      exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 2 k3 k2
        (by omega) ha hf hg hh
        (by clear * - hc_ hd_ he hS_sum hSc_sum hp7; omega)
        (by clear * - hc_ hd_ he hS_sum hSc_sum hp7; omega)
    · unfold r3b_ww_b at hbase
      simp only [withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] at hbase
      rcases hbase with ⟨ha, hb_, hc_, hd_, hf, he, hg, hh⟩
      let k3 := (2 * p + (Sc.sum - 2 * Sc.card) - (5 + 2 * 0 + (S.sum - 3 * S.card))) / 5 - S.card
      let k2 := (3 * p + (S.sum - 3 * S.card) - (5 + 3 * 0 + (Sc.sum - 2 * Sc.card))) / 5 - Sc.card
      exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 0 k3 k2
        (by omega) ha hf hg hh
        (by clear * - hc_ hd_ he hS_sum hSc_sum hp7; omega)
        (by clear * - hc_ hd_ he hS_sum hSc_sum hp7; omega)
    · unfold r3b_ww_b at hbase
      simp only [withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] at hbase
      rcases hbase with ⟨ha, hb_, hc_, hd_, hf, he, hg, hh⟩
      let k3 := (2 * p + (Sc.sum - 2 * Sc.card) - (5 + 2 * 3 + (S.sum - 3 * S.card))) / 5 - S.card
      let k2 := (3 * p + (S.sum - 3 * S.card) - (5 + 3 * 3 + (Sc.sum - 2 * Sc.card))) / 5 - Sc.card
      exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 3 k3 k2
        (by omega) ha hf hg hh
        (by clear * - hc_ hd_ he hS_sum hSc_sum hp7; omega)
        (by clear * - hc_ hd_ he hS_sum hSc_sum hp7; omega)
    · unfold r3b_ww_b at hbase
      simp only [withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] at hbase
      rcases hbase with ⟨ha, hb_, hc_, hd_, hf, he, hg, hh⟩
      let k3 := (2 * p + (Sc.sum - 2 * Sc.card) - (5 + 2 * 1 + (S.sum - 3 * S.card))) / 5 - S.card
      let k2 := (3 * p + (S.sum - 3 * S.card) - (5 + 3 * 1 + (Sc.sum - 2 * Sc.card))) / 5 - Sc.card
      exact ww_of_params hd hcard hbsum hcsum hb3 hc2 hS hSc_f 1 k3 k2
        (by omega) ha hf hg hh
        (by clear * - hc_ hd_ he hS_sum hSc_sum hp7; omega)
        (by clear * - hc_ hd_ he hS_sum hSc_sum hp7; omega)
  · unfold r3b_wb2_b at h6
    simp only [withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] at h6
    rcases h6 with ⟨ha, hb_, hd_, hc_, he⟩
    let k3 := (2 * p + v + (Sc.sum - 2 * Sc.card) - (4 + (S.sum - 3 * S.card))) / 5 - S.card
    let k2 := (3 * p + (S.sum - 3 * S.card) - (1 + v + (Sc.sum - 2 * Sc.card))) / 5 - Sc.card
    exact wb2_of_params (by omega) (by omega) hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd hS hSc
      k3 k2 hd_ he (by clear * - hc_; omega)
      (by clear * - ha hb_ hc_ hS_sum hSc_sum hv_ge3 hp7; omega)
      (by clear * - ha hb_ hc_ hS_sum hSc_sum hv_ge3 hp7; omega)

private lemma r3b_dispatch_walk_b {d p q s v : ℕ} {b c : Multiset ℕ}
    (hp7 : 7 ≤ p) (hd : p + q + s = d) (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y) (h6b3 : 6 ≤ b.count 3)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hbn3_hi : ∀ x ∈ b.filter (· ≠ 3), x ≤ b.count 3 - 1)
    (hw : r3b_walk_b_A p q (b.count 3) (b.filter (· ≠ 3)).card ((b.filter (· ≠ 3)).map (· - 3)).sum (c.count 2) = true ∨
      r3b_walk_b_B p q (b.count 3) (b.filter (· ≠ 3)).card ((b.filter (· ≠ 3)).map (· - 3)).sum (c.count 2) v = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bn3 := b.filter (· ≠ 3)
  let b3 := b.count 3
  let c2 := c.count 2
  let Eb := (bn3.map (· - 3)).sum
  have hbn3_ge4 : ∀ x ∈ bn3, 4 ≤ x := fun x hx => by
    have h1 := hb3 x (Multiset.mem_filter.mp hx).1
    have h2 := (Multiset.mem_filter.mp hx).2; omega
  have hbn3_sum : bn3.sum = Eb + 3 * bn3.card := by
    have := multiset_map_sub_sum (m := bn3) (k := 3) (fun u hu => by have := hbn3_ge4 u hu; omega)
    clear * - this; omega
  have htot : (bn3.map (· + 2)).sum = Eb + 5 * bn3.card := by
    rw [multiset_map_add_sum, hbn3_sum]; omega
  have hstep : ∀ u ∈ bn3, u + 2 ≤ b3 + 1 := fun u hu => by have := hbn3_hi u hu; clear * - this h6b3; omega
  rcases hw with hA | hB
  · unfold r3b_walk_b_A at hA
    simp only [withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
      minB_eq, cond_ble_eq_ite, and_assoc, or_assoc] at hA
    rcases hA with ⟨hq15, hp11, hc2_lo, hLtot, hLR, hwin⟩
    let L := 2 * p + 29 - 5 * b3
    let R := if Eb + 3 * p + 41 ≤ 5 * c2 then 2 * p - 11 else min (2 * p - 11) (5 * c2 - 3 * p - 36)
    rcases multiset_sub_in_window bn3 (· + 2) L R (b3 + 1) hstep hLR (by rw [htot]; exact hLtot)
        (by rw [htot]; exact hwin) with ⟨S, hS_le, hS_lo, hS_hi⟩
    rw [multiset_map_add_sum] at hS_lo hS_hi
    have hS_ex_le : S.sum - 3 * S.card ≤ Eb := by
      have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 3)) hS_le)
      have h2 := multiset_map_sub_sum (m := S) (k := 3) (fun u hu => by
        have := hbn3_ge4 u (Multiset.mem_of_le hS_le hu); omega)
      clear * - h1 h2; omega
    have hS_ex_lt : S.sum - 3 * S.card + 5 * S.card = S.sum + 2 * S.card := by
      have hge3 := h1_sum_ge_mul_card (fun u hu =>
        hb3 u (Multiset.mem_of_le (le_trans hS_le (Multiset.filter_le _ _)) hu))
      clear * - hge3; omega
    have hM_hi : 3 * p + (S.sum - 3 * S.card) + 41 ≤ 5 * c2 := by
      by_cases hsafe : Eb + 3 * p + 41 ≤ 5 * c2
      · clear * - hsafe hS_ex_le; omega
      · have hR_eq : R = min (2 * p - 11) (5 * c2 - 3 * p - 36) := by simp [R, hsafe]
        rw [hR_eq] at hS_hi
        by_cases hS0 : S.card = 0
        · have hS_0 : S = 0 := Multiset.card_eq_zero.mp hS0
          subst hS_0; simp; exact hc2_lo
        · clear * - hS_hi hS_ex_lt hS0 hc2_lo; omega
    exact modeA_dispatch hp7 hq15 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
      hS_le (Multiset.zero_le _)
      (by simp; clear * - hS_hi hp11; dsimp only [R] at hS_hi; split_ifs at hS_hi <;> omega)
      (by simp; clear * - hS_lo; omega)
      (by simp; clear * - hp7; omega)
      (by simp; exact hM_hi)
  · unfold r3b_walk_b_B at hB
    simp only [withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
      minB_eq, cond_ble_eq_ite, and_assoc, or_assoc] at hB
    rcases hB with ⟨hv3_eq, hq11, hp9, hc2_lo, hLtot, hLR, hwin⟩
    subst hv3_eq
    let L := 2 * p + 21 - 5 * b3
    let R := if Eb + 3 * p + 29 ≤ 5 * c2 then 2 * p - 9 else min (2 * p - 9) (5 * c2 - 3 * p - 24)
    rcases multiset_sub_in_window bn3 (· + 2) L R (b3 + 1) hstep hLR (by rw [htot]; exact hLtot)
        (by rw [htot]; exact hwin) with ⟨S, hS_le, hS_lo, hS_hi⟩
    rw [multiset_map_add_sum] at hS_lo hS_hi
    have hS_ex_le : S.sum - 3 * S.card ≤ Eb := by
      have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 3)) hS_le)
      have h2 := multiset_map_sub_sum (m := S) (k := 3) (fun u hu => by
        have := hbn3_ge4 u (Multiset.mem_of_le hS_le hu); omega)
      clear * - h1 h2; omega
    have hS_ex_lt : S.sum - 3 * S.card + 5 * S.card = S.sum + 2 * S.card := by
      have hge3 := h1_sum_ge_mul_card (fun u hu =>
        hb3 u (Multiset.mem_of_le (le_trans hS_le (Multiset.filter_le _ _)) hu))
      clear * - hge3; omega
    have hM_hi : 3 * p + (S.sum - 3 * S.card) + 29 ≤ 5 * c2 := by
      by_cases hsafe : Eb + 3 * p + 29 ≤ 5 * c2
      · clear * - hsafe hS_ex_le; omega
      · have hR_eq : R = min (2 * p - 9) (5 * c2 - 3 * p - 24) := by simp [R, hsafe]
        rw [hR_eq] at hS_hi
        by_cases hS0 : S.card = 0
        · have hS_0 : S = 0 := Multiset.card_eq_zero.mp hS0
          subst hS_0; simp; exact hc2_lo
        · clear * - hS_hi hS_ex_lt hS0 hc2_lo; omega
    exact modeB_dispatch hp7 hq11 hd hcard hbsum hcsum hb3 hc2 hv_mem
      hS_le (Multiset.zero_le _)
      (by simp; clear * - hS_hi hp9; dsimp only [R] at hS_hi; split_ifs at hS_hi <;> omega)
      (by simp; clear * - hS_lo; omega)
      (by simp; clear * - hp7; omega)
      (by simp; exact hM_hi)

private lemma r3b_dispatch_walk_c {d p q s v : ℕ} {b c : Multiset ℕ}
    (hp7 : 7 ≤ p) (hd : p + q + s = d) (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y) (h8c2 : 8 ≤ c.count 2)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hcn2_hi : ∀ y ∈ c.filter (· ≠ 2), y ≤ c.count 2 - 5)
    (hw : r3b_walk_c_A p q (b.count 3) (c.count 2) (c.filter (· ≠ 2)).card ((c.filter (· ≠ 2)).map (· - 2)).sum v = true ∨
      r3b_walk_c_B p q (b.count 3) (c.count 2) (c.filter (· ≠ 2)).card ((c.filter (· ≠ 2)).map (· - 2)).sum v = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let cn2 := c.filter (· ≠ 2)
  let cn2_rem := cn2.erase v
  let b3 := b.count 3
  let c2 := c.count 2
  let Ec := (cn2.map (· - 2)).sum
  have hcn2_ge3 : ∀ y ∈ cn2, 3 ≤ y := fun y hy => by
    have h1 := hc2 y (Multiset.mem_filter.mp hy).1
    have h2 := (Multiset.mem_filter.mp hy).2; omega
  have hv_ge3 : 3 ≤ v := hcn2_ge3 v hv_mem
  have hv_bound : (v - 2) + (cn2.card - 1) ≤ Ec := multiset_mem_bound_of_excess hcn2_ge3 hv_mem
  have hcn2_pos : 1 ≤ cn2.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hv_mem)
  have hcn2_sum : cn2.sum = Ec + 2 * cn2.card := by
    have := multiset_map_sub_sum (m := cn2) (k := 2) (fun u hu => by have := hcn2_ge3 u hu; omega)
    clear * - this; omega
  have hcn2_rem_card : cn2_rem.card = cn2.card - 1 := Multiset.card_erase_of_mem hv_mem
  have hcn2_rem_sum : cn2_rem.sum + v = cn2.sum := by
    have := congrArg Multiset.sum (Multiset.cons_erase hv_mem)
    simp only [Multiset.sum_cons] at this
    change v + cn2_rem.sum = cn2.sum at this
    omega
  have htot : (cn2_rem.map (· + 3)).sum = Ec + 2 - v + 5 * (cn2.card - 1) := by
    rw [multiset_map_add_sum, hcn2_rem_card]
    clear * - hcn2_rem_sum hcn2_sum hv_ge3 hv_bound hcn2_pos; omega
  have hstep : ∀ u ∈ cn2_rem, u + 3 ≤ c2 - 2 := fun u hu => by
    have := hcn2_hi u (Multiset.mem_of_mem_erase hu); clear * - this h8c2; omega
  rcases hw with hA | hB
  · unfold r3b_walk_c_A at hA
    simp only [withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
      minB_eq, cond_ble_eq_ite, and_assoc, or_assoc] at hA
    rcases hA with ⟨hq15, hcn2_2, hp14, _, hb3_lo, hLtot, hLR, hwin⟩
    let L := 3 * p + 41 - 5 * c2
    let R := if Ec + 2 * p + 29 ≤ 5 * b3 then 3 * p - 14 else min (3 * p - 14) (5 * b3 - 2 * p - 24)
    rcases multiset_sub_in_window cn2_rem (· + 3) L R (c2 - 2) hstep hLR (by rw [htot]; exact hLtot)
        (by rw [htot]; exact hwin) with ⟨Sc, hSc_le, hSc_lo, hSc_hi⟩
    rw [multiset_map_add_sum] at hSc_lo hSc_hi
    have hSc_ex_le : Sc.sum - 2 * Sc.card ≤ Ec := by
      have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 2))
        (le_trans hSc_le (Multiset.erase_le v cn2)))
      have h2 := multiset_map_sub_sum (m := Sc) (k := 2) (fun u hu => by
        have := hcn2_ge3 u (Multiset.mem_of_mem_erase (Multiset.mem_of_le hSc_le hu)); omega)
      clear * - h1 h2; omega
    have hSc_ex_lt : Sc.sum - 2 * Sc.card + 5 * Sc.card = Sc.sum + 3 * Sc.card := by
      have hge2 := h1_sum_ge_mul_card (fun u hu =>
        hc2 u (Multiset.mem_of_le (le_trans hSc_le (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _))) hu))
      clear * - hge2; omega
    have hN_hi : 2 * p + (Sc.sum - 2 * Sc.card) + 29 ≤ 5 * b3 := by
      by_cases hsafe : Ec + 2 * p + 29 ≤ 5 * b3
      · clear * - hsafe hSc_ex_le; omega
      · have hR_eq : R = min (3 * p - 14) (5 * b3 - 2 * p - 24) := by simp [R, hsafe]
        rw [hR_eq] at hSc_hi
        by_cases hSc0 : Sc.card = 0
        · have hSc_0 : Sc = 0 := Multiset.card_eq_zero.mp hSc0
          subst hSc_0; simp; exact hb3_lo
        · clear * - hSc_hi hSc_ex_lt hSc0 hb3_lo; omega
    exact modeA_dispatch hp7 hq15 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
      (Multiset.zero_le _) hSc_le
      (by simp; clear * - hp7; omega)
      (by simp; exact hN_hi)
      (by simp; clear * - hSc_hi hp14; dsimp only [R] at hSc_hi; split_ifs at hSc_hi <;> omega)
      (by simp; clear * - hSc_lo; omega)
  · unfold r3b_walk_c_B at hB
    simp only [withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
      minB_eq, cond_ble_eq_ite, and_assoc, or_assoc] at hB
    rcases hB with ⟨hv3_eq, hq11, hcn2_2, hp11, _, hb3_lo, hLtot, hLR, hwin⟩
    subst hv3_eq
    let L := 3 * p + 29 - 5 * c2
    let R := if Ec + 2 * p + 21 ≤ 5 * b3 then 3 * p - 11 else min (3 * p - 11) (5 * b3 - 2 * p - 16)
    rcases multiset_sub_in_window cn2_rem (· + 3) L R (c2 - 2) hstep hLR (by rw [htot]; exact hLtot)
        (by rw [htot]; exact hwin) with ⟨Sc, hSc_le, hSc_lo, hSc_hi⟩
    rw [multiset_map_add_sum] at hSc_lo hSc_hi
    have hSc_ex_le : Sc.sum - 2 * Sc.card ≤ Ec := by
      have h1 := h1_sum_le_sum_of_le (Multiset.map_le_map (f := (· - 2))
        (le_trans hSc_le (Multiset.erase_le 3 cn2)))
      have h2 := multiset_map_sub_sum (m := Sc) (k := 2) (fun u hu => by
        have := hcn2_ge3 u (Multiset.mem_of_mem_erase (Multiset.mem_of_le hSc_le hu)); omega)
      clear * - h1 h2; omega
    have hSc_ex_lt : Sc.sum - 2 * Sc.card + 5 * Sc.card = Sc.sum + 3 * Sc.card := by
      have hge2 := h1_sum_ge_mul_card (fun u hu =>
        hc2 u (Multiset.mem_of_le (le_trans hSc_le (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _))) hu))
      clear * - hge2; omega
    have hN_hi : 2 * p + (Sc.sum - 2 * Sc.card) + 21 ≤ 5 * b3 := by
      by_cases hsafe : Ec + 2 * p + 21 ≤ 5 * b3
      · clear * - hsafe hSc_ex_le; omega
      · have hR_eq : R = min (3 * p - 11) (5 * b3 - 2 * p - 16) := by simp [R, hsafe]
        rw [hR_eq] at hSc_hi
        by_cases hSc0 : Sc.card = 0
        · have hSc_0 : Sc = 0 := Multiset.card_eq_zero.mp hSc0
          subst hSc_0; simp; exact hb3_lo
        · clear * - hSc_hi hSc_ex_lt hSc0 hb3_lo; omega
    exact modeB_dispatch hp7 hq11 hd hcard hbsum hcsum hb3 hc2 hv_mem
      (Multiset.zero_le _) hSc_le
      (by simp; clear * - hp7; omega)
      (by simp; exact hN_hi)
      (by simp; clear * - hSc_hi hp11; dsimp only [R] at hSc_hi; split_ifs at hSc_hi <;> omega)
      (by simp; clear * - hSc_lo; omega)

private lemma h1_sum_le_mul_card {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m, x ≤ k) :
    m.sum ≤ m.card * k := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.add_mul, one_mul]
    clear * - ha ht; omega

private lemma r3b_p_lo_le {p q B b3 c2 cn2_c Eb Ec : ℕ}
    (hp7 : 7 ≤ p)
    (heasy : ¬ (2 * p + 29 ≤ 5 * b3 ∧ 3 * p + 41 ≤ 5 * c2 ∧ 15 ≤ q))
    (heasy_b : ¬ (15 ≤ q ∧ 10 ≤ b3 ∧ Eb + 3 * p + 41 ≤ 5 * c2 ∧ 2 * p + 29 ≤ 5 * B + Eb))
    (heasy_c : ¬ (15 ≤ q ∧ 13 ≤ c2 ∧ 2 ≤ cn2_c ∧ Ec + 2 * p + 29 ≤ 5 * b3 ∧
      3 * p + 41 + min (c2 - 5) (Ec + 3 - cn2_c) ≤ 5 * c2 + Ec + 2 + 5 * (cn2_c - 1))) :
    maxB 7 (minB (maxB ((5 * b3 - 29) / 2)
      (cond (Nat.ble 10 b3) (minB ((5 * c2 - Eb - 41) / 3) ((5 * B + Eb - 29) / 2)) ((5 * b3 - 29) / 2)))
      (minB (maxB ((5 * c2 - 41) / 3)
        (cond (Nat.ble 13 c2 && Nat.ble 2 cn2_c)
          (minB ((5 * b3 - Ec - 29) / 2)
            ((5 * c2 + Ec + 2 + 5 * (cn2_c - 1) - 41 - minB (c2 - 5) (Ec + 3 - cn2_c)) / 3))
          ((5 * c2 - 41) / 3)))
        (p + q - 15)) + 1) ≤ p := by
  simp only [maxB_eq, minB_eq]
  refine max_le hp7 ?_
  by_contra hlt
  have hle := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  have h1 := le_trans hle (min_le_left _ _)
  have h2 := le_trans hle (le_trans (min_le_right _ _) (min_le_left _ _))
  have h3 := le_trans hle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hq15 : 15 ≤ q := by clear * - hp7 h3; omega
  by_cases hb0 : p ≤ (5 * b3 - 29) / 2
  · by_cases hc0 : p ≤ (5 * c2 - 41) / 3
    · exact heasy ⟨by clear * - hb0 hp7; omega, by clear * - hc0 hp7; omega, hq15⟩
    · cases h13 : (Nat.ble 13 c2 && Nat.ble 2 cn2_c)
      · rw [h13, cond_false, max_self] at h2; exact hc0 h2
      · rw [h13, cond_true] at h2
        simp only [Bool.and_eq_true, Nat.ble_eq] at h13
        have h2' : p ≤ min ((5 * b3 - Ec - 29) / 2)
            ((5 * c2 + Ec + 2 + 5 * (cn2_c - 1) - 41 - min (c2 - 5) (Ec + 3 - cn2_c)) / 3) := by
          rcases le_max_iff.mp h2 with h | h
          · exact absurd h hc0
          · exact h
        have h2a := le_trans h2' (min_le_left _ _)
        have h2b := le_trans h2' (min_le_right _ _)
        refine heasy_c ⟨hq15, h13.1, h13.2, by clear * - h2a hp7; omega, ?_⟩
        generalize min (c2 - 5) (Ec + 3 - cn2_c) = vm at h2b ⊢
        clear * - h2b hp7; omega
  · cases h10 : Nat.ble 10 b3
    · rw [h10, cond_false, max_self] at h1; exact hb0 h1
    · rw [h10, cond_true] at h1
      rw [Nat.ble_eq] at h10
      have h1' : p ≤ min ((5 * c2 - Eb - 41) / 3) ((5 * B + Eb - 29) / 2) := by
        rcases le_max_iff.mp h1 with h | h
        · exact absurd h hb0
        · exact h
      have h1a := le_trans h1' (min_le_left _ _)
      have h1b := le_trans h1' (min_le_right _ _)
      exact heasy_b ⟨hq15, h10, by clear * - h1a hp7; omega, by clear * - h1b hp7; omega⟩

private lemma r3b_extract_inner {d p q s B C b3 bn3_c c2 cn2_c Eb Ec : ℕ}
    (hp7 : 7 ≤ p) (hpq : p ≤ q) (hs4 : 4 ≤ s) (hs24 : s ≤ 24)
    (hd : p + q + s = d) (hcard : B + C = p + q)
    (hb_s2 : s + 2 ≤ B) (hbc : B ≤ C)
    (h6b3 : 6 ≤ b3) (h8c2 : 8 ≤ c2)
    (hb_card : bn3_c + b3 = B) (hc_card : cn2_c + c2 = C)
    (hEb_eq : Eb + 3 * B = d) (hEc_eq : Ec + 2 * C = d)
    (hEb_ge : bn3_c ≤ Eb) (hEc_ge : cn2_c ≤ Ec)
    (hEb_lb : 2 * bn3_c ≤ Eb + 3) (hEc_lb : 2 * cn2_c ≤ Ec + 4)
    (hEb_ub : Eb ≤ bn3_c * (b3 - 4)) (hEc_ub : Ec ≤ cn2_c * (c2 - 7))
    (hbn3_pos : 1 ≤ bn3_c) (hcn2_pos : 1 ≤ cn2_c)
    (hEc_odd_of_1 : cn2_c = 1 → Ec % 2 ≠ 0)
    (heasy : ¬ (2 * p + 29 ≤ 5 * b3 ∧ 3 * p + 41 ≤ 5 * c2 ∧ 15 ≤ q))
    (heasy_b : ¬ (15 ≤ q ∧ 10 ≤ b3 ∧ Eb + 3 * p + 41 ≤ 5 * c2 ∧ 2 * p + 29 ≤ 5 * B + Eb))
    (heasy_c : ¬ (15 ≤ q ∧ 13 ≤ c2 ∧ 2 ≤ cn2_c ∧ Ec + 2 * p + 29 ≤ 5 * b3 ∧
      3 * p + 41 + min (c2 - 5) (Ec + 3 - cn2_c) ≤ 5 * c2 + Ec + 2 + 5 * (cn2_c - 1))) :
    r3b_check_inner p q b3 bn3_c Eb c2 cn2_c Ec = true := by
  have hs_ok := natAll_spec 4 24 _ r3b_check_all_true s hs4 hs24
  have hB_ok := natAll_spec (s + 2) (2 * s - 2) _ hs_ok B hb_s2
    (by clear * - hEb_eq hEc_eq hcard hd hEb_ge hEc_ge hbn3_pos hcn2_pos hs4; omega)
  have hEb_ok := natAll_spec 1 (2 * s - B - 1) _ hB_ok Eb
    (by clear * - hEb_ge hbn3_pos; omega)
    (by clear * - hEb_eq hEc_eq hcard hd hEc_ge hcn2_pos; omega)
  have hEc_def : 2 * s - B - Eb = Ec := by clear * - hEb_eq hEc_eq hcard hd; omega
  have hd_def : 3 * B + Eb = d := by clear * - hEb_eq; omega
  have hpar : (d - Ec) % 2 = 0 := by clear * - hEc_eq; omega
  have hC_def : (d - Ec) / 2 = C := by clear * - hEc_eq; omega
  simp only [withNat_eq] at hEb_ok
  rw [hEc_def, hd_def] at hEb_ok
  rcases (Bool.or_eq_true _ _).mp hEb_ok with hbad | hEb_ok
  · rw [hpar] at hbad; exact absurd hbad (by decide)
  rw [hC_def] at hEb_ok
  rcases (Bool.or_eq_true _ _).mp hEb_ok with hbad | hEb_ok
  · rw [Nat.ble_eq] at hbad; clear * - hbad hbc; omega
  have hb3_ok := natAll_spec _ (B - 1) _ hEb_ok b3
    (by simp only [maxB_eq]; clear * - h6b3 hb_card hEb_ge hEb_lb; omega)
    (by clear * - hb_card hbn3_pos; omega)
  have hbn3_def : B - b3 = bn3_c := by clear * - hb_card; omega
  rw [hbn3_def] at hb3_ok
  rcases (Bool.or_eq_true _ _).mp hb3_ok with hbad | hb3_ok
  · rw [Nat.ble_eq] at hbad; clear * - hbad hEb_ub; omega
  have hc2_hi_ge : c2 ≤ cond (Nat.ble (2 * ((B + C) / 2) + 29) (5 * b3) &&
      Nat.ble 15 (B + C - (B + C) / 2))
      (minB (C - 1) ((3 * ((B + C) / 2) + 40) / 5)) (C - 1) := by
    cases hcond : (Nat.ble (2 * ((B + C) / 2) + 29) (5 * b3) &&
        Nat.ble 15 (B + C - (B + C) / 2))
    · simp only [cond_false]; clear * - hc_card hcn2_pos; omega
    · simp only [cond_true, minB_eq]
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      refine le_min (by clear * - hc_card hcn2_pos; omega) ?_
      by_contra hgt
      exact heasy ⟨by clear * - hcond hpq hcard; omega,
        by clear * - hgt hpq hcard; omega,
        by clear * - hcond hpq hcard; omega⟩
  have hc2_ok := natAll_spec _ _ _ hb3_ok c2
    (by simp only [maxB_eq]; clear * - h8c2 hc_card hEc_ge hEc_lb; omega)
    hc2_hi_ge
  have hcn2_def : C - c2 = cn2_c := by clear * - hc_card; omega
  rw [hcn2_def] at hc2_ok
  rcases (Bool.or_eq_true _ _).mp hc2_ok with hbad | hc2_ok
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hbad
    rcases hbad with h1 | ⟨h1, h2⟩
    · clear * - h1 hEc_ub; omega
    · exact absurd h2 (hEc_odd_of_1 h1)
  have hp_lo_le := r3b_p_lo_le hp7 heasy heasy_b heasy_c
  rw [← hcard] at hp_lo_le
  have hp_hi_ge : p ≤ (B + C) / 2 := by clear * - hpq hcard; omega
  rcases (Bool.or_eq_true _ _).mp hc2_ok with hbad | hc2_ok
  · rw [Nat.ble_eq] at hbad; clear * - hbad hp_lo_le hp_hi_ge; omega
  have hp_ok := natAll_spec _ _ _ hc2_ok p hp_lo_le hp_hi_ge
  rwa [show B + C - p = q by clear * - hcard; omega] at hp_ok

/-- Case 6 (Regime 3B): `b.count 4 ≤ 3`, `c.count 3 ≤ 4`, `s ≤ 24`, `6 ≤ b.count 3`, `7 ≤ p`. -/
private lemma h1_regime3B {d p q s v : ℕ} {b c : Multiset ℕ}
    (hp7 : 7 ≤ p) (hpq : p ≤ q) (hs4 : 4 ≤ s) (hs24 : s ≤ 24)
    (hd : p + q + s = d) (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hbgcd : b.gcd = 1)
    (hb3 : ∀ x ∈ b, 3 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb_s2 : s + 2 ≤ b.card) (hbc : b.card ≤ c.card)
    (h6b3 : 6 ≤ b.count 3) (h8c2 : 8 ≤ c.count 2)
    (hb4_le : b.count 4 ≤ 3) (hc3_le : c.count 3 ≤ 4)
    (hv_mem : v ∈ c.filter (· ≠ 2)) (hv_odd : ¬ 2 ∣ v)
    (hbn3_hi : ∀ x ∈ b.filter (· ≠ 3), x ≤ b.count 3 - 1)
    (hcn2_hi : ∀ y ∈ c.filter (· ≠ 2), y ≤ c.count 2 - 5) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bn3 := b.filter (· ≠ 3)
  let cn2 := c.filter (· ≠ 2)
  let b3 := b.count 3
  let c2 := c.count 2
  have hb_dec : bn3 + Multiset.replicate b3 3 = b := multiset_filter_add_replicate 3
  have hc_dec : cn2 + Multiset.replicate c2 2 = c := multiset_filter_add_replicate 2
  have hb_card : bn3.card + b3 = b.card := by
    have := congrArg Multiset.card hb_dec; simp at this; exact this
  have hc_card : cn2.card + c2 = c.card := by
    have := congrArg Multiset.card hc_dec; simp at this; exact this
  have hbn3_ge4 : ∀ x ∈ bn3, 4 ≤ x := fun x hx => by
    have h1 := hb3 x (Multiset.mem_filter.mp hx).1
    have h2 := (Multiset.mem_filter.mp hx).2; omega
  have hcn2_ge3 : ∀ y ∈ cn2, 3 ≤ y := fun y hy => by
    have h1 := hc2 y (Multiset.mem_filter.mp hy).1
    have h2 := (Multiset.mem_filter.mp hy).2; omega
  let Eb := (bn3.map (· - 3)).sum
  let Ec := (cn2.map (· - 2)).sum
  have hEb_eq : Eb + 3 * b.card = d := by
    have h1 := multiset_map_sub_sum (m := bn3) (k := 3) (fun x hx => by have := hbn3_ge4 x hx; omega)
    have h2 := congrArg Multiset.sum hb_dec; simp [hbsum] at h2; clear * - h1 h2 hb_card; omega
  have hEc_eq : Ec + 2 * c.card = d := by
    have h1 := multiset_map_sub_sum (m := cn2) (k := 2) (fun y hy => by have := hcn2_ge3 y hy; omega)
    have h2 := congrArg Multiset.sum hc_dec; simp [hcsum] at h2; clear * - h1 h2 hc_card; omega
  have hEb_ge : bn3.card ≤ Eb := by
    have := h1_sum_ge_mul_card (m := bn3.map (· - 3)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; have := hbn3_ge4 u hu; omega)
    simpa [Eb] using this
  have hEc_ge : cn2.card ≤ Ec := by
    have := h1_sum_ge_mul_card (m := cn2.map (· - 2)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; have := hcn2_ge3 u hu; omega)
    simpa [Ec] using this
  have hEb_lb : 2 * bn3.card ≤ Eb + 3 := by
    have h1 := multiset_excess_lower_bound (m := bn3) (k := 3) hbn3_ge4
    rw [show (3 + 1 : ℕ) = 4 from rfl] at h1
    have h2 : bn3.count 4 = b.count 4 := Multiset.count_filter_of_pos (p := (· ≠ 3)) (by decide)
    clear * - h1 h2 hb4_le; omega
  have hEc_lb : 2 * cn2.card ≤ Ec + 4 := by
    have h1 := multiset_excess_lower_bound (m := cn2) (k := 2) hcn2_ge3
    rw [show (2 + 1 : ℕ) = 3 from rfl] at h1
    have h2 : cn2.count 3 = c.count 3 := Multiset.count_filter_of_pos (p := (· ≠ 2)) (by decide)
    clear * - h1 h2 hc3_le; omega
  have hEb_ub : Eb ≤ bn3.card * (b3 - 4) := by
    have h1 : ∀ y ∈ bn3.map (· - 3), y ≤ b3 - 4 := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩
      have := hbn3_hi u hu; clear * - this h6b3; omega
    simpa [Eb] using h1_sum_le_mul_card h1
  have hEc_ub : Ec ≤ cn2.card * (c2 - 7) := by
    have h1 : ∀ y ∈ cn2.map (· - 2), y ≤ c2 - 7 := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩
      have := hcn2_hi u hu; clear * - this h8c2; omega
    simpa [Ec] using h1_sum_le_mul_card h1
  have hbn3_pos : 1 ≤ bn3.card := by
    by_contra h0
    have h0' : bn3 = 0 := Multiset.card_eq_zero.mp (by omega)
    have hb_all3 : b = Multiset.replicate b3 3 := by rw [← hb_dec, h0', zero_add]
    have hdvd3 : 3 ∣ b.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      rw [hb_all3] at hx; rw [Multiset.eq_of_mem_replicate hx])
    rw [hbgcd] at hdvd3; exact absurd hdvd3 (by decide)
  have hcn2_pos : 1 ≤ cn2.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hv_mem)
  have hq8 : 8 ≤ q := by clear * - hpq hcard hb_card hc_card h6b3 h8c2 hbn3_pos hcn2_pos; omega
  -- Fast paths: modeA empty, walk_b_A, walk_c_A
  have hwalk_b : r3b_walk_b_A p q b3 bn3.card Eb c2 = true ∨ r3b_walk_b_B p q b3 bn3.card Eb c2 v = true →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z :=
    r3b_dispatch_walk_b hp7 hd hcard hbsum hcsum hb3 hc2 h6b3 hv_mem hv_odd hbn3_hi
  have hwalk_c : r3b_walk_c_A p q b3 c2 cn2.card Ec v = true ∨ r3b_walk_c_B p q b3 c2 cn2.card Ec v = true →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z :=
    r3b_dispatch_walk_c hp7 hd hcard hbsum hcsum hb3 hc2 h8c2 hv_mem hv_odd hcn2_hi
  by_cases heasy : 2 * p + 29 ≤ 5 * b3 ∧ 3 * p + 41 ≤ 5 * c2 ∧ 15 ≤ q
  · exact modeA_dispatch hp7 heasy.2.2 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
      (Multiset.zero_le _) (Multiset.zero_le _)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  by_cases heasy_b : 15 ≤ q ∧ 10 ≤ b3 ∧ Eb + 3 * p + 41 ≤ 5 * c2 ∧ 2 * p + 29 ≤ 5 * b.card + Eb
  · apply hwalk_b; left
    unfold r3b_walk_b_A
    simp only [withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
      minB_eq, cond_ble_eq_ite, and_assoc, or_assoc]
    refine ⟨heasy_b.1, by omega, by omega, by clear * - heasy_b hb_card; omega,
      by rw [if_pos heasy_b.2.2.1]; clear * - heasy_b hp7; omega, ?_⟩
    rw [if_pos heasy_b.2.2.1]
    by_cases hL0 : 2 * p + 29 ≤ 5 * b3
    · left; omega
    · right; right; clear * - heasy_b hp7 hL0; omega
  by_cases heasy_c : 15 ≤ q ∧ 13 ≤ c2 ∧ 2 ≤ cn2.card ∧ Ec + 2 * p + 29 ≤ 5 * b3 ∧
      3 * p + 41 + min (c2 - 5) (Ec + 3 - cn2.card) ≤ 5 * c2 + Ec + 2 + 5 * (cn2.card - 1)
  · have hv_ge3 : 3 ≤ v := hcn2_ge3 v hv_mem
    have hv_hi : v ≤ c2 - 5 := hcn2_hi v hv_mem
    have hv_bound : (v - 2) + (cn2.card - 1) ≤ Ec := multiset_mem_bound_of_excess hcn2_ge3 hv_mem
    apply hwalk_c; left
    unfold r3b_walk_c_A
    simp only [withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
      minB_eq, cond_ble_eq_ite, and_assoc, or_assoc]
    refine ⟨heasy_c.1, heasy_c.2.2.1, by omega, by clear * - hv_bound hv_ge3; omega,
      by omega, by clear * - heasy_c hv_hi hv_bound hv_ge3; omega,
      by rw [if_pos heasy_c.2.2.2.1]; clear * - heasy_c hp7; omega, ?_⟩
    rw [if_pos heasy_c.2.2.2.1]
    by_cases hL0 : 3 * p + 41 ≤ 5 * c2
    · left; omega
    · right; right; clear * - heasy_c hp7 hL0; omega
  · -- Extract concrete x in bn3 and optional y in cn2.erase v
    rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hbn3_pos) with ⟨x, hx_mem⟩
    have hx_ge4 : 4 ≤ x := hbn3_ge4 x hx_mem
    have hx_hi : x ≤ b3 - 1 := hbn3_hi x hx_mem
    have hx_bound : (x - 3) + (bn3.card - 1) ≤ Eb := multiset_mem_bound_of_excess hbn3_ge4 hx_mem
    have hx_b4 : (bn3.card = 1 → x = Eb + 3) ∧
        (2 ≤ bn3.card → x = 4 → 2 * (bn3.card - 1) ≤ Eb + 1) ∧
        (2 ≤ bn3.card → 5 ≤ x → 2 * (bn3.card - 1) + (x - 3) ≤ Eb + 3) := by
      have heq_x : x ::ₘ bn3.erase x = bn3 := Multiset.cons_erase hx_mem
      have hEb_x : Eb = (x - 3) + ((bn3.erase x).map (· - 3)).sum := by
        have := congrArg (fun s => (s.map (· - 3)).sum) heq_x.symm
        simpa only [Eb, Multiset.map_cons, Multiset.sum_cons] using this
      have hcard_x : (bn3.erase x).card = bn3.card - 1 := Multiset.card_erase_of_mem hx_mem
      have hlb_x := multiset_excess_lower_bound (m := bn3.erase x) (k := 3)
        (fun u hu => hbn3_ge4 u (Multiset.mem_of_mem_erase hu))
      rw [show (3 + 1 : ℕ) = 4 from rfl] at hlb_x
      have hcnt4_bn3 : bn3.count 4 = b.count 4 := Multiset.count_filter_of_pos (p := (· ≠ 3)) (by decide)
      refine ⟨?_, ?_, ?_⟩
      · intro h1
        have h0 : bn3.erase x = 0 := Multiset.card_eq_zero.mp (by omega)
        rw [h0] at hEb_x; simp at hEb_x; clear * - hEb_x hx_ge4; omega
      · intro _ hx4
        have hcnt4_er : (bn3.erase x).count 4 = bn3.count 4 - 1 := by
          rw [hx4, Multiset.count_erase_self]
        clear * - hEb_x hcard_x hlb_x hcnt4_bn3 hcnt4_er hb4_le hx4; omega
      · intro _ hx5
        have hcnt4_er : (bn3.erase x).count 4 ≤ bn3.count 4 := Multiset.count_le_of_le 4 (Multiset.erase_le x bn3)
        clear * - hEb_x hcard_x hlb_x hcnt4_bn3 hcnt4_er hb4_le hx5; omega
    have hv_ge3 : 3 ≤ v := hcn2_ge3 v hv_mem
    have hv_hi : v ≤ c2 - 5 := hcn2_hi v hv_mem
    have hv_bound : (v - 2) + (cn2.card - 1) ≤ Ec := multiset_mem_bound_of_excess hcn2_ge3 hv_mem
    have hv_eq_of_1 : cn2.card = 1 → v = Ec + 2 := by
      intro h1
      have h0 : cn2.erase v = 0 := Multiset.card_eq_zero.mp (by
        have hce : (cn2.erase v).card = cn2.card - 1 := Multiset.card_erase_of_mem hv_mem
        clear * - hce h1; omega)
      have heq_v : v ::ₘ cn2.erase v = cn2 := Multiset.cons_erase hv_mem
      have hEc_v : Ec = (v - 2) + ((cn2.erase v).map (· - 2)).sum := by
        have := congrArg (fun s => (s.map (· - 2)).sum) heq_v.symm
        simpa only [Ec, Multiset.map_cons, Multiset.sum_cons] using this
      rw [h0] at hEc_v; simp at hEc_v; clear * - hEc_v hv_ge3; omega
    have hEc_odd_of_1 : cn2.card = 1 → Ec % 2 ≠ 0 := by
      intro h1; have := hv_eq_of_1 h1; clear * - this hv_odd hv_ge3; omega
    -- Extract r3b_check_inner = true from r3b_check_all_true
    have h_inner : r3b_check_inner p q b3 bn3.card Eb c2 cn2.card Ec = true :=
      r3b_extract_inner hp7 hpq hs4 hs24 hd hcard hb_s2 hbc h6b3 h8c2 hb_card hc_card
        hEb_eq hEc_eq hEb_ge hEc_ge hEb_lb hEc_lb hEb_ub hEc_ub hbn3_pos hcn2_pos
        hEc_odd_of_1 heasy heasy_b heasy_c
    -- Unpack r3b_check_inner
    unfold r3b_check_inner at h_inner
    rcases (Bool.or_eq_true _ _).mp h_inner with htop | h_inner
    · rcases (Bool.or_eq_true _ _).mp htop with hbase | hwb
      · exact r3b_dispatch_pair hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
          (Multiset.zero_le _) (Multiset.zero_le _)
          (by simp only [r3b_any_with_v, Multiset.sum_zero, Multiset.card_zero, mul_zero,
                Nat.sub_zero, Bool.or_eq_true]; left; exact hbase)
      · exact hwalk_b (Or.inl hwb)
    · simp only [withNat_eq] at h_inner
      have hv_ok := natAll_spec _ _ _ h_inner ((v - 1) / 2)
        (by rw [cond_beq_eq_ite]; split_ifs with h1
            · rw [hv_eq_of_1 h1]
            · clear * - hv_ge3; omega)
        (by rw [cond_beq_eq_ite, minB_eq]; split_ifs with h1
            · rw [hv_eq_of_1 h1]
            · clear * - hv_hi hv_bound hv_ge3; omega)
      rw [show 2 * ((v - 1) / 2) + 1 = v by clear * - hv_odd hv_ge3; omega] at hv_ok
      simp only [Bool.or_eq_true, or_assoc] at hv_ok
      rcases hv_ok with h2 | h3 | h4 | h5 | h6 | h7 | hv_ok
      · rw [Nat.ble_eq] at h2; clear * - h2 hv_hi; omega
      · rw [Nat.ble_eq] at h3; clear * - h3 hv_bound hv_ge3 hcn2_pos; omega
      · exact r3b_dispatch_pair hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
          (Multiset.zero_le _) (Multiset.zero_le _) (by simpa using h4)
      · exact hwalk_b (Or.inr h5)
      · exact hwalk_c (Or.inl h6)
      · exact hwalk_c (Or.inr h7)
      · have hx_ok_all := natAll_spec _ _ _ hv_ok x
          (by rw [cond_beq_eq_ite]; split_ifs with h1
              · rw [hx_b4.1 h1]
              · exact hx_ge4)
          (by rw [cond_beq_eq_ite, minB_eq]; split_ifs with h1
              · rw [hx_b4.1 h1]
              · clear * - hx_hi hx_bound hx_ge4; omega)
        have hx_cond : (cond (Nat.beq bn3.card 1)
              (Nat.ble 4 x && Nat.ble x (b3 - 1) && Nat.beq x (Eb + 3))
              (cond (Nat.beq x 4)
                (Nat.ble (2 * (bn3.card - 1)) (Eb + 1) && Nat.ble x (b3 - 1))
                (Nat.ble 5 x && Nat.ble x (b3 - 1) && Nat.ble (2 * (bn3.card - 1) + (x - 3)) (Eb + 3)))) = true := by
          simp only [cond_beq_eq_ite]
          by_cases h1 : bn3.card = 1
          · rw [if_pos h1]
            simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc]
            exact ⟨hx_ge4, hx_hi, hx_b4.1 h1⟩
          · rw [if_neg h1]
            by_cases hx4 : x = 4
            · rw [if_pos hx4]
              simp only [Bool.and_eq_true, Nat.ble_eq]
              exact ⟨hx_b4.2.1 (by omega) hx4, hx_hi⟩
            · rw [if_neg hx4]
              simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc]
              exact ⟨by omega, hx_hi, hx_b4.2.2 (by omega) (by omega)⟩
        simp only [Bool.or_eq_true, or_assoc] at hx_ok_all
        rcases hx_ok_all with hbad | hx_single | hx_rest
        · rw [hx_cond] at hbad; cases hbad
        · have hx_le : ({x} : Multiset ℕ) ≤ bn3 := Multiset.singleton_le.mpr hx_mem
          exact r3b_dispatch_pair hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
            hx_le (Multiset.zero_le _) (by simpa using hx_single)
        · rcases (Bool.and_eq_true _ _).mp hx_rest with ⟨hcn2_ne1_b, hx_ok_all⟩
          have hcn2_ne1 : cn2.card ≠ 1 := by
            intro h1; rw [h1] at hcn2_ne1_b; exact absurd hcn2_ne1_b (by decide)
          have hcn2_ge2 : 2 ≤ cn2.card := by omega
          have her_pos : 1 ≤ (cn2.erase v).card := by
            have hce : (cn2.erase v).card = cn2.card - 1 := Multiset.card_erase_of_mem hv_mem
            clear * - hce hcn2_ge2; omega
          rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp her_pos) with ⟨y, hy_mem⟩
          have hy_cn2 : y ∈ cn2 := Multiset.mem_of_mem_erase hy_mem
          have hy_ge3 : 3 ≤ y := hcn2_ge3 y hy_cn2
          have hy_hi : y ≤ c2 - 5 := hcn2_hi y hy_cn2
          have hy_bound : (v - 2) + (y - 2) + (cn2.card - 2) ≤ Ec := by
            have heq_v : v ::ₘ cn2.erase v = cn2 := Multiset.cons_erase hv_mem
            have hEc_v : Ec = (v - 2) + ((cn2.erase v).map (· - 2)).sum := by
              have := congrArg (fun s => (s.map (· - 2)).sum) heq_v.symm
              simpa only [Ec, Multiset.map_cons, Multiset.sum_cons] using this
            have h1 := multiset_mem_bound_of_excess (m := cn2.erase v) (k := 2)
              (fun u hu => hcn2_ge3 u (Multiset.mem_of_mem_erase hu)) hy_mem
            have h2 : (cn2.erase v).card = cn2.card - 1 := Multiset.card_erase_of_mem hv_mem
            clear * - hEc_v h1 h2 hcn2_ge2; omega
          have hy_eq2 : cn2.card = 2 → y = Ec + 4 - v := by
            intro h2
            have heq_v : v ::ₘ cn2.erase v = cn2 := Multiset.cons_erase hv_mem
            have hcard_er : (cn2.erase v).card = 1 := by
              have hce : (cn2.erase v).card = cn2.card - 1 := Multiset.card_erase_of_mem hv_mem
              clear * - hce h2; omega
            rcases Multiset.card_eq_one.mp hcard_er with ⟨z, hz⟩
            have hyz : y = z := Multiset.mem_singleton.mp (hz ▸ hy_mem)
            have hEc_v : Ec = (v - 2) + ((cn2.erase v).map (· - 2)).sum := by
              have := congrArg (fun s => (s.map (· - 2)).sum) heq_v.symm
              simpa only [Ec, Multiset.map_cons, Multiset.sum_cons] using this
            rw [hz, ← hyz] at hEc_v; simp at hEc_v; clear * - hEc_v hv_ge3 hy_ge3; omega
          have hy_ok := natAll_spec _ _ _ hx_ok_all y
            (by rw [cond_beq_eq_ite]; split_ifs with h2
                · rw [hy_eq2 h2]
                · exact hy_ge3)
            (by rw [cond_beq_eq_ite, minB_eq]; split_ifs with h2
                · rw [hy_eq2 h2]
                · clear * - hy_hi hy_bound hv_ge3 hy_ge3 hcn2_ge2; omega)
          simp only [Bool.or_eq_true, or_assoc] at hy_ok
          rcases hy_ok with h1 | h2 | h3 | hy_ok
          · rw [Nat.ble_eq] at h1; clear * - h1 hy_hi; omega
          · rw [Nat.ble_eq] at h2; clear * - h2 hy_ge3; omega
          · rw [Nat.ble_eq] at h3; clear * - h3 hy_bound hv_ge3 hy_ge3 hcn2_ge2; omega
          · unfold r3b_witness_ok at hy_ok
            simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, or_assoc] at hy_ok
            have hx_le : ({x} : Multiset ℕ) ≤ bn3 := Multiset.singleton_le.mpr hx_mem
            have hy_le : ({y} : Multiset ℕ) ≤ cn2.erase v := Multiset.singleton_le.mpr hy_mem
            rcases hy_ok with h1 | h2 | h3 | h4 | h5 | h6 | ⟨_, h7 | h8⟩
            · exact r3b_dispatch_pair hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
                (Multiset.zero_le _) (Multiset.zero_le _) (by simpa using h1)
            · exact hwalk_b (Or.inl h2)
            · exact hwalk_b (Or.inr h3)
            · exact hwalk_c (Or.inl h4)
            · exact hwalk_c (Or.inr h5)
            · exact r3b_dispatch_pair hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
                hx_le (Multiset.zero_le _) (by simpa using h6)
            · exact r3b_dispatch_pair hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
                (Multiset.zero_le _) hy_le (by simpa using h7)
            · exact r3b_dispatch_pair hp7 hq8 hd hcard hbsum hcsum hb3 hc2 hv_mem hv_odd
                hx_le hy_le (by simpa using h8)

/-! ### Section 4: Top-level assembly of `H1` -/

private lemma h1_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro d _ a b c ha hb hc ha5 hab hbc heuler _ hr2 h2a ⟨h1nb, h1nc⟩ h2nb _ _ _ _ _
  rcases decompose_a_r2 ha ha5 hr2 h2a with ⟨p, q, s, hp3, hpq, hs3, hacard, hd, ha_eq⟩
  have hcard : b.card + c.card = p + q := by clear * - heuler hacard hd; omega
  have hb_s2 : s + 2 ≤ b.card := by clear * - hab hacard; omega
  have hb3 : ∀ x ∈ b, 3 ≤ x := fun x hx => by
    have hpos := hb.1 x hx
    have hne1 : x ≠ 1 := fun h => h1nb (h ▸ hx)
    have hne2 : x ≠ 2 := fun h => h2nb (h ▸ hx)
    omega
  have hc2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by
    have hpos := hc.1 y hy
    have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hy)
    omega
  let bn3 := b.filter (· ≠ 3)
  let cn2 := c.filter (· ≠ 2)
  let b3 := b.count 3
  let c2 := c.count 2
  have hb_dec : bn3 + Multiset.replicate b3 3 = b := multiset_filter_add_replicate 3
  have hc_dec : cn2 + Multiset.replicate c2 2 = c := multiset_filter_add_replicate 2
  have hb_card : bn3.card + b3 = b.card := by
    have := congrArg Multiset.card hb_dec; simp at this; exact this
  have hc_card : cn2.card + c2 = c.card := by
    have := congrArg Multiset.card hc_dec; simp at this; exact this
  have hbn3_ge4 : ∀ x ∈ bn3, 4 ≤ x := fun x hx => by
    have h1 := hb3 x (Multiset.mem_filter.mp hx).1
    have h2 := (Multiset.mem_filter.mp hx).2; omega
  have hcn2_ge3 : ∀ y ∈ cn2, 3 ≤ y := fun y hy => by
    have h1 := hc2 y (Multiset.mem_filter.mp hy).1
    have h2 := (Multiset.mem_filter.mp hy).2; omega
  let Eb := (bn3.map (· - 3)).sum
  let Ec := (cn2.map (· - 2)).sum
  have hEb_eq : Eb + 3 * b.card = d := by
    have h1 := multiset_map_sub_sum (m := bn3) (k := 3) (fun x hx => by have := hbn3_ge4 x hx; omega)
    have h2 := congrArg Multiset.sum hb_dec; simp [hb.2.1] at h2; clear * - h1 h2 hb_card; omega
  have hEc_eq : Ec + 2 * c.card = d := by
    have h1 := multiset_map_sub_sum (m := cn2) (k := 2) (fun y hy => by have := hcn2_ge3 y hy; omega)
    have h2 := congrArg Multiset.sum hc_dec; simp [hc.2.1] at h2; clear * - h1 h2 hc_card; omega
  have hEb_ge : bn3.card ≤ Eb := by
    have := h1_sum_ge_mul_card (m := bn3.map (· - 3)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; have := hbn3_ge4 u hu; omega)
    simpa [Eb] using this
  have hEc_ge : cn2.card ≤ Ec := by
    have := h1_sum_ge_mul_card (m := cn2.map (· - 2)) (k := 1) (fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩; have := hcn2_ge3 u hu; omega)
    simpa [Ec] using this
  -- Both Eb >= 1 and Ec >= 1 because b.gcd = 1 and c.gcd = 1
  rcases exists_odd_mem_of_gcd_one hc.2.2.2 with ⟨v, hv_c, hv_odd⟩
  have hv_mem : v ∈ cn2 := Multiset.mem_filter.mpr ⟨hv_c, fun h => by rw [h] at hv_odd; exact hv_odd (dvd_refl 2)⟩
  have hEc_pos : 1 ≤ Ec := by
    have : 1 ≤ cn2.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hv_mem)
    clear * - this hEc_ge; omega
  have hEb_pos : 1 ≤ Eb := by
    by_contra h0
    have hbn3_0 : bn3.card = 0 := by clear * - h0 hEb_ge; omega
    have hbn3_emp : bn3 = 0 := Multiset.card_eq_zero.mp hbn3_0
    have hb_all3 : b = Multiset.replicate b3 3 := by rw [← hb_dec, hbn3_emp, zero_add]
    have hdvd3 : 3 ∣ b.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      rw [hb_all3] at hx; rw [Multiset.eq_of_mem_replicate hx])
    rw [hb.2.2.2] at hdvd3; exact absurd hdvd3 (by decide)
  have hinv : 4 ≤ s ∧ 5 ≤ b3 ∧ 8 ≤ c2 ∧ 15 ≤ p + q := by
    clear * - hp3 hpq hs3 hd hcard hb_s2 hbc hb_card hc_card hEb_eq hEc_eq hEb_ge hEc_ge hEb_pos hEc_pos
    omega
  have hbn3_hi : ∀ x ∈ bn3, x ≤ b3 - 1 := fun x hx => by
    have h1 := multiset_mem_bound_of_excess hbn3_ge4 hx
    have h2 : 1 ≤ bn3.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hx)
    clear * - h1 h2 hb_card hEb_eq hEc_eq hcard hd hb_s2 hbc hEc_pos hinv; omega
  have hcn2_hi : ∀ y ∈ cn2, y ≤ c2 - 5 := fun y hy => by
    have h1 := multiset_mem_bound_of_excess hcn2_ge3 hy
    have h2 : 1 ≤ cn2.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hy)
    clear * - h1 h2 hc_card hEb_eq hEc_eq hcard hd hb_s2 hbc hEb_pos hinv; omega
  rw [ha_eq]
  by_cases hp6 : p ≤ 6
  · exact h1_p_le6 hp3 hp6 hpq hinv.1 hd hcard hb.2.1 hc.2.1 hb3 hc2 hinv.2.1 hinv.2.2.1 hinv.2.2.2
      hv_mem hv_odd
  · have hp7 : 7 ≤ p := by omega
    by_cases hb3_5 : b3 = 5
    · exact h1_b3_eq5 hp7 hpq hinv.1 hd hcard hb.2.1 hc.2.1 hb3 hc2 hb_s2 hb3_5
        (fun x hx => by have := hbn3_hi x hx; clear * - this hb3_5; omega)
    · have h6b3 : 6 ≤ b3 := by clear * - hinv hb3_5; omega
      by_cases hb4 : 4 ≤ b.count 4
      · exact h1_regime1 hp7 hpq hinv.1 hd hcard hb.2.1 hc.2.1 hb3 hc2 hb_s2 hbc h6b3 hinv.2.2.1
          hb4 hv_mem hv_odd hbn3_hi hcn2_hi
      · by_cases hc3 : 5 ≤ c.count 3
        · exact h1_regime2 hp7 hpq hinv.1 hd hcard hb.2.1 hc.2.1 hb3 hc2 hb_s2 hbc hinv.2.1 hinv.2.2.1
            hc3 hbn3_hi hcn2_hi
        · by_cases hs25 : 25 ≤ s
          · exact h1_regime3A hp7 hpq hs25 hd hcard hb.2.1 hc.2.1 hb3 hc2 hb_s2 hbc h6b3 hinv.2.2.1
              (by omega) (by omega) hv_mem hv_odd hbn3_hi hcn2_hi
          · exact h1_regime3B hp7 hpq hinv.1 (by omega) hd hcard hb.2.1 hc.2.1 hb.2.2.2 hb3 hc2 hb_s2 hbc
              h6b3 hinv.2.2.1 (by omega) (by omega) hv_mem hv_odd hbn3_hi hcn2_hi

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1.h1_main
