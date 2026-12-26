import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @pokemonlover1234

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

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

private lemma dvd_le_of_pos {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g ≤ x :=
  Nat.le_of_dvd hx hdvd

private lemma multiset_sub_replicate {m : Multiset ℕ} {v k : ℕ} (hk : k ≤ m.count v) :
    ∃ r : Multiset ℕ, m = Multiset.replicate k v + r := by
  induction k generalizing m with
  | zero => exact ⟨m, by simp⟩
  | succ k ih =>
    have hvm : v ∈ m := Multiset.count_pos.mp (by omega)
    have hk' : k ≤ (m.erase v).count v := by
      rw [Multiset.count_erase_self]; omega
    rcases ih hk' with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [Multiset.replicate_succ, Multiset.cons_add, ← hr, Multiset.cons_erase hvm]

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

/-- Decompose a multiset supported on `{2, 3}` into replicates. -/
private lemma multiset_eq_23 {m : Multiset ℕ}
    (hge2 : ∀ x ∈ m, 2 ≤ x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m = Multiset.replicate (m.count 2) 2 + Multiset.replicate (m.count 3) 3 := by
  ext x
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h2 : x = 2
  · subst h2; simp
  · by_cases h3 : x = 3
    · subst h3; simp
    · simp only [Ne.symm h2, Ne.symm h3, ↓reduceIte, add_zero]
      rw [Multiset.count_eq_zero]
      intro hmem
      have := hge2 x hmem; have := hle3 x hmem; omega

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_cast {d d' : ℕ} (h : d = d') (p : Perm (Fin d)) :
    fullCycleType ((finCongr h).permCongr p) = fullCycleType p := by
  subst h
  simp [finCongr, fullCycleType]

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

/-! ### Section 1: Cycle-Edge, White/Black Loops, Bundle-2 WB, and C4 WW Engines -/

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

/-- A genus-0 r = 2 constellation with a tracked (f1, f2)-edge `u` (`u` on `f1`, `y u` on `f2`). -/
private def HasCycleEdge (d f₁ f₂ s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL x u = f₁ ∧ oL x (y u) = f₂ ∧ ¬ x.SameCycle u (y u)

private lemma hasCycleEdge_cast {d d' f₁ f₂ s : ℕ} (hd : d = d') {b c : Multiset ℕ}
    (h : HasCycleEdge d f₁ f₂ s b c) : HasCycleEdge d' f₁ f₂ s b c := by
  subst hd; exact h

private lemma hasCycleEdge_toRealizable {d f₁ f₂ s : ℕ} {b c : Multiset ℕ}
    (h : HasCycleEdge d f₁ f₂ s b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- Gluing a white loop (`base_cycle_one`) at dart `v` onto a constellation `(x, y, z)`
    merges the `y`-cycle of `v` with a 2-cycle, adds 1 to the `x`-cycle of `y v` and a fixed point,
    adds 2 to `z`, and preserves an `(f1, f2)`-edge `u` (even if `v = u`). -/
private lemma glue_whiteLoop {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (v : Fin d) :
    let x₂ : Perm (Fin 2) := 1
    let y₂ : Perm (Fin 2) := swap 0 1
    let z₂ : Perm (Fin 2) := swap 0 1
    let i₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl v)
    let i₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 0)
    let j₁ : Fin (d + 2) := finSumFinEquiv (Sum.inl (y v))
    let j₂ : Fin (d + 2) := finSumFinEquiv (Sum.inr 1)
    let x' := permSum x x₂ * swap j₁ j₂
    let y' := permSum y y₂ * swap i₁ i₂
    let z' := permSum z z₂
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y v)} = fullCycleType x + {oL x (y v) + 1} + {1} ∧
    fullCycleType y' + {oL y v} = fullCycleType y + {oL y v + 2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    (∀ a : Fin d, x.SameCycle (y v) a →
      x'.SameCycle j₁ (finSumFinEquiv (Sum.inl a)) ∧ oL x' (finSumFinEquiv (Sum.inl a)) = oL x (y v) + 1) ∧
    (∀ a : Fin d, ¬ x.SameCycle (y v) a →
      ¬ x'.SameCycle j₁ (finSumFinEquiv (Sum.inl a)) ∧ oL x' (finSumFinEquiv (Sum.inl a)) = oL x a ∧
      (∀ b : Fin d, ¬ x.SameCycle (y v) b →
        (x'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ x.SameCycle a b))) ∧
    (∀ a : Fin d, y.SameCycle v a →
      y'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) ∧ oL y' (finSumFinEquiv (Sum.inl a)) = oL y v + 2) ∧
    (∀ a : Fin d, ¬ y.SameCycle v a →
      ¬ y'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) ∧ oL y' (finSumFinEquiv (Sum.inl a)) = oL y a ∧
      y' (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (y a))) ∧
    (∀ a : Fin d, a ≠ v → y' (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (y a))) ∧
    x'.SameCycle j₁ (y' i₁) ∧
    (∀ a : Fin d, oL z' (finSumFinEquiv (Sum.inl a)) = oL z a ∧
      z' (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl (z a)) ∧
      (∀ b : Fin d, z'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ z.SameCycle a b)) := by
  intro x₂ y₂ z₂ i₁ i₂ j₁ j₂ x' y' z'
  rcases base_cycle_one with ⟨xb, yb, zb, hxyzb, htrb, hxb, hyb, hzb, hfxb, hfyb, hfzb, hyb0, _, _, _⟩
  have hx2 : x₂ = xb := hxb.symm
  have hy2 : y₂ = yb := hyb.symm
  have hz2 : z₂ = zb := hzb.symm
  have hj2 : j₂ = finSumFinEquiv (Sum.inr (y₂ 0)) := by simp [j₂, y₂]
  have hxyz' : x' * y' * z' = 1 := by
    dsimp only [x', y', z', i₁, i₂, j₁]; rw [hj2]
    exact permSum_glue_alg hxyz (by rw [hx2, hy2, hz2]; exact hxyzb) v 0
  have htr' : Transitive x' y' z' := by
    dsimp only [x', y', z', i₁, i₂, j₁]; rw [hj2]
    exact permSum_glue_transitive hxyz (by rw [hx2, hy2, hz2]; exact hxyzb) htr
      (by rw [hx2, hy2, hz2]; exact htrb) v 0
  have hnot_x : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y v) 1
  have hnot_y : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ v 0
  have hoL_x2 : oL x₂ 1 = 1 := (oL_eq_one_iff x₂ 1).mpr rfl
  have hoL_y2 : oL y₂ 0 = 2 := by rw [hy2]; exact hyb0
  have hfx' : fullCycleType x' + {oL x (y v)} = fullCycleType x + {oL x (y v) + 1} + {1} := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hx2, hfxb, ← hx2, hoL_x2] at h
    have hpair : ({oL x (y v), 1} : Multiset ℕ) = {oL x (y v)} + {1} := rfl
    have hpair2 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair, hpair2] at h
    have hcancel : (fullCycleType x' + {oL x (y v)}) + {1} =
        (fullCycleType x + {oL x (y v) + 1} + {1}) + {1} := by
      calc (fullCycleType x' + {oL x (y v)}) + {1}
          = fullCycleType x' + ({oL x (y v)} + {1}) := by abel
        _ = fullCycleType x + ({1} + {1}) + {oL x (y v) + 1} := h
        _ = (fullCycleType x + {oL x (y v) + 1} + {1}) + {1} := by abel
    exact add_right_cancel hcancel
  have hfy' : fullCycleType y' + {oL y v} = fullCycleType y + {oL y v + 2} := by
    have h := fullCycleType_mul_swap (permSum y y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hy2, hfyb, ← hy2, hoL_y2] at h
    have hpair : ({oL y v, 2} : Multiset ℕ) = {oL y v} + {2} := rfl
    rw [hpair] at h
    have hcancel : (fullCycleType y' + {oL y v}) + {2} =
        (fullCycleType y + {oL y v + 2}) + {2} := by
      calc (fullCycleType y' + {oL y v}) + {2}
          = fullCycleType y' + ({oL y v} + {2}) := by abel
        _ = fullCycleType y + {2} + {oL y v + 2} := h
        _ = (fullCycleType y + {oL y v + 2}) + {2} := by abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = fullCycleType z + {2} := by
    rw [show z' = permSum z z₂ from rfl, permSum_fullCycleType, hz2, hfzb]
  refine ⟨hxyz', htr', hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hsc1 : (permSum x x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
      (permSum_sameCycle_inl x x₂ (y v) a).mpr ha
    have hsc' : x'.SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
      (sameCycle_mul_swap (permSum x x₂) hnot_x _).mpr (Or.inl hsc1)
    refine ⟨hsc', ?_⟩
    rw [← oL_of_sameCycle hsc', oL_mul_swap_left (permSum x x₂) hnot_x,
      permSum_oL_inl, permSum_oL_inr, hoL_x2]
  · intro a ha
    have h1 : ¬ (permSum x x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) := by
      rw [permSum_sameCycle_inl]; exact ha
    have h2 : ¬ (permSum x x₂).SameCycle j₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
      permSum_not_sameCycle_lr x x₂ a 1 h.symm
    refine ⟨?_, ?_, ?_⟩
    · intro hsc
      rcases (sameCycle_mul_swap (permSum x x₂) hnot_x _).mp hsc with h | h
      · exact h1 h
      · exact h2 h
    · rw [oL_mul_swap_other (permSum x x₂) h1 h2, permSum_oL_inl]
    · intro b hb
      rw [sameCycle_mul_swap_other (permSum x x₂) h1 h2, permSum_sameCycle_inl]
  · intro a ha
    have hsc1 : (permSum y y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
      (permSum_sameCycle_inl y y₂ v a).mpr ha
    have hsc' : y'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
      (sameCycle_mul_swap (permSum y y₂) hnot_y _).mpr (Or.inl hsc1)
    refine ⟨hsc', ?_⟩
    rw [← oL_of_sameCycle hsc', oL_mul_swap_left (permSum y y₂) hnot_y,
      permSum_oL_inl, permSum_oL_inr, hoL_y2]
  · intro a ha
    have h1 : ¬ (permSum y y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) := by
      rw [permSum_sameCycle_inl]; exact ha
    have h2 : ¬ (permSum y y₂).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
      permSum_not_sameCycle_lr y y₂ a 0 h.symm
    refine ⟨?_, ?_, ?_⟩
    · intro hsc
      rcases (sameCycle_mul_swap (permSum y y₂) hnot_y _).mp hsc with h | h
      · exact h1 h
      · exact h2 h
    · rw [oL_mul_swap_other (permSum y y₂) h1 h2, permSum_oL_inl]
    · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => h1 (h ▸ SameCycle.refl _ _)
      have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => h2 (h ▸ SameCycle.refl _ _)
      change permSum y y₂ (swap i₁ i₂ (finSumFinEquiv (Sum.inl a))) = finSumFinEquiv (Sum.inl (y a))
      rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
  · intro a hne
    have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => hne (Sum.inl.inj (finSumFinEquiv.injective h))
    have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
    change permSum y y₂ (swap i₁ i₂ (finSumFinEquiv (Sum.inl a))) = finSumFinEquiv (Sum.inl (y a))
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
  · have hyi : y' i₁ = j₂ := by
      change permSum y y₂ (swap i₁ i₂ i₁) = j₂
      rw [swap_apply_left, permSum_inr]; rfl
    rw [hyi]
    exact (sameCycle_mul_swap (permSum x x₂) hnot_x j₂).mpr (Or.inr (SameCycle.refl _ j₂))
  · intro a
    refine ⟨permSum_oL_inl z z₂ a, permSum_inl z z₂ a, fun b => permSum_sameCycle_inl z z₂ a b⟩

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

/-- Attach `k` white loops at dart `v` (each growing the `y`-cycle of `v` by 2,
    the `x`-cycle of `y v` by 1, adding 1 fixed point to `x`, and adding 2 to `z`). -/
private lemma iter_whiteLoop (k : ℕ) :
    ∀ {d : ℕ} {x y z : Perm (Fin d)},
    x * y * z = 1 → Transitive x y z → ∀ v : Fin d,
    ∃ (x' y' z' : Perm (Fin (d + 2 * k))) (e : Fin d → Fin (d + 2 * k)),
      Function.Injective e ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' + {oL x (y v)} = fullCycleType x + {oL x (y v) + k} + Multiset.replicate k 1 ∧
      fullCycleType y' + {oL y v} = fullCycleType y + {oL y v + 2 * k} ∧
      fullCycleType z' = fullCycleType z + Multiset.replicate k 2 ∧
      (∀ a : Fin d, x.SameCycle (y v) a →
        x'.SameCycle (e (y v)) (e a) ∧ oL x' (e a) = oL x (y v) + k) ∧
      (∀ a : Fin d, ¬ x.SameCycle (y v) a →
        ¬ x'.SameCycle (e (y v)) (e a) ∧ oL x' (e a) = oL x a ∧
        (∀ b : Fin d, ¬ x.SameCycle (y v) b → (x'.SameCycle (e a) (e b) ↔ x.SameCycle a b))) ∧
      (∀ a : Fin d, y.SameCycle v a →
        y'.SameCycle (e v) (e a) ∧ oL y' (e a) = oL y v + 2 * k) ∧
      (∀ a : Fin d, ¬ y.SameCycle v a →
        ¬ y'.SameCycle (e v) (e a) ∧ oL y' (e a) = oL y a) ∧
      (∀ a : Fin d, a ≠ v → y' (e a) = e (y a)) ∧
      x'.SameCycle (e (y v)) (y' (e v)) ∧
      (∀ a : Fin d, oL z' (e a) = oL z a ∧ z' (e a) = e (z a) ∧
        (∀ b : Fin d, z'.SameCycle (e a) (e b) ↔ z.SameCycle a b)) := by
  induction k with
  | zero =>
    intro d x y z hxyz htr v
    refine ⟨x, y, z, id, Function.injective_id, hxyz, htr, by simp, by simp, by simp,
      fun a ha => ⟨ha, oL_of_sameCycle ha.symm⟩,
      fun a ha => ⟨ha, rfl, fun _ _ => Iff.rfl⟩,
      fun a ha => ⟨ha, oL_of_sameCycle ha.symm⟩,
      fun a ha => ⟨ha, rfl⟩,
      fun _ _ => rfl, SameCycle.refl _ _,
      fun a => ⟨rfl, rfl, fun _ => Iff.rfl⟩⟩
  | succ k ih =>
    intro d x y z hxyz htr v
    rcases ih hxyz htr v with
      ⟨x1, y1, z1, e1, he1_inj, hxyz1, htr1, hfx1, hfy1, hfz1,
       hx1_same, hx1_other, hy1_same, hy1_other, hy1_ne, hsc_yv1, hz1_all⟩
    have hstep := glue_whiteLoop hxyz1 htr1 (e1 v)
    rcases hstep with
      ⟨hxyz2, htr2, hfx2, hfy2, hfz2,
       hx2_same, hx2_other, hy2_same, hy2_other, hy2_ne, hsc_yv2, hz2_all⟩
    let emb : Fin (d + 2 * k) → Fin (d + 2 * k + 2) := fun a => finSumFinEquiv (Sum.inl a)
    have hemb_inj : Function.Injective emb := fun a b h =>
      Sum.inl.inj (finSumFinEquiv.injective h)
    have hd_eq : d + 2 * k + 2 = d + 2 * (k + 1) := by omega
    let fC : Fin (d + 2 * k + 2) ≃ Fin (d + 2 * (k + 1)) := finCongr hd_eq
    have hoL_x1_yv : oL x1 (y1 (e1 v)) = oL x (y v) + k := by
      rw [← oL_of_sameCycle hsc_yv1]
      exact (hx1_same (y v) (SameCycle.refl _ _)).2
    have hoL_y1_v : oL y1 (e1 v) = oL y v + 2 * k :=
      (hy1_same v (SameCycle.refl _ _)).2
    let x2 := permSum x1 (1 : Perm (Fin 2)) *
      swap (finSumFinEquiv (Sum.inl (y1 (e1 v)))) (finSumFinEquiv (Sum.inr 1))
    let y2 := permSum y1 (swap (0 : Fin 2) 1) *
      swap (finSumFinEquiv (Sum.inl (e1 v))) (finSumFinEquiv (Sum.inr 0))
    let z2 := permSum z1 (swap (0 : Fin 2) 1)
    let x' := fC.permCongr x2
    let y' := fC.permCongr y2
    let z' := fC.permCongr z2
    let e : Fin d → Fin (d + 2 * (k + 1)) := fun a => fC (emb (e1 a))
    have hpermCongr_mul : ∀ p q : Perm (Fin (d + 2 * k + 2)),
        fC.permCongr (p * q) = fC.permCongr p * fC.permCongr q := fun p q => by
      apply Equiv.ext; intro a; simp
    have hpermCongr_one : fC.permCongr (1 : Perm (Fin (d + 2 * k + 2))) = 1 := by
      apply Equiv.ext; intro a; simp
    let fHom : Perm (Fin (d + 2 * k + 2)) →* Perm (Fin (d + 2 * (k + 1))) :=
      { toFun := fC.permCongr
        map_one' := hpermCongr_one
        map_mul' := hpermCongr_mul }
    have hsc_fC : ∀ (p : Perm (Fin (d + 2 * k + 2))) (a b : Fin (d + 2 * k + 2)),
        (fC.permCongr p).SameCycle (fC a) (fC b) ↔ p.SameCycle a b := by
      intro p a b
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have hpow : (fC.permCongr p) ^ n = fC.permCongr (p ^ n) :=
          (map_zpow fHom p n).symm
        rw [hpow] at hn
        simpa [Equiv.permCongr_apply] using fC.injective hn
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have hpow : (fC.permCongr p) ^ n = fC.permCongr (p ^ n) :=
          (map_zpow fHom p n).symm
        rw [hpow]
        simp [hn]
    have hoL_fC : ∀ (p : Perm (Fin (d + 2 * k + 2))) (a : Fin (d + 2 * k + 2)),
        oL (fC.permCongr p) (fC a) = oL p a := by
      intro p a
      simp only [oL]
      refine Finset.card_bij (fun b _ => fC.symm b) ?_ ?_ ?_
      · intro b hb; rw [mem_orbSet] at hb ⊢
        have hb' : (fC.permCongr p).SameCycle (fC a) (fC (fC.symm b)) := by simpa using hb
        exact (hsc_fC p a (fC.symm b)).mp hb'
      · intro b1 _ b2 _ h; exact fC.symm.injective h
      · intro b hb; refine ⟨fC b, ?_, by simp⟩
        rw [mem_orbSet] at hb ⊢; exact (hsc_fC p a b).mpr hb
    have hfx' : fullCycleType x' + {oL x (y v)} =
        fullCycleType x + {oL x (y v) + (k + 1)} + Multiset.replicate (k + 1) 1 := by
      rw [show fullCycleType x' = fullCycleType x2 from fullCycleType_cast hd_eq x2]
      have h2' : fullCycleType x2 + {oL x (y v) + k} =
          fullCycleType x1 + {oL x (y v) + (k + 1)} + {1} := by
        simpa [x2, hoL_x1_yv, add_assoc] using hfx2
      have hc : (fullCycleType x2 + {oL x (y v)}) + {oL x (y v) + k} =
          (fullCycleType x + {oL x (y v) + (k + 1)} + Multiset.replicate (k + 1) 1) + {oL x (y v) + k} := by
        calc (fullCycleType x2 + {oL x (y v)}) + {oL x (y v) + k}
            = (fullCycleType x2 + {oL x (y v) + k}) + {oL x (y v)} := by abel
          _ = (fullCycleType x1 + {oL x (y v) + (k + 1)} + {1}) + {oL x (y v)} := by rw [h2']
          _ = (fullCycleType x1 + {oL x (y v)}) + {oL x (y v) + (k + 1)} + {1} := by abel
          _ = (fullCycleType x + {oL x (y v) + k} + Multiset.replicate k 1) +
              {oL x (y v) + (k + 1)} + {1} := by rw [hfx1]
          _ = (fullCycleType x + {oL x (y v) + (k + 1)} + Multiset.replicate (k + 1) 1) +
              {oL x (y v) + k} := by
                rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hc
    have hfy' : fullCycleType y' + {oL y v} = fullCycleType y + {oL y v + 2 * (k + 1)} := by
      rw [show fullCycleType y' = fullCycleType y2 from fullCycleType_cast hd_eq y2]
      have h2' : fullCycleType y2 + {oL y v + 2 * k} = fullCycleType y1 + {oL y v + 2 * (k + 1)} := by
        simpa [y2, hoL_y1_v, mul_add, add_assoc] using hfy2
      have hc : (fullCycleType y2 + {oL y v}) + {oL y v + 2 * k} =
          (fullCycleType y + {oL y v + 2 * (k + 1)}) + {oL y v + 2 * k} := by
        calc (fullCycleType y2 + {oL y v}) + {oL y v + 2 * k}
            = (fullCycleType y2 + {oL y v + 2 * k}) + {oL y v} := by abel
          _ = (fullCycleType y1 + {oL y v + 2 * (k + 1)}) + {oL y v} := by rw [h2']
          _ = (fullCycleType y1 + {oL y v}) + {oL y v + 2 * (k + 1)} := by abel
          _ = (fullCycleType y + {oL y v + 2 * k}) + {oL y v + 2 * (k + 1)} := by rw [hfy1]
          _ = (fullCycleType y + {oL y v + 2 * (k + 1)}) + {oL y v + 2 * k} := by abel
      exact add_right_cancel hc
    have hfz' : fullCycleType z' = fullCycleType z + Multiset.replicate (k + 1) 2 := by
      rw [show fullCycleType z' = fullCycleType z2 from fullCycleType_cast hd_eq z2,
        hfz2, hfz1, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    have hxyz' : x' * y' * z' = 1 := by
      change fHom x2 * fHom y2 * fHom z2 = 1
      rw [← map_mul, ← map_mul, hxyz2, map_one]
    have htr' : Transitive x' y' z' := by
      intro i j
      rcases htr2 (fC.symm i) (fC.symm j) with ⟨g, hg, hgj⟩
      refine ⟨fHom g, ?_, by simp [fHom, hgj]⟩
      have hsub : Subgroup.map fHom
          (Subgroup.closure ({x2, y2, z2} : Set (Perm (Fin (d + 2 * k + 2))))) ≤
          Subgroup.closure ({x', y', z'} : Set (Perm (Fin (d + 2 * (k + 1))))) := by
        rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        intro s hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl | rfl
        · exact Subgroup.subset_closure (by left; rfl)
        · exact Subgroup.subset_closure (by right; left; rfl)
        · exact Subgroup.subset_closure (by right; right; rfl)
      exact hsub ⟨g, hg, rfl⟩
    refine ⟨x', y', z', e, fC.injective.comp (hemb_inj.comp he1_inj),
      hxyz', htr', hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      have h1 := (hx1_same a ha).1
      have h2 := hx2_same (e1 a) (hsc_yv1.symm.trans h1)
      have h3 := hx2_same (e1 (y v)) hsc_yv1.symm
      refine ⟨(hsc_fC x2 _ _).mpr (h3.1.symm.trans h2.1), ?_⟩
      rw [hoL_fC, h2.2, hoL_x1_yv]; omega
    · intro a ha
      have h1 := hx1_other a ha
      have hna : ¬ x1.SameCycle (y1 (e1 v)) (e1 a) := fun h => h1.1 (hsc_yv1.trans h)
      have h2 := hx2_other (e1 a) hna
      have h3 := hx2_same (e1 (y v)) hsc_yv1.symm
      refine ⟨fun hsc => h2.1 (h3.1.trans ((hsc_fC x2 _ _).mp hsc)), ?_, ?_⟩
      · rw [hoL_fC, h2.2.1, h1.2.1]
      · intro b hb
        have hnb : ¬ x1.SameCycle (y1 (e1 v)) (e1 b) := fun h => (hx1_other b hb).1 (hsc_yv1.trans h)
        rw [hsc_fC, h2.2.2 (e1 b) hnb, h1.2.2 b hb]
    · intro a ha
      have h1 := (hy1_same a ha).1
      have h2 := hy2_same (e1 a) h1
      refine ⟨(hsc_fC y2 _ _).mpr h2.1, ?_⟩
      rw [hoL_fC, h2.2, hoL_y1_v]; omega
    · intro a ha
      have h1 := hy1_other a ha
      have h2 := hy2_other (e1 a) h1.1
      exact ⟨fun hsc => h2.1 ((hsc_fC y2 _ _).mp hsc), by rw [hoL_fC, h2.2.1, h1.2]⟩
    · intro a hne
      have hne1 : e1 a ≠ e1 v := fun h => hne (he1_inj h)
      change fC (y2 (fC.symm (fC (emb (e1 a))))) = fC (emb (e1 (y a)))
      rw [Equiv.symm_apply_apply, hy2_ne (e1 a) hne1, hy1_ne a hne]
    · have h3 := hx2_same (e1 (y v)) hsc_yv1.symm
      have h4 : y' (e v) = fC (y2 (emb (e1 v))) := by simp [y', e]
      rw [h4]
      have hsc_yv2' : x2.SameCycle (emb (y1 (e1 v))) (y2 (emb (e1 v))) := hsc_yv2
      exact (hsc_fC x2 _ _).mpr (h3.1.symm.trans hsc_yv2')
    · intro a
      have h1 := hz1_all a
      have h2 := hz2_all (e1 a)
      refine ⟨by rw [hoL_fC, h2.1, h1.1], ?_, fun b => by rw [hsc_fC, h2.2.2 (e1 b), h1.2.2 b]⟩
      change fC (z2 (fC.symm (fC (emb (e1 a))))) = fC (emb (e1 (z a)))
      rw [Equiv.symm_apply_apply, h2.2.1, h1.2.1]

/-- Color-swap dual of `iter_whiteLoop`: attach `k` black loops at dart `v`
    (growing the `z`-cycle of `v` by 2, the `x`-cycle of `z⁻¹ v` by 1, adding `k` fixed points to `x`,
    and adding `k` 2-cycles to `y`). -/
private lemma iter_blackLoop (k : ℕ) {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (v : Fin d) :
    ∃ (x' y' z' : Perm (Fin (d + 2 * k))) (e : Fin d → Fin (d + 2 * k)),
      Function.Injective e ∧
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' + {oL x (z⁻¹ v)} = fullCycleType x + {oL x (z⁻¹ v) + k} + Multiset.replicate k 1 ∧
      fullCycleType y' = fullCycleType y + Multiset.replicate k 2 ∧
      fullCycleType z' + {oL z v} = fullCycleType z + {oL z v + 2 * k} ∧
      (∀ a : Fin d, x.SameCycle (z⁻¹ v) a →
        x'.SameCycle (e (z⁻¹ v)) (e a) ∧ oL x' (e a) = oL x (z⁻¹ v) + k) ∧
      (∀ a : Fin d, ¬ x.SameCycle (z⁻¹ v) a →
        ¬ x'.SameCycle (e (z⁻¹ v)) (e a) ∧ oL x' (e a) = oL x a ∧
        (∀ b : Fin d, ¬ x.SameCycle (z⁻¹ v) b → (x'.SameCycle (e a) (e b) ↔ x.SameCycle a b))) ∧
      (∀ a : Fin d, z.SameCycle v a →
        z'.SameCycle (e v) (e a) ∧ oL z' (e a) = oL z v + 2 * k) ∧
      (∀ a : Fin d, ¬ z.SameCycle v a →
        ¬ z'.SameCycle (e v) (e a) ∧ oL z' (e a) = oL z a) ∧
      (∀ a : Fin d, a ≠ v → z'⁻¹ (e a) = e (z⁻¹ a)) ∧
      (∀ a : Fin d, oL y' (e a) = oL y a ∧ y' (e a) = e (y a) ∧
        (∀ b : Fin d, y'.SameCycle (e a) (e b) ↔ y.SameCycle a b)) := by
  rcases iter_whiteLoop k (perm_swap_alg hxyz) (perm_swap_tr htr) v with
    ⟨xs, ys, zs, e, he_inj, hxyzs, htrs, hfxs, hfys, hfzs,
     hxs_same, hxs_other, hys_same, hys_other, hys_ne, _, hzs_all⟩
  refine ⟨xs⁻¹, zs⁻¹, ys⁻¹, e, he_inj, perm_swap_alg hxyzs, perm_swap_tr htrs, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [fullCycleType_inv, oL_inv] using hfxs
  · simpa only [fullCycleType_inv] using hfzs
  · simpa only [fullCycleType_inv, oL_inv] using hfys
  · intro a ha
    have h := hxs_same a ((sameCycle_inv_iff x _ _).mpr ha)
    exact ⟨(sameCycle_inv_iff xs _ _).mpr h.1, by rw [oL_inv, h.2, oL_inv]⟩
  · intro a ha
    have h := hxs_other a (fun hsc => ha ((sameCycle_inv_iff x _ _).mp hsc))
    refine ⟨fun hsc => h.1 ((sameCycle_inv_iff xs _ _).mp hsc), by rw [oL_inv, h.2.1, oL_inv], ?_⟩
    intro b hb
    rw [sameCycle_inv_iff, h.2.2 b (fun hsc => hb ((sameCycle_inv_iff x _ _).mp hsc)), sameCycle_inv_iff]
  · intro a ha
    have h := hys_same a ((sameCycle_inv_iff z _ _).mpr ha)
    exact ⟨(sameCycle_inv_iff ys _ _).mpr h.1, by rw [oL_inv, h.2, oL_inv]⟩
  · intro a ha
    have h := hys_other a (fun hsc => ha ((sameCycle_inv_iff z _ _).mp hsc))
    exact ⟨fun hsc => h.1 ((sameCycle_inv_iff ys _ _).mp hsc), by rw [oL_inv, h.2, oL_inv]⟩
  · intro a hne
    simpa only [inv_inv] using hys_ne a hne
  · intro a
    have h := hzs_all a
    refine ⟨by rw [oL_inv, h.1, oL_inv], ?_, fun b => by rw [sameCycle_inv_iff, h.2.2 b, sameCycle_inv_iff]⟩
    have h2 : zs (e (y a)) = e a := by simpa using (hzs_all (y a)).2.1
    exact (Perm.inv_eq_iff_eq).mpr h2.symm

/-- Base `L = 1` map for `pair_peel_to_s1`: `a = {1 + aw1 + ab1, 1 + aw2 + ab2, 1^(1 + aw1 + aw2 + ab1 + ab2)}`,
    `b = {3 + 2*(aw1 + aw2), 2^(ab1 + ab2)}`, `c = {3 + 2*(ab1 + ab2), 2^(aw1 + aw2)}`. -/
private lemma cycleEdge_base_s1 (aw₁ aw₂ ab₁ ab₂ : ℕ) :
    HasCycleEdge (3 + 2 * (aw₁ + aw₂ + ab₁ + ab₂))
      (1 + aw₁ + ab₁) (1 + aw₂ + ab₂) (1 + aw₁ + aw₂ + ab₁ + ab₂)
      ((3 + 2 * (aw₁ + aw₂)) ::ₘ Multiset.replicate (ab₁ + ab₂) 2)
      ((3 + 2 * (ab₁ + ab₂)) ::ₘ Multiset.replicate (aw₁ + aw₂) 2) := by
  -- Start with d = 3: x = 1, y = (0 1 2), z = (0 2 1) via base_cycle_one + lift_opA!
  rcases base_cycle_one with ⟨x0, y0, z0, hxyz0, htr0, hx0, hy0, hz0, hfx0, hfy0, hfz0, hoL_y0, _, hoL_z0, _⟩
  let t : Perm (Fin 3) := swap (0 : Fin 2).succ 0
  let x1 : Perm (Fin 3) := t * ext0 x0 * t
  let y1 : Perm (Fin 3) := t * ext0 y0
  let z1 : Perm (Fin 3) := ext0 z0 * t
  have hopA := lift_opA hxyz0 htr0 (0 : Fin 2)
  rcases hopA with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy1_sc, _, hz1_sc⟩
  have hxyz1' : x1 * y1 * z1 = 1 := hxyz1
  have htr1' : Transitive x1 y1 z1 := htr1
  have hx1_one : x1 = 1 := by simp [x1, hx0, ext0_one, t]
  have hy1_vals : y1 0 = 1 ∧ y1 1 = 2 ∧ y1 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · change t (ext0 y0 0) = 1; rw [ext0_zero]; simp [t]
    · change t (ext0 y0 (0 : Fin 2).succ) = 2
      rw [ext0_succ, hy0]; decide
    · change t (ext0 y0 (1 : Fin 2).succ) = 0
      rw [ext0_succ, hy0]; decide
  have hz1_inv_vals : z1⁻¹ 0 = 1 ∧ z1⁻¹ 1 = 2 ∧ z1⁻¹ 2 = 0 := by
    have hz1_eq : z1⁻¹ = y1 := by
      have h1 : y1 * z1 = 1 := by
        calc y1 * z1 = 1 * (y1 * z1) := (one_mul _).symm
          _ = x1 * y1 * z1 := by rw [← hx1_one, ← mul_assoc]
          _ = 1 := hxyz1'
      exact (eq_inv_of_mul_eq_one_left h1).symm
    rw [hz1_eq]; exact hy1_vals
  have hfx1_eq : fullCycleType x1 = 1 ::ₘ 1 ::ₘ Multiset.replicate 1 1 := by
    have h : fullCycleType x1 = fullCycleType x0 + {1} := hfx1
    rw [h, hfx0]; rfl
  have hfy1_eq : fullCycleType y1 = {3} := by
    have h : fullCycleType y1 + {oL y0 0} = fullCycleType y0 + {oL y0 0 + 1} := hfy1
    rw [hfy0, hoL_y0] at h
    exact add_right_cancel (by simpa [add_comm] using h : fullCycleType y1 + {2} = {3} + {2})
  have hfz1_eq : fullCycleType z1 = {3} := by
    have h : fullCycleType z1 + {oL z0 0} = fullCycleType z0 + {oL z0 0 + 1} := hfz1
    rw [hfz0, hoL_z0] at h
    exact add_right_cancel (by simpa [add_comm] using h : fullCycleType z1 + {2} = {3} + {2})
  have hy1_sc_all : ∀ a b : Fin 3, y1.SameCycle a b := by
    have h01 : y1.SameCycle 0 1 := ⟨1, by rw [zpow_one]; exact hy1_vals.1⟩
    have h12 : y1.SameCycle 1 2 := ⟨1, by rw [zpow_one]; exact hy1_vals.2.1⟩
    intro a b; fin_cases a <;> fin_cases b
    · exact SameCycle.refl _ _
    · exact h01
    · exact h01.trans h12
    · exact h01.symm
    · exact SameCycle.refl _ _
    · exact h12
    · exact (h01.trans h12).symm
    · exact h12.symm
    · exact SameCycle.refl _ _
  have hz1_sc_all : ∀ a b : Fin 3, z1.SameCycle a b := by
    have hz1_eq : z1⁻¹ = y1 := by
      have h1 : y1 * z1 = 1 := by
        calc y1 * z1 = 1 * (y1 * z1) := (one_mul _).symm
          _ = x1 * y1 * z1 := by rw [← hx1_one, ← mul_assoc]
          _ = 1 := hxyz1'
      exact (eq_inv_of_mul_eq_one_left h1).symm
    intro a b; exact (sameCycle_inv_iff z1 a b).mp (hz1_eq ▸ hy1_sc_all a b)
  have hoL_y1_all : ∀ a : Fin 3, oL y1 a = 3 := by
    intro a
    have h3 : orbSet y1 a = Finset.univ := by ext w; simp [mem_orbSet, hy1_sc_all a w]
    simp [oL, h3]
  have hoL_z1_all : ∀ a : Fin 3, oL z1 a = 3 := by
    intro a
    have h3 : orbSet z1 a = Finset.univ := by ext w; simp [mem_orbSet, hz1_sc_all a w]
    simp [oL, h3]
  -- Step 1: aw1 white loops at dart 2 (y1 2 = 0 -> Face 1)
  rcases iter_whiteLoop aw₁ hxyz1' htr1' (2 : Fin 3) with
    ⟨x2, y2, z2, e2, he2_inj, hxyz2, htr2, hfx2, hfy2, hfz2,
     hx2_same, hx2_other, hy2_same, _, hy2_ne, _, hz2_all⟩
  -- Step 2: aw2 white loops at e2 0 (y2 (e2 0) = e2 1 -> Face 2)
  rcases iter_whiteLoop aw₂ hxyz2 htr2 (e2 0) with
    ⟨x3, y3, z3, e3, he3_inj, hxyz3, htr3, hfx3, hfy3, hfz3,
     hx3_same, hx3_other, hy3_same, _, _, hsc_yv3, hz3_all⟩
  -- Step 3: ab1 black loops at e3 (e2 2) (z3⁻¹ (e3 (e2 2)) = e3 (e2 0) -> Face 1)
  rcases iter_blackLoop ab₁ hxyz3 htr3 (e3 (e2 2)) with
    ⟨x4, y4, z4, e4, he4_inj, hxyz4, htr4, hfx4, hfy4, hfz4,
     hx4_same, hx4_other, hz4_same, _, hz4_ne, hy4_all⟩
  -- Step 4: ab2 black loops at e4 (e3 (e2 0)) (z4⁻¹ (e4 (e3 (e2 0))) = e4 (e3 (e2 1)) -> Face 2)
  rcases iter_blackLoop ab₂ hxyz4 htr4 (e4 (e3 (e2 0))) with
    ⟨x5, y5, z5, e5, _, hxyz5, htr5, hfx5, hfy5, hfz5,
     hx5_same, hx5_other, _, _, _, hy5_all⟩
  -- Check orbit lengths and face separation through steps 1..4
  have hoL_x1_0 : oL x1 0 = 1 := (oL_eq_one_iff x1 0).mpr (by simp [hx1_one])
  have hoL_x1_1 : oL x1 1 = 1 := (oL_eq_one_iff x1 1).mpr (by simp [hx1_one])
  have hnx1_01 : ¬ x1.SameCycle 0 1 := fun h => by
    have := h.eq_of_left (by simp [hx1_one] : x1 0 = 0); exact absurd this (by decide)
  have hy2_e2_0 : y2 (e2 0) = e2 1 := by
    rw [hy2_ne 0 (by decide), hy1_vals.1]
  have hoL_x2_0 : oL x2 (e2 0) = 1 + aw₁ := by
    have h := (hx2_same 0 (by rw [hy1_vals.2.2])).2
    rw [hy1_vals.2.2, hoL_x1_0] at h; exact h
  have hoL_x2_1 : oL x2 (e2 1) = 1 := by
    have h := (hx2_other 1 (by rw [hy1_vals.2.2]; exact hnx1_01)).2.1
    rw [hoL_x1_1] at h; exact h
  have hnx2_01 : ¬ x2.SameCycle (e2 0) (e2 1) := by
    have h := (hx2_other 1 (by rw [hy1_vals.2.2]; exact hnx1_01)).1
    rwa [hy1_vals.2.2] at h
  have hoL_y2_0 : oL y2 (e2 0) = 3 + 2 * aw₁ := by
    have h := (hy2_same 0 (hy1_sc_all 2 0)).2
    rw [hoL_y1_all] at h; exact h
  have hoL_x3_0 : oL x3 (e3 (e2 0)) = 1 + aw₁ := by
    have h := (hx3_other (e2 0) (by rw [hy2_e2_0]; exact fun hsc => hnx2_01 hsc.symm)).2.1
    rw [hoL_x2_0] at h; exact h
  have hoL_x3_1 : oL x3 (e3 (e2 1)) = 1 + aw₂ := by
    have h := (hx3_same (e2 1) (by rw [hy2_e2_0])).2
    rw [hy2_e2_0, hoL_x2_1] at h; exact h
  have hnx3_01 : ¬ x3.SameCycle (e3 (e2 0)) (e3 (e2 1)) := by
    have h := (hx3_other (e2 0) (by rw [hy2_e2_0]; exact fun hsc => hnx2_01 hsc.symm)).1
    rw [hy2_e2_0] at h; exact fun hsc => h hsc.symm
  have hsc_x3_y3 : x3.SameCycle (e3 (e2 1)) (y3 (e3 (e2 0))) := by
    simpa [hy2_e2_0] using hsc_yv3
  have hz3_inv_2 : z3⁻¹ (e3 (e2 2)) = e3 (e2 0) := by
    have h1 : z3 (e3 (e2 0)) = e3 (e2 2) := by
      rw [(hz3_all (e2 0)).2.1, (hz2_all 0).2.1]
      have hz1_0 : z1 0 = 2 := ((Perm.inv_eq_iff_eq).mp hz1_inv_vals.2.2).symm
      rw [hz1_0]
    exact (Perm.inv_eq_iff_eq).mpr h1.symm
  have hz3_inv_0 : z3⁻¹ (e3 (e2 0)) = e3 (e2 1) := by
    have h1 : z3 (e3 (e2 1)) = e3 (e2 0) := by
      rw [(hz3_all (e2 1)).2.1, (hz2_all 1).2.1]
      have hz1_1 : z1 1 = 0 := ((Perm.inv_eq_iff_eq).mp hz1_inv_vals.1).symm
      rw [hz1_1]
    exact (Perm.inv_eq_iff_eq).mpr h1.symm
  have hoL_z3_2 : oL z3 (e3 (e2 2)) = 3 := by
    rw [(hz3_all (e2 2)).1, (hz2_all 2).1, hoL_z1_all]
  have hz3_sc_20 : z3.SameCycle (e3 (e2 2)) (e3 (e2 0)) := by
    rw [(hz3_all (e2 2)).2.2, (hz2_all 2).2.2]; exact hz1_sc_all 2 0
  have hoL_x4_0 : oL x4 (e4 (e3 (e2 0))) = 1 + aw₁ + ab₁ := by
    have h := (hx4_same (e3 (e2 0)) (by rw [hz3_inv_2])).2
    rw [hz3_inv_2, hoL_x3_0] at h; exact h
  have hoL_x4_1 : oL x4 (e4 (e3 (e2 1))) = 1 + aw₂ := by
    have h := (hx4_other (e3 (e2 1)) (by rw [hz3_inv_2]; exact hnx3_01)).2.1
    rw [hoL_x3_1] at h; exact h
  have hnx4_01 : ¬ x4.SameCycle (e4 (e3 (e2 0))) (e4 (e3 (e2 1))) := by
    have h := (hx4_other (e3 (e2 1)) (by rw [hz3_inv_2]; exact hnx3_01)).1
    rwa [hz3_inv_2] at h
  have hsc_x4_y4 : x4.SameCycle (e4 (e3 (e2 1))) (y4 (e4 (e3 (e2 0)))) := by
    rw [(hy4_all (e3 (e2 0))).2.1]
    have hna : ¬ x3.SameCycle (z3⁻¹ (e3 (e2 2))) (e3 (e2 1)) := by rw [hz3_inv_2]; exact hnx3_01
    have hnb : ¬ x3.SameCycle (z3⁻¹ (e3 (e2 2))) (y3 (e3 (e2 0))) := fun h => hna (h.trans hsc_x3_y3.symm)
    exact ((hx4_other (e3 (e2 1)) hna).2.2 (y3 (e3 (e2 0))) hnb).mpr hsc_x3_y3
  have hz4_inv_0 : z4⁻¹ (e4 (e3 (e2 0))) = e4 (e3 (e2 1)) := by
    have hne : e3 (e2 0) ≠ e3 (e2 2) := fun h => by
      have := he2_inj (he3_inj h); exact absurd this (by decide)
    rw [hz4_ne (e3 (e2 0)) hne, hz3_inv_0]
  have hoL_z4_0 : oL z4 (e4 (e3 (e2 0))) = 3 + 2 * ab₁ := by
    have h := (hz4_same (e3 (e2 0)) hz3_sc_20).2
    rw [hoL_z3_2] at h; exact h
  have hoL_x5_0 : oL x5 (e5 (e4 (e3 (e2 0)))) = 1 + aw₁ + ab₁ := by
    have h := (hx5_other (e4 (e3 (e2 0))) (by rw [hz4_inv_0]; exact fun hsc => hnx4_01 hsc.symm)).2.1
    rw [hoL_x4_0] at h; exact h
  have hoL_x5_1 : oL x5 (e5 (e4 (e3 (e2 1)))) = 1 + aw₂ + ab₂ := by
    have h := (hx5_same (e4 (e3 (e2 1))) (by rw [hz4_inv_0])).2
    rw [hz4_inv_0, hoL_x4_1] at h; exact h
  have hnx5_01 : ¬ x5.SameCycle (e5 (e4 (e3 (e2 0)))) (e5 (e4 (e3 (e2 1)))) := by
    have h := (hx5_other (e4 (e3 (e2 0))) (by rw [hz4_inv_0]; exact fun hsc => hnx4_01 hsc.symm)).1
    rw [hz4_inv_0] at h; exact fun hsc => h hsc.symm
  have hsc_x5_y5 : x5.SameCycle (e5 (e4 (e3 (e2 1)))) (y5 (e5 (e4 (e3 (e2 0))))) := by
    rw [(hy5_all (e4 (e3 (e2 0)))).2.1]
    have h := (hx5_same (y4 (e4 (e3 (e2 0)))) (by rw [hz4_inv_0]; exact hsc_x4_y4)).1
    rwa [hz4_inv_0] at h
  -- Compute final fullCycleType x5, y5, z5
  have hfx2_eq : fullCycleType x2 = (1 + aw₁) ::ₘ 1 ::ₘ Multiset.replicate (1 + aw₁) 1 := by
    rw [hy1_vals.2.2, hoL_x1_0, hfx1_eq] at hfx2
    have hcancel : fullCycleType x2 + {1} =
        ((1 + aw₁) ::ₘ 1 ::ₘ Multiset.replicate (1 + aw₁) 1) + {1} := by
      rw [hfx2, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfx3_eq : fullCycleType x3 = (1 + aw₁) ::ₘ (1 + aw₂) ::ₘ Multiset.replicate (1 + aw₁ + aw₂) 1 := by
    rw [hy2_e2_0, hoL_x2_1, hfx2_eq] at hfx3
    have hcancel : fullCycleType x3 + {1} =
        ((1 + aw₁) ::ₘ (1 + aw₂) ::ₘ Multiset.replicate (1 + aw₁ + aw₂) 1) + {1} := by
      rw [hfx3, Multiset.replicate_add (1 + aw₁) aw₂ 1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfx4_eq : fullCycleType x4 =
      (1 + aw₁ + ab₁) ::ₘ (1 + aw₂) ::ₘ Multiset.replicate (1 + aw₁ + aw₂ + ab₁) 1 := by
    rw [hz3_inv_2, hoL_x3_0, hfx3_eq] at hfx4
    have hcancel : fullCycleType x4 + {1 + aw₁} =
        ((1 + aw₁ + ab₁) ::ₘ (1 + aw₂) ::ₘ Multiset.replicate (1 + aw₁ + aw₂ + ab₁) 1) + {1 + aw₁} := by
      rw [hfx4, Multiset.replicate_add (1 + aw₁ + aw₂) ab₁ 1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfx5_eq : fullCycleType x5 =
      (1 + aw₁ + ab₁) ::ₘ (1 + aw₂ + ab₂) ::ₘ Multiset.replicate (1 + aw₁ + aw₂ + ab₁ + ab₂) 1 := by
    rw [hz4_inv_0, hoL_x4_1, hfx4_eq] at hfx5
    have hcancel : fullCycleType x5 + {1 + aw₂} =
        ((1 + aw₁ + ab₁) ::ₘ (1 + aw₂ + ab₂) ::ₘ Multiset.replicate (1 + aw₁ + aw₂ + ab₁ + ab₂) 1) + {1 + aw₂} := by
      rw [hfx5, Multiset.replicate_add (1 + aw₁ + aw₂ + ab₁) ab₂ 1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfy2_eq : fullCycleType y2 = {3 + 2 * aw₁} := by
    rw [hoL_y1_all, hfy1_eq] at hfy2
    exact add_right_cancel (by simpa [add_comm] using hfy2 : fullCycleType y2 + {3} = {3 + 2 * aw₁} + {3})
  have hfy3_eq : fullCycleType y3 = {3 + 2 * (aw₁ + aw₂)} := by
    rw [hoL_y2_0, hfy2_eq] at hfy3
    have hring : 3 + 2 * aw₁ + 2 * aw₂ = 3 + 2 * (aw₁ + aw₂) := by omega
    have hcancel : fullCycleType y3 + {3 + 2 * aw₁} =
        {3 + 2 * (aw₁ + aw₂)} + {3 + 2 * aw₁} := by
      rw [hfy3, hring]; abel
    exact add_right_cancel hcancel
  have hfy5_eq : fullCycleType y5 = (3 + 2 * (aw₁ + aw₂)) ::ₘ Multiset.replicate (ab₁ + ab₂) 2 := by
    rw [hfy5, hfy4, hfy3_eq, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
  have hfz3_eq : fullCycleType z3 = 3 ::ₘ Multiset.replicate (aw₁ + aw₂) 2 := by
    rw [hfz3, hfz2, hfz1_eq, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
  have hfz4_eq : fullCycleType z4 = (3 + 2 * ab₁) ::ₘ Multiset.replicate (aw₁ + aw₂) 2 := by
    rw [hoL_z3_2, hfz3_eq] at hfz4
    have hcancel : fullCycleType z4 + {3} =
        ((3 + 2 * ab₁) ::ₘ Multiset.replicate (aw₁ + aw₂) 2) + {3} := by
      rw [hfz4]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz5_eq : fullCycleType z5 = (3 + 2 * (ab₁ + ab₂)) ::ₘ Multiset.replicate (aw₁ + aw₂) 2 := by
    rw [hoL_z4_0, hfz4_eq] at hfz5
    have hring : 3 + 2 * ab₁ + 2 * ab₂ = 3 + 2 * (ab₁ + ab₂) := by omega
    have hcancel : fullCycleType z5 + {3 + 2 * ab₁} =
        ((3 + 2 * (ab₁ + ab₂)) ::ₘ Multiset.replicate (aw₁ + aw₂) 2) + {3 + 2 * ab₁} := by
      rw [hfz5, hring]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hd_eq : 3 + 2 * aw₁ + 2 * aw₂ + 2 * ab₁ + 2 * ab₂ = 3 + 2 * (aw₁ + aw₂ + ab₁ + ab₂) := by omega
  refine hasCycleEdge_cast hd_eq ⟨x5, y5, z5, e5 (e4 (e3 (e2 0))), hxyz5, htr5,
    hfx5_eq, hfy5_eq, hfz5_eq, hoL_x5_0, ?_, ?_⟩
  · rw [← oL_of_sameCycle hsc_x5_y5, hoL_x5_1]
  · intro hsc; exact hnx5_01 (hsc.trans hsc_x5_y5.symm)

/-- Inductive step for `pair_peel_to_s1`: subdivide the `(f1, f2)`-edge and attach `aw1, aw2` white loops
    to the fresh white vertex and `ab1, ab2` black loops to the fresh black vertex. -/
private lemma cycleEdge_add_pair {d f₁ f₂ s : ℕ} {b c : Multiset ℕ}
    (h : HasCycleEdge d f₁ f₂ s b c) (aw₁ aw₂ ab₁ ab₂ : ℕ) :
    HasCycleEdge (d + 2 + 2 * (aw₁ + aw₂ + ab₁ + ab₂))
      (f₁ + 1 + aw₁ + ab₁) (f₂ + 1 + aw₂ + ab₂) (s + aw₁ + aw₂ + ab₁ + ab₂)
      ((2 + 2 * (aw₁ + aw₂)) ::ₘ (Multiset.replicate (ab₁ + ab₂) 2 + b))
      ((2 + 2 * (ab₁ + ab₂)) ::ₘ (Multiset.replicate (aw₁ + aw₂) 2 + c)) := by
  rcases h with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hxu, hxyu, hnx⟩
  rcases lift_subdiv hxyz htr u hnx with
    ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hoL_x1_u2, hoL_x1_yu2, hnx1_u2_yu2,
     hy1_u2, _, _, hy1_0, hy1_1, hoL_y1_0, hsc_x1_u2_1, hsc_x1_yu2_0, hz1_0, hz1_u2, hoL_z1_0⟩
  let u2 : Fin (d + 2) := u.succ.succ
  let yu2 : Fin (d + 2) := (y u).succ.succ
  let x1 : Perm (Fin (d + 2)) := swap u2 1 * ext0 (ext0 x) * swap yu2 0
  let y1 : Perm (Fin (d + 2)) := ext0 (ext0 y) * swap 0 1
  let z1 : Perm (Fin (d + 2)) := (swap u2 1 * ext0 (ext0 z) * swap u2 1) * swap u2 0
  have hu2_ne0 : u2 ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
  have hu2_ne1 : u2 ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have h01 : (0 : Fin (d + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hfx1_eq : fullCycleType x1 = (f₁ + 1) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate s 1 := by
    rw [hxu, hxyu, hfx] at hfx1
    have hp1 : ({f₁, f₂} : Multiset ℕ) = {f₁} + {f₂} := rfl
    have hp2 : ({f₁ + 1, f₂ + 1} : Multiset ℕ) = {f₁ + 1} + {f₂ + 1} := rfl
    rw [hp1, hp2] at hfx1
    have hc : fullCycleType x1 + ({f₁} + {f₂}) =
        ((f₁ + 1) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate s 1) + ({f₁} + {f₂}) := by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy1_eq : fullCycleType y1 = 2 ::ₘ b := by
    rw [hfy1, hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz1_eq : fullCycleType z1 = 2 ::ₘ c := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  have hoL_x1_u : oL x1 u2 = f₁ + 1 := by rw [hoL_x1_u2, hxu]
  have hoL_x1_yu : oL x1 yu2 = f₂ + 1 := by rw [hoL_x1_yu2, hxyu]
  have hoL_x1_1 : oL x1 1 = f₁ + 1 := by rw [← oL_of_sameCycle hsc_x1_u2_1, hoL_x1_u]
  have hoL_x1_0 : oL x1 0 = f₂ + 1 := by rw [← oL_of_sameCycle hsc_x1_yu2_0, hoL_x1_yu]
  have hnx1_10 : ¬ x1.SameCycle 1 0 := fun h => hnx1_u2_yu2 (hsc_x1_u2_1.trans (h.trans hsc_x1_yu2_0.symm))
  have hy1_sc_01 : y1.SameCycle 0 1 := ⟨1, by rw [zpow_one]; exact hy1_0⟩
  have hz1_sc_0u : z1.SameCycle 0 u2 := ⟨1, by rw [zpow_one]; exact hz1_0⟩
  have hz1_inv_0 : z1⁻¹ 0 = u2 := (Perm.inv_eq_iff_eq).mpr hz1_u2.symm
  have hz1_inv_u2 : z1⁻¹ u2 = 0 := (Perm.inv_eq_iff_eq).mpr hz1_0.symm
  -- Step 1: aw1 white loops at 0 (y1 0 = 1 -> Face 1)
  rcases iter_whiteLoop aw₁ hxyz1 htr1 (0 : Fin (d + 2)) with
    ⟨x2, y2, z2, e2, he2_inj, hxyz2, htr2, hfx2, hfy2, hfz2,
     hx2_same, hx2_other, hy2_same, _, hy2_ne, _, hz2_all⟩
  -- Step 2: aw2 white loops at e2 1 (y2 (e2 1) = e2 0 -> Face 2)
  rcases iter_whiteLoop aw₂ hxyz2 htr2 (e2 1) with
    ⟨x3, y3, z3, e3, he3_inj, hxyz3, htr3, hfx3, hfy3, hfz3,
     hx3_same, hx3_other, hy3_same, _, hy3_ne, _, hz3_all⟩
  -- Step 3: ab1 black loops at e3 (e2 0) (z3⁻¹ (e3 (e2 0)) = e3 (e2 u2) -> Face 1)
  rcases iter_blackLoop ab₁ hxyz3 htr3 (e3 (e2 0)) with
    ⟨x4, y4, z4, e4, he4_inj, hxyz4, htr4, hfx4, hfy4, hfz4,
     hx4_same, hx4_other, hz4_same, _, hz4_ne, hy4_all⟩
  -- Step 4: ab2 black loops at e4 (e3 (e2 u2)) (z4⁻¹ (e4 (e3 (e2 u2))) = e4 (e3 (e2 0)) -> Face 2)
  rcases iter_blackLoop ab₂ hxyz4 htr4 (e4 (e3 (e2 u2))) with
    ⟨x5, y5, z5, e5, _, hxyz5, htr5, hfx5, hfy5, hfz5,
     hx5_same, hx5_other, _, _, _, hy5_all⟩
  -- Track darts through steps 1..4
  have hy2_1 : y2 (e2 1) = e2 0 := by rw [hy2_ne 1 h01.symm, hy1_1]
  have hy2_u2 : y2 (e2 u2) = e2 yu2 := by rw [hy2_ne u2 hu2_ne0, hy1_u2]
  have hoL_x2_u2 : oL x2 (e2 u2) = f₁ + 1 + aw₁ := by
    have h := (hx2_same u2 (by rw [hy1_0]; exact hsc_x1_u2_1.symm)).2
    rw [hy1_0, hoL_x1_1] at h; exact h
  have hoL_x2_0 : oL x2 (e2 0) = f₂ + 1 := by
    have h := (hx2_other 0 (by rw [hy1_0]; exact hnx1_10)).2.1
    rw [hoL_x1_0] at h; exact h
  have hsc_x2_yu_0 : x2.SameCycle (e2 0) (e2 yu2) := by
    have hna : ¬ x1.SameCycle (y1 0) 0 := by rw [hy1_0]; exact hnx1_10
    have hnb : ¬ x1.SameCycle (y1 0) yu2 := fun h => hna (h.trans hsc_x1_yu2_0)
    exact ((hx2_other 0 hna).2.2 yu2 hnb).mpr hsc_x1_yu2_0.symm
  have hnx2_u2_0 : ¬ x2.SameCycle (e2 u2) (e2 0) := by
    have h1 := (hx2_same u2 (by rw [hy1_0]; exact hsc_x1_u2_1.symm)).1
    have h2 := (hx2_other 0 (by rw [hy1_0]; exact hnx1_10)).1
    exact fun hsc => h2 (h1.trans hsc)
  have hoL_y2_1 : oL y2 (e2 1) = 2 + 2 * aw₁ := by
    have h := (hy2_same 1 hy1_sc_01).2
    rw [hoL_y1_0] at h; exact h
  have hy3_u2 : y3 (e3 (e2 u2)) = e3 (e2 yu2) := by
    rw [hy3_ne (e2 u2) (fun h => hu2_ne1 (he2_inj h)), hy2_u2]
  have hoL_x3_u2 : oL x3 (e3 (e2 u2)) = f₁ + 1 + aw₁ := by
    have h := (hx3_other (e2 u2) (by rw [hy2_1]; exact fun hsc => hnx2_u2_0 hsc.symm)).2.1
    rw [hoL_x2_u2] at h; exact h
  have hoL_x3_0 : oL x3 (e3 (e2 0)) = f₂ + 1 + aw₂ := by
    have h := (hx3_same (e2 0) (by rw [hy2_1])).2
    rw [hy2_1, hoL_x2_0] at h; exact h
  have hsc_x3_0_yu : x3.SameCycle (e3 (e2 0)) (e3 (e2 yu2)) := by
    have h := (hx3_same (e2 yu2) (by rw [hy2_1]; exact hsc_x2_yu_0)).1
    rwa [hy2_1] at h
  have hnx3_u2_0 : ¬ x3.SameCycle (e3 (e2 u2)) (e3 (e2 0)) := by
    have h := (hx3_other (e2 u2) (by rw [hy2_1]; exact fun hsc => hnx2_u2_0 hsc.symm)).1
    rw [hy2_1] at h; exact fun hsc => h hsc.symm
  have hz3_inv_0 : z3⁻¹ (e3 (e2 0)) = e3 (e2 u2) := by
    have h1 : z3 (e3 (e2 u2)) = e3 (e2 0) := by
      rw [(hz3_all (e2 u2)).2.1, (hz2_all u2).2.1, hz1_u2]
    exact (Perm.inv_eq_iff_eq).mpr h1.symm
  have hz3_inv_u2 : z3⁻¹ (e3 (e2 u2)) = e3 (e2 0) := by
    have h1 : z3 (e3 (e2 0)) = e3 (e2 u2) := by
      rw [(hz3_all (e2 0)).2.1, (hz2_all 0).2.1, hz1_0]
    exact (Perm.inv_eq_iff_eq).mpr h1.symm
  have hoL_z3_0 : oL z3 (e3 (e2 0)) = 2 := by
    rw [(hz3_all (e2 0)).1, (hz2_all 0).1, hoL_z1_0]
  have hz3_sc_0u : z3.SameCycle (e3 (e2 0)) (e3 (e2 u2)) := by
    rw [(hz3_all (e2 0)).2.2, (hz2_all 0).2.2]; exact hz1_sc_0u
  have hoL_x4_u2 : oL x4 (e4 (e3 (e2 u2))) = f₁ + 1 + aw₁ + ab₁ := by
    have h := (hx4_same (e3 (e2 u2)) (by rw [hz3_inv_0])).2
    rw [hz3_inv_0, hoL_x3_u2] at h; exact h
  have hoL_x4_0 : oL x4 (e4 (e3 (e2 0))) = f₂ + 1 + aw₂ := by
    have h := (hx4_other (e3 (e2 0)) (by rw [hz3_inv_0]; exact hnx3_u2_0)).2.1
    rw [hoL_x3_0] at h; exact h
  have hsc_x4_0_yu : x4.SameCycle (e4 (e3 (e2 0))) (e4 (e3 (e2 yu2))) := by
    have hna : ¬ x3.SameCycle (z3⁻¹ (e3 (e2 0))) (e3 (e2 0)) := by rw [hz3_inv_0]; exact hnx3_u2_0
    have hnb : ¬ x3.SameCycle (z3⁻¹ (e3 (e2 0))) (e3 (e2 yu2)) := fun h => hna (h.trans hsc_x3_0_yu.symm)
    exact ((hx4_other (e3 (e2 0)) hna).2.2 (e3 (e2 yu2)) hnb).mpr hsc_x3_0_yu
  have hnx4_u2_0 : ¬ x4.SameCycle (e4 (e3 (e2 u2))) (e4 (e3 (e2 0))) := by
    have h := (hx4_other (e3 (e2 0)) (by rw [hz3_inv_0]; exact hnx3_u2_0)).1
    rwa [hz3_inv_0] at h
  have hz4_inv_u2 : z4⁻¹ (e4 (e3 (e2 u2))) = e4 (e3 (e2 0)) := by
    have hne : e3 (e2 u2) ≠ e3 (e2 0) := fun h => hu2_ne0 (he2_inj (he3_inj h))
    rw [hz4_ne (e3 (e2 u2)) hne, hz3_inv_u2]
  have hoL_z4_u2 : oL z4 (e4 (e3 (e2 u2))) = 2 + 2 * ab₁ := by
    have h := (hz4_same (e3 (e2 u2)) hz3_sc_0u).2
    rw [hoL_z3_0] at h; exact h
  have hoL_x5_u2 : oL x5 (e5 (e4 (e3 (e2 u2)))) = f₁ + 1 + aw₁ + ab₁ := by
    have h := (hx5_other (e4 (e3 (e2 u2))) (by rw [hz4_inv_u2]; exact fun hsc => hnx4_u2_0 hsc.symm)).2.1
    rw [hoL_x4_u2] at h; exact h
  have hoL_x5_0 : oL x5 (e5 (e4 (e3 (e2 0)))) = f₂ + 1 + aw₂ + ab₂ := by
    have h := (hx5_same (e4 (e3 (e2 0))) (by rw [hz4_inv_u2])).2
    rw [hz4_inv_u2, hoL_x4_0] at h; exact h
  have hsc_x5_0_yu : x5.SameCycle (e5 (e4 (e3 (e2 0)))) (e5 (e4 (e3 (e2 yu2)))) := by
    have h := (hx5_same (e4 (e3 (e2 yu2))) (by rw [hz4_inv_u2]; exact hsc_x4_0_yu)).1
    rwa [hz4_inv_u2] at h
  have hnx5_u2_0 : ¬ x5.SameCycle (e5 (e4 (e3 (e2 u2)))) (e5 (e4 (e3 (e2 0)))) := by
    have h := (hx5_other (e4 (e3 (e2 u2))) (by rw [hz4_inv_u2]; exact fun hsc => hnx4_u2_0 hsc.symm)).1
    rw [hz4_inv_u2] at h; exact fun hsc => h hsc.symm
  have hy5_u2 : y5 (e5 (e4 (e3 (e2 u2)))) = e5 (e4 (e3 (e2 yu2))) := by
    rw [(hy5_all _).2.1, (hy4_all _).2.1, hy3_u2]
  -- Final cycle types
  have hfx2_eq : fullCycleType x2 = (f₁ + 1 + aw₁) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate (s + aw₁) 1 := by
    rw [hy1_0, hoL_x1_1, hfx1_eq] at hfx2
    have hc : fullCycleType x2 + {f₁ + 1} =
        ((f₁ + 1 + aw₁) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate (s + aw₁) 1) + {f₁ + 1} := by
      rw [hfx2, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfx3_eq : fullCycleType x3 =
      (f₁ + 1 + aw₁) ::ₘ (f₂ + 1 + aw₂) ::ₘ Multiset.replicate (s + aw₁ + aw₂) 1 := by
    rw [hy2_1, hoL_x2_0, hfx2_eq] at hfx3
    have hc : fullCycleType x3 + {f₂ + 1} =
        ((f₁ + 1 + aw₁) ::ₘ (f₂ + 1 + aw₂) ::ₘ Multiset.replicate (s + aw₁ + aw₂) 1) + {f₂ + 1} := by
      rw [hfx3, Multiset.replicate_add (s + aw₁) aw₂ 1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfx4_eq : fullCycleType x4 =
      (f₁ + 1 + aw₁ + ab₁) ::ₘ (f₂ + 1 + aw₂) ::ₘ Multiset.replicate (s + aw₁ + aw₂ + ab₁) 1 := by
    rw [hz3_inv_0, hoL_x3_u2, hfx3_eq] at hfx4
    have hc : fullCycleType x4 + {f₁ + 1 + aw₁} =
        ((f₁ + 1 + aw₁ + ab₁) ::ₘ (f₂ + 1 + aw₂) ::ₘ Multiset.replicate (s + aw₁ + aw₂ + ab₁) 1) +
        {f₁ + 1 + aw₁} := by
      rw [hfx4, Multiset.replicate_add (s + aw₁ + aw₂) ab₁ 1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfx5_eq : fullCycleType x5 =
      (f₁ + 1 + aw₁ + ab₁) ::ₘ (f₂ + 1 + aw₂ + ab₂) ::ₘ
      Multiset.replicate (s + aw₁ + aw₂ + ab₁ + ab₂) 1 := by
    rw [hz4_inv_u2, hoL_x4_0, hfx4_eq] at hfx5
    have hc : fullCycleType x5 + {f₂ + 1 + aw₂} =
        ((f₁ + 1 + aw₁ + ab₁) ::ₘ (f₂ + 1 + aw₂ + ab₂) ::ₘ
          Multiset.replicate (s + aw₁ + aw₂ + ab₁ + ab₂) 1) + {f₂ + 1 + aw₂} := by
      rw [hfx5, Multiset.replicate_add (s + aw₁ + aw₂ + ab₁) ab₂ 1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy2_eq : fullCycleType y2 = (2 + 2 * aw₁) ::ₘ b := by
    rw [hoL_y1_0, hfy1_eq] at hfy2
    have hc : fullCycleType y2 + {2} = ((2 + 2 * aw₁) ::ₘ b) + {2} := by
      rw [hfy2]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy3_eq : fullCycleType y3 = (2 + 2 * (aw₁ + aw₂)) ::ₘ b := by
    rw [hoL_y2_1, hfy2_eq] at hfy3
    have hring : 2 + 2 * aw₁ + 2 * aw₂ = 2 + 2 * (aw₁ + aw₂) := by omega
    have hc : fullCycleType y3 + {2 + 2 * aw₁} = ((2 + 2 * (aw₁ + aw₂)) ::ₘ b) + {2 + 2 * aw₁} := by
      rw [hfy3, hring]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy5_eq : fullCycleType y5 = (2 + 2 * (aw₁ + aw₂)) ::ₘ (Multiset.replicate (ab₁ + ab₂) 2 + b) := by
    rw [hfy5, hfy4, hfy3_eq, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
  have hfz3_eq : fullCycleType z3 = 2 ::ₘ (Multiset.replicate (aw₁ + aw₂) 2 + c) := by
    rw [hfz3, hfz2, hfz1_eq, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
  have hfz4_eq : fullCycleType z4 = (2 + 2 * ab₁) ::ₘ (Multiset.replicate (aw₁ + aw₂) 2 + c) := by
    rw [hoL_z3_0, hfz3_eq] at hfz4
    have hc : fullCycleType z4 + {2} =
        ((2 + 2 * ab₁) ::ₘ (Multiset.replicate (aw₁ + aw₂) 2 + c)) + {2} := by
      rw [hfz4]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz5_eq : fullCycleType z5 = (2 + 2 * (ab₁ + ab₂)) ::ₘ (Multiset.replicate (aw₁ + aw₂) 2 + c) := by
    rw [hoL_z4_u2, hfz4_eq] at hfz5
    have hring : 2 + 2 * ab₁ + 2 * ab₂ = 2 + 2 * (ab₁ + ab₂) := by omega
    have hc : fullCycleType z5 + {2 + 2 * ab₁} =
        ((2 + 2 * (ab₁ + ab₂)) ::ₘ (Multiset.replicate (aw₁ + aw₂) 2 + c)) + {2 + 2 * ab₁} := by
      rw [hfz5, hring]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hd_eq : d + 2 + 2 * aw₁ + 2 * aw₂ + 2 * ab₁ + 2 * ab₂ = d + 2 + 2 * (aw₁ + aw₂ + ab₁ + ab₂) := by omega
  refine hasCycleEdge_cast hd_eq ⟨x5, y5, z5, e5 (e4 (e3 (e2 u2))), hxyz5, htr5,
    hfx5_eq, hfy5_eq, hfz5_eq, hoL_x5_u2, ?_, ?_⟩
  · rw [hy5_u2, ← oL_of_sameCycle hsc_x5_0_yu, hoL_x5_0]
  · rw [hy5_u2]; exact fun hsc => hnx5_u2_0 (hsc.trans hsc_x5_0_yu.symm)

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

/-- Base `L = 1` map for `S2_peel` and `1tree_cycle`: `a = {1 + r₀, 1, 1^r₀}`, `b = {2 + 2*r₀}`, `c = {2^(1 + r₀)}`. -/
private lemma cycleEdgeAt_base (r₀ : ℕ) :
    HasCycleEdgeAt (2 + 2 * r₀) (1 + r₀) 1 r₀ (2 + 2 * r₀) 0 (Multiset.replicate (1 + r₀) 2) := by
  rcases base_cycle_one with ⟨x0, y0, z0, hxyz0, htr0, hx0, hy0, hz0, hfx0, hfy0, hfz0, _, hoL_y0_1, _, _⟩
  have hy0_1 : y0 1 = 0 := by simp [hy0]
  have hy0_0 : y0 0 = 1 := by simp [hy0]
  have hoL_x0_0 : oL x0 0 = 1 := (oL_eq_one_iff x0 0).mpr (by simp [hx0])
  have hoL_x0_1 : oL x0 1 = 1 := (oL_eq_one_iff x0 1).mpr (by simp [hx0])
  have hnx0_01 : ¬ x0.SameCycle 0 1 := fun h => by
    have := h.eq_of_left (by simp [hx0] : x0 0 = 0); exact absurd this (by decide)
  have hy0_sc_10 : y0.SameCycle 1 0 := ⟨1, by rw [zpow_one]; exact hy0_1⟩
  rcases iter_whiteLoop r₀ hxyz0 htr0 (1 : Fin 2) with
    ⟨x1, y1, z1, e1, _, hxyz1, htr1, hfx1, hfy1, hfz1,
     hx1_same, hx1_other, hy1_same, _, hy1_ne, _, _⟩
  have hfx1_eq : fullCycleType x1 = (1 + r₀) ::ₘ 1 ::ₘ Multiset.replicate r₀ 1 := by
    rw [hy0_1, hoL_x0_0, hfx0] at hfx1
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at hfx1
    have hc : fullCycleType x1 + {1} = ((1 + r₀) ::ₘ 1 ::ₘ Multiset.replicate r₀ 1) + {1} := by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy1_eq : fullCycleType y1 = (2 + 2 * r₀) ::ₘ 0 := by
    rw [hoL_y0_1, hfy0] at hfy1
    exact add_right_cancel (by simpa [add_comm] using hfy1 : fullCycleType y1 + {2} = {2 + 2 * r₀} + {2})
  have hfz1_eq : fullCycleType z1 = Multiset.replicate (1 + r₀) 2 := by
    rw [hfz1, hfz0, show 1 + r₀ = r₀ + 1 by omega, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]
  refine ⟨x1, y1, z1, e1 0, hxyz1, htr1, hfx1_eq, hfy1_eq, hfz1_eq, ?_, ?_, ?_, ?_⟩
  · have h := (hy1_same 0 hy0_sc_10).2; rw [hoL_y0_1] at h; exact h
  · have h := (hx1_same 0 (by rw [hy0_1])).2; rw [hy0_1, hoL_x0_0] at h; exact h
  · rw [hy1_ne 0 (by decide), hy0_0]
    have h := (hx1_other 1 (by rw [hy0_1]; exact hnx0_01)).2.1; rw [hoL_x0_1] at h; exact h
  · rw [hy1_ne 0 (by decide), hy0_0]
    have h := (hx1_other 1 (by rw [hy0_1]; exact hnx0_01)).1
    rw [hy0_1] at h; exact h

/-- Inductive step for `S2_peel` and `1tree_cycle`: subdivide at `u` and attach `e` white loops on Face 1
    to the fresh white vertex, keeping `u` at degree `w₀` on Face 2. -/
private lemma cycleEdgeAt_add_white {d f₁ f₂ s w₀ : ℕ} {b_rem c : Multiset ℕ}
    (h : HasCycleEdgeAt d f₁ f₂ s w₀ b_rem c) (e_loops : ℕ) :
    HasCycleEdgeAt (d + 2 + 2 * e_loops) (f₁ + 1 + e_loops) (f₂ + 1) (s + e_loops) w₀
      ((2 + 2 * e_loops) ::ₘ b_rem) (Multiset.replicate (1 + e_loops) 2 + c) := by
  rcases h with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hxu, hxyu, hnx⟩
  rcases lift_subdiv hxyz htr u hnx with
    ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hoL_x1_u2, hoL_x1_yu2, hnx1_u2_yu2,
     hy1_u2, hoL_y1_u2, hny1_0_u2, hy1_0, _, hoL_y1_0, hsc_x1_u2_1, _, _, _, _⟩
  let u2 : Fin (d + 2) := u.succ.succ
  let yu2 : Fin (d + 2) := (y u).succ.succ
  let x1 : Perm (Fin (d + 2)) := swap u2 1 * ext0 (ext0 x) * swap yu2 0
  let y1 : Perm (Fin (d + 2)) := ext0 (ext0 y) * swap 0 1
  let z1 : Perm (Fin (d + 2)) := (swap u2 1 * ext0 (ext0 z) * swap u2 1) * swap u2 0
  have hu2_ne0 : u2 ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
  have hfx1_eq : fullCycleType x1 = (f₁ + 1) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate s 1 := by
    rw [hxu, hxyu, hfx] at hfx1
    have hp1 : ({f₁, f₂} : Multiset ℕ) = {f₁} + {f₂} := rfl
    have hp2 : ({f₁ + 1, f₂ + 1} : Multiset ℕ) = {f₁ + 1} + {f₂ + 1} := rfl
    rw [hp1, hp2] at hfx1
    have hc : fullCycleType x1 + ({f₁} + {f₂}) =
        ((f₁ + 1) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate s 1) + ({f₁} + {f₂}) := by
      rw [hfx1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hoL_x1_1 : oL x1 1 = f₁ + 1 := by rw [← oL_of_sameCycle hsc_x1_u2_1, hoL_x1_u2, hxu]
  have hnx1_1_yu2 : ¬ x1.SameCycle 1 yu2 := fun h => hnx1_u2_yu2 (hsc_x1_u2_1.trans h)
  rcases iter_whiteLoop e_loops hxyz1 htr1 (0 : Fin (d + 2)) with
    ⟨x2, y2, z2, e2, _, hxyz2, htr2, hfx2, hfy2, hfz2,
     hx2_same, hx2_other, _, hy2_other, hy2_ne, _, _⟩
  have hfx2_eq : fullCycleType x2 =
      (f₁ + 1 + e_loops) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate (s + e_loops) 1 := by
    rw [hy1_0, hoL_x1_1, hfx1_eq] at hfx2
    have hc : fullCycleType x2 + {f₁ + 1} =
        ((f₁ + 1 + e_loops) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate (s + e_loops) 1) + {f₁ + 1} := by
      rw [hfx2, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy2_eq : fullCycleType y2 = w₀ ::ₘ (2 + 2 * e_loops) ::ₘ b_rem := by
    rw [hoL_y1_0, hfy1, hfy] at hfy2
    have hc : fullCycleType y2 + {2} = (w₀ ::ₘ (2 + 2 * e_loops) ::ₘ b_rem) + {2} := by
      rw [hfy2]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz2_eq : fullCycleType z2 = Multiset.replicate (1 + e_loops) 2 + c := by
    rw [hfz2, hfz1, hfz, show 1 + e_loops = e_loops + 1 by omega, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]; abel
  refine ⟨x2, y2, z2, e2 u2, hxyz2, htr2, hfx2_eq, hfy2_eq, hfz2_eq, ?_, ?_, ?_, ?_⟩
  · have h := (hy2_other u2 hny1_0_u2).2; rw [hoL_y1_u2, hyu] at h; exact h
  · have h := (hx2_same u2 (by rw [hy1_0]; exact hsc_x1_u2_1.symm)).2
    rw [hy1_0, hoL_x1_1] at h; exact h
  · rw [hy2_ne u2 hu2_ne0, hy1_u2]
    have h := (hx2_other yu2 (by rw [hy1_0]; exact hnx1_1_yu2)).2.1
    rw [hoL_x1_yu2, hxyu] at h; exact h
  · rw [hy2_ne u2 hu2_ne0, hy1_u2]
    have h1 := (hx2_same u2 (by rw [hy1_0]; exact hsc_x1_u2_1.symm)).1
    have h2 := (hx2_other yu2 (by rw [hy1_0]; exact hnx1_1_yu2)).1
    exact fun hsc => h2 (h1.trans hsc)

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

/-- C4 WW engine (`L2_WW33`): glue `T₁` at white dart 0 (Face 1) and `T₂` at white dart 2 (Face 2)
    of `base_cycle 2`, yielding `a = {k1 + 2, k2 + 2, 1^(s1 + s2)}`, `b = (w1 + 2) ::ₘ (w2 + 2) ::ₘ (b1 + b2)`,
    `c = 2 ::ₘ 2 ::ₘ (c1 + c2)`. -/
private lemma glue_baseCycle2_WW {d₁ d₂ w₁ w₂ k₁ k₂ : ℕ}
    {b₁ b₂ c₁ c₂ : Multiset ℕ}
    (hk₁ : (w₁ ::ₘ b₁).card + c₁.card - 1 = k₁)
    (hk₂ : (w₂ ::ₘ b₂).card + c₂.card - 1 = k₂)
    (hT₁ : HasMultiTree d₁ (w₁ ::ₘ b₁) c₁)
    (hT₂ : HasMultiTree d₂ (w₂ ::ₘ b₂) c₂) :
    ∃ x y z : Perm (Fin (4 + d₁ + d₂)),
      fullCycleType x = (k₁ + 2) ::ₘ (k₂ + 2) ::ₘ Multiset.replicate ((d₁ - k₁) + (d₂ - k₂)) 1 ∧
      fullCycleType y = (w₁ + 2) ::ₘ (w₂ + 2) ::ₘ (b₁ + b₂) ∧
      fullCycleType z = 2 ::ₘ 2 ::ₘ (c₁ + c₂) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  -- Build base_cycle 2 from base_cycle_one + lift_subdiv at u = 0!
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
     hy2_u2, hoL_y2_u2, hny2_0_u2, hy2_0, _, hoL_y2_0, hsc_x2_u2_1, _, _, _, _⟩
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
  have hfz2_eq : fullCycleType z2 = 2 ::ₘ 2 ::ₘ 0 := by
    have h : fullCycleType z2 = fullCycleType z0 + {2} := hfz2
    rw [h, hfz0]; rfl
  -- Step 1: glue T1 at white dart 0 of base_cycle 2 (y2 0 = 1, on Face 1 of length 2!)
  rcases hT₁ with ⟨x₁, y₁, z₁, g₁, hxyz₁, htr₁, hgoL₁, hfx₁, hfy₁, hfz₁, hyf₁, _⟩
  rw [hk₁] at hgoL₁ hfx₁
  have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw₁_mem with ⟨v₁0, hv₁0⟩
  rcases hyf₁ v₁0 with ⟨v₁, hyv₁_sc, hxv₁_sc⟩
  have hyv₁ : oL y₁ v₁ = w₁ := by rw [← oL_of_sameCycle hyv₁_sc, hv₁0]
  have hxv₁ : oL x₁ (y₁ v₁) = k₁ := by rw [← oL_of_sameCycle hxv₁_sc, hgoL₁]
  let i₁ : Fin (4 + d₁) := finSumFinEquiv (Sum.inl (0 : Fin 4))
  let i₂ : Fin (4 + d₁) := finSumFinEquiv (Sum.inr v₁)
  let j₁ : Fin (4 + d₁) := finSumFinEquiv (Sum.inl (y2 0))
  let j₂ : Fin (4 + d₁) := finSumFinEquiv (Sum.inr (y₁ v₁))
  let xm := permSum x2 x₁ * swap j₁ j₂
  let ym := permSum y2 y₁ * swap i₁ i₂
  let zm := permSum z2 z₁
  have hxyzm : xm * ym * zm = 1 := permSum_glue_alg hxyz2 hxyz₁ 0 v₁
  have htrm : Transitive xm ym zm := permSum_glue_transitive hxyz2 hxyz₁ htr2 htr₁ 0 v₁
  have hnot_ym : ¬ (permSum y2 y₁).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y2 y₁ 0 v₁
  have hnot_xm : ¬ (permSum x2 x₁).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x2 x₁ (y2 0) (y₁ v₁)
  have hoL_x2_1 : oL x2 (y2 0) = 2 := by
    rw [hy2_0, ← oL_of_sameCycle hsc_x2_u2_1, hoL_x2_u2, hoL_x0_0]
  have hfxm : fullCycleType xm = (k₁ + 2) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - k₁) 1 := by
    have h := fullCycleType_mul_swap (permSum x2 x₁) hnot_xm
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx2_eq, hfx₁, hoL_x2_1, hxv₁] at h
    have hp : ({2, k₁} : Multiset ℕ) = {2} + {k₁} := rfl
    rw [hp] at h
    have hc : fullCycleType xm + ({2} + {k₁}) =
        ((k₁ + 2) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - k₁) 1) + ({2} + {k₁}) := by
      rw [h, show 2 + k₁ = k₁ + 2 by omega]; simp only [Multiset.replicate_zero, ← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfym : fullCycleType ym = 2 ::ₘ (w₁ + 2) ::ₘ b₁ := by
    have h := fullCycleType_mul_swap (permSum y2 y₁) hnot_ym
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy2_eq, hfy₁, hoL_y2_0, hyv₁] at h
    have hp : ({2, w₁} : Multiset ℕ) = {2} + {w₁} := rfl
    rw [hp] at h
    have hc : fullCycleType ym + ({2} + {w₁}) = (2 ::ₘ (w₁ + 2) ::ₘ b₁) + ({2} + {w₁}) := by
      rw [h, show 2 + w₁ = w₁ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfzm : fullCycleType zm = 2 ::ₘ 2 ::ₘ c₁ := by
    rw [show zm = permSum z2 z₁ from rfl, permSum_fullCycleType, hfz2_eq, hfz₁]
    simp only [← Multiset.singleton_add]; abel
  -- Step 2: u2 stays untouched at white deg 2 on Face 2 -> glue T2 via glue_cycleEdgeAt_multiTree!
  let u_m : Fin (4 + d₁) := finSumFinEquiv (Sum.inl u2)
  have hny_u2 : ¬ (permSum y2 y₁).SameCycle i₁ u_m := by
    rw [permSum_sameCycle_inl]; exact hny2_0_u2
  have hny_u2_2 : ¬ (permSum y2 y₁).SameCycle i₂ u_m := fun h =>
    permSum_not_sameCycle_lr y2 y₁ u2 v₁ h.symm
  have hym_u2 : ym u_m = finSumFinEquiv (Sum.inl yu2) := by
    have hne1 : u_m ≠ i₁ := fun h => hny_u2 (h ▸ SameCycle.refl _ _)
    have hne2 : u_m ≠ i₂ := fun h => hny_u2_2 (h ▸ SameCycle.refl _ _)
    change permSum y2 y₁ (swap i₁ i₂ u_m) = finSumFinEquiv (Sum.inl yu2)
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl, hy2_u2]
  have hnx_yu2_1 : ¬ (permSum x2 x₁).SameCycle j₁ (ym u_m) := by
    rw [hym_u2, permSum_sameCycle_inl, hy2_0]
    exact fun h => hnx2_u2_yu2 (hsc_x2_u2_1.trans h)
  have hnx_yu2_2 : ¬ (permSum x2 x₁).SameCycle j₂ (ym u_m) := by
    rw [hym_u2]; exact fun h => permSum_not_sameCycle_lr x2 x₁ yu2 (y₁ v₁) h.symm
  have h_edge_m : HasCycleEdgeAt (4 + d₁) (k₁ + 2) 2 (d₁ - k₁) 2 ((w₁ + 2) ::ₘ b₁) (2 ::ₘ 2 ::ₘ c₁) := by
    refine ⟨xm, ym, zm, u_m, hxyzm, htrm, hfxm, hfym, hfzm, ?_, ?_, ?_, ?_⟩
    · rw [oL_mul_swap_other (permSum y2 y₁) hny_u2 hny_u2_2, permSum_oL_inl, hoL_y2_u2, hoL_y0_0]
    · have hsc : xm.SameCycle j₁ u_m :=
        (sameCycle_mul_swap (permSum x2 x₁) hnot_xm u_m).mpr
          (Or.inl ((permSum_sameCycle_inl x2 x₁ (y2 0) u2).mpr (by rw [hy2_0]; exact hsc_x2_u2_1.symm)))
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left (permSum x2 x₁) hnot_xm,
        permSum_oL_inl, permSum_oL_inr, hoL_x2_1, hxv₁]; omega
    · rw [oL_mul_swap_other (permSum x2 x₁) hnx_yu2_1 hnx_yu2_2, hym_u2,
        permSum_oL_inl, hoL_x2_yu2, hoL_x0_y0]
    · intro hsc
      have hsc1 : xm.SameCycle j₁ u_m :=
        (sameCycle_mul_swap (permSum x2 x₁) hnot_xm u_m).mpr
          (Or.inl ((permSum_sameCycle_inl x2 x₁ (y2 0) u2).mpr (by rw [hy2_0]; exact hsc_x2_u2_1.symm)))
      rcases (sameCycle_mul_swap (permSum x2 x₁) hnot_xm (ym u_m)).mp (hsc1.trans hsc) with h | h
      · exact hnx_yu2_1 h
      · exact hnx_yu2_2 h
  rcases glue_cycleEdgeAt_multiTree hk₂ h_edge_m hT₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 2 + k₂ = k₂ + 2 by omega]
  · rw [hfy, show 2 + w₂ = w₂ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz]; simp only [← Multiset.singleton_add]; abel

/-! ### Section 2: `1tree_cycle` (`p < q`, enough 2s in `b` and `c`) -/

private lemma cycleEdgeAt_all_twos (L : ℕ) :
    HasCycleEdgeAt (2 * (L + 1)) (L + 1) (L + 1) 0 2
      (Multiset.replicate L 2) (Multiset.replicate (L + 1) 2) := by
  induction L with
  | zero =>
    simpa using cycleEdgeAt_base 0
  | succ L ih =>
    have hstep := cycleEdgeAt_add_white ih 0
    have hd : 2 * (L + 1) + 2 + 2 * 0 = 2 * (L + 1 + 1) := by omega
    have hrep1 : (2 + 2 * 0) ::ₘ Multiset.replicate L 2 = Multiset.replicate (L + 1) 2 := by
      simp [Multiset.replicate_succ]
    have hrep2 : Multiset.replicate (1 + 0) 2 + Multiset.replicate (L + 1) 2 =
        Multiset.replicate (L + 1 + 1) 2 := by
      rw [← Multiset.replicate_add, show 1 + 0 + (L + 1) = L + 1 + 1 by omega]
    have hc := hasCycleEdgeAt_cast hd hstep
    rw [hrep1, hrep2] at hc
    simpa only [add_zero] using hc

private lemma exists_odd_mem_of_gcd_one {m : Multiset ℕ} (hgcd : m.gcd = 1) :
    ∃ w ∈ m, ¬ 2 ∣ w := by
  by_contra h
  push Not at h
  have hdvd : 2 ∣ m.gcd := Multiset.dvd_gcd.mpr h
  rw [hgcd] at hdvd
  omega

private lemma realizable_1tree_cycle_side {d p q s : ℕ} {b c : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p < q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hb_ge2 : ∀ x ∈ b, 2 ≤ x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : p - 1 ≤ b.count 2) (hc2 : p ≤ c.count 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases multiset_sub_replicate hb2 with ⟨b_rem, hb_eq⟩
  rcases multiset_sub_replicate hc2 with ⟨c_T, hc_eq⟩
  have hbase : HasCycleEdgeAt (2 * p) p p 0 2
      (Multiset.replicate (p - 1) 2) (Multiset.replicate p 2) := by
    have hp1 : p - 1 + 1 = p := by omega
    simpa [hp1] using cycleEdgeAt_all_twos (p - 1)
  have hbr_card : b_rem.card = b.card - (p - 1) := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hct_card : c_T.card = c.card - p := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hbr_sum : b_rem.sum = d - 2 * (p - 1) := by
    have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hct_sum : c_T.sum = d - 2 * p := by
    have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hbr_ge2 : ∀ x ∈ b_rem, 2 ≤ x := fun x hx =>
    hb_ge2 x (hb_eq ▸ Multiset.mem_add.mpr (Or.inr hx))
  have hct_ge2 : ∀ y ∈ c_T, 2 ≤ y := fun y hy =>
    hc_ge2 y (hc_eq ▸ Multiset.mem_add.mpr (Or.inr hy))
  -- Odd elements of b and c remain in b_rem and c_T
  rcases exists_odd_mem_of_gcd_one hbgcd with ⟨w, hw_b, hw_odd⟩
  have hw_ne2 : w ≠ 2 := fun h => hw_odd (by rw [h])
  have hw_br : w ∈ b_rem := by
    rw [hb_eq, Multiset.mem_add] at hw_b
    rcases hw_b with hrep | hmem
    · exact absurd (Multiset.eq_of_mem_replicate hrep) hw_ne2
    · exact hmem
  have hw_ge3 : 3 ≤ w := by have := hbr_ge2 w hw_br; omega
  rcases exists_odd_mem_of_gcd_one hcgcd with ⟨vc, hvc_c, hvc_odd⟩
  have hvc_ct : vc ∈ c_T := by
    rw [hc_eq, Multiset.mem_add] at hvc_c
    rcases hvc_c with hrep | hmem
    · exact absurd (Multiset.eq_of_mem_replicate hrep) (fun h => hvc_odd (by rw [h]))
    · exact hmem
  have hct_pos : 1 ≤ c_T.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hvc_ct)
  have hbr_pos : 1 ≤ b_rem.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hw_br)
  -- Helper: given any root r in b_rem with r >= 3 and tree gcd condition, finish via glue_cycleEdgeAt_multiTree
  have hglue : ∀ r ∈ b_rem, 3 ≤ r →
      (((r - 2) ::ₘ b_rem.erase r) + c_T).gcd *
        (((r - 2) ::ₘ b_rem.erase r).card + c_T.card - 1) ≤ d - 2 * p →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro r hr_mem hr3 hgcd_le
    let b_T : Multiset ℕ := (r - 2) ::ₘ b_rem.erase r
    have hbt_pos : ∀ x ∈ b_T, 0 < x := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · have := hbr_ge2 x (Multiset.mem_of_mem_erase hx'); omega
    have hct_pos_el : ∀ y ∈ c_T, 0 < y := fun y hy => by have := hct_ge2 y hy; omega
    have hbt_sum : b_T.sum = d - 2 * p := by
      have her := Multiset.cons_erase hr_mem
      have h1 := congrArg Multiset.sum her
      simp only [Multiset.sum_cons] at h1
      have : b_T.sum = (r - 2) + (b_rem.erase r).sum := Multiset.sum_cons _ _
      omega
    have hbt_card : b_T.card = b_rem.card := by
      simp [b_T, Multiset.card_erase_of_mem hr_mem]; omega
    have hk_T : b_T.card + c_T.card - 1 = q - p := by
      have : b.card ≥ p - 1 := by
        have := Multiset.count_le_card 2 b; omega
      have : c.card ≥ p := by
        have := Multiset.count_le_card 2 c; omega
      omega
    have hT : HasMultiTree (d - 2 * p) b_T c_T :=
      universal_multiTree _ rfl (by simp [b_T])
        (multiset_ne_zero_of_mem hvc_ct) hbt_pos hct_pos_el hbt_sum hct_sum hgcd_le
    have hres := glue_cycleEdgeAt_multiTree hk_T hbase hT
    have hd_eq : 2 * p + (d - 2 * p) = d := by omega
    rcases realizable_cast hd_eq hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, show p + (q - p) = q by omega, show 0 + (d - 2 * p - (q - p)) = s by omega]
    · rw [hfy, hb_eq, show 2 + (r - 2) = r by omega]
      have her := Multiset.cons_erase hr_mem
      calc r ::ₘ (Multiset.replicate (p - 1) 2 + b_rem.erase r)
          = Multiset.replicate (p - 1) 2 + (r ::ₘ b_rem.erase r) := by
              simp only [← Multiset.singleton_add]; abel
        _ = Multiset.replicate (p - 1) 2 + b_rem := by rw [her]
    · rw [hfz, hc_eq]
  -- Check gcd for root w; if g >= 3 and b_rem.erase w nonempty, swap to w' in b_rem.erase w!
  let bT1 : Multiset ℕ := (w - 2) ::ₘ b_rem.erase w
  set g₁ := (bT1 + c_T).gcd
  have hg₁_odd : ¬ 2 ∣ g₁ := by
    intro h2
    have hdvd_w2 : g₁ ∣ w - 2 :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    have h2w2 : 2 ∣ w - 2 := dvd_trans h2 hdvd_w2
    have : 2 ∣ w := by
      rcases h2w2 with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    exact hw_odd this
  by_cases hok1 : g₁ * (bT1.card + c_T.card - 1) ≤ d - 2 * p
  · exact hglue w hw_br hw_ge3 hok1
  · -- Then g₁ ≥ 3 and b_rem.erase w must be nonempty!
    have hg₁_pos : 0 < g₁ := by
      apply multiset_gcd_pos
        (multiset_ne_zero_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      intro x hx
      rcases Multiset.mem_add.mp hx with hxb | hxc
      · rcases Multiset.mem_cons.mp hxb with rfl | hx'
        · omega
        · have := hbr_ge2 x (Multiset.mem_of_mem_erase hx'); omega
      · have := hct_ge2 x hxc; omega
    have hg₁_ne1 : g₁ ≠ 1 := by
      intro h1; apply hok1; rw [h1, one_mul]
      have hbt_card : bT1.card = b_rem.card := by
        simp [bT1, Multiset.card_erase_of_mem hw_br]; omega
      have : b.card ≥ p - 1 := by have := Multiset.count_le_card 2 b; omega
      have : c.card ≥ p := by have := Multiset.count_le_card 2 c; omega
      omega
    have hg₁_ge3 : 3 ≤ g₁ := by
      have : g₁ ≠ 2 := fun h2 => hg₁_odd (by rw [h2])
      omega
    have hct_dvd_g1 : ∀ y ∈ c_T, g₁ ∣ y := fun y hy =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
    have her_ne : b_rem.erase w ≠ 0 := by
      intro hempty
      apply hok1
      have hbt1_c : bT1.card = 1 := by simp [bT1, hempty]
      have hsum_ge : c_T.card * g₁ ≤ c_T.sum :=
        multiset_sum_ge_mul_card (fun y hy => dvd_le_of_pos (by have := hct_ge2 y hy; omega) (hct_dvd_g1 y hy))
      rw [hbt1_c]
      rw [hct_sum] at hsum_ge
      have : 1 + c_T.card - 1 = c_T.card := by omega
      rw [this, mul_comm]; exact hsum_ge
    rcases Multiset.exists_mem_of_ne_zero her_ne with ⟨w', hw'_er⟩
    have hw'_br : w' ∈ b_rem := Multiset.mem_of_mem_erase hw'_er
    have hw'_dvd_g1 : g₁ ∣ w' :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hw'_er)))
    have hw'_ge3 : 3 ≤ w' := by
      have := dvd_le_of_pos (by have := hbr_ge2 w' hw'_br; omega) hw'_dvd_g1
      omega
    apply hglue w' hw'_br hw'_ge3
    let bT2 : Multiset ℕ := (w' - 2) ::ₘ b_rem.erase w'
    set g₂ := (bT2 + c_T).gcd
    have hw_er2 : w ∈ b_rem.erase w' := erase_mem_swap hw_br hw'_er
    have hg₂_dvd_w : g₂ ∣ w :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hw_er2)))
    have hg₁_dvd_w2 : g₁ ∣ w - 2 :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    have hcop : Nat.Coprime g₁ g₂ := by
      set h := Nat.gcd g₁ g₂
      have hh1 : h ∣ g₁ := Nat.gcd_dvd_left g₁ g₂
      have hh2 : h ∣ g₂ := Nat.gcd_dvd_right g₁ g₂
      have hdw : h ∣ w := dvd_trans hh2 hg₂_dvd_w
      have hdw2 : h ∣ w - 2 := dvd_trans hh1 hg₁_dvd_w2
      have hd2 : h ∣ 2 := by
        have hsub := Nat.dvd_sub hdw hdw2
        rwa [show w - (w - 2) = 2 by omega] at hsub
      have hne2 : h ≠ 2 := fun h2 => hg₁_odd (h2 ▸ hh1)
      have hpos : 0 < h := Nat.gcd_pos_of_pos_left g₂ hg₁_pos
      have hle2 : h ≤ 2 := Nat.le_of_dvd (by omega) hd2
      change h = 1; omega
    have hct_dvd_prod : ∀ y ∈ c_T, g₁ * g₂ ∣ y := fun y hy =>
      hcop.mul_dvd_of_dvd_of_dvd (hct_dvd_g1 y hy)
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
    have hsum_c : c_T.card * (3 * g₂) ≤ d - 2 * p := by
      rw [← hct_sum]
      exact multiset_sum_ge_mul_card (fun y hy => by
        have h1 := dvd_le_of_pos (by have := hct_ge2 y hy; omega) (hct_dvd_prod y hy)
        have h2 : 3 * g₂ ≤ g₁ * g₂ := Nat.mul_le_mul_right g₂ hg₁_ge3
        omega)
    have hbt2_card : bT2.card = b_rem.card := by
      simp [bT2, Multiset.card_erase_of_mem hw'_br]; omega
    have hbr_ge2_card : 2 ≤ b_rem.card := by
      have h1 := Multiset.card_pos.mpr her_ne
      have h2 := Multiset.card_erase_add_one hw_br
      omega
    by_cases hcard2 : b_rem.card = 2
    · have h1 : g₂ * (bT2.card + c_T.card - 1) = g₂ * (c_T.card + 1) := by
        rw [hbt2_card, hcard2, show 2 + c_T.card - 1 = c_T.card + 1 by omega]
      nlinarith only [hsum_c, h1, hct_pos]
    · -- b_rem.card >= 3: all elements of (b_rem.erase w).erase w' are divisible by g1 * g2 >= 3 * g2!
      have hcard3 : 3 ≤ b_rem.card := by omega
      have hbt2_sum : bT2.sum = d - 2 * p := by
        have her := Multiset.cons_erase hw'_br
        have h1 := congrArg Multiset.sum her
        simp only [Multiset.sum_cons] at h1
        have : bT2.sum = (w' - 2) + (b_rem.erase w').sum := Multiset.sum_cons _ _
        omega
      let rest := (b_rem.erase w').erase w
      have hrest_eq : b_rem.erase w' = w ::ₘ rest := (Multiset.cons_erase hw_er2).symm
      have hrest_card : rest.card = b_rem.card - 2 := by
        have h1 := congrArg Multiset.card hrest_eq
        have h2 := Multiset.card_erase_add_one hw'_br
        rw [Multiset.card_cons] at h1; omega
      have hrest_dvd : ∀ x ∈ rest, g₁ * g₂ ∣ x := by
        intro x hx
        have hx_er' : x ∈ b_rem.erase w' := Multiset.mem_of_mem_erase hx
        have hx_er : x ∈ b_rem.erase w := by
          have : (b_rem.erase w').erase w = (b_rem.erase w).erase w' := Multiset.erase_comm _ _ _
          dsimp only [rest] at hx
          rw [this] at hx
          exact Multiset.mem_of_mem_erase hx
        exact hcop.mul_dvd_of_dvd_of_dvd
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx_er))))
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx_er'))))
      have hrest_sum : rest.card * (3 * g₂) ≤ rest.sum :=
        multiset_sum_ge_mul_card (fun x hx => by
          have hx_br : x ∈ b_rem := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)
          have h1 := dvd_le_of_pos (by have := hbr_ge2 x hx_br; omega) (hrest_dvd x hx)
          have h2 : 3 * g₂ ≤ g₁ * g₂ := Nat.mul_le_mul_right g₂ hg₁_ge3
          omega)
      have hw'_sub_ge : g₂ ≤ w' - 2 :=
        dvd_le_of_pos (by omega)
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hw_ge_g2 : g₂ ≤ w := dvd_le_of_pos (by omega) hg₂_dvd_w
      have hsum_b : (w' - 2) + w + rest.sum = d - 2 * p := by
        rw [← hbt2_sum]
        simp only [bT2, Multiset.sum_cons, hrest_eq]
        ring
      have hsum_b_ge : g₂ * (3 * b_rem.card - 4) ≤ d - 2 * p := by
        have h1 : g₂ * (3 * b_rem.card - 4) = g₂ + g₂ + (b_rem.card - 2) * (3 * g₂) := by
          have : 3 * b_rem.card - 4 = 2 + 3 * (b_rem.card - 2) := by omega
          rw [this]; ring
        rw [h1, ← hrest_card]; linarith
      have hfinal : 2 * (g₂ * (bT2.card + c_T.card - 1)) ≤ 2 * (d - 2 * p) := by
        rw [hbt2_card]
        have h2b : 2 * b_rem.card - 1 ≤ 3 * b_rem.card - 4 := by omega
        have h1 : g₂ * (2 * b_rem.card - 1) ≤ d - 2 * p :=
          le_trans (Nat.mul_le_mul_left g₂ h2b) hsum_b_ge
        have h2 : g₂ * (2 * c_T.card) ≤ d - 2 * p := by
          nlinarith only [hsum_c]
        have h3 : 2 * (b_rem.card + c_T.card - 1) ≤ (2 * b_rem.card - 1) + 2 * c_T.card := by omega
        calc 2 * (g₂ * (b_rem.card + c_T.card - 1))
            = g₂ * (2 * (b_rem.card + c_T.card - 1)) := by ring
          _ ≤ g₂ * ((2 * b_rem.card - 1) + 2 * c_T.card) := Nat.mul_le_mul_left g₂ h3
          _ = g₂ * (2 * b_rem.card - 1) + g₂ * (2 * c_T.card) := by ring
          _ ≤ (d - 2 * p) + (d - 2 * p) := add_le_add h1 h2
          _ = 2 * (d - 2 * p) := by ring
      exact Nat.le_of_mul_le_mul_left hfinal (by omega)

private lemma realizable_1tree_cycle {d p q s : ℕ} {b c : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p < q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hb_ge2 : ∀ x ∈ b, 2 ≤ x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hcond : (p - 1 ≤ b.count 2 ∧ p ≤ c.count 2) ∨ (p - 1 ≤ c.count 2 ∧ p ≤ b.count 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hcond with ⟨hb2, hc2⟩ | ⟨hc2, hb2⟩
  · exact realizable_1tree_cycle_side hp3 hpq hd hcard hb_ge2 hc_ge2 hbsum hcsum hbgcd hcgcd hb2 hc2
  · exact realizable_swap (realizable_1tree_cycle_side hp3 hpq hd (by omega) hc_ge2 hb_ge2
      hcsum hbsum hcgcd hbgcd hc2 hb2)

/-! ### Section 3: Class 3 (`o(b) = 1` and `o(c) = 1`) via `pair_peel_to_s1` and `S2_peel` -/

/-- Distribute `aw` white loops and `ab` black loops across `(rem1, rem2)` face budgets
    when building a `2L`-cycle from `cycleEdge_base_s1` + `cycleEdge_add_pair`. -/
private lemma pair_peel_build (pairs : List (ℕ × ℕ)) :
    ∀ {d f₁ f₂ s rem₁ rem₂ : ℕ} {b c : Multiset ℕ},
    (pairs.map (fun p => p.1 + p.2)).sum = rem₁ + rem₂ →
    HasCycleEdge d f₁ f₂ s b c →
    HasCycleEdge (d + 2 * pairs.length + 2 * (rem₁ + rem₂))
      (f₁ + pairs.length + rem₁) (f₂ + pairs.length + rem₂) (s + (rem₁ + rem₂))
      ((pairs.map (fun p => 2 + 2 * p.1) : Multiset ℕ) +
        Multiset.replicate (pairs.map Prod.snd).sum 2 + b)
      ((pairs.map (fun p => 2 + 2 * p.2) : Multiset ℕ) +
        Multiset.replicate (pairs.map Prod.fst).sum 2 + c) := by
  induction pairs with
  | nil =>
    intro d f₁ f₂ s rem₁ rem₂ b c hsum h0
    have hr1 : rem₁ = 0 := by simp at hsum; omega
    have hr2 : rem₂ = 0 := by simp at hsum; omega
    subst hr1; subst hr2
    simpa using h0
  | cons hd tl ih =>
    intro d f₁ f₂ s rem₁ rem₂ b c hsum h0
    rcases hd with ⟨aw, ab⟩
    have hsum' : aw + ab + (tl.map (fun p => p.1 + p.2)).sum = rem₁ + rem₂ := by
      simpa [List.map_cons, List.sum_cons, add_assoc] using hsum
    let aw₁ := min aw rem₁
    let aw₂ := aw - aw₁
    let ab₁ := min ab (rem₁ - aw₁)
    let ab₂ := ab - ab₁
    have haw : aw₁ + aw₂ = aw := by dsimp only [aw₁, aw₂]; omega
    have hab : ab₁ + ab₂ = ab := by dsimp only [ab₁, ab₂]; omega
    have hle1 : aw₁ + ab₁ ≤ rem₁ := by dsimp only [aw₁, ab₁]; omega
    have hle2 : aw₂ + ab₂ ≤ rem₂ := by dsimp only [aw₁, aw₂, ab₁, ab₂]; omega
    have hstep := cycleEdge_add_pair h0 aw₁ aw₂ ab₁ ab₂
    have hrem : (tl.map (fun p => p.1 + p.2)).sum = (rem₁ - (aw₁ + ab₁)) + (rem₂ - (aw₂ + ab₂)) := by
      omega
    have hres := ih hrem hstep
    have hd_eq : d + 2 + 2 * (aw₁ + aw₂ + ab₁ + ab₂) + 2 * tl.length +
        2 * (rem₁ - (aw₁ + ab₁) + (rem₂ - (aw₂ + ab₂))) =
        d + 2 * (tl.length + 1) + 2 * (rem₁ + rem₂) := by omega
    have hf1_eq : f₁ + 1 + aw₁ + ab₁ + tl.length + (rem₁ - (aw₁ + ab₁)) =
        f₁ + (tl.length + 1) + rem₁ := by omega
    have hf2_eq : f₂ + 1 + aw₂ + ab₂ + tl.length + (rem₂ - (aw₂ + ab₂)) =
        f₂ + (tl.length + 1) + rem₂ := by omega
    have hs_eq : s + aw₁ + aw₂ + ab₁ + ab₂ + (rem₁ - (aw₁ + ab₁) + (rem₂ - (aw₂ + ab₂))) =
        s + (rem₁ + rem₂) := by omega
    have hb_eq : ((tl.map (fun p => 2 + 2 * p.1) : List ℕ) : Multiset ℕ) +
        Multiset.replicate (tl.map Prod.snd).sum 2 +
        ((2 + 2 * (aw₁ + aw₂)) ::ₘ (Multiset.replicate (ab₁ + ab₂) 2 + b)) =
        ((( (aw, ab) :: tl).map (fun p => 2 + 2 * p.1) : List ℕ) : Multiset ℕ) +
        Multiset.replicate (((aw, ab) :: tl).map Prod.snd).sum 2 + b := by
      rw [List.map_cons, List.map_cons, List.sum_cons, multiset_coe_cons_eq, haw, hab,
        Multiset.replicate_add]
      simp only [← Multiset.singleton_add]; abel
    have hc_eq : ((tl.map (fun p => 2 + 2 * p.2) : List ℕ) : Multiset ℕ) +
        Multiset.replicate (tl.map Prod.fst).sum 2 +
        ((2 + 2 * (ab₁ + ab₂)) ::ₘ (Multiset.replicate (aw₁ + aw₂) 2 + c)) =
        ((( (aw, ab) :: tl).map (fun p => 2 + 2 * p.2) : List ℕ) : Multiset ℕ) +
        Multiset.replicate (((aw, ab) :: tl).map Prod.fst).sum 2 + c := by
      rw [List.map_cons, List.map_cons, List.sum_cons, multiset_coe_cons_eq, haw, hab,
        Multiset.replicate_add]
      simp only [← Multiset.singleton_add]; abel
    have hcast := hasCycleEdge_cast hd_eq hres
    rw [hf1_eq, hf2_eq, hs_eq, hb_eq, hc_eq] at hcast
    simpa [List.length_cons] using hcast

/-- Extract the unique odd element from a multiset `m` with `(m.filter (fun n => n % 2 = 1)).card = 1`. -/
private lemma extract_unique_odd {m : Multiset ℕ} (hge2 : ∀ x ∈ m, 2 ≤ x)
    (hodd1 : (m.filter (fun n => n % 2 = 1)).card = 1) :
    ∃ (w : ℕ) (ev : Multiset ℕ),
      m = w ::ₘ ev ∧ 3 ≤ w ∧ w % 2 = 1 ∧ (∀ x ∈ ev, 2 ≤ x ∧ x % 2 = 0) := by
  have hfilt_ne : m.filter (fun n => n % 2 = 1) ≠ 0 := by
    intro h0; rw [h0] at hodd1; simp at hodd1
  rcases Multiset.exists_mem_of_ne_zero hfilt_ne with ⟨w, hw_f⟩
  rw [Multiset.mem_filter] at hw_f
  rcases hw_f with ⟨hw_m, hw_odd⟩
  refine ⟨w, m.erase w, (Multiset.cons_erase hw_m).symm, by have := hge2 w hw_m; omega, hw_odd, ?_⟩
  intro x hx
  have hx_m : x ∈ m := Multiset.mem_of_mem_erase hx
  refine ⟨hge2 x hx_m, ?_⟩
  by_contra hne
  have hx_odd : x % 2 = 1 := by omega
  have h1 : (m.filter (fun n => n % 2 = 1)) = w ::ₘ ((m.erase w).filter (fun n => n % 2 = 1)) := by
    have heq : m = w ::ₘ m.erase w := (Multiset.cons_erase hw_m).symm
    conv_lhs => rw [heq]
    exact Multiset.filter_cons_of_pos (m.erase w) (show (fun n => n % 2 = 1) w from hw_odd)
  have hx_f2 : x ∈ (m.erase w).filter (fun n => n % 2 = 1) := Multiset.mem_filter.mpr ⟨hx, hx_odd⟩
  have hcard_ge2 : 2 ≤ (m.filter (fun n => n % 2 = 1)).card := by
    rw [h1, Multiset.card_cons]
    have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hx_f2)
    omega
  omega

private lemma multiset_even_half_sum {ev : Multiset ℕ} (hev : ∀ x ∈ ev, 2 ≤ x ∧ x % 2 = 0) :
    2 * (ev.map (fun x => (x - 2) / 2)).sum + 2 * ev.card = ev.sum := by
  induction ev using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hev a (Multiset.mem_cons_self _ _)
    have hs : ∀ x ∈ s, 2 ≤ x ∧ x % 2 = 0 := fun x hx => hev x (Multiset.mem_cons_of_mem hx)
    have ihs := ih hs
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

private lemma multiset_even_count_ge4_le {ev : Multiset ℕ} (hev : ∀ x ∈ ev, 2 ≤ x ∧ x % 2 = 0) :
    ev.card ≤ ev.count 2 + (ev.map (fun x => (x - 2) / 2)).sum := by
  induction ev using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hev a (Multiset.mem_cons_self _ _)
    have hs : ∀ x ∈ s, 2 ≤ x ∧ x % 2 = 0 := fun x hx => hev x (Multiset.mem_cons_of_mem hx)
    have ihs := ih hs
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons]
    by_cases ha2 : a = 2
    · subst ha2; simp; omega
    · have : 1 ≤ (a - 2) / 2 := by omega
      simp [Ne.symm ha2]; omega

/-- Subcase 3a (`L ≤ p`): `pair_peel_to_s1` realizes Class 3 unconditionally via `cycleEdge_base_s1` + `pair_peel_build`. -/
private lemma realizable_class3_pair_peel {d p q s w v kW kB L : ℕ}
    {b c b_ev c_ev : Multiset ℕ}
    (hpq : p ≤ q) (hs3 : 3 ≤ s) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q) (hab : s + 2 ≤ b.card) (hbc : b.card ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb_eq : b = w ::ₘ b_ev) (hc_eq : c = v ::ₘ c_ev)
    (hw3 : 3 ≤ w) (hw_odd : w % 2 = 1) (hv3 : 3 ≤ v) (hv_odd : v % 2 = 1)
    (hbev : ∀ x ∈ b_ev, 2 ≤ x ∧ x % 2 = 0) (hcev : ∀ y ∈ c_ev, 2 ≤ y ∧ y % 2 = 0)
    (hkW : 2 * kW + 1 = d - 2 * b.card) (hkB : 2 * kB + 1 = d - 2 * c.card)
    (hL : L = b.card - kB) (hLp : L ≤ p) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hkWkB : kW + kB = s - 1 := by omega
  have hL_c : L = c.card - kW := by omega
  have hL_ge3 : 3 ≤ L := by omega
  have hbev_half := multiset_even_half_sum hbev
  have hcev_half := multiset_even_half_sum hcev
  have hbev_card : b_ev.card = b.card - 1 := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hcev_card : c_ev.card = c.card - 1 := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hbev_sum : b_ev.sum + w = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hcev_sum : c_ev.sum + v = d := by
    have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hsum_ew : (b_ev.map (fun x => (x - 2) / 2)).sum + (w - 3) / 2 = kW := by omega
  have hsum_ec : (c_ev.map (fun y => (y - 2) / 2)).sum + (v - 3) / 2 = kB := by omega
  -- Both b_ev and c_ev have plenty of 2s: b_ev.count 2 >= kB and c_ev.count 2 >= kW!
  have hb_ev_c2 : kB ≤ b_ev.count 2 := by
    have h1 := multiset_even_count_ge4_le hbev; omega
  have hc_ev_c2 : kW ≤ c_ev.count 2 := by
    have h1 := multiset_even_count_ge4_le hcev; omega
  rcases multiset_sub_replicate hb_ev_c2 with ⟨b_cyc, hb_ev_eq⟩
  rcases multiset_sub_replicate hc_ev_c2 with ⟨c_cyc, hc_ev_eq⟩
  have hbcyc_card : b_cyc.card = L - 1 := by
    have := congrArg Multiset.card hb_ev_eq; simp at this; omega
  have hccyc_card : c_cyc.card = L - 1 := by
    have := congrArg Multiset.card hc_ev_eq; simp at this; omega
  have hbcyc_ev : ∀ x ∈ b_cyc, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
    hbev x (hb_ev_eq ▸ Multiset.mem_add.mpr (Or.inr hx))
  have hccyc_ev : ∀ y ∈ c_cyc, 2 ≤ y ∧ y % 2 = 0 := fun y hy =>
    hcev y (hc_ev_eq ▸ Multiset.mem_add.mpr (Or.inr hy))
  have hbcyc_half : (b_cyc.map (fun x => (x - 2) / 2)).sum + (w - 3) / 2 = kW := by
    have h1 := congrArg (fun m => (m.map (fun x => (x - 2) / 2)).sum) hb_ev_eq
    simp at h1; omega
  have hccyc_half : (c_cyc.map (fun y => (y - 2) / 2)).sum + (v - 3) / 2 = kB := by
    have h1 := congrArg (fun m => (m.map (fun y => (y - 2) / 2)).sum) hc_ev_eq
    simp at h1; omega
  -- Build lists of loop counts of equal length L - 1 and zip them
  let lb : List ℕ := b_cyc.toList.map (fun x => (x - 2) / 2)
  let lc : List ℕ := c_cyc.toList.map (fun y => (y - 2) / 2)
  have hlb_len : lb.length = L - 1 := by simp [lb, hbcyc_card]
  have hlc_len : lc.length = L - 1 := by simp [lc, hccyc_card]
  have hlb_sum : lb.sum + (w - 3) / 2 = kW := by
    have : lb.sum = (b_cyc.map (fun x => (x - 2) / 2)).sum := by
      have h1 : (lb : Multiset ℕ) = b_cyc.map (fun x => (x - 2) / 2) := by
        rw [← Multiset.coe_toList b_cyc]; rfl
      rw [← Multiset.sum_coe, h1]
    omega
  have hlc_sum : lc.sum + (v - 3) / 2 = kB := by
    have : lc.sum = (c_cyc.map (fun y => (y - 2) / 2)).sum := by
      have h1 : (lc : Multiset ℕ) = c_cyc.map (fun y => (y - 2) / 2) := by
        rw [← Multiset.coe_toList c_cyc]; rfl
      rw [← Multiset.sum_coe, h1]
    omega
  let pairs : List (ℕ × ℕ) := lb.zip lc
  have hpairs_len : pairs.length = L - 1 := by simp [pairs, hlb_len, hlc_len]
  have hpairs_fst : pairs.map Prod.fst = lb := List.map_fst_zip (by omega : lb.length ≤ lc.length)
  have hpairs_snd : pairs.map Prod.snd = lc := List.map_snd_zip (by omega : lc.length ≤ lb.length)
  have hpairs_sum : (pairs.map (fun p => p.1 + p.2)).sum = lb.sum + lc.sum := by
    have hgen : ∀ l : List (ℕ × ℕ),
        (l.map (fun p => p.1 + p.2)).sum = (l.map Prod.fst).sum + (l.map Prod.snd).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl iht => simp [iht]; omega
    rw [hgen pairs, hpairs_fst, hpairs_snd]
  -- Split base loops (w - 3)/2 and (v - 3)/2 against total face budgets (p - L, q - L)
  have htot_eq : (p - L) + (q - L) = kW + kB := by
    clear * - hLp hpq hcard hab hbc hkWkB hL hL_c
    omega
  obtain ⟨aw₁, aw₂, ab₁, ab₂, haw0, hab0, hle1, hle2⟩ :
      ∃ aw₁ aw₂ ab₁ ab₂ : ℕ,
        aw₁ + aw₂ = (w - 3) / 2 ∧ ab₁ + ab₂ = (v - 3) / 2 ∧
        aw₁ + ab₁ ≤ p - L ∧ aw₂ + ab₂ ≤ q - L := by
    refine ⟨min ((w - 3) / 2) (p - L), (w - 3) / 2 - min ((w - 3) / 2) (p - L),
      min ((v - 3) / 2) ((p - L) - min ((w - 3) / 2) (p - L)),
      (v - 3) / 2 - min ((v - 3) / 2) ((p - L) - min ((w - 3) / 2) (p - L)),
      by omega, by omega, by omega, ?_⟩
    clear * - hlb_sum hlc_sum htot_eq
    omega
  have hbase := cycleEdge_base_s1 aw₁ aw₂ ab₁ ab₂
  have hrem_sum : (pairs.map (fun p => p.1 + p.2)).sum =
      ((p - L) - (aw₁ + ab₁)) + ((q - L) - (aw₂ + ab₂)) := by
    rw [hpairs_sum]
    clear * - hlb_sum hlc_sum haw0 hab0 hle1 hle2 htot_eq
    omega
  have hbuilt := pair_peel_build pairs hrem_sum hbase
  have hd_eq : 3 + 2 * (aw₁ + aw₂ + ab₁ + ab₂) + 2 * pairs.length +
      2 * ((p - L) - (aw₁ + ab₁) + ((q - L) - (aw₂ + ab₂))) = d := by
    rw [hpairs_len]
    clear * - hle1 hle2 hLp hpq hd hs3 hcard hL hL_c hkWkB hL_ge3
    omega
  rcases hasCycleEdge_toRealizable (hasCycleEdge_cast hd_eq hbuilt) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hpairs_len,
      show 1 + aw₁ + ab₁ + (L - 1) + (p - L - (aw₁ + ab₁)) = p by clear * - hle1 hLp hL_ge3; omega,
      show 1 + aw₂ + ab₂ + (L - 1) + (q - L - (aw₂ + ab₂)) = q by clear * - hle2 hLp hpq hL_ge3; omega,
      show 1 + aw₁ + aw₂ + ab₁ + ab₂ + (p - L - (aw₁ + ab₁) + (q - L - (aw₂ + ab₂))) = s by
        clear * - hle1 hle2 hLp hpq hd hs3 hcard hkWkB hL hL_c hL_ge3; omega]
  · have hmap_b : ((pairs.map (fun p => 2 + 2 * p.1) : List ℕ) : Multiset ℕ) = b_cyc := by
      have h1 : pairs.map (fun p => 2 + 2 * p.1) = lb.map (fun e => 2 + 2 * e) := by
        rw [← hpairs_fst, List.map_map]; rfl
      rw [h1]
      have h2 : lb.map (fun e => 2 + 2 * e) = b_cyc.toList := by
        simp only [lb, List.map_map]
        conv_rhs => rw [← List.map_id b_cyc.toList]
        apply List.map_congr_left
        intro a ha
        have ha' := hbcyc_ev a (Multiset.mem_toList.mp ha)
        change 2 + 2 * ((a - 2) / 2) = a; omega
      rw [h2, Multiset.coe_toList]
    rw [hfy, hmap_b, hpairs_snd, hb_eq, hb_ev_eq,
      show 3 + 2 * (aw₁ + aw₂) = w by omega]
    have hrep : Multiset.replicate lc.sum 2 + Multiset.replicate (ab₁ + ab₂) 2 =
        Multiset.replicate kB 2 := by
      rw [← Multiset.replicate_add, show lc.sum + (ab₁ + ab₂) = kB by omega]
    calc b_cyc + Multiset.replicate lc.sum 2 + (w ::ₘ Multiset.replicate (ab₁ + ab₂) 2)
        = w ::ₘ (Multiset.replicate lc.sum 2 + Multiset.replicate (ab₁ + ab₂) 2 + b_cyc) := by
            simp only [← Multiset.singleton_add]; abel
      _ = w ::ₘ (Multiset.replicate kB 2 + b_cyc) := by rw [hrep]
  · have hmap_c : ((pairs.map (fun p => 2 + 2 * p.2) : List ℕ) : Multiset ℕ) = c_cyc := by
      have h1 : pairs.map (fun p => 2 + 2 * p.2) = lc.map (fun e => 2 + 2 * e) := by
        rw [← hpairs_snd, List.map_map]; rfl
      rw [h1]
      have h2 : lc.map (fun e => 2 + 2 * e) = c_cyc.toList := by
        simp only [lc, List.map_map]
        conv_rhs => rw [← List.map_id c_cyc.toList]
        apply List.map_congr_left
        intro a ha
        have ha' := hccyc_ev a (Multiset.mem_toList.mp ha)
        change 2 + 2 * ((a - 2) / 2) = a; omega
      rw [h2, Multiset.coe_toList]
    rw [hfz, hmap_c, hpairs_fst, hc_eq, hc_ev_eq,
      show 3 + 2 * (ab₁ + ab₂) = v by omega]
    have hrep : Multiset.replicate lb.sum 2 + Multiset.replicate (aw₁ + aw₂) 2 =
        Multiset.replicate kW 2 := by
      rw [← Multiset.replicate_add, show lb.sum + (aw₁ + aw₂) = kW by omega]
    calc c_cyc + Multiset.replicate lb.sum 2 + (v ::ₘ Multiset.replicate (aw₁ + aw₂) 2)
        = v ::ₘ (Multiset.replicate lb.sum 2 + Multiset.replicate (aw₁ + aw₂) 2 + c_cyc) := by
            simp only [← Multiset.singleton_add]; abel
      _ = v ::ₘ (Multiset.replicate kW 2 + c_cyc) := by rw [hrep]

/-- Build a `HasCycleEdgeAt` map with root white degree `2 + 2 * r₀` and non-root white vertices `S`
    (all even `≥ 2`), all on Face 1 with black degrees all `2`. -/
private lemma cycleEdgeAt_build_even (S : List ℕ) :
    ∀ {d f₁ f₂ s w₀ : ℕ} {b_rem c : Multiset ℕ},
    (∀ x ∈ S, 2 ≤ x ∧ x % 2 = 0) →
    HasCycleEdgeAt d f₁ f₂ s w₀ b_rem c →
    HasCycleEdgeAt (d + S.sum) (f₁ + (S.map (· / 2)).sum) (f₂ + S.length)
      (s + (S.map (fun x => (x - 2) / 2)).sum) w₀
      ((S : Multiset ℕ) + b_rem) (Multiset.replicate (S.map (· / 2)).sum 2 + c) := by
  induction S with
  | nil => intro d f₁ f₂ s w₀ b_rem c _ h0; simpa using h0
  | cons a tl ih =>
    intro d f₁ f₂ s w₀ b_rem c hS h0
    have ha := hS a (List.mem_cons.mpr (Or.inl rfl))
    have htl : ∀ x ∈ tl, 2 ≤ x ∧ x % 2 = 0 := fun x hx => hS x (List.mem_cons.mpr (Or.inr hx))
    have hstep := cycleEdgeAt_add_white h0 ((a - 2) / 2)
    have hres := ih htl hstep
    have ha_eq : 2 + 2 * ((a - 2) / 2) = a := by omega
    have ha_half : 1 + (a - 2) / 2 = a / 2 := by omega
    have hd_eq : d + 2 + 2 * ((a - 2) / 2) + tl.sum = d + (a :: tl).sum := by
      simp [List.sum_cons]; omega
    have hf1_eq : f₁ + 1 + (a - 2) / 2 + (tl.map (· / 2)).sum =
        f₁ + ((a :: tl).map (· / 2)).sum := by
      simp [List.map_cons, List.sum_cons]; omega
    have hf2_eq : f₂ + 1 + tl.length = f₂ + (a :: tl).length := by
      simp [List.length_cons]; omega
    have hs_eq : s + (a - 2) / 2 + (tl.map (fun x => (x - 2) / 2)).sum =
        s + ((a :: tl).map (fun x => (x - 2) / 2)).sum := by
      simp [List.map_cons, List.sum_cons]; omega
    have hb_eq : (tl : Multiset ℕ) + ((2 + 2 * ((a - 2) / 2)) ::ₘ b_rem) =
        ((a :: tl : List ℕ) : Multiset ℕ) + b_rem := by
      rw [ha_eq, multiset_coe_cons_eq]; simp only [← Multiset.singleton_add]; abel
    have hc_eq : Multiset.replicate (tl.map (· / 2)).sum 2 +
        (Multiset.replicate (1 + (a - 2) / 2) 2 + c) =
        Multiset.replicate ((a :: tl).map (· / 2)).sum 2 + c := by
      rw [ha_half, List.map_cons, List.sum_cons, Multiset.replicate_add]
      abel
    have hcast := hasCycleEdgeAt_cast hd_eq hres
    rw [hf1_eq, hf2_eq, hs_eq, hb_eq, hc_eq] at hcast
    exact hcast

/-- Greedy selector for `S2_peel`: adds `x` to `S` whenever `x / 2 ≤ cap`, else puts `x` in `rest`. -/
private def greedyEven : ℕ → List ℕ → List ℕ × List ℕ
  | _, [] => ([], [])
  | cap, x :: xs =>
    if x / 2 ≤ cap then
      let r := greedyEven (cap - x / 2) xs
      (x :: r.1, r.2)
    else
      let r := greedyEven cap xs
      (r.1, x :: r.2)

private lemma greedyEven_spec (L : List ℕ) :
    ∀ cap : ℕ,
      let r := greedyEven cap L
      (r.1 ++ r.2).Perm L ∧
      (r.1.map (· / 2)).sum ≤ cap ∧
      (∀ x ∈ r.2, cap - (r.1.map (· / 2)).sum < x / 2) := by
  induction L with
  | nil => intro cap; simp [greedyEven]
  | cons x xs ih =>
    intro cap
    simp only [greedyEven]
    split_ifs with hle
    · rcases ih (cap - x / 2) with ⟨hperm, hsum, hrest⟩
      refine ⟨hperm.cons x, ?_, ?_⟩
      · simp [List.map_cons, List.sum_cons]; omega
      · intro y hy
        have h1 := hrest y hy
        simp [List.map_cons, List.sum_cons]; omega
    · rcases ih cap with ⟨hperm, hsum, hrest⟩
      refine ⟨List.perm_middle.trans (hperm.cons x), hsum, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact hrest y hy'

/-- Key Class 3 tree-gcd lemma: if `b_T` and `c_T` each have exact 1 odd element (and all other elements even ≥ 2),
    then `g = (b_T + c_T).gcd` is odd and `g * (|b_T| + |c_T| - 1) ≤ d_T` automatically! -/
private lemma class3_tree_gcd_le {d_T w_o v_o : ℕ} {b_ev c_ev : Multiset ℕ}
    (hwo_pos : 0 < w_o) (hwo_odd : w_o % 2 = 1)
    (hvo_pos : 0 < v_o) (hvo_odd : v_o % 2 = 1)
    (hbev : ∀ x ∈ b_ev, 0 < x ∧ x % 2 = 0)
    (hcev : ∀ y ∈ c_ev, 0 < y ∧ y % 2 = 0)
    (hbsum : (w_o ::ₘ b_ev).sum = d_T) (hcsum : (v_o ::ₘ c_ev).sum = d_T) :
    ((w_o ::ₘ b_ev) + (v_o ::ₘ c_ev)).gcd * ((w_o ::ₘ b_ev).card + (v_o ::ₘ c_ev).card - 1) ≤ d_T := by
  set g := ((w_o ::ₘ b_ev) + (v_o ::ₘ c_ev)).gcd
  have hg_dvd_wo : g ∣ w_o :=
    Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
  have hg_dvd_vo : g ∣ v_o :=
    Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
  have hg_cop2 : Nat.Coprime 2 g := by
    rw [Nat.coprime_two_left]
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    have h2 : 2 ∣ g := even_iff_two_dvd.mp heven
    have h2w : 2 ∣ w_o := dvd_trans h2 hg_dvd_wo
    omega
  have hge_2g : ∀ x : ℕ, 0 < x → x % 2 = 0 → g ∣ x → 2 * g ≤ x := by
    intro x hx_pos hx_ev hgx
    have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx_ev
    exact dvd_le_of_pos hx_pos (hg_cop2.mul_dvd_of_dvd_of_dvd h2x hgx)
  have hwo_ge : g ≤ w_o := dvd_le_of_pos hwo_pos hg_dvd_wo
  have hvo_ge : g ≤ v_o := dvd_le_of_pos hvo_pos hg_dvd_vo
  have hbev_sum : b_ev.card * (2 * g) ≤ b_ev.sum :=
    multiset_sum_ge_mul_card (fun x hx =>
      hge_2g x (hbev x hx).1 (hbev x hx).2
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx)))))
  have hcev_sum : c_ev.card * (2 * g) ≤ c_ev.sum :=
    multiset_sum_ge_mul_card (fun y hy =>
      hge_2g y (hcev y hy).1 (hcev y hy).2
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))))
  have hb_tot : g + b_ev.card * (2 * g) ≤ d_T := by
    rw [← hbsum, Multiset.sum_cons]; omega
  have hc_tot : g + c_ev.card * (2 * g) ≤ d_T := by
    rw [← hcsum, Multiset.sum_cons]; omega
  have hcard_eq : (w_o ::ₘ b_ev).card + (v_o ::ₘ c_ev).card - 1 = b_ev.card + c_ev.card + 1 := by
    simp; omega
  rw [hcard_eq]
  have h2 : 2 * (g * (b_ev.card + c_ev.card + 1)) =
      (g + b_ev.card * (2 * g)) + (g + c_ev.card * (2 * g)) := by ring
  omega

/-- Subcase 3b (`p < L`): `S2_peel` realizes Class 3 unconditionally via `cycleEdgeAt_build_even` + `universal_multiTree`. -/
private lemma realizable_class3_S2_peel {d p q s w v kW kB L : ℕ}
    {b c b_ev c_ev : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs3 : 3 ≤ s) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q) (hab : s + 2 ≤ b.card) (hbc : b.card ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb_eq : b = w ::ₘ b_ev) (hc_eq : c = v ::ₘ c_ev)
    (hw3 : 3 ≤ w) (hw_odd : w % 2 = 1) (hv3 : 3 ≤ v) (hv_odd : v % 2 = 1)
    (hbev : ∀ x ∈ b_ev, 2 ≤ x ∧ x % 2 = 0) (hcev : ∀ y ∈ c_ev, 2 ≤ y ∧ y % 2 = 0)
    (hkW : 2 * kW + 1 = d - 2 * b.card) (hkB : 2 * kB + 1 = d - 2 * c.card)
    (hL : L = b.card - kB) (hpL : p < L) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hkWkB : kW + kB = s - 1 := by omega
  have hL_c : L = c.card - kW := by omega
  have hbev_card : b_ev.card = b.card - 1 := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hcev_card : c_ev.card = c.card - 1 := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hbev_sum : b_ev.sum + w = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hcev_sum : c_ev.sum + v = d := by
    have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hbev_half := multiset_even_half_sum hbev
  have hcev_half := multiset_even_half_sum hcev
  -- c_ev has at least p copies of 2!
  have hc_ev_c2 : p ≤ c_ev.count 2 := by
    have h1 := multiset_even_count_ge4_le hcev; omega
  rcases multiset_sub_replicate hc_ev_c2 with ⟨c_ev_rem, hcev_split⟩
  have hcev_rem_ev : ∀ y ∈ c_ev_rem, 0 < y ∧ y % 2 = 0 := fun y hy => by
    have := hcev y (hcev_split ▸ Multiset.mem_add.mpr (Or.inr hy)); omega
  -- b_ev has at least 2 copies of 2!
  have hb_ev_c2 : 2 ≤ b_ev.count 2 := by
    have h1 := multiset_even_count_ge4_le hbev; omega
  -- Gluing helper for S2_peel: handles both odd root `w` and even root `x`
  have hfinish : ∀ (S : List ℕ) (r₀ root : ℕ) (others : Multiset ℕ),
      (∀ x ∈ S, 2 ≤ x ∧ x % 2 = 0) →
      b = root ::ₘ ((S : Multiset ℕ) + others) →
      (S.map (· / 2)).sum + r₀ = p - 1 →
      2 * r₀ + 3 ≤ root →
      (∃ (w_o : ℕ) (o_ev : Multiset ℕ),
        ((root - 2 - 2 * r₀) ::ₘ others) = w_o ::ₘ o_ev ∧
        0 < w_o ∧ w_o % 2 = 1 ∧ (∀ x ∈ o_ev, 0 < x ∧ x % 2 = 0)) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro S r₀ root others hS_ev hb_split hS_half hroot_ge hodd_form
    have hS_sum : 2 * (S.map (· / 2)).sum = S.sum := by
      clear hb_split hS_half hroot_ge hodd_form
      induction S with
      | nil => simp
      | cons a tl iht =>
        have ha := hS_ev a (List.mem_cons.mpr (Or.inl rfl))
        have htl := iht (fun x hx => hS_ev x (List.mem_cons.mpr (Or.inr hx)))
        simp [List.map_cons, List.sum_cons]; omega
    have hS_sub2 : (S.map (fun x => (x - 2) / 2)).sum + S.length = (S.map (· / 2)).sum := by
      clear hb_split hS_half hroot_ge hodd_form hS_sum
      induction S with
      | nil => simp
      | cons a tl iht =>
        have ha := hS_ev a (List.mem_cons.mpr (Or.inl rfl))
        have htl := iht (fun x hx => hS_ev x (List.mem_cons.mpr (Or.inr hx)))
        simp [List.map_cons, List.sum_cons, List.length_cons]; omega
    have hbase0 := cycleEdgeAt_base r₀
    have hbase := cycleEdgeAt_build_even S hS_ev hbase0
    -- Simplify base parameters: d_base = 2 * p, f1 = p, f2 = 1 + S.length, s_base = p - 1 - S.length
    have hd_base : 2 + 2 * r₀ + S.sum = 2 * p := by omega
    have hf1_base : 1 + r₀ + (S.map (· / 2)).sum = p := by omega
    have hc_base : Multiset.replicate (S.map (· / 2)).sum 2 + Multiset.replicate (1 + r₀) 2 =
        Multiset.replicate p 2 := by
      rw [← Multiset.replicate_add, show (S.map (· / 2)).sum + (1 + r₀) = p by omega]
    let d_T := d - 2 * p
    let b_T : Multiset ℕ := (root - 2 - 2 * r₀) ::ₘ others
    let c_T : Multiset ℕ := v ::ₘ c_ev_rem
    have hbt_sum : b_T.sum = d_T := by
      have h1 := congrArg Multiset.sum hb_split
      simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe] at h1
      have h2 : b_T.sum = (root - 2 - 2 * r₀) + others.sum := Multiset.sum_cons _ _
      omega
    have hct_sum : c_T.sum = d_T := by
      have h1 := congrArg Multiset.sum hcev_split
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h1
      have h2 : c_T.sum = v + c_ev_rem.sum := Multiset.sum_cons _ _
      omega
    have hbt_card : b_T.card = b.card - S.length := by
      have h1 := congrArg Multiset.card hb_split
      simp only [Multiset.card_cons, Multiset.card_add, Multiset.coe_card] at h1
      have h2 : b_T.card = others.card + 1 := Multiset.card_cons _ _
      omega
    have hct_card : c_T.card = c.card - p := by
      have h1 := congrArg Multiset.card hcev_split
      simp only [Multiset.card_add, Multiset.card_replicate] at h1
      have h2 : c_T.card = c_ev_rem.card + 1 := Multiset.card_cons _ _
      omega
    have hS_le_p : S.length ≤ p - 1 := by omega
    have hk_T : b_T.card + c_T.card - 1 = q - (1 + S.length) := by
      have : S.length < b.card := by omega
      have : p < c.card := by omega
      omega
    rcases hodd_form with ⟨w_o, o_ev, hbt_eq_o, hwo_pos, hwo_odd, hoev⟩
    have hgcd_le : (b_T + c_T).gcd * (b_T.card + c_T.card - 1) ≤ d_T := by
      dsimp only [b_T, c_T]; rw [hbt_eq_o]
      exact class3_tree_gcd_le hwo_pos hwo_odd (by omega) hv_odd hoev hcev_rem_ev
        (hbt_eq_o ▸ hbt_sum) hct_sum
    have hbt_pos : ∀ x ∈ b_T, 0 < x := by
      intro x hx; dsimp only [b_T] at hx; rw [hbt_eq_o] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact hwo_pos
      · exact (hoev x hx').1
    have hct_pos : ∀ y ∈ c_T, 0 < y := by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · omega
      · exact (hcev_rem_ev y hy').1
    have hT : HasMultiTree d_T b_T c_T :=
      universal_multiTree _ rfl
        (by simp [b_T]) (by simp [c_T])
        hbt_pos hct_pos hbt_sum hct_sum hgcd_le
    have hbase' : HasCycleEdgeAt (2 * p) p (1 + S.length) (r₀ + (S.map (fun x => (x - 2) / 2)).sum)
        (2 + 2 * r₀) (S : Multiset ℕ) (Multiset.replicate p 2) := by
      have h1 := hasCycleEdgeAt_cast hd_base hbase
      rw [hf1_base, hc_base, add_zero] at h1
      exact h1
    have hgcd_pos : 0 < (b_T + c_T).gcd := multiset_gcd_pos
      (multiset_ne_zero_of_mem (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      (fun x hx => by rcases Multiset.mem_add.mp hx with h | h; exact hbt_pos x h; exact hct_pos x h)
    have hq_le_dT : q - (1 + S.length) ≤ d_T := by
      rw [← hk_T]
      exact le_trans (Nat.le_mul_of_pos_left _ hgcd_pos) hgcd_le
    have hres := glue_cycleEdgeAt_multiTree hk_T hbase' hT
    have hd_tot : 2 * p + d_T = d := by dsimp only [d_T]; omega
    have hq_ge : 1 + S.length ≤ q := by omega
    rcases realizable_cast hd_tot hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, show 1 + S.length + (q - (1 + S.length)) = q by omega,
        show r₀ + (S.map (fun x => (x - 2) / 2)).sum + (d_T - (q - (1 + S.length))) = s by
          clear * - hp3 hpq hd hS_half hS_sub2 hS_le_p hq_ge hq_le_dT
          dsimp only [d_T]; omega]
    · rw [hfy, hb_split, show 2 + 2 * r₀ + (root - 2 - 2 * r₀) = root by omega]
    · rw [hfz, hc_eq, hcev_split]
      simp only [c_T, ← Multiset.singleton_add]; abel
  -- Run greedyEven (p - 1) on b_ev.toList
  let L_ev : List ℕ := b_ev.toList
  have hLev_perm : (L_ev : Multiset ℕ) = b_ev := Multiset.coe_toList b_ev
  rcases greedyEven_spec L_ev (p - 1) with ⟨hperm, hS_le, hrest_gt⟩
  set S := (greedyEven (p - 1) L_ev).1
  set rest := (greedyEven (p - 1) L_ev).2
  have hS_rest_eq : (S : Multiset ℕ) + (rest : Multiset ℕ) = b_ev := by
    have hcoe : ((S ++ rest : List ℕ) : Multiset ℕ) = (S : Multiset ℕ) + (rest : Multiset ℕ) :=
      Multiset.coe_add S rest
    rw [← hcoe, Multiset.coe_eq_coe.mpr hperm, hLev_perm]
  have hS_ev : ∀ x ∈ S, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
    hbev x (hS_rest_eq ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))
  have hrest_ev : ∀ x ∈ rest, 2 ≤ x ∧ x % 2 = 0 := fun x hx =>
    hbev x (hS_rest_eq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx)))
  let r₀ := (p - 1) - (S.map (· / 2)).sum
  have hr0_eq : (S.map (· / 2)).sum + r₀ = p - 1 := by dsimp only [r₀]; omega
  by_cases hcase1 : 2 * r₀ + 3 ≤ w
  · -- Branch 1: root at w
    apply hfinish S r₀ w (rest : Multiset ℕ) hS_ev (by rw [hb_eq, hS_rest_eq]) hr0_eq hcase1
    exact ⟨w - 2 - 2 * r₀, (rest : Multiset ℕ), rfl, by omega, by omega,
      fun x hx => by have := hrest_ev x (Multiset.mem_coe.mp hx); omega⟩
  · -- r₀ ≥ 1 (since w ≥ 3), so 2 ∉ rest
    have hr0_pos : 1 ≤ r₀ := by omega
    have hS_sum : 2 * (S.map (· / 2)).sum = S.sum := by
      have hgen : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x ∧ x % 2 = 0) → 2 * (l.map (· / 2)).sum = l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl iht =>
          intro hl
          have ha := hl a (List.mem_cons.mpr (Or.inl rfl))
          have htl := iht (fun x hx => hl x (List.mem_cons.mpr (Or.inr hx)))
          simp [List.map_cons, List.sum_cons]; omega
      exact hgen S hS_ev
    have hrest_sum_half : 2 * (rest.map (· / 2)).sum = rest.sum := by
      have hgen : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x ∧ x % 2 = 0) → 2 * (l.map (· / 2)).sum = l.sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a tl iht =>
          intro hl
          have ha := hl a (List.mem_cons.mpr (Or.inl rfl))
          have htl := iht (fun x hx => hl x (List.mem_cons.mpr (Or.inr hx)))
          simp [List.map_cons, List.sum_cons]; omega
      exact hgen rest hrest_ev
    have htot_sum : S.sum + rest.sum = b_ev.sum := by
      have := congrArg Multiset.sum hS_rest_eq
      simp only [Multiset.sum_add, Multiset.sum_coe] at this; exact this
    have hrest_ne : rest ≠ [] := by
      intro hemp
      have h0 : rest.sum = 0 := by simp [hemp]
      omega
    by_cases hcase2 : ∃ x ∈ rest, 2 * r₀ + 3 ≤ x
    · -- Branch 2: root at even x ∈ rest
      rcases hcase2 with ⟨x, hx_rest, hx_ge⟩
      have hx_ev := hrest_ev x hx_rest
      have hx_coe : x ∈ (rest : Multiset ℕ) := Multiset.mem_coe.mpr hx_rest
      have hb_sp : b = x ::ₘ ((S : Multiset ℕ) + (w ::ₘ (rest : Multiset ℕ).erase x)) := by
        rw [hb_eq, ← hS_rest_eq]
        have her := Multiset.cons_erase hx_coe
        calc w ::ₘ ((S : Multiset ℕ) + (rest : Multiset ℕ))
            = w ::ₘ ((S : Multiset ℕ) + (x ::ₘ (rest : Multiset ℕ).erase x)) := by rw [her]
          _ = x ::ₘ ((S : Multiset ℕ) + (w ::ₘ (rest : Multiset ℕ).erase x)) := by
              simp only [← Multiset.singleton_add]; abel
      apply hfinish S r₀ x (w ::ₘ (rest : Multiset ℕ).erase x) hS_ev hb_sp hr0_eq hx_ge
      refine ⟨w, (x - 2 - 2 * r₀) ::ₘ (rest : Multiset ℕ).erase x, ?_, by omega, hw_odd, ?_⟩
      · exact Multiset.cons_swap _ _ _
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · omega
        · have := hrest_ev y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy')); omega
    · -- Branch 3: every x ∈ rest has x = 2 * r₀ + 2, and 2 ∈ S; swap one 2 from S with x₀ ∈ rest
      push Not at hcase2
      rcases List.exists_mem_of_ne_nil rest hrest_ne with ⟨x₀, hx0_rest⟩
      have hx0_ev := hrest_ev x₀ hx0_rest
      have hx0_gt : r₀ < x₀ / 2 := hrest_gt x₀ hx0_rest
      have hx0_le : x₀ < 2 * r₀ + 3 := hcase2 x₀ hx0_rest
      have hx0_eq : x₀ = 2 * r₀ + 2 := by omega
      have h2_not_rest : 2 ∉ (rest : Multiset ℕ) := by
        intro h2r
        have hgt := hrest_gt 2 (Multiset.mem_coe.mp h2r)
        omega
      have h2_mem_S : 2 ∈ S := by
        have h2_bev : 2 ∈ b_ev := Multiset.count_pos.mp (by omega)
        rw [← hS_rest_eq, Multiset.mem_add] at h2_bev
        rcases h2_bev with h2s | h2r
        · exact Multiset.mem_coe.mp h2s
        · exact absurd h2r h2_not_rest
      let S' : List ℕ := x₀ :: S.erase 2
      have hS'_ev : ∀ x ∈ S', 2 ≤ x ∧ x % 2 = 0 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hx0_ev
        · exact hS_ev x (List.mem_of_mem_erase hx')
      have hS_er_perm : (2 :: S.erase 2).Perm S := (List.perm_cons_erase h2_mem_S).symm
      have hS'_half : (S'.map (· / 2)).sum + 0 = p - 1 := by
        have h1 : ((2 :: S.erase 2).map (· / 2)).sum = (S.map (· / 2)).sum :=
          (hS_er_perm.map (· / 2)).sum_eq
        simp only [S', List.map_cons, List.sum_cons] at h1 ⊢
        omega
      have hx0_coe : x₀ ∈ (rest : Multiset ℕ) := Multiset.mem_coe.mpr hx0_rest
      have hb_sp : b = w ::ₘ ((S' : Multiset ℕ) + (2 ::ₘ (rest : Multiset ℕ).erase x₀)) := by
        rw [hb_eq, ← hS_rest_eq]
        have h1 : (S : Multiset ℕ) = 2 ::ₘ (S.erase 2 : Multiset ℕ) := by
          rw [← multiset_coe_cons_eq, Multiset.coe_eq_coe.mpr hS_er_perm.symm]
        have h2 : (rest : Multiset ℕ) = x₀ ::ₘ (rest : Multiset ℕ).erase x₀ :=
          (Multiset.cons_erase hx0_coe).symm
        have h3 : (S' : Multiset ℕ) = x₀ ::ₘ (S.erase 2 : Multiset ℕ) := multiset_coe_cons_eq _ _
        conv_lhs => rw [h1, h2]
        rw [h3]; simp only [← Multiset.singleton_add]; abel
      apply hfinish S' 0 w (2 ::ₘ (rest : Multiset ℕ).erase x₀) hS'_ev hb_sp hS'_half (by omega)
      refine ⟨w - 2, 2 ::ₘ (rest : Multiset ℕ).erase x₀, by simp, by omega, by omega, ?_⟩
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · omega
      · have := hrest_ev y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy')); omega

private lemma realizable_class3 {d p q s : ℕ} {b c : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs3 : 3 ≤ s) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q) (hab : s + 2 ≤ b.card) (hbc : b.card ≤ c.card)
    (hb_ge2 : ∀ x ∈ b, 2 ≤ x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hob1 : (b.filter (fun n => n % 2 = 1)).card = 1)
    (hoc1 : (c.filter (fun n => n % 2 = 1)).card = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases extract_unique_odd hb_ge2 hob1 with ⟨w, b_ev, hb_eq, hw3, hw_odd, hbev⟩
  rcases extract_unique_odd hc_ge2 hoc1 with ⟨v, c_ev, hc_eq, hv3, hv_odd, hcev⟩
  have hbev_half := multiset_even_half_sum hbev
  have hcev_half := multiset_even_half_sum hcev
  have hbev_card : b_ev.card = b.card - 1 := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hcev_card : c_ev.card = c.card - 1 := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hbev_sum : b_ev.sum + w = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hcev_sum : c_ev.sum + v = d := by
    have := congrArg Multiset.sum hc_eq; simp at this; omega
  let kW := (d - 2 * b.card - 1) / 2
  let kB := (d - 2 * c.card - 1) / 2
  have hkW : 2 * kW + 1 = d - 2 * b.card := by dsimp only [kW]; omega
  have hkB : 2 * kB + 1 = d - 2 * c.card := by dsimp only [kB]; omega
  let L := b.card - kB
  by_cases hLp : L ≤ p
  · exact realizable_class3_pair_peel hpq hs3 hd hcard hab hbc hbsum hcsum
      hb_eq hc_eq hw3 hw_odd hv3 hv_odd hbev hcev hkW hkB rfl hLp
  · exact realizable_class3_S2_peel hp3 hpq hs3 hd hcard hab hbc hbsum hcsum
      hb_eq hc_eq hw3 hw_odd hv3 hv_odd hbev hcev hkW hkB rfl (by omega)

/-! ### Section 4: `b, c ⊆ {2, 3}` via `Bundle-2 WB` and `L2_WW33` -/

/-- Build a `{2, 3}` realization via `glue_bundle2_WB` (`w = 3, v = 3`, `w1 = 1, v2 = 1`) from a witness `(kb, tb, tc)`. -/
private lemma realizable_WB_33 {d f₁ f₂ s b2 b3 c2 c3 kb tb tc : ℕ}
    (hb3_pos : 1 ≤ b3) (hc3_pos : 1 ≤ c3)
    (hsum_d : 2 * b2 + 3 * b3 = d) (hsum_c : 2 * c2 + 3 * c3 = d)
    (hf_tot : f₁ + f₂ + 2 = (b2 + b3) + (c2 + c3))
    (hs_tot : f₁ + f₂ + 2 + s = d)
    (hkb_le : kb ≤ b2 + b3 - 2) (hkc_ge : 1 ≤ f₁ - kb) (_hkc_le : f₁ - kb ≤ c2 + c3 - 1)
    (htb_le1 : tb ≤ kb) (htb_le2 : tb ≤ b3 - 1) (htb_ge : kb ≤ tb + b2)
    (htc_le1 : tc ≤ f₁ - kb) (htc_le2 : tc ≤ c3 - 1) (htc_ge : f₁ - kb ≤ tc + c2)
    (hbal : 2 * (f₁ - kb) + tc = 2 * kb + tb + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = (f₁ + 1) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b2 2 + Multiset.replicate b3 3 ∧
      fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c3 3 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let kc := f₁ - kb
  have hkb_kc : kb + kc = f₁ := by dsimp only [kc]; omega
  let b₁ : Multiset ℕ := Multiset.replicate (kb - tb) 2 + Multiset.replicate tb 3
  let c₁ : Multiset ℕ := Multiset.replicate (kc - tc) 2 + Multiset.replicate tc 3
  let b₂ : Multiset ℕ := Multiset.replicate (b2 - (kb - tb)) 2 + Multiset.replicate (b3 - 1 - tb) 3
  let c₂ : Multiset ℕ := Multiset.replicate (c2 - (kc - tc)) 2 + Multiset.replicate (c3 - 1 - tc) 3
  let d₁ := 2 * kc + tc
  let d₂ := 2 * (b2 + b3 - 1 - kb) + (b3 - 1 - tb)
  have hb1_card : b₁.card = kb := by simp [b₁]; omega
  have hc1_card : c₁.card = kc := by simp [c₁]; omega
  have hb2_card : b₂.card = b2 + b3 - 1 - kb := by simp [b₂]; omega
  have hc2_card : c₂.card = c2 + c3 - 1 - kc := by simp [c₂]; omega
  have hb1_sum : (1 ::ₘ b₁).sum = d₁ := by simp [b₁, d₁]; omega
  have hc1_sum : c₁.sum = d₁ := by simp [c₁, d₁]; omega
  have hb2_sum : b₂.sum = d₂ := by simp [b₂, d₂]; omega
  have hc2_sum : (1 ::ₘ c₂).sum = d₂ := by simp [c₂, d₂]; omega
  have hk₁ : (1 ::ₘ b₁).card + c₁.card - 1 = f₁ := by simp [hb1_card, hc1_card]; omega
  have hk₂ : (1 ::ₘ c₂).card + b₂.card - 1 = f₂ := by simp [hb2_card, hc2_card]; omega
  have hd1_ge : f₁ ≤ d₁ := by
    clear * - hkb_kc hkc_ge hbal
    dsimp only [d₁, kc]; omega
  have hd2_ge : f₂ ≤ d₂ := by
    clear * - hb3_pos hc3_pos hsum_d hsum_c hf_tot hkb_kc hkb_le hkc_ge htb_le1 htb_le2 htb_ge htc_le1 htc_le2 htc_ge hbal
    dsimp only [d₂, kc]; omega
  have hc1_ne : c₁ ≠ 0 := Multiset.card_pos.mp (by clear * - hc1_card hkc_ge; dsimp only [kc] at hc1_card; omega)
  have hb2_ne : b₂ ≠ 0 := Multiset.card_pos.mp (by clear * - hb2_card hkb_le hkc_ge hbal htb_le1; omega)
  have hT₁ : HasMultiTree d₁ (1 ::ₘ b₁) c₁ := by
    apply universal_multiTree _ rfl (by simp) hc1_ne
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · simp only [b₁, Multiset.mem_add, Multiset.mem_replicate] at hx'
        rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro y hy
      simp only [c₁, Multiset.mem_add, Multiset.mem_replicate] at hy
      rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · exact hb1_sum
    · exact hc1_sum
    · have hg : ((1 ::ₘ b₁) + c₁).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      rw [hg, one_mul, hk₁]; exact hd1_ge
  have hT₂ : HasMultiTree d₂ (1 ::ₘ c₂) b₂ := by
    apply universal_multiTree _ rfl (by simp) hb2_ne
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · omega
      · simp only [c₂, Multiset.mem_add, Multiset.mem_replicate] at hy'
        rcases hy' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro x hx
      simp only [b₂, Multiset.mem_add, Multiset.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · exact hc2_sum
    · exact hb2_sum
    · have hg : ((1 ::ₘ c₂) + b₂).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      rw [hg, one_mul, hk₂]; exact hd2_ge
  have hres := glue_bundle2_WB hk₁ hk₂ hT₁ hT₂
  have hd_eq : 2 + d₁ + d₂ = d := by
    clear * - hb3_pos hsum_d hkb_le htb_le1 htb_le2 hbal
    dsimp only [d₁, d₂, kc]; omega
  rcases realizable_cast hd_eq hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show (d₁ - f₁) + (d₂ - f₂) = s by
      clear * - hd1_ge hd2_ge hd_eq hs_tot; omega]
  · rw [hfy]
    have h2 : Multiset.replicate (kb - tb) 2 + Multiset.replicate (b2 - (kb - tb)) 2 =
        Multiset.replicate b2 2 := by
      rw [← Multiset.replicate_add, show (kb - tb) + (b2 - (kb - tb)) = b2 by clear * - htb_ge; omega]
    have h3 : 3 ::ₘ (Multiset.replicate tb 3 + Multiset.replicate (b3 - 1 - tb) 3) =
        Multiset.replicate b3 3 := by
      rw [← Multiset.replicate_add, show 3 ::ₘ Multiset.replicate (tb + (b3 - 1 - tb)) 3 =
        Multiset.replicate (tb + (b3 - 1 - tb) + 1) 3 from (Multiset.replicate_succ _ _).symm,
        show tb + (b3 - 1 - tb) + 1 = b3 by clear * - hb3_pos htb_le2; omega]
    calc (1 + 2) ::ₘ (b₁ + b₂)
        = (Multiset.replicate (kb - tb) 2 + Multiset.replicate (b2 - (kb - tb)) 2) +
          (3 ::ₘ (Multiset.replicate tb 3 + Multiset.replicate (b3 - 1 - tb) 3)) := by
            simp only [b₁, b₂, ← Multiset.singleton_add]; abel
      _ = Multiset.replicate b2 2 + Multiset.replicate b3 3 := by rw [h2, h3]
  · rw [hfz]
    have h2 : Multiset.replicate (kc - tc) 2 + Multiset.replicate (c2 - (kc - tc)) 2 =
        Multiset.replicate c2 2 := by
      rw [← Multiset.replicate_add, show (kc - tc) + (c2 - (kc - tc)) = c2 by clear * - htc_ge; dsimp only [kc]; omega]
    have h3 : 3 ::ₘ (Multiset.replicate tc 3 + Multiset.replicate (c3 - 1 - tc) 3) =
        Multiset.replicate c3 3 := by
      rw [← Multiset.replicate_add, show 3 ::ₘ Multiset.replicate (tc + (c3 - 1 - tc)) 3 =
        Multiset.replicate (tc + (c3 - 1 - tc) + 1) 3 from (Multiset.replicate_succ _ _).symm,
        show tc + (c3 - 1 - tc) + 1 = c3 by clear * - hc3_pos htc_le2; omega]
    calc (1 + 2) ::ₘ (c₁ + c₂)
        = (Multiset.replicate (kc - tc) 2 + Multiset.replicate (c2 - (kc - tc)) 2) +
          (3 ::ₘ (Multiset.replicate tc 3 + Multiset.replicate (c3 - 1 - tc) 3)) := by
            simp only [c₁, c₂, ← Multiset.singleton_add]; abel
      _ = Multiset.replicate c2 2 + Multiset.replicate c3 3 := by rw [h2, h3]

/-- Build a `{2, 3}` realization via `glue_baseCycle2_WW` (`L2_WW33`) from a witness `(kb, tb, tc)`. -/
private lemma realizable_L2_33 {d f₁ f₂ s b2 b3 c2 c3 kb tb tc : ℕ}
    (hb3_ge2 : 2 ≤ b3) (hc2_ge2 : 2 ≤ c2)
    (hsum_d : 2 * b2 + 3 * b3 = d) (hsum_c : 2 * c2 + 3 * c3 = d)
    (hf_tot : f₁ + f₂ + 4 = (b2 + b3) + (c2 + c3))
    (hs_tot : f₁ + f₂ + 4 + s = d)
    (_hkb_le : kb ≤ b2 + b3 - 2) (hkc_ge : 1 ≤ f₁ - kb) (hkc_le : f₁ - kb ≤ c2 + c3 - 3)
    (htb_le1 : tb ≤ kb) (htb_le2 : tb ≤ b3 - 2) (htb_ge : kb ≤ tb + b2)
    (htc_le1 : tc ≤ f₁ - kb) (htc_le2 : tc ≤ c3) (htc_ge : f₁ - kb ≤ tc + (c2 - 2))
    (hbal : 2 * (f₁ - kb) + tc = 2 * kb + tb + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = (f₁ + 2) ::ₘ (f₂ + 2) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate b2 2 + Multiset.replicate b3 3 ∧
      fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c3 3 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let kc := f₁ - kb
  have hkb_kc : kb + kc = f₁ := by dsimp only [kc]; omega
  let b₁ : Multiset ℕ := Multiset.replicate (kb - tb) 2 + Multiset.replicate tb 3
  let c₁ : Multiset ℕ := Multiset.replicate (kc - tc) 2 + Multiset.replicate tc 3
  let b₂ : Multiset ℕ := Multiset.replicate (b2 - (kb - tb)) 2 + Multiset.replicate (b3 - 2 - tb) 3
  let c₂ : Multiset ℕ := Multiset.replicate (c2 - 2 - (kc - tc)) 2 + Multiset.replicate (c3 - tc) 3
  let d₁ := 2 * kc + tc
  let d₂ := 2 * (c2 + c3 - 2 - kc) + (c3 - tc)
  have hb1_card : b₁.card = kb := by simp [b₁]; omega
  have hc1_card : c₁.card = kc := by simp [c₁]; omega
  have hb2_card : b₂.card = b2 + b3 - 2 - kb := by simp [b₂]; omega
  have hc2_card : c₂.card = c2 + c3 - 2 - kc := by simp [c₂]; omega
  have hb1_sum : (1 ::ₘ b₁).sum = d₁ := by simp [b₁, d₁]; omega
  have hc1_sum : c₁.sum = d₁ := by simp [c₁, d₁]; omega
  have hb2_sum : (1 ::ₘ b₂).sum = d₂ := by simp [b₂, d₂]; omega
  have hc2_sum : c₂.sum = d₂ := by simp [c₂, d₂]; omega
  have hk₁ : (1 ::ₘ b₁).card + c₁.card - 1 = f₁ := by simp [hb1_card, hc1_card]; omega
  have hk₂ : (1 ::ₘ b₂).card + c₂.card - 1 = f₂ := by simp [hb2_card, hc2_card]; omega
  have hd1_ge : f₁ ≤ d₁ := by
    clear * - hkb_kc hkc_ge hbal
    dsimp only [d₁, kc]; omega
  have hd2_ge : f₂ ≤ d₂ := by
    clear * - hb3_ge2 hc2_ge2 hsum_d hsum_c hf_tot hkb_kc hkc_ge hkc_le htb_le1 htb_le2 htb_ge htc_le1 htc_le2 htc_ge hbal
    dsimp only [d₂, kc]; omega
  have hc1_ne : c₁ ≠ 0 := Multiset.card_pos.mp (by clear * - hc1_card hkc_ge; dsimp only [kc] at hc1_card; omega)
  have hc2_ne : c₂ ≠ 0 := Multiset.card_pos.mp (by clear * - hc2_card hkc_ge hkc_le; dsimp only [kc] at hc2_card; omega)
  have hT₁ : HasMultiTree d₁ (1 ::ₘ b₁) c₁ := by
    apply universal_multiTree _ rfl (by simp) hc1_ne
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · simp only [b₁, Multiset.mem_add, Multiset.mem_replicate] at hx'
        rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro y hy
      simp only [c₁, Multiset.mem_add, Multiset.mem_replicate] at hy
      rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · exact hb1_sum
    · exact hc1_sum
    · have hg : ((1 ::ₘ b₁) + c₁).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      rw [hg, one_mul, hk₁]; exact hd1_ge
  have hT₂ : HasMultiTree d₂ (1 ::ₘ b₂) c₂ := by
    apply universal_multiTree _ rfl (by simp) hc2_ne
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · simp only [b₂, Multiset.mem_add, Multiset.mem_replicate] at hx'
        rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro y hy
      simp only [c₂, Multiset.mem_add, Multiset.mem_replicate] at hy
      rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · exact hb2_sum
    · exact hc2_sum
    · have hg : ((1 ::ₘ b₂) + c₂).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      rw [hg, one_mul, hk₂]; exact hd2_ge
  have hres := glue_baseCycle2_WW hk₁ hk₂ hT₁ hT₂
  have hd_eq : 4 + d₁ + d₂ = d := by
    clear * - hc2_ge2 hsum_c hkc_le htc_le1 htc_le2
    dsimp only [d₁, d₂, kc]; omega
  rcases realizable_cast hd_eq hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show (d₁ - f₁) + (d₂ - f₂) = s by
      clear * - hd1_ge hd2_ge hd_eq hs_tot; omega]
  · rw [hfy]
    have h2 : Multiset.replicate (kb - tb) 2 + Multiset.replicate (b2 - (kb - tb)) 2 =
        Multiset.replicate b2 2 := by
      rw [← Multiset.replicate_add, show (kb - tb) + (b2 - (kb - tb)) = b2 by clear * - htb_ge; omega]
    have h3 : 3 ::ₘ 3 ::ₘ (Multiset.replicate tb 3 + Multiset.replicate (b3 - 2 - tb) 3) =
        Multiset.replicate b3 3 := by
      rw [← Multiset.replicate_add,
        show 3 ::ₘ Multiset.replicate (tb + (b3 - 2 - tb)) 3 =
          Multiset.replicate (tb + (b3 - 2 - tb) + 1) 3 from (Multiset.replicate_succ _ _).symm,
        show 3 ::ₘ Multiset.replicate (tb + (b3 - 2 - tb) + 1) 3 =
          Multiset.replicate (tb + (b3 - 2 - tb) + 2) 3 from (Multiset.replicate_succ _ _).symm,
        show tb + (b3 - 2 - tb) + 2 = b3 by clear * - hb3_ge2 htb_le2; omega]
    calc (1 + 2) ::ₘ (1 + 2) ::ₘ (b₁ + b₂)
        = (Multiset.replicate (kb - tb) 2 + Multiset.replicate (b2 - (kb - tb)) 2) +
          (3 ::ₘ 3 ::ₘ (Multiset.replicate tb 3 + Multiset.replicate (b3 - 2 - tb) 3)) := by
            simp only [b₁, b₂, ← Multiset.singleton_add]; abel
      _ = Multiset.replicate b2 2 + Multiset.replicate b3 3 := by rw [h2, h3]
  · rw [hfz]
    have h2 : 2 ::ₘ 2 ::ₘ (Multiset.replicate (kc - tc) 2 + Multiset.replicate (c2 - 2 - (kc - tc)) 2) =
        Multiset.replicate c2 2 := by
      rw [← Multiset.replicate_add,
        show 2 ::ₘ Multiset.replicate (kc - tc + (c2 - 2 - (kc - tc))) 2 =
          Multiset.replicate (kc - tc + (c2 - 2 - (kc - tc)) + 1) 2 from (Multiset.replicate_succ _ _).symm,
        show 2 ::ₘ Multiset.replicate (kc - tc + (c2 - 2 - (kc - tc)) + 1) 2 =
          Multiset.replicate (kc - tc + (c2 - 2 - (kc - tc)) + 2) 2 from (Multiset.replicate_succ _ _).symm,
        show kc - tc + (c2 - 2 - (kc - tc)) + 2 = c2 by clear * - hc2_ge2 htc_ge; dsimp only [kc]; omega]
    have h3 : Multiset.replicate tc 3 + Multiset.replicate (c3 - tc) 3 = Multiset.replicate c3 3 := by
      rw [← Multiset.replicate_add, show tc + (c3 - tc) = c3 by clear * - htc_le2; omega]
    calc 2 ::ₘ 2 ::ₘ (c₁ + c₂)
        = (2 ::ₘ 2 ::ₘ (Multiset.replicate (kc - tc) 2 + Multiset.replicate (c2 - 2 - (kc - tc)) 2)) +
          (Multiset.replicate tc 3 + Multiset.replicate (c3 - tc) 3) := by
            simp only [c₁, c₂, ← Multiset.singleton_add]; abel
      _ = Multiset.replicate c2 2 + Multiset.replicate c3 3 := by rw [h2, h3]

/-- Given `kb` with valid bounds and interval overlap for `{2, 3}`, construct `(tb, tc)` explicitly. -/
private lemma wb33_of_kb {f₁ b2 b3 c2 c3 kb : ℕ}
    (hb3_pos : 1 ≤ b3) (hc3_pos : 1 ≤ c3)
    (hkb_le : kb ≤ b2 + b3 - 2) (hkc_ge : 1 ≤ f₁ - kb) (_hkc_le : f₁ - kb ≤ c2 + c3 - 1)
    (hhi : 2 * kb + (kb - b2) + 1 ≤ 2 * (f₁ - kb) + min (f₁ - kb) (c3 - 1))
    (hlo : 2 * (f₁ - kb) + ((f₁ - kb) - c2) ≤ 2 * kb + min kb (b3 - 1) + 1) :
    ∃ tb tc : ℕ,
      tb ≤ kb ∧ tb ≤ b3 - 1 ∧ kb ≤ tb + b2 ∧
      tc ≤ f₁ - kb ∧ tc ≤ c3 - 1 ∧ f₁ - kb ≤ tc + c2 ∧
      2 * (f₁ - kb) + tc = 2 * kb + tb + 1 := by
  let kc := f₁ - kb
  let tb_hi := min kb (b3 - 1)
  let tc_hi := min kc (c3 - 1)
  let tb := min tb_hi (2 * kc + tc_hi - 2 * kb - 1)
  let tc := 2 * kb + tb + 1 - 2 * kc
  refine ⟨tb, tc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [tb, tb_hi]; omega
  · dsimp only [tb, tb_hi]; omega
  · dsimp only [tb, tb_hi, tc_hi, kc]; omega
  · dsimp only [tc, tb, tb_hi, tc_hi, kc]; omega
  · dsimp only [tc, tb, tb_hi, tc_hi, kc]; omega
  · dsimp only [tc, tb, tb_hi, tc_hi, kc]; omega
  · dsimp only [tc, tb, tb_hi, tc_hi, kc]; omega

/-- Check whether the canonical maximal `kb` works for a given `f1`. -/
private def wb33CanKb (f₁ b2 c3 : ℕ) : ℕ :=
  min (min ((3 * f₁ - 1) / 5) ((3 * f₁ - 1 + b2) / 6))
      (min ((2 * f₁ - 1 + (c3 - 1)) / 4) ((2 * f₁ - 1 + b2 + (c3 - 1)) / 5))

private lemma wb33CanKb_linear (f₁ b2 c3 : ℕ) :
    let kb := wb33CanKb f₁ b2 c3
    5 * kb ≤ 3 * f₁ - 1 ∧ 6 * kb ≤ 3 * f₁ - 1 + b2 ∧
    4 * kb ≤ 2 * f₁ - 1 + (c3 - 1) ∧ 5 * kb ≤ 2 * f₁ - 1 + b2 + (c3 - 1) ∧
    (3 * f₁ - 1 ≤ 5 * kb + 4 ∨ 3 * f₁ - 1 + b2 ≤ 6 * kb + 5 ∨
     2 * f₁ - 1 + (c3 - 1) ≤ 4 * kb + 3 ∨ 2 * f₁ - 1 + b2 + (c3 - 1) ≤ 5 * kb + 4) := by
  intro kb
  have hle1 : kb ≤ (3 * f₁ - 1) / 5 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hle2 : kb ≤ (3 * f₁ - 1 + b2) / 6 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hle3 : kb ≤ (2 * f₁ - 1 + (c3 - 1)) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hle4 : kb ≤ (2 * f₁ - 1 + b2 + (c3 - 1)) / 5 := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1 : 5 * kb ≤ 3 * f₁ - 1 := by have := Nat.mul_div_le (3 * f₁ - 1) 5; omega
  have h2 : 6 * kb ≤ 3 * f₁ - 1 + b2 := by have := Nat.mul_div_le (3 * f₁ - 1 + b2) 6; omega
  have h3 : 4 * kb ≤ 2 * f₁ - 1 + (c3 - 1) := by have := Nat.mul_div_le (2 * f₁ - 1 + (c3 - 1)) 4; omega
  have h4 : 5 * kb ≤ 2 * f₁ - 1 + b2 + (c3 - 1) := by
    have := Nat.mul_div_le (2 * f₁ - 1 + b2 + (c3 - 1)) 5; omega
  refine ⟨h1, h2, h3, h4, ?_⟩
  dsimp only [kb, wb33CanKb]
  rcases min_choice (min ((3 * f₁ - 1) / 5) ((3 * f₁ - 1 + b2) / 6))
      (min ((2 * f₁ - 1 + (c3 - 1)) / 4) ((2 * f₁ - 1 + b2 + (c3 - 1)) / 5)) with h | h
  · rw [h]
    rcases min_choice ((3 * f₁ - 1) / 5) ((3 * f₁ - 1 + b2) / 6) with h' | h'
    · left; rw [h']; omega
    · right; left; rw [h']; omega
  · rw [h]
    rcases min_choice ((2 * f₁ - 1 + (c3 - 1)) / 4) ((2 * f₁ - 1 + b2 + (c3 - 1)) / 5) with h' | h'
    · right; right; left; rw [h']; omega
    · right; right; right; rw [h']; omega

private lemma wb33CanKb_hi {f₁ b2 c3 : ℕ} (hf1 : 2 ≤ f₁) (hc3 : 1 ≤ c3) :
    let kb := wb33CanKb f₁ b2 c3
    1 ≤ f₁ - kb ∧
    2 * kb + (kb - b2) + 1 ≤ 2 * (f₁ - kb) + min (f₁ - kb) (c3 - 1) := by
  intro kb
  rcases wb33CanKb_linear f₁ b2 c3 with ⟨h1, h2, h3, h4, _⟩
  clear * - hf1 hc3 h1 h2 h3 h4
  exact ⟨by omega, by omega⟩

private lemma wb33_canon_case3 {p q s b2 b3 c2 c3 kp kq : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs3 : 3 ≤ s) (hb2 : 1 ≤ b2) (hc3 : 1 ≤ c3)
    (hb3_c3 : b3 + c3 = 2 * s) (hpq_mod : p + q = 2 * b2 + 5 * s - 3 * c3)
    (hc2_eq : c2 = b2 + 3 * s - 3 * c3)
    (hnot11 : ¬ (b2 = 1 ∧ c3 = 1)) (hnot1t : ¬ (p < q ∧ b2 ≥ p - 1 ∧ c2 ≥ p))
    (h5kp : 5 * kp ≤ 2 * p - 4)
    (hpt : 2 * (p - 1) - 1 + (c3 - 1) ≤ 4 * kp + 3)
    (hq_tight : 3 * (q - 1) - 1 ≤ 5 * kq + 4 ∨ 3 * (q - 1) - 1 + b2 ≤ 6 * kq + 5 ∨
      2 * (q - 1) - 1 + (c3 - 1) ≤ 4 * kq + 3 ∨ 2 * (q - 1) - 1 + b2 + (c3 - 1) ≤ 5 * kq + 4) :
    2 * ((q - 1) - kq) + (((q - 1) - kq) - c2) ≤ 2 * kq + min kq (b3 - 1) + 1 := by
  have hc3_1 : c3 = 1 := by clear * - hp3 hc3 hpt h5kp; omega
  have hp_enum : p = 3 ∨ p = 5 ∨ p = 7 := by clear * - hp3 hc3_1 hpt h5kp; omega
  rcases hp_enum with rfl | rfl | rfl
  · exfalso; clear * - hpq hs3 hb2 hc3_1 hb3_c3 hc2_eq hpq_mod hnot11 hnot1t; omega
  · have hb2_enum : b2 = 2 ∨ b2 = 3 := by
      clear * - hpq hs3 hb2 hc3_1 hc2_eq hpq_mod hnot11 hnot1t; omega
    have hq_ge : 11 ≤ q := by clear * - hs3 hb2_enum hc3_1 hpq_mod; omega
    have h5kq : (b2 = 2 ∧ 2 * q - 3 ≤ 5 * kq) ∨ (b2 = 3 ∧ 2 * q - 1 ≤ 5 * kq) := by
      rcases hb2_enum with rfl | rfl
      · left; clear * - hs3 hc3_1 hpq_mod hq_ge hq_tight
        rcases hq_tight with hqt | hqt | hqt | hqt <;> omega
      · right; clear * - hs3 hc3_1 hpq_mod hq_ge hq_tight
        rcases hq_tight with hqt | hqt | hqt | hqt <;> omega
    clear * - hs3 hb3_c3 hc3_1 hpq_mod hc2_eq hq_ge h5kq; omega
  · have hb2_enum : b2 = 2 ∨ b2 = 3 ∨ b2 = 4 ∨ b2 = 5 := by
      clear * - hpq hs3 hb2 hc3_1 hc2_eq hpq_mod hnot11 hnot1t; omega
    have hq_ge : 9 ≤ q := by clear * - hs3 hb2_enum hc3_1 hpq_mod; omega
    have h5kq : (b2 ≤ 3 ∧ 2 * q - 3 ≤ 5 * kq) ∨
        (b2 = 4 ∧ 2 * q - 1 ≤ 5 * kq) ∨ (b2 = 5 ∧ 2 * q ≤ 5 * kq) := by
      rcases hb2_enum with rfl | rfl | rfl | rfl
      · left; clear * - hs3 hc3_1 hpq_mod hq_ge hq_tight
        rcases hq_tight with hqt | hqt | hqt | hqt <;> omega
      · left; clear * - hs3 hc3_1 hpq_mod hq_ge hq_tight
        rcases hq_tight with hqt | hqt | hqt | hqt <;> omega
      · right; left; clear * - hs3 hc3_1 hpq_mod hq_ge hq_tight
        rcases hq_tight with hqt | hqt | hqt | hqt <;> omega
      · right; right; clear * - hs3 hc3_1 hpq_mod hq_ge hq_tight
        rcases hq_tight with hqt | hqt | hqt | hqt <;> omega
    clear * - hs3 hb2 hb3_c3 hc3_1 hpq_mod hc2_eq hq_ge h5kq; omega

private lemma wb33_canon_case4 {p q s b2 b3 c2 c3 kp kq : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs3 : 3 ≤ s) (hb2 : 1 ≤ b2) (hc3 : 1 ≤ c3)
    (hb3_c3 : b3 + c3 = 2 * s) (hpq_mod : p + q = 2 * b2 + 5 * s - 3 * c3)
    (hc2_eq : c2 = b2 + 3 * s - 3 * c3)
    (hnot11 : ¬ (b2 = 1 ∧ c3 = 1)) (h5kp : 5 * kp ≤ 2 * p - 4)
    (hpt : 2 * (p - 1) - 1 + b2 + (c3 - 1) ≤ 5 * kp + 4)
    (hq_tight : 3 * (q - 1) - 1 ≤ 5 * kq + 4 ∨ 3 * (q - 1) - 1 + b2 ≤ 6 * kq + 5 ∨
      2 * (q - 1) - 1 + (c3 - 1) ≤ 4 * kq + 3 ∨ 2 * (q - 1) - 1 + b2 + (c3 - 1) ≤ 5 * kq + 4) :
    2 * ((q - 1) - kq) + (((q - 1) - kq) - c2) ≤ 2 * kq + min kq (b3 - 1) + 1 := by
  have hbc4 : b2 + c3 ≤ 4 := by clear * - hp3 hb2 hc3 hpt h5kp; omega
  have hpair_enum : (b2 = 1 ∧ c3 = 2) ∨ (b2 = 1 ∧ c3 = 3) ∨
      (b2 = 2 ∧ c3 = 1) ∨ (b2 = 2 ∧ c3 = 2) ∨ (b2 = 3 ∧ c3 = 1) := by
    clear * - hb2 hc3 hbc4 hnot11; omega
  have h5p_and_qmod : (5 ≤ p ∧ b2 + c3 = 3 ∧ (q % 5 = 1 ∨ q % 5 = 4)) ∨
      (7 ≤ p ∧ b2 + c3 = 4 ∧ q % 5 = 1) := by
    rcases hpair_enum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have hp5 : 5 ≤ p := by
        by_contra h; rcases (by clear * - hp3 h; omega : p = 3 ∨ p = 4) with rfl | rfl <;>
          (clear * - hpt h5kp; omega)
      have hp_mod : p % 5 = 0 ∨ p % 5 = 2 := by
        have hr : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
        rcases hr with h | h | h | h | h <;> (clear * - hp5 hpt h5kp h; omega)
      clear * - hp5 hp_mod hpq_mod; omega
    · right; clear * - hp3 hpt h5kp hpq_mod; omega
    · left
      have hp5 : 5 ≤ p := by
        by_contra h; rcases (by clear * - hp3 h; omega : p = 3 ∨ p = 4) with rfl | rfl <;>
          (clear * - hpt h5kp; omega)
      have hp_mod : p % 5 = 0 ∨ p % 5 = 2 := by
        have hr : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
        rcases hr with h | h | h | h | h <;> (clear * - hp5 hpt h5kp h; omega)
      clear * - hp5 hp_mod hpq_mod; omega
    · right; clear * - hp3 hpt h5kp hpq_mod; omega
    · right; clear * - hp3 hpt h5kp hpq_mod; omega
  have h5kq : 2 * q - 3 ≤ 5 * kq := by
    rcases hq_tight with hqt | hqt | hqt | hqt
    · clear * - hpq h5p_and_qmod hqt; omega
    · clear * - hpq hb2 h5p_and_qmod hqt; omega
    · have hq6 : 6 ≤ q := by clear * - hpq h5p_and_qmod; omega
      clear * - hc3 hq6 h5p_and_qmod hqt; omega
    · clear * - h5p_and_qmod hqt; omega
  clear * - hpq hs3 hb2 hc3 hb3_c3 hpq_mod hc2_eq h5p_and_qmod h5kq; omega

/-- Exhaustive arithmetic check for `b, c ⊆ {2, 3}` when `¬(b2 = 1 ∧ c3 = 1)` and `¬ 1tree_cycle`:
    at least one of `f1 = p - 1` or `f1 = q - 1` satisfies the `WB_33` lower/cardinality bounds at `wb33CanKb`. -/
private lemma wb33_canon_works {d p q s b2 b3 c2 c3 : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs3 : 3 ≤ s)
    (hb2 : 1 ≤ b2) (hc3 : 1 ≤ c3) (hb3_c3 : b3 + c3 = 2 * s)
    (hsum_b : 2 * b2 + 3 * b3 = d) (hsum_c : 2 * c2 + 3 * c3 = d)
    (hab : s + 2 ≤ b2 + b3) (hbc : b2 + b3 ≤ c2 + c3)
    (hpq_sum : p + q = (b2 + b3) + (c2 + c3)) (hd : p + q + s = d)
    (hnot11 : ¬ (b2 = 1 ∧ c3 = 1))
    (hnot1t : ¬ (p < q ∧ b2 ≥ p - 1 ∧ c2 ≥ p)) :
    (let f₁ := p - 1
     let kb := wb33CanKb f₁ b2 c3
     kb ≤ b2 + b3 - 2 ∧ f₁ - kb ≤ c2 + c3 - 1 ∧
     2 * (f₁ - kb) + ((f₁ - kb) - c2) ≤ 2 * kb + min kb (b3 - 1) + 1) ∨
    (let f₁ := q - 1
     let kb := wb33CanKb f₁ b2 c3
     kb ≤ b2 + b3 - 2 ∧ f₁ - kb ≤ c2 + c3 - 1 ∧
     2 * (f₁ - kb) + ((f₁ - kb) - c2) ≤ 2 * kb + min kb (b3 - 1) + 1) := by
  by_cases hp_ok :
      wb33CanKb (p - 1) b2 c3 ≤ b2 + b3 - 2 ∧
      (p - 1) - wb33CanKb (p - 1) b2 c3 ≤ c2 + c3 - 1 ∧
      2 * ((p - 1) - wb33CanKb (p - 1) b2 c3) + (((p - 1) - wb33CanKb (p - 1) b2 c3) - c2) ≤
        2 * wb33CanKb (p - 1) b2 c3 + min (wb33CanKb (p - 1) b2 c3) (b3 - 1) + 1
  · exact Or.inl hp_ok
  · right
    dsimp only
    rcases wb33CanKb_linear (p - 1) b2 c3 with ⟨hp1, hp2, hp3l, hp4, hp_tight⟩
    rcases wb33CanKb_linear (q - 1) b2 c3 with ⟨hq1, hq2, hq3l, hq4, hq_tight⟩
    generalize wb33CanKb (p - 1) b2 c3 = kp at *
    generalize wb33CanKb (q - 1) b2 c3 = kq at *
    have hkp_le_b : kp ≤ b2 + b3 - 2 := by
      clear * - hp3 hpq hsum_b hsum_c hpq_sum hp4; omega
    have hkp_kc_le : (p - 1) - kp ≤ c2 + c3 - 1 := by
      clear * - hp3 hpq hbc hpq_sum; omega
    have hkp_lo_fail :
        2 * kp + min kp (b3 - 1) + 1 <
        2 * ((p - 1) - kp) + (((p - 1) - kp) - c2) := by
      by_contra hle; push Not at hle
      exact hp_ok ⟨hkp_le_b, hkp_kc_le, hle⟩
    clear hp_ok
    have hkq_le_b : kq ≤ b2 + b3 - 2 := by
      clear * - hp3 hsum_b hsum_c hpq_sum hq4; omega
    have hkq_kc_le : (q - 1) - kq ≤ c2 + c3 - 1 := by
      clear * - hp3 hb2 hc3 hb3_c3 hsum_b hsum_c hab hbc hpq_sum hq_tight
      rcases hq_tight with hqt | hqt | hqt | hqt <;> omega
    refine ⟨hkq_le_b, hkq_kc_le, ?_⟩
    have hmp : kp ≤ b3 - 1 := by
      by_contra hlt; push Not at hlt
      rw [min_eq_right (by omega : b3 - 1 ≤ kp)] at hkp_lo_fail
      clear * - hp3 hpq hs3 hb2 hc3 hb3_c3 hsum_b hsum_c hab hbc hpq_sum hd hp_tight hlt hkp_lo_fail
      rcases hp_tight with hpt | hpt | hpt | hpt <;> omega
    rw [min_eq_left hmp] at hkp_lo_fail
    have hc2p : (p - 1) - kp ≤ c2 := by
      by_contra hlt; push Not at hlt
      clear * - hp3 hpq hs3 hb2 hc3 hb3_c3 hsum_b hsum_c hab hbc hpq_sum hd hp_tight hmp hlt hkp_lo_fail
      rcases hp_tight with hpt | hpt | hpt | hpt <;> omega
    have h5kp : 5 * kp ≤ 2 * p - 4 := by
      clear * - hp3 hc2p hkp_lo_fail; omega
    have hpq_mod : p + q = 2 * b2 + 5 * s - 3 * c3 := by
      clear * - hb3_c3 hsum_b hsum_c hpq_sum; omega
    have hc2_eq : c2 = b2 + 3 * s - 3 * c3 := by
      clear * - hb3_c3 hsum_b hsum_c; omega
    rcases hp_tight with hpt | hpt | hpt | hpt
    · exfalso
      have : p = 3 ∨ p = 4 := by clear * - hp3 hpt h5kp; omega
      rcases this with rfl | rfl <;> (clear * - hpt h5kp; omega)
    · exfalso; clear * - hp3 hb2 hpt h5kp; omega
    · exact wb33_canon_case3 hp3 hpq hs3 hb2 hc3 hb3_c3 hpq_mod hc2_eq hnot11 hnot1t h5kp hpt hq_tight
    · exact wb33_canon_case4 hp3 hpq hs3 hb2 hc3 hb3_c3 hpq_mod hc2_eq hnot11 h5kp hpt hq_tight

private lemma realizable_23 {d p q s : ℕ} {b c : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs3 : 3 ≤ s) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q) (hab : s + 2 ≤ b.card) (hbc : b.card ≤ c.card)
    (hb_ge2 : ∀ x ∈ b, 2 ≤ x) (hc_ge2 : ∀ y ∈ c, 2 ≤ y)
    (hb_le3 : ∀ x ∈ b, x ≤ 3) (hc_le3 : ∀ y ∈ c, y ≤ 3)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_eq : b = Multiset.replicate (b.count 2) 2 + Multiset.replicate (b.count 3) 3 :=
    multiset_eq_23 hb_ge2 hb_le3
  have hc_eq : c = Multiset.replicate (c.count 2) 2 + Multiset.replicate (c.count 3) 3 :=
    multiset_eq_23 hc_ge2 hc_le3
  set b2 := b.count 2
  set b3 := b.count 3
  set c2 := c.count 2
  set c3 := c.count 3
  have hb_card : b.card = b2 + b3 := by
    have := congrArg Multiset.card hb_eq; simp at this; exact this
  have hc_card : c.card = c2 + c3 := by
    have := congrArg Multiset.card hc_eq; simp at this; exact this
  have hsum_b : 2 * b2 + 3 * b3 = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; omega
  have hsum_c : 2 * c2 + 3 * c3 = d := by
    have := congrArg Multiset.sum hc_eq; simp at this; omega
  have hb3_pos : 1 ≤ b3 := by
    rcases exists_odd_mem_of_gcd_one hbgcd with ⟨w, hw, hodd⟩
    have h1 := hb_ge2 w hw; have h2 := hb_le3 w hw
    have hw3 : w = 3 := by omega
    exact Multiset.count_pos.mpr (hw3 ▸ hw)
  have hc3_pos : 1 ≤ c3 := by
    rcases exists_odd_mem_of_gcd_one hcgcd with ⟨v, hv, hodd⟩
    have h1 := hc_ge2 v hv; have h2 := hc_le3 v hv
    have hv3 : v = 3 := by omega
    exact Multiset.count_pos.mpr (hv3 ▸ hv)
  have hb2_pos : 1 ≤ b2 := by
    by_contra h0
    have hb20 : b2 = 0 := by omega
    have h3dvd : 3 ∣ b.gcd := Multiset.dvd_gcd.mpr (fun x hx => by
      have h1 := hb_ge2 x hx; have h2 := hb_le3 x hx
      have hne2 : x ≠ 2 := fun hx2 => by
        have : 1 ≤ b.count 2 := Multiset.count_pos.mpr (hx2 ▸ hx)
        omega
      have : x = 3 := by omega
      rw [this])
    rw [hbgcd] at h3dvd; omega
  have hb3_c3 : b3 + c3 = 2 * s := by omega
  by_cases h1t : p < q ∧ p - 1 ≤ b2 ∧ p ≤ c2
  · exact realizable_1tree_cycle hp3 h1t.1 hd hcard hb_ge2 hc_ge2 hbsum hcsum hbgcd hcgcd
      (Or.inl ⟨h1t.2.1, h1t.2.2⟩)
  · by_cases h11 : b2 = 1 ∧ c3 = 1
    · -- Exact mod-5 closed form for b = {2, 3^(2s-1)}, c = {2^(3s-2), 3}!
      rcases h11 with ⟨hb2_1, hc3_1⟩
      have hb3_eq : b3 = 2 * s - 1 := by omega
      have hc2_eq : c2 = 3 * s - 2 := by omega
      have hpq_5 : p + q = 5 * s - 1 := by omega
      by_cases hp_mod : p % 5 = 1 ∨ p % 5 = 4
      · -- WB_33 on f1 = p - 1 with kb = 2 * (p - 1) / 5!
        let f₁ := p - 1
        let f₂ := q - 1
        let kb := 2 * f₁ / 5
        let tb := 2 * f₁ - 4 * kb - 1
        have hres := realizable_WB_33 (f₁ := f₁) (f₂ := f₂) (s := s) (b2 := b2) (b3 := b3)
          (c2 := c2) (c3 := c3) (kb := kb) (tb := tb) (tc := 0)
          hb3_pos hc3_pos hsum_b hsum_c (by omega) (by omega)
          (by dsimp only [kb, f₁]; omega) (by dsimp only [kb, f₁]; omega)
          (by dsimp only [kb, f₁]; omega) (by dsimp only [tb, kb, f₁]; omega)
          (by dsimp only [tb, kb, f₁]; omega) (by dsimp only [tb, kb, f₁]; omega)
          (by omega) (by omega) (by dsimp only [kb, f₁]; omega) (by dsimp only [tb, kb, f₁]; omega)
        rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx, show f₁ + 1 = p by omega, show f₂ + 1 = q by omega],
          by rw [hfy, ← hb_eq], by rw [hfz, ← hc_eq], hxyz, htr⟩
      · by_cases hq_mod : q % 5 = 1 ∨ q % 5 = 4
        · -- WB_33 on f1 = q - 1 with kb = 2 * (q - 1) / 5!
          let f₁ := q - 1
          let f₂ := p - 1
          let kb := 2 * f₁ / 5
          let tb := 2 * f₁ - 4 * kb - 1
          have hres := realizable_WB_33 (f₁ := f₁) (f₂ := f₂) (s := s) (b2 := b2) (b3 := b3)
            (c2 := c2) (c3 := c3) (kb := kb) (tb := tb) (tc := 0)
            hb3_pos hc3_pos hsum_b hsum_c (by omega) (by omega)
            (by dsimp only [kb, f₁]; omega) (by dsimp only [kb, f₁]; omega)
            (by dsimp only [kb, f₁]; omega) (by dsimp only [tb, kb, f₁]; omega)
            (by dsimp only [tb, kb, f₁]; omega) (by dsimp only [tb, kb, f₁]; omega)
            (by omega) (by omega) (by dsimp only [kb, f₁]; omega) (by dsimp only [tb, kb, f₁]; omega)
          rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z,
            by rw [hfx, show f₁ + 1 = q by omega, show f₂ + 1 = p by omega, Multiset.cons_swap],
            by rw [hfy, ← hb_eq], by rw [hfz, ← hc_eq], hxyz, htr⟩
        · -- Then p % 5 = 2 and q % 5 = 2 (so p >= 7, q >= 7)! L2_WW33 hits f1 = p - 2!
          have hp_mod2 : p % 5 = 2 := by omega
          have hp_ge7 : 7 ≤ p := by omega
          let f₁ := p - 2
          let f₂ := q - 2
          let kb := 2 * f₁ / 5
          let tb := kb - 1
          have hres := realizable_L2_33 (f₁ := f₁) (f₂ := f₂) (s := s) (b2 := b2) (b3 := b3)
            (c2 := c2) (c3 := c3) (kb := kb) (tb := tb) (tc := 0)
            (by omega) (by omega) hsum_b hsum_c (by omega) (by omega)
            (by dsimp only [kb, f₁]; omega) (by dsimp only [kb, f₁]; omega)
            (by dsimp only [kb, f₁]; omega) (by dsimp only [tb, kb, f₁]; omega)
            (by dsimp only [tb, kb, f₁]; omega) (by dsimp only [tb, kb, f₁]; omega)
            (by omega) (by omega) (by dsimp only [kb, f₁]; omega) (by dsimp only [tb, kb, f₁]; omega)
          rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
          exact ⟨x, y, z, by rw [hfx, show f₁ + 2 = p by omega, show f₂ + 2 = q by omega],
            by rw [hfy, ← hb_eq], by rw [hfz, ← hc_eq], hxyz, htr⟩
    · -- General case: ¬(b2 = 1 ∧ c3 = 1) -> wb33_canon_works gives f1 = p - 1 or f1 = q - 1!
      have hcan := wb33_canon_works hp3 hpq hs3 hb2_pos hc3_pos hb3_c3 hsum_b hsum_c
        (by omega) (by omega) (by omega) hd h11 h1t
      rcases hcan with ⟨hkb_le, hkc_le, hlo⟩ | ⟨hkb_le, hkc_le, hlo⟩
      · have hhi := wb33CanKb_hi (f₁ := p - 1) (b2 := b2) (c3 := c3) (by omega) hc3_pos
        rcases wb33_of_kb hb3_pos hc3_pos hkb_le hhi.1 hkc_le hhi.2 hlo with
          ⟨tb, tc, ht1, ht2, ht3, ht4, ht5, ht6, hbal⟩
        rcases realizable_WB_33 (f₁ := p - 1) (f₂ := q - 1) (s := s)
            (b2 := b2) (b3 := b3) (c2 := c2) (c3 := c3)
            (kb := wb33CanKb (p - 1) b2 c3) (tb := tb) (tc := tc)
            hb3_pos hc3_pos hsum_b hsum_c (by omega) (by omega)
            hkb_le hhi.1 hkc_le ht1 ht2 ht3 ht4 ht5 ht6 hbal with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx, show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega],
          by rw [hfy, ← hb_eq], by rw [hfz, ← hc_eq], hxyz, htr⟩
      · have hhi := wb33CanKb_hi (f₁ := q - 1) (b2 := b2) (c3 := c3) (by omega) hc3_pos
        rcases wb33_of_kb hb3_pos hc3_pos hkb_le hhi.1 hkc_le hhi.2 hlo with
          ⟨tb, tc, ht1, ht2, ht3, ht4, ht5, ht6, hbal⟩
        rcases realizable_WB_33 (f₁ := q - 1) (f₂ := p - 1) (s := s)
            (b2 := b2) (b3 := b3) (c2 := c2) (c3 := c3)
            (kb := wb33CanKb (q - 1) b2 c3) (tb := tb) (tc := tc)
            hb3_pos hc3_pos hsum_b hsum_c (by omega) (by omega)
            hkb_le hhi.1 hkc_le ht1 ht2 ht3 ht4 ht5 ht6 hbal with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z,
          by rw [hfx, show q - 1 + 1 = q by omega, show p - 1 + 1 = p by omega, Multiset.cons_swap],
          by rw [hfy, ← hb_eq], by rw [hfz, ← hc_eq], hxyz, htr⟩

/-! ### Section 5: Structural Decomposition of `a` and Reduction `H1.R1.H3.R1` -/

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

/-- Uniqueness of `(p, q)` with `p ≤ q` in `p ::ₘ q ::ₘ replicate s 1`. -/
private lemma pq_unique_of_eq {p q p' q' s : ℕ}
    (hp : 3 ≤ p) (hpq : p ≤ q) (hp'q' : p' < q')
    (heq : p ::ₘ q ::ₘ Multiset.replicate s 1 = p' ::ₘ q' ::ₘ Multiset.replicate s 1) :
    p = p' ∧ q = q' := by
  have h1 : p ::ₘ q ::ₘ (0 : Multiset ℕ) = p' ::ₘ q' ::ₘ 0 := by
    have h := congrArg (Multiset.filter (2 ≤ ·)) heq
    have hrep : (Multiset.replicate s 1).filter (2 ≤ ·) = 0 := by
      rw [Multiset.filter_eq_nil]; intro x hx; rw [Multiset.eq_of_mem_replicate hx]; omega
    have hp'_ge2 : 2 ≤ p' := by
      have hm : p' ∈ p ::ₘ q ::ₘ Multiset.replicate s 1 := by
        rw [heq]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hm with rfl | hm'
      · omega
      · rcases Multiset.mem_cons.mp hm' with rfl | hm''
        · omega
        · have hp1 : p' = 1 := Multiset.eq_of_mem_replicate hm''
          have hq'm : q' ∈ p ::ₘ q ::ₘ Multiset.replicate s 1 := by
            rw [heq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
          have hcard := congrArg (fun m => (m.filter (2 ≤ ·)).card) heq
          rw [Multiset.filter_cons_of_pos _ (by omega : 2 ≤ p),
              Multiset.filter_cons_of_pos _ (by omega : 2 ≤ q), hrep] at hcard
          rw [hp1, Multiset.filter_cons_of_neg _ (by omega : ¬ 2 ≤ 1)] at hcard
          by_cases hq2 : 2 ≤ q'
          · rw [Multiset.filter_cons_of_pos _ hq2, hrep] at hcard; simp at hcard
          · rw [Multiset.filter_cons_of_neg _ hq2, hrep] at hcard; simp at hcard
    rw [Multiset.filter_cons_of_pos _ (by omega : 2 ≤ p),
        Multiset.filter_cons_of_pos _ (by omega : 2 ≤ q),
        Multiset.filter_cons_of_pos _ hp'_ge2,
        Multiset.filter_cons_of_pos _ (by omega : 2 ≤ q'), hrep] at h
    exact h
  have hmem1 : p' ∈ ({p, q} : Multiset ℕ) := by
    have : p' ∈ p' ::ₘ q' ::ₘ (0 : Multiset ℕ) := Multiset.mem_cons_self _ _
    rw [← h1] at this; exact this
  have hsum : p + q = p' + q' := by
    have := congrArg Multiset.sum h1; simp at this; exact this
  rcases Multiset.mem_cons.mp hmem1 with rfl | hmem2
  · exact ⟨rfl, by omega⟩
  · have hq : p' = q := Multiset.mem_singleton.mp hmem2
    omega

/-- Leaf 1 of `H1.R1.H3.R1`: `2 ∉ b` and `max(b ++ c) ≥ 4`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    5 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 2 →
    2 ∉ a →
    1 ∉ b ∧ 1 ∉ c →
    2 ∉ b →
    ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Leaf 2 of `H1.R1.H3.R1`: `2 ∈ b`, `max(b ++ c) ≥ 4`, not Class 3, and not `1tree_cycle`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    5 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 2 →
    2 ∉ a →
    1 ∉ b ∧ 1 ∉ c →
    2 ∈ b →
    ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1) →
    (∀ p q : ℕ, a = p ::ₘ q ::ₘ Multiset.replicate (a.card - 2) 1 → p < q →
      ¬ ((p - 1 ≤ b.count 2 ∧ p ≤ c.count 2) ∨ (p - 1 ≤ c.count 2 ∧ p ≤ b.count 2))) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 d hd10 a b c ha hb hc ha5 hab hbc hsum hc6 hr2 h2a hno1 hal hbl hcl hlcm
  rcases decompose_a_r2 ha ha5 hr2 h2a with ⟨p, q, s, hp3, hpq, hs3, hacard, hpqs, ha_eq⟩
  have hb_ge2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
    have hpos := hb.1 x hx
    have hne1 : x ≠ 1 := fun h1 => hno1.1 (h1 ▸ hx)
    omega
  have hc_ge2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by
    have hpos := hc.1 y hy
    have hne1 : y ≠ 1 := fun h1 => hno1.2 (h1 ▸ hy)
    omega
  have hbc_card : b.card + c.card = p + q := by omega
  by_cases h23 : (∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)
  · rw [ha_eq]
    exact realizable_23 hp3 hpq hs3 hpqs hbc_card (by omega) hbc
      hb_ge2 hc_ge2 h23.1 h23.2 hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2
  · have hmax4 : (∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y) := by
      by_contra hneg
      push Not at hneg
      exact h23 ⟨fun x hx => by have := hneg.1 x hx; omega,
                 fun y hy => by have := hneg.2 y hy; omega⟩
    by_cases h2b : 2 ∈ b
    · by_cases hcl3 : (b.filter (fun n => n % 2 = 1)).card = 1 ∧
          (c.filter (fun n => n % 2 = 1)).card = 1
      · rw [ha_eq]
        exact realizable_class3 hp3 hpq hs3 hpqs hbc_card (by omega) hbc
          hb_ge2 hc_ge2 hb.2.1 hc.2.1 hcl3.1 hcl3.2
      · by_cases h1t : p < q ∧ ((p - 1 ≤ b.count 2 ∧ p ≤ c.count 2) ∨
            (p - 1 ≤ c.count 2 ∧ p ≤ b.count 2))
        · rw [ha_eq]
          exact realizable_1tree_cycle hp3 h1t.1 hpqs hbc_card hb_ge2 hc_ge2
            hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 h1t.2
        · apply h2 d hd10 a b c ha hb hc ha5 hab hbc hsum hc6 hr2 h2a hno1 h2b hmax4 hcl3 _ hal hbl hcl hlcm
          intro p' q' ha_eq' hp'q' hcond'
          have hs_eq : a.card - 2 = s := by omega
          rw [hs_eq] at ha_eq'
          have huniq := pq_unique_of_eq hp3 hpq hp'q' (ha_eq.symm.trans ha_eq')
          exact h1t ⟨huniq.1 ▸ huniq.2 ▸ hp'q', huniq.1 ▸ hcond'⟩
    · exact h1 d hd10 a b c ha hb hc ha5 hab hbc hsum hc6 hr2 h2a hno1 h2b hmax4 hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
