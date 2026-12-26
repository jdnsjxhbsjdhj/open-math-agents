import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapted from the checked triangular realization proof for this problem tree.
-- Combinatorial DartMap, Homology, TriangulationContraction, and Schnyder Face-Region
-- induction adapted from proofs/wp-harborth-s-conjecture.R1.H1.lean (@carterleffen).

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2

-- Section 3: Permutation Orbits, Combinatorial Genus-0 Dart Maps, and Grid Map
-- ============================================================================

namespace PermCycles
noncomputable section
open scoped Classical

def cycleSetoid {D : Type} (π : Equiv.Perm D) : Setoid D where
  r := π.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl π, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

abbrev CycleOrbit {D : Type} (π : Equiv.Perm D) : Type := Quotient (cycleSetoid π)

def toOrbit {D : Type} (π : Equiv.Perm D) (d : D) : CycleOrbit π :=
  Quotient.mk (cycleSetoid π) d

lemma toOrbit_eq_iff {D : Type} (π : Equiv.Perm D) (a b : D) :
    toOrbit π a = toOrbit π b ↔ π.SameCycle a b :=
  Quotient.eq

lemma toOrbit_apply {D : Type} (π : Equiv.Perm D) (d : D) :
    toOrbit π (π d) = toOrbit π d :=
  (toOrbit_eq_iff π (π d) d).mpr ⟨-1, by simp⟩

lemma toOrbit_zpow {D : Type} (π : Equiv.Perm D) (k : ℤ) (d : D) :
    toOrbit π ((π ^ k) d) = toOrbit π d :=
  (toOrbit_eq_iff π _ d).mpr ⟨-k, by rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩

lemma toOrbit_pow {D : Type} (π : Equiv.Perm D) (k : ℕ) (d : D) :
    toOrbit π ((π ^ k) d) = toOrbit π d := by
  simpa using toOrbit_zpow π (k : ℤ) d

def numCycles {D : Type} (π : Equiv.Perm D) : ℕ :=
  Nat.card (CycleOrbit π)

lemma numCycles_eq_card {D : Type} [Fintype D] (π : Equiv.Perm D) :
    numCycles π = Fintype.card (CycleOrbit π) :=
  Nat.card_eq_fintype_card

lemma exists_pos_pow_eq {D : Type} [Fintype D] (π : Equiv.Perm D) {a b : D}
    (h : π.SameCycle a b) : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := by
  obtain ⟨m, hm⟩ := h
  have hord : 0 < orderOf π := orderOf_pos π
  let r : ℕ := Int.natMod m (orderOf π)
  have hrm : (π ^ r) a = b := by
    have h1 : (π ^ (r : ℤ)) = π ^ m := by
      have hmod : (r : ℤ) ≡ m [ZMOD (orderOf π : ℤ)] := by
        dsimp [r]; rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
        exact Int.mod_modEq m _
      obtain ⟨q, hq⟩ := hmod.dvd
      have hmq : m = (r : ℤ) + (orderOf π : ℤ) * q := by linarith
      rw [hmq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    simpa [zpow_natCast] using congrArg (fun f : Equiv.Perm D => f a) h1 |>.trans hm
  by_cases hr : 0 < r
  · exact ⟨r, hr, hrm⟩
  · have hr0 : r = 0 := by omega
    refine ⟨orderOf π, hord, ?_⟩
    rw [pow_orderOf_eq_one]; simpa [hr0] using hrm

lemma sameCycle_iff_exists_pow {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) :
    π.SameCycle a b ↔ ∃ k : ℕ, (π ^ k) a = b := by
  constructor
  · intro h; obtain ⟨k, _, hk⟩ := exists_pos_pow_eq π h; exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩

lemma exists_minimal_pos_pow {D : Type} [Fintype D] (π : Equiv.Perm D) {a b : D}
    (h : π.SameCycle a b) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b ∧
      ∀ j, 0 < j → j < k → (π ^ j) a ≠ a ∧ (π ^ j) a ≠ b := by
  have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := exists_pos_pow_eq π h
  let k := Nat.find hex
  have hk : 0 < k ∧ (π ^ k) a = b := Nat.find_spec hex
  refine ⟨k, hk.1, hk.2, ?_⟩
  intro j hj0 hjk
  constructor
  · intro hja
    have hlt : k - j < k := by omega
    have hpos : 0 < k - j := by omega
    have hkj : (π ^ (k - j)) a = b := by
      have := hk.2
      rw [show k = (k - j) + j by omega, pow_add, Equiv.Perm.mul_apply, hja] at this
      exact this
    exact Nat.find_min hex hlt ⟨hpos, hkj⟩
  · intro hjb
    exact Nat.find_min hex hjk ⟨hj0, hjb⟩

private lemma mul_swap_pow_avoid {D : Type} (π : Equiv.Perm D) (a b x : D) (k : ℕ)
    (havoid : ∀ j, j < k → (π ^ j) x ≠ a ∧ (π ^ j) x ≠ b) :
    ((π * Equiv.swap a b) ^ k) x = (π ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ((π * Equiv.swap a b) ^ k) x = (π ^ k) x :=
      ih (fun j hj => havoid j (Nat.lt_succ_of_lt hj))
    rw [pow_succ', Equiv.Perm.mul_apply, hk, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (havoid k (Nat.lt_succ_self k)).1
        (havoid k (Nat.lt_succ_self k)).2,
      ← Equiv.Perm.mul_apply, ← pow_succ']

lemma numCycles_mul_swap_of_not_sameCycle {D : Type} [Fintype D] (π : Equiv.Perm D)
    {a b : D} (hnot : ¬ π.SameCycle a b) :
    numCycles (π * Equiv.swap a b) + 1 = numCycles π := by
  let π' := π * Equiv.swap a b
  have hab : a ≠ b := fun h => hnot (h ▸ Equiv.Perm.SameCycle.refl π a)
  -- Step 1: every element in the π-orbit of a or b is in the π'-orbit of a.
  have hpow_b : ∀ k : ℕ, (π ^ k) b ≠ a := fun k hk => hnot ⟨-(k : ℤ), by
    rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
  have hpow_a : ∀ k : ℕ, (π ^ k) a ≠ b := fun k hk => hnot ⟨k, by simpa using hk⟩
  obtain ⟨kb, hkb0, hkb, hkb_min⟩ := exists_minimal_pos_pow π (Equiv.Perm.SameCycle.refl π b)
  obtain ⟨ka, hka0, hka, hka_min⟩ := exists_minimal_pos_pow π (Equiv.Perm.SameCycle.refl π a)
  have h_a_to_b_step : ∀ j, j < kb → (π' ^ (j + 1)) a = (π ^ (j + 1)) b := by
    intro j hj
    rw [pow_succ, Equiv.Perm.mul_apply]
    have h1 : π' a = π b := by simp [π']
    rw [h1, pow_succ, Equiv.Perm.mul_apply]
    apply mul_swap_pow_avoid
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_b (r + 1)
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hkb_min (r + 1) (by omega) (by omega)).1
  have h_a_to_b : (π' ^ kb) a = b := by
    have := h_a_to_b_step (kb - 1) (by omega)
    rw [show kb - 1 + 1 = kb by omega] at this
    exact this.trans hkb
  have h_b_to_a_step : ∀ j, j < ka → (π' ^ (j + 1)) b = (π ^ (j + 1)) a := by
    intro j hj
    rw [pow_succ, Equiv.Perm.mul_apply]
    have h1 : π' b = π a := by simp [π']
    rw [h1, pow_succ, Equiv.Perm.mul_apply]
    apply mul_swap_pow_avoid
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hka_min (r + 1) (by omega) (by omega)).1
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_a (r + 1)
  have h_same_ab : π'.SameCycle a b := (sameCycle_iff_exists_pow π' a b).mpr ⟨kb, h_a_to_b⟩
  have h_orb_a : ∀ x, π.SameCycle a x → π'.SameCycle a x := by
    intro x hx
    obtain ⟨k, _, hk⟩ := exists_pos_pow_eq π hx
    have hmod : (π ^ (k % ka)) a = x := by
      rw [← hk]
      have hmul : ∀ q : ℕ, (π ^ (ka * q)) a = a := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hka, ih]
      conv_rhs => rw [← Nat.div_add_mod k ka, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases hm : k % ka = 0
    · have hx_eq : x = a := by simpa [hm] using hmod.symm
      rw [hx_eq]
    · have hlt : k % ka < ka := Nat.mod_lt k hka0
      have hstep := h_b_to_a_step (k % ka - 1) (by omega)
      rw [show k % ka - 1 + 1 = k % ka by omega, hmod] at hstep
      exact h_same_ab.trans ((sameCycle_iff_exists_pow π' b x).mpr ⟨k % ka, hstep⟩)
  have h_orb_b : ∀ x, π.SameCycle b x → π'.SameCycle a x := by
    intro x hx
    obtain ⟨k, _, hk⟩ := exists_pos_pow_eq π hx
    have hmod : (π ^ (k % kb)) b = x := by
      rw [← hk]
      have hmul : ∀ q : ℕ, (π ^ (kb * q)) b = b := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkb, ih]
      conv_rhs => rw [← Nat.div_add_mod k kb, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases hm : k % kb = 0
    · have : x = b := by simpa [hm] using hmod.symm
      subst this; exact h_same_ab
    · have hlt : k % kb < kb := Nat.mod_lt k hkb0
      have hstep := h_a_to_b_step (k % kb - 1) (by omega)
      rw [show k % kb - 1 + 1 = k % kb by omega, hmod] at hstep
      exact (sameCycle_iff_exists_pow π' a x).mpr ⟨k % kb, hstep⟩
  -- Step 2: outside S_a ∪ S_b, π' agrees with π on all powers.
  have h_out_pow : ∀ x, ¬ π.SameCycle a x → ¬ π.SameCycle b x →
      ∀ k : ℕ, (π' ^ k) x = (π ^ k) x := by
    intro x hxa hxb k
    apply mul_swap_pow_avoid
    intro j _
    constructor
    · intro heq; exact hxa ⟨-(j : ℤ), by
        rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
    · intro heq; exact hxb ⟨-(j : ℤ), by
        rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
  have h_iff : ∀ x y, π'.SameCycle x y ↔
      π.SameCycle x y ∨
      ((π.SameCycle a x ∨ π.SameCycle b x) ∧ (π.SameCycle a y ∨ π.SameCycle b y)) := by
    intro x y
    constructor
    · intro hxy
      by_cases hx : π.SameCycle a x ∨ π.SameCycle b x
      · by_cases hy : π.SameCycle a y ∨ π.SameCycle b y
        · exact Or.inr ⟨hx, hy⟩
        · push Not at hy
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π' y x).mp hxy.symm
          rw [h_out_pow y hy.1 hy.2 k] at hk
          have hpy : π.SameCycle y x := (sameCycle_iff_exists_pow π y x).mpr ⟨k, hk⟩
          rcases hx with hxa | hxb
          · exact (hy.1 (hxa.trans hpy.symm)).elim
          · exact (hy.2 (hxb.trans hpy.symm)).elim
      · push Not at hx
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π' x y).mp hxy
        rw [h_out_pow x hx.1 hx.2 k] at hk
        exact Or.inl ((sameCycle_iff_exists_pow π x y).mpr ⟨k, hk⟩)
    · rintro (hxy | ⟨hx, hy⟩)
      · by_cases hxa : π.SameCycle a x
        · exact (h_orb_a x hxa).symm.trans (h_orb_a y (hxa.trans hxy))
        · by_cases hxb : π.SameCycle b x
          · exact (h_orb_b x hxb).symm.trans (h_orb_b y (hxb.trans hxy))
          · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π x y).mp hxy
            exact (sameCycle_iff_exists_pow π' x y).mpr ⟨k, (h_out_pow x hxa hxb k).trans hk⟩
      · have hx' : π'.SameCycle a x := hx.elim (h_orb_a x) (h_orb_b x)
        have hy' : π'.SameCycle a y := hy.elim (h_orb_a y) (h_orb_b y)
        exact hx'.symm.trans hy'
  -- Step 3: construct bijection between {o : CycleOrbit π // o ≠ toOrbit π b} and CycleOrbit π'.
  let f : {o : CycleOrbit π // o ≠ toOrbit π b} → CycleOrbit π' := fun o =>
    Quotient.liftOn o.1 (fun d => toOrbit π' d) (fun x y hxy =>
      (toOrbit_eq_iff π' x y).mpr ((h_iff x y).mpr (Or.inl hxy)))
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨o1, ho1⟩ ⟨o2, ho2⟩ heq
      induction o1 using Quotient.ind with
      | _ x =>
        induction o2 using Quotient.ind with
        | _ y =>
          apply Subtype.ext
          have hxy := (toOrbit_eq_iff π' x y).mp heq
          rcases (h_iff x y).mp hxy with h | ⟨hx, hy⟩
          · exact (toOrbit_eq_iff π x y).mpr h
          · have hxb : ¬ π.SameCycle b x := fun h => ho1 ((toOrbit_eq_iff π x b).mpr h.symm)
            have hyb : ¬ π.SameCycle b y := fun h => ho2 ((toOrbit_eq_iff π y b).mpr h.symm)
            have hxa := hx.resolve_right hxb
            have hya := hy.resolve_right hyb
            exact (toOrbit_eq_iff π x y).mpr (hxa.symm.trans hya)
    · intro o
      induction o using Quotient.ind with
      | _ x =>
        by_cases hxb : π.SameCycle b x
        · refine ⟨⟨toOrbit π a, fun h => hnot ((toOrbit_eq_iff π a b).mp h)⟩, ?_⟩
          exact (toOrbit_eq_iff π' a x).mpr (h_orb_b x hxb)
        · refine ⟨⟨toOrbit π x, fun h => hxb ((toOrbit_eq_iff π x b).mp h).symm⟩, rfl⟩
  have hcard := Fintype.card_of_bijective hf_bij
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard
  have hpos : 1 ≤ Fintype.card (CycleOrbit π) :=
    Fintype.card_pos_iff.mpr ⟨toOrbit π a⟩
  rw [numCycles_eq_card, numCycles_eq_card]
  dsimp only [π'] at hcard
  omega

lemma numCycles_mul_swap_of_sameCycle {D : Type} [Fintype D] (π : Equiv.Perm D)
    {a b : D} (hab : a ≠ b) (hsame : π.SameCycle a b) :
    numCycles π + 1 = numCycles (π * Equiv.swap a b) := by
  let π' := π * Equiv.swap a b
  have hnot : ¬ π'.SameCycle a b := by
    obtain ⟨m, hm0, hm, hm_min⟩ := exists_minimal_pos_pow π hsame.symm
    have hcycle : ∀ j, j < m → (π' ^ (j + 1)) a = (π ^ (j + 1)) b := by
      intro j hj
      rw [pow_succ, Equiv.Perm.mul_apply]
      have h1 : π' a = π b := by simp [π']
      rw [h1, pow_succ, Equiv.Perm.mul_apply]
      apply mul_swap_pow_avoid
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hm_min (r + 1) (by omega) (by omega)).2
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hm_min (r + 1) (by omega) (by omega)).1
    have hloop : (π' ^ m) a = a := by
      have := hcycle (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      exact this.trans hm
    intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π' a b).mp h
    have hmod : (π' ^ (k % m)) a = b := by
      rw [← hk]
      have hmul : ∀ q : ℕ, (π' ^ (m * q)) a = a := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hloop, ih]
      conv_rhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases h0 : k % m = 0
    · simp only [h0, pow_zero, Equiv.Perm.coe_one, id_eq] at hmod; exact hab hmod
    · have hlt : k % m < m := Nat.mod_lt k hm0
      have hs := hcycle (k % m - 1) (by omega)
      rw [show k % m - 1 + 1 = k % m by omega, hmod] at hs
      exact (hm_min (k % m) (by omega) hlt).1 hs.symm
  have h := numCycles_mul_swap_of_not_sameCycle π' hnot
  have hback : π' * Equiv.swap a b = π := by simp [π', mul_assoc]
  rwa [hback] at h

lemma numCycles_mul_swap_le {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) :
    numCycles (π * Equiv.swap a b) ≤ numCycles π + 1 := by
  by_cases hab : a = b
  · subst hab
    have h1 : Equiv.swap a a = (1 : Equiv.Perm D) := Equiv.swap_self a
    rw [h1, mul_one]; omega
  · by_cases hs : π.SameCycle a b
    · have := numCycles_mul_swap_of_sameCycle π hab hs; omega
    · have := numCycles_mul_swap_of_not_sameCycle π hs; omega

lemma numCycles_mul_involution_le {D : Type} [Fintype D] (π α : Equiv.Perm D)
    (hα : ∀ d, α (α d) = d) :
    2 * numCycles (π * α) ≤ 2 * numCycles π + (Finset.univ.filter fun d => α d ≠ d).card := by
  generalize hk : (Finset.univ.filter fun d => α d ≠ d).card = k
  induction k using Nat.strong_induction_on generalizing α with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hα1 : α = 1 := by
        ext d
        have hmem : d ∉ Finset.univ.filter (fun d => α d ≠ d) := by
          rw [Finset.card_eq_zero.mp hk]; simp
        simpa using hmem
      simp [hα1]
    · have hne : (Finset.univ.filter fun d => α d ≠ d).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨d, hd⟩ := hne
      have hda : α d ≠ d := (Finset.mem_filter.mp hd).2
      let t := Equiv.swap d (α d)
      let α' := α * t
      have hα'_sq : ∀ x, α' (α' x) = x := by
        intro x
        by_cases hx1 : x = d
        · subst hx1; simp [α', t, hα]
        · by_cases hx2 : x = α d
          · subst hx2; simp [α', t]
          · have hαx1 : α x ≠ d := fun h => hx2 (by rw [← h, hα])
            have hαx2 : α x ≠ α d := fun h => hx1 (α.injective h)
            simp [α', t, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hαx1 hαx2, hα]
      have hset : (Finset.univ.filter fun x => α' x ≠ x) =
          (Finset.univ.filter fun x => α x ≠ x) \ {d, α d} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        by_cases hx1 : x = d
        · subst hx1; simp [α', t, hα]
        · by_cases hx2 : x = α d
          · subst hx2; simp [α', t, hα]
          · simp [α', t, Equiv.swap_apply_of_ne_of_ne hx1 hx2, hx1, hx2]
      have hsub : ({d, α d} : Finset D) ⊆ Finset.univ.filter fun x => α x ≠ x := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact hda
        · rw [hα]; exact hda.symm
      have hcard2 : ({d, α d} : Finset D).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hda.symm]), Finset.card_singleton]
      have hcard' : (Finset.univ.filter fun x => α' x ≠ x).card = k - 2 := by
        rw [hset, Finset.card_sdiff_of_subset hsub, hk, hcard2]
      have h2le : 2 ≤ k := by rw [← hk, ← hcard2]; exact Finset.card_le_card hsub
      have hih := ih (k - 2) (by omega) α' hα'_sq hcard'
      have hmul : π * α = (π * α') * Equiv.swap d (α d) := by simp [α', t, mul_assoc]
      have hstep := numCycles_mul_swap_le (π * α') d (α d)
      rw [hmul]
      omega

lemma card_even_of_fpf_involution {D : Type} [Fintype D] (α : Equiv.Perm D)
    (hsq : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) :
    2 * (Fintype.card D / 2) = Fintype.card D := by
  have heven : Even (Fintype.card D) := by
    suffices ∀ s : Finset D, (∀ x ∈ s, α x ∈ s) → Even s.card from
      this Finset.univ (fun _ _ => Finset.mem_univ _)
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hclosed
      by_cases hs : s = ∅
      · subst hs; simp
      · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        let s' := s \ {d, α d}
        have hsub : ({d, α d} : Finset D) ⊆ s := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hd
          · rw [Finset.mem_singleton.mp hx]; exact hclosed d hd
        have hlt : s' ⊂ s := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          have : d ∈ s' := heq.symm ▸ hd
          simp [s'] at this
        have hcl' : ∀ x ∈ s', α x ∈ s' := by
          intro x hx
          simp only [s', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
          refine ⟨hclosed x hx.1, fun h => hx.2.2 (by rw [← h, hsq]),
            fun h => hx.2.1 (α.injective h)⟩
        have hev' := ih s' hlt hcl'
        have hcard2 : ({d, α d} : Finset D).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [(hne d).symm]), Finset.card_singleton]
        have hcs : s'.card + 2 = s.card := by
          rw [← hcard2, Finset.card_sdiff_of_subset hsub]
          have := Finset.card_le_card hsub; omega
        rw [← hcs]
        exact hev'.add ⟨1, rfl⟩
  obtain ⟨m, hm⟩ := heven
  omega

-- Skipping a single element x from a permutation π.
def skipElem {D : Type} (π : Equiv.Perm D) (x : D) : Equiv.Perm {d : D // d ≠ x} where
  toFun d := ⟨if π d.1 = x then π x else π d.1, by
    split_ifs with h
    · intro hxx; exact d.2 (π.injective (h.trans hxx.symm))
    · exact h⟩
  invFun d := ⟨if π⁻¹ d.1 = x then π⁻¹ x else π⁻¹ d.1, by
    split_ifs with h
    · intro hxx; exact d.2 (π⁻¹.injective (h.trans hxx.symm))
    · exact h⟩
  left_inv d := by
    apply Subtype.ext
    dsimp only
    by_cases h1 : π d.1 = x
    · simp only [h1, ite_true]
      have h2 : π⁻¹ (π x) = x := by simp
      simp only [h2, ite_true]
      exact π.injective (by simp [h1])
    · simp only [h1, ite_false]
      have h2 : π⁻¹ (π d.1) = d.1 := by simp
      simp only [h2, d.2, ite_false]
  right_inv d := by
    apply Subtype.ext
    dsimp only
    by_cases h1 : π⁻¹ d.1 = x
    · simp only [h1, ite_true]
      have h2 : π (π⁻¹ x) = x := by simp
      simp only [h2, ite_true]
      exact π⁻¹.injective (by simp [h1])
    · simp only [h1, ite_false]
      have h2 : π (π⁻¹ d.1) = d.1 := by simp
      simp only [h2, d.2, ite_false]

@[local simp] lemma skipElem_val {D : Type} (π : Equiv.Perm D) (x : D) (d : {d : D // d ≠ x}) :
    (skipElem π x d).1 = if π d.1 = x then π x else π d.1 := rfl

lemma skipElem_sameCycle_iff {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
    (a b : {d : D // d ≠ x}) :
    (skipElem π x).SameCycle a b ↔ π.SameCycle a.1 b.1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow (skipElem π x) a b).mp h
    suffices ∀ (n : ℕ) (u : {d : D // d ≠ x}), π.SameCycle u.1 ((skipElem π x ^ n) u).1 by
      simpa [hk] using this k a
    intro n
    induction n with
    | zero => intro u; simp [Equiv.Perm.SameCycle.refl]
    | succ n ih =>
      intro u
      rw [pow_succ, Equiv.Perm.mul_apply]
      have hstep : π.SameCycle u.1 (skipElem π x u).1 := by
        dsimp [skipElem]
        split_ifs with h1
        · exact ⟨2, by simp [pow_two, h1]⟩
        · exact ⟨1, by simp⟩
      exact hstep.trans (ih _)
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π a.1 b.1).mp h
    clear h
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      cases k with
      | zero =>
        have : a = b := Subtype.ext (by simpa using hk)
        subst this; exact Equiv.Perm.SameCycle.refl _ _
      | succ k =>
        rw [pow_succ, Equiv.Perm.mul_apply] at hk
        by_cases hax : π a.1 = x
        · cases k with
          | zero =>
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk
            exact (b.2 (hk.symm.trans hax)).elim
          | succ k' =>
            rw [pow_succ, Equiv.Perm.mul_apply, hax] at hk
            let next : {d : D // d ≠ x} := ⟨π x, fun hxx => a.2 (π.injective (hax.trans hxx.symm))⟩
            have hstep : (skipElem π x).SameCycle a next :=
              ⟨1, by apply Subtype.ext; simp [skipElem, hax, next]⟩
            exact hstep.trans (ih k' (by omega) next hk)
        · let next : {d : D // d ≠ x} := ⟨π a.1, hax⟩
          have hstep : (skipElem π x).SameCycle a next :=
            ⟨1, by apply Subtype.ext; simp [skipElem, hax, next]⟩
          exact hstep.trans (ih k (by omega) next hk)

lemma numCycles_skipElem_of_ne {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
    (hx : π x ≠ x) : numCycles (skipElem π x) = numCycles π := by
  let f : CycleOrbit (skipElem π x) → CycleOrbit π := fun o =>
    Quotient.liftOn o (fun d => toOrbit π d.1) (fun a b hab =>
      (toOrbit_eq_iff π a.1 b.1).mpr ((skipElem_sameCycle_iff π x a b).mp hab))
  have hf : Function.Bijective f := by
    constructor
    · intro o1 o2 heq
      induction o1 using Quotient.ind with
      | _ a =>
        induction o2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff (skipElem π x) a b).mpr
            ((skipElem_sameCycle_iff π x a b).mpr ((toOrbit_eq_iff π a.1 b.1).mp heq))
    · intro o
      induction o using Quotient.ind with
      | _ d =>
        by_cases hdx : d = x
        · subst hdx
          refine ⟨toOrbit (skipElem π d) ⟨π d, hx⟩, ?_⟩
          exact toOrbit_apply π d
        · exact ⟨toOrbit (skipElem π x) ⟨d, hdx⟩, rfl⟩
  rw [numCycles_eq_card, numCycles_eq_card]
  exact Fintype.card_of_bijective hf

lemma numCycles_skipElem_of_eq {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
    (hx : π x = x) : numCycles (skipElem π x) + 1 = numCycles π := by
  let f : CycleOrbit (skipElem π x) → {o : CycleOrbit π // o ≠ toOrbit π x} := fun o =>
    Quotient.liftOn o (fun d => ⟨toOrbit π d.1, by
      intro heq
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π x d.1).mp ((toOrbit_eq_iff π d.1 x).mp heq).symm
      have hfix : ∀ n : ℕ, (π ^ n) x = x := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
      exact d.2 (hk.symm.trans (hfix k))⟩) (fun a b hab =>
      Subtype.ext ((toOrbit_eq_iff π a.1 b.1).mpr ((skipElem_sameCycle_iff π x a b).mp hab)))
  have hf : Function.Bijective f := by
    constructor
    · intro o1 o2 heq
      induction o1 using Quotient.ind with
      | _ a =>
        induction o2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff (skipElem π x) a b).mpr
            ((skipElem_sameCycle_iff π x a b).mpr
              ((toOrbit_eq_iff π a.1 b.1).mp (congrArg Subtype.val heq)))
    · rintro ⟨o, ho⟩
      induction o using Quotient.ind with
      | _ d =>
        have hdx : d ≠ x := fun h => ho (by subst h; rfl)
        exact ⟨toOrbit (skipElem π x) ⟨d, hdx⟩, Subtype.ext rfl⟩
  have hc := Fintype.card_of_bijective hf
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hc
  have hpos : 1 ≤ Fintype.card (CycleOrbit π) := Fintype.card_pos_iff.mpr ⟨toOrbit π x⟩
  rw [numCycles_eq_card, numCycles_eq_card]
  omega

lemma numCycles_congr {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (e : D₁ ≃ D₂) (π₁ : Equiv.Perm D₁) (π₂ : Equiv.Perm D₂)
    (he : ∀ d, e (π₁ d) = π₂ (e d)) :
    numCycles π₁ = numCycles π₂ := by
  have hepow : ∀ (n : ℕ) (d : D₁), e ((π₁ ^ n) d) = (π₂ ^ n) (e d) := by
    intro n; induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, he, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hsame : ∀ a b, π₁.SameCycle a b ↔ π₂.SameCycle (e a) (e b) := by
    intro a b
    rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (hepow k a).symm⟩
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((hepow k a).trans hk)⟩
  let f : CycleOrbit π₁ → CycleOrbit π₂ := fun o =>
    Quotient.liftOn o (fun d => toOrbit π₂ (e d))
      (fun a b hab => (toOrbit_eq_iff π₂ _ _).mpr ((hsame a b).mp hab))
  have hf : Function.Bijective f := by
    constructor
    · intro o1 o2 h
      induction o1 using Quotient.ind with
      | _ a =>
        induction o2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff π₁ a b).mpr ((hsame a b).mpr ((toOrbit_eq_iff π₂ _ _).mp h))
    · intro o
      induction o using Quotient.ind with
      | _ y =>
        refine ⟨toOrbit π₁ (e.symm y), ?_⟩
        change toOrbit π₂ (e (e.symm y)) = toOrbit π₂ y
        simp
  rw [numCycles_eq_card, numCycles_eq_card]
  exact Fintype.card_of_bijective hf

-- Skipping two distinct elements a, b from a permutation π.
def skipTwo {D : Type} (π : Equiv.Perm D) (a b : D) (hab : b ≠ a) :
    Equiv.Perm {x : D // x ≠ a ∧ x ≠ b} :=
  let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.trans ((skipElem (skipElem π a) ⟨b, hab⟩).trans e.symm)

@[local simp] lemma skipTwo_val {D : Type} (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
    (d : {x : D // x ≠ a ∧ x ≠ b}) :
    (skipTwo π a b hab d).1 =
      if (if π d.1 = a then π a else π d.1) = b
      then (if π b = a then π a else π b)
      else (if π d.1 = a then π a else π d.1) := by
  dsimp only [skipTwo, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  rw [skipElem_val]
  by_cases h : (if π d.1 = a then π a else π d.1) = b
  · have h' : skipElem π a ⟨d.1, d.2.1⟩ = ⟨b, hab⟩ := Subtype.ext (by rw [skipElem_val]; exact h)
    rw [if_pos h', if_pos h, skipElem_val]
  · have h' : skipElem π a ⟨d.1, d.2.1⟩ ≠ ⟨b, hab⟩ := fun heq =>
      h (by have := congrArg Subtype.val heq; rwa [skipElem_val] at this)
    rw [if_neg h', if_neg h, skipElem_val]

lemma skipTwo_sameCycle_iff {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
    (u v : {x : D // x ≠ a ∧ x ≠ b}) :
    (skipTwo π a b hab).SameCycle u v ↔ π.SameCycle u.1 v.1 := by
  let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpow : ∀ (n : ℕ) (x : {x : D // x ≠ a ∧ x ≠ b}),
      e (((skipTwo π a b hab) ^ n) x) = ((skipElem (skipElem π a) ⟨b, hab⟩) ^ n) (e x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      change e ((e.trans ((skipElem (skipElem π a) ⟨b, hab⟩).trans e.symm)) _) = _
      simp
  have h1 : (skipTwo π a b hab).SameCycle u v ↔
      (skipElem (skipElem π a) ⟨b, hab⟩).SameCycle (e u) (e v) := by
    rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (hpow k u).symm⟩
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((hpow k u).trans hk)⟩
  rw [h1, skipElem_sameCycle_iff, skipElem_sameCycle_iff]
  rfl

lemma numCycles_skipTwo_of_ne {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
    (ha : π a ≠ a) (hb : skipElem π a ⟨b, hab⟩ ≠ ⟨b, hab⟩) :
    numCycles (skipTwo π a b hab) = numCycles π := by
  let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : numCycles (skipTwo π a b hab) = numCycles (skipElem (skipElem π a) ⟨b, hab⟩) :=
    numCycles_congr e _ _ (fun x => by
      change e ((e.trans ((skipElem (skipElem π a) ⟨b, hab⟩).trans e.symm)) x) = _; simp)
  rw [h1, numCycles_skipElem_of_ne _ _ hb, numCycles_skipElem_of_ne _ _ ha]

-- Insert `none` immediately before `some target` in π.
def insertBefore {D : Type} (π : Equiv.Perm D) (t : D) : Equiv.Perm (Option D) where
  toFun
    | none => some t
    | some d => if π d = t then none else some (π d)
  invFun
    | none => some (π⁻¹ t)
    | some d => if d = t then none else some (π⁻¹ d)
  left_inv o := by
    cases o with
    | none => simp
    | some d =>
      dsimp only
      by_cases h : π d = t
      · rw [if_pos h]; exact congrArg some (π.injective (by simp [h]))
      · rw [if_neg h]; simp [h]
  right_inv o := by
    cases o with
    | none => simp
    | some d =>
      dsimp only
      by_cases h : d = t
      · subst h; simp
      · rw [if_neg h]; simp [h]

lemma numCycles_insertBefore {D : Type} [Fintype D] (π : Equiv.Perm D) (t : D) :
    numCycles (insertBefore π t) = numCycles π := by
  have hne : insertBefore π t none ≠ none := by simp [insertBefore]
  rw [← numCycles_skipElem_of_ne (insertBefore π t) none hne]
  let e : {o : Option D // o ≠ none} ≃ D :=
    { toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      invFun := fun d => ⟨some d, Option.some_ne_none d⟩
      left_inv := fun o => by cases h : o.1 with
        | none => exact (o.2 h).elim
        | some d => apply Subtype.ext; simp [h]
      right_inv := fun d => rfl }
  apply numCycles_congr e (skipElem (insertBefore π t) none) π
  rintro ⟨o, ho⟩
  cases o with
  | none => exact (ho rfl).elim
  | some d =>
    by_cases h1 : π d = t <;> simp [e, skipElem, insertBefore, h1]

-- Extend π to `Option D` by fixing `none`.
def extendFix {D : Type} (π : Equiv.Perm D) : Equiv.Perm (Option D) where
  toFun
    | none => none
    | some d => some (π d)
  invFun
    | none => none
    | some d => some (π⁻¹ d)
  left_inv o := by cases o <;> simp
  right_inv o := by cases o <;> simp

lemma numCycles_extendFix {D : Type} [Fintype D] (π : Equiv.Perm D) :
    numCycles (extendFix π) = numCycles π + 1 := by
  have heq : extendFix π none = none := rfl
  have h1 := numCycles_skipElem_of_eq (extendFix π) none heq
  let e : {o : Option D // o ≠ none} ≃ D :=
    { toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      invFun := fun d => ⟨some d, Option.some_ne_none d⟩
      left_inv := fun o => by cases h : o.1 with
        | none => exact (o.2 h).elim
        | some d => apply Subtype.ext; simp [h]
      right_inv := fun d => rfl }
  have h2 : numCycles (skipElem (extendFix π) none) = numCycles π := by
    apply numCycles_congr e (skipElem (extendFix π) none) π
    rintro ⟨o, ho⟩
    cases o with
    | none => exact (ho rfl).elim
    | some d => simp [e, skipElem, extendFix]
  rw [h2] at h1
  exact h1.symm

end
end PermCycles

open PermCycles

-- Combinatorial DartMap structure.
structure DartMap (D : Type) where
  α : Equiv.Perm D
  σ : Equiv.Perm D
  α_sq : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d

namespace DartMap
noncomputable section
open scoped Classical

variable {D : Type} (M : DartMap D)

def φ : Equiv.Perm D := M.σ * M.α

abbrev Vert : Type := CycleOrbit M.σ
abbrev Face : Type := CycleOrbit M.φ

def src (d : D) : M.Vert := toOrbit M.σ d
def dst (d : D) : M.Vert := M.src (M.α d)
def face (d : D) : M.Face := toOrbit M.φ d

def V : ℕ := numCycles M.σ
def F : ℕ := numCycles M.φ
def E : ℕ := let _ := M; Nat.card D / 2

lemma α_inv : M.α⁻¹ = M.α := by
  ext d; exact M.α.injective (by simp [M.α_sq])

lemma src_σ (d : D) : M.src (M.σ d) = M.src d := toOrbit_apply M.σ d

lemma face_φ (d : D) : M.face (M.φ d) = M.face d := toOrbit_apply M.φ d

lemma face_α (d : D) : M.face (M.α d) = M.face (M.σ d) := by
  have h : M.φ (M.α d) = M.σ d := by simp [φ, M.α_sq]
  rw [← h, M.face_φ]

def graph : SimpleGraph M.Vert where
  Adj u v := u ≠ v ∧ ∃ d : D, M.src d = u ∧ M.dst d = v
  symm := ⟨by
    rintro u v ⟨hne, d, h1, h2⟩
    exact ⟨hne.symm, M.α d, h2, by simpa [dst, M.α_sq] using h1⟩⟩
  loopless := ⟨by rintro u ⟨hne, _⟩; exact hne rfl⟩

def IsConnected : Prop := Nonempty D ∧ M.graph.Connected

def IsGenusZero : Prop := M.IsConnected ∧ M.V + M.F = M.E + 2

def IsSimple : Prop :=
  (∀ d : D, M.src d ≠ M.dst d) ∧
  (∀ d e : D, M.src d = M.src e → M.dst d = M.dst e → d = e)

def IsTriangulation : Prop :=
  M.IsGenusZero ∧ M.IsSimple ∧ (∀ d : D, (M.φ ^ 3) d = d)

variable [Fintype D]

lemma two_mul_E : 2 * M.E = Fintype.card D := by
  rw [E, Nat.card_eq_fintype_card]
  exact card_even_of_fpf_involution M.α M.α_sq M.α_ne

omit [Fintype D] in
lemma adj_src_dst_of_ne {d : D} (h : M.src d ≠ M.dst d) : M.graph.Adj (M.src d) (M.dst d) :=
  ⟨h, d, rfl, rfl⟩

omit [Fintype D] in
lemma reachable_src_dst (d : D) : M.graph.Reachable (M.src d) (M.dst d) := by
  by_cases h : M.src d = M.dst d
  · rw [h]
  · exact (M.adj_src_dst_of_ne h).reachable

-- Contracting a non-loop edge {d, α d} when card D >= 4.
def contractEdge (d : D) : DartMap {x : D // x ≠ d ∧ x ≠ M.α d} where
  α :=
    { toFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      invFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      left_inv := fun x => Subtype.ext (M.α_sq x.1)
      right_inv := fun x => Subtype.ext (M.α_sq x.1) }
  σ := skipTwo (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d)
  α_sq := fun x => Subtype.ext (M.α_sq x.1)
  α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)

lemma contractEdge_card (d : D) :
    Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} + 2 = Fintype.card D := by
  have hsub : ({d, M.α d} : Finset D) ⊆ Finset.univ := Finset.subset_univ _
  have hcard2 : ({d, M.α d} : Finset D).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [(M.α_ne d).symm]), Finset.card_singleton]
  have heq : Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} =
      (Finset.univ \ ({d, M.α d} : Finset D)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext x; simp [not_or]
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard2]
  have hle : 2 ≤ Fintype.card D := by
    rw [← hcard2, ← Finset.card_univ]; exact Finset.card_le_card hsub
  omega

lemma contractEdge_E (d : D) : (M.contractEdge d).E + 1 = M.E := by
  have h1 := M.two_mul_E
  have h2 := (M.contractEdge d).two_mul_E
  have h3 := M.contractEdge_card d
  omega

-- Explicit formula for φ of contractEdge: it is just skipping d and α d in M.φ!
omit [Fintype D] in
lemma contractEdge_φ_eq (d : D) :
    (M.contractEdge d).φ = skipTwo M.φ d (M.α d) (M.α_ne d) := by
  ext ⟨x, hxd, hxαd⟩
  have hαx_ne_d : M.α x ≠ d := fun h => hxαd (M.α.injective (h.trans (M.α_sq d).symm))
  have hαx_ne_αd : M.α x ≠ M.α d := fun h => hxd (M.α.injective h)
  have hσ1_αx : (M.σ * Equiv.swap d (M.α d)) (M.α x) = M.φ x := by
    simp [φ, Equiv.swap_apply_of_ne_of_ne hαx_ne_d hαx_ne_αd]
  have hσ1_d : (M.σ * Equiv.swap d (M.α d)) d = M.φ d := by simp [φ]
  have hσ1_αd : (M.σ * Equiv.swap d (M.α d)) (M.α d) = M.φ (M.α d) := by simp [φ, M.α_sq]
  change ((skipTwo (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d))
    ((M.contractEdge d).α ⟨x, hxd, hxαd⟩)).1 = (skipTwo M.φ d (M.α d) (M.α_ne d) ⟨x, hxd, hxαd⟩).1
  rw [skipTwo_val, skipTwo_val]
  change (if (if (M.σ * Equiv.swap d (M.α d)) (M.α x) = d then (M.σ * Equiv.swap d (M.α d)) d
      else (M.σ * Equiv.swap d (M.α d)) (M.α x)) = M.α d
    then if (M.σ * Equiv.swap d (M.α d)) (M.α d) = d then (M.σ * Equiv.swap d (M.α d)) d
      else (M.σ * Equiv.swap d (M.α d)) (M.α d)
    else if (M.σ * Equiv.swap d (M.α d)) (M.α x) = d then (M.σ * Equiv.swap d (M.α d)) d
      else (M.σ * Equiv.swap d (M.α d)) (M.α x)) = _
  simp only [hσ1_αx, hσ1_d, hσ1_αd]

lemma fix_orbit_unique {D : Type} [Fintype D] (π : Equiv.Perm D) {d x : D}
    (hfix : π d = d) (hs : π.SameCycle d x) : x = d := by
  obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π d x).mp hs
  have hpow : ∀ n : ℕ, (π ^ n) d = d := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  exact hk.symm.trans (hpow k)

lemma contractEdge_not_isolated (d : D) (hconn : M.IsConnected) (hne : M.src d ≠ M.dst d)
    (hcard : 4 ≤ Fintype.card D) :
    ¬ (M.σ (M.α d) = M.α d ∧ M.σ d = d) := by
  rintro ⟨h1, h2⟩
  have hcard' := M.contractEdge_card d
  have hne' : Nonempty {x : D // x ≠ d ∧ x ≠ M.α d} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨x, hxd, hxαd⟩⟩ := hne'
  have hclosed' : ∀ {a b : M.Vert}, M.graph.Walk a b →
      (a = M.src d ∨ a = M.dst d) → (b = M.src d ∨ b = M.dst d) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons u z _ hadj _ ih =>
      intro hu
      apply ih
      rcases hadj with ⟨_, e, heu, hez⟩
      rcases hu with rfl | rfl
      · have hed : e = d := fix_orbit_unique M.σ h2 ((toOrbit_eq_iff M.σ d e).mp heu.symm)
        subst hed; exact Or.inr hez.symm
      · have hed : e = M.α d := fix_orbit_unique M.σ h1 ((toOrbit_eq_iff M.σ (M.α d) e).mp heu.symm)
        subst hed; exact Or.inl (by simpa [dst, M.α_sq] using hez.symm)
  obtain ⟨w⟩ := hconn.2 (M.src d) (M.src x)
  rcases hclosed' w (Or.inl rfl) with hx1 | hx2
  · exact hxd (fix_orbit_unique M.σ h2 ((toOrbit_eq_iff M.σ d x).mp hx1.symm))
  · exact hxαd (fix_orbit_unique M.σ h1 ((toOrbit_eq_iff M.σ (M.α d) x).mp hx2.symm))

-- The canonical surjection M.Vert → (M.contractEdge d).Vert when contracting non-loop d with card D >= 4.
lemma contractEdge_sameCycle_iff (d : D) (hne : M.src d ≠ M.dst d)
    (a b : {x : D // x ≠ d ∧ x ≠ M.α d}) :
    (M.contractEdge d).σ.SameCycle a b ↔
      M.σ.SameCycle a.1 b.1 ∨
      ((M.σ.SameCycle d a.1 ∨ M.σ.SameCycle (M.α d) a.1) ∧
       (M.σ.SameCycle d b.1 ∨ M.σ.SameCycle (M.α d) b.1)) := by
  let σ₁ := M.σ * Equiv.swap d (M.α d)
  change (skipTwo σ₁ d (M.α d) (M.α_ne d)).SameCycle a b ↔ _
  rw [skipTwo_sameCycle_iff]
  have hnot_same : ¬ M.σ.SameCycle d (M.α d) := fun h => hne ((toOrbit_eq_iff M.σ _ _).mpr h)
  have hswap_iff : ∀ x y : D, σ₁.SameCycle x y ↔
      M.σ.SameCycle x y ∨
      ((M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x) ∧
       (M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y)) := by
    have hpow_b : ∀ k : ℕ, (M.σ ^ k) (M.α d) ≠ d := fun k hk =>
      hnot_same (Equiv.Perm.SameCycle.symm ⟨k, by simpa using hk⟩)
    have hpow_a : ∀ k : ℕ, (M.σ ^ k) d ≠ M.α d := fun k hk => hnot_same ⟨k, by simpa using hk⟩
    obtain ⟨kb, hkb0, hkb, hkb_min⟩ := exists_minimal_pos_pow M.σ (Equiv.Perm.SameCycle.refl M.σ (M.α d))
    obtain ⟨ka, hka0, hka, hka_min⟩ := exists_minimal_pos_pow M.σ (Equiv.Perm.SameCycle.refl M.σ d)
    have h_a_to_b_step : ∀ j, j < kb → (σ₁ ^ (j + 1)) d = (M.σ ^ (j + 1)) (M.α d) := by
      intro j hj
      rw [pow_succ, Equiv.Perm.mul_apply]
      have h1' : σ₁ d = M.σ (M.α d) := by simp [σ₁]
      rw [h1', pow_succ, Equiv.Perm.mul_apply]
      apply mul_swap_pow_avoid
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_b (r + 1)
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hkb_min (r + 1) (by omega) (by omega)).1
    have h_a_to_b : (σ₁ ^ kb) d = M.α d := by
      have := h_a_to_b_step (kb - 1) (by omega)
      rw [show kb - 1 + 1 = kb by omega] at this
      exact this.trans hkb
    have h_b_to_a_step : ∀ j, j < ka → (σ₁ ^ (j + 1)) (M.α d) = (M.σ ^ (j + 1)) d := by
      intro j hj
      rw [pow_succ, Equiv.Perm.mul_apply]
      have h1' : σ₁ (M.α d) = M.σ d := by simp [σ₁]
      rw [h1', pow_succ, Equiv.Perm.mul_apply]
      apply mul_swap_pow_avoid
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hka_min (r + 1) (by omega) (by omega)).1
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_a (r + 1)
    have h_same_ab : σ₁.SameCycle d (M.α d) := (sameCycle_iff_exists_pow σ₁ d (M.α d)).mpr ⟨kb, h_a_to_b⟩
    have h_orb_a : ∀ x, M.σ.SameCycle d x → σ₁.SameCycle d x := by
      intro x hx
      obtain ⟨k, _, hk⟩ := exists_pos_pow_eq M.σ hx
      have hmod : (M.σ ^ (k % ka)) d = x := by
        rw [← hk]
        have hmul : ∀ q : ℕ, (M.σ ^ (ka * q)) d = d := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hka, ih]
        conv_rhs => rw [← Nat.div_add_mod k ka, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      by_cases hm : k % ka = 0
      · have hx_eq : x = d := by simpa [hm] using hmod.symm
        rw [hx_eq]
      · have hlt : k % ka < ka := Nat.mod_lt k hka0
        have hstep := h_b_to_a_step (k % ka - 1) (by omega)
        rw [show k % ka - 1 + 1 = k % ka by omega, hmod] at hstep
        exact h_same_ab.trans ((sameCycle_iff_exists_pow σ₁ (M.α d) x).mpr ⟨k % ka, hstep⟩)
    have h_orb_b : ∀ x, M.σ.SameCycle (M.α d) x → σ₁.SameCycle d x := by
      intro x hx
      obtain ⟨k, _, hk⟩ := exists_pos_pow_eq M.σ hx
      have hmod : (M.σ ^ (k % kb)) (M.α d) = x := by
        rw [← hk]
        have hmul : ∀ q : ℕ, (M.σ ^ (kb * q)) (M.α d) = M.α d := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkb, ih]
        conv_rhs => rw [← Nat.div_add_mod k kb, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      by_cases hm : k % kb = 0
      · have : x = M.α d := by simpa [hm] using hmod.symm
        subst this; exact h_same_ab
      · have hlt : k % kb < kb := Nat.mod_lt k hkb0
        have hstep := h_a_to_b_step (k % kb - 1) (by omega)
        rw [show k % kb - 1 + 1 = k % kb by omega, hmod] at hstep
        exact (sameCycle_iff_exists_pow σ₁ d x).mpr ⟨k % kb, hstep⟩
    have h_out_pow : ∀ x, ¬ M.σ.SameCycle d x → ¬ M.σ.SameCycle (M.α d) x →
        ∀ k : ℕ, (σ₁ ^ k) x = (M.σ ^ k) x := by
      intro x hxa hxb k
      apply mul_swap_pow_avoid
      intro j _
      constructor
      · intro heq; exact hxa ⟨-(j : ℤ), by
          rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
      · intro heq; exact hxb ⟨-(j : ℤ), by
          rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
    intro x y
    constructor
    · intro hxy
      by_cases hx : M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x
      · by_cases hy : M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y
        · exact Or.inr ⟨hx, hy⟩
        · push Not at hy
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow σ₁ y x).mp hxy.symm
          rw [h_out_pow y hy.1 hy.2 k] at hk
          have hpy : M.σ.SameCycle y x := (sameCycle_iff_exists_pow M.σ y x).mpr ⟨k, hk⟩
          rcases hx with hxa | hxb
          · exact (hy.1 (hxa.trans hpy.symm)).elim
          · exact (hy.2 (hxb.trans hpy.symm)).elim
      · push Not at hx
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow σ₁ x y).mp hxy
        rw [h_out_pow x hx.1 hx.2 k] at hk
        exact Or.inl ((sameCycle_iff_exists_pow M.σ x y).mpr ⟨k, hk⟩)
    · rintro (hxy | ⟨hx, hy⟩)
      · by_cases hxa : M.σ.SameCycle d x
        · exact (h_orb_a x hxa).symm.trans (h_orb_a y (hxa.trans hxy))
        · by_cases hxb : M.σ.SameCycle (M.α d) x
          · exact (h_orb_b x hxb).symm.trans (h_orb_b y (hxb.trans hxy))
          · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.σ x y).mp hxy
            exact (sameCycle_iff_exists_pow σ₁ x y).mpr ⟨k, (h_out_pow x hxa hxb k).trans hk⟩
      · exact (hx.elim (h_orb_a x) (h_orb_b x)).symm.trans (hy.elim (h_orb_a y) (h_orb_b y))
  exact hswap_iff a.1 b.1

lemma contractEdge_properties (d : D) (hconn : M.IsConnected) (hne : M.src d ≠ M.dst d)
    (hcard : 4 ≤ Fintype.card D) :
    (M.contractEdge d).IsConnected ∧
    (M.contractEdge d).V + 1 = M.V ∧
    (M.contractEdge d).F = M.F ∧
    (M.contractEdge d).E + 1 = M.E ∧
    ∃ (q : M.Vert → (M.contractEdge d).Vert),
      Function.Surjective q ∧
      (∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, q (M.src x.1) = (M.contractEdge d).src x) ∧
      (∀ u v : M.Vert, q u = q v ↔ u = v ∨ (u = M.src d ∧ v = M.dst d) ∨ (u = M.dst d ∧ v = M.src d)) := by
  have hE := M.contractEdge_E d
  have hnot_iso := M.contractEdge_not_isolated d hconn hne hcard
  let σ₁ := M.σ * Equiv.swap d (M.α d)
  let σ₂ := skipElem σ₁ d
  have hnot_same : ¬ M.σ.SameCycle d (M.α d) := fun h => hne ((toOrbit_eq_iff M.σ _ _).mpr h)
  have hV1 : numCycles σ₁ + 1 = M.V := numCycles_mul_swap_of_not_sameCycle M.σ hnot_same
  have hσ1_d : σ₁ d ≠ d := by
    intro h; have : M.σ (M.α d) = d := by simpa [σ₁] using h
    exact hnot_same (Equiv.Perm.SameCycle.symm ⟨1, by simpa using this⟩)
  have hσ2_αd : skipElem σ₁ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    split_ifs at hval with hif
    · exact hnot_iso ⟨by simpa [σ₁] using hval, by simpa [σ₁] using hif⟩
    · exact hnot_same ⟨1, by simpa [σ₁] using hval⟩
  have hV_eq : (M.contractEdge d).V = numCycles σ₁ :=
    numCycles_skipTwo_of_ne σ₁ d (M.α d) (M.α_ne d) hσ1_d hσ2_αd
  have hV : (M.contractEdge d).V + 1 = M.V := by omega
  -- Faces count: M.φ skips d and α d, neither is a fixed point or 2-cycle of M.φ!
  have hφd_ne_d : M.φ d ≠ d := by
    intro h; apply hne
    have : M.src (M.σ (M.α d)) = M.src d := congrArg M.src h
    rw [M.src_σ] at this
    exact this.symm
  have hφ2_αd : skipElem M.φ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    split_ifs at hval with hif
    · exact hnot_iso ⟨by simpa [φ] using hval, by simpa [φ, M.α_sq] using hif⟩
    · exact hnot_same ⟨1, by simpa [φ, M.α_sq] using hval⟩
  have hF : (M.contractEdge d).F = M.F := by
    change numCycles (M.contractEdge d).φ = numCycles M.φ
    rw [M.contractEdge_φ_eq d]
    exact numCycles_skipTwo_of_ne M.φ d (M.α d) (M.α_ne d) hφd_ne_d hφ2_αd
  -- Construct witness dart w0 ∈ {x // x ≠ d ∧ x ≠ α d} in the merged orbit of d and α d.
  have hw0_ex : ∃ w : {x : D // x ≠ d ∧ x ≠ M.α d}, M.src w.1 = M.src d ∨ M.src w.1 = M.dst d := by
    by_cases h1 : M.σ d ≠ d
    · refine ⟨⟨M.σ d, h1, fun h => hnot_same ⟨1, by simpa using h⟩⟩, Or.inl (M.src_σ d)⟩
    · push Not at h1
      have h2 : M.σ (M.α d) ≠ M.α d := fun h => hnot_iso ⟨h, h1⟩
      refine ⟨⟨M.σ (M.α d), fun h => hnot_same (Equiv.Perm.SameCycle.symm ⟨1, by simpa using h⟩), h2⟩,
        Or.inr (M.src_σ (M.α d))⟩
  obtain ⟨w₀, hw₀⟩ := hw0_ex
  let q : M.Vert → (M.contractEdge d).Vert := fun u =>
    if u = M.src d ∨ u = M.dst d then (M.contractEdge d).src w₀
    else
      Quotient.liftOn u (fun x =>
        if h : x ≠ d ∧ x ≠ M.α d then (M.contractEdge d).src ⟨x, h⟩ else (M.contractEdge d).src w₀)
        (fun x y hxy => by
          split_ifs with hx hy hy
          · exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr (Or.inl hxy))
          · push Not at hy
            have h1 : M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x := by
              rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
              · exact Or.inl hxy.symm
              · exact Or.inr hxy.symm
            have h2 : M.σ.SameCycle d w₀.1 ∨ M.σ.SameCycle (M.α d) w₀.1 := by
              rcases hw₀ with h | h
              · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h.symm)
              · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h.symm)
            exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr (Or.inr ⟨h1, h2⟩))
          · push Not at hx
            have h1 : M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y := by
              rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
              · exact Or.inl hxy
              · exact Or.inr hxy
            have h2 : M.σ.SameCycle d w₀.1 ∨ M.σ.SameCycle (M.α d) w₀.1 := by
              rcases hw₀ with h | h
              · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h.symm)
              · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h.symm)
            exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr (Or.inr ⟨h2, h1⟩))
          · rfl)
  have hq_src : ∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, q (M.src x.1) = (M.contractEdge d).src x := by
    intro x
    dsimp [q]
    split_ifs with h
    · apply (toOrbit_eq_iff _ _ _).mpr
      rw [M.contractEdge_sameCycle_iff d hne]
      right
      constructor
      · rcases hw₀ with h' | h'
        · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
        · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
      · rcases h with h' | h'
        · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
        · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
    · change (if h : x.1 ≠ d ∧ x.1 ≠ M.α d then (M.contractEdge d).src ⟨x.1, h⟩
        else (M.contractEdge d).src w₀) = (M.contractEdge d).src x
      simp [x.2]
  have hq_surj : Function.Surjective q := by
    intro v
    induction v using Quotient.ind with
    | _ x => exact ⟨M.src x.1, hq_src x⟩
  have hq_eq : ∀ u v : M.Vert,
      q u = q v ↔ u = v ∨ (u = M.src d ∧ v = M.dst d) ∨ (u = M.dst d ∧ v = M.src d) := by
    intro u v
    induction u using Quotient.ind with
    | _ x =>
      induction v using Quotient.ind with
      | _ y =>
        change q (M.src x) = q (M.src y) ↔
          M.src x = M.src y ∨ (M.src x = M.src d ∧ M.src y = M.dst d) ∨ (M.src x = M.dst d ∧ M.src y = M.src d)
        have hq_merged : ∀ z : D, M.src z = M.src d ∨ M.src z = M.dst d →
            q (M.src z) = (M.contractEdge d).src w₀ := fun z hz => by simp [q, hz]
        by_cases hx : M.src x = M.src d ∨ M.src x = M.dst d
        · by_cases hy : M.src y = M.src d ∨ M.src y = M.dst d
          · rw [hq_merged x hx, hq_merged y hy]
            constructor
            · intro _; rcases hx with h1 | h1 <;> rcases hy with h2 | h2
              · exact Or.inl (h1.trans h2.symm)
              · exact Or.inr (Or.inl ⟨h1, h2⟩)
              · exact Or.inr (Or.inr ⟨h1, h2⟩)
              · exact Or.inl (h1.trans h2.symm)
            · intro _; rfl
          · push Not at hy
            have hy_ne : y ≠ d ∧ y ≠ M.α d :=
              ⟨fun h => hy.1 (by subst h; rfl), fun h => hy.2 (by subst h; rfl)⟩
            rw [hq_merged x hx, hq_src ⟨y, hy_ne⟩]
            constructor
            · intro heq
              have hsc := (M.contractEdge_sameCycle_iff d hne w₀ ⟨y, hy_ne⟩).mp
                ((toOrbit_eq_iff _ _ _).mp heq)
              rcases hsc with h1 | ⟨_, h2 | h2⟩
              · rcases hw₀ with h' | h'
                · exact (hy.1 ((toOrbit_eq_iff M.σ _ _).mpr h1.symm |>.trans h')).elim
                · exact (hy.2 ((toOrbit_eq_iff M.σ _ _).mpr h1.symm |>.trans h')).elim
              · exact (hy.1 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
              · exact (hy.2 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
            · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
              · rcases hx with h1 | h1
                · exact (hy.1 (h.symm.trans h1)).elim
                · exact (hy.2 (h.symm.trans h1)).elim
              · exact (hy.2 h2).elim
              · exact (hy.1 h2).elim
        · push Not at hx
          have hx_ne : x ≠ d ∧ x ≠ M.α d :=
            ⟨fun h => hx.1 (by subst h; rfl), fun h => hx.2 (by subst h; rfl)⟩
          by_cases hy : M.src y = M.src d ∨ M.src y = M.dst d
          · rw [hq_src ⟨x, hx_ne⟩, hq_merged y hy]
            constructor
            · intro heq
              have hsc := (M.contractEdge_sameCycle_iff d hne ⟨x, hx_ne⟩ w₀).mp
                ((toOrbit_eq_iff _ _ _).mp heq)
              rcases hsc with h1 | ⟨h2 | h2, _⟩
              · rcases hw₀ with h' | h'
                · exact (hx.1 ((toOrbit_eq_iff M.σ _ _).mpr h1 |>.trans h')).elim
                · exact (hx.2 ((toOrbit_eq_iff M.σ _ _).mpr h1 |>.trans h')).elim
              · exact (hx.1 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
              · exact (hx.2 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
            · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
              · rcases hy with h2 | h2
                · exact (hx.1 (h.trans h2)).elim
                · exact (hx.2 (h.trans h2)).elim
              · exact (hx.1 h1).elim
              · exact (hx.2 h1).elim
          · push Not at hy
            have hy_ne : y ≠ d ∧ y ≠ M.α d :=
              ⟨fun h => hy.1 (by subst h; rfl), fun h => hy.2 (by subst h; rfl)⟩
            rw [hq_src ⟨x, hx_ne⟩, hq_src ⟨y, hy_ne⟩]
            constructor
            · intro heq
              have hsc := (M.contractEdge_sameCycle_iff d hne ⟨x, hx_ne⟩ ⟨y, hy_ne⟩).mp
                ((toOrbit_eq_iff _ _ _).mp heq)
              rcases hsc with h1 | ⟨h2 | h2, _⟩
              · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mpr h1)
              · exact (hx.1 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
              · exact (hx.2 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
            · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr
                  (Or.inl ((toOrbit_eq_iff M.σ _ _).mp h)))
              · exact (hx.1 h1).elim
              · exact (hx.2 h1).elim
  -- Connectedness of M.contractEdge d
  have hconn' : (M.contractEdge d).IsConnected := by
    have : Nonempty (M.contractEdge d).Vert := ⟨(M.contractEdge d).src w₀⟩
    refine ⟨⟨w₀⟩, ⟨?_⟩⟩
    intro u' v'
    obtain ⟨u, rfl⟩ := hq_surj u'
    obtain ⟨v, rfl⟩ := hq_surj v'
    obtain ⟨w⟩ := hconn.2 u v
    induction w with
    | nil => exact .rfl
    | @cons a b _ hadj _ ih =>
      have hab : (M.contractEdge d).graph.Reachable (q a) (q b) := by
        by_cases hqa : q a = q b
        · rw [hqa]
        · rcases hadj with ⟨_, x, hxa, hxb⟩
          have hx_ne : x ≠ d ∧ x ≠ M.α d := by
            constructor
            · rintro rfl; exact hqa ((hq_eq a b).mpr (Or.inr (Or.inl ⟨hxa.symm, hxb.symm⟩)))
            · rintro rfl; exact hqa ((hq_eq a b).mpr (Or.inr (Or.inr ⟨by simpa [dst] using hxa.symm,
                by simpa [dst, M.α_sq] using hxb.symm⟩)))
          have ha' : (M.contractEdge d).src ⟨x, hx_ne⟩ = q a := (hq_src ⟨x, hx_ne⟩).symm.trans (congrArg q hxa)
          have hb' : (M.contractEdge d).dst ⟨x, hx_ne⟩ = q b := by
            have hα : (M.contractEdge d).α ⟨x, hx_ne⟩ = ⟨M.α x,
                ⟨fun h => hx_ne.2 (M.α.injective (h.trans (M.α_sq d).symm)),
                 fun h => hx_ne.1 (M.α.injective h)⟩⟩ := rfl
            change (M.contractEdge d).src ((M.contractEdge d).α ⟨x, hx_ne⟩) = q b
            rw [hα, ← hq_src]
            exact congrArg q hxb
          exact SimpleGraph.Adj.reachable ⟨hqa, ⟨x, hx_ne⟩, ha', hb'⟩
      exact hab.trans ih
  exact ⟨hconn', hV, hF, hE, q, hq_surj, hq_src, hq_eq⟩

-- Euler upper bound: EVERY connected dart map satisfies V + F <= E + 2!
theorem euler_le_two (hconn : M.IsConnected) : M.V + M.F ≤ M.E + 2 := by
  generalize hn : M.V = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases hn1 : n ≤ 1
    · have h1 : 2 * M.F ≤ 2 * M.V + (Finset.univ.filter fun d => M.α d ≠ d).card :=
        numCycles_mul_involution_le M.σ M.α M.α_sq
      have hfilt : (Finset.univ.filter fun d => M.α d ≠ d).card = Fintype.card D := by
        rw [Finset.filter_true_of_mem (fun d _ => M.α_ne d), Finset.card_univ]
      have h2E := M.two_mul_E
      rw [hfilt] at h1
      omega
    · have h2V : 2 ≤ M.V := by omega
      -- Since M.V >= 2 and M is connected, there exists a non-loop dart d.
      obtain ⟨d₀⟩ := hconn.1
      have hex_other : ∃ v : M.Vert, v ≠ M.src d₀ := by
        by_contra hall
        push Not at hall
        have hle1 : M.V ≤ 1 := by
          dsimp [V, numCycles]
          have : Fintype.card M.Vert ≤ Fintype.card ({M.src d₀} : Set M.Vert) :=
            Fintype.card_le_of_injective (fun v => ⟨v, hall v⟩) (fun a b h => congrArg Subtype.val h)
          simpa using this
        omega
      obtain ⟨v, hv⟩ := hex_other
      obtain ⟨w⟩ := hconn.2 (M.src d₀) v
      have hex_adj : ∃ d : D, M.src d ≠ M.dst d := by
        cases w with
        | nil => exact (hv rfl).elim
        | @cons _ b _ hadj _ =>
          rcases hadj with ⟨hne, d, h1, h2⟩
          exact ⟨d, by rw [h1, h2]; exact hne⟩
      obtain ⟨d, hne⟩ := hex_adj
      have h2E := M.two_mul_E
      have hcard_ge2 : 2 ≤ Fintype.card D := by
        have : ({d, M.α d} : Finset D).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [(M.α_ne d).symm]), Finset.card_singleton]
        rw [← this]; exact Finset.card_le_univ _
      by_cases hcard4 : 4 ≤ Fintype.card D
      · obtain ⟨hconn', hV', hF', hE', _⟩ := M.contractEdge_properties d hconn hne hcard4
        have hih := ih (M.contractEdge d).V (by omega) (M.contractEdge d) hconn' rfl
        omega
      · -- card D = 2, so E = 1, V = 2, F <= 2, in fact D = {d, α d}, φ d = α d, F = 1!
        have hcard2 : Fintype.card D = 2 := by omega
        have hE1 : M.E = 1 := by omega
        have hall2 : ∀ x : D, x = d ∨ x = M.α d := by
          intro x
          by_contra hx
          push Not at hx
          have h3 : ({d, M.α d, x} : Finset D).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hx.2.symm]
            · simp [(M.α_ne d).symm, hx.1.symm]
          have := Finset.card_le_univ ({d, M.α d, x} : Finset D)
          omega
        have hσ_fix : M.σ d = d := by
          rcases hall2 (M.σ d) with h | h
          · exact h
          · exact (hne ((M.src_σ d).symm.trans (congrArg M.src h))).elim
        have hσα_fix : M.σ (M.α d) = M.α d := by
          rcases hall2 (M.σ (M.α d)) with h | h
          · exact (hne ((congrArg M.src h).symm.trans (M.src_σ (M.α d)))).elim
          · exact h
        have hφ_swap : M.φ d = M.α d := by simp [φ, hσα_fix]
        have hF1 : M.F ≤ 1 := by
          have hallF : ∀ f : M.Face, f = M.face d := by
            intro f
            induction f using Quotient.ind with
            | _ x =>
              rcases hall2 x with rfl | rfl
              · rfl
              · rw [← hφ_swap]; exact M.face_φ d
          have : Fintype.card M.Face ≤ Fintype.card ({M.face d} : Set M.Face) :=
            Fintype.card_le_of_injective (fun f => ⟨f, hallF f⟩) (fun a b h => congrArg Subtype.val h)
          rw [F, numCycles_eq_card]; simpa using this
        have hV2 : M.V ≤ 2 := by
          rw [V, numCycles_eq_card]
          have : Fintype.card M.Vert ≤ Fintype.card D :=
            Fintype.card_le_of_surjective M.src (fun v => by induction v using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
          dsimp only [Vert] at this
          omega
        omega

-- Deleting an edge {d, α d} (preserving connectivity when non-bridge).
def deleteEdge (d : D) : DartMap {x : D // x ≠ d ∧ x ≠ M.α d} where
  α :=
    { toFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      invFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      left_inv := fun x => Subtype.ext (M.α_sq x.1)
      right_inv := fun x => Subtype.ext (M.α_sq x.1) }
  σ := skipTwo M.σ d (M.α d) (M.α_ne d)
  α_sq := fun x => Subtype.ext (M.α_sq x.1)
  α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)

lemma deleteEdge_E (d : D) : (M.deleteEdge d).E + 1 = M.E := by
  have h1 := M.two_mul_E
  have h2 := (M.deleteEdge d).two_mul_E
  have h3 := M.contractEdge_card d
  omega

omit [Fintype D] in
lemma deleteEdge_φ_eq (d : D) :
    (M.deleteEdge d).φ = skipTwo (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d) := by
  ext ⟨x, hxd, hxαd⟩
  have hφ1_x : (M.φ * Equiv.swap d (M.α d)) x = M.σ (M.α x) := by
    simp [φ, Equiv.swap_apply_of_ne_of_ne hxd hxαd]
  have hφ1_d : (M.φ * Equiv.swap d (M.α d)) d = M.σ d := by simp [φ, M.α_sq]
  have hφ1_αd : (M.φ * Equiv.swap d (M.α d)) (M.α d) = M.σ (M.α d) := by simp [φ]
  change ((skipTwo M.σ d (M.α d) (M.α_ne d)) ((M.deleteEdge d).α ⟨x, hxd, hxαd⟩)).1 =
    (skipTwo (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d) ⟨x, hxd, hxαd⟩).1
  rw [skipTwo_val, skipTwo_val]
  simp only [hφ1_x, hφ1_d, hφ1_αd]
  rfl

lemma deleteEdge_sameCycle_σ (d : D) (a b : {x : D // x ≠ d ∧ x ≠ M.α d}) :
    (M.deleteEdge d).σ.SameCycle a b ↔ M.σ.SameCycle a.1 b.1 :=
  skipTwo_sameCycle_iff M.σ d (M.α d) (M.α_ne d) a b

-- Deleting a redundant edge (self-loop or parallel edge) preserves genus 0, vertices, and underlying simple graph!
lemma deleteEdge_redundant (d : D) (hg0 : M.IsGenusZero)
    (hkeep : M.src d = M.dst d ∨ ∃ e : D, e ≠ d ∧ e ≠ M.α d ∧ M.src e = M.src d ∧ M.dst e = M.dst d)
    (hV2 : 2 ≤ M.V) :
    (M.deleteEdge d).IsGenusZero ∧
    ∃ (ι : (M.deleteEdge d).Vert ≃ M.Vert),
      (∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.deleteEdge d).src x) = M.src x.1) ∧
      (∀ u v : (M.deleteEdge d).Vert, (M.deleteEdge d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v)) := by
  have hE := M.deleteEdge_E d
  -- Every vertex still has a surviving dart in D \ {d, α d}!
  have hsurv : ∀ u : M.Vert, ∃ x : {x : D // x ≠ d ∧ x ≠ M.α d}, M.src x.1 = u := by
    intro u
    induction u using Quotient.ind with
    | _ y =>
      by_cases hy : y ≠ d ∧ y ≠ M.α d
      · exact ⟨⟨y, hy⟩, rfl⟩
      · rcases hkeep with hloop | ⟨e, hed, heαd, hes, het⟩
        · -- Self-loop: M.src d = M.dst d. Since M.V >= 2 and M is connected, M.src d has a neighbor!
          have hex : ∃ v : M.Vert, v ≠ M.src d := by
            by_contra hall; push Not at hall
            have : M.V ≤ 1 := by
              dsimp [V, numCycles]
              have hle := Fintype.card_le_of_injective
                (fun v : M.Vert => (⟨v, hall v⟩ : ({M.src d} : Set M.Vert)))
                (fun a b h => congrArg Subtype.val h)
              simpa using hle
            omega
          obtain ⟨v, hv⟩ := hex
          obtain ⟨w⟩ := hg0.1.2 (M.src d) v
          have hex_e : ∃ e : D, M.src e = M.src d ∧ M.dst e ≠ M.src d := by
            cases w with
            | nil => exact (hv rfl).elim
            | @cons _ b _ hadj _ =>
              rcases hadj with ⟨hne, e, he1, he2⟩
              exact ⟨e, he1, he2.symm ▸ hne.symm⟩
          obtain ⟨e, hes, het⟩ := hex_e
          have hed : e ≠ d := fun h => het (by subst h; exact hloop.symm)
          have heαd : e ≠ M.α d := fun h => het (by subst h; simp [dst, M.α_sq])
          refine ⟨⟨e, hed, heαd⟩, ?_⟩
          rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
          · exact hes
          · exact hes.trans hloop
        · rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
          · exact ⟨⟨e, hed, heαd⟩, hes⟩
          · refine ⟨⟨M.α e, fun h => heαd (M.α.injective (h.trans (M.α_sq d).symm)),
              fun h => hed (M.α.injective h)⟩, het⟩
  -- Build bijection ι : (M.deleteEdge d).Vert ≃ M.Vert
  let f : (M.deleteEdge d).Vert → M.Vert := fun u =>
    Quotient.liftOn u (fun x => M.src x.1) (fun a b hab =>
      (toOrbit_eq_iff M.σ a.1 b.1).mpr ((M.deleteEdge_sameCycle_σ d a b).mp hab))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u v h
      induction u using Quotient.ind with
      | _ a =>
        induction v using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff _ a b).mpr
            ((M.deleteEdge_sameCycle_σ d a b).mpr ((toOrbit_eq_iff M.σ a.1 b.1).mp h))
    · intro u
      obtain ⟨x, hx⟩ := hsurv u
      exact ⟨(M.deleteEdge d).src x, hx⟩
  let ι : (M.deleteEdge d).Vert ≃ M.Vert := Equiv.ofBijective f hf_bij
  have hι_src : ∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.deleteEdge d).src x) = M.src x.1 := fun _ => rfl
  have hι_adj : ∀ u v : (M.deleteEdge d).Vert, (M.deleteEdge d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v) := by
    intro u v
    constructor
    · rintro ⟨hne, x, rfl, rfl⟩
      exact ⟨fun h => hne (ι.injective h), x.1, rfl, rfl⟩
    · rintro ⟨hne, x, h1, h2⟩
      refine ⟨fun h => hne (congrArg ι h), ?_⟩
      by_cases hx : x ≠ d ∧ x ≠ M.α d
      · refine ⟨⟨x, hx⟩, ι.injective (by simpa [hι_src] using h1),
          ι.injective ?_⟩
        change M.src (M.α x) = ι v
        exact h2
      · rcases hkeep with hloop | ⟨e, hed, heαd, hes, het⟩
        · exfalso
          rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
          · exact hne (h1.symm.trans (hloop.trans h2))
          · have h2' : M.src d = ι v := by simpa [dst, M.α_sq] using h2
            exact hne (h1.symm.trans (hloop.symm.trans h2'))
        · rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
          · refine ⟨⟨e, hed, heαd⟩, ι.injective (by simpa [hι_src] using hes.trans h1),
              ι.injective ?_⟩
            change M.src (M.α e) = ι v
            exact het.trans h2
          · refine ⟨⟨M.α e, fun h => heαd (M.α.injective (h.trans (M.α_sq d).symm)),
              fun h => hed (M.α.injective h)⟩, ?_, ?_⟩
            · exact ι.injective (by change M.src (M.α e) = ι u; exact het.trans h1)
            · apply ι.injective
              change M.src (M.α (M.α e)) = ι v
              rw [M.α_sq]
              exact hes.trans (by simpa [dst, M.α_sq] using h2)
  have hV_eq : (M.deleteEdge d).V = M.V := by
    dsimp only [V]; rw [numCycles_eq_card, numCycles_eq_card]; exact Fintype.card_congr ι
  have hne_D : Nonempty {x : D // x ≠ d ∧ x ≠ M.α d} := by
    obtain ⟨d₀⟩ := hg0.1.1
    obtain ⟨x, _⟩ := hsurv (M.src d₀)
    exact ⟨x⟩
  have hconn' : (M.deleteEdge d).IsConnected := by
    refine ⟨hne_D, ?_⟩
    let iso : (M.deleteEdge d).graph ≃g M.graph := ⟨ι, fun {a b} => (hι_adj a b).symm⟩
    exact iso.connected_iff.mpr hg0.1.2
  -- Now prove F' = F - 1 using deleteEdge_φ_eq + euler_le_two!
  have hle2 := (M.deleteEdge d).euler_le_two hconn'
  let φ₁ := M.φ * Equiv.swap d (M.α d)
  have hσd_ne : M.σ d ≠ d := by
    intro h
    obtain ⟨⟨x, hxd, _⟩, hx⟩ := hsurv (M.src d)
    exact hxd (fix_orbit_unique M.σ h ((toOrbit_eq_iff M.σ d x).mp hx.symm))
  have hσαd_ne : M.σ (M.α d) ≠ M.α d := by
    intro h
    obtain ⟨⟨x, _, hxαd⟩, hx⟩ := hsurv (M.dst d)
    exact hxαd (fix_orbit_unique M.σ h ((toOrbit_eq_iff M.σ (M.α d) x).mp hx.symm))
  have hφ1_d : φ₁ d ≠ d := by simpa [φ₁, φ, M.α_sq] using hσd_ne
  have hφ2_αd : skipElem φ₁ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    split_ifs at hval with hif
    · have h1 : M.σ (M.α d) = d := by simpa [φ₁, φ] using hif
      have h2 : M.σ d = M.α d := by simpa [φ₁, φ, M.α_sq] using hval
      obtain ⟨⟨x, hxd, hxαd⟩, hx⟩ := hsurv (M.src d)
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.σ d x).mp ((toOrbit_eq_iff M.σ d x).mp hx.symm)
      have h2orb : ∀ n : ℕ, (M.σ ^ n) d = d ∨ (M.σ ^ n) d = M.α d := by
        intro n; induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h' | h'
          · rw [h', h2]; exact Or.inr rfl
          · rw [h', h1]; exact Or.inl rfl
      rcases h2orb k with h' | h'
      · exact hxd (hk.symm.trans h')
      · exact hxαd (hk.symm.trans h')
    · exact hσαd_ne (by simpa [φ₁, φ] using hval)
  have hF_eq_φ1 : (M.deleteEdge d).F = numCycles φ₁ := by
    change numCycles (M.deleteEdge d).φ = numCycles φ₁
    rw [M.deleteEdge_φ_eq d]
    exact numCycles_skipTwo_of_ne φ₁ d (M.α d) (M.α_ne d) hφ1_d hφ2_αd
  have hF_eq : (M.deleteEdge d).F + 1 = M.F := by
    have hg0_eq := hg0.2
    dsimp only [φ₁] at hF_eq_φ1
    dsimp only [F] at hF_eq_φ1 hg0_eq hle2 ⊢
    by_cases hsame : M.φ.SameCycle d (M.α d)
    · have hinc := numCycles_mul_swap_of_sameCycle M.φ (M.α_ne d).symm hsame
      omega
    · have hdec := numCycles_mul_swap_of_not_sameCycle M.φ hsame
      omega
  have hg0' : (M.deleteEdge d).IsGenusZero := by
    refine ⟨hconn', ?_⟩
    have := hg0.2
    omega
  exact ⟨hg0', ι, hι_src, hι_adj⟩

-- Adding a new leaf vertex (attached at corner before d in M.σ).
-- D' = Option (Option D):
--   none       = dart from new leaf vertex w to M.src d
--   some none  = dart from M.src d to new leaf vertex w (inserted right before d in σ!)
--   some (some x) = old dart x
def addLeaf (d : D) : DartMap (Option (Option D)) where
  α :=
    { toFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      invFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      left_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
      right_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq] }
  σ := extendFix (insertBefore M.σ d)
  α_sq o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
  α_ne o := by
    rcases o with _ | (_ | x)
    · simp
    · simp
    · simp [M.α_ne x]

-- Adding a chord between corner before d1 and corner before d2 (same face, d1 ≠ d2).
-- D' = Option (Option D):
--   none       = dart inserted right before d2 (at src d2 -> src d1)
--   some none  = dart inserted right before d1 (at src d1 -> src d2)
--   some (some x) = old dart x
def addChord (d₁ d₂ : D) : DartMap (Option (Option D)) where
  α :=
    { toFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      invFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      left_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
      right_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq] }
  σ := insertBefore (insertBefore M.σ d₁) (some d₂)
  α_sq o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
  α_ne o := by
    rcases o with _ | (_ | x)
    · simp
    · simp
    · simp [M.α_ne x]

end
end DartMap

-- Section 3C: Face Lengths and Exact Properties of addLeaf and addChord
-- ============================================================================

namespace DartMap
noncomputable section
open scoped Classical

variable {D : Type} [Fintype D] (M : DartMap D)

def faceLen (f : M.Face) : ℕ :=
  (Finset.univ.filter fun d : D => M.face d = f).card

lemma faceLen_pos (f : M.Face) : 0 < M.faceLen f := by
  induction f using Quotient.ind with
  | _ d =>
    exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

lemma faceLen_eq_min_period (d : D) :
    (M.φ ^ M.faceLen (M.face d)) d = d ∧
    ∀ k, 0 < k → k < M.faceLen (M.face d) → (M.φ ^ k) d ≠ d := by
  obtain ⟨m, hm0, hmd, hmin⟩ := exists_minimal_pos_pow M.φ (Equiv.Perm.SameCycle.refl M.φ d)
  let s : Finset D := Finset.univ.filter fun x : D => M.face x = M.face d
  let g : Fin m → s := fun j => ⟨(M.φ ^ j.val) d, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, toOrbit_pow M.φ j.val d⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have hval : (M.φ ^ a.val) d = (M.φ ^ b.val) d := congrArg Subtype.val hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hdiff : (M.φ ^ (b.val - a.val)) d = d := by
          apply (M.φ ^ a.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega]
          exact hval.symm
        exact (hmin (b.val - a.val) (by omega) (by omega)).1 hdiff
      · have hdiff : (M.φ ^ (a.val - b.val)) d = d := by
          apply (M.φ ^ b.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, show b.val + (a.val - b.val) = a.val by omega]
          exact hval
        exact (hmin (a.val - b.val) (by omega) (by omega)).1 hdiff
    · rintro ⟨x, hx⟩
      have hsame : M.φ.SameCycle d x := ((toOrbit_eq_iff M.φ x d).mp (Finset.mem_filter.mp hx).2).symm
      obtain ⟨k, _, hk⟩ := exists_pos_pow_eq M.φ hsame
      have hmul : ∀ q : ℕ, (M.φ ^ (m * q)) d = d := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hmd, ih]
      have hmod : (M.φ ^ (k % m)) d = x := by
        rw [← hk]
        conv_rhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      exact ⟨⟨k % m, Nat.mod_lt k hm0⟩, Subtype.ext hmod⟩
  have hcard : m = M.faceLen (M.face d) := by
    have := Fintype.card_of_bijective hg
    rw [Fintype.card_coe] at this
    simpa [s, faceLen] using this
  rw [← hcard]
  exact ⟨hmd, fun k hk0 hkm => (hmin k hk0 hkm).1⟩

lemma faceLen_pow_eq_iff (d : D) {i j : ℕ}
    (hi : i < M.faceLen (M.face d)) (hj : j < M.faceLen (M.face d)) :
    (M.φ ^ i) d = (M.φ ^ j) d ↔ i = j := by
  constructor
  · intro heq
    have hmin := (M.faceLen_eq_min_period d).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : (M.φ ^ (j - i)) d = d := by
        apply (M.φ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact heq.symm
      exact hmin (j - i) (by omega) (by omega) hdiff
    · have hdiff : (M.φ ^ (i - j)) d = d := by
        apply (M.φ ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact heq
      exact hmin (i - j) (by omega) (by omega) hdiff
  · rintro rfl; rfl

omit [Fintype D] in
lemma src_φ (d : D) : M.src (M.φ d) = M.dst d := by
  change M.src (M.σ (M.α d)) = M.src (M.α d)
  exact M.src_σ (M.α d)

lemma faceLen_ge_three (hconn : M.IsConnected) (hsimp : M.IsSimple) (hV3 : 3 ≤ M.V)
    (f : M.Face) : 3 ≤ M.faceLen f := by
  induction f using Quotient.ind with
  | _ d =>
    change 3 ≤ M.faceLen (M.face d)
    have hpos := M.faceLen_pos (M.face d)
    obtain ⟨hper, hmin⟩ := M.faceLen_eq_min_period d
    by_contra hlt
    have h12 : M.faceLen (M.face d) = 1 ∨ M.faceLen (M.face d) = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1, pow_one] at hper
      have : M.src d = M.dst d := by rw [← M.src_φ d, hper]
      exact hsimp.1 d this
    · rw [h2, pow_two, Equiv.Perm.mul_apply] at hper
      let d' := M.φ d
      have hs1 : M.src d' = M.dst d := M.src_φ d
      have hs2 : M.dst d' = M.src d := by
        rw [← M.src_φ d']; exact congrArg M.src hper
      have hd'_eq : d' = M.α d :=
        hsimp.2 d' (M.α d) hs1 (by simpa [dst, M.α_sq] using hs2)
      have hσα : M.σ (M.α d) = M.α d := hd'_eq
      have hσd : M.σ d = d := by
        have : M.φ (M.α d) = d := hd'_eq ▸ hper
        simpa [φ, M.α_sq] using this
      -- Now {M.src d, M.dst d} is closed under M.graph.Adj, contradicting hconn + 3 <= M.V!
      have hclosed : ∀ {a b : M.Vert}, M.graph.Walk a b →
          (a = M.src d ∨ a = M.dst d) → (b = M.src d ∨ b = M.dst d) := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons u z _ hadj _ ih =>
          intro hu; apply ih
          rcases hadj with ⟨_, e, heu, hez⟩
          rcases hu with rfl | rfl
          · have hed : e = d := fix_orbit_unique M.σ hσd ((toOrbit_eq_iff M.σ d e).mp heu.symm)
            subst hed; exact Or.inr hez.symm
          · have hed : e = M.α d := fix_orbit_unique M.σ hσα ((toOrbit_eq_iff M.σ (M.α d) e).mp heu.symm)
            subst hed; exact Or.inl (by simpa [dst, M.α_sq] using hez.symm)
      have hall : ∀ v : M.Vert, v = M.src d ∨ v = M.dst d := by
        intro v; obtain ⟨w⟩ := hconn.2 (M.src d) v; exact hclosed w (Or.inl rfl)
      have hV2 : M.V ≤ 2 := by
        rw [V, numCycles_eq_card]
        have hsub : (Finset.univ : Finset M.Vert) ⊆ ({M.src d, M.dst d} : Finset M.Vert) := by
          intro v _; simp [hall v]
        have hle := Finset.card_le_card hsub
        have hle2 : ({M.src d, M.dst d} : Finset M.Vert).card ≤ 2 := Finset.card_le_two
        simpa [Vert] using hle.trans hle2
      omega

lemma isTriangulation_of_faceLen_le_three (hg0 : M.IsGenusZero) (hsimp : M.IsSimple)
    (hV3 : 3 ≤ M.V) (hle : ∀ f : M.Face, M.faceLen f ≤ 3) : M.IsTriangulation := by
  refine ⟨hg0, hsimp, fun d => ?_⟩
  have hge := M.faceLen_ge_three hg0.1 hsimp hV3 (M.face d)
  have hle' := hle (M.face d)
  have heq : M.faceLen (M.face d) = 3 := by omega
  simpa [heq] using (M.faceLen_eq_min_period d).1

-- Helper: SameCycle characterization of insertBefore π t and extendFix π.
lemma insertBefore_sameCycle_some_iff {A : Type} [Fintype A] (π : Equiv.Perm A) (t a b : A) :
    (insertBefore π t).SameCycle (some a) (some b) ↔ π.SameCycle a b := by
  have h1 := skipElem_sameCycle_iff (insertBefore π t) none
    ⟨some a, Option.some_ne_none a⟩ ⟨some b, Option.some_ne_none b⟩
  rw [← h1]
  let e : {o : Option A // o ≠ none} ≃ A :=
    { toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      invFun := fun d => ⟨some d, Option.some_ne_none d⟩
      left_inv := fun o => by cases h : o.1 with
        | none => exact (o.2 h).elim
        | some d => apply Subtype.ext; simp [h]
      right_inv := fun _ => rfl }
  have hconj : ∀ u : {o : Option A // o ≠ none},
      e (skipElem (insertBefore π t) none u) = π (e u) := by
    rintro ⟨o, ho⟩
    cases o with
    | none => exact (ho rfl).elim
    | some x => by_cases h : π x = t <;> simp [e, skipElem, insertBefore, h]
  have hpow : ∀ (n : ℕ) (u : {o : Option A // o ≠ none}),
      e (((skipElem (insertBefore π t) none) ^ n) u) = (π ^ n) (e u) := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [pow_succ', Equiv.Perm.mul_apply, hconj, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa [e] using (hpow k ⟨some a, Option.some_ne_none a⟩).symm.trans (congrArg e hk)⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, e.injective ?_⟩
    rw [hpow]; exact hk

lemma insertBefore_sameCycle_none {A : Type} (π : Equiv.Perm A) (t : A) :
    (insertBefore π t).SameCycle none (some t) :=
  ⟨1, by simp [insertBefore]⟩

lemma extendFix_sameCycle_some_iff {A : Type} [Fintype A] (π : Equiv.Perm A) (a b : A) :
    (extendFix π).SameCycle (some a) (some b) ↔ π.SameCycle a b := by
  have hpow : ∀ (n : ℕ) (x : A), ((extendFix π) ^ n) (some x) = some ((π ^ n) x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      rfl
  rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
  constructor
  · rintro ⟨k, hk⟩; rw [hpow] at hk; exact ⟨k, Option.some.inj hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hpow, hk]⟩

lemma extendFix_not_sameCycle_none_some {A : Type} [Fintype A] (π : Equiv.Perm A) (a : A) :
    ¬ (extendFix π).SameCycle none (some a) := by
  intro h
  have := fix_orbit_unique (extendFix π) rfl h
  cases this


end
end DartMap


-- ============================================================================
-- Section 5: Homology Exactness, Contractible Edge Lemma, and Contraction
-- ============================================================================

namespace DartMap
noncomputable section
open scoped Classical
open PermCycles

-- Part 5A: Discrete Homology Exactness on Genus-0 Dart Maps (im δ = ker ∂)

section Homology

variable {D : Type} [Fintype D] (M : DartMap D)

omit [Fintype D] in
lemma face_α_eq_face_σ (d : D) : M.face (M.α d) = M.face (M.σ d) := by
  have h : M.φ (M.α d) = M.σ d := by simp [DartMap.φ, M.α_sq]
  rw [← h, M.face_φ]

omit [Fintype D] in
lemma src_σ_pow (k : ℕ) (d : D) : M.src ((M.σ ^ k) d) = M.src d :=
  toOrbit_pow M.σ k d

omit [Fintype D] in
lemma face_φ_pow (k : ℕ) (d : D) : M.face ((M.φ ^ k) d) = M.face d :=
  toOrbit_pow M.φ k d

def C1 : Submodule ℝ (D → ℝ) where
  carrier := {c : D → ℝ | ∀ d, c (M.α d) = - c d}
  add_mem' ha hb d := by simp [ha d, hb d]; ring
  zero_mem' d := by simp
  smul_mem' r _ ha d := by simp [ha d]

def cobdry : (M.Face → ℝ) →ₗ[ℝ] C1 M where
  toFun g := ⟨fun d => g (M.face d) - g (M.face (M.α d)), fun d => by
    simp only [M.α_sq]; ring⟩
  map_add' g₁ g₂ := Subtype.ext (funext fun d => by
    change (g₁ (M.face d) + g₂ (M.face d)) - (g₁ (M.face (M.α d)) + g₂ (M.face (M.α d))) =
      (g₁ (M.face d) - g₁ (M.face (M.α d))) + (g₂ (M.face d) - g₂ (M.face (M.α d)))
    ring)
  map_smul' r g := Subtype.ext (funext fun d => by
    change r * g (M.face d) - r * g (M.face (M.α d)) =
      r * (g (M.face d) - g (M.face (M.α d)))
    ring)

def bdry : C1 M →ₗ[ℝ] (M.Vert → ℝ) where
  toFun c v := ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), c.1 d
  map_add' c₁ c₂ := by ext v; exact Finset.sum_add_distrib
  map_smul' r c := by ext v; exact (Finset.mul_sum _ _ _).symm

lemma bdry_cobdry (g : M.Face → ℝ) : bdry M (cobdry M g) = 0 := by
  ext v
  change ∑ d ∈ Finset.univ.filter (fun d => M.src d = v),
      (g (M.face d) - g (M.face (M.α d))) = 0
  have hrew : ∀ d : D, g (M.face d) - g (M.face (M.α d)) =
      g (M.face d) - g (M.face (M.σ d)) := fun d => by rw [M.face_α_eq_face_σ d]
  simp_rw [hrew, Finset.sum_sub_distrib]
  have hbij : ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), g (M.face (M.σ d)) =
      ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), g (M.face d) := by
    refine Finset.sum_bij (fun d _ => M.σ d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [M.src_σ]; exact hd
    · intro a _ b _ h; exact M.σ.injective h
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨M.σ⁻¹ d, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← M.src_σ (M.σ⁻¹ d)]; simpa using hd
    · intro _ _; rfl
  rw [hbij, sub_self]

lemma finrank_ker_cobdry_le_one (hconn : M.IsConnected) :
    Module.finrank ℝ (LinearMap.ker (cobdry M)) ≤ 1 := by
  obtain ⟨d₀⟩ := hconn.1
  have hconst : ∀ g : M.Face → ℝ, cobdry M g = 0 → ∀ f : M.Face, g f = g (M.face d₀) := by
    intro g hg
    have hα : ∀ x : D, g (M.face (M.α x)) = g (M.face x) := fun x => by
      have hx : g (M.face x) - g (M.face (M.α x)) = 0 :=
        congrArg (fun c : C1 M => c.1 x) hg
      linarith
    have hσ : ∀ x : D, g (M.face (M.σ x)) = g (M.face x) := fun x => by
      rw [← M.face_α_eq_face_σ x, hα x]
    have hσ_pow : ∀ (n : ℕ) (x : D), g (M.face ((M.σ ^ n) x)) = g (M.face x) := by
      intro n; induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
    have hsrc : ∀ x y : D, M.src x = M.src y → g (M.face x) = g (M.face y) := by
      intro x y hxy
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.σ x y).mp ((toOrbit_eq_iff M.σ x y).mp hxy)
      rw [← hk, hσ_pow]
    have hwalk : ∀ {u v : M.Vert}, M.graph.Walk u v →
        ∀ x y : D, M.src x = u → M.src y = v → g (M.face x) = g (M.face y) := by
      intro u v w
      induction w with
      | nil => intro x y hx hy; exact hsrc x y (hx.trans hy.symm)
      | @cons a b c hadj _ ih =>
        intro x y hx hy
        obtain ⟨_, e, hes, het⟩ := hadj
        have h1 : g (M.face x) = g (M.face e) := hsrc x e (hx.trans hes.symm)
        have h2 : g (M.face e) = g (M.face (M.α e)) := (hα e).symm
        have h3 : g (M.face (M.α e)) = g (M.face y) := ih (M.α e) y het hy
        exact h1.trans (h2.trans h3)
    intro f
    induction f using Quotient.ind with
    | _ x =>
      obtain ⟨w⟩ := hconn.2 (M.src x) (M.src d₀)
      exact hwalk w x d₀ rfl rfl
  let eval0 : LinearMap.ker (cobdry M) →ₗ[ℝ] ℝ :=
    { toFun := fun g => g.1 (M.face d₀)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective eval0 := by
    intro g₁ g₂ h
    apply Subtype.ext; ext f
    rw [hconst g₁.1 (LinearMap.mem_ker.mp g₁.2) f,
      hconst g₂.1 (LinearMap.mem_ker.mp g₂.2) f]
    exact h
  calc Module.finrank ℝ (LinearMap.ker (cobdry M))
      ≤ Module.finrank ℝ ℝ := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 1 := Module.finrank_self ℝ

lemma finrank_C1_le_E : Module.finrank ℝ (C1 M) ≤ M.E := by
  let evalOut : C1 M →ₗ[ℝ] (CycleOrbit M.α → ℝ) :=
    { toFun := fun c e => c.1 e.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hα_same : ∀ x y : D, M.α.SameCycle x y → y = x ∨ y = M.α x := by
    intro x y hxy
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.α x y).mp hxy
    subst hk
    clear hxy
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (congrArg M.α h)
      · exact Or.inl (by rw [h, M.α_sq])
  have hinj : Function.Injective evalOut := by
    intro c₁ c₂ h
    ext d
    have hout : c₁.1 (toOrbit M.α d).out = c₂.1 (toOrbit M.α d).out :=
      congrFun h (toOrbit M.α d)
    have hsc : M.α.SameCycle d (toOrbit M.α d).out :=
      (toOrbit_eq_iff M.α d _).mp (Quotient.out_eq (toOrbit M.α d)).symm
    rcases hα_same d _ hsc with h1 | h1
    · rw [h1] at hout; exact hout
    · rw [h1, c₁.2 d, c₂.2 d] at hout; linarith
  have hcardE : Fintype.card (CycleOrbit M.α) = M.E := by
    have hsum : Fintype.card D = ∑ e : CycleOrbit M.α,
        (Finset.univ.filter fun d : D => toOrbit M.α d = e).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := toOrbit M.α)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    have hfiber : ∀ e : CycleOrbit M.α,
        (Finset.univ.filter fun d : D => toOrbit M.α d = e).card = 2 := by
      intro e
      have hset : (Finset.univ.filter fun d : D => toOrbit M.α d = e) = {e.out, M.α e.out} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hd
          have hsc : M.α.SameCycle e.out d :=
            (toOrbit_eq_iff M.α _ d).mp ((Quotient.out_eq e).trans hd.symm)
          exact hα_same e.out d hsc
        · rintro (rfl | rfl)
          · exact Quotient.out_eq e
          · rw [toOrbit_apply]; exact Quotient.out_eq e
      rw [hset, Finset.card_insert_of_notMem (by simp [(M.α_ne e.out).symm]), Finset.card_singleton]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have h2E := M.two_mul_E
    omega
  calc Module.finrank ℝ (C1 M)
      ≤ Module.finrank ℝ (CycleOrbit M.α → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card (CycleOrbit M.α) := by simp
    _ = M.E := hcardE

def elemChain (d : D) : C1 M :=
  ⟨fun x => (if x = d then 1 else 0) - (if x = M.α d then 1 else 0), fun x => by
    have h1 : M.α x = d ↔ x = M.α d :=
      ⟨fun h => by rw [← h, M.α_sq], fun h => by rw [h, M.α_sq]⟩
    have h2 : M.α x = M.α d ↔ x = d := M.α.injective.eq_iff
    simp only [h1, h2]; ring⟩

lemma bdry_elemChain (d : D) (v : M.Vert) :
    bdry M (elemChain M d) v = (if M.src d = v then 1 else 0) - (if M.dst d = v then 1 else 0) := by
  change ∑ x ∈ Finset.univ.filter (fun x => M.src x = v),
      ((if x = d then (1 : ℝ) else 0) - (if x = M.α d then 1 else 0)) = _
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, DartMap.dst]
  rfl

lemma finrank_range_bdry_ge (hconn : M.IsConnected) :
    M.V - 1 ≤ Module.finrank ℝ (LinearMap.range (bdry M)) := by
  obtain ⟨d₀⟩ := hconn.1
  let v₀ := M.src d₀
  let sumMap : (M.Vert → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ v : M.Vert, f v
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun r f => by simpa using (Finset.mul_sum Finset.univ f r).symm }
  have hex_walk : ∀ {u v : M.Vert}, M.graph.Walk u v → ∃ c : C1 M,
      bdry M c = fun x => (if u = x then (1 : ℝ) else 0) - (if v = x then 1 else 0) := by
    intro u v w
    induction w with
    | nil => exact ⟨0, by ext x; simp⟩
    | @cons a b c hadj _ ih =>
      obtain ⟨_, e, hes, het⟩ := hadj
      obtain ⟨c₁, hc₁⟩ := ih
      refine ⟨elemChain M e + c₁, ?_⟩
      ext x
      rw [map_add, Pi.add_apply, bdry_elemChain, hc₁, hes, het]
      ring
  have hle : LinearMap.ker sumMap ≤ LinearMap.range (bdry M) := by
    intro f hf
    have hsum0 : ∑ v : M.Vert, f v = 0 := LinearMap.mem_ker.mp hf
    have hchoice : ∀ v : M.Vert, ∃ c : C1 M,
        bdry M c = fun x => (if v₀ = x then (1 : ℝ) else 0) - (if v = x then 1 else 0) :=
      fun v => let ⟨w⟩ := hconn.2 v₀ v; hex_walk w
    choose cs hcs using hchoice
    refine ⟨∑ v : M.Vert, (- f v) • cs v, ?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hcs]
    calc ∑ v : M.Vert, (-f v) * ((if v₀ = x then (1 : ℝ) else 0) - (if v = x then 1 else 0))
        = (∑ v : M.Vert, (-f v) * (if v₀ = x then (1 : ℝ) else 0)) -
          (∑ v : M.Vert, (-f v) * (if v = x then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
      _ = (-(∑ v : M.Vert, f v)) * (if v₀ = x then (1 : ℝ) else 0) - (-f x) := by
            congr 1
            · rw [← Finset.sum_mul, Finset.sum_neg_distrib]
            · simp
      _ = f x := by rw [hsum0]; ring
  have hsurj : Function.Surjective sumMap := fun r => by
    refine ⟨fun x => if x = v₀ then r else 0, ?_⟩
    change ∑ x : M.Vert, (if x = v₀ then r else 0) = r
    simp
  have hrange_top : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange_top, finrank_top] at hrk
  have hdimV : Module.finrank ℝ (M.Vert → ℝ) = M.V := by
    rw [DartMap.V, numCycles_eq_card]; simp
  have hdimR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hmono : Module.finrank ℝ (LinearMap.ker sumMap) ≤
      Module.finrank ℝ (LinearMap.range (bdry M)) := Submodule.finrank_mono hle
  omega

theorem exists_face_potential (hg0 : M.IsGenusZero)
    (c : D → ℝ) (hanti : ∀ d, c (M.α d) = - c d)
    (hbdry : ∀ v : M.Vert, ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), c d = 0) :
    ∃ g : M.Face → ℝ, ∀ d : D, g (M.face d) - g (M.face (M.α d)) = c d := by
  have hle : LinearMap.range (cobdry M) ≤ LinearMap.ker (bdry M) := by
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr (bdry_cobdry M g)
  have hrk_cob := LinearMap.finrank_range_add_finrank_ker (cobdry M)
  have hrk_bd := LinearMap.finrank_range_add_finrank_ker (bdry M)
  have hdimF : Module.finrank ℝ (M.Face → ℝ) = M.F := by
    rw [DartMap.F, numCycles_eq_card]; simp
  have hker_cob := finrank_ker_cobdry_le_one M hg0.1
  have hC1 := finrank_C1_le_E M
  have hrange_bd := finrank_range_bdry_ge M hg0.1
  have hV_pos : 1 ≤ M.V := by
    obtain ⟨d₀⟩ := hg0.1.1
    rw [DartMap.V, numCycles_eq_card]
    exact Fintype.card_pos_iff.mpr ⟨M.src d₀⟩
  have heuler := hg0.2
  have hfin_ge : Module.finrank ℝ (LinearMap.ker (bdry M)) ≤
      Module.finrank ℝ (LinearMap.range (cobdry M)) := by omega
  have heq : LinearMap.range (cobdry M) = LinearMap.ker (bdry M) :=
    Submodule.eq_of_le_of_finrank_le hle hfin_ge
  have hmem : (⟨c, hanti⟩ : C1 M) ∈ LinearMap.range (cobdry M) := by
    rw [heq]
    exact LinearMap.mem_ker.mpr (funext hbdry)
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, fun d => congrArg (fun x : C1 M => x.1 d) hg⟩

end Homology

-- Part 5B: Vertex Degrees, Triangulation Star Structure, and Contractible Edge Lemma

section TriangulationStar

variable {D : Type} [Fintype D] (T : DartMap D)

def vertDeg (v : T.Vert) : ℕ :=
  (Finset.univ.filter fun d : D => T.src d = v).card

def incident (v : T.Vert) (f : T.Face) : Prop :=
  ∃ d : D, T.src d = v ∧ T.face d = f

lemma vertDeg_pos (v : T.Vert) : 0 < T.vertDeg v := by
  induction v using Quotient.ind with
  | _ d =>
    change 0 < T.vertDeg (T.src d)
    exact Finset.card_pos.mpr ⟨d, by simp⟩

lemma vertDeg_eq_min_period (d : D) :
    (T.σ ^ T.vertDeg (T.src d)) d = d ∧
    ∀ k : ℕ, 0 < k → k < T.vertDeg (T.src d) → (T.σ ^ k) d ≠ d := by
  obtain ⟨k, hk0, hkeq, hkmin⟩ := exists_minimal_pos_pow T.σ (Equiv.Perm.SameCycle.refl T.σ d)
  have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkeq, ih]
  have hbij : (Finset.univ.filter fun x : D => T.src x = T.src d) =
      (Finset.range k).image (fun i => (T.σ ^ i) d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hsame : T.σ.SameCycle d x := ((toOrbit_eq_iff T.σ x d).mp hx).symm
      obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ hsame
      refine ⟨m % k, Nat.mod_lt m hk0, ?_⟩
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    · rintro ⟨i, _, rfl⟩
      exact toOrbit_pow T.σ i d
  have hinj : Set.InjOn (fun i => (T.σ ^ i) d) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdiff : (T.σ ^ (j - i)) d = d := by
        apply (T.σ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact hij.symm
      exact (hkmin (j - i) (by omega) (by omega)).1 hdiff
    · have hdiff : (T.σ ^ (i - j)) d = d := by
        apply (T.σ ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact hij
      exact (hkmin (i - j) (by omega) (by omega)).1 hdiff
  have hcard : T.vertDeg (T.src d) = k := by
    dsimp only [vertDeg]
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [hcard]
  exact ⟨hkeq, fun j hj0 hjk => (hkmin j hj0 hjk).1⟩

lemma vertDeg_pow_eq_iff (d : D) {i j : ℕ}
    (hi : i < T.vertDeg (T.src d)) (hj : j < T.vertDeg (T.src d)) :
    (T.σ ^ i) d = (T.σ ^ j) d ↔ i = j := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdiff : (T.σ ^ (j - i)) d = d := by
        apply (T.σ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact heq.symm
      exact (T.vertDeg_eq_min_period d).2 (j - i) (by omega) (by omega) hdiff
    · have hdiff : (T.σ ^ (i - j)) d = d := by
        apply (T.σ ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact heq
      exact (T.vertDeg_eq_min_period d).2 (i - j) (by omega) (by omega) hdiff
  · rintro rfl; rfl

omit [Fintype D] in
lemma tri_φ_cubed (hT : T.IsTriangulation) (d : D) : T.φ (T.φ (T.φ d)) = d := by
  have h := hT.2.2 d
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

omit [Fintype D] in
lemma tri_φ_sq_σ (hT : T.IsTriangulation) (d : D) : (T.φ ^ 2) (T.σ d) = T.α d := by
  have h1 : T.φ (T.α d) = T.σ d := by simp [DartMap.φ, T.α_sq]
  rw [← h1, ← Equiv.Perm.mul_apply, ← pow_succ]
  exact hT.2.2 (T.α d)

lemma tri_faceLen_eq_three (hT : T.IsTriangulation) (hV3 : 3 ≤ T.V) (f : T.Face) :
    T.faceLen f = 3 := by
  have hge := T.faceLen_ge_three hT.1.1 hT.2.1 hV3 f
  induction f using Quotient.ind with
  | _ d =>
    change T.faceLen (T.face d) = 3
    change 3 ≤ T.faceLen (T.face d) at hge
    by_contra hne
    have hgt : 3 < T.faceLen (T.face d) := by omega
    exact (T.faceLen_eq_min_period d).2 3 (by omega) hgt (hT.2.2 d)

lemma tri_face_darts (hT : T.IsTriangulation) (d x : D) (hx : T.face x = T.face d) :
    x = d ∨ x = T.φ d ∨ x = (T.φ ^ 2) d := by
  have hsame : T.φ.SameCycle d x := ((toOrbit_eq_iff T.φ x d).mp hx).symm
  obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.φ hsame
  have hmul : ∀ q : ℕ, (T.φ ^ (3 * q)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hT.2.2 d, ih]
  have hmod : (T.φ ^ (m % 3)) d = x := by
    rw [← hm]
    conv_rhs => rw [← Nat.div_add_mod m 3, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  have hlt : m % 3 < 3 := Nat.mod_lt m (by omega)
  interval_cases h : m % 3
  · left; simpa [h] using hmod.symm
  · right; left; simpa [h] using hmod.symm
  · right; right; simpa [h] using hmod.symm

omit [Fintype D] in
lemma tri_face_verts_ne (hT : T.IsTriangulation) (d : D) :
    T.src d ≠ T.dst d ∧ T.dst d ≠ T.dst (T.φ d) ∧ T.dst (T.φ d) ≠ T.src d := by
  have h1 : T.src d ≠ T.dst d := hT.2.1.1 d
  have h2 : T.src (T.φ d) ≠ T.dst (T.φ d) := hT.2.1.1 (T.φ d)
  rw [T.src_φ] at h2
  have h3 : T.src ((T.φ ^ 2) d) ≠ T.dst ((T.φ ^ 2) d) := hT.2.1.1 ((T.φ ^ 2) d)
  have hs2 : T.src ((T.φ ^ 2) d) = T.dst (T.φ d) := by
    rw [← T.src_φ (T.φ d)]; rfl
  have ht2 : T.dst ((T.φ ^ 2) d) = T.src d := by
    rw [← T.src_φ ((T.φ ^ 2) d)]
    have : T.φ ((T.φ ^ 2) d) = d := by rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 d
    rw [this]
  rw [hs2, ht2] at h3
  exact ⟨h1, h2, h3⟩

lemma tri_face_ne_α (hT : T.IsTriangulation) (d : D) : T.face d ≠ T.face (T.α d) := by
  intro heq
  rcases tri_face_darts T hT d (T.α d) heq.symm with h | h | h
  · exact T.α_ne d h
  · have hsrc := congrArg T.src h
    rw [T.src_φ] at hsrc
    have hdst := congrArg T.dst h
    have h1 : T.dst (T.α d) = T.src d := by simp [DartMap.dst, T.α_sq]
    rw [h1] at hdst
    exact (tri_face_verts_ne T hT d).2.2 hdst.symm
  · have hsrc := congrArg T.src h
    have hs2 : T.src ((T.φ ^ 2) d) = T.dst (T.φ d) := by rw [← T.src_φ (T.φ d)]; rfl
    rw [hs2] at hsrc
    exact (tri_face_verts_ne T hT d).2.1 hsrc

lemma tri_vertDeg_ge_two (hT : T.IsTriangulation) (v : T.Vert) : 2 ≤ T.vertDeg v := by
  induction v using Quotient.ind with
  | _ d =>
    change 2 ≤ T.vertDeg (T.src d)
    have hpos := T.vertDeg_pos (T.src d)
    by_contra hlt
    have h1 : T.vertDeg (T.src d) = 1 := by omega
    have hσd : T.σ d = d := by simpa [h1] using (T.vertDeg_eq_min_period d).1
    have hα : (T.φ ^ 2) d = T.α d := by simpa [hσd] using tri_φ_sq_σ T hT d
    have hloop : T.src (T.φ d) = T.dst (T.φ d) := by
      rw [T.src_φ, ← T.src_φ (T.φ d)]
      change T.dst d = T.src ((T.φ ^ 2) d)
      rw [hα]; rfl
    exact hT.2.1.1 (T.φ d) hloop

lemma tri_vertDeg_ge_three (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (v : T.Vert) :
    3 ≤ T.vertDeg v := by
  induction v using Quotient.ind with
  | _ d₀ =>
    change 3 ≤ T.vertDeg (T.src d₀)
    have hge2 := tri_vertDeg_ge_two T hT (T.src d₀)
    by_contra hlt
    have h2 : T.vertDeg (T.src d₀) = 2 := by omega
    let d₁ := T.σ d₀
    have hd1_ne : d₁ ≠ d₀ := (T.vertDeg_eq_min_period d₀).2 1 (by omega) (by omega)
    have hσd1 : T.σ d₁ = d₀ := by
      have h := (T.vertDeg_eq_min_period d₀).1
      rw [h2] at h; simpa [d₁, pow_succ', Equiv.Perm.mul_apply] using h
    let e₀ := T.φ d₀
    let e₁ := T.φ d₁
    have hφ2_d0 : (T.φ ^ 2) d₀ = T.α d₁ := by
      simpa [hσd1] using tri_φ_sq_σ T hT d₁
    have hφ2_d1 : (T.φ ^ 2) d₁ = T.α d₀ := by
      simpa [d₁] using tri_φ_sq_σ T hT d₀
    have he0_eq : e₀ = T.α e₁ := by
      apply hT.2.1.2
      · rw [T.src_φ]
        change T.dst d₀ = T.dst e₁
        rw [← T.src_φ e₁]
        change T.dst d₀ = T.src ((T.φ ^ 2) d₁)
        rw [hφ2_d1]; rfl
      · change T.dst e₀ = T.src (T.α (T.α e₁))
        rw [T.α_sq, T.src_φ, ← T.src_φ e₀]
        change T.src ((T.φ ^ 2) d₀) = T.dst d₁
        rw [hφ2_d0]; rfl
    -- Now the 3 vertices {src d₀, dst d₀, dst d₁} are closed under adjacency!
    have hσ_αd0 : T.σ (T.α d₀) = e₀ := by simp [e₀, DartMap.φ]
    have hσ_e0 : T.σ e₀ = T.α d₀ := by
      rw [he0_eq]; change T.φ e₁ = T.α d₀
      exact hφ2_d1
    have hσ_αd1 : T.σ (T.α d₁) = e₁ := by simp [e₁, DartMap.φ]
    have hσ_e1 : T.σ e₁ = T.α d₁ := by
      have he1_eq : e₁ = T.α e₀ := by rw [he0_eq, T.α_sq]
      rw [he1_eq]; change T.φ e₀ = T.α d₁
      exact hφ2_d0
    have horb_2 : ∀ {a b : D}, T.σ a = b → T.σ b = a → ∀ x : D, T.src x = T.src a → x = a ∨ x = b := by
      intro a b hab hba x hx
      obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ ((toOrbit_eq_iff T.σ x a).mp hx).symm
      have hpow : ∀ n : ℕ, (T.σ ^ n) a = a ∨ (T.σ ^ n) a = b := by
        intro n; induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h
          · exact Or.inr (by rw [h, hab])
          · exact Or.inl (by rw [h, hba])
      rw [← hm]; exact hpow m
    have hclosed : ∀ {a b : T.Vert}, T.graph.Walk a b →
        (a = T.src d₀ ∨ a = T.dst d₀ ∨ a = T.dst d₁) →
        (b = T.src d₀ ∨ b = T.dst d₀ ∨ b = T.dst d₁) := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons u z _ hadj _ ih =>
        intro hu; apply ih
        obtain ⟨_, x, hxu, hxz⟩ := hadj
        rcases hu with rfl | rfl | rfl
        · rcases horb_2 (rfl : T.σ d₀ = d₁) hσd1 x hxu with rfl | rfl
          · exact Or.inr (Or.inl hxz.symm)
          · exact Or.inr (Or.inr hxz.symm)
        · rcases horb_2 hσ_αd0 hσ_e0 x hxu with rfl | rfl
          · exact Or.inl (by simpa [DartMap.dst, T.α_sq] using hxz.symm)
          · right; right
            rw [← hxz, ← T.src_φ e₀]
            change T.src ((T.φ ^ 2) d₀) = T.dst d₁
            rw [hφ2_d0]; rfl
        · rcases horb_2 hσ_αd1 hσ_e1 x hxu with rfl | rfl
          · left
            rw [← hxz]; change T.src (T.α (T.α d₁)) = T.src d₀
            rw [T.α_sq]; exact T.src_σ d₀
          · right; left
            rw [← hxz, ← T.src_φ e₁]
            change T.src ((T.φ ^ 2) d₁) = T.dst d₀
            rw [hφ2_d1]; rfl
    have hall : ∀ u : T.Vert, u = T.src d₀ ∨ u = T.dst d₀ ∨ u = T.dst d₁ := fun u =>
      let ⟨w⟩ := hT.1.1.2 (T.src d₀) u; hclosed w (Or.inl rfl)
    have hV3 : T.V ≤ 3 := by
      rw [DartMap.V, numCycles_eq_card]
      have hsub : (Finset.univ : Finset T.Vert) ⊆ {T.src d₀, T.dst d₀, T.dst d₁} := by
        intro u _; simp [hall u]
      have hle := Finset.card_le_card hsub
      have hle3 : ({T.src d₀, T.dst d₀, T.dst d₁} : Finset T.Vert).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (by
          have : ({T.dst d₀, T.dst d₁} : Finset T.Vert).card ≤ 2 := Finset.card_le_two
          omega)
      simpa [Vert] using hle.trans hle3
    omega

-- Star of v₀ = T.src d₀: basic properties of d_r = (T.σ ^ r) d₀, w_r = T.dst d_r, h_r = T.face d_r.
lemma star_w_inj (hT : T.IsTriangulation) (d₀ : D) {r s : ℕ}
    (hr : r < T.vertDeg (T.src d₀)) (hs : s < T.vertDeg (T.src d₀))
    (heq : T.dst ((T.σ ^ r) d₀) = T.dst ((T.σ ^ s) d₀)) : r = s := by
  have hd : (T.σ ^ r) d₀ = (T.σ ^ s) d₀ :=
    hT.2.1.2 _ _ ((toOrbit_pow T.σ r d₀).trans (toOrbit_pow T.σ s d₀).symm) heq
  exact (T.vertDeg_pow_eq_iff d₀ hr hs).mp hd

lemma star_face_inj (hT : T.IsTriangulation) (d₀ : D) {r s : ℕ}
    (hr : r < T.vertDeg (T.src d₀)) (hs : s < T.vertDeg (T.src d₀))
    (heq : T.face ((T.σ ^ r) d₀) = T.face ((T.σ ^ s) d₀)) : r = s := by
  rcases tri_face_darts T hT ((T.σ ^ s) d₀) ((T.σ ^ r) d₀) heq with h | h | h
  · exact (T.vertDeg_pow_eq_iff d₀ hr hs).mp h
  · exfalso
    have hsrc : T.src ((T.σ ^ r) d₀) = T.dst ((T.σ ^ s) d₀) := by rw [h, T.src_φ]
    rw [T.src_σ_pow r d₀, ← T.src_σ_pow s d₀] at hsrc
    exact hT.2.1.1 ((T.σ ^ s) d₀) hsrc
  · exfalso
    have hsrc : T.src ((T.σ ^ r) d₀) = T.dst (T.φ ((T.σ ^ s) d₀)) := by
      rw [h, ← T.src_φ (T.φ ((T.σ ^ s) d₀))]; rfl
    rw [T.src_σ_pow r d₀, ← T.src_σ_pow s d₀] at hsrc
    exact (tri_face_verts_ne T hT ((T.σ ^ s) d₀)).2.2 hsrc.symm

lemma star_adj_iff (hT : T.IsTriangulation) (d₀ : D) (u : T.Vert) :
    T.graph.Adj (T.src d₀) u ↔ ∃ r < T.vertDeg (T.src d₀), u = T.dst ((T.σ ^ r) d₀) := by
  constructor
  · rintro ⟨_, d, hds, hdt⟩
    have hsame : T.σ.SameCycle d₀ d := ((toOrbit_eq_iff T.σ d d₀).mp hds).symm
    obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ hsame
    let k := T.vertDeg (T.src d₀)
    have hper := (T.vertDeg_eq_min_period d₀).1
    have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) d₀ = d₀ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    have hmod : (T.σ ^ (m % k)) d₀ = d := by
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    exact ⟨m % k, Nat.mod_lt m (T.vertDeg_pos (T.src d₀)), by rw [← hdt, hmod]⟩
  · rintro ⟨r, _, rfl⟩
    refine ⟨?_, (T.σ ^ r) d₀, T.src_σ_pow r d₀, rfl⟩
    rw [← T.src_σ_pow r d₀]
    exact hT.2.1.1 ((T.σ ^ r) d₀)

lemma star_face_incident_iff (hT : T.IsTriangulation) (d₀ : D) (r : ℕ) (v : T.Vert) :
    T.incident v (T.face ((T.σ ^ (r + 1)) d₀)) ↔
      v = T.src d₀ ∨ v = T.dst ((T.σ ^ r) d₀) ∨ v = T.dst ((T.σ ^ (r + 1)) d₀) := by
  let dr := (T.σ ^ r) d₀
  let dr1 := (T.σ ^ (r + 1)) d₀
  have hdr1 : dr1 = T.σ dr := by simp [dr, dr1, pow_succ', Equiv.Perm.mul_apply]
  have hφ2 : (T.φ ^ 2) dr1 = T.α dr := by rw [hdr1]; exact tri_φ_sq_σ T hT dr
  constructor
  · rintro ⟨x, rfl, hxf⟩
    rcases tri_face_darts T hT dr1 x hxf with rfl | rfl | rfl
    · exact Or.inl (toOrbit_pow T.σ (r + 1) d₀)
    · exact Or.inr (Or.inr (T.src_φ dr1))
    · rw [hφ2]; exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨dr1, toOrbit_pow T.σ (r + 1) d₀, rfl⟩
    · exact ⟨(T.φ ^ 2) dr1, by rw [hφ2]; rfl, toOrbit_pow T.φ 2 dr1⟩
    · exact ⟨T.φ dr1, T.src_φ dr1, T.face_φ dr1⟩

lemma star_v0_incident_iff (d₀ : D) (f : T.Face) :
    T.incident (T.src d₀) f ↔ ∃ r < T.vertDeg (T.src d₀), f = T.face ((T.σ ^ r) d₀) := by
  constructor
  · rintro ⟨d, hds, rfl⟩
    have hsame : T.σ.SameCycle d₀ d := ((toOrbit_eq_iff T.σ d d₀).mp hds).symm
    obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ hsame
    let k := T.vertDeg (T.src d₀)
    have hper := (T.vertDeg_eq_min_period d₀).1
    have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) d₀ = d₀ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    have hmod : (T.σ ^ (m % k)) d₀ = d := by
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    exact ⟨m % k, Nat.mod_lt m (T.vertDeg_pos (T.src d₀)), by rw [hmod]⟩
  · rintro ⟨r, _, rfl⟩
    exact ⟨(T.σ ^ r) d₀, toOrbit_pow T.σ r d₀, rfl⟩

-- Contractible Edge Lemma via discrete homology exactness!
theorem exists_contractible_neighbor (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (d₀ : D) :
    ∃ i : ℕ, 1 ≤ i ∧ i < T.vertDeg (T.src d₀) - 1 ∧
      ∀ j : ℕ, j ≤ T.vertDeg (T.src d₀) - 1 →
        T.graph.Adj (T.dst ((T.σ ^ i) d₀)) (T.dst ((T.σ ^ j) d₀)) →
        j + 1 = i ∨ i + 1 = j := by
  let v₀ := T.src d₀
  have hdeg3 : 3 ≤ T.vertDeg (T.src d₀) := tri_vertDeg_ge_three T hT hV4 (T.src d₀)
  let k := T.vertDeg (T.src d₀) - 1
  have hk_def : k = T.vertDeg (T.src d₀) - 1 := rfl
  have hk2 : 2 ≤ k := by omega
  let d : ℕ → D := fun r => (T.σ ^ r) d₀
  let w : ℕ → T.Vert := fun r => T.dst (d r)
  let h : ℕ → T.Face := fun r => T.face (d r)
  let Bad : ℕ → ℕ → Prop := fun a b =>
    a < b ∧ b ≤ k ∧ a + 2 ≤ b ∧ ¬ (a = 0 ∧ b = k) ∧ T.graph.Adj (w a) (w b)
  by_cases hex : ∃ m : ℕ, ∃ a b : ℕ, b - a = m ∧ Bad a b
  · let m := Nat.find hex
    obtain ⟨a, b, hba, hab_lt, hbk, ha2b, hnot0k, hadj_ab⟩ := Nat.find_spec hex
    have hmin : ∀ a' b', Bad a' b' → m ≤ b' - a' := fun a' b' hbad =>
      Nat.find_min' hex ⟨a', b', rfl, hbad⟩
    refine ⟨a + 1, by omega, by omega, ?_⟩
    intro j hjk hadj_j
    by_contra hnot_adj
    push Not at hnot_adj
    have hj_ne_i : j ≠ a + 1 := fun heq => hadj_j.ne (by rw [heq])
    have hj_ne_a : j ≠ a := by omega
    have hj_ne_a2 : j ≠ a + 2 := by omega
    -- Subcase 1: a + 2 < j <= b contradicts minimality of m = b - a.
    by_cases hmid : a + 2 < j ∧ j ≤ b
    · have hbad' : Bad (a + 1) j := ⟨by omega, by omega, by omega, by omega, hadj_j⟩
      have := hmin (a + 1) j hbad'
      omega
    · -- Subcase 2: j < a or b < j -> 3-cycle v₀ -> w a -> w b -> v₀ separates w (a+1) and w j!
      have hout : j < a ∨ b < j := by omega
      obtain ⟨_, e_ab, hes_ab, het_ab⟩ := hadj_ab
      let c : D → ℝ := fun x =>
        (elemChain T (d a)).1 x + (elemChain T e_ab).1 x + (elemChain T (T.α (d b))).1 x
      have hanti : ∀ x, c (T.α x) = - c x := fun x => by
        dsimp only [c]
        rw [(elemChain T (d a)).2 x, (elemChain T e_ab).2 x, (elemChain T (T.α (d b))).2 x]
        ring
      have hbdry : ∀ v : T.Vert, ∑ x ∈ Finset.univ.filter (fun x => T.src x = v), c x = 0 := by
        intro v
        dsimp only [c]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        change bdry T (elemChain T (d a)) v + bdry T (elemChain T e_ab) v +
          bdry T (elemChain T (T.α (d b))) v = 0
        rw [bdry_elemChain, bdry_elemChain, bdry_elemChain]
        have h1 : T.src (d a) = v₀ := toOrbit_pow T.σ a d₀
        have h2 : T.dst (d a) = w a := rfl
        have h3 : T.src (T.α (d b)) = w b := rfl
        have h4 : T.dst (T.α (d b)) = v₀ := by
          change T.src (T.α (T.α (d b))) = v₀
          rw [T.α_sq]; exact T.src_σ_pow b d₀
        rw [h1, h2, hes_ab, het_ab, h3, h4]
        ring
      obtain ⟨χ, hχ⟩ := exists_face_potential T hT.1 c hanti hbdry
      have hχ_σ : ∀ x : D, χ (T.face x) - χ (T.face (T.σ x)) = c x := fun x => by
        rw [← face_α_eq_face_σ]; exact hχ x
      have hw_ne_v0 : ∀ r, w r ≠ v₀ := fun r => by
        intro heq; apply hT.2.1.1 (d r)
        exact (toOrbit_pow T.σ r d₀).trans heq.symm
      -- Compute c (d r) for 0 <= r <= k.
      have hc_dr : ∀ r, r ≤ k → c (d r) = (if r = a then 1 else 0) - (if r = b then 1 else 0) := by
        intro r hrk
        have hsrc_r : T.src (d r) = v₀ := toOrbit_pow T.σ r d₀
        have hne1 : d r ≠ T.α (d a) := fun heq => hw_ne_v0 a (by rw [← hsrc_r, heq]; rfl)
        have hne2 : d r ≠ e_ab := fun heq => hw_ne_v0 a (by rw [← hes_ab, ← heq, hsrc_r])
        have hne3 : d r ≠ T.α e_ab := fun heq => hw_ne_v0 b (by rw [← het_ab, DartMap.dst, ← heq, hsrc_r])
        have hne4 : d r ≠ T.α (d b) := fun heq => hw_ne_v0 b (by rw [← hsrc_r, heq]; rfl)
        have heq_a : d r = d a ↔ r = a := T.vertDeg_pow_eq_iff d₀ (by omega) (by omega)
        have heq_b : d r = d b ↔ r = b := T.vertDeg_pow_eq_iff d₀ (by omega) (by omega)
        dsimp only [c, elemChain]
        rw [T.α_sq]
        simp only [heq_a, heq_b, hne1, hne2, hne3, hne4, if_false]
        ring
      have hχ_hr : ∀ r, r ≤ k → χ (h r) = χ (h 0) - (if a < r ∧ r ≤ b then 1 else 0) := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hrk
          have hstep : χ (h r) - χ (h (r + 1)) = c (d r) := by
            have hd_succ : d (r + 1) = T.σ (d r) := by simp [d, pow_succ', Equiv.Perm.mul_apply]
            simpa [h, hd_succ] using hχ_σ (d r)
          rw [ih (by omega), hc_dr r (by omega)] at hstep
          by_cases hra : r = a
          · subst hra
            rw [if_neg (by omega), if_pos rfl, if_neg (by omega)] at hstep
            rw [if_pos (by omega)]
            linarith
          · by_cases hrb : r = b
            · subst hrb
              rw [if_pos (by omega), if_neg hra, if_pos rfl] at hstep
              rw [if_neg (by omega)]
              linarith
            · by_cases hcond : a < r ∧ r ≤ b
              · rw [if_pos hcond, if_neg hra, if_neg hrb] at hstep
                rw [if_pos (by omega)]
                linarith
              · rw [if_neg hcond, if_neg hra, if_neg hrb] at hstep
                rw [if_neg (by omega)]
                linarith
      -- Any vertex u ∉ {v₀, w a, w b} has constant χ on all incident faces.
      have hconst_u : ∀ u : T.Vert, u ≠ v₀ → u ≠ w a → u ≠ w b →
          ∀ x y : D, T.src x = u → T.src y = u → χ (T.face x) = χ (T.face y) := by
        intro u hu0 hua hub
        have hc0 : ∀ x : D, T.src x = u → c x = 0 := by
          intro x hxu
          have h1 : x ≠ d a := fun heq => hu0 (by rw [← hxu, heq]; exact toOrbit_pow T.σ a d₀)
          have h2 : x ≠ T.α (d a) := fun heq => hua (by rw [← hxu, heq]; rfl)
          have h3 : x ≠ e_ab := fun heq => hua (by rw [← hxu, heq, hes_ab])
          have h4 : x ≠ T.α e_ab := fun heq => hub (by rw [← hxu, heq]; exact het_ab)
          have h5 : x ≠ T.α (d b) := fun heq => hub (by rw [← hxu, heq]; rfl)
          have h6 : x ≠ d b := fun heq => hu0 (by rw [← hxu, heq]; exact toOrbit_pow T.σ b d₀)
          dsimp only [c, elemChain]
          rw [T.α_sq]
          simp [h1, h2, h3, h4, h5, h6]
        have hstep_u : ∀ x : D, T.src x = u → χ (T.face (T.σ x)) = χ (T.face x) := fun x hx => by
          have := hχ_σ x
          rw [hc0 x hx] at this
          linarith
        have hpow_u : ∀ (n : ℕ) (x : D), T.src x = u → χ (T.face ((T.σ ^ n) x)) = χ (T.face x) := by
          intro n; induction n with
          | zero => intro x _; rfl
          | succ n ih =>
            intro x hx
            rw [pow_succ', Equiv.Perm.mul_apply, hstep_u _ ((toOrbit_pow T.σ n x).trans hx), ih x hx]
        intro x y hx hy
        obtain ⟨n, hn⟩ := (sameCycle_iff_exists_pow T.σ x y).mp
          ((toOrbit_eq_iff T.σ x y).mp (hx.trans hy.symm))
        rw [← hn, hpow_u n x hx]
      obtain ⟨_, e, hes, het⟩ := hadj_j
      have hwa1_ne_a : w (a + 1) ≠ w a := fun heq => by
        have := star_w_inj T hT d₀ (r := a + 1) (s := a) (by omega) (by omega) heq; omega
      have hwa1_ne_b : w (a + 1) ≠ w b := fun heq => by
        have := star_w_inj T hT d₀ (r := a + 1) (s := b) (by omega) (by omega) heq; omega
      have hwj_ne_a : w j ≠ w a := fun heq => by
        have := star_w_inj T hT d₀ (r := j) (s := a) (by omega) (by omega) heq; omega
      have hwj_ne_b : w j ≠ w b := fun heq => by
        have := star_w_inj T hT d₀ (r := j) (s := b) (by omega) (by omega) heq; omega
      have hval1 : χ (T.face e) = χ (h (a + 1)) := by
        have := hconst_u (w (a + 1)) (hw_ne_v0 (a + 1)) hwa1_ne_a hwa1_ne_b
          e (T.φ (d (a + 1))) hes (T.src_φ (d (a + 1)))
        simpa [h, T.face_φ] using this
      have hval2 : χ (T.face e) = χ (h j) := by
        have := hconst_u (w j) (hw_ne_v0 j) hwj_ne_a hwj_ne_b
          (T.φ e) (T.φ (d j)) (by rw [T.src_φ]; exact het) (T.src_φ (d j))
        simpa [h, T.face_φ] using this
      have hv1 := hχ_hr (a + 1) (by omega)
      have hv2 := hχ_hr j hjk
      rw [if_pos (by omega : a < a + 1 ∧ a + 1 ≤ b)] at hv1
      rw [if_neg (by omega : ¬ (a < j ∧ j ≤ b))] at hv2
      linarith
  · -- No bad chord exists -> i = 1 is contractible!
    push Not at hex
    refine ⟨1, by omega, by omega, ?_⟩
    intro j hjk hadj1
    by_contra hnot
    push Not at hnot
    have hj_ne1 : j ≠ 1 := fun heq => hadj1.ne (by rw [heq])
    have hj3 : 3 ≤ j := by omega
    exact hex (j - 1) 1 j rfl ⟨by omega, hjk, by omega, by omega, hadj1⟩

end TriangulationStar

-- Part 5C: Triangulation Edge Contraction (contractTriangulation)

section TriangulationContraction

variable {D : Type} [Fintype D] (T : DartMap D)

set_option maxHeartbeats 800000 in
theorem contractTriangulation (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (d₀ : D) :
    ∃ (i : ℕ) (m : ℕ) (D' : Type) (_ : Fintype D') (T' : DartMap D') (d₀' : D'),
      1 ≤ i ∧ i < T.vertDeg (T.src d₀) - 1 ∧
      T'.IsTriangulation ∧
      T'.V + 1 = T.V ∧
      T'.vertDeg (T'.src d₀') - 1 = (T.vertDeg (T.src d₀) - 1) - 1 + m ∧
      ∃ (p : T.Vert → T'.Vert) (qF : T.Face → T'.Face),
        p (T.src d₀) = T'.src d₀' ∧
        p (T.dst ((T.σ ^ i) d₀)) = T'.src d₀' ∧
        (∀ a b : T.Vert, p a = p b ↔
          a = b ∨ (a = T.src d₀ ∧ b = T.dst ((T.σ ^ i) d₀)) ∨
          (a = T.dst ((T.σ ^ i) d₀) ∧ b = T.src d₀)) ∧
        (∀ r, r ≤ i - 1 → T'.dst ((T'.σ ^ r) d₀') = p (T.dst ((T.σ ^ r) d₀))) ∧
        (∀ r, i + m ≤ r → r ≤ (T.vertDeg (T.src d₀) - 1) - 1 + m →
          T'.dst ((T'.σ ^ r) d₀') = p (T.dst ((T.σ ^ (r + 1 - m)) d₀))) ∧
        qF (T.face d₀) = T'.face d₀' ∧
        (∀ f : T.Face, f ≠ T.face d₀ → qF f ≠ T'.face d₀') ∧
        qF (T.face ((T.σ ^ i) d₀)) = T'.face ((T'.σ ^ i) d₀') ∧
        qF (T.face ((T.σ ^ (i + 1)) d₀)) = T'.face ((T'.σ ^ (i + m)) d₀') ∧
        (∀ r, r < i - 1 → qF (T.face ((T.σ ^ (r + 1)) d₀)) = T'.face ((T'.σ ^ (r + 1)) d₀')) ∧
        (∀ r, i < r → r < T.vertDeg (T.src d₀) - 1 →
          qF (T.face ((T.σ ^ (r + 1)) d₀)) = T'.face ((T'.σ ^ (r + m)) d₀')) ∧
        (∀ f₁ f₂ : T.Face, f₁ ≠ T.face ((T.σ ^ i) d₀) → f₁ ≠ T.face ((T.σ ^ (i + 1)) d₀) →
          f₂ ≠ T.face ((T.σ ^ i) d₀) → f₂ ≠ T.face ((T.σ ^ (i + 1)) d₀) →
          qF f₁ = qF f₂ → f₁ = f₂) ∧
        (∀ f' : T'.Face, f' ≠ T'.face d₀' →
          ∃ f : T.Face, f ≠ T.face d₀ ∧ f ≠ T.face ((T.σ ^ i) d₀) ∧
            f ≠ T.face ((T.σ ^ (i + 1)) d₀) ∧ qF f = f') ∧
        (∀ a : T.Vert, ∀ f : T.Face, T.incident a f → T'.incident (p a) (qF f)) ∧
        (∀ f : T.Face, T.incident (T.dst ((T.σ ^ i) d₀)) f →
          f ≠ T.face d₀ ∧
          ∃ r, i - 1 ≤ r ∧ r ≤ i - 1 + m ∧ qF f = T'.face ((T'.σ ^ (r + 1)) d₀')) := by
  obtain ⟨i, hi1, hik, hcontr⟩ := T.exists_contractible_neighbor hT hV4 d₀
  let v₀ := T.src d₀
  let deg := T.vertDeg (T.src d₀)
  have hdeg3 : 3 ≤ deg := T.tri_vertDeg_ge_three hT hV4 (T.src d₀)
  let k := deg - 1
  have hk_def : k = deg - 1 := rfl
  let ds : ℕ → D := fun r => (T.σ ^ r) d₀
  let w : ℕ → T.Vert := fun r => T.dst (ds r)
  let d := ds i
  let dL := ds (i - 1)
  let dR := ds (i + 1)
  let u := w i
  let eL := T.φ d
  let eR := T.φ dR
  have hσ_dL : T.σ dL = d := by
    change T.σ ((T.σ ^ (i - 1)) d₀) = (T.σ ^ i) d₀
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show i - 1 + 1 = i by omega]
  have hσ_d : T.σ d = dR := by
    change T.σ ((T.σ ^ i) d₀) = (T.σ ^ (i + 1)) d₀
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hds_src : ∀ r, T.src (ds r) = v₀ := fun r => T.src_σ_pow r d₀
  have hw_ne_v0 : ∀ r, w r ≠ v₀ := fun r heq => hT.2.1.1 (ds r) ((hds_src r).trans heq.symm)
  have hφ2_d : (T.φ ^ 2) d = T.α dL := by rw [← hσ_dL]; exact T.tri_φ_sq_σ hT dL
  have hφ2_dR : (T.φ ^ 2) dR = T.α d := by rw [← hσ_d]; exact T.tri_φ_sq_σ hT d
  -- Endpoints of the 6 removed darts {d, α d, eL, α eL, eR, α eR}:
  have hd_src : T.src d = v₀ := hds_src i
  have hd_dst : T.dst d = u := rfl
  have hαd_src : T.src (T.α d) = u := rfl
  have hαd_dst : T.dst (T.α d) = v₀ := by
    change T.src (T.α (T.α d)) = v₀; rw [T.α_sq]; exact hd_src
  have heL_src : T.src eL = u := T.src_φ d
  have heL_dst : T.dst eL = w (i - 1) := by
    rw [← T.src_φ eL]; change T.src ((T.φ ^ 2) d) = w (i - 1); rw [hφ2_d]; rfl
  have hαeL_src : T.src (T.α eL) = w (i - 1) := heL_dst
  have hαeL_dst : T.dst (T.α eL) = u := by
    change T.src (T.α (T.α eL)) = u; rw [T.α_sq]; exact heL_src
  have heR_src : T.src eR = w (i + 1) := T.src_φ dR
  have heR_dst : T.dst eR = u := by
    rw [← T.src_φ eR]; change T.src ((T.φ ^ 2) dR) = u; rw [hφ2_dR]; rfl
  have hαeR_src : T.src (T.α eR) = u := heR_dst
  have hαeR_dst : T.dst (T.α eR) = w (i + 1) := by
    change T.src (T.α (T.α eR)) = w (i + 1); rw [T.α_sq]; exact heR_src
  have hu_ne_v0 : u ≠ v₀ := hw_ne_v0 i
  have hwL_ne_v0 : w (i - 1) ≠ v₀ := hw_ne_v0 (i - 1)
  have hwR_ne_v0 : w (i + 1) ≠ v₀ := hw_ne_v0 (i + 1)
  have hwL_ne_u : w (i - 1) ≠ u := fun h => by
    have := T.star_w_inj hT d₀ (r := i - 1) (s := i) (by omega) (by omega) h; omega
  have hwR_ne_u : w (i + 1) ≠ u := fun h => by
    have := T.star_w_inj hT d₀ (r := i + 1) (s := i) (by omega) (by omega) h; omega
  have hwL_ne_wR : w (i - 1) ≠ w (i + 1) := fun h => by
    have := T.star_w_inj hT d₀ (r := i - 1) (s := i + 1) (by omega) (by omega) h; omega
  -- Pairwise distinctness of the 6 removed darts:
  have heL_ne_d : eL ≠ d := fun h => hu_ne_v0 (heL_src.symm.trans ((congrArg T.src h).trans hd_src))
  have heL_ne_αd : eL ≠ T.α d := fun h => hwL_ne_v0 (heL_dst.symm.trans ((congrArg T.dst h).trans hαd_dst))
  have hαeL_ne_d : T.α eL ≠ d := fun h => hwL_ne_v0 (hαeL_src.symm.trans ((congrArg T.src h).trans hd_src))
  have hαeL_ne_αd : T.α eL ≠ T.α d := fun h => hwL_ne_u (hαeL_src.symm.trans ((congrArg T.src h).trans hαd_src))
  have heR_ne_d : eR ≠ d := fun h => hwR_ne_v0 (heR_src.symm.trans ((congrArg T.src h).trans hd_src))
  have heR_ne_αd : eR ≠ T.α d := fun h => hwR_ne_u (heR_src.symm.trans ((congrArg T.src h).trans hαd_src))
  have hαeR_ne_d : T.α eR ≠ d := fun h => hu_ne_v0 (hαeR_src.symm.trans ((congrArg T.src h).trans hd_src))
  have hαeR_ne_αd : T.α eR ≠ T.α d := fun h => hwR_ne_v0 (hαeR_dst.symm.trans ((congrArg T.dst h).trans hαd_dst))
  have heR_ne_eL : eR ≠ eL := fun h => hwR_ne_u (heR_src.symm.trans ((congrArg T.src h).trans heL_src))
  have heR_ne_αeL : eR ≠ T.α eL := fun h =>
    hwL_ne_wR (hαeL_src.symm.trans ((congrArg T.src h).symm.trans heR_src))
  have hαeR_ne_eL : T.α eR ≠ eL := fun h => hwL_ne_wR (heL_dst.symm.trans ((congrArg T.dst h).symm.trans hαeR_dst))
  have hαeR_ne_αeL : T.α eR ≠ T.α eL := fun h => hwL_ne_u (hαeL_src.symm.trans ((congrArg T.src h).symm.trans hαeR_src))
  -- Cyclic σ-order around u: α d -> eL -> y 1 -> ... -> y m -> α eR -> α d
  have hσ_αd : T.σ (T.α d) = eL := by simp [eL, DartMap.φ]
  have hσ_αeR : T.σ (T.α eR) = T.α d := by
    have : T.σ (T.α eR) = T.φ eR := rfl
    rw [this]; change (T.φ ^ 2) dR = T.α d; exact hφ2_dR
  have hdu3 : 3 ≤ T.vertDeg u := T.tri_vertDeg_ge_three hT hV4 u
  let m := T.vertDeg u - 3
  have hm_eq : T.vertDeg u = m + 3 := by omega
  let ys : ℕ → D := fun t => (T.σ ^ t) (T.α d)
  have hys_0 : ys 0 = T.α d := rfl
  have hys_1 : ys 1 = eL := by simpa [ys] using hσ_αd
  have hys_last : ys (m + 2) = T.α eR := by
    apply T.σ.injective
    have h1 : T.σ (ys (m + 2)) = (T.σ ^ (m + 3)) (T.α d) := by
      simp [ys, pow_succ', Equiv.Perm.mul_apply]
    rw [h1, ← hm_eq, show u = T.src (T.α d) from rfl, (T.vertDeg_eq_min_period (T.α d)).1, hσ_αeR]
  -- Helper: any dart x with T.src x ≠ u and T.dst x ≠ u is outside R6!
  have hnotR6_of_ne_u : ∀ x : D, T.src x ≠ u → T.dst x ≠ u →
      x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR := by
    intro x hxs hxt
    refine ⟨fun h => hxt (h ▸ hd_dst), fun h => hxs (h ▸ hαd_src),
      fun h => hxs (h ▸ heL_src), fun h => hxt (h ▸ hαeL_dst),
      fun h => hxt (h ▸ heR_dst), fun h => hxs (h ▸ hαeR_src)⟩
  -- Helper: ds r for r ≠ i (0 <= r <= k) is outside R6!
  have hds_notR6 : ∀ r, r ≤ k → r ≠ i →
      ds r ≠ d ∧ ds r ≠ T.α d ∧ ds r ≠ eL ∧ ds r ≠ T.α eL ∧ ds r ≠ eR ∧ ds r ≠ T.α eR := by
    intro r hrk hri
    apply hnotR6_of_ne_u
    · rw [hds_src]; exact hu_ne_v0.symm
    · intro h; exact hri (T.star_w_inj hT d₀ (by omega) (by omega) h)
  -- Helper: α (ds r) for r ≠ i (0 <= r <= k) is outside R6!
  have hαds_notR6 : ∀ r, r ≤ k → r ≠ i →
      T.α (ds r) ≠ d ∧ T.α (ds r) ≠ T.α d ∧ T.α (ds r) ≠ eL ∧
      T.α (ds r) ≠ T.α eL ∧ T.α (ds r) ≠ eR ∧ T.α (ds r) ≠ T.α eR := by
    intro r hrk hri
    apply hnotR6_of_ne_u
    · intro h; exact hri (T.star_w_inj hT d₀ (by omega) (by omega) h)
    · change T.src (T.α (T.α (ds r))) ≠ u; rw [T.α_sq, hds_src]; exact hu_ne_v0.symm
  -- Helper: ys t for 2 <= t <= m + 1 is outside R6!
  have hys_notR6 : ∀ t, 2 ≤ t → t ≤ m + 1 →
      ys t ≠ d ∧ ys t ≠ T.α d ∧ ys t ≠ eL ∧ ys t ≠ T.α eL ∧ ys t ≠ eR ∧ ys t ≠ T.α eR := by
    intro t ht2 htm
    have hsrc_t : T.src (ys t) = u := T.src_σ_pow t (T.α d)
    have hne_u_dst : T.dst (ys t) ≠ u := fun h => hT.2.1.1 (ys t) (hsrc_t.trans h.symm)
    have hne0 : ys t ≠ T.α d := by
      rw [← hys_0]; intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := t) (j := 0) (by change t < T.vertDeg u; omega)
        (by change 0 < T.vertDeg u; omega)).mp h
      omega
    have hne1 : ys t ≠ eL := by
      rw [← hys_1]; intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := t) (j := 1) (by change t < T.vertDeg u; omega)
        (by change 1 < T.vertDeg u; omega)).mp h
      omega
    have hneL : ys t ≠ T.α eR := by
      rw [← hys_last]; intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := t) (j := m + 2) (by change t < T.vertDeg u; omega)
        (by change m + 2 < T.vertDeg u; omega)).mp h
      omega
    exact ⟨fun h => hne_u_dst (h ▸ hd_dst), hne0, hne1,
      fun h => hne_u_dst (h ▸ hαeL_dst), fun h => hne_u_dst (h ▸ heR_dst), hneL⟩
  -- Step 1: M₁ := T.contractEdge d
  have hcard4 : 4 ≤ Fintype.card D := by
    have hle : Fintype.card T.Vert ≤ Fintype.card D :=
      Fintype.card_le_of_surjective T.src (fun v => by
        induction v using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
    rw [DartMap.V, numCycles_eq_card] at hV4
    change 4 ≤ Fintype.card T.Vert at hV4
    omega
  let M₁ := T.contractEdge d
  obtain ⟨hconn₁, hV₁, hF₁, hE₁, p₁, hp₁_surj, hp₁_src, hp₁_eq⟩ :=
    T.contractEdge_properties d hT.1.1 (hT.2.1.1 d) hcard4
  have hg0₁ : M₁.IsGenusZero := ⟨hconn₁, by have := hT.1.2; dsimp only [M₁]; omega⟩
  have hV₁_ge2 : 2 ≤ M₁.V := by dsimp only [M₁]; omega
  -- Step 2: M₂ := M₁.deleteEdge eL₁ (parallel to dL in M₁!)
  let eL₁ : {x : D // x ≠ d ∧ x ≠ T.α d} := ⟨eL, heL_ne_d, heL_ne_αd⟩
  have hkeep₁ : M₁.src eL₁ = M₁.dst eL₁ ∨ ∃ e : {x : D // x ≠ d ∧ x ≠ T.α d},
      e ≠ eL₁ ∧ e ≠ M₁.α eL₁ ∧ M₁.src e = M₁.src eL₁ ∧ M₁.dst e = M₁.dst eL₁ := by
    right
    have hdL_ok := hds_notR6 (i - 1) (by omega) (by omega)
    refine ⟨⟨dL, hdL_ok.1, hdL_ok.2.1⟩, fun h => hdL_ok.2.2.1 (congrArg Subtype.val h),
      fun h => hdL_ok.2.2.2.1 (congrArg Subtype.val h), ?_, ?_⟩
    · rw [← hp₁_src, ← hp₁_src, hds_src (i - 1), heL_src]
      exact (hp₁_eq v₀ u).mpr (Or.inr (Or.inl ⟨hd_src.symm, rfl⟩))
    · change M₁.src (M₁.α ⟨dL, _⟩) = M₁.src (M₁.α eL₁)
      rw [← hp₁_src, ← hp₁_src]; exact congrArg p₁ heL_dst.symm
  let M₂ := M₁.deleteEdge eL₁
  obtain ⟨hg0₂, ι₂, hι₂_src, _⟩ := M₁.deleteEdge_redundant eL₁ hg0₁ hkeep₁ hV₁_ge2
  have hV₂ : M₂.V = M₁.V := by
    rw [DartMap.V, DartMap.V, numCycles_eq_card, numCycles_eq_card, Fintype.card_congr ι₂]
  have hV₂_ge2 : 2 ≤ M₂.V := by omega
  -- Step 3: T' := M₂.deleteEdge eR₂ (parallel to α dR in M₂!)
  let eR₂ : {x : {y : D // y ≠ d ∧ y ≠ T.α d} // x ≠ eL₁ ∧ x ≠ M₁.α eL₁} :=
    ⟨⟨eR, heR_ne_d, heR_ne_αd⟩,
      fun h => heR_ne_eL (congrArg Subtype.val h),
      fun h => heR_ne_αeL (congrArg Subtype.val h)⟩
  have hkeep₂ : M₂.src eR₂ = M₂.dst eR₂ ∨
      ∃ e : {x : {y : D // y ≠ d ∧ y ≠ T.α d} // x ≠ eL₁ ∧ x ≠ M₁.α eL₁},
      e ≠ eR₂ ∧ e ≠ M₂.α eR₂ ∧ M₂.src e = M₂.src eR₂ ∧ M₂.dst e = M₂.dst eR₂ := by
    right
    have hαdR_ok := hαds_notR6 (i + 1) (by omega) (by omega)
    let aR_in : {x : {y : D // y ≠ d ∧ y ≠ T.α d} // x ≠ eL₁ ∧ x ≠ M₁.α eL₁} :=
      ⟨⟨T.α dR, hαdR_ok.1, hαdR_ok.2.1⟩,
        fun h => hαdR_ok.2.2.1 (congrArg Subtype.val h),
        fun h => hαdR_ok.2.2.2.1 (congrArg Subtype.val h)⟩
    refine ⟨aR_in, fun h => hαdR_ok.2.2.2.2.1 (congrArg (fun z => z.1.1) h),
      fun h => hαdR_ok.2.2.2.2.2 (congrArg (fun z => z.1.1) h), ?_, ?_⟩
    · apply ι₂.injective
      rw [hι₂_src, hι₂_src, ← hp₁_src, ← hp₁_src]
      exact congrArg p₁ heR_src.symm
    · apply ι₂.injective
      change ι₂ (M₂.src (M₂.α aR_in)) = ι₂ (M₂.src (M₂.α eR₂))
      rw [hι₂_src, hι₂_src, ← hp₁_src, ← hp₁_src]
      change p₁ (T.src (T.α (T.α dR))) = p₁ (T.src (T.α eR))
      rw [T.α_sq, hds_src (i + 1), hαeR_src]
      exact (hp₁_eq v₀ u).mpr (Or.inr (Or.inl ⟨hd_src.symm, rfl⟩))
  let T' := M₂.deleteEdge eR₂
  obtain ⟨hg0', ι₃, hι₃_src, _⟩ := M₂.deleteEdge_redundant eR₂ hg0₂ hkeep₂ hV₂_ge2
  let D' := {x : {y : {z : D // z ≠ d ∧ z ≠ T.α d} // y ≠ eL₁ ∧ y ≠ M₁.α eL₁} //
    x ≠ eR₂ ∧ x ≠ M₂.α eR₂}
  -- Helper val3 : D' -> D and mkD' : (x : D) -> notR6 x -> D'
  let val3 : D' → D := fun x => x.1.1.1
  have val3_inj : Function.Injective val3 := fun a b h =>
    Subtype.ext (Subtype.ext (Subtype.ext h))
  let mkD' : ∀ (x : D), (x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR) → D' :=
    fun x hx => ⟨⟨⟨x, hx.1, hx.2.1⟩,
      fun h => hx.2.2.1 (congrArg Subtype.val h),
      fun h => hx.2.2.2.1 (congrArg Subtype.val h)⟩,
      fun h => hx.2.2.2.2.1 (congrArg (fun z => z.1.1) h),
      fun h => hx.2.2.2.2.2 (congrArg (fun z => z.1.1) h)⟩
  have hnotR6_val3 : ∀ x : D',
      val3 x ≠ d ∧ val3 x ≠ T.α d ∧ val3 x ≠ eL ∧ val3 x ≠ T.α eL ∧
      val3 x ≠ eR ∧ val3 x ≠ T.α eR := fun x =>
    ⟨x.1.1.2.1, x.1.1.2.2,
     fun h => x.1.2.1 (Subtype.ext h), fun h => x.1.2.2 (Subtype.ext h),
     fun h => x.2.1 (Subtype.ext (Subtype.ext h)), fun h => x.2.2 (Subtype.ext (Subtype.ext h))⟩
  have hval3_α : ∀ x : D', val3 (T'.α x) = T.α (val3 x) := fun _ => rfl
  -- Vertex map p : T.Vert -> T'.Vert
  let p : T.Vert → T'.Vert := fun v => ι₃.symm (ι₂.symm (p₁ v))
  have hp_src : ∀ x : D', p (T.src (val3 x)) = T'.src x := fun x => by
    dsimp only [p, val3]
    rw [hp₁_src, ← hι₂_src, ι₂.symm_apply_apply, ← hι₃_src, ι₃.symm_apply_apply]
  have hp_dst : ∀ x : D', p (T.dst (val3 x)) = T'.dst x := fun x => by
    change p (T.src (T.α (val3 x))) = T'.src (T'.α x)
    rw [← hval3_α x, hp_src]
  have hp_eq : ∀ a b : T.Vert, p a = p b ↔ a = b ∨ (a = v₀ ∧ b = u) ∨ (a = u ∧ b = v₀) := by
    intro a b
    have h1 : p a = p b ↔ p₁ a = p₁ b := by
      constructor
      · intro h; exact ι₂.symm.injective (ι₃.symm.injective h)
      · intro h; exact congrArg (fun z => ι₃.symm (ι₂.symm z)) h
    rw [h1, hp₁_eq, hd_src, hd_dst]
  have hV' : T'.V + 1 = T.V := by
    have hV3 : T'.V = M₂.V := by
      rw [DartMap.V, DartMap.V, numCycles_eq_card, numCycles_eq_card, Fintype.card_congr ι₃]
    have hV1' : M₁.V + 1 = T.V := hV₁
    omega
  -- Prove T'.IsSimple using contractibility of i!
  have hsimp' : T'.IsSimple := by
    constructor
    · intro x hloop
      rw [← hp_src x, ← hp_dst x, hp_eq] at hloop
      have hx := hnotR6_val3 x
      rcases hloop with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hT.2.1.1 (val3 x) h
      · exact hx.1 (hT.2.1.2 (val3 x) d (h1.trans hd_src.symm) (h2.trans hd_dst.symm))
      · exact hx.2.1 (hT.2.1.2 (val3 x) (T.α d) (h1.trans hαd_src.symm) (h2.trans hαd_dst.symm))
    · intro x y hs ht
      rw [← hp_src x, ← hp_src y, hp_eq] at hs
      rw [← hp_dst x, ← hp_dst y, hp_eq] at ht
      have hx := hnotR6_val3 x
      have hy := hnotR6_val3 y
      have hbad_pair : ∀ (a b : D'), T.src (val3 a) = v₀ → T.src (val3 b) = u →
          T.dst (val3 a) = T.dst (val3 b) → False := by
        intro a b ha hb hdst_eq
        have hadj_v0 : T.graph.Adj v₀ (T.dst (val3 a)) :=
          ⟨by rw [← ha]; exact hT.2.1.1 (val3 a), val3 a, ha, rfl⟩
        obtain ⟨j, hjd, hjeq⟩ := (T.star_adj_iff hT d₀ _).mp hadj_v0
        have hadj_u : T.graph.Adj u (w j) :=
          ⟨by dsimp only [w, ds]; rw [← hb, ← hjeq, hdst_eq]; exact hT.2.1.1 (val3 b),
            val3 b, hb, hdst_eq.symm.trans hjeq⟩
        have hcase := hcontr j (by omega) hadj_u
        have hbR6 := hnotR6_val3 b
        rcases hcase with hjL | hjR
        · have hj_eq : j = i - 1 := by omega
          subst hj_eq
          exact hbR6.2.2.1 (hT.2.1.2 (val3 b) eL (hb.trans heL_src.symm)
            ((hdst_eq.symm.trans hjeq).trans heL_dst.symm))
        · have hj_eq : j = i + 1 := by omega
          subst hj_eq
          exact hbR6.2.2.2.2.2 (hT.2.1.2 (val3 b) (T.α eR) (hb.trans hαeR_src.symm)
            ((hdst_eq.symm.trans hjeq).trans hαeR_dst.symm))
      rcases hs with hs0 | ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · rcases ht with ht0 | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact val3_inj (hT.2.1.2 (val3 x) (val3 y) hs0 ht0)
        · exfalso; exact hbad_pair (T'.α x) (T'.α y) ht1 ht2
            (by simpa [DartMap.dst, hval3_α, T.α_sq] using hs0)
        · exfalso; exact hbad_pair (T'.α y) (T'.α x) ht2 ht1
            (by simpa [DartMap.dst, hval3_α, T.α_sq] using hs0.symm)
      · rcases ht with ht0 | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact (hbad_pair x y hs1 hs2 ht0).elim
        · exact (hT.2.1.1 (val3 x) (hs1.trans ht1.symm)).elim
        · exact (hx.1 (hT.2.1.2 (val3 x) d (hs1.trans hd_src.symm) (ht1.trans hd_dst.symm))).elim
      · rcases ht with ht0 | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact (hbad_pair y x hs2 hs1 ht0.symm).elim
        · exact (hx.2.1 (hT.2.1.2 (val3 x) (T.α d) (hs1.trans hαd_src.symm) (ht1.trans hαd_dst.symm))).elim
        · exact (hT.2.1.1 (val3 x) (hs1.trans ht1.symm)).elim
  -- Compute T'.σ via skipTwo_val!
  have hσ1_val : ∀ z : {y : D // y ≠ d ∧ y ≠ T.α d},
      (M₁.σ z).1 =
        if (if T.σ z.1 = d then T.σ (T.α d) else if T.σ z.1 = T.α d then T.σ d else T.σ z.1) = T.α d
        then T.σ d
        else (if T.σ z.1 = d then T.σ (T.α d) else if T.σ z.1 = T.α d then T.σ d else T.σ z.1) := by
    intro z
    change (skipTwo (T.σ * Equiv.swap d (T.α d)) d (T.α d) (T.α_ne d) z).1 = _
    rw [skipTwo_val]
    have hsw_z : (T.σ * Equiv.swap d (T.α d)) z.1 = T.σ z.1 := by
      simp [Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
    have hsw_d : (T.σ * Equiv.swap d (T.α d)) d = T.σ (T.α d) := by simp
    have hsw_αd : (T.σ * Equiv.swap d (T.α d)) (T.α d) = T.σ d := by simp
    have hσ_αd_ne : T.σ (T.α d) ≠ d := by rw [hσ_αd]; exact heL_ne_d
    have hσ_d_ne : T.σ d ≠ d := by rw [hσ_d]; exact (hds_notR6 (i + 1) (by omega) (by omega)).1
    simp only [hsw_z, hsw_d, hsw_αd, if_neg hσ_d_ne]
    by_cases h1 : T.σ z.1 = d
    · rw [if_pos h1, if_pos h1, if_neg (by rw [hσ_αd]; exact heL_ne_αd)]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : T.σ z.1 = T.α d
      · rw [if_pos h2]; simp
      · rw [if_neg h2, if_neg h2]
  have hσ_eL_val : (M₁.σ eL₁).1 = T.σ eL := by
    rw [hσ1_val eL₁]
    have hne1 : T.σ eL ≠ d := fun h => by
      have : T.src (T.σ eL) = T.src d := congrArg T.src h
      rw [T.src_σ, heL_src, hd_src] at this; exact hu_ne_v0 this
    have hne2 : T.σ eL ≠ T.α d := by
      rw [← hys_1, ← hys_0]
      change (T.σ ^ 2) (T.α d) ≠ (T.σ ^ 0) (T.α d)
      intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := 2) (j := 0) (by change 2 < T.vertDeg u; omega)
        (by change 0 < T.vertDeg u; omega)).mp h
      omega
    simp [eL₁, hne1, hne2]
  have hσ_αeR_val : (M₁.σ ⟨T.α eR, hαeR_ne_d, hαeR_ne_αd⟩).1 = dR := by
    rw [hσ1_val]
    have h1 : T.σ (T.α eR) = T.α d := hσ_αeR
    have h2 : T.α d ≠ d := T.α_ne d
    simp [h1, h2, hσ_d]
  -- Exact T'.σ on the star of v₀' = p v₀:
  let d₀' : D' := mkD' d₀ (hds_notR6 0 (by omega) (by omega))
  have hσ'_normal : ∀ x : D',
      T.σ (val3 x) ≠ d ∧ T.σ (val3 x) ≠ T.α d ∧ T.σ (val3 x) ≠ eL ∧
      T.σ (val3 x) ≠ T.α eL ∧ T.σ (val3 x) ≠ eR ∧ T.σ (val3 x) ≠ T.α eR →
      val3 (T'.σ x) = T.σ (val3 x) := by
    intro x hx
    have h1 : (M₁.σ x.1.1).1 = T.σ (val3 x) := by
      rw [hσ1_val]; simp [val3, hx.1, hx.2.1]
    have h2 : (M₂.σ x.1).1.1 = T.σ (val3 x) := by
      change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) x.1).1).1 = _
      have hne1 : M₁.σ x.1.1 ≠ eL₁ := fun h => hx.2.2.1 (h1.symm.trans (congrArg Subtype.val h))
      have hne2 : M₁.σ x.1.1 ≠ M₁.α eL₁ := fun h => hx.2.2.2.1 (h1.symm.trans (congrArg Subtype.val h))
      have hskip : (skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) x.1).1 = M₁.σ x.1.1 := by
        rw [skipTwo_val]; simp [hne1, hne2]
      rw [hskip, h1]
    have h3 : (T'.σ x).1.1.1 = T.σ (val3 x) := by
      change (((skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1).1).1 = _
      have hne1 : M₂.σ x.1 ≠ eR₂ := fun h => hx.2.2.2.2.1 (h2.symm.trans (congrArg (fun z => z.1.1) h))
      have hne2 : M₂.σ x.1 ≠ M₂.α eR₂ := fun h => hx.2.2.2.2.2 (h2.symm.trans (congrArg (fun z => z.1.1) h))
      have hskip : (skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1 = M₂.σ x.1 := by
        rw [skipTwo_val]; simp [hne1, hne2]
      rw [hskip, h2]
    exact h3
  have hσ'_dL : ∀ x : D', val3 x = dL →
      val3 (T'.σ x) = if m = 0 then dR else ys 2 := by
    intro x hx
    have h1 : M₁.σ x.1.1 = eL₁ := by
      apply Subtype.ext; rw [hσ1_val]
      change _ = eL
      have : T.σ x.1.1.1 = d := by rw [show x.1.1.1 = dL from hx]; exact hσ_dL
      rw [if_pos this, if_neg (by rw [hσ_αd]; exact heL_ne_αd), hσ_αd]
    have h2 : (M₂.σ x.1).1.1 = T.σ eL := by
      change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) x.1).1).1 = _
      have hne_αeL : M₁.σ eL₁ ≠ M₁.α eL₁ := fun h => by
        have hv : T.σ eL = T.α eL := hσ_eL_val.symm.trans (congrArg Subtype.val h)
        have : T.src (T.σ eL) = T.src (T.α eL) := congrArg T.src hv
        rw [T.src_σ, heL_src, hαeL_src] at this; exact hwL_ne_u this.symm
      rw [skipTwo_val, if_pos h1, if_neg hne_αeL, hσ_eL_val]
    have hσ_eL_ys2 : T.σ eL = ys 2 := by
      rw [← hys_1]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
    by_cases hm0 : m = 0
    · rw [if_pos hm0]
      have hys2_eq : T.σ eL = T.α eR := by rw [hσ_eL_ys2, ← hys_last, hm0]
      have hM2_x : M₂.σ x.1 = M₂.α eR₂ := Subtype.ext (Subtype.ext (h2.trans hys2_eq))
      have hM2_αeR : (M₂.σ (M₂.α eR₂)).1.1 = dR := by
        change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) (M₂.α eR₂)).1).1 = dR
        have hm1_αeR : (M₁.σ (M₂.α eR₂).1).1 = dR := hσ_αeR_val
        have hdR_ok := hds_notR6 (i + 1) (by omega) (by omega)
        have hne1 : M₁.σ (M₂.α eR₂).1 ≠ eL₁ := fun h => hdR_ok.2.2.1 (hm1_αeR.symm.trans (congrArg Subtype.val h))
        have hne2 : M₁.σ (M₂.α eR₂).1 ≠ M₁.α eL₁ := fun h => hdR_ok.2.2.2.1 (hm1_αeR.symm.trans (congrArg Subtype.val h))
        have hskip : (skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) (M₂.α eR₂)).1 = M₁.σ (M₂.α eR₂).1 := by
          rw [skipTwo_val]; simp [hne1, hne2]
        rw [hskip, hm1_αeR]
      have hM2_αeR_ne : M₂.σ (M₂.α eR₂) ≠ eR₂ := fun h =>
        (hds_notR6 (i + 1) (by omega) (by omega)).2.2.2.2.1 (hM2_αeR.symm.trans (congrArg (fun z => z.1.1) h))
      change (((skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1).1).1 = dR
      rw [skipTwo_val]
      simp [hM2_x, M₂.α_ne eR₂, hM2_αeR_ne, hM2_αeR]
    · rw [if_neg hm0]
      have hok2 := hys_notR6 2 (by omega) (by omega)
      have h2' : (M₂.σ x.1).1.1 = ys 2 := h2.trans hσ_eL_ys2
      have hne1 : M₂.σ x.1 ≠ eR₂ := fun h => hok2.2.2.2.2.1 (h2'.symm.trans (congrArg (fun z => z.1.1) h))
      have hne2 : M₂.σ x.1 ≠ M₂.α eR₂ := fun h => hok2.2.2.2.2.2 (h2'.symm.trans (congrArg (fun z => z.1.1) h))
      change (((skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1).1).1 = ys 2
      rw [skipTwo_val]; simp [hne1, hne2, h2']
  have hσ'_ym : ∀ (hm1 : 1 ≤ m) (x : D'), val3 x = ys (m + 1) → val3 (T'.σ x) = dR := by
    intro hm1 x hx
    have hσ_x : T.σ (val3 x) = T.α eR := by
      rw [hx, ← hys_last]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
    have h1 : (M₁.σ x.1.1).1 = T.α eR := by
      rw [hσ1_val]
      rw [show T.σ x.1.1.1 = T.α eR from hσ_x, if_neg hαeR_ne_d, if_neg hαeR_ne_αd, if_neg hαeR_ne_αd]
    have h2 : M₂.σ x.1 = M₂.α eR₂ := by
      apply Subtype.ext; apply Subtype.ext
      change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) x.1).1).1 = T.α eR
      have hne1 : M₁.σ x.1.1 ≠ eL₁ := fun h => hαeR_ne_eL (h1.symm.trans (congrArg Subtype.val h))
      have hne2 : M₁.σ x.1.1 ≠ M₁.α eL₁ := fun h => hαeR_ne_αeL (h1.symm.trans (congrArg Subtype.val h))
      rw [skipTwo_val]; simp [hne1, hne2, h1]
    have hM2_αeR : (M₂.σ (M₂.α eR₂)).1.1 = dR := by
      change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) (M₂.α eR₂)).1).1 = dR
      have hm1_αeR : (M₁.σ (M₂.α eR₂).1).1 = dR := hσ_αeR_val
      have hdR_ok := hds_notR6 (i + 1) (by omega) (by omega)
      have hne1 : M₁.σ (M₂.α eR₂).1 ≠ eL₁ := fun h => hdR_ok.2.2.1 (hm1_αeR.symm.trans (congrArg Subtype.val h))
      have hne2 : M₁.σ (M₂.α eR₂).1 ≠ M₁.α eL₁ := fun h => hdR_ok.2.2.2.1 (hm1_αeR.symm.trans (congrArg Subtype.val h))
      rw [skipTwo_val]; simp [hne1, hne2, hm1_αeR]
    have hM2_αeR_ne : M₂.σ (M₂.α eR₂) ≠ eR₂ := fun h =>
      (hds_notR6 (i + 1) (by omega) (by omega)).2.2.2.2.1 (hM2_αeR.symm.trans (congrArg (fun z => z.1.1) h))
    change (((skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1).1).1 = dR
    rw [skipTwo_val]
    simp [h2, M₂.α_ne eR₂, hM2_αeR_ne, hM2_αeR]
  -- Compute ((T'.σ ^ r) d₀').val3 for all 0 <= r <= k + m!
  have hstar'_pow : ∀ r, r ≤ k - 1 + m →
      val3 ((T'.σ ^ r) d₀') =
        if r ≤ i - 1 then ds r
        else if r < i + m then ys (r - i + 2)
        else ds (r + 1 - m) := by
    intro r
    induction r with
    | zero => intro _; simp [d₀', mkD', val3, ds]
    | succ r ih =>
      intro hr
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hprev := ih (by omega)
      by_cases h1 : r + 1 ≤ i - 1
      · rw [if_pos h1]; rw [if_pos (by omega)] at hprev
        have hstep : T.σ (val3 ((T'.σ ^ r) d₀')) = ds (r + 1) := by
          rw [hprev]; simp [ds, pow_succ', Equiv.Perm.mul_apply]
        rw [hσ'_normal _ (by rw [hstep]; exact hds_notR6 (r + 1) (by omega) (by omega)), hstep]
      · by_cases h2 : r = i - 1
        · rw [if_neg h1]
          rw [if_pos (by omega)] at hprev
          rw [hσ'_dL _ (by simpa [h2, dL] using hprev)]
          by_cases hm0 : m = 0
          · rw [if_pos hm0, if_neg (by omega)]
            simp [dR, show r + 1 + 1 - m = i + 1 by omega]
          · rw [if_neg hm0, if_pos (by omega)]
            simp [show r + 1 - i + 2 = 2 by omega]
        · by_cases h3 : r + 1 < i + m
          · rw [if_neg h1, if_pos h3]
            rw [if_neg (by omega), if_pos (by omega)] at hprev
            have hstep : T.σ (val3 ((T'.σ ^ r) d₀')) = ys (r + 1 - i + 2) := by
              rw [hprev, show r + 1 - i + 2 = (r - i + 2) + 1 by omega]
              simp [ys, pow_succ', Equiv.Perm.mul_apply]
            rw [hσ'_normal _ (by rw [hstep]; exact hys_notR6 _ (by omega) (by omega)), hstep]
          · by_cases h4 : r + 1 = i + m
            · rw [if_neg h1, if_neg h3]
              have hm1 : 1 ≤ m := by omega
              rw [if_neg (by omega), if_pos (by omega)] at hprev
              rw [hσ'_ym hm1 _ (by simpa [show r - i + 2 = m + 1 by omega] using hprev)]
              simp [dR, show r + 1 + 1 - m = i + 1 by omega]
            · rw [if_neg h1, if_neg h3]
              rw [if_neg (by omega), if_neg (by omega)] at hprev
              have hstep : T.σ (val3 ((T'.σ ^ r) d₀')) = ds (r + 1 + 1 - m) := by
                rw [hprev, show r + 1 + 1 - m = (r + 1 - m) + 1 by omega]
                simp [ds, pow_succ', Equiv.Perm.mul_apply]
              rw [hσ'_normal _ (by rw [hstep]; exact hds_notR6 _ (by omega) (by omega)), hstep]
  have hstar'_per : (T'.σ ^ (k + m)) d₀' = d₀' := by
    apply val3_inj
    rw [show k + m = (k - 1 + m) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
    have hlast := hstar'_pow (k - 1 + m) le_rfl
    rw [if_neg (by omega), if_neg (by omega), show k - 1 + m + 1 - m = k by omega] at hlast
    have hstep : T.σ (val3 ((T'.σ ^ (k - 1 + m)) d₀')) = d₀ := by
      rw [hlast]
      have h1 : T.σ (ds k) = (T.σ ^ (k + 1)) d₀ := by simp [ds, pow_succ', Equiv.Perm.mul_apply]
      rw [h1, show k + 1 = T.vertDeg (T.src d₀) by omega]
      exact (T.vertDeg_eq_min_period d₀).1
    rw [hσ'_normal _ (by rw [hstep]; exact hds_notR6 0 (by omega) (by omega)), hstep]
  have hstar'_min : ∀ r, 0 < r → r < k + m → (T'.σ ^ r) d₀' ≠ d₀' := by
    intro r hr0 hrlt heq
    have hv := congrArg val3 heq
    rw [hstar'_pow r (by omega)] at hv
    change _ = d₀ at hv
    by_cases h1 : r ≤ i - 1
    · rw [if_pos h1] at hv
      have := (T.vertDeg_pow_eq_iff d₀ (i := r) (j := 0) (by omega) (by omega)).mp hv
      omega
    · by_cases h2 : r < i + m
      · rw [if_neg h1, if_pos h2] at hv
        have := congrArg T.src hv
        rw [T.src_σ_pow] at this
        exact hu_ne_v0 this
      · rw [if_neg h1, if_neg h2] at hv
        have := (T.vertDeg_pow_eq_iff d₀ (i := r + 1 - m) (j := 0) (by omega) (by omega)).mp hv
        omega
  have hdeg' : T'.vertDeg (T'.src d₀') = k + m := by
    obtain ⟨hp, hm'⟩ := T'.vertDeg_eq_min_period d₀'
    have hpos := T'.vertDeg_pos (T'.src d₀')
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstar'_min _ hpos hlt hp
    · exact hm' (k + m) (by omega) hgt hstar'_per
  -- Now compute T'.φ explicitly and prove (T'.φ ^ 3) x = x!
  let aL := T.φ (T.α eL)
  let bL := (T.φ ^ 2) (T.α eL)
  let aR := T.φ (T.α eR)
  let bR := (T.φ ^ 2) (T.α eR)
  have haL_eq_σeL : aL = T.σ eL := by simp [aL, DartMap.φ, T.α_sq]
  have haL_eq_ys2 : aL = ys 2 := by
    rw [haL_eq_σeL, ← hys_1]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
  have hφ_bL : T.φ bL = T.α eL := by
    dsimp only [bL]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 (T.α eL)
  have hφ_bR : T.φ bR = T.α eR := by
    dsimp only [bR]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 (T.α eR)
  have hφ_αdL : T.φ (T.α dL) = d := by
    rw [← hσ_dL]; simp [DartMap.φ, T.α_sq]
  have hφ_d : T.φ d = eL := rfl
  have hφ_eL : T.φ eL = T.α dL := hφ2_d
  have hφ_dR : T.φ dR = eR := rfl
  have hφ_eR : T.φ eR = T.α d := hφ2_dR
  have hφ_αd : T.φ (T.α d) = dR := by rw [← hσ_d]; simp [DartMap.φ, T.α_sq]
  have hbL_notR6 : bL ≠ d ∧ bL ≠ T.α d ∧ bL ≠ eL ∧ bL ≠ T.α eL ∧ bL ≠ eR ∧ bL ≠ T.α eR := by
    apply hnotR6_of_ne_u
    · have h1 : T.src bL = T.dst aL := by rw [← T.src_φ aL]; rfl
      rw [h1, haL_eq_ys2]
      intro h; exact hT.2.1.1 (ys 2) ((T.src_σ_pow 2 (T.α d)).trans h.symm)
    · rw [← T.src_φ bL, hφ_bL, hαeL_src]; exact hwL_ne_u
  have haR_notR6 : aR ≠ d ∧ aR ≠ T.α d ∧ aR ≠ eL ∧ aR ≠ T.α eL ∧ aR ≠ eR ∧ aR ≠ T.α eR := by
    apply hnotR6_of_ne_u
    · rw [T.src_φ, hαeR_dst]; exact hwR_ne_u
    · rw [← T.src_φ aR]
      have h1 : T.src (T.φ aR) ≠ T.dst (T.φ aR) := hT.2.1.1 (T.φ aR)
      change T.src bR ≠ u
      have h2 : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
      rw [← h2]; exact hT.2.1.1 bR
  have hbR_notR6 : 1 ≤ m →
      bR ≠ d ∧ bR ≠ T.α d ∧ bR ≠ eL ∧ bR ≠ T.α eL ∧ bR ≠ eR ∧ bR ≠ T.α eR := by
    intro hm1
    have hαbR : T.α bR = ys (m + 1) := by
      apply T.σ.injective
      have h1 : T.σ (T.α bR) = T.α eR := by change T.φ bR = T.α eR; exact hφ_bR
      have h2 : T.σ (ys (m + 1)) = T.α eR := by
        rw [← hys_last]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
      exact h1.trans h2.symm
    have hok := hys_notR6 (m + 1) (by omega) (by omega)
    rw [← hαbR] at hok
    exact ⟨fun h => hok.2.1 (by rw [h]), fun h => hok.1 (by rw [h, T.α_sq]),
      fun h => hok.2.2.2.1 (by rw [h]), fun h => hok.2.2.1 (by rw [h, T.α_sq]),
      fun h => hok.2.2.2.2.2 (by rw [h]), fun h => hok.2.2.2.2.1 (by rw [h, T.α_sq])⟩
  have hαdL_ok := hαds_notR6 (i - 1) (by omega) (by omega)
  have hdR_ok := hds_notR6 (i + 1) (by omega) (by omega)
  -- Helper: compute M₁.φ on any z : {y // y ≠ d ∧ y ≠ α d}
  have hφ1_val : ∀ z : {y : D // y ≠ d ∧ y ≠ T.α d},
      (M₁.φ z).1 = if z.1 = T.α dL then eL else if z.1 = eR then dR else T.φ z.1 := by
    intro z
    rw [T.contractEdge_φ_eq d, skipTwo_val]
    by_cases h1 : z.1 = T.α dL
    · rw [if_pos h1, h1, hφ_αdL, if_pos rfl, if_neg heL_ne_αd, hφ_d]
    · have hne_d : T.φ z.1 ≠ d := fun h => h1 (T.φ.injective (h.trans hφ_αdL.symm))
      rw [if_neg h1, if_neg hne_d]
      by_cases h2 : z.1 = eR
      · rw [if_pos h2, h2, hφ_eR, if_pos rfl, hφ_αd, if_neg hdR_ok.1]
      · have hne_αd : T.φ z.1 ≠ T.α d := fun h => h2 (T.φ.injective (h.trans hφ_eR.symm))
        rw [if_neg h2, if_neg hne_αd]
  -- Helper: compute M₂.φ on any z : {y // y ≠ eL₁ ∧ y ≠ M₁.α eL₁}
  have hφ2_val : ∀ z : {y : {w : D // w ≠ d ∧ w ≠ T.α d} // y ≠ eL₁ ∧ y ≠ M₁.α eL₁},
      (M₂.φ z).1.1 =
        if z.1.1 = T.α dL then aL
        else if z.1.1 = bL then T.α dL
        else if z.1.1 = eR then dR
        else T.φ z.1.1 := by
    intro z
    have hdel : M₂.φ = skipTwo (M₁.φ * Equiv.swap eL₁ (M₁.α eL₁)) eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) := by
      convert M₁.deleteEdge_φ_eq eL₁
    rw [hdel]
    have hsw_z : (M₁.φ * Equiv.swap eL₁ (M₁.α eL₁)) z.1 = M₁.φ z.1 := by
      simp [Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
    have hsw_eL : (M₁.φ * Equiv.swap eL₁ (M₁.α eL₁)) eL₁ = M₁.φ (M₁.α eL₁) := by simp
    have hsw_αeL : (M₁.φ * Equiv.swap eL₁ (M₁.α eL₁)) (M₁.α eL₁) = M₁.φ eL₁ := by simp
    have hm1_eL : (M₁.φ eL₁).1 = T.α dL := by
      rw [hφ1_val]; simp [eL₁, heR_ne_eL.symm, hφ_eL]
    have hm1_αeL : (M₁.φ (M₁.α eL₁)).1 = aL := by
      rw [hφ1_val]
      change (if T.α eL = T.α dL then eL else if T.α eL = eR then dR else T.φ (T.α eL)) = aL
      rw [if_neg hαdL_ok.2.2.2.1.symm, if_neg heR_ne_αeL.symm]
    have haL_ne_eL : aL ≠ eL := by
      rw [haL_eq_ys2, ← hys_1]
      intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := 2) (j := 1)
        (by change 2 < T.vertDeg u; omega) (by change 1 < T.vertDeg u; omega)).mp h
      omega
    have haL_ne_αeL : aL ≠ T.α eL := fun h => by
      have : T.src aL = T.src (T.α eL) := congrArg T.src h
      rw [haL_eq_ys2, T.src_σ_pow, hαeL_src] at this; exact hwL_ne_u this.symm
    have h1_val : (M₁.φ z.1).1 = if z.1.1 = T.α dL then eL else if z.1.1 = eR then dR else T.φ z.1.1 :=
      hφ1_val z.1
    rw [skipTwo_val]
    simp only [hsw_z, hsw_eL, hsw_αeL]
    by_cases h1 : z.1.1 = T.α dL
    · rw [if_pos h1]
      have hme : M₁.φ z.1 = eL₁ := Subtype.ext (by rw [h1_val, if_pos h1])
      have hne : M₁.φ (M₁.α eL₁) ≠ M₁.α eL₁ := fun h => haL_ne_αeL (hm1_αeL.symm.trans (congrArg Subtype.val h))
      rw [if_pos hme, if_neg hne, hm1_αeL]
    · rw [if_neg h1]
      have hne_eL : M₁.φ z.1 ≠ eL₁ := by
        intro h
        have hv := h1_val.symm.trans (congrArg Subtype.val h)
        rw [if_neg h1] at hv
        by_cases he : z.1.1 = eR
        · rw [if_pos he] at hv; exact hdR_ok.2.2.1 hv
        · rw [if_neg he] at hv
          exact z.1.2.1 (T.φ.injective (hv.trans hφ_d.symm))
      rw [if_neg hne_eL]
      by_cases h2 : z.1.1 = bL
      · rw [if_pos h2]
        have hbL_ne_eR : bL ≠ eR := hbL_notR6.2.2.2.2.1
        have hmα : M₁.φ z.1 = M₁.α eL₁ := Subtype.ext (by
          rw [h1_val, if_neg h1, if_neg (h2 ▸ hbL_ne_eR), h2, hφ_bL]; rfl)
        have hne_eL' : M₁.φ eL₁ ≠ eL₁ := fun h => hαdL_ok.2.2.1 (hm1_eL.symm.trans (congrArg Subtype.val h))
        rw [if_pos hmα, if_neg hne_eL', hm1_eL]
      · rw [if_neg h2]
        have hne_αeL : M₁.φ z.1 ≠ M₁.α eL₁ := by
          intro h
          have hv := h1_val.symm.trans (congrArg Subtype.val h)
          rw [if_neg h1] at hv
          by_cases he : z.1.1 = eR
          · rw [if_pos he] at hv; exact hdR_ok.2.2.2.1 hv
          · rw [if_neg he] at hv
            exact h2 (T.φ.injective (hv.trans hφ_bL.symm))
        rw [if_neg hne_αeL, h1_val, if_neg h1]
  -- Helper: compute T'.φ on any x : D'!
  have hφ'_val : ∀ x : D',
      val3 (T'.φ x) =
        if m = 0 then
          if val3 x = T.α dL then dR
          else if val3 x = dR then bL
          else if val3 x = bL then T.α dL
          else T.φ (val3 x)
        else
          if val3 x = T.α dL then aL
          else if val3 x = bL then T.α dL
          else if val3 x = dR then aR
          else if val3 x = bR then dR
          else T.φ (val3 x) := by
    intro x
    have hdel : T'.φ = skipTwo (M₂.φ * Equiv.swap eR₂ (M₂.α eR₂)) eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) := by
      convert M₂.deleteEdge_φ_eq eR₂
    rw [hdel]
    have hsw_x : (M₂.φ * Equiv.swap eR₂ (M₂.α eR₂)) x.1 = M₂.φ x.1 := by
      simp [Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]
    have hsw_eR : (M₂.φ * Equiv.swap eR₂ (M₂.α eR₂)) eR₂ = M₂.φ (M₂.α eR₂) := by simp
    have hsw_αeR : (M₂.φ * Equiv.swap eR₂ (M₂.α eR₂)) (M₂.α eR₂) = M₂.φ eR₂ := by simp
    have hm2_eR : (M₂.φ eR₂).1.1 = dR := by
      rw [hφ2_val]
      change (if eR = T.α dL then aL else if eR = bL then T.α dL else if eR = eR then dR else T.φ eR) = dR
      rw [if_neg hαdL_ok.2.2.2.2.1.symm, if_neg hbL_notR6.2.2.2.2.1.symm, if_pos rfl]
    have hm2_αeR : (M₂.φ (M₂.α eR₂)).1.1 = aR := by
      rw [hφ2_val]
      change (if T.α eR = T.α dL then aL else if T.α eR = bL then T.α dL else if T.α eR = eR then dR else T.φ (T.α eR)) = aR
      rw [if_neg hαdL_ok.2.2.2.2.2.symm, if_neg hbL_notR6.2.2.2.2.2.symm, if_neg (T.α_ne eR)]
    have h2_val : (M₂.φ x.1).1.1 =
        if val3 x = T.α dL then aL else if val3 x = bL then T.α dL else T.φ (val3 x) := by
      have h := hφ2_val x.1
      rw [if_neg (hnotR6_val3 x).2.2.2.2.1] at h
      exact h
    have hαdL_ne_bL : T.α dL ≠ bL := fun h => by
      have : T.dst (T.α dL) = T.dst bL := congrArg T.dst h
      have h1 : T.dst (T.α dL) = v₀ := by change T.src (T.α (T.α dL)) = v₀; rw [T.α_sq]; exact hds_src (i - 1)
      have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
      rw [h1, h2] at this; exact hwL_ne_v0 this.symm
    have hαdL_ne_dR : T.α dL ≠ dR := fun h => by
      have : T.src (T.α dL) = T.src dR := congrArg T.src h
      rw [hds_src] at this; exact hwL_ne_v0 this
    have hdR_ne_bL : dR ≠ bL := fun h => by
      have : T.dst dR = T.dst bL := congrArg T.dst h
      have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
      rw [h2] at this; exact hwL_ne_wR this.symm
    have hm2_dR : M₂.φ x.1 = eR₂ ↔ val3 x = dR := by
      constructor
      · intro h
        have hv := h2_val.symm.trans (congrArg (fun z => z.1.1) h)
        by_cases h1 : val3 x = T.α dL
        · rw [if_pos h1] at hv
          have : T.src aL = T.src eR := congrArg T.src hv
          rw [haL_eq_ys2, T.src_σ_pow, heR_src] at this; exact (hwR_ne_u this.symm).elim
        · rw [if_neg h1] at hv
          by_cases h2 : val3 x = bL
          · rw [if_pos h2] at hv; exact (hαdL_ok.2.2.2.2.1 hv).elim
          · rw [if_neg h2] at hv; exact T.φ.injective (hv.trans hφ_dR.symm)
      · intro h
        apply Subtype.ext; apply Subtype.ext
        rw [h2_val, if_neg (h ▸ hαdL_ne_dR.symm), if_neg (h ▸ hdR_ne_bL), h, hφ_dR]
    dsimp only [val3]
    rw [skipTwo_val]
    simp only [hsw_x, hsw_eR, hsw_αeR]
    have hne_eR_eR : M₂.φ eR₂ ≠ eR₂ := fun h => hdR_ok.2.2.2.2.1 (hm2_eR.symm.trans (congrArg (fun z => z.1.1) h))
    have hne_αeR_αeR : M₂.φ (M₂.α eR₂) ≠ M₂.α eR₂ := fun h =>
      haR_notR6.2.2.2.2.2 (hm2_αeR.symm.trans (congrArg (fun z => z.1.1) h))
    by_cases hm0 : m = 0
    · rw [if_pos hm0]
      have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
      have haR_bL : aR = bL := by
        dsimp only [aR, bL]; rw [← haL_αeR, show aL = T.φ (T.α eL) from rfl]
        simp [pow_succ', Equiv.Perm.mul_apply]
      by_cases h1 : val3 x = T.α dL
      · rw [if_pos h1]
        have hne1 : M₂.φ x.1 ≠ eR₂ := fun h => hαdL_ne_dR (h1.symm.trans (hm2_dR.mp h))
        have hme2 : M₂.φ x.1 = M₂.α eR₂ := Subtype.ext (Subtype.ext (by rw [h2_val, if_pos h1, haL_αeR]; rfl))
        rw [if_neg hne1, if_pos hme2, if_neg hne_eR_eR, hm2_eR]
      · rw [if_neg h1]
        by_cases h2 : val3 x = dR
        · rw [if_pos h2, if_pos (hm2_dR.mpr h2), if_neg hne_αeR_αeR, hm2_αeR, haR_bL]
        · rw [if_neg h2, if_neg (fun h => h2 (hm2_dR.mp h))]
          by_cases h3 : val3 x = bL
          · rw [if_pos h3]
            have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h =>
              hαdL_ok.2.2.2.2.2 ((by rw [h2_val, if_neg h1, if_pos h3] : (M₂.φ x.1).1.1 = T.α dL).symm.trans
                (congrArg (fun z => z.1.1) h))
            rw [if_neg hne2, h2_val, if_neg h1, if_pos h3]
          · rw [if_neg h3]
            have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h => by
              have hv := (by rw [h2_val, if_neg h1, if_neg h3] : (M₂.φ x.1).1.1 = T.φ (val3 x)).symm.trans
                (congrArg (fun z => z.1.1) h)
              have hx_eq : val3 x = T.α eL := T.φ.injective (hv.trans haL_αeR.symm)
              exact (hnotR6_val3 x).2.2.2.1 hx_eq
            rw [if_neg hne2, h2_val, if_neg h1, if_neg h3]
    · rw [if_neg hm0]
      have hm1 : 1 ≤ m := by omega
      have haL_ok := hys_notR6 2 (by omega) (by omega)
      rw [← haL_eq_ys2] at haL_ok
      by_cases h1 : val3 x = T.α dL
      · rw [if_pos h1]
        have hne1 : M₂.φ x.1 ≠ eR₂ := fun h => hαdL_ne_dR (h1.symm.trans (hm2_dR.mp h))
        have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h =>
          haL_ok.2.2.2.2.2 ((by rw [h2_val, if_pos h1] : (M₂.φ x.1).1.1 = aL).symm.trans
            (congrArg (fun z => z.1.1) h))
        rw [if_neg hne1, if_neg hne2, h2_val, if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : val3 x = bL
        · rw [if_pos h2]
          have hne1 : M₂.φ x.1 ≠ eR₂ := fun h => hdR_ne_bL ((hm2_dR.mp h).symm.trans h2)
          have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h =>
            hαdL_ok.2.2.2.2.2 ((by rw [h2_val, if_neg h1, if_pos h2] : (M₂.φ x.1).1.1 = T.α dL).symm.trans
              (congrArg (fun z => z.1.1) h))
          rw [if_neg hne1, if_neg hne2, h2_val, if_neg h1, if_pos h2]
        · rw [if_neg h2]
          by_cases h3 : val3 x = dR
          · rw [if_pos h3, if_pos (hm2_dR.mpr h3), if_neg hne_αeR_αeR, hm2_αeR]
          · rw [if_neg h3, if_neg (fun h => h3 (hm2_dR.mp h))]
            by_cases h4 : val3 x = bR
            · rw [if_pos h4]
              have hmα : M₂.φ x.1 = M₂.α eR₂ := Subtype.ext (Subtype.ext (by
                rw [h2_val, if_neg h1, if_neg h2, h4, hφ_bR]; rfl))
              rw [if_pos hmα, if_neg hne_eR_eR, hm2_eR]
            · rw [if_neg h4]
              have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h => by
                have hv := (by rw [h2_val, if_neg h1, if_neg h2] : (M₂.φ x.1).1.1 = T.φ (val3 x)).symm.trans
                  (congrArg (fun z => z.1.1) h)
                exact h4 (T.φ.injective (hv.trans hφ_bR.symm))
              rw [if_neg hne2, h2_val, if_neg h1, if_neg h2]
  -- Verify (T'.φ ^ 3) x = x -> T'.IsTriangulation!
  have hαdL_ne_bL : T.α dL ≠ bL := fun h => by
    have : T.dst (T.α dL) = T.dst bL := congrArg T.dst h
    have h1 : T.dst (T.α dL) = v₀ := by change T.src (T.α (T.α dL)) = v₀; rw [T.α_sq]; exact hds_src (i - 1)
    have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
    rw [h1, h2] at this; exact hwL_ne_v0 this.symm
  have hαdL_ne_dR : T.α dL ≠ dR := fun h => by
    have : T.src (T.α dL) = T.src dR := congrArg T.src h
    rw [hds_src] at this; exact hwL_ne_v0 this
  have hdR_ne_bL : dR ≠ bL := fun h => by
    have : T.dst dR = T.dst bL := congrArg T.dst h
    have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
    rw [h2] at this; exact hwL_ne_wR this.symm
  have hφ_aL : T.φ aL = bL := by simp [aL, bL, pow_succ', Equiv.Perm.mul_apply]
  have hφ_aR : T.φ aR = bR := by simp [aR, bR, pow_succ', Equiv.Perm.mul_apply]
  have hφ'_cubed : ∀ x : D', (T'.φ ^ 3) x = x := by
    intro x
    apply val3_inj
    change val3 (T'.φ (T'.φ (T'.φ x))) = val3 x
    by_cases hm0 : m = 0
    · by_cases h1 : val3 x = T.α dL
      · have s1 : val3 (T'.φ x) = dR := by rw [hφ'_val, if_pos hm0, if_pos h1]
        have s2 : val3 (T'.φ (T'.φ x)) = bL := by
          rw [hφ'_val, if_pos hm0, if_neg (s1 ▸ hαdL_ne_dR.symm), if_pos s1]
        rw [hφ'_val, if_pos hm0, if_neg (s2 ▸ hαdL_ne_bL.symm), if_neg (s2 ▸ hdR_ne_bL.symm),
          if_pos s2, h1]
      · by_cases h2 : val3 x = dR
        · have s1 : val3 (T'.φ x) = bL := by rw [hφ'_val, if_pos hm0, if_neg h1, if_pos h2]
          have s2 : val3 (T'.φ (T'.φ x)) = T.α dL := by
            rw [hφ'_val, if_pos hm0, if_neg (s1 ▸ hαdL_ne_bL.symm), if_neg (s1 ▸ hdR_ne_bL.symm), if_pos s1]
          rw [hφ'_val, if_pos hm0, if_pos s2, h2]
        · by_cases h3 : val3 x = bL
          · have s1 : val3 (T'.φ x) = T.α dL := by rw [hφ'_val, if_pos hm0, if_neg h1, if_neg h2, if_pos h3]
            have s2 : val3 (T'.φ (T'.φ x)) = dR := by rw [hφ'_val, if_pos hm0, if_pos s1]
            rw [hφ'_val, if_pos hm0, if_neg (s2 ▸ hαdL_ne_dR.symm), if_pos s2, h3]
          · have hstep_other : ∀ y : D', val3 y ≠ T.α dL → val3 y ≠ dR → val3 y ≠ bL →
                val3 (T'.φ y) = T.φ (val3 y) ∧
                val3 (T'.φ y) ≠ T.α dL ∧ val3 (T'.φ y) ≠ dR ∧ val3 (T'.φ y) ≠ bL := by
              intro y hy1 hy2 hy3
              have hval : val3 (T'.φ y) = T.φ (val3 y) := by
                rw [hφ'_val, if_pos hm0, if_neg hy1, if_neg hy2, if_neg hy3]
              have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
              have haR_bL : aR = bL := by
                dsimp only [aR, bL]; rw [← haL_αeR]; simp [aL, pow_succ', Equiv.Perm.mul_apply]
              refine ⟨hval, ?_, ?_, ?_⟩
              · rw [hval]; intro h; exact (hnotR6_val3 y).2.2.1 (T.φ.injective (h.trans hφ_eL.symm))
              · rw [hval]; intro h; exact (hnotR6_val3 y).2.1 (T.φ.injective (h.trans hφ_αd.symm))
              · rw [hval, ← haR_bL]; intro h; exact (hnotR6_val3 y).2.2.2.2.2 (T.φ.injective h)
            obtain ⟨s1, n11, n12, n13⟩ := hstep_other x h1 h2 h3
            obtain ⟨s2, n21, n22, n23⟩ := hstep_other (T'.φ x) n11 n12 n13
            obtain ⟨s3, _, _, _⟩ := hstep_other (T'.φ (T'.φ x)) n21 n22 n23
            rw [s3, s2, s1]; exact T.tri_φ_cubed hT (val3 x)
    · have hm1 : 1 ≤ m := by omega
      have haL_ne_αdL : aL ≠ T.α dL := fun h => by
        have : T.src aL = T.src (T.α dL) := congrArg T.src h
        rw [haL_eq_ys2, T.src_σ_pow] at this; exact hwL_ne_u this.symm
      have haL_ne_bL : aL ≠ bL := fun h => by
        have : T.src aL = T.src bL := congrArg T.src h
        rw [haL_eq_ys2, T.src_σ_pow] at this
        have h1 : T.src bL = T.dst (ys 2) := by rw [← haL_eq_ys2, ← T.src_φ aL]; rfl
        rw [h1] at this; exact hT.2.1.1 (ys 2) ((T.src_σ_pow 2 (T.α d)).trans this)
      have haL_ne_dR : aL ≠ dR := fun h => by
        have : T.src aL = T.src dR := congrArg T.src h
        rw [haL_eq_ys2, T.src_σ_pow, hds_src] at this; exact hu_ne_v0 this
      have haL_ne_bR : aL ≠ bR := fun h => by
        have : T.src aL = T.src bR := congrArg T.src h
        rw [haL_eq_ys2, T.src_σ_pow] at this
        have hdst : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
        exact hT.2.1.1 bR (this.symm.trans hdst.symm)
      have haR_ne_αdL : aR ≠ T.α dL := fun h => by
        have : T.src aR = T.src (T.α dL) := congrArg T.src h
        rw [T.src_φ, hαeR_dst] at this; exact hwL_ne_wR this.symm
      have haR_ne_bL : aR ≠ bL := fun h => by
        have : T.src aR = T.src bL := congrArg T.src h
        rw [T.src_φ, hαeR_dst] at this
        have h1 : T.src bL = T.dst (ys 2) := by rw [← haL_eq_ys2, ← T.src_φ aL]; rfl
        rw [h1] at this
        have hy2_eq : ys 2 = T.α eR := hT.2.1.2 (ys 2) (T.α eR)
          ((T.src_σ_pow 2 (T.α d)).trans hαeR_src.symm) (this.symm.trans hαeR_dst.symm)
        exact (hys_notR6 2 (by omega) (by omega)).2.2.2.2.2 hy2_eq
      have haR_ne_dR : aR ≠ dR := fun h => by
        have : T.src aR = T.src dR := congrArg T.src h
        rw [T.src_φ, hαeR_dst, hds_src] at this; exact hwR_ne_v0 this
      have haR_ne_bR : aR ≠ bR := fun h => by
        have : T.dst aR = T.dst bR := congrArg T.dst h
        have h1 : T.dst aR = T.src bR := by rw [← T.src_φ aR]; rfl
        rw [h1] at this; exact hT.2.1.1 bR this
      have hbR_ne_αdL : bR ≠ T.α dL := fun h => by
        have : T.dst bR = T.dst (T.α dL) := congrArg T.dst h
        have h1 : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
        have h2 : T.dst (T.α dL) = v₀ := by change T.src (T.α (T.α dL)) = v₀; rw [T.α_sq]; exact hds_src (i - 1)
        rw [h1, h2] at this; exact hu_ne_v0 this
      have hbR_ne_bL : bR ≠ bL := fun h => by
        have : T.dst bR = T.dst bL := congrArg T.dst h
        have h1 : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
        have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
        rw [h1, h2] at this; exact hwL_ne_u this.symm
      have hbR_ne_dR : bR ≠ dR := fun h => by
        have : T.dst bR = T.dst dR := congrArg T.dst h
        have h1 : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
        rw [h1] at this; exact hwR_ne_u this.symm
      by_cases h1 : val3 x = T.α dL
      · have s1 : val3 (T'.φ x) = aL := by rw [hφ'_val, if_neg hm0, if_pos h1]
        have s2 : val3 (T'.φ (T'.φ x)) = bL := by
          rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ haL_ne_αdL), if_neg (s1 ▸ haL_ne_bL),
            if_neg (s1 ▸ haL_ne_dR), if_neg (s1 ▸ haL_ne_bR), s1, hφ_aL]
        rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ hαdL_ne_bL.symm), if_pos s2, h1]
      · by_cases h2 : val3 x = aL
        · have s1 : val3 (T'.φ x) = bL := by
            rw [hφ'_val, if_neg hm0, if_neg h1, if_neg (h2 ▸ haL_ne_bL),
              if_neg (h2 ▸ haL_ne_dR), if_neg (h2 ▸ haL_ne_bR), h2, hφ_aL]
          have s2 : val3 (T'.φ (T'.φ x)) = T.α dL := by
            rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ hαdL_ne_bL.symm), if_pos s1]
          rw [hφ'_val, if_neg hm0, if_pos s2, h2]
        · by_cases h3 : val3 x = bL
          · have s1 : val3 (T'.φ x) = T.α dL := by rw [hφ'_val, if_neg hm0, if_neg h1, if_pos h3]
            have s2 : val3 (T'.φ (T'.φ x)) = aL := by rw [hφ'_val, if_neg hm0, if_pos s1]
            rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ haL_ne_αdL), if_neg (s2 ▸ haL_ne_bL),
              if_neg (s2 ▸ haL_ne_dR), if_neg (s2 ▸ haL_ne_bR), s2, hφ_aL, h3]
          · by_cases h4 : val3 x = dR
            · have s1 : val3 (T'.φ x) = aR := by rw [hφ'_val, if_neg hm0, if_neg h1, if_neg h3, if_pos h4]
              have s2 : val3 (T'.φ (T'.φ x)) = bR := by
                rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ haR_ne_αdL), if_neg (s1 ▸ haR_ne_bL),
                  if_neg (s1 ▸ haR_ne_dR), if_neg (s1 ▸ haR_ne_bR), s1, hφ_aR]
              rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ hbR_ne_αdL), if_neg (s2 ▸ hbR_ne_bL),
                if_neg (s2 ▸ hbR_ne_dR), if_pos s2, h4]
            · by_cases h5 : val3 x = aR
              · have s1 : val3 (T'.φ x) = bR := by
                  rw [hφ'_val, if_neg hm0, if_neg h1, if_neg h3, if_neg h4,
                    if_neg (h5 ▸ haR_ne_bR), h5, hφ_aR]
                have s2 : val3 (T'.φ (T'.φ x)) = dR := by
                  rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ hbR_ne_αdL), if_neg (s1 ▸ hbR_ne_bL),
                    if_neg (s1 ▸ hbR_ne_dR), if_pos s1]
                rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ hαdL_ne_dR.symm), if_neg (s2 ▸ hdR_ne_bL),
                  if_pos s2, h5]
              · by_cases h6 : val3 x = bR
                · have s1 : val3 (T'.φ x) = dR := by
                    rw [hφ'_val, if_neg hm0, if_neg h1, if_neg h3, if_neg h4, if_pos h6]
                  have s2 : val3 (T'.φ (T'.φ x)) = aR := by
                    rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ hαdL_ne_dR.symm), if_neg (s1 ▸ hdR_ne_bL), if_pos s1]
                  rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ haR_ne_αdL), if_neg (s2 ▸ haR_ne_bL),
                    if_neg (s2 ▸ haR_ne_dR), if_neg (s2 ▸ haR_ne_bR), s2, hφ_aR, h6]
                · have hstep_other : ∀ y : D',
                      val3 y ≠ T.α dL → val3 y ≠ aL → val3 y ≠ bL →
                      val3 y ≠ dR → val3 y ≠ aR → val3 y ≠ bR →
                      val3 (T'.φ y) = T.φ (val3 y) ∧
                      val3 (T'.φ y) ≠ T.α dL ∧ val3 (T'.φ y) ≠ aL ∧ val3 (T'.φ y) ≠ bL ∧
                      val3 (T'.φ y) ≠ dR ∧ val3 (T'.φ y) ≠ aR ∧ val3 (T'.φ y) ≠ bR := by
                    intro y n1 n2 n3 n4 n5 n6
                    have hval : val3 (T'.φ y) = T.φ (val3 y) := by
                      rw [hφ'_val, if_neg hm0, if_neg n1, if_neg n3, if_neg n4, if_neg n6]
                    refine ⟨hval, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [hval]; intro h; exact (hnotR6_val3 y).2.2.1 (T.φ.injective (h.trans hφ_eL.symm))
                    · rw [hval]; intro h; exact (hnotR6_val3 y).2.2.2.1 (T.φ.injective h)
                    · rw [hval]; intro h; exact n2 (T.φ.injective (h.trans hφ_aL.symm))
                    · rw [hval]; intro h; exact (hnotR6_val3 y).2.1 (T.φ.injective (h.trans hφ_αd.symm))
                    · rw [hval]; intro h; exact (hnotR6_val3 y).2.2.2.2.2 (T.φ.injective h)
                    · rw [hval]; intro h; exact n5 (T.φ.injective (h.trans hφ_aR.symm))
                  obtain ⟨s1, n11, n12, n13, n14, n15, n16⟩ := hstep_other x h1 h2 h3 h4 h5 h6
                  obtain ⟨s2, n21, n22, n23, n24, n25, n26⟩ := hstep_other (T'.φ x) n11 n12 n13 n14 n15 n16
                  obtain ⟨s3, _, _, _, _, _, _⟩ := hstep_other (T'.φ (T'.φ x)) n21 n22 n23 n24 n25 n26
                  rw [s3, s2, s1]; exact T.tri_φ_cubed hT (val3 x)
  have hT' : T'.IsTriangulation := ⟨hg0', hsimp', hφ'_cubed⟩
  -- Build projD : D -> D' and qF : T.Face -> T'.Face!
  let αdL' : D' := mkD' (T.α dL) hαdL_ok
  let dR' : D' := mkD' dR hdR_ok
  let bL' : D' := mkD' bL hbL_notR6
  let aR' : D' := mkD' aR haR_notR6
  let projD : D → D' := fun x =>
    if hx : x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR
    then mkD' x hx
    else if x = d ∨ x = eL ∨ x = T.α eL then αdL'
    else dR'
  have hprojD_val : ∀ x : D', projD (val3 x) = x := fun x => by
    dsimp only [projD]; rw [dif_pos (hnotR6_val3 x)]
  have hprojD_face_φ : ∀ x : D, T'.face (projD (T.φ x)) = T'.face (projD x) := by
    intro x
    by_cases hx : x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR
    · let x' : D' := mkD' x hx
      have hpx : projD x = x' := by dsimp only [projD]; rw [dif_pos hx]
      rw [hpx]
      by_cases h1 : x = T.α dL
      · have hfx : T.φ x = d := by rw [h1]; exact hφ_αdL
        have hpx' : x' = αdL' := val3_inj h1
        rw [hfx, hpx']
        dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inl rfl)]
      · by_cases h2 : x = bL
        · have hfx : T.φ x = T.α eL := by rw [h2]; exact hφ_bL
          have hpx' : x' = bL' := val3_inj h2
          rw [hfx, hpx']
          dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inr (Or.inr rfl))]
          have hstep : T'.φ bL' = αdL' := val3_inj (by
            rw [hφ'_val]; by_cases hm0 : m = 0
            · rw [if_pos hm0, if_neg hαdL_ne_bL.symm, if_neg hdR_ne_bL.symm, if_pos rfl]
            · rw [if_neg hm0, if_neg hαdL_ne_bL.symm, if_pos rfl])
          rw [← hstep, T'.face_φ]
        · by_cases h3 : x = dR
          · have hfx : T.φ x = eR := by rw [h3]
            have hpx' : x' = dR' := val3_inj h3
            rw [hfx, hpx']
            dsimp only [projD]; rw [dif_neg (by simp), if_neg (by simp [heR_ne_d, heR_ne_eL, heR_ne_αeL])]
          · by_cases h4 : x = bR
            · have hfx : T.φ x = T.α eR := by rw [h4]; exact hφ_bR
              rw [hfx]
              dsimp only [projD]
              rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
              have hm0_false : m ≠ 0 := by
                intro hm0
                have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
                have hbR_eq : bR = T.α eL := T.φ.injective (hφ_bR.trans haL_αeR.symm)
                exact hx.2.2.2.1 (h4.trans hbR_eq)
              have hstep : T'.φ x' = dR' := val3_inj (by
                rw [hφ'_val, if_neg hm0_false]
                change (if x = T.α dL then aL else if x = bL then T.α dL else if x = dR then aR else if x = bR then dR else T.φ x) = dR
                rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4])
              rw [← hstep, T'.face_φ]
            · have hφx_ok : T.φ x ≠ d ∧ T.φ x ≠ T.α d ∧ T.φ x ≠ eL ∧ T.φ x ≠ T.α eL ∧
                  T.φ x ≠ eR ∧ T.φ x ≠ T.α eR :=
                ⟨fun h => h1 (T.φ.injective (h.trans hφ_αdL.symm)),
                 fun h => hx.2.2.2.2.1 (T.φ.injective (h.trans hφ_eR.symm)),
                 fun h => hx.1 (T.φ.injective (h.trans hφ_d.symm)),
                 fun h => h2 (T.φ.injective (h.trans hφ_bL.symm)),
                 fun h => h3 (T.φ.injective (h.trans hφ_dR.symm)),
                 fun h => h4 (T.φ.injective (h.trans hφ_bR.symm))⟩
              have hstep : T'.φ x' = mkD' (T.φ x) hφx_ok := val3_inj (by
                rw [hφ'_val]
                by_cases hm0 : m = 0
                · rw [if_pos hm0]; change (if x = T.α dL then dR else if x = dR then bL else if x = bL then T.α dL else T.φ x) = T.φ x
                  rw [if_neg h1, if_neg h3, if_neg h2]
                · rw [if_neg hm0]; change (if x = T.α dL then aL else if x = bL then T.α dL else if x = dR then aR else if x = bR then dR else T.φ x) = T.φ x
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4])
              dsimp only [projD]; rw [dif_pos hφx_ok, ← hstep, T'.face_φ]
    · push Not at hx
      by_cases h1 : x = d
      · subst h1; dsimp only [projD]; rw [hφ_d, dif_neg (by simp), dif_neg (by simp), if_pos (Or.inl rfl), if_pos (Or.inr (Or.inl rfl))]
      · by_cases h2 : x = T.α d
        · subst h2; dsimp only [projD]; rw [hφ_αd, dif_pos hdR_ok, dif_neg (by simp), if_neg (by simp [T.α_ne d, heL_ne_αd.symm, hαeL_ne_αd.symm])]
        · by_cases h3 : x = eL
          · subst h3; dsimp only [projD]; rw [hφ_eL, dif_pos hαdL_ok, dif_neg (by simp), if_pos (Or.inr (Or.inl rfl))]
          · by_cases h4 : x = T.α eL
            · subst h4
              have hp1 : projD (T.α eL) = αdL' := by
                dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inr (Or.inr rfl))]
              rw [hp1]
              by_cases hm0 : m = 0
              · have haL_αeR : T.φ (T.α eL) = T.α eR := by
                  change aL = T.α eR; rw [haL_eq_ys2, ← hys_last, hm0]
                have hp2 : projD (T.φ (T.α eL)) = dR' := by
                  rw [haL_αeR]; dsimp only [projD]; rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
                rw [hp2]
                have hstep : T'.φ αdL' = dR' := val3_inj (by
                  rw [hφ'_val, if_pos hm0]; dsimp only [αdL', dR', mkD', val3]; rw [if_pos rfl])
                rw [← hstep, T'.face_φ]
              · have haL_ok := hys_notR6 2 (by omega) (by omega)
                rw [← haL_eq_ys2] at haL_ok
                have hp2 : projD (T.φ (T.α eL)) = mkD' aL haL_ok := by
                  dsimp only [projD]; rw [dif_pos haL_ok]
                rw [hp2]
                have hstep : T'.φ αdL' = mkD' aL haL_ok := val3_inj (by
                  rw [hφ'_val, if_neg hm0]; dsimp only [αdL', mkD', val3]; rw [if_pos rfl])
                rw [← hstep, T'.face_φ]
            · by_cases h5 : x = eR
              · subst h5; dsimp only [projD]
                rw [hφ_eR, dif_neg (by simp), dif_neg (by simp),
                  if_neg (by simp [T.α_ne d, heL_ne_αd.symm, hαeL_ne_αd.symm]),
                  if_neg (by simp [heR_ne_d, heR_ne_eL, heR_ne_αeL])]
              · have h6 : x = T.α eR := hx h1 h2 h3 h4 h5
                subst h6
                have hp1 : projD (T.α eR) = dR' := by
                  dsimp only [projD]; rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
                have hp2 : projD (T.φ (T.α eR)) = aR' := by
                  dsimp only [projD]; rw [dif_pos haR_notR6]
                rw [hp1, hp2]
                have hstep : T'.φ dR' = aR' := val3_inj (by
                  rw [hφ'_val]
                  by_cases hm0 : m = 0
                  · have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
                    have haR_bL : aR = bL := by
                      dsimp only [aR, bL]; rw [← haL_αeR]; simp [aL, pow_succ', Equiv.Perm.mul_apply]
                    rw [if_pos hm0]; simp [dR', aR', mkD', val3, hαdL_ne_dR.symm, haR_bL]
                  · rw [if_neg hm0]; simp [dR', aR', mkD', val3, hαdL_ne_dR.symm, hdR_ne_bL])
                rw [← hstep, T'.face_φ]
  have hprojD_well : ∀ x y : D, T.φ.SameCycle x y → T'.face (projD x) = T'.face (projD y) := by
    intro x y hxy
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_pow T.φ x y).mp hxy
    rw [← hn]
    clear hxy hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hprojD_face_φ, ih]
  let qF : T.Face → T'.Face := fun f =>
    Quotient.liftOn f (fun x => T'.face (projD x)) hprojD_well
  have hqF_face : ∀ x : D, qF (T.face x) = T'.face (projD x) := fun _ => rfl
  -- Star face identifications for qF:
  have hqF_out : qF (T.face d₀) = T'.face d₀' := by
    rw [hqF_face, show d₀ = val3 d₀' from rfl, hprojD_val]
  have hqF_FL : qF (T.face d) = T'.face ((T'.σ ^ i) d₀') := by
    rw [hqF_face]
    have hp_d : projD d = αdL' := by dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inl rfl)]
    rw [hp_d]
    have hα : αdL' = T'.α ((T'.σ ^ (i - 1)) d₀') := val3_inj (by
      rw [hval3_α, hstar'_pow (i - 1) (by omega), if_pos le_rfl])
    rw [hα, T'.face_α_eq_face_σ]
    congr 1
    have hpow_step : T'.σ ((T'.σ ^ (i - 1)) d₀') = (T'.σ ^ ((i - 1) + 1)) d₀' := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    exact hpow_step.trans (congrArg (fun r => (T'.σ ^ r) d₀') (by omega))
  have hqF_FR : qF (T.face dR) = T'.face ((T'.σ ^ (i + m)) d₀') := by
    rw [hqF_face]
    have hp_dR : projD dR = dR' := by dsimp only [projD]; rw [dif_pos hdR_ok]
    rw [hp_dR]
    have hdR_eq : dR' = (T'.σ ^ (i + m)) d₀' := val3_inj (by
      rw [hstar'_pow (i + m) (by omega), if_neg (by omega), if_neg (by omega)]
      simp [dR', dR, mkD', val3, show i + m + 1 - m = i + 1 by omega])
    rw [hdR_eq]
  have hqF_left : ∀ r, r < i - 1 → qF (T.face (ds (r + 1))) = T'.face ((T'.σ ^ (r + 1)) d₀') := by
    intro r hr
    rw [hqF_face]
    have heq : projD (ds (r + 1)) = (T'.σ ^ (r + 1)) d₀' := val3_inj (by
      dsimp only [projD]; rw [dif_pos (hds_notR6 (r + 1) (by omega) (by omega))]
      rw [hstar'_pow (r + 1) (by omega), if_pos (by omega)])
    rw [heq]
  have hqF_right : ∀ r, i < r → r < k → qF (T.face (ds (r + 1))) = T'.face ((T'.σ ^ (r + m)) d₀') := by
    intro r hr1 hr2
    rw [hqF_face]
    have heq : projD (ds (r + 1)) = (T'.σ ^ (r + m)) d₀' := val3_inj (by
      dsimp only [projD]; rw [dif_pos (hds_notR6 (r + 1) (by omega) (by omega))]
      rw [hstar'_pow (r + m) (by omega), if_neg (by omega), if_neg (by omega)]
      simp [mkD', val3, show r + m + 1 - m = r + 1 by omega])
    rw [heq]
  -- Surjectivity of qF on {f // f ≠ F_L ∧ f ≠ F_R}, and hence bijectivity by cardinality!
  have hFL_ne_FR : T.face d ≠ T.face dR := fun h => by
    have := T.star_face_inj hT d₀ (r := i) (s := i + 1) (by omega) (by omega) h; omega
  have hFL_ne_out : T.face d ≠ T.face d₀ := fun h => by
    have := T.star_face_inj hT d₀ (r := i) (s := 0) (by omega) (by omega) h; omega
  have hFR_ne_out : T.face dR ≠ T.face d₀ := fun h => by
    have := T.star_face_inj hT d₀ (r := i + 1) (s := 0) (by omega) (by omega) h; omega
  have hfLstar_ne : T.face bL ≠ T.face d ∧ T.face bL ≠ T.face dR := by
    constructor
    · intro h
      rcases T.tri_face_darts hT d bL h with h1 | h1 | h1
      · exact hbL_notR6.1 h1
      · exact hbL_notR6.2.2.1 h1
      · exact hαdL_ne_bL (h1.trans hφ2_d).symm
    · intro h
      rcases T.tri_face_darts hT dR bL h with h1 | h1 | h1
      · exact hdR_ne_bL h1.symm
      · exact hbL_notR6.2.2.2.2.1 h1
      · exact hbL_notR6.2.1 (h1.trans hφ2_dR)
  have hfRstar_ne : T.face aR ≠ T.face d ∧ T.face aR ≠ T.face dR := by
    constructor
    · intro h
      rcases T.tri_face_darts hT d aR h with h1 | h1 | h1
      · exact haR_notR6.1 h1
      · exact haR_notR6.2.2.1 h1
      · rw [hφ2_d] at h1
        have : T.src aR = T.src (T.α dL) := congrArg T.src h1
        rw [T.src_φ, hαeR_dst] at this; exact hwL_ne_wR this.symm
    · intro h
      rcases T.tri_face_darts hT dR aR h with h1 | h1 | h1
      · have : T.src aR = T.src dR := congrArg T.src h1
        rw [T.src_φ, hαeR_dst, hds_src] at this; exact hwR_ne_v0 this
      · exact haR_notR6.2.2.2.2.1 h1
      · exact haR_notR6.2.1 (h1.trans hφ2_dR)
  have hqF_surj_restr : Function.Surjective
      (fun f : {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR} => qF f.1) := by
    intro f'
    induction f' using Quotient.ind with
    | _ x' =>
      change ∃ f : {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR}, qF f.1 = T'.face x'
      by_cases hx1 : T.face (val3 x') = T.face d
      · refine ⟨⟨T.face bL, hfLstar_ne⟩, ?_⟩
        rw [hqF_face, show projD bL = bL' by dsimp only [projD]; rw [dif_pos hbL_notR6]]
        have hx_eq : x' = αdL' := val3_inj (by
          rcases T.tri_face_darts hT d (val3 x') hx1 with h | h | h
          · exact ((hnotR6_val3 x').1 h).elim
          · exact ((hnotR6_val3 x').2.2.1 h).elim
          · exact h.trans hφ2_d)
        rw [hx_eq]
        have hstep : T'.φ bL' = αdL' := val3_inj (by
          rw [hφ'_val]; by_cases hm0 : m = 0
          · rw [if_pos hm0, if_neg hαdL_ne_bL.symm, if_neg hdR_ne_bL.symm, if_pos rfl]
          · rw [if_neg hm0, if_neg hαdL_ne_bL.symm, if_pos rfl])
        rw [← hstep, T'.face_φ]
      · by_cases hx2 : T.face (val3 x') = T.face dR
        · refine ⟨⟨T.face aR, hfRstar_ne⟩, ?_⟩
          rw [hqF_face, show projD aR = aR' by dsimp only [projD]; rw [dif_pos haR_notR6]]
          have hx_eq : x' = dR' := val3_inj (by
            rcases T.tri_face_darts hT dR (val3 x') hx2 with h | h | h
            · exact h
            · exact ((hnotR6_val3 x').2.2.2.2.1 h).elim
            · exact ((hnotR6_val3 x').2.1 (h.trans hφ2_dR)).elim)
          rw [hx_eq]
          have hstep : T'.φ dR' = aR' := val3_inj (by
            rw [hφ'_val]; by_cases hm0 : m = 0
            · have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
              have haR_bL : aR = bL := by
                dsimp only [aR, bL]; rw [← haL_αeR]; simp [aL, pow_succ', Equiv.Perm.mul_apply]
              rw [if_pos hm0]; simp [dR', aR', mkD', val3, hαdL_ne_dR.symm, haR_bL]
            · rw [if_neg hm0]; simp [dR', aR', mkD', val3, hαdL_ne_dR.symm, hdR_ne_bL])
          rw [← hstep, T'.face_φ]
        · exact ⟨⟨T.face (val3 x'), hx1, hx2⟩, by rw [hqF_face, hprojD_val]⟩
  have hF_card : Fintype.card {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR} = Fintype.card T'.Face := by
    have hE' : T'.E + 3 = T.E := by
      have h1 := T.contractEdge_E d
      have h2 := M₁.deleteEdge_E eL₁
      have h3 := M₂.deleteEdge_E eR₂
      dsimp only [M₁, M₂, T'] at h1 h2 h3 ⊢; omega
    have hF' : T'.F + 2 = T.F := by
      have hg1 : T.V + T.F = T.E + 2 := hT.1.2
      have hg2 : T'.V + T'.F = T'.E + 2 := hg0'.2
      omega
    have hsub : (Finset.univ.filter fun f : T.Face => f ≠ T.face d ∧ f ≠ T.face dR) =
        (Finset.univ.erase (T.face d)).erase (T.face dR) := by
      ext f; simp [and_comm]
    rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hFL_ne_FR.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [DartMap.F, numCycles_eq_card] at hF'
    rw [DartMap.F, numCycles_eq_card] at hF'
    change Fintype.card T'.Face + 2 = Fintype.card T.Face at hF'
    omega
  have hqF_bij : Function.Bijective (fun f : {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR} => qF f.1) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hqF_surj_restr, hF_card⟩
  have hqF_inj : ∀ f₁ f₂ : T.Face, f₁ ≠ T.face d → f₁ ≠ T.face dR →
      f₂ ≠ T.face d → f₂ ≠ T.face dR → qF f₁ = qF f₂ → f₁ = f₂ := fun f₁ f₂ h1a h1b h2a h2b heq =>
    congrArg Subtype.val (hqF_bij.1 (a₁ := ⟨f₁, h1a, h1b⟩) (a₂ := ⟨f₂, h2a, h2b⟩) heq)
  have hqF_ne_out : ∀ f : T.Face, f ≠ T.face d₀ → qF f ≠ T'.face d₀' := by
    intro f hf heq
    by_cases h1 : f = T.face d
    · rw [h1, hqF_FL] at heq
      have := T'.star_face_inj hT' d₀' (r := i) (s := 0) (by omega) (by omega) heq; omega
    · by_cases h2 : f = T.face dR
      · rw [h2, hqF_FR] at heq
        have := T'.star_face_inj hT' d₀' (r := i + m) (s := 0) (by omega) (by omega) heq; omega
      · exact hf (hqF_inj f (T.face d₀) h1 h2 hFL_ne_out.symm hFR_ne_out.symm (heq.trans hqF_out.symm))
  -- Incidence preservation:
  have hinc_pres : ∀ a : T.Vert, ∀ f : T.Face, T.incident a f → T'.incident (p a) (qF f) := by
    rintro a f ⟨x, rfl, rfl⟩
    by_cases hx : x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR
    · refine ⟨mkD' x hx, (hp_src (mkD' x hx)).symm, ?_⟩
      rw [hqF_face]; dsimp only [projD]; rw [dif_pos hx]
    · push Not at hx
      by_cases h1 : x = d
      · subst h1
        refine ⟨(T'.σ ^ i) d₀', ?_, hqF_FL.symm⟩
        rw [T'.src_σ_pow, ← hp_src d₀']; exact congrArg p hd_src.symm
      · by_cases h2 : x = T.α d
        · subst h2
          have hface : T.face (T.α d) = T.face dR := by rw [← hφ_αd, T.face_φ]
          refine ⟨(T'.σ ^ (i + m)) d₀', ?_, by rw [hface, hqF_FR]⟩
          rw [T'.src_σ_pow, ← hp_src d₀']
          exact (hp_eq v₀ u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · by_cases h3 : x = eL
          · subst h3
            have hface : T.face eL = T.face d := T.face_φ d
            refine ⟨(T'.σ ^ i) d₀', ?_, by rw [hface, hqF_FL]⟩
            rw [T'.src_σ_pow, ← hp_src d₀', heL_src]
            exact (hp_eq v₀ u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · by_cases h4 : x = T.α eL
            · subst h4
              refine ⟨αdL', ?_, ?_⟩
              · rw [← hp_src αdL']; exact congrArg p hαeL_src.symm
              · rw [hqF_face]; dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inr (Or.inr rfl))]
            · by_cases h5 : x = eR
              · subst h5
                have hface : T.face eR = T.face dR := T.face_φ dR
                refine ⟨T'.φ dR', ?_, ?_⟩
                · rw [T'.src_φ, ← hp_dst dR']; exact congrArg p heR_src.symm
                · rw [T'.face_φ, hface, hqF_face]
                  dsimp only [projD]; rw [dif_pos hdR_ok]
              · have h6 : x = T.α eR := hx h1 h2 h3 h4 h5
                subst h6
                refine ⟨dR', ?_, ?_⟩
                · rw [← hp_src dR', hds_src, hαeR_src]
                  exact (hp_eq v₀ u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                · rw [hqF_face]; dsimp only [projD]
                  rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
  -- Faces incident to u map into G'_r for i - 1 <= r <= i - 1 + m!
  have hinc_u : ∀ f : T.Face, T.incident u f →
      f ≠ T.face d₀ ∧ ∃ r, i - 1 ≤ r ∧ r ≤ i - 1 + m ∧ qF f = T'.face ((T'.σ ^ (r + 1)) d₀') := by
    intro f hfu
    obtain ⟨t, htlt, rfl⟩ := (T.star_v0_incident_iff (T.α d) f).mp hfu
    have ht_le : t ≤ m + 2 := by change t < T.vertDeg u at htlt; omega
    have hex_r : ∃ r, i - 1 ≤ r ∧ r ≤ i - 1 + m ∧
        qF (T.face (ys t)) = T'.face ((T'.σ ^ (r + 1)) d₀') := by
      by_cases ht0 : t = 0
      · subst ht0
        have hface : T.face (T.α d) = T.face dR := by rw [← hφ_αd, T.face_φ]
        exact ⟨i - 1 + m, by omega, le_rfl, by rw [hys_0, hface, hqF_FR, show i - 1 + m + 1 = i + m by omega]⟩
      · by_cases ht1 : t = 1
        · subst ht1
          have hface : T.face eL = T.face d := T.face_φ d
          exact ⟨i - 1, le_rfl, by omega, by rw [hys_1, hface, hqF_FL, show i - 1 + 1 = i by omega]⟩
        · by_cases htlast : t = m + 2
          · subst htlast
            refine ⟨i - 1 + m, by omega, le_rfl, ?_⟩
            rw [hys_last, hqF_face]
            have hp_αeR : projD (T.α eR) = dR' := by
              dsimp only [projD]; rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
            have hdR_eq : dR' = (T'.σ ^ (i + m)) d₀' := val3_inj (by
              rw [hstar'_pow (i + m) (by omega), if_neg (by omega), if_neg (by omega)]
              simp [dR', dR, mkD', val3, show i + m + 1 - m = i + 1 by omega])
            rw [hp_αeR, hdR_eq, show i - 1 + m + 1 = i + m by omega]
          · refine ⟨i + t - 3, by omega, by omega, ?_⟩
            rw [hqF_face]
            have heq : projD (ys t) = (T'.σ ^ (i + t - 2)) d₀' := val3_inj (by
              dsimp only [projD]; rw [dif_pos (hys_notR6 t (by omega) (by omega))]
              rw [hstar'_pow (i + t - 2) (by omega), if_neg (by omega), if_pos (by omega)]
              simp [mkD', val3, show i + t - 2 - i + 2 = t by omega])
            rw [heq, show i + t - 3 + 1 = i + t - 2 by omega]
    obtain ⟨r, hr1, hr2, hrq⟩ := hex_r
    refine ⟨?_, r, hr1, hr2, hrq⟩
    intro heq
    rw [heq, hqF_out] at hrq
    have := T'.star_face_inj hT' d₀' (r := 0) (s := r + 1) (by omega) (by omega) hrq
    omega
  -- Assemble the full result!
  refine ⟨i, m, D', inferInstance, T', d₀', hi1, hik, hT', hV', ?_,
    p, qF, ?_, ?_, hp_eq, ?_, ?_, hqF_out, hqF_ne_out, hqF_FL, hqF_FR,
    hqF_left, hqF_right, hqF_inj, ?_, hinc_pres, hinc_u⟩
  · omega
  · exact hp_src d₀'
  · rw [← hp_src d₀']; exact (hp_eq u v₀).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · intro r hr
    rw [← hp_dst ((T'.σ ^ r) d₀'), hstar'_pow r (by omega), if_pos hr]
  · intro r hr1 hr2
    rw [← hp_dst ((T'.σ ^ r) d₀'), hstar'_pow r (by omega), if_neg (by omega), if_neg (by omega)]
  · intro f' hf'
    obtain ⟨⟨f, hf1, hf2⟩, rfl⟩ := hqF_surj_restr f'
    exact ⟨f, fun h => hf' (h ▸ hqF_out), hf1, hf2, rfl⟩

end TriangulationContraction
end
end DartMap

-- ============================================================================
-- Section 6: Face-Region Partition Induction and Straight-Line Drawing
-- ============================================================================

namespace StraightLine
noncomputable section
open scoped Classical
open PermCycles DartMap

abbrev IntFace {D : Type} (T : DartMap D) (d₀ : D) : Type :=
  {f : T.Face // f ≠ T.face d₀}

def regSet {D : Type} [Fintype D] {T : DartMap D} {d₀ : D}
    (reg : T.Vert → IntFace T d₀ → Fin 3) (z : T.Vert) (c : Fin 3) : Finset (IntFace T d₀) :=
  Finset.univ.filter fun F => reg z F = c

lemma mem_regSet {D : Type} [Fintype D] {T : DartMap D} {d₀ : D}
    (reg : T.Vert → IntFace T d₀ → Fin 3) (z : T.Vert) (c : Fin 3) (F : IntFace T d₀) :
    F ∈ regSet reg z c ↔ reg z F = c := by
  simp [regSet]

-- Existence of the Schnyder face-region partition by induction on T.V!
set_option maxHeartbeats 800000 in
theorem exists_face_region {D : Type} [Fintype D] (T : DartMap D)
    (hT : T.IsTriangulation) (hV3 : 3 ≤ T.V) (d₀ : D) :
    ∃ reg : T.Vert → IntFace T d₀ → Fin 3,
      (∀ F : IntFace T d₀,
        reg (T.src d₀) F = 0 ∧
        reg (T.dst d₀) F = 1 ∧
        reg (T.dst ((T.σ ^ (T.vertDeg (T.src d₀) - 1)) d₀)) F = 2) ∧
      (∀ r, r ≤ T.vertDeg (T.src d₀) - 1 →
        ∀ j (hj : j < T.vertDeg (T.src d₀) - 1),
          let Gj : IntFace T d₀ := ⟨T.face ((T.σ ^ (j + 1)) d₀), fun heq => by
            have := T.star_face_inj hT d₀ (r := j + 1) (s := 0) (by omega) (by omega) heq; omega⟩
          (j < r → reg (T.dst ((T.σ ^ r) d₀)) Gj = 2) ∧
          (r ≤ j → reg (T.dst ((T.σ ^ r) d₀)) Gj = 1)) ∧
      (∀ z : T.Vert, z ≠ T.src d₀ →
        (∀ j (hj : j < T.vertDeg (T.src d₀) - 1),
          let Gj : IntFace T d₀ := ⟨T.face ((T.σ ^ (j + 1)) d₀), fun heq => by
            have := T.star_face_inj hT d₀ (r := j + 1) (s := 0) (by omega) (by omega) heq; omega⟩
          reg z Gj ≠ 0) ∧
        (∀ r s (hr : r < T.vertDeg (T.src d₀) - 1) (hs : s < T.vertDeg (T.src d₀) - 1),
          let Gr : IntFace T d₀ := ⟨T.face ((T.σ ^ (r + 1)) d₀), fun heq => by
            have := T.star_face_inj hT d₀ (r := r + 1) (s := 0) (by omega) (by omega) heq; omega⟩
          let Gs : IntFace T d₀ := ⟨T.face ((T.σ ^ (s + 1)) d₀), fun heq => by
            have := T.star_face_inj hT d₀ (r := s + 1) (s := 0) (by omega) (by omega) heq; omega⟩
          r ≤ s → reg z Gr = 1 → reg z Gs = 1)) ∧
      (∀ (F : IntFace T d₀) (a z : T.Vert),
        T.incident a F.1 → z ≠ a → regSet reg a (reg z F) ⊂ regSet reg z (reg z F)) := by
  generalize hn : T.V = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    let v₀ := T.src d₀
    let deg := T.vertDeg (T.src d₀)
    have hdeg2 : 2 ≤ deg := T.tri_vertDeg_ge_two hT (T.src d₀)
    let k := deg - 1
    let w : ℕ → T.Vert := fun r => T.dst ((T.σ ^ r) d₀)
    have hw_ne_v0 : ∀ r, w r ≠ v₀ := fun r h =>
      hT.2.1.1 ((T.σ ^ r) d₀) ((T.src_σ_pow r d₀).trans h.symm)
    have hG_ne : ∀ j, j < k → T.face ((T.σ ^ (j + 1)) d₀) ≠ T.face d₀ := fun j hj heq => by
      have := T.star_face_inj hT d₀ (r := j + 1) (s := 0) (by omega) (by omega) heq; omega
    let G : ∀ j, j < k → IntFace T d₀ := fun j hj => ⟨T.face ((T.σ ^ (j + 1)) d₀), hG_ne j hj⟩
    by_cases hV4 : 4 ≤ T.V
    · -- Inductive step: contract a contractible edge at v₀!
      obtain ⟨i, m, D', hF', T', d₀', hi1, hik, hT', hV', hk', p, qF,
        hp_v0, hp_u, hp_eq, hw'_left, hw'_right, hqF_out, hqF_ne_out,
        hqF_FL, hqF_FR, hqF_left, hqF_right, hqF_inj, hqF_surj, hinc_pres, hinc_u⟩ :=
        T.contractTriangulation hT hV4 d₀
      obtain ⟨reg', hI_out', hI_nbr', hI_star', hI_face'⟩ :=
        ih T'.V (by omega) T' hT' (by omega) d₀' rfl
      let v₀' := T'.src d₀'
      let deg' := T'.vertDeg (T'.src d₀')
      have hdeg'2 : 2 ≤ deg' := T'.tri_vertDeg_ge_two hT' (T'.src d₀')
      let k' := deg' - 1
      have hk'_eq : k' = k - 1 + m := hk'
      let w' : ℕ → T'.Vert := fun r => T'.dst ((T'.σ ^ r) d₀')
      have hG'_ne : ∀ j, j < k' → T'.face ((T'.σ ^ (j + 1)) d₀') ≠ T'.face d₀' := fun j hj heq => by
        have := T'.star_face_inj hT' d₀' (r := j + 1) (s := 0) (by omega) (by omega) heq; omega
      let G' : ∀ j, j < k' → IntFace T' d₀' := fun j hj => ⟨T'.face ((T'.σ ^ (j + 1)) d₀'), hG'_ne j hj⟩
      let qFi : IntFace T d₀ → IntFace T' d₀' := fun F => ⟨qF F.1, hqF_ne_out F.1 F.2⟩
      let u := w i
      let FL : IntFace T d₀ := G (i - 1) (by omega)
      let FR : IntFace T d₀ := G i (by omega)
      have hFL_val : FL.1 = T.face ((T.σ ^ i) d₀) := by
        change T.face ((T.σ ^ (i - 1 + 1)) d₀) = _; rw [show i - 1 + 1 = i by omega]
      have hFR_val : FR.1 = T.face ((T.σ ^ (i + 1)) d₀) := rfl
      have hFL_ne_FR : FL ≠ FR := fun h => by
        have h1 : T.face ((T.σ ^ i) d₀) = T.face ((T.σ ^ (i + 1)) d₀) :=
          hFL_val.symm.trans ((congrArg Subtype.val h).trans hFR_val)
        have := T.star_face_inj hT d₀ (r := i) (s := i + 1) (by omega) (by omega) h1; omega
      have hqFi_FL : qFi FL = G' (i - 1) (by omega) := Subtype.ext (by
        change qF FL.1 = T'.face ((T'.σ ^ (i - 1 + 1)) d₀')
        rw [hFL_val, hqF_FL, show i - 1 + 1 = i by omega])
      have hqFi_FR : qFi FR = G' (i - 1 + m) (by omega) := Subtype.ext (by
        change qF FR.1 = T'.face ((T'.σ ^ (i - 1 + m + 1)) d₀')
        rw [hFR_val, hqF_FR, show i - 1 + m + 1 = i + m by omega])
      have hqFi_G : ∀ j (hj : j < k),
          qFi (G j hj) = if hlt : j ≤ i - 1 then G' j (by omega) else G' (j - 1 + m) (by omega) := by
        intro j hj
        by_cases h1 : j < i - 1
        · rw [dif_pos (by omega)]; exact Subtype.ext (hqF_left j h1)
        · by_cases h2 : j = i - 1
          · rw [dif_pos (by omega)]
            apply Subtype.ext
            change qF (T.face ((T.σ ^ (j + 1)) d₀)) = T'.face ((T'.σ ^ (j + 1)) d₀')
            rw [show j + 1 = i by omega, hqF_FL]
          · by_cases h3 : j = i
            · rw [dif_neg (by omega)]
              apply Subtype.ext
              change qF (T.face ((T.σ ^ (j + 1)) d₀)) = T'.face ((T'.σ ^ (j - 1 + m + 1)) d₀')
              rw [h3, hqF_FR, show i - 1 + m + 1 = i + m by omega]
            · rw [dif_neg (by omega)]
              apply Subtype.ext
              change qF (T.face ((T.σ ^ (j + 1)) d₀)) = T'.face ((T'.σ ^ (j - 1 + m + 1)) d₀')
              rw [hqF_right j (by omega) hj, show j - 1 + m + 1 = j + m by omega]
      let wL' := w' (i - 1)
      let wR' := w' (i + m)
      have hwL'_eq : wL' = p (w (i - 1)) := hw'_left (i - 1) le_rfl
      have hwR'_eq : wR' = p (w (i + 1)) := by
        have h := hw'_right (i + m) le_rfl (by omega)
        simpa [wR', w', w, show i + m + 1 - m = i + 1 by omega] using h
      have hp_inj_ne : ∀ a b : T.Vert, a ≠ u → b ≠ u → p a = p b → a = b := by
        intro a b ha hb h
        rcases (hp_eq a b).mp h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h1
        · exact (hb h2).elim
        · exact (ha h1).elim
      have hwL_ne_u : w (i - 1) ≠ u := fun h => by
        have := T.star_w_inj hT d₀ (r := i - 1) (s := i) (by omega) (by omega) h; omega
      have hwR_ne_u : w (i + 1) ≠ u := fun h => by
        have := T.star_w_inj hT d₀ (r := i + 1) (s := i) (by omega) (by omega) h; omega
      have hwL'_ne_wR' : wL' ≠ wR' := fun h => by
        have := T'.star_w_inj hT' d₀' (r := i - 1) (s := i + m) (by omega) (by omega) h; omega
      -- Key disjointness: reg' wR' F' = 1 and reg' wL' F' = 2 cannot both hold!
      have hdisj : ∀ F' : IntFace T' d₀', ¬ (reg' wR' F' = 1 ∧ reg' wL' F' = 2) := by
        intro F' ⟨h1, h2⟩
        by_cases hi1' : i - 1 = 0
        · have hw0 : wL' = T'.dst d₀' := by simp [wL', w', hi1']
          rw [hw0, (hI_out' F').2.1] at h2; cases h2
        · have hinc : T'.incident wL' (G' (i - 2) (by omega)).1 :=
            (T'.star_face_incident_iff hT' d₀' (i - 2) wL').mpr
              (Or.inr (Or.inr (by simp [wL', w', show i - 2 + 1 = i - 1 by omega])))
          have hregR : reg' wR' (G' (i - 2) (by omega)) = 2 :=
            (hI_nbr' (i + m) (by omega) (i - 2) (by omega)).1 (by omega)
          have hsub := hI_face' (G' (i - 2) (by omega)) wL' wR' hinc hwL'_ne_wR'.symm
          rw [hregR] at hsub
          have hmem : F' ∈ regSet reg' wR' 2 := hsub.1 ((mem_regSet reg' wL' 2 F').mpr h2)
          rw [mem_regSet] at hmem
          rw [hmem] at h1; cases h1
      -- Define reg on T!
      let reg : T.Vert → IntFace T d₀ → Fin 3 := fun z F =>
        if z = u then
          if F = FL then 2
          else if F = FR then 1
          else if reg' wR' (qFi F) = 1 then 1
          else if reg' wL' (qFi F) = 2 then 2
          else 0
        else reg' (p z) (qFi F)
      have hreg_ne : ∀ z : T.Vert, z ≠ u → ∀ F : IntFace T d₀, reg z F = reg' (p z) (qFi F) :=
        fun z hz F => by simp [reg, hz]
      have hreg_u_FL : reg u FL = 2 := by simp [reg]
      have hreg_u_FR : reg u FR = 1 := by simp [reg, hFL_ne_FR.symm]
      have hreg_u_other : ∀ F : IntFace T d₀, F ≠ FL → F ≠ FR →
          reg u F = if reg' wR' (qFi F) = 1 then 1 else if reg' wL' (qFi F) = 2 then 2 else 0 :=
        fun F h1 h2 => by simp [reg, h1, h2]
      -- Helper: lifting strict witness F' to F ∉ {FL, FR} with qFi F = F'!
      have hlift_face : ∀ F' : IntFace T' d₀',
          ∃ F : IntFace T d₀, F ≠ FL ∧ F ≠ FR ∧ qFi F = F' := by
        intro F'
        obtain ⟨f, hfo, hfL, hfR, hfq⟩ := hqF_surj F'.1 F'.2
        exact ⟨⟨f, hfo⟩, fun h => hfL ((congrArg Subtype.val h).trans hFL_val),
          fun h => hfR ((congrArg Subtype.val h).trans hFR_val), Subtype.ext hfq⟩
      -- Helper: lifting strict region inclusion for old vertices a, b ≠ u!
      have hlift_ssub : ∀ a b : T.Vert, a ≠ u → b ≠ u → ∀ c : Fin 3,
          regSet reg' (p a) c ⊂ regSet reg' (p b) c → regSet reg a c ⊂ regSet reg b c := by
        intro a b ha hb c hsub
        rw [Finset.ssubset_iff_of_subset]
        · obtain ⟨F', hF'b, hF'a⟩ := Finset.exists_of_ssubset hsub
          obtain ⟨F, _, _, hFq⟩ := hlift_face F'
          refine ⟨F, ?_, ?_⟩
          · rw [mem_regSet, hreg_ne b hb, hFq]; exact (mem_regSet _ _ _ _).mp hF'b
          · rw [mem_regSet, hreg_ne a ha, hFq]; exact mt (mem_regSet _ _ _ _).mpr hF'a
        · intro F hF
          rw [mem_regSet, hreg_ne b hb]
          rw [mem_regSet, hreg_ne a ha] at hF
          exact (mem_regSet _ _ _ _).mp (hsub.1 ((mem_regSet _ _ _ _).mpr hF))
      -- Helper (U1): regSet reg (w (i+1)) 1 ⊂ regSet reg u 1
      have hU1 : regSet reg (w (i + 1)) 1 ⊂ regSet reg u 1 := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨FR, (mem_regSet _ _ _ _).mpr hreg_u_FR, ?_⟩
          rw [mem_regSet, hreg_ne _ hwR_ne_u, ← hwR'_eq, hqFi_FR]
          have h2 := (hI_nbr' (i + m) (by omega) (i - 1 + m) (by omega)).1 (by omega)
          rw [h2]; decide
        · intro F hF
          rw [mem_regSet, hreg_ne _ hwR_ne_u, ← hwR'_eq] at hF
          rw [mem_regSet]
          have hneL : F ≠ FL := by
            rintro rfl; rw [hqFi_FL] at hF
            have h2 := (hI_nbr' (i + m) (by omega) (i - 1) (by omega)).1 (by omega)
            rw [h2] at hF; cases hF
          have hneR : F ≠ FR := by
            rintro rfl; rw [hqFi_FR] at hF
            have h2 := (hI_nbr' (i + m) (by omega) (i - 1 + m) (by omega)).1 (by omega)
            rw [h2] at hF; cases hF
          rw [hreg_u_other F hneL hneR, if_pos hF]
      -- Helper (U2): regSet reg (w (i-1)) 2 ⊂ regSet reg u 2
      have hU2 : regSet reg (w (i - 1)) 2 ⊂ regSet reg u 2 := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨FL, (mem_regSet _ _ _ _).mpr hreg_u_FL, ?_⟩
          rw [mem_regSet, hreg_ne _ hwL_ne_u, ← hwL'_eq, hqFi_FL]
          have h1 := (hI_nbr' (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
          rw [h1]; decide
        · intro F hF
          rw [mem_regSet, hreg_ne _ hwL_ne_u, ← hwL'_eq] at hF
          rw [mem_regSet]
          have hneL : F ≠ FL := by
            rintro rfl; rw [hqFi_FL] at hF
            have h1 := (hI_nbr' (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
            rw [h1] at hF; cases hF
          have hneR : F ≠ FR := by
            rintro rfl; rw [hqFi_FR] at hF
            have h1 := (hI_nbr' (i - 1) (by omega) (i - 1 + m) (by omega)).2 (by omega)
            rw [h1] at hF; cases hF
          have hne1 : reg' wR' (qFi F) ≠ 1 := fun h1 => hdisj (qFi F) ⟨h1, hF⟩
          rw [hreg_u_other F hneL hneR, if_neg hne1, if_pos hF]
      -- Verify Invariant 1: I_out
      have hI_out : ∀ F : IntFace T d₀,
          reg v₀ F = 0 ∧ reg (w 0) F = 1 ∧ reg (w k) F = 2 := by
        intro F
        have hv0_ne_u : v₀ ≠ u := (hw_ne_v0 i).symm
        have hv1_ne_u : w 0 ≠ u := fun h => by
          have := T.star_w_inj hT d₀ (r := 0) (s := i) (by omega) (by omega) h; omega
        have hv2_ne_u : w k ≠ u := fun h => by
          have := T.star_w_inj hT d₀ (r := k) (s := i) (by omega) (by omega) h; omega
        have hp_v1 : p (w 0) = T'.dst d₀' := (hw'_left 0 (by omega)).symm
        have hp_v2 : p (w k) = w' k' := by
          have h := hw'_right k' (by omega) (by omega)
          simpa [w', w, show k' + 1 - m = k by omega] using h.symm
        rw [hreg_ne _ hv0_ne_u, hreg_ne _ hv1_ne_u, hreg_ne _ hv2_ne_u, hp_v0, hp_v1, hp_v2]
        exact hI_out' (qFi F)
      -- Verify Invariant 2: I_nbr
      have hI_nbr : ∀ r, r ≤ k → ∀ j (hj : j < k),
          (j < r → reg (w r) (G j hj) = 2) ∧ (r ≤ j → reg (w r) (G j hj) = 1) := by
        intro r hrk j hjk
        by_cases hri : r = i
        · rw [hri]
          constructor
          · intro hjr
            by_cases hjL : j = i - 1
            · subst hjL; exact hreg_u_FL
            · have hneL : G j hjk ≠ FL := fun h => hjL (by
                have h1 := congrArg Subtype.val h
                have := T.star_face_inj hT d₀ (r := j + 1) (s := i - 1 + 1) (by omega) (by omega) h1
                omega)
              have hneR : G j hjk ≠ FR := fun h => by
                have h1 := congrArg Subtype.val h
                have := T.star_face_inj hT d₀ (r := j + 1) (s := i + 1) (by omega) (by omega) h1
                omega
              rw [hreg_u_other _ hneL hneR, hqFi_G j hjk, dif_pos (by omega)]
              have hR2 : reg' wR' (G' j (by omega)) = 2 :=
                (hI_nbr' (i + m) (by omega) j (by omega)).1 (by omega)
              have hL2 : reg' wL' (G' j (by omega)) = 2 :=
                (hI_nbr' (i - 1) (by omega) j (by omega)).1 (by omega)
              rw [hR2, if_neg (by decide), if_pos hL2]
          · intro hrj
            by_cases hjR : j = i
            · subst hjR; exact hreg_u_FR
            · have hneL : G j hjk ≠ FL := fun h => by
                have h1 := congrArg Subtype.val h
                have := T.star_face_inj hT d₀ (r := j + 1) (s := i - 1 + 1) (by omega) (by omega) h1
                omega
              have hneR : G j hjk ≠ FR := fun h => hjR (by
                have h1 := congrArg Subtype.val h
                have := T.star_face_inj hT d₀ (r := j + 1) (s := i + 1) (by omega) (by omega) h1
                omega)
              rw [hreg_u_other _ hneL hneR, hqFi_G j hjk, dif_neg (by omega)]
              have hR1 : reg' wR' (G' (j - 1 + m) (by omega)) = 1 :=
                (hI_nbr' (i + m) (by omega) (j - 1 + m) (by omega)).2 (by omega)
              rw [if_pos hR1]
        · have hwr_ne : w r ≠ u := fun h => hri (T.star_w_inj hT d₀ (by omega) (by omega) h)
          rw [hreg_ne _ hwr_ne, hqFi_G j hjk]
          by_cases hlt : r < i
          · have hpr : p (w r) = w' r := (hw'_left r (by omega)).symm
            rw [hpr]
            split_ifs with hj1
            · exact hI_nbr' r (by omega) j (by omega)
            · constructor
              · intro hjr; omega
              · intro _; exact (hI_nbr' r (by omega) (j - 1 + m) (by omega)).2 (by omega)
          · have hpr : p (w r) = w' (r - 1 + m) := by
              have h := hw'_right (r - 1 + m) (by omega) (by omega)
              simpa [w', w, show r - 1 + m + 1 - m = r by omega] using h.symm
            rw [hpr]
            split_ifs with hj1
            · constructor
              · intro _; exact (hI_nbr' (r - 1 + m) (by omega) j (by omega)).1 (by omega)
              · intro hrj; omega
            · constructor
              · intro hjr; exact (hI_nbr' (r - 1 + m) (by omega) (j - 1 + m) (by omega)).1 (by omega)
              · intro hrj; exact (hI_nbr' (r - 1 + m) (by omega) (j - 1 + m) (by omega)).2 (by omega)
      -- Verify Invariant 3: I_star
      have hI_star : ∀ z : T.Vert, z ≠ v₀ →
          (∀ j (hj : j < k), reg z (G j hj) ≠ 0) ∧
          (∀ r s (hr : r < k) (hs : s < k), r ≤ s → reg z (G r hr) = 1 → reg z (G s hs) = 1) := by
        intro z hzv0
        by_cases hzu : z = u
        · subst hzu
          constructor
          · intro j hj
            by_cases hji : j < i
            · rw [(hI_nbr i (by omega) j hj).1 hji]; decide
            · rw [(hI_nbr i (by omega) j hj).2 (by omega)]; decide
          · intro r s hr hs hrs h1
            have hri : i ≤ r := by
              by_contra hlt
              rw [(hI_nbr i (by omega) r hr).1 (by omega)] at h1; cases h1
            exact (hI_nbr i (by omega) s hs).2 (by omega)
        · have hpz_ne : p z ≠ v₀' := fun h => hzv0 (hp_inj_ne z v₀ hzu (hw_ne_v0 i).symm (h.trans hp_v0.symm))
          constructor
          · intro j hj
            rw [hreg_ne z hzu, hqFi_G j hj]
            split_ifs with hj1
            · exact (hI_star' (p z) hpz_ne).1 j (by omega)
            · exact (hI_star' (p z) hpz_ne).1 (j - 1 + m) (by omega)
          · intro r s hr hs hrs h1
            rw [hreg_ne z hzu, hqFi_G s hs]
            rw [hreg_ne z hzu, hqFi_G r hr] at h1
            by_cases hrc : r ≤ i - 1
            · rw [dif_pos hrc] at h1
              by_cases hsc : s ≤ i - 1
              · rw [dif_pos hsc]
                exact (hI_star' (p z) hpz_ne).2 r s (by omega) (by omega) hrs h1
              · rw [dif_neg hsc]
                exact (hI_star' (p z) hpz_ne).2 r (s - 1 + m) (by omega) (by omega) (by omega) h1
            · rw [dif_neg hrc] at h1
              rw [dif_neg (by omega)]
              exact (hI_star' (p z) hpz_ne).2 (r - 1 + m) (s - 1 + m) (by omega) (by omega) (by omega) h1
      -- Verify Invariant 4: I_face!
      have hI_face : ∀ (F : IntFace T d₀) (a z : T.Vert),
          T.incident a F.1 → z ≠ a → regSet reg a (reg z F) ⊂ regSet reg z (reg z F) := by
        intro F a z hinc hza
        by_cases ha_u : a = u
        · -- Case 2: a = u, z ≠ u
          subst ha_u
          have hzu : z ≠ u := hza
          by_cases hzv0 : z = v₀
          · subst hzv0
            rw [(hI_out F).1]
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨FL, (mem_regSet _ _ _ _).mpr (hI_out FL).1, ?_⟩
              rw [mem_regSet, hreg_u_FL]; decide
            · intro K _; exact (mem_regSet _ _ _ _).mpr (hI_out K).1
          · have hpz_ne : p z ≠ v₀' := fun h => hzv0 (hp_inj_ne z v₀ hzu (hw_ne_v0 i).symm (h.trans hp_v0.symm))
            obtain ⟨_, r, hr1, hr2, hrq⟩ := hinc_u F.1 hinc
            have hqFi_r : qFi F = G' r (by omega) := Subtype.ext hrq
            have hreg_z : reg z F = reg' (p z) (G' r (by omega)) := by rw [hreg_ne z hzu, hqFi_r]
            have hne0 : reg z F ≠ 0 := by
              rw [hreg_z]; exact (hI_star' (p z) hpz_ne).1 r (by omega)
            have h12 : reg z F = 1 ∨ reg z F = 2 := by
              generalize hc : reg z F = c at hne0 ⊢
              fin_cases c
              · exact (hne0 rfl).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases h12 with hc1 | hc2
            · -- c = 1: monotonicity gives reg' (p z) G'(i - 1 + m) = 1 -> R' wR' 1 ⊂ R' (p z) 1 -> R u 1 ⊂ R z 1!
              rw [hc1]
              have hreg_R : reg' (p z) (G' (i - 1 + m) (by omega)) = 1 :=
                (hI_star' (p z) hpz_ne).2 r (i - 1 + m) (by omega) (by omega) hr2 (hreg_z.symm.trans hc1)
              have hinc_wR' : T'.incident wR' (G' (i - 1 + m) (by omega)).1 :=
                (T'.star_face_incident_iff hT' d₀' (i - 1 + m) wR').mpr
                  (Or.inr (Or.inr (by simp [wR', w', show i - 1 + m + 1 = i + m by omega])))
              have hpz_ne_wR' : p z ≠ wR' := by
                intro h; rw [h] at hreg_R
                have h2 := (hI_nbr' (i + m) (by omega) (i - 1 + m) (by omega)).1 (by omega)
                rw [h2] at hreg_R; cases hreg_R
              have hsub' := hI_face' (G' (i - 1 + m) (by omega)) wR' (p z) hinc_wR' hpz_ne_wR'
              rw [hreg_R] at hsub'
              rw [Finset.ssubset_iff_of_subset]
              · obtain ⟨K', hK'z, hK'R⟩ := Finset.exists_of_ssubset hsub'
                obtain ⟨K, hKneL, hKneR, hKq⟩ := hlift_face K'
                refine ⟨K, ?_, ?_⟩
                · rw [mem_regSet, hreg_ne z hzu, hKq]; exact (mem_regSet _ _ _ _).mp hK'z
                · rw [mem_regSet, hreg_u_other K hKneL hKneR]
                  have hne1 : reg' wR' (qFi K) ≠ 1 := by
                    rw [hKq]; exact mt (mem_regSet _ _ _ _).mpr hK'R
                  rw [if_neg hne1]
                  split_ifs <;> decide
              · intro K hK
                rw [mem_regSet] at hK ⊢
                rw [hreg_ne z hzu]
                by_cases hKL : K = FL
                · subst hKL; rw [hreg_u_FL] at hK; cases hK
                · by_cases hKR : K = FR
                  · subst hKR; rw [hqFi_FR]; exact hreg_R
                  · rw [hreg_u_other K hKL hKR] at hK
                    have hR1 : reg' wR' (qFi K) = 1 := by
                      by_contra hne1
                      rw [if_neg hne1] at hK
                      split_ifs at hK <;> cases hK
                    exact (mem_regSet _ _ _ _).mp (hsub'.1 ((mem_regSet _ _ _ _).mpr hR1))
            · -- c = 2: monotonicity gives reg' (p z) G'(i - 1) = 2 -> R' wL' 2 ⊂ R' (p z) 2 -> R u 2 ⊂ R z 2!
              rw [hc2]
              have hreg_L : reg' (p z) (G' (i - 1) (by omega)) = 2 := by
                have hne0' : reg' (p z) (G' (i - 1) (by omega)) ≠ 0 :=
                  (hI_star' (p z) hpz_ne).1 (i - 1) (by omega)
                have hne1' : reg' (p z) (G' (i - 1) (by omega)) ≠ 1 := fun h1 => by
                  have := (hI_star' (p z) hpz_ne).2 (i - 1) r (by omega) (by omega) hr1 h1
                  rw [← hreg_z, hc2] at this; cases this
                have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
                exact hfin _ hne0' hne1'
              have hinc_wL' : T'.incident wL' (G' (i - 1) (by omega)).1 :=
                (T'.star_face_incident_iff hT' d₀' (i - 1) wL').mpr (Or.inr (Or.inl rfl))
              have hpz_ne_wL' : p z ≠ wL' := by
                intro h; rw [h] at hreg_L
                have h1 := (hI_nbr' (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
                rw [h1] at hreg_L; cases hreg_L
              have hsub' := hI_face' (G' (i - 1) (by omega)) wL' (p z) hinc_wL' hpz_ne_wL'
              rw [hreg_L] at hsub'
              rw [Finset.ssubset_iff_of_subset]
              · obtain ⟨K', hK'z, hK'L⟩ := Finset.exists_of_ssubset hsub'
                obtain ⟨K, hKneL, hKneR, hKq⟩ := hlift_face K'
                refine ⟨K, ?_, ?_⟩
                · rw [mem_regSet, hreg_ne z hzu, hKq]; exact (mem_regSet _ _ _ _).mp hK'z
                · rw [mem_regSet, hreg_u_other K hKneL hKneR]
                  have hne2 : reg' wL' (qFi K) ≠ 2 := by
                    rw [hKq]; exact mt (mem_regSet _ _ _ _).mpr hK'L
                  rw [if_neg hne2]
                  split_ifs <;> decide
              · intro K hK
                rw [mem_regSet] at hK ⊢
                rw [hreg_ne z hzu]
                by_cases hKL : K = FL
                · subst hKL; rw [hqFi_FL]; exact hreg_L
                · by_cases hKR : K = FR
                  · subst hKR; rw [hreg_u_FR] at hK; cases hK
                  · rw [hreg_u_other K hKL hKR] at hK
                    have hL2 : reg' wL' (qFi K) = 2 := by
                      by_cases h1 : reg' wR' (qFi K) = 1
                      · rw [if_pos h1] at hK; cases hK
                      · rw [if_neg h1] at hK
                        by_cases h2 : reg' wL' (qFi K) = 2
                        · exact h2
                        · rw [if_neg h2] at hK; cases hK
                    exact (mem_regSet _ _ _ _).mp (hsub'.1 ((mem_regSet _ _ _ _).mpr hL2))
        · by_cases hz_u : z = u
          · -- Case 3: z = u, a ≠ u!
            subst hz_u
            have hau : a ≠ u := Ne.symm hza
            have hinc' : T'.incident (p a) (qFi F).1 := hinc_pres a F.1 hinc
            by_cases hFL : F = FL
            · subst hFL
              rw [hreg_u_FL]
              have ha_case : a = v₀ ∨ a = w (i - 1) := by
                have h1 := (T.star_face_incident_iff hT d₀ (i - 1) a).mp hinc
                rcases h1 with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exfalso; apply hau; simpa [u, w, show i - 1 + 1 = i by omega] using h
              rcases ha_case with rfl | rfl
              · rw [Finset.ssubset_iff_of_subset]
                · exact ⟨FL, (mem_regSet _ _ _ _).mpr hreg_u_FL, by rw [mem_regSet, (hI_out FL).1]; decide⟩
                · intro K hK; rw [mem_regSet, (hI_out K).1] at hK; cases hK
              · exact hU2
            · by_cases hFR : F = FR
              · subst hFR
                rw [hreg_u_FR]
                have ha_case : a = v₀ ∨ a = w (i + 1) := by
                  have h1 := (T.star_face_incident_iff hT d₀ i a).mp hinc
                  rcases h1 with h | h | h
                  · exact Or.inl h
                  · exact (hau h).elim
                  · exact Or.inr h
                rcases ha_case with rfl | rfl
                · rw [Finset.ssubset_iff_of_subset]
                  · exact ⟨FR, (mem_regSet _ _ _ _).mpr hreg_u_FR, by rw [mem_regSet, (hI_out FR).1]; decide⟩
                  · intro K hK; rw [mem_regSet, (hI_out K).1] at hK; cases hK
                · exact hU1
              · rw [hreg_u_other F hFL hFR]
                by_cases hR1 : reg' wR' (qFi F) = 1
                · -- Subcase 3a: c = 1
                  rw [if_pos hR1]
                  by_cases hpa : p a = wR'
                  · have ha_eq : a = w (i + 1) := hp_inj_ne a (w (i + 1)) hau hwR_ne_u (hpa.trans hwR'_eq)
                    rw [ha_eq]; exact hU1
                  · have hsub' := hI_face' (qFi F) (p a) wR' hinc' (Ne.symm hpa)
                    rw [hR1] at hsub'
                    have hsub1 : regSet reg a 1 ⊂ regSet reg (w (i + 1)) 1 :=
                      hlift_ssub a (w (i + 1)) hau hwR_ne_u 1 (by rw [← hwR'_eq]; exact hsub')
                    exact hsub1.trans hU1
                · rw [if_neg hR1]
                  by_cases hL2 : reg' wL' (qFi F) = 2
                  · -- Subcase 3b: c = 2
                    rw [if_pos hL2]
                    by_cases hpa : p a = wL'
                    · have ha_eq : a = w (i - 1) := hp_inj_ne a (w (i - 1)) hau hwL_ne_u (hpa.trans hwL'_eq)
                      rw [ha_eq]; exact hU2
                    · have hsub' := hI_face' (qFi F) (p a) wL' hinc' (Ne.symm hpa)
                      rw [hL2] at hsub'
                      have hsub2 : regSet reg a 2 ⊂ regSet reg (w (i - 1)) 2 :=
                        hlift_ssub a (w (i - 1)) hau hwL_ne_u 2 (by rw [← hwL'_eq]; exact hsub')
                      exact hsub2.trans hU2
                  · -- Subcase 3c: c = 0!
                    rw [if_neg hL2]
                    -- First show a ≠ v₀ (since F ∉ {FL, FR} and qFi F ≠ G'_r for r < i-1 or r >= i+m).
                    have ha_ne_v0 : a ≠ v₀ := by
                      rintro rfl
                      obtain ⟨r, hrdeg, hfr⟩ := (T.star_v0_incident_iff d₀ F.1).mp hinc
                      have hr0 : r ≠ 0 := fun h => F.2 (hfr.trans (by simp [h]))
                      have hri : r ≠ i := fun h => hFL (Subtype.ext (hfr.trans (by rw [h, hFL_val])))
                      have hri1 : r ≠ i + 1 := fun h => hFR (Subtype.ext (hfr.trans (by rw [h, hFR_val])))
                      have hFq : F = G (r - 1) (by omega) := Subtype.ext (by
                        rw [hfr]; change _ = T.face ((T.σ ^ (r - 1 + 1)) d₀); rw [show r - 1 + 1 = r by omega])
                      rw [hFq, hqFi_G (r - 1) (by omega)] at hR1 hL2
                      by_cases hlt : r - 1 ≤ i - 1
                      · rw [dif_pos hlt] at hL2
                        exact hL2 ((hI_nbr' (i - 1) (by omega) (r - 1) (by omega)).1 (by omega))
                      · rw [dif_neg hlt] at hR1
                        exact hR1 ((hI_nbr' (i + m) (by omega) (r - 1 - 1 + m) (by omega)).2 (by omega))
                    have hpa_ne_v0' : p a ≠ v₀' :=
                      fun h => ha_ne_v0 (hp_inj_ne a v₀ hau (hw_ne_v0 i).symm (h.trans hp_v0.symm))
                    -- Show R' (p a) 0 is disjoint from R' wR' 1 and from R' wL' 2!
                    have hdisj_R : ∀ K' : IntFace T' d₀', reg' (p a) K' = 0 → reg' wR' K' ≠ 1 := by
                      intro K' hK'0
                      by_cases hpa : p a = wR'
                      · rw [← hpa, hK'0]; decide
                      · have hsub' := hI_face' (qFi F) (p a) wR' hinc' (Ne.symm hpa)
                        generalize hc1 : reg' wR' (qFi F) = c1 at hR1 hsub'
                        fin_cases c1
                        · -- c1 = 0: R' (p a) 0 ⊂ R' wR' 0!
                          have hmem : K' ∈ regSet reg' wR' 0 := hsub'.1 ((mem_regSet _ _ _ _).mpr hK'0)
                          rw [(mem_regSet _ _ _ _).mp hmem]; decide
                        · exact (hR1 rfl).elim
                        · -- c1 = 2: R' (p a) 2 ⊂ R' wR' 2!
                          by_cases htop : i + m = k'
                          · have hw2 : wR' = w' k' := by simp [wR', htop]
                            rw [hw2, (hI_out' K').2.2]; decide
                          · have hpa_R1 : reg' (p a) (G' (i - 1 + m) (by omega)) = 1 := by
                              have hne0 : reg' (p a) (G' (i - 1 + m) (by omega)) ≠ 0 :=
                                (hI_star' (p a) hpa_ne_v0').1 (i - 1 + m) (by omega)
                              have hne2 : reg' (p a) (G' (i - 1 + m) (by omega)) ≠ 2 := fun h2 => by
                                have hinc_wR' : T'.incident wR' (G' (i - 1 + m) (by omega)).1 :=
                                  (T'.star_face_incident_iff hT' d₀' (i - 1 + m) wR').mpr
                                    (Or.inr (Or.inr (by simp [wR', w', show i - 1 + m + 1 = i + m by omega])))
                                have hrev := hI_face' (G' (i - 1 + m) (by omega)) wR' (p a) hinc_wR' hpa
                                rw [h2] at hrev
                                exact (hsub'.trans hrev).ne rfl
                              have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 2 → c = 1 := by decide
                              exact hfin _ hne0 hne2
                            have hpa_next : reg' (p a) (G' (i + m) (by omega)) = 1 :=
                              (hI_star' (p a) hpa_ne_v0').2 (i - 1 + m) (i + m) (by omega) (by omega) (by omega) hpa_R1
                            have hinc_wR'2 : T'.incident wR' (G' (i + m) (by omega)).1 :=
                              (T'.star_face_incident_iff hT' d₀' (i + m) wR').mpr (Or.inr (Or.inl rfl))
                            have hsub2 := hI_face' (G' (i + m) (by omega)) wR' (p a) hinc_wR'2 hpa
                            rw [hpa_next] at hsub2
                            intro h1
                            have hmem : K' ∈ regSet reg' (p a) 1 := hsub2.1 ((mem_regSet _ _ _ _).mpr h1)
                            rw [(mem_regSet _ _ _ _).mp hmem] at hK'0; cases hK'0
                    have hdisj_L : ∀ K' : IntFace T' d₀', reg' (p a) K' = 0 → reg' wL' K' ≠ 2 := by
                      intro K' hK'0
                      by_cases hpa : p a = wL'
                      · rw [← hpa, hK'0]; decide
                      · have hsub' := hI_face' (qFi F) (p a) wL' hinc' (Ne.symm hpa)
                        generalize hc2 : reg' wL' (qFi F) = c2 at hL2 hsub'
                        fin_cases c2
                        · have hmem : K' ∈ regSet reg' wL' 0 := hsub'.1 ((mem_regSet _ _ _ _).mpr hK'0)
                          rw [(mem_regSet _ _ _ _).mp hmem]; decide
                        · -- c2 = 1: R' (p a) 1 ⊂ R' wL' 1!
                          by_cases hbot : i - 1 = 0
                          · have hw1 : wL' = T'.dst d₀' := by simp [wL', w', hbot]
                            rw [hw1, (hI_out' K').2.1]; decide
                          · have hpa_L2 : reg' (p a) (G' (i - 1) (by omega)) = 2 := by
                              have hne0 : reg' (p a) (G' (i - 1) (by omega)) ≠ 0 :=
                                (hI_star' (p a) hpa_ne_v0').1 (i - 1) (by omega)
                              have hne1 : reg' (p a) (G' (i - 1) (by omega)) ≠ 1 := fun h1 => by
                                have hinc_wL' : T'.incident wL' (G' (i - 1) (by omega)).1 :=
                                  (T'.star_face_incident_iff hT' d₀' (i - 1) wL').mpr (Or.inr (Or.inl rfl))
                                have hrev := hI_face' (G' (i - 1) (by omega)) wL' (p a) hinc_wL' hpa
                                rw [h1] at hrev
                                exact (hsub'.trans hrev).ne rfl
                              have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
                              exact hfin _ hne0 hne1
                            have hpa_prev : reg' (p a) (G' (i - 2) (by omega)) = 2 := by
                              have hne0 : reg' (p a) (G' (i - 2) (by omega)) ≠ 0 :=
                                (hI_star' (p a) hpa_ne_v0').1 (i - 2) (by omega)
                              have hne1 : reg' (p a) (G' (i - 2) (by omega)) ≠ 1 := fun h1 => by
                                have := (hI_star' (p a) hpa_ne_v0').2 (i - 2) (i - 1) (by omega) (by omega) (by omega) h1
                                rw [hpa_L2] at this; cases this
                              have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
                              exact hfin _ hne0 hne1
                            have hinc_wL'2 : T'.incident wL' (G' (i - 2) (by omega)).1 :=
                              (T'.star_face_incident_iff hT' d₀' (i - 2) wL').mpr
                                (Or.inr (Or.inr (by simp [wL', w', show i - 2 + 1 = i - 1 by omega])))
                            have hsub2 := hI_face' (G' (i - 2) (by omega)) wL' (p a) hinc_wL'2 hpa
                            rw [hpa_prev] at hsub2
                            intro h2
                            have hmem : K' ∈ regSet reg' (p a) 2 := hsub2.1 ((mem_regSet _ _ _ _).mpr h2)
                            rw [(mem_regSet _ _ _ _).mp hmem] at hK'0; cases hK'0
                        · exact (hL2 rfl).elim
                    rw [Finset.ssubset_iff_of_subset]
                    · -- Strict witness: lift G'(i - 1) to K₀ ∉ {FL, FR}!
                      obtain ⟨K₀, hK0L, hK0R, hK0q⟩ := hlift_face (G' (i - 1) (by omega))
                      refine ⟨K₀, ?_, ?_⟩
                      · rw [mem_regSet, hreg_u_other K₀ hK0L hK0R, hK0q]
                        have hR2 := (hI_nbr' (i + m) (by omega) (i - 1) (by omega)).1 (by omega)
                        have hL1 := (hI_nbr' (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
                        rw [hR2, hL1]; decide
                      · rw [mem_regSet, hreg_ne a hau, hK0q]
                        exact (hI_star' (p a) hpa_ne_v0').1 (i - 1) (by omega)
                    · intro K hK
                      rw [mem_regSet, hreg_ne a hau] at hK
                      have hKL : K ≠ FL := by
                        rintro rfl; rw [hqFi_FL] at hK
                        exact (hI_star' (p a) hpa_ne_v0').1 (i - 1) (by omega) hK
                      have hKR : K ≠ FR := by
                        rintro rfl; rw [hqFi_FR] at hK
                        exact (hI_star' (p a) hpa_ne_v0').1 (i - 1 + m) (by omega) hK
                      rw [mem_regSet, hreg_u_other K hKL hKR,
                        if_neg (hdisj_R (qFi K) hK), if_neg (hdisj_L (qFi K) hK)]
          · -- Case 1: a ≠ u and z ≠ u!
            have hpa_ne_pz : p z ≠ p a := fun h => hza (hp_inj_ne z a hz_u ha_u h)
            have hinc' : T'.incident (p a) (qFi F).1 := hinc_pres a F.1 hinc
            have hsub' := hI_face' (qFi F) (p a) (p z) hinc' hpa_ne_pz
            rw [hreg_ne z hz_u]
            exact hlift_ssub a z ha_u hz_u _ hsub'
      exact ⟨reg, hI_out, hI_nbr, hI_star, hI_face⟩
    · -- Base case: T.V = 3 -> deg = 2, k = 1, V = {v₀, w 0, w 1}!
      have hV3_eq : T.V = 3 := by omega
      have hdeg_le2 : deg ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ deg := by omega
        have h01 : w 0 ≠ w 1 := fun h => by
          have := T.star_w_inj hT d₀ (r := 0) (s := 1) (by omega) (by omega) h; omega
        have h02 : w 0 ≠ w 2 := fun h => by
          have := T.star_w_inj hT d₀ (r := 0) (s := 2) (by omega) (by omega) h; omega
        have h12 : w 1 ≠ w 2 := fun h => by
          have := T.star_w_inj hT d₀ (r := 1) (s := 2) (by omega) (by omega) h; omega
        have hcard4 : ({v₀, w 0, w 1, w 2} : Finset T.Vert).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h12]
          · simp [h01, h02]
          · simp [(hw_ne_v0 0).symm, (hw_ne_v0 1).symm, (hw_ne_v0 2).symm]
        have hle := Finset.card_le_univ ({v₀, w 0, w 1, w 2} : Finset T.Vert)
        rw [DartMap.V, numCycles_eq_card] at hV3_eq
        change Fintype.card T.Vert = 3 at hV3_eq
        omega
      have hdeg_eq : deg = 2 := by omega
      have hk_eq : k = 1 := by omega
      have hw01 : w 0 ≠ w 1 := fun h => by
        have := T.star_w_inj hT d₀ (r := 0) (s := 1) (by omega) (by omega) h; omega
      have hallV : ∀ z : T.Vert, z = v₀ ∨ z = w 0 ∨ z = w 1 := by
        have hcard3 : ({v₀, w 0, w 1} : Finset T.Vert).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hw01]
          · simp [(hw_ne_v0 0).symm, (hw_ne_v0 1).symm]
        have huniv : ({v₀, w 0, w 1} : Finset T.Vert) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [hcard3]
          rw [DartMap.V, numCycles_eq_card] at hV3_eq
          exact hV3_eq.symm
        intro z
        have hz : z ∈ ({v₀, w 0, w 1} : Finset T.Vert) := by rw [huniv]; exact Finset.mem_univ z
        simpa using hz
      let reg : T.Vert → IntFace T d₀ → Fin 3 := fun z _ =>
        if z = v₀ then 0 else if z = w 0 then 1 else 2
      refine ⟨reg, ?_, ?_, ?_, ?_⟩
      · intro F
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [reg]; change (if v₀ = v₀ then 0 else if v₀ = w 0 then 1 else 2) = 0; simp
        · dsimp only [reg]; change (if w 0 = v₀ then 0 else if w 0 = w 0 then 1 else 2) = 1
          rw [if_neg (hw_ne_v0 0), if_pos rfl]
        · dsimp only [reg]
          change (if w k = v₀ then 0 else if w k = w 0 then 1 else 2) = 2
          rw [hk_eq, if_neg (hw_ne_v0 1), if_neg hw01.symm]
      · intro r hr j hj
        have hj0 : j = 0 := by omega
        subst hj0
        constructor
        · intro hlt
          have hr1 : r = 1 := by omega
          subst hr1
          dsimp only [reg]; change (if w 1 = v₀ then 0 else if w 1 = w 0 then 1 else 2) = 2
          rw [if_neg (hw_ne_v0 1), if_neg hw01.symm]
        · intro hle
          have hr0 : r = 0 := by omega
          subst hr0
          dsimp only [reg]; change (if w 0 = v₀ then 0 else if w 0 = w 0 then 1 else 2) = 1
          rw [if_neg (hw_ne_v0 0), if_pos rfl]
      · intro z hzv0
        refine ⟨fun j hj => ?_, fun r s hr hs _ h1 => ?_⟩
        · dsimp only [reg]; rw [if_neg hzv0]; split_ifs <;> decide
        · exact h1
      · intro F a z _ hza
        have hreg_ne : reg a F ≠ reg z F := by
          rcases hallV a with rfl | rfl | rfl <;> rcases hallV z with rfl | rfl | rfl
          · exact (hza rfl).elim
          · simp [reg, hw_ne_v0 0]
          · simp [reg, hw_ne_v0 1, hw01.symm]
          · simp [reg, hw_ne_v0 0]
          · exact (hza rfl).elim
          · simp [reg, hw_ne_v0 0, hw_ne_v0 1, hw01.symm]
          · simp [reg, hw_ne_v0 1, hw01.symm]
          · simp [reg, hw_ne_v0 0, hw_ne_v0 1, hw01.symm]
          · exact (hza rfl).elim
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨F, (mem_regSet _ _ _ _).mpr rfl, by rw [mem_regSet]; exact hreg_ne⟩
        · intro K _; exact (mem_regSet _ _ _ _).mpr rfl


end
end StraightLine

namespace SphereFary
noncomputable section
open scoped Classical BigOperators
open Set Topology PermCycles DartMap StraightLine

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 :=
  ∑ v : Fin m, x.1 v • p v

private abbrev IsInteriorVertex {m : ℕ} (S : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ S ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

private abbrev oneSkeleton {m : ℕ} (S : Finset (Finset (Fin m))) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ t ∈ S, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private abbrev IsSphereTriangulation (m : ℕ) (S : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
  (∀ v : Fin m, IsInteriorVertex S v) ∧
  (oneSkeleton S).Connected ∧
  S.card + 4 = 2 * m

private abbrev stdTriangle : Set E2 :=
  {q : E2 | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}

-- ============================================================================
-- Part A: Combinatorial Sphere Triangulation to Oriented Genus-0 DartMap
-- ============================================================================

section PartA

private lemma card_three_eq {α : Type*} [DecidableEq α] {t : Finset α} (ht : t.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t = {a, b, c} := by
  obtain ⟨a, s₁, ha, rfl, hs₁⟩ := Finset.card_eq_succ.mp ht
  obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hs₁
  exact ⟨a, b, c, fun h => ha (by simp [h]), fun h => ha (by simp [h]), hbc, rfl⟩

private lemma thirdVert_exists {m : ℕ} {t : Finset (Fin m)} (ht : t.card = 3)
    {u v : Fin m} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) :
    ∃! w : Fin m, w ∈ t ∧ w ≠ u ∧ w ≠ v := by
  let s := (t.erase u).erase v
  have hv' : v ∈ t.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hcard : s.card = 1 := by
    dsimp only [s]
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, ht]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  refine ⟨w, ?_, ?_⟩
  · have hws : w ∈ s := by rw [hw]; simp
    have h1 := Finset.mem_erase.mp hws
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨h2.2, h2.1, h1.1⟩
  · intro x ⟨hxt, hxu, hxv⟩
    have hxs : x ∈ s := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hxt⟩⟩
    rw [hw, Finset.mem_singleton] at hxs
    exact hxs

private def thirdVert {m : ℕ} {t : Finset (Fin m)} (ht : t.card = 3)
    {u v : Fin m} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) : Fin m :=
  (thirdVert_exists ht hu hv huv).choose

private lemma thirdVert_spec {m : ℕ} {t : Finset (Fin m)} (ht : t.card = 3)
    {u v : Fin m} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) :
    thirdVert ht hu hv huv ∈ t ∧ thirdVert ht hu hv huv ≠ u ∧ thirdVert ht hu hv huv ≠ v :=
  (thirdVert_exists ht hu hv huv).choose_spec.1

private lemma thirdVert_unique {m : ℕ} {t : Finset (Fin m)} (ht : t.card = 3)
    {u v w : Fin m} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v)
    (hw : w ∈ t) (hwu : w ≠ u) (hwv : w ≠ v) :
    w = thirdVert ht hu hv huv :=
  (thirdVert_exists ht hu hv huv).choose_spec.2 w ⟨hw, hwu, hwv⟩

private lemma fin_next_prev {d : ℕ} (hd : 3 ≤ d) (k : Fin d) :
    ((k.val + d - 1) % d + 1) % d = k.val := by
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · rw [h0]; simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : d - 1 < d), Nat.sub_add_cancel (by omega : 1 ≤ d),
      Nat.mod_self]
  · rw [show k.val + d - 1 = (k.val - 1) + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k.val - 1 < d), Nat.sub_add_cancel (by omega : 1 ≤ k.val),
      Nat.mod_eq_of_lt hk]

private lemma fin_prev_next {d : ℕ} (hd : 3 ≤ d) (k : Fin d) :
    ((k.val + 1) % d + d - 1) % d = k.val := by
  have hk := k.isLt
  by_cases hlast : k.val + 1 = d
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < d),
      show k.val + 1 + d - 1 = k.val + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private lemma fin_next_ne_self {d : ℕ} (hd : 3 ≤ d) (k : Fin d) :
    (k.val + 1) % d ≠ k.val := by
  have hk := k.isLt
  by_cases hlast : k.val + 1 = d
  · rw [hlast, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < d)]; omega

private lemma fin_prev_ne_next {d : ℕ} (hd : 3 ≤ d) (k : Fin d) :
    (k.val + d - 1) % d ≠ (k.val + 1) % d := by
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · rw [h0]; simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : d - 1 < d), Nat.mod_eq_of_lt (by omega : 1 < d)]; omega
  · by_cases hlast : k.val + 1 = d
    · rw [hlast, Nat.mod_self, show k.val + d - 1 = (k.val - 1) + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < d)]; omega
    · rw [show k.val + d - 1 = (k.val - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k.val - 1 < d), Nat.mod_eq_of_lt (by omega : k.val + 1 < d)]
      omega

private lemma otherTri_exists {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) {t : Finset (Fin m)} (ht : t ∈ S)
    {u v : Fin m} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) :
    ∃! t' : Finset (Fin m), t' ∈ S ∧ t' ≠ t ∧ u ∈ t' ∧ v ∈ t' := by
  obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ := hS.2.1 u
  let nxt : Fin d → Fin d := fun k => ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  let prv : Fin d → Fin d := fun k => ⟨(k.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
  have hnp : ∀ k, nxt (prv k) = k := fun k => Fin.ext (fin_next_prev hd k)
  have hpn : ∀ k, prv (nxt k) = k := fun k => Fin.ext (fin_prev_next hd k)
  have hnxt_inj : Function.Injective nxt := Function.LeftInverse.injective hpn
  obtain ⟨k, hk⟩ := (hlink t).mp ⟨ht, hu⟩
  have hv_mem : v = cyc k ∨ v = cyc (nxt k) := by
    have : v ∈ ({u, cyc k, cyc (nxt k)} : Finset (Fin m)) := hk ▸ hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | h1 | h2
    · exact absurd rfl huv
    · exact Or.inl h1
    · exact Or.inr h2
  rcases hv_mem with rfl | rfl
  · let t' : Finset (Fin m) := {u, cyc (prv k), cyc k}
    have ht'_mem : t' ∈ S := by
      have : t' ∈ S ∧ u ∈ t' := (hlink t').mpr ⟨prv k, by
        change ({u, cyc (prv k), cyc k} : Finset (Fin m)) = {u, cyc (prv k), cyc (nxt (prv k))}
        rw [hnp k]⟩
      exact this.1
    have ht'_ne : t' ≠ t := by
      intro heq
      have hmem : cyc (prv k) ∈ ({u, cyc k, cyc (nxt k)} : Finset (Fin m)) := by
        rw [← hk, ← heq]; simp [t']
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hcyc_ne _ h1
      · have := congrArg Fin.val (hcyc_inj h2)
        have h1 := fin_next_ne_self hd (prv k)
        have h2' := fin_next_prev hd k
        dsimp [prv] at this h1
        omega
      · exact fin_prev_ne_next hd k (congrArg Fin.val (hcyc_inj h3))
    refine ⟨t', ⟨ht'_mem, ht'_ne, by simp [t'], by simp [t']⟩, ?_⟩
    rintro t'' ⟨ht''S, ht''ne, hu'', hv''⟩
    obtain ⟨j, hj⟩ := (hlink t'').mp ⟨ht''S, hu''⟩
    have hvj : cyc k ∈ ({u, cyc j, cyc (nxt j)} : Finset (Fin m)) := hj ▸ hv''
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvj
    rcases hvj with h1 | h2 | h3
    · exact absurd h1 (hcyc_ne k)
    · have hjk : k = j := hcyc_inj h2
      subst hjk; exact absurd (hj.trans hk.symm) ht''ne
    · have hnj : nxt j = k := (hcyc_inj h3).symm
      have hj_eq : j = prv k := by rw [← hpn j, hnj]
      rw [hj, hj_eq]
      change ({u, cyc (prv k), cyc (nxt (prv k))} : Finset (Fin m)) = t'
      rw [hnp k]
  · let t' : Finset (Fin m) := {u, cyc (nxt k), cyc (nxt (nxt k))}
    have ht'_mem : t' ∈ S := ((hlink t').mpr ⟨nxt k, rfl⟩).1
    have ht'_ne : t' ≠ t := by
      intro heq
      have hmem : cyc (nxt (nxt k)) ∈ ({u, cyc k, cyc (nxt k)} : Finset (Fin m)) := by
        rw [← hk, ← heq]; simp [t']
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hcyc_ne _ h1
      · have h2' : prv (nxt k) = nxt (nxt k) := (hpn k).trans (hcyc_inj h2).symm
        exact fin_prev_ne_next hd (nxt k) (congrArg Fin.val h2')
      · exact fin_next_ne_self hd (nxt k) (congrArg Fin.val (hcyc_inj h3))
    refine ⟨t', ⟨ht'_mem, ht'_ne, by simp [t'], by simp [t']⟩, ?_⟩
    rintro t'' ⟨ht''S, ht''ne, hu'', hv''⟩
    obtain ⟨j, hj⟩ := (hlink t'').mp ⟨ht''S, hu''⟩
    have hvj : cyc (nxt k) ∈ ({u, cyc j, cyc (nxt j)} : Finset (Fin m)) := hj ▸ hv''
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvj
    rcases hvj with h1 | h2 | h3
    · exact absurd h1 (hcyc_ne _)
    · have hj_eq : j = nxt k := (hcyc_inj h2).symm
      rw [hj, hj_eq]
    · have hj_eq : j = k := (hnxt_inj (hcyc_inj h3)).symm
      subst hj_eq; exact absurd (hj.trans hk.symm) ht''ne

private def otherTri {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) {t : Finset (Fin m)} (ht : t ∈ S)
    {u v : Fin m} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) : Finset (Fin m) :=
  (otherTri_exists hS ht hu hv huv).choose

private lemma otherTri_spec {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) {t : Finset (Fin m)} (ht : t ∈ S)
    {u v : Fin m} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) :
    otherTri hS ht hu hv huv ∈ S ∧ otherTri hS ht hu hv huv ≠ t ∧
      u ∈ otherTri hS ht hu hv huv ∧ v ∈ otherTri hS ht hu hv huv :=
  (otherTri_exists hS ht hu hv huv).choose_spec.1

private lemma otherTri_unique {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) {t t' : Finset (Fin m)} (ht : t ∈ S)
    {u v : Fin m} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v)
    (ht' : t' ∈ S) (hne : t' ≠ t) (hu' : u ∈ t') (hv' : v ∈ t') :
    t' = otherTri hS ht hu hv huv :=
  (otherTri_exists hS ht hu hv huv).choose_spec.2 t' ⟨ht', hne, hu', hv'⟩

/-- Flags (oriented triangles) for the orientation double cover of `S`. -/
private abbrev Flag {m : ℕ} (S : Finset (Finset (Fin m))) : Type :=
  {f : Finset (Fin m) × Fin m × Fin m // f.1 ∈ S ∧ f.2.1 ∈ f.1 ∧ f.2.2 ∈ f.1 ∧ f.2.1 ≠ f.2.2}

private lemma card_flag {m : ℕ} {S : Finset (Finset (Fin m))} (hcard : ∀ t ∈ S, t.card = 3) :
    Fintype.card (Flag S) = 6 * S.card := by
  let e : Flag S ≃ Σ t : S, {p : t.1 × t.1 // p.1 ≠ p.2} :=
    { toFun := fun f => ⟨⟨f.1.1, f.2.1⟩, ⟨(⟨f.1.2.1, f.2.2.1⟩, ⟨f.1.2.2, f.2.2.2.1⟩),
        fun h => f.2.2.2.2 (congrArg Subtype.val h)⟩⟩
      invFun := fun s => ⟨(s.1.1, s.2.1.1.1, s.2.1.2.1),
        ⟨s.1.2, s.2.1.1.2, s.2.1.2.2, fun h => s.2.2 (Subtype.ext h)⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfiber : ∀ t : S, Fintype.card {p : t.1 × t.1 // p.1 ≠ p.2} = 6 := by
    intro t
    have hct : Fintype.card t.1 = 3 := by rw [Fintype.card_coe]; exact hcard t.1 t.2
    have h1 := Fintype.card_subtype_compl (fun p : t.1 × t.1 => p.1 = p.2)
    have hdiag : Fintype.card {p : t.1 × t.1 // p.1 = p.2} = Fintype.card t.1 :=
      Fintype.card_congr
        { toFun := fun p => p.1.1
          invFun := fun x => ⟨(x, x), rfl⟩
          left_inv := fun ⟨⟨a, b⟩, h⟩ => by cases h; rfl
          right_inv := fun _ => rfl }
    rw [Fintype.card_prod, hdiag, hct] at h1
    simpa only [ne_eq] using h1
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  ring

private def doublePhiFun {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) (f : Flag S) : Flag S :=
  let w := thirdVert (hS.1 f.1.1 f.2.1) f.2.2.1 f.2.2.2.1 f.2.2.2.2
  have hw := thirdVert_spec (hS.1 f.1.1 f.2.1) f.2.2.1 f.2.2.2.1 f.2.2.2.2
  ⟨(f.1.1, f.1.2.2, w), f.2.1, f.2.2.2.1, hw.1, hw.2.2.symm⟩

private lemma doublePhiFun_cube {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) (f : Flag S) :
    doublePhiFun hS (doublePhiFun hS (doublePhiFun hS f)) = f := by
  let f1 := doublePhiFun hS f
  let f2 := doublePhiFun hS f1
  let f3 := doublePhiFun hS f2
  have hf1_spec := thirdVert_spec (hS.1 f.1.1 f.2.1) f.2.2.1 f.2.2.2.1 f.2.2.2.2
  have hf2_v : f2.1.2.2 = f.1.2.1 :=
    (thirdVert_unique (hS.1 f1.1.1 f1.2.1) f1.2.2.1 f1.2.2.2.1 f1.2.2.2.2
      f.2.2.1 f.2.2.2.2 hf1_spec.2.1.symm).symm
  have hf3_v : f3.1.2.2 = f.1.2.2 :=
    (thirdVert_unique (hS.1 f2.1.1 f2.2.1) f2.2.2.1 f2.2.2.2.1 f2.2.2.2.2
      f.2.2.2.1 hf1_spec.2.2.symm (by rw [hf2_v]; exact f.2.2.2.2.symm)).symm
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext hf2_v hf3_v)

private def doublePhi {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) : Equiv.Perm (Flag S) where
  toFun := doublePhiFun hS
  invFun f := doublePhiFun hS (doublePhiFun hS f)
  left_inv f := doublePhiFun_cube hS f
  right_inv f := doublePhiFun_cube hS f

private def doubleAlphaFun {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) (f : Flag S) : Flag S :=
  let t' := otherTri hS f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2
  have ht' := otherTri_spec hS f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2
  ⟨(t', f.1.2.2, f.1.2.1), ht'.1, ht'.2.2.2, ht'.2.2.1, f.2.2.2.2.symm⟩

private lemma doubleAlphaFun_sq {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) (f : Flag S) :
    doubleAlphaFun hS (doubleAlphaFun hS f) = f := by
  rcases f with ⟨⟨t, u, v⟩, ht, hu, hv, huv⟩
  let t' := otherTri hS ht hu hv huv
  have ht' := otherTri_spec hS ht hu hv huv
  have hback : otherTri hS ht'.1 ht'.2.2.2 ht'.2.2.1 huv.symm = t :=
    (otherTri_unique hS ht'.1 ht'.2.2.2 ht'.2.2.1 huv.symm ht ht'.2.1.symm hv hu).symm
  apply Subtype.ext
  change (otherTri hS ht'.1 ht'.2.2.2 ht'.2.2.1 huv.symm, u, v) = (t, u, v)
  rw [hback]

private def doubleAlpha {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) : Equiv.Perm (Flag S) where
  toFun := doubleAlphaFun hS
  invFun := doubleAlphaFun hS
  left_inv := doubleAlphaFun_sq hS
  right_inv := doubleAlphaFun_sq hS

private def doubleMap {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) : DartMap (Flag S) where
  α := doubleAlpha hS
  σ := doublePhi hS * doubleAlpha hS
  α_sq := doubleAlphaFun_sq hS
  α_ne f h := f.2.2.2.2 (congrArg (fun x : Flag S => x.1.2.1) h).symm

private lemma doubleMap_φ {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) : (doubleMap hS).φ = doublePhi hS := by
  apply Equiv.ext; intro f
  change doublePhi hS (doubleAlpha hS (doubleAlpha hS f)) = doublePhi hS f
  rw [show doubleAlpha hS (doubleAlpha hS f) = f from doubleAlphaFun_sq hS f]

private lemma doubleMap_σ_fst {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) (f : Flag S) :
    ((doubleMap hS).σ f).1.2.1 = f.1.2.1 := rfl

private lemma doubleMap_F {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) : (doubleMap hS).F = 2 * S.card := by
  have hφ := doubleMap_φ hS
  have hcard_orb : ∀ x : (doubleMap hS).Face,
      (Finset.univ.filter fun f : Flag S => (doubleMap hS).face f = x).card = 3 := by
    intro x
    induction x using Quotient.ind with
    | _ d =>
      change (Finset.univ.filter fun f : Flag S => (doubleMap hS).face f = (doubleMap hS).face d).card = 3
      have hset : (Finset.univ.filter fun f : Flag S => (doubleMap hS).face f = (doubleMap hS).face d) =
          {d, doublePhi hS d, doublePhi hS (doublePhi hS d)} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hf
          have hsc : (doublePhi hS).SameCycle d f := by
            rw [← hφ]; exact ((toOrbit_eq_iff _ f d).mp hf).symm
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow _ d f).mp hsc
          have hpow3 : ∀ q : ℕ, ((doublePhi hS) ^ (3 * q)) d = d := by
            intro q; induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply,
                show ((doublePhi hS) ^ 3) d = d from doublePhiFun_cube hS d, ih]
          have hmod : ((doublePhi hS) ^ (k % 3)) d = f := by
            rw [← hk]
            conv_rhs => rw [← Nat.div_add_mod k 3, add_comm, pow_add, Equiv.Perm.mul_apply, hpow3]
          have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
          interval_cases (k % 3)
          · exact Or.inl hmod.symm
          · exact Or.inr (Or.inl hmod.symm)
          · exact Or.inr (Or.inr hmod.symm)
        · rintro (rfl | rfl | rfl)
          · rfl
          · rw [← hφ]; exact (doubleMap hS).face_φ d
          · rw [← hφ]; rw [(doubleMap hS).face_φ, (doubleMap hS).face_φ]
      rw [hset]
      have h12 : d ≠ doublePhi hS d := fun h =>
        d.2.2.2.2 (congrArg (fun x : Flag S => x.1.2.1) h)
      have h13 : d ≠ doublePhi hS (doublePhi hS d) := fun h =>
        (thirdVert_spec (hS.1 d.1.1 d.2.1) d.2.2.1 d.2.2.2.1 d.2.2.2.2).2.1
          (congrArg (fun x : Flag S => x.1.2.1) h).symm
      have h23 : doublePhi hS d ≠ doublePhi hS (doublePhi hS d) := fun h =>
        h12 ((doublePhi hS).injective h)
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := (doubleMap hS).face)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [hcard_orb, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [card_flag hS.1] at hsum
  change 6 * S.card = Fintype.card (CycleOrbit (doubleMap hS).φ) * 3 at hsum
  rw [DartMap.F, numCycles_eq_card]
  omega

private lemma doubleMap_E {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) : (doubleMap hS).E = 3 * S.card := by
  have h1 := (doubleMap hS).two_mul_E
  rw [card_flag hS.1] at h1
  omega

/-- Vertex projection from the orientation double cover to `Fin m`. -/
private def doubleProj {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) : (doubleMap hS).Vert → Fin m :=
  Quotient.lift (fun f : Flag S => f.1.2.1) (by
    intro a b hab
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow (doubleMap hS).σ a b).mp hab
    subst hk
    clear hab
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, doubleMap_σ_fst, ih])

private lemma doubleProj_src {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) (f : Flag S) :
    doubleProj hS ((doubleMap hS).src f) = f.1.2.1 := rfl

/-- Structure of the vertex fiber over `u : Fin m` in `doubleMap hS`: exactly 2 orbits,
and flags on the same directed edge `(u, v)` with distinct triangles lie in opposite orbits,
and flags on the same triangle with source `u` and distinct targets lie in opposite orbits. -/
private lemma doubleMap_fiber_two {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) (u : Fin m) :
    (∃ x₁ x₂ : (doubleMap hS).Vert, x₁ ≠ x₂ ∧
      (∀ x : (doubleMap hS).Vert, doubleProj hS x = u ↔ x = x₁ ∨ x = x₂)) ∧
    (∀ f₁ f₂ : Flag S, f₁.1.2.1 = u → f₂.1.2.1 = u → f₁.1.2.2 = f₂.1.2.2 → f₁.1.1 ≠ f₂.1.1 →
      (doubleMap hS).src f₁ ≠ (doubleMap hS).src f₂) ∧
    (∀ f₁ f₂ : Flag S, f₁.1.2.1 = u → f₂.1.2.1 = u → f₁.1.1 = f₂.1.1 → f₁.1.2.2 ≠ f₂.1.2.2 →
      (doubleMap hS).src f₁ ≠ (doubleMap hS).src f₂) := by
  obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ := hS.2.1 u
  let nxt : Fin d → Fin d := fun k => ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  let prv : Fin d → Fin d := fun k => ⟨(k.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
  have hnp : ∀ k, nxt (prv k) = k := fun k => Fin.ext (fin_next_prev hd k)
  have hpn : ∀ k, prv (nxt k) = k := fun k => Fin.ext (fin_prev_next hd k)
  have hnxt_inj : Function.Injective nxt := Function.LeftInverse.injective hpn
  let cTri : Fin d → Finset (Fin m) := fun k => {u, cyc k, cyc (nxt k)}
  have hcTri_mem : ∀ k, cTri k ∈ S := fun k => ((hlink (cTri k)).mpr ⟨k, rfl⟩).1
  let posF : Fin d → Flag S := fun k =>
    ⟨(cTri k, u, cyc k), hcTri_mem k, by simp [cTri], by simp [cTri], (hcyc_ne k).symm⟩
  let negF : Fin d → Flag S := fun k =>
    ⟨(cTri k, u, cyc (nxt k)), hcTri_mem k, by simp [cTri], by simp [cTri], (hcyc_ne _).symm⟩
  have hσ_pos : ∀ k : Fin d, (doubleMap hS).σ (posF k) = posF (prv k) := by
    intro k
    have hne : cTri (prv k) ≠ cTri k := by
      intro heq
      have hmem : cyc (prv k) ∈ cTri k := heq ▸ (by simp [cTri])
      simp only [cTri, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hcyc_ne _ h1
      · have := congrArg Fin.val (hcyc_inj h2)
        have h1 := fin_next_ne_self hd (prv k)
        have h2' := fin_next_prev hd k
        dsimp [prv] at this h1; omega
      · exact fin_prev_ne_next hd k (congrArg Fin.val (hcyc_inj h3))
    have hoth : otherTri hS (hcTri_mem k) (by simp [cTri]) (by simp [cTri]) (hcyc_ne k).symm =
        cTri (prv k) :=
      (otherTri_unique hS (hcTri_mem k) _ _ _ (hcTri_mem (prv k)) hne
        (by simp [cTri]) (by simp [cTri, hnp k])).symm
    let fa := doubleAlpha hS (posF k)
    have hfa_t : fa.1.1 = cTri (prv k) := hoth
    have hthird : thirdVert (hS.1 fa.1.1 fa.2.1) fa.2.2.1 fa.2.2.2.1 fa.2.2.2.2 = cyc (prv k) := by
      refine (thirdVert_unique (hS.1 fa.1.1 fa.2.1) fa.2.2.1 fa.2.2.2.1 fa.2.2.2.2 ?_ ?_ (hcyc_ne (prv k))).symm
      · rw [hfa_t]; simp [cTri]
      · intro h
        have := congrArg Fin.val (hcyc_inj h)
        have h1' := fin_next_ne_self hd (prv k)
        have h2' := fin_next_prev hd k
        dsimp [prv] at this h1'; omega
    apply Subtype.ext
    exact Prod.ext hfa_t (Prod.ext rfl hthird)
  have hσ_neg : ∀ k : Fin d, (doubleMap hS).σ (negF k) = negF (nxt k) := by
    intro k
    have hne : cTri (nxt k) ≠ cTri k := by
      intro heq
      have hmem : cyc (nxt (nxt k)) ∈ cTri k := heq ▸ (by simp [cTri])
      simp only [cTri, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hcyc_ne _ h1
      · have h2' : prv (nxt k) = nxt (nxt k) := (hpn k).trans (hcyc_inj h2).symm
        exact fin_prev_ne_next hd (nxt k) (congrArg Fin.val h2')
      · exact fin_next_ne_self hd (nxt k) (congrArg Fin.val (hcyc_inj h3))
    have hoth : otherTri hS (hcTri_mem k) (by simp [cTri]) (by simp [cTri]) (hcyc_ne (nxt k)).symm =
        cTri (nxt k) :=
      (otherTri_unique hS (hcTri_mem k) (by simp [cTri]) (by simp [cTri]) (hcyc_ne (nxt k)).symm
        (hcTri_mem (nxt k)) hne (by simp [cTri]) (by simp [cTri])).symm
    let fa := doubleAlpha hS (negF k)
    have hfa_t : fa.1.1 = cTri (nxt k) := hoth
    have hthird : thirdVert (hS.1 fa.1.1 fa.2.1) fa.2.2.1 fa.2.2.2.1 fa.2.2.2.2 = cyc (nxt (nxt k)) := by
      refine (thirdVert_unique (hS.1 fa.1.1 fa.2.1) fa.2.2.1 fa.2.2.2.1 fa.2.2.2.2 ?_ ?_ (hcyc_ne (nxt (nxt k)))).symm
      · rw [hfa_t]; simp [cTri]
      · intro h
        exact fin_next_ne_self hd (nxt k) (congrArg Fin.val (hcyc_inj h))
    apply Subtype.ext
    exact Prod.ext hfa_t (Prod.ext rfl hthird)
  have hpos_ne_neg : ∀ j k : Fin d, posF j ≠ negF k := by
    intro j k heq
    have htri : cTri j = cTri k := congrArg (fun x : Flag S => x.1.1) heq
    have hv : cyc j = cyc (nxt k) := congrArg (fun x : Flag S => x.1.2.2) heq
    have hjk : j = nxt k := hcyc_inj hv
    subst hjk
    have hmem : cyc (nxt (nxt k)) ∈ cTri k := htri ▸ (by simp [cTri])
    simp only [cTri, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · exact hcyc_ne _ h1
    · have h2' : prv (nxt k) = nxt (nxt k) := (hpn k).trans (hcyc_inj h2).symm
      exact fin_prev_ne_next hd (nxt k) (congrArg Fin.val h2')
    · exact fin_next_ne_self hd (nxt k) (congrArg Fin.val (hcyc_inj h3))
  have hpos_closed : ∀ (n : ℕ) (k : Fin d), ∃ j : Fin d, ((doubleMap hS).σ ^ n) (posF k) = posF j := by
    intro n; induction n with
    | zero => intro k; exact ⟨k, rfl⟩
    | succ n ih =>
      intro k
      obtain ⟨j, hj⟩ := ih k
      exact ⟨prv j, by rw [pow_succ', Equiv.Perm.mul_apply, hj, hσ_pos]⟩
  have hpos_same : ∀ k : Fin d, (doubleMap hS).src (posF k) = (doubleMap hS).src (posF ⟨0, by omega⟩) := by
    intro k
    suffices ∀ (n : ℕ) (hn : n < d),
        (doubleMap hS).src (posF ⟨n, hn⟩) = (doubleMap hS).src (posF ⟨0, by omega⟩) from this k.val k.isLt
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hprev : prv ⟨n + 1, hn⟩ = ⟨n, by omega⟩ := by
        apply Fin.ext; dsimp [prv]
        rw [show n + 1 + d - 1 = n + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [← (doubleMap hS).src_σ (posF ⟨n + 1, hn⟩), hσ_pos, hprev]
      exact ih (by omega)
  have hneg_same : ∀ k : Fin d, (doubleMap hS).src (negF k) = (doubleMap hS).src (negF ⟨0, by omega⟩) := by
    intro k
    suffices ∀ (n : ℕ) (hn : n < d),
        (doubleMap hS).src (negF ⟨n, hn⟩) = (doubleMap hS).src (negF ⟨0, by omega⟩) from this k.val k.isLt
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hnext : nxt ⟨n, by omega⟩ = ⟨n + 1, hn⟩ := by
        apply Fin.ext; dsimp [nxt]; exact Nat.mod_eq_of_lt hn
      rw [← ih (by omega), ← (doubleMap hS).src_σ (negF ⟨n, by omega⟩), hσ_neg, hnext]
  have hsrc_ne : (doubleMap hS).src (posF ⟨0, by omega⟩) ≠ (doubleMap hS).src (negF ⟨0, by omega⟩) := by
    intro heq
    have hsc : (doubleMap hS).σ.SameCycle (posF ⟨0, by omega⟩) (negF ⟨0, by omega⟩) :=
      (toOrbit_eq_iff _ _ _).mp heq
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_pow _ _ _).mp hsc
    obtain ⟨j, hj⟩ := hpos_closed n ⟨0, by omega⟩
    exact hpos_ne_neg j ⟨0, by omega⟩ (hj.symm.trans hn)
  have hclassify : ∀ f : Flag S, f.1.2.1 = u → (∃ k, f = posF k) ∨ (∃ k, f = negF k) := by
    intro f hfu
    have hfS : f.1.1 ∈ S ∧ u ∈ f.1.1 := ⟨f.2.1, hfu ▸ f.2.2.1⟩
    obtain ⟨k, hk⟩ := (hlink f.1.1).mp hfS
    have hv : f.1.2.2 ∈ cTri k := by change f.1.2.2 ∈ ({u, cyc k, cyc (nxt k)} : Finset (Fin m)); rw [← hk]; exact f.2.2.2.1
    simp only [cTri, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h1 | h2 | h3
    · exact absurd (hfu.trans h1.symm) f.2.2.2.2
    · left; refine ⟨k, Subtype.ext (Prod.ext hk (Prod.ext hfu h2))⟩
    · right; refine ⟨k, Subtype.ext (Prod.ext hk (Prod.ext hfu h3))⟩
  refine ⟨⟨(doubleMap hS).src (posF ⟨0, by omega⟩), (doubleMap hS).src (negF ⟨0, by omega⟩),
    hsrc_ne, fun x => ?_⟩, ?_, ?_⟩
  · induction x using Quotient.ind with
    | _ f =>
      change f.1.2.1 = u ↔ _
      constructor
      · intro hfu
        rcases hclassify f hfu with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact Or.inl (hpos_same k)
        · exact Or.inr (hneg_same k)
      · rintro (h | h)
        · have := congrArg (doubleProj hS) h; exact this
        · have := congrArg (doubleProj hS) h; exact this
  · intro f₁ f₂ hu1 hu2 hv htri
    rcases hclassify f₁ hu1 with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases hclassify f₂ hu2 with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
    · have : k₁ = k₂ := hcyc_inj hv
      subst this; exact absurd rfl htri
    · rw [hpos_same k₁, hneg_same k₂]; exact hsrc_ne
    · rw [hneg_same k₁, hpos_same k₂]; exact hsrc_ne.symm
    · have : k₁ = k₂ := hnxt_inj (hcyc_inj hv)
      subst this; exact absurd rfl htri
  · intro f₁ f₂ hu1 hu2 htri hv
    rcases hclassify f₁ hu1 with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases hclassify f₂ hu2 with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
    · have htri' : cTri k₁ = cTri k₂ := htri
      have hk : k₁ = k₂ := by
        by_contra hne
        have hmem : cyc k₂ ∈ cTri k₁ := htri'.symm ▸ (by simp [cTri])
        simp only [cTri, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · exact hcyc_ne _ h1
        · exact hne (hcyc_inj h2).symm
        · have hk2 : k₂ = nxt k₁ := hcyc_inj h3
          subst hk2
          have hmem2 : cyc (nxt (nxt k₁)) ∈ cTri k₁ := htri' ▸ (by simp [cTri])
          simp only [cTri, Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h1 | h2 | h3
          · exact hcyc_ne _ h1
          · have h2' : prv (nxt k₁) = nxt (nxt k₁) := (hpn k₁).trans (hcyc_inj h2).symm
            exact fin_prev_ne_next hd (nxt k₁) (congrArg Fin.val h2')
          · exact fin_next_ne_self hd (nxt k₁) (congrArg Fin.val (hcyc_inj h3))
      subst hk; exact absurd rfl hv
    · rw [hpos_same k₁, hneg_same k₂]; exact hsrc_ne
    · rw [hneg_same k₁, hpos_same k₂]; exact hsrc_ne.symm
    · have htri' : cTri k₁ = cTri k₂ := htri
      have hk : k₁ = k₂ := by
        by_contra hne
        have hmem : cyc k₂ ∈ cTri k₁ := htri'.symm ▸ (by simp [cTri])
        simp only [cTri, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · exact hcyc_ne _ h1
        · exact hne (hcyc_inj h2).symm
        · have hk2 : k₂ = nxt k₁ := hcyc_inj h3
          subst hk2
          have hmem2 : cyc (nxt (nxt k₁)) ∈ cTri k₁ := htri' ▸ (by simp [cTri])
          simp only [cTri, Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h1 | h2 | h3
          · exact hcyc_ne _ h1
          · have h2' : prv (nxt k₁) = nxt (nxt k₁) := (hpn k₁).trans (hcyc_inj h2).symm
            exact fin_prev_ne_next hd (nxt k₁) (congrArg Fin.val h2')
          · exact fin_next_ne_self hd (nxt k₁) (congrArg Fin.val (hcyc_inj h3))
      subst hk; exact absurd rfl hv

private lemma doubleMap_V {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) : (doubleMap hS).V = 2 * m := by
  have hfib : ∀ u : Fin m, (Finset.univ.filter fun x : (doubleMap hS).Vert => doubleProj hS x = u).card = 2 := by
    intro u
    obtain ⟨⟨x₁, x₂, hne, hiff⟩, _, _⟩ := doubleMap_fiber_two hS u
    have hset : (Finset.univ.filter fun x : (doubleMap hS).Vert => doubleProj hS x = u) = {x₁, x₂} := by
      ext x; simp [hiff]
    rw [hset, Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := doubleProj hS)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [DartMap.V, numCycles_eq_card, hsum]
  ring

private lemma doubleMap_not_connected {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) : ¬ (doubleMap hS).graph.Connected := by
  intro hconn
  obtain ⟨u₀⟩ := hS.2.2.1.nonempty
  obtain ⟨d, hd, cyc, _, hcyc_ne, hlink⟩ := hS.2.1 u₀
  let t₀ : Finset (Fin m) := {u₀, cyc ⟨0, by omega⟩, cyc ⟨1 % d, Nat.mod_lt _ (by omega)⟩}
  have ht₀ : t₀ ∈ S := ((hlink t₀).mpr ⟨⟨0, by omega⟩, rfl⟩).1
  let f₀ : Flag S := ⟨(t₀, u₀, cyc ⟨0, by omega⟩), ht₀, by simp [t₀], by simp [t₀], (hcyc_ne _).symm⟩
  have hle := (doubleMap hS).euler_le_two ⟨⟨f₀⟩, hconn⟩
  rw [doubleMap_V hS, doubleMap_F hS, doubleMap_E hS] at hle
  have heuler := hS.2.2.2
  omega

private lemma doubleMap_lift_adj {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) {x : (doubleMap hS).Vert} {v : Fin m}
    (hadj : (oneSkeleton S).Adj (doubleProj hS x) v) :
    ∃ y : (doubleMap hS).Vert, (doubleMap hS).graph.Adj x y ∧ doubleProj hS y = v := by
  set u := doubleProj hS x
  obtain ⟨huv, t, ht, hu, hv⟩ := hadj
  let f₁ : Flag S := ⟨(t, u, v), ht, hu, hv, huv⟩
  let t' := otherTri hS ht hu hv huv
  have ht' := otherTri_spec hS ht hu hv huv
  let f₂ : Flag S := ⟨(t', u, v), ht'.1, ht'.2.2.1, ht'.2.2.2, huv⟩
  obtain ⟨⟨x₁, x₂, hne12, hiff⟩, hdiff_tri, _⟩ := doubleMap_fiber_two hS u
  have hsrc_ne : (doubleMap hS).src f₁ ≠ (doubleMap hS).src f₂ :=
    hdiff_tri f₁ f₂ rfl rfl rfl ht'.2.1.symm
  have hx_eq : x = (doubleMap hS).src f₁ ∨ x = (doubleMap hS).src f₂ := by
    have h1 := (hiff ((doubleMap hS).src f₁)).mp rfl
    have h2 := (hiff ((doubleMap hS).src f₂)).mp rfl
    have hx := (hiff x).mp rfl
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hsrc_ne
    · rcases hx with hx | hx <;> [exact Or.inl (hx.trans h1.symm); exact Or.inr (hx.trans h2.symm)]
    · rcases hx with hx | hx <;> [exact Or.inr (hx.trans h2.symm); exact Or.inl (hx.trans h1.symm)]
    · exact absurd (h1.trans h2.symm) hsrc_ne
  rcases hx_eq with hx1 | hx2
  · refine ⟨(doubleMap hS).dst f₁, ⟨fun h => huv (congrArg (doubleProj hS) (hx1.symm.trans h)), f₁, hx1.symm, rfl⟩, rfl⟩
  · refine ⟨(doubleMap hS).dst f₂, ⟨fun h => huv (congrArg (doubleProj hS) (hx2.symm.trans h)), f₂, hx2.symm, rfl⟩, rfl⟩

private lemma doubleMap_lift_walk {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) {u v : Fin m} :
    ∀ (w : (oneSkeleton S).Walk u v) (x : (doubleMap hS).Vert), doubleProj hS x = u →
      ∃ y : (doubleMap hS).Vert, (doubleMap hS).graph.Reachable x y ∧ doubleProj hS y = v
  | .nil, x, hxu => ⟨x, SimpleGraph.Reachable.refl x, hxu⟩
  | .cons hab w', x, hxu =>
    let ⟨z, hxz, hz⟩ := doubleMap_lift_adj hS (hxu.symm ▸ hab)
    let ⟨y, hzy, hy⟩ := doubleMap_lift_walk hS w' z hz
    ⟨y, hxz.reachable.trans hzy, hy⟩

/-- Extract an oriented genus-0 simple triangulation DartMap from `IsSphereTriangulation m S`. -/
private theorem exists_oriented_triangulation {m : ℕ} {S : Finset (Finset (Fin m))}
    (hS : IsSphereTriangulation m S) {outer : Finset (Fin m)} (houter : outer ∈ S) :
    ∃ (D : Type) (_ : Fintype D) (M : DartMap D) (d₀ : D)
      (eV : M.Vert ≃ Fin m) (eF : M.Face ≃ {t : Finset (Fin m) // t ∈ S}),
      M.IsTriangulation ∧ 3 ≤ M.V ∧
      (eF (M.face d₀)).1 = outer ∧
      (∀ u v : M.Vert, M.graph.Adj u v ↔ (oneSkeleton S).Adj (eV u) (eV v)) ∧
      (∀ (v : M.Vert) (f : M.Face), M.incident v f ↔ eV v ∈ (eF f).1) := by
  obtain ⟨a₀, b₀, c₀, hab₀, _, _, houter_eq⟩ := card_three_eq (hS.1 outer houter)
  let f₀ : Flag S := ⟨(outer, a₀, b₀), houter, by simp [houter_eq], by simp [houter_eq], hab₀⟩
  let x₀ : (doubleMap hS).Vert := (doubleMap hS).src f₀
  -- Every vertex `u : Fin m` has a UNIQUE lift in the connected component of `x₀`.
  have huniq_lift : ∀ u : Fin m, ∃! x : (doubleMap hS).Vert,
      doubleProj hS x = u ∧ (doubleMap hS).graph.Reachable x₀ x := by
    intro u
    obtain ⟨w⟩ := hS.2.2.1 (doubleProj hS x₀) u
    obtain ⟨x, hxR, hxu⟩ := doubleMap_lift_walk hS w x₀ rfl
    refine ⟨x, ⟨hxu, hxR⟩, ?_⟩
    intro y ⟨hyu, hyR⟩
    by_contra hxy
    -- If both lifts of `u` lie in the component of `x₀`, then `doubleMap hS` is connected!
    apply doubleMap_not_connected hS
    have : Nonempty (doubleMap hS).Vert := ⟨x₀⟩
    refine ⟨fun z₁ z₂ => ?_⟩
    suffices hreach : ∀ z : (doubleMap hS).Vert, (doubleMap hS).graph.Reachable x₀ z from
      (hreach z₁).symm.trans (hreach z₂)
    intro z
    obtain ⟨wz⟩ := hS.2.2.1 (doubleProj hS z) u
    obtain ⟨z', hzz', hz'u⟩ := doubleMap_lift_walk hS wz z rfl
    obtain ⟨⟨p₁, p₂, _, hiff⟩, _, _⟩ := doubleMap_fiber_two hS u
    have hx_p := (hiff x).mp hxu
    have hy_p := (hiff y).mp hyu
    have hz'_p := (hiff z').mp hz'u
    have hz'_eq : z' = x ∨ z' = y := by
      rcases hx_p with rfl | rfl <;> rcases hy_p with h | h
      · exact absurd h hxy
      · subst h; exact hz'_p
      · subst h; exact hz'_p.symm
      · exact absurd h hxy
    rcases hz'_eq with rfl | rfl
    · exact hxR.trans hzz'.symm
    · exact hyR.trans hzz'.symm
  -- Define restricted dart set `D₁` on the component of `x₀`.
  let D₁ : Type := {f : Flag S // (doubleMap hS).graph.Reachable x₀ ((doubleMap hS).src f)}
  have hα_mem : ∀ f : D₁, (doubleMap hS).graph.Reachable x₀ ((doubleMap hS).src ((doubleMap hS).α f.1)) := by
    intro f
    exact f.2.trans ((doubleMap hS).reachable_src_dst f.1)
  have hσ_mem : ∀ f : D₁, (doubleMap hS).graph.Reachable x₀ ((doubleMap hS).src ((doubleMap hS).σ f.1)) := by
    intro f
    simpa only [(doubleMap hS).src_σ] using f.2
  let M₁ : DartMap D₁ :=
    { α :=
        { toFun := fun f => ⟨(doubleMap hS).α f.1, hα_mem f⟩
          invFun := fun f => ⟨(doubleMap hS).α f.1, hα_mem f⟩
          left_inv := fun f => Subtype.ext ((doubleMap hS).α_sq f.1)
          right_inv := fun f => Subtype.ext ((doubleMap hS).α_sq f.1) }
      σ :=
        { toFun := fun f => ⟨(doubleMap hS).σ f.1, hσ_mem f⟩
          invFun := fun f => ⟨(doubleMap hS).σ⁻¹ f.1, by
            have := f.2
            have hsrc : (doubleMap hS).src ((doubleMap hS).σ⁻¹ f.1) = (doubleMap hS).src f.1 := by
              rw [← (doubleMap hS).src_σ ((doubleMap hS).σ⁻¹ f.1)]; simp
            rw [hsrc]; exact this⟩
          left_inv := fun f => Subtype.ext (Equiv.symm_apply_apply _ f.1)
          right_inv := fun f => Subtype.ext (Equiv.apply_symm_apply _ f.1) }
      α_sq := fun f => Subtype.ext ((doubleMap hS).α_sq f.1)
      α_ne := fun f h => (doubleMap hS).α_ne f.1 (congrArg Subtype.val h) }
  have hσ_pow : ∀ (k : ℕ) (f : D₁), ((M₁.σ ^ k) f).1 = ((doubleMap hS).σ ^ k) f.1 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro f; rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl
  have hφ_val : ∀ f : D₁, (M₁.φ f).1 = (doubleMap hS).φ f.1 := fun _ => rfl
  have hφ_pow : ∀ (k : ℕ) (f : D₁), ((M₁.φ ^ k) f).1 = ((doubleMap hS).φ ^ k) f.1 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro f; rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl
  have hφ_cube : ∀ f : D₁, (M₁.φ ^ 3) f = f := by
    intro f
    apply Subtype.ext
    rw [hφ_pow, doubleMap_φ]
    exact doublePhiFun_cube hS f.1
  -- Vertex bijection `eV : M₁.Vert ≃ Fin m`.
  let projV₁ : M₁.Vert → Fin m := Quotient.lift (fun f : D₁ => f.1.1.2.1) (by
    intro a b hab
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M₁.σ a b).mp hab
    have hk' : ((doubleMap hS).σ ^ k) a.1 = b.1 := (hσ_pow k a).symm.trans (congrArg Subtype.val hk)
    exact doubleProj_src hS a.1 ▸ doubleProj_src hS b.1 ▸
      congrArg (doubleProj hS) ((toOrbit_eq_iff _ a.1 b.1).mpr ((sameCycle_iff_exists_pow _ a.1 b.1).mpr ⟨k, hk'⟩)))
  have hprojV₁_bij : Function.Bijective projV₁ := by
    constructor
    · intro v₁ v₂ hv
      induction v₁ using Quotient.ind with
      | _ a =>
        induction v₂ using Quotient.ind with
        | _ b =>
          change a.1.1.2.1 = b.1.1.2.1 at hv
          have hsrc_eq : (doubleMap hS).src a.1 = (doubleMap hS).src b.1 := by
            have h1 := (huniq_lift a.1.1.2.1).choose_spec.2 ((doubleMap hS).src a.1) ⟨rfl, a.2⟩
            have h2 := (huniq_lift a.1.1.2.1).choose_spec.2 ((doubleMap hS).src b.1) ⟨hv.symm, b.2⟩
            exact h1.trans h2.symm
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow _ a.1 b.1).mp ((toOrbit_eq_iff _ _ _).mp hsrc_eq)
          exact (toOrbit_eq_iff M₁.σ a b).mpr ((sameCycle_iff_exists_pow M₁.σ a b).mpr
            ⟨k, Subtype.ext ((hσ_pow k a).trans hk)⟩)
    · intro u
      obtain ⟨x, ⟨hxu, hxR⟩, _⟩ := huniq_lift u
      induction x using Quotient.ind with
      | _ f =>
        exact ⟨M₁.src ⟨f, hxR⟩, hxu⟩
  let eV : M₁.Vert ≃ Fin m := Equiv.ofBijective projV₁ hprojV₁_bij
  have heV_src : ∀ f : D₁, eV (M₁.src f) = f.1.1.2.1 := fun _ => rfl
  have heV_dst : ∀ f : D₁, eV (M₁.dst f) = f.1.1.2.2 := fun _ => rfl
  -- Face bijection `eF : M₁.Face ≃ {t // t ∈ S}`.
  let projF₁ : M₁.Face → {t : Finset (Fin m) // t ∈ S} :=
    Quotient.lift (fun f : D₁ => ⟨f.1.1.1, f.1.2.1⟩) (by
      intro a b hab
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M₁.φ a b).mp hab
      have hk' : ((doubleMap hS).φ ^ k) a.1 = b.1 := (hφ_pow k a).symm.trans (congrArg Subtype.val hk)
      have htri : ∀ (n : ℕ) (f : Flag S), (((doubleMap hS).φ ^ n) f).1.1 = f.1.1 := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro f
          rw [pow_succ', Equiv.Perm.mul_apply]
          have h1 : ((doubleMap hS).φ (((doubleMap hS).φ ^ n) f)).1.1 = (((doubleMap hS).φ ^ n) f).1.1 := by
            rw [doubleMap_φ]; rfl
          rw [h1, ih f]
      exact Subtype.ext ((htri k a.1).symm.trans (congrArg (fun x : Flag S => x.1.1) hk')))
  have hprojF₁_bij : Function.Bijective projF₁ := by
    constructor
    · intro F₁ F₂ hF
      induction F₁ using Quotient.ind with
      | _ a =>
        induction F₂ using Quotient.ind with
        | _ b =>
          have ht_eq : a.1.1.1 = b.1.1.1 := congrArg Subtype.val hF
          -- Rotate `b` along `M₁.φ` until its first vertex matches `a.1.1.2.1`.
          have ha_mem : a.1.1.2.1 ∈ b.1.1.1 := ht_eq ▸ a.1.2.2.1
          let b1 := M₁.φ b
          let b2 := M₁.φ (M₁.φ b)
          have hb1_tri : b1.1.1.1 = b.1.1.1 := by dsimp [b1]; rw [hφ_val, doubleMap_φ]; rfl
          have hb2_tri : b2.1.1.1 = b.1.1.1 := by dsimp [b2]; rw [hφ_val, hφ_val, doubleMap_φ]; rfl
          have hb1_v : b1.1.1.2.1 = b.1.1.2.2 := by dsimp [b1]; rw [hφ_val, doubleMap_φ]; rfl
          have hb2_v : b2.1.1.2.1 = thirdVert (hS.1 _ b.1.2.1) b.1.2.2.1 b.1.2.2.2.1 b.1.2.2.2.2 := by
            dsimp [b2]; rw [hφ_val, hφ_val, doubleMap_φ]; rfl
          have hb_verts : ∀ z ∈ b.1.1.1, z = b.1.1.2.1 ∨ z = b1.1.1.2.1 ∨ z = b2.1.1.2.1 := by
            intro z hz
            by_cases h1 : z = b.1.1.2.1
            · exact Or.inl h1
            · by_cases h2 : z = b.1.1.2.2
              · exact Or.inr (Or.inl (h2.trans hb1_v.symm))
              · exact Or.inr (Or.inr ((thirdVert_unique (hS.1 _ b.1.2.1) b.1.2.2.1 b.1.2.2.2.1
                  b.1.2.2.2.2 hz h1 h2).trans hb2_v.symm))
          have hrot : ∃ c : D₁, M₁.face c = M₁.face b ∧ c.1.1.1 = a.1.1.1 ∧ c.1.1.2.1 = a.1.1.2.1 := by
            rcases hb_verts a.1.1.2.1 ha_mem with h1 | h2 | h3
            · exact ⟨b, rfl, ht_eq.symm, h1.symm⟩
            · exact ⟨b1, M₁.face_φ b, hb1_tri.trans ht_eq.symm, h2.symm⟩
            · exact ⟨b2, by rw [show b2 = M₁.φ (M₁.φ b) from rfl, M₁.face_φ, M₁.face_φ],
                hb2_tri.trans ht_eq.symm, h3.symm⟩
          obtain ⟨c, hfc, hctri, hcu⟩ := hrot
          -- Now `a` and `c` are both in `D₁`, same triangle and same source vertex `u`, so same target!
          have hcv : c.1.1.2.2 = a.1.1.2.2 := by
            by_contra hne
            have hdiff := (doubleMap_fiber_two hS a.1.1.2.1).2.2 c.1 a.1 hcu rfl hctri hne
            have hsame : (doubleMap hS).src c.1 = (doubleMap hS).src a.1 := by
              have h1 := (huniq_lift a.1.1.2.1).choose_spec.2 ((doubleMap hS).src c.1) ⟨hcu, c.2⟩
              have h2 := (huniq_lift a.1.1.2.1).choose_spec.2 ((doubleMap hS).src a.1) ⟨rfl, a.2⟩
              exact h1.trans h2.symm
            exact hdiff hsame
          have hac : c = a := Subtype.ext (Subtype.ext (Prod.ext hctri (Prod.ext hcu hcv)))
          rw [← hac]
          exact hfc
    · rintro ⟨t, ht⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_three_eq (hS.1 t ht)
      let f₁ : Flag S := ⟨({a, b, c}, a, b), ht, by simp, by simp, hab⟩
      let f₂ : Flag S := ⟨({a, b, c}, a, c), ht, by simp, by simp, hac⟩
      have hne12 : (doubleMap hS).src f₁ ≠ (doubleMap hS).src f₂ :=
        (doubleMap_fiber_two hS a).2.2 f₁ f₂ rfl rfl rfl hbc
      obtain ⟨x, ⟨hxa, hxR⟩, _⟩ := huniq_lift a
      obtain ⟨⟨p₁, p₂, _, hiff⟩, _, _⟩ := doubleMap_fiber_two hS a
      have h1 := (hiff ((doubleMap hS).src f₁)).mp rfl
      have h2 := (hiff ((doubleMap hS).src f₂)).mp rfl
      have hx := (hiff x).mp hxa
      have hmem : (doubleMap hS).graph.Reachable x₀ ((doubleMap hS).src f₁) ∨
          (doubleMap hS).graph.Reachable x₀ ((doubleMap hS).src f₂) := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne12
        · rcases hx with hx | hx
          · exact Or.inl (by rw [h1, ← hx]; exact hxR)
          · exact Or.inr (by rw [h2, ← hx]; exact hxR)
        · rcases hx with hx | hx
          · exact Or.inr (by rw [h2, ← hx]; exact hxR)
          · exact Or.inl (by rw [h1, ← hx]; exact hxR)
        · exact absurd (h1.trans h2.symm) hne12
      rcases hmem with hr | hr
      · exact ⟨M₁.face ⟨f₁, hr⟩, rfl⟩
      · exact ⟨M₁.face ⟨f₂, hr⟩, rfl⟩
  let eF : M₁.Face ≃ {t : Finset (Fin m) // t ∈ S} := Equiv.ofBijective projF₁ hprojF₁_bij
  -- Check `M₁.V = m`, `M₁.F = S.card`, `Fintype.card D₁ = 3 * S.card`.
  have hM₁_V : M₁.V = m := by
    rw [DartMap.V, numCycles_eq_card, Fintype.card_congr eV, Fintype.card_fin]
  have hM₁_F : M₁.F = S.card := by
    rw [DartMap.F, numCycles_eq_card, Fintype.card_congr eF, Fintype.card_coe]
  have hD₁_card : Fintype.card D₁ = 3 * S.card := by
    have hcard_orb : ∀ F : M₁.Face,
        (Finset.univ.filter fun f : D₁ => M₁.face f = F).card = 3 := by
      intro F
      induction F using Quotient.ind with
      | _ d =>
        change (Finset.univ.filter fun f : D₁ => M₁.face f = M₁.face d).card = 3
        have hset : (Finset.univ.filter fun f : D₁ => M₁.face f = M₁.face d) =
            {d, M₁.φ d, M₁.φ (M₁.φ d)} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hf
            obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M₁.φ d f).mp ((toOrbit_eq_iff _ f d).mp hf).symm
            have hpow3 : ∀ q : ℕ, (M₁.φ ^ (3 * q)) d = d := by
              intro q; induction q with
              | zero => simp
              | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hφ_cube, ih]
            have hmod : (M₁.φ ^ (k % 3)) d = f := by
              rw [← hk]
              conv_rhs => rw [← Nat.div_add_mod k 3, add_comm, pow_add, Equiv.Perm.mul_apply, hpow3]
            have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
            interval_cases (k % 3)
            · exact Or.inl hmod.symm
            · exact Or.inr (Or.inl hmod.symm)
            · exact Or.inr (Or.inr hmod.symm)
          · rintro (rfl | rfl | rfl)
            · rfl
            · exact M₁.face_φ d
            · rw [M₁.face_φ, M₁.face_φ]
        rw [hset]
        have h12 : d ≠ M₁.φ d := fun h =>
          d.1.2.2.2.2 (congrArg (fun x : D₁ => x.1.1.2.1) h)
        have h13 : d ≠ M₁.φ (M₁.φ d) := fun h => by
          have h2v : (M₁.φ (M₁.φ d)).1.1.2.1 =
              thirdVert (hS.1 d.1.1.1 d.1.2.1) d.1.2.2.1 d.1.2.2.2.1 d.1.2.2.2.2 := by
            rw [hφ_val, hφ_val, doubleMap_φ]; rfl
          exact (thirdVert_spec (hS.1 d.1.1.1 d.1.2.1) d.1.2.2.1 d.1.2.2.2.1 d.1.2.2.2.2).2.1
            (h2v.symm.trans (congrArg (fun x : D₁ => x.1.1.2.1) h).symm)
        have h23 : M₁.φ d ≠ M₁.φ (M₁.φ d) := fun h => h12 (M₁.φ.injective h)
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := M₁.face)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp only [hcard_orb, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    rw [hsum, ← numCycles_eq_card, ← DartMap.F, hM₁_F]
    ring
  have hM₁_E : 2 * M₁.E = 3 * S.card := by
    rw [M₁.two_mul_E, hD₁_card]
  have hM₁_euler : M₁.V + M₁.F = M₁.E + 2 := by
    have heuler := hS.2.2.2
    omega
  -- Graph isomorphism `M₁.graph.Adj ↔ (oneSkeleton S).Adj`.
  have hadj_iff : ∀ u v : M₁.Vert, M₁.graph.Adj u v ↔ (oneSkeleton S).Adj (eV u) (eV v) := by
    intro u v
    constructor
    · rintro ⟨hne, d, rfl, rfl⟩
      exact ⟨fun h => hne (eV.injective h), d.1.1.1, d.1.2.1, d.1.2.2.1, d.1.2.2.2.1⟩
    · rintro ⟨hne, t, ht, hu, hv⟩
      obtain ⟨x, ⟨hxu, hxR⟩, huniq_x⟩ := huniq_lift (eV u)
      have hhadj : (oneSkeleton S).Adj (doubleProj hS x) (eV v) := by
        rw [hxu]; exact ⟨hne, t, ht, hu, hv⟩
      obtain ⟨y, ⟨_, f, hf1, hf2⟩, hyv⟩ := doubleMap_lift_adj hS hhadj
      have hfR : (doubleMap hS).graph.Reachable x₀ ((doubleMap hS).src f) := by
        rw [hf1]; exact hxR
      let fd : D₁ := ⟨f, hfR⟩
      have hsrc_u : M₁.src fd = u := eV.injective (by rw [heV_src]; exact (doubleProj_src hS f).symm.trans (hf1 ▸ hxu))
      have hdst_v : M₁.dst fd = v := eV.injective (by
        rw [heV_dst]
        have : doubleProj hS ((doubleMap hS).dst f) = f.1.2.2 := rfl
        rw [← this, hf2, hyv])
      exact ⟨fun h => hne (congrArg eV h), fd, hsrc_u, hdst_v⟩
  have hM₁_conn : M₁.IsConnected := by
    have : Nonempty M₁.Vert := ⟨M₁.src ⟨f₀, SimpleGraph.Reachable.refl x₀⟩⟩
    refine ⟨⟨⟨f₀, SimpleGraph.Reachable.refl x₀⟩⟩, ⟨fun u v => ?_⟩⟩
    obtain ⟨w⟩ := hS.2.2.1 (eV u) (eV v)
    generalize ha : eV u = a at w
    generalize hb : eV v = b at w
    induction w generalizing u v with
    | nil =>
      have : u = v := eV.injective (ha.trans hb.symm)
      subst this; exact SimpleGraph.Reachable.refl u
    | @cons p q r hpq _ ih =>
      subst ha
      have hstep : M₁.graph.Adj u (eV.symm q) :=
        (hadj_iff u (eV.symm q)).mpr (by simpa using hpq)
      exact hstep.reachable.trans (ih (eV.symm q) v (by simp) hb)
  have hM₁_simple : M₁.IsSimple := by
    refine ⟨fun d h => d.1.2.2.2.2 (congrArg eV h), fun d₁ d₂ hs hd => ?_⟩
    have hu : d₁.1.1.2.1 = d₂.1.1.2.1 := congrArg eV hs
    have hv : d₁.1.1.2.2 = d₂.1.1.2.2 := congrArg eV hd
    have htri : d₁.1.1.1 = d₂.1.1.1 := by
      by_contra hne
      have hdiff := (doubleMap_fiber_two hS d₁.1.1.2.1).2.1 d₁.1 d₂.1 rfl hu.symm hv hne
      have hsame : (doubleMap hS).src d₁.1 = (doubleMap hS).src d₂.1 := by
        have h1 := (huniq_lift d₁.1.1.2.1).choose_spec.2 ((doubleMap hS).src d₁.1) ⟨rfl, d₁.2⟩
        have h2 := (huniq_lift d₁.1.1.2.1).choose_spec.2 ((doubleMap hS).src d₂.1) ⟨hu.symm, d₂.2⟩
        exact h1.trans h2.symm
      exact hdiff hsame
    exact Subtype.ext (Subtype.ext (Prod.ext htri (Prod.ext hu hv)))
  have hV3 : 3 ≤ M₁.V := by
    rw [hM₁_V]
    obtain ⟨u₀⟩ := hS.2.2.1.nonempty
    obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, _⟩ := hS.2.1 u₀
    have hcard : (Finset.univ.image cyc).card = d := by
      rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin]
    have hle : (Finset.univ.image cyc).card ≤ m := by
      simpa using Finset.card_le_univ (Finset.univ.image cyc)
    omega
  have hinc_iff : ∀ (v : M₁.Vert) (f : M₁.Face), M₁.incident v f ↔ eV v ∈ (eF f).1 := by
    intro v f
    constructor
    · rintro ⟨d, rfl, rfl⟩
      exact d.1.2.2.1
    · intro hmem
      induction f using Quotient.ind with
      | _ d =>
        change eV v ∈ d.1.1.1 at hmem
        by_cases h1 : eV v = d.1.1.2.1
        · exact ⟨d, eV.injective h1.symm, rfl⟩
        · by_cases h2 : eV v = d.1.1.2.2
          · exact ⟨M₁.φ d, eV.injective h2.symm, M₁.face_φ d⟩
          · have h3 : eV v = thirdVert (hS.1 _ d.1.2.1) d.1.2.2.1 d.1.2.2.2.1 d.1.2.2.2.2 :=
              thirdVert_unique (hS.1 _ d.1.2.1) d.1.2.2.1 d.1.2.2.2.1 d.1.2.2.2.2 hmem h1 h2
            have hsrc2 : eV (M₁.src (M₁.φ (M₁.φ d))) =
                thirdVert (hS.1 _ d.1.2.1) d.1.2.2.1 d.1.2.2.2.1 d.1.2.2.2.2 := by
              rw [heV_src, hφ_val, hφ_val, doubleMap_φ]; rfl
            exact ⟨M₁.φ (M₁.φ d), eV.injective (hsrc2.trans h3.symm), by rw [M₁.face_φ, M₁.face_φ]; rfl⟩
  exact ⟨D₁, inferInstance, M₁, ⟨f₀, SimpleGraph.Reachable.refl x₀⟩, eV, eF,
    ⟨⟨hM₁_conn, hM₁_euler⟩, hM₁_simple, hφ_cube⟩, hV3, rfl, hadj_iff, hinc_iff⟩

end PartA

-- ============================================================================
-- Clean factored Part B
-- ============================================================================

private def orient2d (a b c : E2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma continuous_orient2d_left (b c : E2) : Continuous (fun q : E2 => orient2d q b c) := by
  unfold orient2d
  have h0 : Continuous (fun q : E2 => q 0) := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun q : E2 => q 1) := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  exact ((continuous_const.sub h0).mul (continuous_const.sub h1)).sub
    ((continuous_const.sub h1).mul (continuous_const.sub h0))

private lemma continuous_orient2d_mid (a c : E2) : Continuous (fun q : E2 => orient2d a q c) := by
  unfold orient2d
  have h0 : Continuous (fun q : E2 => q 0) := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun q : E2 => q 1) := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  exact ((h0.sub continuous_const).mul continuous_const).sub
    ((h1.sub continuous_const).mul continuous_const)

private lemma continuous_orient2d_right (a b : E2) : Continuous (fun q : E2 => orient2d a b q) := by
  unfold orient2d
  have h0 : Continuous (fun q : E2 => q 0) := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun q : E2 => q 1) := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  exact (continuous_const.mul (h1.sub continuous_const)).sub
    (continuous_const.mul (h0.sub continuous_const))

private lemma orient2d_sum (a b c q : E2) :
    orient2d q b c + orient2d a q c + orient2d a b q = orient2d a b c := by
  unfold orient2d; ring

private lemma orient2d_reconstruct (a b c q : E2) (hD : orient2d a b c ≠ 0) :
    (orient2d q b c / orient2d a b c) • a +
    (orient2d a q c / orient2d a b c) • b +
    (orient2d a b q / orient2d a b c) • c = q := by
  apply PiLp.ext; intro i
  fin_cases i
  · change (orient2d q b c / orient2d a b c) * a 0 + (orient2d a q c / orient2d a b c) * b 0 +
      (orient2d a b q / orient2d a b c) * c 0 = q 0
    field_simp [hD]; unfold orient2d; ring
  · change (orient2d q b c / orient2d a b c) * a 1 + (orient2d a q c / orient2d a b c) * b 1 +
      (orient2d a b q / orient2d a b c) * c 1 = q 1
    field_simp [hD]; unfold orient2d; ring

private lemma orient2d_bary_unique (a b c q : E2) (α β γ : ℝ)
    (hsum : α + β + γ = 1) (hq : α • a + β • b + γ • c = q) :
    orient2d q b c = α * orient2d a b c ∧
    orient2d a q c = β * orient2d a b c ∧
    orient2d a b q = γ * orient2d a b c := by
  have h0 : q 0 = α * a 0 + β * b 0 + γ * c 0 := by
    have := congrArg (fun v : E2 => v 0) hq; simpa using this.symm
  have h1 : q 1 = α * a 1 + β * b 1 + γ * c 1 := by
    have := congrArg (fun v : E2 => v 1) hq; simpa using this.symm
  have hγ : γ = 1 - α - β := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> (unfold orient2d; rw [h0, h1, hγ]; ring)

private lemma orient2d_affine_combo (a b c q r : E2) (s : ℝ) :
    orient2d ((1 - s) • q + s • r) b c = (1 - s) * orient2d q b c + s * orient2d r b c ∧
    orient2d a ((1 - s) • q + s • r) c = (1 - s) * orient2d a q c + s * orient2d a r c ∧
    orient2d a b ((1 - s) • q + s • r) = (1 - s) * orient2d a b q + s * orient2d a b r := by
  have h0 : ((1 - s) • q + s • r) 0 = (1 - s) * q 0 + s * r 0 := rfl
  have h1 : ((1 - s) • q + s • r) 1 = (1 - s) * q 1 + s * r 1 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> (unfold orient2d; rw [h0, h1]; ring)

private def triSet (a b c : E2) : Set E2 :=
  {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • a + β • b + γ • c = q}

private def triOpen (a b c : E2) : Set E2 :=
  {q | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ α • a + β • b + γ • c = q}

private lemma mem_triSet_iff {a b c q : E2} (hD : orient2d a b c ≠ 0) :
    q ∈ triSet a b c ↔
      0 ≤ orient2d q b c / orient2d a b c ∧
      0 ≤ orient2d a q c / orient2d a b c ∧
      0 ≤ orient2d a b q / orient2d a b c := by
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    obtain ⟨h1, h2, h3⟩ := orient2d_bary_unique a b c _ α β γ hsum rfl
    rw [h1, h2, h3, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD,
      mul_div_cancel_right₀ _ hD]
    exact ⟨hα, hβ, hγ⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨_, _, _, h1, h2, h3, ?_, orient2d_reconstruct a b c q hD⟩
    rw [← add_div, ← add_div, orient2d_sum, div_self hD]

private lemma mem_triOpen_iff {a b c q : E2} (hD : orient2d a b c ≠ 0) :
    q ∈ triOpen a b c ↔
      0 < orient2d q b c / orient2d a b c ∧
      0 < orient2d a q c / orient2d a b c ∧
      0 < orient2d a b q / orient2d a b c := by
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    obtain ⟨h1, h2, h3⟩ := orient2d_bary_unique a b c _ α β γ hsum rfl
    rw [h1, h2, h3, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD,
      mul_div_cancel_right₀ _ hD]
    exact ⟨hα, hβ, hγ⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨_, _, _, h1, h2, h3, ?_, orient2d_reconstruct a b c q hD⟩
    rw [← add_div, ← add_div, orient2d_sum, div_self hD]

private lemma isOpen_triOpen {a b c : E2} (hD : orient2d a b c ≠ 0) : IsOpen (triOpen a b c) := by
  have heq : triOpen a b c =
      {q | 0 < orient2d q b c / orient2d a b c} ∩
      ({q | 0 < orient2d a q c / orient2d a b c} ∩
       {q | 0 < orient2d a b q / orient2d a b c}) := by
    ext q; exact mem_triOpen_iff hD
  rw [heq]
  exact (isOpen_lt continuous_const ((continuous_orient2d_left b c).div_const _)).inter
    ((isOpen_lt continuous_const ((continuous_orient2d_mid a c).div_const _)).inter
     (isOpen_lt continuous_const ((continuous_orient2d_right a b).div_const _)))

private lemma segment_exit_tri {a b c q r : E2} (hD : orient2d a b c ≠ 0)
    (hq : q ∈ triOpen a b c) (hr : r ∉ triSet a b c) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      let p := (1 - s) • q + s • r
      p ∈ triSet a b c ∧ p ∉ triOpen a b c := by
  obtain ⟨qa, qb, qc⟩ := (mem_triOpen_iff hD).mp hq
  set ra := orient2d r b c / orient2d a b c
  set rb := orient2d a r c / orient2d a b c
  set rc := orient2d a b r / orient2d a b c
  have hnot : ¬ (0 ≤ ra ∧ 0 ≤ rb ∧ 0 ≤ rc) := fun h => hr ((mem_triSet_iff hD).mpr h)
  let cand (l m : ℝ) : ℝ := if m < 0 then l / (l - m) else 2
  have hcand_pos : ∀ l m : ℝ, 0 < l → 0 < cand l m := by
    intro l m hl; dsimp only [cand]; split_ifs with hm
    · exact div_pos hl (by linarith)
    · norm_num
  have hcand_lt : ∀ l m : ℝ, 0 < l → m < 0 → cand l m < 1 := by
    intro l m hl hm; dsimp only [cand]; rw [if_pos hm, div_lt_one (by linarith)]; linarith
  set s := min (cand (orient2d q b c / orient2d a b c) ra)
    (min (cand (orient2d a q c / orient2d a b c) rb)
         (cand (orient2d a b q / orient2d a b c) rc))
  have hs_pos : 0 < s :=
    lt_min (hcand_pos _ _ qa) (lt_min (hcand_pos _ _ qb) (hcand_pos _ _ qc))
  have hs_lt1 : s < 1 := by
    by_cases hra : ra < 0
    · exact lt_of_le_of_lt (min_le_left _ _) (hcand_lt _ _ qa hra)
    · by_cases hrb : rb < 0
      · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (hcand_lt _ _ qb hrb)
      · have hrc : rc < 0 := by
          push Not at hra hrb hnot; exact hnot hra hrb
        exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (hcand_lt _ _ qc hrc)
  have hnonneg : ∀ (l m : ℝ), 0 < l → s ≤ cand l m → 0 ≤ (1 - s) * l + s * m := by
    intro l m hl hs
    dsimp only [cand] at hs
    split_ifs at hs with hm
    · have hden : 0 < l - m := by linarith
      have h1 : s * (l - m) ≤ l := (le_div_iff₀ hden).mp hs
      linarith
    · push Not at hm; nlinarith
  obtain ⟨hca, hcb, hcc⟩ := orient2d_affine_combo a b c q r s
  have hpa : orient2d ((1 - s) • q + s • r) b c / orient2d a b c =
      (1 - s) * (orient2d q b c / orient2d a b c) + s * ra := by
    rw [hca, add_div, mul_div_assoc, mul_div_assoc]
  have hpb : orient2d a ((1 - s) • q + s • r) c / orient2d a b c =
      (1 - s) * (orient2d a q c / orient2d a b c) + s * rb := by
    rw [hcb, add_div, mul_div_assoc, mul_div_assoc]
  have hpc : orient2d a b ((1 - s) • q + s • r) / orient2d a b c =
      (1 - s) * (orient2d a b q / orient2d a b c) + s * rc := by
    rw [hcc, add_div, mul_div_assoc, mul_div_assoc]
  refine ⟨s, hs_pos, hs_lt1, ?_, ?_⟩
  · rw [mem_triSet_iff hD, hpa, hpb, hpc]
    exact ⟨hnonneg _ _ qa (min_le_left _ _),
      hnonneg _ _ qb (le_trans (min_le_right _ _) (min_le_left _ _)),
      hnonneg _ _ qc (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  · rw [mem_triOpen_iff hD, hpa, hpb, hpc]
    rintro ⟨h1, h2, h3⟩
    have hzero : ∀ (l m : ℝ), 0 < l → s = cand l m → (1 - s) * l + s * m = 0 := by
      intro l m hl hs
      dsimp only [cand] at hs
      split_ifs at hs with hm
      · have hden : l - m ≠ 0 := by linarith
        rw [hs]; field_simp [hden]; ring
      · linarith
    rcases min_choice (cand (orient2d q b c / orient2d a b c) ra)
      (min (cand (orient2d a q c / orient2d a b c) rb)
           (cand (orient2d a b q / orient2d a b c) rc)) with hmin | hmin
    · linarith [hzero _ _ qa hmin]
    · rcases min_choice (cand (orient2d a q c / orient2d a b c) rb)
        (cand (orient2d a b q / orient2d a b c) rc) with hmin2 | hmin2
      · linarith [hzero _ _ qb (hmin.trans hmin2)]
      · linarith [hzero _ _ qc (hmin.trans hmin2)]


private def corner (i : Fin 3) : E2 :=
  WithLp.toLp 2 ![if i = 0 then 1 else 0, if i = 1 then 1 else 0]

private structure SchnyderData (m : ℕ) (T : Finset (Finset (Fin m))) (outer : Finset (Fin m)) where
  f : Fin m → Fin 3 → ℝ
  p : Fin m → E2
  hp0 : ∀ v, p v 0 = f v 0
  hp1 : ∀ v, p v 1 = f v 1
  hf_nonneg : ∀ v c, 0 ≤ f v c
  hf_sum : ∀ v, f v 0 + f v 1 + f v 2 = 1
  hface_sep : ∀ t ∈ T, ∀ z ∉ t, ∃ c : Fin 3, ∀ a ∈ t, f a c < f z c
  hedge : ∀ a b z : Fin m, (oneSkeleton (insert outer T)).Adj a b → z ≠ a → z ≠ b →
    ∃ c : Fin 3, f a c < f z c ∧ f b c < f z c
  hframe : ∃ b : Fin 3 ↪ Fin m, Finset.univ.image b = outer ∧
    ∀ i, p (b i) = corner i
  houter_bdry : ∀ {u v : Fin m}, u ∈ outer → v ∈ outer → u ≠ v →
    ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
    let q := s • p u + t • p v
    ¬ (0 < q 0 ∧ 0 < q 1 ∧ q 0 + q 1 < 1)

private lemma schnyder_p_mem {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (D : SchnyderData m T outer) (v : Fin m) : D.p v ∈ stdTriangle := by
  refine ⟨D.hp0 v ▸ D.hf_nonneg v 0, D.hp1 v ▸ D.hf_nonneg v 1, ?_⟩
  rw [D.hp0 v, D.hp1 v]; linarith [D.hf_sum v, D.hf_nonneg v 2]

private lemma schnyder_conv_eq {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (D : SchnyderData m T outer) (s t s' t' : ℝ) (u v x y : Fin m)
    (hst : s + t = 1) (hst' : s' + t' = 1)
    (heq : s • D.p u + t • D.p v = s' • D.p x + t' • D.p y) (c : Fin 3) :
    s * D.f u c + t * D.f v c = s' * D.f x c + t' * D.f y c := by
  have h0 : s * D.f u 0 + t * D.f v 0 = s' * D.f x 0 + t' * D.f y 0 := by
    have := congrArg (fun q : E2 => q 0) heq; simpa [D.hp0] using this
  have h1 : s * D.f u 1 + t * D.f v 1 = s' * D.f x 1 + t' * D.f y 1 := by
    have := congrArg (fun q : E2 => q 1) heq; simpa [D.hp1] using this
  fin_cases c
  · exact h0
  · exact h1
  · have hu := D.hf_sum u; have hv := D.hf_sum v; have hx := D.hf_sum x; have hy := D.hf_sum y
    change s * D.f u 2 + t * D.f v 2 = s' * D.f x 2 + t' * D.f y 2
    have h1' : s * (D.f u 0 + D.f u 1 + D.f u 2) = s := by rw [hu, mul_one]
    have h2' : t * (D.f v 0 + D.f v 1 + D.f v 2) = t := by rw [hv, mul_one]
    have h3' : s' * (D.f x 0 + D.f x 1 + D.f x 2) = s' := by rw [hx, mul_one]
    have h4' : t' * (D.f y 0 + D.f y 1 + D.f y 2) = t' := by rw [hy, mul_one]
    linarith

private lemma schnyder_p_inj {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (hS : IsSphereTriangulation m (insert outer T)) (D : SchnyderData m T outer) :
    Function.Injective D.p := by
  intro u v hp_eq
  by_contra huv
  obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ := hS.2.1 u
  have hex : ∃ a : Fin m, (oneSkeleton (insert outer T)).Adj u a ∧ a ≠ v := by
    have h01 : cyc ⟨0, by omega⟩ ≠ cyc ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hcyc_inj h); dsimp only at this; omega
    by_cases h0 : cyc ⟨0, by omega⟩ ≠ v
    · refine ⟨cyc ⟨0, by omega⟩, ⟨(hcyc_ne _).symm,
        {u, cyc ⟨0, by omega⟩, cyc ⟨1 % d, Nat.mod_lt _ (by omega)⟩},
        ((hlink _).mpr ⟨⟨0, by omega⟩, rfl⟩).1, by simp, by simp⟩, h0⟩
    · push Not at h0
      refine ⟨cyc ⟨1, by omega⟩, ⟨(hcyc_ne _).symm,
        {u, cyc ⟨1, by omega⟩, cyc ⟨2 % d, Nat.mod_lt _ (by omega)⟩},
        ((hlink _).mpr ⟨⟨1, by omega⟩, rfl⟩).1, by simp, by simp⟩,
        fun h1 => h01 (h0.trans h1.symm)⟩
  obtain ⟨a, hua, hav⟩ := hex
  obtain ⟨c, hcu, _⟩ := D.hedge u a v hua (Ne.symm huv) (Ne.symm hav)
  have hfc := schnyder_conv_eq D 1 0 1 0 u u v v (by ring) (by ring) (by simpa using hp_eq) c
  linarith

private lemma schnyder_no_vert {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (hS : IsSphereTriangulation m (insert outer T)) (D : SchnyderData m T outer)
    (u v : Fin m) (huv : (oneSkeleton (insert outer T)).Adj u v)
    (w : Fin m) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    s • D.p u + t • D.p v ≠ D.p w := by
  intro heq
  have hp_inj := schnyder_p_inj hS D
  have hwu : w ≠ u := by
    intro hwu_eq; rw [hwu_eq] at heq
    have h1 : t • (D.p v - D.p u) = 0 := by
      have : s • D.p u + t • D.p v - (s + t) • D.p u = 0 := by rw [hst, one_smul, heq, sub_self]
      rw [add_smul] at this; simpa [smul_sub] using this
    exact huv.ne (hp_inj (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left ht.ne')).symm)
  have hwv : w ≠ v := by
    intro hwv_eq; rw [hwv_eq] at heq
    have h1 : s • (D.p u - D.p v) = 0 := by
      have : s • D.p u + t • D.p v - (s + t) • D.p v = 0 := by rw [hst, one_smul, heq, sub_self]
      rw [add_smul] at this; simpa [smul_sub] using this
    exact huv.ne (hp_inj (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hs.ne')))
  obtain ⟨c, hcu, hcv⟩ := D.hedge u v w huv hwu hwv
  have hfc := schnyder_conv_eq D s t 1 0 u v w w hst (by ring) (by simpa using heq) c
  have h1 : s * D.f u c < s * D.f w c := mul_lt_mul_of_pos_left hcu hs
  have h2 : t * D.f v c < t * D.f w c := mul_lt_mul_of_pos_left hcv ht
  have h3 : (s + t) * D.f w c = D.f w c := by rw [hst, one_mul]
  linarith

private lemma schnyder_disj_edges {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (D : SchnyderData m T outer)
    (u v x y : Fin m)
    (huv : (oneSkeleton (insert outer T)).Adj u v) (hxy : (oneSkeleton (insert outer T)).Adj x y)
    (hne : ({u, v} : Finset (Fin m)) ≠ {x, y})
    (s t s' t' : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hs' : 0 < s') (ht' : 0 < t') (hst' : s' + t' = 1) :
    s • D.p u + t • D.p v ≠ s' • D.p x + t' • D.p y := by
  intro heq
  have hshared : ∀ (a b c : Fin m) (s₁ t₁ s₂ t₂ : ℝ),
      (oneSkeleton (insert outer T)).Adj a b → (oneSkeleton (insert outer T)).Adj a c → b ≠ c →
      0 < s₁ → 0 < t₁ → s₁ + t₁ = 1 → 0 < s₂ → 0 < t₂ → s₂ + t₂ = 1 →
      s₁ • D.p a + t₁ • D.p b = s₂ • D.p a + t₂ • D.p c → False := by
    intro a b c s₁ t₁ s₂ t₂ hab hac hbc hs1 ht1 hst1 hs2 ht2 hst2 heq'
    obtain ⟨c1, h1a, h1b⟩ := D.hedge a b c hab hac.ne.symm hbc.symm
    obtain ⟨c2, h2a, h2c⟩ := D.hedge a c b hac hab.ne.symm hbc
    have he1 := schnyder_conv_eq D s₁ t₁ s₂ t₂ a b a c hst1 hst2 heq' c1
    have he2 := schnyder_conv_eq D s₁ t₁ s₂ t₂ a b a c hst1 hst2 heq' c2
    have hlt1 : t₂ < t₁ := by
      have h1 : t₁ * (D.f b c1 - D.f a c1) = t₂ * (D.f c c1 - D.f a c1) := by
        rw [show s₁ = 1 - t₁ by linarith, show s₂ = 1 - t₂ by linarith] at he1; linarith
      have h2 : t₁ * (D.f b c1 - D.f a c1) < t₁ * (D.f c c1 - D.f a c1) :=
        mul_lt_mul_of_pos_left (by linarith) ht1
      exact lt_of_mul_lt_mul_right (by linarith : t₂ * (D.f c c1 - D.f a c1) < t₁ * (D.f c c1 - D.f a c1)) (by linarith)
    have hlt2 : t₁ < t₂ := by
      have h1 : t₂ * (D.f c c2 - D.f a c2) = t₁ * (D.f b c2 - D.f a c2) := by
        rw [show s₁ = 1 - t₁ by linarith, show s₂ = 1 - t₂ by linarith] at he2; linarith
      have h2 : t₂ * (D.f c c2 - D.f a c2) < t₂ * (D.f b c2 - D.f a c2) :=
        mul_lt_mul_of_pos_left (by linarith) ht2
      exact lt_of_mul_lt_mul_right (by linarith : t₁ * (D.f b c2 - D.f a c2) < t₂ * (D.f b c2 - D.f a c2)) (by linarith)
    linarith
  by_cases hux : u = x
  · subst hux
    exact hshared u v y s t s' t' huv hxy (fun h => hne (by rw [h])) hs ht hst hs' ht' hst' heq
  · by_cases huy : u = y
    · subst huy
      exact hshared u v x s t t' s' huv hxy.symm (fun h => hne (by rw [h, Finset.pair_comm]))
        hs ht hst ht' hs' (by linarith) (by rw [add_comm (t' • D.p u)]; exact heq)
    · by_cases hvx : v = x
      · subst hvx
        exact hshared v u y t s s' t' huv.symm hxy (fun h => hne (by rw [h, Finset.pair_comm]))
          ht hs (by linarith) hs' ht' hst' (by rw [add_comm (t • D.p v)]; exact heq)
      · by_cases hvy : v = y
        · subst hvy
          exact hshared v u x t s t' s' huv.symm hxy.symm (fun h => hne (by rw [h]))
            ht hs (by linarith) ht' hs' (by linarith)
            (by rw [add_comm (t • D.p v), add_comm (t' • D.p v)]; exact heq)
        · obtain ⟨cx, hxu, hxv⟩ := D.hedge u v x huv (Ne.symm hux) (Ne.symm hvx)
          obtain ⟨cy, hyu, hyv⟩ := D.hedge u v y huv (Ne.symm huy) (Ne.symm hvy)
          obtain ⟨cu, hux', huy'⟩ := D.hedge x y u hxy hux huy
          obtain ⟨cv, hvx', hvy'⟩ := D.hedge x y v hxy hvx hvy
          have hcxy : cx ≠ cy := by
            rintro rfl
            have h := schnyder_conv_eq D s t s' t' u v x y hst hst' heq cx
            have hlt_x : s * D.f u cx + t * D.f v cx < D.f x cx := by
              have h1 := mul_lt_mul_of_pos_left hxu hs
              have h2 := mul_lt_mul_of_pos_left hxv ht
              have h3 : (s + t) * D.f x cx = D.f x cx := by rw [hst, one_mul]
              linarith
            have hlt_y : s * D.f u cx + t * D.f v cx < D.f y cx := by
              have h1 := mul_lt_mul_of_pos_left hyu hs
              have h2 := mul_lt_mul_of_pos_left hyv ht
              have h3 : (s + t) * D.f y cx = D.f y cx := by rw [hst, one_mul]
              linarith
            have h5 := mul_lt_mul_of_pos_left hlt_x hs'
            have h6 := mul_lt_mul_of_pos_left hlt_y ht'
            have h7 : (s' + t') * (s * D.f u cx + t * D.f v cx) = s * D.f u cx + t * D.f v cx := by
              rw [hst', one_mul]
            linarith
          have hcuv : cu ≠ cv := by
            rintro rfl
            have h := schnyder_conv_eq D s t s' t' u v x y hst hst' heq cu
            have hlt_u : s' * D.f x cu + t' * D.f y cu < D.f u cu := by
              have h1 := mul_lt_mul_of_pos_left hux' hs'
              have h2 := mul_lt_mul_of_pos_left huy' ht'
              have h3 : (s' + t') * D.f u cu = D.f u cu := by rw [hst', one_mul]
              linarith
            have hlt_v : s' * D.f x cu + t' * D.f y cu < D.f v cu := by
              have h1 := mul_lt_mul_of_pos_left hvx' hs'
              have h2 := mul_lt_mul_of_pos_left hvy' ht'
              have h3 : (s' + t') * D.f v cu = D.f v cu := by rw [hst', one_mul]
              linarith
            have h5 := mul_lt_mul_of_pos_left hlt_u hs
            have h6 := mul_lt_mul_of_pos_left hlt_v ht
            have h7 : (s + t) * (s' * D.f x cu + t' * D.f y cu) = s' * D.f x cu + t' * D.f y cu := by
              rw [hst, one_mul]
            linarith
          have hcxu : cx ≠ cu := by rintro rfl; linarith
          have hcxv : cx ≠ cv := by rintro rfl; linarith
          have hcyu : cy ≠ cu := by rintro rfl; linarith
          have hcyv : cy ≠ cv := by rintro rfl; linarith
          fin_cases cx <;> fin_cases cy <;> fin_cases cu <;> fin_cases cv <;>
            first | exact hcxy rfl | exact hcuv rfl | exact hcxu rfl |
                    exact hcxv rfl | exact hcyu rfl | exact hcyv rfl

private lemma schnyder_tri_nondeg {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (hS : IsSphereTriangulation m (insert outer T)) (D : SchnyderData m T outer)
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htS : ({a, b, c} : Finset (Fin m)) ∈ insert outer T) :
    orient2d (D.p a) (D.p b) (D.p c) ≠ 0 := by
  intro h0
  have hp_inj := schnyder_p_inj hS D
  have hab_adj : (oneSkeleton (insert outer T)).Adj a b := ⟨hab, {a, b, c}, htS, by simp, by simp⟩
  have hac_adj : (oneSkeleton (insert outer T)).Adj a c := ⟨hac, {a, b, c}, htS, by simp, by simp⟩
  have hbc_adj : (oneSkeleton (insert outer T)).Adj b c := ⟨hbc, {a, b, c}, htS, by simp, by simp⟩
  have hne : D.p b - D.p a ≠ 0 := sub_ne_zero.mpr (fun h => hab (hp_inj h).symm)
  have hcomp : D.p b 0 - D.p a 0 ≠ 0 ∨ D.p b 1 - D.p a 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hne; apply PiLp.ext; intro i; fin_cases i <;> [exact h.1; exact h.2]
  have hcol : ∃ lam : ℝ, D.p c - D.p a = lam • (D.p b - D.p a) := by
    unfold orient2d at h0
    rcases hcomp with hx | hy
    · refine ⟨(D.p c 0 - D.p a 0) / (D.p b 0 - D.p a 0), ?_⟩
      apply PiLp.ext; intro i; fin_cases i
      · change D.p c 0 - D.p a 0 = (D.p c 0 - D.p a 0) / (D.p b 0 - D.p a 0) * (D.p b 0 - D.p a 0)
        field_simp [hx]
      · change D.p c 1 - D.p a 1 = (D.p c 0 - D.p a 0) / (D.p b 0 - D.p a 0) * (D.p b 1 - D.p a 1)
        field_simp [hx]; linarith
    · refine ⟨(D.p c 1 - D.p a 1) / (D.p b 1 - D.p a 1), ?_⟩
      apply PiLp.ext; intro i; fin_cases i
      · change D.p c 0 - D.p a 0 = (D.p c 1 - D.p a 1) / (D.p b 1 - D.p a 1) * (D.p b 0 - D.p a 0)
        field_simp [hy]; linarith
      · change D.p c 1 - D.p a 1 = (D.p c 1 - D.p a 1) / (D.p b 1 - D.p a 1) * (D.p b 1 - D.p a 1)
        field_simp [hy]
  obtain ⟨lam, hlam⟩ := hcol
  by_cases h0' : lam = 0
  · rw [h0', zero_smul] at hlam
    exact hac (hp_inj (sub_eq_zero.mp hlam).symm)
  · by_cases h1' : lam = 1
    · rw [h1', one_smul] at hlam
      have : D.p c = D.p b := by
        apply PiLp.ext; intro i
        have := congrArg (fun v : E2 => v i) hlam
        change D.p c i - D.p a i = D.p b i - D.p a i at this; linarith
      exact hbc (hp_inj this).symm
    · rcases lt_or_gt_of_ne h0' with hlt0 | hgt0
      · have hden : 0 < 1 - lam := by linarith
        refine schnyder_no_vert hS D c b hbc_adj.symm a (1 / (1 - lam)) ((-lam) / (1 - lam))
          (div_pos one_pos hden) (div_pos (by linarith) hden) (by field_simp [hden.ne']; ring) ?_
        apply PiLp.ext; intro i
        have hi := congrArg (fun v : E2 => v i) hlam
        change D.p c i - D.p a i = lam * (D.p b i - D.p a i) at hi
        change 1 / (1 - lam) * D.p c i + -lam / (1 - lam) * D.p b i = D.p a i
        field_simp [hden.ne']; linarith
      · rcases lt_or_gt_of_ne h1' with hlt1 | hgt1
        · refine schnyder_no_vert hS D a b hab_adj c (1 - lam) lam (by linarith) hgt0 (by ring) ?_
          apply PiLp.ext; intro i
          have hi := congrArg (fun v : E2 => v i) hlam
          change D.p c i - D.p a i = lam * (D.p b i - D.p a i) at hi
          change (1 - lam) * D.p a i + lam * D.p b i = D.p c i
          linarith
        · refine schnyder_no_vert hS D a c hac_adj b (1 - 1 / lam) (1 / lam)
            (by rw [sub_pos, div_lt_one hgt0]; exact hgt1) (div_pos one_pos hgt0) (by ring) ?_
          apply PiLp.ext; intro i
          have hi := congrArg (fun v : E2 => v i) hlam
          change D.p c i - D.p a i = lam * (D.p b i - D.p a i) at hi
          change (1 - 1 / lam) * D.p a i + 1 / lam * D.p c i = D.p b i
          field_simp [hgt0.ne']; linarith

private lemma schnyder_no_vert_in_tri {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (D : SchnyderData m T outer)
    {a b c z : Fin m} (ht : ({a, b, c} : Finset (Fin m)) ∈ T)
    (hzt : z ∉ ({a, b, c} : Finset (Fin m))) :
    D.p z ∉ triSet (D.p a) (D.p b) (D.p c) := by
  rintro ⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩
  obtain ⟨col, hcol⟩ := D.hface_sep {a, b, c} ht z hzt
  have ha_lt : D.f a col < D.f z col := hcol a (by simp)
  have hb_lt : D.f b col < D.f z col := hcol b (by simp)
  have hc_lt : D.f c col < D.f z col := hcol c (by simp)
  have h0 : α * D.f a 0 + β * D.f b 0 + γ * D.f c 0 = D.f z 0 := by
    have := congrArg (fun q : E2 => q 0) heq; simpa [D.hp0] using this
  have h1 : α * D.f a 1 + β * D.f b 1 + γ * D.f c 1 = D.f z 1 := by
    have := congrArg (fun q : E2 => q 1) heq; simpa [D.hp1] using this
  have hcol_eq : α * D.f a col + β * D.f b col + γ * D.f c col = D.f z col := by
    fin_cases col
    · exact h0
    · exact h1
    · have hfa := D.hf_sum a; have hfb := D.hf_sum b; have hfc := D.hf_sum c; have hfz := D.hf_sum z
      change α * D.f a 2 + β * D.f b 2 + γ * D.f c 2 = D.f z 2
      have h1' : α * (D.f a 0 + D.f a 1 + D.f a 2) = α := by rw [hfa, mul_one]
      have h2' : β * (D.f b 0 + D.f b 1 + D.f b 2) = β := by rw [hfb, mul_one]
      have h3' : γ * (D.f c 0 + D.f c 1 + D.f c 2) = γ := by rw [hfc, mul_one]
      linarith
  have hlt : α * D.f a col + β * D.f b col + γ * D.f c col < (α + β + γ) * D.f z col := by
    by_cases h1' : 0 < α
    · nlinarith
    · by_cases h2' : 0 < β
      · nlinarith
      · have h3' : 0 < γ := by linarith
        nlinarith
  rw [hsum, one_mul] at hlt
  linarith

private lemma schnyder_vert_not_open {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (hS : IsSphereTriangulation m (insert outer T)) (D : SchnyderData m T outer)
    {a b c u : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htT : ({a, b, c} : Finset (Fin m)) ∈ T) :
    D.p u ∉ triOpen (D.p a) (D.p b) (D.p c) := by
  intro hmem
  have hD := schnyder_tri_nondeg hS D hab hac hbc (Finset.mem_insert_of_mem htT)
  by_cases hu : u ∈ ({a, b, c} : Finset (Fin m))
  · obtain ⟨o1, o2, o3⟩ := (mem_triOpen_iff hD).mp hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · have := (orient2d_bary_unique (D.p u) (D.p b) (D.p c) (D.p u) 1 0 0 (by ring) (by module)).2.1
      rw [this, zero_mul, zero_div] at o2; exact lt_irrefl 0 o2
    · have := (orient2d_bary_unique (D.p a) (D.p u) (D.p c) (D.p u) 0 1 0 (by ring) (by module)).1
      rw [this, zero_mul, zero_div] at o1; exact lt_irrefl 0 o1
    · have := (orient2d_bary_unique (D.p a) (D.p b) (D.p u) (D.p u) 0 0 1 (by ring) (by module)).1
      rw [this, zero_mul, zero_div] at o1; exact lt_irrefl 0 o1
  · obtain ⟨α, β, γ, h1, h2, h3, hs, he⟩ := hmem
    exact schnyder_no_vert_in_tri D htT hu ⟨α, β, γ, h1.le, h2.le, h3.le, hs, he⟩

private lemma schnyder_no_edge_in_triOpen {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (hS : IsSphereTriangulation m (insert outer T)) (D : SchnyderData m T outer)
    {a b c u v : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htT : ({a, b, c} : Finset (Fin m)) ∈ T)
    (huv : (oneSkeleton (insert outer T)).Adj u v)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    s • D.p u + t • D.p v ∉ triOpen (D.p a) (D.p b) (D.p c) := by
  intro hmem
  have hD := schnyder_tri_nondeg hS D hab hac hbc (Finset.mem_insert_of_mem htT)
  have hex_out : u ∉ ({a, b, c} : Finset (Fin m)) ∨ v ∉ ({a, b, c} : Finset (Fin m)) := by
    by_contra hall; push Not at hall
    obtain ⟨h1, h2, h3⟩ := (mem_triOpen_iff hD).mp hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hall
    rcases hall.1 with rfl | rfl | rfl <;> rcases hall.2 with rfl | rfl | rfl
    · exact huv.ne rfl
    · have := (orient2d_bary_unique (D.p u) (D.p v) (D.p c) (s • D.p u + t • D.p v) s t 0 (by linarith) (by module)).2.2
      rw [this, zero_mul, zero_div] at h3; exact lt_irrefl 0 h3
    · have := (orient2d_bary_unique (D.p u) (D.p b) (D.p v) (s • D.p u + t • D.p v) s 0 t (by linarith) (by module)).2.1
      rw [this, zero_mul, zero_div] at h2; exact lt_irrefl 0 h2
    · have := (orient2d_bary_unique (D.p v) (D.p u) (D.p c) (s • D.p u + t • D.p v) t s 0 (by linarith) (by module)).2.2
      rw [this, zero_mul, zero_div] at h3; exact lt_irrefl 0 h3
    · exact huv.ne rfl
    · have := (orient2d_bary_unique (D.p a) (D.p u) (D.p v) (s • D.p u + t • D.p v) 0 s t (by linarith) (by module)).1
      rw [this, zero_mul, zero_div] at h1; exact lt_irrefl 0 h1
    · have := (orient2d_bary_unique (D.p v) (D.p b) (D.p u) (s • D.p u + t • D.p v) t 0 s (by linarith) (by module)).2.1
      rw [this, zero_mul, zero_div] at h2; exact lt_irrefl 0 h2
    · have := (orient2d_bary_unique (D.p a) (D.p v) (D.p u) (s • D.p u + t • D.p v) 0 t s (by linarith) (by module)).1
      rw [this, zero_mul, zero_div] at h1; exact lt_irrefl 0 h1
    · exact huv.ne rfl
  have hcontra_end : ∀ (w_out w_in : Fin m) (sw tw : ℝ),
      (oneSkeleton (insert outer T)).Adj w_out w_in → w_out ∉ ({a, b, c} : Finset (Fin m)) →
      0 < sw → 0 < tw → sw + tw = 1 →
      sw • D.p w_out + tw • D.p w_in ∈ triOpen (D.p a) (D.p b) (D.p c) → False := by
    intro w_out w_in sw tw hadj hout hsw htw hstw hq
    have hrout := schnyder_no_vert_in_tri D htT hout
    obtain ⟨lam, hlam0, hlam1, hbd_in, hbd_notopen⟩ := segment_exit_tri hD hq hrout
    set sw' := (1 - lam) * sw + lam
    set tw' := (1 - lam) * tw
    have hsw' : 0 < sw' := by nlinarith
    have htw' : 0 < tw' := mul_pos (by linarith) htw
    have hstw' : sw' + tw' = 1 := by dsimp [sw', tw']; nlinarith
    have hqex : (1 - lam) • (sw • D.p w_out + tw • D.p w_in) + lam • D.p w_out =
        sw' • D.p w_out + tw' • D.p w_in := by
      dsimp only [sw', tw']; module
    rw [hqex] at hbd_in hbd_notopen
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩ := hbd_in
    have hzero : α = 0 ∨ β = 0 ∨ γ = 0 := by
      by_contra hpos; push Not at hpos
      exact hbd_notopen ⟨α, β, γ, lt_of_le_of_ne hα (Ne.symm hpos.1),
        lt_of_le_of_ne hβ (Ne.symm hpos.2.1), lt_of_le_of_ne hγ (Ne.symm hpos.2.2), hsum, heq⟩
    have check_edge : ∀ (x y : Fin m) (μ ν : ℝ),
        x ∈ ({a, b, c} : Finset (Fin m)) → y ∈ ({a, b, c} : Finset (Fin m)) → x ≠ y →
        0 ≤ μ → 0 ≤ ν → μ + ν = 1 → μ • D.p x + ν • D.p y = sw' • D.p w_out + tw' • D.p w_in → False := by
      intro x y μ ν hx hy hxy hμ hν hμν hxy_eq
      by_cases hμ0 : μ = 0
      · rw [hμ0, zero_smul, zero_add, show ν = 1 by linarith, one_smul] at hxy_eq
        exact schnyder_no_vert hS D w_out w_in hadj y sw' tw' hsw' htw' hstw' hxy_eq.symm
      · by_cases hν0 : ν = 0
        · rw [hν0, zero_smul, add_zero, show μ = 1 by linarith, one_smul] at hxy_eq
          exact schnyder_no_vert hS D w_out w_in hadj x sw' tw' hsw' htw' hstw' hxy_eq.symm
        · have hxy_adj : (oneSkeleton (insert outer T)).Adj x y :=
            ⟨hxy, {a, b, c}, Finset.mem_insert_of_mem htT, hx, hy⟩
          have hpair_ne : ({w_out, w_in} : Finset (Fin m)) ≠ {x, y} := by
            intro hpair
            have : w_out ∈ ({x, y} : Finset (Fin m)) := hpair ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> exact hout ‹_›
          exact schnyder_disj_edges D w_out w_in x y hadj hxy_adj hpair_ne sw' tw' μ ν
            hsw' htw' hstw' (lt_of_le_of_ne hμ (Ne.symm hμ0)) (lt_of_le_of_ne hν (Ne.symm hν0)) hμν hxy_eq.symm
    rcases hzero with rfl | rfl | rfl
    · exact check_edge b c β γ (by simp) (by simp) hbc hβ hγ (by linarith) (by simpa using heq)
    · exact check_edge a c α γ (by simp) (by simp) hac hα hγ (by linarith) (by simpa using heq)
    · exact check_edge a b α β (by simp) (by simp) hab hα hβ (by linarith) (by simpa using heq)
  rcases hex_out with hu_out | hv_out
  · exact hcontra_end u v s t huv hu_out hs ht hst hmem
  · exact hcontra_end v u t s huv.symm hv_out ht hs (by linarith) (by rw [add_comm]; exact hmem)

private lemma schnyder_tri_disj {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (hS : IsSphereTriangulation m (insert outer T)) (D : SchnyderData m T outer)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin m}
    (hab1 : a₁ ≠ b₁) (hac1 : a₁ ≠ c₁) (hbc1 : b₁ ≠ c₁)
    (hab2 : a₂ ≠ b₂) (hac2 : a₂ ≠ c₂) (hbc2 : b₂ ≠ c₂)
    (ht1 : ({a₁, b₁, c₁} : Finset (Fin m)) ∈ T) (ht2 : ({a₂, b₂, c₂} : Finset (Fin m)) ∈ T)
    (hne : ({a₁, b₁, c₁} : Finset (Fin m)) ≠ {a₂, b₂, c₂}) :
    Disjoint (triOpen (D.p a₁) (D.p b₁) (D.p c₁)) (triOpen (D.p a₂) (D.p b₂) (D.p c₂)) := by
  rw [Set.disjoint_left]
  intro q hq1 hq2
  have hD2 := schnyder_tri_nondeg hS D hab2 hac2 hbc2 (Finset.mem_insert_of_mem ht2)
  have hex_v : ∃ v ∈ ({a₁, b₁, c₁} : Finset (Fin m)), v ∉ ({a₂, b₂, c₂} : Finset (Fin m)) := by
    by_contra hall; push Not at hall
    have hcard1 : ({a₁, b₁, c₁} : Finset (Fin m)).card = 3 := hS.1 _ (Finset.mem_insert_of_mem ht1)
    have hcard2 : ({a₂, b₂, c₂} : Finset (Fin m)).card = 3 := hS.1 _ (Finset.mem_insert_of_mem ht2)
    exact hne (Finset.eq_of_subset_of_card_le hall (by rw [hcard1, hcard2]))
  obtain ⟨v, hv1, hv2⟩ := hex_v
  have hv_out := schnyder_no_vert_in_tri D ht2 hv2
  obtain ⟨s, hs0, hs1, hbd_in, hbd_notopen⟩ := segment_exit_tri hD2 hq2 hv_out
  have hr_open1 : (1 - s) • q + s • D.p v ∈ triOpen (D.p a₁) (D.p b₁) (D.p c₁) := by
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hqeq⟩ := hq1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with rfl | rfl | rfl
    · exact ⟨(1 - s) * α + s, (1 - s) * β, (1 - s) * γ, by nlinarith, by nlinarith, by nlinarith,
        by nlinarith, by rw [← hqeq]; module⟩
    · exact ⟨(1 - s) * α, (1 - s) * β + s, (1 - s) * γ, by nlinarith, by nlinarith, by nlinarith,
        by nlinarith, by rw [← hqeq]; module⟩
    · exact ⟨(1 - s) * α, (1 - s) * β, (1 - s) * γ + s, by nlinarith, by nlinarith, by nlinarith,
        by nlinarith, by rw [← hqeq]; module⟩
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hreq⟩ := hbd_in
  have hzero : α = 0 ∨ β = 0 ∨ γ = 0 := by
    by_contra hpos; push Not at hpos
    exact hbd_notopen ⟨α, β, γ, lt_of_le_of_ne hα (Ne.symm hpos.1),
      lt_of_le_of_ne hβ (Ne.symm hpos.2.1), lt_of_le_of_ne hγ (Ne.symm hpos.2.2), hsum, hreq⟩
  have check_bdry : ∀ (x y : Fin m) (μ ν : ℝ),
      x ∈ ({a₂, b₂, c₂} : Finset (Fin m)) → y ∈ ({a₂, b₂, c₂} : Finset (Fin m)) → x ≠ y →
      0 ≤ μ → 0 ≤ ν → μ + ν = 1 → μ • D.p x + ν • D.p y ∈ triOpen (D.p a₁) (D.p b₁) (D.p c₁) → False := by
    intro x y μ ν hx hy hxy hμ hν hμν hmem
    by_cases hμ0 : μ = 0
    · rw [hμ0, zero_smul, zero_add, show ν = 1 by linarith, one_smul] at hmem
      exact schnyder_vert_not_open hS D hab1 hac1 hbc1 ht1 hmem
    · by_cases hν0 : ν = 0
      · rw [hν0, zero_smul, add_zero, show μ = 1 by linarith, one_smul] at hmem
        exact schnyder_vert_not_open hS D hab1 hac1 hbc1 ht1 hmem
      · exact schnyder_no_edge_in_triOpen hS D hab1 hac1 hbc1 ht1
          ⟨hxy, {a₂, b₂, c₂}, Finset.mem_insert_of_mem ht2, hx, hy⟩
          μ ν (lt_of_le_of_ne hμ (Ne.symm hμ0)) (lt_of_le_of_ne hν (Ne.symm hν0)) hμν hmem
  rw [← hreq] at hr_open1
  rcases hzero with rfl | rfl | rfl
  · exact check_bdry b₂ c₂ β γ (by simp) (by simp) hbc2 hβ hγ (by linarith) (by simpa using hr_open1)
  · exact check_bdry a₂ c₂ α γ (by simp) (by simp) hac2 hα hγ (by linarith) (by simpa using hr_open1)
  · exact check_bdry a₂ b₂ α β (by simp) (by simp) hab2 hα hβ (by linarith) (by simpa using hr_open1)

private lemma schnyder_affineMap_inj {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (hS : IsSphereTriangulation m (insert outer T)) (D : SchnyderData m T outer) :
    Function.Injective (affineMap (T := T) D.p) := by
  intro x y hxy
  have hp_inj := schnyder_p_inj hS D
  have hclassify_pt : ∀ z : GeomReal m T,
      (∃ u : Fin m, z.1 u = 1 ∧ (∀ w, w ≠ u → z.1 w = 0) ∧ affineMap D.p z = D.p u) ∨
      (∃ u v : Fin m, (oneSkeleton (insert outer T)).Adj u v ∧ 0 < z.1 u ∧ 0 < z.1 v ∧
        z.1 u + z.1 v = 1 ∧ (∀ w, w ≠ u → w ≠ v → z.1 w = 0) ∧
        affineMap D.p z = z.1 u • D.p u + z.1 v • D.p v) ∨
      (∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({a, b, c} : Finset (Fin m)) ∈ T ∧
        0 < z.1 a ∧ 0 < z.1 b ∧ 0 < z.1 c ∧ z.1 a + z.1 b + z.1 c = 1 ∧
        (∀ w, w ≠ a → w ≠ b → w ≠ c → z.1 w = 0) ∧
        affineMap D.p z = z.1 a • D.p a + z.1 b • D.p b + z.1 c • D.p c) := by
    intro z
    obtain ⟨t, htT, hsupp⟩ := z.2.2.2
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_three_eq (hS.1 t (Finset.mem_insert_of_mem htT))
    have hzero_out : ∀ w, w ≠ a → w ≠ b → w ≠ c → z.1 w = 0 := by
      intro w hwa hwb hwc; by_contra hne
      have := hsupp w hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> contradiction
    have hsum3 : z.1 a + z.1 b + z.1 c = 1 := by
      have hsub : (∑ w ∈ ({a, b, c} : Finset (Fin m)), z.1 w) = ∑ w : Fin m, z.1 w := by
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact hzero_out w hw.1 hw.2.1 hw.2.2
      calc z.1 a + z.1 b + z.1 c
          = ∑ w ∈ ({a, b, c} : Finset (Fin m)), z.1 w := by
            rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
                Finset.sum_singleton]; ring
        _ = ∑ w : Fin m, z.1 w := hsub
        _ = 1 := z.2.2.1
    have haff3 : affineMap D.p z = z.1 a • D.p a + z.1 b • D.p b + z.1 c • D.p c := by
      unfold affineMap
      have hsub : (∑ w ∈ ({a, b, c} : Finset (Fin m)), z.1 w • D.p w) = ∑ w : Fin m, z.1 w • D.p w := by
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [hzero_out w hw.1 hw.2.1 hw.2.2]
      rw [← hsub, Finset.sum_insert (by simp [hab, hac]),
          Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, add_assoc]
    have ha0 := z.2.1 a; have hb0 := z.2.1 b; have hc0 := z.2.1 c
    by_cases ha : z.1 a = 0
    · by_cases hb : z.1 b = 0
      · left; refine ⟨c, by linarith, fun w hwc => ?_, by rw [haff3, ha, hb]; simp [show z.1 c = 1 by linarith]⟩
        by_cases hwa : w = a
        · exact hwa ▸ ha
        · by_cases hwb : w = b
          · exact hwb ▸ hb
          · exact hzero_out w hwa hwb hwc
      · by_cases hc : z.1 c = 0
        · left; refine ⟨b, by linarith, fun w hwb => ?_, by rw [haff3, ha, hc]; simp [show z.1 b = 1 by linarith]⟩
          by_cases hwa : w = a
          · exact hwa ▸ ha
          · by_cases hwc : w = c
            · exact hwc ▸ hc
            · exact hzero_out w hwa hwb hwc
        · right; left
          refine ⟨b, c, ⟨hbc, {a, b, c}, Finset.mem_insert_of_mem htT, by simp, by simp⟩,
            lt_of_le_of_ne hb0 (Ne.symm hb), lt_of_le_of_ne hc0 (Ne.symm hc), by linarith,
            fun w hwb hwc => by by_cases hwa : w = a; exact hwa ▸ ha; exact hzero_out w hwa hwb hwc,
            by rw [haff3, ha, zero_smul, zero_add]⟩
    · by_cases hb : z.1 b = 0
      · by_cases hc : z.1 c = 0
        · left; refine ⟨a, by linarith, fun w hwa => ?_, by rw [haff3, hb, hc]; simp [show z.1 a = 1 by linarith]⟩
          by_cases hwb : w = b
          · exact hwb ▸ hb
          · by_cases hwc : w = c
            · exact hwc ▸ hc
            · exact hzero_out w hwa hwb hwc
        · right; left
          refine ⟨a, c, ⟨hac, {a, b, c}, Finset.mem_insert_of_mem htT, by simp, by simp⟩,
            lt_of_le_of_ne ha0 (Ne.symm ha), lt_of_le_of_ne hc0 (Ne.symm hc), by linarith,
            fun w hwa hwc => by by_cases hwb : w = b; exact hwb ▸ hb; exact hzero_out w hwa hwb hwc,
            by rw [haff3, hb, zero_smul, add_zero]⟩
      · by_cases hc : z.1 c = 0
        · right; left
          refine ⟨a, b, ⟨hab, {a, b, c}, Finset.mem_insert_of_mem htT, by simp, by simp⟩,
            lt_of_le_of_ne ha0 (Ne.symm ha), lt_of_le_of_ne hb0 (Ne.symm hb), by linarith,
            fun w hwa hwb => by by_cases hwc : w = c; exact hwc ▸ hc; exact hzero_out w hwa hwb hwc,
            by rw [haff3, hc, zero_smul, add_zero]⟩
        · right; right
          exact ⟨a, b, c, hab, hac, hbc, htT, lt_of_le_of_ne ha0 (Ne.symm ha),
            lt_of_le_of_ne hb0 (Ne.symm hb), lt_of_le_of_ne hc0 (Ne.symm hc), hsum3, hzero_out, haff3⟩
  rcases hclassify_pt x with
    ⟨ux, hux1, hux0, hax⟩ |
    ⟨ux, vx, hadjx, huxp, hvxp, hsumx, h0x, hax⟩ |
    ⟨ax, bx, cx, habx, hacx, hbcx, htx, haxp, hbxp, hcxp, hsumx, h0x, hax⟩ <;>
  rcases hclassify_pt y with
    ⟨uy, huy1, huy0, hay⟩ |
    ⟨uy, vy, hadjy, huyp, hvyp, hsumy, h0y, hay⟩ |
    ⟨ay, by_, cy, haby, hacy, hbcy, hty, hayp, hbyp, hcyp, hsumy, h0y, hay⟩
  · have hu : ux = uy := hp_inj (hax.symm.trans (hxy.trans hay))
    subst hu; apply Subtype.ext; funext w
    by_cases hw : w = ux
    · rw [hw, hux1, huy1]
    · rw [hux0 w hw, huy0 w hw]
  · exact False.elim (schnyder_no_vert hS D uy vy hadjy ux (y.1 uy) (y.1 vy) huyp hvyp hsumy
      (hay.symm.trans (hxy.symm.trans hax)))
  · exact False.elim (schnyder_vert_not_open hS D haby hacy hbcy hty
      ⟨y.1 ay, y.1 by_, y.1 cy, hayp, hbyp, hcyp, hsumy, hay.symm.trans (hxy.symm.trans hax)⟩)
  · exact False.elim (schnyder_no_vert hS D ux vx hadjx uy (x.1 ux) (x.1 vx) huxp hvxp hsumx
      (hax.symm.trans (hxy.trans hay)))
  · have hpair : ({ux, vx} : Finset (Fin m)) = {uy, vy} := by
      by_contra hne
      exact schnyder_disj_edges D ux vx uy vy hadjx hadjy hne (x.1 ux) (x.1 vx) (y.1 uy) (y.1 vy)
        huxp hvxp hsumx huyp hvyp hsumy (hax.symm.trans (hxy.trans hay))
    have heq : x.1 ux • D.p ux + x.1 vx • D.p vx = y.1 uy • D.p uy + y.1 vy • D.p vy :=
      hax.symm.trans (hxy.trans hay)
    have hsame_edge : ∀ (s₁ t₁ s₂ t₂ : ℝ) (a b : Fin m), a ≠ b →
        s₁ + t₁ = 1 → s₂ + t₂ = 1 → s₁ • D.p a + t₁ • D.p b = s₂ • D.p a + t₂ • D.p b →
        s₁ = s₂ ∧ t₁ = t₂ := by
      intro s₁ t₁ s₂ t₂ a b hab h1 h2 he
      have hdiff : (s₁ - s₂) • (D.p a - D.p b) = 0 := by
        have ht : t₁ - t₂ = -(s₁ - s₂) := by linarith
        have : s₁ • D.p a + t₁ • D.p b - (s₂ • D.p a + t₂ • D.p b) = 0 := sub_eq_zero.mpr he
        calc (s₁ - s₂) • (D.p a - D.p b)
            = (s₁ - s₂) • D.p a + (t₁ - t₂) • D.p b := by rw [ht]; module
          _ = s₁ • D.p a + t₁ • D.p b - (s₂ • D.p a + t₂ • D.p b) := by module
          _ = 0 := this
      have hs : s₁ - s₂ = 0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (fun h => hab (hp_inj h)))
      exact ⟨by linarith, by linarith⟩
    have hu_mem : ux ∈ ({uy, vy} : Finset (Fin m)) := hpair ▸ (by simp)
    have hv_mem : vx ∈ ({uy, vy} : Finset (Fin m)) := hpair ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
    · exact absurd rfl hadjx.ne
    · obtain ⟨hs, ht⟩ := hsame_edge _ _ _ _ ux vx hadjx.ne hsumx hsumy heq
      apply Subtype.ext; funext w
      by_cases h1 : w = ux
      · exact h1 ▸ hs
      · by_cases h2 : w = vx
        · exact h2 ▸ ht
        · rw [h0x w h1 h2, h0y w h1 h2]
    · obtain ⟨hs, ht⟩ := hsame_edge (x.1 vx) (x.1 ux) (y.1 vx) (y.1 ux) vx ux hadjx.ne.symm
        (by linarith) hsumy (by rw [add_comm]; exact heq)
      apply Subtype.ext; funext w
      by_cases h1 : w = ux
      · exact h1 ▸ ht
      · by_cases h2 : w = vx
        · exact h2 ▸ hs
        · rw [h0x w h1 h2, h0y w h2 h1]
    · exact absurd rfl hadjx.ne
  · exact False.elim (schnyder_no_edge_in_triOpen hS D haby hacy hbcy hty hadjx (x.1 ux) (x.1 vx) huxp hvxp hsumx
      ⟨y.1 ay, y.1 by_, y.1 cy, hayp, hbyp, hcyp, hsumy, hay.symm.trans (hxy.symm.trans hax)⟩)
  · exact False.elim (schnyder_vert_not_open hS D habx hacx hbcx htx
      ⟨x.1 ax, x.1 bx, x.1 cx, haxp, hbxp, hcxp, hsumx, hax.symm.trans (hxy.trans hay)⟩)
  · exact False.elim (schnyder_no_edge_in_triOpen hS D habx hacx hbcx htx hadjy (y.1 uy) (y.1 vy) huyp hvyp hsumy
      ⟨x.1 ax, x.1 bx, x.1 cx, haxp, hbxp, hcxp, hsumx, hax.symm.trans (hxy.trans hay)⟩)
  · have hteq : ({ax, bx, cx} : Finset (Fin m)) = {ay, by_, cy} := by
      by_contra hne
      exact Set.disjoint_left.mp (schnyder_tri_disj hS D habx hacx hbcx haby hacy hbcy htx hty hne)
        ⟨x.1 ax, x.1 bx, x.1 cx, haxp, hbxp, hcxp, hsumx, hax.symm⟩
        ⟨y.1 ay, y.1 by_, y.1 cy, hayp, hbyp, hcyp, hsumy, hay.symm.trans hxy.symm⟩
    have hDx := schnyder_tri_nondeg hS D habx hacx hbcx (Finset.mem_insert_of_mem htx)
    have hy_out : ∀ w, w ≠ ax → w ≠ bx → w ≠ cx → y.1 w = 0 := by
      intro w h1 h2 h3
      apply h0y
      · intro h; have : w ∈ ({ax, bx, cx} : Finset (Fin m)) := hteq ▸ (by simp [h])
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl | rfl <;> contradiction
      · intro h; have : w ∈ ({ax, bx, cx} : Finset (Fin m)) := hteq ▸ (by simp [h])
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl | rfl <;> contradiction
      · intro h; have : w ∈ ({ax, bx, cx} : Finset (Fin m)) := hteq ▸ (by simp [h])
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl | rfl <;> contradiction
    have hysum : y.1 ax + y.1 bx + y.1 cx = 1 := by
      have hsub : (∑ w ∈ ({ax, bx, cx} : Finset (Fin m)), y.1 w) = ∑ w : Fin m, y.1 w := by
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact hy_out w hw.1 hw.2.1 hw.2.2
      calc y.1 ax + y.1 bx + y.1 cx
          = ∑ w ∈ ({ax, bx, cx} : Finset (Fin m)), y.1 w := by
            rw [Finset.sum_insert (by simp [habx, hacx]), Finset.sum_insert (by simp [hbcx]),
                Finset.sum_singleton]; ring
        _ = ∑ w : Fin m, y.1 w := hsub
        _ = 1 := y.2.2.1
    have hyaff : y.1 ax • D.p ax + y.1 bx • D.p bx + y.1 cx • D.p cx = affineMap D.p x := by
      rw [hxy]; unfold affineMap
      have hsub : (∑ w ∈ ({ax, bx, cx} : Finset (Fin m)), y.1 w • D.p w) = ∑ w : Fin m, y.1 w • D.p w := by
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [hy_out w hw.1 hw.2.1 hw.2.2]
      rw [← hsub, Finset.sum_insert (by simp [habx, hacx]),
          Finset.sum_insert (by simp [hbcx]), Finset.sum_singleton, add_assoc]
    obtain ⟨hx1, hx2, hx3⟩ := orient2d_bary_unique (D.p ax) (D.p bx) (D.p cx) (affineMap D.p x)
      (x.1 ax) (x.1 bx) (x.1 cx) hsumx hax.symm
    obtain ⟨hy1, hy2, hy3⟩ := orient2d_bary_unique (D.p ax) (D.p bx) (D.p cx) (affineMap D.p x)
      (y.1 ax) (y.1 bx) (y.1 cx) hysum hyaff
    have ha_eq : x.1 ax = y.1 ax := mul_right_cancel₀ hDx (hx1.symm.trans hy1)
    have hb_eq : x.1 bx = y.1 bx := mul_right_cancel₀ hDx (hx2.symm.trans hy2)
    have hc_eq : x.1 cx = y.1 cx := mul_right_cancel₀ hDx (hx3.symm.trans hy3)
    apply Subtype.ext; funext w
    by_cases h1 : w = ax
    · exact h1 ▸ ha_eq
    · by_cases h2 : w = bx
      · exact h2 ▸ hb_eq
      · by_cases h3 : w = cx
        · exact h3 ▸ hc_eq
        · rw [h0x w h1 h2 h3, hy_out w h1 h2 h3]

private lemma schnyder_tri_sub_range {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htT : ({a, b, c} : Finset (Fin m)) ∈ T) :
    triSet (p a) (p b) (p c) ⊆ Set.range (affineMap (T := T) p) := by
  intro q ⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩
  let xfun : Fin m → ℝ := fun v => if v = a then α else if v = b then β else if v = c then γ else 0
  have hx_nonneg : ∀ v, 0 ≤ xfun v := by intro v; dsimp [xfun]; split_ifs <;> linarith
  have hx_out : ∀ v, v ≠ a → v ≠ b → v ≠ c → xfun v = 0 := by
    intro v h1 h2 h3; simp [xfun, h1, h2, h3]
  have hx_sum : ∑ v : Fin m, xfun v = 1 := by
    have hsub : (∑ v ∈ ({a, b, c} : Finset (Fin m)), xfun v) = ∑ v : Fin m, xfun v := by
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hx_out v hv.1 hv.2.1 hv.2.2
    rw [← hsub, Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    simp [xfun, hab.symm, hac.symm, hbc.symm]; linarith
  have hx_supp : ∀ v, xfun v ≠ 0 → v ∈ ({a, b, c} : Finset (Fin m)) := by
    intro v hv; by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hv (hx_out v hnot.1 hnot.2.1 hnot.2.2)
  refine ⟨⟨xfun, hx_nonneg, hx_sum, {a, b, c}, htT, hx_supp⟩, ?_⟩
  unfold affineMap
  have hsub : (∑ v ∈ ({a, b, c} : Finset (Fin m)), xfun v • p v) = ∑ v : Fin m, xfun v • p v := by
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [hx_out v hv.1 hv.2.1 hv.2.2]
  rw [← hsub, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  simp [xfun, hab.symm, hac.symm, hbc.symm, ← add_assoc, heq]

private lemma schnyder_edge_nbhd {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (hS : IsSphereTriangulation m (insert outer T)) (D : SchnyderData m T outer)
    {u v w₁ w₂ : Fin m}
    (huv : u ≠ v) (huw₁ : u ≠ w₁) (hvw₁ : v ≠ w₁) (huw₂ : u ≠ w₂) (hvw₂ : v ≠ w₂)
    (ht₁ : ({u, v, w₁} : Finset (Fin m)) ∈ T) (ht₂ : ({u, v, w₂} : Finset (Fin m)) ∈ T)
    (hne12 : ({u, v, w₁} : Finset (Fin m)) ≠ {u, v, w₂})
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    ∃ W : Set E2, IsOpen W ∧ α • D.p u + β • D.p v ∈ W ∧
      W ⊆ Set.range (affineMap (T := T) D.p) := by
  have hD1 := schnyder_tri_nondeg hS D huv huw₁ hvw₁ (Finset.mem_insert_of_mem ht₁)
  have hD2 := schnyder_tri_nondeg hS D huv huw₂ hvw₂ (Finset.mem_insert_of_mem ht₂)
  have hopp : orient2d (D.p u) (D.p v) (D.p w₁) * orient2d (D.p u) (D.p v) (D.p w₂) < 0 := by
    by_contra hge; push Not at hge
    have hpos_prod : 0 < orient2d (D.p u) (D.p v) (D.p w₁) * orient2d (D.p u) (D.p v) (D.p w₂) :=
      lt_of_le_of_ne hge (Ne.symm (mul_ne_zero hD1 hD2))
    have hrat_pos : 0 < orient2d (D.p u) (D.p v) (D.p w₁) / orient2d (D.p u) (D.p v) (D.p w₂) := by
      rw [div_pos_iff]; rcases lt_or_gt_of_ne hD1 with h1 | h1
      · right; exact ⟨h1, by nlinarith⟩
      · left; exact ⟨h1, by nlinarith⟩
    let m_mid : E2 := ((1 : ℝ) / 2) • D.p u + ((1 : ℝ) / 2) • D.p v
    let l1 : E2 → ℝ := fun q => orient2d q (D.p v) (D.p w₂) / orient2d (D.p u) (D.p v) (D.p w₂)
    let l2 : E2 → ℝ := fun q => orient2d (D.p u) q (D.p w₂) / orient2d (D.p u) (D.p v) (D.p w₂)
    have hm1 : l1 m_mid = 1 / 2 := by
      dsimp only [l1]
      have h := (orient2d_bary_unique (D.p u) (D.p v) (D.p w₂) m_mid (1/2) (1/2) 0 (by norm_num) (by dsimp [m_mid]; module)).1
      rw [h, mul_div_cancel_right₀ _ hD2]
    have hm2 : l2 m_mid = 1 / 2 := by
      dsimp only [l2]
      have h := (orient2d_bary_unique (D.p u) (D.p v) (D.p w₂) m_mid (1/2) (1/2) 0 (by norm_num) (by dsimp [m_mid]; module)).2.1
      rw [h, mul_div_cancel_right₀ _ hD2]
    let ray : ℝ → E2 := fun ε => (1 - ε) • m_mid + ε • D.p w₁
    have hray_cont : Continuous ray :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    have hnhds1 : (fun ε => l1 (ray ε)) ⁻¹' Set.Ioi 0 ∈ 𝓝 (0 : ℝ) :=
      (isOpen_Ioi.preimage (((continuous_orient2d_left _ _).div_const _).comp hray_cont)).mem_nhds
        (by change 0 < l1 (ray 0); rw [show ray 0 = m_mid by simp [ray], hm1]; norm_num)
    have hnhds2 : (fun ε => l2 (ray ε)) ⁻¹' Set.Ioi 0 ∈ 𝓝 (0 : ℝ) :=
      (isOpen_Ioi.preimage (((continuous_orient2d_mid _ _).div_const _).comp hray_cont)).mem_nhds
        (by change 0 < l2 (ray 0); rw [show ray 0 = m_mid by simp [ray], hm2]; norm_num)
    obtain ⟨δ', hδ', hsub'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
    set ε := min (1 / 2) (δ' / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_mem : ε ∈ Metric.ball (0 : ℝ) δ' := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      have : ε ≤ δ' / 2 := min_le_right _ _; linarith
    have ⟨hl1p, hl2p⟩ := hsub' hε_mem
    have hl3p : 0 < orient2d (D.p u) (D.p v) (ray ε) / orient2d (D.p u) (D.p v) (D.p w₂) := by
      have hcom := (orient2d_affine_combo (D.p u) (D.p v) (D.p w₂) m_mid (D.p w₁) ε).2.2
      have hm0 : orient2d (D.p u) (D.p v) m_mid = 0 := by
        have := (orient2d_bary_unique (D.p u) (D.p v) (D.p w₂) m_mid (1/2) (1/2) 0 (by norm_num) (by dsimp [m_mid]; module)).2.2
        simpa using this
      rw [show ray ε = (1 - ε) • m_mid + ε • D.p w₁ from rfl, hcom, hm0, mul_zero, zero_add, mul_div_assoc]
      exact mul_pos hε0 hrat_pos
    have hq_in1 : ray ε ∈ triOpen (D.p u) (D.p v) (D.p w₁) :=
      ⟨(1 - ε) / 2, (1 - ε) / 2, ε, by linarith, by linarith, hε0, by ring, by dsimp [ray, m_mid]; module⟩
    have hq_in2 : ray ε ∈ triOpen (D.p u) (D.p v) (D.p w₂) :=
      (mem_triOpen_iff hD2).mpr ⟨hl1p, hl2p, hl3p⟩
    exact Set.disjoint_left.mp
      (schnyder_tri_disj hS D huv huw₁ hvw₁ huv huw₂ hvw₂ ht₁ ht₂ hne12) hq_in1 hq_in2
  let r₀ := α • D.p u + β • D.p v
  let o1_a : E2 → ℝ := fun q => orient2d q (D.p v) (D.p w₁) / orient2d (D.p u) (D.p v) (D.p w₁)
  let o1_b : E2 → ℝ := fun q => orient2d (D.p u) q (D.p w₁) / orient2d (D.p u) (D.p v) (D.p w₁)
  let o2_a : E2 → ℝ := fun q => orient2d q (D.p v) (D.p w₂) / orient2d (D.p u) (D.p v) (D.p w₂)
  let o2_b : E2 → ℝ := fun q => orient2d (D.p u) q (D.p w₂) / orient2d (D.p u) (D.p v) (D.p w₂)
  have ho1a : o1_a r₀ = α := by
    dsimp only [o1_a]
    have := (orient2d_bary_unique (D.p u) (D.p v) (D.p w₁) r₀ α β 0 (by linarith) (by dsimp [r₀]; module)).1
    rw [this, mul_div_cancel_right₀ _ hD1]
  have ho1b : o1_b r₀ = β := by
    dsimp only [o1_b]
    have := (orient2d_bary_unique (D.p u) (D.p v) (D.p w₁) r₀ α β 0 (by linarith) (by dsimp [r₀]; module)).2.1
    rw [this, mul_div_cancel_right₀ _ hD1]
  have ho2a : o2_a r₀ = α := by
    dsimp only [o2_a]
    have := (orient2d_bary_unique (D.p u) (D.p v) (D.p w₂) r₀ α β 0 (by linarith) (by dsimp [r₀]; module)).1
    rw [this, mul_div_cancel_right₀ _ hD2]
  have ho2b : o2_b r₀ = β := by
    dsimp only [o2_b]
    have := (orient2d_bary_unique (D.p u) (D.p v) (D.p w₂) r₀ α β 0 (by linarith) (by dsimp [r₀]; module)).2.1
    rw [this, mul_div_cancel_right₀ _ hD2]
  let W : Set E2 := {q | 0 < o1_a q} ∩ {q | 0 < o1_b q} ∩ {q | 0 < o2_a q} ∩ {q | 0 < o2_b q}
  refine ⟨W, ?_, ⟨⟨⟨by change 0 < o1_a r₀; rw [ho1a]; exact hα,
      by change 0 < o1_b r₀; rw [ho1b]; exact hβ⟩,
      by change 0 < o2_a r₀; rw [ho2a]; exact hα⟩,
      by change 0 < o2_b r₀; rw [ho2b]; exact hβ⟩, ?_⟩
  · exact (((isOpen_lt continuous_const ((continuous_orient2d_left _ _).div_const _)).inter
      (isOpen_lt continuous_const ((continuous_orient2d_mid _ _).div_const _))).inter
      (isOpen_lt continuous_const ((continuous_orient2d_left _ _).div_const _))).inter
      (isOpen_lt continuous_const ((continuous_orient2d_mid _ _).div_const _))
  · intro q ⟨⟨⟨h1a, h1b⟩, h2a⟩, h2b⟩
    by_cases hc1 : 0 ≤ orient2d (D.p u) (D.p v) q / orient2d (D.p u) (D.p v) (D.p w₁)
    · exact schnyder_tri_sub_range D.p huv huw₁ hvw₁ ht₁ ((mem_triSet_iff hD1).mpr ⟨h1a.le, h1b.le, hc1⟩)
    · have hc2 : 0 ≤ orient2d (D.p u) (D.p v) q / orient2d (D.p u) (D.p v) (D.p w₂) := by
        push Not at hc1
        have hrat_neg : orient2d (D.p u) (D.p v) (D.p w₁) / orient2d (D.p u) (D.p v) (D.p w₂) < 0 := by
          rw [div_neg_iff]
          rcases lt_or_gt_of_ne hD1 with h1 | h1
          · right; exact ⟨h1, by nlinarith⟩
          · left; exact ⟨h1, by nlinarith⟩
        have hprod_nonneg : 0 ≤ (orient2d (D.p u) (D.p v) q / orient2d (D.p u) (D.p v) (D.p w₁)) *
            (orient2d (D.p u) (D.p v) (D.p w₁) / orient2d (D.p u) (D.p v) (D.p w₂)) := by nlinarith
        have heq_div : (orient2d (D.p u) (D.p v) q / orient2d (D.p u) (D.p v) (D.p w₁)) *
            (orient2d (D.p u) (D.p v) (D.p w₁) / orient2d (D.p u) (D.p v) (D.p w₂)) =
            orient2d (D.p u) (D.p v) q / orient2d (D.p u) (D.p v) (D.p w₂) := by field_simp [hD1, hD2]
        linarith
      exact schnyder_tri_sub_range D.p huv huw₂ hvw₂ ht₂ ((mem_triSet_iff hD2).mpr ⟨h2a.le, h2b.le, hc2⟩)

set_option maxHeartbeats 400000 in
private lemma schnyder_range_eq {m : ℕ} {T : Finset (Finset (Fin m))} {outer : Finset (Fin m)}
    (houter_notmem : outer ∉ T) (hS : IsSphereTriangulation m (insert outer T))
    (D : SchnyderData m T outer) :
    Set.range (affineMap (T := T) D.p) = stdTriangle := by
  have hT_pos : 0 < T.card := by
    obtain ⟨u₀⟩ := hS.2.2.1.nonempty
    obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, _⟩ := hS.2.1 u₀
    have hcard : (insert u₀ (Finset.univ.image cyc)).card = d + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [hcyc_ne]),
          Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin]
    have hle : (insert u₀ (Finset.univ.image cyc)).card ≤ m := by
      simpa using Finset.card_le_univ (insert u₀ (Finset.univ.image cyc))
    have heuler := hS.2.2.2
    have hScard : (insert outer T).card = T.card + 1 := Finset.card_insert_of_notMem houter_notmem
    omega
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have h0 : (affineMap D.p x) 0 = ∑ v : Fin m, x.1 v * D.f v 0 := by unfold affineMap; simp [D.hp0]
    have h1 : (affineMap D.p x) 1 = ∑ v : Fin m, x.1 v * D.f v 1 := by unfold affineMap; simp [D.hp1]
    refine ⟨?_, ?_, ?_⟩
    · rw [h0]; exact Finset.sum_nonneg fun v _ => mul_nonneg (x.2.1 v) (D.hf_nonneg v 0)
    · rw [h1]; exact Finset.sum_nonneg fun v _ => mul_nonneg (x.2.1 v) (D.hf_nonneg v 1)
    · rw [h0, h1, ← Finset.sum_add_distrib]
      calc ∑ v : Fin m, (x.1 v * D.f v 0 + x.1 v * D.f v 1)
          ≤ ∑ v : Fin m, x.1 v := Finset.sum_le_sum fun v _ => by
            nlinarith [D.hf_sum v, D.hf_nonneg v 2, x.2.1 v]
        _ = 1 := x.2.2.1
  · set U : Set E2 := Set.range (affineMap (T := T) D.p)
    have hU_closed : IsClosed U := by
      have : CompactSpace (GeomReal m T) := by
        let A : Set (Fin m → ℝ) :=
          {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}
        have hA_closed : IsClosed A := by
          have h1 : A = stdSimplex ℝ (Fin m) ∩
              ⋃ t ∈ (T : Set (Finset (Fin m))), ⋂ (v : Fin m) (_ : v ∉ t), {x : Fin m → ℝ | x v = 0} := by
            ext x
            simp only [A, stdSimplex, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_coe]
            constructor
            · rintro ⟨h0, h1, t, ht, hsupp⟩
              exact ⟨⟨h0, h1⟩, t, ht, fun v hv => by_contra fun hne => hv (hsupp v hne)⟩
            · rintro ⟨⟨h0, h1⟩, t, ht, hzero⟩
              exact ⟨h0, h1, t, ht, fun v hne => by_contra fun hv => hne (hzero v hv)⟩
          rw [h1]
          exact (isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin m)).inter
            (T.finite_toSet.isClosed_biUnion fun t _ =>
              isClosed_iInter fun v => isClosed_iInter fun _ =>
                isClosed_eq (continuous_apply v) continuous_const)
        exact isCompact_iff_compactSpace.mp
          ((isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin m)).of_isClosed_subset hA_closed (fun x hx => ⟨hx.1, hx.2.1⟩))
      have hcont : Continuous (affineMap (T := T) D.p) :=
        continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
      exact (isCompact_range hcont).isClosed
    have hint_sub : {q : E2 | 0 < q 0 ∧ 0 < q 1 ∧ q 0 + q 1 < 1} ⊆ U := by
      intro q₂ hq₂
      by_contra hq₂_notU
      obtain ⟨t₁, ht₁T⟩ := Finset.card_pos.mp hT_pos
      obtain ⟨a₁, b₁, c₁, hab₁, hac₁, hbc₁, rfl⟩ := card_three_eq (hS.1 t₁ (Finset.mem_insert_of_mem ht₁T))
      have hD₁ := schnyder_tri_nondeg hS D hab₁ hac₁ hbc₁ (Finset.mem_insert_of_mem ht₁T)
      let c₀ : E2 := ((1 : ℝ) / 3) • D.p a₁ + ((1 : ℝ) / 3) • D.p b₁ + ((1 : ℝ) / 3) • D.p c₁
      have hc₀_open : c₀ ∈ triOpen (D.p a₁) (D.p b₁) (D.p c₁) :=
        ⟨1/3, 1/3, 1/3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_triOpen hD₁) c₀ hc₀_open
      have hne_c₀ : c₀ ≠ q₂ := fun h => hq₂_notU (h ▸ schnyder_tri_sub_range D.p hab₁ hac₁ hbc₁ ht₁T
        ⟨1/3, 1/3, 1/3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩)
      let dvec : E2 := c₀ - q₂
      let w : E2 := WithLp.toLp 2 ![-(dvec 1), dvec 0]
      have hw_norm : ‖w‖ = ‖dvec‖ := by
        have hsq : ‖w‖ ^ 2 = ‖dvec‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Fin.sum_univ_two, Fin.sum_univ_two]
          simp [w, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg w, norm_nonneg dvec]
      have hdvec_pos : 0 < ‖dvec‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_c₀)
      have hw_pos : 0 < ‖w‖ := hw_norm ▸ hdvec_pos
      have horient_dw : orient2d q₂ c₀ (c₀ + w) ≠ 0 := by
        unfold orient2d
        have hd0 : c₀ 0 - q₂ 0 = dvec 0 := rfl
        have hd1 : c₀ 1 - q₂ 1 = dvec 1 := rfl
        have hw0 : (c₀ + w) 0 - q₂ 0 = dvec 0 - dvec 1 := by
          change c₀ 0 + (-(dvec 1)) - q₂ 0 = dvec 0 - dvec 1; rw [← hd0]; ring
        have hw1 : (c₀ + w) 1 - q₂ 1 = dvec 1 + dvec 0 := by
          change c₀ 1 + dvec 0 - q₂ 1 = dvec 1 + dvec 0; rw [← hd1]; ring
        rw [hd0, hd1, hw0, hw1]
        have hsq : dvec 0 * dvec 0 + dvec 1 * dvec 1 = ‖dvec‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]; ring
        have hpos : 0 < ‖dvec‖ ^ 2 := sq_pos_of_pos hdvec_pos
        nlinarith
      have hpv_ne_q₂ : ∀ v : Fin m, D.p v ≠ q₂ := by
        intro v hv; apply hq₂_notU; rw [← hv]
        obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, hlink⟩ := hS.2.1 v
        have hexT : ∃ t ∈ T, v ∈ t := by
          let t0 : Finset (Fin m) := {v, cyc ⟨0, by omega⟩, cyc ⟨1 % d, Nat.mod_lt _ (by omega)⟩}
          let t1 : Finset (Fin m) := {v, cyc ⟨1, by omega⟩, cyc ⟨2 % d, Nat.mod_lt _ (by omega)⟩}
          have ht0S : t0 ∈ insert outer T := ((hlink t0).mpr ⟨⟨0, by omega⟩, rfl⟩).1
          have ht1S : t1 ∈ insert outer T := ((hlink t1).mpr ⟨⟨1, by omega⟩, rfl⟩).1
          by_cases h0 : t0 ∈ T
          · exact ⟨t0, h0, by simp [t0]⟩
          · have h0out : t0 = outer := (Finset.mem_insert.mp ht0S).resolve_right h0
            have ht01 : t1 ≠ t0 := by
              intro heq
              have hmem : cyc ⟨2 % d, Nat.mod_lt _ (by omega)⟩ ∈ t0 := heq ▸ (by simp [t1])
              simp only [t0, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h
              · exact hcyc_ne _ h
              · have := congrArg Fin.val (hcyc_inj h); dsimp only at this
                rw [Nat.mod_eq_of_lt (by omega : 2 < d)] at this; omega
              · have := congrArg Fin.val (hcyc_inj h); dsimp only at this
                rw [Nat.mod_eq_of_lt (by omega : 2 < d), Nat.mod_eq_of_lt (by omega : 1 < d)] at this; omega
            exact ⟨t1, (Finset.mem_insert.mp ht1S).resolve_left (h0out ▸ ht01), by simp [t1]⟩
        obtain ⟨tv, htvT, hvtv⟩ := hexT
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_three_eq (hS.1 tv (Finset.mem_insert_of_mem htvT))
        apply schnyder_tri_sub_range D.p hab hac hbc htvT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvtv
        rcases hvtv with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      let bad : Finset ℝ := Finset.univ.image (fun v : Fin m =>
        if orient2d q₂ (q₂ + w) (D.p v) = 0 then 0 else -orient2d q₂ c₀ (D.p v) / orient2d q₂ (q₂ + w) (D.p v))
      have hrad_pos : 0 < δ / (2 * ‖w‖) := div_pos hδ (by positivity)
      obtain ⟨τ, hτ_mem, hτ_notbad⟩ :=
        (Set.Ioo_infinite (by linarith : -(δ / (2 * ‖w‖)) < δ / (2 * ‖w‖))).exists_notMem_finset bad
      let q₁ : E2 := c₀ + τ • w
      have hq₁_ball : q₁ ∈ Metric.ball c₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm, show q₁ - c₀ = τ • w by simp [q₁], norm_smul, Real.norm_eq_abs]
        have hτ_abs : |τ| < δ / (2 * ‖w‖) := abs_lt.mpr hτ_mem
        have hmul : |τ| * ‖w‖ < δ / (2 * ‖w‖) * ‖w‖ := mul_lt_mul_of_pos_right hτ_abs hw_pos
        have hsimp : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by field_simp [hw_pos.ne']
        linarith
      have hq₁_open : q₁ ∈ triOpen (D.p a₁) (D.p b₁) (D.p c₁) := hball hq₁_ball
      have hq₁_U : q₁ ∈ U := by
        obtain ⟨α, β, γ, h1, h2, h3, hs, he⟩ := hq₁_open
        exact schnyder_tri_sub_range D.p hab₁ hac₁ hbc₁ ht₁T ⟨α, β, γ, h1.le, h2.le, h3.le, hs, he⟩
      have hq₁_int : 0 < q₁ 0 ∧ 0 < q₁ 1 ∧ q₁ 0 + q₁ 1 < 1 := by
        obtain ⟨α, β, γ, h1, h2, h3, hs, he⟩ := hq₁_open
        have ha := schnyder_p_mem D a₁; have hb := schnyder_p_mem D b₁; have hc := schnyder_p_mem D c₁
        have h0 : q₁ 0 = α * D.p a₁ 0 + β * D.p b₁ 0 + γ * D.p c₁ 0 := by
          have := congrArg (fun v : E2 => v 0) he; simpa using this.symm
        have h1' : q₁ 1 = α * D.p a₁ 1 + β * D.p b₁ 1 + γ * D.p c₁ 1 := by
          have := congrArg (fun v : E2 => v 1) he; simpa using this.symm
        have hge0 : 0 ≤ q₁ 0 := by
          rw [h0]; exact add_nonneg (add_nonneg (mul_nonneg h1.le ha.1) (mul_nonneg h2.le hb.1)) (mul_nonneg h3.le hc.1)
        have hge1 : 0 ≤ q₁ 1 := by
          rw [h1']; exact add_nonneg (add_nonneg (mul_nonneg h1.le ha.2.1) (mul_nonneg h2.le hb.2.1)) (mul_nonneg h3.le hc.2.1)
        have hle1 : q₁ 0 + q₁ 1 ≤ 1 := by
          have ha' : α * (D.p a₁ 0 + D.p a₁ 1) ≤ α := by
            simpa using mul_le_mul_of_nonneg_left ha.2.2 h1.le
          have hb' : β * (D.p b₁ 0 + D.p b₁ 1) ≤ β := by
            simpa using mul_le_mul_of_nonneg_left hb.2.2 h2.le
          have hc' : γ * (D.p c₁ 0 + D.p c₁ 1) ≤ γ := by
            simpa using mul_le_mul_of_nonneg_left hc.2.2 h3.le
          rw [h0, h1']; linarith
        refine ⟨lt_of_le_of_ne hge0 ?_, lt_of_le_of_ne hge1 ?_, lt_of_le_of_ne hle1 ?_⟩
        · intro hz
          have hma := mul_nonneg h1.le ha.1
          have hmb := mul_nonneg h2.le hb.1
          have hmc := mul_nonneg h3.le hc.1
          have h0a : D.p a₁ 0 = 0 := (mul_eq_zero.mp (by linarith : α * D.p a₁ 0 = 0)).resolve_left h1.ne'
          have h0b : D.p b₁ 0 = 0 := (mul_eq_zero.mp (by linarith : β * D.p b₁ 0 = 0)).resolve_left h2.ne'
          have h0c : D.p c₁ 0 = 0 := (mul_eq_zero.mp (by linarith : γ * D.p c₁ 0 = 0)).resolve_left h3.ne'
          exact hD₁ (by unfold orient2d; rw [h0a, h0b, h0c]; ring)
        · intro hz
          have hma := mul_nonneg h1.le ha.2.1
          have hmb := mul_nonneg h2.le hb.2.1
          have hmc := mul_nonneg h3.le hc.2.1
          have h1a : D.p a₁ 1 = 0 := (mul_eq_zero.mp (by linarith : α * D.p a₁ 1 = 0)).resolve_left h1.ne'
          have h1b : D.p b₁ 1 = 0 := (mul_eq_zero.mp (by linarith : β * D.p b₁ 1 = 0)).resolve_left h2.ne'
          have h1c : D.p c₁ 1 = 0 := (mul_eq_zero.mp (by linarith : γ * D.p c₁ 1 = 0)).resolve_left h3.ne'
          exact hD₁ (by unfold orient2d; rw [h1a, h1b, h1c]; ring)
        · intro hz
          have hda : 0 ≤ 1 - (D.p a₁ 0 + D.p a₁ 1) := by linarith [ha.2.2]
          have hdb : 0 ≤ 1 - (D.p b₁ 0 + D.p b₁ 1) := by linarith [hb.2.2]
          have hdc : 0 ≤ 1 - (D.p c₁ 0 + D.p c₁ 1) := by linarith [hc.2.2]
          have hma := mul_nonneg h1.le hda
          have hmb := mul_nonneg h2.le hdb
          have hmc := mul_nonneg h3.le hdc
          have hsum_d : α * (1 - (D.p a₁ 0 + D.p a₁ 1)) + β * (1 - (D.p b₁ 0 + D.p b₁ 1)) +
              γ * (1 - (D.p c₁ 0 + D.p c₁ 1)) = 0 := by linarith
          have hsa : D.p a₁ 1 = 1 - D.p a₁ 0 := by
            have := (mul_eq_zero.mp (by linarith : α * (1 - (D.p a₁ 0 + D.p a₁ 1)) = 0)).resolve_left h1.ne'
            linarith
          have hsb : D.p b₁ 1 = 1 - D.p b₁ 0 := by
            have := (mul_eq_zero.mp (by linarith : β * (1 - (D.p b₁ 0 + D.p b₁ 1)) = 0)).resolve_left h2.ne'
            linarith
          have hsc : D.p c₁ 1 = 1 - D.p c₁ 0 := by
            have := (mul_eq_zero.mp (by linarith : γ * (1 - (D.p c₁ 0 + D.p c₁ 1)) = 0)).resolve_left h3.ne'
            linarith
          exact hD₁ (by unfold orient2d; rw [hsa, hsb, hsc]; ring)
      have hseg_avoids : ∀ (v : Fin m) (s : ℝ), 0 ≤ s → s ≤ 1 → (1 - s) • q₁ + s • q₂ ≠ D.p v := by
        intro v s hs0 hs1 heq
        have hor : orient2d q₂ q₁ (D.p v) = 0 := by
          have h0 : D.p v 0 = (1 - s) * q₁ 0 + s * q₂ 0 := by
            have := congrArg (fun x : E2 => x 0) heq; simpa using this.symm
          have h1 : D.p v 1 = (1 - s) * q₁ 1 + s * q₂ 1 := by
            have := congrArg (fun x : E2 => x 1) heq; simpa using this.symm
          unfold orient2d; rw [h0, h1]; ring
        have hlin : orient2d q₂ q₁ (D.p v) = orient2d q₂ c₀ (D.p v) + τ * orient2d q₂ (q₂ + w) (D.p v) := by
          have hq0 : q₁ 0 = c₀ 0 + τ * w 0 := rfl
          have hq1 : q₁ 1 = c₀ 1 + τ * w 1 := rfl
          have hw0 : (q₂ + w) 0 = q₂ 0 + w 0 := rfl
          have hw1 : (q₂ + w) 1 = q₂ 1 + w 1 := rfl
          unfold orient2d; rw [hq0, hq1, hw0, hw1]; ring
        rw [hlin] at hor
        by_cases hden : orient2d q₂ (q₂ + w) (D.p v) = 0
        · rw [hden, mul_zero, add_zero] at hor
          have hdet : (c₀ 0 - q₂ 0) * w 1 - (c₀ 1 - q₂ 1) * w 0 ≠ 0 := by
            have : orient2d q₂ c₀ (c₀ + w) = (c₀ 0 - q₂ 0) * w 1 - (c₀ 1 - q₂ 1) * w 0 := by
              unfold orient2d
              have h0 : (c₀ + w) 0 = c₀ 0 + w 0 := rfl
              have h1 : (c₀ + w) 1 = c₀ 1 + w 1 := rfl
              rw [h0, h1]; ring
            exact this ▸ horient_dw
          unfold orient2d at hor hden
          have hw0 : (q₂ + w) 0 - q₂ 0 = w 0 := by change q₂ 0 + w 0 - q₂ 0 = w 0; ring
          have hw1 : (q₂ + w) 1 - q₂ 1 = w 1 := by change q₂ 1 + w 1 - q₂ 1 = w 1; ring
          rw [hw0, hw1] at hden
          have hpx : D.p v 0 = q₂ 0 := by
            have h1 : ((c₀ 0 - q₂ 0) * w 1 - (c₀ 1 - q₂ 1) * w 0) * (D.p v 0 - q₂ 0) = 0 := by
              linear_combination w 0 * hor - (c₀ 0 - q₂ 0) * hden
            have := (mul_eq_zero.mp h1).resolve_left hdet; linarith
          have hpy : D.p v 1 = q₂ 1 := by
            have h1 : ((c₀ 0 - q₂ 0) * w 1 - (c₀ 1 - q₂ 1) * w 0) * (D.p v 1 - q₂ 1) = 0 := by
              linear_combination w 1 * hor - (c₀ 1 - q₂ 1) * hden
            have := (mul_eq_zero.mp h1).resolve_left hdet; linarith
          exact hpv_ne_q₂ v (by apply PiLp.ext; intro i; fin_cases i <;> assumption)
        · have hτ_eq : τ = -orient2d q₂ c₀ (D.p v) / orient2d q₂ (q₂ + w) (D.p v) := by
            field_simp [hden]; linarith
          exact hτ_notbad (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, by rw [if_neg hden, hτ_eq]⟩)
      let γ : ℝ → E2 := fun s => (1 - s) • q₁ + s • q₂
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      let Kset : Set ℝ := {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧ γ s ∈ U}
      have hK_closed : IsClosed Kset := isClosed_Icc.inter (hU_closed.preimage hγ_cont)
      have hK_ne : Kset.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hq₁_U⟩⟩
      have hK_bdd : BddAbove Kset := ⟨1, fun _ hs => hs.1.2⟩
      set s_star := sSup Kset
      have hs_mem : s_star ∈ Kset := hK_closed.csSup_mem hK_ne hK_bdd
      have hs_lt1 : s_star < 1 := lt_of_le_of_ne hs_mem.1.2 (fun h => by
        have := hs_mem.2; rw [h] at this; exact hq₂_notU (by simpa [γ] using this))
      obtain ⟨x_star, hx_star⟩ := hs_mem.2
      obtain ⟨t_star, ht_starT, hx_supp⟩ := x_star.2.2.2
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_three_eq (hS.1 t_star (Finset.mem_insert_of_mem ht_starT))
      have hD_star := schnyder_tri_nondeg hS D hab hac hbc (Finset.mem_insert_of_mem ht_starT)
      have hnot_open : γ s_star ∉ triOpen (D.p a) (D.p b) (D.p c) := by
        intro hopen
        obtain ⟨ε, hε, hball'⟩ := Metric.mem_nhds_iff.mp
          (((isOpen_triOpen hD_star).preimage hγ_cont).mem_nhds hopen)
        let s' := min 1 (s_star + ε / 2)
        have hs'_gt : s_star < s' := lt_min hs_lt1 (by linarith)
        have hs'_mem : s' ∈ Kset := by
          refine ⟨⟨by linarith [hs_mem.1.1], min_le_left _ _⟩, ?_⟩
          have hdist : dist s' s_star < ε := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right (1 : ℝ) (s_star + ε / 2)]
          obtain ⟨α, β, γ', h1, h2, h3, hs', he'⟩ := hball' hdist
          exact schnyder_tri_sub_range D.p hab hac hbc ht_starT ⟨α, β, γ', h1.le, h2.le, h3.le, hs', he'⟩
        exact not_lt.mpr (le_csSup hK_bdd hs'_mem) hs'_gt
      have hzero_out : ∀ w, w ≠ a → w ≠ b → w ≠ c → x_star.1 w = 0 := by
        intro w h1 h2 h3; by_contra hne
        have := hx_supp w hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> contradiction
      have hsum3 : x_star.1 a + x_star.1 b + x_star.1 c = 1 := by
        have hsub : (∑ w ∈ ({a, b, c} : Finset (Fin m)), x_star.1 w) = ∑ w : Fin m, x_star.1 w := by
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          exact hzero_out w hw.1 hw.2.1 hw.2.2
        calc x_star.1 a + x_star.1 b + x_star.1 c
            = ∑ w ∈ ({a, b, c} : Finset (Fin m)), x_star.1 w := by
              rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
                  Finset.sum_singleton]; ring
          _ = ∑ w : Fin m, x_star.1 w := hsub
          _ = 1 := x_star.2.2.1
      have haff3 : x_star.1 a • D.p a + x_star.1 b • D.p b + x_star.1 c • D.p c = γ s_star := by
        rw [← hx_star]; unfold affineMap
        have hsub : (∑ w ∈ ({a, b, c} : Finset (Fin m)), x_star.1 w • D.p w) = ∑ w : Fin m, x_star.1 w • D.p w := by
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          simp [hzero_out w hw.1 hw.2.1 hw.2.2]
        rw [← hsub, Finset.sum_insert (by simp [hab, hac]),
            Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, add_assoc]
      have hex_edge : ∃ u v w : Fin m, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
          ({a, b, c} : Finset (Fin m)) = {u, v, w} ∧
          ∃ (α β : ℝ), 0 < α ∧ 0 < β ∧ α + β = 1 ∧ α • D.p u + β • D.p v = γ s_star := by
        have hzero : x_star.1 a = 0 ∨ x_star.1 b = 0 ∨ x_star.1 c = 0 := by
          by_contra hpos; push Not at hpos
          exact hnot_open ⟨x_star.1 a, x_star.1 b, x_star.1 c,
            lt_of_le_of_ne (x_star.2.1 a) (Ne.symm hpos.1),
            lt_of_le_of_ne (x_star.2.1 b) (Ne.symm hpos.2.1),
            lt_of_le_of_ne (x_star.2.1 c) (Ne.symm hpos.2.2), hsum3, haff3⟩
        have hno_vert : ∀ z : Fin m, D.p z ≠ γ s_star := fun z h =>
          hseg_avoids z s_star hs_mem.1.1 hs_mem.1.2 h.symm
        rcases hzero with ha0 | hb0 | hc0
        · have hb_pos : 0 < x_star.1 b := lt_of_le_of_ne (x_star.2.1 b) (fun hb0 => by
            have hc1 : x_star.1 c = 1 := by linarith
            rw [ha0, ← hb0, hc1, zero_smul, zero_smul, zero_add, zero_add, one_smul] at haff3
            exact hno_vert c haff3)
          have hc_pos : 0 < x_star.1 c := lt_of_le_of_ne (x_star.2.1 c) (fun hc0 => by
            have hb1 : x_star.1 b = 1 := by linarith
            rw [ha0, hb1, ← hc0, zero_smul, zero_smul, zero_add, add_zero, one_smul] at haff3
            exact hno_vert b haff3)
          exact ⟨b, c, a, hbc, hab.symm, hac.symm, by ext z; simp; tauto,
            x_star.1 b, x_star.1 c, hb_pos, hc_pos, by linarith, by simpa [ha0] using haff3⟩
        · have ha_pos : 0 < x_star.1 a := lt_of_le_of_ne (x_star.2.1 a) (fun ha0 => by
            have hc1 : x_star.1 c = 1 := by linarith
            rw [← ha0, hb0, hc1, zero_smul, zero_smul, zero_add, zero_add, one_smul] at haff3
            exact hno_vert c haff3)
          have hc_pos : 0 < x_star.1 c := lt_of_le_of_ne (x_star.2.1 c) (fun hc0 => by
            have ha1 : x_star.1 a = 1 := by linarith
            rw [ha1, hb0, ← hc0, zero_smul, zero_smul, add_zero, add_zero, one_smul] at haff3
            exact hno_vert a haff3)
          exact ⟨a, c, b, hac, hab, hbc.symm, by ext z; simp; tauto,
            x_star.1 a, x_star.1 c, ha_pos, hc_pos, by linarith, by simpa [hb0] using haff3⟩
        · have ha_pos : 0 < x_star.1 a := lt_of_le_of_ne (x_star.2.1 a) (fun ha0 => by
            have hb1 : x_star.1 b = 1 := by linarith
            rw [← ha0, hb1, hc0, zero_smul, zero_smul, zero_add, add_zero, one_smul] at haff3
            exact hno_vert b haff3)
          have hb_pos : 0 < x_star.1 b := lt_of_le_of_ne (x_star.2.1 b) (fun hb0 => by
            have ha1 : x_star.1 a = 1 := by linarith
            rw [ha1, ← hb0, hc0, zero_smul, zero_smul, add_zero, add_zero, one_smul] at haff3
            exact hno_vert a haff3)
          exact ⟨a, b, c, hab, hac, hbc, rfl,
            x_star.1 a, x_star.1 b, ha_pos, hb_pos, by linarith, by simpa [hc0] using haff3⟩
      obtain ⟨u, v, w₁, huv, huw₁, hvw₁, ht_eq, α, β, hα, hβ, hαβ, hedge_eq⟩ := hex_edge
      have ht₁_mem : ({u, v, w₁} : Finset (Fin m)) ∈ T := ht_eq ▸ ht_starT
      have ht₁S : ({u, v, w₁} : Finset (Fin m)) ∈ insert outer T := Finset.mem_insert_of_mem ht₁_mem
      set t₂ := otherTri hS ht₁S (by simp) (by simp) huv
      have hspec₂ := otherTri_spec hS ht₁S (by simp) (by simp) huv
      have ht₂S : t₂ ∈ insert outer T := hspec₂.1
      have ht₂ne : t₂ ≠ {u, v, w₁} := hspec₂.2.1
      have hu₂ : u ∈ t₂ := hspec₂.2.2.1
      have hv₂ : v ∈ t₂ := hspec₂.2.2.2
      have hγ_int : 0 < (γ s_star) 0 ∧ 0 < (γ s_star) 1 ∧ (γ s_star) 0 + (γ s_star) 1 < 1 := by
        have h0 : (γ s_star) 0 = (1 - s_star) * q₁ 0 + s_star * q₂ 0 := rfl
        have h1 : (γ s_star) 1 = (1 - s_star) * q₁ 1 + s_star * q₂ 1 := rfl
        rw [h0, h1]
        have hs0 := hs_mem.1.1
        have h1m : 0 < 1 - s_star := sub_pos.mpr hs_lt1
        refine ⟨add_pos_of_pos_of_nonneg (mul_pos h1m hq₁_int.1) (mul_nonneg hs0 hq₂.1.le),
                add_pos_of_pos_of_nonneg (mul_pos h1m hq₁_int.2.1) (mul_nonneg hs0 hq₂.2.1.le), ?_⟩
        have ha' : (1 - s_star) * (q₁ 0 + q₁ 1) < 1 - s_star := by
          simpa using mul_lt_mul_of_pos_left hq₁_int.2.2 h1m
        have hb' : s_star * (q₂ 0 + q₂ 1) ≤ s_star := by
          simpa using mul_le_mul_of_nonneg_left hq₂.2.2.le hs0
        linarith
      have ht₂T : t₂ ∈ T := by
        refine (Finset.mem_insert.mp ht₂S).resolve_left ?_
        intro h_eq
        exact D.houter_bdry (h_eq ▸ hu₂) (h_eq ▸ hv₂) huv α β hα.le hβ.le hαβ (hedge_eq.symm ▸ hγ_int)
      set w₂ := thirdVert (hS.1 t₂ ht₂S) hu₂ hv₂ huv
      have hw₂_spec : w₂ ∈ t₂ ∧ w₂ ≠ u ∧ w₂ ≠ v := thirdVert_spec (hS.1 t₂ ht₂S) hu₂ hv₂ huv
      have ht₂_eq : t₂ = {u, v, w₂} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> [exact hu₂; exact hv₂; exact hw₂_spec.1]
        · rw [hS.1 t₂ ht₂S, Finset.card_insert_of_notMem (by simp [huv, hw₂_spec.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [hw₂_spec.2.2.symm]), Finset.card_singleton]
      obtain ⟨W, hW_open, hW_mem, hW_sub⟩ :=
        schnyder_edge_nbhd hS D huv huw₁ hvw₁ hw₂_spec.2.1.symm hw₂_spec.2.2.symm
          ht₁_mem (ht₂_eq ▸ ht₂T) (ht₂_eq ▸ ht₂ne).symm hα hβ hαβ
      rw [hedge_eq] at hW_mem
      obtain ⟨ε, hε, hball'⟩ := Metric.mem_nhds_iff.mp ((hW_open.preimage hγ_cont).mem_nhds hW_mem)
      let s' := min 1 (s_star + ε / 2)
      have hs'_gt : s_star < s' := lt_min hs_lt1 (by linarith)
      have hs'_mem : s' ∈ Kset := by
        refine ⟨⟨by linarith [hs_mem.1.1], min_le_left _ _⟩, hW_sub (hball' ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_right (1 : ℝ) (s_star + ε / 2)]
      exact not_lt.mpr (le_csSup hK_bdd hs'_mem) hs'_gt
    intro q hq
    rw [← hU_closed.closure_eq]
    refine closure_mono hint_sub ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c_tri : E2 := WithLp.toLp 2 ![((1 : ℝ) / 3), ((1 : ℝ) / 3)]
    have hc_dist : ‖c_tri - q‖ ≤ 2 := by
      have hsq : ‖c_tri - q‖ ^ 2 = (1 / 3 - q 0) ^ 2 + (1 / 3 - q 1) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
        simp [c_tri, Real.norm_eq_abs, sq_abs]
      have hle : (1 / 3 - q 0) ^ 2 + (1 / 3 - q 1) ^ 2 ≤ 4 := by nlinarith [hq.1, hq.2.1, hq.2.2]
      nlinarith [norm_nonneg (c_tri - q)]
    set t := min (1 / 2) (ε / 4)
    have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - t) • q + t • c_tri, ?_, ?_⟩
    · have h0 : ((1 - t) • q + t • c_tri) 0 = (1 - t) * q 0 + t * (1 / 3) := rfl
      have h1 : ((1 - t) • q + t • c_tri) 1 = (1 - t) * q 1 + t * (1 / 3) := rfl
      have h1mt : 0 ≤ 1 - t := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [h0]; exact add_pos_of_nonneg_of_pos (mul_nonneg h1mt hq.1) (by linarith)
      · rw [h1]; exact add_pos_of_nonneg_of_pos (mul_nonneg h1mt hq.2.1) (by linarith)
      · rw [h0, h1]
        have hq' : (1 - t) * (q 0 + q 1) ≤ 1 - t := by
          simpa using mul_le_mul_of_nonneg_left hq.2.2 h1mt
        linarith
    · rw [dist_eq_norm, show q - ((1 - t) • q + t • c_tri) = -(t • (c_tri - q)) by module,
          norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
      have ht_le : t ≤ ε / 4 := min_le_right (1 / 2 : ℝ) (ε / 4)
      have hmul : t * ‖c_tri - q‖ ≤ (ε / 4) * 2 :=
        mul_le_mul ht_le hc_dist (norm_nonneg _) (by linarith)
      linarith


private theorem exists_schnyder_data {m : ℕ} {T : Finset (Finset (Fin m))}
    {outer : Finset (Fin m)} (houter_card : outer.card = 3) (houter_notmem : outer ∉ T)
    (hS : IsSphereTriangulation m (insert outer T)) :
    Nonempty (SchnyderData m T outer) := by
  set S := insert outer T
  have houter_mem : outer ∈ S := Finset.mem_insert_self outer T
  obtain ⟨D, hFinD, M, d₀, eV, eF, hM, hV3, hd₀_out, hadj_iff, hinc_iff⟩ :=
    exists_oriented_triangulation hS houter_mem
  obtain ⟨reg, hI_out, _, _, hI_face⟩ := exists_face_region M hM hV3 d₀
  have hF_card : Fintype.card (IntFace M d₀) = T.card := by
    have h1 : Fintype.card (IntFace M d₀) = Fintype.card M.Face - 1 := by
      rw [Fintype.card_subtype_compl,
        show Fintype.card {x : M.Face // x = M.face d₀} = 1 from Fintype.card_unique]
    have h2 : Fintype.card M.Face = S.card := by
      rw [Fintype.card_congr eF, Fintype.card_coe]
    have h3 : S.card = T.card + 1 := Finset.card_insert_of_notMem houter_notmem
    omega
  have hT_pos : 0 < T.card := by
    obtain ⟨u₀⟩ := hS.2.2.1.nonempty
    obtain ⟨d, hd, cyc, hcyc_inj, hcyc_ne, _⟩ := hS.2.1 u₀
    have hcard : (insert u₀ (Finset.univ.image cyc)).card = d + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [hcyc_ne]),
          Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin]
    have hle : (insert u₀ (Finset.univ.image cyc)).card ≤ m := by
      simpa using Finset.card_le_univ (insert u₀ (Finset.univ.image cyc))
    have heuler := hS.2.2.2
    have hScard : S.card = T.card + 1 := Finset.card_insert_of_notMem houter_notmem
    omega
  let N : ℝ := (Fintype.card (IntFace M d₀) : ℝ)
  have hN_pos : 0 < N := by
    dsimp only [N]; rw [hF_card]; exact Nat.cast_pos.mpr hT_pos
  let f : Fin m → Fin 3 → ℝ := fun v c => ((regSet reg (eV.symm v) c).card : ℝ) / N
  have hf_nonneg : ∀ v c, 0 ≤ f v c := fun v c => div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hf_sum : ∀ v : Fin m, f v 0 + f v 1 + f v 2 = 1 := by
    intro v
    have hnat : Fintype.card (IntFace M d₀) = ∑ c : Fin 3, (regSet reg (eV.symm v) c).card := by
      simpa [regSet] using (Finset.card_eq_sum_card_fiberwise (f := reg (eV.symm v))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    rw [Fin.sum_univ_three] at hnat
    dsimp only [f, N]
    rw [← add_div, ← add_div]
    have hcast : ((regSet reg (eV.symm v) 0).card : ℝ) + ((regSet reg (eV.symm v) 1).card : ℝ) +
        ((regSet reg (eV.symm v) 2).card : ℝ) = (Fintype.card (IntFace M d₀) : ℝ) := by
      exact_mod_cast hnat.symm
    rw [hcast, div_self hN_pos.ne']
  let p : Fin m → E2 := fun v => WithLp.toLp 2 ![f v 0, f v 1]
  have hface_sep : ∀ t ∈ T, ∀ z ∉ t, ∃ c : Fin 3, ∀ a ∈ t, f a c < f z c := by
    intro t ht z hzt
    have htS : t ∈ S := Finset.mem_insert_of_mem ht
    let F_face : M.Face := eF.symm ⟨t, htS⟩
    have hF_ne : F_face ≠ M.face d₀ := by
      intro heq
      have h1 := congrArg (fun x => (eF x).1) heq
      rw [eF.apply_symm_apply, hd₀_out] at h1
      exact houter_notmem (h1 ▸ ht)
    let F : IntFace M d₀ := ⟨F_face, hF_ne⟩
    refine ⟨reg (eV.symm z) F, fun a ha => ?_⟩
    have hinc_a : M.incident (eV.symm a) F.1 := by
      rw [hinc_iff, eV.apply_symm_apply]
      simpa [F, F_face] using ha
    have hza : eV.symm z ≠ eV.symm a := fun h => hzt (eV.symm.injective h ▸ ha)
    have hss := hI_face F (eV.symm a) (eV.symm z) hinc_a hza
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Finset.card_lt_card hss)) hN_pos
  have hedge : ∀ a b z : Fin m, (oneSkeleton S).Adj a b → z ≠ a → z ≠ b →
      ∃ c : Fin 3, f a c < f z c ∧ f b c < f z c := by
    intro a b z hab hza hzb
    have hMadj : M.graph.Adj (eV.symm a) (eV.symm b) :=
      (hadj_iff _ _).mpr (by simpa using hab)
    obtain ⟨_, e, he1, he2⟩ := hMadj
    have hne_f := M.tri_face_ne_α hM e
    by_cases hf : M.face e ≠ M.face d₀
    · let F : IntFace M d₀ := ⟨M.face e, hf⟩
      have h1 := hI_face F (eV.symm a) (eV.symm z) (he1 ▸ ⟨e, rfl, rfl⟩) (fun h => hza (eV.symm.injective h))
      have h2 := hI_face F (eV.symm b) (eV.symm z) (he2 ▸ ⟨M.φ e, M.src_φ e, M.face_φ e⟩) (fun h => hzb (eV.symm.injective h))
      exact ⟨reg (eV.symm z) F,
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (Finset.card_lt_card h1)) hN_pos,
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (Finset.card_lt_card h2)) hN_pos⟩
    · push Not at hf
      have hf' : M.face (M.α e) ≠ M.face d₀ := fun h => hne_f (hf.trans h.symm)
      let F : IntFace M d₀ := ⟨M.face (M.α e), hf'⟩
      have hinc_a : M.incident (M.src e) F.1 :=
        ⟨M.φ (M.α e), by rw [M.src_φ]; simp [DartMap.dst, M.α_sq], M.face_φ (M.α e)⟩
      have h1 := hI_face F (eV.symm a) (eV.symm z) (he1 ▸ hinc_a) (fun h => hza (eV.symm.injective h))
      have h2 := hI_face F (eV.symm b) (eV.symm z) (he2 ▸ ⟨M.α e, rfl, rfl⟩) (fun h => hzb (eV.symm.injective h))
      exact ⟨reg (eV.symm z) F,
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (Finset.card_lt_card h1)) hN_pos,
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (Finset.card_lt_card h2)) hN_pos⟩
  let v₀ := eV (M.src d₀)
  let v₁ := eV (M.dst d₀)
  let e_last := (M.σ ^ (M.vertDeg (M.src d₀) - 1)) d₀
  let v₂ := eV (M.dst e_last)
  have hv₀_out : v₀ ∈ outer := by rw [← hd₀_out, ← hinc_iff]; exact ⟨d₀, rfl, rfl⟩
  have hv₁_out : v₁ ∈ outer := by rw [← hd₀_out, ← hinc_iff]; exact ⟨M.φ d₀, M.src_φ d₀, M.face_φ d₀⟩
  have hv₂_out : v₂ ∈ outer := by
    rw [← hd₀_out, ← hinc_iff]
    refine ⟨M.α e_last, rfl, ?_⟩
    rw [M.face_α]
    have hdeg := M.tri_vertDeg_ge_two hM (M.src d₀)
    have hper := (M.vertDeg_eq_min_period d₀).1
    have hstep : M.σ e_last = d₀ := by
      dsimp only [e_last]
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ M.vertDeg (M.src d₀)), hper]
    rw [hstep]
  have hN_ne : (Fintype.card (IntFace M d₀) : ℝ) ≠ 0 := hN_pos.ne'
  have hf_v0 : f v₀ 0 = 1 ∧ f v₀ 1 = 0 ∧ f v₀ 2 = 0 := by
    have h0 : regSet reg (eV.symm v₀) 0 = Finset.univ := by ext F; simp [regSet, v₀, (hI_out F).1]
    have h1 : regSet reg (eV.symm v₀) 1 = ∅ := by ext F; simp [regSet, v₀, (hI_out F).1]
    have h2 : regSet reg (eV.symm v₀) 2 = ∅ := by ext F; simp [regSet, v₀, (hI_out F).1]
    refine ⟨?_, ?_, ?_⟩
    · simp only [f, N, h0, Finset.card_univ]; exact div_self hN_ne
    · simp only [f, h1, Finset.card_empty, Nat.cast_zero, zero_div]
    · simp only [f, h2, Finset.card_empty, Nat.cast_zero, zero_div]
  have hf_v1 : f v₁ 0 = 0 ∧ f v₁ 1 = 1 ∧ f v₁ 2 = 0 := by
    have h0 : regSet reg (eV.symm v₁) 0 = ∅ := by ext F; simp [regSet, v₁, (hI_out F).2.1]
    have h1 : regSet reg (eV.symm v₁) 1 = Finset.univ := by ext F; simp [regSet, v₁, (hI_out F).2.1]
    have h2 : regSet reg (eV.symm v₁) 2 = ∅ := by ext F; simp [regSet, v₁, (hI_out F).2.1]
    refine ⟨?_, ?_, ?_⟩
    · simp only [f, h0, Finset.card_empty, Nat.cast_zero, zero_div]
    · simp only [f, N, h1, Finset.card_univ]; exact div_self hN_ne
    · simp only [f, h2, Finset.card_empty, Nat.cast_zero, zero_div]
  have hf_v2 : f v₂ 0 = 0 ∧ f v₂ 1 = 0 ∧ f v₂ 2 = 1 := by
    have h0 : regSet reg (eV.symm v₂) 0 = ∅ := by ext F; simp [regSet, v₂, e_last, (hI_out F).2.2]
    have h1 : regSet reg (eV.symm v₂) 1 = ∅ := by ext F; simp [regSet, v₂, e_last, (hI_out F).2.2]
    have h2 : regSet reg (eV.symm v₂) 2 = Finset.univ := by ext F; simp [regSet, v₂, e_last, (hI_out F).2.2]
    refine ⟨?_, ?_, ?_⟩
    · simp only [f, h0, Finset.card_empty, Nat.cast_zero, zero_div]
    · simp only [f, h1, Finset.card_empty, Nat.cast_zero, zero_div]
    · simp only [f, N, h2, Finset.card_univ]; exact div_self hN_ne
  have h01 : v₀ ≠ v₁ := fun h => by have := congrArg (fun x => f x 0) h; linarith [hf_v0.1, hf_v1.1]
  have h02 : v₀ ≠ v₂ := fun h => by have := congrArg (fun x => f x 0) h; linarith [hf_v0.1, hf_v2.1]
  have h12 : v₁ ≠ v₂ := fun h => by have := congrArg (fun x => f x 1) h; linarith [hf_v1.2.1, hf_v2.2.1]
  have houter_eq : outer = {v₀, v₁, v₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [houter_card, Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hframe : ∃ b : Fin 3 ↪ Fin m, Finset.univ.image b = outer ∧
      ∀ i, p (b i) = corner i := by
    let b : Fin 3 ↪ Fin m :=
      ⟨![v₀, v₁, v₂], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact (h01 hij).elim
          | exact (h01 hij.symm).elim
          | exact (h02 hij).elim
          | exact (h02 hij.symm).elim
          | exact (h12 hij).elim
          | exact (h12 hij.symm).elim⟩
    refine ⟨b, ?_, fun i => ?_⟩
    · rw [houter_eq]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    · apply PiLp.ext
      intro j
      fin_cases i <;> fin_cases j
      · exact hf_v0.1
      · exact hf_v0.2.1
      · exact hf_v1.1
      · exact hf_v1.2.1
      · exact hf_v2.1
      · exact hf_v2.2.1
  have houter_bdry : ∀ {u v : Fin m}, u ∈ outer → v ∈ outer → u ≠ v →
      ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      let q := s • p u + t • p v
      ¬ (0 < q 0 ∧ 0 < q 1 ∧ q 0 + q 1 < 1) := by
    intro u v hu hv huv s t hs ht hst q
    rw [houter_eq] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have hq0 : q 0 = s * f u 0 + t * f v 0 := rfl
    have hq1 : q 1 = s * f u 1 + t * f v 1 := rfl
    rintro ⟨hq0p, hq1p, hqsum⟩
    rw [hq0] at hq0p hqsum
    rw [hq1] at hq1p hqsum
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact huv rfl
      | (simp only [hf_v0.1, hf_v0.2.1, hf_v1.1, hf_v1.2.1, hf_v2.1, hf_v2.2.1,
           mul_zero, mul_one, add_zero, zero_add] at hq0p hq1p hqsum; linarith)
  exact ⟨⟨f, p, fun _ => rfl, fun _ => rfl, hf_nonneg, hf_sum, hface_sep, hedge, hframe, houter_bdry⟩⟩

theorem main_H2 :
    ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (outer : Finset (Fin m)),
      outer.card = 3 →
      outer ∉ T →
      IsSphereTriangulation m (insert outer T) →
      ∃ (p : Fin m → E2) (b : Fin 3 ↪ Fin m),
        Finset.univ.image b = outer ∧ (∀ i, p (b i) = corner i) ∧
        Function.Injective (affineMap (T := T) p) ∧
        Set.range (affineMap (T := T) p) = stdTriangle := by
  intro m T outer houter_card houter_notmem hS
  obtain ⟨D⟩ := exists_schnyder_data houter_card houter_notmem hS
  obtain ⟨b, hb, hcorner⟩ := D.hframe
  exact ⟨D.p, b, hb, hcorner, schnyder_affineMap_inj hS D, schnyder_range_eq houter_notmem hS D⟩

end
end SphereFary

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2.SphereFary.main_H2
