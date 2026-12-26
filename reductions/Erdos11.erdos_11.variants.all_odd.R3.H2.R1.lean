import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R3

/-! Split the repeated-hit estimate at 2^20. The first estimate includes all
ordinary primes, even above this cutoff. The second charges only large
Wieferich primes actually hitting the window at least twice, not the entire
Wieferich tail. A prime of order d with t ≥ 2 hits satisfies (t-1)d < L,
so t ≤ 2L/d. No disjointness of the obstruction sets is needed. -/
-- Credit: @frank-embleton
namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H2_R1
open Finset
open scoped Classical

/-- The regular-prime union occupies strictly less than a third of the window. -/
def H1 : Prop := ∀ n L : ℕ, 2^L < n → 50 ≤ L →
  let hits := fun p : ℕ => (Icc 1 L).filter fun l => p^2 ∣ n - 2^l
  let regular := fun p : ℕ => p ≤ 1048576 ∨ ¬ p * p ∣ 2 ^ (p - 1) - 1
  let S := (range (n+1)).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ regular p ∧ 2 ≤ (hits p).card
  3 * (S.biUnion hits).card < L

/-- The only reciprocal orders needed are those of active large Wieferich primes. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 2^50 ≤ n → ¬ Squarefree (n-1) →
  let L := Nat.log 2 n
  let hits := fun p : ℕ => (Icc 1 L).filter fun l => p^2 ∣ n - 2^l
  let S := (range (n+1)).filter fun p => p.Prime ∧ 1048576 < p ∧
    p * p ∣ 2 ^ (p - 1) - 1 ∧ 2 ≤ (hits p).card
  ∑ p ∈ S, 1 / (orderOf (2 : ZMod (p*p)) : ℝ) ≤ 1 / 12

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1af3b022e905ce93b761ed24dcaa981883b507d7/reductions/Erdos11.erdos_11.R1.H1.R1.lean#L316-L357 (via LTS Wiki)
-- Credit: @LordMike
open Finset

/-- The power sequence has precisely one exponent class for each residue it reaches. -/
theorem powers_same_class (m : ℕ) (cop : Nat.Coprime 2 m) (i j shift : ℕ) :
    2^(i+shift) ≡ 2^(j+shift) [MOD m] ↔
      i ≡ j [MOD orderOf (ZMod.unitOfCoprime 2 cop)] := by
  let u := ZMod.unitOfCoprime 2 cop
  have hu : (u : ZMod m) = 2 := by simp [u,ZMod.coe_unitOfCoprime]
  calc
    _ ↔ (u^(i+shift) : (ZMod m)ˣ) = u^(j+shift) := by
      rw [← ZMod.natCast_eq_natCast_iff, ← Units.val_inj]
      simp only [Nat.cast_pow,Nat.cast_ofNat,Units.val_pow_eq_pow_val,hu]
    _ ↔ u^i = u^j := by simp only [pow_add,mul_left_inj]
    _ ↔ _ := pow_eq_pow_iff_modEq

theorem one_class (m n shift : ℕ) (cop : Nat.Coprime 2 m) :
    (∀ j : ℕ, ¬ 2^(j+shift) ≡ n [MOD m]) ∨
      ∃ a : ℕ, ∀ j : ℕ, 2^(j+shift) ≡ n [MOD m] ↔ j ≡ a [MOD orderOf (ZMod.unitOfCoprime 2 cop)] := by
  classical
  by_cases h : ∃ a : ℕ, 2^(a+shift) ≡ n [MOD m]
  · obtain ⟨a,ha⟩ := h
    exact Or.inr ⟨a,fun j => ⟨fun hj => (powers_same_class m cop j a shift).mp (hj.trans ha.symm),
      fun hj => ((powers_same_class m cop j a shift).mpr hj).trans ha⟩⟩
  · exact Or.inl fun j hj => h ⟨j,hj⟩

/-- Sharp uniform upper bound: at most a ceiling number of congruence hits. -/
theorem one_class_bound (m n shift L : ℕ) [NeZero m] (cop : Nat.Coprime 2 m) :
    let r := orderOf (ZMod.unitOfCoprime 2 cop)
    ((range L).filter (fun j => 2^(j+shift) ≡ n [MOD m])).card ≤ L / r + if L % r = 0 then 0 else 1 := by
  intro r
  rcases one_class m n shift cop with absent | ⟨a,cls⟩
  · simp [Finset.filter_eq_empty_iff.mpr (fun j _ => absent j)]
  · have eq : ((range L).filter (fun j => 2^(j+shift) ≡ n [MOD m])) =
        (range L).filter (fun j => j ≡ a [MOD r]) := by
      ext j
      simp only [Finset.mem_filter,cls,r]
    rw [eq,← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (orderOf_pos _) a]
    dsimp only [r]
    split <;> split <;> omega


/-- Repeated hits cost at most twice the reciprocal order times the window length. -/
theorem repeated_cost {n L p : ℕ} (fits : 2^L < n) (hp : p.Prime) (odd : p ≠ 2) :
    let hits := (Icc 1 L).filter fun l => p^2 ∣ n - 2^l
    2 ≤ hits.card → (hits.card : ℝ) ≤ 2 * L * (1 / (orderOf (2 : ZMod (p*p)) : ℝ)) := by
  intro hits many
  let d := orderOf (2 : ZMod (p*p))
  have co : Nat.Coprime 2 (p*p) := by
    rw [← pow_two]
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr odd.symm).pow_right 2
  let : NeZero (p*p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  let A := (range L).filter fun j => 2^(j+1) ≡ n [MOD p*p]
  have sub : hits.card ≤ A.card := by
    apply card_le_card_of_injOn (fun l => l-1)
    · intro l hl
      obtain ⟨hi, hd⟩ := mem_filter.mp hl
      obtain ⟨lo, up⟩ := mem_Icc.mp hi
      have le := (Nat.pow_le_pow_right (by decide : 0 < 2) up).trans fits.le
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by dsimp; omega), ?_⟩
      rw [Nat.sub_add_cancel lo, Nat.modEq_iff_dvd' le, ← pow_two]
      exact hd
    · intro i hi j hj eq
      have h1 := (mem_Icc.mp (mem_filter.mp hi).1).1
      have h2 := (mem_Icc.mp (mem_filter.mp hj).1).1
      dsimp at eq
      omega
  have h := one_class_bound (p*p) n 1 L co
  dsimp only at h
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at h
  have hq : hits.card ≤ L / d + if L % d = 0 then 0 else 1 :=
    sub.trans h
  have hd : 0 < d := by
    have hpos := orderOf_pos (ZMod.unitOfCoprime 2 co)
    rwa [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at hpos
  have gap : (hits.card - 1) * d < L := by
    split at hq
    · have hlt : hits.card - 1 < L / d := by omega
      exact (Nat.mul_lt_mul_of_pos_right hlt hd).trans_le (Nat.div_mul_le_self L _)
    · rename_i hne
      have hle : hits.card - 1 ≤ L / d := by omega
      have hmul := Nat.mul_le_mul_right (d) hle
      have hr := Nat.div_add_mod L (d)
      rw [Nat.mul_comm] at hr
      omega
  have dbl : hits.card * d ≤ 2 * L := by
    have h := Nat.mul_le_mul_right d (show hits.card ≤ 2 * (hits.card - 1) by omega)
    rw [mul_assoc] at h
    omega
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)]
  exact_mod_cast dbl

theorem window_fits {n : ℕ} (hn : Odd n) (large : 2^50 ≤ n) :
    2 ^ Nat.log 2 n < n ∧ 50 ≤ Nat.log 2 n := by
  have lo := Nat.le_log_of_pow_le (by decide : 1 < 2) large
  have heven : Even (2 ^ Nat.log 2 n : ℕ) := even_two.pow_of_ne_zero (by omega)
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self _ (by omega)
  exact ⟨lt_of_le_of_ne hle fun e => (Nat.not_even_iff_odd.mpr hn) (e ▸ heven), lo⟩

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_all_odd_R3.H2 := by
  intro ordinary tail n hn large nonsq
  obtain ⟨fits, lo⟩ := window_fits hn large
  let L := Nat.log 2 n
  let hits := fun p : ℕ => (Icc 1 L).filter fun l => p^2 ∣ n - 2^l
  let regular := fun p : ℕ => p ≤ 1048576 ∨ ¬ p * p ∣ 2 ^ (p - 1) - 1
  let A := (range (n+1)).filter fun p =>
    p.Prime ∧ p ≠ 2 ∧ regular p ∧ 2 ≤ (hits p).card
  let B := (range (n+1)).filter fun p => p.Prime ∧ 1048576 < p ∧
    p * p ∣ 2 ^ (p - 1) - 1 ∧ 2 ≤ (hits p).card
  let free := fun l => ∀ p : ℕ, p.Prime → l ∈ hits p → hits p = {l}
  have ru : 3 * (A.biUnion hits).card < L := ordinary n L fits lo
  have rv : 6 * (B.biUnion hits).card ≤ L := by
    have budget : ∑ p ∈ B, 1 / (orderOf (2 : ZMod (p*p)) : ℝ) ≤ 1 / 12 :=
      tail n hn large nonsq
    have bound : ((B.biUnion hits).card : ℝ) ≤ 2 * L * (1 / 12 : ℝ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ 2 * (L:ℝ)))
      refine (Nat.cast_le.mpr (card_biUnion_le (s := B) (t := hits))).trans ?_
      rw [Nat.cast_sum, mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨_, pr, big, _, many⟩ := mem_filter.mp hp
      exact repeated_cost fits pr (by omega) many
    have r : 6 * ((B.biUnion hits).card : ℝ) ≤ L := by linarith
    exact_mod_cast r
  have bad : ((Icc 1 L).filter (fun l => ¬free l)) ⊆ A.biUnion hits ∪ B.biUnion hits := by
    intro l hl
    have h := (mem_filter.mp hl).2
    unfold free at h
    push Not at h
    obtain ⟨p, pr, hlp, pair⟩ := h
    have h := mem_filter.mp hlp
    obtain ⟨lo, up⟩ := mem_Icc.mp h.1
    have lt := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) up) fits
    have dvd : p ∣ n - 2^l := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h.2
    have odd : p ≠ 2 := by
      intro eq
      rw [eq] at dvd
      have h2 := dvd_add dvd (dvd_pow_self 2 (by omega : l ≠ 0))
      rw [Nat.sub_add_cancel lt.le] at h2
      exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h2)
    have small : p ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dvd).trans (Nat.sub_le _ _)))
    have many : 2 ≤ (hits p).card := by
      by_contra! hlt
      apply pair
      ext x
      rw [mem_singleton]
      exact ⟨fun hx => card_le_one.mp (by omega : (hits p).card ≤ 1) x hx l hlp,
        fun eq => eq.symm ▸ hlp⟩
    by_cases reg : regular p
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨small, pr, odd, reg, many⟩, hlp⟩)
    · unfold regular at reg
      push Not at reg
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨small, pr, reg.1, reg.2, many⟩, hlp⟩)
  have total := (card_le_card bad).trans (card_union_le _ _)
  have part := card_filter_add_card_filter_not (s := Icc 1 L) free
  have sz : (Icc 1 L).card = L := by simp
  change (Icc 1 L).card < 2 * ((Icc 1 L).filter free).card
  omega

end OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H2_R1
