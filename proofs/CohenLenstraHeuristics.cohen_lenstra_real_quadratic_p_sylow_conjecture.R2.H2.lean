import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R2
import Mathlib

-- Step CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture.R2.H2
-- Credit: @longvvy

/-!
# Finite Exhaustion of the Real-Quadratic Cohen–Lenstra Mass

We prove `OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R2.H2`:
given an odd prime `p`, a finite abelian `p`-group `G`, and `b > cohenLenstraWeight p 1 G`,
there exist finitely many pairwise non-isomorphic finite abelian `p`-groups `B₁, ..., Bₙ`
(none isomorphic to `G`) and reals `cᵢ < cohenLenstraWeight p 1 Bᵢ` with `1 - b < ∑ cᵢ`.

## Proof Outline (Elementary Random Matrix Cokernel Method)
1. **Weierstrass Product Tail Bound**:
   For `g k = p^{-(k+2)}`, the Euler product `P_inf = ∏' k, (1 - g k)` converges to a positive
   real and satisfies `P_inf / P_N = ∏' k, (1 - g (k + N)) ≥ 1 - p^{-(N+1)}`.
2. **Random `N × (N+1)` Matrices over `R = ZMod (p^M)`**:
   For `A : Fin (N+1) → (Fin N → R)`, form the cokernel `Q A = (Fin N → R) ⧸ imA A`.
   On the good event `E = {A | ∀ x : Q A, p^{M-1} • x = 0}`, the complement is bounded via an
   elementary cyclic-extension lemma giving a surjective `φ : (Fin N → R) →+ R` vanishing on
   the columns of `A`, yielding `|E| / |Mat| ≥ 1 - p^{-M}`.
3. **Isomorphism-Class Upper Bound**:
   Double counting pairs `(A, π)` with `π : (Fin N → R) ↠ Qᵢ` and `imA A = ker π`, bounding
   the number of `(N+1)`-generator tuples of `ker π` via its `ZMod p`-quotient of dimension `≥ N`,
   and counting full-row-rank `N × (N+1)` matrices over `ZMod p` yields
   `|Eᵢ| / |Mat| ≤ P_N / (|Bᵢ| · |Aut(Bᵢ)|)`.
4. **Conclusion**:
   Choose `N = M` large enough that `(1 - p^{-M}) · (P_inf / P_N) > 1 - (b - w(G))`, sum over
   isomorphism classes in `E`, drop the at most one class isomorphic to `G`, and subtract a
   tiny uniform slack.
-/

namespace OMA.P_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R2_H2

open scoped BigOperators Classical
open CohenLenstraHeuristics

noncomputable section

/- ### Section 1: Euler Product and Weierstrass Tail Bound -/

private lemma weierstrass_prod_ge (a : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1)
    (s : Finset ℕ) : 1 - ∑ k ∈ s, a k ≤ ∏ k ∈ s, (1 - a k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hp1 : ∏ k ∈ s, (1 - a k) ≤ 1 :=
      Finset.prod_le_one (fun k _ => sub_nonneg.mpr (h1 k)) (fun k _ => sub_le_self 1 (h0 k))
    nlinarith [h0 x]

private lemma hasProd_one_sub_of_summable (a : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1)
    (hs : Summable a) :
    HasProd (fun k => 1 - a k) (∏' k : ℕ, (1 - a k)) ∧
      1 - ∑' k : ℕ, a k ≤ ∏' k : ℕ, (1 - a k) := by
  have hnn : ∀ k, 0 ≤ 1 - a k := fun k => sub_nonneg.mpr (h1 k)
  have hbdd : BddBelow (Set.range fun s : Finset ℕ => ∏ k ∈ s, (1 - a k)) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg fun k _ => hnn k⟩
  have hanti : Antitone (fun s : Finset ℕ => ∏ k ∈ s, (1 - a k)) := fun s t hst => by
    dsimp only
    rw [← Finset.sdiff_union_of_subset hst, Finset.prod_union Finset.sdiff_disjoint]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ => hnn k)
      (Finset.prod_le_one (fun k _ => hnn k) fun k _ => sub_le_self 1 (h0 k))
  have htend : Filter.Tendsto (fun s : Finset ℕ => ∏ k ∈ s, (1 - a k))
      Filter.atTop (nhds (⨅ s : Finset ℕ, ∏ k ∈ s, (1 - a k))) :=
    tendsto_atTop_ciInf hanti hbdd
  have hp : HasProd (fun k => 1 - a k) (⨅ s : Finset ℕ, ∏ k ∈ s, (1 - a k)) := htend
  refine ⟨hp.tprod_eq ▸ hp, ?_⟩
  rw [hp.tprod_eq]
  refine le_ciInf fun s => ?_
  have hle : ∑ k ∈ s, a k ≤ ∑' k : ℕ, a k := hs.sum_le_tsum s fun k _ => h0 k
  linarith [weierstrass_prod_ge a h0 h1 s]

private def clTerm (p k : ℕ) : ℝ := (p : ℝ) ^ (-((k + 2 : ℕ) : ℤ))

private lemma clTerm_eq_geom (p k : ℕ) :
    clTerm p k = ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ k := by
  rw [clTerm, zpow_neg, zpow_natCast, inv_pow, inv_pow, ← mul_inv, ← pow_add, add_comm]

private lemma clTerm_nonneg (p k : ℕ) : 0 ≤ clTerm p k := by
  simp only [clTerm]; positivity

private lemma clTerm_lt_one {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : clTerm p k < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  rw [clTerm_eq_geom]
  have hi0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have h1 : ((p : ℝ)⁻¹) ^ 2 < 1 := pow_lt_one₀ hi0 hi1 (by norm_num)
  have h2 : ((p : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ hi0 hi1.le
  nlinarith

private lemma clTerm_summable_shift {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    HasSum (fun k => clTerm p (k + N)) (((p : ℝ) ^ (N + 1) * ((p : ℝ) - 1))⁻¹) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hpm : (p : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hi0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hgeom := hasSum_geometric_of_lt_one hi0 hi1
  have hmul := hgeom.mul_left (((p : ℝ)⁻¹) ^ (N + 2))
  have hfn : (fun k => ((p : ℝ)⁻¹) ^ (N + 2) * ((p : ℝ)⁻¹) ^ k) = (fun k => clTerm p (k + N)) := by
    ext k
    rw [clTerm_eq_geom]
    simp only [← pow_add]
    congr 1
    omega
  rw [hfn] at hmul
  have hval : ((p : ℝ)⁻¹) ^ (N + 2) * (1 - (p : ℝ)⁻¹)⁻¹ =
      ((p : ℝ) ^ (N + 1) * ((p : ℝ) - 1))⁻¹ := by
    have hsub : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by
      field_simp [hp0]
    rw [hsub, inv_div, inv_pow, div_eq_mul_inv, ← mul_assoc,
      show (p : ℝ) ^ (N + 2) = (p : ℝ) ^ (N + 1) * (p : ℝ) by rw [pow_succ]]
    field_simp [hp0, hpm]
  rwa [hval] at hmul

private lemma euler_prod_pos_and_tail {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    0 < (∏' k : ℕ, (1 - clTerm p k)) ∧
      0 < (∏ k ∈ Finset.range N, (1 - clTerm p k)) ∧
      1 - (p : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) ≤
        (∏' k : ℕ, (1 - clTerm p k)) / (∏ k ∈ Finset.range N, (1 - clTerm p k)) := by
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hPN_pos : 0 < ∏ k ∈ Finset.range N, (1 - clTerm p k) :=
    Finset.prod_pos fun k _ => sub_pos.mpr (clTerm_lt_one hp k)
  have h0s : HasSum (clTerm p) (((p : ℝ) ^ 1 * ((p : ℝ) - 1))⁻¹) := by
    simpa only [Nat.add_zero] using clTerm_summable_shift hp 0
  have h0p := hasProd_one_sub_of_summable (clTerm p) (clTerm_nonneg p)
    (fun k => (clTerm_lt_one hp k).le) h0s.summable
  have hPinf_pos : 0 < ∏' k : ℕ, (1 - clTerm p k) := by
    have hts : ∑' k : ℕ, clTerm p k = ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
      rw [h0s.tsum_eq, pow_one]
    have hle : ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith)
    linarith [h0p.2]
  have hNs := clTerm_summable_shift hp N
  have hNp := hasProd_one_sub_of_summable (fun k => clTerm p (k + N))
    (fun k => clTerm_nonneg p (k + N)) (fun k => (clTerm_lt_one hp (k + N)).le) hNs.summable
  have hsplit : (∏' k : ℕ, (1 - clTerm p k)) =
      (∏ k ∈ Finset.range N, (1 - clTerm p k)) * ∏' k : ℕ, (1 - clTerm p (k + N)) := by
    have ht1 : Filter.Tendsto (fun k : ℕ => ∏ i ∈ Finset.range (k + N), (1 - clTerm p i))
        Filter.atTop (nhds (∏' i : ℕ, (1 - clTerm p i))) :=
      h0p.1.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat N)
    have ht2 : Filter.Tendsto
        (fun k : ℕ => (∏ i ∈ Finset.range N, (1 - clTerm p i)) *
          ∏ i ∈ Finset.range k, (1 - clTerm p (i + N)))
        Filter.atTop
        (nhds ((∏ i ∈ Finset.range N, (1 - clTerm p i)) *
          ∏' i : ℕ, (1 - clTerm p (i + N)))) :=
      tendsto_const_nhds.mul hNp.1.tendsto_prod_nat
    have heq : (fun k : ℕ => ∏ i ∈ Finset.range (k + N), (1 - clTerm p i)) =
        (fun k : ℕ => (∏ i ∈ Finset.range N, (1 - clTerm p i)) *
          ∏ i ∈ Finset.range k, (1 - clTerm p (i + N))) := by
      ext k
      rw [Nat.add_comm k N, Finset.prod_range_add]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [Nat.add_comm N i]
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hdiv : (∏' k : ℕ, (1 - clTerm p k)) / (∏ k ∈ Finset.range N, (1 - clTerm p k)) =
      ∏' k : ℕ, (1 - clTerm p (k + N)) := by
    rw [hsplit, mul_div_cancel_left₀ _ hPN_pos.ne']
  refine ⟨hPinf_pos, hPN_pos, ?_⟩
  rw [hdiv]
  have hts : ∑' k : ℕ, clTerm p (k + N) = ((p : ℝ) ^ (N + 1) * ((p : ℝ) - 1))⁻¹ := hNs.tsum_eq
  have hbound : ((p : ℝ) ^ (N + 1) * ((p : ℝ) - 1))⁻¹ ≤ (p : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (by nlinarith [show (0 : ℝ) < (p : ℝ) ^ (N + 1) by positivity])
  linarith [hNp.2]

private lemma cohenLenstraWeight_congr {p u : ℕ} {A B : Type*}
    [CommGroup A] [Finite A] [CommGroup B] [Finite B] (e : A ≃* B) :
    cohenLenstraWeight p u A = cohenLenstraWeight p u B := by
  let ae : (A ≃* A) ≃ (B ≃* B) :=
    { toFun := fun f => (e.symm.trans f).trans e
      invFun := fun f => (e.trans f).trans e.symm
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  simp only [cohenLenstraWeight, Nat.card_congr e.toEquiv, Nat.card_congr ae]

private lemma cohenLenstraWeight_one_pos {p : ℕ} (hp : 2 ≤ p) {G : Type*}
    [CommGroup G] [Finite G] : 0 < cohenLenstraWeight p 1 G := by
  have hP := (euler_prod_pos_and_tail hp 0).1
  have hG : 0 < Nat.card G := Nat.card_pos
  have hA : 0 < Nat.card (G ≃* G) := Nat.card_pos
  simp only [cohenLenstraWeight, pow_one]
  exact div_pos hP (by exact_mod_cast Nat.mul_pos hG hA)

/- ### Section 2: Elementary Cyclic-Extension Lemma -/

private lemma addSubgroup_card_le {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (H : AddSubgroup Q) : Nat.card H ≤ Nat.card Q :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private lemma addSubgroup_card_eq_filter {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (H : AddSubgroup Q) : (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma addOrderOf_eq_prime_pow_of_kill {Q : Type*} [AddCommGroup Q]
    {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) {y : Q}
    (hk : p ^ M • y = 0) (hne : p ^ (M - 1) • y ≠ 0) :
    addOrderOf y = p ^ M := by
  have hdvd : addOrderOf y ∣ p ^ M := addOrderOf_dvd_of_nsmul_eq_zero hk
  obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  by_cases hj : j = M
  · simpa [hj] using hjeq
  · have hle : j ≤ M - 1 := by omega
    have hd : addOrderOf y ∣ p ^ (M - 1) := by
      rw [hjeq]
      exact pow_dvd_pow p hle
    exact (hne (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd)).elim

private lemma zmod_intCast_eq_iff {n : ℕ} {a b : ℤ} :
    (a : ZMod n) = (b : ZMod n) ↔ (n : ℤ) ∣ a - b := by
  constructor
  · intro h
    have h0 : ((a - b : ℤ) : ZMod n) = 0 := by rw [Int.cast_sub, h, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) n).mp h0
  · intro h
    have h0 : ((a - b : ℤ) : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) n).mpr h
    rw [Int.cast_sub, sub_eq_zero] at h0
    exact h0

private lemma extend_hom_one_step {Q : Type*} [AddCommGroup Q] {p M : ℕ}
    (hp : p.Prime) (hkill : ∀ z : Q, p ^ M • z = 0)
    (H : AddSubgroup Q) (φ : H →+ ZMod (p ^ M)) (z : Q) :
    ∃ φ' : (H ⊔ AddSubgroup.zmultiples z : AddSubgroup Q) →+ ZMod (p ^ M),
      ∀ h : H, φ' ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ = φ h := by
  have hpM_pos : 0 < p ^ M := pow_pos hp.pos M
  have hex : ∃ n : ℕ, 0 < n ∧ n • z ∈ H := ⟨p ^ M, hpM_pos, by rw [hkill z]; exact H.zero_mem⟩
  let d : ℕ := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_mem : d • z ∈ H := (Nat.find_spec hex).2
  have hd_dvd_iff : ∀ m : ℤ, m • z ∈ H ↔ (d : ℤ) ∣ m := by
    intro m
    constructor
    · intro hm
      have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have heq : (d : ℤ) * (m / d) + m % d = m := Int.mul_ediv_add_emod m d
      have hrem_mem : (m % d) • z ∈ H := by
        have hsub : m • z - (m / d) • (d • z) = (m % d) • z := by
          rw [sub_eq_add_neg, ← natCast_zsmul z d, ← mul_zsmul, ← neg_zsmul, ← add_zsmul]
          congr 1
          linarith
        rw [← hsub]
        exact H.sub_mem hm (H.zsmul_mem hd_mem (m / d))
      have hnn : 0 ≤ m % d := Int.emod_nonneg m hd_ne
      have hlt : m % d < (d : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hd_pos)
      by_contra hndvd
      have hrem_ne : m % d ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
      have htn : ((m % d).toNat : ℤ) = m % d := Int.toNat_of_nonneg hnn
      have hn_pos : 0 < (m % d).toNat := by omega
      have hn_lt : (m % d).toNat < d := by omega
      have hn_mem : (m % d).toNat • z ∈ H := by
        rw [← natCast_zsmul, htn]
        exact hrem_mem
      exact Nat.find_min hex hn_lt ⟨hn_pos, hn_mem⟩
    · rintro ⟨k, rfl⟩
      rw [mul_comm, mul_zsmul, natCast_zsmul]
      exact H.zsmul_mem hd_mem k
  have hd_dvd : d ∣ p ^ M := by
    have : ((p ^ M : ℕ) : ℤ) • z ∈ H := by rw [natCast_zsmul, hkill z]; exact H.zero_mem
    have hzd := (hd_dvd_iff ((p ^ M : ℕ) : ℤ)).mp this
    exact_mod_cast hzd
  let q : ℕ := p ^ M / d
  have hdq : d * q = p ^ M := Nat.mul_div_cancel' hd_dvd
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hdq
    exact hpM_pos.ne' hdq.symm
  let a : ZMod (p ^ M) := φ ⟨d • z, hd_mem⟩
  have hqa : q • a = 0 := by
    change q • φ ⟨d • z, hd_mem⟩ = 0
    rw [← map_nsmul]
    have hzero : q • (⟨d • z, hd_mem⟩ : H) = 0 := by
      apply Subtype.ext
      change q • (d • z) = 0
      rw [← mul_nsmul, hdq]
      exact hkill z
    rw [hzero, map_zero]
  have hd_dvd_a : d ∣ a.val := by
    have : NeZero (p ^ M) := ⟨hpM_pos.ne'⟩
    have hcast : ((q * a.val : ℕ) : ZMod (p ^ M)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hqa
    have hpMdvd : p ^ M ∣ q * a.val := (ZMod.natCast_eq_zero_iff (q * a.val) (p ^ M)).mp hcast
    have hqd_dvd : q * d ∣ q * a.val := calc
      q * d = d * q := mul_comm q d
      _ = p ^ M := hdq
      _ ∣ q * a.val := hpMdvd
    exact (Nat.mul_dvd_mul_iff_left hq_pos).mp hqd_dvd
  let r : ZMod (p ^ M) := ((a.val / d : ℕ) : ZMod (p ^ M))
  have hdr : d • r = a := by
    have : NeZero (p ^ M) := ⟨hpM_pos.ne'⟩
    change d • ((a.val / d : ℕ) : ZMod (p ^ M)) = a
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd_a, ZMod.natCast_zmod_val]
  have hrep : ∀ x : (H ⊔ AddSubgroup.zmultiples z : AddSubgroup Q),
      ∃ (h : H) (m : ℤ), x.1 = h.1 + m • z := by
    intro x
    obtain ⟨h1, hh1, h2, hh2, hx⟩ := AddSubgroup.mem_sup.mp x.2
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh2
    exact ⟨⟨h1, hh1⟩, m, hx.symm⟩
  have hwd : ∀ (h₁ h₂ : H) (m₁ m₂ : ℤ),
      h₁.1 + m₁ • z = h₂.1 + m₂ • z → φ h₁ + m₁ • r = φ h₂ + m₂ • r := by
    intro h₁ h₂ m₁ m₂ heq
    have hdiff : (m₁ - m₂) • z = h₂.1 - h₁.1 := by
      calc (m₁ - m₂) • z = m₁ • z + -(m₂ • z) := sub_zsmul z m₁ m₂
        _ = (h₁.1 + m₁ • z) - (h₁.1 + m₂ • z) := by abel
        _ = (h₂.1 + m₂ • z) - (h₁.1 + m₂ • z) := by rw [heq]
        _ = h₂.1 - h₁.1 := by abel
    have hmem : (m₁ - m₂) • z ∈ H := hdiff ▸ H.sub_mem h₂.2 h₁.2
    obtain ⟨k, hk⟩ := (hd_dvd_iff (m₁ - m₂)).mp hmem
    have hsubH : h₂ - h₁ = k • (⟨d • z, hd_mem⟩ : H) := by
      apply Subtype.ext
      change h₂.1 - h₁.1 = k • (d • z)
      rw [← hdiff, hk, mul_comm, mul_zsmul, natCast_zsmul]
    have hφ : φ h₂ - φ h₁ = (m₁ - m₂) • r := by
      rw [← map_sub, hsubH, map_zsmul]
      change k • a = (m₁ - m₂) • r
      rw [← hdr, hk, mul_comm, mul_zsmul, natCast_zsmul]
    rw [sub_zsmul] at hφ
    have hzero : φ h₁ + m₁ • r - (φ h₂ + m₂ • r) = 0 := by
      calc φ h₁ + m₁ • r - (φ h₂ + m₂ • r)
          = (m₁ • r - m₂ • r) - (φ h₂ - φ h₁) := by abel
        _ = 0 := by rw [hφ]; abel
    exact sub_eq_zero.mp hzero
  let f : (H ⊔ AddSubgroup.zmultiples z : AddSubgroup Q) → ZMod (p ^ M) := fun x =>
    let h := (hrep x).choose
    let m := (hrep x).choose_spec.choose
    φ h + m • r
  have hf_eq : ∀ (x : (H ⊔ AddSubgroup.zmultiples z : AddSubgroup Q)) (h : H) (m : ℤ),
      x.1 = h.1 + m • z → f x = φ h + m • r := by
    intro x h m hx
    exact hwd _ h _ m ((hrep x).choose_spec.choose_spec.symm.trans hx)
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · rw [hf_eq 0 0 0 (by simp)]
    simp
  · intro x y
    obtain ⟨hx, mx, hxeq⟩ := hrep x
    obtain ⟨hy, my, hyeq⟩ := hrep y
    rw [hf_eq x hx mx hxeq, hf_eq y hy my hyeq,
      hf_eq (x + y) (hx + hy) (mx + my) (by
        change x.1 + y.1 = hx.1 + hy.1 + (mx + my) • z
        rw [hxeq, hyeq, add_zsmul]; abel),
      map_add, add_zsmul]
    abel
  · intro h
    change f ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ = φ h
    rw [hf_eq ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ h 0 (by simp)]
    simp

private lemma exists_surj_zmod_pow {Q : Type*} [AddCommGroup Q] [Fintype Q]
    {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    (hkill : ∀ z : Q, p ^ M • z = 0) {y : Q} (hne : p ^ (M - 1) • y ≠ 0) :
    ∃ ψ : Q →+ ZMod (p ^ M), ψ y = 1 := by
  have hord : addOrderOf y = p ^ M := addOrderOf_eq_prime_pow_of_kill hp hM (hkill y) hne
  let H₀ : AddSubgroup Q := AddSubgroup.zmultiples y
  have hrep₀ : ∀ h : H₀, ∃ k : ℤ, k • y = h.1 := fun h => AddSubgroup.mem_zmultiples_iff.mp h.2
  have hwd₀ : ∀ k₁ k₂ : ℤ, k₁ • y = k₂ • y → (k₁ : ZMod (p ^ M)) = (k₂ : ZMod (p ^ M)) := by
    intro k₁ k₂ heq
    have h0 : (k₁ - k₂) • y = 0 := by rw [sub_zsmul, heq]; abel
    have hdvd : ((p ^ M : ℕ) : ℤ) ∣ k₁ - k₂ := by
      rw [← hord]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0
    exact zmod_intCast_eq_iff.mpr hdvd
  let f₀ : H₀ → ZMod (p ^ M) := fun h => ((hrep₀ h).choose : ZMod (p ^ M))
  have hf₀_eq : ∀ (h : H₀) (k : ℤ), k • y = h.1 → f₀ h = (k : ZMod (p ^ M)) :=
    fun h k hk => hwd₀ _ k ((hrep₀ h).choose_spec.trans hk.symm)
  let φ₀ : H₀ →+ ZMod (p ^ M) :=
    { toFun := f₀
      map_zero' := by rw [hf₀_eq 0 0 (by simp)]; simp
      map_add' := fun a b => by
        obtain ⟨ka, hka⟩ := hrep₀ a
        obtain ⟨kb, hkb⟩ := hrep₀ b
        rw [hf₀_eq a ka hka, hf₀_eq b kb hkb,
          hf₀_eq (a + b) (ka + kb) (by rw [add_zsmul, hka, hkb]; rfl), Int.cast_add] }
  have hφ₀_y : φ₀ ⟨y, AddSubgroup.mem_zmultiples y⟩ = 1 := by
    change f₀ ⟨y, _⟩ = 1
    rw [hf₀_eq ⟨y, _⟩ 1 (by simp)]
    simp
  have hind : ∀ (n : ℕ) (H : AddSubgroup Q) (φ : H →+ ZMod (p ^ M)),
      Nat.card Q - Nat.card H ≤ n →
      ∃ ψ : Q →+ ZMod (p ^ M), ∀ h : H, ψ h.1 = φ h := by
    intro n
    induction n with
    | zero =>
      intro H φ hle
      have htop : H = ⊤ := by
        have hle' : Nat.card H ≤ Nat.card Q := addSubgroup_card_le H
        have heq : Nat.card H = Nat.card Q := by omega
        by_contra hne_top
        obtain ⟨z, _, hz⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne_top)
        have hcard_lt : (Finset.univ.filter (· ∈ H)).card < Fintype.card Q := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
          have : z ∈ Finset.univ.filter (· ∈ H) := by rw [h]; simp
          exact hz (Finset.mem_filter.mp this).2
        rw [addSubgroup_card_eq_filter H, ← Nat.card_eq_fintype_card] at hcard_lt
        omega
      refine ⟨{ toFun := fun x => φ ⟨x, htop ▸ trivial⟩
                map_zero' := map_zero φ
                map_add' := fun a b => map_add φ ⟨a, htop ▸ trivial⟩ ⟨b, htop ▸ trivial⟩ }, ?_⟩
      intro _; rfl
    | succ n ih =>
      intro H φ hle
      by_cases htop : H = ⊤
      · have hle' : Nat.card H = Nat.card Q := by
          rw [← addSubgroup_card_eq_filter H, htop]
          simp [Nat.card_eq_fintype_card]
        exact ih H φ (by omega)
      · obtain ⟨z, _, hz⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr htop)
        obtain ⟨φ', hφ'⟩ := extend_hom_one_step hp hkill H φ z
        let H' : AddSubgroup Q := H ⊔ AddSubgroup.zmultiples z
        have hlt : Nat.card H < Nat.card H' := by
          have hs : (Finset.univ.filter (· ∈ H)) ⊂ (Finset.univ.filter (· ∈ H')) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun h => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact AddSubgroup.mem_sup_left hx
            · have hz' : z ∈ H' := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples z)
              have : z ∈ Finset.univ.filter (· ∈ H) := by rw [h]; simp [hz']
              exact hz (Finset.mem_filter.mp this).2
          have hc := Finset.card_lt_card hs
          rwa [addSubgroup_card_eq_filter H, addSubgroup_card_eq_filter H'] at hc
        have hle' : Nat.card Q - Nat.card H' ≤ n := by
          have := addSubgroup_card_le H'
          omega
        obtain ⟨ψ, hψ⟩ := ih H' φ' hle'
        exact ⟨ψ, fun h => by rw [hψ ⟨h.1, AddSubgroup.mem_sup_left h.2⟩, hφ' h]⟩
  obtain ⟨ψ, hψ⟩ := hind (Nat.card Q - Nat.card H₀) H₀ φ₀ le_rfl
  exact ⟨ψ, by rw [hψ ⟨y, AddSubgroup.mem_zmultiples y⟩, hφ₀_y]⟩

/- ### Section 3: Hom Counting and Linearly Independent Tuples over Finite Fields -/

private lemma fin_zmod_hom_eval_injective {n m : ℕ} (hm : 0 < m)
    (T : Type*) [AddCommGroup T] :
    Function.Injective
      (fun (φ : (Fin n → ZMod m) →+ T) (i : Fin n) => φ (Pi.single i 1)) := by
  have : NeZero m := ⟨hm.ne'⟩
  intro φ₁ φ₂ h
  apply AddMonoidHom.ext
  intro v
  have hv : v = ∑ i : Fin n, (v i).val • Pi.single i (1 : ZMod m) := by
    ext j
    rw [Finset.sum_apply]
    have hsingle : ∀ i : Fin n, ((v i).val • (Pi.single i (1 : ZMod m) : Fin n → ZMod m)) j =
        if i = j then v j else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp [Pi.single_eq_same, nsmul_eq_mul]
      · simp [hij]
    simp [hsingle]
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : φ₁ (Pi.single i 1) = φ₂ (Pi.single i 1) := congrFun h i
  rw [map_nsmul, map_nsmul, hi]

private lemma card_addMonoidHom_fin_zmod_le {n m : ℕ} (hm : 0 < m)
    (T : Type*) [AddCommGroup T] [Finite T] :
    Nat.card ((Fin n → ZMod m) →+ T) ≤ (Nat.card T) ^ n := by
  have hinj := fin_zmod_hom_eval_injective (n := n) hm T
  calc Nat.card ((Fin n → ZMod m) →+ T)
      ≤ Nat.card (Fin n → T) := Nat.card_le_card_of_injective _ hinj
    _ = (Nat.card T) ^ n := by
        rw [Nat.card_fun, Nat.card_fin]

private lemma card_linearIndependent_tuples {F : Type*} [Field F] [Fintype F]
    (n : ℕ) : ∀ k : ℕ,
    (Finset.univ.filter (fun r : Fin k → (Fin n → F) => LinearIndependent F r)).card =
      ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  intro k
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    have hcard : (Finset.univ.filter (fun r : Fin 0 → (Fin n → F) => LinearIndependent F r)) =
        Finset.univ := by
      ext r; simp
    rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    let goodK := Finset.univ.filter (fun r : Fin k → (Fin n → F) => LinearIndependent F r)
    let goodS := Finset.univ.filter (fun r : Fin (k + 1) → (Fin n → F) => LinearIndependent F r)
    let S := goodK.sigma fun r =>
      Finset.univ.filter (fun v : Fin n → F => v ∉ Submodule.span F (Set.range r))
    have hbij : goodS.card = S.card := by
      refine Finset.card_bij (fun r _ => ⟨Fin.tail r, r 0⟩) ?_ ?_ ?_
      · intro r hr
        have hli : LinearIndependent F r := (Finset.mem_filter.mp hr).2
        have hcons : LinearIndependent F (Fin.cons (r 0) (Fin.tail r)) := by
          rwa [Fin.cons_self_tail]
        have hiff := linearIndependent_finCons.mp hcons
        simp only [S, goodK, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hiff.1, hiff.2⟩
      · intro r₁ _ r₂ _ heq
        have ht : Fin.tail r₁ = Fin.tail r₂ := congrArg Sigma.fst heq
        have h0 : r₁ 0 = r₂ 0 := eq_of_heq (Sigma.mk.inj heq).2
        rw [← Fin.cons_self_tail r₁, ← Fin.cons_self_tail r₂, h0, ht]
      · intro p hp
        simp only [S, goodK, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨Fin.cons p.2 p.1, ?_, ?_⟩
        · simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and]
          exact linearIndependent_finCons.mpr hp
        · ext <;> simp
    rw [hbij, Finset.card_sigma]
    have hfib : ∀ r ∈ goodK,
        (Finset.univ.filter (fun v : Fin n → F => v ∉ Submodule.span F (Set.range r))).card =
          Fintype.card F ^ n - Fintype.card F ^ k := by
      intro r hr
      have hli : LinearIndependent F r := (Finset.mem_filter.mp hr).2
      have hdim : Module.finrank F (Submodule.span F (Set.range r)) = k := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hspan_card : (Finset.univ.filter (fun v : Fin n → F =>
          v ∈ Submodule.span F (Set.range r))).card = Fintype.card F ^ k := by
        have h1 := Module.card_eq_pow_finrank (K := F) (V := Submodule.span F (Set.range r))
        rw [hdim] at h1
        simpa only [Fintype.card_subtype] using h1
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → F)))
        (p := fun v => v ∈ Submodule.span F (Set.range r))
      rw [hspan_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma card_spanning_tuples_le {F : Type*} [Field F] [Fintype F] (n m : ℕ) :
    (Finset.univ.filter (fun C : Fin m → (Fin n → F) =>
      Submodule.span F (Set.range C) = ⊤)).card ≤
      ∏ i ∈ Finset.range n, (Fintype.card F ^ m - Fintype.card F ^ i) := by
  rw [← card_linearIndependent_tuples (F := F) m n]
  let tr : (Fin m → (Fin n → F)) → (Fin n → (Fin m → F)) := fun C i j => C j i
  refine Finset.card_le_card_of_injOn tr ?_ ?_
  · intro C hC
    have hspan : Submodule.span F (Set.range C) = ⊤ := (Finset.mem_filter.mp hC).2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    let ℓ : (Fin n → F) →ₗ[F] F :=
      { toFun := fun v => ∑ t : Fin n, a t * v t
        map_add' := fun u v => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring }
    have hle : Submodule.span F (Set.range C) ≤ LinearMap.ker ℓ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      change ∑ t : Fin n, a t * C j t = 0
      have hj := congrFun ha j
      rw [Finset.sum_apply] at hj
      simpa only [Pi.smul_apply, smul_eq_mul, tr, Pi.zero_apply] using hj
    rw [hspan] at hle
    have h0 : ℓ (Pi.single i 1) = 0 := hle Submodule.mem_top
    have hev : ℓ (Pi.single i 1) = a i := by
      simp [ℓ, Pi.single_apply]
    exact hev.symm.trans h0
  · intro C₁ _ C₂ _ h
    ext j i
    exact congrFun (congrFun h i) j

/- ### Section 4: Generating-Tuple Upper Bound for `p^{M-1}`-Killed Quotients -/

private lemma card_generating_tuples_le {p M N : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    [NeZero (p ^ M)]
    {Q₀ : Type*} [AddCommGroup Q₀] [Fintype Q₀]
    (hkillQ : ∀ x : Q₀, p ^ (M - 1) • x = 0)
    (π : (Fin N → ZMod (p ^ M)) →+ Q₀) :
    let K := π.ker
    letI : Fintype (Fin (N + 1) → K) := Fintype.ofFinite _
    ((Finset.univ.filter (fun c : Fin (N + 1) → K =>
        AddSubgroup.closure (Set.range c) = ⊤)).card : ℝ) ≤
      (Nat.card K : ℝ) ^ (N + 1) *
        ∏ k ∈ Finset.range N, (1 - clTerm p k) := by
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpM_pos : 0 < p ^ M := pow_pos hp.pos M
  let K := π.ker
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (Fin (N + 1) → K) := Fintype.ofFinite _
  let μ : K →+ K := nsmulAddMonoidHom p
  -- Step 4a: |μ.ker| ≥ p^N via injective map from (Fin N → ZMod p)
  have hker_ge : p ^ N ≤ Nat.card μ.ker := by
    let emb : (Fin N → ZMod p) → μ.ker := fun w =>
      let v : Fin N → ZMod (p ^ M) := fun j => ((p ^ (M - 1) * (w j).val : ℕ) : ZMod (p ^ M))
      have hvK : v ∈ K := by
        change π v = 0
        have hveq : v = p ^ (M - 1) • (fun j => ((w j).val : ZMod (p ^ M))) := by
          ext j
          simp [v, nsmul_eq_mul, Nat.cast_mul]
        rw [hveq, map_nsmul, hkillQ]
      have hvμ : (⟨v, hvK⟩ : K) ∈ μ.ker := by
        change p • (⟨v, hvK⟩ : K) = 0
        apply Subtype.ext
        ext j
        change p • ((p ^ (M - 1) * (w j).val : ℕ) : ZMod (p ^ M)) = 0
        rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc]
        have hpm : p * p ^ (M - 1) = p ^ M := by
          conv_rhs => rw [← Nat.sub_add_cancel hM, pow_succ, mul_comm]
        rw [hpm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      ⟨⟨v, hvK⟩, hvμ⟩
    have hinj : Function.Injective emb := by
      intro w₁ w₂ heq
      ext j
      have hj : ((p ^ (M - 1) * (w₁ j).val : ℕ) : ZMod (p ^ M)) =
          ((p ^ (M - 1) * (w₂ j).val : ℕ) : ZMod (p ^ M)) := by
        have := congrFun (congrArg (fun x => x.1.1) heq) j
        simpa [emb] using this
      have hdvd : ((p ^ M : ℕ) : ℤ) ∣
          ((p ^ (M - 1) * (w₁ j).val : ℕ) : ℤ) - ((p ^ (M - 1) * (w₂ j).val : ℕ) : ℤ) :=
        zmod_intCast_eq_iff.mp (by
          rw [Int.cast_natCast, Int.cast_natCast]
          exact hj)
      have hpm : p ^ M = p ^ (M - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ]
      rw [hpm, Nat.cast_mul] at hdvd
      have hdvd' : ((p ^ (M - 1) : ℕ) : ℤ) * (p : ℤ) ∣
          ((p ^ (M - 1) : ℕ) : ℤ) * (((w₁ j).val : ℤ) - ((w₂ j).val : ℤ)) := by
        convert hdvd using 1
        push_cast; ring
      have hp_dvd : (p : ℤ) ∣ ((w₁ j).val : ℤ) - ((w₂ j).val : ℤ) := by
        have hpos : ((p ^ (M - 1) : ℕ) : ℤ) ≠ 0 := by
          exact_mod_cast (pow_pos hp.pos (M - 1)).ne'
        exact (mul_dvd_mul_iff_left hpos).mp hdvd'
      have hval1 : (w₁ j).val < p := ZMod.val_lt (w₁ j)
      have hval2 : (w₂ j).val < p := ZMod.val_lt (w₂ j)
      have hv_eq : (w₁ j).val = (w₂ j).val := by
        obtain ⟨t, ht⟩ := hp_dvd
        have ht0 : t = 0 := by
          by_contra h
          rcases lt_or_gt_of_ne h with hn | hpt
          · nlinarith
          · nlinarith
        have hzeq : ((w₁ j).val : ℤ) = ((w₂ j).val : ℤ) := by
          rw [ht0, mul_zero] at ht; linarith
        exact_mod_cast hzeq
      exact ZMod.val_injective p hv_eq
    calc p ^ N = Nat.card (Fin N → ZMod p) := by simp
      _ ≤ Nat.card μ.ker := Nat.card_le_card_of_injective emb hinj
  -- Step 4b: V := K ⧸ μ.range has cardinality |μ.ker| ≥ p^N and is a ZMod p-vector space
  let V := K ⧸ μ.range
  have hV_card : Nat.card V = Nat.card μ.ker := by
    have h1 : Nat.card μ.range * Nat.card μ.ker = Nat.card K := by
      have heq : Nat.card (K ⧸ μ.ker) = Nat.card μ.range :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange μ).toEquiv
      have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup μ.ker
      rw [heq] at hmul
      exact hmul.symm
    have h2 : Nat.card V * Nat.card μ.range = Nat.card K :=
      (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup μ.range).symm
    have hpos : 0 < Nat.card μ.range := Nat.card_pos
    nlinarith
  have hV_kill : ∀ x : V, p • x = 0 := by
    intro x
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective x
    change QuotientAddGroup.mk (p • k) = 0
    exact (QuotientAddGroup.eq_zero_iff (p • k)).mpr ⟨k, rfl⟩
  let modV : Module (ZMod p) V :=
    { smul := fun r x => r.val • x
      one_smul := fun x => by
        change (1 : ZMod p).val • x = x
        rw [ZMod.val_one, one_nsmul]
      mul_smul := fun r s x => by
        change (r * s).val • x = r.val • (s.val • x)
        rw [← mul_nsmul, ZMod.val_mul]
        have heq := Nat.div_add_mod (r.val * s.val) p
        rw [mul_comm r.val s.val]
        conv_rhs => rw [← mul_comm r.val s.val, ← heq, add_nsmul, mul_nsmul, hV_kill x,
          nsmul_zero, zero_add]
        rw [mul_comm r.val s.val]
      smul_zero := fun r => nsmul_zero r.val
      smul_add := fun r x y => nsmul_add x y r.val
      add_smul := fun r s x => by
        change (r + s).val • x = r.val • x + s.val • x
        rw [← add_nsmul, ZMod.val_add]
        have heq := Nat.div_add_mod (r.val + s.val) p
        conv_rhs => rw [← heq, add_nsmul, mul_nsmul, hV_kill x, nsmul_zero, zero_add]
      zero_smul := fun x => by
        change (0 : ZMod p).val • x = 0
        rw [ZMod.val_zero, zero_nsmul] }
  let _ : Module (ZMod p) V := modV
  have hrank : N ≤ Module.finrank (ZMod p) V := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod p) (V := V)
    rw [ZMod.card] at hpow
    have hle : p ^ N ≤ p ^ Module.finrank (ZMod p) V := by
      rw [← hpow, ← Nat.card_eq_fintype_card, hV_card]
      exact hker_ge
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  -- Step 4c: Surjective ρ : K →+ (Fin N → ZMod p)
  let b := Module.finBasis (ZMod p) V
  let proj : V →+ (Fin N → ZMod p) :=
    { toFun := fun v j => b.repr v (Fin.castLE hrank j)
      map_zero' := by ext j; simp
      map_add' := fun u v => by ext j; simp }
  let ρ : K →+ (Fin N → ZMod p) := proj.comp (QuotientAddGroup.mk' μ.range)
  have hρ_surj : Function.Surjective ρ := by
    intro w
    let wf : Fin (Module.finrank (ZMod p) V) →₀ ZMod p :=
      Finsupp.equivFunOnFinite.symm fun t =>
        if ht : t.1 < N then w ⟨t.1, ht⟩ else 0
    let v : V := b.repr.symm wf
    obtain ⟨k, hk⟩ := QuotientAddGroup.mk_surjective v
    refine ⟨k, ?_⟩
    ext j
    change b.repr (QuotientAddGroup.mk k) (Fin.castLE hrank j) = w j
    rw [hk, LinearEquiv.apply_symm_apply]
    simp [wf, j.2]
  -- Step 4d: Fiber counting along ρ
  have hK_eq : Nat.card K = Nat.card ρ.ker * p ^ N := by
    have h1 : Nat.card (K ⧸ ρ.ker) = Nat.card (Fin N → ZMod p) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ_surj).toEquiv
    have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ρ.ker
    rw [h1] at h2
    have h3 : Nat.card (Fin N → ZMod p) = p ^ N := by simp
    rw [h3] at h2
    linarith
  let genK := Finset.univ.filter (fun c : Fin (N + 1) → K =>
    AddSubgroup.closure (Set.range c) = ⊤)
  let spanF := Finset.univ.filter (fun C : Fin (N + 1) → (Fin N → ZMod p) =>
    Submodule.span (ZMod p) (Set.range C) = ⊤)
  have hgen_le : genK.card ≤ spanF.card * Nat.card ρ.ker ^ (N + 1) := by
    let mapC : (Fin (N + 1) → K) → (Fin (N + 1) → (Fin N → ZMod p)) := fun c j => ρ (c j)
    have hmaps : ∀ c ∈ genK, mapC c ∈ spanF := by
      intro c hc
      have hcl : AddSubgroup.closure (Set.range c) = ⊤ := (Finset.mem_filter.mp hc).2
      simp only [spanF, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eq_top_iff]
      intro w _
      obtain ⟨k, hk⟩ := hρ_surj w
      rw [← hk]
      have hmem : k ∈ AddSubgroup.closure (Set.range c) := hcl ▸ trivial
      have hsub : AddSubgroup.closure (Set.range c) ≤
          (Submodule.span (ZMod p) (Set.range (mapC c))).toAddSubgroup.comap ρ := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨j, rfl⟩
      exact hsub hmem
    have hsum_eq : genK.card = ∑ C ∈ spanF, (genK.filter (fun c => mapC c = C)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum_eq]
    have hfib_le : ∀ C ∈ spanF, (genK.filter (fun c => mapC c = C)).card ≤
        Nat.card ρ.ker ^ (N + 1) := by
      intro C _
      have hexC : ∀ j : Fin (N + 1), ∃ x : K, ρ x = C j := fun j => hρ_surj (C j)
      let c₀ : Fin (N + 1) → K := fun j => (hexC j).choose
      have hc₀ : ∀ j, ρ (c₀ j) = C j := fun j => (hexC j).choose_spec
      let S := genK.filter (fun c => mapC c = C)
      have hcard_le : S.card ≤ Nat.card (Fin (N + 1) → ρ.ker) := by
        let φ : S → (Fin (N + 1) → ρ.ker) := fun c j =>
          ⟨c.1 j - c₀ j, by
            change ρ (c.1 j - c₀ j) = 0
            have hmj : ρ (c.1 j) = C j := congrFun (Finset.mem_filter.mp c.2).2 j
            rw [map_sub, hmj, hc₀ j, sub_self]⟩
        have hinj : Function.Injective φ := by
          intro a b heq
          apply Subtype.ext
          apply funext
          intro j
          have hv : a.1 j - c₀ j = b.1 j - c₀ j :=
            congrArg Subtype.val (congrFun heq j)
          have hadd := congrArg (· + c₀ j) hv
          simpa only [sub_add_cancel] using hadd
        calc S.card = Nat.card S := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          _ ≤ Nat.card (Fin (N + 1) → ρ.ker) := Nat.card_le_card_of_injective φ hinj
      simpa using hcard_le
    calc ∑ C ∈ spanF, (genK.filter (fun c => mapC c = C)).card
        ≤ ∑ _C ∈ spanF, Nat.card ρ.ker ^ (N + 1) := Finset.sum_le_sum hfib_le
      _ = spanF.card * Nat.card ρ.ker ^ (N + 1) := by rw [Finset.sum_const, smul_eq_mul]
  -- Step 4e: Combine with spanning-tuple count over ZMod p
  have hspan_le : spanF.card ≤ ∏ i ∈ Finset.range N, (p ^ (N + 1) - p ^ i) := by
    have := card_spanning_tuples_le (F := ZMod p) N (N + 1)
    simpa [ZMod.card] using this
  have hprod_eq : (∏ i ∈ Finset.range N, ((p ^ (N + 1) - p ^ i : ℕ) : ℝ)) =
      (p : ℝ) ^ (N * (N + 1)) * ∏ k ∈ Finset.range N, (1 - clTerm p k) := by
    have hfactor : ∀ i ∈ Finset.range N, ((p ^ (N + 1) - p ^ i : ℕ) : ℝ) =
        (p : ℝ) ^ (N + 1) * (1 - (p : ℝ) ^ (-((N + 1 - i : ℕ) : ℤ))) := by
      intro i hi
      have hile : i ≤ N + 1 := by
        have := Finset.mem_range.mp hi; omega
      have hpow_le : p ^ i ≤ p ^ (N + 1) := Nat.pow_le_pow_right hp.pos hile
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [mul_sub, mul_one]
      congr 1
      symm
      rw [zpow_neg, zpow_natCast, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hp0),
        ← pow_add, Nat.add_sub_cancel' hile]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← pow_mul, mul_comm (N + 1) N]
    congr 1
    refine Finset.prod_bij (fun i _ => N - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i hi j hj heq
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      omega
    · intro k hk
      have := Finset.mem_range.mp hk
      exact ⟨N - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have := Finset.mem_range.mp hi
      simp only [clTerm]
      congr 2
      omega
  have hgen_r : (genK.card : ℝ) ≤ (spanF.card : ℝ) * (Nat.card ρ.ker : ℝ) ^ (N + 1) := by
    exact_mod_cast hgen_le
  have hspan_r : (spanF.card : ℝ) ≤
      (p : ℝ) ^ (N * (N + 1)) * ∏ k ∈ Finset.range N, (1 - clTerm p k) := by
    rw [← hprod_eq]
    exact_mod_cast hspan_le
  have hker_r : (Nat.card ρ.ker : ℝ) = (Nat.card K : ℝ) / (p : ℝ) ^ N := by
    have hK_r : (Nat.card K : ℝ) = (Nat.card ρ.ker : ℝ) * (p : ℝ) ^ N := by
      exact_mod_cast hK_eq
    have hpN : (p : ℝ) ^ N ≠ 0 := pow_ne_zero N (by exact_mod_cast hp.ne_zero)
    exact (eq_div_iff hpN).mpr hK_r.symm
  have hpNN : (p : ℝ) ^ (N * (N + 1)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  calc (genK.card : ℝ)
      ≤ (spanF.card : ℝ) * (Nat.card ρ.ker : ℝ) ^ (N + 1) := hgen_r
    _ ≤ ((p : ℝ) ^ (N * (N + 1)) * ∏ k ∈ Finset.range N, (1 - clTerm p k)) *
          (Nat.card ρ.ker : ℝ) ^ (N + 1) :=
        mul_le_mul_of_nonneg_right hspan_r (by positivity)
    _ = ((p : ℝ) ^ (N * (N + 1)) * ∏ k ∈ Finset.range N, (1 - clTerm p k)) *
          ((Nat.card K : ℝ) ^ (N + 1) / (p : ℝ) ^ (N * (N + 1))) := by
        rw [hker_r, div_pow, ← pow_mul]
    _ = (Nat.card K : ℝ) ^ (N + 1) * ∏ k ∈ Finset.range N, (1 - clTerm p k) := by
        field_simp [hpNN]

/- ### Section 5: Isomorphism-Class Double Counting Bound -/

private lemma addEquiv_card_eq_mulEquiv_card (Q₀ : Type*) [AddCommGroup Q₀] [Finite Q₀] :
    Nat.card (Multiplicative Q₀ ≃* Multiplicative Q₀) = Nat.card (Q₀ ≃+ Q₀) := by
  refine Nat.card_congr
    { toFun := fun e =>
        { toFun := fun x => Multiplicative.toAdd (e (Multiplicative.ofAdd x))
          invFun := fun y => Multiplicative.toAdd (e.symm (Multiplicative.ofAdd y))
          left_inv := fun x => by simp
          right_inv := fun y => by simp
          map_add' := fun x y => by simp [ofAdd_add, map_mul] }
      invFun := fun e =>
        { toFun := fun x => Multiplicative.ofAdd (e (Multiplicative.toAdd x))
          invFun := fun y => Multiplicative.ofAdd (e.symm (Multiplicative.toAdd y))
          left_inv := fun x => by simp
          right_inv := fun y => by simp
          map_mul' := fun x y => by simp [map_add, ofAdd_add] }
      left_inv := fun e => by ext x; simp
      right_inv := fun e => by ext x; simp }

private lemma class_ratio_bound {p M N : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    [NeZero (p ^ M)]
    (cls : Finset (Fin (N + 1) → (Fin N → ZMod (p ^ M))))
    (Q₀ : Type) [AddCommGroup Q₀] [Fintype Q₀]
    (hkillQ₀ : ∀ x : Q₀, p ^ (M - 1) • x = 0)
    (hcls : ∀ A ∈ cls, Nonempty (((Fin N → ZMod (p ^ M)) ⧸ AddSubgroup.closure (Set.range A)) ≃+ Q₀)) :
    (cls.card : ℝ) / ((Fintype.card (Fin (N + 1) → (Fin N → ZMod (p ^ M)))) : ℝ) ≤
      (∏ k ∈ Finset.range N, (1 - clTerm p k)) /
        (((Nat.card (Multiplicative Q₀) * Nat.card (Multiplicative Q₀ ≃* Multiplicative Q₀) : ℕ) : ℝ)) := by
  have hpM_pos : 0 < p ^ M := pow_pos hp.pos M
  let R := ZMod (p ^ M)
  let Mat := Fin (N + 1) → (Fin N → R)
  let imA : Mat → AddSubgroup (Fin N → R) := fun A => AddSubgroup.closure (Set.range A)
  set P_N : ℝ := ∏ k ∈ Finset.range N, (1 - clTerm p k)
  have hMat_card : Fintype.card Mat = p ^ (M * N * (N + 1)) := by
    simp only [Mat, R, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
  have : Finite ((Fin N → R) →+ Q₀) :=
    Finite.of_injective _ (fin_zmod_hom_eval_injective (n := N) hpM_pos Q₀)
  let _ : Fintype ((Fin N → R) →+ Q₀) := Fintype.ofFinite _
  let surjQ := Finset.univ.filter (fun π : (Fin N → R) →+ Q₀ => Function.Surjective π)
  let pairs := cls.sigma fun A => surjQ.filter (fun π => imA A = π.ker)
  -- Lower bound on pairs.card: each A ∈ cls has at least |Aut(Q₀)| surjections with ker = imA A
  have hpairs_lo : cls.card * Nat.card (Q₀ ≃+ Q₀) ≤ pairs.card := by
    rw [Finset.card_sigma]
    have hfib : ∀ A ∈ cls,
        Nat.card (Q₀ ≃+ Q₀) ≤ (surjQ.filter (fun π => imA A = π.ker)).card := by
      intro A hA
      obtain ⟨e₀⟩ := hcls A hA
      let mkπ : (Q₀ ≃+ Q₀) → (surjQ.filter (fun π => imA A = π.ker)) := fun α =>
        let π : (Fin N → R) →+ Q₀ := α.toAddMonoidHom.comp
          (e₀.toAddMonoidHom.comp (QuotientAddGroup.mk' (imA A)))
        ⟨π, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            α.surjective.comp (e₀.surjective.comp (QuotientAddGroup.mk'_surjective _))⟩,
          by
            ext v
            simp only [AddMonoidHom.mem_ker, π, AddMonoidHom.comp_apply,
              AddEquiv.coe_toAddMonoidHom, map_eq_zero_iff α α.injective,
              map_eq_zero_iff e₀ e₀.injective]
            exact (QuotientAddGroup.eq_zero_iff v).symm⟩⟩
      have hinj : Function.Injective mkπ := by
        intro α₁ α₂ heq
        ext y
        obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (e₀.symm y)
        have h : α₁ (e₀ (QuotientAddGroup.mk v)) = α₂ (e₀ (QuotientAddGroup.mk v)) :=
          congrFun (congrArg (fun x => (x.1 : (Fin N → R) → Q₀)) heq) v
        rw [hv, AddEquiv.apply_symm_apply] at h
        exact h
      calc Nat.card (Q₀ ≃+ Q₀)
          ≤ Nat.card (surjQ.filter (fun π => imA A = π.ker)) :=
            Nat.card_le_card_of_injective mkπ hinj
        _ = (surjQ.filter (fun π => imA A = π.ker)).card := by
            rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    calc cls.card * Nat.card (Q₀ ≃+ Q₀)
        = ∑ _A ∈ cls, Nat.card (Q₀ ≃+ Q₀) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ cls, (surjQ.filter (fun π => imA A = π.ker)).card := Finset.sum_le_sum hfib
  -- Upper bound on pairs.card by summing over π ∈ surjQ
  have hpairs_hi : (pairs.card : ℝ) ≤
      (p : ℝ) ^ (M * N * (N + 1)) / (Nat.card Q₀ : ℝ) * P_N := by
    let pairs' := surjQ.sigma fun π => cls.filter (fun A => imA A = π.ker)
    have hswap : pairs.card = pairs'.card := by
      refine Finset.card_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_
      · rintro ⟨A, π⟩ hx
        simp only [pairs, pairs', Finset.mem_sigma, Finset.mem_filter] at hx ⊢
        exact ⟨hx.2.1, hx.1, hx.2.2⟩
      · rintro ⟨A₁, π₁⟩ _ ⟨A₂, π₂⟩ _ heq
        simp only [Sigma.mk.injEq] at heq
        ext <;> simp_all
      · rintro ⟨π, A⟩ hx
        simp only [pairs, pairs', Finset.mem_sigma, Finset.mem_filter] at hx ⊢
        exact ⟨⟨A, π⟩, ⟨hx.2.1, hx.1, hx.2.2⟩, rfl⟩
    rw [hswap, Finset.card_sigma, Nat.cast_sum]
    have hfib_hi : ∀ π ∈ surjQ,
        ((cls.filter (fun A => imA A = π.ker)).card : ℝ) ≤
          ((p : ℝ) ^ (M * N) / (Nat.card Q₀ : ℝ)) ^ (N + 1) * P_N := by
      intro π hπ
      have hsurj : Function.Surjective π := (Finset.mem_filter.mp hπ).2
      let K := π.ker
      let _ : Fintype K := Fintype.ofFinite K
      let _ : Fintype (Fin (N + 1) → K) := Fintype.ofFinite _
      let genK := Finset.univ.filter (fun c : Fin (N + 1) → K =>
        AddSubgroup.closure (Set.range c) = ⊤)
      have hle_gen : (cls.filter (fun A => imA A = K)).card ≤ genK.card := by
        let emb : (cls.filter (fun A => imA A = K)) → genK := fun A =>
          let hA : imA A.1 = K := (Finset.mem_filter.mp A.2).2
          let c : Fin (N + 1) → K := fun j =>
            ⟨A.1 j, (SetLike.ext_iff.mp hA (A.1 j)).mp (AddSubgroup.subset_closure ⟨j, rfl⟩)⟩
          have hc : AddSubgroup.closure (Set.range c) = ⊤ := by
            rw [eq_top_iff]
            intro k _
            have hk : k.1 ∈ AddSubgroup.closure (Set.range A.1) := by
              change k.1 ∈ imA A.1
              rw [hA]
              exact k.2
            have hmap : AddSubgroup.closure (Set.range A.1) =
                (AddSubgroup.closure (Set.range c)).map K.subtype := by
              rw [AddMonoidHom.map_closure]
              congr 1
              ext x
              simp [c]
            rw [hmap] at hk
            obtain ⟨k', hk', hkk'⟩ := hk
            have : k' = k := Subtype.ext hkk'
            exact this ▸ hk'
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
        have hinj : Function.Injective emb := by
          intro A₁ A₂ heq
          apply Subtype.ext
          apply funext
          intro j
          exact congrArg Subtype.val (congrFun (congrArg Subtype.val heq) j)
        calc (cls.filter (fun A => imA A = K)).card
            = Nat.card (cls.filter (fun A => imA A = K)) := by
              rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          _ ≤ Nat.card genK := Nat.card_le_card_of_injective emb hinj
          _ = genK.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      have hK_eq : (Nat.card K : ℝ) = (p : ℝ) ^ (M * N) / (Nat.card Q₀ : ℝ) := by
        have hq : Nat.card ((Fin N → R) ⧸ K) = Nat.card Q₀ :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
        have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
        rw [hq] at hmul
        have htot : Nat.card (Fin N → R) = p ^ (M * N) := by
          simp [R, ← pow_mul]
        rw [htot] at hmul
        have hQpos : (0 : ℝ) < (Nat.card Q₀ : ℝ) := by exact_mod_cast Nat.card_pos (α := Q₀)
        have hr : (p : ℝ) ^ (M * N) = (Nat.card Q₀ : ℝ) * (Nat.card K : ℝ) := by
          exact_mod_cast hmul
        exact (eq_div_iff hQpos.ne').mpr (by linarith)
      have hgen_r := card_generating_tuples_le hp hM hkillQ₀ π
      dsimp only at hgen_r
      rw [hK_eq] at hgen_r
      exact (Nat.cast_le.mpr hle_gen).trans hgen_r
    have hsurj_le : (surjQ.card : ℝ) ≤ (Nat.card Q₀ : ℝ) ^ N := by
      have hnat : surjQ.card ≤ (Nat.card Q₀) ^ N := by
        calc surjQ.card ≤ Nat.card ((Fin N → R) →+ Q₀) := by
              have := Finset.card_le_univ surjQ
              rwa [Nat.card_eq_fintype_card]
          _ ≤ (Nat.card Q₀) ^ N := card_addMonoidHom_fin_zmod_le hpM_pos Q₀
      exact_mod_cast hnat
    have hQpos : (0 : ℝ) < (Nat.card Q₀ : ℝ) := by exact_mod_cast Nat.card_pos (α := Q₀)
    have hP_nn : 0 ≤ P_N :=
      Finset.prod_nonneg fun k _ => sub_nonneg.mpr (clTerm_lt_one hp.two_le k).le
    calc ∑ π ∈ surjQ, ((cls.filter (fun A => imA A = π.ker)).card : ℝ)
        ≤ ∑ _π ∈ surjQ, ((p : ℝ) ^ (M * N) / (Nat.card Q₀ : ℝ)) ^ (N + 1) * P_N :=
          Finset.sum_le_sum hfib_hi
      _ = (surjQ.card : ℝ) * (((p : ℝ) ^ (M * N) / (Nat.card Q₀ : ℝ)) ^ (N + 1) * P_N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.card Q₀ : ℝ) ^ N *
            (((p : ℝ) ^ (M * N) / (Nat.card Q₀ : ℝ)) ^ (N + 1) * P_N) :=
          mul_le_mul_of_nonneg_right hsurj_le (mul_nonneg (pow_nonneg (by positivity) _) hP_nn)
      _ = (p : ℝ) ^ (M * N * (N + 1)) / (Nat.card Q₀ : ℝ) * P_N := by
          rw [div_pow, ← pow_mul, pow_succ (Nat.card Q₀ : ℝ) N]
          field_simp [hQpos.ne']
  have hMat_r : (Fintype.card Mat : ℝ) = (p : ℝ) ^ (M * N * (N + 1)) := by
    rw [hMat_card]; push_cast; rfl
  have hMat_pos : (0 : ℝ) < (Fintype.card Mat : ℝ) := by
    rw [hMat_r]
    exact pow_pos (by exact_mod_cast hp.pos) _
  have hQpos : (0 : ℝ) < (Nat.card Q₀ : ℝ) := by exact_mod_cast Nat.card_pos (α := Q₀)
  have hApos : (0 : ℝ) < (Nat.card (Q₀ ≃+ Q₀) : ℝ) := by
    exact_mod_cast Nat.card_pos (α := Q₀ ≃+ Q₀)
  have hlo_r : (cls.card : ℝ) * (Nat.card (Q₀ ≃+ Q₀) : ℝ) ≤ (pairs.card : ℝ) := by
    exact_mod_cast hpairs_lo
  have hcomb : (cls.card : ℝ) * (Nat.card (Q₀ ≃+ Q₀) : ℝ) ≤
      (Fintype.card Mat : ℝ) / (Nat.card Q₀ : ℝ) * P_N := by
    rw [hMat_r]; exact hlo_r.trans hpairs_hi
  have hBQ : Nat.card (Multiplicative Q₀) = Nat.card Q₀ := rfl
  rw [hBQ, addEquiv_card_eq_mulEquiv_card Q₀, Nat.cast_mul,
    div_le_div_iff₀ hMat_pos (mul_pos hQpos hApos)]
  have hcomb' := mul_le_mul_of_nonneg_right hcomb hQpos.le
  have hsimp : (Fintype.card Mat : ℝ) / (Nat.card Q₀ : ℝ) * P_N * (Nat.card Q₀ : ℝ) =
      P_N * (Fintype.card Mat : ℝ) := by field_simp [hQpos.ne']
  rw [hsimp] at hcomb'
  linarith

/- ### Section 6: Main Theorem -/

theorem main :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R2.H2 := by
  intro p hpFact _hp2 G instG instFin hG b hb
  have hp : p.Prime := hpFact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  -- Choose M = N ≥ 1 large enough that (1 - p^{-M}) * (P_inf / P_N) > 1 - (b - w(G))
  let ε : ℝ := min (b - cohenLenstraWeight p 1 G) 1
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hb) one_pos
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  have hε_le_diff : ε ≤ b - cohenLenstraWeight p 1 G := min_le_left _ _
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one (half_pos hε_pos)
    (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (p : ℝ)))
  let M : ℕ := max M₀ 1
  have hM_ge : 1 ≤ M := le_max_right M₀ 1
  let N : ℕ := M
  have hpM_lt : (p : ℝ) ^ (-(M : ℤ)) < ε / 2 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact lt_of_le_of_lt
      (pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)).le
        (le_max_left M₀ 1)) hM₀
  have htail := euler_prod_pos_and_tail hp2 N
  set P_inf : ℝ := ∏' k : ℕ, (1 - clTerm p k)
  set P_N : ℝ := ∏ k ∈ Finset.range N, (1 - clTerm p k)
  have hPinf_pos : 0 < P_inf := htail.1
  have hPN_pos : 0 < P_N := htail.2.1
  have hratio_ge : 1 - (p : ℝ) ^ (-(M : ℤ)) ≤ P_inf / P_N := by
    have h1 : (p : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (-(M : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (p : ℝ)) (by omega))
    linarith [htail.2.2]
  have hprod_gt : 1 - (b - cohenLenstraWeight p 1 G) <
      (1 - (p : ℝ) ^ (-(M : ℤ))) * (P_inf / P_N) := by
    have h1_pos : 0 < 1 - (p : ℝ) ^ (-(M : ℤ)) := by linarith
    have hsq : (1 - (p : ℝ) ^ (-(M : ℤ))) * (1 - (p : ℝ) ^ (-(M : ℤ))) ≤
        (1 - (p : ℝ) ^ (-(M : ℤ))) * (P_inf / P_N) :=
      mul_le_mul_of_nonneg_left hratio_ge h1_pos.le
    nlinarith
  -- Random N × (N+1) matrices over R := ZMod (p^M)
  have hpM_pos : 0 < p ^ M := pow_pos hp.pos M
  have : NeZero (p ^ M) := ⟨hpM_pos.ne'⟩
  let R := ZMod (p ^ M)
  let Mat := Fin (N + 1) → (Fin N → R)
  let imA : Mat → AddSubgroup (Fin N → R) := fun A => AddSubgroup.closure (Set.range A)
  let Q : Mat → Type := fun A => (Fin N → R) ⧸ imA A
  have hMat_card : Fintype.card Mat = p ^ (M * N * (N + 1)) := by
    simp only [Mat, R, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
  have hQ_kill : ∀ (A : Mat) (x : Q A), p ^ M • x = 0 := by
    intro A x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    change QuotientAddGroup.mk (p ^ M • v) = 0
    have hv : p ^ M • v = 0 := by
      ext j
      change p ^ M • v j = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hv]; rfl
  let E : Finset Mat := Finset.univ.filter (fun A : Mat => ∀ x : Q A, p ^ (M - 1) • x = 0)
  -- Lower bound on |E| via union bound on Eᶜ
  have hEc_le : Eᶜ.card ≤ p ^ (M * N) * p ^ (M * (N - 1) * (N + 1)) := by
    have : Finite ((Fin N → R) →+ R) :=
      Finite.of_injective _ (fin_zmod_hom_eval_injective (n := N) hpM_pos R)
    let _ : Fintype ((Fin N → R) →+ R) := Fintype.ofFinite _
    let surjR := Finset.univ.filter (fun φ : (Fin N → R) →+ R => Function.Surjective φ)
    let kerMat := fun φ : (Fin N → R) →+ R =>
      Finset.univ.filter (fun A : Mat => ∀ j : Fin (N + 1), A j ∈ φ.ker)
    have hsub : Eᶜ ⊆ surjR.biUnion kerMat := by
      intro A hA
      have hnot : ¬ ∀ x : Q A, p ^ (M - 1) • x = 0 := by
        simpa [E] using hA
      push Not at hnot
      obtain ⟨y, hy⟩ := hnot
      obtain ⟨ψ, hψy⟩ := exists_surj_zmod_pow hp hM_ge (hQ_kill A) hy
      let φ : (Fin N → R) →+ R := ψ.comp (QuotientAddGroup.mk' (imA A))
      have hφ_surj : Function.Surjective φ := by
        intro r
        obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (r.val • y)
        refine ⟨v, ?_⟩
        change ψ (QuotientAddGroup.mk v) = r
        rw [hv, map_nsmul, hψy, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      have hφ_ker : ∀ j : Fin (N + 1), A j ∈ φ.ker := by
        intro j
        change ψ (QuotientAddGroup.mk (A j)) = 0
        have h0 : (QuotientAddGroup.mk (A j) : Q A) = 0 :=
          (QuotientAddGroup.eq_zero_iff (A j)).mpr (AddSubgroup.subset_closure ⟨j, rfl⟩)
        rw [h0, map_zero]
      exact Finset.mem_biUnion.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_surj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_ker⟩⟩
    have hsurj_le : surjR.card ≤ p ^ (M * N) := by
      calc surjR.card ≤ Fintype.card ((Fin N → R) →+ R) := Finset.card_le_univ _
        _ = Nat.card ((Fin N → R) →+ R) := (Nat.card_eq_fintype_card).symm
        _ ≤ (Nat.card R) ^ N := card_addMonoidHom_fin_zmod_le hpM_pos R
        _ = p ^ (M * N) := by simp [R, ← pow_mul]
    have hker_le : ∀ φ ∈ surjR, (kerMat φ).card ≤ p ^ (M * (N - 1) * (N + 1)) := by
      intro φ hφ
      have hsurj : Function.Surjective φ := (Finset.mem_filter.mp hφ).2
      have hcard_ker : Nat.card φ.ker = p ^ (M * (N - 1)) := by
        have hq : Nat.card ((Fin N → R) ⧸ φ.ker) = Nat.card R :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
        have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
        rw [hq] at hmul
        have htot : Nat.card (Fin N → R) = p ^ (M * N) := by
          simp [R, ← pow_mul]
        have hR : Nat.card R = p ^ M := Nat.card_zmod (p ^ M)
        rw [htot, hR] at hmul
        have hpow : p ^ (M * N) = p ^ M * p ^ (M * (N - 1)) := by
          rw [← pow_add]
          congr 1
          have := Nat.sub_add_cancel hM_ge
          nlinarith
        rw [hpow] at hmul
        exact Nat.eq_of_mul_eq_mul_left hpM_pos hmul.symm
      let emb : kerMat φ → (Fin (N + 1) → φ.ker) := fun A j =>
        ⟨A.1 j, (Finset.mem_filter.mp A.2).2 j⟩
      have hinj : Function.Injective emb := by
        intro A₁ A₂ heq
        apply Subtype.ext
        apply funext
        intro j
        exact congrArg Subtype.val (congrFun heq j)
      calc (kerMat φ).card
          = Nat.card (kerMat φ) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ ≤ Nat.card (Fin (N + 1) → φ.ker) := Nat.card_le_card_of_injective emb hinj
        _ = (Nat.card φ.ker) ^ (N + 1) := by simp
        _ = p ^ (M * (N - 1) * (N + 1)) := by rw [hcard_ker, ← pow_mul]
    calc Eᶜ.card ≤ (surjR.biUnion kerMat).card := Finset.card_le_card hsub
      _ ≤ ∑ φ ∈ surjR, (kerMat φ).card := Finset.card_biUnion_le
      _ ≤ ∑ _φ ∈ surjR, p ^ (M * (N - 1) * (N + 1)) := Finset.sum_le_sum hker_le
      _ = surjR.card * p ^ (M * (N - 1) * (N + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ p ^ (M * N) * p ^ (M * (N - 1) * (N + 1)) := Nat.mul_le_mul_right _ hsurj_le
  have hE_ratio : 1 - (p : ℝ) ^ (-(M : ℤ)) ≤ (E.card : ℝ) / (Fintype.card Mat : ℝ) := by
    have hsum : E.card + Eᶜ.card = Fintype.card Mat := Finset.card_add_card_compl E
    have hsum_r : (E.card : ℝ) + (Eᶜ.card : ℝ) = (Fintype.card Mat : ℝ) := by
      exact_mod_cast hsum
    have hexp : M * N + M * (N - 1) * (N + 1) + M = M * N * (N + 1) := by
      have hN : N - 1 + 1 = N := Nat.sub_add_cancel hM_ge
      nlinarith
    have hEc_mul : (Eᶜ.card : ℝ) * (p : ℝ) ^ M ≤ (Fintype.card Mat : ℝ) := by
      have hnat : Eᶜ.card * p ^ M ≤ Fintype.card Mat := by
        calc Eᶜ.card * p ^ M
            ≤ p ^ (M * N) * p ^ (M * (N - 1) * (N + 1)) * p ^ M := Nat.mul_le_mul_right _ hEc_le
          _ = p ^ (M * N + M * (N - 1) * (N + 1) + M) := by simp only [← pow_add]
          _ = Fintype.card Mat := by rw [hexp, hMat_card]
      exact_mod_cast hnat
    have hMat_pos : (0 : ℝ) < (Fintype.card Mat : ℝ) := by
      rw [hMat_card]; positivity
    have hpM_r_pos : (0 : ℝ) < (p : ℝ) ^ M := by positivity
    have hEc_div : (Eᶜ.card : ℝ) / (Fintype.card Mat : ℝ) ≤ (p : ℝ) ^ (-(M : ℤ)) := by
      rw [zpow_neg, zpow_natCast, div_le_iff₀ hMat_pos, inv_mul_eq_div, le_div_iff₀ hpM_r_pos]
      exact hEc_mul
    have heq : (E.card : ℝ) / (Fintype.card Mat : ℝ) =
        1 - (Eᶜ.card : ℝ) / (Fintype.card Mat : ℝ) := by
      rw [show (E.card : ℝ) = (Fintype.card Mat : ℝ) - (Eᶜ.card : ℝ) by linarith,
        sub_div, div_self hMat_pos.ne']
    linarith
  -- Partition E by isomorphism class of Q A
  let s : Setoid {A : Mat // A ∈ E} :=
    { r := fun A₁ A₂ => Nonempty (Q A₁.1 ≃+ Q A₂.1)
      iseqv :=
        { refl := fun _ => ⟨AddEquiv.refl _⟩
          symm := fun ⟨e⟩ => ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ } }
  let I := Quotient s
  let m : ℕ := Fintype.card I
  let eI : Fin m ≃ I := (Fintype.equivFin I).symm
  let rep : Fin m → Mat := fun i => (Quotient.out (eI i)).1
  have hrep_mem : ∀ i : Fin m, rep i ∈ E := fun i => (Quotient.out (eI i)).2
  let B : Fin m → Type := fun i => Multiplicative (Q (rep i))
  let cls : Fin m → Finset Mat := fun i => E.filter (fun A => Nonempty (Q A ≃+ Q (rep i)))
  have hB_pgroup : ∀ i : Fin m, IsPGroup p (B i) := fun i x =>
    ⟨M, by
      change (p ^ M) • (Multiplicative.toAdd x) = 0
      exact hQ_kill (rep i) (Multiplicative.toAdd x)⟩
  have hB_distinct : ∀ i j : Fin m, i ≠ j → ¬ Nonempty (B i ≃* B j) := by
    intro i j hij ⟨e⟩
    have he : Q (rep i) ≃+ Q (rep j) :=
      { toFun := fun x => Multiplicative.toAdd (e (Multiplicative.ofAdd x))
        invFun := fun y => Multiplicative.toAdd (e.symm (Multiplicative.ofAdd y))
        left_inv := fun x => by simp
        right_inv := fun y => by simp
        map_add' := fun x y => by simp [ofAdd_add, map_mul]; rfl }
    have hq : Quotient.mk s (Quotient.out (eI i)) = Quotient.mk s (Quotient.out (eI j)) :=
      Quotient.sound ⟨he⟩
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact hij (eI.injective hq)
  have hcls_sum : ∑ i : Fin m, (cls i).card = E.card := by
    have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint cls := by
      intro i _ j _ hij
      change Disjoint (cls i) (cls j)
      rw [Finset.disjoint_left]
      intro A hi hj
      obtain ⟨ei⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨ej⟩ := (Finset.mem_filter.mp hj).2
      have hq : Quotient.mk s (Quotient.out (eI i)) = Quotient.mk s (Quotient.out (eI j)) :=
        Quotient.sound ⟨ei.symm.trans ej⟩
      rw [Quotient.out_eq, Quotient.out_eq] at hq
      exact hij (eI.injective hq)
    have hunion : Finset.univ.biUnion cls = E := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
      constructor
      · rintro ⟨_, hA, _⟩; exact hA
      · intro hA
        let i := eI.symm (Quotient.mk s ⟨A, hA⟩)
        refine ⟨i, hA, ?_⟩
        have hq : Quotient.mk s ⟨A, hA⟩ = Quotient.mk s (Quotient.out (eI i)) := by
          rw [Quotient.out_eq, Equiv.apply_symm_apply]
        exact Quotient.exact hq
    rw [← Finset.card_biUnion hdisj, hunion]
  -- Sum class_ratio_bound over all classes i ∈ Fin m and multiply by P_inf / P_N
  have hsum_w : 1 - (b - cohenLenstraWeight p 1 G) < ∑ i : Fin m, cohenLenstraWeight p 1 (B i) := by
    have h1 : (E.card : ℝ) / (Fintype.card Mat : ℝ) =
        ∑ i : Fin m, ((cls i).card : ℝ) / (Fintype.card Mat : ℝ) := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hcls_sum]
    have h2 : ∑ i : Fin m, ((cls i).card : ℝ) / (Fintype.card Mat : ℝ) ≤
        ∑ i : Fin m, P_N / (((Nat.card (B i) * Nat.card (B i ≃* B i) : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun i _ =>
        class_ratio_bound hp hM_ge (cls i) (Q (rep i))
          (Finset.mem_filter.mp (hrep_mem i)).2
          (fun A hA => (Finset.mem_filter.mp hA).2)
    have h3 : (1 - (p : ℝ) ^ (-(M : ℤ))) * (P_inf / P_N) ≤
        ∑ i : Fin m, cohenLenstraWeight p 1 (B i) := by
      have hmul := mul_le_mul_of_nonneg_right (hE_ratio.trans (h1.le.trans h2))
        (div_nonneg hPinf_pos.le hPN_pos.le)
      rw [Finset.sum_mul] at hmul
      refine hmul.trans_eq ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [cohenLenstraWeight, pow_one]
      have heq : (∏' k : ℕ, (1 - (p : ℝ) ^ (-((k + 1 + 1 : ℕ) : ℤ)))) = P_inf := rfl
      rw [heq]
      field_simp [hPN_pos.ne']
    exact hprod_gt.trans_le h3
  -- Filter out the at most one class isomorphic to G
  let S : Finset (Fin m) := Finset.univ.filter (fun i => ¬ Nonempty (G ≃* B i))
  have hcompl_le : ∑ i ∈ Sᶜ, cohenLenstraWeight p 1 (B i) ≤ cohenLenstraWeight p 1 G := by
    by_cases hne : Sᶜ.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hsub : Sᶜ = {i₀} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          have hmj : Nonempty (G ≃* B j) := by
            by_contra h
            exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hm0 : Nonempty (G ≃* B i₀) := by
            by_contra h
            exact (Finset.mem_compl.mp hi₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩)
          obtain ⟨ej⟩ := hmj
          obtain ⟨e0⟩ := hm0
          by_contra hji
          exact hB_distinct j i₀ hji ⟨ej.symm.trans e0⟩
        · rintro rfl; exact hi₀
      rw [hsub, Finset.sum_singleton]
      have hm0 : Nonempty (G ≃* B i₀) := by
        by_contra h
        exact (Finset.mem_compl.mp hi₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩)
      obtain ⟨e0⟩ := hm0
      exact (cohenLenstraWeight_congr e0).symm.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact (cohenLenstraWeight_one_pos hp2).le
  have hS_sum : 1 - b < ∑ i ∈ S, cohenLenstraWeight p 1 (B i) := by
    have hsplit : ∑ i : Fin m, cohenLenstraWeight p 1 (B i) =
        ∑ i ∈ S, cohenLenstraWeight p 1 (B i) + ∑ i ∈ Sᶜ, cohenLenstraWeight p 1 (B i) := by
      rw [Finset.sum_add_sum_compl]
    linarith
  -- Reindex S by Fin n and subtract uniform slack
  let n : ℕ := S.card
  let eS : Fin n ≃ S := S.equivFin.symm
  let B' : Fin n → Type := fun j => B (eS j).1
  let gap : ℝ := (∑ j : Fin n, cohenLenstraWeight p 1 (B' j)) - (1 - b)
  have hS_eq : ∑ j : Fin n, cohenLenstraWeight p 1 (B' j) =
      ∑ i ∈ S, cohenLenstraWeight p 1 (B i) := by
    rw [← Finset.sum_attach S]
    exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
  have hgap_pos : 0 < gap := sub_pos.mpr (hS_eq.symm ▸ hS_sum)
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  let δ : ℝ := gap / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hgap_pos hden_pos
  let c : Fin n → ℝ := fun j => cohenLenstraWeight p 1 (B' j) - δ
  refine ⟨n, B', fun j => inferInstanceAs (CommGroup (B (eS j).1)),
    fun j => inferInstanceAs (Fintype (B (eS j).1)), c, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j => hB_pgroup (eS j).1
  · exact fun j => (Finset.mem_filter.mp (eS j).2).2
  · intro j₁ j₂ hne
    exact hB_distinct (eS j₁).1 (eS j₂).1 (fun h => hne (eS.injective (Subtype.ext h)))
  · exact fun j => sub_lt_self _ hδ_pos
  · have hsum_c : ∑ j : Fin n, c j =
        (∑ j : Fin n, cohenLenstraWeight p 1 (B' j)) - (n : ℝ) * δ := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_c]
    have hlt : (n : ℝ) * δ < gap := by
      simp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      nlinarith
    linarith

end

end OMA.P_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R2_H2

theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R2.H2 :=
  OMA.P_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R2_H2.main
