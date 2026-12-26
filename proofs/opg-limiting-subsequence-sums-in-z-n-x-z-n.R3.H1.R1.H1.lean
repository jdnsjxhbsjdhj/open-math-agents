import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1
import Mathlib

/-!
# Stabilizer larger than `n`

Let `K` be the stabilizer of `{0} ∪ Σ(a)`, with `|K| = d₁ d₂`, `d₁ ∣ d₂ ∣ n`.
* Olson's theorem in rank two (proved here from Chevalley–Warning, by descent along `x ↦ p x`):
  a zero-free sequence in `K` has at most `d₁ + d₂ - 2` terms.
* So at least `n + t + 1 - d₁ - d₂` terms lie outside `K`, and by the growth lemma of the
  reduction the sum set has at least `|K| (n + t + 2 - d₁ - d₂)` elements.
* If `d₂ = n` this is enough since `(d₁ - 1) (t + 1 - d₁) ≥ 0` or `t < d₁`; otherwise
  `d₁ + d₂ ≤ 2 d₂ ≤ n` and `|K| > n` gives the bound at once.
-/

namespace OlsonRankTwo
open Finset
open OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1 (mem_allSums card_mul_le card_allSums_ge)

open MvPolynomial in
/-- Chevalley–Warning: more than `k (p-1)` vectors of `F_p^k` have a nonempty zero-sum subfamily. -/
lemma exists_zero_sum_vec {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] (k : ℕ)
    (a : ι → Fin k → ZMod p) (s : Finset ι) (hs : k * (p - 1) < s.card) :
    ∃ J ⊆ s, J.Nonempty ∧ ∑ i ∈ J, a i = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  let f : Fin k → MvPolynomial s (ZMod p) := fun c =>
    ∑ i : s, C (a i c) * X i ^ (p - 1)
  have hdeg : ∑ c ∈ (univ : Finset (Fin k)), (f c).totalDegree < Fintype.card s := by
    have h1 : ∀ c ∈ (univ : Finset (Fin k)), (f c).totalDegree ≤ p - 1 := by
      intro c _
      refine totalDegree_finsetSum_le fun i _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X_pow, zero_add]
    exact (sum_le_sum h1).trans_lt (by simpa using hs)
  have hdvd := char_dvd_card_solutions_of_sum_lt p hdeg
  have hz : ∀ c ∈ (univ : Finset (Fin k)), eval (0 : s → ZMod p) (f c) = 0 := fun c _ => by
    simp [f, hp1]
  have hone : 1 < Fintype.card
      {x : s → ZMod p // ∀ c ∈ (univ : Finset (Fin k)), eval x (f c) = 0} :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨⟨0, hz⟩⟩) (by convert hdvd))
  obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card hone ⟨0, hz⟩
  have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  refine ⟨(univ.filter fun i : s => x i ≠ 0).map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.mp hi
    exact j.2
  · exact ⟨i₀, mem_map.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩, rfl⟩⟩
  · rw [sum_map, sum_filter]
    funext c
    have := hx c (mem_univ _)
    simp only [f, map_sum, map_mul, eval_C, map_pow, eval_X] at this
    rw [Finset.sum_apply, Pi.zero_apply]
    refine Eq.trans ?_ this
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x i = 0 <;> simp [h, hp1, ZMod.pow_card_sub_one_eq_one]

/-- `3p - 2` vectors of `F_p^2` have a zero-sum subfamily of between `1` and `p` members. -/
lemma exists_short_zero_sum {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (a : ι → Fin 2 → ZMod p) (s : Finset ι) (hs : 3 * p ≤ s.card + 2) :
    ∃ J ⊆ s, J.Nonempty ∧ J.card ≤ p ∧ ∑ i ∈ J, a i = 0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨s', hs', hc⟩ := exists_subset_card_eq (show 3 * p - 2 ≤ s.card by omega)
  obtain ⟨J, hJ, hJn, hJ0⟩ := exists_zero_sum_vec 3 (fun i => Fin.cons 1 (a i)) s' (by omega)
  have hcard : p ∣ J.card :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [Finset.sum_apply] using congrFun hJ0 0)
  have hsum : ∑ i ∈ J, a i = 0 :=
    funext fun c => by simpa [Finset.sum_apply] using congrFun hJ0 c.succ
  obtain ⟨r, hr⟩ := hcard
  have hle : J.card ≤ 3 * p - 2 := hc ▸ card_le_card hJ
  by_cases h1 : J.card ≤ p
  · exact ⟨J, hJ.trans hs', hJn, h1, hsum⟩
  have hr2 : r = 2 := by
    have : r < 3 := Nat.lt_of_mul_lt_mul_left (a := p) (by omega)
    have : 1 < r := Nat.lt_of_mul_lt_mul_left (a := p) (by omega)
    omega
  subst hr2
  obtain ⟨i, hi⟩ := hJn
  have hce := card_erase_of_mem hi
  obtain ⟨J', hJ', hJn', hJ0'⟩ := exists_zero_sum_vec 2 a (J.erase i) (by omega)
  have hsub : J' ⊆ J := hJ'.trans (erase_subset _ _)
  by_cases h2 : J'.card ≤ p
  · exact ⟨J', hsub.trans (hJ.trans hs'), hJn', h2, hJ0'⟩
  · refine ⟨J \ J', sdiff_subset.trans (hJ.trans hs'), ⟨i, mem_sdiff.mpr ⟨hi, fun h =>
      (mem_erase.mp (hJ' h)).1 rfl⟩⟩, ?_, ?_⟩
    · rw [card_sdiff_of_subset hsub]; omega
    · simpa [hJ0', hsum] using sum_sdiff (f := a) hsub

/-- Extraction: `p (k+1) - 1` elements give `k` disjoint blocks with sums in the kernel. -/
lemma exists_blocks {p : ℕ} [Fact p.Prime] {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (φ : G →+ (Fin 2 → ZMod p)) (a : ι → G) (k : ℕ) :
    ∀ s : Finset ι, p * (k + 2) ≤ s.card + 1 →
      ∃ B : Fin (k + 1) → Finset ι, (∀ j, B j ⊆ s ∧ (B j).Nonempty ∧ φ (∑ i ∈ B j, a i) = 0) ∧
        Pairwise fun j l => Disjoint (B j) (B l) := by
  have hp2 := (Fact.out : p.Prime).two_le
  induction k with
  | zero =>
    intro s hs
    obtain ⟨J, hJ, hn, h0⟩ := exists_zero_sum_vec 2 (fun i => φ (a i)) s (by omega)
    refine ⟨fun _ => J, fun _ => ⟨hJ, hn, by rw [map_sum, h0]⟩, ?_⟩
    intro j l hjl
    exact absurd (Subsingleton.elim (α := Fin 1) j l) hjl
  | succ k ih =>
    intro s hs
    have e : p * (k + 1 + 2) = p * k + 3 * p := by ring
    obtain ⟨J, hJ, hn, hc, h0⟩ := exists_short_zero_sum (fun i => φ (a i)) s (by omega)
    obtain ⟨B, hB, hd⟩ := ih (s \ J) (by
      rw [card_sdiff_of_subset hJ]
      have : p * (k + 2) = p * k + 2 * p := by ring
      omega)
    have hdJ : ∀ j, Disjoint J (B j) := fun j =>
      disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp ((hB j).1 hx')).2 hx
    refine ⟨Fin.cons J B, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact ⟨hJ, hn, by rw [Fin.cons_zero, map_sum, h0]⟩
      · rw [Fin.cons_succ]
        exact ⟨(hB j).1.trans sdiff_subset, (hB j).2⟩
    · intro j l
      refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) l
      · exact (absurd rfl ·)
      · exact fun _ => by simpa using hdJ l
      · exact fun _ => by simpa using (hdJ j).symm
      · intro h
        simpa using hd (fun h' => h (congrArg Fin.succ h'))

lemma card_pow_finrank {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : Nat.card V = p ^ Module.finrank (ZMod p) V := by
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
  rwa [Nat.card_zmod] at h1

/-- An `F_p`-space with `p ^ 2` elements embeds in `F_p ^ 2`. -/
lemma exists_equiv {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] (hc : Nat.card V = p ^ 2) :
    ∃ e : V →+ (Fin 2 → ZMod p), ∀ x, e x = 0 → x = 0 := by
  have hfin : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hf : Module.finrank (ZMod p) V = 2 :=
    (Nat.pow_right_injective (Fact.out : p.Prime).two_le (hc.symm.trans (card_pow_finrank (p := p)))).symm
  let e : V ≃ₗ[ZMod p] (Fin 2 → ZMod p) := (Module.finBasisOfFinrankEq (ZMod p) V hf).equivFun
  exact ⟨e.toLinearMap.toAddMonoidHom, fun x hx => (LinearEquiv.map_eq_zero_iff e).mp hx⟩

/-- Solutions of `(c d) x = 0` are at most (those of `c x = 0`) times (those of `d x = 0`). -/
lemma tor_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (c d : ℕ) :
    (univ.filter fun x : G => (c * d) • x = 0).card ≤
      (univ.filter fun x : G => c • x = 0).card * (univ.filter fun x : G => d • x = 0).card := by
  refine le_trans ?_ (mul_comm _ _).le
  refine card_le_mul_card_image_of_maps_to (f := fun x : G => d • x) ?_ _ ?_
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _, by rw [← mul_smul]; exact (mem_filter.mp hx).2⟩
  · intro y _
    rcases (filter (fun x : G => d • x = y)
        (univ.filter fun x : G => (c * d) • x = 0)).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [h]; simp
    · refine card_le_card_of_injOn (fun x => x - z) (fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩)
        (fun u _ v _ h => sub_left_injective h)
      rw [smul_sub, (mem_filter.mp hx).2, (mem_filter.mp hz).2, sub_self]

lemma tor_le_of_primes {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : ∀ p : ℕ, p.Prime → (univ.filter fun x : G => p • x = 0).card ≤ p) :
    ∀ k : ℕ, 0 < k → (univ.filter fun x : G => k • x = 0).card ≤ k := by
  intro k
  induction k using Nat.recOnMul with
  | zero => simp
  | one => intro _; simp [filter_eq']
  | prime p hp => intro _; exact h p hp
  | mul c d hc hd =>
    intro hpos
    exact (tor_mul c d).trans (Nat.mul_le_mul (hc (Nat.pos_of_mul_pos_right hpos))
      (hd (Nat.pos_of_mul_pos_left hpos)))

lemma card_ker_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    Nat.card (nsmulAddMonoidHom k : G →+ G).ker = (univ.filter fun x : G => k • x = 0).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.refl _)

/-- The solutions of `p x = 0` number a power of `p`. -/
lemma card_ker_prime {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G] :
    ∃ r, Nat.card (nsmulAddMonoidHom p : G →+ G).ker = p ^ r := by
  have hz : ∀ x : (nsmulAddMonoidHom p : G →+ G).ker, p • x = 0 := fun x => Subtype.ext x.2
  exact ⟨_, @card_pow_finrank p _ _ _ (AddCommGroup.zmodModule hz) _⟩

lemma card_ker_mul_range {G : Type*} [AddCommGroup G] [Finite G] (f : G →+ G) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  rwa [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at h2

/-- A finite group with `p ^ 2` solutions of `p x = 0` maps to `F_p ^ 2` with kernel `pG`. -/
lemma exists_quot_map {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G]
    (h : Nat.card (nsmulAddMonoidHom p : G →+ G).ker = p ^ 2) :
    ∃ φ : G →+ (Fin 2 → ZMod p), ∀ x, φ x = 0 → x ∈ (nsmulAddMonoidHom p : G →+ G).range := by
  set R := (nsmulAddMonoidHom p : G →+ G).range
  have hz : ∀ x : G ⧸ R, p • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y, rfl⟩
  have hc : Nat.card (G ⧸ R) = p ^ 2 := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup R
    have h2 := card_ker_mul_range (nsmulAddMonoidHom p : G →+ G)
    rw [h, h1, mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
  obtain ⟨e, he⟩ := @exists_equiv p _ _ _ (AddCommGroup.zmodModule hz) _ hc
  exact ⟨e.comp (QuotientAddGroup.mk' R), fun x hx =>
    (QuotientAddGroup.eq_zero_iff _).mp (he _ hx)⟩

/-- Olson's theorem for groups of rank at most two, upper bound. -/
theorem olson : ∀ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G], Nat.card G = N →
    (∀ p : ℕ, p.Prime → Nat.card (nsmulAddMonoidHom p : G →+ G).ker ≤ p ^ 2) →
    ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d₁ * d₂ = Nat.card G ∧ d₁ ∣ d₂ ∧ d₂ ∣ AddMonoid.exponent G ∧
      ∀ (ι : Type) [Fintype ι] (a : ι → G), d₁ + d₂ ≤ Fintype.card ι + 1 →
        ∃ J : Finset ι, J.Nonempty ∧ ∑ i ∈ J, a i = 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hN ht
  have := Fintype.ofFinite G
  by_cases hex : ∃ p : ℕ, p.Prime ∧ Nat.card (nsmulAddMonoidHom p : G →+ G).ker = p ^ 2
  · obtain ⟨p, hp, hc⟩ := hex
    have : Fact p.Prime := ⟨hp⟩
    have hp2 := hp.two_le
    obtain ⟨φ, hφ⟩ := exists_quot_map hc
    have hcard := card_ker_mul_range (nsmulAddMonoidHom p : G →+ G)
    rw [hc] at hcard
    set R := (nsmulAddMonoidHom p : G →+ G).range
    have hlt : Nat.card R < N := by
      rw [← hN, hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos (Nat.one_lt_pow two_ne_zero hp.one_lt)
    obtain ⟨d₁, d₂, h1, h2, h12, hdvd, hexp, hz⟩ := ih _ hlt R rfl fun l hl =>
      (Nat.card_le_card_of_injective (fun x : (nsmulAddMonoidHom l : R →+ R).ker =>
        (⟨x.1.1, congrArg Subtype.val x.2⟩ : (nsmulAddMonoidHom l : G →+ G).ker))
        fun x y h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))).trans (ht l hl)
    obtain ⟨e, he⟩ : p ∣ AddMonoid.exponent G := by
      obtain ⟨x, rfl⟩ := exists_prime_addOrderOf_dvd_card' (G := G) p
        ⟨Nat.card R * p, by rw [hcard]; ring⟩
      exact AddMonoid.addOrder_dvd_exponent x
    have hRe : AddMonoid.exponent R ∣ e := by
      apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
      rintro ⟨_, x, rfl⟩
      apply Subtype.ext
      change e • (p • x) = 0
      rw [← mul_smul, mul_comm, ← he]
      exact AddMonoid.exponent_nsmul_eq_zero x
    refine ⟨p * d₁, p * d₂, by positivity, by positivity, ?_, mul_dvd_mul_left p hdvd, ?_, ?_⟩
    · rw [hcard, ← h12]; ring
    · rw [he]; exact mul_dvd_mul_left p (hexp.trans hRe)
    · intro ι _ a hs
      obtain ⟨k, hk⟩ : ∃ k, d₁ + d₂ = k + 2 := ⟨d₁ + d₂ - 2, by omega⟩
      obtain ⟨B, hB, hd⟩ := exists_blocks φ a k univ (by rwa [← hk, mul_add, card_univ])
      obtain ⟨J, hJn, hJ0⟩ := hz (Fin (k + 1)) (fun j => ⟨_, hφ _ (hB j).2.2⟩) (by
        rw [Fintype.card_fin]; omega)
      refine ⟨J.biUnion B, hJn.biUnion fun j _ => (hB j).2.1, ?_⟩
      rw [sum_biUnion fun j _ l _ h => hd h]
      simpa using congrArg Subtype.val hJ0
  · push Not at hex
    have hcyc : IsAddCyclic G := by
      apply isAddCyclic_of_card_nsmul_eq_zero_le
      apply tor_le_of_primes
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨r, hr⟩ := card_ker_prime (p := p) (G := G)
      have h1 := ht p hp
      have h2 := hex p hp
      refine le_trans (le_of_eq (by convert (card_ker_eq (G := G) p).symm)) ?_
      rw [hr] at h1 h2 ⊢
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (h1.lt_of_ne h2)
      exact (Nat.pow_le_pow_right hp.pos (by omega)).trans_eq (pow_one p)
    refine ⟨1, Nat.card G, one_pos, Nat.card_pos, one_mul _, one_dvd _, ?_, ?_⟩
    · rw [IsAddCyclic.exponent_eq_card]
    · intro ι _ a hs
      by_contra hcon
      push Not at hcon
      have := (card_allSums_ge a hcon univ).trans (card_le_univ _)
      rw [card_univ, ← Nat.card_eq_fintype_card (α := G)] at this
      omega

open scoped Pointwise
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n (subseqSums)

/-- `p x = 0` has at most `p ^ 2` solutions in a subgroup of `ℤ_n²`. -/
lemma tor_sub {n : ℕ} [NeZero n] (K : AddSubgroup (ZMod n × ZMod n)) (p : ℕ) (hp : 0 < p) :
    Nat.card (nsmulAddMonoidHom p : K →+ K).ker ≤ p ^ 2 := by
  let A : Finset (ZMod n) := univ.filter fun x => p • x = 0
  have hA : A.card ≤ p := IsAddCyclic.card_nsmul_eq_zero_le hp
  have h1 : Nat.card (nsmulAddMonoidHom p : K →+ K).ker ≤ Nat.card (A ×ˢ A : Finset _) := by
    refine Nat.card_le_card_of_injective
      (fun x : (nsmulAddMonoidHom p : K →+ K).ker => (⟨x.1.1, ?_⟩ : (A ×ˢ A : Finset _))) ?_
    · have h : p • (x.1.1 : ZMod n × ZMod n) = 0 := congrArg Subtype.val x.2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst h⟩,
        mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd h⟩⟩
    · intro x y h
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  rw [Nat.card_eq_fintype_card (α := (A ×ˢ A : Finset _)), Fintype.card_coe, card_product] at h1
  exact h1.trans ((Nat.mul_le_mul hA hA).trans_eq (sq p).symm)

/-- The arithmetic of the last step. -/
lemma arith {n t d₁ d₂ q u : ℕ} (h1 : 0 < d₁) (h2 : 0 < d₂) (h12 : d₁ ∣ d₂)
    (h2n : d₂ ∣ n) (hbig : n < d₁ * d₂) (hu : n + t + 1 ≤ u + d₁ + d₂) (hq : u + 1 ≤ q) :
    n * (t + 1) ≤ d₁ * d₂ * q := by
  obtain ⟨_ | _ | c, rfl⟩ := h2n
  · simp
  · have : t + 1 ≤ d₁ * q := by nlinarith
    nlinarith [Nat.mul_le_mul_left d₂ this]
  · exact Nat.mul_le_mul hbig.le (by nlinarith [Nat.le_of_dvd h2 h12])

theorem step : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1.H1 := by
  intro n t hn ht a h0 K hK hbot htop hbig q hq
  classical
  have : NeZero n := ⟨by omega⟩
  have hS0 : insert 0 (subseqSums a) =
      (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) := by
    ext x
    simp only [subseqSums, mem_insert, mem_image, mem_filter, mem_powerset, subset_univ, true_and]
    exact ⟨by rintro (rfl | ⟨J, -, h⟩); exacts [⟨∅, sum_empty⟩, ⟨J, h⟩], fun ⟨J, h⟩ =>
      J.eq_empty_or_nonempty.imp (by rintro rfl; rw [← h, sum_empty]) fun hJ => ⟨J, hJ, h⟩⟩
  rw [hS0] at hK hq
  set U := univ.filter fun i => a i ∉ K
  obtain ⟨d₁, d₂, h1, h2, h12, hdvd, hexp, hz⟩ :=
    olson _ K rfl (fun p hp => tor_sub K p hp.pos)
  have hTK : Fintype.card {i // a i ∈ K} + 2 ≤ d₁ + d₂ := by
    by_contra hcon
    obtain ⟨J, hJn, hJ0⟩ := hz {i // a i ∈ K} (fun i => ⟨a i, i.2⟩) (by omega)
    exact h0 (mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      hJn.map (f := .subtype _)⟩, by simpa using congrArg Subtype.val hJ0⟩)
  have hq' : U.card + 1 ≤ q := by
    refine Nat.le_of_mul_le_mul_left ((card_mul_le a K (fun k => (hK k).mp) (fun g => (hK g).mpr) U
      fun i hi => (mem_filter.mp hi).2).trans (hq.le.trans' (card_le_card fun x hx => ?_))) Nat.card_pos
    obtain ⟨y, hy, k, hk, rfl⟩ := mem_add.mp hx
    obtain ⟨J, -, rfl⟩ := (mem_allSums a U _).mp hy
    exact ((hK k).mp (mem_filter.mp hk).2 _).mp ((mem_allSums a _ _).mpr ⟨J, subset_univ _, rfl⟩)
  have hTU : Fintype.card {i // a i ∈ K} + U.card = n - 1 + t := by
    have := card_filter_add_card_filter_not (s := univ) fun i => a i ∈ K
    rw [card_univ, Fintype.card_fin, ← Fintype.card_subtype] at this
    exact this
  rw [← h12] at hbig ⊢
  exact arith h1 h2 hdvd (hexp.trans (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x =>
    Subtype.ext (by ext <;> simp))) hbig (by omega) hq'

end OlsonRankTwo

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1.H1 :=
  OlsonRankTwo.step
