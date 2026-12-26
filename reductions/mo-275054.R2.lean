import OMAStatements.S_mo_275054

-- Reduction mo-275054.R2
-- Credit: @TommyMaHaoKun
-- Byline: GPT 6.3 Astra
-- Source: https://mathoverflow.net/questions/275054
-- The Euler, Product, Uniform and Counting sections are from @yxchen-leo,
-- reductions/mo-275054.R1.H3.R1.lean (Apache License 2.0). The lift and
-- limit arguments adapt that file. All other arguments are new.

/-!
# Prime support via solvable covers of the simple factors

Assume an order cap n. Above a cutoff of order (log n)^2, cover the primes
of each simple factor by O(log n) solvable subgroups. At each chief factor
choose a member of the cover meeting many primes absent from the quotient.
We transport this subgroup through the orbit of a simple factor. Independent
conjugations in the distinct factors make the lift normalize the resulting
join. The resulting solvable subgroup controls the large-prime support.

An Euler product then gives a uniform bound n^t on the spectrum for every
fixed 1/2 < t < 1 and all sufficiently large n.
-/

namespace OMA.R_mo_275054_R2

open OMA.S_mo_275054
open Finset Filter
open scoped Topology

section Euler

open Real

private theorem pow_flip (m a : ℕ) (s : ℝ) :
    ((↑(m ^ a) : ℝ) ^ (-s)) = ((m : ℝ) ^ (-s)) ^ a := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (a : ℝ),
    Real.rpow_mul_natCast (by positivity)]

private theorem prime_small {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs)

private theorem pow_sum {s : ℝ} (hs : 0 < s) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    HasSum (fun a : Nat.factoredNumbers P => ((a.val : ℝ) ^ (-s)))
      (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) := by
  let f : ℕ → ℝ := fun m => (m : ℝ) ^ (-s)
  have h₁ : f 1 = 1 := by simp [f]
  have hm : ∀ {a b : ℕ}, a.Coprime b → f (a * b) = f a * f b := by
    intro a b _
    simp only [f, Nat.cast_mul]
    exact Real.mul_rpow (by positivity) (by positivity)
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun a : ℕ => ‖f (p ^ a)‖) := by
    intro p h
    have hq : 0 ≤ (p : ℝ) ^ (-s) := by positivity
    simp only [f, pow_flip, Real.norm_of_nonneg (pow_nonneg hq _)]
    exact summable_geometric_of_lt_one hq (prime_small hs h)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    h₁ hm hsum P).2
  rw [filter_true_of_mem hp] at h
  have he : (∏ p ∈ P, ∑' a : ℕ, f (p ^ a)) = ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
    refine prod_congr rfl (fun p hP => ?_)
    simp only [f, pow_flip]
    exact tsum_geometric_of_lt_one (by positivity) (prime_small hs (hp p hP))
  rw [he] at h
  exact h

/-- Count an arbitrary set of admissible positive integers by independent
prime exponent coordinates. The exponent s may be less than one. -/
theorem rankin {s : ℝ} (hs : 0 < s) (P B : Finset ℕ) (n : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hB : ∀ m ∈ B, m ∈ Nat.factoredNumbers P)
    (hmax : ∀ m ∈ B, m ≤ n) :
    (B.card : ℝ) ≤ (n : ℝ) ^ s * ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  classical
  let F : ℕ → ℝ := fun m => (m : ℝ) ^ (-s)
  let g : B → Nat.factoredNumbers P := fun m => ⟨m, hB m m.property⟩
  have hg : Function.Injective g :=
    fun _ _ h => Subtype.ext (congrArg (fun x : Nat.factoredNumbers P => x.val) h)
  have h := pow_sum hs P hp
  have hpart : ∑ m ∈ B, F m ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
    rw [← h.tsum_eq]
    have hi := h.summable.sum_le_tsum (B.attach.image g) (fun _ _ => by positivity)
    rw [sum_image hg.injOn] at hi
    rw [← sum_attach]
    exact hi
  apply le_trans _ (mul_le_mul_of_nonneg_left hpart (by positivity))
  have hcard : ∑ _m ∈ B, (1 : ℝ) = (B.card : ℝ) := by simp
  rw [mul_sum, ← hcard]
  apply sum_le_sum
  intro m hm
  have pos : (0 : ℝ) < m := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp (hB m hm)).1
  dsimp only [F]
  rw [Real.rpow_neg pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos pos s)]
  exact Real.rpow_le_rpow pos.le (by exact_mod_cast hmax m hm) hs.le

end Euler

section Product

open Real

private theorem log_geometric {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    log (1 - (p : ℝ) ^ (-s))⁻¹ ≤ (1 - (2 : ℝ) ^ (-s))⁻¹ * (p : ℝ) ^ (-s) := by
  have h : (p : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
  have h₂ : 0 < 1 - (2 : ℝ) ^ (-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hp' := sub_pos.mpr (prime_small hs hp)
  calc
    _ ≤ (1 - (p : ℝ) ^ (-s))⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hp')
    _ = (1 - (p : ℝ) ^ (-s))⁻¹ * (p : ℝ) ^ (-s) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ h₂ (sub_le_sub_left h _))
      (by positivity)

private theorem prime_sum {s p q : ℝ} (hpq : p.HolderConjugate q) (hsp : 1 < s * p)
    (P : Finset ℕ) :
    ∑ i ∈ P, (i : ℝ) ^ (-s) ≤
      (∑' i : ℕ, (i : ℝ) ^ (-(s * p))) ^ (1/p) * (P.card : ℝ) ^ (1/q) := by
  have hp : 1 < p := (Real.holderConjugate_iff.mp hpq).1
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg P (f := fun i => (i : ℝ) ^ (-s))
    (g := fun _ => 1) hpq (fun _ _ => by positivity) (fun _ _ => zero_le_one)
  have he (i : ℕ) : ((i : ℝ) ^ (-s)) ^ p = (i : ℝ) ^ (-(s * p)) := by
    rw [← Real.rpow_mul (by positivity), neg_mul]
  simp only [he, mul_one, Real.one_rpow, sum_const, nsmul_eq_mul] at h
  have hsum : Summable (fun i : ℕ => (i : ℝ) ^ (-(s*p))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (hsum.sum_le_tsum P (fun _ _ => by positivity))
      (by have : 0 < p := zero_lt_one.trans hp; positivity)) (by positivity))

theorem product_log_bound {s p q : ℝ} (hs : 0 < s)
    (hpq : p.HolderConjugate q) (hsp : 1 < s * p)
    (P : Finset ℕ) (hp : ∀ i ∈ P, i.Prime) :
    log (∏ i ∈ P, (1 - (i : ℝ) ^ (-s))⁻¹) ≤
      (1 - (2 : ℝ) ^ (-s))⁻¹ * (∑' i : ℕ, (i : ℝ) ^ (-(s * p))) ^ (1/p) *
      (P.card : ℝ) ^ (1/q) := by
  have h₂ : 0 < 1 - (2 : ℝ) ^ (-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  rw [Real.log_prod (fun i hi => (inv_pos.mpr (sub_pos.mpr (prime_small hs (hp i hi)))).ne')]
  have h := sum_le_sum (fun i hi => log_geometric hs (hp i hi))
  rw [← mul_sum] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (prime_sum hpq hsp P) (inv_pos.mpr h₂).le)

end Product

section Uniform

open Real

/-- A fixed multiple of a sublinear power of log n is negligible. -/
private theorem lower_order {a b : ℝ} (ha : a < 1) (hb : 0 < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (log n) ^ a ≤ b * log n := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h₀ : Tendsto (fun n : ℕ => C * (log n) ^ (-(1 - a))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using h.const_mul C
  filter_upwards [h₀.eventually (gt_mem_nhds hb), eventually_ge_atTop 2] with n hcn hn
  have hpos : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  change C * (log n) ^ (-(1-a)) < b at hcn
  rw [neg_sub, Real.rpow_sub hpos, Real.rpow_one, ← mul_div_assoc,
    div_lt_iff₀ hpos] at hcn
  exact hcn.le

private theorem choose_parameters {D t : ℝ} (hD : 1 < D)
    (ht : 1 - D⁻¹ < t) (ht' : t < 1) :
    ∃ p q s : ℝ, p.HolderConjugate q ∧ 0 < s ∧ s < t ∧ 1 < s*p ∧ D * (1/q) < 1 := by
  obtain ⟨u, hu, hu'⟩ := exists_between ht
  obtain ⟨s, hus, hst⟩ := exists_between hu'
  have hd : 0 < D := zero_lt_one.trans hD
  have hu₀ : 0 < u := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hD)).trans hu
  have hu₁ : u < 1 := hu'.trans ht'
  refine ⟨u⁻¹, (1-u)⁻¹, s, Real.holderConjugate_iff.mpr ⟨?_, ?_⟩,
    hu₀.trans hus, hst, ?_, ?_⟩
  · exact (one_lt_inv₀ hu₀).mpr hu₁
  · rw [inv_inv, inv_inv]
    ring
  · rw [← div_eq_mul_inv, one_lt_div hu₀]
    exact hus
  · rw [one_div, inv_inv]
    have h : 1-u < D⁻¹ := by linarith
    exact (mul_lt_mul_of_pos_left h hd).trans_eq (mul_inv_cancel₀ hd.ne')

end Uniform

section Counting

open Real

/-- Each admissible integer set with at most a fixed power of log n many
supporting primes satisfies a power saving. The assertion is uniform in both sets. -/
theorem uniform_count {C D t : ℝ} (hC : 0 ≤ C) (hD : 1 < D)
    (ht : 1 - D⁻¹ < t) (ht' : t < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ P B : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (P.card : ℝ) ≤ C * (log n) ^ D → (∀ m ∈ B, m ∈ Nat.factoredNumbers P) →
      (∀ m ∈ B, m ≤ n) → (B.card : ℝ) ≤ (n : ℝ) ^ t := by
  obtain ⟨p, q, s, hpq, hs, hst, hsp, hq⟩ := choose_parameters hD ht ht'
  let A := (1 - (2 : ℝ) ^ (-s))⁻¹ * (∑' i : ℕ, (i : ℝ) ^ (-(s * p))) ^ (1/p)
  have hp₀ : 0 < p := zero_lt_one.trans (Real.holderConjugate_iff.mp hpq).1
  have hq₀ : 0 < q := zero_lt_one.trans (Real.holderConjugate_iff.mp hpq.symm).1
  have hA : 0 ≤ A := by
    have h₂ : 0 < 1 - (2 : ℝ) ^ (-s) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have hsum : 0 ≤ ∑' i : ℕ, (i : ℝ) ^ (-(s * p)) :=
      tsum_nonneg (fun _ => by positivity)
    unfold A
    exact mul_nonneg (inv_pos.mpr h₂).le (Real.rpow_nonneg hsum _)
  filter_upwards [lower_order hq (sub_pos.mpr hst) (A * C ^ (1/q)),
    eventually_ge_atTop 2] with n he hn
  intro P B hp hB hmem hm
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := log_natCast_nonneg n
  have h₁ := product_log_bound hs hpq hsp P hp
  have h₂ := (Real.rpow_le_rpow (Nat.cast_nonneg _ : (0 : ℝ) ≤ P.card) hB
    (by positivity : 0 ≤ 1/q))
  rw [Real.mul_rpow hC (Real.rpow_nonneg hlog _), ← Real.rpow_mul hlog] at h₂
  rw [mul_assoc A] at he
  have h₃ := h₁.trans ((mul_le_mul_of_nonneg_left h₂ hA).trans he)
  apply (rankin hs P B n hp hmem hm).trans
  have hz : 0 < ∏ i ∈ P, (1 - (i : ℝ) ^ (-s))⁻¹ :=
    prod_pos (fun i hi => inv_pos.mpr (sub_pos.mpr (prime_small hs (hp i hi))))
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hn₀ s) hz)
    (Real.rpow_pos_of_pos hn₀ t)).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hn₀ s).ne' hz.ne',
      Real.log_rpow hn₀, Real.log_rpow hn₀]
  linarith only [h₃]

theorem spectrum_supported (G : Type) [Group G] [Fintype G] :
    ∀ m ∈ elementOrderSpectrum G, m ∈ Nat.factoredNumbers (Nat.card G).primeFactors := by
  intro m hm
  obtain ⟨g, _, rfl⟩ := mem_image.mp hm
  exact Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨(orderOf_pos g).ne',
    fun p _ hp hd => Nat.mem_primeFactors.mpr
      ⟨hp, hd.trans (orderOf_dvd_natCard g), Nat.card_pos.ne'⟩⟩

end Counting

open Subgroup Group

section Lift

variable {b : ℝ} {G H : Type} [Group G] [Group H]

/-- The kernel of a minimal supplement lies in its Frattini subgroup.
This lemma and the choice of a minimal lift below adapt @yxchen-leo's
argument in mo-275054.R1.H3.R1. -/
private theorem minimal_frattini (j : G →* H)
    (hm : ∀ U : Subgroup G, (∀ x : G, ∃ y ∈ U, j y = j x) → U = ⊤) :
    j.ker ≤ frattini G := by
  rw [frattini, Order.radical]
  apply le_iInf
  intro U
  apply le_iInf
  intro hu
  change IsCoatom U at hu
  by_contra h
  have ht : U ⊔ j.ker = ⊤ := hu.2 _ (lt_of_le_not_ge le_sup_left
    (fun h' => h (le_trans le_sup_right h')))
  apply hu.1 (hm U _)
  intro x
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup_of_normal_right.mp (ht.ge (mem_top x))
  refine ⟨y, hy, ?_⟩
  rw [map_mul, MonoidHom.mem_ker.mp hz, mul_one]

/-- A Frattini kernel cannot introduce a new prime. A Sylow subgroup for
such a prime would lie in the Frattini subgroup, hence be normal by the
Frattini argument. Schur–Zassenhaus gives a forbidden proper supplement. -/
private theorem large_of_frattini [Finite G] [Finite H] (j : G →* H)
    (hk : j.ker ≤ frattini G) (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → b < p) :
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → b < p) := by
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  by_contra hn
  let P : Sylow p G := Classical.arbitrary _
  have hP : P.toSubgroup ≤ frattini G := by
    apply le_trans _ hk
    apply (P.toSubgroup.map_eq_bot_iff).mp
    apply Subgroup.card_eq_one.mp
    exact (P.isPGroup'.map j).card_eq_or_dvd.resolve_right (fun hd' =>
      hn (h p hp (hd'.trans (P.toSubgroup.map j).card_subgroup_dvd_card)))
  have hN : P.toSubgroup.Normal := by
    apply normalizer_eq_top_iff.mp
    apply frattini_nongenerating
    simpa only [Sylow.coe_subtype, map_subgroupOf_eq_of_le hP] using
      (P.subtype hP).normalizer_sup_eq_top
  obtain ⟨U, hu⟩ := exists_right_complement'_of_coprime P.card_coprime_index
  have htop : U = ⊤ := frattini_nongenerating (top_le_iff.mp
    (hu.symm.sup_eq_top.ge.trans (sup_le_sup_left hP U)))
  have hz : P.toSubgroup = ⊥ := by
    simpa [htop] using hu.disjoint
  have hdiv := P.dvd_card_of_dvd_card hd
  rw [Subgroup.card_eq_one.mpr hz] at hdiv
  exact hp.not_dvd_one hdiv

/-- Lift a solvable subgroup without introducing primes under the cutoff. -/
private theorem lift_large [Finite G] (f : G →* H) (L : Subgroup G)
    (Y : Subgroup H) [Finite Y] (hY : Group.IsSolvable Y)
    (hy : ∀ p : ℕ, p.Prime → p ∣ Nat.card Y → b < p)
    (hL : Y ≤ L.map f) :
    ∃ M : Subgroup G, M ≤ L ∧ M.map f = Y ∧ Group.IsSolvable M ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card M → b < p) := by
  classical
  let S : Set (Subgroup G) := {M | M ≤ L ∧ M.map f = Y}
  have hs : S.Nonempty := by
    refine ⟨L ⊓ Y.comap f, inf_le_left, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hL hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  obtain ⟨M, hM, hmin⟩ := (Set.toFinite S).exists_minimal hs
  have m : M.map f = Y := hM.2
  let j : M →* Y := (f.comp M.subtype).codRestrict Y
    (fun x => m ▸ (show f x ∈ M.map f from ⟨x, x.property, rfl⟩))
  have hk : j.ker ≤ frattini M := by
    apply minimal_frattini
    intro U hu
    have hu' : (U.map M.subtype).map f = Y := by
      apply le_antisymm
      · exact (Subgroup.map_mono (f := f) (map_subtype_le U)).trans_eq m
      · rw [← m]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, he⟩ := hu ⟨x, hx⟩
        exact ⟨y, ⟨y, hy, rfl⟩, congrArg (fun z : Y => z.val) he⟩
    have hle : M ≤ U.map M.subtype :=
      hmin (show U.map M.subtype ∈ S from ⟨(map_subtype_le U).trans hM.1, hu'⟩)
        (map_subtype_le U)
    apply top_le_iff.mp
    intro x _
    obtain ⟨y, hy, he⟩ := hle x.property
    exact M.subtype_injective he ▸ hy
  have hnil : IsNilpotent (frattini M) := frattini_nilpotent
  exact ⟨M, hM.1, m, isSolvable_of_ker_le_range (frattini M).subtype j
    (by rw [range_subtype]; exact hk), large_of_frattini j hk hy⟩

private theorem prime_join (M P : Subgroup G) (hn : M ≤ normalizer P)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card ↥(M ⊔ P : Subgroup G)) :
    p ∣ Nat.card M ∨ p ∣ Nat.card P := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer hn
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hn
  let e := QuotientGroup.quotientInfEquivProdNormalizerQuotient M P hn
  let i := subgroupOfEquivOfLe (show P ≤ M ⊔ P from le_sup_right)
  have hcard : Nat.card ↥(M ⊔ P : Subgroup G) =
      Nat.card (M ⧸ P.subgroupOf M) * Nat.card P := by
    rw [Nat.card_congr e.toEquiv, ← Nat.card_congr i.toEquiv]
    exact (P.subgroupOf (M ⊔ P)).index_mul_card.symm
  rw [hcard] at hd
  exact (hp.dvd_mul.mp hd).imp_left (fun h => h.trans (P.subgroupOf M).card_quotient_dvd_card)

private theorem join_large (M P : Subgroup G) (hn : M ≤ normalizer P)
    (hM : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → b < p)
    (hP : ∀ p : ℕ, p.Prime → p ∣ Nat.card P → b < p) :
    (∀ p : ℕ, p.Prime → p ∣ Nat.card ↥(M ⊔ P : Subgroup G) → b < p) := by
  intro p hp hd
  exact (prime_join M P hn hp hd).elim (hM p hp) (hP p hp)

private theorem solvable_join (M P : Subgroup G) (hn : M ≤ normalizer P)
    (hM : Group.IsSolvable M) (hP : Group.IsSolvable P) :
    Group.IsSolvable (M ⊔ P : Subgroup G) := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer hn
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hn
  apply (Group.isSolvable_iff_subgroup_quotient (P.subgroupOf (M ⊔ P))).mpr
  constructor
  · exact Group.isSolvable_of_isSolvable_injective
      (f := (subgroupOfEquivOfLe (show P ≤ M ⊔ P from le_sup_right)).toMonoidHom)
      (subgroupOfEquivOfLe (show P ≤ M ⊔ P from le_sup_right)).injective
  · let e := QuotientGroup.quotientInfEquivProdNormalizerQuotient M P hn
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

end Lift

open ConjAct
open scoped Pointwise

section Correction

variable {G : Type} [Group G] {ι : Type}

/-- Subgroups in distinct factors can be adjusted by conjugation independently. -/
private theorem simultaneous [Finite ι] (N : Subgroup G) (K A B : ι → Subgroup G)
    (hk : ∀ i, K i ≤ N) (hc : ∀ i j, i ≠ j → K i ≤ centralizer (K j))
    (ha : ∀ i, A i ≤ K i) (hb : ∀ i, B i ≤ K i)
    (ht : ∀ i, ∃ k ∈ K i, toConjAct k • A i = B i) :
    ∃ k ∈ N, ∀ i, toConjAct k • A i = B i := by
  classical
  have aux : ∀ s : Finset ι, ∃ k ∈ N, ∀ i, toConjAct k • A i = if i ∈ s then B i else A i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, N.one_mem, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨x, hx, h⟩ := ih
      obtain ⟨y, hy, he⟩ := ht j
      refine ⟨y * x, N.mul_mem (hk j hy) hx, fun i => ?_⟩
      rw [toConjAct_mul, mul_smul, h i]
      by_cases hji : j = i
      · subst i
        simpa [hj] using he
      have hy' : y ∈ centralizer (K i) := hc j i hji hy
      have fix : ∀ P : Subgroup G, P ≤ K i → toConjAct y • P = P := fun P hp =>
        conjAct_pointwise_smul_eq_self ((centralizer_le_normalizer _)
          (centralizer_le (show (P : Set G) ⊆ K i from hp) hy'))
      by_cases hi : i ∈ s
      · simpa only [hi, if_true, Finset.mem_insert, or_true] using fix (B i) (hb i)
      · simpa [hi, Ne.symm hji] using fix (A i) (ha i)
  let := Fintype.ofFinite ι
  simpa using aux Finset.univ

/-- A finite join of pairwise commuting solvable subgroups stays solvable
and introduces no small primes. -/
private theorem collect [Finite ι] {b : ℝ} (P : ι → Subgroup G)
    (hc : ∀ i j, i ≠ j → P i ≤ centralizer (P j))
    (hs : ∀ i, Group.IsSolvable (P i)) (hp : ∀ i, (∀ p : ℕ, p.Prime → p ∣ Nat.card (P i) → b < p)) :
    Group.IsSolvable (⨆ i, P i : Subgroup G) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card ↥(⨆ i, P i : Subgroup G) → b < p) := by
  classical
  let := Fintype.ofFinite ι
  have aux : ∀ s : Finset ι,
      Group.IsSolvable (⨆ i ∈ s, P i : Subgroup G) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card ↥(⨆ i ∈ s, P i : Subgroup G) → b < p) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ i ∈ (∅ : Finset ι), P i : Subgroup G) = ⊥ by simp]
      refine ⟨inferInstance, ?_⟩
      intro p hpr hd
      rw [Subgroup.card_bot] at hd
      exact (hpr.not_dvd_one hd).elim
    | @insert i s hi ih =>
      have hn : (⨆ j ∈ s, P j : Subgroup G) ≤ normalizer (P i) := by
        refine iSup_le fun j => iSup_le fun hj => ?_
        exact (hc j i (fun he => hi (he ▸ hj))).trans (centralizer_le_normalizer _)
      rw [Finset.iSup_insert, sup_comm]
      exact ⟨solvable_join _ _ hn ih.1 (hs i), join_large _ _ hn ih.2 (hp i)⟩
  have h := aux Finset.univ
  rw [show (⨆ i ∈ (Finset.univ : Finset ι), P i) = ⨆ i, P i by simp] at h
  exact h

end Correction

section Orbit

variable {b : ℝ} {G : Type} [Group G]

private theorem adjust_one (K M : Subgroup G)
    (hK : (∀ φ : MulAut K, (∀ p : ℕ, p.Prime → p ∣ orderOf φ → b < p) →
      ∀ T : Subgroup K, ∃ s : K,
        T.map φ.toMonoidHom = T.map (MulAut.conj s).toMonoidHom))
    (hM : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → b < p)
    (T : Subgroup K) {a : G} (ha : a ∈ M) (hc : toConjAct a • K = K) :
    ∃ k ∈ K, toConjAct a • T.map K.subtype = toConjAct k • T.map K.subtype := by
  let y : normalizer (K : Set G) := ⟨a, conjAct_pointwise_smul_iff.mp hc⟩
  have hdiv : orderOf (K.normalizerMonoidHom y) ∣ Nat.card M := by
    apply (orderOf_map_dvd K.normalizerMonoidHom y).trans
    rw [← orderOf_injective (normalizer (K : Set G)).subtype
      (normalizer (K : Set G)).subtype_injective]
    exact M.orderOf_dvd_natCard ha
  obtain ⟨k, hk⟩ := hK (K.normalizerMonoidHom y)
    (fun p hp hd => hM p hp (hd.trans hdiv)) T
  refine ⟨k, k.property, ?_⟩
  change (T.map K.subtype).map (MulAut.conj a).toMonoidHom =
    (T.map K.subtype).map (MulAut.conj (k : G)).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]
  have hz := congrArg (fun P : Subgroup K => P.map K.subtype) hk
  rw [Subgroup.map_map, Subgroup.map_map] at hz
  exact hz

private theorem transport (K M : Subgroup G)
    (hK : (∀ φ : MulAut K, (∀ p : ℕ, p.Prime → p ∣ orderOf φ → b < p) →
      ∀ T : Subgroup K, ∃ s : K,
        T.map φ.toMonoidHom = T.map (MulAut.conj s).toMonoidHom))
    (hM : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → b < p)
    (T : Subgroup K) {a u v : G} (ha : a ∈ M) (hu : u ∈ M) (hv : v ∈ M)
    (he : toConjAct a • (toConjAct u • K) = toConjAct v • K) :
    ∃ x ∈ toConjAct v • K,
      toConjAct x • (toConjAct a • (toConjAct u • T.map K.subtype)) =
        toConjAct v • T.map K.subtype := by
  have hc : toConjAct (v⁻¹ * (a * u)) • K = K := by
    rw [toConjAct_mul, toConjAct_inv, toConjAct_mul, mul_smul, mul_smul, he, inv_smul_smul]
  obtain ⟨k, hk, h⟩ := adjust_one K M hK hM T (M.mul_mem (M.inv_mem hv) (M.mul_mem ha hu)) hc
  rw [toConjAct_mul, toConjAct_inv, toConjAct_mul, mul_smul, mul_smul] at h
  have hh := congrArg (fun D : Subgroup G => toConjAct v • D) h
  rw [smul_inv_smul] at hh
  refine ⟨v * k⁻¹ * v⁻¹, ?_, ?_⟩
  · rw [← toConjAct_smul]
    exact smul_mem_pointwise_smul _ _ _ (K.inv_mem hk)
  · rw [hh, toConjAct_mul, toConjAct_inv, toConjAct_mul, toConjAct_inv, mul_smul, mul_smul,
      inv_smul_smul, inv_smul_smul]

private theorem normals_join [Finite G] {ι : Type} (P : ι → Subgroup G)
    (x : G) (h : ∀ i, toConjAct x • P i ≤ ⨆ i, P i) :
    x ∈ normalizer (⨆ i, P i : Subgroup G) := by
  apply conjAct_pointwise_smul_iff.mp
  apply Subgroup.eq_of_le_of_card_ge
  · exact pointwise_smul_subset_iff.mpr (iSup_le fun i => pointwise_smul_subset_iff.mp (h i))
  · exact (Nat.card_congr (equivSMul (toConjAct x) _).toEquiv).le

/-- Place a conjugate of T in each factor of a single M-orbit. The join is
solvable. Its normalizer has enough image modulo N to cover all of M. -/
private theorem orbit_join [Finite G] (N K M : Subgroup G) [N.Normal] (hNK : K ≤ N)
    (hI : (∀ a c : G, toConjAct a • K ≠ toConjAct c • K →
      toConjAct a • K ≤ centralizer (toConjAct c • K : Subgroup G)))
    (hK : (∀ φ : MulAut K, (∀ p : ℕ, p.Prime → p ∣ orderOf φ → b < p) →
      ∀ T : Subgroup K, ∃ s : K,
        T.map φ.toMonoidHom = T.map (MulAut.conj s).toMonoidHom))
    (hM : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → b < p)
    (T : Subgroup K) (ht : Group.IsSolvable T) (hl : ∀ p : ℕ, p.Prime → p ∣ Nat.card T → b < p) :
    ∃ P : Subgroup G, Group.IsSolvable P ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.card P → b < p) ∧
      Nat.card T ∣ Nat.card P ∧
      ∀ a ∈ M, ∃ z ∈ N, z * a ∈ normalizer P := by
  classical
  let ι := ↥(Set.range fun m : M => toConjAct (m : G) • K)
  choose u hu using (fun i : ι => (show ∃ m : M, toConjAct (m : G) • K = i.val from i.property))
  let B := T.map K.subtype
  have hcB : Nat.card B = Nat.card T := Subgroup.card_map_of_injective K.subtype_injective
  let U : ι → Subgroup G := fun i => toConjAct (u i : G) • B
  have hU : ∀ i, U i ≤ i.val := by
    intro i
    rw [← hu i]
    exact pointwise_smul_le_pointwise_smul_iff.mpr (map_subtype_le T)
  have hN : ∀ i : ι, i.val ≤ N := by
    intro i
    rw [← hu i, ← Normal.conj_smul_eq_self (u i : G) N]
    exact Subgroup.map_mono hNK
  have hC : ∀ i j : ι, i ≠ j → i.val ≤ centralizer (j.val : Set G) := by
    intro i j hij
    rw [← hu i, ← hu j]
    exact hI _ _ (by rw [hu, hu]; exact fun h => hij (Subtype.ext h))
  have hs : ∀ i, Group.IsSolvable (U i) := by
    intro i
    let e := (T.equivMapOfInjective K.subtype K.subtype_injective).trans
      (equivSMul (toConjAct (u i : G)) B)
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  have hcard : ∀ i, Nat.card ↥(U i) = Nat.card T := fun i =>
    (Nat.card_congr (equivSMul (toConjAct (u i : G)) B).toEquiv).symm.trans hcB
  obtain ⟨hsol, hbig⟩ := collect U (fun i j hij =>
    (hU i).trans ((hC i j hij).trans (centralizer_le (hU j)))) hs
    (fun i p hp hd => hl p hp ((hcard i) ▸ hd))
  refine ⟨⨆ i, U i, hsol, hbig, ?_, ?_⟩
  · let i : ι := ⟨_, 1, rfl⟩
    rw [← hcard i]
    exact Subgroup.card_dvd_of_le (le_iSup U i)
  intro a ha
  have htarg : ∀ i : ι, ∃ j : ι, toConjAct a • i.val = j.val := by
    intro i
    refine ⟨⟨_, (⟨a, ha⟩ : M) * u i, rfl⟩, ?_⟩
    change toConjAct a • i.val = toConjAct (a * (u i : G)) • K
    rw [toConjAct_mul, mul_smul, hu i]
  choose τ hτ using htarg
  have hinj : Function.Injective τ := by
    intro i j hij
    have hh : toConjAct a • i.val = toConjAct a • j.val := by rw [hτ i, hτ j, hij]
    exact Subtype.ext ((MulAction.injective (toConjAct a)) hh)
  have hc : ∀ i, ∃ x ∈ (τ i).val,
      toConjAct x • (toConjAct a • U i) = U (τ i) := by
    intro i
    rw [← hu (τ i)]
    exact transport K M hK hM T ha (u i).property (u (τ i)).property
      (by rw [hu i, hu, hτ i])
  obtain ⟨z, hz, hadj⟩ := simultaneous N (fun i => (τ i).val)
    (fun i => toConjAct a • U i) (fun i => U (τ i))
    (fun i => hN (τ i)) (fun i j hij => hC (τ i) (τ j) (hinj.ne hij))
    (fun i => (pointwise_smul_le_pointwise_smul_iff.mpr (hU i)).trans_eq (hτ i))
    (fun i => hU (τ i)) hc
  refine ⟨z, hz, normals_join U _ (fun i => ?_)⟩
  rw [toConjAct_mul, mul_smul, hadj i]
  exact le_iSup U (τ i)

end Orbit

section Minimal

variable {G : Type} [Group G] [Finite G]

/-- A finite join of normal subgroups has no extra prime divisors. -/
private theorem prime_generated (N : Subgroup G) (L : G → Subgroup G)
    (hL : ∀ g, L g ≤ N) (hM : ∀ g, N ≤ normalizer (L g))
    (hN : (⨆ g, L g) = N) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card N) :
    ∃ g, p ∣ Nat.card (L g) := by
  classical
  let := Fintype.ofFinite G
  suffices h : ∀ s : Finset G, p ∣ Nat.card ↥(⨆ g ∈ s, L g : Subgroup G) →
      ∃ g, p ∣ Nat.card (L g) from
    h Finset.univ (by rwa [show (⨆ g ∈ (Finset.univ : Finset G), L g) = N by simpa using hN])
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨆ g ∈ (∅ : Finset G), L g : Subgroup G) = ⊥ by simp, Subgroup.card_bot] at hs
    exact (hp.not_dvd_one hs).elim
  | @insert g s _ ih =>
    rw [Finset.iSup_insert, sup_comm] at hs
    have hm : (⨆ g ∈ s, L g) ≤ N := iSup_le fun x => iSup_le fun _ => hL x
    exact (prime_join _ _ (hm.trans (hM g)) hp hs).elim ih (fun hz => ⟨g, hz⟩)

omit [Finite G] in
private theorem centralized (N A B : Subgroup G)
    (ha : A ≤ N) (hb : B ≤ N) (hna : N ≤ normalizer A)
    (hnb : N ≤ normalizer B) (hi : A ⊓ B = ⊥) :
    A ≤ centralizer B := by
  intro x hx
  refine mem_centralizer_iff.mpr fun y hy => ?_
  have hd : Disjoint (B.subgroupOf N) (A.subgroupOf N) := by
    refine Subgroup.disjoint_def.mpr fun {x} h₁ h₂ => Subtype.ext ?_
    exact Subgroup.mem_bot.mp (hi ▸ (show (x : G) ∈ A ⊓ B from ⟨h₂, h₁⟩))
  have h := Subgroup.commute_of_normal_of_disjoint (B.subgroupOf N) (A.subgroupOf N)
    ((normal_subgroupOf_iff_le_normalizer hb).mpr hnb)
    ((normal_subgroupOf_iff_le_normalizer ha).mpr hna) hd
    ⟨y, hb hy⟩ ⟨x, ha hx⟩ hy hx
  exact congrArg (fun z : N => z.val) h.eq

/-- Choose an inclusion-minimal nontrivial normal subgroup K inside N.
Distinct conjugates are disjoint, and therefore centralize one another. -/
private theorem simple_factor (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥)
    (hmin : ∀ D : Subgroup G, D.Normal → D ≠ ⊥ → D ≤ N → N ≤ D) :
    ∃ K : Subgroup G, K ≤ N ∧ IsSimpleGroup K ∧
      (∀ a c : G, toConjAct a • K ≠ toConjAct c • K →
        toConjAct a • K ≤ centralizer (toConjAct c • K : Subgroup G)) ∧
      (Nat.card N).primeFactors ⊆ (Nat.card K).primeFactors := by
  classical
  let X : Set (Subgroup G) := {K | K ≤ N ∧ N ≤ normalizer K ∧ K ≠ ⊥}
  obtain ⟨K, ⟨hk, hnorm, hneK⟩, hminK⟩ := (Set.toFinite X).exists_minimalFor
    (fun H : Subgroup G => Nat.card H) X (show X.Nonempty from ⟨N, le_rfl, le_normalizer, hne⟩)
  have hsmall : ∀ D ∈ X, Nat.card K ≤ Nat.card D := by
    intro D hD
    rcases le_total (Nat.card K) (Nat.card D) with h|h
    · exact h
    · exact hminK hD h
  let L : G → Subgroup G := fun g => toConjAct g • K
  have hcard : ∀ g, Nat.card (L g) = Nat.card K := fun g =>
    (Nat.card_congr (equivSMul (toConjAct g) K).toEquiv).symm
  have hL : ∀ g, L g ≤ N := by
    intro g
    exact (pointwise_smul_le_pointwise_smul_iff.mpr hk).trans_eq
      (Subgroup.Normal.conjAct (inferInstance : N.Normal) (toConjAct g))
  have hM : ∀ g, N ≤ normalizer (L g) := by
    intro g x hx
    have he : toConjAct (g⁻¹ * x * g) • K = K := by
      apply conjAct_pointwise_smul_iff.mpr
      apply hnorm
      simpa only [inv_inv] using (inferInstance : N.Normal).conj_mem x hx g⁻¹
    rw [toConjAct_mul, toConjAct_mul, toConjAct_inv, mul_smul, mul_smul] at he
    apply conjAct_pointwise_smul_iff.mp
    exact (inv_smul_eq_iff.mp he)
  have hI : (∀ a c : G, toConjAct a • K ≠ toConjAct c • K →
       toConjAct a • K ≤ centralizer (toConjAct c • K : Subgroup G)) := by
    intro a c hac
    apply centralized N _ _ (hL a) (hL c) (hM a) (hM c)
    by_contra h
    have hm : N ≤ normalizer ((L a ⊓ L c : Subgroup G) : Set G) := by
      intro x hx
      apply conjAct_pointwise_smul_iff.mp
      rw [smul_inf, conjAct_pointwise_smul_eq_self (hM a hx),
        conjAct_pointwise_smul_eq_self (hM c hx)]
    have hs := hsmall (L a ⊓ L c) ⟨inf_le_left.trans (hL a), hm, h⟩
    exact hac ((Subgroup.eq_of_le_of_card_ge inf_le_left
      ((hcard a).le.trans hs)).symm.trans
      (Subgroup.eq_of_le_of_card_ge inf_le_right ((hcard c).le.trans hs)))
  have hgen : (⨆ g, L g) = N := by
    have hne' : (⨆ g, L g) ≠ ⊥ := by
      intro h
      apply hneK
      simpa [L] using iSup_eq_bot.mp h 1
    refine le_antisymm (iSup_le hL) (hmin _ ?_ hne' (iSup_le hL))
    apply normalizer_eq_top_iff.mp
    apply top_le_iff.mp
    intro g _
    apply normals_join
    intro i
    change toConjAct g • (toConjAct i • K) ≤ ⨆ z, L z
    rw [← mul_smul, ← toConjAct_mul]
    exact le_iSup L (g * i)
  refine ⟨K, hk, ?_, hI, ?_⟩
  · have : Nontrivial K := K.nontrivial_iff_ne_bot.mpr hneK
    constructor
    intro A hA
    by_cases hz : A = ⊥
    · exact Or.inl hz
    right
    let D := A.map K.subtype
    have hD : D ≤ K := map_subtype_le A
    have hN : N ≤ normalizer D := by
      rw [← hgen]
      apply iSup_le
      intro g
      by_cases he : L g = K
      · rw [he]
        intro x hx
        apply mem_normalizer_iff.mpr
        intro z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(⟨x, hx⟩ : K) * y * ⟨x, hx⟩⁻¹, hA.conj_mem _ hy _, rfl⟩
        · rintro ⟨y, hy, he⟩
          refine ⟨(⟨x, hx⟩ : K)⁻¹ * y * ⟨x, hx⟩, ?_, ?_⟩
          · change (⟨x, hx⟩ : K)⁻¹ * y * ⟨x, hx⟩ ∈ A
            simpa only [inv_inv] using hA.conj_mem y hy (⟨x, hx⟩ : K)⁻¹
          · change x⁻¹ * K.subtype y * x = z
            rw [he]
            group
      have hc : L g ≤ centralizer K := by
        simpa [L] using hI g 1 (by simpa [L] using he)
      exact hc.trans ((centralizer_le (show (D : Set G) ⊆ K from hD)).trans
        (centralizer_le_normalizer _))
    have he : Nat.card D = Nat.card A := Subgroup.card_map_of_injective K.subtype_injective
    have hd : D ≠ ⊥ := fun h => hz (Subgroup.card_eq_one.mp
      (he.symm.trans (Subgroup.card_eq_one.mpr h)))
    apply (Subgroup.card_eq_iff_eq_top A).mp
    exact le_antisymm (Nat.le_of_dvd Nat.card_pos A.card_subgroup_dvd_card)
      ((hsmall D ⟨hD.trans hk, hN, hd⟩).trans_eq he)
  · intro p hp
    obtain ⟨h₁, h₂, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨g, hg⟩ := prime_generated N L hL hM hgen h₁ h₂
    rw [hcard g] at hg
    exact Nat.mem_primeFactors.mpr ⟨h₁, hg, Nat.card_pos.ne'⟩

end Minimal

section CountingSupport

variable {b d : ℝ} {G : Type} [Group G] [Finite G]

omit [Finite G] in
private theorem pick_cover (K : Subgroup G)
    (h : (∃ F : Finset (Subgroup K), F.Nonempty ∧ (F.card : ℝ) ≤ d ∧
        (∀ T ∈ F, Group.IsSolvable T ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.card T → b < p)) ∧
        ∀ p ∈ ((Nat.card K).primeFactors.filter fun p : ℕ => b < p),
          ∃ T ∈ F, p ∈ (Nat.card T).primeFactors))
    (D : Finset ℕ) (hD : D ⊆ ((Nat.card K).primeFactors.filter fun p : ℕ => b < p)) :
    ∃ T : Subgroup K, Group.IsSolvable T ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.card T → b < p) ∧
      (D.card : ℝ) ≤ d * ((D ∩ (Nat.card T).primeFactors).card : ℝ) := by
  classical
  obtain ⟨F, hF, hsize, hgood, hcov⟩ := h
  let U : Subgroup K → Finset ℕ := fun T => D ∩ (Nat.card T).primeFactors
  obtain ⟨T, ht, hm⟩ := F.exists_max_image (fun T => (U T).card) hF
  refine ⟨T, (hgood T ht).1, (hgood T ht).2, ?_⟩
  have hsub : D ⊆ F.biUnion U := by
    intro p hp
    obtain ⟨A, ha, he⟩ := hcov p (hD hp)
    exact Finset.mem_biUnion.mpr ⟨A, ha, Finset.mem_inter.mpr ⟨hp, he⟩⟩
  have hc : D.card ≤ F.card * (U T).card := calc
    _ ≤ (F.biUnion U).card := Finset.card_le_card hsub
    _ ≤ ∑ J ∈ F, (U J).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ F, (U T).card := Finset.sum_le_sum hm
    _ = _ := by simp
  have hc' : (D.card : ℝ) ≤ (F.card : ℝ) * ((U T).card : ℝ) := by exact_mod_cast hc
  exact hc'.trans (mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg _))

private theorem quot_bounded (N : Subgroup G) [N.Normal] {n : ℕ}
    (hc : ∀ g : G, orderOf g ≤ n) : ∀ g : G ⧸ N, orderOf g ≤ n := by
  intro g
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N g
  exact (Nat.le_of_dvd (orderOf_pos x) (orderOf_map_dvd (QuotientGroup.mk' N) x)).trans (hc x)

omit [Finite G] in
private theorem subgroup_bounded (K : Subgroup G) {n : ℕ}
    (hc : ∀ g : G, orderOf g ≤ n) : ∀ g : K, orderOf g ≤ n := by
  intro x
  rw [← orderOf_injective K.subtype K.subtype_injective]
  exact hc _

/-- Preserve the chosen subgroup of the quotient and gain every prime on T. -/
private theorem carry (N K : Subgroup G) [N.Normal] (hk : K ≤ N)
    (hI : (∀ a c : G, toConjAct a • K ≠ toConjAct c • K →
      toConjAct a • K ≤ centralizer (toConjAct c • K : Subgroup G)))
    (hK : (∀ φ : MulAut K, (∀ p : ℕ, p.Prime → p ∣ orderOf φ → b < p) →
      ∀ T : Subgroup K, ∃ s : K,
        T.map φ.toMonoidHom = T.map (MulAut.conj s).toMonoidHom))
    (Y : Subgroup (G ⧸ N)) (hs : Group.IsSolvable Y)
    (hy : ∀ p : ℕ, p.Prime → p ∣ Nat.card Y → b < p)
    (T : Subgroup K) (ht : Group.IsSolvable T) (hl : ∀ p : ℕ, p.Prime → p ∣ Nat.card T → b < p) :
    ∃ W : Subgroup G, Group.IsSolvable W ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.card W → b < p) ∧
      Nat.card Y ∣ Nat.card W ∧ Nat.card T ∣ Nat.card W := by
  let f := QuotientGroup.mk' N
  have htop : Y ≤ (⊤ : Subgroup G).map f := by
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨x, Subgroup.mem_top x, rfl⟩
  obtain ⟨M, _, hm, _, hM⟩ := lift_large f ⊤ Y hs hy htop
  obtain ⟨P, hP, hp, hdiv, hnorm⟩ := orbit_join N K M hk hI hK hM T ht hl
  have hmap : Y ≤ (normalizer (P : Set G)).map f := by
    rw [← hm]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨z, hz, he⟩ := hnorm a ha
    refine ⟨z * a, he, ?_⟩
    have hz' : f z = 1 := MonoidHom.mem_ker.mp (by
      rw [show f.ker = N from QuotientGroup.ker_mk' N]
      exact hz)
    rw [map_mul, hz', one_mul]
  obtain ⟨L, hn, hL, hsl, hll⟩ := lift_large f _ Y hs hy hmap
  refine ⟨L ⊔ P, solvable_join _ _ hn hsl hP, join_large _ _ hn hll hp, ?_, ?_⟩
  · rw [← hL]
    exact (L.card_map_dvd f).trans (Subgroup.card_dvd_of_le le_sup_left)
  · exact hdiv.trans (Subgroup.card_dvd_of_le le_sup_right)

private theorem charge_step (N : Subgroup G) [N.Normal]
    (hd : 0 ≤ d) (Y : Subgroup (G ⧸ N))
    (hY : (((Nat.card (G ⧸ N)).primeFactors.filter fun p : ℕ => b < p).card : ℝ) ≤
        d * ((Nat.card Y).primeFactors.card : ℝ))
    (T W : Type) [Finite W] [Nonempty W]
    (hYW : Nat.card Y ∣ Nat.card W) (hTW : Nat.card T ∣ Nat.card W)
    (hT : ((((Nat.card N).primeFactors.filter fun p : ℕ => b < p) \
          ((Nat.card (G ⧸ N)).primeFactors.filter fun p : ℕ => b < p)).card : ℝ) ≤
      d * (((((Nat.card N).primeFactors.filter fun p : ℕ => b < p) \
          ((Nat.card (G ⧸ N)).primeFactors.filter fun p : ℕ => b < p))
           ∩ (Nat.card T).primeFactors).card : ℝ)) :
    (((Nat.card G).primeFactors.filter fun p : ℕ => b < p).card : ℝ) ≤
        d * ((Nat.card W).primeFactors.card : ℝ) := by
  let D := ((Nat.card N).primeFactors.filter fun p : ℕ => b < p) \
          ((Nat.card (G ⧸ N)).primeFactors.filter fun p : ℕ => b < p)
  let A := D ∩ (Nat.card T).primeFactors
  let B := (Nat.card Y).primeFactors
  have hsub : ((Nat.card G).primeFactors.filter fun p : ℕ => b < p) ⊆
      ((Nat.card (G ⧸ N)).primeFactors.filter fun p : ℕ => b < p) ∪ D := by
    intro p hp
    obtain ⟨hp, hbig⟩ := Finset.mem_filter.mp hp
    have he : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := N.index_mul_card
    rw [← he, Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hp
    by_cases hp' : p ∈ ((Nat.card (G ⧸ N)).primeFactors.filter fun p : ℕ => b < p)
    · exact Finset.mem_union_left _ hp'
    · have hnp : p ∉ (Nat.card (G ⧸ N)).primeFactors := fun h =>
        hp' (Finset.mem_filter.mpr ⟨h, hbig⟩)
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hp).resolve_left hnp, hbig⟩, hp'⟩)
  have hdis : Disjoint B A := by
    refine Finset.disjoint_left.mpr fun {p} hB hA => ?_
    obtain ⟨hp, hnot⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hA).1
    exact hnot (Finset.mem_filter.mpr
      ⟨Nat.primeFactors_mono Y.card_subgroup_dvd_card Nat.card_pos.ne' hB,
       (Finset.mem_filter.mp hp).2⟩)
  have hab : B ∪ A ⊆ (Nat.card W).primeFactors :=
    Finset.union_subset (Nat.primeFactors_mono hYW Nat.card_pos.ne')
      (Finset.inter_subset_right.trans (Nat.primeFactors_mono hTW Nat.card_pos.ne'))
  have hcard := Finset.card_le_card hab
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hw : (B.card : ℝ) + (A.card : ℝ) ≤ ((Nat.card W).primeFactors.card : ℝ) := by
    exact_mod_cast hcard
  have hcount : (((Nat.card G).primeFactors.filter fun p : ℕ => b < p).card : ℝ) ≤
      (((Nat.card (G ⧸ N)).primeFactors.filter fun p : ℕ => b < p).card : ℝ) + (D.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  apply (hcount.trans (add_le_add hY hT)).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hw hd

/-- The large-prime support of the group costs at most d times the support
of one solvable subgroup. Only a covering number enters the multiplier. -/
theorem support_transfer (n : ℕ) (hd : 0 ≤ d)
    (hS : ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∀ x : S, orderOf x ≤ n) →
      (∃ F : Finset (Subgroup S), F.Nonempty ∧ (F.card : ℝ) ≤ d ∧
        (∀ T ∈ F, Group.IsSolvable T ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.card T → b < p)) ∧
        ∀ p ∈ ((Nat.card S).primeFactors.filter fun p : ℕ => b < p),
          ∃ T ∈ F, p ∈ (Nat.card T).primeFactors) ∧
      (∀ φ : MulAut S, (∀ p : ℕ, p.Prime → p ∣ orderOf φ → b < p) →
        ∀ T : Subgroup S, ∃ s : S,
          T.map φ.toMonoidHom = T.map (MulAut.conj s).toMonoidHom))
    (G : Type) [Group G] [Finite G] (hc : ∀ x : G, orderOf x ≤ n) :
    ∃ U : Subgroup G, Group.IsSolvable U ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.card U → b < p) ∧
      (((Nat.card G).primeFactors.filter fun p : ℕ => b < p).card : ℝ) ≤
        d * ((Nat.card U).primeFactors.card : ℝ) := by
  classical
  suffices aux : ∀ m : ℕ, ∀ (H : Type) [Group H] [Finite H], Nat.card H = m →
      (∀ x : H, orderOf x ≤ n) → ∃ U : Subgroup H, Group.IsSolvable U ∧
        (∀ p : ℕ, p.Prime → p ∣ Nat.card U → b < p) ∧
        (((Nat.card H).primeFactors.filter fun p : ℕ => b < p).card : ℝ) ≤
          d * ((Nat.card U).primeFactors.card : ℝ) from
    aux _ G rfl hc
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H _ _ hm hcap
    rcases subsingleton_or_nontrivial H with hH | hH
    · refine ⟨⊥, inferInstance, ?_, ?_⟩
      · intro p hp h
        rw [Subgroup.card_bot] at h
        exact (hp.not_dvd_one h).elim
      · simp
    let X : Set (Subgroup H) := {N | N.Normal ∧ N ≠ ⊥}
    obtain ⟨N, ⟨hn, hne⟩, hmin⟩ := (Set.toFinite X).exists_minimal
      (show X.Nonempty from ⟨⊤, Subgroup.normal_top, top_ne_bot⟩)
    have hcard : Nat.card (H ⧸ N) * Nat.card N = Nat.card H := N.index_mul_card
    have hlt : Nat.card (H ⧸ N) < m := by
      rw [← hm, ← hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hne)
    obtain ⟨Y, hs, hy, hY⟩ := ih _ hlt (H ⧸ N) rfl (quot_bounded N hcap)
    obtain ⟨K, hk, hsimple, hI, hsub⟩ := simple_factor N hne
      (fun D hD hd => hmin (show D ∈ X from ⟨hD, hd⟩))
    obtain ⟨hcov, hclass⟩ := hS K hsimple (subgroup_bounded K hcap)
    have hD : ((Nat.card N).primeFactors.filter fun p : ℕ => b < p) \
          ((Nat.card (H ⧸ N)).primeFactors.filter fun p : ℕ => b < p) ⊆
          ((Nat.card K).primeFactors.filter fun p : ℕ => b < p) := by
      intro p hp
      obtain ⟨hp, hbig⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
      exact Finset.mem_filter.mpr ⟨hsub hp, hbig⟩
    obtain ⟨T, ht, hl, hT⟩ := pick_cover K hcov _ hD
    obtain ⟨W, hW, hw, hYW, hTW⟩ := carry N K hk hI hclass Y hs hy T ht hl
    exact ⟨W, hW, hw, charge_step N hd Y hY T W hYW hTW hT⟩

end CountingSupport

/-- Large-prime covers of simple groups. A single trivial subgroup
suffices when all the primes are below the cutoff. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 8 < n → ∀ b : ℝ, A * (Real.log n) ^ 2 ≤ b →
    ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∀ x : S, orderOf x ≤ n) →
      (∃ F : Finset (Subgroup S), F.Nonempty ∧ (F.card : ℝ) ≤ (A * Real.log n) ∧
        (∀ T ∈ F, Group.IsSolvable T ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.card T → b < p)) ∧
        ∀ p ∈ ((Nat.card S).primeFactors.filter fun p : ℕ => b < p),
          ∃ T ∈ F, p ∈ (Nat.card T).primeFactors)

/-- An automorphism of a simple group whose order has only large prime
divisors preserves conjugacy classes of subgroups. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 8 < n → ∀ b : ℝ, B * (Real.log n) ^ 2 ≤ b →
    ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∀ x : S, orderOf x ≤ n) →
      (∀ φ : MulAut S, (∀ p : ℕ, p.Prime → p ∣ orderOf φ → b < p) →
        ∀ T : Subgroup S, ∃ s : S,
          T.map φ.toMonoidHom = T.map (MulAut.conj s).toMonoidHom)

/-- A linear bound for solvable groups, as in Keller's theorem. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∃ g : G, ((Nat.card G).primeFactors.card : ℝ) ≤
      C * ((orderOf g).primeFactors.card : ℝ)

section Bounds

private theorem log_support (m n : ℕ) (hm : 0 < m) (hn : m ≤ n) :
    (m.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
  have hpow : 2 ^ m.primeFactors.card ≤ n := by
    calc
      _ = ∏ _ ∈ m.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p := Finset.prod_le_prod
        (fun _ _ => Nat.zero_le _) (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
      _ ≤ n := hn
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  exact (Nat.cast_le.mpr hlog).trans (by simpa [Real.logb] using Real.natLog_le_logb n 2)

private theorem below_cutoff (G : Type) {b : ℝ} (hb : 0 ≤ b) :
    ((Nat.card G).primeFactors.card : ℝ) ≤
      b + (((Nat.card G).primeFactors.filter fun p : ℕ => b < p).card : ℝ) := by
  have hsub : (Nat.card G).primeFactors ⊆
      Finset.Icc 1 ⌊b⌋₊ ∪ ((Nat.card G).primeFactors.filter fun p : ℕ => b < p) := by
    intro p hp
    by_cases h : b < (p : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1.pos, Nat.le_floor (le_of_not_gt h)⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hc' : ((Nat.card G).primeFactors.card : ℝ) ≤
      (⌊b⌋₊ : ℝ) + (((Nat.card G).primeFactors.filter fun p : ℕ => b < p).card : ℝ) :=
    by exact_mod_cast hc
  exact hc'.trans (add_le_add_left (Nat.floor_le hb) _)

theorem quadratic_support (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 8 < n → ∀ (G : Type) [Group G] [Finite G],
      (∀ g : G, orderOf g ≤ n) →
      ((Nat.card G).primeFactors.card : ℝ) ≤ C * (Real.log n) ^ 2 := by
  obtain ⟨A, ha, hA⟩ := h1
  obtain ⟨B, hb, hB⟩ := h2
  obtain ⟨C, hc, hC⟩ := h3
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(A + B) + A * C / Real.log 2, by positivity, ?_⟩
  intro n hn G _ _ hcap
  let b := (A + B) * (Real.log n) ^ 2
  have ha' : A * (Real.log n) ^ 2 ≤ b :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (sq_nonneg _)
  have hb' : B * (Real.log n) ^ 2 ≤ b :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (sq_nonneg _)
  have hd := mul_nonneg ha (Real.log_natCast_nonneg n)
  obtain ⟨U, hU, _, hg⟩ := support_transfer n hd
    (fun S _ _ hs h => ⟨hA n hn b ha' S hs h, hB n hn b hb' S hs h⟩) G hcap
  obtain ⟨x, hx⟩ := hC U hU
  have hx' := log_support _ n (orderOf_pos x) (subgroup_bounded U hcap x)
  have hv := hx.trans (mul_le_mul_of_nonneg_left hx' hc)
  have hw := hg.trans (mul_le_mul_of_nonneg_left hv hd)
  apply (below_cutoff G ((mul_nonneg ha (sq_nonneg _)).trans ha')).trans
  exact (add_le_add_right hw b).trans_eq (by unfold b; ring)

end Bounds

/-- For each t strictly between 1/2 and 1 the power bound holds uniformly. -/
theorem spectrum_bound (h1 : H1) (h2 : H2) (h3 : H3) {t : ℝ}
    (ht : 1/2 < t) (ht' : t < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [Group G] [Fintype G],
      ElementOrderSpectrumWithin G n → ((elementOrderSpectrum G).card : ℝ) ≤ (n : ℝ) ^ t := by
  obtain ⟨C, hC, hb⟩ := quadratic_support h1 h2 h3
  filter_upwards [uniform_count hC (by norm_num : (1 : ℝ) < 2)
      (show 1 - (2 : ℝ)⁻¹ < t by linarith) ht', eventually_gt_atTop 8] with n h hn
  intro G _ _ hc
  have hm : ∀ g : G, orderOf g ≤ n := fun g => (Finset.mem_Icc.mp (hc g)).2
  refine h _ _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1) ?_ (spectrum_supported G) ?_
  · simpa only [show (2 : ℝ) = ↑(2 : ℕ) by norm_num, Real.rpow_natCast] using hb n hn G hm
  · intro d hd
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hd
    exact hm g

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_275054.main := by
  intro h1 h2 h3 ε hε
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((spectrum_bound h1 h2 h3 (by norm_num : (1 : ℝ)/2 < 3/4) (by norm_num)).and
      (hlim.eventually_lt_const hε))
  refine ⟨N, ?_⟩
  intro n hn h8 G _ _ hc
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hb, hsmall⟩ := hN n hn
  have he : (n : ℝ) ^ (-(1/4 : ℝ)) = (n : ℝ) ^ (3/4 : ℝ) / n := by
    rw [show -(1/4 : ℝ) = 3/4 - 1 by norm_num, Real.rpow_sub hn₀, Real.rpow_one]
  rw [he] at hsmall
  exact (div_le_div_of_nonneg_right (hb G hc) hn₀.le).trans_lt hsmall

end OMA.R_mo_275054_R2
