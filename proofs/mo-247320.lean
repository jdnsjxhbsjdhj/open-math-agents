import OMAStatements.S_mo_247320

open OMA.S_mo_247320
open Polynomial

namespace OMA.P247320

section autom

variable {K : Type} [Field K] [IsAlgClosed K]

theorem card_roots (n : ℕ) (hn : (n : K) ≠ 0) (q : Kˣ → Prop) (hq : ∀ u : Kˣ, q u ↔ u ^ n = 1) :
    Nat.card {u : Kˣ // q u} = n := by
  have : NeZero (n : K) := ⟨hn⟩
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  rw [← HasEnoughRootsOfUnity.natCard_rootsOfUnity K n]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => (hq u).trans (mem_rootsOfUnity n u).symm)

theorem fix_iff (u : Kˣ) (n : ℕ) {a : K} (ha : a ≠ 0) : (u : K) ^ n * a = a ↔ u ^ n = 1 := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  constructor
  · intro h
    exact mul_right_cancel₀ ha (h.trans (one_mul a).symm)
  · intro h
    rw [h, one_mul]

theorem autom (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    (b = 0 → Nat.card {u : Kˣ // (u : K) ^ 4 * a = a ∧ (u : K) ^ 6 * b = b} = 4) ∧
    (a = 0 → Nat.card {u : Kˣ // (u : K) ^ 4 * a = a ∧ (u : K) ^ 6 * b = b} = 6) ∧
    (a ≠ 0 → b ≠ 0 → Nat.card {u : Kˣ // (u : K) ^ 4 * a = a ∧ (u : K) ^ 6 * b = b} = 2) := by
  refine ⟨fun hb => ?_, fun ha => ?_, fun ha hb => ?_⟩
  · have ha : a ≠ 0 := hab.resolve_right (fun h => h hb)
    refine card_roots 4 ?_ _ fun u => ?_
    · have : ((4 : ℕ) : K) = 2 * 2 := by push_cast; norm_num
      rw [this]; exact mul_ne_zero h2 h2
    · rw [fix_iff u 4 ha, hb, mul_zero]
      exact and_iff_left rfl
  · have hb : b ≠ 0 := hab.resolve_left (fun h => h ha)
    refine card_roots 6 ?_ _ fun u => ?_
    · have : ((6 : ℕ) : K) = 2 * 3 := by push_cast; norm_num
      rw [this]; exact mul_ne_zero h2 h3
    · rw [fix_iff u 6 hb, ha, mul_zero]
      exact and_iff_right rfl
  · refine card_roots 2 (by exact_mod_cast h2) _ fun u => ?_
    rw [fix_iff u 4 ha, fix_iff u 6 hb]
    constructor
    · rintro ⟨h4, h6⟩
      have : u ^ 6 = u ^ 4 * u ^ 2 := by rw [← pow_add]
      rw [h6, h4, one_mul] at this
      exact this.symm
    · intro h
      exact ⟨by rw [show 4 = 2 * 2 from rfl, pow_mul, h, one_pow], by rw [show 6 = 2 * 3 from rfl, pow_mul, h, one_pow]⟩

end autom

section degree

variable {K : Type} [Field K]

theorem form_weight {F : MvPolynomial (Fin 2) K} {k : ℕ} (hF : IsForm F k) {d : Fin 2 →₀ ℕ} (hd : d ∈ F.support) :
    4 * d 0 + 6 * d 1 = k := by
  have h := hF (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h
  omega

theorem val_eq (F : MvPolynomial (Fin 2) K) (a b : K) :
    val F a b = ∑ d ∈ F.support, F.coeff d * (a ^ d 0 * b ^ d 1) := by
  unfold val
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_two]
  rfl

theorem exp_ext {k : ℕ} {d e : Fin 2 →₀ ℕ} (hd : 4 * d 0 + 6 * d 1 = k) (he : 4 * e 0 + 6 * e 1 = k)
    (h : d 0 = e 0) : d = e := by
  ext i
  fin_cases i
  · exact h
  · show d 1 = e 1
    omega

theorem degree [IsAlgClosed K] (F : MvPolynomial (Fin 2) K) (k : ℕ) (hF0 : F ≠ 0) (hF : IsForm F k) :
    ∃ (c : K) (α β : ℕ) (S : Multiset K), c ≠ 0 ∧ 0 ∉ S ∧
      (∀ a b, val F a b = c * a ^ α * b ^ β * (S.map fun l => a ^ 3 - l * b ^ 2).prod) ∧
      (k : ℚ) / 24 = α / 6 + β / 4 + S.card / 2 := by
  classical
  have hne : F.support.Nonempty := MvPolynomial.support_nonempty.2 hF0
  obtain ⟨e₀, he₀, hmin₀⟩ := Finset.exists_min_image F.support (fun d => d 0) hne
  obtain ⟨e₁, he₁, hmin₁⟩ := Finset.exists_min_image F.support (fun d => d 1) hne
  set α := e₀ 0 with hα
  set β := e₁ 1 with hβ
  have w0 := form_weight hF he₀
  have w1 := form_weight hF he₁
  have m0 := hmin₀ e₁ he₁
  have m1 := hmin₁ e₀ he₀
  obtain ⟨n, hn1, hn0⟩ : ∃ n, e₀ 1 = β + 2 * n ∧ e₁ 0 = α + 3 * n := ⟨(e₀ 1 - β) / 2, by omega, by omega⟩
  have hd : ∀ d ∈ F.support, d 0 = α + 3 * ((d 0 - α) / 3) ∧ d 1 = β + 2 * (n - (d 0 - α) / 3) ∧
      (d 0 - α) / 3 ≤ n := by
    intro d hd
    have w := form_weight hF hd
    have a0 := hmin₀ d hd
    have a1 := hmin₁ d hd
    refine ⟨by omega, by omega, by omega⟩
  set G : K[X] := ∑ d ∈ F.support, C (F.coeff d) * X ^ ((d 0 - α) / 3) with hG
  have hGc : ∀ i, G.coeff i = ∑ d ∈ F.support, if i = (d 0 - α) / 3 then F.coeff d else 0 := by
    intro i
    rw [hG, finset_sum_coeff]
    exact Finset.sum_congr rfl fun d _ => coeff_C_mul_X_pow _ _ _
  have hG0 : G.coeff 0 ≠ 0 := by
    rw [hGc, Finset.sum_eq_single e₀]
    · rw [if_pos (by omega)]
      exact MvPolynomial.mem_support_iff.1 he₀
    · intro d hd1 hd2
      rw [if_neg]
      intro h
      have := hd d hd1
      exact hd2 (exp_ext (form_weight hF hd1) w0 (by omega))
    · exact fun h => absurd he₀ h
  have hGn' : G.coeff n = F.coeff e₁ := by
    rw [hGc, Finset.sum_eq_single e₁]
    · rw [if_pos (by omega)]
    · intro d hd1 hd2
      rw [if_neg]
      intro h
      have := hd d hd1
      exact hd2 (exp_ext (form_weight hF hd1) w1 (by omega))
    · exact fun h => absurd he₁ h
  have hGn : G.coeff n ≠ 0 := by
    rw [hGn']; exact MvPolynomial.mem_support_iff.1 he₁
  have hdeg : G.natDegree = n := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hGn)
    refine natDegree_sum_le_of_forall_le _ _ fun d hd1 => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (hd d hd1).2.2
  have hsp : G.Splits := IsAlgClosed.splits G
  have hcard : G.roots.card = n := by rw [← hsp.natDegree_eq_card_roots, hdeg]
  have hlead : G.leadingCoeff = F.coeff e₁ := by rw [leadingCoeff, hdeg, hGn']
  refine ⟨G.leadingCoeff, α, β, G.roots, ?_, ?_, ?_, ?_⟩
  · rw [leadingCoeff, hdeg]; exact hGn
  · intro h
    have := (mem_roots'.1 h).2
    rw [IsRoot, ← coeff_zero_eq_eval_zero] at this
    exact hG0 this
  · intro a b
    rw [val_eq]
    by_cases hb : b = 0
    · subst hb
      have hprod : (G.roots.map fun l => a ^ 3 - l * 0 ^ 2).prod = a ^ (3 * n) := by
        have : (fun l : K => a ^ 3 - l * 0 ^ 2) = fun _ => a ^ 3 := by
          funext l; ring
        rw [this, Multiset.map_const', Multiset.prod_replicate, hcard, ← pow_mul]
      rw [hprod, hlead, Finset.sum_eq_single e₁]
      · rw [hn0, ← hβ, pow_add]; ring
      · intro d hd1 hd2
        have h1 : d 1 ≠ 0 := by
          intro h
          have := hd d hd1
          exact hd2 (exp_ext (form_weight hF hd1) w1 (by omega))
        rw [zero_pow h1, mul_zero, mul_zero]
      · exact fun h => absurd he₁ h
    · have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      have e1 : (G.roots.map fun l => a ^ 3 - l * b ^ 2).prod =
          (b ^ 2) ^ n * (G.roots.map fun l => a ^ 3 / b ^ 2 - l).prod := by
        have : (fun l : K => a ^ 3 - l * b ^ 2) = fun l => b ^ 2 * (a ^ 3 / b ^ 2 - l) := by
          funext l; field_simp
        rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
      have e2 : G.eval (a ^ 3 / b ^ 2) = G.leadingCoeff * (G.roots.map fun l => a ^ 3 / b ^ 2 - l).prod :=
        hsp.eval_eq_prod_roots _
      have e3 : G.eval (a ^ 3 / b ^ 2) = ∑ d ∈ F.support, F.coeff d * (a ^ 3 / b ^ 2) ^ ((d 0 - α) / 3) := by
        rw [hG, eval_finset_sum]
        exact Finset.sum_congr rfl fun d _ => by rw [eval_mul, eval_C, eval_pow, eval_X]
      have e4 : G.leadingCoeff * a ^ α * b ^ β * (G.roots.map fun l => a ^ 3 - l * b ^ 2).prod =
          a ^ α * b ^ β * (b ^ 2) ^ n * G.eval (a ^ 3 / b ^ 2) := by
        rw [e1, e2]; ring
      rw [e4, e3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd1 => ?_
      obtain ⟨h0, h1, h2⟩ := hd d hd1
      set t := (d 0 - α) / 3
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h2
      have hr' : n - t = r := by omega
      rw [h0, h1, hr', hr, div_pow, pow_add a, pow_add b, pow_add (b ^ 2), pow_mul a, pow_mul b]
      have hbt : (b ^ 2) ^ t ≠ 0 := pow_ne_zero _ hb2
      field_simp
  · rw [hcard]
    have : (k : ℚ) = 4 * α + 6 * (β + 2 * n) := by
      rw [← w0, hn1]; push_cast; ring
    rw [this]; ring

theorem strategy [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (F : MvPolynomial (Fin 2) K) (k : ℕ)
    (hF : IsForm F k) (hk : 0 < k) (hc : val F (-3) 2 ≠ 0) : ∃ a b, Smooth a b ∧ val F a b = 0 := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hc (by unfold val; rw [map_zero])
  obtain ⟨c, α, β, S, -, hS, hv, hd⟩ := degree F k hF0 hF
  by_cases hα : α = 0
  · by_cases hβ : β = 0
    · by_cases hS0 : S = 0
      · rw [hα, hβ, hS0] at hd
        simp only [Nat.cast_zero, zero_div, add_zero, Multiset.card_zero] at hd
        have : (k : ℚ) = 0 := by linarith
        exact absurd (Nat.cast_eq_zero.1 this) hk.ne'
      · obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero hS0
        obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq l (n := 3) (by norm_num)
        refine ⟨a, 1, ?_, ?_⟩
        · intro h
          apply hc
          rw [hv, Multiset.prod_eq_zero, mul_zero]
          refine Multiset.mem_map.2 ⟨l, hl, ?_⟩
          rw [ha] at h
          linear_combination -h
        · rw [hv, Multiset.prod_eq_zero, mul_zero]
          exact Multiset.mem_map.2 ⟨l, hl, by rw [ha]; ring⟩
    · refine ⟨1, 0, ?_, by rw [hv, zero_pow hβ]; ring⟩
      intro h
      have : (2 : K) * 2 = 0 := by linear_combination h
      exact mul_ne_zero h2 h2 this
  · refine ⟨0, 1, ?_, by rw [hv, zero_pow hα]; ring⟩
    intro h
    have : (3 : K) ^ 3 = 0 := by linear_combination h
    exact pow_ne_zero 3 h3 this

end degree

section hasse

/-- The cubic polynomial of the curve. -/
noncomputable def cub {A : Type} [CommRing A] (a b : A) : A[X] := X ^ 3 + C a * X + C b

theorem cub_eval {A : Type} [CommRing A] (a b x : A) : (cub a b).eval x = x ^ 3 + a * x + b := by
  unfold cub
  rw [eval_add, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_C]

theorem cub_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a b : A) :
    (cub a b).map φ = cub (φ a) (φ b) := by
  unfold cub
  rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, map_C]

theorem cub_natDegree {A : Type} [CommRing A] (a b : A) : (cub a b).natDegree ≤ 3 := by
  unfold cub
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_X_pow_le 3) ?_) ?_
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))
  · rw [natDegree_C]; norm_num

variable {K : Type} [Field K]

/-- The generic coefficient. -/
noncomputable def gen (K : Type) [Field K] (m n : ℕ) : MvPolynomial (Fin 2) K :=
  ((cub (MvPolynomial.X 0) (MvPolynomial.X 1) : (MvPolynomial (Fin 2) K)[X]) ^ m).coeff n

theorem gen_val (m n : ℕ) (a b : K) : val (gen K m n) a b = ((cub a b) ^ m).coeff n := by
  unfold val gen
  rw [← coeff_map, Polynomial.map_pow, cub_map, MvPolynomial.eval_X, MvPolynomial.eval_X]
  rfl

theorem gen_zero (m n : ℕ) (h : 3 * m < n) : gen K m n = 0 := by
  unfold gen
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_pow_le_of_le m (cub_natDegree _ _)) ?_)
  omega

theorem gen_succ (m n : ℕ) : gen K (m + 1) n = (if 3 ≤ n then gen K m (n - 3) else 0) +
    (if 1 ≤ n then MvPolynomial.X 0 * gen K m (n - 1) else 0) + MvPolynomial.X 1 * gen K m n := by
  unfold gen
  rw [pow_succ]
  set g := (cub (MvPolynomial.X 0) (MvPolynomial.X 1) : (MvPolynomial (Fin 2) K)[X]) ^ m
  unfold cub
  rw [mul_add, mul_add, coeff_add, coeff_add, coeff_mul_X_pow', ← mul_assoc, coeff_mul_C]
  have : (g * C (MvPolynomial.X 0) * X).coeff n = if 1 ≤ n then MvPolynomial.X 0 * g.coeff (n - 1) else 0 := by
    have h := coeff_mul_X_pow' (g * C (MvPolynomial.X 0)) 1 n
    rw [pow_one] at h
    rw [h, coeff_mul_C, mul_comm]
  rw [this, mul_comm (g.coeff n)]

theorem gen_form (m : ℕ) : ∀ n w, w + 2 * n = 6 * m → IsForm (gen K m n) w := by
  induction m with
  | zero =>
    intro n w h
    have hn : n = 0 := by omega
    have hw : w = 0 := by omega
    subst hn; subst hw
    unfold gen IsForm
    rw [pow_zero, coeff_one_zero]
    exact MvPolynomial.isWeightedHomogeneous_one K _
  | succ m ih =>
    intro n w h
    rw [gen_succ]
    have hX0 : MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) 4 :=
      MvPolynomial.isWeightedHomogeneous_X K _ 0
    have hX1 : MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) 6 :=
      MvPolynomial.isWeightedHomogeneous_X K _ 1
    have hz : IsForm (0 : MvPolynomial (Fin 2) K) w := MvPolynomial.isWeightedHomogeneous_zero K _ w
    refine MvPolynomial.IsWeightedHomogeneous.add (MvPolynomial.IsWeightedHomogeneous.add ?_ ?_) ?_
    · split_ifs with h3
      · exact ih _ _ (by omega)
      · exact hz
    · split_ifs with h1
      · by_cases hw : 4 ≤ w
        · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hw
          exact hX0.mul (ih (n - 1) v (by omega))
        · rw [gen_zero m (n - 1) (by omega), mul_zero]
          exact hz
      · exact hz
    · by_cases hw : 6 ≤ w
      · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hw
        exact hX1.mul (ih n v (by omega))
      · rw [gen_zero m n (by omega), mul_zero]
        exact hz

end hasse

section sums

variable {E : Type} [Field E] [Fintype E]

theorem sum_pow (i : ℕ) (hi : i < 2 * (Fintype.card E - 1)) :
    ∑ x : E, x ^ i = if i = Fintype.card E - 1 then -1 else 0 := by
  classical
  by_cases h : i < Fintype.card E - 1
  · rw [if_neg h.ne, FiniteField.sum_pow_lt_card_sub_one E i h]
  · have hi0 : i ≠ 0 := by omega
    let φ : Eˣ ↪ E := ⟨fun x ↦ x, Units.val_injective⟩
    have hφ : Finset.univ.map φ = Finset.univ \ {0} := by
      ext x
      simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, φ] using! isUnit_iff_ne_zero
    have h1 : ∑ x : E, x ^ i = ∑ x : Eˣ, (x ^ i : E) := by
      calc ∑ x : E, x ^ i = ∑ x ∈ Finset.univ \ {(0 : E)}, x ^ i := by
            rw [← Finset.sum_sdiff ({0} : Finset E).subset_univ, Finset.sum_singleton, zero_pow hi0, add_zero]
        _ = ∑ x : Eˣ, (x ^ i : E) := by simp [φ, ← hφ, Finset.univ.sum_map φ]
    rw [h1, FiniteField.sum_pow_units E i]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨c, hc⟩
      have hc1 : c = 1 := by
        have hpos : 0 < Fintype.card E - 1 := by omega
        have h2 : c < 2 := by
          by_contra hcon
          have := Nat.mul_le_mul_left (Fintype.card E - 1) (not_lt.1 hcon)
          omega
        have h3 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hi0 hc
        omega
      rw [hc, hc1, mul_one]
    · intro h; rw [h]

theorem sum_eval (g : E[X]) (hg : g.natDegree < 2 * (Fintype.card E - 1)) :
    ∑ x : E, g.eval x = - g.coeff (Fintype.card E - 1) := by
  simp_rw [eval_eq_sum_range' hg]
  rw [Finset.sum_comm]
  have : ∀ i ∈ Finset.range (2 * (Fintype.card E - 1)), ∑ x : E, g.coeff i * x ^ i =
      if i = Fintype.card E - 1 then - g.coeff (Fintype.card E - 1) else 0 := by
    intro i hi
    rw [← Finset.mul_sum, sum_pow i (Finset.mem_range.1 hi)]
    split_ifs with h
    · rw [h, mul_neg_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq', if_pos]
  rw [Finset.mem_range]
  have := Fintype.one_lt_card (α := E)
  omega

theorem cub_sum (a b : E) : ∑ x : E, (x ^ 3 + a * x + b) ^ ((Fintype.card E - 1) / 2) =
    - ((cub a b) ^ ((Fintype.card E - 1) / 2)).coeff (Fintype.card E - 1) := by
  rw [← sum_eval]
  · exact Finset.sum_congr rfl fun x _ => by rw [eval_pow, cub_eval]
  · refine lt_of_le_of_lt (natDegree_pow_le_of_le _ (cub_natDegree a b)) ?_
    have := Fintype.one_lt_card (α := E)
    omega

/-- The number of affine points modulo the characteristic. -/
theorem count (hE : ringChar E ≠ 2) (a b : E) :
    (Nat.card {q : E × E // q.2 ^ 2 = q.1 ^ 3 + a * q.1 + b} : E) =
      - ((cub a b) ^ ((Fintype.card E - 1) / 2)).coeff (Fintype.card E - 1) := by
  classical
  have h1 : Nat.card {q : E × E // q.2 ^ 2 = q.1 ^ 3 + a * q.1 + b} =
      ∑ x : E, Nat.card {y : E // y ^ 2 = x ^ 3 + a * x + b} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y : E => y ^ 2 = x ^ 3 + a * x + b)
  have h2 : ∀ c : E, (Nat.card {y : E // y ^ 2 = c} : E) = c ^ (Fintype.card E / 2) + 1 := by
    intro c
    have h := quadraticChar_card_sqrts hE c
    have h' : Nat.card {y : E // y ^ 2 = c} = ({x : E | x ^ 2 = c} : Set E).toFinset.card := by
      rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      rfl
    rw [← quadraticChar_eq_pow_of_char_ne_two' hE c, h']
    have h'' := congrArg (Int.cast : ℤ → E) h
    push_cast at h''
    exact h''
  have hodd : Fintype.card E / 2 = (Fintype.card E - 1) / 2 := by
    have := FiniteField.odd_card_of_char_ne_two hE
    omega
  rw [h1, Nat.cast_sum, Finset.sum_congr rfl fun x _ => h2 _, Finset.sum_add_distrib, hodd, cub_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, FiniteField.cast_card_eq_zero, zero_mul, add_zero]

end sums

section frob

theorem coeff_frob {E : Type} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] (hp : 5 ≤ p) (f : E[X])
    (hf : f.natDegree ≤ 3) (h : (f ^ ((p - 1) / 2)).coeff (p - 1) = 0) (r : ℕ) :
    (f ^ ((p ^ (r + 1) - 1) / 2)).coeff (p ^ (r + 1) - 1) = 0 := by
  have hpr : p.Prime := Fact.out
  have hodd : Odd p := hpr.odd_of_ne_two (by omega)
  cases r with
  | zero => rw [zero_add, pow_one]; exact h
  | succ r =>
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨M, hM⟩ : Odd (p ^ (r + 1)) := Odd.pow ⟨m, hm⟩
    have e1 : p ^ (r + 1 + 1) = p * p ^ (r + 1) := pow_succ' p (r + 1)
    have e2 : (p ^ (r + 1 + 1) - 1) / 2 = (p - 1) / 2 + M * p := by
      have h1 : (p - 1) / 2 = m := by omega
      have h2 : p ^ (r + 1 + 1) = 2 * (m + M * p) + 1 := by
        rw [e1, hM]
        calc p * (2 * M + 1) = 2 * (M * p) + p := by ring
          _ = 2 * (m + M * p) + 1 := by omega
      rw [h1, h2]; omega
    rw [e2, pow_add, pow_mul, ← map_frobenius_expand p, coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [coeff_map, coeff_expand hpr.pos]
    by_cases hd : p ∣ ij.2
    · obtain ⟨j, hj⟩ := hd
      by_cases hi : ij.1 = p - 1
      · rw [hi, h, zero_mul]
      · have : (f ^ ((p - 1) / 2)).coeff ij.1 = 0 := by
          refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_pow_le_of_le _ hf) ?_)
          have h3 : ij.1 + 1 + p * j = p * p ^ (r + 1) := by
            have : 0 < p * p ^ (r + 1) := Nat.mul_pos hpr.pos (pow_pos hpr.pos _)
            rw [← hj]; omega
          have h4 : p ∣ ij.1 + 1 := (Nat.dvd_add_left (dvd_mul_right p j)).1 (h3 ▸ dvd_mul_right p _)
          obtain ⟨c, hc⟩ := h4
          have h5 : 2 ≤ c := by
            by_contra hcon
            have : c = 0 ∨ c = 1 := by omega
            rcases this with rfl | rfl
            · omega
            · omega
          have h6 := Nat.mul_le_mul_left p h5
          omega
        rw [this, zero_mul]
    · rw [if_neg hd, map_zero, mul_zero]

end frob

section torsion

theorem curve_disc {K : Type} [Field K] (a b : K) : (curve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem curve_map {K L : Type} [Field K] [Field L] (φ : K →+* L) (a b : K) :
    (curve a b).map φ = curve (φ a) (φ b) := by
  ext <;> simp [curve]

theorem no_torsion_finite {E : Type} [Field E] [Fintype E] [DecidableEq E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (hp : 5 ≤ p) (a b : E) (hs : Smooth a b) (h : ((cub a b) ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (W : WeierstrassCurve E) (hW : W = curve a b) (P : W.toAffine.Point) (hP : p • P = 0) : P = 0 := by
  subst hW
  have hpr : p.Prime := Fact.out
  have hchar : ringChar E = p := ringChar.eq E p ▸ rfl
  have hE : ringChar E ≠ 2 := by rw [hchar]; omega
  have h2 : (2 : E) ≠ 0 := Ring.two_ne_zero hE
  have hΔ : (curve a b).Δ ≠ 0 := by
    rw [curve_disc]
    refine mul_ne_zero ?_ hs
    have : (-16 : E) = -(2 ^ 4) := by norm_num
    rw [this]; exact neg_ne_zero.2 (pow_ne_zero 4 h2)
  set N := Nat.card {q : E × E // q.2 ^ 2 = q.1 ^ 3 + a * q.1 + b} with hN
  have hcard : Nat.card (curve a b).toAffine.Point = N + 1 := by
    rw [Nat.card_congr (WeierstrassCurve.Affine.nonsingularPointEquiv (curve a b).toAffine)]
    have e : Nat.card {xy : E × E // (curve a b).toAffine.Nonsingular xy.1 xy.2} = N := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, WeierstrassCurve.Affine.equation_iff]
      simp [curve]
    rw [← e]
    exact Finite.card_option
  have hNp : p ∣ N := by
    rw [← CharP.cast_eq_zero_iff E p, hN, count hE a b, neg_eq_zero]
    obtain ⟨n, -, hn⟩ := FiniteField.card E p
    obtain ⟨r, hr⟩ : ∃ r, (n : ℕ) = r + 1 := ⟨n - 1, by have := n.pos; omega⟩
    rw [hn, hr]
    exact coeff_frob p hp _ (cub_natDegree a b) h r
  have h1 : (N + 1) • P = 0 := by
    have : Finite (curve a b).toAffine.Point := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
    rw [← hcard]
    exact card_nsmul_eq_zero'
  obtain ⟨c, hc⟩ := hNp
  rw [add_nsmul, one_nsmul, hc, mul_comm, mul_nsmul', hP, nsmul_zero, zero_add] at h1
  exact h1

theorem no_torsion (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    [IsAlgClosure (ZMod p) K] (a b : K) (hs : Smooth a b) (h : ((cub a b) ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    (P : (curve a b).toAffine.Point) (hP : p • P = 0) : P = 0 := by
  classical
  rcases P with _ | ⟨x, y, hxy⟩
  · rfl
  exfalso
  have : Algebra.IsAlgebraic (ZMod p) K := IsAlgClosure.isAlgebraic
  set T : Set K := {a, b, x, y} with hT
  let E : IntermediateField (ZMod p) K := IntermediateField.adjoin (ZMod p) T
  have : Finite T := (Set.toFinite _).to_subtype
  have : FiniteDimensional (ZMod p) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : Finite E := Module.finite_of_finite (ZMod p)
  letI : Fintype E := Fintype.ofFinite E
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  have hmem : ∀ z ∈ T, z ∈ E := fun z hz => IntermediateField.subset_adjoin (ZMod p) T hz
  let a' : E := ⟨a, hmem a (by simp [hT])⟩
  let b' : E := ⟨b, hmem b (by simp [hT])⟩
  let x' : E := ⟨x, hmem x (by simp [hT])⟩
  let y' : E := ⟨y, hmem y (by simp [hT])⟩
  let φ : E →ₐ[E] K := Algebra.ofId E K
  have hφ : ∀ z : E, φ z = (z : K) := fun z => rfl
  have hinj : Function.Injective (algebraMap E K) := (algebraMap E K).injective
  have hs' : Smooth a' b' := by
    intro h0
    apply hs
    have := congrArg (algebraMap E K) h0
    rw [map_zero, map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat] at this
    exact this
  have h' : ((cub a' b') ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
    apply hinj
    rw [← coeff_map, Polynomial.map_pow, cub_map, map_zero]
    exact h
  have hWK : (curve a' b').baseChange K = curve a b := curve_map (algebraMap E K) a' b'
  have hWE : (curve a' b').baseChange E = curve a' b' := curve_map (algebraMap E E) a' b'
  have key : ∀ (W : WeierstrassCurve K) (hW : (curve a' b').baseChange K = W) (hns : W.toAffine.Nonsingular x y),
      p • (WeierstrassCurve.Affine.Point.some x y hns) = 0 → False := by
    intro W hW hns hz
    subst hW
    have hns' : ((curve a' b').baseChange E).toAffine.Nonsingular x' y' :=
      (WeierstrassCurve.Affine.baseChange_nonsingular (curve a' b') (f := φ) φ.injective x' y').1 hns
    have hmap : WeierstrassCurve.Affine.Point.map (W' := curve a' b') φ
        (WeierstrassCurve.Affine.Point.some x' y' hns') = WeierstrassCurve.Affine.Point.some x y hns :=
      WeierstrassCurve.Affine.Point.map_some φ hns'
    have hz' : p • (WeierstrassCurve.Affine.Point.some x' y' hns') = 0 := by
      apply WeierstrassCurve.Affine.Point.map_injective (W' := curve a' b') φ
      rw [map_nsmul, hmap, hz, _root_.map_zero]
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns' (no_torsion_finite p hp a' b' hs' h' _ hWE _ hz')
  exact key _ hWK hxy hP

theorem cusp (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ((cub (-3 : ZMod p) 2) ^ ((p - 1) / 2)).coeff (p - 1) ≠ 0 := by
  have hpr : p.Prime := Fact.out
  have hodd : Odd p := hpr.odd_of_ne_two (by omega)
  have hc : Fintype.card (ZMod p) = p := ZMod.card p
  have h1 := cub_sum (-3 : ZMod p) 2
  rw [hc] at h1
  set m := (p - 1) / 2 with hm
  have hm2 : p - 1 = 2 * m := by obtain ⟨t, ht⟩ := hodd; omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).1 this)
    omega
  have h4 : ∀ x : ZMod p, (x ^ 3 + -3 * x + 2) ^ m = (x + 2) ^ m - if x = 1 then 3 ^ m else 0 := by
    intro x
    have : x ^ 3 + -3 * x + 2 = (x - 1) ^ 2 * (x + 2) := by ring
    rw [this, mul_pow, ← pow_mul, ← hm2]
    split_ifs with hx
    · rw [hx, sub_self, zero_pow (by omega), zero_mul]
      norm_num
    · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 hx), one_mul, sub_zero]
  have h5 : ∑ x : ZMod p, (x + 2) ^ m = 0 := by
    refine (Equiv.sum_comp (Equiv.addRight (2 : ZMod p)) (fun x => x ^ m)).trans ?_
    exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) m (by rw [hc]; omega)
  rw [Finset.sum_congr rfl fun x _ => h4 x, Finset.sum_sub_distrib, h5, Finset.sum_ite_eq' Finset.univ (1 : ZMod p),
    if_pos (Finset.mem_univ _), zero_sub, neg_inj] at h1
  rw [← h1]
  exact pow_ne_zero m h3

end torsion

theorem cond (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    [IsAlgClosure (ZMod p) K] : ∃ F : MvPolynomial (Fin 2) K, IsForm F (p - 1) ∧ val F (-3) 2 ≠ 0 ∧
      ∀ a b, Smooth a b → val F a b = 0 → ∀ P : (curve a b).toAffine.Point, p • P = 0 → P = 0 := by
  have hpr : p.Prime := Fact.out
  obtain ⟨t, ht⟩ : Odd p := hpr.odd_of_ne_two (by omega)
  refine ⟨gen K ((p - 1) / 2) (p - 1), gen_form _ _ _ (by omega), ?_, fun a b hs h P hP => ?_⟩
  · rw [gen_val]
    intro h
    apply cusp p hp
    apply (algebraMap (ZMod p) K).injective
    rw [← coeff_map, Polynomial.map_pow, cub_map, map_zero, map_neg, map_ofNat, map_ofNat]
    exact h
  · rw [gen_val] at h
    exact no_torsion p hp K a b hs h P hP

theorem result (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod p) K]
    [IsAlgClosure (ZMod p) K] :
    ∃ a b : K, Smooth a b ∧ ∀ P : (curve a b).toAffine.Point, p • P = 0 → P = 0 := by
  obtain ⟨F, hF, hc, ht⟩ := cond p hp K
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed (ZMod p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hn : ∀ n : ℕ, 0 < n → n < p → (n : K) ≠ 0 := fun n h0 h1 h => by
    have := Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff K p n).1 h)
    omega
  obtain ⟨a, b, hs, hv⟩ := strategy (by exact_mod_cast hn 2 (by norm_num) (by omega))
    (by exact_mod_cast hn 3 (by norm_num) (by omega)) F (p - 1) hF (by omega) hc
  exact ⟨a, b, hs, ht a b hs hv⟩

end OMA.P247320

open OMA.P247320 in
theorem OMA.solution : type_of% @OMA.S_mo_247320.main :=
  ⟨fun _ _ _ h2 h3 => ⟨autom h2 h3, degree, strategy h2 h3⟩, fun p _ hp K _ _ _ _ => ⟨cond p hp K, result p hp K⟩⟩
