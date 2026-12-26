import OMAStatements.S_mo_364311

open OMA.S_mo_364311
open Filter

namespace OMA.P_mo_364311

lemma exists_subgroup_of_dvd (G : Type) [Group G] [Finite G] (hc : ∀ a b : G, a * b = b * a) :
    ∀ d, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d
      · exfalso
        rw [zero_dvd_iff] at hd
        exact (Nat.card_pos (α := G)).ne' hd
      · exact ⟨⊥, Subgroup.card_bot⟩
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
      obtain ⟨k, m, hm, hdm⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (show d ≠ 0 by omega) p hp.ne_one
      haveI := Fact.mk hp
      have hk : k ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hdm
        exact hm (hdm ▸ hpd)
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hdm
        omega
      have hmd : m < d := by
        have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk p)
        rw [hdm]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) (by omega)
      obtain ⟨K, hK⟩ := ih m hmd (dvd_trans (Dvd.intro_left _ hdm.symm) hd)
      obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime p (dvd_trans (Dvd.intro _ hdm.symm) hd)
      let φ : P × K →* G :=
        { toFun := fun x => (x.1 : G) * (x.2 : G)
          map_one' := by simp
          map_mul' := by
            rintro ⟨a, b⟩ ⟨c, e⟩
            show (a : G) * c * (b * e) = a * b * (c * e)
            simp only [mul_assoc]
            congr 1
            rw [← mul_assoc, hc (c : G) b, mul_assoc] }
      have hcop : Nat.Coprime (p ^ k) m :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
      have hinj : Function.Injective φ := by
        rw [injective_iff_map_eq_one]
        rintro ⟨x, y⟩ hxy
        have hxy' : (x : G) * (y : G) = 1 := hxy
        have hx : (x : G) = (y : G)⁻¹ := eq_inv_of_mul_eq_one_left hxy'
        have h1 : orderOf (x : G) ∣ p ^ k := hP ▸ Subgroup.orderOf_dvd_natCard P x.2
        have h2 : orderOf (x : G) ∣ m := by
          have hxK : (x : G) ∈ K := by rw [hx]; exact K.inv_mem y.2
          exact hK ▸ Subgroup.orderOf_dvd_natCard K hxK
        have h3 : orderOf (x : G) = 1 := by
          have h4 := Nat.dvd_gcd h1 h2
          rw [hcop.gcd_eq_one] at h4
          exact Nat.dvd_one.1 h4
        have hx1 : (x : G) = 1 := orderOf_eq_one_iff.1 h3
        have hy1 : (y : G) = 1 := by
          rw [hx1, one_mul] at hxy'
          exact hxy'
        exact Prod.ext (Subtype.ext hx1) (Subtype.ext hy1)
      refine ⟨φ.range, ?_⟩
      rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_prod, hP, hK, hdm]

lemma sigma_le (G : Type) [Group G] [Finite G] : sigma G ≤ ∑ d ∈ (Nat.card G).divisors, d := by
  classical
  unfold sigma
  apply Finset.sum_le_sum_of_subset
  apply Finset.filter_subset

lemma sigma_comm (G : Type) [Group G] [Finite G] (hc : ∀ a b : G, a * b = b * a) :
    sigma G = ∑ d ∈ (Nat.card G).divisors, d := by
  classical
  unfold sigma
  congr 1
  apply Finset.filter_true_of_mem
  intro d hd
  exact exists_subgroup_of_dvd G hc d (Nat.dvd_of_mem_divisors hd)

lemma part2 (C : ℝ) :
    (∃ N : ℕ, ∀ (G : Type) [Group G] [Finite G], N ≤ Nat.card G →
        (sigma G : ℝ) < C * (Nat.card G : ℝ) * Real.log (Real.log (Nat.card G : ℝ))) ↔
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ((∑ d ∈ n.divisors, d : ℕ) : ℝ) < C * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨max N 1, fun n hn => ?_⟩
    have : NeZero n := ⟨by omega⟩
    have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have h := hN (Multiplicative (ZMod n)) (by rw [hcard]; omega)
    rw [sigma_comm _ (fun a b => mul_comm a b), hcard] at h
    exact h
  · rintro ⟨N, hN⟩
    refine ⟨N, fun G _ _ hG => ?_⟩
    have h := hN _ hG
    have h2 : (sigma G : ℝ) ≤ ((∑ d ∈ (Nat.card G).divisors, d : ℕ) : ℝ) := by
      exact_mod_cast sigma_le G
    linarith

abbrev M2 := Multiplicative (ZMod 2)

noncomputable def psi {n : ℕ} (T : Finset (Fin n)) : (↥T → M2) →* (Fin n → M2) where
  toFun f i := if h : i ∈ T then f ⟨i, h⟩ else 1
  map_one' := by
    funext i
    simp
  map_mul' f g := by
    funext i
    by_cases h : i ∈ T <;> simp [h]

lemma psi_apply {n : ℕ} (T : Finset (Fin n)) (f : ↥T → M2) (i : Fin n) :
    psi T f i = if h : i ∈ T then f ⟨i, h⟩ else 1 := rfl

lemma psi_inj {n : ℕ} (T : Finset (Fin n)) : Function.Injective (psi T) := by
  intro f g hfg
  funext x
  have h := congrFun hfg x.1
  rw [psi_apply, psi_apply, dif_pos x.2, dif_pos x.2] at h
  exact h

lemma card_range_psi {n : ℕ} (T : Finset (Fin n)) : Nat.card (psi T).range = 2 ^ T.card := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (psi_inj T)).toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

lemma mem_iff {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    i ∈ T ↔ ∃ v ∈ (psi T).range, v i ≠ 1 := by
  constructor
  · intro hi
    refine ⟨psi T (fun _ => Multiplicative.ofAdd 1), ⟨_, rfl⟩, ?_⟩
    rw [psi_apply, dif_pos hi]
    decide
  · rintro ⟨v, ⟨f, rfl⟩, hv⟩
    by_contra hi
    apply hv
    rw [psi_apply, dif_neg hi]

lemma range_inj {n : ℕ} : Function.Injective (fun T : Finset (Fin n) => (psi T).range) := by
  intro T T' h
  simp only at h
  ext i
  rw [mem_iff T i, mem_iff T' i, h]

lemma sigmaTilde_ge (n : ℕ) : 3 ^ n ≤ sigmaTilde (Fin n → Multiplicative (ZMod 2)) := by
  classical
  letI : Fintype (Subgroup (Fin n → M2)) := Fintype.ofFinite _
  unfold sigmaTilde
  rw [finsum_eq_sum_of_fintype]
  calc 3 ^ n = ∑ T : Finset (Fin n), 2 ^ T.card := by
        have h := Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (Finset.univ : Finset (Fin n))
        simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ,
          Fintype.card_fin] at h
        rw [h]
    _ = ∑ T : Finset (Fin n), Nat.card (psi T).range :=
        Finset.sum_congr rfl (fun T _ => (card_range_psi T).symm)
    _ = ∑ H ∈ Finset.univ.image (fun T : Finset (Fin n) => (psi T).range), Nat.card H := by
        rw [Finset.sum_image (fun T _ T' _ h => range_inj h)]
    _ ≤ ∑ H : Subgroup (Fin n → M2), Nat.card H :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma pow_bound (n : ℕ) (hn : 5 ≤ n) : (n : ℝ) ^ 2 * 2 ^ n ≤ 4 * 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    push_cast
    have key : 2 * ((n : ℝ) + 1) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
    calc ((n : ℝ) + 1) ^ 2 * 2 ^ (n + 1) = (2 * ((n : ℝ) + 1) ^ 2) * 2 ^ n := by ring
      _ ≤ (3 * (n : ℝ) ^ 2) * 2 ^ n := mul_le_mul_of_nonneg_right key h2.le
      _ = 3 * ((n : ℝ) ^ 2 * 2 ^ n) := by ring
      _ ≤ 3 * (4 * 3 ^ n) := by linarith
      _ = 4 * 3 ^ (n + 1) := by ring

lemma tendsto_part :
    Tendsto (fun n : ℕ => (sigmaTilde (Fin n → Multiplicative (ZMod 2)) : ℝ) /
        ((Nat.card (Fin n → Multiplicative (ZMod 2)) : ℝ) *
          Real.log (Real.log (Nat.card (Fin n → Multiplicative (ZMod 2)) : ℝ))))
      atTop atTop := by
  have hg : Tendsto (fun n : ℕ => (n : ℝ) / 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hg
  filter_upwards [eventually_ge_atTop 5] with n hn
  have hcard : (Nat.card (Fin n → Multiplicative (ZMod 2)) : ℝ) = 2 ^ n := by
    rw [Nat.card_fun]
    simp [Nat.card_eq_fintype_card]
  rw [hcard, Real.log_pow]
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hx : 1 < (n : ℝ) * Real.log 2 := by nlinarith
  have hL0 : 0 < Real.log ((n : ℝ) * Real.log 2) := Real.log_pos hx
  have hLn : Real.log ((n : ℝ) * Real.log 2) ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < (n : ℝ) * Real.log 2)
    nlinarith
  have hS : (3 : ℝ) ^ n ≤ (sigmaTilde (Fin n → Multiplicative (ZMod 2)) : ℝ) := by
    exact_mod_cast sigmaTilde_ge n
  have hpb := pow_bound n hn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hLn (by positivity : (0 : ℝ) ≤ (n : ℝ) / 4 * 2 ^ n)
  nlinarith

end OMA.P_mo_364311

theorem OMA.solution : type_of% @OMA.S_mo_364311.main :=
  ⟨fun G _ _ => ⟨OMA.P_mo_364311.sigma_le G, OMA.P_mo_364311.sigma_comm G⟩,
    OMA.P_mo_364311.part2, OMA.P_mo_364311.sigmaTilde_ge, OMA.P_mo_364311.tendsto_part⟩
