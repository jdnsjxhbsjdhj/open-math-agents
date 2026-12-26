import OMAStatements.S_mo_268854

open OMA.S_mo_268854

namespace OMA.P268854

/-! ### Powers of principal units -/

theorem cubic {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    ∃ r, (1 + a) ^ m = 1 + (m : R) * a + ((m.choose 2 : ℕ) : R) * a ^ 2 + a ^ 3 * r := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + r * a + ((m.choose 2 : ℕ) : R), ?_⟩
    have h : (m + 1).choose 2 = m + m.choose 2 := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    rw [pow_succ, hr, h]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime]

theorem step_p (k : ℕ) (hk : 1 ≤ k) (hk2 : p = 2 → 2 ≤ k) (x : ℤ_[p]) :
    ∃ z : ℤ_[p], (1 + (p : ℤ_[p]) ^ k * x) ^ p = 1 + (p : ℤ_[p]) ^ (k + 1) * (x + p * z) := by
  obtain ⟨r, hr⟩ := cubic ((p : ℤ_[p]) ^ k * x) p
  by_cases h2 : 2 ≤ k
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h2
    refine ⟨((p.choose 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ l * x ^ 2 + (p : ℤ_[p]) ^ (2 + 2 * l) * x ^ 3 * r, ?_⟩
    rw [hr]; ring
  · have hk1 : k = 1 := by omega
    subst hk1
    have hp2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (fun h => by have := hk2 h.symm; omega)
    obtain ⟨C, hC⟩ := (Fact.out : p.Prime).dvd_choose_self (k := 2) (by norm_num) hp2
    refine ⟨(C : ℤ_[p]) * x ^ 2 + x ^ 3 * r, ?_⟩
    rw [hr, hC]; push_cast; ring

theorem step_j (k : ℕ) (hk : 1 ≤ k) (hk2 : p = 2 → 2 ≤ k) (x : ℤ_[p]) (j : ℕ) :
    ∃ z : ℤ_[p], (1 + (p : ℤ_[p]) ^ k * x) ^ (p ^ j) = 1 + (p : ℤ_[p]) ^ (k + j) * (x + p * z) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨z', hz'⟩ := step_p (k + j) (by omega) (fun h => by have := hk2 h; omega) (x + (p : ℤ_[p]) * z)
    refine ⟨z + z', ?_⟩
    rw [pow_succ p j, pow_mul, hz, hz']; ring

theorem step_m (k : ℕ) (hk : 1 ≤ k) (hk2 : p = 2 → 2 ≤ k) (x : ℤ_[p]) (j m : ℕ) :
    ∃ z : ℤ_[p], (1 + (p : ℤ_[p]) ^ k * x) ^ (p ^ j * m) = 1 + (p : ℤ_[p]) ^ (k + j) * ((m : ℤ_[p]) * x + (p : ℤ_[p]) * z) := by
  obtain ⟨z, hz⟩ := step_j k hk hk2 x j
  obtain ⟨r, hr⟩ := cubic ((p : ℤ_[p]) ^ (k + j) * (x + p * z)) m
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k + j by omega)
  refine ⟨(m : ℤ_[p]) * z + ((m.choose 2 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ K * (x + p * z) ^ 2 +
    (p : ℤ_[p]) ^ K * (p : ℤ_[p]) ^ (k + j) * (x + p * z) ^ 3 * r, ?_⟩
  rw [pow_mul, hz, hr, hK]; ring

/-! ### Residues -/

theorem dvd_of_res {x : ℤ_[p]} (h : PadicInt.toZMod x = 0) : ∃ y : ℤ_[p], x = (p : ℤ_[p]) * y := by
  have h1 : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
  exact h1

theorem unit_of_res {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hx
  apply h
  have h1 : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal x).2 hx
  rw [← PadicInt.ker_toZMod] at h1
  exact h1

theorem res_p : PadicInt.toZMod (p : ℤ_[p]) = 0 := by simp

theorem res_unit (u : ℤ_[p]ˣ) : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 :=
  (u.isUnit.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).ne_zero

theorem fermat (u : ℤ_[p]ˣ) : ∃ y, (u : ℤ_[p]) ^ (p - 1) = 1 + p * y := by
  obtain ⟨y, hy⟩ := dvd_of_res (x := (u : ℤ_[p]) ^ (p - 1) - 1) (by
    rw [map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one (res_unit u), sub_self])
  exact ⟨y, by linear_combination hy⟩

/-! ### Valuations of `u ^ n - 1` -/

/-- The set of values `u ^ n - 1` generates the ideal of `p ^ e`, and one value is a generator. -/
def Good (p : ℕ) [Fact p.Prime] (n : ℤ) (e : ℕ) : Prop :=
  (∀ u : ℤ_[p]ˣ, ∃ w, ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ e * w) ∧
  ∃ (u w : ℤ_[p]ˣ), ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ e * w

theorem good_neg {n : ℤ} {e : ℕ} (h : Good p n e) : Good p (-n) e := by
  have key : ∀ u : ℤ_[p]ˣ, ((u ^ (-n) : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
      -((u ^ (-n) : ℤ_[p]ˣ) : ℤ_[p]) * (((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
    intro u
    have h1 : ((u ^ (-n) : ℤ_[p]ˣ) : ℤ_[p]) * ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    linear_combination h1
  refine ⟨fun u => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := h.1 u
    exact ⟨-((u ^ (-n) : ℤ_[p]ˣ) : ℤ_[p]) * w, by rw [key, hw]; ring⟩
  · obtain ⟨u, w, hw⟩ := h.2
    exact ⟨u, -(u ^ (-n)) * w, by rw [key, hw]; push_cast; ring⟩

theorem val_eq (a m : ℕ) (hm : ¬ p ∣ m) : padicValInt p ((p ^ a * m : ℕ) : ℤ) = a := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [padicValInt.of_nat, padicValNat.mul (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hm, add_zero]

theorem unit_m {m : ℕ} (hm : ¬ p ∣ m) (z : ℤ_[p]) : IsUnit ((m : ℤ_[p]) * 1 + p * z) := by
  apply unit_of_res
  rw [map_add, map_mul, map_mul, res_p, map_one, map_natCast]
  simpa [ZMod.natCast_eq_zero_iff] using hm

/-- The generator `1 + p ^ k` in the principal units. -/
theorem exact_val (k : ℕ) (hk : 1 ≤ k) (hk2 : p = 2 → 2 ≤ k) (j m : ℕ) (hm : ¬ p ∣ m) :
    ∃ (u w : ℤ_[p]ˣ), ((u ^ ((p ^ j * m : ℕ) : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ (k + j) * w := by
  have hu : IsUnit (1 + (p : ℤ_[p]) ^ k * 1) := by
    apply unit_of_res
    rw [map_add, map_mul, map_pow, res_p, zero_pow (by omega), map_one]; simp
  obtain ⟨z, hz⟩ := step_m k hk hk2 (1 : ℤ_[p]) j m
  refine ⟨hu.unit, (unit_m hm z).unit, ?_⟩
  rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, IsUnit.unit_spec, hz]
  ring

theorem sq2 : ∀ s : ZMod 2, s * (s + 1) = 0 := by decide

theorem good_nat (n : ℕ) (hn : n ≠ 0) : Good p (n : ℤ) (E p n) := by
  have hpp : p.Prime := Fact.out
  obtain ⟨j, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hpp.ne_one
  have hv : padicValInt p (n : ℤ) = j := by rw [hnm]; exact val_eq j m hm
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hev : Even (n : ℤ)
    · have hE : E 2 n = 2 + j := by unfold E; rw [if_pos rfl, if_pos hev, hv]
      rw [hE]
      have hj : 1 ≤ j := by
        by_contra hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, one_mul] at hnm
        rw [Int.even_coe_nat, hnm] at hev
        exact hm hev.two_dvd
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      refine ⟨fun u => ?_, ?_⟩
      · obtain ⟨y, hy⟩ := fermat u
        have hy2 : ∃ t, y * (y + 1) = ((2 : ℕ) : ℤ_[2]) * t := by
          apply dvd_of_res
          rw [map_mul, map_add, map_one]
          exact sq2 _
        obtain ⟨t, ht⟩ := hy2
        have hsq : (u : ℤ_[2]) ^ 2 = 1 + ((2 : ℕ) : ℤ_[2]) ^ 3 * t := by
          have h1 : (u : ℤ_[2]) = 1 + ((2 : ℕ) : ℤ_[2]) * y := by simpa using hy
          rw [h1]
          push_cast at ht ⊢
          linear_combination 4 * ht
        obtain ⟨z, hz⟩ := step_m 3 (by norm_num) (fun _ => by norm_num) t i m
        refine ⟨m * t + ((2 : ℕ) : ℤ_[2]) * z, ?_⟩
        have h2 : n = 2 * (2 ^ i * m) := by rw [hnm]; ring
        rw [zpow_natCast, Units.val_pow_eq_pow_val, h2, pow_mul, hsq, hz]
        ring
      · rw [hnm]
        exact exact_val 2 (by norm_num) (fun _ => le_refl _) (1 + i) m hm
    · have hE : E 2 n = 1 := by unfold E; rw [if_pos rfl, if_neg hev]
      rw [hE]
      have hodd : Odd n := by
        rw [Int.even_coe_nat] at hev; exact Nat.not_even_iff_odd.1 hev
      refine ⟨fun u => ?_, -1, -1, ?_⟩
      · obtain ⟨y, hy⟩ := fermat (u ^ n)
        refine ⟨y, ?_⟩
        rw [zpow_natCast]
        have h1 : ((u ^ n : ℤ_[2]ˣ) : ℤ_[2]) = 1 + ((2 : ℕ) : ℤ_[2]) * y := by simpa using hy
        rw [h1]; ring
      · rw [zpow_natCast, hodd.neg_one_pow]; push_cast; ring
  · have hp1 : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub hpp.one_le]; simp
    by_cases hd : ((p : ℤ) - 1) ∣ (n : ℤ)
    · have hE : E p n = 1 + j := by unfold E; rw [if_neg hp2, if_pos hd, hv]
      rw [hE]
      refine ⟨fun u => ?_, ?_⟩
      · rw [hp1, Int.natCast_dvd_natCast] at hd
        obtain ⟨y, hy⟩ := fermat u
        have hcop : Nat.Coprime (p - 1) (p ^ j) := by
          apply Nat.Coprime.pow_right
          have h := Nat.coprime_self_sub_left (m := 1) (n := p) hpp.one_le
          exact h.2 (Nat.coprime_one_left p)
        rw [hnm] at hd
        obtain ⟨m', hm'⟩ := hcop.dvd_of_dvd_mul_left hd
        obtain ⟨z, hz⟩ := step_m 1 (le_refl 1) (fun h => absurd h hp2) y j m'
        refine ⟨m' * y + p * z, ?_⟩
        have h2 : n = (p - 1) * (p ^ j * m') := by rw [hnm, hm']; ring
        rw [zpow_natCast, Units.val_pow_eq_pow_val, h2, pow_mul, hy]
        rw [pow_one] at hz
        rw [hz]; ring
      · rw [hnm]
        exact exact_val 1 (le_refl 1) (fun h => absurd h hp2) j m hm
    · have hE : E p n = 0 := by unfold E; rw [if_neg hp2, if_neg hd]
      rw [hE]
      refine ⟨fun u => ⟨_, by rw [pow_zero, one_mul]⟩, ?_⟩
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (g : ZMod p)
      have hxu : IsUnit x := unit_of_res (by rw [hx]; exact g.ne_zero)
      have hw : IsUnit (x ^ n - 1) := by
        apply unit_of_res
        rw [map_sub, map_pow, hx, map_one]
        intro h
        apply hd
        rw [hp1, Int.natCast_dvd_natCast, ← hord]
        apply orderOf_dvd_of_pow_eq_one
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact sub_eq_zero.1 h
      refine ⟨hxu.unit, hw.unit, ?_⟩
      rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, IsUnit.unit_spec, pow_zero, one_mul]

theorem E_neg (n : ℤ) : E p (-n) = E p n := by
  unfold E
  simp only [even_neg, dvd_neg, padicValInt, Int.natAbs_neg]

theorem good (n : ℤ) (hn : n ≠ 0) : Good p n (E p n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact good_nat m (by simpa using hn)
  · rw [E_neg]
    exact good_neg (good_nat m (by simpa using hn))

/-! ### Cohomology -/

theorem p_pow_ne (e : ℕ) : (p : ℤ_[p]) ^ e ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem h0 {n : ℤ} {e : ℕ} (h : Good p n e) (x : ℤ_[p])
    (hx : ∀ u : ℤ_[p]ˣ, ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) * x = x) : x = 0 := by
  obtain ⟨u, w, hw⟩ := h.2
  have h1 : (p : ℤ_[p]) ^ e * w * x = 0 := by rw [← hw]; linear_combination hx u
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (mul_ne_zero (p_pow_ne e) w.ne_zero)
  · exact h2

theorem symm_rel {n : ℤ} (c : Z1 p n) (u v : ℤ_[p]ˣ) :
    c.1 u * (((v ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1) = c.1 v * (((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
  have h1 := c.2.2 u v
  have h2 := c.2.2 v u
  rw [mul_comm v u, h1] at h2
  linear_combination -h2

/-- Evaluation at `u`, modulo `p ^ e`. -/
noncomputable def ev (n : ℤ) (e : ℕ) (u : ℤ_[p]ˣ) : Z1 p n →+ ZMod (p ^ e) where
  toFun c := PadicInt.toZModPow e (c.1 u)
  map_zero' := by
    show PadicInt.toZModPow e (0 : ℤ_[p]) = 0
    exact map_zero _
  map_add' a b := by
    show PadicInt.toZModPow e (a.1 u + b.1 u) = _
    exact map_add _ _ _

theorem ev_zero {n : ℤ} {e : ℕ} {u : ℤ_[p]ˣ} {c : Z1 p n} : ev n e u c = 0 ↔ (p : ℤ_[p]) ^ e ∣ c.1 u := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  exact Iff.rfl

theorem h1_iso {n : ℤ} {e : ℕ} (h : Good p n e) : Nonempty (H1 p n ≃+ ZMod (p ^ e)) := by
  obtain ⟨h1, u, w, hw⟩ := h
  have hker : B1 p n = (ev n e u).ker := by
    ext c
    rw [AddMonoidHom.mem_ker, ev_zero]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨w * x, ?_⟩
      rw [hx u]; linear_combination x * hw
    · rintro ⟨y, hy⟩
      refine ⟨((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * y, fun v => ?_⟩
      have h2 := symm_rel c v u
      rw [hw, hy] at h2
      have h3 : (w : ℤ_[p]) * ((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by simp
      apply mul_left_cancel₀ (mul_ne_zero (p_pow_ne e) w.ne_zero)
      linear_combination h2 - (p : ℤ_[p]) ^ e * y * (((v ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1) * h3
  have hsurj : Function.Surjective (ev (p := p) n e u) := by
    intro a
    obtain ⟨b, hb⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p ^ e)) a
    choose W hW using h1
    have hWu : W u = w := mul_left_cancel₀ (p_pow_ne e) ((hW u).symm.trans hw)
    have hWc : Continuous W := by
      have hc : Continuous fun v : ℤ_[p]ˣ => (((v ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1) :=
        (Units.continuous_val.comp (continuous_zpow n)).sub continuous_const
      have hc2 : Continuous fun v : ℤ_[p]ˣ => ((((v ^ n : ℤ_[p]ˣ) : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ e :=
        (continuous_subtype_val.comp hc).div_const _
      refine Continuous.subtype_mk (f := fun v => (W v : ℚ_[p])) (hc2.congr fun v => ?_) (fun v => (W v).2)
      have hp0 : (p : ℚ_[p]) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      rw [hW v, div_eq_iff hp0]
      push_cast
      ring
    refine ⟨⟨fun v => W v * (((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * b), hWc.mul continuous_const, fun v v' => ?_⟩, ?_⟩
    · have h4 : W (v * v') = W v + ((v ^ n : ℤ_[p]ˣ) : ℤ_[p]) * W v' := by
        apply mul_left_cancel₀ (p_pow_ne (p := p) e)
        rw [← hW, mul_add, ← hW, mul_left_comm, ← hW, mul_zpow, Units.val_mul]
        ring
      simp only [h4]; ring
    · show PadicInt.toZModPow e (W u * (((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * b)) = a
      rw [hWu, ← mul_assoc, Units.mul_inv, one_mul, hb]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (ev n e u) hsurj)⟩

theorem card_H1 (n : ℤ) (hn : n ≠ 0) : Nat.card (H1 p n) = p ^ E p n := by
  obtain ⟨f⟩ := h1_iso (good (p := p) n hn)
  rw [Nat.card_congr f.toEquiv, Nat.card_zmod]

end OMA.P268854

open OMA.P268854

theorem OMA.solution : type_of% @OMA.S_mo_268854.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ n hn
    exact ⟨h0 (good n hn), h1_iso (good n hn)⟩
  · intro p _ k hk
    have hpp : p.Prime := Fact.out
    have hp1 : (p : ℤ) - 1 ≠ 0 := by
      have := hpp.one_lt
      omega
    rw [card_H1 _ (mul_ne_zero hp1 hk)]
    apply dvd_pow_self
    unfold E
    split_ifs with h1 h2 h3
    · omega
    · omega
    · omega
    · exact absurd (dvd_mul_right _ _) h3
  · intro p _ n hn hp
    have hE : E p n = 0 := by
      unfold E
      rw [if_neg (by omega), if_neg]
      intro h
      have := Int.le_of_dvd (by exact_mod_cast hn) h
      omega
    have hc := card_H1 (p := p) (n : ℤ) (by exact_mod_cast hn.ne')
    rw [hE, pow_zero] at hc
    exact (Nat.card_eq_one_iff_unique.1 hc).1
  · intro _ _ _ _
    have v1 : padicValInt 2 2 = 1 := val_eq (p := 2) 1 1 (by norm_num)
    have v2 : padicValInt 2 4 = 2 := val_eq (p := 2) 2 1 (by norm_num)
    have v3 : padicValInt 2 6 = 1 := val_eq (p := 2) 1 3 (by norm_num)
    have v4 : padicValInt 3 2 = 0 := val_eq (p := 3) 0 2 (by norm_num)
    have v5 : padicValInt 3 4 = 0 := val_eq (p := 3) 0 4 (by norm_num)
    have v6 : padicValInt 3 6 = 1 := val_eq (p := 3) 1 2 (by norm_num)
    have v7 : padicValInt 5 4 = 0 := val_eq (p := 5) 0 4 (by norm_num)
    have v8 : padicValInt 7 6 = 0 := val_eq (p := 7) 0 6 (by norm_num)
    have e1 : E 2 2 = 3 := by unfold E; rw [v1]; decide
    have e2 : E 2 4 = 4 := by unfold E; rw [v2]; decide
    have e3 : E 2 6 = 3 := by unfold E; rw [v3]; decide
    have e4 : E 3 2 = 1 := by unfold E; rw [v4]; decide
    have e5 : E 3 4 = 1 := by unfold E; rw [v5]; decide
    have e6 : E 3 6 = 2 := by unfold E; rw [v6]; decide
    have e7 : E 5 4 = 1 := by unfold E; rw [v7]; decide
    have e8 : E 5 6 = 0 := by unfold E; rw [if_neg (by norm_num), if_neg (by norm_num)]
    have e9 : E 7 6 = 1 := by unfold E; rw [v8]; decide
    rw [card_H1 2 (by norm_num), card_H1 2 (by norm_num), card_H1 4 (by norm_num), card_H1 4 (by norm_num),
      card_H1 4 (by norm_num), card_H1 6 (by norm_num), card_H1 6 (by norm_num), card_H1 6 (by norm_num),
      card_H1 6 (by norm_num), e1, e2, e3, e4, e5, e6, e7, e8, e9]
    norm_num
