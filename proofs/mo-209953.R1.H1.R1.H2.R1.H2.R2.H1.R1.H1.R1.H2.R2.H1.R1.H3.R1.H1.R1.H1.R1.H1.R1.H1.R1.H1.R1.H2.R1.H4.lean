import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Lemma 10.3 of Bender and Glauberman: coprime action and rank

An element `x` of prime order that fixes each element of a subgroup `B` of an `r`-group `R`, `r` odd,
and each element of order `r` of `C_R(B)`, fixes `R` (`fixall`). So either `C_N(B)` has rank three, or
`x` centralizes a Sylow `r`-subgroup of `N`. The invariant Sylow subgroup is from an earlier proof of
this problem tree (mo-209953.R1.H1.R1.H1.R1.H1.R1.H1).

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4

section coprime
variable {A D : Type} [Group A] [Finite A] [Group D] [Finite D] [MulDistribMulAction A D]
  {p t : ℕ} [Fact p.Prime] [Fact t.Prime]

theorem inv_sylow (hA : IsPGroup p A) (hD : ¬ p ∣ Nat.card D) :
    ∃ S : Sylow t D, ∀ a : A, ∀ x ∈ S, a • x ∈ S := by
  have h1 : ¬ p ∣ Nat.card (Sylow t D) := fun h =>
    hD (h.trans ((Sylow.card_dvd_index (default : Sylow t D)).trans (Subgroup.index_dvd_card _)))
  obtain ⟨S, hS⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (Sylow t D) h1
  refine ⟨S, fun a x hx => ?_⟩
  have h2 : a • S = S := hS a
  rw [← h2]
  exact Subgroup.smul_mem_pointwise_smul x a (S : Subgroup D) hx

/-- the action restricted to an invariant subgroup -/
def resAct (E : Subgroup D) (hE : ∀ a : A, ∀ x ∈ E, a • x ∈ E) : MulDistribMulAction A E where
  smul a x := ⟨a • (x : D), hE a x x.2⟩
  one_smul x := Subtype.ext (one_smul A (x : D))
  mul_smul a b x := Subtype.ext (mul_smul a b (x : D))
  smul_mul a x y := Subtype.ext (smul_mul' a (x : D) (y : D))
  smul_one a := Subtype.ext (smul_one a)

theorem inv_sylow_ge (hA : IsPGroup p A) (hD : ¬ p ∣ Nat.card D) (T0 : Subgroup D)
    (h0 : IsPGroup t T0) (hi : ∀ a : A, ∀ x ∈ T0, a • x ∈ T0) :
    ∃ S : Subgroup D, T0 ≤ S ∧ Nat.card S = t ^ (Nat.card D).factorization t ∧
      ∀ a : A, ∀ x ∈ S, a • x ∈ S := by
  let F : Set (Subgroup D) := {T | T0 ≤ T ∧ IsPGroup t T ∧ ∀ a : A, ∀ x ∈ T, a • x ∈ T}
  obtain ⟨T, ⟨hT0, hTp, hTi⟩, hmax⟩ := (Set.toFinite F).exists_maximal ⟨T0, le_rfl, h0, hi⟩
  refine ⟨T, hT0, ?_, hTi⟩
  let N := normalizer (T : Set D)
  have hNi : ∀ a : A, ∀ x ∈ N, a • x ∈ N := by
    intro a x hx
    refine Subgroup.mem_normalizer_fintype (S := (T : Set D)) fun y hy => ?_
    have h1 := (Subgroup.mem_normalizer_iff.mp hx (a⁻¹ • y)).mp (hTi a⁻¹ y hy)
    have h2 := hTi a _ h1
    simpa [smul_mul', smul_inv'] using h2
  let _ := resAct N hNi
  have hN : ¬ p ∣ Nat.card N := fun h => hD (h.trans (Subgroup.card_subgroup_dvd_card N))
  obtain ⟨S, hS⟩ := inv_sylow (A := A) (t := t) hA hN
  have hle : T.subgroupOf N ≤ S := by
    have hn : (T.subgroupOf N).Normal := Subgroup.normal_in_normalizer
    have hp1 : IsPGroup t (T.subgroupOf N) := hTp.comap_subtype
    have := S.is_maximal' (IsPGroup.to_sup_of_normal_left hp1 S.2) le_sup_right
    exact le_sup_left.trans this.le
  have hSF : (S : Subgroup N).map N.subtype ∈ F := by
    have hTle : T ≤ (S : Subgroup N).map N.subtype := by
      intro x hx
      exact ⟨⟨x, Subgroup.le_normalizer hx⟩, hle hx, rfl⟩
    refine ⟨hT0.trans hTle, S.2.map _, ?_⟩
    rintro a _ ⟨y, hy, rfl⟩
    exact ⟨a • y, hS a y hy, rfl⟩
  have hTle : T ≤ (S : Subgroup N).map N.subtype := by
    intro x hx
    exact ⟨⟨x, Subgroup.le_normalizer hx⟩, hle hx, rfl⟩
  have heq : (S : Subgroup N).map N.subtype = T := le_antisymm (hmax hSF hTle) hTle
  have hc : Nat.card T = t ^ (Nat.card N).factorization t := by
    rw [← heq, Subgroup.card_map_of_injective N.subtype_injective, S.card_eq_multiplicity]
  have ht : t.Prime := Fact.out
  rw [hc]
  congr 1
  apply le_antisymm
  · exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
      (Subgroup.card_subgroup_dvd_card N) t
  · by_contra! hlt
    have h1 : t ^ ((Nat.card N).factorization t + 1) ∣ Nat.card D :=
      (ht.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hlt
    have h2 := Sylow.prime_pow_dvd_card_normalizer h1 hc
    have h3 := (ht.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp h2
    exact absurd h3 (by simp [N])


end coprime

theorem card_lt' {G : Type*} [Group G] [Finite G] {A B : Subgroup G} (h : A < B) :
    Nat.card A < Nat.card B :=
  lt_of_not_ge fun h1 => h.ne (eq_of_le_of_card_ge h.le h1)

theorem class_two {D : Type*} [Group D] {a b z : D} (hza : z * a = a * z) (hzb : z * b = b * z)
    (h : b * a = a * b * z) (n : ℕ) :
    b ^ n * a = a * b ^ n * z ^ n ∧ (a * b) ^ n = a ^ n * b ^ n * z ^ (n * (n - 1) / 2) := by
  have ha : ∀ k : ℕ, z ^ k * a = a * z ^ k := fun k =>
    (Commute.pow_left (show Commute z a from hza) k)
  have hb : ∀ k : ℕ, z ^ k * b = b * z ^ k := fun k =>
    (Commute.pow_left (show Commute z b from hzb) k)
  have h1 : ∀ n : ℕ, b ^ n * a = a * b ^ n * z ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc b ^ (n + 1) * a = b ^ n * (b * a) := by rw [pow_succ, mul_assoc]
        _ = (b ^ n * a) * b * z := by rw [h]; simp only [mul_assoc]
        _ = a * b ^ n * (z ^ n * b) * z := by rw [ih]; simp only [mul_assoc]
        _ = a * b ^ (n + 1) * z ^ (n + 1) := by rw [hb]; simp only [pow_succ, mul_assoc]
  refine ⟨h1 n, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
      rw [← Finset.sum_range_id_mul_two, ← Finset.sum_range_id_mul_two,
        Nat.mul_div_cancel _ two_pos, Nat.mul_div_cancel _ two_pos, Finset.sum_range_succ, add_comm]
    calc (a * b) ^ (n + 1) = a ^ n * b ^ n * (z ^ (n * (n - 1) / 2) * a) * b := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = a ^ n * (b ^ n * a) * (z ^ (n * (n - 1) / 2) * b) := by rw [ha]; simp only [mul_assoc]
      _ = a ^ n * a * b ^ n * (z ^ n * b) * z ^ (n * (n - 1) / 2) := by
          rw [h1, hb]; simp only [mul_assoc]
      _ = _ := by rw [hb, ht, pow_add z, pow_succ a, pow_succ b]; simp only [mul_assoc]

/-- One coprime step: if `x` fixes `y⁻¹ (x y x⁻¹)`, it fixes `y`. -/
theorem step {G : Type*} [Group G] {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) {x y : G}
    (hx : x ^ q = 1) (hu : ∃ k, (y⁻¹ * (x * y * x⁻¹)) ^ r ^ k = 1)
    (h : x * (y⁻¹ * (x * y * x⁻¹)) = y⁻¹ * (x * y * x⁻¹) * x) : x * y = y * x := by
  obtain ⟨u, hudef⟩ : ∃ u, u = y⁻¹ * (x * y * x⁻¹) := ⟨_, rfl⟩
  rw [← hudef] at hu h
  have hxy : x * y * x⁻¹ = y * u := by rw [hudef, mul_inv_cancel_left]
  have hk : ∀ k : ℕ, x ^ k * y * (x ^ k)⁻¹ = y * u ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : x * u ^ k = u ^ k * x := (show Commute x u from h).pow_right k
      calc x ^ (k + 1) * y * (x ^ (k + 1))⁻¹ = x * (x ^ k * y * (x ^ k)⁻¹) * x⁻¹ := by
            rw [pow_succ']; group
        _ = x * y * x⁻¹ * (x * u ^ k * x⁻¹) := by rw [ih]; group
        _ = y * u ^ (k + 1) := by rw [h1, hxy, mul_inv_cancel_right, pow_succ', mul_assoc]
  have h1 := hk q
  rw [hx] at h1
  have h2 : u ^ q = 1 := by simpa using h1
  obtain ⟨k, hk⟩ := hu
  have h3 : orderOf u ∣ 1 := by
    have hc : q.Coprime (r ^ k) := Nat.Coprime.pow_right k ((Nat.coprime_primes hq hr).mpr hqr)
    rw [← hc]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hk)
  have h4 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)
  rw [h4, mul_one] at hxy
  exact mul_inv_eq_iff_eq_mul.mp hxy

/-- A proper subgroup `B` of an `r`-group `R` generates a proper subgroup with the commutators. -/
theorem lt_frat {G : Type*} [Group G] [Finite G] {r : ℕ} (hr : r.Prime) {R B : Subgroup G}
    (hR : IsPGroup r R) (hB : B ≤ R) (hne : B ≠ R) : B ⊔ ⁅R, R⁆ < R := by
  have : Fact r.Prime := ⟨hr⟩
  have h1 : ⁅R, R⁆ ≤ R := commutator_le_self R
  refine lt_of_le_of_ne (sup_le hB h1) fun h => ?_
  have h2 : B.subgroupOf R ≠ ⊤ := fun h => hne (le_antisymm hB (subgroupOf_eq_top.mp h))
  obtain ⟨T, hT, hBT⟩ := (eq_top_or_exists_le_coatom (B.subgroupOf R)).resolve_left h2
  have hnil : Group.IsNilpotent R := hR.isNilpotent
  have hTn : T.Normal := NormalizerCondition.normal_of_coatom T Group.normalizerCondition_of_isNilpotent hT
  have hQ : Nontrivial (R ⧸ T) := by
    rw [QuotientGroup.nontrivial_iff]
    exact hT.1
  have h3 : commutator (R ⧸ T) < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial _
  have h4 : (commutator (R ⧸ T)).comap (QuotientGroup.mk' T) = T := by
    rcases hT.le_iff.mp (show T ≤ (commutator (R ⧸ T)).comap (QuotientGroup.mk' T) from fun t ht => by
      rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff t).mpr ht]
      exact one_mem _) with h | h
    · exact absurd (comap_injective (QuotientGroup.mk'_surjective T) (h.trans (comap_top _).symm)) h3.ne
    · exact h
  have h5 : commutator R ≤ T := by
    rw [← h4, ← map_le_iff_le_comap, commutator_def, map_commutator, commutator_def]
    exact commutator_mono le_top le_top
  have h6 : R ≤ T.map R.subtype := by
    conv_lhs => rw [← h]
    refine sup_le (fun b hb => ⟨⟨b, hB hb⟩, hBT (mem_subgroupOf.mpr hb), rfl⟩) ?_
    rw [← map_subtype_commutator]
    exact map_mono h5
  apply hT.1
  rw [eq_top_iff]
  intro y _
  obtain ⟨t, ht, hty⟩ := h6 y.2
  exact (Subtype.ext hty : t = y) ▸ ht

/-- **Coprime action.** Let `x` be an element of prime order `q ≠ r` that normalizes an `r`-group `R`,
`r` odd, and fixes each element of `B ≤ R`. If `x` fixes each element of order `r` of `R` that
commutes with `B`, then `x` fixes each element of `R`. -/
theorem fixall {G : Type*} [Group G] [Finite G] {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hr2 : r ≠ 2) (hqr : q ≠ r) {x : G} (hx : x ^ q = 1) {B : Subgroup G}
    (hB : ∀ b ∈ B, x * b = b * x) :
    ∀ n : ℕ, ∀ R : Subgroup G, Nat.card R = n → IsPGroup r R → B ≤ R →
      R.map (MulAut.conj x).toMonoidHom = R →
      (∀ c ∈ R, c ^ r = 1 → (∀ b ∈ B, c * b = b * c) → x * c = c * x) → ∀ y ∈ R, x * y = y * x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro R hn hR hBR hxR hc y₀ hy₀
  by_cases hBe : B = R
  · exact hB y₀ (hBe ▸ hy₀)
  have hlt := lt_frat hr hR hBR hBe
  have hBm : B.map (MulAut.conj x).toMonoidHom = B := by
    ext b
    constructor
    · rintro ⟨c, hc, rfl⟩
      change x * c * x⁻¹ ∈ B
      rwa [hB c hc, mul_inv_cancel_right]
    · intro hb
      refine ⟨b, hb, ?_⟩
      change x * b * x⁻¹ = b
      rw [hB b hb, mul_inv_cancel_right]
  have hD : ∀ d ∈ ⁅R, R⁆, x * d = d * x := by
    have h1 := ih _ (hn ▸ card_lt' hlt) (B ⊔ ⁅R, R⁆) rfl (hR.to_le hlt.le) le_sup_left
      (by rw [Subgroup.map_sup, map_commutator, hxR, hBm]) (fun c h2 => hc c (hlt.le h2))
    exact fun d hd => h1 d (le_sup_right (a := B) hd)
  have hxm : ∀ y ∈ R, x * y * x⁻¹ ∈ R := fun y hy => by
    have h1 : (MulAut.conj x).toMonoidHom y ∈ R.map (MulAut.conj x).toMonoidHom := mem_map_of_mem _ hy
    rw [hxR] at h1
    exact h1
  have hum : ∀ y ∈ R, y⁻¹ * (x * y * x⁻¹) ∈ R := fun y hy => mul_mem (inv_mem hy) (hxm y hy)
  have hpk : ∀ y ∈ R, ∃ k, y ^ r ^ k = 1 := fun y hy => by
    obtain ⟨k, hk⟩ := hR ⟨y, hy⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  -- the elements `u = y⁻¹ (x y x⁻¹)` commute with `R'` and with `B`
  have gen : ∀ y e : G, x * e = e * x → x * (y * e * y⁻¹ * e⁻¹) = y * e * y⁻¹ * e⁻¹ * x →
      y⁻¹ * (x * y * x⁻¹) * e = e * (y⁻¹ * (x * y * x⁻¹)) := by
    intro y e h1 h2
    have h3 : x * (y * e * y⁻¹) = y * e * y⁻¹ * x := by
      calc x * (y * e * y⁻¹) = x * (y * e * y⁻¹ * e⁻¹) * e := by group
        _ = y * e * y⁻¹ * e⁻¹ * (x * e) := by rw [h2, mul_assoc]
        _ = _ := by rw [h1]; group
    have h4 : e = x⁻¹ * e * x := by rw [mul_assoc, ← h1, inv_mul_cancel_left]
    have h5 : x * y * x⁻¹ * e = y * e * y⁻¹ * (x * y * x⁻¹) := by
      calc x * y * x⁻¹ * e = x * y * x⁻¹ * e * x * x⁻¹ := by group
        _ = x * y * x⁻¹ * (x * e) * x⁻¹ := by rw [h1]; group
        _ = x * (y * e * y⁻¹) * y * x⁻¹ := by group
        _ = _ := by rw [h3]; group
    rw [mul_assoc, h5]; group
  have cD : ∀ y ∈ R, ∀ d ∈ ⁅R, R⁆, y⁻¹ * (x * y * x⁻¹) * d = d * (y⁻¹ * (x * y * x⁻¹)) := by
    intro y hy d hd
    refine gen y d (hD d hd) (hD _ ?_)
    exact commutator_mem_commutator hy (commutator_le_self R hd)
  have cB : ∀ y ∈ R, ∀ b ∈ B, y⁻¹ * (x * y * x⁻¹) * b = b * (y⁻¹ * (x * y * x⁻¹)) := by
    intro y hy b hb
    exact gen y b (hB b hb) (hD _ (commutator_mem_commutator hy (hBR hb)))
  -- an element of least order
  have main : ∀ m : ℕ, ∀ w ∈ R, orderOf w = m → (∀ d ∈ ⁅R, R⁆, w * d = d * w) →
      (∀ b ∈ B, w * b = b * w) → x * w = w * x := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m im =>
    intro w hw hm wD wB
    by_cases hw1 : w = 1
    · rw [hw1, mul_one, one_mul]
    have hrm : r ∣ orderOf w := by
      obtain ⟨k, hk⟩ := hpk w hw
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one hk)
      rcases j with _ | j
      · rw [pow_zero] at hj; exact absurd (orderOf_eq_one_iff.mp hj) hw1
      · exact hj ▸ dvd_pow_self r j.succ_ne_zero
    have hpos := orderOf_pos w
    have hwr : x * w ^ r = w ^ r * x := by
      refine im (orderOf (w ^ r)) ?_ (w ^ r) (pow_mem hw r) rfl
        (fun d hd => ((show Commute w d from wD d hd).pow_left r).eq)
        (fun b hb => ((show Commute w b from wB b hb).pow_left r).eq)
      rw [← hm, orderOf_pow_of_dvd hr.ne_zero hrm]
      exact Nat.div_lt_self hpos hr.one_lt
    have hv := hxm w hw
    have hvr : (x * w * x⁻¹) ^ r = w ^ r := by
      rw [conj_pow, hwr, mul_inv_cancel_right]
    have hz : (x * w * x⁻¹)⁻¹ * w * (x * w * x⁻¹) * w⁻¹ ∈ ⁅R, R⁆ := by
      have h1 := commutator_mem_commutator (inv_mem hv) hw
      rwa [commutatorElement_def, inv_inv] at h1
    obtain ⟨v, hvd⟩ : ∃ v, v = x * w * x⁻¹ := ⟨_, rfl⟩
    have vD : ∀ d ∈ ⁅R, R⁆, v * d = d * v := by
      intro d hd
      have h1 := hD d hd
      calc v * d = x * w * (x⁻¹ * (d * x)) * x⁻¹ := by rw [hvd]; group
        _ = x * (w * d) * x⁻¹ := by rw [← h1]; group
        _ = x * d * w * x⁻¹ := by rw [wD d hd]; group
        _ = d * v := by rw [h1, hvd]; group
    rw [← hvd] at hz hvr hv
    obtain ⟨z, hzd⟩ : ∃ z, z = v⁻¹ * w * v * w⁻¹ := ⟨_, rfl⟩
    rw [← hzd] at hz
    have hzw := wD z hz
    have hzv := vD z hz
    have hzw' : z * w⁻¹ = w⁻¹ * z := (show Commute w z from hzw).inv_left.symm.eq
    have hcl := class_two (a := w⁻¹) (b := v) (z := z) hzw' hzv.symm (by
      have h1 : w * v = v * z * w := by rw [hzd]; group
      have h2 : v * z * w = v * w * z := by rw [mul_assoc, ← hzw, mul_assoc]
      have h3 : w * v = v * w * z := h1.trans h2
      calc v * w⁻¹ = w⁻¹ * (w * v) * w⁻¹ := by group
        _ = w⁻¹ * v * w * (z * w⁻¹) := by rw [h3]; group
        _ = _ := by rw [hzw']; group) r
    obtain ⟨p1, p2⟩ := hcl
    have hzr : z ^ r = 1 := by
      have h1 : w ^ r * w⁻¹ = w⁻¹ * w ^ r := ((Commute.refl w).pow_left r).inv_right.eq
      rw [hvr, h1] at p1
      exact (mul_eq_left.mp p1.symm)
    have hur : (w⁻¹ * v) ^ r = 1 := by
      rw [p2, hvr, inv_pow, inv_mul_cancel, one_mul]
      obtain ⟨k, hk⟩ := hr.odd_of_ne_two hr2
      have h1 : r * (r - 1) / 2 = r * k := by
        rw [hk, Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
      rw [h1, pow_mul, hzr, one_pow]
    rw [hvd] at hur
    exact step hq hr hqr hx (hpk _ (hum w hw)) (hc _ (hum w hw) hur (cB w hw))
  have hu := hum y₀ hy₀
  exact step hq hr hqr hx (hpk _ hu) (main _ _ hu rfl (cD y₀ hy₀) (cB y₀ hy₀))

theorem closure_ea {G : Type*} [Group G] {r : ℕ} {s : Set G} (h1 : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a)
    (h2 : ∀ a ∈ s, a ^ r = 1) : (∀ a ∈ closure s, ∀ b ∈ closure s, a * b = b * a) ∧
      ∀ a ∈ closure s, a ^ r = 1 := by
  have h3 : closure s ≤ centralizer s := by
    rw [closure_le]
    exact fun a ha => mem_centralizer_iff.mpr fun b hb => h1 b hb a ha
  have h4 : closure s ≤ centralizer (closure s : Set G) := by
    rw [closure_le]
    intro a ha
    exact mem_centralizer_iff.mpr fun b hb => (mem_centralizer_iff.mp (h3 hb) a ha).symm
  have h5 : ∀ a ∈ closure s, ∀ b ∈ closure s, a * b = b * a := fun a ha b hb =>
    mem_centralizer_iff.mp (h4 hb) a ha
  refine ⟨h5, fun a ha => ?_⟩
  induction ha using closure_induction with
  | mem a ha => exact h2 a ha
  | one => exact one_pow r
  | mul a b ha hb iha ihb => rw [(show Commute a b from h5 a ha b hb).mul_pow, iha, ihb, one_mul]
  | inv a ha iha => rw [inv_pow, iha, inv_one]

theorem pg {G : Type*} [Group G] {r : ℕ} {A : Subgroup G} (h : ∀ a ∈ A, a ^ r = 1) : IsPGroup r A :=
  fun a => ⟨1, by apply Subtype.ext; rw [pow_one]; exact h a a.2⟩

theorem card_grow {G : Type*} [Group G] [Finite G] {r k : ℕ} (hr : r.Prime) {A B : Subgroup G}
    (hA : IsPGroup r A) (hBA : B < A) (hk : r ^ k ≤ Nat.card B) : r ^ (k + 1) ≤ Nat.card A := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hA
  have h1 : Nat.card B < Nat.card A := card_lt' hBA
  rw [hn] at h1 ⊢
  exact Nat.pow_le_pow_right hr.pos ((Nat.pow_lt_pow_iff_right hr.one_lt).mp (hk.trans_lt h1))

theorem lemma103 (G : Type) [Group G] [Finite G] (hodd : Odd (Nat.card G)) (N : Subgroup G)
    (x a b : G) (r : ℕ) (hxN : x ∈ normalizer (N : Set G)) (hxp : (orderOf x).Prime)
    (hxc : (orderOf x).Coprime (Nat.card N)) (hr : r.Prime) (ha : a ∈ N) (hb : b ∈ N)
    (har : a ^ r = 1) (hbr : b ^ r = 1) (hab : a * b = b * a) (hxa : x * a = a * x)
    (hxb : x * b = b * x) (ha1 : a ≠ 1) (hba : b ∉ zpowers a)
    (hA : ∃ A ≤ N, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ r = 1) ∧
      r ^ 3 ≤ Nat.card A) :
    ∃ A ≤ N, ∃ B ≤ N, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ r = 1) ∧
      r ^ 3 ≤ Nat.card A ∧ (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧ (∀ a ∈ B, a ^ r = 1) ∧
      r ^ 2 ≤ Nat.card B ∧ A ≤ centralizer (B : Set G) ∧ ∀ b ∈ B, x * b = b * x := by
  have : Fact r.Prime := ⟨hr⟩
  have hoa : orderOf a = r := orderOf_eq_prime har ha1
  have hrN : r ∣ Nat.card N := by
    have h1 : orderOf (⟨a, ha⟩ : N) = r := by rw [← Subgroup.orderOf_coe]; exact hoa
    exact h1 ▸ orderOf_dvd_natCard _
  have hqr : orderOf x ≠ r := by
    intro h
    exact hr.one_lt.ne' (Nat.dvd_one.mp (hxc ▸ Nat.dvd_gcd h.symm.dvd hrN))
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h1 := hrN.trans (card_subgroup_dvd_card N)
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h1)
  obtain ⟨s1, s2⟩ := closure_ea (r := r) (s := {a, b}) (by
    rintro c (rfl | rfl) d (rfl | rfl)
    · rfl
    · exact hab
    · exact hab.symm
    · rfl) (by rintro c (rfl | rfl) <;> assumption)
  have ham : a ∈ closure ({a, b} : Set G) := subset_closure (Or.inl rfl)
  have hbm : b ∈ closure ({a, b} : Set G) := subset_closure (Or.inr rfl)
  have hBN : closure ({a, b} : Set G) ≤ N := by
    rw [closure_le]; rintro c (rfl | rfl) <;> assumption
  have hBx : ∀ c ∈ closure ({a, b} : Set G), x * c = c * x := by
    have h1 : closure ({a, b} : Set G) ≤ centralizer {x} := by
      rw [closure_le]
      rintro c (rfl | rfl)
      · exact mem_centralizer_singleton_iff.mpr hxa.symm
      · exact mem_centralizer_singleton_iff.mpr hxb.symm
    exact fun c hc => (mem_centralizer_singleton_iff.mp (h1 hc)).symm
  have hB2 : r ^ 2 ≤ Nat.card (closure ({a, b} : Set G)) := by
    refine card_grow (B := zpowers a) (k := 1) hr (pg s2) ?_ ?_
    · refine lt_of_le_of_ne (zpowers_le.mpr ham) fun h => hba (h ▸ hbm)
    · rw [Nat.card_zpowers, hoa, pow_one]
  by_cases hc : ∃ c ∈ N, c ^ r = 1 ∧ (∀ d ∈ closure ({a, b} : Set G), c * d = d * c) ∧
      c ∉ closure ({a, b} : Set G)
  · obtain ⟨c, hcN, hcr, hcc, hcn⟩ := hc
    have hca := hcc a ham
    have hcb := hcc b hbm
    obtain ⟨t1, t2⟩ := closure_ea (r := r) (s := insert c {a, b}) (by
      rintro d (rfl | rfl | rfl) e (rfl | rfl | rfl) <;> first | rfl | assumption |
        (symm; assumption)) (by rintro d (rfl | rfl | rfl) <;> assumption)
    have hle : closure ({a, b} : Set G) ≤ closure (insert c {a, b}) :=
      closure_mono (Set.subset_insert _ _)
    refine ⟨closure (insert c {a, b}), ?_, closure {a, b}, hBN, t1, t2, ?_, s1, s2, hB2, ?_, hBx⟩
    · rw [closure_le]; rintro d (rfl | rfl | rfl) <;> assumption
    · refine card_grow (B := closure {a, b}) (k := 2) hr (pg t2) (lt_of_le_of_ne hle fun h => ?_) hB2
      exact hcn (h ▸ subset_closure (Set.mem_insert _ _))
    · exact fun d hd => mem_centralizer_iff.mpr fun e he => t1 e (hle he) d hd
  · push Not at hc
    have : Fact (orderOf x).Prime := ⟨hxp⟩
    -- the action of `x` on `N`
    have hzN : zpowers x ≤ normalizer (N : Set G) := zpowers_le.mpr hxN
    let _ : MulDistribMulAction (zpowers x) N :=
      { smul := fun g n => ⟨(g : G) * n * (g : G)⁻¹, (mem_normalizer_iff.mp (hzN g.2) n).mp n.2⟩
        one_smul := fun n => Subtype.ext (by change (1 : G) * n * (1 : G)⁻¹ = n; group)
        mul_smul := fun g h n => Subtype.ext (by
          change ((g : G) * h) * n * ((g : G) * h)⁻¹ = g * (h * n * (h : G)⁻¹) * (g : G)⁻¹; group)
        smul_mul := fun g m n => Subtype.ext (by
          change (g : G) * (m * n) * (g : G)⁻¹ = g * m * (g : G)⁻¹ * (g * n * (g : G)⁻¹); group)
        smul_one := fun g => Subtype.ext (by change (g : G) * 1 * (g : G)⁻¹ = 1; group) }
    have hsm : ∀ (g : zpowers x) (n : N), ((g • n : N) : G) = g * n * (g : G)⁻¹ := fun _ _ => rfl
    have hzp : IsPGroup (orderOf x) (zpowers x) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, pow_one])
    have hcent : ∀ g ∈ zpowers x, ∀ c ∈ closure ({a, b} : Set G), g * c = c * g := by
      intro g hg c hcm
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
      exact ((show Commute x c from hBx c hcm).zpow_left k).eq
    obtain ⟨T, hT0, hTc, hTi⟩ := inv_sylow_ge (A := zpowers x) (D := N) (p := orderOf x) (t := r) hzp
      (hxp.coprime_iff_not_dvd.mp hxc) ((closure ({a, b} : Set G)).subgroupOf N)
      ((pg s2).comap_subtype) (by
        intro g n hn
        have h1 := hcent g g.2 n (mem_subgroupOf.mp hn)
        rw [mem_subgroupOf, hsm, h1, mul_inv_cancel_right]
        exact mem_subgroupOf.mp hn)
    have hTp : IsPGroup r T := IsPGroup.of_card hTc
    have hfix := fixall hxp hr hr2 hqr (pow_orderOf_eq_one x) hBx _ (T.map N.subtype) rfl
      (hTp.map _) (fun c hc' => ⟨⟨c, hBN hc'⟩, hT0 (mem_subgroupOf.mpr hc'), rfl⟩) (by
        have h1 : (T.map N.subtype).map (MulAut.conj x).toMonoidHom ≤ T.map N.subtype := by
          rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨_, hTi ⟨x, mem_zpowers x⟩ t ht, rfl⟩
        refine eq_of_le_of_card_ge h1 ?_
        exact (card_map_of_injective (f := (MulAut.conj x).toMonoidHom) (MulAut.conj x).injective).ge) (by
        rintro c ⟨t, ht, rfl⟩ h1 h2
        exact hBx _ (hc _ t.2 h1 h2))
    obtain ⟨A, hAN, a1, a2, a3⟩ := hA
    let TS : Sylow r N := Sylow.ofCard T hTc
    obtain ⟨S, hS⟩ := ((pg a2).comap_subtype : IsPGroup r (A.subgroupOf N)).exists_le_sylow
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N S TS
    have hconj : ∀ c ∈ A, (n : G) * c * (n : G)⁻¹ ∈ T.map N.subtype := by
      intro c hcA
      have h1 : (⟨c, hAN hcA⟩ : N) ∈ S := hS (mem_subgroupOf.mpr hcA)
      have h2 : n * ⟨c, hAN hcA⟩ * n⁻¹ ∈ TS := by
        rw [← hn]
        exact smul_mem_pointwise_smul _ (MulAut.conj n) (S : Subgroup N) h1
      exact ⟨_, h2, rfl⟩
    let A' : Subgroup G := A.map (MulAut.conj (n : G)).toMonoidHom
    have hcA : Nat.card A' = Nat.card A := card_map_of_injective (MulAut.conj (n : G)).injective
    have hA'T : A' ≤ T.map N.subtype := by
      rintro _ ⟨c, hcA, rfl⟩
      exact hconj c hcA
    have hA'N : A' ≤ N := hA'T.trans (map_subtype_le _)
    have b1 : ∀ c ∈ A', ∀ d ∈ A', c * d = d * c := by
      rintro _ ⟨c, hc', rfl⟩ _ ⟨d, hd, rfl⟩
      rw [← map_mul, a1 c hc' d hd, map_mul]
    have b2 : ∀ c ∈ A', c ^ r = 1 := by
      rintro _ ⟨c, hc', rfl⟩
      rw [← map_pow, a2 c hc', map_one]
    exact ⟨A', hA'N, A', hA'N, b1, b2, hcA ▸ a3, b1, b2,
      hcA ▸ ((Nat.pow_le_pow_right hr.pos (by norm_num)).trans a3),
      fun c hc' => mem_centralizer_iff.mpr fun d hd => b1 d hd c hc', fun c hc' => hfix c (hA'T hc')⟩

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4.lemma103
