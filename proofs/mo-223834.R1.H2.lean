import OMAReductions.R_mo_223834_R1
import Mathlib

-- Credit: @bigdegenenergy
open NumberField Polynomial

namespace OMA.P_mo_223834_R1_H2

private def charExp (p q : ℕ) (z x : ZMod q) : ℕ :=
  if h : ∃ e < p, z ^ e = x ^ ((q - 1) / p) then Nat.find h else 0

private lemma charExp_spec {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hdvd : p ∣ q - 1)
    {z : ZMod q} (hz : IsPrimitiveRoot z p) {x : ZMod q} (hx : x ≠ 0) :
    charExp p q z x < p ∧ z ^ charExp p q z x = x ^ ((q - 1) / p) := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpow : (x ^ ((q - 1) / p)) ^ p = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd]
    exact ZMod.pow_card_sub_one_eq_one hx
  have hex : ∃ e < p, z ^ e = x ^ ((q - 1) / p) := by
    obtain ⟨e, he, hze⟩ := hz.eq_pow_of_pow_eq_one hpow
    exact ⟨e, he, hze⟩
  unfold charExp
  rw [dif_pos hex]
  exact Nat.find_spec hex

private lemma charExp_one {p q : ℕ} (hp : p.Prime) {z : ZMod q} :
    charExp p q z 1 = 0 := by
  have hex : ∃ e < p, z ^ e = (1 : ZMod q) ^ ((q - 1) / p) :=
    ⟨0, hp.pos, by simp⟩
  unfold charExp
  rw [dif_pos hex]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex ⟨hp.pos, by simp⟩)

private lemma zeta_pow_mod {A : Type*} [CommMonoid A] {ζ : A} {p : ℕ}
    (hζ : ζ ^ p = 1) (n : ℕ) : ζ ^ (n % p) = ζ ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hζ, one_pow, mul_one]

private lemma zeta_charExp_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hdvd : p ∣ q - 1)
    {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {A : Type*} [CommMonoid A] {ζ : A} (hζ : ζ ^ p = 1)
    {x y : ZMod q} (hx : x ≠ 0) (hy : y ≠ 0) :
    ζ ^ charExp p q z (x * y) = ζ ^ charExp p q z x * ζ ^ charExp p q z y := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  obtain ⟨h1, e1⟩ := charExp_spec hp hq hdvd hz hx
  obtain ⟨h2, e2⟩ := charExp_spec hp hq hdvd hz hy
  obtain ⟨h12, e12⟩ := charExp_spec hp hq hdvd hz hxy
  have hzeq : z ^ charExp p q z (x * y) = z ^ ((charExp p q z x + charExp p q z y) % p) := by
    rw [zeta_pow_mod hz.pow_eq_one, pow_add, e1, e2, e12, mul_pow]
  have heq : charExp p q z (x * y) = (charExp p q z x + charExp p q z y) % p :=
    hz.pow_inj h12 (Nat.mod_lt _ hp.pos) hzeq
  rw [heq, zeta_pow_mod hζ, pow_add]

private lemma zeta_charExp_inv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hdvd : p ∣ q - 1)
    {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {A : Type*} [CommRing A] [IsDomain A] {ζ : A} (hζ : IsPrimitiveRoot ζ p)
    {x : ZMod q} (hx : x ≠ 0) (b : ℕ) (hb : b ≤ p) :
    ζ ^ ((p - b) * charExp p q z x) = ζ ^ (b * charExp p q z x⁻¹) := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinv_ne : x⁻¹ ≠ 0 := inv_ne_zero hx
  have h1 : ζ ^ charExp p q z x * ζ ^ charExp p q z x⁻¹ = 1 := by
    rw [← zeta_charExp_mul hp hq hdvd hz hζ.pow_eq_one hx hinv_ne, mul_inv_cancel₀ hx,
      charExp_one hp, pow_zero]
  have h2 : ζ ^ (b * charExp p q z x) * ζ ^ (b * charExp p q z x⁻¹) = 1 := by
    rw [mul_comm b (charExp p q z x), mul_comm b (charExp p q z x⁻¹), pow_mul, pow_mul, ← mul_pow,
      h1, one_pow]
  have h3 : ζ ^ (b * charExp p q z x) * ζ ^ ((p - b) * charExp p q z x) = 1 := by
    rw [← pow_add, ← add_mul, Nat.add_sub_of_le hb, pow_mul, hζ.pow_eq_one, one_pow]
  have hne : ζ ^ (b * charExp p q z x) ≠ 0 := pow_ne_zero _ (hζ.ne_zero hp.ne_zero)
  exact mul_left_cancel₀ hne (h3.trans h2.symm)

private lemma sum_char_pow_eq_neg_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hdvd : p ∣ q - 1)
    {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {A : Type*} [CommRing A] [IsDomain A] {ζ : A} (hζ : IsPrimitiveRoot ζ p)
    {r : ℕ} (hr : ¬ p ∣ r) :
    letI : Fact q.Prime := ⟨hq⟩
    ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ x ≠ 1),
      (ζ ^ charExp p q z x) ^ r = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hg_ne : (g : ZMod q) ≠ 0 := Units.ne_zero g
  obtain ⟨hglt, hgspec⟩ := charExp_spec hp hq hdvd hz hg_ne
  have hg_pos : charExp p q z (g : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hgspec
    have h1 : g ^ ((q - 1) / p) = 1 := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hgspec.symm
    have hdiv : orderOf g ∣ (q - 1) / p := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdiv
    have hpos : 0 < (q - 1) / p := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdvd) hp.pos
    have hle : q - 1 ≤ (q - 1) / p := Nat.le_of_dvd hpos hdiv
    have hlt : (q - 1) / p < q - 1 := Nat.div_lt_self (Nat.sub_pos_of_lt hq.one_lt) hp.one_lt
    omega
  have hg_ndvd : ¬ p ∣ r * charExp p q z (g : ZMod q) := by
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hr h1
    · exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hg_pos) hglt h2
  have hc_ne : (ζ ^ charExp p q z (g : ZMod q)) ^ r ≠ 1 := by
    rw [← pow_mul, mul_comm]
    intro h1
    exact hg_ndvd (hζ.dvd_of_pow_eq_one _ h1)
  set S0 : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ 0)
  have hsum0 : ∑ x ∈ S0, (ζ ^ charExp p q z x) ^ r = 0 := by
    have hshift :
        (ζ ^ charExp p q z (g : ZMod q)) ^ r * ∑ x ∈ S0, (ζ ^ charExp p q z x) ^ r =
          ∑ x ∈ S0, (ζ ^ charExp p q z x) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => (g : ZMod q) * x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact mul_ne_zero hg_ne hx
      · intro x₁ _ x₂ _ heq
        exact mul_left_cancel₀ hg_ne heq
      · intro y hy
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(g : ZMod q)⁻¹ * y, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hg_ne, one_mul]⟩
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact mul_ne_zero (inv_ne_zero hg_ne) hy
      · intro x hx
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [← mul_pow, ← zeta_charExp_mul hp hq hdvd hz hζ.pow_eq_one hg_ne hx]
    have hmul : ((ζ ^ charExp p q z (g : ZMod q)) ^ r - 1) * ∑ x ∈ S0, (ζ ^ charExp p q z x) ^ r = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc_ne)
  have hsplit : S0 = insert 1 ((Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ x ≠ 1)) := by
    ext x
    simp only [S0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp [hx1]
  have h1not : (1 : ZMod q) ∉ (Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ x ≠ 1) := by
    simp
  rw [hsplit, Finset.sum_insert h1not, charExp_one hp, pow_zero, one_pow] at hsum0
  exact eq_neg_of_add_eq_zero_right hsum0

private lemma jacobiSum_eq_filter {p q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    {z : ZMod q} {A : Type*} [CommRing A] (ζ : A) (a b : ℕ) :
    letI : Fact q.Prime := ⟨hq⟩
    ∑ x ∈ Finset.Icc 2 (q - 1),
      ζ ^ (b * charExp p q z (x : ZMod q) + a * b * charExp p q z (1 - (x : ZMod q))) =
    ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ x ≠ 1),
      ζ ^ (b * charExp p q z x + a * b * charExp p q z (1 - x)) := by
  have : Fact q.Prime := ⟨hq⟩
  refine Finset.sum_bij (fun x _ => (x : ZMod q)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rw [Finset.mem_Icc] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h0
      have hd : q ∣ x := (ZMod.natCast_eq_zero_iff x q).mp h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
    · intro h1
      have hmod : x % q = 1 % q := (ZMod.natCast_eq_natCast_iff' x 1 q).mp (by simpa using h1)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_Icc] at hx₁ hx₂
    have hmod : x₁ % q = x₂ % q := (ZMod.natCast_eq_natCast_iff' x₁ x₂ q).mp heq
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hval_lt : y.val < q := ZMod.val_lt y
    have hne0 : y.val ≠ 0 := by
      intro h0
      apply hy.1
      rw [← ZMod.natCast_zmod_val y, h0, Nat.cast_zero]
    have hne1 : y.val ≠ 1 := by
      intro h1
      apply hy.2
      rw [← ZMod.natCast_zmod_val y, h1, Nat.cast_one]
    exact ⟨y.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ZMod.natCast_zmod_val y⟩

private lemma jacobiSum_mul_conj {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hdvd : p ∣ q - 1)
    {z : ZMod q} (hz : IsPrimitiveRoot z p)
    {A : Type*} [CommRing A] [IsDomain A] {ζ : A} (hζ : IsPrimitiveRoot ζ p)
    {a b : ℕ} (ha : a ∈ Finset.Icc 1 (p - 2)) (hb : b ∈ Finset.Icc 1 (p - 1)) :
    (∑ x ∈ Finset.Icc 2 (q - 1),
      ζ ^ (b * charExp p q z (x : ZMod q) + a * b * charExp p q z (1 - (x : ZMod q)))) *
    (∑ x ∈ Finset.Icc 2 (q - 1),
      ζ ^ ((p - b) * charExp p q z (x : ZMod q) + a * (p - b) * charExp p q z (1 - (x : ZMod q)))) =
    (q : A) := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Finset.mem_Icc] at ha hb
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
  have hq3 : 3 ≤ q := by
    have hle : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdvd
    omega
  rw [jacobiSum_eq_filter hq hq3 ζ a b, jacobiSum_eq_filter hq hq3 ζ a (p - b)]
  set T : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ x ≠ 1)
  have hconj :
      ∑ y ∈ T, ζ ^ ((p - b) * charExp p q z y + a * (p - b) * charExp p q z (1 - y)) =
        ∑ y ∈ T, (ζ ^ charExp p q z y⁻¹) ^ b * (ζ ^ charExp p q z (1 - y)⁻¹) ^ (a * b) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have h1y : (1 - y : ZMod q) ≠ 0 := sub_ne_zero.mpr hy.2.symm
    have h1 := zeta_charExp_inv hp hq hdvd hz hζ hy.1 b (by omega)
    have h2 := zeta_charExp_inv hp hq hdvd hz hζ h1y b (by omega)
    calc
      ζ ^ ((p - b) * charExp p q z y + a * (p - b) * charExp p q z (1 - y))
        = ζ ^ ((p - b) * charExp p q z y) * (ζ ^ ((p - b) * charExp p q z (1 - y))) ^ a := by
          rw [pow_add, ← pow_mul]; congr 2; ring
      _ = ζ ^ (b * charExp p q z y⁻¹) * (ζ ^ (b * charExp p q z (1 - y)⁻¹)) ^ a := by
          rw [h1, h2]
      _ = (ζ ^ charExp p q z y⁻¹) ^ b * (ζ ^ charExp p q z (1 - y)⁻¹) ^ (a * b) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 2 <;> ring
  have hfirst :
      ∑ x ∈ T, ζ ^ (b * charExp p q z x + a * b * charExp p q z (1 - x)) =
        ∑ x ∈ T, (ζ ^ charExp p q z x) ^ b * (ζ ^ charExp p q z (1 - x)) ^ (a * b) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_add, ← pow_mul, ← pow_mul, mul_comm b, mul_comm (a * b)]
  rw [hfirst, hconj, Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm :
      ∑ xy ∈ T ×ˢ T,
          ((ζ ^ charExp p q z xy.1) ^ b * (ζ ^ charExp p q z (1 - xy.1)) ^ (a * b)) *
          ((ζ ^ charExp p q z xy.2⁻¹) ^ b * (ζ ^ charExp p q z (1 - xy.2)⁻¹) ^ (a * b)) =
        ∑ xy ∈ T ×ˢ T,
          (ζ ^ charExp p q z (xy.1 * xy.2⁻¹)) ^ b *
          (ζ ^ charExp p q z ((1 - xy.1) * (1 - xy.2)⁻¹)) ^ (a * b) := by
    refine Finset.sum_congr rfl fun xy hxy => ?_
    rw [Finset.mem_product] at hxy
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have h1x : (1 - xy.1 : ZMod q) ≠ 0 := sub_ne_zero.mpr hxy.1.2.symm
    have h1y : (1 - xy.2 : ZMod q) ≠ 0 := sub_ne_zero.mpr hxy.2.2.symm
    rw [zeta_charExp_mul hp hq hdvd hz hζ.pow_eq_one hxy.1.1 (inv_ne_zero hxy.2.1),
      zeta_charExp_mul hp hq hdvd hz hζ.pow_eq_one h1x (inv_ne_zero h1y), mul_pow, mul_pow]
    ring
  rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not (T ×ˢ T) (fun xy => xy.1 = xy.2)]
  have hdiag :
      ∑ xy ∈ (T ×ˢ T).filter (fun xy => xy.1 = xy.2),
          (ζ ^ charExp p q z (xy.1 * xy.2⁻¹)) ^ b *
          (ζ ^ charExp p q z ((1 - xy.1) * (1 - xy.2)⁻¹)) ^ (a * b) =
        ((q - 2 : ℕ) : A) := by
    have h1 : ∀ xy ∈ (T ×ˢ T).filter (fun xy => xy.1 = xy.2),
        (ζ ^ charExp p q z (xy.1 * xy.2⁻¹)) ^ b *
        (ζ ^ charExp p q z ((1 - xy.1) * (1 - xy.2)⁻¹)) ^ (a * b) = 1 := by
      intro xy hxy
      rw [Finset.mem_filter, Finset.mem_product] at hxy
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      rw [hxy.2, mul_inv_cancel₀ hxy.1.2.1,
        mul_inv_cancel₀ (sub_ne_zero.mpr hxy.1.2.2.symm), charExp_one hp, pow_zero, one_pow,
        one_pow, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_diag : ((T ×ˢ T).filter (fun xy => xy.1 = xy.2)).card = T.card := by
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy hxy; exact (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
      · intro xy₁ h₁ xy₂ h₂ heq
        have e1 := (Finset.mem_filter.mp h₁).2
        have e2 := (Finset.mem_filter.mp h₂).2
        ext
        · exact heq
        · rw [← e1, ← e2, heq]
      · intro x hx
        exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hcard_T : T.card = q - 2 := by
      have hcard_Icc : (Finset.Icc 2 (q - 1)).card = q - 2 := by rw [Nat.card_Icc]; omega
      rw [← hcard_Icc]
      symm
      refine Finset.card_bij (fun x _ => (x : ZMod q)) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_Icc] at hx
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h0 => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff x q).mp h0),
          fun h1 => by
            have hm := (ZMod.natCast_eq_natCast_iff' x 1 q).mp (by simpa using h1)
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_Icc] at hx₁ hx₂
        have hm := (ZMod.natCast_eq_natCast_iff' x₁ x₂ q).mp heq
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      · intro y hy
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hlt := ZMod.val_lt y
        have h0 : y.val ≠ 0 := fun h => hy.1 (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_zero])
        have h1 : y.val ≠ 1 := fun h => hy.2 (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_one])
        exact ⟨y.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ZMod.natCast_zmod_val y⟩
    rw [hcard_diag, hcard_T]
  have hoff :
      ∑ xy ∈ (T ×ˢ T).filter (fun xy => ¬ xy.1 = xy.2),
          (ζ ^ charExp p q z (xy.1 * xy.2⁻¹)) ^ b *
          (ζ ^ charExp p q z ((1 - xy.1) * (1 - xy.2)⁻¹)) ^ (a * b) =
        ∑ uv ∈ (T ×ˢ T).filter (fun uv => ¬ uv.1 = uv.2),
          (ζ ^ charExp p q z uv.1) ^ b * (ζ ^ charExp p q z uv.2) ^ (a * b) := by
    refine Finset.sum_bij (fun xy _ => (xy.1 * xy.2⁻¹, (1 - xy.1) * (1 - xy.2)⁻¹)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro xy hxy
      rw [Finset.mem_filter, Finset.mem_product] at hxy ⊢
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      have h1x : (1 - xy.1 : ZMod q) ≠ 0 := sub_ne_zero.mpr hxy.1.1.2.symm
      have h1y : (1 - xy.2 : ZMod q) ≠ 0 := sub_ne_zero.mpr hxy.1.2.2.symm
      refine ⟨⟨⟨mul_ne_zero hxy.1.1.1 (inv_ne_zero hxy.1.2.1), ?_⟩,
        ⟨mul_ne_zero h1x (inv_ne_zero h1y), ?_⟩⟩, ?_⟩
      · intro h1; apply hxy.2
        have := congrArg (· * xy.2) h1
        simpa [inv_mul_cancel_right₀ hxy.1.2.1] using this
      · intro h1; apply hxy.2
        have := congrArg (· * (1 - xy.2)) h1
        rw [inv_mul_cancel_right₀ h1y, one_mul] at this
        have hsub : xy.1 = xy.2 := by linear_combination -this
        exact hsub
      · intro heq; apply hxy.2
        have := congrArg (· * (xy.2 * (1 - xy.2))) heq
        have h1 : xy.1 * xy.2⁻¹ * (xy.2 * (1 - xy.2)) = xy.1 * (1 - xy.2) := by
          field_simp [hxy.1.2.1]
        have h2 : (1 - xy.1) * (1 - xy.2)⁻¹ * (xy.2 * (1 - xy.2)) = (1 - xy.1) * xy.2 := by
          field_simp [h1y]
        rw [h1, h2] at this
        linear_combination this
    · intro xy₁ h₁ xy₂ h₂ heq
      rw [Finset.mem_filter, Finset.mem_product] at h₁ h₂
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have h1y₁ : (1 - xy₁.2 : ZMod q) ≠ 0 := sub_ne_zero.mpr h₁.1.2.2.symm
      have h1y₂ : (1 - xy₂.2 : ZMod q) ≠ 0 := sub_ne_zero.mpr h₂.1.2.2.symm
      have hu : xy₁.1 * xy₁.2⁻¹ = xy₂.1 * xy₂.2⁻¹ := congrArg Prod.fst heq
      have hv : (1 - xy₁.1) * (1 - xy₁.2)⁻¹ = (1 - xy₂.1) * (1 - xy₂.2)⁻¹ := congrArg Prod.snd heq
      set u := xy₁.1 * xy₁.2⁻¹
      set v := (1 - xy₁.1) * (1 - xy₁.2)⁻¹
      have hvu : v - u ≠ 0 := by
        intro h0
        have huv : u = v := (sub_eq_zero.mp h0).symm
        have := congrArg (· * (xy₁.2 * (1 - xy₁.2))) huv
        have e1 : u * (xy₁.2 * (1 - xy₁.2)) = xy₁.1 * (1 - xy₁.2) := by simp only [u]; field_simp [h₁.1.2.1]
        have e2 : v * (xy₁.2 * (1 - xy₁.2)) = (1 - xy₁.1) * xy₁.2 := by simp only [v]; field_simp [h1y₁]
        rw [e1, e2] at this
        exact h₁.2 (by linear_combination this)
      have hy₁_eq : (v - u) * xy₁.2 = v - 1 := by
        have hx₁ : xy₁.1 = u * xy₁.2 := by simp only [u]; field_simp [h₁.1.2.1]
        have h1x₁ : 1 - xy₁.1 = v * (1 - xy₁.2) := by simp only [v]; field_simp [h1y₁]
        linear_combination hx₁ + h1x₁
      have hy₂_eq : (v - u) * xy₂.2 = v - 1 := by
        have hx₂ : xy₂.1 = u * xy₂.2 := by rw [hu]; field_simp [h₂.1.2.1]
        have h1x₂ : 1 - xy₂.1 = v * (1 - xy₂.2) := by rw [hv]; field_simp [h1y₂]
        linear_combination hx₂ + h1x₂
      have hy_eq : xy₁.2 = xy₂.2 := mul_left_cancel₀ hvu (hy₁_eq.trans hy₂_eq.symm)
      have hx_eq : xy₁.1 = xy₂.1 := by
        have hx₁ : xy₁.1 = u * xy₁.2 := by simp only [u]; field_simp [h₁.1.2.1]
        have hx₂ : xy₂.1 = u * xy₂.2 := by rw [hu]; field_simp [h₂.1.2.1]
        rw [hx₁, hx₂, hy_eq]
      exact Prod.ext hx_eq hy_eq
    · intro uv huv
      rw [Finset.mem_filter, Finset.mem_product] at huv
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      have hvu : uv.2 - uv.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm huv.2)
      have hv1 : uv.2 - 1 ≠ 0 := sub_ne_zero.mpr huv.1.2.2
      have h1u : 1 - uv.1 ≠ 0 := sub_ne_zero.mpr huv.1.1.2.symm
      set y := (uv.2 - 1) * (uv.2 - uv.1)⁻¹
      set x := uv.1 * y
      have hy0 : y ≠ 0 := mul_ne_zero hv1 (inv_ne_zero hvu)
      have h1y : 1 - y = (1 - uv.1) * (uv.2 - uv.1)⁻¹ := by
        simp only [y]; field_simp [hvu]; ring
      have hy1 : y ≠ 1 := by
        intro h; have : 1 - y = 0 := by rw [h, sub_self]
        rw [h1y] at this
        exact mul_ne_zero h1u (inv_ne_zero hvu) this
      have hx0 : x ≠ 0 := mul_ne_zero huv.1.1.1 hy0
      have h1x : 1 - x = uv.2 * (1 - uv.1) * (uv.2 - uv.1)⁻¹ := by
        simp only [x, y]; field_simp [hvu]; ring
      have hx1 : x ≠ 1 := by
        intro h; have : 1 - x = 0 := by rw [h, sub_self]
        rw [h1x] at this
        exact mul_ne_zero (mul_ne_zero huv.1.2.1 h1u) (inv_ne_zero hvu) this
      have hxy : x ≠ y := by
        intro h; apply huv.1.1.2
        have : uv.1 * y = 1 * y := by rw [one_mul]; exact h
        exact mul_right_cancel₀ hy0 this
      refine ⟨(x, y), ?_, Prod.ext ?_ ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
      · simp only [x]; field_simp [hy0]
      · rw [h1x, h1y]; field_simp [hvu, h1u]
  have hoff_eval :
      ∑ uv ∈ (T ×ˢ T).filter (fun uv => ¬ uv.1 = uv.2),
          (ζ ^ charExp p q z uv.1) ^ b * (ζ ^ charExp p q z uv.2) ^ (a * b) = 2 := by
    have hsplit_off :
        (∑ uv ∈ (T ×ˢ T).filter (fun uv => uv.1 = uv.2),
          (ζ ^ charExp p q z uv.1) ^ b * (ζ ^ charExp p q z uv.2) ^ (a * b)) +
        (∑ uv ∈ (T ×ˢ T).filter (fun uv => ¬ uv.1 = uv.2),
          (ζ ^ charExp p q z uv.1) ^ b * (ζ ^ charExp p q z uv.2) ^ (a * b)) =
        (∑ u ∈ T, (ζ ^ charExp p q z u) ^ b) * (∑ v ∈ T, (ζ ^ charExp p q z v) ^ (a * b)) := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_mul_sum, Finset.sum_product]
    have hdiag2 :
        ∑ uv ∈ (T ×ˢ T).filter (fun uv => uv.1 = uv.2),
          (ζ ^ charExp p q z uv.1) ^ b * (ζ ^ charExp p q z uv.2) ^ (a * b) =
        ∑ u ∈ T, (ζ ^ charExp p q z u) ^ ((1 + a) * b) := by
      refine Finset.sum_bij (fun uv _ => uv.1) ?_ ?_ ?_ ?_
      · intro uv huv; exact (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
      · intro uv₁ h₁ uv₂ h₂ heq
        ext
        · exact heq
        · rw [← (Finset.mem_filter.mp h₁).2, ← (Finset.mem_filter.mp h₂).2, heq]
      · intro u hu; exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
      · intro uv huv
        rw [← (Finset.mem_filter.mp huv).2, ← pow_add, show b + a * b = (1 + a) * b by ring]
    have hnb : ¬ p ∣ b := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hna : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hn1a : ¬ p ∣ 1 + a := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hnab : ¬ p ∣ a * b := fun h => (hp.dvd_mul.mp h).elim hna hnb
    have hn1ab : ¬ p ∣ (1 + a) * b := fun h => (hp.dvd_mul.mp h).elim hn1a hnb
    have hs1 := sum_char_pow_eq_neg_one hp hq hdvd hz hζ hnb
    have hs2 := sum_char_pow_eq_neg_one hp hq hdvd hz hζ hnab
    have hs3 := sum_char_pow_eq_neg_one hp hq hdvd hz hζ hn1ab
    rw [hdiag2, hs1, hs2, hs3] at hsplit_off
    linear_combination hsplit_off
  rw [hdiag, hoff, hoff_eval]
  have : ((q - 2 : ℕ) : A) + 2 = ((q - 2 + 2 : ℕ) : A) := by push_cast; rfl
  rw [this, Nat.sub_add_cancel (by omega)]

private lemma sum_pow_zmod_eq_zero {q N : ℕ} (hq : q.Prime) (hN1 : 1 ≤ N) (hN2 : N < q - 1) :
    letI : Fact q.Prime := ⟨hq⟩
    ∑ x : ZMod q, x ^ N = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hgN : (g : ZMod q) ^ N ≠ 1 := by
    intro h1
    have h1' : g ^ N = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h1)
    have hd : orderOf g ∣ N := orderOf_dvd_of_pow_eq_one h1'
    rw [hord] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hg_ne : (g : ZMod q) ≠ 0 := Units.ne_zero g
  have hshift : (g : ZMod q) ^ N * ∑ x : ZMod q, x ^ N = ∑ x : ZMod q, x ^ N := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => (g : ZMod q) * x) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ _ x₂ _ heq; exact mul_left_cancel₀ hg_ne heq
    · intro y _; exact ⟨(g : ZMod q)⁻¹ * y, Finset.mem_univ _, by rw [← mul_assoc, mul_inv_cancel₀ hg_ne, one_mul]⟩
    · intro x _; rw [mul_pow]
  have hmul : ((g : ZMod q) ^ N - 1) * ∑ x : ZMod q, x ^ N = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hgN)

private lemma mod_sub_of_sum_dvd {p x y : ℕ} (hx : x < p) (hy : y < p) (hy0 : 0 < y)
    (h : (x + y) % p = 0) : x = p - y := by
  have hx0 : 0 < x := by
    by_contra h0
    have : x = 0 := by omega
    rw [this, zero_add, Nat.mod_eq_of_lt hy] at h
    omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
  rcases k with _ | _ | k
  · omega
  · omega
  · have : 2 * p ≤ p * (k + 2) := by
      calc 2 * p = p * 2 := by ring
        _ ≤ p * (k + 2) := Nat.mul_le_mul_left p (by omega)
    have hk' : x + y = p * (k + 2) := by simpa only [Nat.add_assoc] using hk
    omega

private lemma stickelbergerExp_bounds {p a b t : ℕ} (hp : p.Prime)
    (ha : a ∈ Finset.Icc 1 (p - 2)) (hb : b ∈ Finset.Icc 1 (p - 1))
    (ht : t ∈ Finset.Icc 1 (p - 1)) :
    let e1 := ((1 + a) * ((b * t) % p)) / p - (a * ((b * t) % p)) / p
    let e2 := ((1 + a) * (((p - b) * t) % p)) / p - (a * (((p - b) * t) % p)) / p
    e1 + e2 = 1 ∧
      (e1 = 1 ↔ (b * (p - t)) % p + (a * b * (p - t)) % p < p) := by
  rw [Finset.mem_Icc] at ha hb ht
  set w := (b * t) % p
  have hw_pos : 1 ≤ w := by
    by_contra h0
    have hd : p ∣ b * t := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2
  have hw_lt : w < p := Nat.mod_lt _ hp.pos
  have haw_pos : 1 ≤ (a * w) % p := by
    by_contra h0
    have hd : p ∣ a * w := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
    · exact Nat.not_dvd_of_pos_of_lt (by omega) hw_lt h2
  have haw_lt : (a * w) % p < p := Nat.mod_lt _ hp.pos
  have h1aw_ne : w + (a * w) % p ≠ p := by
    intro heq
    have hdiv : p ∣ (1 + a) * w := by
      have h1 : (1 + a) * w = w + a * w := by ring
      rw [h1, ← Nat.mod_add_div (a * w) p, ← add_assoc, heq]
      exact ⟨1 + (a * w) / p, by ring⟩
    rcases hp.dvd_mul.mp hdiv with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
    · exact Nat.not_dvd_of_pos_of_lt (by omega) hw_lt h2
  have he1_eq : ((1 + a) * w) / p - (a * w) / p = (w + (a * w) % p) / p := by
    have h1 : (1 + a) * w = (w + (a * w) % p) + p * ((a * w) / p) := by
      have := Nat.mod_add_div (a * w) p
      linarith
    rw [h1, Nat.add_mul_div_left _ _ hp.pos, Nat.add_sub_cancel]
  have hpb_mod : ((p - b) * t) % p = p - w := by
    apply mod_sub_of_sum_dvd (Nat.mod_lt _ hp.pos) hw_lt (by omega)
    have hsum : (p - b) * t + b * t = p * t := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h1 : ((p - b) * t + b * t) % p = 0 := by rw [hsum]; exact Nat.mul_mod_right p t
    rw [Nat.add_mod] at h1
    exact h1
  have ha_pw_mod : (a * (p - w)) % p = p - (a * w) % p := by
    apply mod_sub_of_sum_dvd (Nat.mod_lt _ hp.pos) haw_lt (by omega)
    have hsum : a * (p - w) + a * w = p * a := by
      rw [← mul_add, Nat.sub_add_cancel hw_lt.le, mul_comm]
    have h1 : (a * (p - w) + a * w) % p = 0 := by rw [hsum]; exact Nat.mul_mod_right p a
    rw [Nat.add_mod] at h1
    exact h1
  have he2_eq : ((1 + a) * (p - w)) / p - (a * (p - w)) / p = ((p - w) + (p - (a * w) % p)) / p := by
    have h1 : (1 + a) * (p - w) = ((p - w) + (a * (p - w)) % p) + p * ((a * (p - w)) / p) := by
      have := Nat.mod_add_div (a * (p - w)) p
      linarith
    rw [h1, Nat.add_mul_div_left _ _ hp.pos, Nat.add_sub_cancel, ha_pw_mod]
  have hu_eq : (b * (p - t)) % p = p - w := by
    apply mod_sub_of_sum_dvd (Nat.mod_lt _ hp.pos) hw_lt (by omega)
    have hsum : b * (p - t) + b * t = p * b := by
      rw [← mul_add, Nat.sub_add_cancel (by omega), mul_comm]
    have h1 : (b * (p - t) + b * t) % p = 0 := by rw [hsum]; exact Nat.mul_mod_right p b
    rw [Nat.add_mod] at h1
    exact h1
  have hv_eq : (a * b * (p - t)) % p = p - (a * w) % p := by
    rw [mul_assoc, Nat.mul_mod, hu_eq, ← Nat.mod_eq_of_lt (by omega : p - w < p), ← Nat.mul_mod,
      ha_pw_mod]
  dsimp only
  rw [hpb_mod, he1_eq, he2_eq, hu_eq, hv_eq]
  by_cases hbig : p < w + (a * w) % p
  · have hd1 : (w + (a * w) % p) / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hd2 : ((p - w) + (p - (a * w) % p)) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hd1, hd2]
    exact ⟨rfl, ⟨fun _ => by omega, fun _ => rfl⟩⟩
  · have hd1 : (w + (a * w) % p) / p = 0 := Nat.div_eq_of_lt (by omega)
    have hd2 : ((p - w) + (p - (a * w) % p)) / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hd1, hd2]
    exact ⟨rfl, ⟨fun h => by omega, fun h => by omega⟩⟩

end OMA.P_mo_223834_R1_H2

theorem OMA.solution : OMA.R_mo_223834_R1.H2 := by
  intro p hp hp_odd ζ hζ q hq hdvd z hz a ha
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let A := RingOfIntegers (CyclotomicField p ℚ)
  let K := CyclotomicField p ℚ
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.out.two_le; omega
  have hq3 : 3 ≤ q := by
    have hle : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdvd
    omega
  -- Construct integral power basis of A generated by ζ
  have hζK : IsPrimitiveRoot (ζ : K) p := hζ.map_of_injective RingOfIntegers.coe_injective
  have hζK1 : IsPrimitiveRoot (ζ : K) (p ^ 1) := by simpa only [pow_one] using hζK
  have : IsCyclotomicExtension {p ^ 1} ℚ K := by
    rw [pow_one]; exact CyclotomicField.isCyclotomicExtension p ℚ
  let pb : PowerBasis ℤ A := hζK1.integralPowerBasisOfPrimePow
  have hdim : pb.dim = p - 1 := by
    rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim, pow_one, Nat.totient_prime hp.out]
  have hgen : pb.gen = ζ := by
    rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen]; exact Subtype.ext rfl
  have hminpoly : minpoly ℤ pb.gen = cyclotomic p ℤ := by
    rw [hgen]
    have hinj : Function.Injective (IsScalarTower.toAlgHom ℤ A K) := RingOfIntegers.coe_injective
    have heq : minpoly ℤ (ζ : K) = minpoly ℤ ζ :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ A K) hinj ζ
    rw [← heq]
    exact (Polynomial.cyclotomic_eq_minpoly hζK hp.out.pos).symm
  -- Build ring homs phi_t : A ->+* ZMod q sending ζ to z ^ (p - t)
  have hroot : ∀ t : ℕ, t ∈ Finset.Icc 1 (p - 1) →
      aeval (z ^ (p - t)) (minpoly ℤ pb.gen) = 0 := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [hminpoly, cyclotomic_prime]
    simp only [map_sum, map_pow, aeval_X]
    have hcop : Nat.Coprime (p - t) p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hzt : IsPrimitiveRoot (z ^ (p - t)) p := hz.pow_of_coprime (p - t) hcop
    exact hzt.geom_sum_eq_zero hp.out.one_lt
  let phi : ℕ → (A →+* ZMod q) := fun t =>
    if ht : t ∈ Finset.Icc 1 (p - 1) then
      (pb.lift (z ^ (p - t)) (hroot t ht)).toRingHom
    else
      (pb.lift z (by
        have h1 : p - 1 ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        simpa only [show p - (p - 1) = 1 by omega, pow_one] using hroot (p - 1) h1)).toRingHom
  have hphi_zeta : ∀ t ∈ Finset.Icc 1 (p - 1), phi t ζ = z ^ (p - t) := by
    intro t ht
    simp only [phi, dif_pos ht, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [← hgen, pb.lift_gen]
  let Q : ℕ → Ideal A := fun t => RingHom.ker (phi t)
  have hphi_surj : ∀ t, Function.Surjective (phi t) := by
    intro t y
    exact ⟨(y.val : A), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hQ_max : ∀ t, (Q t).IsMaximal := fun t =>
    RingHom.ker_isMaximal_of_surjective (phi t) (hphi_surj t)
  have hQ_ne : ∀ t₁ ∈ Finset.Icc 1 (p - 1), ∀ t₂ ∈ Finset.Icc 1 (p - 1), t₁ ≠ t₂ → Q t₁ ≠ Q t₂ := by
    intro t₁ ht₁ t₂ ht₂ hne heq
    have hmem : ζ - ((z ^ (p - t₁)).val : A) ∈ Q t₁ := by
      rw [RingHom.mem_ker, map_sub, hphi_zeta t₁ ht₁, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [heq, RingHom.mem_ker, map_sub, hphi_zeta t₂ ht₂, map_natCast, ZMod.natCast_zmod_val,
      sub_eq_zero] at hmem
    rw [Finset.mem_Icc] at ht₁ ht₂
    have he := hz.pow_inj (by omega : p - t₂ < p) (by omega : p - t₁ < p) hmem
    omega
  have hQ_coprime : Set.Pairwise (Finset.Icc 1 (p - 1) : Set ℕ) fun t₁ t₂ => IsCoprime (Q t₁) (Q t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Ideal.isCoprime_iff_sup_eq]
    exact (hQ_max t₁).coprime_of_ne (hQ_max t₂) (hQ_ne t₁ ht₁ t₂ ht₂ hne)
  have hQ_norm : ∀ t, Ideal.absNorm (Q t) = q := by
    intro t
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    let e : A ⧸ Q t ≃+* ZMod q := RingHom.quotientKerEquivOfSurjective (hphi_surj t)
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hq_span : Ideal.span {(q : A)} = ∏ t ∈ Finset.Icc 1 (p - 1), Q t := by
    have hdvd_each : ∀ t ∈ Finset.Icc 1 (p - 1), Q t ∣ Ideal.span {(q : A)} := by
      intro t _
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    have hdvd_prod : (∏ t ∈ Finset.Icc 1 (p - 1), Q t) ∣ Ideal.span {(q : A)} :=
      Finset.prod_dvd_of_coprime hQ_coprime hdvd_each
    obtain ⟨R, hR⟩ := hdvd_prod
    have hnorm := congrArg Ideal.absNorm hR
    rw [Ideal.absNorm_span_natCast, map_mul, map_prod] at hnorm
    have hfinrank : Module.finrank ℤ A = p - 1 := by
      rw [← hdim]
      exact pb.finrank
    have hprod_norm : ∏ t ∈ Finset.Icc 1 (p - 1), Ideal.absNorm (Q t) = q ^ (p - 1) := by
      simp only [hQ_norm, Finset.prod_const, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 by omega]
    rw [hfinrank, hprod_norm] at hnorm
    have hqpow_pos : 0 < q ^ (p - 1) := pow_pos hq.pos _
    have hR1 : Ideal.absNorm R = 1 := by
      have : q ^ (p - 1) * 1 = q ^ (p - 1) * Ideal.absNorm R := by rw [mul_one]; exact hnorm
      exact (mul_left_cancel₀ hqpow_pos.ne' this).symm
    rw [Ideal.absNorm_eq_one_iff.mp hR1, Ideal.mul_top] at hR
    exact hR
  -- Provide Q and prove the ideal factorization for every b in [1, p-1]
  refine ⟨Q, ?_⟩
  let charExpLocal : ZMod q → ℕ := OMA.P_mo_223834_R1_H2.charExp p q z
  have hmem_Q : ∀ b ∈ Finset.Icc 1 (p - 1), ∀ t ∈ Finset.Icc 1 (p - 1),
      ((1 + a) * ((b * t) % p)) / p - (a * ((b * t) % p)) / p = 1 →
      (∑ x ∈ Finset.Icc 2 (q - 1),
        ζ ^ (b * charExpLocal (x : ZMod q) + a * b * charExpLocal (1 - (x : ZMod q)))) ∈ Q t := by
    intro b hb t ht hexp1
    have hlt := (OMA.P_mo_223834_R1_H2.stickelbergerExp_bounds hp.out ha hb ht).2.mp hexp1
    rw [RingHom.mem_ker]
    rw [OMA.P_mo_223834_R1_H2.jacobiSum_eq_filter hq hq3 ζ a b, map_sum]
    set u := (b * (p - t)) % p
    set v := (a * b * (p - t)) % p
    set m := (q - 1) / p
    rw [Finset.mem_Icc] at ha hb ht
    have hu_pos : 1 ≤ u := by
      by_contra h0
      rcases hp.out.dvd_mul.mp (Nat.dvd_of_mod_eq_zero (by omega : u = 0)) with h1 | h2
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2
    have hv_pos : 1 ≤ v := by
      by_contra h0
      rcases hp.out.dvd_mul.mp (Nat.dvd_of_mod_eq_zero (by omega : v = 0)) with h1 | h2
      · rcases hp.out.dvd_mul.mp h1 with h1a | h1b
        · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1a
        · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1b
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdvd) hp.out.pos
    have heval :
        ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ x ≠ 1),
          phi t (ζ ^ (b * charExpLocal x + a * b * charExpLocal (1 - x))) =
        ∑ x : ZMod q, x ^ (u * m) * (1 - x) ^ (v * m) := by
      have hterm : ∀ x ∈ (Finset.univ : Finset (ZMod q)).filter (fun x => x ≠ 0 ∧ x ≠ 1),
          phi t (ζ ^ (b * charExpLocal x + a * b * charExpLocal (1 - x))) =
            x ^ (u * m) * (1 - x) ^ (v * m) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h1x : (1 - x : ZMod q) ≠ 0 := sub_ne_zero.mpr hx.2.symm
        obtain ⟨_, ex1⟩ := OMA.P_mo_223834_R1_H2.charExp_spec hp.out hq hdvd hz hx.1
        obtain ⟨_, ex2⟩ := OMA.P_mo_223834_R1_H2.charExp_spec hp.out hq hdvd hz h1x
        rw [pow_add, map_mul, map_pow, map_pow, hphi_zeta t (Finset.mem_Icc.mpr ht)]
        have hp1 : (z ^ (p - t)) ^ (b * charExpLocal x) = x ^ (u * m) := by
          rw [← pow_mul, show (p - t) * (b * charExpLocal x) = (b * (p - t)) * charExpLocal x by ring,
            pow_mul, ← OMA.P_mo_223834_R1_H2.zeta_pow_mod hz.pow_eq_one (b * (p - t)),
            ← pow_mul, mul_comm u, pow_mul, ex1, ← pow_mul, mul_comm m]
        have hp2 : (z ^ (p - t)) ^ (a * b * charExpLocal (1 - x)) = (1 - x) ^ (v * m) := by
          rw [← pow_mul, show (p - t) * (a * b * charExpLocal (1 - x)) = (a * b * (p - t)) * charExpLocal (1 - x) by ring,
            pow_mul, ← OMA.P_mo_223834_R1_H2.zeta_pow_mod hz.pow_eq_one (a * b * (p - t)),
            ← pow_mul, mul_comm v, pow_mul, ex2, ← pow_mul, mul_comm m]
        rw [hp1, hp2]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x _ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hx
      rcases hx with rfl | rfl
      · rw [zero_pow (by positivity), zero_mul]
      · rw [sub_self, zero_pow (by positivity), mul_zero]
    rw [heval]
    have hbin : ∀ x : ZMod q,
        x ^ (u * m) * (1 - x) ^ (v * m) =
          ∑ j ∈ Finset.range (v * m + 1),
            ((-1 : ZMod q) ^ j * ((v * m).choose j : ZMod q)) * x ^ (u * m + j) := by
      intro x
      rw [sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
      ring
    simp_rw [hbin]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← Finset.mul_sum]
    have hlt_q : u * m + j < q - 1 := by
      have h1 : u * m + j ≤ (u + v) * m := by nlinarith
      have h2 : (u + v) * m < p * m := Nat.mul_lt_mul_of_pos_right hlt hm_pos
      have h3 : p * m = q - 1 := by rw [mul_comm]; exact Nat.div_mul_cancel hdvd
      omega
    rw [OMA.P_mo_223834_R1_H2.sum_pow_zmod_eq_zero hq (by nlinarith) hlt_q, mul_zero]
  intro b hb
  have hpb : p - b ∈ Finset.Icc 1 (p - 1) := by
    rw [Finset.mem_Icc] at hb ⊢; omega
  let e1 : ℕ → ℕ := fun t => ((1 + a) * ((b * t) % p)) / p - (a * ((b * t) % p)) / p
  let e2 : ℕ → ℕ := fun t => ((1 + a) * (((p - b) * t) % p)) / p - (a * (((p - b) * t) % p)) / p
  let I1 : Ideal A := Ideal.span {∑ x ∈ Finset.Icc 2 (q - 1),
    ζ ^ (b * charExpLocal (x : ZMod q) + a * b * charExpLocal (1 - (x : ZMod q)))}
  let I2 : Ideal A := Ideal.span {∑ x ∈ Finset.Icc 2 (q - 1),
    ζ ^ ((p - b) * charExpLocal (x : ZMod q) + a * (p - b) * charExpLocal (1 - (x : ZMod q)))}
  let A1 : Ideal A := ∏ t ∈ Finset.Icc 1 (p - 1), Q t ^ e1 t
  let A2 : Ideal A := ∏ t ∈ Finset.Icc 1 (p - 1), Q t ^ e2 t
  have hA1_dvd : A1 ∣ I1 := by
    have hcop1 : Set.Pairwise (Finset.Icc 1 (p - 1) : Set ℕ) fun t₁ t₂ =>
        IsCoprime (Q t₁ ^ e1 t₁) (Q t₂ ^ e1 t₂) := fun t₁ ht₁ t₂ ht₂ hne =>
      (hQ_coprime ht₁ ht₂ hne).pow
    refine Finset.prod_dvd_of_coprime hcop1 fun t ht => ?_
    have hsum1 := (OMA.P_mo_223834_R1_H2.stickelbergerExp_bounds hp.out ha hb ht).1
    have h01 : e1 t = 0 ∨ e1 t = 1 := by dsimp only [e1] at *; omega
    rcases h01 with h0 | h1
    · rw [h0, pow_zero, Ideal.one_eq_top, Ideal.dvd_iff_le]; exact le_top
    · rw [h1, pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hmem_Q b hb t ht h1
  have hA2_dvd : A2 ∣ I2 := by
    have hcop2 : Set.Pairwise (Finset.Icc 1 (p - 1) : Set ℕ) fun t₁ t₂ =>
        IsCoprime (Q t₁ ^ e2 t₁) (Q t₂ ^ e2 t₂) := fun t₁ ht₁ t₂ ht₂ hne =>
      (hQ_coprime ht₁ ht₂ hne).pow
    refine Finset.prod_dvd_of_coprime hcop2 fun t ht => ?_
    have hsum1 := (OMA.P_mo_223834_R1_H2.stickelbergerExp_bounds hp.out ha hb ht).1
    have h01 : e2 t = 0 ∨ e2 t = 1 := by dsimp only [e2] at *; omega
    rcases h01 with h0 | h1
    · rw [h0, pow_zero, Ideal.one_eq_top, Ideal.dvd_iff_le]; exact le_top
    · rw [h1, pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hmem_Q (p - b) hpb t ht h1
  obtain ⟨R1, hR1⟩ := hA1_dvd
  obtain ⟨R2, hR2⟩ := hA2_dvd
  have hA12 : A1 * A2 = Ideal.span {(q : A)} := by
    rw [hq_span]
    simp only [A1, A2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [← pow_add, (OMA.P_mo_223834_R1_H2.stickelbergerExp_bounds hp.out ha hb ht).1, pow_one]
  have hI12 : I1 * I2 = Ideal.span {(q : A)} := by
    simp only [I1, I2, Ideal.span_singleton_mul_span_singleton]
    rw [OMA.P_mo_223834_R1_H2.jacobiSum_mul_conj hp.out hp_odd hq hdvd hz hζ ha hb]
  have heq : Ideal.span {(q : A)} = Ideal.span {(q : A)} * (R1 * R2) := by
    calc Ideal.span {(q : A)} = I1 * I2 := hI12.symm
      _ = (A1 * R1) * (A2 * R2) := by rw [hR1, hR2]
      _ = (A1 * A2) * (R1 * R2) := by ring
      _ = Ideal.span {(q : A)} * (R1 * R2) := by rw [hA12]
  have hnorm := congrArg Ideal.absNorm heq
  rw [map_mul, map_mul, Ideal.absNorm_span_natCast] at hnorm
  have hqpow_pos : 0 < q ^ Module.finrank ℤ A := pow_pos hq.pos _
  have hR12 : Ideal.absNorm R1 * Ideal.absNorm R2 = 1 := by
    have : q ^ Module.finrank ℤ A * 1 = q ^ Module.finrank ℤ A * (Ideal.absNorm R1 * Ideal.absNorm R2) := by
      rw [mul_one]; exact hnorm
    exact (mul_left_cancel₀ hqpow_pos.ne' this).symm
  have hR1_one : Ideal.absNorm R1 = 1 := Nat.eq_one_of_mul_eq_one_right hR12
  rw [Ideal.absNorm_eq_one_iff.mp hR1_one, Ideal.mul_top] at hR1
  exact hR1
