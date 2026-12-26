import OMAReductions.R_mo_223834_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_223834 NumberField Polynomial

namespace OMA.P_mo_223834_R1_H3_R1_H1

private def pInt (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den
private def pZero (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den ∧ (p : ℤ) ∣ x.num

private lemma den_dvd_of_eq_div (q : ℚ) (a : ℤ) (b : ℕ) (hb : b ≠ 0) (h : q = (a : ℚ) / b) :
    q.den ∣ b := by
  have h1 : (q.num : ℚ) / q.den = (a : ℚ) / b := by rw [← h, Rat.num_div_den]
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have h2 : (q.num : ℚ) * b = (a : ℚ) * q.den := (div_eq_div_iff hden hb').mp h1
  have h3 : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h2
  have h4 : q.num.natAbs * b = a.natAbs * q.den := by
    have := congrArg Int.natAbs h3
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  exact q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by rw [h4, mul_comm]⟩

private lemma num_dvd_of_eq_div {p : ℕ} (hp : p.Prime) (q : ℚ) (a : ℤ) (b : ℕ)
    (hb : ¬ p ∣ b) (ha : (p : ℤ) ∣ a) (h : q = (a : ℚ) / b) : pZero p q := by
  have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero p)
  have hden : q.den ∣ b := den_dvd_of_eq_div q a b hb0 h
  have hndvd : ¬ p ∣ q.den := fun hd => hb (hd.trans hden)
  refine ⟨hndvd, ?_⟩
  have h1 : (q.num : ℚ) / q.den = (a : ℚ) / b := by rw [← h, Rat.num_div_den]
  have h2 : (q.num : ℚ) * b = (a : ℚ) * q.den :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz) (Nat.cast_ne_zero.mpr hb0)).mp h1
  have h3 : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ q.num * (b : ℤ) := by rw [h3]; exact dvd_mul_of_dvd_left ha _
  rcases hpZ.dvd_mul.mp hdvd with hq | hpb
  · exact hq
  · exact absurd (Int.ofNat_dvd.mp hpb) hb

private lemma pInt_zero {p : ℕ} (hp : p.Prime) : pInt p 0 := by
  simpa only [pInt, Rat.den_zero] using hp.not_dvd_one

private lemma pInt_intCast {p : ℕ} (hp : p.Prime) (n : ℤ) : pInt p (n : ℚ) := by
  simpa only [pInt, Rat.den_intCast] using hp.not_dvd_one

private lemma pInt_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : pInt p (n : ℚ) := by
  simpa only [pInt, Rat.den_natCast] using hp.not_dvd_one

private lemma pInt_neg {p : ℕ} {x : ℚ} (hx : pInt p x) : pInt p (-x) := by
  simpa only [pInt, Rat.neg_den] using hx

private lemma pInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x + y) := by
  have hd : (x + y).den ∣ x.den * y.den := by
    refine den_dvd_of_eq_div (x + y) (x.num * y.den + y.num * x.den) (x.den * y.den)
      (mul_ne_zero x.den_nz y.den_nz) ?_
    have hx' : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy' : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp
  intro h
  exact (hp.dvd_mul.mp (h.trans hd)).elim hx hy

private lemma pInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x - y) := by
  rw [sub_eq_add_neg]; exact pInt_add hp hx (pInt_neg hy)

private lemma pInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x * y) := by
  have hd : (x * y).den ∣ x.den * y.den := by
    refine den_dvd_of_eq_div (x * y) (x.num * y.num) (x.den * y.den)
      (mul_ne_zero x.den_nz y.den_nz) ?_
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring
  intro h
  exact (hp.dvd_mul.mp (h.trans hd)).elim hx hy

private lemma pInt_div_nat {p : ℕ} (hp : p.Prime) {x : ℚ} {m : ℕ}
    (hx : pInt p x) (hm : ¬ p ∣ m) : pInt p (x / (m : ℚ)) := by
  have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
  have hd : (x / (m : ℚ)).den ∣ x.den * m := by
    refine den_dvd_of_eq_div (x / (m : ℚ)) x.num (x.den * m) (mul_ne_zero x.den_nz hm0) ?_
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast
    rw [div_div]
  intro h
  exact (hp.dvd_mul.mp (h.trans hd)).elim hx hm

private lemma pInt_inv_intCast {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    pInt p ((n : ℚ)⁻¹) := by
  have hn0 : n ≠ 0 := fun h0 => hn (h0 ▸ dvd_zero _)
  have habs0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
  have hd : ((n : ℚ)⁻¹).den ∣ n.natAbs := by
    rcases Int.natAbs_eq n with hpos | hneg
    · refine den_dvd_of_eq_div ((n : ℚ)⁻¹) 1 n.natAbs habs0 ?_
      have hnQ : (n : ℚ) = (n.natAbs : ℚ) := by rw [← Int.cast_natCast, ← hpos]
      rw [hnQ]
      push_cast
      rw [one_div]
    · refine den_dvd_of_eq_div ((n : ℚ)⁻¹) (-1) n.natAbs habs0 ?_
      have hnQ : (n : ℚ) = -(n.natAbs : ℚ) := by exact_mod_cast hneg
      rw [hnQ]
      have : (n.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr habs0
      push_cast
      field_simp
  intro h
  exact hn (Int.natCast_dvd.mpr (h.trans hd))

private lemma pInt_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ a ∈ s, pInt p (f a)) : pInt p (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using pInt_zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pInt_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma pZero_zero {p : ℕ} (hp : p.Prime) : pZero p 0 :=
  ⟨pInt_zero hp, dvd_zero _⟩

private lemma pZero_neg {p : ℕ} {x : ℚ} (hx : pZero p x) : pZero p (-x) :=
  ⟨pInt_neg hx.1, by simpa only [Rat.neg_num] using hx.2.neg_right⟩

private lemma pZero_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pZero p x) (hy : pZero p y) :
    pZero p (x + y) := by
  refine num_dvd_of_eq_div hp (x + y) (x.num * y.den + y.num * x.den) (x.den * y.den)
    (fun h => (hp.dvd_mul.mp h).elim hx.1 hy.1)
    (dvd_add (dvd_mul_of_dvd_left hx.2 _) (dvd_mul_of_dvd_left hy.2 _)) ?_
  have hx' : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy' : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  field_simp

private lemma pZero_sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pZero p x) (hy : pZero p y) :
    pZero p (x - y) := by
  rw [sub_eq_add_neg]; exact pZero_add hp hx (pZero_neg hy)

private lemma pZero_mul_right {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pZero p x) (hy : pInt p y) :
    pZero p (x * y) := by
  refine num_dvd_of_eq_div hp (x * y) (x.num * y.num) (x.den * y.den)
    (fun h => (hp.dvd_mul.mp h).elim hx.1 hy)
    (dvd_mul_of_dvd_left hx.2 _) ?_
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  push_cast
  ring

private lemma pZero_mul_left {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pZero p y) :
    pZero p (x * y) := by
  rw [mul_comm]; exact pZero_mul_right hp hy hx

private lemma pZero_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ a ∈ s, pZero p (f a)) : pZero p (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using pZero_zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pZero_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma coeff_eval₂_exp (f : ℤ[X]) (m : ℕ) :
    PowerSeries.coeff m (f.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)) =
      (∑ j ∈ f.support, (f.coeff j : ℚ) * (j : ℚ) ^ m) / (m.factorial : ℚ) := by
  rw [Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, PowerSeries.exp_pow_eq_rescale_exp (A := ℚ)]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC : (Int.castRingHom (PowerSeries ℚ)) (f.coeff j) = PowerSeries.C (f.coeff j : ℚ) := by
    simp [Int.castRingHom]
  rw [hC, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

private lemma pInt_coeff_eval₂_exp {p : ℕ} (hp : p.Prime) (f : ℤ[X]) {m : ℕ} (hm : m < p) :
    pInt p (PowerSeries.coeff m (f.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ))) := by
  rw [coeff_eval₂_exp]
  apply pInt_div_nat hp
  · apply pInt_sum hp
    intro j _
    exact pInt_mul hp (pInt_intCast hp _) (by exact_mod_cast pInt_natCast hp (j ^ m))
  · exact fun h => absurd (hp.dvd_factorial.mp h) (by omega)

private lemma dvd_sum_range_pow {p m : ℕ} (hp : p.Prime) (hm : m < p - 1) :
    p ∣ ∑ j ∈ Finset.range p, j ^ m := by
  have : Fact p.Prime := ⟨hp⟩
  rcases m with _ | m
  · simp
  · rw [← ZMod.natCast_eq_zero_iff]
    have hsum : ((∑ j ∈ Finset.range p, j ^ (m + 1) : ℕ) : ZMod p) = ∑ x : ZMod p, x ^ (m + 1) := by
      rw [Nat.cast_sum]
      refine Finset.sum_bij (fun j _ => (j : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_range] at hj₁ hj₂
        have hm' := (ZMod.natCast_eq_natCast_iff' j₁ j₂ p).mp heq
        rwa [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hm'
      · intro y _
        exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
      · intro j _; rw [Nat.cast_pow]
    rw [hsum]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hgN : (g : ZMod p) ^ (m + 1) ≠ 1 := by
      intro h1
      have h1' : g ^ (m + 1) = 1 :=
        Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h1)
      have hd : orderOf g ∣ m + 1 := orderOf_dvd_of_pow_eq_one h1'
      rw [hord] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hg_ne : (g : ZMod p) ≠ 0 := Units.ne_zero g
    have hshift : (g : ZMod p) ^ (m + 1) * ∑ x : ZMod p, x ^ (m + 1) = ∑ x : ZMod p, x ^ (m + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => (g : ZMod p) * x) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x₁ _ x₂ _ heq; exact mul_left_cancel₀ hg_ne heq
      · intro y _; exact ⟨(g : ZMod p)⁻¹ * y, Finset.mem_univ _, by rw [← mul_assoc, mul_inv_cancel₀ hg_ne, one_mul]⟩
      · intro x _; rw [mul_pow]
    have hmul : ((g : ZMod p) ^ (m + 1) - 1) * ∑ x : ZMod p, x ^ (m + 1) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hgN)

private lemma pZero_coeff_cyclotomic_exp {p m : ℕ} (hp : p.Prime) (hm : m < p - 1) :
    pZero p (PowerSeries.coeff m
      ((cyclotomic p ℤ).eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cyclotomic_prime, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_X_pow, PowerSeries.exp_pow_eq_rescale_exp (A := ℚ), map_sum,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  have heq :
      ∑ j ∈ Finset.range p, (j : ℚ) ^ m * (1 / (m.factorial : ℚ)) =
        (((∑ j ∈ Finset.range p, j ^ m : ℕ) : ℤ) : ℚ) / (m.factorial : ℚ) := by
    rw [← Finset.sum_mul, mul_one_div]
    congr 1
    push_cast
    rfl
  rw [heq]
  exact num_dvd_of_eq_div hp _ _ m.factorial
    (fun h => absurd (hp.dvd_factorial.mp h) (by omega))
    (Int.ofNat_dvd.mpr (dvd_sum_range_pow hp hm)) rfl

private lemma pInt_coeff_inv {p : ℕ} (hp : p.Prime) {F : PowerSeries ℚ} {c : ℤ}
    (hc : PowerSeries.constantCoeff F = (c : ℚ)) (hcp : ¬ (p : ℤ) ∣ c)
    (hF : ∀ m < p, pInt p (PowerSeries.coeff m F)) :
    ∀ m < p, pInt p (PowerSeries.coeff m F⁻¹) := by
  have hc0 : PowerSeries.constantCoeff F ≠ 0 := by
    rw [hc]; exact (Int.cast_ne_zero (α := ℚ)).mpr (fun h0 => hcp (h0 ▸ dvd_zero _))
  have hmul1 : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel F hc0
  have hc_inv : pInt p ((c : ℚ)⁻¹) := pInt_inv_intCast hp hcp
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases m with _ | m
    · have h0 := congrArg (PowerSeries.constantCoeff (R := ℚ)) hmul1
      rw [map_mul, map_one, hc] at h0
      have heq : PowerSeries.coeff 0 F⁻¹ = (c : ℚ)⁻¹ := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hc0' : (c : ℚ) ≠ 0 := (Int.cast_ne_zero (α := ℚ)).mpr (fun h0' => hcp (h0' ▸ dvd_zero _))
        exact mul_left_cancel₀ hc0' (by rw [h0, mul_inv_cancel₀ hc0'])
      rw [heq]
      exact hc_inv
    · have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hmul1
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j F⁻¹),
        Finset.sum_range_succ'] at hcoeff
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc] at hcoeff
      have hc0' : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0' => hcp (h0' ▸ dvd_zero _))
      have heq : PowerSeries.coeff (m + 1) F⁻¹ =
          -((c : ℚ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) F * PowerSeries.coeff (m - k) F⁻¹ := by
        apply mul_left_cancel₀ hc0'
        have h1 : (c : ℚ) * (-((c : ℚ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) F * PowerSeries.coeff (m - k) F⁻¹) =
          -(∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) F * PowerSeries.coeff (m - k) F⁻¹) := by
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hc0', one_mul]
        rw [h1]
        have hsub : ∀ k ∈ Finset.range (m + 1), m + 1 - (k + 1) = m - k := fun k _ => by omega
        have h2 : ∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) F * PowerSeries.coeff (m + 1 - (k + 1)) F⁻¹ =
          ∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) F * PowerSeries.coeff (m - k) F⁻¹ :=
          Finset.sum_congr rfl fun k hk => by rw [hsub k hk]
        rw [h2] at hcoeff
        linarith
      rw [heq]
      apply pInt_mul hp (pInt_neg hc_inv)
      apply pInt_sum hp
      intro k hk
      rw [Finset.mem_range] at hk
      exact pInt_mul hp (hF (k + 1) (by omega)) (ih (m - k) (by omega) (by omega))

private lemma pZero_coeff_mul_right {p N : ℕ} (hp : p.Prime) {A B : PowerSeries ℚ}
    (hA : ∀ m ≤ N, pZero p (PowerSeries.coeff m A))
    (hB : ∀ m ≤ N, pInt p (PowerSeries.coeff m B)) :
    ∀ m ≤ N, pZero p (PowerSeries.coeff m (A * B)) := by
  intro m hm
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]
  apply pZero_sum hp
  intro i hi
  rw [Finset.mem_range] at hi
  exact pZero_mul_right hp (hA i (by omega)) (hB (m - i) (by omega))

private lemma pInt_coeff_mul {p N : ℕ} (hp : p.Prime) {A B : PowerSeries ℚ}
    (hA : ∀ m ≤ N, pInt p (PowerSeries.coeff m A))
    (hB : ∀ m ≤ N, pInt p (PowerSeries.coeff m B)) :
    ∀ m ≤ N, pInt p (PowerSeries.coeff m (A * B)) := by
  intro m hm
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]
  apply pInt_sum hp
  intro i hi
  rw [Finset.mem_range] at hi
  exact pInt_mul hp (hA i (by omega)) (hB (m - i) (by omega))

private lemma eval₂_exp_constantCoeff (f : ℤ[X]) :
    PowerSeries.constantCoeff (f.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)) =
      ((f.eval 1 : ℤ) : ℚ) := by
  have h := Polynomial.hom_eval₂ f (Int.castRingHom (PowerSeries ℚ))
    (PowerSeries.constantCoeff (R := ℚ)) (PowerSeries.exp ℚ)
  rw [h, PowerSeries.constantCoeff_exp]
  have hcomp : (PowerSeries.constantCoeff (R := ℚ)).comp (Int.castRingHom (PowerSeries ℚ)) =
      Int.castRingHom ℚ := RingHom.ext_int _ _
  rw [hcomp]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

end OMA.P_mo_223834_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_223834_R1_H3_R1.H1 := by
  intro p hp hp_odd ζ hζ k hk1 hk2 f₁ f₂ haeval hf1 hlog2
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.out.two_le; omega
  have hζK : IsPrimitiveRoot (ζ : CyclotomicField p ℚ) p :=
    hζ.map_of_injective RingOfIntegers.coe_injective
  have hmin : minpoly ℤ (ζ : CyclotomicField p ℚ) = cyclotomic p ℤ :=
    (Polynomial.cyclotomic_eq_minpoly hζK hp.out.pos).symm
  have haeval0 : aeval (ζ : CyclotomicField p ℚ) (f₁ - f₂) = 0 := by
    have h0 : aeval ζ (f₁ - f₂) = 0 := by rw [map_sub, haeval, sub_self]
    have h1 := congrArg (IsScalarTower.toAlgHom ℤ (RingOfIntegers (CyclotomicField p ℚ)) (CyclotomicField p ℚ)) h0
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at h1
    exact h1
  obtain ⟨r, hr⟩ : cyclotomic p ℤ ∣ f₁ - f₂ := by
    rw [← hmin]
    exact minpoly.isIntegrallyClosed_dvd (hζK.isIntegral hp.out.pos) haeval0
  have hf2 : ¬ (p : ℤ) ∣ f₂.eval 1 := by
    have hev := congrArg (Polynomial.eval 1) hr
    rw [Polynomial.eval_sub, Polynomial.eval_mul, cyclotomic_prime, Polynomial.eval_finsetSum] at hev
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hev
    intro hpf2
    apply hf1
    have : f₁.eval 1 = f₂.eval 1 + (p : ℤ) * r.eval 1 := by linarith
    rw [this]
    exact dvd_add hpf2 (dvd_mul_right _ _)
  set F₁ := f₁.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
  set F₂ := f₂.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
  set Φ := (cyclotomic p ℤ).eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
  set R := r.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
  have hdiff : F₁ - F₂ = Φ * R := by
    have := congrArg (Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)) hr
    simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_mul] using this
  have hF1_int : ∀ m < p, OMA.P_mo_223834_R1_H3_R1_H1.pInt p (PowerSeries.coeff m F₁) :=
    fun m hm => OMA.P_mo_223834_R1_H3_R1_H1.pInt_coeff_eval₂_exp hp.out f₁ hm
  have hF2_int : ∀ m < p, OMA.P_mo_223834_R1_H3_R1_H1.pInt p (PowerSeries.coeff m F₂) :=
    fun m hm => OMA.P_mo_223834_R1_H3_R1_H1.pInt_coeff_eval₂_exp hp.out f₂ hm
  have hR_int : ∀ m < p, OMA.P_mo_223834_R1_H3_R1_H1.pInt p (PowerSeries.coeff m R) :=
    fun m hm => OMA.P_mo_223834_R1_H3_R1_H1.pInt_coeff_eval₂_exp hp.out r hm
  have hF1_inv : ∀ m < p, OMA.P_mo_223834_R1_H3_R1_H1.pInt p (PowerSeries.coeff m F₁⁻¹) :=
    OMA.P_mo_223834_R1_H3_R1_H1.pInt_coeff_inv hp.out
      (OMA.P_mo_223834_R1_H3_R1_H1.eval₂_exp_constantCoeff f₁) hf1 hF1_int
  have hF2_inv : ∀ m < p, OMA.P_mo_223834_R1_H3_R1_H1.pInt p (PowerSeries.coeff m F₂⁻¹) :=
    OMA.P_mo_223834_R1_H3_R1_H1.pInt_coeff_inv hp.out
      (OMA.P_mo_223834_R1_H3_R1_H1.eval₂_exp_constantCoeff f₂) hf2 hF2_int
  have hdiff_zero : ∀ m ≤ p - 2, OMA.P_mo_223834_R1_H3_R1_H1.pZero p (PowerSeries.coeff m (F₁ - F₂)) := by
    rw [hdiff]
    exact OMA.P_mo_223834_R1_H3_R1_H1.pZero_coeff_mul_right hp.out
      (fun m hm => OMA.P_mo_223834_R1_H3_R1_H1.pZero_coeff_cyclotomic_exp hp.out (by omega))
      (fun m hm => hR_int m (by omega))
  have hdiff_deriv_zero : ∀ m ≤ p - 3,
      OMA.P_mo_223834_R1_H3_R1_H1.pZero p (PowerSeries.coeff m (PowerSeries.derivative ℚ (F₁ - F₂))) := by
    intro m hm
    rw [PowerSeries.coeff_derivative]
    exact OMA.P_mo_223834_R1_H3_R1_H1.pZero_mul_right hp.out (hdiff_zero (m + 1) (by omega))
      (by exact_mod_cast OMA.P_mo_223834_R1_H3_R1_H1.pInt_natCast hp.out (m + 1))
  have hF2_deriv_int : ∀ m ≤ p - 3,
      OMA.P_mo_223834_R1_H3_R1_H1.pInt p (PowerSeries.coeff m (PowerSeries.derivative ℚ F₂)) := by
    intro m hm
    rw [PowerSeries.coeff_derivative]
    exact OMA.P_mo_223834_R1_H3_R1_H1.pInt_mul hp.out (hF2_int (m + 1) (by omega))
      (by exact_mod_cast OMA.P_mo_223834_R1_H3_R1_H1.pInt_natCast hp.out (m + 1))
  have hF1_deriv_int : ∀ m ≤ p - 3,
      OMA.P_mo_223834_R1_H3_R1_H1.pInt p (PowerSeries.coeff m (PowerSeries.derivative ℚ F₁)) := by
    intro m hm
    rw [PowerSeries.coeff_derivative]
    exact OMA.P_mo_223834_R1_H3_R1_H1.pInt_mul hp.out (hF1_int (m + 1) (by omega))
      (by exact_mod_cast OMA.P_mo_223834_R1_H3_R1_H1.pInt_natCast hp.out (m + 1))
  have hc1 : PowerSeries.constantCoeff F₁ ≠ 0 := by
    rw [OMA.P_mo_223834_R1_H3_R1_H1.eval₂_exp_constantCoeff]
    exact (Int.cast_ne_zero (α := ℚ)).mpr (fun h0 => hf1 (h0 ▸ dvd_zero _))
  have hc2 : PowerSeries.constantCoeff F₂ ≠ 0 := by
    rw [OMA.P_mo_223834_R1_H3_R1_H1.eval₂_exp_constantCoeff]
    exact (Int.cast_ne_zero (α := ℚ)).mpr (fun h0 => hf2 (h0 ▸ dvd_zero _))
  have hlog_diff :
      PowerSeries.derivative ℚ F₁ * F₁⁻¹ - PowerSeries.derivative ℚ F₂ * F₂⁻¹ =
        (PowerSeries.derivative ℚ (F₁ - F₂) * F₂ - (F₁ - F₂) * PowerSeries.derivative ℚ F₂) *
          (F₁⁻¹ * F₂⁻¹) := by
    have h1 : F₁ * F₁⁻¹ = 1 := PowerSeries.mul_inv_cancel F₁ hc1
    have h2 : F₂ * F₂⁻¹ = 1 := PowerSeries.mul_inv_cancel F₂ hc2
    rw [map_sub]
    calc
      PowerSeries.derivative ℚ F₁ * F₁⁻¹ - PowerSeries.derivative ℚ F₂ * F₂⁻¹
        = (PowerSeries.derivative ℚ F₁ * F₁⁻¹) * (F₂ * F₂⁻¹) -
            (PowerSeries.derivative ℚ F₂ * F₂⁻¹) * (F₁ * F₁⁻¹) := by rw [h1, h2, mul_one, mul_one]
      _ = ((PowerSeries.derivative ℚ F₁ - PowerSeries.derivative ℚ F₂) * F₂ -
            (F₁ - F₂) * PowerSeries.derivative ℚ F₂) * (F₁⁻¹ * F₂⁻¹) := by ring
  have hnum_zero : ∀ m ≤ p - 3,
      OMA.P_mo_223834_R1_H3_R1_H1.pZero p
        (PowerSeries.coeff m (PowerSeries.derivative ℚ (F₁ - F₂) * F₂ -
          (F₁ - F₂) * PowerSeries.derivative ℚ F₂)) := by
    intro m hm
    rw [map_sub]
    exact OMA.P_mo_223834_R1_H3_R1_H1.pZero_sub hp.out
      (OMA.P_mo_223834_R1_H3_R1_H1.pZero_coeff_mul_right hp.out hdiff_deriv_zero
        (fun j hj => hF2_int j (by omega)) m hm)
      (OMA.P_mo_223834_R1_H3_R1_H1.pZero_coeff_mul_right hp.out
        (fun j hj => hdiff_zero j (by omega)) hF2_deriv_int m hm)
  have hinv_int : ∀ m ≤ p - 3,
      OMA.P_mo_223834_R1_H3_R1_H1.pInt p (PowerSeries.coeff m (F₁⁻¹ * F₂⁻¹)) :=
    OMA.P_mo_223834_R1_H3_R1_H1.pInt_coeff_mul hp.out
      (fun j hj => hF1_inv j (by omega)) (fun j hj => hF2_inv j (by omega))
  have hcoeff_diff_zero :
      OMA.P_mo_223834_R1_H3_R1_H1.pZero p
        (PowerSeries.coeff (k - 1) (PowerSeries.derivative ℚ F₁ * F₁⁻¹ -
          PowerSeries.derivative ℚ F₂ * F₂⁻¹)) := by
    rw [hlog_diff]
    exact OMA.P_mo_223834_R1_H3_R1_H1.pZero_coeff_mul_right hp.out hnum_zero hinv_int (k - 1) (by omega)
  have hkl_diff_zero :
      OMA.P_mo_223834_R1_H3_R1_H1.pZero p (kummerLog f₁ k - kummerLog f₂ k) := by
    have heq : kummerLog f₁ k - kummerLog f₂ k =
        ((k - 1).factorial : ℚ) *
          PowerSeries.coeff (k - 1) (PowerSeries.derivative ℚ F₁ * F₁⁻¹ -
            PowerSeries.derivative ℚ F₂ * F₂⁻¹) := by
      unfold kummerLog
      dsimp only
      rw [map_sub, mul_sub]
    rw [heq]
    exact OMA.P_mo_223834_R1_H3_R1_H1.pZero_mul_left hp.out
      (OMA.P_mo_223834_R1_H3_R1_H1.pInt_natCast hp.out _) hcoeff_diff_zero
  have hkl1_int : OMA.P_mo_223834_R1_H3_R1_H1.pInt p (kummerLog f₁ k) := by
    unfold kummerLog
    dsimp only
    exact OMA.P_mo_223834_R1_H3_R1_H1.pInt_mul hp.out
      (OMA.P_mo_223834_R1_H3_R1_H1.pInt_natCast hp.out _)
      (OMA.P_mo_223834_R1_H3_R1_H1.pInt_coeff_mul hp.out hF1_deriv_int
        (fun j hj => hF1_inv j (by omega)) (k - 1) (by omega))
  intro hlog1
  have hkl1_zero : OMA.P_mo_223834_R1_H3_R1_H1.pZero p (kummerLog f₁ k) := ⟨hkl1_int, hlog1⟩
  have hkl2_zero : OMA.P_mo_223834_R1_H3_R1_H1.pZero p (kummerLog f₂ k) := by
    have heq : kummerLog f₂ k = kummerLog f₁ k - (kummerLog f₁ k - kummerLog f₂ k) := by ring
    rw [heq]
    exact OMA.P_mo_223834_R1_H3_R1_H1.pZero_sub hp.out hkl1_zero hkl_diff_zero
  exact hlog2 hkl2_zero.2
