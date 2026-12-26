import OMAReductions.R_mo_67907_R1
import Mathlib

/-!
`H1`: for odd `m > 0`, `jlin (2 * m) ≤ 4 * jlin m`.

* Halving. Let `a` witness `Feasible (2 * m) I`. For a divisor `d` of `m`, the divisors
  of `2 * m` that `d` divides are the divisors of `m` that `d` divides (odd) together with
  the divisors of `2 * m` that `2 * d` divides (even). So row `d` minus row `2 * d` is
  `I / (2 d) - ∑_{D ∣ m, d ∣ D} a D`, in `[-2, 2]`. Halved, this is row `d` of
  `Feasible m (I / 4)` with weights `a D / 2`.
* Boundedness. For `n > 0` and feasible `I`, Möbius inversion of the rows gives
  `∑ μ(d) S(d) = a 1 = 0`, where `S d` is the row sum. With `∑ μ(d) n/d = φ n` this
  gives `I φ(n) / n = ∑ μ(d) r(d)`, `|r d| ≤ 1`, so `I ≤ n τ(n) / φ(n)`.
-/

namespace OMA.P_mo_67907

open OMA.S_mo_67907 Finset ArithmeticFunction

lemma feasible_zero (n : ℕ) : Feasible n 0 :=
  ⟨fun _ => 0, fun _ => le_rfl, rfl, fun d _ => by norm_num⟩

lemma moebius_key (n : ℕ) (hn : n ≠ 0) (a : ℕ → ℝ) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) * ∑ D ∈ n.divisors.filter (d ∣ ·), a D = a 1 := by
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hD : ∀ D ∈ n.divisors,
      (∑ d ∈ n.divisors, if d ∣ D then (moebius d : ℝ) * a D else 0) =
        if D = 1 then a D else 0 := by
    intro D hDmem
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hDn : D ∣ n := Nat.dvd_of_mem_divisors hDmem
    have hD0 : D ≠ 0 := (Nat.pos_of_mem_divisors hDmem).ne'
    have hfil : n.divisors.filter (· ∣ D) = D.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨h, hD0⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨h.trans hDn, hn⟩, h⟩
    rw [hfil]
    have hm : (∑ d ∈ D.divisors, (moebius d : ℝ)) = if D = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f D) moebius_mul_coe_zeta
      simp only [coe_mul_zeta_apply, one_apply] at h
      have h' := congrArg (Int.cast : ℤ → ℝ) h
      simp only [Int.cast_sum, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] at h'
      exact h'
    rw [hm]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hD, Finset.sum_ite_eq']
  simp [hn]

lemma moebius_totient (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) * ((n : ℝ) / d) = (Nat.totient n : ℝ) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun k => (Nat.totient k : ℝ))
    (g := fun k => (k : ℝ))).1 (by
      intro k _
      exact_mod_cast Nat.sum_totient k) n hn
  have e := Nat.sum_divisorsAntidiagonal (fun x y => (moebius x : ℝ) * (y : ℝ)) (n := n)
  rw [e] at h
  rw [← h]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)
    (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]

lemma feasible_bound (n : ℕ) (hn : 0 < n) (I : ℝ) (h : Feasible n I) :
    I * (Nat.totient n : ℝ) ≤ (n : ℝ) * (n.divisors.card : ℝ) := by
  obtain ⟨a, -, ha1, hrow⟩ := h
  have hK := moebius_key n hn.ne' a
  rw [ha1] at hK
  have hT := moebius_totient n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsplit : ∑ d ∈ n.divisors, (moebius d : ℝ) * (I / d) =
      I / n * (Nat.totient n : ℝ) := by
    rw [← hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    field_simp
  have hr : |∑ d ∈ n.divisors, (moebius d : ℝ) *
      (I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D)| ≤ n.divisors.card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ d ∈ n.divisors, |(moebius d : ℝ) *
        (I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D)| ≤ 1 := by
      intro d hd
      rw [abs_mul]
      have h1 : |(moebius d : ℝ)| ≤ 1 := by
        have := abs_moebius_le_one (n := d)
        exact_mod_cast this
      have h2 : |I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D| ≤ 1 := abs_le.2 (hrow d hd)
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc _ ≤ ∑ d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum hle
      _ = n.divisors.card := by simp
  have heq : ∑ d ∈ n.divisors, (moebius d : ℝ) *
      (I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D) = I / n * (Nat.totient n : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hK, sub_zero]
  rw [heq] at hr
  have hup := (abs_le.1 hr).2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc I * (Nat.totient n : ℝ) = n * (I / n * (Nat.totient n : ℝ)) := by field_simp
    _ ≤ n * n.divisors.card := mul_le_mul_of_nonneg_left hup hnpos.le

lemma feasible_bddAbove (n : ℕ) (hn : 0 < n) : BddAbove {I | Feasible n I} := by
  have hφ : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 hn
  refine ⟨(n : ℝ) * (n.divisors.card : ℝ) / Nat.totient n, fun I hI => ?_⟩
  rw [le_div_iff₀ hφ]
  exact feasible_bound n hn I hI

lemma feasible_halve (m : ℕ) (hm : 0 < m) (hodd : Odd m) (I : ℝ)
    (h : Feasible (2 * m) I) : Feasible m (I / 4) := by
  obtain ⟨a, ha0, ha1, hrow⟩ := h
  refine ⟨fun D => a D / 2, fun D => div_nonneg (ha0 D) (by norm_num), by simp [ha1], ?_⟩
  intro d hd
  dsimp only
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hdodd : Odd d := Odd.of_dvd_nat hodd hdm
  have h2m : 2 * m ≠ 0 := by omega
  have hd1 : d ∈ (2 * m).divisors := Nat.mem_divisors.2 ⟨hdm.mul_left 2, h2m⟩
  have hd2 : 2 * d ∈ (2 * m).divisors := Nat.mem_divisors.2 ⟨mul_dvd_mul_left 2 hdm, h2m⟩
  have r1 := hrow d hd1
  have r2 := hrow (2 * d) hd2
  have hunion : (2 * m).divisors.filter (d ∣ ·) =
      m.divisors.filter (d ∣ ·) ∪ (2 * m).divisors.filter (2 * d ∣ ·) := by
    ext D
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hD, -⟩, hdD⟩
      rcases Nat.even_or_odd D with hev | hod
      · right
        refine ⟨⟨hD, h2m⟩, ?_⟩
        have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.2 hdodd
        exact hcop.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.1 hev) hdD
      · left
        refine ⟨⟨?_, hm.ne'⟩, hdD⟩
        have hcop : Nat.Coprime D 2 := Nat.coprime_two_right.2 hod
        exact hcop.dvd_mul_left.1 hD
    · rintro (⟨⟨hD, -⟩, hdD⟩ | ⟨⟨hD, -⟩, hdD⟩)
      · exact ⟨⟨hD.mul_left 2, h2m⟩, hdD⟩
      · exact ⟨⟨hD, h2m⟩, (dvd_mul_left d 2).trans hdD⟩
  have hdisj : Disjoint (m.divisors.filter (d ∣ ·)) ((2 * m).divisors.filter (2 * d ∣ ·)) := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    simp only [Finset.mem_filter, Nat.mem_divisors] at h1 h2
    have hDodd : Odd D := Odd.of_dvd_nat hodd h1.1.1
    have hDev : Even D := even_iff_two_dvd.2 ((dvd_mul_right 2 d).trans h2.2)
    exact (Nat.not_even_iff_odd.2 hDodd) hDev
  rw [hunion, Finset.sum_union hdisj] at r1
  rw [← Finset.sum_div]
  push_cast at r2
  have e1 : I / (2 * (d : ℝ)) = I / d / 2 := by rw [div_div, mul_comm]
  have e2 : I / 4 / (d : ℝ) = I / d / 4 := by rw [div_div, div_div, mul_comm]
  rw [e1] at r2
  rw [e2]
  constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]

end OMA.P_mo_67907

open OMA.S_mo_67907 OMA.P_mo_67907 in
theorem OMA.solution : OMA.R_mo_67907_R1.H1 := by
  intro m hm hodd
  unfold jlin
  apply csSup_le ⟨0, feasible_zero _⟩
  intro I hI
  have h4 := le_csSup (feasible_bddAbove m hm) (feasible_halve m hm hodd I hI)
  linarith
