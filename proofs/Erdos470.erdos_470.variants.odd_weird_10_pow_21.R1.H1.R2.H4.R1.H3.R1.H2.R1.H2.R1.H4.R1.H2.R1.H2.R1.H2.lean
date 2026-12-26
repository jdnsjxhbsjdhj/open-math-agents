import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @alan008
/-!
Keep the fixed factor 3^4 * 7 * 19 and one copy of each of the next
eight primes. This proper divisor already has divisor sum at least
twice its value. Below 101 we use the largest possible primes.
Above that cutoff we use Bernoulli's inequality at 74.
-/
namespace OMA.NinePrimes

open ArithmeticFunction

private lemma tangent (x : ℕ) (hx : 0 < x) :
    75^75 * x^74 ≤ 74^74 * (x+1)^75 := by
  have h : (0 : ℚ) < x := by exact_mod_cast hx
  let a : ℚ := (74 - x) / (75 * x)
  have ha : -2 ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity)]
    linarith
  have e : 1 + a = 74 * ((x : ℚ) + 1) / (75 * x) := by
    unfold a
    field_simp
    ring
  have f : 1 + (↑(75 : ℕ) : ℚ) * a = 74 / x := by
    unfold a
    norm_num
    field_simp
    ring
  have hb := one_add_mul_le_pow ha 75
  rw [e, f, div_pow, div_le_div_iff₀ h (by positivity), mul_pow, mul_pow] at hb
  have hc : (75 : ℚ)^75 * x^74 ≤ 74^74 * ((x : ℚ)+1)^75 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℚ) < 74 * x by positivity)
    convert hb using 1 <;> ring
  exact_mod_cast hc

private lemma combine {a b c d x y z w : ℕ}
    (h : a * x ≤ b * y) (k : c * z ≤ d * w) :
    (a * c) * (x * z) ≤ (b * d) * (y * w) := by
  rw [mul_mul_mul_comm a c x z, mul_mul_mul_comm b d y w]
  exact Nat.mul_le_mul h k

private lemma tangentList (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) :
    (75^75)^l.length * l.prod^74 ≤
      (74^74)^l.length * (l.map (· + 1)).prod^75 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, pow_succ', pow_succ' (74^74), List.prod_cons,
      List.map_cons, List.prod_cons, mul_pow p, mul_pow (p+1)]
    exact combine (tangent p (hl p (by simp))) (ih fun q h => hl q (by simp [h]))

private lemma large (x y : ℕ)
    (bound : 10773 * x * 101 < 10^21)
    (h : (75^75)^8 * x^74 ≤ (74^74)^8 * y^75) :
    21546 * x ≤ 19360 * y := by
  by_contra! hlt
  have h1 := Nat.mul_le_mul_left (19360^75) h
  have h2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide : 75 ≠ 0))
    (by decide +kernel : 0 < (74^74)^8)
  rw [mul_pow, mul_pow 21546] at h2
  rw [mul_left_comm (19360^75) ((74^74)^8)] at h1
  have h3 := h1.trans_lt h2
  rw [← mul_assoc, ← mul_assoc ((74^74)^8), pow_succ x 74, mul_comm (x^74), ← mul_assoc _ x] at h3
  have h4 := Nat.lt_of_mul_lt_mul_right h3
  have cert : (74^74)^8 * 21546^75 * 10^21 <
      19360^75 * (75^75)^8 * (10773*101) := by decide +kernel
  rw [mul_right_comm] at bound
  exact (not_lt_of_ge cert.le) (by
    have := Nat.mul_lt_mul_of_pos_right h4 (by decide : 0 < 10773 * 101)
    rw [mul_assoc _ x, mul_comm x] at this
    exact this.trans (Nat.mul_lt_mul_of_pos_left bound (by decide +kernel)))

private lemma primeSum {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm]

private lemma coprimeTail {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (h : ∀ q ∈ l, Nat.Prime q ∧ p < q) : p.Coprime l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨hq, hlt⟩ := h q (by simp)
    exact ((Nat.coprime_primes hp hq).mpr hlt.ne).mul_right
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

private lemma total (l : List ℕ) (hs : l.Pairwise (· < ·))
    (hf : ∀ p ∈ l, p.Prime ∧ 19 < p) :
    sigma 1 (10773 * l.prod) = 19360 * (l.map (· + 1)).prod := by
  induction l with
  | nil =>
    simp only [List.prod_nil, List.map_nil, mul_one]
    rw [show 10773 = 3^4 * 7 * 19 by decide]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3^4*7) 19 = 1),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3^4) 7 = 1),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3), primeSum (by decide : Nat.Prime 7),
      primeSum (by decide : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  | cons p l ih =>
    obtain ⟨hp, hbig⟩ := hf p (by simp)
    obtain ⟨hgt, htail⟩ := List.pairwise_cons.mp hs
    have facts : ∀ q ∈ l, Nat.Prime q ∧ 19 < q :=
      fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have hbase : p.Coprime 10773 := by
      change p.Coprime (3^4 * 7 * 19)
      rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      exact ⟨⟨((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right _,
        (Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)⟩,
        (Nat.coprime_primes hp (by decide : Nat.Prime 19)).mpr (by omega)⟩
    have hc := coprimeTail hp l fun q hq => ⟨(facts q hq).1, hgt q hq⟩
    rw [List.prod_cons, mul_left_comm, isMultiplicative_sigma.map_mul_of_coprime (hbase.mul_right hc),
      primeSum hp, ih htail facts, List.map_cons, List.prod_cons, mul_left_comm]

private lemma ratioStep {a b x y p u : ℕ} (h : a * x ≤ b * y) (hu : p ≤ u) :
    (a * (u+1)) * (x * p) ≤ (b * u) * (y * (p+1)) := by
  apply combine h
  nlinarith

private lemma small {a b c d e f g h i : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (he : Nat.Prime e) (hf : Nat.Prime f) (hg : Nat.Prime g) (hh : Nat.Prime h)
    (hi : Nat.Prime i)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hef : e < f) (hfg : f < g) (hgh : g < h) (hhi : h < i) (hi' : i < 101) :
    21546 * ([a,b,c,d,e,f,g,h] : List ℕ).prod ≤
    19360 * (([a,b,c,d,e,f,g,h] : List ℕ).map (· + 1)).prod := by
  have bi : i ≤ 97 := by
    have gap : ∀ p : Fin 101, p.val.Prime → p.val ≤ 97 := by decide +kernel
    exact gap ⟨i, by omega⟩ hi
  have bh : h ≤ 89 := by
    have gap : ∀ p : Fin 97, p.val.Prime → p.val ≤ 89 := by decide +kernel
    exact gap ⟨h, by omega⟩ hh
  have bg : g ≤ 83 := by
    have gap : ∀ p : Fin 89, p.val.Prime → p.val ≤ 83 := by decide +kernel
    exact gap ⟨g, by omega⟩ hg
  have bf : f ≤ 79 := by
    have gap : ∀ p : Fin 83, p.val.Prime → p.val ≤ 79 := by decide +kernel
    exact gap ⟨f, by omega⟩ hf
  have be : e ≤ 73 := by
    have gap : ∀ p : Fin 79, p.val.Prime → p.val ≤ 73 := by decide +kernel
    exact gap ⟨e, by omega⟩ he
  have bd : d ≤ 71 := by
    have gap : ∀ p : Fin 73, p.val.Prime → p.val ≤ 71 := by decide +kernel
    exact gap ⟨d, by omega⟩ hd
  have bc : c ≤ 67 := by
    have gap : ∀ p : Fin 71, p.val.Prime → p.val ≤ 67 := by decide +kernel
    exact gap ⟨c, by omega⟩ hc
  have bb : b ≤ 61 := by
    have gap : ∀ p : Fin 67, p.val.Prime → p.val ≤ 61 := by decide +kernel
    exact gap ⟨b, by omega⟩ hb
  have ba : a ≤ 59 := by
    have gap : ∀ p : Fin 61, p.val.Prime → p.val ≤ 59 := by decide +kernel
    exact gap ⟨a, by omega⟩ ha
  have init : 1 * 1 ≤ 1 * 1 := by decide
  have hr := ratioStep (ratioStep (ratioStep (ratioStep (ratioStep
    (ratioStep (ratioStep (ratioStep init ba) bb) bc) bd) be) bf) bg) bh
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [one_mul, mul_assoc] at hr
  omega

end OMA.NinePrimes

open OMA.NinePrimes ArithmeticFunction

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro xs ys hbox _hpr
  obtain ⟨hslots, htail, hlen⟩ := hbox
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hslots
  rcases hslots with ⟨⟨p,u⟩, l, ⟨_, hp, _, hu⟩, ⟨⟨q,v⟩, m, ⟨_, hq, _, hv⟩,
    ⟨⟨r,w⟩, k, ⟨_, hr, _, hw⟩, rfl, rfl⟩, rfl⟩, rfl⟩
  change 3 = p at hp
  change 7 = q at hq
  change 19 = r at hr
  have eu : 4 = u := hu trivial
  have ev : 1 = v := hv trivial
  have ew : 1 = w := hw trivial
  subst p q r u v w
  change ys.length = 9 at hlen
  obtain (_ | ⟨a, ys⟩) := ys <;> [simp at hlen; skip]
  obtain (_ | ⟨b, ys⟩) := ys <;> [simp at hlen; skip]
  obtain (_ | ⟨c, ys⟩) := ys <;> [simp at hlen; skip]
  obtain (_ | ⟨d, ys⟩) := ys <;> [simp at hlen; skip]
  obtain (_ | ⟨e, ys⟩) := ys <;> [simp at hlen; skip]
  obtain (_ | ⟨f, ys⟩) := ys <;> [simp at hlen; skip]
  obtain (_ | ⟨g, ys⟩) := ys <;> [simp at hlen; skip]
  obtain (_ | ⟨h, ys⟩) := ys <;> [simp at hlen; skip]
  obtain (_ | ⟨i, ys⟩) := ys <;> [simp at hlen; skip]
  simp only [List.length_cons] at hlen
  have hz : ys = [] := List.length_eq_zero_iff.mp (by omega)
  subst ys
  simp only [List.foldr_cons, List.foldr_nil] at htail
  obtain ⟨ha, _, pa, _, ea, hb, _, pb, _, eb, hc, _, pc, _, ec, hd, _, pd, _, ed,
    he, _, pe, _, ee, hf, _, pf, _, ef, hg, _, pg, _, eg, hh, _, ph, _, eh,
    hi, _, pi, _, ei, _⟩ := htail
  intro n hn hweird hdef
  let l := [a.1,b.1,c.1,d.1,e.1,f.1,g.1,h.1]
  have hsort : l.Pairwise (· < ·) := by
    simp [l, List.pairwise_cons]
    omega
  have facts : ∀ p ∈ l, Nat.Prime p ∧ 19 < p := by
    intro x hx
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by assumption, by omega⟩
  have hpos : 0 < 10773 * l.prod := by
    have := pa.pos
    have := pb.pos
    have := pc.pos
    have := pd.pos
    have := pe.pos
    have := pf.pos
    have := pg.pos
    have := ph.pos
    simp only [l, List.prod_cons, List.prod_nil]
    positivity
  have hdvd : 10773 * l.prod * i.1 ∣ n := by
    simp only [n, l, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    rw [show 10773 = 3^4 * 7 * 19 by decide]
    simp only [mul_assoc]
    exact mul_dvd_mul (dvd_refl _) (mul_dvd_mul (dvd_refl _) (mul_dvd_mul (dvd_refl _)
      (mul_dvd_mul (dvd_pow_self _ ea.ne') (mul_dvd_mul (dvd_pow_self _ eb.ne')
      (mul_dvd_mul (dvd_pow_self _ ec.ne') (mul_dvd_mul (dvd_pow_self _ ed.ne')
      (mul_dvd_mul (dvd_pow_self _ ee.ne') (mul_dvd_mul (dvd_pow_self _ ef.ne')
      (mul_dvd_mul (dvd_pow_self _ eg.ne') (mul_dvd_mul (dvd_pow_self _ eh.ne')
        (dvd_pow_self _ ei.ne')))))))))))
  have hle := Nat.le_of_dvd hweird.1.pos hdvd
  have hproper : 10773 * l.prod ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right _ _) hdvd, ?_⟩
    exact lt_of_lt_of_le (lt_mul_of_one_lt_right hpos pi.one_lt) hle
  have lower : 21546 * l.prod ≤ 19360 * (l.map (· + 1)).prod := by
    by_cases hcut : i.1 < 101
    · exact small pa pb pc pd pe pf pg ph pi (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) hcut
    · apply large
      · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : 101 ≤ i.1)) (hle.trans_lt hn)
      · exact tangentList l (fun p hp => (facts p hp).1.pos)
  rw [← total l hsort facts, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at lower
  have hd' := hdef _ hproper
  unfold Nat.Deficient at hd'
  omega
