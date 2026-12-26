import OMAReductions.R_Erdos456_erdos_456_parts_ii_R1_H2_R1

/-! An elementary quadratic sieve for the progressions jn + 1.

We weight the Ramanujan sums `F d` by μ(d)/d for squarefree d ≤ X coprime
to j. The resulting sum equals `H X j` at primes larger than X. Möbius
inversion diagonalizes its second moment, with a total rounding error ≤ X⁴.
The loss from excluding divisors that share primes with j is controlled by
the sum `T j` of reciprocal divisors, whose average is at most two.
-/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical
namespace OMA.Sieve456

private theorem progression (N j r : ℕ) (hr : 0 < r) (hc : r.Coprime j) :
    |(∑ n ∈ range N, if r ∣ n*j+1 then (1:ℝ) else 0) - (N:ℝ)/r| ≤ 1 := by
  obtain ⟨v, _, hv⟩ := Nat.exists_mul_mod_eq_of_coprime (r-1) hc.symm hr.ne'
  have e : v*j+1 ≡ 0 [MOD r] := by
    rw [mul_comm]
    have h : j*v ≡ r-1 [MOD r] := hv
    exact (show j*v+1 ≡ r [MOD r] by simpa [Nat.sub_add_cancel hr] using h.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have he (n : ℕ) : r ∣ n*j+1 ↔ n ≡ v [MOD r] := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => Nat.ModEq.cancel_right_of_coprime hc
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h.trans e.symm)),
      fun h => ((h.mul_right j).add_right 1).trans e⟩
  simp_rw [he]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hr]
  have h : (↑(N/r) : ℝ) * r ≤ N := by exact_mod_cast Nat.div_mul_le_self N r
  have h' : (N:ℝ) < (↑(N/r) + 1 : ℝ)*r := by exact_mod_cast Nat.lt_div_mul_add hr |>.trans_le (by ring_nf; omega)
  have hr' : (0:ℝ) < r := by positivity
  have := (le_div_iff₀ hr').mpr h
  have := (div_lt_iff₀ hr').mpr h'
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private def w (d k : ℕ) : ℝ := (μ (d/k) : ℝ) * k
private def F (d m : ℕ) : ℝ := ∑ k ∈ d.divisors, if k ∣ m then w d k else 0

private theorem inv (d l : ℕ) (hd : 0 < d) :
    (∑ k ∈ d.divisors, (μ (d/k) : ℝ) * (if l ∣ k then (1:ℝ) else 0)) =
      if l = d then 1 else 0 := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := fun i => if l = i then (1:ℝ) else 0)
    (g := fun i => if l ∣ i then (1:ℝ) else 0)).mp (by
      intro n hn
      simp [Nat.mem_divisors, hn.ne']) d hd
  rwa [Nat.sum_divisorsAntidiagonal' (fun x y => (μ x : ℝ) * if l ∣ y then (1:ℝ) else 0)] at h

private theorem diag (X d e : ℕ) (hd : 0 < d) (he : 0 < e) (hx : d ≤ X) :
    (∑ k ∈ d.divisors, ∑ t ∈ e.divisors,
      (μ (d/k) : ℝ) * μ (e/t) * (k.gcd t : ℝ)) =
      if d = e then (d.totient : ℝ) else 0 := by
  have aux (k t : ℕ) (hk : k ∈ d.divisors) (ht : t ∈ e.divisors) :
      (k.gcd t : ℝ) = ∑ l ∈ range (X+1), (l.totient : ℝ) *
        (if l ∣ k then (1:ℝ) else 0) * (if l ∣ t then (1:ℝ) else 0) := by
    have hp := Nat.gcd_pos_of_pos_left t (Nat.pos_of_mem_divisors hk)
    have hl := (Nat.le_of_dvd (Nat.pos_of_mem_divisors hk) (Nat.gcd_dvd_left k t)).trans
      ((Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hk)).trans hx)
    have eq : {l ∈ range (X+1) | l ∣ k.gcd t} = (k.gcd t).divisors := by
      ext l
      simp only [mem_filter, mem_range, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, hp.ne'⟩, fun h => ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hp h.1).trans hl), h.1⟩⟩
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Nat.sum_totient (k.gcd t)] -- cast on left
    push_cast
    rw [← eq, sum_filter]
    apply sum_congr rfl
    intro l _
    simp [Nat.dvd_gcd_iff, ite_and]; split_ifs <;> simp_all
  trans ∑ l ∈ range (X+1), (l.totient : ℝ) *
    (∑ k ∈ d.divisors, (μ (d/k) : ℝ) * (if l ∣ k then (1:ℝ) else 0)) *
    (∑ t ∈ e.divisors, (μ (e/t) : ℝ) * (if l ∣ t then (1:ℝ) else 0))
  · simp only [mul_sum (s := d.divisors), sum_mul, mul_sum]
    rw [sum_comm (s := range (X+1)), sum_comm (s := d.divisors)]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_comm (s := range (X+1))]
    refine sum_congr rfl fun k hk => ?_
    rw [aux k t hk ht, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp_rw [inv d _ hd, inv e _ he]
    by_cases h : d = e
    · subst e; simp [mul_ite, Nat.lt_succ_of_le hx]
    · simp [mul_ite, h, Ne.symm h]

private noncomputable def A (d : ℕ) : ℝ := (μ d : ℝ) / d

private theorem corr (N j X d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hx : d ≤ X) (hy : e ≤ X) (hc : d.Coprime j) (hb : e.Coprime j) :
    (∑ n ∈ range N, (A d * F d (n*j+1)) * (A e * F e (n*j+1))) ≤
      (if d = e then (N:ℝ)/d else 0) + (X:ℝ)^2 := by
  have bound (a b : ℕ) (ha : 0 < a) (h : b ∈ a.divisors) :
      |A a * w a b| ≤ 1 := by
    have hm (i : ℕ) : |(μ i : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    unfold A w
    rw [abs_mul, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
    calc
      _ ≤ (1/(a:ℝ)) * (1*b) := by gcongr <;> apply hm
      _ ≤ 1 := by
        rw [one_mul, one_div, inv_mul_le_iff₀ (by positivity : (0:ℝ) < a), mul_one]
        exact_mod_cast Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors h)
  let M := fun k t : ℕ => (μ (d/k) : ℝ) * μ (e/t) * (k.gcd t : ℝ)
  trans ∑ k ∈ d.divisors, ∑ t ∈ e.divisors, (A d * A e * N * M k t + 1)
  · simp only [F, mul_sum (s := d.divisors), sum_mul, mul_sum]
    rw [sum_comm]
    rw [sum_comm (s := d.divisors)]
    refine sum_le_sum fun t ht => ?_
    rw [sum_comm]
    refine sum_le_sum fun k hk => ?_
    have hk' := Nat.pos_of_mem_divisors hk
    have ht' := Nat.pos_of_mem_divisors ht
    have hp := Nat.lcm_pos hk' ht'
    have hco := Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul k t)
      (Nat.coprime_mul_iff_left.mpr ⟨hc.of_dvd_left (Nat.dvd_of_mem_divisors hk),
        hb.of_dvd_left (Nat.dvd_of_mem_divisors ht)⟩)
    let B := A d * w d k * (A e * w e t)
    have hB : |B| ≤ 1 := by
      unfold B
      rw [abs_mul]
      exact mul_le_one₀ (bound d k hd hk) (abs_nonneg _) (bound e t he ht)
    have h := mul_le_one₀ hB (abs_nonneg _) (progression N j _ hp hco)
    rw [← abs_mul, mul_sub] at h
    have eq : B * ((N:ℝ)/k.lcm t) = A d * A e * N * M k t := by
      have g : (k.gcd t : ℝ) * (k.lcm t : ℝ) = k * (t:ℝ) := by exact_mod_cast Nat.gcd_mul_lcm k t
      unfold B M w
      rw [← mul_div_assoc, div_eq_iff (by positivity : (k.lcm t : ℝ) ≠ 0)]
      linear_combination - A d * A e * N * (μ (d/k) : ℝ) * (μ (e/t) : ℝ) * g
    rw [eq] at h
    refine le_trans ?_ (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h))
    rw [mul_sum]
    apply sum_le_sum
    intro n _
    simp only [Nat.lcm_dvd_iff, B]
    by_cases hk : k ∣ n*j+1 <;> by_cases ht : t ∣ n*j+1 <;> simp [hk,ht]
  · simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, M]
    rw [diag X d e hd he hx]
    apply add_le_add
    · split
      · subst e
        have h : (μ d : ℝ)^2 ≤ 1 := by
          rcases moebius_eq_or d with h|h|h <;> norm_num [h]
        unfold A
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ d.totient by positivity),
          show (d.totient:ℝ) ≤ d by exact_mod_cast Nat.totient_le d]
      · simp
    · rw [sq]
      exact_mod_cast Nat.mul_le_mul ((Nat.card_divisors_le_self d).trans hx)
        ((Nat.card_divisors_le_self e).trans hy)

private noncomputable def S (X j : ℕ) := (Ioc 0 X).filter fun d => Squarefree d ∧ d.Coprime j
private noncomputable def H (X j : ℕ) : ℝ := ∑ d ∈ S X j, 1/(d:ℝ)
private noncomputable def T (j : ℕ) : ℝ := ∑ g ∈ j.divisors, 1/(g:ℝ)

private theorem sqsum (X : ℕ) : ∑ a ∈ Ioc 0 X, 1/(a:ℝ)^2 ≤ 2 := by
  suffices (∑ a ∈ Ioc 0 X, 1/(a:ℝ)^2) ≤ 2 - 2/((X:ℝ)+1) by
    exact this.trans (sub_le_self _ (by positivity))
  induction X with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Ioc_succ_top (by omega)]
    push_cast
    refine (add_le_add_left ih _).trans ?_
    field_simp
    nlinarith

private theorem dyad (q : ℕ) :
    (q:ℝ) ≤ 2 * ∑ a ∈ Ioc 0 (2^q : ℕ), 1/(a:ℝ) := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [pow_succ, ← sum_Ioc_consecutive _ (Nat.zero_le _ : 0 ≤ (2:ℕ)^q) (Nat.le_mul_of_pos_right _ (by decide : 0 < (2:ℕ)))]
    have h : 1 ≤ 2 * ∑ a ∈ Ioc (2^q) (2^q*2 : ℕ), 1/(a:ℝ) := by
      trans 2 * ∑ _a ∈ Ioc (2^q) (2^q*2 : ℕ), 1/((2:ℝ)^q*2)
      · rw [sum_const, Nat.card_Ioc, show (2:ℕ)^q*2-2^q = 2^q by rw [mul_two, Nat.add_sub_cancel], nsmul_eq_mul]
        push_cast
        field_simp
        exact le_rfl
      · gcongr with a ha
        · exact_mod_cast lt_trans (by positivity : 0 < (2:ℕ)^q) (mem_Ioc.mp ha).1
        · exact_mod_cast (mem_Ioc.mp ha).2
    push_cast
    linarith

private theorem decomp (n : ℕ) (hn : 0 < n) : ∃ a b : ℕ, n = a^2*b ∧ Squarefree b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Squarefree n
    · exact ⟨1,n,by simp,h⟩
    unfold Squarefree at h
    push Not at h
    obtain ⟨p, ⟨m, hm⟩, hu⟩ := h
    have hp : p ≠ 1 := by simpa using hu
    have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp [hm] at hn)
    have hp' : p ≠ 0 := by rintro rfl; simp [hm] at hn
    have pp : 1 < p := by omega
    obtain ⟨a,b,e,hb⟩ := ih m (by rw [hm]; exact lt_mul_of_one_lt_left hm' (by nlinarith)) hm'
    exact ⟨p*a,b,by rw [hm,e]; ring,hb⟩

-- Write n = a² g d with g dividing j and d squarefree and coprime to j.
private theorem lower (X j : ℕ) (hj : 0 < j) :
    (∑ n ∈ Ioc 0 X, 1/(n:ℝ)) ≤ 2 * T j * H X j := by
  let U := Ioc 0 X ×ˢ (j.divisors ×ˢ S X j)
  let f := fun p : ℕ × ℕ × ℕ => p.1^2*p.2.1*p.2.2
  have sub : Ioc 0 X ⊆ U.image f := by
    intro n hn
    obtain ⟨hn,hx⟩ := mem_Ioc.mp hn
    obtain ⟨a,b,rfl,hb⟩ := decomp n hn
    let g := b.gcd j
    have hg : g ∣ b := Nat.gcd_dvd_left _ _
    have hg' : g ∣ j := Nat.gcd_dvd_right _ _
    have gp : 0 < g := Nat.gcd_pos_of_pos_right b hj
    have hd := Nat.mul_div_cancel' hg
    have co := Nat.squarefree_mul_iff.mp (show Squarefree (g*(b/g)) by rwa [hd])
    have hc : (b/g).Coprime j := by
      have h := Nat.coprime_mul_iff_right.mpr ⟨co.1.symm, Nat.coprime_div_gcd_div_gcd gp⟩
      rwa [Nat.mul_div_cancel' hg'] at h
    refine mem_image.mpr ⟨(a,g,b/g), ?_, by simp [f, mul_assoc, hd]⟩
    have ap : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have bp : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
    have al : a ≤ X := le_trans (by nlinarith [Nat.le_mul_of_pos_right (a^2) bp] : a ≤ a^2*b) hx
    have bl := (Nat.le_mul_of_pos_left b (pow_pos ap 2)).trans hx
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨ap,al⟩, mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hg',hj.ne'⟩, mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨Nat.pos_of_ne_zero co.2.2.ne_zero, (Nat.div_le_self _ _).trans bl⟩,co.2.2,hc⟩⟩⟩
  calc
    _ ≤ ∑ n ∈ U.image f, 1/(n:ℝ) := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ p ∈ U, 1/(f p:ℝ) := by
      rw [← sum_fiberwise_of_maps_to (fun p => mem_image_of_mem f (s := U) (a := p))]
      apply sum_le_sum
      intro n hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
      exact single_le_sum (f := fun p => 1/(f p:ℝ)) (by intros; positivity) (mem_filter.mpr ⟨hp,rfl⟩)
    _ = (∑ a ∈ Ioc 0 X, 1/(a:ℝ)^2) * T j * H X j := by
      unfold T H
      simp only [sum_mul]
      simp only [U, f, sum_product, Nat.cast_mul, Nat.cast_pow, one_div,
        mul_inv, sum_mul, mul_sum, mul_assoc]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      have ht : 0 ≤ T j := by unfold T; positivity
      have hh : 0 ≤ H X j := by unfold H; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sqsum X) ht) hh

private theorem avg (B : ℕ) : ∑ j ∈ range B, T j ≤ (B:ℝ)*2 := by
  trans ∑ j ∈ range B, ∑ g ∈ Ioc 0 B, if g ∣ j ∧ j ≠ 0 then 1/(g:ℝ) else 0
  · apply sum_le_sum
    intro j hj
    rw [← sum_filter]
    unfold T
    apply sum_le_sum_of_subset_of_nonneg
    · intro g hg
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hg,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2)
          (Nat.dvd_of_mem_divisors hg)).trans (mem_range.mp hj).le⟩,Nat.mem_divisors.mp hg⟩
    · intros; positivity
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqsum B) (Nat.cast_nonneg B : (0:ℝ) ≤ B))
  rw [mul_sum]
  apply sum_le_sum
  intro g hg
  have gp := (mem_Ioc.mp hg).1
  have sub : {j ∈ range B | g ∣ j ∧ j ≠ 0} ⊆ (Ioc 0 (B/g)).image (g * ·) := by
    intro j hj
    obtain ⟨hj,⟨k,rfl⟩,hn⟩ := mem_filter.mp hj
    exact mem_image.mpr ⟨k,mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hn),
      (Nat.le_div_iff_mul_le gp).mpr (by rw [mul_comm]; exact (mem_range.mp hj).le)⟩,rfl⟩
  have h := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have b := (Nat.mul_le_mul_right g h).trans (Nat.div_mul_le_self B g)
  field_simp
  exact_mod_cast b

private theorem sieve (X j N : ℕ) (hx : 1 ≤ X) (hj : 0 < j) (hn : X^4 ≤ N) :
    (Nat.count (fun n => Nat.Prime (n*j+1)) N : ℝ) * H X j ≤ 3 * N := by
  let G := fun n : ℕ => ∑ d ∈ S X j, A d * F d (n*j+1)
  have card : #(S X j) ≤ X := by
    simpa [S] using (card_filter_le (Ioc 0 X) (fun d => Squarefree d ∧ d.Coprime j))
  have one : 1 ≤ H X j := by
    have h : 1 ∈ S X j := by simp [S,hx]
    simpa [H] using single_le_sum (f := fun d : ℕ => 1/(d:ℝ)) (by intros; positivity) h
  have high : H X j ≤ X := by
    trans ∑ _d ∈ S X j, (1:ℝ)
    · apply sum_le_sum
      intro d hd
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
        (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hd).1).1 : (1:ℝ) ≤ d) |>.trans (by norm_num)
    · simpa using (show (#(S X j):ℝ) ≤ X by exact_mod_cast card)
  have prime (n : ℕ) (h : X ≤ n) (p : Nat.Prime (n*j+1)) : G n = H X j := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨hd,hs,_⟩ := mem_filter.mp hd
    obtain ⟨dp,dx⟩ := mem_Ioc.mp hd
    have he : F d (n*j+1) = (μ d : ℝ) := by
      unfold F
      rw [sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr dp.ne')]
      · simp [w]
      intro k hk hne
      have lt := (Nat.le_of_dvd dp (Nat.dvd_of_mem_divisors hk)).trans
        (dx.trans (h.trans (Nat.le_mul_of_pos_right n hj)))
      exact if_neg (fun hv => by have := (Nat.dvd_prime p).mp hv; omega)
    rw [he, A, div_mul_eq_mul_div, ← sq, show (μ d : ℝ)^2 = 1 by
      exact_mod_cast moebius_sq_eq_one_of_squarefree hs]
  have moment : ∑ n ∈ range N, G n ^ 2 ≤ N * H X j + (X:ℝ)^4 := by
    trans ∑ d ∈ S X j, ∑ e ∈ S X j, ((if d = e then (N:ℝ)/d else 0) + (X:ℝ)^2)
    · simp only [G, sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      rw [sum_comm]
      apply sum_le_sum
      intro e he
      obtain ⟨hd,_,hc⟩ := mem_filter.mp hd
      obtain ⟨he,_,hb⟩ := mem_filter.mp he
      simpa only [sq] using corr N j X d e (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1
        (mem_Ioc.mp hd).2 (mem_Ioc.mp he).2 hc hb
    · simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      apply add_le_add
      · unfold H
        rw [mul_sum]
        apply sum_le_sum
        intro d hd
        simp [hd, div_eq_mul_inv]
      · calc
          _ ≤ (X:ℝ)*(X*(X:ℝ)^2) := by gcongr
          _ = _ := by ring
  have main : (Nat.count (fun n => Nat.Prime (n*j+1)) N : ℝ) * H X j ^ 2 ≤
      ∑ n ∈ range N, G n ^ 2 + (X:ℝ)^3 := by
    rw [Nat.count_eq_card_filter_range, ← nsmul_eq_mul, ← sum_const]
    trans ∑ n ∈ range N, (G n ^ 2 + if n < X then (X:ℝ)^2 else 0)
    · rw [sum_filter]
      apply sum_le_sum
      intro n _
      split_ifs with p h
      · exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (by linarith) high _)
      · rw [prime n (le_of_not_gt h) p, add_zero]
      · positivity
      · positivity
    · rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
      have b := card_le_card (show {n ∈ range N | n < X} ⊆ range X from
        fun _ hn => mem_range.mpr (mem_filter.mp hn).2)
      rw [card_range] at b
      rw [show (X:ℝ)^3 = X * (X:ℝ)^2 by ring]
      gcongr
  have hn' : (X:ℝ)^4 ≤ N := by exact_mod_cast hn
  have hn'' : (X:ℝ)^3 ≤ N := by exact_mod_cast (Nat.pow_le_pow_right hx (by decide : 3 ≤ 4)).trans hn
  apply le_of_mul_le_mul_right _ (show 0 < H X j by linarith)
  nlinarith only [main,moment,hn',hn'',mul_le_mul_of_nonneg_left one (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

private theorem total (q N B : ℕ) (hn : (2^q)^4 ≤ N) :
    q * (∑ j ∈ range B, Nat.count (fun n => Nat.Prime (n*j+1)) N) ≤ 24 * B * N := by
  let P := fun j : ℕ => Nat.count (fun n => Nat.Prime (n*j+1)) N
  have point (j : ℕ) : (q:ℝ) * P j ≤ 12 * N * T j := by
    by_cases h : j = 0
    · subst j
      simp [P,Nat.count_eq_card_filter_range,T]
    have hj := Nat.pos_of_ne_zero h
    have hq := (dyad q).trans (mul_le_mul_of_nonneg_left (lower (2^q) j hj) (by norm_num))
    have hs : (P j : ℝ) * H (2^q) j ≤ 3 * N :=
      sieve (2^q) j N (show 0 < (2:ℕ)^q by positivity) hj hn
    have ht : 0 ≤ T j := by unfold T; positivity
    linarith only [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (P j) : (0:ℝ) ≤ P j),
      mul_le_mul_of_nonneg_right hs ht]
  have u := sum_le_sum (s := range B) fun j _ => point j
  rw [← mul_sum, ← mul_sum] at u
  have v : (q:ℝ) * (∑ j ∈ range B, (P j:ℝ)) ≤ 24 * B * N := by
    linarith only [u, mul_le_mul_of_nonneg_left (avg B) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  exact_mod_cast v

end OMA.Sieve456

open OMA.Sieve456 in
theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_ii_R1_H2_R1.H2 := by
  intro D hD
  refine ⟨4*(24*D), by omega, 16, fun N hN => ?_⟩
  let q := Nat.log 2 N / 4
  let B := Nat.log 2 N / (4*(24*D))
  have hq : 0 < q := by
    have h := Nat.log_mono_right (b := 2) hN
    change 4 ≤ Nat.log 2 N at h
    unfold q
    omega
  have hpow : (2^q)^4 ≤ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ 4)).trans
      (Nat.pow_log_le_self _ (by omega))
  have hb : 24 * B * D ≤ q := by
    rw [mul_comm 24, mul_assoc]
    unfold B
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  apply le_of_mul_le_mul_left _ hq
  rw [← mul_assoc, mul_comm q D, mul_assoc]
  refine (Nat.mul_le_mul_left D (total q N B hpow)).trans ?_
  rw [← mul_assoc, mul_comm D]
  exact Nat.mul_le_mul_right _ hb
