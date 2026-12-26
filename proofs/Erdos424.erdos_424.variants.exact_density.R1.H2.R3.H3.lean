import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R3

/-! A second moment proof of the multiplication table estimate. -/

open Finset Filter
noncomputable section
namespace Table424

private def hit (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private lemma hits (d N : ℕ) (hd : 0 < d) :
    ∑ n ∈ Ioc 0 N, hit d n = ((N / d : ℕ) : ℝ) := by
  have he : (Ioc 0 N).filter (fun n => d ∣ n) =
      (Ioc 0 (N/d)).image (fun i => i*d) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_image, Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨⟨hn,hN⟩,i,rfl⟩
      exact ⟨i,⟨Nat.pos_of_mul_pos_left hn,
        by rwa [mul_comm]⟩,mul_comm _ _⟩
    · rintro ⟨i,⟨hi,hN⟩,rfl⟩
      exact ⟨⟨by positivity,hN⟩,dvd_mul_left _ _⟩
  unfold hit
  rw [← sum_filter,he,sum_const,card_image_of_injective _ (mul_left_injective₀ hd.ne')]
  simp

private lemma floorBounds (d N : ℕ) (hd : 0 < d) :
    ((N/d : ℕ) : ℝ) ≤ N * (1 / (d:ℝ)) ∧
    N * (1 / (d:ℝ)) - 1 ≤ ((N/d : ℕ) : ℝ) := by
  rw [← mul_div_assoc,mul_one,sub_le_iff_le_add]
  constructor
  · exact (le_div_iff₀ (by positivity)).2 (by exact_mod_cast Nat.div_mul_le_self N d)
  · apply (div_le_iff₀ (by positivity)).2
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N/d)) |>.le

private abbrev P := Nat.Primes
private def w (p : P) : ℝ := 1 / (p.val : ℝ)
private def mass (s : Finset P) := ∑ p ∈ s, w p
private def countP (s : Finset P) (n : ℕ) := ∑ p ∈ s, hit p.val n
private def err (s : Finset P) (n : ℕ) := (countP s n - mass s)^2

private lemma cross (N : ℕ) (p q : P) :
    ∑ n ∈ Ioc 0 N, hit p.val n * hit q.val n ≤
      N * w p * w q + (if p = q then N * w p else 0) := by
  have hp := p.property.pos
  have hq := q.property.pos
  by_cases h : p = q
  · subst q
    rw [if_pos rfl]
    have he (n : ℕ) : hit p.val n * hit p.val n = hit p.val n := by
      unfold hit
      split <;> simp
    simp_rw [he]
    rw [hits _ _ hp]
    unfold w
    exact le_add_of_nonneg_of_le (by positivity) (floorBounds _ _ hp).1
  rw [if_neg h,add_zero]
  have hc := (Nat.coprime_primes p.property q.property).mpr (mt Subtype.ext h)
  have he (n : ℕ) : hit p.val n * hit q.val n = hit (p.val*q.val) n := by
    have iff' : p.val*q.val ∣ n ↔ p.val ∣ n ∧ q.val ∣ n :=
      ⟨fun hn => ⟨dvd_of_mul_right_dvd hn,dvd_of_mul_left_dvd hn⟩,
       fun hn => hc.mul_dvd_of_dvd_of_dvd hn.1 hn.2⟩
    simp [hit,iff',ite_and]; split_ifs <;> rfl
  simp_rw [he]
  rw [hits _ _ (Nat.mul_pos hp hq)]
  apply (floorBounds _ _ (Nat.mul_pos hp hq)).1.trans
  unfold w
  rw [Nat.cast_mul,one_div, mul_inv,one_div,one_div,mul_assoc]

private lemma variance (s : Finset P) (N : ℕ) (hN : s.card ≤ N) :
    ∑ n ∈ Ioc 0 N, err s n ≤ 3*N*mass s := by
  have hm : 0 ≤ mass s := by unfold mass w; positivity
  have h₁ : N * mass s - (s.card:ℝ) ≤ ∑ n ∈ Ioc 0 N, countP s n := by
    unfold countP mass
    rw [sum_comm,mul_sum]
    have aux (p : P) := hits p.val N p.property.pos
    simp_rw [aux]
    simpa [sum_sub_distrib,w] using
      (sum_le_sum (s := s) (fun p _ => (floorBounds p.val N p.property.pos).2))
  have h₂ : ∑ n ∈ Ioc 0 N, countP s n ^ 2 ≤ N * mass s * mass s + N * mass s := by
    unfold countP
    simp_rw [sq,sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ s, ∑ q ∈ s, (N * w p * w q + (if p = q then N * w p else 0)) := by
        apply sum_le_sum
        intro p _
        rw [sum_comm]
        exact sum_le_sum fun q _ => cross N p q
      _ = _ := by
        simp only [sum_add_distrib,← mul_sum,sum_ite_eq]
        simp [mass,← sum_mul,← mul_sum]
  unfold err
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,Nat.card_Ioc,
    Nat.sub_zero,nsmul_eq_mul,← sum_mul,← mul_sum]
  have hc : (s.card:ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [mul_le_mul_of_nonneg_right h₁ hm,mul_le_mul_of_nonneg_right hc hm]

private def C : ℝ := ∑' p : P, (w p)^2
private def common (s : Finset P) (x : ℕ × ℕ) :=
  ∑ p ∈ s, hit p.val x.1 * hit p.val x.2

private lemma shared (s : Finset P) (B : ℕ) :
    ∑ x ∈ Ioc 0 B ×ˢ Ioc 0 B, common s x ≤ (B:ℝ)^2 * C := by
  have hs : Summable (fun p : P => w p ^ 2) := by
    simpa [w,div_pow,Function.comp_def] using!
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective
        Nat.Primes.coe_nat_injective
  unfold common
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum s (fun _ _ => sq_nonneg _)) (sq_nonneg (B:ℝ)))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [sum_product]
  simp only [← mul_sum,← sum_mul,hits _ _ p.property.pos,← mul_pow,← sq]
  exact pow_le_pow_left₀ (by positivity) (floorBounds _ _ p.property.pos).1 2

private lemma cost (s : Finset P) (T : ℝ) (ht : 1 ≤ T) (hm : 6*T^2 ≤ mass s)
    (a b : ℕ) :
    T * mass s ≤ err s (a*b) + (err s a + err s b + 2*T*common s (a,b)) := by
  have he : countP s (a*b) + common s (a,b) = countP s a + countP s b := by
    unfold countP common
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    simp only [hit,p.property.dvd_mul]
    by_cases ha : p.val ∣ a <;> by_cases hb : p.val ∣ b <;> simp [ha,hb]
  unfold err
  nlinarith only [congrArg (fun x : ℝ => 2*T*x) he,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ T by linarith),
    sq_nonneg (countP s a - mass s + T), sq_nonneg (countP s b - mass s + T),
    sq_nonneg (countP s (a*b) - mass s - T),mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg T)]

private lemma transfer {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (f : α → β) (hf : Set.InjOn f A) (hb : ∀ i ∈ A, f i ∈ B)
    (g : β → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ A, g (f i) ≤ ∑ i ∈ B, g i := by
  rw [← sum_image hf]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hb) (fun i _ _ => hg i)

private def fee (s : Finset P) (T : ℝ) (x : ℕ × ℕ) :=
  err s x.1 + err s x.2 + 2*T*common s x

private lemma fees (s : Finset P) (T : ℝ) (ht : 0 ≤ T) (hc : T*C ≤ mass s)
    (B : ℕ) (hb : s.card ≤ B) :
    ∑ x ∈ Ioc 0 B ×ˢ Ioc 0 B, fee s T x ≤ 8*(B:ℝ)^2*mass s := by
  unfold fee
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_product,sum_product]
  simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,← mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_left (variance s B hb) (Nat.cast_nonneg (α := ℝ) B),
    mul_le_mul_of_nonneg_left (shared s B) ht,mul_le_mul_of_nonneg_left hc (sq_nonneg (B:ℝ))]

private def values : Set ℕ :=
  {n | ∃ a b : ℕ, a < b ∧ b ≤ 2*a ∧ n+1 = a*b}

private lemma estimate (s : Finset P) (T : ℝ) (ht : 1 ≤ T)
    (hc : T*C ≤ mass s) (hm : 6*T^2 ≤ mass s)
    (N : ℕ) (hn : s.card ≤ N) (hb : s.card ≤ (2*N).sqrt) :
    ((values ∩ Set.Iio N).ncard : ℝ) * (T * mass s) ≤ 19*N*mass s := by
  classical
  let B := (2*N).sqrt
  let A := ((Set.finite_Iio N).subset
    (Set.inter_subset_right (s := values))).toFinset
  have ha (n : ℕ) : n ∈ A ↔ n ∈ values ∧ n < N := by simp [A]
  have hw : ∀ n ∈ A, ∃ x : ℕ × ℕ, n+1 = x.1*x.2 ∧
      x ∈ Ioc 0 B ×ˢ Ioc 0 B := by
    intro n h
    obtain ⟨⟨a,b,hab,hba,he⟩,hlt⟩ := (ha n).mp h
    have h₁ : 0 < a := by omega
    have h₂ : b ≤ B := Nat.le_sqrt.mpr (by nlinarith)
    exact ⟨(a,b),he,mem_product.mpr ⟨mem_Ioc.mpr ⟨h₁,by omega⟩,
      mem_Ioc.mpr ⟨by omega,h₂⟩⟩⟩
  choose! f hf using hw
  have fi : Set.InjOn f A := by
    intro i hi j hj hij
    have hi' := (hf i hi).1
    rw [hij,← (hf j hj).1] at hi'
    exact Nat.succ.inj hi'
  have ht' : 0 ≤ T := by linarith
  have hu := transfer A (Ioc 0 N) Nat.succ Nat.succ_injective.injOn
    (fun i hi => mem_Ioc.mpr ⟨Nat.succ_pos _,(ha i).mp hi |>.2⟩)
    (err s) (fun _ => sq_nonneg _)
  have hv := transfer A _ f fi (fun i hi => (hf i hi).2) (fee s T) (by
    intro x
    unfold fee err common hit
    positivity)
  have hsum : ∑ _i ∈ A, T * mass s ≤ ∑ i ∈ A, (err s (i+1) + fee s T (f i)) := by
    apply sum_le_sum
    intro i hi
    rw [(hf i hi).1]
    exact cost s T ht hm _ _
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hsum
  have hcard : (values ∩ Set.Iio N).ncard = A.card := by simp [A]
  rw [hcard]
  apply (hsum.trans (add_le_add (hu.trans (variance s N hn))
    (hv.trans (fees s T ht' hc B hb)))).trans
  have hb' : (B:ℝ)^2 ≤ 2*N := by exact_mod_cast (show B^2 ≤ 2*N by
    rw [sq]; exact Nat.sqrt_le _)
  nlinarith [mul_le_mul_of_nonneg_right hb' (show 0 ≤ mass s by exact le_trans (by positivity) hm)]

end Table424
open Table424

theorem OMA.solution : OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R3.H3 := by
  change values.HasDensity 0
  unfold Set.HasDensity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let T := 1 + 20/ε
  have ht : 1 ≤ T := by unfold T; simp; positivity
  have ht' : 0 < T := by linarith
  obtain ⟨s,hs⟩ : ∃ s : Finset P, max (6*T^2) (T*C) < mass s := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le
      (fun p => by change (0:ℝ) ≤ 1 / (p.val:ℝ); positivity) h)
  obtain ⟨hm,hc⟩ := max_lt_iff.mp hs
  have hp : 0 < mass s := lt_trans (by positivity) hm
  filter_upwards [eventually_ge_atTop (s.card*s.card + s.card + 1)] with N hN
  have hn : 0 < N := by omega
  have h := estimate s T ht hc.le hm.le N (by omega) (Nat.le_sqrt.mpr (by omega))
  simp only [Set.partialDensity,Set.inter_univ,Set.univ_inter,Set.ncard_Iio_nat,
    Real.dist_eq,sub_zero,abs_of_nonneg (by positivity : 0 ≤
      ((values ∩ Set.Iio N).ncard : ℝ) / N)]
  apply (div_lt_iff₀ (by positivity)).mpr
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ T * mass s by positivity)
  apply h.trans_lt
  have he : 19 < ε*T := by
    unfold T
    rw [mul_add,mul_one,mul_div_cancel₀ _ hε.ne']
    linarith
  nlinarith only [mul_lt_mul_of_pos_right he (show 0 < (N:ℝ)*mass s by positivity)]
