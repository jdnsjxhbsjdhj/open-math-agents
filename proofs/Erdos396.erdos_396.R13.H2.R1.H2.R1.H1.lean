import OMAReductions.R_Erdos396_erdos_396_R13_H2_R1_H2_R1

/-! Counting restricted digits and double counting prime divisors. -/
open Finset Filter
open scoped Classical

namespace DigitEstimate

noncomputable def low (p N : ℕ) := (range (N+1)).filter fun y =>
  ∀ r : ℕ, 2 * ((y / p ^ r) % p) < p

lemma count (p N d : ℕ) :
    (low p N).card ≤ ((p+1)/2)^d * (N / p^d + 1) := by
  induction d generalizing N with
  | zero => simpa [low] using card_le_card (filter_subset
      (fun y : ℕ => ∀ r : ℕ, 2 * ((y / p ^ r) % p) < p) (range (N+1)))
  | succ d ih =>
    rw [pow_succ', pow_succ', ← Nat.div_div_eq_div_mul, mul_assoc]
    refine le_trans (b := ((range ((p+1)/2)) ×ˢ low p (N/p)).card) ?_
      (by rw [card_product, card_range]; exact Nat.mul_le_mul_left _ (ih _))
    apply card_le_card_of_injOn (fun y => (y%p,y/p))
    · intro y hy
      obtain ⟨hy,h⟩ := mem_filter.mp hy
      have h0 := h 0
      simp at h0
      refine mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (Nat.le_of_lt_succ (mem_range.mp hy)))), ?_⟩⟩
      intro r
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (r+1)
    · intro x _ y _ he
      obtain ⟨a,b⟩ := Prod.mk.inj he
      exact (Nat.mod_add_div x p).symm.trans (by rw [a,b,Nat.mod_add_div])

lemma estimate {p X d : ℕ} (hp : 2 ≤ p) (h : p^(d+1) ≤ X) :
    ((low p (X/p)).card : ℝ) ≤ 2 * (2/3 : ℝ)^d * ↑(X/p : ℕ) := by
  have ha : (((p+1)/2 : ℕ) : ℝ) ≤ 2/3 * p := by
    have ht : 3 * (((p+1)/2 : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast (show 3*((p+1)/2) ≤ 2*p by omega)
    linarith
  have hb : p^d ≤ X/p := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rwa [← pow_succ])
  have hc : p^d * (X/p/p^d + 1) ≤ 2*(X/p) := by
    rw [mul_add,mul_one,mul_comm (p^d)]
    have := Nat.div_mul_le_self (X/p) (p^d)
    omega
  have he : (p:ℝ)^d * (↑(X/p/p^d : ℕ) + 1) ≤ 2 * ↑(X/p : ℕ) := by exact_mod_cast hc
  have ht := Nat.cast_le (α := ℝ) |>.mpr (count p (X/p) d)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha d)
    (by positivity)).trans ?_)
  rw [mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (by ring_nf; exact le_rfl)

def group (X d : ℕ) := (range (X+1)).filter fun p =>
  p.Prime ∧ p^(d+1) ≤ X ∧ X < p^(d+2)

lemma total (X d : ℕ) : ∑ p ∈ group X d, X/p ≤ (d+2)*X := by
  have ones (s : Finset ℕ) : (∑ _ ∈ s, (1 : ℕ)) = s.card := by simp
  simp_rw [← Nat.card_multiples, ← ones, sum_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => d+2) ?_) (by simp [mul_comm])
  intro i hi
  rw [← sum_filter, ones]
  let S := (group X d).filter fun p => p ∣ i+1
  change S.card ≤ d+2
  have hx : i+1 ≤ X := mem_range.mp hi
  have sub : S ⊆ (i+1).primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1,hd,by omega⟩
  have hprod : ∏ p ∈ S, p ≤ X := le_trans (Nat.le_of_dvd (by omega : 0 < i+1)
    ((prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _))) hx
  by_contra! hn
  have ht : ∏ _p ∈ S, X < ∏ p ∈ S, p^(d+2) :=
    prod_lt_prod_of_nonempty (fun _ _ => by omega)
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.2.2)
      (card_pos.mp (by omega))
  rw [prod_const, prod_pow] at ht
  exact ht.not_ge ((Nat.pow_le_pow_left hprod _).trans (Nat.pow_le_pow_right (by omega) hn.le))

noncomputable def bad (X d : ℕ) :=
  (group X d).biUnion fun p => (low p (X/p)).image (fun y => y*p)

noncomputable def weight (d : ℕ) : ℝ := 2 * (2/3 : ℝ)^d * (d+2 : ℝ)

lemma bound (X d : ℕ) : ((bad X d).card : ℝ) ≤ weight d * X := by
  have hn : (bad X d).card ≤ ∑ p ∈ group X d, (low p (X/p)).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have hr := (Nat.cast_le (α := ℝ)).mpr hn
  rw [Nat.cast_sum] at hr
  refine hr.trans ((sum_le_sum (g := fun p => 2 * (2/3 : ℝ)^d * ↑(X/p : ℕ)) ?_).trans ?_)
  · intro p hp
    obtain ⟨h,h',_⟩ := (mem_filter.mp hp).2
    exact estimate h.two_le h'
  rw [← mul_sum, ← Nat.cast_sum]
  unfold weight
  rw [mul_assoc (2 * _)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast total X d) (by positivity)

lemma series : Summable weight := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖(2/3 : ℝ)‖ < 1 by norm_num)
  have g := summable_geometric_of_lt_one (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)
  exact ((h.mul_left 2).add (g.mul_left 4)).congr (by intro n; unfold weight; ring)

end DigitEstimate

open DigitEstimate

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R13_H2_R1_H2_R1.H1 := by
  intro ε hε
  obtain ⟨D,hD,hsmall⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_sum_nat_add weight).eventually (gt_mem_nhds hε))).exists
  refine ⟨D+1, by omega, 1, ?_⟩
  intro X hX
  refine ⟨(range (X+1)).biUnion fun i => bad X (i+D), ?_, ?_⟩
  · have ht : Summable (fun i => weight (i+D)) := (summable_nat_add_iff D).mpr series
    have hs := ht.sum_le_tsum (range (X+1)) (by intros; unfold weight; positivity)
    have hc : (( (range (X+1)).biUnion fun i => bad X (i+D)).card : ℝ) ≤
        ↑(∑ i ∈ range (X+1), (bad X (i+D)).card) := Nat.cast_le.mpr card_biUnion_le
    rw [Nat.cast_sum] at hc
    refine hc.trans ((sum_le_sum fun i _ => bound X (i+D)).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hs.trans (le_of_lt hsmall)) (by positivity)
  intro x hx hout p hp hpow hdvd
  by_contra! h
  apply hout
  have hl := Nat.le_log_of_pow_le hp.one_lt hpow
  have hu := Nat.log_le_self p X
  let i := Nat.log p X - (D+1)
  have he : i+D+1 = Nat.log p X := by unfold i; omega
  refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr ⟨p,?_,?_⟩⟩
  · have hle := Nat.pow_log_le_self p (by omega : X ≠ 0)
    have hpl : p ≤ X := (Nat.le_self_pow (by omega : Nat.log p X ≠ 0) p).trans hle
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),hp,by rwa [he],?_⟩
    rw [show i+D+2 = (Nat.log p X).succ by omega]
    exact Nat.lt_pow_succ_log_self hp.one_lt X
  exact mem_image.mpr ⟨x/p,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx)),h⟩,
    Nat.div_mul_cancel hdvd⟩
