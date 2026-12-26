import OMAReductions.R_Erdos396_erdos_396_R1_H2_R5_H2_R1

/-! Counting carry-free residues and charging their total cost to the factors of T!. -/
open Finset
open scoped Classical

namespace Tail396

noncomputable def good (p i n : ℕ) : Finset ℕ :=
  (range (p ^ (n+1))).filter fun x => x % p = i ∧
    ∀ a : ℕ, 0 < a → a ≤ n+1 → 2 * (x % p ^ a) < p ^ a

lemma count {p : ℕ} (hp : 0 < p) (i n : ℕ) :
    (good p i n).card ≤ ((p+1)/2)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro x hx y hy
    simp only [good, zero_add, pow_one, mem_filter, mem_range] at hx hy
    exact (Nat.mod_eq_of_lt hx.1).symm.trans
      (hx.2.1.trans (hy.2.1.symm.trans (Nat.mod_eq_of_lt hy.1)))
  | succ n ih =>
    let q := p^(n+1)
    have hq : 0 < q := by unfold q; positivity
    calc
      _ ≤ ((good p i n) ×ˢ range ((p+1)/2)).card := by
        apply card_le_card_of_injOn (fun x => (x % q, x / q))
        · intro x hx
          obtain ⟨hx, hi, h⟩ := mem_filter.mp hx
          have hx' := mem_range.mp hx
          apply mem_product.mpr
          refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hq), ?_, ?_⟩, ?_⟩
          · rw [Nat.mod_mod_of_dvd x (dvd_pow_self p (by omega : n+1 ≠ 0))]
            exact hi
          · intro a ha he
            rw [Nat.mod_mod_of_dvd x (pow_dvd_pow p he)]
            exact h a ha (by omega)
          · have ht := h (n+1+1) (by omega) le_rfl
            rw [Nat.mod_eq_of_lt hx', pow_succ] at ht
            have hl : 2 * (x/q) < p := by
              apply Nat.lt_of_mul_lt_mul_left (a := q)
              change 2*x < q*p at ht
              nlinarith [Nat.mul_div_le x q]
            exact mem_range.mpr (by change x/q < (p+1)/2; omega)
        · intro x _ y _ he
          obtain ⟨ha,hb⟩ := Prod.mk.inj he
          exact (Nat.mod_add_div x q).symm.trans (by rw [ha,hb,Nat.mod_add_div])
      _ ≤ _ := by rw [card_product, card_range, pow_succ]; exact Nat.mul_le_mul_right _ ih

noncomputable def bad (M T p i : ℕ) : Finset ℕ :=
  (range T).filter fun t => (M*(t+1)-1) % p = i ∧
    ∀ a : ℕ, 0 < a → 2*((M*(t+1)-1) % p^a) < p^a

lemma blocks {M T p n : ℕ} (hm : 0 < M) (hp : 0 < p) (hc : p.Coprime M)
    (ht : p^(n+1) ≤ T) (i : ℕ) :
    (bad M T p i).card ≤ 2*(T/p^(n+1))*((p+1)/2)^n := by
  let q := p^(n+1)
  have hq : 0 < q := by unfold q; positivity
  calc
    _ ≤ (range (T/q+1) ×ˢ good p i n).card := by
      apply card_le_card_of_injOn (fun t => (t/q, (M*(t+1)-1)%q))
      · intro t ht'
        obtain ⟨ht',hi,h⟩ := mem_filter.mp ht'
        refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (mem_range.mp ht').le)), mem_filter.mpr
          ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩⟩
        · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : n+1 ≠ 0))]
          exact hi
        · intro a ha he
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p he)]
          exact h a ha
      · intro x _ y _ he
        obtain ⟨ha,hb⟩ := Prod.mk.inj he
        change Nat.ModEq q (M*(x+1)-1) (M*(y+1)-1) at hb
        have hh := hb.add_right 1
        rw [Nat.sub_add_cancel (show 1 ≤ M*(x+1) by nlinarith),
            Nat.sub_add_cancel (show 1 ≤ M*(y+1) by nlinarith)] at hh
        have he' : x%q = y%q := Nat.ModEq.add_right_cancel' 1
          (Nat.ModEq.cancel_left_of_coprime (hc.pow_left (n+1)) hh)
        exact (Nat.mod_add_div x q).symm.trans (by rw [ha,he',Nat.mod_add_div])
    _ ≤ _ := by
      rw [card_product,card_range]
      have : 0 < T/q := Nat.div_pos ht hq
      exact Nat.mul_le_mul (show T/q+1 ≤ 2*(T/q) by omega) (count hp i n)

lemma decay {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (n+2)^2 * ((p+1)/2)^n ≤ 100*p^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n < 6
    · exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)
    have h : (n+1+2)^2 * ((p+1)/2) ≤ (n+2)^2*p := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      have h₁ : 4*((p+1)/2) ≤ 3*p := by omega
      have h₂ : (n+1+2)^2*3 ≤ 4*(n+2)^2 := by nlinarith
      nlinarith only [Nat.mul_le_mul_left ((n+1+2)^2) h₁, Nat.mul_le_mul_right p h₂]
    rw [pow_succ ((p+1)/2), pow_succ p]
    nlinarith only [Nat.mul_le_mul_right (((p+1)/2)^n) h, Nat.mul_le_mul_right p ih]

def weight (T p : ℕ) := Nat.log 2 p * T.factorial.factorization p

lemma total (T : ℕ) :
    ∑ p ∈ T.factorial.primeFactors, weight T p ≤ (Nat.log 2 T+1)*T := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_pow_eq_pow_sum, pow_mul]
  calc
    _ ≤ ∏ p ∈ T.factorial.primeFactors, p ^ T.factorial.factorization p := by
      apply prod_le_prod'
      intro p hp
      unfold weight
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.mem_primeFactors.mp hp).1.ne_zero) _
    _ = T.factorial := (Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero T)).symm
    _ ≤ T^T := Nat.factorial_le_pow T
    _ ≤ _ := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le _

lemma mults (T p : ℕ) (hp : p.Prime) : T/p ≤ T.factorial.factorization p := by
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero T)).mpr (Nat.factorial_dvd_factorial (Nat.mul_div_le T p))
  have he := Finsupp.le_def.mp h p
  rw [Nat.factorization_factorial_mul hp] at he
  omega

lemma charge {M T p C : ℕ} (hm : 0 < M) (hp : p.Prime) (hc : p.Coprime M)
    (ht : p^(400*C+2) ≤ T) (i : ℕ) :
    (Nat.log 2 T+1)*C*(bad M T p i).card ≤ weight T p := by
  have hj := Nat.le_log_of_pow_le hp.one_lt ht
  obtain ⟨n,hn⟩ : ∃ n, Nat.log p T = n+1 := ⟨Nat.log p T-1, by omega⟩
  have ht0 : T ≠ 0 := (lt_of_lt_of_le (pow_pos hp.pos _) ht).ne'
  have hq : p^(n+1) ≤ T := hn ▸ Nat.pow_log_le_self p ht0
  have hl : Nat.log 2 T+1 ≤ (n+2)*(2*Nat.log 2 p) := by
    have hlp := Nat.le_log_of_pow_le (by decide : 1 < 2)
      (show 2^1 ≤ p by simpa using hp.two_le)
    apply Nat.succ_le_of_lt
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    refine lt_of_le_of_lt (Nat.pow_log_le_self 2 ht0) ?_
    rw [mul_comm (n+2), pow_mul]
    have hu := Nat.lt_pow_succ_log_self hp.one_lt T
    rw [hn] at hu
    exact hu.trans_le (Nat.pow_le_pow_left
      ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))) _)
  have hd : 4*C*(n+2)*((p+1)/2)^n ≤ p^n := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 100)
    calc
      _ = (400*C)*(n+2)*((p+1)/2)^n := by ring
      _ ≤ (n+2)*(n+2)*((p+1)/2)^n := by gcongr; omega
      _ ≤ _ := by rw [← sq]; exact decay hp.two_le n
  have hv : p^n*(T/p^(n+1)) ≤ T/p := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    rw [mul_right_comm, ← pow_succ]
    exact Nat.mul_div_le _ _
  calc
    _ ≤ (n+2)*(2*Nat.log 2 p)*C*(2*(T/p^(n+1))*((p+1)/2)^n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hl) (blocks hm hp.pos hc hq i)
    _ = Nat.log 2 p * ((4*C*(n+2)*((p+1)/2)^n)*(T/p^(n+1))) := by ring
    _ ≤ weight T p := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right _ hd).trans (hv.trans (mults T p hp)))

end Tail396

open Tail396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R5_H2_R1.H2 := by
  intro k D _
  let C := D*(k+1)
  let r := 400*C+2
  refine ⟨r, by unfold r; omega, ?_⟩
  intro M B hm hb hM
  refine ⟨0, ?_⟩
  intro T _
  let P := T.factorial.primeFactors.filter fun p => B < p ∧ p^r ≤ T
  let S := fun i => P.biUnion fun p => bad M T p i
  let L := Nat.log 2 T+1
  have hs (i : ℕ) : L*C*(S i).card ≤ L*T := by
    calc
      _ ≤ L*C*(∑ p ∈ P, (bad M T p i).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ p ∈ P, weight T p := by
        rw [mul_sum]
        apply sum_le_sum
        intro p h
        obtain ⟨hf,hb',ht⟩ := mem_filter.mp h
        have hp := (Nat.mem_primeFactors.mp hf).1
        exact charge (by omega) hp (hp.coprime_iff_not_dvd.mpr
          (fun hd => (hM p hp hd).not_gt hb')) ht i
      _ ≤ ∑ p ∈ T.factorial.primeFactors, weight T p :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := total T
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)*L by unfold L; positivity)
  rw [← mul_assoc, show (k+1)*L*D = L*C by unfold C; ring]
  refine le_trans (Nat.mul_le_mul_left (L*C)
    (card_le_card (t := (range (k+1)).biUnion S) ?_)) ?_
  · intro t h
    obtain ⟨ht,i,hi,p,hp,hbp,hpt,hd,ha⟩ := mem_filter.mp h
    have hle : p ≤ T := le_trans (Nat.le_self_pow (by unfold r; omega) _) hpt
    have hP : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp, Nat.dvd_factorial hp.pos hle, Nat.factorial_ne_zero T⟩, hbp, hpt⟩
    refine mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_biUnion.mpr
      ⟨p,hP,mem_filter.mpr ⟨ht,?_,ha⟩⟩⟩
    have he := (Nat.modEq_iff_dvd' (show i ≤ M*(t+1)-1 by
      have : M ≤ M*(t+1) := by nlinarith
      omega)).mpr hd
    exact Eq.trans he.symm (Nat.mod_eq_of_lt (by omega : i < p))
  · calc
      _ ≤ L*C*(∑ i ∈ range (k+1), (S i).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _i ∈ range (k+1), L*T := by rw [mul_sum]; exact sum_le_sum fun i _ => hs i
      _ = _ := by simp [mul_assoc]
