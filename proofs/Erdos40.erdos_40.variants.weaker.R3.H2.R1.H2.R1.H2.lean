import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1_H2_R1

/-! A finite factorial moment estimate for disjoint pairs. -/
open Finset AdditiveCombinatorics Filter
open scoped Classical
noncomputable section
namespace SparsePairs

abbrev d (i : ℕ) := Nat.sqrt (Nat.sqrt (Nat.sqrt ((i+1)^5))) + 1
abbrev W (N : ℕ) := (i : Fin (N+1)) → Fin (d i.val)
def C {N : ℕ} (w : W N) : Set ℕ := {i | ∃ h : i < N+1, w ⟨i,h⟩ = 0}
def p (i : ℕ) : ℝ := (d i : ℝ)⁻¹
lemma pp (i : ℕ) : 0 ≤ p i := by unfold p; positivity

def S (n : ℕ) := (range (n+1)).filter fun i => i < n-i
def hits (A : Set ℕ) (n : ℕ) (s : Finset ℕ) :=
  s.filter fun i => i ∈ A ∧ n-i ∈ A
def mass (n : ℕ) := ∑ i ∈ S n, p i * p (n-i)
lemma mp (n : ℕ) : 0 ≤ mass n :=
  sum_nonneg fun _ _ => mul_nonneg (pp _) (pp _)

lemma forced (N : ℕ) (t : Finset ℕ) (ht : ∀ i ∈ t, i ≤ N) :
    ((univ.filter fun w : W N => ∀ i ∈ t, i ∈ C w).card : ℝ) ≤
      (Fintype.card (W N) : ℝ) * ∏ i ∈ t, p i := by
  let a (i : Fin (N+1)) : Finset (Fin (d i.val)) := if i.val ∈ t then {0} else univ
  have sub : (univ.filter fun w : W N => ∀ i ∈ t, i ∈ C w) ⊆ Fintype.piFinset a := by
    intro w hw
    apply Fintype.mem_piFinset.mpr
    intro i
    unfold a
    split
    next h =>
      obtain ⟨_,he⟩ := (mem_filter.mp hw).2 i.val h
      exact mem_singleton.mpr he
    next => simp
  let u := univ.filter fun i : Fin (N+1) => i.val ∈ t
  have im : u.image Fin.val = t := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    · intro h
      exact mem_image.mpr ⟨⟨i,by have := ht i h; omega⟩, mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  rw [Fintype.card_piFinset, show Fintype.card (W N) = ∏ i : Fin (N+1), d i.val by
        simp [W, Fintype.card_pi], Nat.cast_prod, Nat.cast_prod,
      ← im, prod_image (fun _ _ _ _ h => Fin.ext h)]
  unfold u
  rw [prod_filter, ← prod_mul_distrib]
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  by_cases h : i.val ∈ t
  · simp [a,h,p]; exact (mul_inv_cancel₀ (by positivity)).symm
  · simp [a,h]

def q (n : ℕ) := ((n:ℝ)+1) ^ (-(5/4 : ℝ))
lemma psq (i : ℕ) : p i ^ 2 ≤ q i := by
  have h : (i+1)^5 ≤ d i ^ 8 := by
    rw [show 8 = 2*2*2 by decide, pow_mul, pow_mul]
    apply le_of_lt
    rw [← Nat.sqrt_lt', ← Nat.sqrt_lt', ← Nat.sqrt_lt']
    exact Nat.lt_succ_self _
  unfold p q
  rw [inv_pow, Real.rpow_neg (by positivity)]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), show (5/4:ℝ) * ↑(4:ℕ) = ↑(5:ℕ) by norm_num,
    Real.rpow_natCast, ← pow_mul]
  exact_mod_cast h

def B (N n k : ℕ) (s t : Finset ℕ) :=
  univ.filter fun w : W N => (∀ i ∈ t, i ∈ C w) ∧ k ≤ (hits (C w) n s).card

lemma moment (N n : ℕ) (hn : n ≤ N) (k : ℕ) (s t : Finset ℕ)
    (hs : s ⊆ S n) (ht : ∀ i ∈ t, i ≤ N)
    (hd : ∀ i ∈ s, i ∉ t ∧ n-i ∉ t) :
    ((B N n k s t).card : ℝ) ≤
      (Fintype.card (W N) : ℝ) * (∏ i ∈ t, p i) * mass n ^ k := by
  induction k generalizing s t with
  | zero => simpa [B] using forced N t ht
  | succ k ih =>
    let f (i : ℕ) := B N n k (s.erase i) (insert i (insert (n-i) t))
    have sub : B N n (k+1) s t ⊆ s.biUnion f := by
      intro w hw
      obtain ⟨hw,hk⟩ := (mem_filter.mp hw).2
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (hits (C w) n s).card by omega)
      obtain ⟨his,ha,hb⟩ := mem_filter.mp hi
      refine mem_biUnion.mpr ⟨i,his,mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
      · simpa [ha,hb] using hw
      · have he : hits (C w) n (s.erase i) = (hits (C w) n s).erase i := by
          ext j
          simp [hits,and_assoc]
        rw [he,card_erase_of_mem hi]
        omega
    let r := (Fintype.card (W N) : ℝ) * (∏ i ∈ t, p i) * mass n ^ k
    have hr : 0 ≤ r := mul_nonneg (mul_nonneg (by positivity)
      (prod_nonneg fun i _ => pp i)) (pow_nonneg (mp _) _)
    refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum, pow_succ, ← mul_assoc]
    change _ ≤ r * mass n
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (f := fun i => p i * p (n-i)) hs
        (fun i _ _ => mul_nonneg (pp _) (pp _))) hr)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have a := (mem_filter.mp (hs hi)).2
    have b := hd i hi
    refine (ih (s.erase i) (insert i (insert (n-i) t))
      ((erase_subset _ _).trans hs) ?_ ?_).trans ?_
    · intro j hj
      simp only [mem_insert] at hj
      rcases hj with rfl | rfl | h
      · omega
      · omega
      · exact ht _ h
    · intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have c := (mem_filter.mp (hs hj)).2
      have e := hd j hj
      simp only [mem_insert]
      grind
    · rw [prod_insert (by simp [b.1,ne_of_lt a]),prod_insert b.2]
      unfold r
      exact le_of_eq (by ring)

lemma series : Summable fun n => mass n ^ 16 := by
  have hq : Summable q := by
    change Summable (fun n : ℕ => ((n:ℝ)+1) ^ (-(5/4:ℝ)))
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (show -(5/4:ℝ) < -1 by norm_num))
  let D := (∑' i, q i) * (2:ℝ) ^ (5/4:ℝ)
  have qp (i : ℕ) : 0 ≤ q i := by unfold q; positivity
  have hD : 0 ≤ ∑' i, q i := tsum_nonneg qp
  have maj : Summable fun n : ℕ => D ^ 8 * ((n:ℝ)+1) ^ (-2:ℝ) := by
    apply Summable.mul_left
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (show (-2:ℝ) < -1 by norm_num))
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ maj
  intro n
  have low : ∑ i ∈ S n, p i ^ 2 ≤ ∑' i, q i :=
    (sum_le_sum fun i _ => psq i).trans (hq.sum_le_tsum _ fun i _ => qp i)
  have high : ∑ i ∈ S n, p (n-i) ^ 2 ≤
      ((n:ℝ)+1) * ((2:ℝ) ^ (5/4:ℝ) * q n) := by
    refine le_trans (b := ∑ _i ∈ range (n+1), (2:ℝ) ^ (5/4:ℝ) * q n) ?_ (by simp)
    refine le_trans (sum_le_sum (s := S n) (g := fun _ => (2:ℝ) ^ (5/4:ℝ) * q n) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg
        (by positivity) (qp _)))
    intro i hi
    have h := (mem_filter.mp hi).2
    refine (psq _).trans ?_
    unfold q
    rw [show (2:ℝ) ^ (5/4:ℝ) = ((2:ℝ)⁻¹) ^ (-(5/4:ℝ)) by
          rw [Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num),inv_inv],
        ← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    have hn : (n:ℝ)+1 ≤ 2 * ((↑(n-i):ℝ)+1) := by exact_mod_cast (show n+1 ≤ 2*(n-i+1) by omega)
    linarith
  have h : mass n ^ 2 ≤ D * ((n:ℝ)+1) ^ (-(1/4:ℝ)) := by
    refine (sum_mul_sq_le_sq_mul_sq (S n) p (fun i => p (n-i))).trans
      ((mul_le_mul low high (by positivity) hD).trans ?_)
    unfold D q
    rw [show -(1/4:ℝ) = 1 + -(5/4:ℝ) by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one]
    exact le_of_eq (by ring)
  rw [show 16 = 2 * 8 by decide, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h 8).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show -(1/4:ℝ) * ↑(8:ℕ) = -2 by norm_num]

lemma reps (A : Set ℕ) (n : ℕ) :
    sumRep A n ≤ 2 * (hits A n (S n)).card + 1 := by
  rw [sumRep_def]
  let s := hits A n (S n)
  let u := s.image fun i => (i,n-i)
  let v := s.image fun i => (n-i,i)
  have sub : ((HasAntidiagonal.antidiagonal n).filter
      fun x : ℕ × ℕ => x.1 ∈ A ∧ x.2 ∈ A) ⊆ u ∪ v ∪ {(n/2,n/2)} := by
    rintro ⟨i,j⟩ h
    obtain ⟨h,hi,hj⟩ := mem_filter.mp h
    have he : i+j=n := HasAntidiagonal.mem_antidiagonal.mp h
    change i ∈ A at hi
    change j ∈ A at hj
    rcases lt_trichotomy i j with a|a|a
    · apply mem_union_left
      apply mem_union_left
      exact mem_image.mpr ⟨i, by simp [s,hits,S,show n-i=j by omega,a,hi,hj]; omega,
        by simp [show n-i=j by omega]⟩
    · exact mem_union_right _ (mem_singleton.mpr (by ext <;> simp <;> omega))
    · apply mem_union_left
      apply mem_union_right
      exact mem_image.mpr ⟨j, by simp [s,hits,S,show n-j=i by omega,a,hi,hj]; omega,
        by simp [show n-j=i by omega]⟩
  have hu : u.card ≤ s.card := card_image_le
  have hv : v.card ≤ s.card := card_image_le
  have hh := (card_le_card sub).trans (card_union_le _ _)
  rw [card_singleton] at hh
  have := card_union_le u v
  change _ ≤ 2 * s.card + 1
  omega

end SparsePairs
open SparsePairs

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1_H2_R1.H2 := by
  obtain ⟨L,hL⟩ := ((tendsto_sum_nat_add (fun n => mass n ^ 16)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))).exists
  refine ⟨L+32,fun N => ?_⟩
  let bad := univ.filter fun w : W N => ¬ ∀ n ≤ N, sumRep (C w) n ≤ L+32
  let f (i : ℕ) := B N (i+L) 16 (S (i+L)) ∅
  let s := (range (N+1)).filter fun i => i+L ≤ N
  have sub : bad ⊆ s.biUnion f := by
    intro w hw
    have h := (mem_filter.mp hw).2
    push Not at h
    obtain ⟨n,hn,h⟩ := h
    have small : sumRep (C w) n ≤ n+1 := by
      rw [sumRep_def]
      exact (card_filter_le _ _).trans (Nat.card_antidiagonal n).le
    refine mem_biUnion.mpr ⟨n-L, by simp [s]; omega, ?_⟩
    unfold f
    rw [Nat.sub_add_cancel (by omega : L ≤ n)]
    have := reps (C w) n
    exact mem_filter.mpr ⟨mem_univ _,by simp,by omega⟩
  let T : ℝ := Fintype.card (W N)
  have ht : 0 < T := by unfold T; exact_mod_cast Fintype.card_pos
  have bound : (bad.card : ℝ) ≤ T * ∑' i, mass (i+L)^16 := by
    refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    have hsum := (summable_nat_add_iff L).mpr series
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum s (fun i _ => by positivity)) ht.le)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    simpa [f,T] using moment N (i+L) (mem_filter.mp hi).2 16 (S (i+L)) ∅
      (Subset.refl _) (by simp) (by simp)
  change (∑' i, mass (i+L)^16) < 1/3 at hL
  have hh : 3 * (bad.card : ℝ) < T := by
    linarith [mul_lt_mul_of_pos_left hL ht]
  have res : 3 * bad.card < Fintype.card (W N) := by
    unfold T at hh
    exact_mod_cast hh
  refine lt_of_eq_of_lt ?_ res
  apply congrArg (fun x : ℕ => 3 * x)
  apply congrArg (fun s : Finset (W N) => s.card)
  ext w
  simp only [bad, mem_filter, mem_univ, true_and]
  rfl
