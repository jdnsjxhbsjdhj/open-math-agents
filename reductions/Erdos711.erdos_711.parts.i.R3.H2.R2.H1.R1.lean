import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R2

-- Reduction Erdos711.erdos_711.parts.i.R3.H2.R2.H1.R1 of step Erdos711.erdos_711.parts.i.R3.H2.R2.H1
-- Credit: @vovakirdan

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R2_H1_R1

/-!
Two bounds on unions of dense subsets of short prime progressions.

Unconditionally, prime_medium proves the requested conclusion up to
  128 (96j+68) (96j+69) |A| ≤ 2^(186h).
This uses the cubic estimate in the parent and the product of the
primes sharing a pair. The idea to count these factors separately
also appears in the desk note by @Gonhog-Creator (24 December 2026).
The exponent 186 comes from 3*64 minus 3*2.

For larger families, the open input H1 concerns *full progressions of
a fixed length*, with no prescribed offsets. H2 is a standard finite
density theorem, here needed in Lean. In each dyadic group of primes
we partition the ambient interval into windows, apply density in
the index sets, and divide by the index stride to recover the original
prime direction. We sum the surviving incidences over all windows.

References: Chen and Korsky, Improved Bounds for Distinct Multiples
in Intervals, arXiv:2607.26450v2, Lemma 2.1 and Appendix A.
Green and Ruzsa, On the arithmetic Kakeya conjecture of Katz and Tao,
arXiv:1712.02108. Szemerédi, On sets of integers containing no k
elements in arithmetic progression (1975).
-/

open Finset
open scoped Classical

/- Fixed-length arithmetic Kakeya, only for distinct prime differences.
The length and the multiplicative constant can depend on j. This is
the remaining open projection estimate. -/
def H1 : Prop :=
  ∀ j : ℕ, 4 ≤ j → ∃ l C : ℕ, 1<l ∧ 0<C ∧
    ∀ D X : Finset ℕ, (∀ p ∈ D, p.Prime) →
      (∀ p ∈ D, ∃ x : ℕ, ∀ i<l, x+p*i ∈ X) → D.card^(2*j-1) ≤ C*X.card^(2*j)

/- Standard finite Szemerédi theorem, restricted to density 1/8
on a single sufficiently large dyadic interval for each length. -/
def H2 : Prop :=
  ∀ l : ℕ, 1<l → ∃ d : ℕ,
    ∀ T : Finset ℕ, T ⊆ range (2*2^d) → 2*2^d ≤ 8*T.card →
      ∃ b s : ℕ, 0<s ∧ ∀ i<l, b+s*i ∈ T

/- A product of distinct primes sharing a pair divides its nonzero
difference. With primes above 2^h each costs more than h bits. -/
theorem prime_shared {h M : ℕ} (hh : 0<h) (A U : Finset ℕ) (m B : ℕ)
    (data : ∀ a ∈ A, a.Prime ∧ 2^h < a)
    (sub : U ⊆ Ioc m (m+B)) (width : B ≤ 2^(h*M)) :
    ∀ x ∈ U, ∀ w ∈ U, x ≠ w → (A.filter fun p => x%p = w%p).card ≤ M := by
  intro x hx y hy diff
  wlog lt : x < y generalizing x y
  · rw [show (A.filter fun p => x%p=y%p) = (A.filter fun p => y%p=x%p) from
      Finset.filter_congr (fun _ _ => eq_comm)]
    exact this y hy x hx diff.symm (by omega)
  let F := A.filter fun p => x%p=y%p
  have good : F ⊆ (y-x).primeFactors := by
    intro p hp
    obtain ⟨pa,e⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(data p pa).1,(Nat.modEq_iff_dvd' lt.le).mp e,by omega⟩
  have dv : (∏ p ∈ F, p) ∣ y-x :=
    (Finset.prod_dvd_prod_of_subset _ _ _ good).trans (Nat.prod_primeFactors_dvd _)
  have bound : 2^(h*F.card) ≤ 2^(h*M) := by
    have := mem_Ioc.mp (sub hx)
    have := mem_Ioc.mp (sub hy)
    calc
      _ = ∏ _p ∈ F, 2^h := by rw [pow_mul,prod_const]
      _ ≤ ∏ p ∈ F, p := by
        apply Finset.prod_le_prod' (fun p hp => (data p (mem_filter.mp hp).1).2.le)
      _ ≤ y-x := Nat.le_of_dvd (by omega) dv
      _ ≤ _ := by omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  exact Nat.le_of_mul_le_mul_left this hh

/- Quantitative extension of the earlier size cutoff. The original
cubic expansion is used with the exact linear prime-sharing constant. -/
theorem prime_medium {j h m : ℕ} (hh : 5 ≤ h)
    (A U : Finset ℕ)
    (cut : 128*(96*j+68)*(96*j+69)*A.card ≤ 2^(186*h))
    (data : ∀ a ∈ A, a.Prime ∧ 2^h < a ∧ a ≤ 2^(96*j*h))
    (sub : U ⊆ Ioc m (m+16*2^(64*h)*2^(96*j*h)))
    (supply : ∀ a ∈ A, 8*2^(64*h) ≤ (U.filter fun x => x ≤ m+16*2^(64*h)*a ∧ a ∣ x).card) :
    2*2^(2*h)*A.card ≤ U.card := by
  let K := 2^(64*h)
  let N := 2^(96*j*h)
  let S := fun a => U.filter fun x => x ≤ m+16*K*a ∧ a ∣ x
  have width : 16*K*N ≤ 2^(h*(96*j+68)) := by
    change 2^4 * 2^(64*h) * 2^(96*j*h) ≤ _
    rw [← pow_add,← pow_add,Nat.mul_comm h (96*j+68),add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have large : 16 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0<2) (show 4 ≤ h by omega)
  have rule (a : ℕ) (ha : a ∈ A) : 0 < a ∧ ∀ t ∈ Icc 1 16, a.Coprime t := by
    obtain ⟨pr,gt,_⟩ := data a ha
    refine ⟨pr.pos,fun t ht => pr.coprime_iff_not_dvd.mpr (fun dv => ?_)⟩
    obtain ⟨p,l⟩ := mem_Icc.mp ht
    have := Nat.le_of_dvd p dv
    omega
  have shared := prime_shared (M:=96*j+68) (by omega : 0<h) A U m (16*K*N)
    (fun p hp => ⟨(data _ hp).1,(data _ hp).2.1⟩) sub width
  have room : (2*2^(2*h))^3*16^2*(96*j+68)*(96*j+68+1)*A.card ≤ 16*K^3 := by
    have power : (2^(6*h)) * 2^(186*h) = K^3 := by
      unfold K
      rw [← pow_mul,← pow_add]
      congr 1;omega
    have exact_bound := Nat.mul_le_mul_left (16*2^(6*h)) cut
    rw [mul_assoc 16 _ (2^(186*h)), power] at exact_bound
    calc
      _ = 16*2^(6*h)*(128*(96*j+68)*(96*j+69)*A.card) := by
        rw [mul_pow,← pow_mul,show 2*h*3=6*h by omega]
        ring
      _ ≤ _ := exact_bound
  apply OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R2.Rough.expansion A id U S K 16 (96*j+68) (16*K) m (2*2^(2*h)) (by positivity)
    (by unfold K;positivity) le_rfl rule shared _ (fun _ _ => filter_subset _ _) supply room
  intro a _ x hx
  obtain ⟨mem,le,d⟩ := mem_filter.mp hx
  exact ⟨(mem_Ioc.mp (sub mem)).1,le,d⟩

/- The multiples in a window of width 2LP, for p ≥ P, have distinct
indices in a single interval of at most 2L consecutive integers. -/
theorem coordinate_set {p L P m : ℕ} (p0 : 0<p) (low : P ≤ p) (V : Finset ℕ)
    (win : V ⊆ Ioc m (m+2*L*P)) :
    ∃ T : Finset ℕ, T ⊆ range (2*L) ∧ T.card = (V.filter fun x => p ∣ x).card ∧
        ∀ i ∈ T, (m/p+1+i)*p ∈ V := by
  let W := V.filter fun x => p ∣ x
  let f (x : ℕ) := x/p-(m/p+1)
  have recov (x : ℕ) (hx : x ∈ W) : (m/p+1+f x)*p=x := by
    obtain ⟨mem,dv⟩ := mem_filter.mp hx
    have e := Nat.div_mul_cancel dv
    have ge : m/p<x/p := (Nat.div_lt_iff_lt_mul p0).mpr (by rw [e];exact (mem_Ioc.mp (win mem)).1)
    rw [show m/p+1+f x=x/p by unfold f;omega]
    exact e
  refine ⟨W.image f,?_,card_image_of_injOn ?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have top := (mem_Ioc.mp (win (mem_filter.mp hx).1)).2
    have up : x/p ≤ (m+2*L*p)/p := Nat.div_le_div_right (top.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ low) m))
    rw [Nat.add_mul_div_right _ _ p0] at up
    have nz : L ≠ 0 := by
      intro hl
      have hn := (mem_Ioc.mp (win (mem_filter.mp hx).1)).1
      simp [hl] at top;omega
    exact mem_range.mpr (by unfold f;omega)
  · intro x hx y hy eq
    exact (recov x hx).symm.trans ((congrArg (fun z => (m/p+1+z)*p) eq).trans (recov y hy))
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [recov x hx]
    exact (mem_filter.mp hx).1

/- A common difference s in the indices gives an ordinary progression
of step p after the whole window is projected by integer division by s. -/
theorem window_progression {p L P m l : ℕ} (p0 : 0<p) (low : P ≤ p) (V : Finset ℕ)
    (win : V ⊆ Ioc m (m+2*L*P)) (length : 1<l)
    (density : ∀ T : Finset ℕ, T ⊆ range (2*L) → 2*L ≤ 8*T.card →
        ∃ b s : ℕ, 0<s ∧ ∀ i<l, b+s*i ∈ T)
    (many : L ≤ 4*(V.filter fun x => p ∣ x).card) :
    ∃ s ∈ range (2*L), ∃ x : ℕ, ∀ i<l, x+p*i ∈ V.image (fun z => z/s) := by
  obtain ⟨T,ts,tc,allT⟩ := coordinate_set p0 low V win
  obtain ⟨b,s,sp,chain⟩ := density T ts (by omega)
  have cap := mem_range.mp (ts (chain 1 length))
  rw [mul_one] at cap
  refine ⟨s,mem_range.mpr (by omega),(m/p+1+b)*p/s,fun i hi => ?_⟩
  refine mem_image.mpr ⟨_,allT _ (chain i hi),?_⟩
  rw [show (m/p+1+(b+s*i))*p=(m/p+1+b)*p+p*i*s by ring,Nat.add_mul_div_right _ _ sp]

/- A fixed-length prime-direction Kakeya bound with loss 1/(2j)
costs a factor 2^(49h) for sets of at most 2^(96jh) directions. -/
theorem projection_cost {j h l C : ℕ} (hj : 4 ≤ j) (constant : C ≤ 2^h)
    (bound : ∀ D X : Finset ℕ, (∀ p ∈ D, p.Prime) →
      (∀ p ∈ D, ∃ x : ℕ, ∀ i<l, x+p*i ∈ X) → D.card^(2*j-1) ≤ C*X.card^(2*j))
    (D X : Finset ℕ) (cap : D.card ≤ 2^(96*j*h)) (pr : ∀ p ∈ D, p.Prime)
    (lines : ∀ p ∈ D, ∃ x : ℕ, ∀ i<l, x+p*i ∈ X) :
    D.card ≤ 2^(49*h)*X.card := by
  have cmp : D.card^(2*j) ≤ (2^(49*h)*X.card)^(2*j) := by
    calc
      _ = D.card*D.card^(2*j-1) := by
        rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ 2^(96*j*h)*(C*X.card^(2*j)) := Nat.mul_le_mul cap (bound D X pr lines)
      _ ≤ _ := by
        rw [← mul_assoc,mul_pow,← pow_mul]
        apply Nat.mul_le_mul_right
        refine (Nat.mul_le_mul_left _ constant).trans ?_
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        nlinarith only [Nat.mul_le_mul_right h hj,Nat.zero_le h]
  exact le_of_not_gt (fun lt => (not_lt_of_ge cmp) (Nat.pow_lt_pow_left lt (by omega)))

/- At most 2L possible index strides have to be considered. Floors in
the image of V are allowed to identify points. This can only improve
the cardinality bound. -/
theorem good_count {L P m l F : ℕ} (A V : Finset ℕ)
    (pr : ∀ p ∈ A, p.Prime ∧ P ≤ p)
    (win : V ⊆ Ioc m (m+2*L*P)) (length : 1<l)
    (density : ∀ T : Finset ℕ, T ⊆ range (2*L) → 2*L ≤ 8*T.card →
        ∃ b s : ℕ, 0<s ∧ ∀ i<l, b+s*i ∈ T)
    (cost : ∀ D X : Finset ℕ, D ⊆ A → (∀ p ∈ D, ∃ x : ℕ, ∀ i<l, x+p*i ∈ X) →
      D.card ≤ F*X.card) :
    (A.filter fun p => L ≤ 4*(V.filter fun x => p ∣ x).card).card ≤ 2*L*(F*V.card) := by
  classical
  let X (s : ℕ) := V.image fun z => z/s
  let D (s : ℕ) := A.filter fun p => ∃ x : ℕ, ∀ i<l, x+p*i ∈ X s
  have each (s : ℕ) : (D s).card ≤ F*V.card := by
    exact (cost (D s) (X s) (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)).trans
      (Nat.mul_le_mul_left F card_image_le)
  have incl : (A.filter fun p => L ≤ 4*(V.filter fun x => p ∣ x).card) ⊆
      (range (2*L)).biUnion D := by
    intro p hp
    obtain ⟨mem,many⟩ := mem_filter.mp hp
    obtain ⟨p1,p2⟩ := pr p mem
    obtain ⟨s,s1,c⟩ := window_progression p1.pos p2 V win length density many
    exact mem_biUnion.mpr ⟨s,s1,mem_filter.mpr ⟨mem,c⟩⟩
  refine (card_le_card incl).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,card_range,smul_eq_mul] using
    (Finset.sum_le_sum (s:=range (2*L)) (fun s _ => each s))

theorem local_total {L P m l F : ℕ} (A V : Finset ℕ)
    (pr : ∀ p ∈ A, p.Prime ∧ P ≤ p)
    (win : V ⊆ Ioc m (m+2*L*P)) (length : 1<l)
    (density : ∀ T : Finset ℕ, T ⊆ range (2*L) → 2*L ≤ 8*T.card →
        ∃ b s : ℕ, 0<s ∧ ∀ i<l, b+s*i ∈ T)
    (cost : ∀ D X : Finset ℕ, D ⊆ A → (∀ p ∈ D, ∃ x : ℕ, ∀ i<l, x+p*i ∈ X) →
      D.card ≤ F*X.card) :
    ∑ p ∈ A, 4*(V.filter fun x => p ∣ x).card ≤ L*A.card + 16*L^2*F*V.card := by
  let n (p : ℕ) := (V.filter fun x => p ∣ x).card
  have pre (p : ℕ) (hp : p ∈ A) : 4*n p ≤ L + if L ≤ 4*n p then 8*L else 0 := by
    have cap : n p ≤ 2*L := by
      obtain ⟨T,ts,tc,_⟩ := coordinate_set (pr p hp).1.pos (pr p hp).2 V win
      unfold n
      rw [← tc]
      simpa using card_le_card ts
    split <;> omega
  have v := sum_le_sum pre
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at v
  refine v.trans ?_
  rw [Nat.mul_comm L A.card]
  apply Nat.add_le_add_left
  calc
    _ ≤ 2*L*(F*V.card)*(8*L) :=
      Nat.mul_le_mul_right _ (good_count A V pr win length density cost)
    _ = _ := by ring

/- A dyadic group of primes. Trim each set of available multiples to
the same ambient interval, then use a disjoint partition of the latter.
There is no loss from choosing a preferred window for each prime. -/
set_option maxHeartbeats 1800000 in
theorem slice_bound {L M P m l F : ℕ} (hL : 0<L) (hP : 0<P) (A U : Finset ℕ)
    (pr : ∀ p ∈ A, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (supply : ∀ p ∈ A, 8*(L*M) ≤ (U.filter fun x => m < x ∧ x ≤ m+16*(L*M)*p ∧ p ∣ x).card)
    (length : 1<l)
    (density : ∀ T : Finset ℕ, T ⊆ range (2*L) → 2*L ≤ 8*T.card →
        ∃ b s : ℕ, 0<s ∧ ∀ i<l, b+s*i ∈ T)
    (cost : ∀ D X : Finset ℕ, D ⊆ A → (∀ p ∈ D, ∃ x : ℕ, ∀ i<l, x+p*i ∈ X) →
      D.card ≤ F*X.card) :
    M*A.card ≤ L*F*U.card := by
  let W := 2*L*P
  let J := 16*M
  let V := U.filter fun x => m < x ∧ x ≤ m+J*W
  let idx (x : ℕ) := (x-(m+1))/W
  let cell (t : ℕ) := V.filter fun x => idx x = t
  have pos : 0<W := by unfold W;positivity
  have maps : Set.MapsTo idx (↑V) (↑(range J)) := by
    intro x hx
    obtain ⟨_,gt,le⟩ := mem_filter.mp hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (by omega))
  have win (t : ℕ) : cell t ⊆ Ioc (m+t*W) (m+t*W+2*L*P) := by
    intro x hx
    obtain ⟨mem,e⟩ := mem_filter.mp hx
    have := (mem_filter.mp mem).2.1
    have low : t*W ≤ x-(m+1) := (Nat.le_div_iff_mul_le pos).mp e.ge
    have high : x-(m+1) < (t+1)*W :=
      (Nat.div_lt_iff_lt_mul pos).mp (show idx x < t+1 by omega)
    rw [add_mul,one_mul] at high
    change x ∈ Ioc (m+t*W) (m+t*W+W)
    exact mem_Ioc.mpr (by omega)
  have size : ∑ t ∈ range J, (cell t).card = V.card :=
    (card_eq_sum_card_fiberwise maps).symm
  have all (p : ℕ) (hp : p ∈ A) :
      8*(L*M) ≤ ∑ t ∈ range J, ((cell t).filter fun x => p ∣ x).card := by
    let B := V.filter fun x => p ∣ x
    have covers : Set.MapsTo idx (↑B) (↑(range J)) :=
      fun x hx => maps ((mem_filter.mp hx).1)
    have bound : 16*(L*M)*p ≤ J*W := by
      calc
        _ ≤ 16*(L*M)*(2*P) := Nat.mul_le_mul_left _ (pr p hp).2.2.le
        _ = _ := by unfold J W;ring
    have enough : 8*(L*M) ≤ B.card := by
      refine (supply p hp).trans (card_le_card ?_)
      intro x hx
      obtain ⟨mem,gt,le,dv⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,gt,by omega⟩,dv⟩
    refine enough.trans_eq ?_
    rw [card_eq_sum_card_fiberwise covers]
    apply sum_congr rfl
    intro t _
    congr 1
    ext x
    simp only [B,cell,mem_filter,and_comm,and_left_comm]
  have estimate : 32*L*M*A.card ≤ 16*M*(L*A.card)+16*L^2*F*U.card := by
    calc
      _ = ∑ _p ∈ A, 4*(8*(L*M)) := by simp;ring
      _ ≤ ∑ p ∈ A, 4*(∑ t ∈ range J, ((cell t).filter fun x => p ∣ x).card) := by
        exact sum_le_sum (fun p hp => Nat.mul_le_mul_left _ (all p hp))
      _ = ∑ t ∈ range J, ∑ p ∈ A, 4*((cell t).filter fun x => p ∣ x).card := by
        simp_rw [Finset.mul_sum]
        rw [sum_comm]
      _ ≤ ∑ t ∈ range J, (L*A.card + 16*L^2*F*(cell t).card) := by
        exact sum_le_sum fun t _ => local_total A (cell t)
          (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) (win t) length density cost
      _ = J*(L*A.card)+16*L^2*F*V.card := by
        rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← Finset.mul_sum,size]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))) _
  have both : 16*L*(M*A.card) ≤ 16*L*(L*F*U.card) := by
    rw [show 32*L*M*A.card = 16*M*(L*A.card) + 16*L*(M*A.card) by ring] at estimate
    rw [show 16*L*(L*F*U.card) = 16*L^2*F*U.card by ring]
    exact Nat.le_of_add_le_add_left estimate
  exact Nat.le_of_mul_le_mul_left both (by positivity)

/- The number of dyadic groups and the constants in the fixed-scale
estimate are absorbed by the available gap in the exponents. -/
theorem budget {h j d : ℕ} (big : 96*j+d+8 ≤ h) :
    (2*2^(2*h))*(96*j*h+1)*2^d*2^(49*h) ≤ 2^(64*h-d) := by
  have hb : 96*j*h+1 ≤ 2^(2*h) := by
    have low : h+1 ≤ 2^h := Nat.lt_two_pow_self
    calc
      _ ≤ (h+1)^2 := by nlinarith only [Nat.mul_le_mul_right h (show 96*j ≤ h by omega),Nat.zero_le h]
      _ ≤ (2^h)^2 := Nat.pow_le_pow_left low _
      _ = _ := by rw [← pow_mul,mul_comm h]
  calc
    _ ≤ (2^1*2^(2*h))*2^(2*h)*2^d*2^(49*h) := by
      rw [pow_one]
      gcongr
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 1300000 in
theorem large_directions {j h d m C l : ℕ}
    (hj : 4 ≤ j) (big : 96*j+d+C+8 ≤ h) (length : 1<l)
    (bound : ∀ D X : Finset ℕ, (∀ p ∈ D, p.Prime) →
      (∀ p ∈ D, ∃ x : ℕ, ∀ i<l, x+p*i ∈ X) → D.card^(2*j-1) ≤ C*X.card^(2*j))
    (density : ∀ T : Finset ℕ, T ⊆ range (2*2^d) → 2*2^d ≤ 8*T.card →
        ∃ b s : ℕ, 0<s ∧ ∀ i<l, b+s*i ∈ T)
    (A U : Finset ℕ)
    (data : ∀ a ∈ A, a.Prime ∧ 2^h < a ∧ a ≤ 2^(96*j*h))
    (sub : U ⊆ Ioc m (m+16*2^(64*h)*2^(96*j*h)))
    (supply : ∀ a ∈ A, 8*2^(64*h) ≤ (U.filter fun x => x ≤ m+16*2^(64*h)*a ∧ a ∣ x).card) :
    2*2^(2*h)*A.card ≤ U.card := by
  let L := 2^d
  let M := 2^(64*h-d)
  let F := 2^(49*h)
  let r := 96*j*h
  let bin (i : ℕ) := A.filter fun p => Nat.log 2 p = i
  have eq : L*M=2^(64*h) := by
    unfold L M
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have rad : A ⊆ Icc 1 (2^r) := fun p hp =>
    mem_Icc.mpr ⟨(data p hp).1.pos,(data p hp).2.2⟩
  have top : A.card ≤ 2^r := by simpa [Nat.card_Icc] using card_le_card rad
  have tot : A.card = ∑ i ∈ range (r+1), (bin i).card := by
    have maps : Set.MapsTo (Nat.log 2) (↑A) (↑(range (r+1))) := by
      intro p hp
      have u := (mem_Icc.mp (rad hp)).2
      have z : p < 2^(r+1) := by rw [pow_succ];have := Nat.two_pow_pos r;omega
      exact mem_range.mpr (Nat.log_lt_of_lt_pow (data p hp).1.ne_zero z)
    exact card_eq_sum_card_fiberwise maps
  have each (i : ℕ) : M*(bin i).card ≤ L*F*U.card := by
    have ins : bin i ⊆ A := filter_subset _ _
    have pr (p : ℕ) (hp : p ∈ bin i) : p.Prime ∧ 2^i ≤ p ∧ p < 2*2^i := by
      obtain ⟨mem,key⟩ := mem_filter.mp hp
      have pp := (data p mem).1
      rw [← key,← pow_succ']
      exact ⟨pp,Nat.pow_log_le_self _ pp.ne_zero,Nat.lt_pow_succ_log_self (by decide) _⟩
    have amount (p : ℕ) (hp : p ∈ bin i) :
        8*(L*M) ≤ (U.filter fun x => m < x ∧ x ≤ m+16*(L*M)*p ∧ p ∣ x).card := by
      rw [eq]
      refine (supply p (ins hp)).trans (card_le_card ?_)
      intro x hx
      obtain ⟨mem,le,dv⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem,(mem_Ioc.mp (sub mem)).1,le,dv⟩
    apply slice_bound (by unfold L;positivity) (by positivity) (bin i) U pr amount length density
    intro D X incl prog
    have cm : C ≤ 2^h := le_trans (show C ≤ h by omega) (Nat.lt_two_pow_self.le)
    exact projection_cost hj cm bound D X ((card_le_card (incl.trans ins)).trans top)
      (fun p hp => (pr p (incl hp)).1) prog
  have slices : M*A.card ≤ (r+1)*L*F*U.card := by
    rw [tot,Finset.mul_sum]
    refine (sum_le_sum (s:=range (r+1)) (fun i _ => each i)).trans ?_
    rw [sum_const,card_range,smul_eq_mul]
    exact le_of_eq (by ring)
  have pay : (2*2^(2*h))*(r+1)*L*F ≤ M := budget (by omega : 96*j+d+8 ≤ h)
  apply Nat.le_of_mul_le_mul_left _ (by unfold M;positivity : 0<M)
  calc
    _ = (2*2^(2*h))*(M*A.card) := by ring
    _ ≤ (2*2^(2*h))*((r+1)*L*F*U.card) := Nat.mul_le_mul_left _ slices
    _ = ((2*2^(2*h))*(r+1)*L*F)*U.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ pay

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R2.H1 := by
  intro projection density j hj
  obtain ⟨l,C,length,_,fixed⟩ := projection j hj
  obtain ⟨d,pattern⟩ := density l length
  refine ⟨96*j+d+C+8,?_⟩
  intro h big N K R m A U _ data sub supply
  by_cases cut : 128*(96*j+68)*(96*j+69)*A.card ≤ 2^(186*h)
  · exact prime_medium (by omega) A U cut data sub supply
  exact large_directions hj big length fixed pattern A U data sub supply

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R2_H1_R1
