import OMAReductions.R_erdos_404_R1_H1_R1

-- Reduction erdos-404.R1.H1.R1.H1.R1 of step erdos-404.R1.H1.R1.H1
-- Credit: @Falcury

/-! # Factorial windows at jumps of the 53-adic valuation

The first 27 offsets already cover mod 53^4. Thus all jumps through four digits
can be handled unconditionally. As a finite application one can prescribe all
44 initial coefficients and extend to divisibility by 53^8042216 (fixed_start).

For larger d take L = 53*d. Write E = 53^d*q and b = v_53((L-1)!). Only
u = q mod 53^b matters. It suffices to find more than half the residues
modulo 53^(d+b) using each parity of offsets separately. This eliminates the
unbounded endpoint for each fixed d and asks for cardinality bounds only.
-/

namespace OMA.R_erdos_404_R1_H1_R1_H1_R1

open Finset

/-- Bit position r records reachability of r modulo M. A cyclic shift
adds one weight and a bitwise union allows skipping it. -/
theorem wheel {M : ℕ} (w : ℕ → ℕ) (bound : ∀ i, w i < M)
    (k : ℕ) :
    let b := Nat.rec (motive := fun _ => ℕ) 1 (fun i a =>
      (a ||| (a <<< w i) ||| (a >>> (M - w i))) &&& (2^M - 1)) k
    ∀ r : ℕ, b.testBit r = true →
      ∃ S : Finset ℕ, S ⊆ range k ∧ (∑ i ∈ S, (w i : ZMod M)) = (r : ZMod M) := by
  induction k with
  | zero =>
    intro b r hr
    change Nat.testBit 1 r = true at hr
    rw [show (1 : ℕ) = 2^1-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hr
    have hr : r = 0 := by omega
    exact ⟨∅,empty_subset _,by simp [hr]⟩
  | succ k ih =>
    let a := Nat.rec (motive := fun _ => ℕ) 1 (fun i a =>
      (a ||| (a <<< w i) ||| (a >>> (M - w i))) &&& (2^M - 1)) k
    intro b r hr
    change Nat.testBit ((a ||| (a <<< w k) ||| (a >>> (M-w k))) &&& (2^M-1)) r = true at hr
    simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hr
    have take (s : ℕ) (hs : a.testBit s = true) (e : (w k : ZMod M) + s = r) :
        ∃ S : Finset ℕ, S ⊆ range (k+1) ∧ (∑ i ∈ S, (w i : ZMod M)) = (r : ZMod M) := by
      obtain ⟨S,hS,sum⟩ := ih s hs
      have nk : k ∉ S := fun h => (Nat.lt_irrefl k) (mem_range.mp (hS h))
      exact ⟨insert k S,by rw [range_add_one]; exact insert_subset_insert _ hS,
        by rw [sum_insert nk,sum,e]⟩
    rcases hr.1 with (skip|⟨ge,t⟩)|t
    · obtain ⟨S,hS,e⟩ := ih r skip
      exact ⟨S,hS.trans (range_mono (Nat.le_succ k)),e⟩
    · exact take _ t (by rw [← Nat.cast_add,Nat.add_sub_of_le ge])
    · apply take _ t
      rw [← Nat.cast_add,← add_assoc,Nat.add_sub_of_le (bound k).le,Nat.cast_add,
        ZMod.natCast_self,zero_add]

private theorem all_bits :
    let M := 53^4
    let w := fun i : ℕ => Nat.ascFactorial (M-52) i % M
    Nat.rec (motive := fun _ => ℕ) 1 (fun i b =>
      (b ||| (b <<< w i) ||| (b >>> (M - w i))) &&& (2^M - 1)) 27 = 2^M - 1 := by
  decide +kernel

theorem complete53 (y : ZMod (53^4)) :
    ∃ S : Finset ℕ, S ⊆ range 53 ∧
      (∑ i ∈ S, (Nat.ascFactorial (53^4-52) i : ZMod (53^4))) = y := by
  let M : ℕ := 53^4
  let w := fun i : ℕ => Nat.ascFactorial (M-52) i % M
  have h := wheel (M:=M) w (fun i => Nat.mod_lt _ (by decide : 0 < 53^4)) 27
  obtain ⟨S,hs,e⟩ := h y.val (by
    rw [all_bits, Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ZMod.val_lt y)
  refine ⟨S,hs.trans (range_mono (by decide : 27 ≤ 53)),?_⟩
  rw [ZMod.natCast_zmod_val] at e
  exact (sum_congr rfl fun i _ =>
    (ZMod.natCast_eq_natCast_iff _ _ M).mpr (Nat.mod_modEq _ M).symm).trans e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/reductions/Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H2.R2.lean#L60-L81 (via LTS Wiki)
private lemma padicValNat_sub_eq_of_pow_dvd {p n i a : ℕ} (hp : p.Prime)
    (hin : i < n) (ha : a = padicValNat p (i + 1)) (hdvd : p ^ (a + 1) ∣ n + 1) :
    padicValNat p (n - i) = a := by
  have : Fact p.Prime := ⟨hp⟩
  have hni_ne : n - i ≠ 0 := by omega
  have hi_ne : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have hpa_i : p ^ a ∣ i + 1 := ha ▸ pow_padicValNat_dvd
  have hpa_n1 : p ^ a ∣ n + 1 := (pow_dvd_pow p (Nat.le_succ a)).trans hdvd
  have hsub_eq : n - i = (n + 1) - (i + 1) := by omega
  have hpa_ni : p ^ a ∣ n - i := hsub_eq ▸ Nat.dvd_sub hpa_n1 hpa_i
  have hge : a ≤ padicValNat p (n - i) := (padicValNat_dvd_iff_le hni_ne).mp hpa_ni
  have hnot : ¬ p ^ (a + 1) ∣ n - i := by
    intro h
    have hi_eq : i + 1 = (n + 1) - (n - i) := by omega
    have hdiv_i : p ^ (a + 1) ∣ i + 1 := hi_eq ▸ Nat.dvd_sub hdvd h
    have hle_i : a + 1 ≤ padicValNat p (i + 1) := (padicValNat_dvd_iff_le hi_ne).mp hdiv_i
    omega
  have hle : padicValNat p (n - i) ≤ a := by
    by_contra hgt
    have hge1 : a + 1 ≤ padicValNat p (n - i) := by omega
    exact hnot ((padicValNat_dvd_iff_le hni_ne).mpr hge1)
  omega

/-- The extra digits needed before a jump depend only on its order and
the length, not on the absolute size of the endpoint. -/
theorem jump {p E L : ℕ} (hp : p.Prime) (le : L ≤ E) (pos : 0 < L)
    (small : L ≤ p ^ padicValNat p E) :
    padicValNat p E.factorial = padicValNat p (E-L).factorial +
      (padicValNat p E + padicValNat p (L-1).factorial) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show E ≠ 0 by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_one]
  induction i with
  | zero =>
    rw [Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    simp [add_comm]
  | succ i ih =>
    have hin : i < n := by omega
    have low : padicValNat p (i+1) < padicValNat p (n+1) := by
      by_contra! h
      have hle := Nat.le_of_dvd (by omega : 0 < i+1)
        ((pow_dvd_pow p h).trans (pow_padicValNat_dvd (p := p) (n := i+1)))
      change (i+1).succ ≤ p ^ padicValNat p (n+1) at small
      omega
    have sub := padicValNat_sub_eq_of_pow_dvd hp hin rfl
      ((pow_dvd_pow p low).trans (pow_padicValNat_dvd (p := p) (n := n+1)))
    have eq : n-i =  (n-(i+1)).succ := by omega
    have step : padicValNat p (n-i).factorial =
        padicValNat p (i+1) + padicValNat p (n-(i+1)).factorial := by
      rw [eq,Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero _)
        (Nat.factorial_ne_zero _),← eq,sub]
    rw [ih (by omega) (by omega) (by omega), step, Nat.factorial_succ i,
        padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    simp only [Nat.succ_eq_add_one] at *
    omega
/-- Transport a modular subset-sum certificate for rising products to
actual factorials. The certificate may use a larger modulus. -/
theorem transfer {p N E L e R M : ℕ} (hp : p.Prime) (endpt : N+L=E)
    (jumpEq : padicValNat p E.factorial = padicValNat p N.factorial + e)
    (div : p^e ∣ M) (start : N+1 ≡ R [MOD p^e])
    (all : ∀ z : ZMod M, ∃ S : Finset ℕ, S ⊆ range L ∧
      (∑ i ∈ S, (R.ascFactorial i : ZMod M)) = z) (y : ℤ) :
    ∃ S : Finset ℕ, S ⊆ Ico N E ∧
      (p : ℤ) ^ padicValNat p E.factorial ∣
        (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ)^padicValNat p N.factorial * y := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let v := padicValNat p N.factorial
  obtain ⟨q,hq⟩ : p^v ∣ N.factorial := pow_padicValNat_dvd
  have cop : q.Coprime p := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    intro bad
    exact pow_succ_padicValNat_not_dvd (p:=p) (Nat.factorial_ne_zero N)
      (by rw [pow_succ]; change p^v*p ∣ _; rw [hq]; exact Nat.mul_dvd_mul_left _ bad)
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime q (p^e)).mpr (cop.pow_right e)
  let t : ZMod (p^e) := ↑(u⁻¹) * (y : ZMod (p^e))
  have sol : (q : ZMod (p^e)) * t = y := by
    unfold t
    rw [← hu,← mul_assoc,Units.mul_inv,one_mul]
  obtain ⟨S,hS,sum⟩ := all (t.val : ZMod M)
  have he : (∑ i ∈ S, (N+1 : ℕ).ascFactorial i) ≡ t.val [MOD p^e] := by
    apply Nat.ModEq.trans _ (Nat.ModEq.of_dvd div
      ((ZMod.natCast_eq_natCast_iff (∑ i ∈ S, R.ascFactorial i) t.val M).mp
        (by rw [Nat.cast_sum]; exact sum)))
    apply Nat.ModEq.sum
    intro i _
    rw [Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_prod_range]
    exact Nat.ModEq.prod fun j _ => start.add_right j
  have hd : (p : ℤ)^e ∣ (q : ℤ) * (∑ i ∈ S, ((N+1 : ℕ).ascFactorial i : ℤ)) - y := by
    rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
    rw [ZMod.natCast_zmod_val,Nat.cast_sum] at eq
    push_cast
    rw [eq,sol]
  refine ⟨S.image (fun i => N+i),?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp (hS hi)
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  rw [sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h),jumpEq,pow_add]
  have rewrite_sum : ∀ i : ℕ, ((N+i).factorial : ℤ) =
      (p : ℤ)^v * q * ((N+1 : ℕ).ascFactorial i : ℤ) := by
    intro i
    rw [← Nat.factorial_mul_ascFactorial, hq]
    push_cast
    rfl
  simp_rw [rewrite_sum]
  rw [← mul_sum,mul_assoc,← mul_sub]
  exact mul_dvd_mul_left _ hd

/-- A single level always suffices at jumps of one to four digits. -/
theorem level53 {E : ℕ} (hm : 53 ≤ E) (hd : 53 ∣ E) (lo : padicValNat 53 E ≤ 4) (y : ℤ) :
    ∃ S : Finset ℕ, S ⊆ Ico (E-53) E ∧
      (53:ℤ)^padicValNat 53 E.factorial ∣
        (∑ i∈S,(i.factorial:ℤ)) - (53:ℤ)^padicValNat 53 (E-53).factorial*y := by
  let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
  let d := padicValNat 53 E
  have one : 1 ≤ d := (padicValNat_dvd_iff_le (by omega : E≠0)).mp (by simpa using hd)
  have small : 53 ≤ 53^d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 53) one
  have val := jump (show Nat.Prime 53 by decide) hm (by decide) small
  have z : padicValNat 53 (53-1).factorial = 0 :=
    padicValNat.eq_zero_of_not_dvd (by decide +kernel)
  rw [z,add_zero] at val
  have div : 53^d ∣ 53^4 := pow_dvd_pow _ lo
  have h : E ≡ 53^4 [MOD 53^d] := by
    change E % _ = (53^4) % _
    rw [Nat.mod_eq_zero_of_dvd (show 53^d ∣ E from pow_padicValNat_dvd),
      Nat.mod_eq_zero_of_dvd div]
  have start : E-53+1 ≡ 53^4-52 [MOD 53^d] := by
    rw [show E-53+1=E-52 by omega]
    exact h.sub (by omega) (by decide) (Nat.ModEq.refl 52)
  exact transfer (by decide : Nat.Prime 53) (Nat.sub_add_cancel hm) val div start complete53 y

/-- The last eight factorials before 53 already cover every residue. -/
theorem first53 (y : ℤ) :
    ∃ S : Finset ℕ, S ⊆ Ico 45 53 ∧ (53:ℤ)^padicValNat 53 (53:ℕ).factorial ∣
      (∑ i∈S,(i.factorial:ℤ)) - y := by
  let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
  have v : padicValNat 53 (53:ℕ).factorial = padicValNat 53 (45:ℕ).factorial + 1 := by
    decide +kernel
  have all : ∀ z : ZMod 53, ∃ S : Finset ℕ, S ⊆ range 8 ∧
      (∑ i ∈ S, (Nat.ascFactorial 46 i : ZMod 53)) = z := by
    intro z
    let w := fun i : ℕ => Nat.ascFactorial 46 i % 53
    have h := wheel (M:=53) w (fun i => Nat.mod_lt _ (by decide : 0 < 53)) 8
    have b : Nat.rec (motive := fun _ => ℕ) 1 (fun i a =>
        (a ||| (a <<< w i) ||| (a >>> (53-w i))) &&& (2^53-1)) 8 = 2^53-1 := by
      decide +kernel
    obtain ⟨S,hs,e⟩ := h z.val (by
      rw [b,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact ZMod.val_lt z)
    refine ⟨S,hs,?_⟩
    rw [ZMod.natCast_zmod_val] at e
    exact (sum_congr rfl fun i _ =>
      (ZMod.natCast_eq_natCast_iff _ _ 53).mpr (Nat.mod_modEq _ 53).symm).trans e
  have h := transfer (by decide : Nat.Prime 53) (by decide : 45+8=53) v
    (by decide : 53^1 ∣ 53) (Nat.ModEq.refl 46) all y
  rw [show padicValNat 53 (45:ℕ).factorial = 0 by decide +kernel,pow_zero,one_mul] at h
  exact h

theorem prefix_sum (j : ℕ) (hj : 1 ≤ j) (up : j < 53^4) (y : ℤ) :
    ∃ A : Finset ℕ, A ⊆ Ico 45 (53*j) ∧
      (53:ℤ)^padicValNat 53 (53*j).factorial ∣ (∑ i ∈ A,(i.factorial:ℤ)) - y := by
  let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
  induction j,hj using Nat.le_induction with
  | base => exact first53 y
  | succ j hj ih =>
    obtain ⟨A,hA,q,hq⟩ := ih (by omega)
    have lo : padicValNat 53 (53*(j+1)) ≤ 4 := by
      by_contra! h
      have := Nat.le_of_dvd (by omega : 0 < 53*(j+1))
        ((pow_dvd_pow 53 h).trans (pow_padicValNat_dvd (p:=53) (n:=53*(j+1))))
      omega
    obtain ⟨B,hB,hdiv⟩ := level53 (E:=53*(j+1)) (by omega) (dvd_mul_right _ _) lo (-q)
    rw [show 53*(j+1)-53=53*j by omega] at hB hdiv
    rw [mul_neg,sub_neg_eq_add,← hq,← add_sub_assoc] at hdiv
    refine ⟨A∪B,union_subset (hA.trans (Ico_subset_Ico (by omega) (by omega)))
      (hB.trans (Ico_subset_Ico (by omega) le_rfl)),?_⟩
    have dis : Disjoint A B := disjoint_left.mpr fun _ a b =>
      (mem_Ico.mp (hA a)).2.not_ge (mem_Ico.mp (hB b)).1
    rw [sum_union dis,add_comm (∑ i ∈ A,(i.factorial:ℤ))]
    exact hdiv

/-- Prescribe the entire first 44 coefficients independently. -/
theorem fixed_start (k : ℕ) (hk : k ≤ 8042216) (P : Finset ℕ) (hp : P ⊆ Ico 1 45) :
    ∃ A : Finset ℕ, A ⊆ Ico 1 418195440 ∧ A ∩ Ico 1 45 = P ∧
      (53:ℤ)^k ∣ ∑ i ∈ A,(i.factorial:ℤ) := by
  let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
  have step (a : ℕ) : padicValNat 53 (53*a+52).factorial = padicValNat 53 a.factorial + a := by
    rw [padicValNat_factorial_mul_add a (by decide),padicValNat_factorial_mul]
  have val : padicValNat 53 (53*(53^4-1)).factorial = 8042216 := by
    rw [padicValNat_factorial_mul,show 53^4-1=53*(53^3-1)+52 by decide,step,
      show 53^3-1=53*(53^2-1)+52 by decide,step,show 53^2-1=53*52+52 by decide,step,
      show padicValNat 53 (52:ℕ).factorial = 0 from
        padicValNat.eq_zero_of_not_dvd (by decide +kernel)]
  obtain ⟨A,hA,hs⟩ := prefix_sum (53^4-1) (by decide) (by decide) (-(∑ i ∈ P,(i.factorial:ℤ)))
  have dis : Disjoint A (Ico 1 45) := disjoint_left.mpr fun _ a b =>
    (mem_Ico.mp b).2.not_ge (mem_Ico.mp (hA a)).1
  refine ⟨A∪P,union_subset (hA.trans (Ico_subset_Ico (by decide) (by decide)))
    (hp.trans (Ico_subset_Ico le_rfl (by decide))),?_,?_⟩
  · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp dis,empty_union,inter_eq_left.mpr hp]
  rw [sum_union (dis.mono_right hp)]
  rw [sub_neg_eq_add] at hs
  exact (pow_dvd_pow (53:ℤ) (hk.trans val.ge)).trans hs

/-- A sumset covering criterion using the number of different residues
obtained by two disjoint families of summands. -/
theorem fill {L M : ℕ} [NeZero M] (w : ℕ → ZMod M)
    (many : ∀ r : ℕ, r < 2 →
      M < 2 * ((((range L).filter fun i => i%2 = r).powerset.image
        fun A => ∑ i ∈ A, w i).card)) (z : ZMod M) :
    ∃ S : Finset ℕ, S ⊆ range L ∧ (∑ i ∈ S, w i) = z := by
  let I := fun r : ℕ => (range L).filter fun i => i%2 = r
  let R := fun r => (I r).powerset.image fun A => ∑ i ∈ A,w i
  let B := (R 1).image fun t => z-t
  have bc : B.card = (R 1).card := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have ex : ¬ Disjoint (R 0) B := by
    intro dis
    have le := card_le_univ (R 0 ∪ B)
    rw [card_union_of_disjoint dis,bc,ZMod.card] at le
    have h₀ : M < 2*(R 0).card := many 0 (by decide)
    have h₁ : M < 2*(R 1).card := many 1 (by decide)
    omega
  obtain ⟨x,hx,hb⟩ := not_disjoint_iff.mp ex
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,eq⟩ := mem_image.mp hb
  obtain ⟨C,hc,rfl⟩ := mem_image.mp ht
  have a : A ⊆ I 0 := mem_powerset.mp ha
  have c : C ⊆ I 1 := mem_powerset.mp hc
  have dis : Disjoint A C := disjoint_left.mpr fun _ ga gc =>
    zero_ne_one ((mem_filter.mp (a ga)).2.symm.trans (mem_filter.mp (c gc)).2)
  refine ⟨A ∪ C,union_subset (a.trans (filter_subset _ _)) (c.trans (filter_subset _ _)),?_⟩
  rw [sum_union dis,← eq,sub_add_cancel]

private theorem room (d : ℕ) (h : 5 ≤ d) : 53 + 53*d < 53^d := by
  induction d,h using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

/-- More than half the residues using only even offsets. For each d the
test uses only finitely many unit classes u. -/
def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d →
    let L := 53*d
    let b := padicValNat 53 (L-1).factorial
    let M := 53^(d+b)
    ∀ u : ℕ, u < 53^b → ¬ 53 ∣ u →
      M < 2 * ((((range L).filter fun i => i%2 = 0).powerset.image
        fun A => ∑ i ∈ A, (Nat.ascFactorial (53^d*u-L+1) i : ZMod M)).card)

/-- More than half the residues using only odd offsets. For each d the
test uses only finitely many unit classes u. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d →
    let L := 53*d
    let b := padicValNat 53 (L-1).factorial
    let M := 53^(d+b)
    ∀ u : ℕ, u < 53^b → ¬ 53 ∣ u →
      M < 2 * ((((range L).filter fun i => i%2 = 1).powerset.image
        fun A => ∑ i ∈ A, (Nat.ascFactorial (53^d*u-L+1) i : ZMod M)).card)

theorem main : H1 → H2 → OMA.R_erdos_404_R1_H1_R1.H1 := by
  intro even odd
  let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
  refine ⟨53,by decide,1,53,by decide,by decide,by decide,?_⟩
  intro E hE h2
  let d := padicValNat 53 E
  have two : 2 ≤ d := (padicValNat_dvd_iff_le (by omega : E≠0)).mp h2
  have hd : 53 ∣ E := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h2
  by_cases lo : d ≤ 4
  · have := Nat.le_of_dvd (by omega : 0 < E) h2
    exact ⟨E-53,by omega,by omega,Nat.dvd_sub hd (dvd_refl _),by change E ≤ E-53+1*53*d; omega,
      level53 (by omega) hd lo⟩
  have big : 5 ≤ d := by omega
  let L := 53*d
  let b := padicValNat 53 (L-1).factorial
  have small : 53+L < 53^d := room d big
  have powdiv : 53^d ∣ E := pow_padicValNat_dvd
  have le : 53^d ≤ E := Nat.le_of_dvd (by omega) powdiv
  refine ⟨E-L,by omega,by omega,Nat.dvd_sub hd (dvd_mul_right 53 d),?_,?_⟩
  · change E ≤ E-L+1*53*d
    unfold L
    omega
  obtain ⟨q,hq⟩ := powdiv
  have nd : ¬ 53 ∣ q := by
    intro bad
    exact pow_succ_padicValNat_not_dvd (p:=53) (by omega : E ≠ 0)
      (by change 53^(d+1) ∣ E; rw [pow_succ,hq]; exact Nat.mul_dvd_mul_left _ bad)
  have bone : 1 ≤ b := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp (by
    rw [pow_one]
    exact Nat.dvd_factorial (by decide) (by unfold L; omega))
  let u := q % (53^b)
  have bound : u < 53^b := Nat.mod_lt _ (by positivity)
  have unit : ¬ 53 ∣ u := by
    rw [Nat.dvd_iff_mod_eq_zero] at nd ⊢
    unfold u
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : b ≠ 0))]
  have pos : 0 < u := Nat.pos_of_ne_zero fun eq => unit (eq.symm ▸ dvd_zero _)
  have ll : L ≤ 53^d*u := le_trans (by omega : L ≤ 53^d) (Nat.le_mul_of_pos_right _ pos)
  have h : E ≡ 53^d*u [MOD 53^(d+b)] := by
    rw [hq,pow_add]
    exact (Nat.mod_modEq q (53^b)).symm.mul_left' _
  have start := (h.sub (by omega : L ≤ E) ll (Nat.ModEq.refl L)).add_right 1
  have val := jump (show Nat.Prime 53 by decide) (by omega : L ≤ E)
    (by unfold L; omega) (by change L ≤ 53^d; omega)
  apply transfer (by decide : Nat.Prime 53) (Nat.sub_add_cancel (by omega : L ≤ E))
    val dvd_rfl start
  apply fill
  intro r hr
  interval_cases r
  · exact even d big u bound unit
  · exact odd d big u bound unit

end OMA.R_erdos_404_R1_H1_R1_H1_R1
