import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H2_R1
import Mathlib
/-! An obstruction count for powers of two on either side of an exceptional
exponent. The argument uses the classical 2^k consecutive terms principle
of Crittenden and Vanden Eynden for covering by k progressions, proved
here by eliminating one exponential at a time. -/
namespace ShiftCover
open Finset

theorem consecutive {ι : Type} (S : Finset ι) (z : ι → ℂ) (c : ι → ℂ)
    (unit : ∀ i ∈ S, z i ≠ 0)
    (zero : ∀ t : ℕ, 1 ≤ t → t ≤ S.card → ∑ i ∈ S, c i * z i ^ t = 0) :
    ∑ i ∈ S, c i = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at zero
    have strip (t : ℕ) (l : 1 ≤ t) (u : t ≤ S.card) :
        ∑ i ∈ S, (c i * (z i-z a)) * z i ^ t = 0 := by
      have h := zero t l (by omega)
      have g := zero (t+1) (by omega) (by omega)
      rw [sum_insert ha] at g h
      calc
        _ = (∑ i ∈ S, c i * z i ^ (t+1)) - (∑ i ∈ S, c i * z i ^ t) * z a := by
          rw [sum_mul,← sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          rw [pow_succ];ring
        _ = 0 := by
          rw [pow_succ] at g
          linear_combination g - z a * h
    have gap := ih (fun i => c i * (z i-z a)) (fun i h => unit i (mem_insert_of_mem h)) strip
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at gap
    have top := zero 1 le_rfl (by omega)
    rw [sum_insert ha] at top
    simp only [pow_one] at top
    rw [sum_insert ha]
    apply mul_right_cancel₀ (unit a (mem_insert_self _ _))
    linear_combination top - gap

theorem missing {ι : Type} (S : Finset ι) (a b z : ι → ℂ)
    (unit : ∀ i ∈ S, z i ≠ 0)
    (apart : ∀ i ∈ S, a i ≠ b i)
    (L : ℕ) (hit : ∀ t : ℕ, 1 ≤ t → t ≤ L → ∃ i ∈ S, a i * z i ^ t = b i) :
    L < 2^S.card := by
  classical
  let c (U : Finset ι) := (∏ i ∈ U, a i) * ∏ i ∈ S \ U, -b i
  let w (U : Finset ι) := ∏ i ∈ U, z i
  have expand (t : ℕ) :
      ∏ i ∈ S, (a i * z i ^ t + -b i) = ∑ U ∈ S.powerset, c U * w U ^ t := by
    rw [prod_add]
    apply sum_congr rfl
    intro U _
    dsimp [c,w]
    rw [prod_mul_distrib,prod_pow]
    ring
  by_contra! h
  have cancel : ∑ U ∈ S.powerset, c U = 0 := by
    apply consecutive S.powerset w c
    · exact fun U hU => prod_ne_zero_iff.mpr (fun i hi => unit i (mem_powerset.mp hU hi))
    intro t l u
    rw [card_powerset] at u
    obtain ⟨i,hi,e⟩ := hit t l (u.trans h)
    rw [← expand]
    exact prod_eq_zero hi (by simp [e])
  have no := expand 0
  simp only [pow_zero,mul_one,cancel] at no
  exact (prod_ne_zero_iff.mpr (fun i hi => show a i + -b i ≠ 0 from
    by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (apart i hi))) no

theorem character {q n j : ℕ} (hq : q.Prime) (big : 2<q) (apart : ¬2^j ≡ n [MOD q]) :
    ∃ z b : ℂ, z≠0 ∧ z^j≠b ∧
      (∀ e : ℕ, 2^e ≡ n [MOD q] → z^e=b) ∧ z^(q-1)=1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have two : (2 : ZMod q) ≠ 0 := by
    have h : ¬q ∣ 2 := fun d => (not_le.mpr big) (Nat.le_of_dvd (by decide) d)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h
  let u := Units.mk0 (2:ZMod q) two
  let m := orderOf u
  have pos : m≠0 := (orderOf_pos u).ne'
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have primitive : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m pos
  have nz := primitive.ne_zero pos
  let ξ := Units.mk0 z nz
  have same : orderOf ξ = orderOf u := by
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      apply Units.ext
      simpa only [ξ,Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one] using primitive.pow_eq_one
    · apply (primitive.pow_eq_one_iff_dvd _).mp
      have g := congrArg (fun x : ℂˣ => (x:ℂ)) (pow_orderOf_eq_one ξ)
      simpa only [ξ,Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one] using g
  have tr (a b : ℕ) : 2^a ≡ 2^b [MOD q] ↔ z^a=z^b := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    have m1 : (2:ZMod q)^a=(2:ZMod q)^b ↔ u^a=u^b := by
      rw [← Units.val_inj,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
      rfl
    have m2 : z^a=z^b ↔ ξ^a=ξ^b := by
      rw [← Units.val_inj,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
      rfl
    rw [m1,m2,pow_eq_pow_iff_modEq,pow_eq_pow_iff_modEq,same]
  have period : z^(q-1)=1 := by
    apply (primitive.pow_eq_one_iff_dvd _).mpr
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    simpa only [u,Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one] using
      ZMod.pow_card_sub_one_eq_one two
  by_cases hit : ∃ e : ℕ, 2^e ≡ n [MOD q]
  · obtain ⟨e,he⟩ := hit
    exact ⟨z,z^e,nz,fun h => apart (((tr j e).mpr h).trans he),
      fun a ha => (tr a e).mp (ha.trans he.symm),period⟩
  · exact ⟨z,0,nz,pow_ne_zero j nz,fun a ha => (hit ⟨a,ha⟩).elim,period⟩

theorem left {n j d L : ℕ} (Q : Finset ℕ)
    (assum : ∀ q ∈ Q, q.Prime ∧ 2<q ∧ ¬2^j ≡ n [MOD q])
    (side : d*L ≤ j) (cover : ∀ t : ℕ, 1 ≤ t → t ≤ L →
      ∃ q ∈ Q, 2^(j-d*t) ≡ n [MOD q]) : L < 2^Q.card := by
  classical
  choose! z b nz sep matchZ period using fun q h =>
    character (assum q h).1 (assum q h).2.1 (assum q h).2.2
  refine missing Q (fun q => (z q)^j) b (fun q => ((z q)^d)⁻¹)
    (fun q h => inv_ne_zero (pow_ne_zero _ (nz q h))) sep L ?_
  intro t l u
  obtain ⟨q,hq,e⟩ := cover t l u
  refine ⟨q,hq,?_⟩
  have le : d*t ≤ j := (Nat.mul_le_mul_left d u).trans side
  rw [inv_pow,← pow_mul,← matchZ q hq _ e]
  have add := congrArg (fun r : ℕ => z q ^ r) (Nat.sub_add_cancel le)
  rw [pow_add] at add
  rw [← add,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (nz q hq)),mul_one]

theorem right {n j d L : ℕ} (Q : Finset ℕ)
    (assum : ∀ q ∈ Q, q.Prime ∧ 2<q ∧ ¬2^j ≡ n [MOD q])
    (cover : ∀ t : ℕ, 1 ≤ t → t ≤ L →
      ∃ q ∈ Q, 2^(j+d*t) ≡ n [MOD q]) : L < 2^Q.card := by
  classical
  choose! z b nz sep matchZ period using fun q h =>
    character (assum q h).1 (assum q h).2.1 (assum q h).2.2
  refine missing Q (fun q => (z q)^j) b (fun q => (z q)^d)
    (fun q h => pow_ne_zero _ (nz q h)) sep L ?_
  intro t l u
  obtain ⟨q,hq,e⟩ := cover t l u
  exact ⟨q,hq,by rw [← pow_mul,← pow_add];exact matchZ q hq _ e⟩

theorem excluded {n j d e t q : ℕ} (away : ¬2^j ≡ n [MOD q])
    (hit : 2^e ≡ n [MOD q]) (idx : e=j+d*t ∨ e+d*t=j) : ¬q ∣ 2^d-1 := by
  intro dv
  have g : 2^d ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mpr dv).symm
  have lift (x : ℕ) : 2^(x+d*t) ≡ 2^x [MOD q] := by
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (g.pow t).mul_left (2^x)
  apply away
  rcases idx with a|a
  · rw [a] at hit
    exact (lift _).symm.trans hit
  · rw [← a];exact (lift _).trans hit

theorem obstacle {n p j : ℕ} (od : Odd n) (pp : p.Prime) (eq : n=p^2+2^j)
    (sm : 2^j < p^2) (fail : ¬ ∃ k l : ℕ, Squarefree k ∧ n=k+2^l)
    {e : ℕ} (ep : 0<e) (en : 2^e < n) (ne : e ≠ j) :
    ∃ q : ℕ, q.Prime ∧ 2<q ∧ q≠p ∧ q^2 ∣ n-2^e ∧
      (¬2^j ≡ n [MOD q]) ∧ 2^e ≡ n [MOD q] := by
  have bad : ¬Squarefree (n-2^e) := fun h => fail ⟨_,e,h,by omega⟩
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨q,hq,dv⟩ := bad
  rw [← pow_two] at dv
  have div := (dvd_pow_self q (by decide : 2≠0)).trans dv
  have big : 2<q := by
    have := hq.two_le
    have v := dvd_pow_self 2 ep.ne'
    rw [Nat.odd_iff] at od
    by_contra! h
    rw [show q=2 by omega] at div
    omega
  have qp : q≠p := by
    rintro rfl
    have bound : n < 2*q^2 := by omega
    have a := Nat.eq_of_dvd_of_lt_two_mul (by omega : n-2^e ≠ 0) dv ((Nat.sub_le n _).trans_lt bound)
    exact ne ((Nat.pow_right_inj (by decide : 1<(2:ℕ))).mp (by omega))
  refine ⟨q,hq,big,qp,dv,?_,(Nat.modEq_iff_dvd' en.le).mpr div⟩
  intro hit
  have z := (Nat.modEq_iff_dvd' (show 2^j ≤ n by omega)).mp hit
  rw [eq,Nat.add_sub_cancel] at z
  exact qp ((pp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow z)).resolve_left hq.ne_one)

theorem many (n p j : ℕ) (od : Odd n) (pp : p.Prime) (eq : n=p^2+2^j)
    (sm : 2^j < p^2) (fail : ¬ ∃ k l : ℕ, Squarefree k ∧ n=k+2^l) :
    ∀ D L : ℕ, 0 < D → (D*L < j ∨ 2^(j+D*L) < n) →
      ∃ Q : Finset ℕ, L < 2^Q.card ∧
        ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ q ≠ p ∧ ¬ q ∣ 2^D-1 ∧
          ∃ t e : ℕ, 1 ≤ t ∧ t ≤ L ∧ 0 < e ∧ 2^e < n ∧
            (e=j+D*t ∨ e+D*t=j) ∧ q^2 ∣ n-2^e := by
  classical
  intro D L pos space
  let f (t : ℕ) := if D*L < j then j-D*t else j+D*t
  have properties (t : ℕ) (l : 1≤t) (u : t≤L) :
      0<f t ∧ 2^(f t) < n ∧ f t≠j ∧ (f t=j+D*t ∨ f t+D*t=j) := by
    have mul := Nat.mul_le_mul_left D u
    have mp := Nat.mul_pos pos (show 0<t from l)
    unfold f
    split_ifs with side
    · have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show j-D*t ≤ j by omega)
      omega
    · have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show j+D*t ≤ j+D*L by omega)
      omega
  have get (t : ℕ) (l : 1 ≤ t) (u : t ≤ L) :=
    obstacle od pp eq sm fail (properties t l u).1 (properties t l u).2.1 (properties t l u).2.2.1
  choose! prime hq big ne sq away hit using get
  let Q := (Icc 1 L).image prime
  have chooseQ (q : ℕ) (h : q ∈ Q) : ∃ t, 1 ≤ t ∧ t ≤ L ∧ prime t=q := by
    obtain ⟨t,ht,eqt⟩ := mem_image.mp h
    exact ⟨_,(mem_Icc.mp ht).1,(mem_Icc.mp ht).2,eqt⟩
  have cond (q) (h : q ∈ Q) : q.Prime ∧ 2<q ∧ ¬2^j ≡ n [MOD q] := by
    obtain ⟨t,l,u,rfl⟩ := chooseQ q h
    exact ⟨hq t l u,big t l u,away t l u⟩
  have memQ (t : ℕ) (l : 1≤t) (u : t≤L) : prime t ∈ Q :=
    mem_image_of_mem prime (mem_Icc.mpr ⟨l,u⟩)
  refine ⟨Q,?_,?_⟩
  · by_cases s : D*L < j
    · exact left Q cond s.le (fun t l u => ⟨_,memQ t l u,by simpa only [f,if_pos s] using hit t l u⟩)
    · exact right (d:=D) Q cond (fun t l u => ⟨_,memQ t l u,by simpa only [f,if_neg s] using hit t l u⟩)
  · intro q h
    obtain ⟨t,l,u,rfl⟩ := chooseQ q h
    obtain ⟨ep,en,_,idx⟩ := properties t l u
    exact ⟨hq t l u,big t l u,ne t l u,excluded (away t l u) (hit t l u) idx,
      t,f t,l,u,ep,en,idx,sq t l u⟩

end ShiftCover

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H2_R1.H1 := by
  exact ShiftCover.many

