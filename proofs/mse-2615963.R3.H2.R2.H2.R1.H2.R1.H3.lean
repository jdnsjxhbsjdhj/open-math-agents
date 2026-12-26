import OMAReductions.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H3

open Finset OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1

private def baseProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private def Prefix (s : Finset ℕ) (left : ℕ) : Prop :=
  left.Prime ∧ 5 ≤ left ∧ 3 ≤ s.card ∧
  (∀ p ∈ s, p.Prime ∧ Odd p ∧ p < left) ∧
  (baseProduct s).Coprime (left * (left + 1)) ∧
  (∀ p ∈ s, (baseProduct s * left).Coprime (p - 1) ∨
    (baseProduct s * left).Coprime (p + 1))

private def Local (n p : ℕ) : Prop :=
  Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1 ∨
    Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1)

private theorem split_three {s : Finset ℕ} (card : s.card = 3) (mem5 : 5 ∈ s)
    (hmin : ∀ p ∈ s, 5 ≤ p) :
    ∃ q v : ℕ, 5 < q ∧ q < v ∧ q ∈ s ∧ v ∈ s ∧ baseProduct s = 5*q*v := by
  let e := s.orderEmbOfFin card
  have h0 : e 0 ∈ s := orderEmbOfFin_mem s card 0
  have h1 : e 1 ∈ s := orderEmbOfFin_mem s card 1
  have h2 : e 2 ∈ s := orderEmbOfFin_mem s card 2
  have l01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have l12 : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have h5 : e 0 = 5 := by
    have hr : 5 ∈ Set.range e := by
      rw [show Set.range e = s from range_orderEmbOfFin s card]
      exact mem5
    obtain ⟨i, hi⟩ := hr
    have hm := hmin (e 0) h0
    have ii : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases ii with rfl | rfl | rfl <;> omega
  have hprod := OMA.R_mse_2615963_R3.prod_orderEmbOfFin card
  change (∏ i : Fin 3, e i) = baseProduct s at hprod
  rw [Fin.prod_univ_three,h5] at hprod
  rw [h5] at l01
  exact ⟨e 1,e 2,l01,l12,h1,h2,(by simpa [mul_assoc] using hprod.symm)⟩

private theorem signed_residue {p b cof l r : ℕ} {d : ℤ}
    (pp : p.Prime) (hb : b = p*cof)
    (eqn : d*(l : ℤ)*r-(b : ℤ)*((r : ℤ)-l)=1) (localData : Local (b*l*r) p) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧ (p : ℤ) ∣ e*(cof : ℤ)-d := by
  have hquo : b*l*r/p = cof*l*r := by
    rw [hb, show p*cof*l*r = p*(cof*l*r) by ring, Nat.mul_div_cancel_left _ pp.pos]
  have part : (b : ℤ) = (p : ℤ)*cof := by exact_mod_cast hb
  rw [part] at eqn
  have go (e : ℤ) (he : e=1 ∨ e= -1)
      (hm : Int.ModEq (p : ℤ) ((b*l*r/p : ℕ) : ℤ) e) :
      (p : ℤ) ∣ e*(cof : ℤ)-d := by
    have hx := hm.symm.dvd
    rw [hquo] at hx
    push_cast at hx
    obtain ⟨k,hk⟩ := hx
    refine ⟨e*(d*k-(cof : ℤ)^2*((r : ℤ)-l)),?_⟩
    rcases he with rfl | rfl
    · linear_combination d*hk-(cof : ℤ)*eqn
    · linear_combination -d*hk+(cof : ℤ)*eqn
  rcases localData with hl | hr
  · exact ⟨1,Or.inl rfl,go 1 (Or.inl rfl) hl⟩
  · exact ⟨-1,Or.inr rfl,go (-1) (Or.inr rfl) hr⟩

private theorem coefficient {q v l r : ℕ} {d : ℤ}
    (h5 : 5 < q) (hqv : q < v) (hvl : v < l) (ql : q.Prime) (vl : v.Prime) (hd : 0 < d)
    (hdb : d*l < (5 : ℤ)*q*v)
    (eqn : d*(l : ℤ)*r-(5*(q : ℤ)*v)*((r : ℤ)-l)=1)
    (test5 : Local (5*q*v*l*r) 5) (testQ : Local (5*q*v*l*r) q)
    (testV : Local (5*q*v*l*r) v) :
    d = |(q : ℤ)*v - 5*v - 5*q| ∧ (q-5)*v < 10*q := by
  have h5z : (5 : ℤ) < q := by exact_mod_cast h5
  have hqvz : (q : ℤ) < v := by exact_mod_cast hqv
  have hvlz : (v : ℤ) < l := by exact_mod_cast hvl
  have dv : d < 5*(q : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left hvlz.le hd.le
    have h2 : d*(v : ℤ) < (5*(q : ℤ))*v := by linarith only [h1,hdb]
    exact lt_of_mul_lt_mul_right h2 (by omega)
  have eqn' : d*(l : ℤ)*r-((5*q*v : ℕ) : ℤ)*((r : ℤ)-l)=1 := by
    push_cast
    exact eqn
  obtain ⟨a,ha,da⟩ := signed_residue (p := 5) (cof := q*v)
    (by decide) (by ring) eqn' test5
  obtain ⟨b,hb,db⟩ := signed_residue (p := q) (cof := 5*v)
    ql (by ring) eqn' testQ
  obtain ⟨c,hc,dc⟩ := signed_residue (p := v) (cof := 5*q)
    vl (by ring) eqn' testV
  push_cast at da db dc
  let sum : ℤ := a*q*v+b*5*v+c*5*q
  have da' : (5 : ℤ) ∣ sum-d := by
    obtain ⟨k,hk⟩ := da
    exact ⟨k+b*v+c*q,by dsimp [sum]; linear_combination hk⟩
  have db' : (q : ℤ) ∣ sum-d := by
    obtain ⟨k,hk⟩ := db
    exact ⟨k+a*v+c*5,by dsimp [sum]; linear_combination hk⟩
  have dc' : (v : ℤ) ∣ sum-d := by
    obtain ⟨k,hk⟩ := dc
    exact ⟨k+a*q+b*5,by dsimp [sum]; linear_combination hk⟩
  have c5q : IsCoprime (5 : ℤ) q :=
    (Nat.coprime_primes (by decide : Nat.Prime 5) ql |>.mpr (ne_of_lt h5)).isCoprime
  have c5v : IsCoprime (5 : ℤ) v :=
    (Nat.coprime_primes (by decide : Nat.Prime 5) vl |>.mpr (ne_of_lt (h5.trans hqv))).isCoprime
  have cqv : IsCoprime (q : ℤ) v :=
    (Nat.coprime_primes ql vl |>.mpr (by omega)).isCoprime
  obtain ⟨k,hk⟩ := (c5v.mul_left cqv).mul_dvd (c5q.mul_dvd da' db') dc'
  have hxy : (5 : ℤ)*v < (q : ℤ)*v := mul_lt_mul_of_pos_right h5z (by omega)
  have hyz : (5 : ℤ)*q < (5 : ℤ)*v := by omega
  have hpos : (0 : ℤ) < (5 : ℤ)*q*v := mul_pos (mul_pos (by norm_num) (by omega)) (by omega)
  have within : -(5 : ℤ)*q*v < sum-d ∧ sum-d < 5*(q : ℤ)*v := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      dsimp [sum] <;> constructor <;> linarith only [hxy,hyz,dv,hd,h5z]
  have k0 : k = 0 := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with hn | hp
    · have h := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hpos.le
      linarith only [hk,h,within.1]
    · have h := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hpos.le
      linarith only [hk,h,within.2]
  have id : sum = d := by rw [k0,mul_zero] at hk; omega
  have dsign : d = |(q : ℤ)*v-5*v-5*q| := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      dsimp [sum] at id
    all_goals first
      | exfalso; linarith only [id,hd,hxy,hyz,dv,h5z]
      | rw [abs_of_nonneg (by linarith only [id,hd])]; linarith only [id]
      | rw [abs_of_nonpos (by linarith only [id,hd])]; linarith only [id]
  refine ⟨dsign,?_⟩
  have hint : ((q : ℤ)-5)*v < 10*(q : ℤ) := by
    have hu := le_abs_self ((q : ℤ)*v-5*v-5*q)
    linarith only [dsign,hu,dv]
  exact_mod_cast (show ((q-5 : ℕ) : ℤ)*v < 10*(q : ℤ) by
    rw [Nat.cast_sub (by omega : 5 ≤ q)]
    exact hint)

private def coeffNat (q v : ℕ) : ℕ := ((q : ℤ)*v-5*v-5*q).natAbs

private def scan (q v left : ℕ) : Prop :=
  let b := 5*q*v
  let d := coeffNat q v
  let right := (b*left-1)/(b - d*left)
  left.Prime → 37 < left → left < right →
    (right*(right-1) ∣ b*left-1) → ¬ (left*(left+1) ∣ b*right+1)

private instance scanDecidable (q v left : ℕ) : Decidable (scan q v left) := by
  unfold scan
  infer_instance

private def pairs : List (ℕ × ℕ) :=
  [(7,11),(7,13),(7,17),(7,19),(7,23),(7,29),(7,31),(11,13),(11,17)]

private theorem checked_pairs (q v : ℕ) (hq : q < 15) (hv : v < 35)
    (q5 : 5 < q) (qv : q < v) (qp : q.Prime) (vp : v.Prime)
    (bound : (q-5)*v < 10*q) : (q,v) ∈ pairs := by
  have verified : ∀ q : Fin 15, ∀ v : Fin 35, 5 < q.val → q.val < v.val →
      q.val.Prime → v.val.Prime → (q.val-5)*v.val < 10*q.val → (q.val,v.val) ∈ pairs := by
    intro q
    fin_cases q <;> decide +kernel
  exact verified ⟨q,hq⟩ ⟨v,hv⟩ q5 qv qp vp bound


-- Each check covers at most 32 values of the second-largest prime.

private theorem case_7_13_0 : ∀ j : Fin 32, scan 7 13 (0+j.val) := by decide +kernel
private theorem case_7_13_1 : ∀ j : Fin 32, scan 7 13 (32+j.val) := by decide +kernel

private theorem case_7_13 (left : ℕ) (h : left ≤ 45) : scan 7 13 left := by
  have check (i : Fin 2) (j : Fin 32) : scan 7 13 (32*i.val+j.val) := by
    fin_cases i
    · exact case_7_13_0 j
    · exact case_7_13_1 j
  simpa only [Nat.div_add_mod] using check ⟨left/32,by omega⟩ ⟨left%32,by omega⟩

private theorem case_7_17_0 : ∀ j : Fin 32, scan 7 17 (0+j.val) := by decide +kernel
private theorem case_7_17_1 : ∀ j : Fin 32, scan 7 17 (32+j.val) := by decide +kernel
private theorem case_7_17_2 : ∀ j : Fin 32, scan 7 17 (64+j.val) := by decide +kernel
private theorem case_7_17_3 : ∀ j : Fin 32, scan 7 17 (96+j.val) := by decide +kernel
private theorem case_7_17_4 : ∀ j : Fin 32, scan 7 17 (128+j.val) := by decide +kernel
private theorem case_7_17_5 : ∀ j : Fin 32, scan 7 17 (160+j.val) := by decide +kernel
private theorem case_7_17_6 : ∀ j : Fin 32, scan 7 17 (192+j.val) := by decide +kernel
private theorem case_7_17_7 : ∀ j : Fin 32, scan 7 17 (224+j.val) := by decide +kernel
private theorem case_7_17_8 : ∀ j : Fin 32, scan 7 17 (256+j.val) := by decide +kernel
private theorem case_7_17_9 : ∀ j : Fin 32, scan 7 17 (288+j.val) := by decide +kernel

private theorem case_7_17 (left : ℕ) (h : left ≤ 297) : scan 7 17 left := by
  have check (i : Fin 10) (j : Fin 32) : scan 7 17 (32*i.val+j.val) := by
    fin_cases i
    · exact case_7_17_0 j
    · exact case_7_17_1 j
    · exact case_7_17_2 j
    · exact case_7_17_3 j
    · exact case_7_17_4 j
    · exact case_7_17_5 j
    · exact case_7_17_6 j
    · exact case_7_17_7 j
    · exact case_7_17_8 j
    · exact case_7_17_9 j
  simpa only [Nat.div_add_mod] using check ⟨left/32,by omega⟩ ⟨left%32,by omega⟩

private theorem case_7_19_0 : ∀ j : Fin 32, scan 7 19 (0+j.val) := by decide +kernel
private theorem case_7_19_1 : ∀ j : Fin 32, scan 7 19 (32+j.val) := by decide +kernel
private theorem case_7_19_2 : ∀ j : Fin 32, scan 7 19 (64+j.val) := by decide +kernel
private theorem case_7_19_3 : ∀ j : Fin 32, scan 7 19 (96+j.val) := by decide +kernel
private theorem case_7_19_4 : ∀ j : Fin 32, scan 7 19 (128+j.val) := by decide +kernel
private theorem case_7_19_5 : ∀ j : Fin 32, scan 7 19 (160+j.val) := by decide +kernel

private theorem case_7_19 (left : ℕ) (h : left ≤ 166) : scan 7 19 left := by
  have check (i : Fin 6) (j : Fin 32) : scan 7 19 (32*i.val+j.val) := by
    fin_cases i
    · exact case_7_19_0 j
    · exact case_7_19_1 j
    · exact case_7_19_2 j
    · exact case_7_19_3 j
    · exact case_7_19_4 j
    · exact case_7_19_5 j
  simpa only [Nat.div_add_mod] using check ⟨left/32,by omega⟩ ⟨left%32,by omega⟩

private theorem case_7_23_0 : ∀ j : Fin 32, scan 7 23 (0+j.val) := by decide +kernel
private theorem case_7_23_1 : ∀ j : Fin 32, scan 7 23 (32+j.val) := by decide +kernel
private theorem case_7_23_2 : ∀ j : Fin 32, scan 7 23 (64+j.val) := by decide +kernel

private theorem case_7_23 (left : ℕ) (h : left ≤ 67) : scan 7 23 left := by
  have check (i : Fin 3) (j : Fin 32) : scan 7 23 (32*i.val+j.val) := by
    fin_cases i
    · exact case_7_23_0 j
    · exact case_7_23_1 j
    · exact case_7_23_2 j
  simpa only [Nat.div_add_mod] using check ⟨left/32,by omega⟩ ⟨left%32,by omega⟩

private theorem case_7_29_0 : ∀ j : Fin 32, scan 7 29 (0+j.val) := by decide +kernel
private theorem case_7_29_1 : ∀ j : Fin 32, scan 7 29 (32+j.val) := by decide +kernel

private theorem case_7_29 (left : ℕ) (h : left ≤ 42) : scan 7 29 left := by
  have check (i : Fin 2) (j : Fin 32) : scan 7 29 (32*i.val+j.val) := by
    fin_cases i
    · exact case_7_29_0 j
    · exact case_7_29_1 j
  simpa only [Nat.div_add_mod] using check ⟨left/32,by omega⟩ ⟨left%32,by omega⟩

private theorem case_7_31_0 : ∀ j : Fin 32, scan 7 31 (0+j.val) := by decide +kernel
private theorem case_7_31_1 : ∀ j : Fin 32, scan 7 31 (32+j.val) := by decide +kernel

private theorem case_7_31 (left : ℕ) (h : left ≤ 38) : scan 7 31 left := by
  have check (i : Fin 2) (j : Fin 32) : scan 7 31 (32*i.val+j.val) := by
    fin_cases i
    · exact case_7_31_0 j
    · exact case_7_31_1 j
  simpa only [Nat.div_add_mod] using check ⟨left/32,by omega⟩ ⟨left%32,by omega⟩

private theorem scan_pairs {q v l : ℕ} (mem : (q,v) ∈ pairs)
    (h : l ≤ (5*q*v)/(coeffNat q v+1)) (hl : 37 < l) : scan q v l := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have ub : l ≤ 27 := h
    omega
  · exact case_7_13 l h
  · exact case_7_17 l h
  · exact case_7_19 l h
  · exact case_7_23 l h
  · exact case_7_29 l h
  · exact case_7_31 l h
  · have ub : l ≤ 29 := h
    omega
  · have ub : l ≤ 19 := h
    omega

private theorem five_closed : H3 := by
  intro s l r d
  dsimp only
  intro pre h37 lr card mem5 min5 hd hdB eqn rdiv ldiv localData
  obtain ⟨lp, _, _, primes, _, _⟩ := pre
  obtain ⟨q,v,hq,hqv,qmem,vmem,hb⟩ := split_three card mem5 min5
  change (∏ p ∈ s, p) = 5*q*v at hb
  obtain ⟨qp,_,_⟩ := primes q qmem
  obtain ⟨vp,_,vlt⟩ := primes v vmem
  have ⟨dc,hgap⟩ := coefficient hq hqv vlt qp vp hd (by simpa only [hb,Nat.cast_mul,Nat.cast_ofNat] using hdB)
    (by simpa only [hb,Nat.cast_mul,Nat.cast_ofNat] using eqn)
    (by simpa only [hb,Local] using localData 5 mem5)
    (by simpa only [hb,Local] using localData q qmem)
    (by simpa only [hb,Local] using localData v vmem)
  have hq15 : q < 15 := by
    by_contra! hg
    have hsteps := Nat.mul_le_mul (show 10 ≤ q-5 by omega) hqv.le
    omega
  have hq7 : 7 ≤ q := by
    have ne : q ≠ 6 := fun eq => (show ¬ Nat.Prime 6 by decide) (eq ▸ qp)
    omega
  have hv35 : v < 35 := by
    by_contra! hv
    have hmul := Nat.mul_le_mul_left (q-5) hv
    rw [mul_comm (q-5) 35] at hmul
    omega
  have pm := checked_pairs q v hq15 hv35 hq hqv qp vp hgap
  let b := 5*q*v
  let c := coeffNat q v
  have dEq : d = c := by
    rw [dc]
    simp [c,coeffNat]
  have hdlt : c*l < b := by
    rw [dEq, hb] at hdB
    exact_mod_cast hdB
  have hb1 : 1 ≤ b*l := by
    dsimp [b]
    exact Nat.succ_le_of_lt (mul_pos (mul_pos (mul_pos (by decide) qp.pos) vp.pos) lp.pos)
  have cofactor : r*(b-c*l) = b*l-1 := by
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_mul,Nat.cast_sub hdlt.le,Nat.cast_sub hb1,Nat.cast_one]
    rw [← dEq]
    have eq : d*(l : ℤ)*r-(b : ℤ)*((r : ℤ)-l)=1 := by simpa only [hb] using eqn
    linear_combination -eq
  have rd : r*(r-1) ∣ b*l-1 := by simpa only [hb] using rdiv
  have ld : l*(l+1) ∣ b*r+1 := by simpa only [hb] using ldiv
  have denPos : 0 < b-c*l := Nat.sub_pos_of_lt hdlt
  have rform : (b*l-1)/(b-c*l) = r := by
    rw [← cofactor,Nat.mul_div_cancel _ denPos]
  have denDvd : r-1 ∣ b-c*l := by
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < r)
    rwa [cofactor]
  have hden := Nat.le_of_dvd denPos denDvd
  have hprod : l*(c+1) ≤ b := by
    rw [Nat.mul_add,mul_one,mul_comm l c]
    omega
  have hlc : l ≤ b/(c+1) := (Nat.le_div_iff_mul_le (by omega)).mpr hprod
  have verified := scan_pairs pm hlc h37
  change (l.Prime → 37 < l → l < (b*l-1)/(b-c*l) →
    ((b*l-1)/(b-c*l)*((b*l-1)/(b-c*l)-1) ∣ b*l-1) →
    ¬ (l*(l+1) ∣ b*((b*l-1)/(b-c*l))+1)) at verified
  rw [rform] at verified
  exact verified lp h37 lr rd ld

end OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1.H3 :=
  OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H3.five_closed
