import OMAReductions.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H1

open OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1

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

private def residue (value : ℤ) (coef period : ℕ) : ℕ :=
  (value * coef.gcdA period % period).toNat

private theorem residue_eq {value : ℤ} {coef period arg : ℕ}
    (_pos : 0 < period) (cop : coef.Coprime period)
    (dvd : (period : ℤ) ∣ (coef : ℤ)*arg-value) :
    arg % period = residue value coef period := by
  obtain ⟨w,hw⟩ := dvd
  have key := Nat.gcd_eq_gcd_ab coef period
  rw [cop.gcd_eq_one, Nat.cast_one] at key
  have hm : Int.ModEq (period : ℤ) (value * coef.gcdA period) arg := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨w * coef.gcdA period + (arg : ℤ) * coef.gcdB period,?_⟩
    linear_combination (coef.gcdA period) * hw + (arg : ℤ) * key
  unfold Int.ModEq at hm
  rw [← Int.natCast_mod] at hm
  simpa only [residue, Int.toNat_natCast] using (congrArg Int.toNat hm).symm

private theorem residue_lt (value : ℤ) (coef : ℕ) {period : ℕ} (hp : 0 < period) :
    residue value coef period < period := by
  unfold residue
  have hn : (period : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpos := Int.emod_nonneg (value * coef.gcdA period) hn
  exact (Int.toNat_lt hpos).mpr (Int.emod_lt _ hn)

private def progression (b l q : ℕ) (sign : ℤ) : ℕ :=
  let step := l*(l+1)
  let first := residue (-1) b step
  let second := residue sign (b*l/q) q
  first + step * residue ((second : ℤ)-first) step q

private theorem progression_cover {b l r q : ℕ} {sign : ℤ}
    (lpos : 0 < l) (qpos : 0 < q)
    (copL : b.Coprime (l*(l+1))) (copMod : (l*(l+1)).Coprime q)
    (copQ : (b*l/q).Coprime q) (dvdL : l*(l+1) ∣ b*r+1)
    (dvdQ : (q : ℤ) ∣ ((b*l/q : ℕ) : ℤ)*r-sign) :
    ∃ t : ℕ, r = progression b l q sign + (l*(l+1)*q)*t := by
  let step := l*(l+1)
  let first := residue (-1) b step
  let second := residue sign (b*l/q) q
  have stepPos : 0 < step := by dsimp [step]; positivity
  have hdvd : (step : ℤ) ∣ (b : ℤ)*r-(-1) := by
    have h := Int.natCast_dvd_natCast.mpr dvdL
    push_cast at h
    simpa [step] using h
  have firstEq : r % step = first := residue_eq stepPos copL hdvd
  have secondEq : r % q = second := residue_eq qpos copQ dvdQ
  let k := r / step
  have split : r = first + step*k := by
    dsimp [k]
    rw [← firstEq, Nat.mod_add_div]
  have newDvd : (q : ℤ) ∣ (step : ℤ)*k-((second : ℤ)-first) := by
    have hh : Nat.ModEq q second r := by
      rw [Nat.ModEq, secondEq, Nat.mod_eq_of_lt (residue_lt _ _ qpos)]
    obtain ⟨w,hw⟩ := Nat.modEq_iff_dvd.mp hh
    have hs : (r : ℤ) = first + (step : ℤ)*k := by exact_mod_cast split
    exact ⟨w, by linear_combination hw - hs⟩
  have nextEq := residue_eq qpos copMod newDvd
  have hK : k = residue ((second : ℤ)-first) step q + q*(k/q) := by
    rw [← nextEq, Nat.mod_add_div]
  refine ⟨k/q,?_⟩
  calc
    r = first + step*k := split
    _ = first + step * (residue ((second : ℤ)-first) step q + q*(k/q)) :=
      congrArg (fun j => first + step*j) hK
    _ = _ := by
      change first + step * (residue ((second : ℤ)-first) step q + q*(k/q)) =
        (first + step * residue ((second : ℤ)-first) step q) + (step*q)*(k/q)
      ring

private def primeList : List ℕ := [3,5,7,11,13,17,19,23,29,31,37]

private def pool (l : ℕ) : List ℕ := primeList.filter fun p => decide (p < l)

private def headChoices (l : ℕ) : List (List ℕ) := ((pool l).take 5).sublists

private def tailChoices (l : ℕ) : List (List ℕ) := ((pool l).drop 5).sublists

private def audit (l : ℕ) (s : List ℕ) : Bool :=
  let b := s.prod
  let u := b*l
  let q := s.getLastD 1
  if 3 ≤ s.length ∧ b.Coprime (l*(l+1)) ∧
      s.all (fun p => decide (u.Coprime (p-1) ∨ u.Coprime (p+1))) = true then
    let step := l*(l+1)*q
    let bound := (Nat.sqrt (u-1)+1)/step + 1
    ([1,-1] : List ℤ).all fun sign =>
      (List.range bound).all fun t =>
        let r := progression b l q sign + step*t
        decide (r ≤ l ∨ ¬ (r*(r-1) ∣ u-1))
  else true

private def auditBlock (l : ℕ) (tail : List ℕ) : Bool :=
  (headChoices l).all fun head => audit l (head ++ tail)

private theorem all_nil {α : Type} (f : α → Bool) : ([] : List α).all f = true := rfl

private theorem all_cons {α : Type} {f : α → Bool} {a : α} {s : List α}
    (ha : f a = true) (hs : s.all f = true) :
    (a::s).all f = true := by simp [ha,hs]

-- Checked prefix blocks.

private theorem block_5_0 : auditBlock 5 [] = true := by decide +kernel

private theorem blocks_5 : (tailChoices 5).all (auditBlock 5) = true := by
  exact all_cons block_5_0 (all_nil (auditBlock 5))

private theorem block_7_0 : auditBlock 7 [] = true := by decide +kernel

private theorem blocks_7 : (tailChoices 7).all (auditBlock 7) = true := by
  exact all_cons block_7_0 (all_nil (auditBlock 7))

private theorem block_11_0 : auditBlock 11 [] = true := by decide +kernel

private theorem blocks_11 : (tailChoices 11).all (auditBlock 11) = true := by
  exact all_cons block_11_0 (all_nil (auditBlock 11))

private theorem block_13_0 : auditBlock 13 [] = true := by decide +kernel

private theorem blocks_13 : (tailChoices 13).all (auditBlock 13) = true := by
  exact all_cons block_13_0 (all_nil (auditBlock 13))

private theorem block_17_0 : auditBlock 17 [] = true := by decide +kernel

private theorem blocks_17 : (tailChoices 17).all (auditBlock 17) = true := by
  exact all_cons block_17_0 (all_nil (auditBlock 17))

private theorem block_19_0 : auditBlock 19 [] = true := by decide +kernel
private theorem block_19_1 : auditBlock 19 [17] = true := by decide +kernel

private theorem blocks_19 : (tailChoices 19).all (auditBlock 19) = true := by
  exact all_cons block_19_0 (all_cons block_19_1 (all_nil (auditBlock 19)))

private theorem block_23_0 : auditBlock 23 [] = true := by decide +kernel
private theorem block_23_1 : auditBlock 23 [17] = true := by decide +kernel
private theorem block_23_2 : auditBlock 23 [19] = true := by decide +kernel
private theorem block_23_3 : auditBlock 23 [17,19] = true := by decide +kernel

private theorem blocks_23 : (tailChoices 23).all (auditBlock 23) = true := by
  exact all_cons block_23_0 (all_cons block_23_1 (all_cons block_23_2 (all_cons block_23_3 (all_nil (auditBlock 23)))))

private theorem block_29_0 : auditBlock 29 [] = true := by decide +kernel
private theorem block_29_1 : auditBlock 29 [17] = true := by decide +kernel
private theorem block_29_2 : auditBlock 29 [19] = true := by decide +kernel
private theorem block_29_3 : auditBlock 29 [17,19] = true := by decide +kernel
private theorem block_29_4 : auditBlock 29 [23] = true := by decide +kernel
private theorem block_29_5 : auditBlock 29 [17,23] = true := by decide +kernel
private theorem block_29_6 : auditBlock 29 [19,23] = true := by decide +kernel
private theorem block_29_7 : auditBlock 29 [17,19,23] = true := by decide +kernel

private theorem blocks_29 : (tailChoices 29).all (auditBlock 29) = true := by
  exact all_cons block_29_0 (all_cons block_29_1 (all_cons block_29_2 (all_cons block_29_3 (all_cons block_29_4 (all_cons block_29_5 (all_cons block_29_6 (all_cons block_29_7 (all_nil (auditBlock 29)))))))))

private theorem block_31_0 : auditBlock 31 [] = true := by decide +kernel
private theorem block_31_1 : auditBlock 31 [17] = true := by decide +kernel
private theorem block_31_2 : auditBlock 31 [19] = true := by decide +kernel
private theorem block_31_3 : auditBlock 31 [17,19] = true := by decide +kernel
private theorem block_31_4 : auditBlock 31 [23] = true := by decide +kernel
private theorem block_31_5 : auditBlock 31 [17,23] = true := by decide +kernel
private theorem block_31_6 : auditBlock 31 [19,23] = true := by decide +kernel
private theorem block_31_7 : auditBlock 31 [17,19,23] = true := by decide +kernel
private theorem block_31_8 : auditBlock 31 [29] = true := by decide +kernel
private theorem block_31_9 : auditBlock 31 [17,29] = true := by decide +kernel
private theorem block_31_10 : auditBlock 31 [19,29] = true := by decide +kernel
private theorem block_31_11 : auditBlock 31 [17,19,29] = true := by decide +kernel
private theorem block_31_12 : auditBlock 31 [23,29] = true := by decide +kernel
private theorem block_31_13 : auditBlock 31 [17,23,29] = true := by decide +kernel
private theorem block_31_14 : auditBlock 31 [19,23,29] = true := by decide +kernel
private theorem block_31_15 : auditBlock 31 [17,19,23,29] = true := by decide +kernel

private theorem blocks_31 : (tailChoices 31).all (auditBlock 31) = true := by
  exact all_cons block_31_0 (all_cons block_31_1 (all_cons block_31_2 (all_cons block_31_3 (all_cons block_31_4 (all_cons block_31_5 (all_cons block_31_6 (all_cons block_31_7 (all_cons block_31_8 (all_cons block_31_9 (all_cons block_31_10 (all_cons block_31_11 (all_cons block_31_12 (all_cons block_31_13 (all_cons block_31_14 (all_cons block_31_15 (all_nil (auditBlock 31)))))))))))))))))

private theorem block_37_0 : auditBlock 37 [] = true := by decide +kernel
private theorem block_37_1 : auditBlock 37 [17] = true := by decide +kernel
private theorem block_37_2 : auditBlock 37 [19] = true := by decide +kernel
private theorem block_37_3 : auditBlock 37 [17,19] = true := by decide +kernel
private theorem block_37_4 : auditBlock 37 [23] = true := by decide +kernel
private theorem block_37_5 : auditBlock 37 [17,23] = true := by decide +kernel
private theorem block_37_6 : auditBlock 37 [19,23] = true := by decide +kernel
private theorem block_37_7 : auditBlock 37 [17,19,23] = true := by decide +kernel
private theorem block_37_8 : auditBlock 37 [29] = true := by decide +kernel
private theorem block_37_9 : auditBlock 37 [17,29] = true := by decide +kernel
private theorem block_37_10 : auditBlock 37 [19,29] = true := by decide +kernel
private theorem block_37_11 : auditBlock 37 [17,19,29] = true := by decide +kernel
private theorem block_37_12 : auditBlock 37 [23,29] = true := by decide +kernel
private theorem block_37_13 : auditBlock 37 [17,23,29] = true := by decide +kernel
private theorem block_37_14 : auditBlock 37 [19,23,29] = true := by decide +kernel
private theorem block_37_15 : auditBlock 37 [17,19,23,29] = true := by decide +kernel
private theorem block_37_16 : auditBlock 37 [31] = true := by decide +kernel
private theorem block_37_17 : auditBlock 37 [17,31] = true := by decide +kernel
private theorem block_37_18 : auditBlock 37 [19,31] = true := by decide +kernel
private theorem block_37_19 : auditBlock 37 [17,19,31] = true := by decide +kernel
private theorem block_37_20 : auditBlock 37 [23,31] = true := by decide +kernel
private theorem block_37_21 : auditBlock 37 [17,23,31] = true := by decide +kernel
private theorem block_37_22 : auditBlock 37 [19,23,31] = true := by decide +kernel
private theorem block_37_23 : auditBlock 37 [17,19,23,31] = true := by decide +kernel
private theorem block_37_24 : auditBlock 37 [29,31] = true := by decide +kernel
private theorem block_37_25 : auditBlock 37 [17,29,31] = true := by decide +kernel
private theorem block_37_26 : auditBlock 37 [19,29,31] = true := by decide +kernel
private theorem block_37_27 : auditBlock 37 [17,19,29,31] = true := by decide +kernel
private theorem block_37_28 : auditBlock 37 [23,29,31] = true := by decide +kernel
private theorem block_37_29 : auditBlock 37 [17,23,29,31] = true := by decide +kernel
private theorem block_37_30 : auditBlock 37 [19,23,29,31] = true := by decide +kernel
private theorem block_37_31 : auditBlock 37 [17,19,23,29,31] = true := by decide +kernel

private theorem blocks_37 : (tailChoices 37).all (auditBlock 37) = true := by
  exact all_cons block_37_0 (all_cons block_37_1 (all_cons block_37_2 (all_cons block_37_3 (all_cons block_37_4 (all_cons block_37_5 (all_cons block_37_6 (all_cons block_37_7 (all_cons block_37_8 (all_cons block_37_9 (all_cons block_37_10 (all_cons block_37_11 (all_cons block_37_12 (all_cons block_37_13 (all_cons block_37_14 (all_cons block_37_15 (all_cons block_37_16 (all_cons block_37_17 (all_cons block_37_18 (all_cons block_37_19 (all_cons block_37_20 (all_cons block_37_21 (all_cons block_37_22 (all_cons block_37_23 (all_cons block_37_24 (all_cons block_37_25 (all_cons block_37_26 (all_cons block_37_27 (all_cons block_37_28 (all_cons block_37_29 (all_cons block_37_30 (all_cons block_37_31 (all_nil (auditBlock 37)))))))))))))))))))))))))))))))))

private theorem prime_mem {p : ℕ} (h3 : 3 ≤ p) (h37 : p ≤ 37) (hp : p.Prime) :
    p ∈ primeList := by
  have checked : ∀ i : Fin 38, 3 ≤ i.val → i.val.Prime → i.val ∈ primeList := by
    decide +kernel
  exact checked ⟨p, by omega⟩ h3 hp

private theorem blocks {l : ℕ} (h5 : 5 ≤ l) (h37 : l ≤ 37) (hp : l.Prime) :
    (tailChoices l).all (auditBlock l) = true := by
  have hl := prime_mem (by omega) h37 hp
  simp only [primeList, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · exact blocks_5
  · exact blocks_7
  · exact blocks_11
  · exact blocks_13
  · exact blocks_17
  · exact blocks_19
  · exact blocks_23
  · exact blocks_29
  · exact blocks_31
  · exact blocks_37

private theorem prefix_list {s : Finset ℕ} {l : ℕ}
    (small : l ≤ 37) (hp : ∀ p ∈ s, p.Prime ∧ Odd p ∧ p < l) :
    ∃ ps ∈ (pool l).sublists, ps.Nodup ∧ ps.toFinset = s := by
  let ps := (pool l).filter fun p => decide (p ∈ s)
  have subset : ps.Sublist (pool l) := List.filter_sublist
  have unique : primeList.Nodup := by decide +kernel
  refine ⟨ps,List.mem_sublists.mpr subset,
    unique.sublist (subset.trans List.filter_sublist),?_⟩
  ext p
  simp only [ps, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro mem
  obtain ⟨prime, odd, hlt⟩ := hp p mem
  have h2 := prime.two_le
  have h3 : 3 ≤ p := by
    rw [Nat.odd_iff] at odd
    omega
  exact List.mem_filter.mpr ⟨prime_mem h3 (by omega) prime, decide_eq_true hlt⟩

private theorem checked_prefix {ps : List ℕ} {l : ℕ}
    (h5 : 5 ≤ l) (small : l ≤ 37) (hp : l.Prime) (hps : ps ∈ (pool l).sublists) :
    audit l ps = true := by
  have hs := hps
  rw [← List.take_append_drop 5 (pool l), List.sublists_append] at hs
  -- Keep the two sides of the list split in their original order.
  obtain ⟨tail, mt, ht⟩ := List.mem_flatMap.mp hs
  obtain ⟨head,mh,eq⟩ := List.mem_map.mp ht
  have htail : tail ∈ tailChoices l := by
    simpa only [tailChoices, List.take_append_drop] using mt
  have hhead : head ∈ headChoices l := by
    simpa only [headChoices, List.take_append_drop] using mh
  subst ps
  exact List.all_eq_true.mp (List.all_eq_true.mp (blocks h5 small hp) tail htail) head hhead

private theorem completion_rejected {s : Finset ℕ} {l r : ℕ} (hp : Prefix s l)
    (small : l ≤ 37) (lr : l < r)
    (dvdR : (r*(r-1)) ∣ (baseProduct s * l - 1))
    (dvdL : (l*(l+1)) ∣ (baseProduct s * r + 1))
    (locals : ∀ q ∈ s, Local (baseProduct s * l * r) q) : False := by
  obtain ⟨lp, h5, size, hsmall, copL, copP⟩ := hp
  obtain ⟨ps, psPool, psUnique, psSet⟩ := prefix_list small hsmall
  have hb : ps.prod = baseProduct s := by
    simpa [baseProduct, psSet] using (List.prod_toFinset id psUnique).symm
  have hlen : 3 ≤ ps.length := by
    rwa [← List.toFinset_card_of_nodup psUnique, psSet]
  have hnonempty : ps ≠ [] := by
    rintro rfl
    simp at hlen
  let q := ps.getLastD 1
  have hqp : q ∈ ps := by
    dsimp [q]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hnonempty]
    exact List.getLast_mem hnonempty
  have hqs : q ∈ s := by
    rw [← psSet]
    exact List.mem_toFinset.mpr hqp
  have hqPrime := (hsmall q hqs).1
  have hqd : q ∣ ps.prod := List.dvd_prod hqp
  have hqu : q ∣ ps.prod*l := hqd.trans (dvd_mul_right _ _)
  have hqcop : (l*(l+1)).Coprime q :=
    ((by simpa only [hb] using copL : ps.prod.Coprime (l*(l+1))).of_dvd_left hqd).symm
  have hLoc := locals q hqs
  have quotient : (baseProduct s*l*r)/q = (ps.prod*l/q)*r := by
    rw [← hb, mul_comm (ps.prod*l) r, Nat.mul_div_assoc _ hqu, mul_comm]
  obtain ⟨e, he, hloc⟩ :
      ∃ e : ℤ, e ∈ ([1,-1] : List ℤ) ∧
        (q : ℤ) ∣ ((ps.prod*l/q : ℕ) : ℤ)*r-e := by
    rcases hLoc with h | h
    · refine ⟨1, by simp, ?_⟩
      simpa only [quotient, Nat.cast_mul] using h.symm.dvd
    · refine ⟨-1, by simp, ?_⟩
      simpa only [quotient, Nat.cast_mul] using h.symm.dvd
  have hcopQ : (ps.prod*l/q).Coprime q := by
    apply Nat.Coprime.symm
    apply hqPrime.coprime_iff_not_dvd.mpr
    intro hd
    have hz : (q : ℤ) ∣ ((ps.prod*l/q : ℕ) : ℤ) := by exact_mod_cast hd
    have hdv := dvd_sub (dvd_mul_of_dvd_left hz (r : ℤ)) hloc
    rw [sub_sub_cancel] at hdv
    have hdv1 : (q : ℤ) ∣ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hdv
      · simpa only [dvd_neg] using hdv
    exact hqPrime.not_dvd_one (by exact_mod_cast hdv1)
  have lpos : 0 < l := by omega
  obtain ⟨t, ht⟩ := progression_cover lpos hqPrime.pos
    (by simpa only [hb] using copL) hqcop hcopQ
    (by simpa only [hb] using dvdL) hloc
  have stepPos : 0 < l*(l+1)*q := by have := hqPrime.pos; positivity
  have prodPos : 0 < ps.prod := by
    apply Nat.pos_of_ne_zero
    intro hz
    have := List.prod_eq_zero_iff.mp hz
    have h0 : 0 ∈ s := by rw [← psSet]; simpa using this
    exact (hsmall 0 h0).1.ne_zero rfl
  have uSmall : 1 < ps.prod*l := by
    have h := Nat.mul_le_mul_right l prodPos
    omega
  have rd : r*(r-1) ∣ ps.prod*l-1 := by simpa only [hb] using dvdR
  have rbound : r ≤ Nat.sqrt (ps.prod*l-1)+1 := by
    have h1 := Nat.le_of_dvd (by omega : 0 < ps.prod*l-1) rd
    have h2 := Nat.mul_le_mul_right (r-1) (Nat.sub_le r 1)
    have h3 := Nat.le_sqrt.mpr (h2.trans h1)
    omega
  have tbound : t < (Nat.sqrt (ps.prod*l-1)+1)/(l*(l+1)*q)+1 := by
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le stepPos).mpr ?_)
    have le : (l*(l+1)*q)*t ≤ r := by rw [ht]; omega
    simpa only [mul_comm t] using le.trans rbound
  have fore : ps.all (fun p => decide ((ps.prod*l).Coprime (p-1) ∨
      (ps.prod*l).Coprime (p+1))) = true := by
    apply List.all_eq_true.mpr
    intro p h
    apply decide_eq_true
    rw [hb]
    apply copP p
    rw [← psSet]
    exact List.mem_toFinset.mpr h
  have result := checked_prefix h5 small lp psPool
  have htest := And.intro hlen (And.intro (by simpa only [hb] using copL :
    ps.prod.Coprime (l*(l+1))) fore)
  simp only [audit, if_pos htest] at result
  have outcome := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp result e he) t (List.mem_range.mpr tbound))
  change progression ps.prod l q e + (l*(l+1)*q)*t ≤ l ∨
    ¬ ((progression ps.prod l q e + (l*(l+1)*q)*t) *
        (progression ps.prod l q e + (l*(l+1)*q)*t - 1) ∣ ps.prod*l-1) at outcome
  rw [← ht] at outcome
  exact outcome.elim (not_le_of_gt lr) (fun h => h rd)

end OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro s l r
  dsimp only
  exact OMA.P_mse_2615963_R3_H2_R2_H2_R1_H2_R1_H1.completion_rejected
