import OMAReductions.R_oeis_a329073_R1_H4_R1_H3_R1

-- Step oeis-a329073.R1.H4.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a329073.R1.H4.R1.H3.R1

open OMA.S_oeis_a329073 OMA.R_oeis_a329073_R1 OMA.R_oeis_a329073_R1_H4_R1

private lemma inv_cancel_int {m k inv : ℕ} {a b : ℤ} (hm1 : 1 < m) (hinv : (k * inv) % m = 1)
    (h : (k : ℤ) * a ≡ b [ZMOD (m : ℤ)]) :
    a ≡ b * (inv : ℤ) [ZMOD (m : ℤ)] := by
  have h1 : (k : ℤ) * (inv : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
    have : ((k * inv : ℕ) % m : ℕ) = 1 % m := by rw [hinv, Nat.mod_eq_of_lt hm1]
    exact_mod_cast this
  calc a = a * 1 := (mul_one a).symm
    _ ≡ a * ((k : ℤ) * (inv : ℤ)) [ZMOD (m : ℤ)] := Int.ModEq.mul_left a h1.symm
    _ = ((k : ℤ) * a) * (inv : ℤ) := by ring
    _ ≡ b * (inv : ℤ) [ZMOD (m : ℤ)] := Int.ModEq.mul_right (inv : ℤ) h

private lemma modEq_nat_of_eq_mod {m x y : ℕ} (h : x = y % m) : (x : ℤ) ≡ (y : ℤ) [ZMOD (m : ℤ)] := by
  rw [h]
  show ((y % m : ℕ) : ℤ) % (m : ℤ) = (y : ℤ) % (m : ℤ)
  have : (y % m) % m = y % m := Nat.mod_mod y m
  exact_mod_cast this

private lemma congSq_symm {u v : ℚ} {p : ℕ} (h : CongSq u v p) : CongSq v u p := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨-r, by linear_combination -hr, ?_⟩
  simpa using hc

private lemma congSq_of_num_modEq {p : ℕ} {q : ℤ} {ans : ℕ}
    (hcop : Nat.Coprime q.natAbs p) (hq0 : q ≠ 0)
    (hme : q ^ (p - 1) * (ans : ℤ) ≡ ∑ k ∈ Finset.range p, U k * q ^ (p - 1 - k) [ZMOD ((p * p : ℕ) : ℤ)]) :
    CongSq (S0 (q : ℚ) p) (ans : ℚ) p := by
  have hme_sq : q ^ (p - 1) * (ans : ℤ) ≡
      ∑ k ∈ Finset.range p, U k * q ^ (p - 1 - k) [ZMOD (p : ℤ) ^ 2] := by
    simpa [sq] using hme
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hme_sq
  have hqpow_ne : (q : ℚ) ^ (p - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq0)
  have hmul_sum : (q : ℚ) ^ (p - 1) * S0 (q : ℚ) p =
      ∑ k ∈ Finset.range p, (U k : ℚ) * (q : ℚ) ^ (p - 1 - k) := by
    simp only [S0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
    have hpow_eq : (q : ℚ) ^ (p - 1) = (q : ℚ) ^ (p - 1 - k) * (q : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkp]
    rw [hpow_eq]; field_simp [hqpow_ne]
  have htq : (∑ k ∈ Finset.range p, (U k : ℚ) * (q : ℚ) ^ (p - 1 - k)) -
      (q : ℚ) ^ (p - 1) * (ans : ℚ) = (p : ℚ) ^ 2 * (t : ℚ) := by
    exact_mod_cast ht
  refine ⟨(t : ℚ) / ((q : ℚ) ^ (p - 1)), ?_, ?_⟩
  · field_simp [hqpow_ne]; linear_combination hmul_sum + htq
  · set r : ℚ := (t : ℚ) / ((q : ℚ) ^ (p - 1)) with hr_def
    have hr_mul : (r.num : ℚ) * (q : ℚ) ^ (p - 1) = (t : ℚ) * (r.den : ℚ) := by
      have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := r.num_div_den
      have hd_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      have := congrArg (fun x => x * (r.den : ℚ) * (q : ℚ) ^ (p - 1)) hr_eq
      rw [hr_def] at this
      field_simp [hd_ne, hqpow_ne] at this; linarith
    have hr_int : r.num * q ^ (p - 1) = t * (r.den : ℤ) := by exact_mod_cast hr_mul
    have hdvd_nat : r.den ∣ r.num.natAbs * q.natAbs ^ (p - 1) := by
      have : r.den ∣ (r.num * q ^ (p - 1)).natAbs := by
        rw [hr_int, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_left _ _
      rwa [Int.natAbs_mul, Int.natAbs_pow] at this
    exact Nat.Coprime.coprime_dvd_left (r.reduced.symm.dvd_of_dvd_mul_left hdvd_nat)
      (hcop.pow_left (p - 1))

private structure BothSt where
  v0 : ℕ
  v1 : ℕ
  t0 : ℕ
  t1 : ℕ
  qk6 : ℕ
  qk50 : ℕ
  a6 : ℕ
  a50 : ℕ
deriving BEq

private def bothStep (m qi6 qi50 k : ℕ) (s : BothSt) (invs : List ℕ) : Option BothSt :=
  match invs with
  | [] => some s
  | inv :: rest =>
    if (k + 2) * inv % m == 1 then
      let c1 := (2 * k + 3) % m
      let k1 := (k + 1) % m
      let v2 := (((c1 * 4 * s.v1 + m - (k1 * 12 * s.v0) % m) % m) * inv) % m
      let t2 := (((c1 * s.t1 + m - (k1 * 5 * s.t0) % m) % m) * inv) % m
      let uk := (s.v0 * ((s.t0 * s.t0) % m)) % m
      let s2 : BothSt := {
        v0 := s.v1, v1 := v2, t0 := s.t1, t1 := t2,
        qk6 := (s.qk6 * qi6) % m, qk50 := (s.qk50 * qi50) % m,
        a6 := (s.a6 + uk * s.qk6) % m, a50 := (s.a50 + uk * s.qk50) % m
      }
      bothStep m qi6 qi50 (k + 1) s2 rest
    else none

private def bothInv (m qi6 qi50 k : ℕ) (s : BothSt) : Prop :=
  (s.v0 : ℤ) ≡ T k 4 1 [ZMOD (m : ℤ)] ∧
  (s.v1 : ℤ) ≡ T (k + 1) 4 1 [ZMOD (m : ℤ)] ∧
  (s.t0 : ℤ) ≡ T k 1 (-1) [ZMOD (m : ℤ)] ∧
  (s.t1 : ℤ) ≡ T (k + 1) 1 (-1) [ZMOD (m : ℤ)] ∧
  (s.qk6 : ℤ) ≡ (qi6 : ℤ) ^ k [ZMOD (m : ℤ)] ∧
  (s.qk50 : ℤ) ≡ (qi50 : ℤ) ^ k [ZMOD (m : ℤ)] ∧
  (s.a6 : ℤ) ≡ ∑ j ∈ Finset.range k, U j * (qi6 : ℤ) ^ j [ZMOD (m : ℤ)] ∧
  (s.a50 : ℤ) ≡ ∑ j ∈ Finset.range k, U j * (qi50 : ℤ) ^ j [ZMOD (m : ℤ)]

private lemma bothStep_sound {m qi6 qi50 : ℕ} (hm : 1 < m) :
    ∀ (invs : List ℕ) (k : ℕ) (s s_out : BothSt),
      bothInv m qi6 qi50 k s →
      bothStep m qi6 qi50 k s invs = some s_out →
      bothInv m qi6 qi50 (k + invs.length) s_out
  | [], k, s, s_out, hinv, hs => by
    simp only [bothStep, Option.some.injEq] at hs
    subst hs; simpa using hinv
  | inv :: rest, k, s, s_out, hinv, hs => by
    simp only [bothStep] at hs
    split_ifs at hs with hok
    simp only [beq_iff_eq] at hok
    rcases hinv with ⟨hv0, hv1, ht0, ht1, hq6, hq50, ha6, ha50⟩
    have ha : (((2 * k + 3) % m : ℕ) : ℤ) ≡ (2 * (k : ℤ) + 3) [ZMOD (m : ℤ)] := by
      simpa [Nat.cast_add, Nat.cast_mul] using
        modEq_nat_of_eq_mod (m := m) (x := (2 * k + 3) % m) (y := 2 * k + 3) rfl
    have hb : (((k + 1) % m : ℕ) : ℤ) ≡ ((k : ℤ) + 1) [ZMOD (m : ℤ)] := by
      simpa [Nat.cast_add] using
        modEq_nat_of_eq_mod (m := m) (x := (k + 1) % m) (y := k + 1) rfl
    have hm0 : (m : ℤ) ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have hv2 : (((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m) * inv) % m : ℕ) ≡
        T (k + 2) 4 1 [ZMOD (m : ℤ)] := by
      have hv_eq : ((k + 2 : ℕ) : ℤ) * T (k + 2) 4 1 =
          (2 * (k : ℤ) + 3) * 4 * T (k + 1) 4 1 - ((k : ℤ) + 1) * 12 * T k 4 1 := by
        push_cast; linear_combination T_rec3 4 1 k
      have hsub_le : ((k + 1) % m * 12 * s.v0) % m ≤ (2 * k + 3) % m * 4 * s.v1 + m :=
        le_trans (Nat.le_of_lt (Nat.mod_lt _ (by omega))) (Nat.le_add_left _ _)
      have hnum : ((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m : ℕ) : ℤ) ≡
          (2 * (k : ℤ) + 3) * 4 * T (k + 1) 4 1 - ((k : ℤ) + 1) * 12 * T k 4 1 [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_
        rw [Nat.cast_sub hsub_le]; push_cast
        have hc : ((((k + 1) % m * 12 * s.v0) % m : ℕ) : ℤ) ≡
            (((k + 1) % m : ℕ) : ℤ) * 12 * (s.v0 : ℤ) [ZMOD (m : ℤ)] := by
          simpa [Nat.cast_mul] using modEq_nat_of_eq_mod (m := m)
            (x := ((k + 1) % m * 12 * s.v0) % m) (y := (k + 1) % m * 12 * s.v0) rfl
        have hL := (ha.mul_right 4).mul hv1
        have hR := hc.trans ((hb.mul_right 12).mul hv0)
        simpa [add_zero] using (hL.add hm0).sub hR
      have hmul : (((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m) * inv) % m : ℕ) ≡
          ((2 * (k : ℤ) + 3) * 4 * T (k + 1) 4 1 - ((k : ℤ) + 1) * 12 * T k 4 1) * (inv : ℤ) [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; exact hnum.mul_right _
      exact hmul.trans (inv_cancel_int hm hok (by rw [hv_eq])).symm
    have ht2 : (((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m) * inv) % m : ℕ) ≡
        T (k + 2) 1 (-1) [ZMOD (m : ℤ)] := by
      have ht_eq : ((k + 2 : ℕ) : ℤ) * T (k + 2) 1 (-1) =
          (2 * (k : ℤ) + 3) * T (k + 1) 1 (-1) - ((k : ℤ) + 1) * 5 * T k 1 (-1) := by
        push_cast; linear_combination T_rec3 1 (-1) k
      have hsub_le : ((k + 1) % m * 5 * s.t0) % m ≤ (2 * k + 3) % m * s.t1 + m :=
        le_trans (Nat.le_of_lt (Nat.mod_lt _ (by omega))) (Nat.le_add_left _ _)
      have hnum : ((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m : ℕ) : ℤ) ≡
          (2 * (k : ℤ) + 3) * T (k + 1) 1 (-1) - ((k : ℤ) + 1) * 5 * T k 1 (-1) [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_
        rw [Nat.cast_sub hsub_le]; push_cast
        have hc : ((((k + 1) % m * 5 * s.t0) % m : ℕ) : ℤ) ≡
            (((k + 1) % m : ℕ) : ℤ) * 5 * (s.t0 : ℤ) [ZMOD (m : ℤ)] := by
          simpa [Nat.cast_mul] using modEq_nat_of_eq_mod (m := m)
            (x := ((k + 1) % m * 5 * s.t0) % m) (y := (k + 1) % m * 5 * s.t0) rfl
        have hL := ha.mul ht1
        have hR := hc.trans ((hb.mul_right 5).mul ht0)
        simpa [add_zero] using (hL.add hm0).sub hR
      have hmul : (((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m) * inv) % m : ℕ) ≡
          ((2 * (k : ℤ) + 3) * T (k + 1) 1 (-1) - ((k : ℤ) + 1) * 5 * T k 1 (-1)) * (inv : ℤ) [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; exact hnum.mul_right _
      exact hmul.trans (inv_cancel_int hm hok (by rw [ht_eq])).symm
    have huk : ((s.v0 * ((s.t0 * s.t0) % m) % m : ℕ) : ℤ) ≡ U k [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_
      have htt : (((s.t0 * s.t0) % m : ℕ) : ℤ) ≡ T k 1 (-1) ^ 2 [ZMOD (m : ℤ)] := by
        refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; simpa [sq] using ht0.mul ht0
      push_cast; simpa [U] using hv0.mul htt
    have hq6_2 : (((s.qk6 * qi6) % m : ℕ) : ℤ) ≡ (qi6 : ℤ) ^ (k + 1) [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; rw [pow_succ]; exact hq6.mul_right _
    have hq50_2 : (((s.qk50 * qi50) % m : ℕ) : ℤ) ≡ (qi50 : ℤ) ^ (k + 1) [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; rw [pow_succ]; exact hq50.mul_right _
    have ha6_2 : (((s.a6 + (s.v0 * ((s.t0 * s.t0) % m) % m) * s.qk6) % m : ℕ) : ℤ) ≡
        ∑ j ∈ Finset.range (k + 1), U j * (qi6 : ℤ) ^ j [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
      rw [Finset.sum_range_succ]; exact ha6.add (huk.mul hq6)
    have ha50_2 : (((s.a50 + (s.v0 * ((s.t0 * s.t0) % m) % m) * s.qk50) % m : ℕ) : ℤ) ≡
        ∑ j ∈ Finset.range (k + 1), U j * (qi50 : ℤ) ^ j [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
      rw [Finset.sum_range_succ]; exact ha50.add (huk.mul hq50)
    let s2 : BothSt := {
      v0 := s.v1,
      v1 := ((((2 * k + 3) % m * 4 * s.v1 + m - ((k + 1) % m * 12 * s.v0) % m) % m) * inv) % m,
      t0 := s.t1,
      t1 := ((((2 * k + 3) % m * s.t1 + m - ((k + 1) % m * 5 * s.t0) % m) % m) * inv) % m,
      qk6 := (s.qk6 * qi6) % m,
      qk50 := (s.qk50 * qi50) % m,
      a6 := (s.a6 + (s.v0 * ((s.t0 * s.t0) % m) % m) * s.qk6) % m,
      a50 := (s.a50 + (s.v0 * ((s.t0 * s.t0) % m) % m) * s.qk50) % m
    }
    have hinv2 : bothInv m qi6 qi50 (k + 1) s2 :=
      ⟨hv1, hv2, ht1, ht2, hq6_2, hq50_2, ha6_2, ha50_2⟩
    have ih := bothStep_sound hm rest (k + 1) s2 s_out hinv2 hs
    rwa [show k + (inv :: rest).length = k + 1 + rest.length by simp; omega]

private lemma bothInv_init {m qi6 qi50 : ℕ} :
    bothInv m qi6 qi50 0 ⟨1, 4 % m, 1, 1 % m, 1, 1, 0, 0⟩ := by
  refine ⟨by simp [T_zero], ?_, by simp [T_zero], ?_, by simp, by simp, by simp, by simp⟩
  · rw [T_one]; exact modEq_nat_of_eq_mod rfl
  · rw [T_one]; exact modEq_nat_of_eq_mod rfl

private lemma congSq_of_sum_mod {p qi ans : ℕ} {q : ℤ}
    (_hp : p.Prime) (hcop : Nat.Coprime q.natAbs p) (hq0 : q ≠ 0)
    (hqi : q * (qi : ℤ) ≡ 1 [ZMOD ((p * p : ℕ) : ℤ)])
    (hsum : (ans : ℤ) ≡ ∑ j ∈ Finset.range p, U j * (qi : ℤ) ^ j [ZMOD ((p * p : ℕ) : ℤ)]) :
    CongSq (S0 (q : ℚ) p) (ans : ℚ) p := by
  apply congSq_of_num_modEq hcop hq0
  refine (hsum.mul_left (q ^ (p - 1))).trans ?_
  rw [Finset.mul_sum]
  refine Int.ModEq.sum fun k hk => ?_
  have hkp : k ≤ p - 1 := by have := Finset.mem_range.mp hk; omega
  have hpow_eq : q ^ (p - 1) = q ^ (p - 1 - k) * q ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkp]
  calc q ^ (p - 1) * (U k * (qi : ℤ) ^ k)
      = U k * q ^ (p - 1 - k) * (q * (qi : ℤ)) ^ k := by rw [hpow_eq, mul_pow]; ring
    _ ≡ U k * q ^ (p - 1 - k) * 1 ^ k [ZMOD ((p * p : ℕ) : ℤ)] := (hqi.pow k).mul_left _
    _ = U k * q ^ (p - 1 - k) := by simp

private lemma finish_both {p qi6 qi50 : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (s : BothSt)
    (hs : bothInv (p * p) qi6 qi50 (p - 2) s)
    (hqi6 : (-6 : ℤ) * (qi6 : ℤ) ≡ 1 [ZMOD ((p * p : ℕ) : ℤ)])
    (hqi50 : (-50 : ℤ) * (qi50 : ℤ) ≡ 1 [ZMOD ((p * p : ℕ) : ℤ)])
    (hduality :
      let m := p * p
      let uk0 := (s.v0 * ((s.t0 * s.t0) % m)) % m
      let uk1 := (s.v1 * ((s.t1 * s.t1) % m)) % m
      let f6 := (s.a6 + uk0 * s.qk6 + uk1 * ((s.qk6 * qi6) % m)) % m
      let f50 := (s.a50 + uk0 * s.qk50 + uk1 * ((s.qk50 * qi50) % m)) % m
      (f6 : ℤ) ≡ (if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1) * (f50 : ℤ) [ZMOD ((p * p : ℕ) : ℤ)]) :
    CongSq (S0 (-6) p) ((jacobiSym 3 p : ℚ) * S0 (-50) p) p := by
  set m := p * p
  rcases hs with ⟨hv0, hv1, ht0, ht1, hq6, hq50, ha6, ha50⟩
  have huk0 : ((s.v0 * ((s.t0 * s.t0) % m) % m : ℕ) : ℤ) ≡ U (p - 2) [ZMOD (m : ℤ)] := by
    refine (modEq_nat_of_eq_mod rfl).trans ?_
    have htt : (((s.t0 * s.t0) % m : ℕ) : ℤ) ≡ T (p - 2) 1 (-1) ^ 2 [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; simpa [sq] using ht0.mul ht0
    push_cast; simpa [U] using hv0.mul htt
  have huk1 : ((s.v1 * ((s.t1 * s.t1) % m) % m : ℕ) : ℤ) ≡ U (p - 1) [ZMOD (m : ℤ)] := by
    have hidx : p - 2 + 1 = p - 1 := by omega
    rw [hidx] at hv1 ht1
    refine (modEq_nat_of_eq_mod rfl).trans ?_
    have htt : (((s.t1 * s.t1) % m : ℕ) : ℤ) ≡ T (p - 1) 1 (-1) ^ 2 [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast; simpa [sq] using ht1.mul ht1
    push_cast
    simpa [U] using hv1.mul htt
  have hsplit : Finset.range p = insert (p - 1) (insert (p - 2) (Finset.range (p - 2))) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
  set uk0 := (s.v0 * ((s.t0 * s.t0) % m)) % m
  set uk1 := (s.v1 * ((s.t1 * s.t1) % m)) % m
  set f6 := (s.a6 + uk0 * s.qk6 + uk1 * ((s.qk6 * qi6) % m)) % m
  set f50 := (s.a50 + uk0 * s.qk50 + uk1 * ((s.qk50 * qi50) % m)) % m
  have hf6 : (f6 : ℤ) ≡ ∑ j ∈ Finset.range p, U j * (qi6 : ℤ) ^ j [ZMOD (m : ℤ)] := by
    have hq6_1 : (((s.qk6 * qi6) % m : ℕ) : ℤ) ≡ (qi6 : ℤ) ^ (p - 1) [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
      rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]; exact hq6.mul_right _
    have hrhs : ∑ j ∈ Finset.range p, U j * (qi6 : ℤ) ^ j =
        (∑ j ∈ Finset.range (p - 2), U j * (qi6 : ℤ) ^ j) +
        U (p - 2) * (qi6 : ℤ) ^ (p - 2) + U (p - 1) * (qi6 : ℤ) ^ (p - 1) := by
      rw [show p = (p - 2) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      simp [show p - 2 + 1 = p - 1 by omega]
    rw [hrhs]
    refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
    exact (ha6.add (huk0.mul hq6)).add (huk1.mul hq6_1)
  have hf50 : (f50 : ℤ) ≡ ∑ j ∈ Finset.range p, U j * (qi50 : ℤ) ^ j [ZMOD (m : ℤ)] := by
    have hq50_1 : (((s.qk50 * qi50) % m : ℕ) : ℤ) ≡ (qi50 : ℤ) ^ (p - 1) [ZMOD (m : ℤ)] := by
      refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
      rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]; exact hq50.mul_right _
    have hrhs : ∑ j ∈ Finset.range p, U j * (qi50 : ℤ) ^ j =
        (∑ j ∈ Finset.range (p - 2), U j * (qi50 : ℤ) ^ j) +
        U (p - 2) * (qi50 : ℤ) ^ (p - 2) + U (p - 1) * (qi50 : ℤ) ^ (p - 1) := by
      rw [show p = (p - 2) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      simp [show p - 2 + 1 = p - 1 by omega]
    rw [hrhs]
    refine (modEq_nat_of_eq_mod rfl).trans ?_; push_cast
    exact (ha50.add (huk0.mul hq50)).add (huk1.mul hq50_1)
  have hcop6 : Nat.Coprime (-6 : ℤ).natAbs p := by
    show Nat.Coprime 6 p; rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    rw [show 6 = 2 * 3 by norm_num] at hd
    rcases hp.dvd_mul.mp hd with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by norm_num) h3; omega
  have hcop50 : Nat.Coprime (-50 : ℤ).natAbs p := by
    show Nat.Coprime 50 p; rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
    rw [show 50 = 2 * 5 * 5 by norm_num] at hd
    rcases hp.dvd_mul.mp hd with h25 | h5
    · rcases hp.dvd_mul.mp h25 with h2 | h5
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  have hc6 : CongSq (S0 (-6) p) (f6 : ℚ) p := congSq_of_sum_mod hp hcop6 (by norm_num) hqi6 hf6
  have hc50 : CongSq (S0 (-50) p) (f50 : ℚ) p := congSq_of_sum_mod hp hcop50 (by norm_num) hqi50 hf50
  have hjac : jacobiSym 3 p = if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1 := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have h3 : p % 3 ≠ 0 := by
      intro h; have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
    have hlt12 : p % 12 < 12 := Nat.mod_lt p (by norm_num)
    by_cases h4 : p % 4 = 1
    · rw [recip_one h4, jacobiSym.mod_left p 3, ← Int.natCast_emod]
      have hm3 : p % 3 = p % 12 % 3 := by omega
      rw [hm3]
      interval_cases h12 : p % 12 <;> first | omega | norm_num
    · have h43 : p % 4 = 3 := by omega
      rw [recip_three h43, jacobiSym.mod_left p 3, ← Int.natCast_emod]
      have hm3 : p % 3 = p % 12 % 3 := by omega
      rw [hm3]
      interval_cases h12 : p % 12 <;> first | omega | norm_num
  have hduality_sq : (f6 : ℤ) ≡ jacobiSym 3 p * (f50 : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rw [hjac, sq, ← Nat.cast_mul]
    exact hduality
  have hmid : CongSq (f6 : ℚ) ((jacobiSym 3 p : ℚ) * (f50 : ℚ)) p :=
    congSq_of_modEq (by push_cast; rfl) hduality_sq
  have hmul50 := congSq_mul (jacobiSym 3 p) hc50
  exact congSq_trans hc6 (congSq_trans hmid (congSq_symm hmul50))

private lemma bs_7_0 : bothStep 49 8 48 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [25, 33, 37, 10, 41] = some ⟨23, 6, 11, 41, 36, 48, 14, 2⟩ := by rfl
private lemma ok_7 : CongSq (S0 (-6) 7) ((jacobiSym 3 7 : ℚ) * S0 (-50) 7) 7 := by
  have h0 : bothInv (7 * 7) 8 48 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 7 * 7) _ _ _ _ h0 bs_7_0
  exact finish_both (by norm_num) (by omega) ⟨23, 6, 11, 41, 36, 48, 14, 2⟩ h1 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_11_0 : bothStep 121 20 75 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [61, 81, 91, 97, 101, 52, 106, 27, 109] = some ⟨114, 100, 119, 111, 82, 115, 95, 84⟩ := by rfl
private lemma ok_11 : CongSq (S0 (-6) 11) ((jacobiSym 3 11 : ℚ) * S0 (-50) 11) 11 := by
  have h0 : bothInv (11 * 11) 20 75 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 11 * 11) _ _ _ _ h0 bs_11_0
  exact finish_both (by norm_num) (by omega) ⟨114, 100, 119, 111, 82, 115, 95, 84⟩ h1 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_13_0 : bothStep 169 28 98 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [85, 113, 127, 34, 141, 145, 148, 94, 17, 123, 155] = some ⟨87, 92, 57, 90, 7, 158, 75, 17⟩ := by rfl
private lemma ok_13 : CongSq (S0 (-6) 13) ((jacobiSym 3 13 : ℚ) * S0 (-50) 13) 13 := by
  have h0 : bothInv (13 * 13) 28 98 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 13 * 13) _ _ _ _ h0 bs_13_0
  exact finish_both (by norm_num) (by omega) ⟨87, 92, 57, 90, 7, 158, 75, 17⟩ h1 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_17_0 : bothStep 289 48 52 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [145, 193, 217, 58, 241, 124, 253, 257, 29, 184, 265, 89, 62, 212, 271] = some ⟨113, 16, 282, 220, 28, 188, 175, 91⟩ := by rfl
private lemma ok_17 : CongSq (S0 (-6) 17) ((jacobiSym 3 17 : ℚ) * S0 (-50) 17) 17 := by
  have h0 : bothInv (17 * 17) 48 52 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 17 * 17) _ _ _ _ h0 bs_17_0
  exact finish_both (by norm_num) (by omega) ⟨113, 16, 282, 220, 28, 188, 175, 91⟩ h1 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_19_0 : bothStep 361 60 296 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [181, 241, 271, 289, 301, 258, 316, 321, 325, 197, 331, 250, 129, 337, 158, 85, 341] = some ⟨25, 37, 4, 20, 222, 330, 330, 336⟩ := by rfl
private lemma ok_19 : CongSq (S0 (-6) 19) ((jacobiSym 3 19 : ℚ) * S0 (-50) 19) 19 := by
  have h0 : bothInv (19 * 19) 60 296 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 19 * 19) _ _ _ _ h0 bs_19_0
  exact finish_both (by norm_num) (by omega) ⟨25, 37, 4, 20, 222, 330, 330, 336⟩ h1 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_23_0 : bothStep 529 88 201 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [265, 353, 397, 106, 441, 378, 463, 294, 53, 481, 485, 407, 189, 388, 496, 249, 147, 362] = some ⟨249, 221, 76, 219, 330, 463, 413, 35⟩ := by rfl
private lemma bs_23_1 : bothStep 529 88 201 18 ⟨249, 221, 76, 219, 330, 463, 413, 35⟩ [291, 126, 505] = some ⟨376, 70, 32, 114, 454, 387, 117, 293⟩ := by rfl
private lemma ok_23 : CongSq (S0 (-6) 23) ((jacobiSym 3 23 : ℚ) * S0 (-50) 23) 23 := by
  have h0 : bothInv (23 * 23) 88 201 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 23 * 23) _ _ _ _ h0 bs_23_0
  have h2 := bothStep_sound (by norm_num : 1 < 23 * 23) _ _ _ _ h1 bs_23_1
  exact finish_both (by norm_num) (by omega) ⟨376, 70, 32, 114, 454, 387, 117, 293⟩ h2 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_29_0 : bothStep 841 140 185 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [421, 561, 631, 673, 701, 721, 736, 187, 757, 153, 771, 647, 781, 785, 368, 99, 514, 664] = some ⟨203, 836, 543, 554, 103, 294, 649, 320⟩ := by rfl
private lemma bs_29_1 : bothStep 841 140 185 18 ⟨203, 836, 543, 554, 103, 294, 649, 320⟩ [799, 801, 497, 256, 806, 471, 744, 623, 811] = some ⟨802, 666, 499, 813, 255, 37, 212, 655⟩ := by rfl
private lemma ok_29 : CongSq (S0 (-6) 29) ((jacobiSym 3 29 : ℚ) * S0 (-50) 29) 29 := by
  have h0 : bothInv (29 * 29) 140 185 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 29 * 29) _ _ _ _ h0 bs_29_0
  have h2 := bothStep_sound (by norm_num : 1 < 29 * 29) _ _ _ _ h1 bs_29_1
  exact finish_both (by norm_num) (by omega) ⟨802, 666, 499, 813, 255, 37, 212, 655⟩ h2 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_31_0 : bothStep 961 160 788 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [481, 641, 721, 769, 801, 412, 841, 534, 865, 699, 881, 74, 206, 897, 901, 848, 267, 607] = some ⟨551, 742, 821, 628, 342, 283, 182, 338⟩ := by rfl
private lemma bs_31_1 : bothStep 961 160 788 18 ⟨551, 742, 821, 628, 342, 283, 182, 338⟩ [913, 778, 830, 585, 921, 346, 37, 178, 103, 232, 929] = some ⟨692, 92, 459, 373, 428, 632, 487, 331⟩ := by rfl
private lemma ok_31 : CongSq (S0 (-6) 31) ((jacobiSym 3 31 : ℚ) * S0 (-50) 31) 31 := by
  have h0 : bothInv (31 * 31) 160 788 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 31 * 31) _ _ _ _ h0 bs_31_0
  have h2 := bothStep_sound (by norm_num : 1 < 31 * 31) _ _ _ _ h1 bs_31_1
  exact finish_both (by norm_num) (by omega) ⟨692, 92, 459, 373, 428, 632, 487, 331⟩ h2 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_37_0 : bothStep 1369 228 794 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [685, 913, 1027, 274, 1141, 978, 1198, 1217, 137, 249, 1255, 316, 489, 1004, 599, 1208, 1293, 1297] = some ⟨1149, 650, 1260, 988, 1035, 332, 318, 1281⟩ := by rfl
private lemma bs_37_1 : bothStep 1369 228 794 18 ⟨1149, 650, 1260, 988, 1035, 332, 318, 1281⟩ [753, 326, 809, 1250, 1312, 1150, 158, 862, 929, 1133, 502, 265, 984, 83, 604, 1017, 1331] = some ⟨1320, 1222, 1095, 1294, 105, 394, 634, 123⟩ := by rfl
private lemma ok_37 : CongSq (S0 (-6) 37) ((jacobiSym 3 37 : ℚ) * S0 (-50) 37) 37 := by
  have h0 : bothInv (37 * 37) 228 794 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 37 * 37) _ _ _ _ h0 bs_37_0
  have h2 := bothStep_sound (by norm_num : 1 < 37 * 37) _ _ _ _ h1 bs_37_1
  exact finish_both (by norm_num) (by omega) ⟨1320, 1222, 1095, 1294, 105, 394, 634, 123⟩ h2 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_41_0 : bothStep 1681 280 706 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [841, 1121, 1261, 1345, 1401, 1441, 1471, 934, 1513, 917, 1541, 388, 1561, 1569, 1576, 890, 467, 177] = some ⟨385, 687, 694, 1210, 497, 1024, 844, 1230⟩ := by rfl
private lemma bs_41_1 : bothStep 1681 280 706 18 ⟨385, 687, 694, 1210, 497, 1024, 844, 1230⟩ [1597, 1601, 1299, 804, 1611, 269, 194, 1432, 1621, 58, 1625, 1193, 788, 866, 445, 1633, 1074, 1363] = some ⟨193, 1024, 1209, 1043, 1583, 1313, 363, 597⟩ := by rfl
private lemma bs_41_2 : bothStep 1681 280 706 36 ⟨193, 1024, 1209, 1043, 1583, 1313, 363, 597⟩ [929, 1250, 1639] = some ⟨109, 245, 1468, 616, 732, 278, 1410, 1429⟩ := by rfl
private lemma ok_41 : CongSq (S0 (-6) 41) ((jacobiSym 3 41 : ℚ) * S0 (-50) 41) 41 := by
  have h0 : bothInv (41 * 41) 280 706 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 41 * 41) _ _ _ _ h0 bs_41_0
  have h2 := bothStep_sound (by norm_num : 1 < 41 * 41) _ _ _ _ h1 bs_41_1
  have h3 := bothStep_sound (by norm_num : 1 < 41 * 41) _ _ _ _ h2 bs_41_2
  exact finish_both (by norm_num) (by omega) ⟨109, 245, 1468, 616, 732, 278, 1410, 1429⟩ h3 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_43_0 : bothStep 1849 308 1812 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [925, 1233, 1387, 370, 1541, 1585, 1618, 411, 185, 1681, 1695, 569, 1717, 1356, 809, 1414, 1130, 292] = some ⟨487, 637, 1212, 857, 560, 1162, 36, 1315⟩ := by rfl
private lemma bs_43_1 : bothStep 1849 308 1812 18 ⟨487, 637, 1212, 857, 560, 1162, 36, 1315⟩ [1017, 1761, 1765, 402, 1772, 74, 1209, 137, 1783, 1594, 678, 1014, 1329, 1793, 707, 317, 565, 50] = some ⟨371, 298, 758, 311, 1119, 474, 37, 1171⟩ := by rfl
private lemma bs_43_2 : bothStep 1849 308 1812 36 ⟨371, 298, 758, 311, 1119, 474, 37, 1171⟩ [146, 806, 1433, 451, 1805] = some ⟨917, 816, 748, 1805, 1413, 1326, 1755, 1524⟩ := by rfl
private lemma ok_43 : CongSq (S0 (-6) 43) ((jacobiSym 3 43 : ℚ) * S0 (-50) 43) 43 := by
  have h0 : bothInv (43 * 43) 308 1812 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 43 * 43) _ _ _ _ h0 bs_43_0
  have h2 := bothStep_sound (by norm_num : 1 < 43 * 43) _ _ _ _ h1 bs_43_1
  have h3 := bothStep_sound (by norm_num : 1 < 43 * 43) _ _ _ _ h2 bs_43_2
  exact finish_both (by norm_num) (by omega) ⟨917, 816, 748, 1805, 1413, 1326, 1755, 1524⟩ h3 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_47_0 : bothStep 2209 368 1723 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [1105, 1473, 1657, 442, 1841, 1578, 1933, 491, 221, 1205, 2025, 170, 789, 1620, 2071, 130, 1350, 1744] = some ⟨995, 1473, 490, 1694, 1619, 337, 1832, 1739⟩ := by rfl
private lemma bs_47_1 : bothStep 2209 368 1723 18 ⟨995, 1473, 490, 1694, 1619, 337, 1832, 1739⟩ [1215, 526, 1707, 2113, 2117, 972, 85, 900, 1499, 1752, 810, 1924, 2140, 1138, 65, 1641, 675, 1612] = some ⟨156, 1188, 947, 1331, 1287, 910, 1203, 2091⟩ := by rfl
private lemma bs_47_2 : bothStep 2209 368 1723 36 ⟨156, 1188, 947, 1331, 1287, 910, 1203, 2091⟩ [872, 793, 1712, 1778, 263, 411, 1958, 540, 2161] = some ⟨1567, 283, 545, 422, 41, 1454, 1383, 2197⟩ := by rfl
private lemma ok_47 : CongSq (S0 (-6) 47) ((jacobiSym 3 47 : ℚ) * S0 (-50) 47) 47 := by
  have h0 : bothInv (47 * 47) 368 1723 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 47 * 47) _ _ _ _ h0 bs_47_0
  have h2 := bothStep_sound (by norm_num : 1 < 47 * 47) _ _ _ _ h1 bs_47_1
  have h3 := bothStep_sound (by norm_num : 1 < 47 * 47) _ _ _ _ h2 bs_47_2
  exact finish_both (by norm_num) (by omega) ⟨1567, 283, 545, 422, 41, 1454, 1383, 2197⟩ h3 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_53_0 : bothStep 2809 468 2191 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [1405, 1873, 2107, 562, 2341, 1204, 2458, 2497, 281, 2043, 2575, 2593, 602, 2060, 1229, 661, 2653, 1922] = some ⟨661, 867, 1715, 2024, 947, 64, 1460, 1095⟩ := by rfl
private lemma bs_53_1 : bothStep 2809 468 2191 18 ⟨661, 867, 1715, 2024, 947, 64, 1460, 1095⟩ [1545, 2274, 2426, 1832, 2692, 1236, 2701, 2705, 301, 2131, 1030, 1178, 2019, 681, 1735, 2488, 2731, 1898] = some ⟨705, 2570, 277, 243, 738, 1287, 1837, 877⟩ := by rfl
private lemma bs_53_2 : bothStep 2809 468 2191 36 ⟨705, 2570, 277, 243, 738, 1287, 1837, 877⟩ [961, 2737, 2177, 2672, 1137, 196, 1213, 1623, 916, 1793, 1346, 172, 618, 2093, 2755] = some ⟨35, 2808, 2671, 2013, 1902, 1858, 73, 18⟩ := by rfl
private lemma ok_53 : CongSq (S0 (-6) 53) ((jacobiSym 3 53 : ℚ) * S0 (-50) 53) 53 := by
  have h0 : bothInv (53 * 53) 468 2191 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 53 * 53) _ _ _ _ h0 bs_53_0
  have h2 := bothStep_sound (by norm_num : 1 < 53 * 53) _ _ _ _ h1 bs_53_1
  have h3 := bothStep_sound (by norm_num : 1 < 53 * 53) _ _ _ _ h2 bs_53_2
  exact finish_both (by norm_num) (by omega) ⟨35, 2808, 2671, 2013, 1902, 1858, 73, 18⟩ h3 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_59_0 : bothStep 3481 580 1462 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [1741, 2321, 2611, 2785, 2901, 1492, 3046, 1934, 3133, 633, 3191, 2410, 746, 3249, 1523, 2662, 967, 2565] = some ⟨1035, 1428, 412, 34, 2440, 1549, 2033, 2158⟩ := by rfl
private lemma bs_59_1 : bothStep 3481 580 1462 18 ⟨1035, 1428, 412, 34, 2440, 1549, 2033, 2158⟩ [3307, 2818, 2057, 3027, 3336, 557, 1205, 1805, 373, 3361, 3365, 2695, 2502, 211, 1331, 2387, 2224, 1129] = some ⟨61, 1920, 77, 1424, 1090, 992, 2463, 259⟩ := by rfl
private lemma bs_59_2 : bothStep 3481 580 1462 36 ⟨61, 1920, 77, 1424, 1090, 992, 2463, 259⟩ [3023, 3124, 3394, 2632, 1409, 1781, 2769, 1083, 3254, 2296, 1668, 1705, 2019, 3208, 2343, 1642, 2643, 1519] = some ⟨1671, 85, 2343, 3278, 116, 1487, 2860, 3096⟩ := by rfl
private lemma bs_59_3 : bothStep 3481 580 1462 54 ⟨1671, 85, 2343, 3278, 116, 1487, 2860, 3096⟩ [1927, 855, 3421] = some ⟨787, 2361, 3434, 3246, 3416, 1602, 2175, 3048⟩ := by rfl
private lemma ok_59 : CongSq (S0 (-6) 59) ((jacobiSym 3 59 : ℚ) * S0 (-50) 59) 59 := by
  have h0 : bothInv (59 * 59) 580 1462 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 59 * 59) _ _ _ _ h0 bs_59_0
  have h2 := bothStep_sound (by norm_num : 1 < 59 * 59) _ _ _ _ h1 bs_59_1
  have h3 := bothStep_sound (by norm_num : 1 < 59 * 59) _ _ _ _ h2 bs_59_2
  have h4 := bothStep_sound (by norm_num : 1 < 59 * 59) _ _ _ _ h3 bs_59_3
  exact finish_both (by norm_num) (by omega) ⟨787, 2361, 3434, 3246, 3416, 1602, 2175, 3048⟩ h4 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_61_0 : bothStep 3721 620 2307 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [1861, 2481, 2791, 2977, 3101, 2658, 3256, 827, 3349, 2368, 3411, 1145, 1329, 3473, 1628, 1970, 2274, 2546] = some ⟨607, 683, 1497, 2789, 2786, 3537, 2760, 846⟩ := by rfl
private lemma bs_61_1 : bothStep 3721 620 2307 18 ⟨607, 683, 1497, 2789, 2786, 3537, 2760, 846⟩ [3535, 886, 1184, 2265, 3566, 2828, 2433, 1516, 2525, 2053, 3597, 3601, 814, 3270, 985, 2020, 1137, 704] = some ⟨504, 1900, 1235, 573, 3511, 367, 2037, 3097⟩ := by rfl
private lemma bs_61_2 : bothStep 3721 620 2307 36 ⟨504, 1900, 1235, 573, 3511, 367, 2037, 3097⟩ [1273, 1622, 3628, 3358, 443, 2423, 592, 2398, 2993, 3246, 1783, 2506, 1414, 1897, 3077, 1685, 758, 1962] = some ⟨601, 1139, 2370, 3578, 2858, 3171, 524, 2263⟩ := by rfl
private lemma bs_61_3 : bothStep 3721 620 2307 54 ⟨601, 1139, 2370, 3578, 2858, 3171, 524, 2263⟩ [3123, 2089, 2887, 2775, 3659] = some ⟨773, 2319, 171, 855, 3044, 2939, 1815, 877⟩ := by rfl
private lemma ok_61 : CongSq (S0 (-6) 61) ((jacobiSym 3 61 : ℚ) * S0 (-50) 61) 61 := by
  have h0 : bothInv (61 * 61) 620 2307 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 61 * 61) _ _ _ _ h0 bs_61_0
  have h2 := bothStep_sound (by norm_num : 1 < 61 * 61) _ _ _ _ h1 bs_61_1
  have h3 := bothStep_sound (by norm_num : 1 < 61 * 61) _ _ _ _ h2 bs_61_2
  have h4 := bothStep_sound (by norm_num : 1 < 61 * 61) _ _ _ _ h3 bs_61_3
  exact finish_both (by norm_num) (by omega) ⟨773, 2319, 171, 855, 3044, 2939, 1815, 877⟩ h4 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_67_0 : bothStep 4489 748 808 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [2245, 2993, 3367, 898, 3741, 1924, 3928, 2494, 449, 4081, 4115, 1036, 962, 3292, 1964, 4225, 1247, 3544] = some ⟨2627, 3820, 3141, 4455, 801, 4280, 2907, 1520⟩ := by rfl
private lemma bs_67_1 : bothStep 4489 748 808 18 ⟨2627, 3820, 3141, 4455, 801, 4280, 2907, 1520⟩ [2469, 3634, 4285, 3318, 4302, 2873, 518, 3824, 481, 774, 1646, 3765, 982, 4353, 4357, 3976, 2868, 364] = some ⟨3758, 1260, 1266, 942, 4163, 3280, 2812, 439⟩ := by rfl
private lemma bs_67_2 : bothStep 4489 748 808 36 ⟨3758, 1260, 1266, 942, 4163, 3280, 2812, 439⟩ [1772, 3338, 3479, 219, 1817, 522, 4387, 4090, 1659, 4298, 2151, 2840, 3681, 4401, 259, 847, 1912, 1714] = some ⟨2745, 1957, 151, 2012, 3725, 1297, 522, 2505⟩ := by rfl
private lemma bs_67_3 : bothStep 4489 748 808 54 ⟨2745, 1957, 151, 2012, 3725, 1297, 522, 2505⟩ [2485, 4174, 387, 3576, 823, 1619, 4127, 4204, 491, 1105, 4421] = some ⟨625, 1741, 2050, 1138, 1066, 1357, 3349, 3681⟩ := by rfl
private lemma ok_67 : CongSq (S0 (-6) 67) ((jacobiSym 3 67 : ℚ) * S0 (-50) 67) 67 := by
  have h0 : bothInv (67 * 67) 748 808 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 67 * 67) _ _ _ _ h0 bs_67_0
  have h2 := bothStep_sound (by norm_num : 1 < 67 * 67) _ _ _ _ h1 bs_67_1
  have h3 := bothStep_sound (by norm_num : 1 < 67 * 67) _ _ _ _ h2 bs_67_2
  have h4 := bothStep_sound (by norm_num : 1 < 67 * 67) _ _ _ _ h3 bs_67_3
  exact finish_both (by norm_num) (by omega) ⟨625, 1741, 2050, 1138, 1066, 1357, 3349, 3681⟩ h4 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_71_0 : bothStep 5041 840 1109 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [2521, 3361, 3781, 4033, 4201, 4321, 4411, 4481, 4537, 3208, 4621, 3490, 4681, 4705, 4726, 4448, 4761, 796] = some ⟨548, 2996, 2475, 2767, 1009, 1904, 1201, 2544⟩ := by rfl
private lemma bs_71_1 : bothStep 5041 840 1109 18 ⟨548, 2996, 2475, 2767, 1009, 1904, 1201, 2544⟩ [4789, 4801, 1604, 3726, 4831, 2823, 1745, 3174, 4861, 1043, 4873, 2114, 2363, 4430, 2224, 4897, 4901, 545] = some ⟨4551, 3973, 719, 2801, 4840, 737, 893, 1347⟩ := by rfl
private lemma bs_71_2 : bothStep 5041 840 1109 36 ⟨4551, 3973, 719, 2801, 4840, 737, 893, 1347⟩ [398, 4524, 4915, 2582, 4921, 3517, 802, 4929, 1863, 4612, 4936, 4218, 3932, 3163, 3393, 4185, 1587, 2658] = some ⟨315, 1167, 4998, 2181, 3872, 1850, 1733, 706⟩ := by rfl
private lemma bs_71_3 : bothStep 5041 840 1109 54 ⟨315, 1167, 4998, 2181, 3872, 1850, 1733, 706⟩ [4951, 3626, 3042, 2905, 4957, 2066, 1057, 4961, 3702, 698, 2215, 3461, 1112, 1242, 4969] = some ⟨3290, 4829, 3820, 3977, 4396, 21, 746, 3100⟩ := by rfl
private lemma ok_71 : CongSq (S0 (-6) 71) ((jacobiSym 3 71 : ℚ) * S0 (-50) 71) 71 := by
  have h0 : bothInv (71 * 71) 840 1109 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 71 * 71) _ _ _ _ h0 bs_71_0
  have h2 := bothStep_sound (by norm_num : 1 < 71 * 71) _ _ _ _ h1 bs_71_1
  have h3 := bothStep_sound (by norm_num : 1 < 71 * 71) _ _ _ _ h2 bs_71_2
  have h4 := bothStep_sound (by norm_num : 1 < 71 * 71) _ _ _ _ h3 bs_71_3
  exact finish_both (by norm_num) (by omega) ⟨3290, 4829, 3820, 3977, 4396, 21, 746, 3100⟩ h4 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_73_0 : bothStep 5329 888 2025 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [2665, 3553, 3997, 1066, 4441, 2284, 4663, 4737, 533, 969, 4885, 410, 1142, 3908, 4996, 627, 5033, 561] = some ⟨2777, 2216, 4062, 4636, 4160, 4890, 3314, 1011⟩ := by rfl
private lemma bs_73_1 : bothStep 5329 888 2025 18 ⟨2777, 2216, 4062, 4636, 4160, 4890, 3314, 1011⟩ [2931, 4314, 3149, 2317, 5107, 1279, 205, 1579, 571, 4594, 1954, 3610, 2498, 323, 2978, 4720, 5181, 5185] = some ⟨3863, 4877, 2, 4445, 2337, 877, 1747, 759⟩ := by rfl
private lemma bs_73_2 : bothStep 5329 888 2025 36 ⟨3863, 4877, 2, 4445, 2337, 877, 1747, 759⟩ [2945, 1913, 4130, 130, 2157, 3594, 4239, 3079, 3823, 1474, 5218, 4894, 3304, 209, 2767, 4223, 3454, 4457] = some ⟨3136, 5056, 612, 1043, 1824, 4014, 4156, 5211⟩ := by rfl
private lemma bs_73_3 : bothStep 5329 888 2025 54 ⟨3136, 5056, 612, 1043, 1824, 4014, 4156, 5211⟩ [2950, 187, 2297, 2800, 977, 3145, 1805, 1438, 1249, 82, 2826, 1034, 1489, 4325, 2360, 3978, 5255] = some ⟨4210, 1972, 3168, 5036, 3936, 2943, 148, 1922⟩ := by rfl
private lemma ok_73 : CongSq (S0 (-6) 73) ((jacobiSym 3 73 : ℚ) * S0 (-50) 73) 73 := by
  have h0 : bothInv (73 * 73) 888 2025 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 73 * 73) _ _ _ _ h0 bs_73_0
  have h2 := bothStep_sound (by norm_num : 1 < 73 * 73) _ _ _ _ h1 bs_73_1
  have h3 := bothStep_sound (by norm_num : 1 < 73 * 73) _ _ _ _ h2 bs_73_2
  have h4 := bothStep_sound (by norm_num : 1 < 73 * 73) _ _ _ _ h3 bs_73_3
  exact finish_both (by norm_num) (by omega) ⟨4210, 1972, 3168, 5036, 3936, 2943, 148, 1922⟩ h4 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_79_0 : bothStep 6241 1040 1373 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [3121, 4161, 4681, 4993, 5201, 4458, 5461, 1387, 5617, 4539, 5721, 5761, 2229, 5825, 5851, 2937, 3814, 657] = some ⟨2494, 2155, 4885, 2275, 6172, 2961, 3026, 4866⟩ := by rfl
private lemma bs_79_1 : bothStep 6241 1040 1373 18 ⟨2494, 2155, 4885, 2275, 6172, 2961, 3026, 4866⟩ [5929, 1486, 5390, 5427, 5981, 3495, 6001, 4623, 4235, 5165, 6033, 604, 6046, 1513, 4589, 3388, 1907, 5735] = some ⟨2881, 1391, 20, 1242, 4761, 5157, 1828, 1565⟩ := by rfl
private lemma bs_79_2 : bothStep 6241 1040 1373 36 ⟨2881, 1391, 20, 1242, 4761, 5157, 1828, 1565⟩ [3449, 6081, 6085, 1370, 743, 1016, 2695, 4022, 5834, 4382, 6111, 2420, 4868, 979, 6121, 5770, 5432, 2156] = some ⟨2381, 3539, 3194, 4978, 2264, 4391, 3253, 3547⟩ := by rfl
private lemma bs_79_3 : bothStep 6241 1040 1373 54 ⟨2381, 3539, 3194, 4978, 2264, 4391, 3253, 3547⟩ [5238, 219, 5703, 5289, 6137, 1637, 302, 4656, 3023, 6145, 3877, 1863, 5415, 1809, 1694, 5362, 4074, 171] = some ⟨5938, 5928, 1954, 1916, 6050, 1748, 3658, 5686⟩ := by rfl
private lemma bs_79_4 : bothStep 6241 1040 1373 72 ⟨5938, 5928, 1954, 1916, 6050, 1748, 3658, 5686⟩ [5988, 1165, 4845, 1540, 6161] = some ⟨5635, 4265, 1517, 1344, 3391, 3426, 2491, 3134⟩ := by rfl
private lemma ok_79 : CongSq (S0 (-6) 79) ((jacobiSym 3 79 : ℚ) * S0 (-50) 79) 79 := by
  have h0 : bothInv (79 * 79) 1040 1373 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 79 * 79) _ _ _ _ h0 bs_79_0
  have h2 := bothStep_sound (by norm_num : 1 < 79 * 79) _ _ _ _ h1 bs_79_1
  have h3 := bothStep_sound (by norm_num : 1 < 79 * 79) _ _ _ _ h2 bs_79_2
  have h4 := bothStep_sound (by norm_num : 1 < 79 * 79) _ _ _ _ h3 bs_79_3
  have h5 := bothStep_sound (by norm_num : 1 < 79 * 79) _ _ _ _ h4 bs_79_4
  exact finish_both (by norm_num) (by omega) ⟨5635, 4265, 1517, 1344, 3391, 3426, 2491, 3134⟩ h5 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_83_0 : bothStep 6889 1148 1240 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [3445, 4593, 5167, 1378, 5741, 5905, 6028, 1531, 689, 4384, 6315, 530, 6397, 5052, 3014, 1621, 4210, 4351] = some ⟨73, 6523, 6521, 230, 3673, 5443, 523, 787⟩ := by rfl
private lemma bs_83_1 : bothStep 6889 1148 1240 18 ⟨73, 6523, 6521, 230, 3673, 5443, 523, 787⟩ [3789, 6561, 2192, 6290, 6602, 4409, 265, 5103, 6643, 2138, 2526, 4889, 1507, 6054, 4255, 1181, 2105, 3910] = some ⟨2122, 5657, 4373, 5160, 2267, 3549, 1142, 2691⟩ := by rfl
private lemma bs_83_2 : bothStep 6889 1148 1240 36 ⟨2122, 5657, 4373, 5160, 2267, 3549, 1142, 2691⟩ [5620, 2473, 5339, 6721, 6725, 3044, 1096, 1684, 3145, 5863, 3301, 3796, 5649, 5133, 3577, 130, 5996, 6388] = some ⟨1039, 3365, 1222, 4390, 4779, 451, 199, 2417⟩ := by rfl
private lemma bs_83_3 : bothStep 6889 1148 1240 54 ⟨1039, 3365, 1222, 4390, 4779, 451, 199, 2417⟩ [6766, 6043, 1069, 4437, 1263, 5195, 5889, 2187, 4198, 106, 3027, 2879, 5572, 4393, 4035, 3396, 4497, 2548] = some ⟨1521, 1861, 3264, 4580, 95, 2309, 4876, 787⟩ := by rfl
private lemma bs_83_4 : bothStep 6889 1148 1240 72 ⟨1521, 1861, 3264, 4580, 95, 2309, 4876, 787⟩ [1955, 3766, 2810, 5547, 4681, 6453, 6114, 1701, 6805] = some ⟨4842, 748, 3934, 5726, 658, 2938, 1091, 6107⟩ := by rfl
private lemma ok_83 : CongSq (S0 (-6) 83) ((jacobiSym 3 83 : ℚ) * S0 (-50) 83) 83 := by
  have h0 : bothInv (83 * 83) 1148 1240 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 83 * 83) _ _ _ _ h0 bs_83_0
  have h2 := bothStep_sound (by norm_num : 1 < 83 * 83) _ _ _ _ h1 bs_83_1
  have h3 := bothStep_sound (by norm_num : 1 < 83 * 83) _ _ _ _ h2 bs_83_2
  have h4 := bothStep_sound (by norm_num : 1 < 83 * 83) _ _ _ _ h3 bs_83_3
  have h5 := bothStep_sound (by norm_num : 1 < 83 * 83) _ _ _ _ h4 bs_83_4
  exact finish_both (by norm_num) (by omega) ⟨4842, 748, 3934, 5726, 658, 2938, 1091, 6107⟩ h5 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_89_0 : bothStep 7921 1320 4911 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [3961, 5281, 5941, 6337, 6601, 5658, 6931, 7041, 7129, 7201, 7261, 1828, 2829, 7393, 7426, 466, 7481, 4169] = some ⟨922, 1223, 1053, 7065, 4263, 5849, 3330, 7160⟩ := by rfl
private lemma bs_89_1 : bothStep 7921 1320 4911 18 ⟨922, 1223, 1053, 7065, 4263, 5849, 3330, 7160⟩ [7525, 1886, 7561, 1722, 7591, 6020, 914, 2347, 5375, 1912, 7657, 7410, 3713, 7681, 233, 4300, 7701, 2569] = some ⟨1870, 3221, 2855, 136, 2395, 2, 526, 3469⟩ := by rfl
private lemma bs_89_2 : bothStep 7921 1320 4911 36 ⟨1870, 3221, 2855, 136, 2395, 2, 526, 3469⟩ [6045, 5890, 7723, 966, 943, 3500, 7741, 7745, 861, 2528, 7756, 4203, 3010, 5436, 457, 1644, 5134, 7777] = some ⟨1703, 3390, 4277, 1861, 7637, 3777, 7149, 4307⟩ := by rfl
private lemma bs_89_3 : bothStep 7921 1320 4911 54 ⟨1703, 3390, 4277, 1861, 7637, 3777, 7149, 4307⟩ [6648, 4030, 956, 7384, 7789, 4415, 3705, 3269, 5817, 3534, 7801, 6857, 4077, 574, 2150, 6136, 7811, 7704] = some ⟨1539, 6880, 501, 3385, 1221, 4, 348, 7743⟩ := by rfl
private lemma bs_89_4 : bothStep 7921 1320 4911 72 ⟨1539, 6880, 501, 3385, 1221, 4, 348, 7743⟩ [5245, 4647, 6983, 5555, 2945, 1504, 7822, 6063, 483, 5058, 4432, 6430, 1750, 5918, 7831] = some ⟨5755, 1245, 1353, 6765, 172, 4489, 7416, 4516⟩ := by rfl
private lemma ok_89 : CongSq (S0 (-6) 89) ((jacobiSym 3 89 : ℚ) * S0 (-50) 89) 89 := by
  have h0 : bothInv (89 * 89) 1320 4911 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 89 * 89) _ _ _ _ h0 bs_89_0
  have h2 := bothStep_sound (by norm_num : 1 < 89 * 89) _ _ _ _ h1 bs_89_1
  have h3 := bothStep_sound (by norm_num : 1 < 89 * 89) _ _ _ _ h2 bs_89_2
  have h4 := bothStep_sound (by norm_num : 1 < 89 * 89) _ _ _ _ h3 bs_89_3
  have h5 := bothStep_sound (by norm_num : 1 < 89 * 89) _ _ _ _ h4 bs_89_4
  exact finish_both (by norm_num) (by omega) ⟨5755, 1245, 1353, 6765, 172, 4489, 7416, 4516⟩ h5 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_97_0 : bothStep 9409 1568 7339 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [4705, 6273, 7057, 1882, 7841, 8065, 8233, 2091, 941, 6843, 8625, 6514, 8737, 6900, 8821, 1107, 5750, 6933] = some ⟨7201, 4225, 482, 722, 1163, 798, 1729, 4246⟩ := by rfl
private lemma bs_97_1 : bothStep 9409 1568 7339 18 ⟨7201, 4225, 482, 722, 1163, 798, 1729, 4246⟩ [5175, 8961, 8126, 4500, 9017, 4140, 3257, 697, 9073, 6489, 3450, 8802, 9115, 2281, 5258, 1613, 2875, 2543] = some ⟨2107, 3063, 2270, 3266, 7082, 6401, 4740, 9319⟩ := by rfl
private lemma bs_97_2 : bothStep 9409 1568 7339 36 ⟨2107, 3063, 2270, 3266, 7082, 6401, 4740, 9319⟩ [8171, 8444, 7292, 459, 9185, 5908, 4063, 2300, 2250, 5205, 9213, 9217, 2070, 369, 6333, 3018, 5053, 7014] = some ⟨2258, 715, 390, 3770, 3491, 8320, 1892, 166⟩ := by rfl
private lemma bs_97_3 : bothStep 9409 1568 7339 54 ⟨2258, 715, 390, 3770, 3491, 8320, 1892, 166⟩ [9241, 2311, 7949, 6379, 1725, 617, 4401, 2987, 9262, 8830, 5845, 4213, 2629, 1500, 5511, 3048, 6142, 8249] = some ⟨6499, 4140, 8273, 9344, 4754, 6015, 1798, 2986⟩ := by rfl
private lemma bs_97_4 : bothStep 9409 1568 7339 72 ⟨6499, 4140, 8273, 9344, 4754, 6015, 1798, 2986⟩ [5976, 1380, 8790, 5010, 4222, 8218, 3646, 6505, 4934, 5328, 9297, 3985, 2954, 2163, 6736, 6026, 1150, 4963] = some ⟨5886, 6578, 2044, 1533, 5819, 1380, 2596, 701⟩ := by rfl
private lemma bs_97_5 : bothStep 9409 1568 7339 90 ⟨5886, 6578, 2044, 1533, 5819, 1380, 2596, 701⟩ [1125, 2934, 7307, 7032, 9311] = some ⟨9280, 9022, 1125, 5431, 9015, 6740, 3235, 6046⟩ := by rfl
private lemma ok_97 : CongSq (S0 (-6) 97) ((jacobiSym 3 97 : ℚ) * S0 (-50) 97) 97 := by
  have h0 : bothInv (97 * 97) 1568 7339 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 97 * 97) _ _ _ _ h0 bs_97_0
  have h2 := bothStep_sound (by norm_num : 1 < 97 * 97) _ _ _ _ h1 bs_97_1
  have h3 := bothStep_sound (by norm_num : 1 < 97 * 97) _ _ _ _ h2 bs_97_2
  have h4 := bothStep_sound (by norm_num : 1 < 97 * 97) _ _ _ _ h3 bs_97_3
  have h5 := bothStep_sound (by norm_num : 1 < 97 * 97) _ _ _ _ h4 bs_97_4
  have h6 := bothStep_sound (by norm_num : 1 < 97 * 97) _ _ _ _ h5 bs_97_5
  exact finish_both (by norm_num) (by omega) ⟨9280, 9022, 1125, 5431, 9015, 6740, 3235, 6046⟩ h6 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_101_0 : bothStep 10201 1700 204 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [5101, 6801, 7651, 8161, 8501, 4372, 8926, 2267, 9181, 7419, 9351, 7847, 2186, 9521, 4463, 9601, 6234, 5369] = some ⟨2313, 5408, 9701, 6456, 8015, 4392, 7969, 5320⟩ := by rfl
private lemma bs_101_1 : bothStep 10201 1700 204 18 ⟨2313, 5408, 9701, 6456, 8015, 4392, 7969, 5320⟩ [9691, 8258, 8810, 9314, 9776, 9793, 9024, 4156, 1093, 8794, 9861, 4936, 7332, 2473, 9901, 6995, 3117, 7444] = some ⟨7991, 1609, 6504, 9273, 4528, 9774, 62, 9463⟩ := by rfl
private lemma bs_101_2 : bothStep 10201 1700 204 36 ⟨7991, 1609, 6504, 9273, 4528, 9774, 62, 9463⟩ [7785, 6016, 9946, 8957, 4129, 7117, 4405, 6574, 4657, 4992, 4888, 7911, 9997, 10001, 4512, 6929, 2078, 3524] = some ⟨1178, 7988, 4141, 8450, 6963, 1600, 7558, 5599⟩ := by rfl
private lemma bs_101_3 : bothStep 10201 1700 204 54 ⟨1178, 7988, 4141, 8450, 6963, 1600, 7558, 5599⟩ [5647, 5190, 4397, 1729, 10031, 2174, 2468, 6153, 3666, 7690, 6337, 9592, 10051, 6505, 8598, 4885, 6659, 6987] = some ⟨8897, 7590, 561, 9813, 8975, 8912, 4411, 5982⟩ := by rfl
private lemma bs_101_4 : bothStep 10201 1700 204 72 ⟨8897, 7590, 561, 9813, 8975, 8912, 4411, 5982⟩ [3722, 10065, 8993, 6889, 3008, 9168, 4973, 8186, 9579, 6391, 7165, 10081, 8659, 9732, 7303, 6304, 3287, 1121] = some ⟨9970, 2326, 10015, 3431, 7374, 267, 7431, 9669⟩ := by rfl
private lemma bs_101_5 : bothStep 10201 1700 204 90 ⟨9970, 2326, 10015, 3431, 7374, 267, 7431, 9669⟩ [7429, 8446, 2496, 3114, 2444, 631, 9056, 7625, 10099] = some ⟨5218, 5251, 5333, 6263, 5246, 9646, 5644, 9145⟩ := by rfl
private lemma ok_101 : CongSq (S0 (-6) 101) ((jacobiSym 3 101 : ℚ) * S0 (-50) 101) 101 := by
  have h0 : bothInv (101 * 101) 1700 204 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 101 * 101) _ _ _ _ h0 bs_101_0
  have h2 := bothStep_sound (by norm_num : 1 < 101 * 101) _ _ _ _ h1 bs_101_1
  have h3 := bothStep_sound (by norm_num : 1 < 101 * 101) _ _ _ _ h2 bs_101_2
  have h4 := bothStep_sound (by norm_num : 1 < 101 * 101) _ _ _ _ h3 bs_101_3
  have h5 := bothStep_sound (by norm_num : 1 < 101 * 101) _ _ _ _ h4 bs_101_4
  have h6 := bothStep_sound (by norm_num : 1 < 101 * 101) _ _ _ _ h5 bs_101_5
  exact finish_both (by norm_num) (by omega) ⟨5218, 5251, 5333, 6263, 5246, 9646, 5644, 9145⟩ h6 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_103_0 : bothStep 10609 1768 8275 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [5305, 7073, 7957, 2122, 8841, 7578, 9283, 5894, 1061, 1929, 9725, 9793, 3789, 7780, 9946, 9985, 2947, 4467] = some ⟨4067, 1349, 10518, 8495, 8095, 8752, 4338, 1446⟩ := by rfl
private lemma bs_103_1 : bothStep 10609 1768 8275 18 ⟨4067, 1349, 10518, 8495, 8095, 8752, 4338, 1446⟩ [5835, 2526, 6269, 8764, 10167, 4668, 10201, 5501, 7199, 2195, 3890, 7529, 4973, 643, 10297, 7881, 6778, 7455] = some ⟨7326, 4024, 3730, 3198, 7841, 524, 7238, 6611⟩ := by rfl
private lemma bs_103_2 : bothStep 10609 1768 8275 36 ⟨7326, 4024, 3730, 3198, 7841, 524, 7238, 6611⟩ [7538, 10337, 8222, 9574, 1263, 4441, 8439, 9666, 4382, 6546, 10388, 10176, 2334, 10401, 10405, 9408, 8055, 8873] = some ⟨4304, 2473, 8983, 2601, 9857, 2960, 9506, 796⟩ := by rfl
private lemma bs_103_3 : bothStep 10609 1768 8275 54 ⟨4304, 2473, 8983, 2601, 9857, 2960, 9506, 796⟩ [8904, 1489, 6402, 7732, 1945, 8522, 9069, 842, 7791, 8324, 5626, 5067, 10453, 9994, 9245, 3885, 3389, 436] = some ⟨5020, 7598, 2828, 4579, 2126, 9351, 34, 4371⟩ := by rfl
private lemma bs_103_4 : bothStep 10609 1768 8275 72 ⟨5020, 7598, 2828, 4579, 2126, 9351, 34, 4371⟩ [9032, 1556, 3769, 9369, 10473, 3223, 4111, 5370, 4787, 9203, 5936, 1997, 7525, 4268, 9524, 10013, 4833, 1399] = some ⟨4100, 5171, 3826, 4346, 2172, 2126, 371, 5625⟩ := by rfl
private lemma bs_103_5 : bothStep 10609 1768 8275 90 ⟨4100, 5171, 3826, 4346, 2172, 2126, 371, 5625⟩ [2191, 6046, 3273, 5137, 5194, 3828, 5088, 7287, 1167, 2626, 10505] = some ⟨240, 514, 4161, 9990, 2878, 1495, 1730, 952⟩ := by rfl
private lemma ok_103 : CongSq (S0 (-6) 103) ((jacobiSym 3 103 : ℚ) * S0 (-50) 103) 103 := by
  have h0 : bothInv (103 * 103) 1768 8275 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 103 * 103) _ _ _ _ h0 bs_103_0
  have h2 := bothStep_sound (by norm_num : 1 < 103 * 103) _ _ _ _ h1 bs_103_1
  have h3 := bothStep_sound (by norm_num : 1 < 103 * 103) _ _ _ _ h2 bs_103_2
  have h4 := bothStep_sound (by norm_num : 1 < 103 * 103) _ _ _ _ h3 bs_103_3
  have h5 := bothStep_sound (by norm_num : 1 < 103 * 103) _ _ _ _ h4 bs_103_4
  have h6 := bothStep_sound (by norm_num : 1 < 103 * 103) _ _ _ _ h5 bs_103_5
  exact finish_both (by norm_num) (by omega) ⟨240, 514, 4161, 9990, 2878, 1495, 1730, 952⟩ h6 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_107_0 : bothStep 11449 1908 11220 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [5725, 7633, 8587, 2290, 9541, 8178, 10018, 10177, 1145, 6245, 10495, 8807, 4089, 8396, 5009, 1347, 10813, 7231] = some ⟨7920, 869, 2647, 10797, 1600, 10626, 8351, 72⟩ := by rfl
private lemma bs_107_1 : bothStep 11449 1908 11220 18 ⟨7920, 869, 2647, 10797, 1600, 10626, 8351, 72⟩ [6297, 2726, 8847, 6969, 10972, 458, 10128, 11025, 7769, 1974, 4198, 1108, 8229, 5898, 6398, 8505, 11131, 9283] = some ⟨7125, 8938, 7570, 9600, 6873, 1838, 6708, 1073⟩ := by rfl
private lemma bs_107_2 : bothStep 11449 1908 11220 36 ⟨7125, 8938, 7570, 9600, 6873, 1838, 6708, 1073⟩ [9340, 6752, 8873, 1117, 1363, 10384, 10148, 6615, 9209, 1218, 5486, 6075, 229, 449, 5064, 11233, 11237, 1249] = some ⟨5972, 1015, 2825, 5346, 5760, 10043, 8173, 1865⟩ := by rfl
private lemma bs_107_3 : bothStep 11449 1908 11220 54 ⟨5972, 1015, 2825, 5346, 5760, 10043, 8173, 1865⟩ [9609, 10043, 987, 7568, 2099, 8446, 554, 4725, 9839, 6341, 2949, 7177, 3199, 2323, 9977, 10804, 11290, 10508] = some ⟨4246, 8375, 2805, 5052, 11004, 789, 6117, 2613⟩ := by rfl
private lemma bs_107_4 : bothStep 11449 1908 11220 72 ⟨4246, 8375, 2805, 5052, 11004, 789, 6117, 2613⟩ [10366, 3969, 4670, 9070, 3376, 9565, 10161, 3675, 6283, 6897, 6406, 4849, 5192, 658, 5074, 8233, 9032, 9436] = some ⟨6887, 4902, 9978, 3464, 9287, 3246, 9389, 3346⟩ := by rfl
private lemma bs_107_5 : bothStep 11449 1908 11220 90 ⟨6887, 4902, 9978, 3464, 9287, 3246, 9389, 3346⟩ [10329, 8002, 609, 3736, 2743, 3777, 8762, 1966, 5839, 1587, 5949, 5002, 2532, 2835, 11341] = some ⟨6884, 9203, 6484, 9308, 2562, 11185, 1360, 1907⟩ := by rfl
private lemma ok_107 : CongSq (S0 (-6) 107) ((jacobiSym 3 107 : ℚ) * S0 (-50) 107) 107 := by
  have h0 : bothInv (107 * 107) 1908 11220 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 107 * 107) _ _ _ _ h0 bs_107_0
  have h2 := bothStep_sound (by norm_num : 1 < 107 * 107) _ _ _ _ h1 bs_107_1
  have h3 := bothStep_sound (by norm_num : 1 < 107 * 107) _ _ _ _ h2 bs_107_2
  have h4 := bothStep_sound (by norm_num : 1 < 107 * 107) _ _ _ _ h3 bs_107_3
  have h5 := bothStep_sound (by norm_num : 1 < 107 * 107) _ _ _ _ h4 bs_107_4
  have h6 := bothStep_sound (by norm_num : 1 < 107 * 107) _ _ _ _ h5 bs_107_5
  exact finish_both (by norm_num) (by omega) ⟨6884, 9203, 6484, 9308, 2562, 11185, 1360, 1907⟩ h6 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_109_0 : bothStep 11881 1980 4990 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [5941, 7921, 8911, 9505, 9901, 5092, 10396, 10561, 10693, 10801, 10891, 914, 2546, 11089, 5198, 6290, 11221, 1876] = some ⟨390, 7480, 5024, 11012, 1681, 64, 7449, 10228⟩ := by rfl
private lemma bs_109_1 : bothStep 11881 1980 4990 18 ⟨390, 7480, 5024, 11012, 1681, 64, 7449, 10228⟩ [11287, 9618, 11341, 3616, 11386, 1901, 457, 11441, 1273, 5326, 11485, 10348, 2599, 11521, 3145, 8147, 11551, 2890] = some ⟨11177, 2391, 8374, 10309, 9964, 4096, 10708, 9529⟩ := by rfl
private lemma bs_109_2 : bothStep 11881 1980 4990 36 ⟨11177, 2391, 8374, 10309, 9964, 4096, 10708, 9529⟩ [938, 4265, 11584, 9273, 4809, 9118, 11611, 11617, 1808, 8342, 5693, 4122, 6891, 6057, 6169, 10536, 11661, 11665] = some ⟨6853, 6763, 5670, 1770, 9155, 762, 5385, 7677⟩ := by rfl
private lemma bs_109_3 : bothStep 11881 1980 4990 54 ⟨6853, 6763, 5670, 1770, 9155, 762, 5385, 7677⟩ [6577, 8546, 2663, 1611, 11683, 9349, 5174, 3206, 7240, 2559, 11701, 532, 7513, 9126, 10014, 11379, 11716, 11230] = some ⟨8105, 2266, 6339, 4236, 3660, 1244, 6703, 8932⟩ := by rfl
private lemma bs_109_4 : bothStep 11881 1980 4990 72 ⟨8105, 2266, 6339, 4236, 3660, 1244, 6703, 8932⟩ [1445, 4594, 469, 1543, 8073, 4211, 5792, 7774, 10577, 10879, 8345, 1258, 4559, 9696, 11746, 267, 11749, 8617] = some ⟨6803, 2279, 1829, 4529, 9983, 8330, 8658, 9624⟩ := by rfl
private lemma bs_109_5 : bothStep 11881 1980 4990 90 ⟨6803, 2279, 1829, 4529, 9983, 8330, 8658, 9624⟩ [904, 11370, 4171, 9880, 8787, 4042, 2061, 11761, 9386, 8352, 8969, 2307, 9025, 6676, 5268, 8883, 11771] = some ⟨6395, 7304, 9832, 1636, 2937, 4964, 5256, 8903⟩ := by rfl
private lemma ok_109 : CongSq (S0 (-6) 109) ((jacobiSym 3 109 : ℚ) * S0 (-50) 109) 109 := by
  have h0 : bothInv (109 * 109) 1980 4990 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 109 * 109) _ _ _ _ h0 bs_109_0
  have h2 := bothStep_sound (by norm_num : 1 < 109 * 109) _ _ _ _ h1 bs_109_1
  have h3 := bothStep_sound (by norm_num : 1 < 109 * 109) _ _ _ _ h2 bs_109_2
  have h4 := bothStep_sound (by norm_num : 1 < 109 * 109) _ _ _ _ h3 bs_109_3
  have h5 := bothStep_sound (by norm_num : 1 < 109 * 109) _ _ _ _ h4 bs_109_4
  have h6 := bothStep_sound (by norm_num : 1 < 109 * 109) _ _ _ _ h5 bs_109_5
  exact finish_both (by norm_num) (by omega) ⟨6395, 7304, 9832, 1636, 2937, 4964, 5256, 8903⟩ h6 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_113_0 : bothStep 12769 2128 7406 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [6385, 8513, 9577, 2554, 10641, 10945, 11173, 7094, 1277, 6965, 11705, 3929, 11857, 9364, 11971, 6009, 3547, 12097] = some ⟨12698, 7005, 11914, 9450, 4807, 2994, 7428, 2956⟩ := by rfl
private lemma bs_113_1 : bothStep 12769 2128 7406 18 ⟨12698, 7005, 11914, 9450, 4807, 2994, 7428, 2956⟩ [7023, 12161, 9867, 9438, 12237, 10726, 8349, 6621, 12313, 7045, 4682, 8650, 12370, 6578, 9389, 2189, 8158, 3106] = some ⟨11636, 1960, 5152, 11413, 8128, 198, 11154, 8487⟩ := by rfl
private lemma bs_113_2 : bothStep 12769 2128 7406 36 ⟨11636, 1960, 5152, 11413, 8128, 198, 11154, 8487⟩ [12433, 5566, 9896, 7786, 12465, 6533, 11318, 11634, 4719, 5977, 12503, 7036, 5363, 2003, 10559, 9637, 9695, 1393] = some ⟨11607, 1609, 5694, 3949, 10925, 5438, 5190, 8179⟩ := by rfl
private lemma bs_113_3 : bothStep 12769 2128 7406 54 ⟨11607, 1609, 5694, 3949, 10925, 5438, 5190, 8179⟩ [12541, 12545, 9907, 7142, 2341, 628, 4325, 8310, 6185, 11001, 3289, 2287, 11079, 3146, 7479, 2338, 4079, 10670] = some ⟨7978, 4227, 10239, 10365, 10347, 897, 2501, 7750⟩ := by rfl
private lemma bs_113_4 : bothStep 12769 2128 7406 72 ⟨7978, 4227, 10239, 10365, 10347, 897, 2501, 7750⟩ [1553, 12088, 12601, 995, 2783, 4849, 4948, 2207, 3893, 4923, 12617, 11417, 9651, 10861, 5659, 5165, 5817, 9682] = some ⟨9804, 9098, 5893, 858, 2774, 4128, 3087, 6172⟩ := by rfl
private lemma bs_113_5 : bothStep 12769 2128 7406 90 ⟨9804, 9098, 5893, 858, 2774, 4128, 3087, 6172⟩ [8744, 11396, 9373, 7527, 12636, 8030, 3518, 6449, 9066, 6827, 7386, 8554, 11664, 4986, 11203, 12411, 11232, 3983] = some ⟨9488, 10318, 2552, 1686, 3782, 11609, 5461, 8243⟩ := by rfl
private lemma bs_113_6 : bothStep 12769 2128 7406 108 ⟨9488, 10318, 2552, 1686, 3782, 11609, 5461, 8243⟩ [7081, 9548, 12655] = some ⟨11714, 9378, 11006, 3728, 7904, 854, 8720, 8965⟩ := by rfl
private lemma ok_113 : CongSq (S0 (-6) 113) ((jacobiSym 3 113 : ℚ) * S0 (-50) 113) 113 := by
  have h0 : bothInv (113 * 113) 2128 7406 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 113 * 113) _ _ _ _ h0 bs_113_0
  have h2 := bothStep_sound (by norm_num : 1 < 113 * 113) _ _ _ _ h1 bs_113_1
  have h3 := bothStep_sound (by norm_num : 1 < 113 * 113) _ _ _ _ h2 bs_113_2
  have h4 := bothStep_sound (by norm_num : 1 < 113 * 113) _ _ _ _ h3 bs_113_3
  have h5 := bothStep_sound (by norm_num : 1 < 113 * 113) _ _ _ _ h4 bs_113_4
  have h6 := bothStep_sound (by norm_num : 1 < 113 * 113) _ _ _ _ h5 bs_113_5
  have h7 := bothStep_sound (by norm_num : 1 < 113 * 113) _ _ _ _ h6 bs_113_6
  exact finish_both (by norm_num) (by omega) ⟨11714, 9378, 11006, 3728, 7904, 854, 8720, 8965⟩ h7 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_127_0 : bothStep 16129 2688 6129 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [8065, 10753, 12097, 3226, 13441, 13825, 14113, 14337, 1613, 10264, 14785, 12407, 14977, 11828, 15121, 12334, 15233, 8489] = some ⟨1651, 12867, 12590, 12805, 6352, 4096, 2248, 15016⟩ := by rfl
private lemma bs_127_1 : bothStep 16129 2688 6129 18 ⟨1651, 12867, 12590, 12805, 6352, 4096, 2248, 15016⟩ [8871, 15361, 5132, 13324, 15457, 3871, 14268, 4779, 15553, 12792, 5914, 12487, 15625, 14174, 6167, 2765, 15681, 10898] = some ⟨9062, 11893, 11348, 10729, 9275, 3056, 13126, 11674⟩ := by rfl
private lemma bs_127_2 : bothStep 16129 2688 6129 36 ⟨9062, 11893, 11348, 10729, 9275, 3056, 13126, 11674⟩ [12309, 9512, 12500, 9048, 15745, 12003, 2566, 9319, 6662, 14070, 15793, 1975, 10000, 14864, 7134, 8521, 10454, 14956] = some ⟨2356, 8002, 5534, 12874, 11692, 1272, 821, 12040⟩ := by rfl
private lemma bs_127_3 : bothStep 16129 2688 6129 54 ⟨2356, 8002, 5534, 12874, 11692, 1272, 821, 12040⟩ [15841, 8206, 6396, 2187, 2957, 10312, 14308, 15873, 15877, 8933, 7087, 9870, 11148, 15194, 9447, 14766, 15905, 12152] = some ⟨2078, 150, 6401, 667, 9668, 445, 2178, 1595⟩ := by rfl
private lemma bs_127_4 : bothStep 16129 2688 6129 72 ⟨2078, 150, 6401, 667, 9668, 445, 2178, 1595⟩ [5449, 12043, 14219, 12987, 4756, 1225, 6250, 1593, 4524, 8356, 15937, 15370, 14066, 4264, 1283, 7249, 12724, 10989] = some ⟨4990, 4956, 4011, 14265, 8033, 143, 5326, 12011⟩ := by rfl
private lemma bs_127_5 : bothStep 16129 2688 6129 90 ⟨4990, 4956, 4011, 14265, 8033, 143, 5326, 12011⟩ [3331, 14915, 7035, 14601, 15961, 13136, 9052, 10101, 5000, 14053, 7432, 4228, 3567, 6298, 12325, 9798, 5227, 10802] = some ⟨6096, 12035, 474, 10721, 9589, 5084, 4838, 1885⟩ := by rfl
private lemma bs_127_6 : bothStep 16129 2688 6129 108 ⟨6096, 12035, 474, 10721, 9589, 5084, 4838, 1885⟩ [7478, 9009, 15985, 6994, 4103, 15568, 3198, 8547, 9158, 1762, 9543, 11197, 5156, 3016, 7154, 4000, 16001] = some ⟨42, 16001, 11887, 10794, 11043, 4395, 10148, 9755⟩ := by rfl
private lemma ok_127 : CongSq (S0 (-6) 127) ((jacobiSym 3 127 : ℚ) * S0 (-50) 127) 127 := by
  have h0 : bothInv (127 * 127) 2688 6129 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 127 * 127) _ _ _ _ h0 bs_127_0
  have h2 := bothStep_sound (by norm_num : 1 < 127 * 127) _ _ _ _ h1 bs_127_1
  have h3 := bothStep_sound (by norm_num : 1 < 127 * 127) _ _ _ _ h2 bs_127_2
  have h4 := bothStep_sound (by norm_num : 1 < 127 * 127) _ _ _ _ h3 bs_127_3
  have h5 := bothStep_sound (by norm_num : 1 < 127 * 127) _ _ _ _ h4 bs_127_4
  have h6 := bothStep_sound (by norm_num : 1 < 127 * 127) _ _ _ _ h5 bs_127_5
  have h7 := bothStep_sound (by norm_num : 1 < 127 * 127) _ _ _ _ h6 bs_127_6
  exact finish_both (by norm_num) (by omega) ⟨42, 16001, 11887, 10794, 11043, 4395, 10148, 9755⟩ h7 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_131_0 : bothStep 17161 2860 14072 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [8581, 11441, 12871, 13729, 14301, 12258, 15016, 9534, 15445, 15601, 15731, 15841, 6129, 16017, 7508, 2019, 4767, 12645] = some ⟨2794, 11066, 14271, 16284, 2853, 10254, 8428, 4035⟩ := by rfl
private lemma bs_131_1 : bothStep 17161 2860 14072 18 ⟨2794, 11066, 14271, 16284, 2853, 10254, 8428, 4035⟩ [16303, 4086, 16381, 11192, 16446, 6178, 16501, 3178, 11645, 14794, 16589, 6643, 3754, 16641, 9590, 9316, 10964, 7421] = some ⟨14500, 8639, 10125, 6389, 5295, 16230, 5770, 4953⟩ := by rfl
private lemma bs_131_2 : bothStep 17161 2860 14072 36 ⟨14500, 8639, 10125, 6389, 5295, 16230, 5770, 4953⟩ [14903, 16721, 16732, 6697, 2043, 12771, 16771, 5339, 5596, 14240, 8223, 14009, 3089, 673, 16831, 9390, 1589, 16849] = some ⟨13506, 201, 10980, 7793, 4955, 12203, 8059, 10519⟩ := by rfl
private lemma bs_131_3 : bothStep 17161 2860 14072 54 ⟨13506, 201, 10980, 7793, 4955, 12203, 8059, 10519⟩ [14403, 4215, 7397, 10762, 16875, 844, 11902, 1362, 1877, 16897, 16901, 13319, 4795, 9451, 4658, 10635, 5482, 2821] = some ⟨1718, 12747, 2712, 9865, 13112, 8711, 5174, 13404⟩ := by rfl
private lemma bs_131_4 : bothStep 17161 2860 14072 72 ⟨1718, 12747, 2712, 9865, 13112, 8711, 5174, 13404⟩ [12291, 13500, 16032, 12035, 16941, 12382, 8366, 12500, 11929, 11165, 9602, 3836, 14966, 16372, 16966, 7520, 11250, 2263] = some ⟨2745, 13496, 12001, 8813, 14717, 16750, 13987, 15583⟩ := by rfl
private lemma bs_131_5 : bothStep 17161 2860 14072 90 ⟨2745, 13496, 12001, 8813, 14717, 16750, 13987, 15583⟩ [2798, 13655, 7120, 2529, 12692, 15038, 15585, 5547, 10125, 7646, 8917, 14162, 16996, 14546, 4695, 9623, 9375, 13225] = some ⟨13409, 575, 14553, 16152, 11795, 7212, 901, 956⟩ := by rfl
private lemma bs_131_6 : bothStep 17161 2860 14072 108 ⟨13409, 575, 14553, 16152, 11795, 7212, 901, 956⟩ [17005, 8194, 15782, 14883, 10688, 12535, 12279, 11294, 5381, 2740, 17018, 13899, 422, 13673, 5951, 8100, 681, 16080] = some ⟨7279, 8136, 11288, 16354, 15575, 5099, 10658, 7019⟩ := by rfl
private lemma bs_131_7 : bothStep 17161 2860 14072 126 ⟨7279, 8136, 11288, 16354, 15575, 5099, 10658, 7019⟩ [9519, 4257, 17029] = some ⟨16943, 16507, 10454, 787, 3662, 8465, 2006, 3755⟩ := by rfl
private lemma ok_131 : CongSq (S0 (-6) 131) ((jacobiSym 3 131 : ℚ) * S0 (-50) 131) 131 := by
  have h0 : bothInv (131 * 131) 2860 14072 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 131 * 131) _ _ _ _ h0 bs_131_0
  have h2 := bothStep_sound (by norm_num : 1 < 131 * 131) _ _ _ _ h1 bs_131_1
  have h3 := bothStep_sound (by norm_num : 1 < 131 * 131) _ _ _ _ h2 bs_131_2
  have h4 := bothStep_sound (by norm_num : 1 < 131 * 131) _ _ _ _ h3 bs_131_3
  have h5 := bothStep_sound (by norm_num : 1 < 131 * 131) _ _ _ _ h4 bs_131_4
  have h6 := bothStep_sound (by norm_num : 1 < 131 * 131) _ _ _ _ h5 bs_131_5
  have h7 := bothStep_sound (by norm_num : 1 < 131 * 131) _ _ _ _ h6 bs_131_6
  have h8 := bothStep_sound (by norm_num : 1 < 131 * 131) _ _ _ _ h7 bs_131_7
  exact finish_both (by norm_num) (by omega) ⟨16943, 16507, 10454, 787, 3662, 8465, 2006, 3755⟩ h8 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_137_0 : bothStep 18769 3128 10886 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [9385, 12513, 14077, 3754, 15641, 8044, 16423, 4171, 1877, 11944, 17205, 12994, 4022, 13764, 17596, 17665, 11470, 12842] = some ⟨900, 10145, 10528, 9298, 15437, 17062, 10775, 11410⟩ := by rfl
private lemma bs_137_1 : bothStep 18769 3128 10886 18 ⟨900, 10145, 10528, 9298, 15437, 17062, 10775, 11410⟩ [10323, 15194, 5972, 17953, 17987, 15766, 6497, 13903, 2011, 15533, 6882, 6660, 8798, 16494, 18217, 16624, 5735, 5580] = some ⟨12682, 2551, 11843, 7583, 9745, 4654, 14734, 2998⟩ := by rfl
private lemma bs_137_2 : bothStep 18769 3128 10886 36 ⟨12682, 2551, 11843, 7583, 9745, 4654, 14734, 2998⟩ [6421, 16844, 14546, 14649, 7597, 873, 2986, 4588, 18361, 17571, 18378, 9193, 7883, 18401, 12633, 5312, 16336, 17404] = some ⟨10968, 12239, 11987, 7366, 30, 13678, 14116, 17194⟩ := by rfl
private lemma bs_137_3 : bothStep 18769 3128 10886 54 ⟨10968, 12239, 11987, 7366, 30, 13678, 14116, 17194⟩ [10390, 10537, 17151, 13361, 3441, 13846, 3330, 11321, 4399, 17614, 8247, 14567, 18493, 18497, 8312, 4494, 12252, 2314] = some ⟨8481, 7168, 3963, 7963, 12654, 290, 17180, 18133⟩ := by rfl
private lemma bs_137_4 : bothStep 18769 3128 10886 72 ⟨8481, 7168, 3963, 7963, 12654, 290, 17180, 18133⟩ [2790, 17768, 12595, 17794, 8422, 2851, 7273, 17147, 16709, 3392, 13183, 3533, 9821, 11434, 1493, 1898, 2294, 17944] = some ⟨16903, 5275, 4308, 8243, 10815, 11733, 6040, 8844⟩ := by rfl
private lemma bs_137_5 : bothStep 18769 3128 10886 90 ⟨16903, 5275, 4308, 8243, 10815, 11733, 6040, 8844⟩ [18565, 2220, 18170, 10076, 9189, 387, 13981, 5498, 13326, 1115, 18585, 17129, 15701, 18054, 2656, 2982, 8168, 14292] = some ⟨1830, 12910, 11813, 16979, 900, 17061, 13177, 7291⟩ := by rfl
private lemma bs_137_6 : bothStep 18769 3128 10886 108 ⟨1830, 12910, 11813, 16979, 900, 17061, 13177, 7291⟩ [8702, 1860, 5195, 6810, 14653, 14852, 17960, 11871, 16065, 15930, 11105, 14736, 6923, 4883, 1665, 6907, 15045, 11823] = some ⟨14235, 16375, 14751, 6906, 4240, 6361, 16866, 11226⟩ := by rfl
private lemma bs_137_7 : bothStep 18769 3128 10886 126 ⟨14235, 16375, 14751, 6906, 4240, 6361, 16866, 11226⟩ [11584, 291, 8807, 5731, 13508, 15241, 16668, 14042, 18631] = some ⟨913, 2465, 17755, 13425, 2049, 18308, 18200, 7170⟩ := by rfl
private lemma ok_137 : CongSq (S0 (-6) 137) ((jacobiSym 3 137 : ℚ) * S0 (-50) 137) 137 := by
  have h0 : bothInv (137 * 137) 3128 10886 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 137 * 137) _ _ _ _ h0 bs_137_0
  have h2 := bothStep_sound (by norm_num : 1 < 137 * 137) _ _ _ _ h1 bs_137_1
  have h3 := bothStep_sound (by norm_num : 1 < 137 * 137) _ _ _ _ h2 bs_137_2
  have h4 := bothStep_sound (by norm_num : 1 < 137 * 137) _ _ _ _ h3 bs_137_3
  have h5 := bothStep_sound (by norm_num : 1 < 137 * 137) _ _ _ _ h4 bs_137_4
  have h6 := bothStep_sound (by norm_num : 1 < 137 * 137) _ _ _ _ h5 bs_137_5
  have h7 := bothStep_sound (by norm_num : 1 < 137 * 137) _ _ _ _ h6 bs_137_6
  have h8 := bothStep_sound (by norm_num : 1 < 137 * 137) _ _ _ _ h7 bs_137_7
  exact finish_both (by norm_num) (by omega) ⟨913, 2465, 17755, 13425, 2049, 18308, 18200, 7170⟩ h8 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_139_0 : bothStep 19321 3220 11979 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [9661, 12881, 14491, 15457, 16101, 16561, 16906, 10734, 17389, 3513, 17711, 5945, 17941, 18033, 8453, 17048, 5367, 10169] = some ⟨18313, 3055, 3352, 18682, 2355, 8280, 14540, 3885⟩ := by rfl
private lemma bs_139_1 : bothStep 19321 3220 11979 18 ⟨18313, 3055, 3352, 18682, 2355, 8280, 14540, 3885⟩ [18355, 18401, 11417, 18481, 18516, 14684, 12633, 3578, 18631, 2665, 18677, 16828, 13887, 1171, 8524, 18769, 12344, 10966] = some ⟨14102, 4799, 1870, 8714, 898, 7492, 15959, 14020⟩ := by rfl
private lemma bs_139_2 : bothStep 19321 3220 11979 36 ⟨14102, 4799, 1870, 8714, 898, 7492, 15959, 14020⟩ [14745, 8422, 18838, 1885, 18861, 1348, 15369, 6011, 18901, 14388, 9258, 5126, 7342, 12123, 15977, 15311, 1789, 8431] = some ⟨4532, 14859, 18292, 14013, 8801, 13350, 13131, 9109⟩ := by rfl
private lemma bs_139_3 : bothStep 19321 3220 11979 54 ⟨4532, 14859, 18292, 14013, 8801, 13350, 13131, 9109⟩ [18976, 9830, 10993, 13099, 18999, 13303, 8414, 12574, 16604, 1189, 10246, 2307, 4262, 19041, 19045, 17144, 6172, 18527] = some ⟨1620, 2741, 17979, 4817, 14243, 2559, 16653, 69⟩ := by rfl
private lemma bs_139_4 : bothStep 19321 3220 11979 72 ⟨1620, 2741, 17979, 4817, 14243, 2559, 16653, 69⟩ [5483, 11335, 17033, 3262, 4211, 1712, 9419, 7633, 10603, 13967, 19091, 11138, 674, 13769, 17345, 2388, 12666, 14650] = some ⟨14375, 2020, 12233, 8725, 1009, 12704, 2608, 6277⟩ := by rfl
private lemma bs_139_5 : bothStep 19321 3220 11979 90 ⟨14375, 2020, 12233, 8725, 1009, 12704, 2608, 6277⟩ [19111, 18490, 7194, 5898, 4629, 13943, 2563, 13271, 3671, 7078, 15722, 2251, 17649, 19137, 17316, 1264, 10555, 6204] = some ⟨8122, 13325, 982, 12037, 19033, 5596, 11169, 5351⟩ := by rfl
private lemma bs_139_6 : bothStep 19321 3220 11979 108 ⟨8122, 13325, 982, 12037, 19033, 5596, 11169, 5351⟩ [13876, 16536, 9488, 9746, 4915, 19153, 15157, 15688, 16210, 13476, 19160, 14371, 16312, 13509, 4207, 6801, 6287, 17039] = some ⟨9465, 929, 4172, 18978, 17316, 3122, 7224, 14754⟩ := by rfl
private lemma bs_139_7 : bothStep 19321 3220 11979 126 ⟨9465, 929, 4172, 18978, 17316, 3122, 7224, 14754⟩ [8302, 13330, 10255, 12979, 5123, 6973, 10814, 8444, 2131, 4795, 19181] = some ⟨8247, 5142, 18515, 15291, 4581, 228, 9970, 4541⟩ := by rfl
private lemma ok_139 : CongSq (S0 (-6) 139) ((jacobiSym 3 139 : ℚ) * S0 (-50) 139) 139 := by
  have h0 : bothInv (139 * 139) 3220 11979 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 139 * 139) _ _ _ _ h0 bs_139_0
  have h2 := bothStep_sound (by norm_num : 1 < 139 * 139) _ _ _ _ h1 bs_139_1
  have h3 := bothStep_sound (by norm_num : 1 < 139 * 139) _ _ _ _ h2 bs_139_2
  have h4 := bothStep_sound (by norm_num : 1 < 139 * 139) _ _ _ _ h3 bs_139_3
  have h5 := bothStep_sound (by norm_num : 1 < 139 * 139) _ _ _ _ h4 bs_139_4
  have h6 := bothStep_sound (by norm_num : 1 < 139 * 139) _ _ _ _ h5 bs_139_5
  have h7 := bothStep_sound (by norm_num : 1 < 139 * 139) _ _ _ _ h6 bs_139_6
  have h8 := bothStep_sound (by norm_num : 1 < 139 * 139) _ _ _ _ h7 bs_139_7
  exact finish_both (by norm_num) (by omega) ⟨8247, 5142, 18515, 15291, 4581, 228, 9970, 4541⟩ h8 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_149_0 : bothStep 22201 3700 444 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [11101, 14801, 16651, 17761, 18501, 15858, 19426, 12334, 19981, 14128, 20351, 15370, 7929, 20721, 9713, 1306, 6167, 2337] = some ⟨10585, 12882, 10314, 1039, 17463, 9016, 21139, 3898⟩ := by rfl
private lemma bs_149_1 : bothStep 22201 3700 444 18 ⟨10585, 12882, 10314, 1039, 17463, 9016, 21139, 3898⟩ [21091, 5286, 7064, 18340, 21276, 21313, 7685, 18912, 15065, 6890, 21461, 4297, 15957, 19510, 653, 12052, 14184, 21601] = some ⟨9948, 5794, 18683, 11022, 3433, 10395, 1216, 21022⟩ := by rfl
private lemma bs_149_2 : bothStep 22201 3700 444 36 ⟨9948, 5794, 18683, 11022, 3433, 10395, 1216, 21022⟩ [12269, 19924, 21646, 1083, 2643, 17038, 3532, 6907, 9170, 5196, 10638, 5437, 21757, 15236, 14943, 3770, 9456, 11706] = some ⟨14702, 6502, 14937, 19490, 7779, 10899, 13676, 14229⟩ := by rfl
private lemma bs_149_3 : bothStep 22201 3700 444 54 ⟨14702, 6502, 14937, 19490, 7779, 10899, 13676, 14229⟩ [18633, 779, 3445, 19567, 21831, 14922, 13249, 1762, 19079, 3074, 9755, 17562, 11427, 20914, 6026, 13133, 7092, 2433] = some ⟨20942, 18082, 19333, 5261, 18959, 3758, 18781, 17762⟩ := by rfl
private lemma bs_149_4 : bothStep 22201 3700 444 72 ⟨20942, 18082, 19333, 5261, 18959, 3758, 18781, 17762⟩ [21901, 21905, 17235, 11533, 9962, 10960, 10823, 6304, 11642, 14979, 12422, 18022, 8519, 9697, 1766, 4989, 14554, 14882] = some ⟨21102, 21703, 14146, 18840, 19705, 3402, 2031, 12838⟩ := by rfl
private lemma bs_149_5 : bothStep 22201 3700 444 90 ⟨21102, 21703, 14146, 18840, 19705, 3402, 2031, 12838⟩ [4585, 16233, 2598, 13788, 5319, 20370, 13819, 21304, 21979, 3517, 7618, 12286, 18572, 18818, 1885, 14939, 4728, 16498] = some ⟨10224, 5355, 15406, 12394, 15116, 12851, 9535, 16975⟩ := by rfl
private lemma bs_149_6 : bothStep 22201 3700 444 108 ⟨10224, 5355, 15406, 12394, 15116, 12851, 9535, 16975⟩ [5853, 22001, 20417, 15914, 11490, 3668, 12823, 21442, 20884, 19216, 22016, 13394, 7461, 361, 17725, 13143, 881, 15733] = some ⟨18770, 12715, 9352, 9147, 818, 19798, 19983, 17117⟩ := by rfl
private lemma bs_149_7 : bothStep 22201 3700 444 126 ⟨18770, 12715, 9352, 9147, 818, 19798, 19983, 17117⟩ [20640, 20480, 1537, 3220, 15978, 6677, 8781, 17103, 16814, 6320, 10457, 13097, 3013, 1732, 17667, 21580, 3546, 1378] = some ⟨14262, 17653, 6972, 21897, 9491, 2728, 8735, 1752⟩ := by rfl
private lemma bs_149_8 : bothStep 22201 3700 444 144 ⟨14262, 17653, 6972, 21897, 9491, 2728, 8735, 1752⟩ [12317, 16613, 22051] = some ⟨16489, 4767, 3606, 18030, 8487, 15297, 20571, 17761⟩ := by rfl
private lemma ok_149 : CongSq (S0 (-6) 149) ((jacobiSym 3 149 : ℚ) * S0 (-50) 149) 149 := by
  have h0 : bothInv (149 * 149) 3700 444 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 149 * 149) _ _ _ _ h0 bs_149_0
  have h2 := bothStep_sound (by norm_num : 1 < 149 * 149) _ _ _ _ h1 bs_149_1
  have h3 := bothStep_sound (by norm_num : 1 < 149 * 149) _ _ _ _ h2 bs_149_2
  have h4 := bothStep_sound (by norm_num : 1 < 149 * 149) _ _ _ _ h3 bs_149_3
  have h5 := bothStep_sound (by norm_num : 1 < 149 * 149) _ _ _ _ h4 bs_149_4
  have h6 := bothStep_sound (by norm_num : 1 < 149 * 149) _ _ _ _ h5 bs_149_5
  have h7 := bothStep_sound (by norm_num : 1 < 149 * 149) _ _ _ _ h6 bs_149_6
  have h8 := bothStep_sound (by norm_num : 1 < 149 * 149) _ _ _ _ h7 bs_149_7
  have h9 := bothStep_sound (by norm_num : 1 < 149 * 149) _ _ _ _ h8 bs_149_8
  exact finish_both (by norm_num) (by omega) ⟨16489, 4767, 3606, 18030, 8487, 15297, 20571, 17761⟩ h9 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_151_0 : bothStep 22801 3800 456 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [11401, 15201, 17101, 18241, 19001, 9772, 19951, 5067, 20521, 12437, 20901, 1754, 4886, 21281, 21376, 5365, 13934, 21601] = some ⟨1768, 11339, 3714, 9439, 14317, 5225, 2334, 16359⟩ := by rfl
private lemma bs_151_1 : bothStep 22801 3800 456 18 ⟨1768, 11339, 3714, 9439, 14317, 5225, 2334, 16359⟩ [21661, 18458, 17619, 19827, 21851, 21889, 877, 1689, 2443, 3145, 22041, 21330, 10688, 11746, 14083, 15635, 6967, 2465] = some ⟨6808, 10575, 2671, 4764, 18300, 7828, 9735, 7460⟩ := by rfl
private lemma bs_151_2 : bothStep 22801 3800 456 36 ⟨6808, 10575, 2671, 4764, 18300, 7828, 9735, 7460⟩ [22201, 8185, 22231, 4449, 9229, 20680, 20210, 14694, 21314, 18920, 22326, 1396, 22345, 16989, 11839, 10325, 12245, 16168] = some ⟨15044, 350, 21014, 10998, 17610, 19107, 5215, 15689⟩ := by rfl
private lemma bs_151_3 : bothStep 22801 3800 456 54 ⟨15044, 350, 21014, 10998, 17610, 19107, 5215, 15689⟩ [12622, 22401, 12973, 9275, 22421, 17568, 10665, 13753, 5344, 4911, 5873, 17356, 18442, 6609, 19218, 2248, 14884, 10932] = some ⟨4559, 15568, 10257, 20163, 11713, 11297, 10227, 6095⟩ := by rfl
private lemma bs_151_4 : bothStep 22801 3800 456 72 ⟨4559, 15568, 10257, 20163, 11713, 11297, 10227, 6095⟩ [12633, 22497, 22501, 5034, 15493, 8370, 22516, 563, 13625, 12362, 16015, 1073, 10340, 16249, 10105, 17421, 7347, 16537] = some ⟨3501, 13206, 7748, 2549, 16467, 17837, 1299, 16581⟩ := by rfl
private lemma bs_151_5 : bothStep 22801 3800 456 90 ⟨3501, 13206, 7748, 2549, 16467, 17837, 1299, 16581⟩ [10657, 7110, 9460, 22561, 11163, 3761, 698, 19116, 22573, 21898, 19895, 18595, 17320, 12812, 16563, 6819, 17523, 10250] = some ⟨9642, 18063, 19000, 615, 18500, 10638, 4652, 1468⟩ := by rfl
private lemma bs_151_6 : bothStep 22801 3800 456 108 ⟨9642, 18063, 19000, 615, 18500, 10638, 4652, 1468⟩ [8084, 8422, 6311, 20985, 22601, 17646, 17887, 17929, 16038, 7281, 22611, 19786, 8784, 1483, 16733, 8938, 18277, 5027] = some ⟨8794, 12374, 6265, 1601, 8084, 17513, 3428, 4109⟩ := by rfl
private lemma bs_151_7 : bothStep 22801 3800 456 126 ⟨8794, 12374, 6265, 1601, 8084, 17513, 3428, 4109⟩ [2672, 22094, 13856, 9747, 14337, 16115, 8678, 4898, 9221, 10818, 14705, 18208, 9609, 13907, 1124, 16742, 7442, 629] = some ⟨14631, 378, 10925, 7750, 752, 5012, 15824, 17462⟩ := by rfl
private lemma bs_151_8 : bothStep 22801 3800 456 144 ⟨14631, 378, 10925, 7750, 752, 5012, 15824, 17462⟩ [5466, 15666, 17717, 5662, 22649] = some ⟨11526, 11475, 13560, 22198, 22191, 17315, 1825, 20939⟩ := by rfl
private lemma ok_151 : CongSq (S0 (-6) 151) ((jacobiSym 3 151 : ℚ) * S0 (-50) 151) 151 := by
  have h0 : bothInv (151 * 151) 3800 456 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 151 * 151) _ _ _ _ h0 bs_151_0
  have h2 := bothStep_sound (by norm_num : 1 < 151 * 151) _ _ _ _ h1 bs_151_1
  have h3 := bothStep_sound (by norm_num : 1 < 151 * 151) _ _ _ _ h2 bs_151_2
  have h4 := bothStep_sound (by norm_num : 1 < 151 * 151) _ _ _ _ h3 bs_151_3
  have h5 := bothStep_sound (by norm_num : 1 < 151 * 151) _ _ _ _ h4 bs_151_4
  have h6 := bothStep_sound (by norm_num : 1 < 151 * 151) _ _ _ _ h5 bs_151_5
  have h7 := bothStep_sound (by norm_num : 1 < 151 * 151) _ _ _ _ h6 bs_151_6
  have h8 := bothStep_sound (by norm_num : 1 < 151 * 151) _ _ _ _ h7 bs_151_7
  have h9 := bothStep_sound (by norm_num : 1 < 151 * 151) _ _ _ _ h8 bs_151_8
  exact finish_both (by norm_num) (by omega) ⟨11526, 11475, 13560, 22198, 22191, 17315, 1825, 20939⟩ h9 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_157_0 : bothStep 24649 4108 24156 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [12325, 16433, 18487, 4930, 20541, 10564, 21568, 13694, 2465, 13445, 22595, 22753, 5282, 18076, 10784, 1450, 6847, 3892] = some ⟨21233, 11130, 8035, 10662, 23975, 3296, 10657, 16424⟩ := by rfl
private lemma bs_157_1 : bothStep 24649 4108 24156 18 ⟨21233, 11130, 8035, 10662, 23975, 3296, 10657, 16424⟩ [13557, 19954, 19047, 10717, 23622, 986, 23701, 12781, 2641, 850, 9038, 18288, 5392, 12698, 725, 21832, 15748, 13990] = some ⟨13405, 11560, 1064, 14468, 10594, 18056, 14424, 11690⟩ := by rfl
private lemma bs_157_2 : bothStep 24649 4108 24156 36 ⟨13405, 11560, 1064, 14468, 10594, 18056, 14424, 11690⟩ [1946, 24017, 19103, 3006, 9977, 17197, 21848, 22458, 17683, 19929, 11811, 12073, 493, 16916, 24175, 6046, 18715, 2689] = some ⟨24092, 21141, 1823, 3586, 7854, 9890, 11603, 16141⟩ := by rfl
private lemma bs_157_3 : bothStep 24649 4108 24156 54 ⟨24092, 21141, 1823, 3586, 7854, 9890, 11603, 16141⟩ [13645, 17730, 425, 20889, 4519, 4849, 9144, 23084, 2696, 19340, 6349, 17659, 12687, 20005, 10916, 22566, 7874, 12831] = some ⟨14195, 2026, 5941, 22229, 5939, 11462, 6050, 18042⟩ := by rfl
private lemma bs_157_4 : bothStep 24649 4108 24156 72 ⟨14195, 2026, 5941, 22229, 5939, 11462, 6050, 18042⟩ [6995, 8545, 973, 5442, 24333, 24337, 21876, 20693, 1503, 12473, 17313, 290, 20923, 16716, 10924, 18556, 11229, 10293] = some ⟨12684, 6118, 22338, 260, 14901, 16484, 20392, 23303⟩ := by rfl
private lemma bs_157_5 : bothStep 24649 4108 24156 90 ⟨12684, 6118, 22338, 260, 14901, 16484, 20392, 23303⟩ [21166, 6096, 22289, 10638, 18230, 11181, 18361, 12449, 12571, 4881, 8458, 17709, 24412, 23710, 3023, 22115, 21682, 6558] = some ⟨5875, 18306, 3798, 1516, 13518, 4868, 22591, 22438⟩ := by rfl
private lemma bs_157_6 : bothStep 24649 4108 24156 108 ⟨5875, 18306, 3798, 1516, 13518, 4868, 22591, 22438⟩ [13669, 21096, 19147, 3272, 8865, 12003, 12537, 16222, 22769, 10771, 14584, 16908, 14749, 1002, 4572, 5127, 11542, 4464] = some ⟨4676, 19357, 17771, 5858, 8998, 23078, 23874, 2906⟩ := by rfl
private lemma bs_157_7 : bothStep 24649 4108 24156 126 ⟨4676, 19357, 17771, 5858, 8998, 23078, 23874, 2906⟩ [1348, 22165, 9670, 19945, 15499, 556, 21154, 7486, 18668, 4498, 22327, 532, 5458, 6643, 11283, 19995, 3937, 170] = some ⟨11952, 1193, 11246, 15048, 23651, 22923, 13314, 19256⟩ := by rfl
private lemma bs_157_8 : bothStep 24649 4108 24156 144 ⟨11952, 1193, 11246, 15048, 23651, 22923, 13314, 19256⟩ [18740, 20457, 15822, 23491, 16597, 21221, 12811, 13855, 2721, 18447, 24491] = some ⟨20044, 10834, 9043, 20252, 17892, 23657, 14217, 2564⟩ := by rfl
private lemma ok_157 : CongSq (S0 (-6) 157) ((jacobiSym 3 157 : ℚ) * S0 (-50) 157) 157 := by
  have h0 : bothInv (157 * 157) 4108 24156 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 157 * 157) _ _ _ _ h0 bs_157_0
  have h2 := bothStep_sound (by norm_num : 1 < 157 * 157) _ _ _ _ h1 bs_157_1
  have h3 := bothStep_sound (by norm_num : 1 < 157 * 157) _ _ _ _ h2 bs_157_2
  have h4 := bothStep_sound (by norm_num : 1 < 157 * 157) _ _ _ _ h3 bs_157_3
  have h5 := bothStep_sound (by norm_num : 1 < 157 * 157) _ _ _ _ h4 bs_157_4
  have h6 := bothStep_sound (by norm_num : 1 < 157 * 157) _ _ _ _ h5 bs_157_5
  have h7 := bothStep_sound (by norm_num : 1 < 157 * 157) _ _ _ _ h6 bs_157_6
  have h8 := bothStep_sound (by norm_num : 1 < 157 * 157) _ _ _ _ h7 bs_157_7
  have h9 := bothStep_sound (by norm_num : 1 < 157 * 157) _ _ _ _ h8 bs_157_8
  exact finish_both (by norm_num) (by omega) ⟨20044, 10834, 9043, 20252, 17892, 23657, 14217, 2564⟩ h9 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_163_0 : bothStep 26569 4428 15410 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [13285, 17713, 19927, 5314, 22141, 18978, 23248, 23617, 2657, 19323, 24355, 18394, 9489, 19484, 11624, 14066, 25093, 11187] = some ⟨10700, 3276, 15404, 9053, 12609, 14973, 26200, 20521⟩ := by rfl
private lemma bs_163_1 : bothStep 26569 4428 15410 18 ⟨10700, 3276, 15404, 9053, 12609, 14973, 26200, 20521⟩ [14613, 6326, 22946, 19638, 25462, 22318, 9197, 25585, 18029, 21072, 9742, 12856, 5812, 6441, 7033, 19737, 25831, 8617] = some ⟨9918, 2998, 6591, 19715, 24554, 1507, 18600, 7509⟩ := by rfl
private lemma bs_163_2 : bothStep 26569 4428 15410 36 ⟨9918, 2998, 6591, 19715, 24554, 1507, 18600, 7509⟩ [18878, 23844, 20591, 25921, 3163, 16065, 11473, 15351, 9819, 5653, 12731, 21689, 11159, 13545, 17883, 21556, 26077, 19806] = some ⟨11504, 20180, 3097, 9386, 19398, 7230, 4544, 8943⟩ := by rfl
private lemma bs_163_3 : bothStep 26569 4428 15410 54 ⟨11504, 20180, 3097, 9386, 19398, 7230, 4544, 8943⟩ [22299, 3729, 10536, 13960, 4871, 22649, 6428, 10965, 2906, 24934, 16505, 15069, 16801, 6546, 23153, 19459, 26200, 17834] = some ⟨13422, 21921, 22992, 25214, 21737, 12684, 3252, 14333⟩ := by rfl
private lemma bs_163_4 : bothStep 26569 4428 15410 72 ⟨13422, 21921, 22992, 25214, 21737, 12684, 3252, 14333⟩ [17593, 25152, 9439, 6556, 11922, 20179, 23580, 26241, 26245, 14725, 14866, 8127, 21317, 7024, 19021, 15822, 20960, 17810] = some ⟨19284, 6906, 5910, 14851, 22598, 2320, 23813, 5539⟩ := by rfl
private lemma bs_163_5 : bothStep 26569 4428 15410 90 ⟨19284, 6906, 5910, 14851, 22598, 2320, 23813, 5539⟩ [18194, 21998, 16111, 12865, 19650, 14791, 24129, 2147, 18864, 22097, 20057, 15993, 22226, 6579, 10778, 23341, 26323, 25594] = some ⟨22747, 9057, 11247, 5841, 12226, 11677, 23125, 7966⟩ := by rfl
private lemma bs_163_6 : bothStep 26569 4428 15410 108 ⟨22747, 9057, 11247, 5841, 12226, 11677, 23125, 7966⟩ [9903, 20585, 24434, 1881, 15149, 19869, 5268, 7948, 6980, 5805, 15720, 4172, 24609, 26353, 3214, 20405, 18767, 17364] = some ⟨19093, 20812, 15605, 16320, 4296, 15701, 22281, 2040⟩ := by rfl
private lemma bs_163_7 : bothStep 26569 4428 15410 126 ⟨19093, 20812, 15605, 16320, 4296, 15701, 22281, 2040⟩ [1453, 5355, 12467, 14400, 21537, 20576, 20819, 5117, 21685, 11830, 3273, 25231, 24861, 19597, 23014, 13749, 13100, 14842] = some ⟨3393, 8511, 2393, 17287, 20642, 8561, 23056, 25684⟩ := by rfl
private lemma bs_163_8 : bothStep 26569 4428 15410 144 ⟨3393, 8511, 2393, 17287, 20642, 8561, 23056, 25684⟩ [8917, 16086, 22081, 3388, 12576, 19003, 18004, 4515, 3278, 7885, 5961, 18446, 23374, 24898, 11790, 6601, 26405] = some ⟨17332, 25101, 23863, 12713, 22814, 20651, 4103, 24069⟩ := by rfl
private lemma ok_163 : CongSq (S0 (-6) 163) ((jacobiSym 3 163 : ℚ) * S0 (-50) 163) 163 := by
  have h0 : bothInv (163 * 163) 4428 15410 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 163 * 163) _ _ _ _ h0 bs_163_0
  have h2 := bothStep_sound (by norm_num : 1 < 163 * 163) _ _ _ _ h1 bs_163_1
  have h3 := bothStep_sound (by norm_num : 1 < 163 * 163) _ _ _ _ h2 bs_163_2
  have h4 := bothStep_sound (by norm_num : 1 < 163 * 163) _ _ _ _ h3 bs_163_3
  have h5 := bothStep_sound (by norm_num : 1 < 163 * 163) _ _ _ _ h4 bs_163_4
  have h6 := bothStep_sound (by norm_num : 1 < 163 * 163) _ _ _ _ h5 bs_163_5
  have h7 := bothStep_sound (by norm_num : 1 < 163 * 163) _ _ _ _ h6 bs_163_6
  have h8 := bothStep_sound (by norm_num : 1 < 163 * 163) _ _ _ _ h7 bs_163_7
  have h9 := bothStep_sound (by norm_num : 1 < 163 * 163) _ _ _ _ h8 bs_163_8
  exact finish_both (by norm_num) (by omega) ⟨17332, 25101, 23863, 12713, 22814, 20651, 4103, 24069⟩ h9 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_167_0 : bothStep 27889 4648 5020 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [13945, 18593, 20917, 5578, 23241, 23905, 24403, 15494, 2789, 20283, 25565, 6436, 25897, 20452, 26146, 24608, 7747, 19082] = some ⟨25035, 19970, 3524, 24893, 3928, 22275, 20138, 14534⟩ := by rfl
private lemma bs_167_1 : bothStep 27889 4648 5020 18 ⟨25035, 19970, 3524, 24893, 3928, 22275, 20138, 14534⟩ [15339, 26561, 24086, 8488, 26727, 17849, 3218, 14461, 26893, 12502, 10226, 15294, 13073, 6761, 12304, 4781, 17818, 24874] = some ⟨25207, 27818, 26500, 9729, 6567, 2426, 18269, 11519⟩ := by rfl
private lemma bs_167_2 : bothStep 27889 4648 5020 36 ⟨25207, 27818, 26500, 9729, 6567, 2426, 18269, 11519⟩ [9541, 20738, 21614, 6122, 27225, 7783, 12043, 25410, 4244, 7714, 27308, 3415, 22869, 17499, 1609, 12629, 21175, 20790] = some ⟨5998, 15707, 6978, 17729, 25740, 18157, 20000, 5765⟩ := by rfl
private lemma bs_167_3 : bothStep 27889 4648 5020 54 ⟨5998, 15707, 6978, 17729, 25740, 18157, 20000, 5765⟩ [27391, 15657, 6251, 10872, 5113, 2286, 7647, 18150, 20481, 6865, 17325, 26224, 6152, 21422, 16335, 25925, 8909, 9169] = some ⟨24846, 26154, 3804, 15379, 9095, 897, 6522, 27075⟩ := by rfl
private lemma bs_167_4 : bothStep 27889 4648 5020 72 ⟨24846, 26154, 3804, 15379, 9095, 897, 6522, 27075⟩ [12437, 15246, 18715, 14850, 10369, 13768, 10807, 23413, 3061, 27553, 27557, 21655, 17836, 22760, 19966, 7834, 12705, 16856] = some ⟨13700, 11937, 8467, 2848, 27240, 12151, 15363, 6113⟩ := by rfl
private lemma bs_167_5 : bothStep 27889 4648 5020 90 ⟨13700, 11937, 8467, 2848, 27240, 12151, 15363, 6113⟩ [2122, 5098, 3857, 14972, 13654, 18401, 15652, 11550, 25379, 8560, 22694, 19766, 14749, 10890, 20259, 8080, 24532, 20469] = some ⟨4818, 14033, 24538, 15654, 16516, 780, 23175, 10709⟩ := by rfl
private lemma bs_167_6 : bothStep 27889 4648 5020 108 ⟨4818, 14033, 24538, 15654, 16516, 780, 23175, 10709⟩ [10395, 26884, 27640, 8885, 21773, 18431, 17070, 16209, 5436, 19452, 16501, 9450, 1143, 11337, 17768, 25881, 9075, 1098] = some ⟨20209, 9358, 18925, 2179, 5034, 27542, 7165, 8900⟩ := by rfl
private lemma bs_167_7 : bothStep 27889 4648 5020 126 ⟨20209, 9358, 18925, 2179, 5034, 27542, 7165, 8900⟩ [24185, 21187, 17377, 21928, 22607, 2726, 13112, 8470, 3076, 14657, 10711, 22873, 22112, 21164, 26907, 20868, 18399, 13656] = some ⟨24634, 9577, 2408, 24939, 251, 23717, 2312, 16443⟩ := by rfl
private lemma bs_167_8 : bothStep 27889 4648 5020 144 ⟨24634, 9577, 2408, 24939, 251, 23717, 2312, 16443⟩ [18529, 19731, 20163, 11792, 7623, 4248, 23302, 5833, 7425, 25370, 19129, 25935, 6884, 13506, 19348, 13165, 25651, 19163] = some ⟨20760, 16523, 21873, 18684, 9813, 22737, 6691, 7698⟩ := by rfl
private lemma bs_167_9 : bothStep 27889 4648 5020 162 ⟨20760, 16523, 21873, 18684, 9813, 22737, 6691, 7698⟩ [15475, 6930, 27721] = some ⟨8573, 25719, 25985, 18035, 2666, 15982, 12728, 14884⟩ := by rfl
private lemma ok_167 : CongSq (S0 (-6) 167) ((jacobiSym 3 167 : ℚ) * S0 (-50) 167) 167 := by
  have h0 : bothInv (167 * 167) 4648 5020 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h0 bs_167_0
  have h2 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h1 bs_167_1
  have h3 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h2 bs_167_2
  have h4 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h3 bs_167_3
  have h5 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h4 bs_167_4
  have h6 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h5 bs_167_5
  have h7 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h6 bs_167_6
  have h8 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h7 bs_167_7
  have h9 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h8 bs_167_8
  have h10 := bothStep_sound (by norm_num : 1 < 167 * 167) _ _ _ _ h9 bs_167_9
  exact finish_both (by norm_num) (by omega) ⟨8573, 25719, 25985, 18035, 2666, 15982, 12728, 14884⟩ h10 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_173_0 : bothStep 29929 4988 11373 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [14965, 19953, 22447, 5986, 24941, 21378, 26188, 6651, 2993, 16325, 27435, 9209, 10689, 21948, 13094, 26408, 18290, 22053] = some ⟨20077, 22584, 15093, 19444, 12746, 24037, 20611, 15674⟩ := by rfl
private lemma bs_173_1 : bothStep 29929 4988 11373 18 ⟨20077, 22584, 15093, 19444, 12746, 24037, 20611, 15674⟩ [16461, 7126, 23127, 24724, 28682, 7183, 19569, 2217, 20309, 28897, 10974, 10620, 6547, 15418, 13204, 22233, 9145, 22649] = some ⟨20172, 11519, 311, 16025, 5904, 27953, 11988, 17229⟩ := by rfl
private lemma bs_173_2 : bothStep 29929 4988 11373 36 ⟨20172, 11519, 311, 16025, 5904, 27953, 11988, 17229⟩ [25991, 13046, 23195, 730, 3563, 29233, 26528, 7316, 12362, 21014, 14341, 3054, 18556, 18779, 24749, 5647, 16073, 3265] = some ⟨5342, 16562, 29534, 4907, 10878, 211, 11055, 27657⟩ := by rfl
private lemma bs_173_3 : bothStep 29929 4988 11373 54 ⟨5342, 16562, 29534, 4907, 10878, 211, 11055, 27657⟩ [25119, 7351, 29413, 5580, 5487, 12266, 5310, 22328, 18238, 25785, 7709, 25462, 6602, 28194, 26081, 11803, 19537, 410] = some ⟨27113, 28970, 17979, 509, 19860, 13806, 1867, 28873⟩ := by rfl
private lemma bs_173_4 : bothStep 29929 4988 11373 72 ⟨27113, 28970, 17979, 509, 19860, 13806, 1867, 28873⟩ [26289, 22347, 27960, 23710, 6523, 12502, 26562, 739, 365, 7933, 16746, 23239, 29581, 29585, 13264, 10761, 3658, 26969] = some ⟨18148, 28457, 23110, 1850, 26007, 2070, 25434, 24822⟩ := by rfl
private lemma bs_173_5 : bothStep 29929 4988 11373 90 ⟨18148, 28457, 23110, 1850, 26007, 2070, 25434, 24822⟩ [6181, 3540, 10507, 22368, 22135, 26535, 1527, 25092, 9278, 15409, 24354, 27895, 27339, 7411, 17788, 10629, 23001, 17573] = some ⟨27143, 28447, 17350, 12791, 21547, 14592, 22690, 16049⟩ := by rfl
private lemma bs_173_6 : bothStep 29929 4988 11373 108 ⟨27143, 28447, 17350, 12791, 21547, 14592, 22690, 16049⟩ [16597, 17526, 27524, 28075, 18640, 28888, 29671, 14325, 2790, 29426, 17708, 17809, 6133, 20196, 2655, 19394, 11164, 15318] = some ⟨14415, 7235, 24931, 3837, 9558, 9953, 7462, 21027⟩ := by rfl
private lemma bs_173_7 : bothStep 29929 4988 11373 126 ⟨14415, 7235, 24931, 3837, 9558, 9953, 7462, 21027⟩ [9119, 29697, 27857, 16678, 18819, 7426, 12731, 12415, 3301, 10923, 14097, 12919, 28005, 16981, 20866, 3558, 24733, 17751] = some ⟨15584, 26132, 14339, 7998, 15238, 17764, 14142, 29346⟩ := by rfl
private lemma bs_173_8 : bothStep 29929 4988 11373 144 ⟨15584, 26132, 14339, 7998, 15238, 17764, 14142, 29346⟩ [205, 1018, 28109, 16471, 26138, 22199, 13980, 16236, 11855, 2124, 18226, 21160, 6251, 21835, 13281, 3532, 15334, 8079] = some ⟨14422, 2183, 10108, 10122, 14267, 26154, 8007, 16246⟩ := by rfl
private lemma bs_173_9 : bothStep 29929 4988 11373 162 ⟨14422, 2183, 10108, 10122, 14267, 26154, 8007, 16246⟩ [15147, 21041, 18931, 9140, 8373, 16824, 26584, 22403, 29755] = some ⟨9630, 28544, 5086, 25084, 29577, 18634, 15910, 23413⟩ := by rfl
private lemma ok_173 : CongSq (S0 (-6) 173) ((jacobiSym 3 173 : ℚ) * S0 (-50) 173) 173 := by
  have h0 : bothInv (173 * 173) 4988 11373 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h0 bs_173_0
  have h2 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h1 bs_173_1
  have h3 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h2 bs_173_2
  have h4 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h3 bs_173_3
  have h5 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h4 bs_173_4
  have h6 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h5 bs_173_5
  have h7 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h6 bs_173_6
  have h8 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h7 bs_173_7
  have h9 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h8 bs_173_8
  have h10 := bothStep_sound (by norm_num : 1 < 173 * 173) _ _ _ _ h9 bs_173_9
  exact finish_both (by norm_num) (by omega) ⟨9630, 28544, 5086, 25084, 29577, 18634, 15910, 23413⟩ h10 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_179_0 : bothStep 32041 5340 7049 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [16021, 21361, 24031, 25633, 26701, 13732, 28036, 28481, 28837, 17477, 29371, 24647, 6866, 29905, 14018, 24502, 30261, 13491] = some ⟨6361, 27941, 30238, 10635, 4531, 14007, 17254, 19294⟩ := by rfl
private lemma bs_179_1 : bothStep 32041 5340 7049 18 ⟨6361, 27941, 30238, 10635, 4531, 14007, 17254, 19294⟩ [30439, 25938, 24759, 15324, 30706, 17943, 28344, 20174, 3433, 24307, 30973, 12403, 7009, 16506, 12251, 21971, 31151, 866] = some ⟨30275, 31933, 27993, 23626, 23721, 9006, 18561, 10712⟩ := by rfl
private lemma bs_179_2 : bothStep 32041 5340 7049 36 ⟨30275, 31933, 27993, 23626, 23721, 9006, 18561, 10712⟩ [22766, 18896, 31240, 1563, 12969, 5216, 28400, 31329, 7662, 19770, 15353, 6539, 24992, 29528, 14172, 25391, 10087, 22720] = some ⟨18295, 22912, 4451, 28007, 14337, 1625, 152, 31863⟩ := by rfl
private lemma bs_179_3 : bothStep 32041 5340 7049 54 ⟨18295, 22912, 4451, 28007, 14337, 1625, 152, 31863⟩ [17737, 4497, 28174, 23895, 31507, 9980, 22222, 8646, 19525, 24154, 8253, 27737, 22146, 5108, 27006, 17600, 31596, 26774] = some ⟨22372, 12526, 17925, 25011, 13840, 12265, 4511, 15545⟩ := by rfl
private lemma bs_179_4 : bothStep 32041 5340 7049 72 ⟨22372, 12526, 17925, 25011, 13840, 12265, 4511, 15545⟩ [433, 5981, 11383, 7074, 9448, 4867, 15620, 17405, 16802, 21232, 22505, 24125, 2608, 29463, 14200, 31681, 31685, 3521] = some ⟨5131, 20134, 20297, 14314, 4803, 24054, 14849, 23877⟩ := by rfl
private lemma bs_179_5 : bothStep 32041 5340 7049 90 ⟨5131, 20134, 20297, 14314, 4803, 24054, 14849, 23877⟩ [3831, 25495, 9885, 28331, 23697, 8258, 19290, 5502, 12496, 6662, 14764, 27997, 7086, 18004, 28716, 23357, 21064, 6467] = some ⟨26587, 24238, 14015, 31853, 6554, 13263, 5067, 11170⟩ := by rfl
private lemma bs_179_6 : bothStep 32041 5340 7049 108 ⟨26587, 24238, 14015, 31853, 6554, 13263, 5067, 11170⟩ [11360, 10969, 24889, 23251, 18269, 9473, 14087, 16979, 27968, 30964, 31774, 30717, 4990, 521, 11111, 16405, 4323, 6055] = some ⟨25439, 2363, 8368, 6802, 26208, 1123, 22107, 18846⟩ := by rfl
private lemma bs_179_7 : bothStep 32041 5340 7049 126 ⟨25439, 2363, 8368, 6802, 26208, 1123, 22107, 18846⟩ [25783, 12419, 12077, 4158, 20147, 29391, 29889, 10443, 11073, 30170, 2554, 21207, 13503, 6590, 8800, 28456, 15798, 24086] = some ⟨20234, 12777, 31903, 13668, 4502, 29771, 28757, 18102⟩ := by rfl
private lemma bs_179_8 : bothStep 32041 5340 7049 144 ⟨20234, 12777, 31903, 13668, 4502, 29771, 28757, 18102⟩ [13387, 12860, 16237, 26665, 19011, 5517, 21712, 20523, 3537, 15297, 4724, 2449, 18454, 19144, 7810, 15921, 24723, 1376] = some ⟨9967, 16025, 31642, 23547, 20486, 20823, 25806, 14171⟩ := by rfl
private lemma bs_179_9 : bothStep 32041 5340 7049 162 ⟨9967, 16025, 31642, 23547, 20486, 20823, 25806, 14171⟩ [8401, 28934, 10616, 26477, 27273, 9290, 28083, 1499, 1304, 4445, 30752, 30027, 7100, 7965, 31861] = some ⟨17960, 21839, 18652, 29178, 25412, 20177, 30515, 16766⟩ := by rfl
private lemma ok_179 : CongSq (S0 (-6) 179) ((jacobiSym 3 179 : ℚ) * S0 (-50) 179) 179 := by
  have h0 : bothInv (179 * 179) 5340 7049 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h0 bs_179_0
  have h2 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h1 bs_179_1
  have h3 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h2 bs_179_2
  have h4 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h3 bs_179_3
  have h5 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h4 bs_179_4
  have h6 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h5 bs_179_5
  have h7 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h6 bs_179_6
  have h8 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h7 bs_179_7
  have h9 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h8 bs_179_8
  have h10 := bothStep_sound (by norm_num : 1 < 179 * 179) _ _ _ _ h9 bs_179_9
  exact finish_both (by norm_num) (by omega) ⟨17960, 21839, 18652, 29178, 25412, 20177, 30515, 16766⟩ h10 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_181_0 : bothStep 32761 5460 26864 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [16381, 21841, 24571, 26209, 27301, 28081, 28666, 29121, 29485, 20848, 30031, 30241, 30421, 30577, 14333, 15417, 30941, 25864] = some ⟨30174, 1158, 25198, 17835, 21947, 18222, 28041, 27694⟩ := by rfl
private lemma bs_181_1 : bothStep 32761 5460 26864 18 ⟨30174, 1158, 25198, 17835, 21947, 18222, 28041, 27694⟩ [31123, 31201, 10424, 7122, 31396, 11794, 31501, 9707, 31591, 14686, 31669, 27477, 23547, 28790, 24089, 31825, 31851, 26563] = some ⟨12095, 5030, 10809, 25617, 18587, 8549, 5406, 25483⟩ := by rfl
private lemma bs_181_2 : bothStep 32761 5460 26864 36 ⟨12095, 5030, 10809, 25617, 18587, 8549, 5406, 25483⟩ [12932, 31921, 31942, 15981, 31981, 19809, 5212, 32033, 3561, 16032, 15698, 18052, 5897, 5139, 32131, 9272, 21234, 17274] = some ⟨21119, 22885, 24353, 7108, 21678, 1323, 1284, 12347⟩ := by rfl
private lemma bs_181_3 : bothStep 32761 5460 26864 54 ⟨21119, 22885, 24353, 7108, 21678, 1323, 1284, 12347⟩ [32176, 30462, 7343, 6108, 32215, 8056, 30119, 32241, 28154, 32257, 14395, 16625, 28425, 2374, 32293, 11997, 32306, 14361] = some ⟨18709, 3806, 31200, 22462, 11824, 28371, 17839, 4411⟩ := by rfl
private lemma bs_181_4 : bothStep 32761 5460 26864 72 ⟨18709, 3806, 31200, 22462, 11824, 28371, 17839, 4411⟩ [29662, 25772, 6466, 26379, 32341, 23223, 15971, 14156, 24371, 17762, 32371, 22740, 26285, 26736, 2606, 29080, 32397, 32401] = some ⟨16300, 27493, 19357, 23380, 1447, 7782, 8483, 32522⟩ := by rfl
private lemma bs_181_5 : bothStep 32761 5460 26864 90 ⟨16300, 27493, 19357, 23380, 1447, 7782, 8483, 32522⟩ [18161, 9159, 8016, 11725, 7849, 22291, 9026, 20517, 19329, 9731, 18950, 13995, 32446, 32449, 4636, 13778, 10617, 7514] = some ⟨21037, 5003, 6509, 1478, 11900, 13996, 24838, 4452⟩ := by rfl
private lemma bs_181_6 : bothStep 32761 5460 26864 108 ⟨21037, 5003, 6509, 1478, 11900, 13996, 24838, 4452⟩ [8637, 30695, 16088, 25513, 15231, 21081, 20052, 32481, 3054, 20923, 32488, 31678, 4028, 5327, 31440, 8911, 32501, 13156] = some ⟨14832, 13502, 25208, 9154, 31369, 23488, 28293, 2452⟩ := by rfl
private lemma bs_181_7 : bothStep 32761 5460 26864 126 ⟨14832, 13502, 25208, 9154, 31369, 23488, 28293, 2452⟩ [14077, 6603, 32509, 29760, 23578, 8375, 24693, 21598, 30593, 9087, 1187, 22862, 32527, 5344, 22379, 11684, 16153, 29146] = some ⟨3181, 25853, 28591, 8602, 15789, 8632, 29817, 9198⟩ := by rfl
private lemma bs_181_8 : bothStep 32761 5460 26864 144 ⟨3181, 25853, 28591, 8602, 15789, 8632, 29817, 9198⟩ [23561, 27858, 14831, 22427, 12886, 27337, 3233, 1713, 29570, 25152, 32551, 32135, 27992, 14011, 24366, 19738, 7078, 16481] = some ⟨9724, 3451, 19195, 20666, 8086, 6743, 28752, 29934⟩ := by rfl
private lemma bs_181_9 : bothStep 32761 5460 26864 162 ⟨9724, 3451, 19195, 20666, 8086, 6743, 28752, 29934⟩ [28566, 5758, 8881, 4512, 32566, 27527, 11370, 10154, 29523, 18937, 13368, 6365, 1303, 2036, 14540, 24525, 32579] = some ⟨23832, 5974, 32544, 31676, 17370, 24747, 9292, 25404⟩ := by rfl
private lemma ok_181 : CongSq (S0 (-6) 181) ((jacobiSym 3 181 : ℚ) * S0 (-50) 181) 181 := by
  have h0 : bothInv (181 * 181) 5460 26864 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h0 bs_181_0
  have h2 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h1 bs_181_1
  have h3 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h2 bs_181_2
  have h4 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h3 bs_181_3
  have h5 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h4 bs_181_4
  have h6 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h5 bs_181_5
  have h7 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h6 bs_181_6
  have h8 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h7 bs_181_7
  have h9 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h8 bs_181_8
  have h10 := bothStep_sound (by norm_num : 1 < 181 * 181) _ _ _ _ h9 bs_181_9
  exact finish_both (by norm_num) (by omega) ⟨23832, 5974, 32544, 31676, 17370, 24747, 9292, 25404⟩ h10 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_191_0 : bothStep 36481 6080 15322 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [18241, 24321, 27361, 29185, 30401, 26058, 31921, 8107, 32833, 6633, 33441, 11225, 13029, 34049, 34201, 2146, 22294, 34561] = some ⟨30802, 10633, 35639, 18554, 6882, 26078, 17161, 23666⟩ := by rfl
private lemma bs_191_1 : bothStep 36481 6080 15322 18 ⟨30802, 10633, 35639, 18554, 6882, 26078, 17161, 23666⟩ [34657, 8686, 21557, 23792, 34961, 5837, 23853, 27023, 24755, 1258, 35265, 30597, 35341, 2211, 1073, 19804, 11147, 986] = some ⟨28846, 28844, 3571, 24595, 9586, 19763, 27979, 35823⟩ := by rfl
private lemma bs_191_2 : bothStep 36481 6080 15322 36 ⟨28846, 28844, 3571, 24595, 9586, 19763, 27979, 35823⟩ [35521, 15902, 35569, 28473, 4343, 4242, 29019, 23510, 11896, 20181, 35721, 34992, 21159, 25036, 30167, 19273, 31752, 15919] = some ⟨17872, 18003, 13850, 1423, 13204, 12427, 28866, 4440⟩ := by rfl
private lemma bs_191_3 : bothStep 36481 6080 15322 54 ⟨17872, 18003, 13850, 1423, 13204, 12427, 28866, 4440⟩ [30618, 35841, 629, 19168, 35873, 11961, 33539, 27216, 35911, 2245, 19346, 1089, 18777, 20091, 9902, 5652, 23814, 24987] = some ⟨629, 36279, 6533, 15238, 32238, 10583, 15528, 29772⟩ := by rfl
private lemma bs_191_4 : bothStep 36481 6080 15322 72 ⟨629, 36279, 6533, 15238, 32238, 10583, 15528, 29772⟩ [493, 14106, 36001, 32217, 7951, 6465, 36025, 21168, 32477, 29009, 20412, 29614, 2121, 24740, 32750, 4099, 11755, 32873] = some ⟨18418, 22699, 24467, 31984, 20955, 4709, 4998, 10223⟩ := by rfl
private lemma bs_191_5 : bothStep 36481 6080 15322 90 ⟨18418, 22699, 24467, 31984, 20955, 4709, 4998, 10223⟩ [5948, 10199, 28331, 36097, 36101, 16172, 17496, 737, 28820, 1806, 12518, 23022, 33324, 30922, 27877, 6137, 15876, 31126] = some ⟨28579, 4788, 15767, 1825, 2917, 6256, 8986, 14254⟩ := by rfl
private lemma bs_191_6 : bothStep 36481 6080 15322 108 ⟨28579, 4788, 15767, 1825, 2917, 6256, 8986, 14254⟩ [26200, 12489, 15309, 14205, 36161, 26647, 18555, 17461, 9584, 31576, 36177, 603, 24221, 9491, 35010, 23056, 13608, 35332] = some ⟨20997, 132, 10797, 10696, 10244, 936, 10679, 8231⟩ := by rfl
private lemma bs_191_7 : bothStep 36481 6080 15322 126 ⟨20997, 132, 10797, 10696, 10244, 936, 10679, 8231⟩ [36196, 1414, 19363, 22000, 9673, 20572, 18785, 19997, 27629, 1864, 28286, 19684, 4951, 6727, 2826, 34185, 11907, 14844] = some ⟨28995, 14700, 26876, 18281, 17916, 3219, 28294, 19714⟩ := by rfl
private lemma bs_191_8 : bothStep 36481 6080 15322 144 ⟨28995, 14700, 26876, 18281, 17916, 3219, 28294, 19714⟩ [30734, 11664, 18487, 28891, 7053, 12563, 36241, 32666, 34349, 28008, 22216, 2556, 21473, 30745, 36253, 13822, 10584, 31781] = some ⟨22132, 12329, 24036, 1375, 28613, 2301, 31548, 23611⟩ := by rfl
private lemma bs_191_9 : bothStep 36481 6080 15322 162 ⟨22132, 12329, 24036, 1375, 28613, 2301, 31548, 23611⟩ [34479, 29627, 32745, 25777, 10206, 31732, 14807, 11947, 19301, 24883, 12370, 11257, 16375, 30710, 20290, 27106, 24118, 7659] = some ⟨14526, 9376, 7281, 19817, 26709, 30714, 9127, 34648⟩ := by rfl
private lemma bs_191_10 : bothStep 36481 6080 15322 180 ⟨14526, 9376, 7281, 19817, 26709, 30714, 9127, 34648⟩ [34677, 3987, 2974, 29382, 23340, 6828, 32406, 9072, 36289] = some ⟨15153, 8978, 15051, 2293, 4196, 35667, 14920, 30496⟩ := by rfl
private lemma ok_191 : CongSq (S0 (-6) 191) ((jacobiSym 3 191 : ℚ) * S0 (-50) 191) 191 := by
  have h0 : bothInv (191 * 191) 6080 15322 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h0 bs_191_0
  have h2 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h1 bs_191_1
  have h3 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h2 bs_191_2
  have h4 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h3 bs_191_3
  have h5 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h4 bs_191_4
  have h6 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h5 bs_191_5
  have h7 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h6 bs_191_6
  have h8 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h7 bs_191_7
  have h9 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h8 bs_191_8
  have h10 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h9 bs_191_9
  have h11 := bothStep_sound (by norm_num : 1 < 191 * 191) _ _ _ _ h10 bs_191_10
  exact finish_both (by norm_num) (by omega) ⟨15153, 8978, 15051, 2293, 4196, 35667, 14920, 30496⟩ h11 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_193_0 : bothStep 37249 6208 36504 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [18625, 24833, 27937, 7450, 31041, 15964, 32593, 20694, 3725, 23704, 34145, 8596, 7982, 27316, 34921, 17529, 10347, 3921] = some ⟨11729, 8606, 31031, 25466, 33386, 14818, 36991, 8343⟩ := by rfl
private lemma bs_193_1 : bothStep 37249 6208 36504 18 ⟨11729, 8606, 31031, 25466, 33386, 14818, 36991, 8343⟩ [20487, 30154, 11852, 34010, 35697, 1490, 4298, 6898, 3991, 25689, 13658, 14419, 36085, 32734, 27389, 32992, 23798, 26175] = some ⟨18048, 23221, 30950, 25705, 23169, 27518, 19520, 24761⟩ := by rfl
private lemma bs_193_2 : bothStep 37249 6208 36504 36 ⟨18048, 23221, 30950, 25705, 23169, 27518, 19520, 24761⟩ [20585, 27698, 28868, 35432, 15077, 33784, 5926, 33938, 17005, 11888, 36473, 28887, 745, 5843, 2149, 11245, 3449, 34540] = some ⟨12024, 33968, 34495, 19413, 7500, 34170, 20239, 819⟩ := by rfl
private lemma bs_193_3 : bothStep 37249 6208 36504 54 ⟨12024, 33968, 34495, 19413, 7500, 34170, 20239, 819⟩ [20620, 1307, 31469, 35355, 6829, 15266, 25834, 34884, 36667, 9169, 16367, 25018, 32319, 23753, 16496, 21510, 11899, 11736] = some ⟨31883, 35627, 15961, 20233, 7222, 5403, 9392, 26703⟩ := by rfl
private lemma bs_193_4 : bothStep 37249 6208 36504 72 ⟨31883, 35627, 15961, 20233, 7222, 5403, 9392, 26703⟩ [31712, 12913, 28917, 35314, 13849, 36306, 14434, 27132, 17716, 26927, 26163, 33305, 16892, 8563, 2963, 22182, 16969, 1228] = some ⟨18667, 22378, 19327, 406, 915, 13553, 28255, 24995⟩ := by rfl
private lemma bs_193_5 : bothStep 37249 6208 36504 90 ⟨18667, 22378, 19327, 406, 915, 13553, 28255, 24995⟩ [27127, 29639, 5944, 8234, 36861, 36865, 33068, 35744, 18997, 35405, 21546, 14104, 19699, 35830, 24247, 25761, 20349, 32123] = some ⟨18918, 3443, 33552, 26133, 4010, 18995, 18615, 22594⟩ := by rfl
private lemma bs_193_6 : bothStep 37249 6208 36504 108 ⟨18918, 3443, 33552, 26133, 4010, 18995, 18615, 22594⟩ [17270, 8725, 10310, 33623, 19278, 6802, 34359, 21649, 36302, 18468, 22039, 15700, 7633, 24227, 12917, 298, 17442, 2933] = some ⟨4816, 15639, 26476, 7676, 4954, 14466, 23495, 31545⟩ := by rfl
private lemma bs_193_7 : bothStep 37249 6208 36504 126 ⟨4816, 15639, 26476, 7676, 4954, 14466, 23495, 31545⟩ [36958, 36094, 23209, 9099, 26808, 16524, 12509, 23729, 34784, 17401, 30501, 24922, 8248, 16379, 10755, 7554, 24574, 34937] = some ⟨29519, 759, 25241, 13565, 8684, 26442, 3143, 19250⟩ := by rfl
private lemma bs_193_8 : bothStep 37249 6208 36504 144 ⟨29519, 759, 25241, 13565, 8684, 26442, 3143, 19250⟩ [5868, 9629, 15856, 250, 25081, 31822, 33083, 14364, 17657, 32683, 25549, 12100, 18153, 28581, 7217, 31465, 13566, 5256] = some ⟨32103, 17042, 33957, 13870, 15057, 32574, 35388, 15379⟩ := by rfl
private lemma bs_193_9 : bothStep 37249 6208 36504 162 ⟨32103, 17042, 33957, 13870, 15057, 32574, 35388, 15379⟩ [8858, 36346, 32088, 32565, 31706, 26449, 35277, 12852, 8446, 3445, 22906, 21498, 20106, 11785, 11091, 4370, 27109, 28194] = some ⟨9986, 1464, 1025, 24030, 17747, 8990, 14144, 363⟩ := by rfl
private lemma bs_193_10 : bothStep 37249 6208 36504 180 ⟨9986, 1464, 1025, 24030, 17747, 8990, 14144, 363⟩ [614, 17505, 32188, 5235, 33444, 32070, 2972, 11628, 4117, 27888, 37055] = some ⟨30044, 15634, 29799, 36862, 32225, 336, 7418, 2959⟩ := by rfl
private lemma ok_193 : CongSq (S0 (-6) 193) ((jacobiSym 3 193 : ℚ) * S0 (-50) 193) 193 := by
  have h0 : bothInv (193 * 193) 6208 36504 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h0 bs_193_0
  have h2 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h1 bs_193_1
  have h3 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h2 bs_193_2
  have h4 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h3 bs_193_3
  have h5 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h4 bs_193_4
  have h6 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h5 bs_193_5
  have h7 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h6 bs_193_6
  have h8 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h7 bs_193_7
  have h9 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h8 bs_193_8
  have h10 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h9 bs_193_9
  have h11 := bothStep_sound (by norm_num : 1 < 193 * 193) _ _ _ _ h10 bs_193_10
  exact finish_both (by norm_num) (by omega) ⟨30044, 15634, 29799, 36862, 32225, 336, 7418, 2959⟩ h11 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_197_0 : bothStep 38809 6468 30271 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [19405, 25873, 29107, 7762, 32341, 33265, 33958, 34497, 3881, 35281, 35575, 8956, 36037, 28460, 16979, 20546, 36653, 24511] = some ⟨18675, 7747, 21671, 697, 32683, 16589, 4875, 7091⟩ := by rfl
private lemma bs_197_1 : bothStep 38809 6468 30271 18 ⟨18675, 7747, 21671, 697, 32683, 16589, 4875, 7091⟩ [21345, 36961, 37045, 33747, 37192, 17076, 4478, 11499, 37423, 5353, 14230, 26290, 27894, 37633, 10273, 6653, 37731, 29369] = some ⟨9196, 10989, 46, 14435, 38382, 302, 37826, 24103⟩ := by rfl
private lemma bs_197_2 : bothStep 38809 6468 30271 36 ⟨9196, 10989, 46, 14435, 38382, 302, 37826, 24103⟩ [31660, 28858, 30077, 15145, 37885, 25271, 37927, 22423, 36278, 23946, 18596, 38017, 8538, 19785, 2239, 2929, 25154, 14818] = some ⟨858, 5052, 5884, 33162, 15599, 3517, 27551, 37461⟩ := by rfl
private lemma bs_197_3 : bothStep 38809 6468 30271 54 ⟨858, 5052, 5884, 33162, 15599, 3517, 27551, 37461⟩ [38116, 34043, 22081, 32889, 7115, 8907, 13145, 38193, 13947, 9553, 38221, 26645, 24541, 11249, 22731, 18038, 38270, 24455] = some ⟨1826, 16096, 19056, 15151, 27093, 13586, 12356, 9595⟩ := by rfl
private lemma bs_197_4 : bothStep 38809 6468 30271 72 ⟨1826, 16096, 19056, 15151, 27093, 13586, 12356, 9595⟩ [34089, 5692, 15830, 38305, 14429, 36844, 34443, 3833, 26977, 8884, 38347, 11871, 32040, 27657, 38368, 30960, 30616, 23456] = some ⟨27897, 9516, 34349, 13105, 14375, 14291, 24004, 35698⟩ := by rfl
private lemma bs_197_5 : bothStep 38809 6468 30271 90 ⟨27897, 9516, 34349, 13105, 14375, 14291, 24004, 35698⟩ [18139, 34636, 11973, 12664, 9298, 17204, 38413, 38417, 4269, 1537, 29297, 33534, 20524, 15154, 20869, 35182, 12577, 30976] = some ⟨16067, 34994, 23137, 16953, 35180, 28027, 9787, 27639⟩ := by rfl
private lemma bs_197_6 : bothStep 38809 6468 30271 108 ⟨16067, 34994, 23137, 16953, 35180, 28027, 9787, 27639⟩ [7409, 22726, 19058, 20950, 36426, 22273, 30445, 35492, 35849, 36200, 22962, 27904, 23858, 30921, 25977, 11177, 38501, 3667] = some ⟨20456, 33034, 25196, 2395, 32506, 8083, 19871, 18684⟩ := by rfl
private lemma bs_197_7 : bothStep 38809 6468 30271 126 ⟨20456, 33034, 25196, 2395, 32506, 8083, 19871, 18684⟩ [26378, 21360, 24181, 37624, 38515, 20134, 32727, 33347, 31675, 5099, 25029, 37413, 30770, 7982, 9019, 32567, 19135, 24356] = some ⟨17167, 29824, 22667, 34628, 36032, 3792, 34313, 5128⟩ := by rfl
private lemma bs_197_8 : bothStep 38809 6468 30271 144 ⟨17167, 29824, 22667, 34628, 36032, 3792, 34313, 5128⟩ [31632, 38545, 36449, 24744, 2846, 19276, 7915, 6595, 38557, 5258, 26619, 16809, 18422, 26849, 36626, 4821, 21321, 18095] = some ⟨7852, 2883, 24027, 18401, 13560, 34908, 29948, 81⟩ := by rfl
private lemma bs_197_9 : bothStep 38809 6468 30271 162 ⟨7852, 2883, 24027, 18401, 13560, 34908, 29948, 81⟩ [32893, 30812, 4442, 34626, 38578, 30542, 25340, 24284, 16020, 19741, 33233, 24616, 19184, 10963, 15480, 17128, 15308, 23800] = some ⟨13996, 6194, 6914, 17309, 21509, 19723, 14515, 31844⟩ := by rfl
private lemma bs_197_10 : bothStep 38809 6468 30271 180 ⟨13996, 6194, 6914, 17309, 21509, 19723, 14515, 31844⟩ [11728, 2969, 28474, 36921, 17318, 8924, 25391, 12731, 6332, 24789, 4649, 2413, 8602, 29057, 38611] = some ⟨33030, 21078, 29471, 30534, 7086, 20241, 22782, 37693⟩ := by rfl
private lemma ok_197 : CongSq (S0 (-6) 197) ((jacobiSym 3 197 : ℚ) * S0 (-50) 197) 197 := by
  have h0 : bothInv (197 * 197) 6468 30271 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h0 bs_197_0
  have h2 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h1 bs_197_1
  have h3 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h2 bs_197_2
  have h4 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h3 bs_197_3
  have h5 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h4 bs_197_4
  have h6 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h5 bs_197_5
  have h7 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h6 bs_197_6
  have h8 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h7 bs_197_7
  have h9 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h8 bs_197_8
  have h10 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h9 bs_197_9
  have h11 := bothStep_sound (by norm_num : 1 < 197 * 197) _ _ _ _ h10 bs_197_10
  exact finish_both (by norm_num) (by omega) ⟨33030, 21078, 29471, 30534, 7086, 20241, 22782, 37693⟩ h11 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_199_0 : bothStep 39601 6600 792 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [19801, 26401, 29701, 31681, 33001, 16972, 34651, 35201, 35641, 36001, 36301, 12185, 8486, 36961, 37126, 4659, 37401, 31264] = some ⟨39505, 33687, 16919, 7033, 11681, 36755, 33269, 977⟩ := by rfl
private lemma bs_199_1 : bothStep 39601 6600 792 18 ⟨39505, 33687, 16919, 7033, 11681, 36755, 33269, 977⟩ [37621, 32058, 37801, 24105, 37951, 38017, 25893, 24934, 4243, 12290, 38281, 14052, 18563, 38401, 22130, 27155, 38501, 10703] = some ⟨38132, 24224, 2329, 3343, 20316, 21112, 29125, 38009⟩ := by rfl
private lemma bs_199_2 : bothStep 39601 6600 792 36 ⟨38132, 24224, 2329, 3343, 20316, 21112, 29125, 38009⟩ [15632, 17262, 38611, 31874, 16029, 20261, 38701, 38721, 31853, 33703, 38776, 30711, 38809, 1553, 32747, 27646, 12467, 38881] = some ⟨5227, 32955, 15402, 4845, 22004, 29566, 25805, 1746⟩ := by rfl
private lemma bs_199_3 : bothStep 39601 6600 792 54 ⟨5227, 32955, 15402, 4845, 22004, 29566, 25805, 1746⟩ [21922, 36822, 6145, 36245, 38941, 3246, 7026, 10686, 29082, 2437, 39001, 29553, 11065, 8035, 33378, 25657, 39051, 13562] = some ⟨17390, 30439, 25681, 18665, 18234, 7289, 18279, 34424⟩ := by rfl
private lemma bs_199_4 : bothStep 39601 6600 792 72 ⟨17390, 30439, 25681, 18665, 18234, 7289, 18279, 34424⟩ [25152, 39073, 7816, 5143, 8631, 30578, 39106, 34712, 15937, 27673, 27815, 8852, 29931, 17297, 39151, 29812, 39161, 7398] = some ⟨3949, 24577, 20012, 20625, 17176, 6430, 35449, 24831⟩ := by rfl
private lemma bs_199_5 : bothStep 39601 6600 792 90 ⟨3949, 24577, 20012, 20625, 17176, 6430, 35449, 24831⟩ [35727, 4684, 36652, 14173, 19388, 12656, 35156, 39201, 39205, 21957, 20577, 8074, 36174, 22252, 13823, 25167, 26034, 5813] = some ⟨22496, 29980, 33478, 28943, 14190, 35483, 27496, 16025⟩ := by rfl
private lemma bs_199_6 : bothStep 39601 6600 792 108 ⟨22496, 29980, 33478, 28943, 14190, 35483, 27496, 16025⟩ [39241, 16768, 10961, 10864, 18411, 4821, 22873, 5754, 37923, 28952, 39271, 10473, 1623, 23825, 3513, 31364, 5343, 36171] = some ⟨3390, 2221, 21637, 33054, 23205, 37533, 12670, 36126⟩ := by rfl
private lemma bs_199_7 : bothStep 39601 6600 792 126 ⟨3390, 2221, 21637, 33054, 23205, 37533, 12670, 36126⟩ [14541, 19954, 21019, 14208, 39301, 38410, 34577, 12907, 25333, 4914, 23818, 2849, 16689, 37635, 32629, 11908, 39326, 2458] = some ⟨38163, 12126, 37534, 7490, 28361, 24580, 5338, 6114⟩ := by rfl
private lemma bs_199_8 : bothStep 39601 6600 792 144 ⟨38163, 12126, 37534, 7490, 28361, 24580, 5338, 6114⟩ [6781, 10237, 12576, 37209, 39337, 31471, 3908, 13718, 22372, 26571, 24116, 35313, 15289, 35616, 19553, 31730, 17356, 24781] = some ⟨13549, 31947, 39228, 29972, 22476, 20287, 22151, 11078⟩ := by rfl
private lemma bs_199_9 : bothStep 39601 6600 792 162 ⟨13549, 31947, 39228, 29972, 22476, 20287, 22151, 11078⟩ [27769, 39361, 33637, 30590, 33708, 10076, 4426, 12274, 34766, 27240, 28449, 5431, 39376, 25282, 14906, 21681, 39381, 17722] = some ⟨26552, 21485, 16672, 19980, 27127, 1456, 9159, 21551⟩ := by rfl
private lemma bs_199_10 : bothStep 39601 6600 792 180 ⟨26552, 21485, 16672, 19980, 27127, 1456, 9159, 21551⟩ [3699, 1082, 37664, 17981, 2342, 18424, 18326, 3562, 26887, 38979, 9694, 27495, 6328, 27213, 17578, 9850, 39401] = some ⟨33896, 22088, 19542, 18508, 21088, 35969, 36402, 23217⟩ := by rfl
private lemma ok_199 : CongSq (S0 (-6) 199) ((jacobiSym 3 199 : ℚ) * S0 (-50) 199) 199 := by
  have h0 : bothInv (199 * 199) 6600 792 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h0 bs_199_0
  have h2 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h1 bs_199_1
  have h3 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h2 bs_199_2
  have h4 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h3 bs_199_3
  have h5 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h4 bs_199_4
  have h6 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h5 bs_199_5
  have h7 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h6 bs_199_6
  have h8 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h7 bs_199_7
  have h9 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h8 bs_199_8
  have h10 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h9 bs_199_9
  have h11 := bothStep_sound (by norm_num : 1 < 199 * 199) _ _ _ _ h10 bs_199_10
  exact finish_both (by norm_num) (by omega) ⟨33896, 22088, 19542, 18508, 21088, 35969, 36402, 23217⟩ h11 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_211_0 : bothStep 44521 7420 27603 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [22261, 29681, 33391, 35617, 37101, 38161, 38956, 24734, 40069, 32379, 40811, 34247, 41341, 41553, 19478, 23570, 12367, 32805] = some ⟨13285, 5432, 31920, 1872, 10224, 18480, 13702, 37123⟩ := by rfl
private lemma bs_211_1 : bothStep 44521 7420 27603 18 ⟨13285, 5432, 31920, 1872, 10224, 18480, 13702, 37123⟩ [42295, 42401, 38450, 19357, 42666, 33836, 39384, 23085, 42931, 36845, 43037, 8617, 9739, 10793, 11785, 43249, 28444, 13236] = some ⟨1197, 7446, 10853, 24419, 39389, 34330, 18973, 27343⟩ := by rfl
private lemma bs_211_2 : bothStep 44521 7420 27603 36 ⟨1197, 7446, 10853, 24419, 39389, 34330, 18973, 27343⟩ [38663, 26256, 43408, 35834, 43461, 8283, 19225, 13851, 31939, 40732, 21333, 24532, 16918, 22697, 19692, 43681, 33803, 15380] = some ⟨19973, 27343, 22695, 11217, 20691, 38671, 15043, 24424⟩ := by rfl
private lemma bs_211_3 : bothStep 44521 7420 27603 54 ⟨19973, 27343, 22695, 11217, 20691, 38671, 15043, 24424⟩ [43726, 10935, 40683, 24147, 43779, 24815, 26569, 28974, 27130, 33562, 27657, 1329, 28153, 36133, 43885, 33234, 14222, 39642] = some ⟨15597, 25200, 7651, 34030, 25513, 33509, 34689, 15680⟩ := by rfl
private lemma bs_211_4 : bothStep 44521 7420 27603 72 ⟨15597, 25200, 7651, 34030, 25513, 33509, 34689, 15680⟩ [6618, 26119, 41592, 23706, 13128, 39449, 21704, 7695, 17917, 2682, 43991, 4714, 26402, 27122, 31873, 36017, 29186, 30333] = some ⟨21664, 33970, 17898, 32984, 40894, 3731, 341, 19626⟩ := by rfl
private lemma bs_211_5 : bothStep 44521 7420 27603 90 ⟨21664, 33970, 17898, 32984, 40894, 3731, 341, 19626⟩ [38230, 32553, 20366, 6561, 32927, 22490, 12266, 18438, 8459, 42317, 33609, 30257, 9846, 44097, 44101, 39528, 39162, 8169] = some ⟨14766, 21558, 41453, 12436, 3545, 30372, 7925, 20517⟩ := by rfl
private lemma bs_211_6 : bothStep 44521 7420 27603 108 ⟨14766, 21558, 41453, 12436, 3545, 30372, 7925, 20517⟩ [7690, 4412, 21863, 394, 27728, 30584, 42602, 8752, 34334, 41528, 44150, 19133, 34668, 26785, 35545, 42384, 14487, 32602] = some ⟨181, 26079, 21972, 13465, 3986, 42834, 44031, 4516⟩ := by rfl
private lemma bs_211_7 : bothStep 44521 7420 27603 126 ⟨181, 26079, 21972, 13465, 3986, 42834, 44031, 4516⟩ [13565, 2761, 16781, 23450, 36089, 30127, 22925, 4617, 36337, 33472, 40327, 19538, 44203, 43258, 16617, 43587, 7111, 7369] = some ⟨27074, 862, 35627, 22321, 16149, 33461, 10830, 43403⟩ := by rfl
private lemma bs_211_8 : bothStep 44521 7420 27603 144 ⟨27074, 862, 35627, 22321, 16149, 33461, 10830, 43403⟩ [19821, 37858, 3309, 1494, 35320, 31548, 20796, 22406, 11853, 28436, 6564, 21268, 41985, 44241, 10852, 34566, 26108, 10106] = some ⟨5312, 29118, 25891, 31138, 23508, 7111, 37442, 41890⟩ := by rfl
private lemma bs_211_9 : bothStep 44521 7420 27603 162 ⟨5312, 29118, 25891, 31138, 23508, 7111, 37442, 41890⟩ [31219, 19967, 1341, 37323, 44256, 40306, 2357, 3645, 13201, 12610, 13561, 17554, 38197, 8049, 40269, 27608, 14593, 35666] = some ⟨27439, 39485, 33091, 39800, 21434, 29809, 8953, 28539⟩ := by rfl
private lemma bs_211_10 : bothStep 44521 7420 27603 180 ⟨27439, 39485, 33091, 39800, 21434, 29809, 8953, 28539⟩ [37427, 23112, 19115, 38264, 38537, 38569, 10183, 9658, 25541, 12354, 38724, 38062, 11245, 40868, 6133, 226, 9219, 17003] = some ⟨26220, 18222, 38649, 21643, 8854, 11987, 42130, 36642⟩ := by rfl
private lemma bs_211_11 : bothStep 44521 7420 27603 198 ⟨26220, 18222, 38649, 21643, 8854, 11987, 42130, 36642⟩ [26490, 443, 43419, 24344, 39065, 16071, 37389, 41725, 4923, 11077, 44309] = some ⟨28977, 41988, 20847, 15193, 27213, 21894, 7445, 30103⟩ := by rfl
private lemma ok_211 : CongSq (S0 (-6) 211) ((jacobiSym 3 211 : ℚ) * S0 (-50) 211) 211 := by
  have h0 : bothInv (211 * 211) 7420 27603 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h0 bs_211_0
  have h2 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h1 bs_211_1
  have h3 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h2 bs_211_2
  have h4 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h3 bs_211_3
  have h5 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h4 bs_211_4
  have h6 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h5 bs_211_5
  have h7 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h6 bs_211_6
  have h8 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h7 bs_211_7
  have h9 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h8 bs_211_8
  have h10 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h9 bs_211_9
  have h11 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h10 bs_211_10
  have h12 := bothStep_sound (by norm_num : 1 < 211 * 211) _ _ _ _ h11 bs_211_11
  exact finish_both (by norm_num) (by omega) ⟨28977, 41988, 20847, 15193, 27213, 21894, 7445, 30103⟩ h12 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_223_0 : bothStep 49729 8288 18897 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [24865, 33153, 37297, 9946, 41441, 42625, 43513, 11051, 4973, 27125, 45585, 11476, 46177, 36468, 46621, 11701, 30390, 7852] = some ⟨21086, 3665, 5880, 38328, 40978, 21382, 9241, 45136⟩ := by rfl
private lemma bs_223_1 : bothStep 49729 8288 18897 18 ⟨21086, 3665, 5880, 38328, 40978, 21382, 9241, 45136⟩ [27351, 47361, 38427, 32432, 47657, 11935, 5738, 20260, 47953, 8574, 18234, 9625, 48175, 25618, 30715, 8525, 15195, 48385] = some ⟨22675, 1693, 31546, 2129, 47070, 31227, 29862, 41435⟩ := by rfl
private lemma bs_223_2 : bothStep 49729 8288 18897 36 ⟨22675, 1693, 31546, 2129, 47070, 31227, 29862, 41435⟩ [3926, 36978, 38540, 37600, 48545, 2313, 44078, 12156, 16216, 32800, 48693, 41610, 30832, 37053, 2869, 6568, 10130, 5425] = some ⟨39762, 25830, 37969, 33066, 45466, 34160, 31399, 17118⟩ := by rfl
private lemma bs_223_3 : bothStep 49729 8288 18897 54 ⟨39762, 25830, 37969, 33066, 45466, 34160, 31399, 17118⟩ [48841, 35770, 4287, 31186, 9117, 10598, 29677, 15787, 48952, 12241, 12809, 43049, 40222, 27387, 29127, 15409, 32462, 27930] = some ⟨13280, 43595, 7870, 43896, 8763, 39297, 20346, 15054⟩ := by rfl
private lemma bs_223_4 : bothStep 49729 8288 18897 72 ⟨13280, 43595, 7870, 43896, 8763, 39297, 20346, 15054⟩ [49057, 37131, 1963, 3875, 18489, 16996, 19270, 39906, 18800, 45535, 49137, 12286, 26021, 2858, 22039, 47494, 6078, 30056] = some ⟨13909, 1479, 40364, 38136, 46834, 27270, 17582, 7270⟩ := by rfl
private lemma bs_223_5 : bothStep 49729 8288 18897 90 ⟨13909, 1479, 40364, 38136, 46834, 27270, 17582, 7270⟩ [8108, 36361, 16400, 21462, 49211, 48191, 20805, 41692, 15416, 14771, 43391, 32348, 26299, 19418, 3284, 32533, 5065, 27830] = some ⟨8839, 40685, 11653, 23442, 22084, 14615, 37914, 13673⟩ := by rfl
private lemma bs_223_6 : bothStep 49729 8288 18897 108 ⟨8839, 40685, 11653, 23442, 22084, 14615, 37914, 13673⟩ [27577, 49281, 49285, 11002, 17885, 26378, 27008, 12326, 15593, 22984, 29423, 25070, 5299, 45686, 39703, 2387, 32758, 37982] = some ⟨28349, 5613, 7457, 23903, 39539, 894, 44698, 6141⟩ := by rfl
private lemma bs_223_7 : bothStep 49729 8288 18897 126 ⟨28349, 5613, 7457, 23903, 39539, 894, 44698, 6141⟩ [24476, 771, 30985, 6833, 31269, 15330, 46389, 4052, 20111, 25046, 38558, 21108, 39428, 44086, 32569, 32689, 16231, 41498] = some ⟨49353, 10648, 33424, 45065, 8593, 19572, 9956, 32293⟩ := by rfl
private lemma bs_223_8 : bothStep 49729 8288 18897 144 ⟨49353, 10648, 33424, 45065, 8593, 19572, 9956, 32293⟩ [13965, 13870, 49393, 48394, 43430, 988, 25846, 12351, 26802, 1925, 34109, 33575, 8498, 35342, 9635, 47258, 19953, 39051] = some ⟨44020, 33593, 25475, 6895, 42634, 18969, 6639, 39641⟩ := by rfl
private lemma bs_223_9 : bothStep 49729 8288 18897 162 ⟨44020, 33593, 25475, 6895, 42634, 18969, 6639, 39641⟩ [9400, 34961, 47632, 47049, 49433, 16184, 6143, 45076, 37875, 14660, 1429, 1705, 35884, 43548, 23747, 10557, 3039, 33519] = some ⟨38554, 35033, 24814, 10064, 26553, 5434, 1011, 49252⟩ := by rfl
private lemma bs_223_10 : bothStep 49729 8288 18897 180 ⟨38554, 35033, 24814, 10064, 26553, 5434, 1011, 49252⟩ [15028, 20109, 4054, 9677, 43045, 19147, 8200, 38415, 10731, 40356, 49470, 25251, 48960, 37233, 35267, 36855, 20846, 4748] = some ⟨34556, 14778, 43159, 33476, 18314, 22844, 21494, 35058⟩ := by rfl
private lemma bs_223_11 : bothStep 49729 8288 18897 198 ⟨34556, 14778, 43159, 33476, 18314, 22844, 21494, 35058⟩ [7708, 30926, 32250, 8329, 46560, 7520, 16174, 9129, 38014, 45922, 9709, 14848, 1642, 38289, 41131, 30300, 27397, 1375] = some ⟨29064, 37680, 42843, 18431, 10753, 12170, 13002, 47419⟩ := by rfl
private lemma bs_223_12 : bothStep 49729 8288 18897 216 ⟨29064, 37680, 42843, 18431, 10753, 12170, 13002, 47419⟩ [13915, 9310, 38653, 12376, 49505] = some ⟨29287, 37686, 22835, 14271, 39911, 17344, 40365, 24223⟩ := by rfl
private lemma ok_223 : CongSq (S0 (-6) 223) ((jacobiSym 3 223 : ℚ) * S0 (-50) 223) 223 := by
  have h0 : bothInv (223 * 223) 8288 18897 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h0 bs_223_0
  have h2 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h1 bs_223_1
  have h3 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h2 bs_223_2
  have h4 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h3 bs_223_3
  have h5 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h4 bs_223_4
  have h6 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h5 bs_223_5
  have h7 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h6 bs_223_6
  have h8 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h7 bs_223_7
  have h9 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h8 bs_223_8
  have h10 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h9 bs_223_9
  have h11 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h10 bs_223_10
  have h12 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h11 bs_223_11
  have h13 := bothStep_sound (by norm_num : 1 < 223 * 223) _ _ _ _ h12 bs_223_12
  exact finish_both (by norm_num) (by omega) ⟨29287, 37686, 22835, 14271, 39911, 17344, 40365, 24223⟩ h13 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_227_0 : bothStep 51529 8588 19581 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [25765, 34353, 38647, 10306, 42941, 22084, 45088, 11451, 5153, 9369, 47235, 35674, 11042, 37788, 22544, 24249, 31490, 48817] = some ⟨50182, 25718, 48409, 50928, 13877, 19663, 24434, 37465⟩ := by rfl
private lemma bs_227_1 : bothStep 51529 8588 19581 18 ⟨50182, 25718, 48409, 50928, 13877, 19663, 24434, 37465⟩ [28341, 41714, 30449, 11202, 49382, 12367, 17837, 3817, 5521, 39091, 18894, 36569, 11272, 3123, 37889, 45640, 15745, 47351] = some ⟨47749, 18197, 27871, 7925, 7256, 11482, 32540, 40136⟩ := by rfl
private lemma bs_227_2 : bothStep 51529 8588 19581 36 ⟨47749, 18197, 27871, 7925, 7256, 11482, 32540, 40136⟩ [50173, 46244, 39935, 45245, 20857, 23967, 40989, 12596, 5601, 12060, 24691, 32600, 31948, 8083, 34683, 3889, 27673, 43097] = some ⟨25802, 23882, 2433, 49862, 3846, 22017, 36882, 43737⟩ := by rfl
private lemma bs_227_3 : bothStep 51529 8588 19581 54 ⟨25802, 23882, 2433, 49862, 3846, 22017, 36882, 43737⟩ [28525, 50625, 45310, 6987, 9447, 35479, 44049, 31081, 5636, 48358, 27326, 8460, 44709, 3734, 22820, 33385, 33637, 45882] = some ⟨37335, 21525, 12101, 1353, 38427, 25142, 10537, 50243⟩ := by rfl
private lemma bs_227_4 : bothStep 51529 8588 19581 72 ⟨37335, 21525, 12101, 1353, 38427, 25142, 10537, 50243⟩ [49440, 38475, 50851, 16061, 23122, 9784, 45732, 35625, 48387, 3725, 36193, 46073, 37748, 47383, 46259, 26054, 6298, 49264] = some ⟨33883, 45894, 6041, 33895, 29387, 49449, 37558, 46839⟩ := by rfl
private lemma bs_227_5 : bothStep 51529 8588 19581 90 ⟨33883, 45894, 6041, 33895, 29387, 49449, 37558, 46839⟩ [28565, 29366, 6030, 30375, 38110, 11687, 16300, 1041, 15974, 43366, 29806, 35520, 43106, 49566, 27709, 42379, 39601, 34983] = some ⟨16504, 37824, 1191, 28381, 2893, 14986, 21949, 19138⟩ := by rfl
private lemma bs_227_6 : bothStep 51529 8588 19581 108 ⟨16504, 37824, 1191, 28381, 2893, 14986, 21949, 19138⟩ [47313, 32960, 40027, 51073, 51077, 22852, 22655, 32591, 29258, 25548, 30488, 24274, 43504, 32258, 47789, 23085, 41305, 31242] = some ⟨27141, 24829, 12912, 23170, 5070, 26896, 37486, 20121⟩ := by rfl
private lemma bs_227_7 : bothStep 51529 8588 19581 126 ⟨27141, 24829, 12912, 23170, 5070, 26896, 37486, 20121⟩ [2818, 7989, 24179, 14554, 13663, 36419, 4230, 21375, 48119, 3009, 1867, 27062, 11410, 4020, 42457, 12612, 42583, 18124] = some ⟨38658, 48083, 14177, 11888, 19305, 13921, 47150, 20200⟩ := by rfl
private lemma bs_227_8 : bothStep 51529 8588 19581 144 ⟨38658, 48083, 14177, 11888, 19305, 13921, 47150, 20200⟩ [22941, 28043, 24720, 2075, 45002, 50164, 51190, 37047, 33795, 48537, 11561, 6236, 4892, 35649, 22866, 45768, 43577, 9800] = some ⟨14461, 32089, 42060, 45893, 47743, 6575, 43059, 35232⟩ := by rfl
private lemma bs_227_9 : bothStep 51529 8588 19581 162 ⟨14461, 32089, 42060, 45893, 47743, 6575, 43059, 35232⟩ [49958, 31542, 27627, 24376, 43861, 22563, 48801, 16875, 18874, 26807, 49456, 9128, 48894, 2329, 13027, 31378, 3149, 39572] = some ⟨34066, 43208, 16349, 30479, 21258, 49493, 24574, 48986⟩ := by rfl
private lemma bs_227_10 : bothStep 51529 8588 19581 180 ⟨34066, 43208, 16349, 30479, 21258, 49493, 24574, 48986⟩ [24632, 46179, 40047, 19776, 14683, 49049, 3015, 44713, 40952, 3777, 19055, 25898, 31608, 50472, 8150, 13340, 26285, 21492] = some ⟨32877, 42668, 44044, 13342, 45270, 4165, 18100, 2516⟩ := by rfl
private lemma bs_227_11 : bothStep 51529 8588 19581 198 ⟨32877, 42668, 44044, 13342, 45270, 4165, 18100, 2516⟩ [7987, 2820, 21683, 20307, 14903, 9049, 17760, 18421, 21553, 46598, 24783, 18316, 39619, 45481, 46954, 25405, 45565, 27308] = some ⟨37701, 46351, 18928, 10597, 21751, 16814, 21737, 46639⟩ := by rfl
private lemma bs_227_12 : bothStep 51529 8588 19581 216 ⟨37701, 46351, 18928, 10597, 21751, 16814, 21737, 46639⟩ [43256, 15294, 49421, 41503, 16480, 48294, 45778, 12825, 51301] = some ⟨23457, 18842, 41223, 51074, 19970, 3809, 5763, 36796⟩ := by rfl
private lemma ok_227 : CongSq (S0 (-6) 227) ((jacobiSym 3 227 : ℚ) * S0 (-50) 227) 227 := by
  have h0 : bothInv (227 * 227) 8588 19581 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h0 bs_227_0
  have h2 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h1 bs_227_1
  have h3 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h2 bs_227_2
  have h4 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h3 bs_227_3
  have h5 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h4 bs_227_4
  have h6 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h5 bs_227_5
  have h7 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h6 bs_227_6
  have h8 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h7 bs_227_7
  have h9 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h8 bs_227_8
  have h10 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h9 bs_227_9
  have h11 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h10 bs_227_10
  have h12 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h11 bs_227_11
  have h13 := bothStep_sound (by norm_num : 1 < 227 * 227) _ _ _ _ h12 bs_227_12
  exact finish_both (by norm_num) (by omega) ⟨23457, 18842, 41223, 51074, 19970, 3809, 5763, 36796⟩ h13 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_229_0 : bothStep 52441 8740 11537 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [26221, 34961, 39331, 41953, 43701, 37458, 45886, 29134, 47197, 38139, 48071, 4034, 18729, 48945, 22943, 40102, 14567, 49681] = some ⟨3053, 25964, 44761, 4871, 22779, 25174, 5305, 34901⟩ := by rfl
private lemma bs_229_1 : bothStep 52441 8740 11537 18 ⟨3053, 25964, 44761, 4871, 22779, 25174, 5305, 34901⟩ [49819, 12486, 45290, 50161, 50256, 29367, 2017, 44672, 35585, 28933, 50693, 28758, 37692, 12713, 20051, 28468, 33504, 4252] = some ⟨13231, 27794, 36703, 31868, 31587, 33232, 30142, 42640⟩ := by rfl
private lemma bs_229_2 : bothStep 52441 8740 11537 36 ⟨13231, 27794, 36703, 31868, 31587, 33232, 30142, 42640⟩ [51061, 18825, 51130, 25581, 6243, 41465, 22645, 16315, 51301, 33473, 25128, 42809, 40904, 48328, 27229, 10884, 22336, 18116] = some ⟨9180, 45172, 40368, 47620, 29753, 43536, 32746, 15948⟩ := by rfl
private lemma bs_229_3 : bothStep 52441 8740 11537 54 ⟨9180, 45172, 40368, 47620, 29753, 43536, 32746, 15948⟩ [44013, 51521, 40687, 5333, 51567, 38686, 14379, 4162, 18846, 11295, 32577, 44614, 36246, 51681, 14234, 24374, 16752, 19396] = some ⟨1529, 43073, 48254, 5717, 48544, 10805, 49875, 11034⟩ := by rfl
private lemma bs_229_4 : bothStep 52441 8740 11537 72 ⟨1529, 43073, 48254, 5717, 48544, 10805, 49875, 11034⟩ [2126, 9789, 51751, 12940, 35633, 38501, 25565, 32371, 39011, 45491, 29342, 39485, 46953, 44605, 37543, 23569, 34378, 23051] = some ⟨10182, 24622, 43587, 32973, 12850, 46044, 22904, 10374⟩ := by rfl
private lemma bs_229_5 : bothStep 52441 8740 11537 90 ⟨10182, 24622, 43587, 32973, 12850, 46044, 22904, 10374⟩ [51871, 9586, 42957, 51889, 12564, 33519, 47625, 21718, 20452, 40499, 24164, 11201, 39835, 44450, 5442, 33327, 11168, 4330] = some ⟨42427, 3281, 41654, 49723, 36929, 8233, 31626, 28021⟩ := by rfl
private lemma bs_229_6 : bothStep 52441 8740 11537 108 ⟨42427, 3281, 41654, 49723, 36929, 8233, 31626, 28021⟩ [9058, 36378, 48227, 11602, 51981, 51985, 46564, 6275, 28887, 20712, 52004, 27304, 19343, 8527, 33410, 37338, 2081, 36750] = some ⟨24672, 38329, 9946, 10962, 52051, 10710, 42641, 26765⟩ := by rfl
private lemma bs_229_7 : bothStep 52441 8740 11537 126 ⟨24672, 38329, 9946, 10962, 52051, 10710, 42641, 26765⟩ [9423, 31302, 31868, 46036, 42509, 29572, 22307, 40399, 18123, 12249, 52061, 48291, 7117, 28638, 12187, 43273, 8376, 26763] = some ⟨29927, 50108, 44862, 6656, 31160, 14359, 36341, 15569⟩ := by rfl
private lemma bs_229_8 : bothStep 52441 8740 11537 144 ⟨29927, 50108, 44862, 6656, 31160, 14359, 36341, 15569⟩ [9698, 31750, 1063, 22525, 31115, 8335, 52096, 51070, 6470, 26728, 44037, 17369, 45471, 3628, 39003, 22149, 42406, 9330] = some ⟨43991, 41524, 40823, 27547, 4705, 50094, 18936, 31344⟩ := by rfl
private lemma bs_229_9 : bothStep 52441 8740 11537 162 ⟨43991, 41524, 40823, 27547, 4705, 50094, 18936, 31344⟩ [45726, 23519, 48966, 34856, 14671, 16446, 45963, 34654, 49697, 16672, 48523, 26670, 44992, 19258, 38005, 8789, 17189, 38534] = some ⟨28990, 26263, 19031, 28497, 38232, 17629, 1091, 24491⟩ := by rfl
private lemma bs_229_10 : bothStep 52441 8740 11537 180 ⟨28990, 26263, 19031, 28497, 38232, 17629, 1091, 24491⟩ [37746, 47856, 52156, 32315, 4793, 8413, 47699, 36348, 52165, 45577, 6282, 50539, 42980, 3765, 50033, 26886, 10859, 11595] = some ⟨8504, 23554, 5050, 40386, 51482, 36704, 8401, 40697⟩ := by rfl
private lemma bs_229_11 : bothStep 52441 8740 11537 198 ⟨8504, 23554, 5050, 40386, 51482, 36704, 8401, 40697⟩ [10226, 49832, 46470, 26608, 12082, 47069, 31821, 17227, 46138, 37888, 22225, 6959, 2721, 25605, 42884, 8293, 5584, 26583] = some ⟨27057, 13195, 45062, 42488, 22836, 28517, 8818, 38868⟩ := by rfl
private lemma bs_229_12 : bothStep 52441 8740 11537 216 ⟨27057, 13195, 45062, 42488, 22836, 28517, 8818, 38868⟩ [2165, 41426, 4529, 43424, 18189, 45151, 50334, 3263, 5801, 39273, 52211] = some ⟨4962, 14886, 19053, 42824, 35718, 22850, 36487, 18821⟩ := by rfl
private lemma ok_229 : CongSq (S0 (-6) 229) ((jacobiSym 3 229 : ℚ) * S0 (-50) 229) 229 := by
  have h0 : bothInv (229 * 229) 8740 11537 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h0 bs_229_0
  have h2 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h1 bs_229_1
  have h3 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h2 bs_229_2
  have h4 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h3 bs_229_3
  have h5 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h4 bs_229_4
  have h6 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h5 bs_229_5
  have h7 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h6 bs_229_6
  have h8 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h7 bs_229_7
  have h9 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h8 bs_229_8
  have h10 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h9 bs_229_9
  have h11 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h10 bs_229_10
  have h12 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h11 bs_229_11
  have h13 := bothStep_sound (by norm_num : 1 < 229 * 229) _ _ _ _ h12 bs_229_12
  exact finish_both (by norm_num) (by omega) ⟨4962, 14886, 19053, 42824, 35718, 22850, 36487, 18821⟩ h13 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_233_0 : bothStep 54289 9048 9772 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [27145, 36193, 40717, 10858, 45241, 38778, 47503, 48257, 5429, 39483, 49765, 50113, 19389, 39812, 50896, 6387, 51273, 8572] = some ⟨51993, 2504, 37369, 15959, 14273, 34948, 34875, 21393⟩ := by rfl
private lemma bs_233_1 : bothStep 54289 9048 9772 18 ⟨51993, 2504, 37369, 15959, 14273, 34948, 34875, 21393⟩ [29859, 12926, 46886, 11802, 52027, 34745, 52201, 34182, 36839, 52417, 19906, 47284, 25448, 13161, 30338, 40329, 52781, 16140] = some ⟨30392, 3339, 15225, 32397, 26201, 23071, 33541, 25288⟩ := by rfl
private lemma bs_233_2 : bothStep 54289 9048 9772 36 ⟨30392, 3339, 15225, 32397, 26201, 23071, 33541, 25288⟩ [4286, 52897, 42074, 10593, 6463, 35351, 23443, 31367, 5901, 40428, 53158, 36562, 44517, 2129, 53245, 28681, 17091, 40470] = some ⟨28263, 16143, 33540, 34410, 24241, 39369, 53217, 42984⟩ := by rfl
private lemma bs_233_3 : bothStep 54289 9048 9772 54 ⟨28263, 16143, 33540, 34410, 24241, 39369, 53217, 42984⟩ [45564, 39050, 53353, 11962, 9953, 890, 23642, 22405, 12724, 42596, 33725, 5672, 15169, 3934, 47309, 31350, 53535, 40159] = some ⟨33191, 2468, 39914, 44978, 7996, 21685, 14069, 1610⟩ := by rfl
private lemma bs_233_4 : bothStep 54289 9048 9772 72 ⟨33191, 2468, 39914, 44978, 7996, 21685, 14069, 1610⟩ [8070, 29678, 2143, 13396, 53593, 50853, 21037, 11394, 32441, 46440, 30376, 22993, 44820, 53665, 38866, 610, 42828, 7159] = some ⟨45994, 40255, 36647, 47636, 11430, 27229, 47753, 1257⟩ := by rfl
private lemma bs_233_5 : bothStep 54289 9048 9772 90 ⟨45994, 40255, 36647, 47636, 11430, 27229, 47753, 1257⟩ [30095, 51954, 20214, 23430, 26579, 40297, 18281, 4387, 49403, 17738, 28209, 47437, 53767, 13443, 41485, 4059, 35690, 15440] = some ⟨32798, 13850, 51098, 1834, 1945, 21500, 37270, 20355⟩ := by rfl
private lemma bs_233_6 : bothStep 54289 9048 9772 108 ⟨32798, 13850, 51098, 1834, 1945, 21500, 37270, 20355⟩ [20235, 5380, 22782, 39876, 19525, 24076, 53821, 53825, 5981, 8668, 32121, 52943, 445, 3531, 11821, 6949, 38347, 38900] = some ⟨52303, 16747, 8765, 7389, 19306, 22240, 19153, 41273⟩ := by rfl
private lemma bs_233_7 : bothStep 54289 9048 9772 126 ⟨52303, 16747, 8765, 7389, 19306, 22240, 19153, 41273⟩ [6362, 29880, 21298, 20721, 44007, 47758, 2836, 28552, 34729, 14662, 1967, 37104, 50799, 13476, 15675, 48974, 53912, 32199] = some ⟨12917, 39637, 22216, 28693, 37863, 42196, 24532, 21549⟩ := by rfl
private lemma bs_233_8 : bothStep 54289 9048 9772 144 ⟨12917, 39637, 22216, 28693, 37863, 42196, 24532, 21549⟩ [47224, 48380, 4035, 37893, 14839, 48177, 28216, 18806, 6698, 52888, 53941, 47719, 52571, 45753, 37663, 1686, 5697, 37969] = some ⟨32502, 43480, 50107, 2736, 25893, 13701, 12051, 20275⟩ := by rfl
private lemma bs_233_9 : bothStep 54289 9048 9772 162 ⟨32502, 43480, 50107, 2736, 25893, 13701, 12051, 20275⟩ [43365, 13490, 23220, 50388, 15188, 12207, 38641, 31113, 22410, 6590, 53977, 51497, 19433, 40180, 305, 44887, 21414, 9898] = some ⟨10690, 40690, 10788, 42502, 25566, 47857, 24890, 39366⟩ := by rfl
private lemma bs_233_10 : bothStep 54289 9048 9772 180 ⟨10690, 40690, 10788, 42502, 25566, 47857, 24890, 39366⟩ [30724, 18393, 42192, 3228, 25977, 5516, 10107, 43661, 11715, 49457, 40434, 8720, 47293, 32295, 36285, 5236, 29338, 30009] = some ⟨15698, 53403, 45848, 6196, 27149, 25213, 14368, 6599⟩ := by rfl
private lemma bs_233_11 : bothStep 54289 9048 9772 198 ⟨15698, 53403, 45848, 6196, 27149, 25213, 14368, 6599⟩ [51846, 19987, 8869, 46266, 41249, 34692, 50863, 37504, 54028, 10650, 33866, 4374, 47887, 10450, 29174, 17928, 17845, 22266] = some ⟨34400, 24334, 7304, 48208, 37084, 33454, 44308, 31135⟩ := by rfl
private lemma bs_233_12 : bothStep 54289 9048 9772 216 ⟨34400, 24334, 7304, 48208, 37084, 33454, 44308, 31135⟩ [7720, 49579, 37262, 38076, 2690, 47229, 11391, 27989, 19938, 34678, 36907, 44095, 12038, 40658, 54055] = some ⟨36270, 54055, 4054, 19804, 48458, 13231, 49108, 52503⟩ := by rfl
private lemma ok_233 : CongSq (S0 (-6) 233) ((jacobiSym 3 233 : ℚ) * S0 (-50) 233) 233 := by
  have h0 : bothInv (233 * 233) 9048 9772 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h0 bs_233_0
  have h2 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h1 bs_233_1
  have h3 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h2 bs_233_2
  have h4 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h3 bs_233_3
  have h5 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h4 bs_233_4
  have h6 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h5 bs_233_5
  have h7 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h6 bs_233_6
  have h8 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h7 bs_233_7
  have h9 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h8 bs_233_8
  have h10 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h9 bs_233_9
  have h11 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h10 bs_233_10
  have h12 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h11 bs_233_11
  have h13 := bothStep_sound (by norm_num : 1 < 233 * 233) _ _ _ _ h12 bs_233_12
  exact finish_both (by norm_num) (by omega) ⟨36270, 54055, 4054, 19804, 48458, 13231, 49108, 52503⟩ h13 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_239_0 : bothStep 57121 9520 35415 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [28561, 38081, 42841, 45697, 47601, 48961, 49981, 31734, 51409, 31157, 52361, 4394, 53041, 53313, 53551, 53761, 15867, 24051] = some ⟨14020, 5921, 26041, 32951, 14619, 20813, 34557, 10920⟩ := by rfl
private lemma bs_239_1 : bothStep 57121 9520 35415 18 ⟨14020, 5921, 26041, 32951, 14619, 20813, 34557, 10920⟩ [54265, 54401, 44139, 52154, 54741, 43412, 2197, 10578, 55081, 25606, 55217, 23954, 55336, 29426, 55441, 55489, 36494, 24701] = some ⟨40195, 12388, 43724, 8069, 25500, 32426, 18357, 33343⟩ := by rfl
private lemma bs_239_2 : bothStep 57121 9520 35415 36 ⟨40195, 12388, 43724, 8069, 25500, 32426, 18357, 33343⟩ [40586, 20505, 55693, 6966, 55761, 6642, 50630, 17771, 26077, 53475, 55931, 39635, 21706, 56001, 29659, 52810, 5289, 40504] = some ⟨31229, 39196, 6966, 9239, 12854, 54844, 33213, 4695⟩ := by rfl
private lemma bs_239_3 : bothStep 57121 9520 35415 54 ⟨31229, 39196, 6966, 9239, 12854, 54844, 33213, 4695⟩ [56101, 8017, 12803, 12586, 56169, 36520, 11977, 37174, 27668, 12303, 14713, 32397, 56281, 36425, 56305, 18504, 18247, 19562] = some ⟨33226, 48236, 10496, 33562, 41657, 19229, 25035, 54681⟩ := by rfl
private lemma bs_239_4 : bothStep 57121 9520 35415 72 ⟨33226, 48236, 10496, 33562, 41657, 19229, 25035, 54681⟩ [40911, 33511, 20293, 4451, 38813, 42660, 56407, 3526, 3483, 26840, 56441, 56449, 3321, 46616, 25315, 13478, 37446, 16948] = some ⟨49332, 19581, 56181, 9551, 16702, 23451, 19267, 15170⟩ := by rfl
private lemma bs_239_5 : bothStep 57121 9520 35415 90 ⟨49332, 19581, 56181, 9551, 16702, 23451, 19267, 15170⟩ [41599, 27025, 55298, 50507, 56526, 52410, 48378, 28849, 10853, 5090, 56561, 53239, 43390, 56577, 26405, 33632, 31205, 45592] = some ⟨8650, 11929, 2541, 25738, 31384, 43839, 25892, 31864⟩ := by rfl
private lemma bs_239_6 : bothStep 57121 9520 35415 108 ⟨8650, 11929, 2541, 25738, 31384, 43839, 25892, 31864⟩ [20252, 27274, 56611, 1011, 32569, 21855, 34962, 6835, 6293, 56641, 56645, 44375, 18260, 2322, 34549, 42955, 18587, 41379] = some ⟨56502, 43355, 1036, 7723, 6824, 27374, 8590, 21756⟩ := by rfl
private lemma bs_239_7 : bothStep 57121 9520 35415 126 ⟨56502, 43355, 1036, 7723, 6824, 27374, 8590, 21756⟩ [13834, 2214, 34712, 11337, 35917, 11596, 44759, 24964, 56701, 50033, 46773, 35752, 56713, 17825, 9252, 41942, 37684, 50818] = some ⟨13148, 22299, 29841, 6606, 26790, 10208, 40683, 15456⟩ := by rfl
private lemma bs_239_8 : bothStep 57121 9520 35415 144 ⟨13148, 22299, 29841, 6606, 26790, 10208, 40683, 15456⟩ [9781, 32252, 49016, 30669, 45316, 2648, 38707, 18667, 30786, 16215, 47967, 23285, 21330, 55684, 56764, 31931, 1763, 35394] = some ⟨16776, 45473, 17379, 27334, 21434, 26105, 50288, 33457⟩ := by rfl
private lemma bs_239_9 : bothStep 57121 9520 35415 162 ⟨16776, 45473, 17379, 27334, 21434, 26105, 50288, 33457⟩ [30302, 51582, 13420, 48912, 56781, 338, 56785, 40753, 30221, 34999, 23308, 22522, 41218, 42276, 6739, 54249, 18723, 22091] = some ⟨49062, 3777, 55182, 49795, 34961, 45534, 26433, 2122⟩ := by rfl
private lemma bs_239_10 : bothStep 57121 9520 35415 180 ⟨49062, 3777, 55182, 49795, 34961, 45534, 26433, 2122⟩ [8474, 50254, 49360, 50637, 42073, 15273, 27649, 50472, 53814, 52336, 28263, 40843, 26205, 4101, 24189, 6379, 42985, 49945] = some ⟨24602, 44346, 43849, 35365, 33272, 4631, 29417, 23367⟩ := by rfl
private lemma bs_239_11 : bothStep 57121 9520 35415 198 ⟨24602, 44346, 43849, 35365, 33272, 4631, 29417, 23367⟩ [33987, 10799, 2545, 3658, 56841, 47090, 55180, 31182, 21695, 43729, 56849, 27613, 41763, 6168, 16816, 35601, 44163, 3422] = some ⟨48145, 20086, 13432, 48479, 18053, 21876, 10452, 23738⟩ := by rfl
private lemma bs_239_12 : bothStep 57121 9520 35415 216 ⟨48145, 20086, 13432, 48479, 18053, 21876, 10452, 23738⟩ [22796, 25561, 10126, 30499, 13637, 6916, 56866, 49251, 29066, 23402, 44845, 39411, 39488, 20524, 17481, 26967, 31978, 10695] = some ⟨27020, 32410, 34003, 24703, 17787, 50818, 21615, 14040⟩ := by rfl
private lemma bs_239_13 : bothStep 57121 9520 35415 234 ⟨27020, 32410, 34003, 24703, 17787, 50818, 21615, 14040⟩ [31707, 14220, 56881] = some ⟨44534, 19360, 18929, 37524, 711, 9988, 26356, 34097⟩ := by rfl
private lemma ok_239 : CongSq (S0 (-6) 239) ((jacobiSym 3 239 : ℚ) * S0 (-50) 239) 239 := by
  have h0 : bothInv (239 * 239) 9520 35415 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h0 bs_239_0
  have h2 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h1 bs_239_1
  have h3 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h2 bs_239_2
  have h4 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h3 bs_239_3
  have h5 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h4 bs_239_4
  have h6 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h5 bs_239_5
  have h7 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h6 bs_239_6
  have h8 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h7 bs_239_7
  have h9 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h8 bs_239_8
  have h10 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h9 bs_239_9
  have h11 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h10 bs_239_10
  have h12 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h11 bs_239_11
  have h13 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h12 bs_239_12
  have h14 := bothStep_sound (by norm_num : 1 < 239 * 239) _ _ _ _ h13 bs_239_13
  exact finish_both (by norm_num) (by omega) ⟨44534, 19360, 18929, 37524, 711, 9988, 26356, 34097⟩ h14 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_241_0 : bothStep 58081 9680 24394 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [29041, 38721, 43561, 46465, 48401, 24892, 50821, 12907, 52273, 52801, 53241, 40210, 12446, 54209, 54451, 51248, 35494, 30569] = some ⟨36940, 22883, 22201, 38711, 45344, 39036, 38687, 50685⟩ := by rfl
private lemma bs_241_1 : bothStep 58081 9680 24394 18 ⟨36940, 22883, 22201, 38711, 45344, 39036, 38687, 50685⟩ [55177, 47018, 55441, 47980, 55661, 9293, 20105, 43023, 6223, 10014, 56145, 22483, 56266, 56321, 25624, 39827, 17747, 51802] = some ⟨7150, 9318, 34466, 11845, 10936, 54261, 31141, 44065⟩ := by rfl
private lemma bs_241_2 : bothStep 58081 9680 24394 36 ⟨7150, 9318, 34466, 11845, 10936, 54261, 31141, 44065⟩ [44325, 52124, 56629, 25499, 23509, 24313, 56761, 37430, 23990, 37073, 56871, 3556, 33687, 36443, 39093, 41643, 50552, 57025] = some ⟨21151, 25232, 33519, 19295, 44487, 34488, 53206, 37995⟩ := by rfl
private lemma bs_241_3 : bothStep 58081 9680 24394 54 ⟨21151, 25232, 33519, 19295, 44487, 34488, 53206, 37995⟩ [32152, 29550, 5007, 32486, 57113, 25708, 40282, 35033, 28133, 8042, 57201, 36409, 12812, 54714, 48954, 38448, 37914, 36599] = some ⟨41937, 7316, 32913, 34631, 7317, 14069, 26392, 24234⟩ := by rfl
private lemma bs_241_4 : bothStep 58081 9680 24394 72 ⟨41937, 7316, 32913, 34631, 7317, 14069, 26392, 24234⟩ [25901, 22458, 51203, 7543, 26062, 54405, 57355, 14341, 41790, 24492, 40795, 33482, 41197, 3338, 57421, 30672, 18715, 55528] = some ⟨41679, 16173, 50754, 14585, 23376, 41629, 25341, 8276⟩ := by rfl
private lemma bs_241_5 : bothStep 58081 9680 24394 90 ⟨41679, 16173, 50754, 14585, 23376, 41629, 25341, 8276⟩ [11995, 46215, 47577, 17730, 57476, 44908, 1778, 38134, 45884, 48305, 47262, 42292, 48587, 32636, 49862, 49396, 25276, 39964] = some ⟨44967, 56009, 19023, 22695, 41175, 39426, 44740, 55653⟩ := by rfl
private lemma bs_241_6 : bothStep 58081 9680 24394 108 ⟨44967, 56009, 19023, 22695, 41175, 39426, 44740, 55653⟩ [57553, 55988, 16076, 514, 14775, 9596, 31544, 36735, 16243, 32213, 57597, 57601, 12854, 27860, 20141, 25091, 46557, 1372] = some ⟨36045, 43095, 13370, 55218, 25455, 2998, 10215, 47908⟩ := by rfl
private lemma bs_241_7 : bothStep 58081 9680 24394 126 ⟨36045, 43095, 13370, 55218, 25455, 2998, 10215, 47908⟩ [43107, 46825, 4021, 13301, 57641, 4367, 47245, 31837, 6406, 41547, 27357, 22146, 24477, 31718, 19224, 35336, 18957, 13619] = some ⟨17740, 21284, 5439, 52123, 45888, 54794, 48821, 39668⟩ := by rfl
private lemma bs_241_8 : bothStep 58081 9680 24394 144 ⟨17740, 21284, 5439, 52123, 45888, 54794, 48821, 39668⟩ [47340, 39906, 41991, 14033, 11229, 5385, 54642, 31508, 32812, 27729, 13031, 12948, 56243, 13881, 57718, 56638, 36211, 43828] = some ⟨15708, 44119, 6623, 21472, 51728, 47678, 8492, 8842⟩ := by rfl
private lemma bs_241_9 : bothStep 58081 9680 24394 162 ⟨15708, 44119, 6623, 21472, 51728, 47678, 8492, 8842⟩ [20895, 57729, 12246, 36518, 49438, 43303, 16741, 9850, 49639, 27194, 1669, 42814, 57751, 30189, 15336, 12979, 38398, 55193] = some ⟨28890, 36736, 42303, 26010, 11328, 10844, 26168, 17567⟩ := by rfl
private lemma bs_241_10 : bothStep 58081 9680 24394 180 ⟨28890, 36736, 42303, 26010, 11328, 10844, 26168, 17567⟩ [27764, 47290, 35038, 45209, 52148, 9939, 52829, 31038, 8865, 44397, 28738, 53266, 22454, 22041, 889, 8550, 19067, 17220] = some ⟨22243, 7119, 35917, 4175, 46549, 12056, 35570, 38210⟩ := by rfl
private lemma bs_241_11 : bothStep 58081 9680 24394 198 ⟨22243, 7119, 35917, 4175, 46549, 12056, 35570, 38210⟩ [22942, 50857, 53193, 42917, 23631, 16716, 21146, 18238, 53334, 2779, 16318, 44593, 24931, 12816, 24698, 28095, 12638, 36401] = some ⟨33546, 15947, 11234, 56324, 54316, 45754, 51518, 53029⟩ := by rfl
private lemma bs_241_12 : bothStep 58081 9680 24394 216 ⟨33546, 15947, 11234, 56324, 54316, 45754, 51518, 53029⟩ [19982, 31560, 57817, 26281, 27994, 44277, 8038, 7486, 257, 5629, 36428, 24602, 4798, 41235, 15772, 22684, 47408, 30647] = some ⟨34667, 7202, 52302, 24189, 37980, 4313, 33923, 35801⟩ := by rfl
private lemma bs_241_13 : bothStep 58081 9680 24394 234 ⟨34667, 7202, 52302, 24189, 37980, 4313, 33923, 35801⟩ [37162, 18135, 45147, 43500, 57839] = some ⟨29081, 29162, 5254, 26270, 25540, 25978, 18887, 55330⟩ := by rfl
private lemma ok_241 : CongSq (S0 (-6) 241) ((jacobiSym 3 241 : ℚ) * S0 (-50) 241) 241 := by
  have h0 : bothInv (241 * 241) 9680 24394 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h0 bs_241_0
  have h2 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h1 bs_241_1
  have h3 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h2 bs_241_2
  have h4 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h3 bs_241_3
  have h5 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h4 bs_241_4
  have h6 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h5 bs_241_5
  have h7 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h6 bs_241_6
  have h8 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h7 bs_241_7
  have h9 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h8 bs_241_8
  have h10 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h9 bs_241_9
  have h11 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h10 bs_241_10
  have h12 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h11 bs_241_11
  have h13 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h12 bs_241_12
  have h14 := bothStep_sound (by norm_num : 1 < 241 * 241) _ _ _ _ h13 bs_241_13
  exact finish_both (by norm_num) (by omega) ⟨29081, 29162, 5254, 26270, 25540, 25978, 18887, 55330⟩ h14 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_251_0 : bothStep 63001 10500 1260 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [31501, 42001, 47251, 50401, 52501, 54001, 55126, 56001, 56701, 45819, 57751, 19385, 58501, 58801, 27563, 3706, 59501, 43106] = some ⟨18607, 42719, 2521, 5230, 27696, 50251, 31323, 21235⟩ := by rfl
private lemma bs_251_1 : bothStep 63001 10500 1260 18 ⟨18607, 42719, 2521, 5230, 27696, 50251, 31323, 21235⟩ [59851, 60001, 54410, 46566, 60376, 60481, 41193, 18667, 60751, 43449, 60901, 48775, 45282, 15273, 1853, 61201, 61251, 44271] = some ⟨19181, 41553, 52891, 3023, 31241, 19920, 26296, 10660⟩ := by rfl
private lemma bs_251_2 : bothStep 63001 10500 1260 36 ⟨19181, 41553, 52891, 3023, 31241, 19920, 26296, 10660⟩ [21553, 27462, 61426, 27659, 61501, 10256, 27205, 61601, 23283, 50937, 30188, 43715, 61741, 43236, 52097, 11887, 40834, 21764] = some ⟨44256, 30432, 44786, 439, 58003, 40032, 25572, 57115⟩ := by rfl
private lemma bs_251_3 : bothStep 63001 10500 1260 54 ⟨44256, 30432, 44786, 439, 58003, 40032, 25572, 57115⟩ [61876, 35369, 53225, 45916, 61951, 57837, 55888, 62001, 22641, 3877, 39137, 47956, 32427, 15522, 62101, 60339, 62126, 31069] = some ⟨36585, 635, 27246, 18905, 51590, 26102, 30634, 51149⟩ := by rfl
private lemma bs_251_4 : bothStep 63001 10500 1260 72 ⟨36585, 635, 27246, 18905, 51590, 26102, 30634, 51149⟩ [53636, 62161, 42277, 33546, 13731, 21532, 30713, 48223, 45330, 47061, 62251, 51142, 5128, 14483, 45103, 57338, 62301, 47770] = some ⟨3485, 38819, 59207, 220, 36961, 33783, 31771, 61193⟩ := by rfl
private lemma bs_251_5 : bothStep 63001 10500 1260 90 ⟨3485, 38819, 59207, 220, 36961, 33783, 31771, 61193⟩ [43142, 58259, 56969, 59022, 15094, 1299, 53358, 5091, 62371, 13723, 21618, 32418, 57549, 62401, 37444, 42982, 20417, 578] = some ⟨49829, 29455, 36240, 239, 31608, 4587, 23548, 56150⟩ := by rfl
private lemma bs_251_6 : bothStep 63001 10500 1260 108 ⟨49829, 29455, 36240, 239, 31608, 4587, 23548, 56150⟩ [10882, 14757, 30938, 17841, 49185, 59714, 58113, 9154, 22958, 36530, 62476, 61439, 60419, 30220, 27944, 62497, 62501, 6945] = some ⟨49265, 16982, 56297, 49879, 16273, 43679, 39796, 35504⟩ := by rfl
private lemma bs_251_7 : bothStep 63001 10500 1260 126 ⟨49265, 16982, 56297, 49879, 16273, 43679, 39796, 35504⟩ [42821, 24419, 33439, 56749, 51069, 6158, 23978, 41534, 47714, 46446, 7761, 42605, 62551, 16979, 61670, 13217, 31063, 21290] = some ⟨46819, 32285, 36260, 7195, 50855, 21590, 7791, 53903⟩ := by rfl
private lemma bs_251_8 : bothStep 63001 10500 1260 144 ⟨46819, 32285, 36260, 7195, 50855, 21590, 7791, 53903⟩ [47035, 35572, 26818, 36363, 62581, 46312, 52639, 14412, 16773, 9755, 38366, 52969, 10766, 45963, 46857, 51653, 55612, 41743] = some ⟨14423, 13033, 38658, 30008, 29724, 41870, 49910, 25889⟩ := by rfl
private lemma bs_251_9 : bothStep 63001 10500 1260 162 ⟨14423, 13033, 38658, 30008, 29724, 41870, 49910, 25889⟩ [22665, 28255, 55031, 61492, 62626, 40261, 25571, 32790, 2564, 60816, 38742, 62641, 54052, 57306, 28669, 45051, 62651, 58128] = some ⟨48896, 6129, 52628, 41453, 1837, 27974, 24278, 58371⟩ := by rfl
private lemma bs_251_10 : bothStep 63001 10500 1260 180 ⟨48896, 6129, 52628, 41453, 1837, 27974, 24278, 58371⟩ [23885, 19279, 21571, 59255, 60630, 17519, 59985, 20667, 29511, 36943, 7547, 30358, 32150, 43293, 26679, 30701, 34046, 5382] = some ⟨61894, 55890, 52963, 30910, 35745, 43162, 1384, 10529⟩ := by rfl
private lemma bs_251_11 : bothStep 63001 10500 1260 198 ⟨61894, 55890, 52963, 30910, 35745, 43162, 1384, 10529⟩ [62686, 57986, 38362, 6207, 10809, 18132, 16209, 5174, 60275, 55465, 62701, 3583, 18722, 20113, 21491, 52452, 41709, 15968] = some ⟨42759, 47065, 15404, 38642, 58807, 61236, 21698, 38519⟩ := by rfl
private lemma bs_251_12 : bothStep 63001 10500 1260 216 ⟨42759, 47065, 15404, 38642, 58807, 61236, 21698, 38519⟩ [289, 52357, 5441, 19670, 38879, 44920, 15469, 62721, 40421, 22203, 56093, 12105, 29857, 11182, 60557, 17305, 4577, 47988] = some ⟨6945, 14413, 31651, 41677, 16820, 12393, 32517, 36636⟩ := by rfl
private lemma bs_251_13 : bothStep 63001 10500 1260 234 ⟨6945, 14413, 31651, 41677, 16820, 12393, 32517, 36636⟩ [11479, 49178, 18265, 20561, 31238, 38428, 62220, 58075, 61710, 8743, 15110, 27547, 13972, 15687, 62749] = some ⟨57563, 46687, 2209, 11045, 37644, 33584, 5501, 26020⟩ := by rfl
private lemma ok_251 : CongSq (S0 (-6) 251) ((jacobiSym 3 251 : ℚ) * S0 (-50) 251) 251 := by
  have h0 : bothInv (251 * 251) 10500 1260 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h0 bs_251_0
  have h2 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h1 bs_251_1
  have h3 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h2 bs_251_2
  have h4 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h3 bs_251_3
  have h5 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h4 bs_251_4
  have h6 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h5 bs_251_5
  have h7 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h6 bs_251_6
  have h8 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h7 bs_251_7
  have h9 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h8 bs_251_8
  have h10 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h9 bs_251_9
  have h11 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h10 bs_251_10
  have h12 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h11 bs_251_11
  have h13 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h12 bs_251_12
  have h14 := bothStep_sound (by norm_num : 1 < 251 * 251) _ _ _ _ h13 bs_251_13
  exact finish_both (by norm_num) (by omega) ⟨57563, 46687, 2209, 11045, 37644, 33584, 5501, 26020⟩ h14 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_257_0 : bothStep 66049 11008 64728 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [33025, 44033, 49537, 13210, 55041, 47178, 57793, 36694, 6605, 12009, 60545, 50807, 23589, 48436, 61921, 15541, 18347, 52144] = some ⟨30901, 19545, 56378, 20470, 64822, 1989, 50550, 46071⟩ := by rfl
private lemma bs_257_1 : bothStep 66049 11008 64728 18 ⟨30901, 19545, 56378, 20470, 64822, 1989, 50550, 46071⟩ [36327, 15726, 39029, 28717, 63297, 2642, 58428, 56264, 44819, 20498, 24218, 27698, 63985, 4003, 40795, 49065, 42198, 16066] = some ⟨57134, 28690, 30709, 15340, 52451, 59230, 27604, 44926⟩ := by rfl
private lemma bs_257_2 : bothStep 66049 11008 64728 36 ⟨57134, 28690, 30709, 15340, 52451, 59230, 27604, 44926⟩ [26072, 38952, 51188, 33830, 7863, 64513, 52539, 60178, 47383, 14053, 64673, 44482, 1321, 49213, 29214, 29909, 28132, 55241] = some ⟨13238, 51607, 65406, 13514, 40398, 43103, 10653, 40317⟩ := by rfl
private lemma bs_257_3 : bothStep 66049 11008 64728 54 ⟨13238, 51607, 65406, 13514, 40398, 43103, 10653, 40317⟩ [55434, 61414, 10249, 44779, 12109, 51973, 13849, 5242, 65017, 36581, 35026, 30560, 53422, 53605, 57557, 52095, 21099, 28953] = some ⟨53915, 59882, 3914, 8924, 34453, 265, 48967, 60712⟩ := by rfl
private lemma bs_257_4 : bothStep 66049 11008 64728 72 ⟨53915, 59882, 3914, 8924, 34453, 265, 48967, 60712⟩ [8033, 22897, 13036, 58329, 19476, 52672, 25594, 40771, 16915, 27852, 36956, 16318, 65281, 28849, 59294, 5937, 30089, 54436] = some ⟨47869, 48851, 50324, 5422, 63578, 64742, 1971, 23329⟩ := by rfl
private lemma bs_257_5 : bothStep 66049 11008 64728 90 ⟨47869, 48851, 50324, 5422, 63578, 64742, 1971, 23329⟩ [56716, 31249, 40051, 63268, 65361, 57878, 22241, 45367, 33685, 52970, 57631, 63484, 14607, 16355, 47979, 50617, 14066, 13331] = some ⟨56099, 47335, 6995, 62379, 59712, 42337, 54540, 29372⟩ := by rfl
private lemma bs_257_6 : bothStep 66049 11008 64728 108 ⟨56099, 47335, 6995, 62379, 59712, 42337, 54540, 29372⟩ [60645, 49388, 27717, 64880, 30707, 32163, 38149, 12984, 55414, 49398, 39079, 31114, 59011, 33293, 39949, 26948, 2621, 7281] = some ⟨43699, 57492, 37961, 38974, 47766, 61867, 40611, 37699⟩ := by rfl
private lemma bs_257_7 : bothStep 66049 11008 64728 126 ⟨43699, 57492, 37961, 38974, 47766, 61867, 40611, 37699⟩ [65533, 65537, 51315, 55461, 17513, 54627, 15280, 64092, 26711, 35194, 59827, 52269, 61803, 48717, 59072, 46650, 43574, 43729] = some ⟨8489, 45754, 51163, 7539, 42630, 4176, 3788, 47076⟩ := by rfl
private lemma bs_257_8 : bothStep 66049 11008 64728 144 ⟨8489, 45754, 51163, 7539, 42630, 4176, 3788, 47076⟩ [47501, 58860, 37041, 17288, 44473, 24495, 6518, 60437, 62189, 45169, 9738, 15145, 26336, 31986, 12797, 13538, 53410, 56324] = some ⟨10429, 32997, 2322, 22775, 3798, 49939, 1777, 1498⟩ := by rfl
private lemma bs_257_9 : bothStep 66049 11008 64728 162 ⟨10429, 32997, 2322, 22775, 3798, 49939, 1777, 1498⟩ [41482, 40430, 13926, 65258, 18478, 24231, 8159, 64504, 65665, 60704, 47449, 9813, 29647, 58959, 35993, 33209, 48069, 12407] = some ⟨44163, 27827, 29479, 6530, 29333, 57024, 33631, 2979⟩ := by rfl
private lemma bs_257_10 : bothStep 66049 11008 64728 180 ⟨44163, 27827, 29479, 6530, 29333, 57024, 33631, 2979⟩ [27218, 61357, 28358, 16423, 48649, 43444, 53050, 45780, 31634, 10720, 65705, 62969, 28939, 34210, 44145, 20787, 55708, 6970] = some ⟨61725, 53487, 22607, 37862, 5114, 14603, 35812, 25218⟩ := by rfl
private lemma bs_257_11 : bothStep 66049 11008 64728 198 ⟨61725, 53487, 22607, 37862, 5114, 14603, 35812, 25218⟩ [49867, 32203, 26485, 31235, 61840, 6766, 31742, 61901, 40328, 52776, 41202, 10956, 57014, 17365, 58333, 52532, 7033, 22828] = some ⟨57032, 23074, 18855, 25106, 65826, 49856, 326, 3255⟩ := by rfl
private lemma bs_257_12 : bothStep 66049 11008 64728 216 ⟨57032, 23074, 18855, 25106, 65826, 49856, 326, 3255⟩ [39690, 9651, 63347, 41841, 24694, 25768, 46883, 51665, 32440, 41317, 48378, 41533, 49106, 19443, 52099, 10205, 6492, 42440] = some ⟨9487, 54571, 60886, 11530, 9425, 24035, 35545, 9383⟩ := by rfl
private lemma bs_257_13 : bothStep 66049 11008 64728 234 ⟨9487, 54571, 60886, 11530, 9425, 24035, 35545, 9383⟩ [27707, 61590, 24699, 53613, 52564, 4385, 15557, 57623, 62530, 35316, 49671, 54818, 52999, 9284, 13474, 64207, 34335, 20624] = some ⟨61546, 22096, 39027, 62266, 60149, 52188, 39605, 29228⟩ := by rfl
private lemma bs_257_14 : bothStep 66049 11008 64728 252 ⟨61546, 22096, 39027, 62266, 60149, 52188, 39605, 29228⟩ [36665, 49472, 65791] = some ⟨54141, 29811, 63890, 54740, 15928, 18711, 18361, 59710⟩ := by rfl
private lemma ok_257 : CongSq (S0 (-6) 257) ((jacobiSym 3 257 : ℚ) * S0 (-50) 257) 257 := by
  have h0 : bothInv (257 * 257) 11008 64728 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h0 bs_257_0
  have h2 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h1 bs_257_1
  have h3 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h2 bs_257_2
  have h4 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h3 bs_257_3
  have h5 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h4 bs_257_4
  have h6 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h5 bs_257_5
  have h7 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h6 bs_257_6
  have h8 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h7 bs_257_7
  have h9 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h8 bs_257_8
  have h10 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h9 bs_257_9
  have h11 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h10 bs_257_10
  have h12 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h11 bs_257_11
  have h13 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h12 bs_257_12
  have h14 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h13 bs_257_13
  have h15 := bothStep_sound (by norm_num : 1 < 257 * 257) _ _ _ _ h14 bs_257_14
  exact finish_both (by norm_num) (by omega) ⟨54141, 29811, 63890, 54740, 15928, 18711, 18361, 59710⟩ h15 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_263_0 : bothStep 69169 11528 40118 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [34585, 46113, 51877, 13834, 57641, 29644, 60523, 15371, 6917, 62881, 63405, 53207, 14822, 50724, 64846, 52894, 42270, 7281] = some ⟨17721, 34058, 47018, 36070, 18285, 88, 127, 18389⟩ := by rfl
private lemma bs_263_1 : bothStep 69169 11528 40118 18 ⟨17721, 34058, 47018, 36070, 18285, 88, 127, 18389⟩ [38043, 55994, 66025, 60147, 66287, 58102, 61188, 28180, 7411, 16696, 25362, 60244, 32423, 67073, 26447, 61264, 21135, 56083] = some ⟨29811, 42134, 24972, 54295, 47448, 7744, 19281, 53009⟩ := by rfl
private lemma bs_263_2 : bothStep 69169 11528 40118 36 ⟨29811, 42134, 24972, 54295, 47448, 7744, 19281, 53009⟩ [38225, 40792, 53606, 33741, 27997, 19303, 67597, 16908, 64658, 32377, 67728, 43760, 29051, 63744, 30594, 16966, 14090, 26410] = some ⟨16794, 17217, 51060, 45661, 69082, 58951, 52502, 22176⟩ := by rfl
private lemma bs_263_3 : bothStep 69169 11528 40118 54 ⟨16794, 17217, 51060, 45661, 69082, 58951, 52502, 22176⟩ [38290, 2427, 8348, 16413, 12681, 55562, 30122, 41721, 50796, 38309, 68121, 8259, 47808, 20049, 30632, 50659, 45152, 45481] = some ⟨27103, 43075, 2122, 38993, 92, 13, 19048, 66275⟩ := by rfl
private lemma bs_263_4 : bothStep 69169 11528 40118 72 ⟨27103, 43075, 2122, 38993, 92, 13, 19048, 66275⟩ [62626, 65480, 53697, 8983, 20396, 61289, 26803, 55506, 51455, 39168, 48583, 65914, 44236, 51678, 68383, 38859, 8454, 7601] = some ⟨2807, 35872, 66880, 3523, 22164, 1144, 45066, 2060⟩ := by rfl
private lemma bs_263_5 : bothStep 69169 11528 40118 90 ⟨2807, 35872, 66880, 3523, 22164, 1144, 45066, 2060⟩ [32329, 66194, 50773, 15290, 33864, 8557, 21880, 45414, 49110, 13012, 31872, 38278, 15297, 66534, 8483, 42665, 7045, 40613] = some ⟨16008, 10641, 1566, 52073, 7569, 31503, 35490, 52808⟩ := by rfl
private lemma bs_263_6 : bothStep 69169 11528 40118 108 ⟨16008, 10641, 1566, 52073, 7569, 31503, 35490, 52808⟩ [13205, 64807, 19145, 15915, 35798, 39697, 4174, 59710, 42791, 66844, 40925, 43445, 27781, 11247, 15061, 39288, 55445, 31589] = some ⟨56085, 44484, 1415, 12150, 61165, 5504, 22469, 40672⟩ := by rfl
private lemma bs_263_7 : bothStep 69169 11528 40118 126 ⟨56085, 44484, 1415, 12150, 61165, 5504, 22469, 40672⟩ [25398, 52547, 53739, 68641, 68645, 30684, 38714, 5636, 23904, 30293, 44609, 10450, 15316, 56905, 59914, 4837, 22576, 17173] = some ⟨56450, 66462, 55041, 68990, 8464, 169, 45502, 43495⟩ := by rfl
private lemma bs_263_8 : bothStep 69169 11528 40118 144 ⟨56450, 66462, 55041, 68990, 8464, 169, 45502, 43495⟩ [57325, 37643, 31313, 4178, 32740, 43975, 61433, 21248, 39076, 67384, 10198, 55952, 65229, 51768, 47986, 28355, 27753, 8487] = some ⟨31672, 49592, 60595, 46476, 33187, 14872, 64706, 24207⟩ := by rfl
private lemma bs_263_9 : bothStep 69169 11528 40118 162 ⟨31672, 49592, 60595, 46476, 33187, 14872, 64706, 24207⟩ [60312, 54916, 19584, 28993, 58876, 36017, 32957, 809, 22118, 26788, 25839, 67588, 68776, 5471, 54014, 40574, 4227, 25604] = some ⟨49233, 12017, 59139, 33332, 4658, 63694, 63360, 61141⟩ := by rfl
private lemma bs_263_10 : bothStep 69169 11528 40118 180 ⟨49233, 12017, 59139, 33332, 4658, 63694, 63360, 61141⟩ [38385, 41577, 50749, 52718, 33097, 36249, 59971, 13907, 7645, 35852, 16932, 6451, 38863, 35826, 10940, 66009, 22707, 4171] = some ⟨48097, 52007, 29476, 34871, 24491, 2383, 31167, 19883⟩ := by rfl
private lemma bs_263_11 : bothStep 69169 11528 40118 198 ⟨48097, 52007, 29476, 34871, 24491, 2383, 31167, 19883⟩ [24555, 2753, 6506, 32029, 15936, 20582, 19139, 6683, 42233, 6950, 33267, 30159, 38826, 62999, 55917, 45362, 38107, 67894] = some ⟨14547, 15403, 62498, 51557, 17829, 2197, 57302, 11461⟩ := by rfl
private lemma bs_263_12 : bothStep 69169 11528 40118 216 ⟨14547, 15403, 62498, 51557, 17829, 2197, 57302, 11461⟩ [54891, 61273, 41187, 51955, 66988, 12407, 44157, 44883, 42542, 26205, 17899, 31413, 54433, 49107, 2087, 15140, 29855, 34143] = some ⟨40936, 69080, 46268, 3228, 9768, 54998, 41906, 18252⟩ := by rfl
private lemma bs_263_13 : bothStep 69169 11528 40118 234 ⟨40936, 69080, 46268, 3228, 9768, 54998, 41906, 18252⟩ [55980, 43486, 33422, 40228, 55047, 34441, 56307, 18502, 48475, 8752, 40208, 53767, 42115, 13056, 19644, 16810, 62307, 11756] = some ⟨35510, 11532, 250, 36930, 13522, 67163, 31199, 44099⟩ := by rfl
private lemma bs_263_14 : bothStep 69169 11528 40118 252 ⟨35510, 11532, 250, 36930, 13522, 67163, 31199, 44099⟩ [50379, 68084, 12699, 55712, 60858, 47537, 61454, 17226, 68905] = some ⟨10608, 31824, 16674, 13675, 60221, 36244, 65160, 8833⟩ := by rfl
private lemma ok_263 : CongSq (S0 (-6) 263) ((jacobiSym 3 263 : ℚ) * S0 (-50) 263) 263 := by
  have h0 : bothInv (263 * 263) 11528 40118 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h0 bs_263_0
  have h2 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h1 bs_263_1
  have h3 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h2 bs_263_2
  have h4 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h3 bs_263_3
  have h5 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h4 bs_263_4
  have h6 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h5 bs_263_5
  have h7 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h6 bs_263_6
  have h8 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h7 bs_263_7
  have h9 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h8 bs_263_8
  have h10 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h9 bs_263_9
  have h11 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h10 bs_263_10
  have h12 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h11 bs_263_11
  have h13 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h12 bs_263_12
  have h14 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h13 bs_263_13
  have h15 := bothStep_sound (by norm_num : 1 < 263 * 263) _ _ _ _ h14 bs_263_14
  exact finish_both (by norm_num) (by omega) ⟨10608, 31824, 16674, 13675, 60221, 36244, 65160, 8833⟩ h15 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_269_0 : bothStep 72361 12060 59336 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [36181, 48241, 54271, 57889, 60301, 31012, 63316, 64321, 65125, 46048, 66331, 22265, 15506, 67537, 31658, 63848, 68341, 7617] = some ⟨11813, 43325, 37442, 52030, 3687, 64224, 12348, 42324⟩ := by rfl
private lemma bs_269_1 : bothStep 72361 12060 59336 18 ⟨11813, 43325, 37442, 52030, 3687, 64224, 12348, 42324⟩ [68743, 58578, 23024, 47192, 69346, 26050, 47313, 69681, 7753, 59885, 69949, 51353, 15829, 63590, 31924, 49619, 70351, 52804] = some ⟨59044, 24787, 43225, 12900, 62462, 454, 50543, 12259⟩ := by rfl
private lemma bs_269_2 : bothStep 72361 12060 59336 36 ⟨59044, 24787, 43225, 12900, 62462, 454, 50543, 12259⟩ [39989, 31542, 70552, 54712, 29289, 45436, 11512, 70753, 23596, 7698, 34673, 66454, 13025, 45403, 59837, 58708, 71021, 38154] = some ⟨31290, 64791, 37390, 4944, 44692, 68574, 70964, 11930⟩ := by rfl
private lemma bs_269_3 : bothStep 72361 12060 59336 54 ⟨31290, 64791, 37390, 4944, 44692, 68574, 70964, 11930⟩ [40057, 2539, 66123, 29435, 71155, 4745, 61857, 19526, 44095, 4453, 31795, 71281, 15962, 39851, 60990, 66246, 71356, 3965] = some ⟨66049, 19333, 70494, 45407, 13407, 61394, 15277, 70694⟩ := by rfl
private lemma bs_269_4 : bothStep 72361 12060 59336 72 ⟨66049, 19333, 70494, 45407, 13407, 61394, 15277, 70694⟩ [26402, 56924, 56175, 68602, 15771, 48546, 35276, 23227, 27356, 62771, 50825, 41714, 22718, 44082, 5756, 17887, 71557, 13518] = some ⟨64588, 61254, 68141, 26171, 9046, 17366, 54600, 69690⟩ := by rfl
private lemma bs_269_5 : bothStep 72361 12060 59336 90 ⟨64588, 61254, 68141, 26171, 9046, 17366, 54600, 69690⟩ [11798, 41238, 3849, 44940, 53517, 746, 33227, 45317, 42693, 65913, 58882, 61823, 66099, 40660, 29354, 39900, 71691, 53109] = some ⟨23506, 27407, 5625, 2451, 66542, 13891, 1737, 9926⟩ := by rfl
private lemma bs_269_6 : bothStep 72361 12060 59336 108 ⟨23506, 27407, 5625, 2451, 66542, 13891, 1737, 9926⟩ [19077, 65842, 56209, 7044, 37450, 52855, 69242, 10514, 50898, 40133, 71758, 23921, 38553, 66478, 67109, 5210, 9763, 52419] = some ⟨41399, 11734, 36687, 56693, 36564, 69176, 67097, 44981⟩ := by rfl
private lemma bs_269_7 : bothStep 72361 12060 59336 126 ⟨41399, 11734, 36687, 56693, 36564, 69176, 67097, 44981⟩ [58228, 63386, 38407, 4419, 52078, 32100, 71821, 71825, 7981, 66551, 56106, 6247, 30495, 2566, 33123, 48072, 35678, 11977] = some ⟨64512, 9851, 5839, 34889, 2925, 11107, 13314, 6127⟩ := by rfl
private lemma bs_269_8 : bothStep 72361 12060 59336 144 ⟨64512, 9851, 5839, 34889, 2925, 11107, 13314, 6127⟩ [38163, 70392, 13201, 21854, 28462, 15814, 64268, 63375, 34301, 39215, 44066, 49777, 24273, 67810, 17638, 17079, 47794, 39510] = some ⟨41647, 40967, 46884, 29246, 2686, 1230, 58998, 12278⟩ := by rfl
private lemma bs_269_9 : bothStep 72361 12060 59336 162 ⟨41647, 40967, 46884, 29246, 2686, 1230, 58998, 12278⟩ [13678, 12718, 67566, 4333, 61593, 57375, 20857, 49087, 11359, 38481, 22041, 24396, 2878, 33932, 45124, 70744, 71959, 25986] = some ⟨19589, 422, 42329, 61202, 62186, 49669, 12615, 56823⟩ := by rfl
private lemma bs_269_10 : bothStep 72361 12060 59336 180 ⟨19589, 422, 42329, 61202, 62186, 49669, 12615, 56823⟩ [6759, 25702, 5899, 25033, 20619, 45274, 38105, 30629, 22470, 43947, 62939, 25870, 373, 49725, 52794, 19835, 58839, 25090] = some ⟨68801, 49815, 33225, 65393, 40134, 51893, 44553, 33259⟩ := by rfl
private lemma bs_269_11 : bothStep 72361 12060 59336 198 ⟨68801, 49815, 33225, 65393, 40134, 51893, 44553, 33259⟩ [57527, 72001, 69137, 8555, 29441, 54359, 67092, 37404, 69230, 13849, 20330, 30179, 14677, 22082, 19950, 66976, 72026, 38348] = some ⟨4404, 23683, 369, 13684, 68174, 45455, 65631, 70405⟩ := by rfl
private lemma bs_269_12 : bothStep 72361 12060 59336 216 ⟨4404, 23683, 369, 13684, 68174, 45455, 65631, 70405⟩ [62735, 25442, 45719, 43875, 32921, 14602, 64285, 43095, 3522, 57060, 18725, 48346, 62608, 71108, 34621, 4969, 5257, 30484] = some ⟨5119, 16000, 11140, 46653, 47785, 42097, 40298, 57362⟩ := by rfl
private lemma bs_269_13 : bothStep 72361 12060 59336 234 ⟨5119, 16000, 11140, 46653, 47785, 42097, 40298, 57362⟩ [25449, 16182, 56247, 52984, 35879, 23720, 48141, 55983, 55457, 27763, 33239, 50682, 69735, 45044, 2605, 15856, 41062, 24025] = some ⟨61184, 38618, 36370, 43499, 56621, 13685, 22305, 11195⟩ := by rfl
private lemma bs_269_14 : bothStep 72361 12060 59336 252 ⟨61184, 38618, 36370, 43499, 56621, 13685, 22305, 11195⟩ [62390, 38025, 29114, 32661, 31693, 28218, 55384, 14694, 38390, 46223, 26039, 40686, 16050, 54203, 72091] = some ⟨6904, 20174, 51164, 38737, 41689, 32768, 48738, 61729⟩ := by rfl
private lemma ok_269 : CongSq (S0 (-6) 269) ((jacobiSym 3 269 : ℚ) * S0 (-50) 269) 269 := by
  have h0 : bothInv (269 * 269) 12060 59336 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h0 bs_269_0
  have h2 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h1 bs_269_1
  have h3 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h2 bs_269_2
  have h4 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h3 bs_269_3
  have h5 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h4 bs_269_4
  have h6 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h5 bs_269_5
  have h7 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h6 bs_269_6
  have h8 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h7 bs_269_7
  have h9 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h8 bs_269_8
  have h10 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h9 bs_269_9
  have h11 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h10 bs_269_10
  have h12 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h11 bs_269_11
  have h13 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h12 bs_269_12
  have h14 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h13 bs_269_13
  have h15 := bothStep_sound (by norm_num : 1 < 269 * 269) _ _ _ _ h14 bs_269_14
  exact finish_both (by norm_num) (by omega) ⟨6904, 20174, 51164, 38737, 41689, 32768, 48738, 61729⟩ h15 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_271_0 : bothStep 73441 12240 16157 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [36721, 48961, 55081, 58753, 61201, 52458, 64261, 65281, 66097, 13353, 67321, 16948, 26229, 68545, 68851, 69121, 69361, 11596] = some ⟨49487, 66143, 34202, 57430, 17341, 9846, 18534, 54757⟩ := by rfl
private lemma bs_271_1 : bothStep 73441 12240 16157 18 ⟨49487, 66143, 34202, 57430, 17341, 9846, 18534, 54757⟩ [69769, 17486, 43397, 35124, 70381, 41127, 8474, 70721, 49835, 50649, 70993, 35536, 71146, 4451, 71281, 39868, 71401, 55577] = some ⟨27234, 45709, 27308, 33645, 42827, 1596, 24060, 21057⟩ := by rfl
private lemma bs_271_2 : bothStep 73441 12240 16157 36 ⟨27234, 45709, 27308, 33645, 42827, 1596, 24060, 21057⟩ [5798, 54610, 71605, 7165, 8743, 49530, 58419, 71809, 17562, 62503, 71911, 7494, 57284, 72001, 4237, 34642, 72081, 32047] = some ⟨13202, 61831, 63069, 4080, 27615, 71283, 72788, 43270⟩ := by rfl
private lemma bs_271_3 : bothStep 73441 12240 16157 54 ⟨13202, 61831, 63069, 4080, 27615, 71283, 72788, 43270⟩ [61638, 52826, 62045, 47301, 72217, 49362, 17768, 30309, 35573, 32766, 38946, 56999, 72361, 11708, 19934, 21722, 72421, 24145] = some ⟨48121, 40887, 9160, 31491, 36395, 50222, 37939, 43756⟩ := by rfl
private lemma bs_271_4 : bothStep 73441 12240 16157 72 ⟨48121, 40887, 9160, 31491, 36395, 50222, 37939, 43756⟩ [64509, 13709, 2899, 64857, 27305, 27889, 72523, 48054, 40303, 5309, 41092, 72577, 24765, 16883, 65930, 41259, 72625, 54879] = some ⟨6016, 37008, 70924, 29786, 47182, 7559, 51724, 19477⟩ := by rfl
private lemma bs_271_5 : bothStep 73441 12240 16157 90 ⟨6016, 37008, 70924, 29786, 47182, 7559, 51724, 19477⟩ [8781, 60806, 67972, 61072, 72676, 6057, 3747, 25964, 28642, 26177, 72721, 36364, 38839, 62250, 17321, 65891, 72761, 32341] = some ⟨37658, 66260, 48025, 58531, 50322, 30181, 52800, 32558⟩ := by rfl
private lemma bs_271_6 : bothStep 73441 12240 16157 108 ⟨37658, 66260, 48025, 58531, 50322, 30181, 52800, 32558⟩ [52744, 43006, 30819, 57193, 26413, 21713, 67743, 67164, 60371, 20366, 72829, 61302, 24681, 51349, 8884, 52290, 51875, 16770] = some ⟨10276, 16208, 68808, 67738, 7840, 19840, 13833, 19404⟩ := by rfl
private lemma bs_271_7 : bothStep 73441 12240 16157 126 ⟨10276, 16208, 68808, 67738, 7840, 19840, 13833, 19404⟩ [54507, 16510, 16383, 42607, 19473, 64606, 65220, 72897, 72901, 40741, 5854, 8982, 9967, 69795, 10861, 34923, 72931, 24818] = some ⟨9288, 63913, 17429, 52294, 14149, 65021, 51908, 30008⟩ := by rfl
private lemma bs_271_8 : bothStep 73441 12240 16157 144 ⟨9288, 63913, 17429, 52294, 14149, 65021, 51908, 30008⟩ [48793, 2498, 68975, 13801, 43575, 68091, 38170, 72961, 69149, 65860, 50373, 4210, 50665, 60508, 72982, 46984, 24027, 54067] = some ⟨4618, 5736, 53987, 39394, 64869, 11569, 16132, 68755⟩ := by rfl
private lemma bs_271_9 : bothStep 73441 12240 16157 162 ⟨4618, 5736, 53987, 39394, 64869, 11569, 16132, 68755⟩ [56872, 59643, 39375, 13193, 20546, 6953, 73009, 42089, 49103, 58583, 45162, 37350, 32965, 15767, 57350, 2872, 73033, 71818] = some ⟨37338, 17186, 33156, 69861, 70973, 1383, 30862, 55973⟩ := by rfl
private lemma bs_271_10 : bothStep 73441 12240 16157 180 ⟨37338, 17186, 33156, 69861, 70973, 1383, 30862, 55973⟩ [64160, 16454, 41111, 55180, 30403, 39666, 33986, 10103, 30536, 24224, 36338, 40716, 39749, 10922, 38594, 49582, 12982, 66060] = some ⟨14387, 73181, 26943, 49428, 18515, 30433, 61766, 56118⟩ := by rfl
private lemma bs_271_11 : bothStep 73441 12240 16157 198 ⟨14387, 73181, 26943, 49428, 18515, 30433, 61766, 56118⟩ [14321, 43480, 49809, 70185, 73081, 1433, 18182, 28383, 56140, 27760, 31125, 50817, 45381, 31721, 69666, 9906, 73101, 68026] = some ⟨61052, 29798, 15102, 282, 58004, 4038, 8280, 4119⟩ := by rfl
private lemma bs_271_12 : bothStep 73441 12240 16157 216 ⟨61052, 29798, 15102, 282, 58004, 4038, 8280, 4119⟩ [52891, 57009, 26372, 5317, 21503, 988, 52130, 29050, 65317, 50794, 49927, 20525, 47577, 21619, 70592, 49486, 33582, 41877] = some ⟨11474, 19222, 56027, 27209, 72869, 26567, 45463, 21833⟩ := by rfl
private lemma bs_271_13 : bothStep 73441 12240 16157 234 ⟨11474, 19222, 56027, 27209, 72869, 26567, 45463, 21833⟩ [66906, 58257, 10183, 37796, 73135, 53938, 30651, 16018, 49061, 16187, 62395, 892, 4442, 26250, 26145, 9363, 62658, 16546] = some ⟨63130, 64772, 4820, 41723, 68924, 55281, 52736, 22567⟩ := by rfl
private lemma bs_271_14 : bothStep 73441 12240 16157 252 ⟨63130, 64772, 4820, 41723, 68924, 55281, 52736, 22567⟩ [8385, 73153, 63974, 16860, 8255, 70889, 44912, 30108, 58024, 63109, 46457, 50993, 32303, 13753, 32610, 18292, 73169] = some ⟨51580, 7316, 69864, 55556, 26823, 48188, 42949, 67931⟩ := by rfl
private lemma ok_271 : CongSq (S0 (-6) 271) ((jacobiSym 3 271 : ℚ) * S0 (-50) 271) 271 := by
  have h0 : bothInv (271 * 271) 12240 16157 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h0 bs_271_0
  have h2 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h1 bs_271_1
  have h3 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h2 bs_271_2
  have h4 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h3 bs_271_3
  have h5 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h4 bs_271_4
  have h6 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h5 bs_271_5
  have h7 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h6 bs_271_6
  have h8 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h7 bs_271_7
  have h9 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h8 bs_271_8
  have h10 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h9 bs_271_9
  have h11 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h10 bs_271_10
  have h12 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h11 bs_271_11
  have h13 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h12 bs_271_12
  have h14 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h13 bs_271_13
  have h15 := bothStep_sound (by norm_num : 1 < 271 * 271) _ _ _ _ h14 bs_271_14
  exact finish_both (by norm_num) (by omega) ⟨51580, 7316, 69864, 55556, 26823, 48188, 42949, 67931⟩ h15 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_277_0 : bothStep 76729 12788 29157 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [38365, 51153, 57547, 15346, 63941, 32884, 67138, 17051, 7673, 55803, 70335, 23609, 16442, 56268, 33569, 9027, 46890, 32307] = some ⟨24995, 5420, 24338, 73870, 45297, 35299, 27348, 25742⟩ := by rfl
private lemma bs_277_1 : bothStep 76729 12788 29157 18 ⟨24995, 5420, 24338, 73870, 45297, 35299, 27348, 25742⟩ [42201, 62114, 66266, 73393, 73532, 18415, 50169, 31260, 8221, 15875, 28134, 56928, 55149, 18601, 42878, 67960, 23445, 68434] = some ⟨21956, 54552, 73865, 6733, 8020, 17170, 25707, 8219⟩ := by rfl
private lemma bs_277_2 : bothStep 76729 12788 29157 36 ⟨21956, 54552, 73865, 6733, 8020, 17170, 25707, 8219⟩ [54518, 33446, 59465, 46786, 31057, 8922, 33133, 18756, 75061, 24488, 36766, 15659, 47572, 3009, 63449, 66595, 15630, 57198] = some ⟨41677, 74199, 54510, 22273, 46854, 1459, 68833, 71785⟩ := by rfl
private lemma bs_277_3 : bothStep 76729 12788 29157 54 ⟨41677, 74199, 54510, 22273, 46854, 1459, 68833, 71785⟩ [42475, 10769, 46302, 2601, 14067, 42767, 28464, 46281, 65939, 66105, 47665, 49244, 21439, 75617, 33980, 45389, 50087, 12613] = some ⟨71703, 12390, 35834, 4526, 21498, 16082, 35098, 558⟩ := by rfl
private lemma bs_277_4 : bothStep 76729 12788 29157 72 ⟨71703, 12390, 35834, 4526, 21498, 16082, 35098, 558⟩ [34217, 57291, 27259, 51817, 16723, 72844, 68097, 10420, 23393, 68409, 53893, 32497, 4461, 30868, 54931, 6897, 9378, 14334] = some ⟨6044, 19527, 6926, 12653, 27167, 37376, 75249, 34486⟩ := by rfl
private lemma bs_277_5 : bothStep 76729 12788 29157 90 ⟨6044, 19527, 6926, 12653, 27167, 37376, 75249, 34486⟩ [75895, 18976, 12244, 37153, 18383, 37969, 46194, 57353, 23786, 66853, 39869, 64065, 70089, 73806, 71662, 22947, 7815, 54907] = some ⟨7117, 38498, 25247, 40588, 3897, 56998, 68620, 57884⟩ := by rfl
private lemma bs_277_6 : bothStep 76729 12788 29157 108 ⟨7117, 38498, 25247, 40588, 3897, 56998, 68620, 57884⟩ [28599, 73964, 59602, 38025, 43749, 60716, 23151, 36725, 39665, 56096, 45398, 5073, 59748, 66748, 14232, 3683, 61505, 3625] = some ⟨39730, 45454, 7669, 48736, 45709, 61293, 62285, 3066⟩ := by rfl
private lemma bs_277_7 : bothStep 76729 12788 29157 126 ⟨39730, 45454, 7669, 48736, 45709, 61293, 62285, 3066⟩ [71334, 2974, 71417, 49786, 62197, 70383, 24622, 6252, 49084, 42565, 76173, 76177, 16990, 33739, 61059, 16097, 63408, 3175] = some ⟨66365, 33016, 17370, 9471, 25237, 53994, 60982, 75231⟩ := by rfl
private lemma bs_277_8 : bothStep 76729 12788 29157 144 ⟨66365, 33016, 17370, 9471, 25237, 53994, 60982, 75231⟩ [44671, 30796, 55473, 12874, 67010, 58436, 51994, 1003, 64273, 57423, 46726, 12218, 36422, 73351, 72413, 21446, 5210, 29656] = some ⟨10439, 62459, 1533, 2795, 51747, 62575, 59277, 52556⟩ := by rfl
private lemma bs_277_9 : bothStep 76729 12788 29157 162 ⟨10439, 62459, 1533, 2795, 51747, 62575, 59277, 52556⟩ [50061, 19066, 72569, 71675, 65311, 25425, 54613, 29166, 40595, 65641, 15434, 13592, 65830, 867, 41813, 11145, 4689, 71642] = some ⟨68902, 74480, 28810, 38212, 66367, 37202, 3927, 47056⟩ := by rfl
private lemma bs_277_10 : bothStep 76729 12788 29157 180 ⟨68902, 74480, 28810, 38212, 66367, 37202, 3927, 47056⟩ [7167, 39832, 76312, 75070, 9488, 7796, 6122, 15427, 56941, 69498, 47556, 43334, 57349, 22035, 23097, 61539, 67041, 37015] = some ⟨11114, 72798, 38596, 16021, 60508, 53292, 37434, 8482⟩ := by rfl
private lemma bs_277_11 : bothStep 76729 12788 29157 198 ⟨11114, 72798, 38596, 16021, 60508, 53292, 37434, 8482⟩ [11893, 41991, 71791, 46113, 58299, 24703, 70397, 50782, 73409, 2937, 36903, 60365, 35831, 40706, 49838, 32476, 42272, 62939] = some ⟨59338, 65759, 1991, 22710, 70996, 66144, 12254, 7136⟩ := by rfl
private lemma bs_277_12 : bothStep 76729 12788 29157 216 ⟨59338, 65759, 1991, 22710, 70996, 66144, 12254, 7136⟩ [65818, 55357, 52664, 42010, 36982, 40601, 29801, 19097, 57377, 51040, 60239, 16418, 30358, 68425, 49940, 18112, 56727, 50935] = some ⟨37871, 22560, 64169, 60166, 39964, 30315, 68575, 38482⟩ := by rfl
private lemma bs_277_13 : bothStep 76729 12788 29157 234 ⟨37871, 22560, 64169, 60166, 39964, 30315, 68575, 38482⟩ [58197, 75434, 28048, 69024, 22699, 45528, 40901, 54626, 29874, 64515, 33374, 49703, 7116, 22803, 40206, 49828, 69117, 62475] = some ⟨3371, 17966, 42058, 75034, 58740, 26551, 60484, 69685⟩ := by rfl
private lemma bs_277_14 : bothStep 76729 12788 29157 252 ⟨3371, 17966, 42058, 75034, 58740, 26551, 60484, 69685⟩ [40177, 61985, 35667, 37021, 1487, 75544, 74073, 61442, 24893, 30925, 69463, 13319, 73556, 2299, 12311, 5990, 3126, 40488] = some ⟨38635, 17389, 6025, 68117, 14247, 55743, 8268, 32883⟩ := by rfl
private lemma bs_277_15 : bothStep 76729 12788 29157 270 ⟨38635, 17389, 6025, 68117, 14247, 55743, 8268, 32883⟩ [24542, 4778, 59647, 57477, 76451] = some ⟨39242, 40997, 10415, 51521, 74507, 65876, 21871, 74605⟩ := by rfl
private lemma ok_277 : CongSq (S0 (-6) 277) ((jacobiSym 3 277 : ℚ) * S0 (-50) 277) 277 := by
  have h0 : bothInv (277 * 277) 12788 29157 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h0 bs_277_0
  have h2 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h1 bs_277_1
  have h3 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h2 bs_277_2
  have h4 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h3 bs_277_3
  have h5 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h4 bs_277_4
  have h6 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h5 bs_277_5
  have h7 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h6 bs_277_6
  have h8 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h7 bs_277_7
  have h9 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h8 bs_277_8
  have h10 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h9 bs_277_9
  have h11 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h10 bs_277_10
  have h12 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h11 bs_277_11
  have h13 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h12 bs_277_12
  have h14 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h13 bs_277_13
  have h15 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h14 bs_277_14
  have h16 := bothStep_sound (by norm_num : 1 < 277 * 277) _ _ _ _ h15 bs_277_15
  exact finish_both (by norm_num) (by omega) ⟨39242, 40997, 10415, 51521, 74507, 65876, 21871, 74605⟩ h16 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_281_0 : bothStep 78961 13160 64748 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [39481, 52641, 59221, 63169, 65801, 67681, 69091, 17547, 71065, 50248, 72381, 6074, 73321, 73697, 74026, 60382, 48254, 54026] = some ⟨75879, 9389, 17642, 6069, 14578, 13726, 55315, 65642⟩ := by rfl
private lemma bs_281_1 : bothStep 78961 13160 64748 18 ⟨75879, 9389, 17642, 6069, 14578, 13726, 55315, 65642⟩ [75013, 75201, 25124, 37764, 75671, 28426, 3037, 5849, 76141, 13614, 76329, 58584, 37013, 69390, 30191, 76705, 24127, 25609] = some ⟨32520, 65848, 3263, 45724, 34033, 2130, 34026, 10926⟩ := by rfl
private lemma bs_281_2 : bothStep 78961 13160 64748 36 ⟨32520, 65848, 3263, 45724, 34033, 2130, 34026, 10926⟩ [27013, 28345, 76987, 63554, 77081, 60598, 12562, 50886, 18882, 77281, 77316, 32229, 14213, 72768, 40999, 8939, 42405, 41634] = some ⟨46113, 24125, 11230, 76890, 21111, 20810, 72971, 54269⟩ := by rfl
private lemma bs_281_3 : bothStep 78961 13160 64748 54 ⟨46113, 24125, 11230, 76890, 21111, 20810, 72971, 54269⟩ [77551, 44329, 6807, 41488, 77645, 11650, 29292, 25067, 57987, 17007, 34695, 51855, 54576, 12588, 77833, 70064, 51544, 41103] = some ⟨47032, 39170, 14680, 32111, 45141, 36123, 17371, 35821⟩ := by rfl
private lemma bs_281_4 : bothStep 78961 13160 64748 72 ⟨47032, 39170, 14680, 32111, 45141, 36123, 17371, 35821⟩ [52285, 62116, 52987, 63579, 53653, 76962, 77974, 28270, 31777, 76107, 78021, 59453, 30299, 4538, 6281, 74525, 25443, 23428] = some ⟨47185, 33516, 51253, 61743, 4524, 28179, 44737, 54429⟩ := by rfl
private lemma bs_281_5 : bothStep 78961 13160 64748 90 ⟨47185, 33516, 51253, 61743, 4524, 28179, 44737, 54429⟩ [9441, 19528, 78121, 73974, 38658, 26049, 55595, 23130, 46587, 60198, 36384, 65162, 59980, 78209, 43950, 31732, 60683, 33323] = some ⟨69925, 65191, 34962, 41146, 18437, 33976, 27266, 49464⟩ := by rfl
private lemma bs_281_6 : bothStep 78961 13160 64748 108 ⟨69925, 65191, 34962, 41146, 18437, 33976, 27266, 49464⟩ [20817, 61177, 78256, 69877, 61645, 23345, 42884, 62089, 20744, 8626, 78303, 4568, 5825, 47505, 14646, 68854, 52014, 47874] = some ⟨64812, 25068, 31739, 20484, 70303, 10910, 73051, 53307⟩ := by rfl
private lemma bs_281_7 : bothStep 78961 13160 64748 126 ⟨64812, 25068, 31739, 20484, 70303, 10910, 73051, 53307⟩ [68474, 72840, 47984, 51837, 56828, 7718, 65408, 16962, 27288, 70892, 6294, 61351, 78397, 78401, 35032, 22087, 25772, 18515] = some ⟨44464, 40267, 35270, 34172, 42315, 40604, 3484, 67372⟩ := by rfl
private lemma bs_281_8 : bothStep 78961 13160 64748 144 ⟨44464, 40267, 35270, 34172, 42315, 40604, 3484, 67372⟩ [60032, 10743, 65623, 61473, 31058, 32944, 65974, 24256, 71270, 27509, 66307, 55323, 38481, 29300, 38987, 16675, 14135, 66366] = some ⟨34092, 61105, 55086, 27087, 24738, 23766, 39430, 18195⟩ := by rfl
private lemma bs_281_9 : bothStep 78961 13160 64748 162 ⟨34092, 61105, 55086, 27087, 24738, 23766, 39430, 18195⟩ [55369, 13878, 77534, 18440, 78491, 18689, 69207, 67417, 54630, 49750, 2269, 15341, 42621, 66470, 76743, 53817, 52202, 1745] = some ⟨6319, 38541, 38337, 28342, 15677, 24225, 62336, 26756⟩ := by rfl
private lemma bs_281_10 : bothStep 78961 13160 64748 180 ⟨6319, 38541, 38337, 28342, 15677, 24225, 62336, 26756⟩ [11714, 56524, 44201, 20914, 9764, 77272, 78541, 34676, 36987, 29352, 19329, 3273, 52505, 5669, 67278, 41685, 11565, 43250] = some ⟨42408, 76621, 51945, 8402, 26172, 7579, 16567, 43026⟩ := by rfl
private lemma bs_281_11 : bothStep 78961 13160 64748 198 ⟨42408, 76621, 51945, 8402, 26172, 7579, 16567, 43026⟩ [62774, 17285, 30099, 13225, 18192, 28503, 32581, 4196, 29990, 19268, 78585, 75593, 21975, 49675, 15866, 43704, 69822, 76050] = some ⟨16770, 35246, 47596, 51048, 74825, 37717, 13635, 77097⟩ := by rfl
private lemma bs_281_12 : bothStep 78961 13160 64748 216 ⟨16770, 35246, 47596, 51048, 74825, 37717, 13635, 77097⟩ [56142, 13701, 49889, 65384, 70069, 62319, 39128, 73346, 74419, 4522, 70303, 69996, 51153, 21193, 21442, 3050, 70525, 78625] = some ⟨64378, 7497, 25385, 49364, 31596, 35226, 47218, 64635⟩ := by rfl
private lemma bs_281_13 : bothStep 78961 13160 64748 234 ⟨64378, 7497, 25385, 49364, 31596, 35226, 47218, 64635⟩ [10372, 25654, 4313, 6938, 78632, 67166, 2284, 62064, 42393, 22238, 63233, 70969, 7323, 25369, 34427, 22021, 26007, 53681] = some ⟨39503, 6032, 75363, 64995, 26975, 33873, 59719, 29632⟩ := by rfl
private lemma bs_281_14 : bothStep 78961 13160 64748 252 ⟨39503, 6032, 75363, 64995, 26975, 33873, 59719, 29632⟩ [23937, 46138, 34237, 8910, 36420, 48779, 23992, 27833, 65399, 58245, 28414, 17580, 3859, 51162, 32704, 29060, 8481, 24475] = some ⟨56308, 461, 25804, 32056, 15770, 18430, 59330, 56564⟩ := by rfl
private lemma bs_281_15 : bothStep 78961 13160 64748 270 ⟨56308, 461, 25804, 32056, 15770, 18430, 59330, 56564⟩ [13644, 60450, 35446, 24119, 3147, 64138, 70156, 59150, 78679] = some ⟨9741, 28661, 25234, 47209, 21912, 39290, 73389, 42669⟩ := by rfl
private lemma ok_281 : CongSq (S0 (-6) 281) ((jacobiSym 3 281 : ℚ) * S0 (-50) 281) 281 := by
  have h0 : bothInv (281 * 281) 13160 64748 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h0 bs_281_0
  have h2 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h1 bs_281_1
  have h3 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h2 bs_281_2
  have h4 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h3 bs_281_3
  have h5 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h4 bs_281_4
  have h6 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h5 bs_281_5
  have h7 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h6 bs_281_6
  have h8 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h7 bs_281_7
  have h9 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h8 bs_281_8
  have h10 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h9 bs_281_9
  have h11 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h10 bs_281_10
  have h12 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h11 bs_281_11
  have h13 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h12 bs_281_12
  have h14 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h13 bs_281_13
  have h15 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h14 bs_281_14
  have h16 := bothStep_sound (by norm_num : 1 < 281 * 281) _ _ _ _ h15 bs_281_15
  exact finish_both (by norm_num) (by omega) ⟨9741, 28661, 25234, 47209, 21912, 39290, 73389, 42669⟩ h16 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_283_0 : bothStep 80089 13348 14416 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [40045, 53393, 60067, 16018, 66741, 34324, 70078, 44494, 8009, 43685, 73415, 61607, 17162, 58732, 35039, 37689, 22247, 59013] = some ⟨64301, 54443, 14258, 10581, 41935, 47044, 35929, 22352⟩ := by rfl
private lemma bs_283_1 : bothStep 80089 13348 14416 18 ⟨64301, 54443, 14258, 10581, 41935, 47044, 35929, 22352⟩ [44049, 64834, 61887, 52232, 76752, 51257, 70848, 68224, 8581, 35902, 29366, 74922, 57564, 41258, 58889, 70936, 51168, 15152] = some ⟨40383, 20457, 22223, 29141, 30052, 38599, 18048, 50910⟩ := by rfl
private lemma bs_283_2 : bothStep 80089 13348 14416 36 ⟨40383, 20457, 22223, 29141, 30052, 38599, 18048, 50910⟩ [69551, 47232, 62069, 44928, 32417, 52151, 70988, 72970, 26116, 78385, 38376, 27786, 65673, 12563, 35424, 66489, 34112, 8737] = some ⟨17006, 64217, 55333, 53871, 30205, 73548, 63347, 40247⟩ := by rfl
private lemma bs_283_3 : bothStep 80089 13348 14416 54 ⟨17006, 64217, 55333, 53871, 30205, 73548, 63347, 40247⟩ [44335, 19671, 17951, 46153, 14683, 60395, 37461, 75004, 28782, 44357, 20629, 63354, 69489, 44107, 35468, 78961, 25584, 9874] = some ⟨52542, 43967, 33600, 1472, 39140, 67223, 63706, 47542⟩ := by rfl
private lemma bs_283_4 : bothStep 80089 13348 14416 72 ⟨52542, 43967, 33600, 1472, 39140, 67223, 63706, 47542⟩ [7576, 43782, 74820, 17682, 23616, 14193, 71079, 76134, 22464, 13509, 56253, 71609, 66120, 65360, 35494, 72890, 36485, 8801] = some ⟨77267, 47906, 35014, 37763, 72023, 44558, 62047, 58877⟩ := by rfl
private lemma bs_283_5 : bothStep 80089 13348 14416 90 ⟨77267, 47906, 35014, 37763, 72023, 44558, 62047, 58877⟩ [13058, 24974, 79237, 59856, 19188, 41283, 13893, 40449, 72881, 60265, 46326, 67648, 17712, 77038, 73289, 1497, 17056, 15430] = some ⟨4674, 54168, 58690, 15852, 48226, 17155, 78908, 43094⟩ := by rfl
private lemma bs_283_6 : bothStep 80089 13348 14416 108 ⟨4674, 54168, 58690, 15852, 48226, 17155, 78908, 43094⟩ [44413, 31747, 62212, 77254, 49880, 42482, 49020, 15744, 63121, 39708, 47386, 18533, 70242, 14976, 58775, 42287, 37502, 28378] = some ⟨21335, 67365, 19395, 14185, 29971, 63056, 20239, 44786⟩ := by rfl
private lemma bs_283_7 : bothStep 80089 13348 14416 126 ⟨21335, 67365, 19395, 14185, 29971, 63056, 20239, 44786⟩ [14391, 44080, 62223, 18341, 50359, 31313, 31677, 77716, 74789, 67228, 62098, 28809, 17734, 79521, 79525, 71128, 12792, 39216] = some ⟨49809, 8626, 76539, 34205, 77297, 70082, 14951, 19977⟩ := by rfl
private lemma bs_283_8 : bothStep 80089 13348 14416 144 ⟨49809, 8626, 76539, 34205, 77297, 70082, 14951, 19977⟩ [4937, 9262, 3788, 26338, 21891, 46144, 37410, 30884, 8841, 47020, 11808, 16834, 47141, 22163, 75584, 18903, 38067, 15723] = some ⟨75620, 72280, 50567, 36117, 7598, 73923, 31769, 77415⟩ := by rfl
private lemma bs_283_9 : bothStep 80089 13348 14416 162 ⟨75620, 72280, 50567, 36117, 7598, 73923, 31769, 77415⟩ [11232, 56305, 46799, 19183, 68171, 4739, 75849, 6557, 33060, 24073, 32680, 30205, 17747, 68777, 36445, 32662, 58287, 23009] = some ⟨55058, 38289, 50443, 31965, 28088, 9054, 35685, 8782⟩ := by rfl
private lemma bs_283_10 : bothStep 80089 13348 14416 180 ⟨55058, 38289, 50443, 31965, 28088, 9054, 35685, 8782⟩ [44445, 46828, 6529, 35066, 12487, 54392, 79663, 78394, 29928, 14676, 9594, 66810, 60686, 41482, 46991, 32930, 60269, 66003] = some ⟨70749, 16920, 75399, 21809, 1357, 23074, 17730, 67082⟩ := by rfl
private lemma bs_283_11 : bothStep 80089 13348 14416 198 ⟨70749, 16920, 75399, 21809, 1357, 23074, 17730, 67082⟩ [76485, 21118, 70177, 50894, 23163, 57039, 33824, 68095, 8856, 78173, 38519, 60731, 76689, 79713, 40793, 26448, 8528, 45027] = some ⟨11013, 18333, 1336, 19700, 42605, 47039, 32069, 71159⟩ := by rfl
private lemma bs_283_12 : bothStep 80089 13348 14416 216 ⟨11013, 18333, 1336, 19700, 42605, 47039, 32069, 71159⟩ [7715, 56684, 62251, 46024, 55918, 77575, 31106, 14594, 38627, 70563, 24940, 74843, 21241, 5894, 24510, 12718, 7872, 15677] = some ⟨59624, 68247, 30455, 52574, 15263, 43646, 46818, 894⟩ := by rfl
private lemma bs_283_13 : bothStep 80089 13348 14416 234 ⟨59624, 68247, 30455, 52574, 15263, 43646, 46818, 894⟩ [71605, 4731, 19854, 76738, 23693, 56162, 49311, 25378, 35121, 21575, 7488, 53825, 69432, 4503, 61188, 44033, 18751, 19310] = some ⟨29395, 41774, 73872, 2730, 62706, 40731, 14571, 39529⟩ := by rfl
private lemma bs_283_14 : bothStep 80089 13348 14416 252 ⟨29395, 41774, 73872, 2730, 62706, 40731, 14571, 39529⟩ [14189, 50566, 47240, 14335, 22040, 59371, 71156, 48483, 49215, 65472, 65224, 77369, 55701, 50993, 55883, 59248, 38858, 70632] = some ⟨9986, 13372, 32422, 38330, 13973, 19839, 44998, 44209⟩ := by rfl
private lemma bs_283_15 : bothStep 80089 13348 14416 270 ⟨9986, 13372, 32422, 38330, 13973, 19839, 44998, 44209⟩ [77439, 29630, 33614, 33783, 31049, 28913, 54449, 35021, 8867, 19951, 79805] = some ⟨38299, 34242, 33790, 8206, 28860, 65323, 44897, 41257⟩ := by rfl
private lemma ok_283 : CongSq (S0 (-6) 283) ((jacobiSym 3 283 : ℚ) * S0 (-50) 283) 283 := by
  have h0 : bothInv (283 * 283) 13348 14416 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h0 bs_283_0
  have h2 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h1 bs_283_1
  have h3 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h2 bs_283_2
  have h4 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h3 bs_283_3
  have h5 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h4 bs_283_4
  have h6 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h5 bs_283_5
  have h7 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h6 bs_283_6
  have h8 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h7 bs_283_7
  have h9 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h8 bs_283_8
  have h10 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h9 bs_283_9
  have h11 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h10 bs_283_10
  have h12 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h11 bs_283_11
  have h13 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h12 bs_283_12
  have h14 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h13 bs_283_13
  have h15 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h14 bs_283_14
  have h16 := bothStep_sound (by norm_num : 1 < 283 * 283) _ _ _ _ h15 bs_283_15
  exact finish_both (by norm_num) (by omega) ⟨38299, 34242, 33790, 8206, 28860, 65323, 44897, 41257⟩ h16 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])
private lemma bs_293_0 : bothStep 85849 14308 84132 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ [42925, 57233, 64387, 17170, 71541, 73585, 75118, 47694, 8585, 15609, 78695, 59434, 79717, 62956, 37559, 5050, 23847, 36147] = some ⟨3950, 47458, 82827, 33621, 68201, 79563, 74452, 298⟩ := by rfl
private lemma bs_293_1 : bothStep 85849 14308 84132 18 ⟨3950, 47458, 82827, 33621, 68201, 79563, 74452, 298⟩ [47217, 81761, 50729, 26128, 82272, 3434, 29717, 15898, 82783, 47365, 31478, 8308, 61704, 5203, 2525, 14717, 54848, 9281] = some ⟨27484, 26142, 51386, 28310, 77581, 23256, 81724, 79975⟩ := by rfl
private lemma bs_293_2 : bothStep 85849 14308 84132 36 ⟨27484, 26142, 51386, 28310, 77581, 23256, 81724, 79975⟩ [60998, 77044, 66533, 69098, 83805, 3993, 68289, 78218, 13064, 73063, 41136, 84097, 1717, 58916, 57783, 46974, 7949, 71801] = some ⟨31720, 74496, 70377, 385, 56213, 13631, 34501, 53401⟩ := by rfl
private lemma bs_293_3 : bothStep 85849 14308 84132 54 ⟨31720, 74496, 70377, 385, 56213, 13631, 34501, 53401⟩ [84316, 12049, 66607, 64023, 15739, 50665, 4154, 55870, 30852, 80566, 45526, 3844, 44187, 65942, 50283, 8464, 27424, 84673] = some ⟨60090, 15097, 65507, 28463, 24020, 78685, 40856, 78089⟩ := by rfl
private lemma bs_293_4 : bothStep 85849 14308 84132 72 ⟨60090, 15097, 65507, 28463, 24020, 78685, 40856, 78089⟩ [47565, 29761, 30499, 14494, 38522, 60855, 76191, 62532, 34549, 44476, 84827, 1010, 44921, 73021, 77069, 45336, 39109, 45283] = some ⟨67386, 64198, 53135, 65201, 17402, 48028, 56540, 18509⟩ := by rfl
private lemma bs_293_5 : bothStep 85849 14308 84132 90 ⟨67386, 64198, 53135, 65201, 17402, 48028, 56540, 18509⟩ [6532, 60002, 79456, 41569, 20568, 21241, 84973, 58967, 43783, 850, 29458, 29172, 71816, 33522, 23487, 44128, 46899, 55920] = some ⟨23859, 73264, 41327, 44873, 57226, 26925, 74361, 28997⟩ := by rfl
private lemma bs_293_6 : bothStep 85849 14308 84132 108 ⟨23859, 73264, 41327, 44873, 57226, 26925, 74361, 28997⟩ [78825, 31710, 42158, 47103, 48949, 56735, 76228, 82914, 74936, 49778, 50794, 1419, 68257, 51649, 2077, 69366, 27935, 57458] = some ⟨74504, 61822, 16547, 43637, 3188, 43678, 45923, 16128⟩ := by rfl
private lemma bs_293_7 : bothStep 85849 14308 84132 126 ⟨74504, 61822, 16547, 43637, 3188, 43678, 45923, 16128⟩ [15426, 1331, 40283, 83883, 22763, 17428, 1922, 54689, 65018, 46371, 32971, 12970, 68066, 81587, 4232, 21012, 13712, 9473] = some ⟨61893, 74177, 14711, 1320, 55120, 71043, 71851, 10673⟩ := by rfl
private lemma bs_293_8 : bothStep 85849 14308 84132 144 ⟨61893, 74177, 14711, 1320, 55120, 71043, 71851, 10673⟩ [85261, 85265, 66707, 82392, 57805, 23310, 58174, 48255, 7247, 53171, 19261, 48666, 73352, 15658, 81020, 40525, 31266, 61095] = some ⟨63557, 55385, 32856, 29612, 83108, 10200, 42297, 20888⟩ := by rfl
private lemma bs_293_9 : bothStep 85849 14308 84132 162 ⟨63557, 55385, 32856, 29612, 83108, 10200, 42297, 20888⟩ [60199, 52550, 22238, 46780, 85338, 57402, 505, 61249, 65385, 66992, 79435, 37283, 81459, 21341, 22668, 27817, 62479, 48379] = some ⟨23698, 7897, 19647, 1268, 40181, 12003, 84974, 8087⟩ := by rfl
private lemma bs_293_10 : bothStep 85849 14308 84132 180 ⟨23698, 7897, 19647, 1268, 40181, 12003, 84974, 8087⟩ [65566, 74121, 3266, 19026, 30001, 16068, 39728, 75856, 63709, 39104, 10284, 26244, 53545, 84088, 85411, 23968, 72408, 41846] = some ⟨19625, 6132, 12435, 721, 84301, 10413, 73536, 28436⟩ := by rfl
private lemma bs_293_11 : bothStep 85849 14308 84132 198 ⟨19625, 6132, 12435, 721, 84301, 10413, 73536, 28436⟩ [64816, 58514, 425, 55823, 14729, 65329, 14586, 50597, 35908, 18895, 16761, 39873, 54668, 60054, 22064, 52308, 66374, 13451] = some ⟨905, 56902, 44764, 78112, 19122, 46669, 37478, 66236⟩ := by rfl
private lemma bs_293_12 : bothStep 85849 14308 84132 216 ⟨905, 56902, 44764, 78112, 19122, 46669, 37478, 66236⟩ [27960, 85457, 82337, 13596, 15855, 71605, 21079, 67153, 66476, 35928, 67399, 69354, 71292, 62064, 38114, 26160, 41457, 66122] = some ⟨32532, 24954, 71818, 24944, 7363, 70548, 54940, 24126⟩ := by rfl
private lemma bs_293_13 : bothStep 85849 14308 84132 234 ⟨32532, 24954, 71818, 24944, 7363, 70548, 54940, 24126⟩ [37468, 20285, 24889, 84053, 25397, 17811, 43634, 20844, 77053, 51159, 68749, 75422, 43963, 72058, 34683, 73536, 56892, 49202] = some ⟨67826, 27988, 63242, 51454, 33162, 31206, 39209, 57297⟩ := by rfl
private lemma bs_293_14 : bothStep 85849 14308 84132 252 ⟨67826, 27988, 63242, 51454, 33162, 31206, 39209, 57297⟩ [28729, 28953, 7713, 23383, 43590, 13590, 63066, 81573, 84866, 50269, 54306, 78074, 8714, 15112, 961, 29361, 70269, 81414] = some ⟨75749, 72240, 50446, 21678, 75506, 4049, 68629, 48032⟩ := by rfl
private lemma bs_293_15 : bothStep 85849 14308 84132 270 ⟨75749, 72240, 50446, 21678, 75506, 4049, 68629, 48032⟩ [32509, 72327, 66110, 31530, 59410, 20455, 6485, 48617, 34033, 24441, 83718, 40346, 2116, 71089, 10506, 83456, 6856, 5347] = some ⟨13253, 33151, 31276, 54416, 18290, 45139, 55161, 7522⟩ := by rfl
private lemma bs_293_16 : bothStep 85849 14308 84132 288 ⟨13253, 33151, 31276, 54416, 18290, 45139, 55161, 7522⟩ [47661, 64313, 85555] = some ⟨68171, 32229, 13009, 64459, 10249, 64703, 4267, 31156⟩ := by rfl
private lemma ok_293 : CongSq (S0 (-6) 293) ((jacobiSym 3 293 : ℚ) * S0 (-50) 293) 293 := by
  have h0 : bothInv (293 * 293) 14308 84132 0 ⟨1, 4, 1, 1, 1, 1, 0, 0⟩ := bothInv_init
  have h1 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h0 bs_293_0
  have h2 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h1 bs_293_1
  have h3 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h2 bs_293_2
  have h4 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h3 bs_293_3
  have h5 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h4 bs_293_4
  have h6 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h5 bs_293_5
  have h7 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h6 bs_293_6
  have h8 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h7 bs_293_7
  have h9 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h8 bs_293_8
  have h10 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h9 bs_293_9
  have h11 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h10 bs_293_10
  have h12 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h11 bs_293_11
  have h13 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h12 bs_293_12
  have h14 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h13 bs_293_13
  have h15 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h14 bs_293_14
  have h16 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h15 bs_293_15
  have h17 := bothStep_sound (by norm_num : 1 < 293 * 293) _ _ _ _ h16 bs_293_16
  exact finish_both (by norm_num) (by omega) ⟨68171, 32229, 13009, 64459, 10249, 64703, 4267, 31156⟩ h17 (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq]) (by norm_num [Int.ModEq])

private def allPrimes : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def divBySmall (p : ℕ) : Bool :=
  ([3, 5, 7, 11, 13, 17] : List ℕ).any fun d => p != d && p % d == 0

private lemma not_divBySmall_of_prime {p : ℕ} (hp : p.Prime) : divBySmall p = false := by
  simp only [divBySmall, List.any_eq_false, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
  intro d hd hne hmod
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
  · simp at hd
  · exact hne rfl

private lemma mem_primes_1 : ∀ k ∈ List.range 50,
    let p := 2 * k + 7
    p ∈ allPrimes ∨ divBySmall p = true := by decide

private lemma mem_primes_2 : ∀ k ∈ List.range 50,
    let p := 2 * k + 107
    p ∈ allPrimes ∨ divBySmall p = true := by decide

private lemma mem_primes_3 : ∀ k ∈ List.range 47,
    let p := 2 * k + 207
    p ∈ allPrimes ∨ divBySmall p = true := by decide

theorem OMA.solution : OMA.R_oeis_a329073_R1_H4_R1_H3_R1.H1 := by
  intro p hle hp hp5
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hnd := not_divBySmall_of_prime hp
  have hm : p ∈ allPrimes := by
    by_cases h1 : p < 107
    · have h := mem_primes_1 ((p - 7) / 2) (List.mem_range.mpr (by omega))
      dsimp only at h
      rw [show 2 * ((p - 7) / 2) + 7 = p by omega] at h
      exact h.resolve_right (by simp [hnd])
    · by_cases h2 : p < 207
      · have h := mem_primes_2 ((p - 107) / 2) (List.mem_range.mpr (by omega))
        dsimp only at h
        rw [show 2 * ((p - 107) / 2) + 107 = p by omega] at h
        exact h.resolve_right (by simp [hnd])
      · have h := mem_primes_3 ((p - 207) / 2) (List.mem_range.mpr (by omega))
        dsimp only at h
        rw [show 2 * ((p - 207) / 2) + 207 = p by omega] at h
        exact h.resolve_right (by simp [hnd])
  simp only [allPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7
  · exact ok_11
  · exact ok_13
  · exact ok_17
  · exact ok_19
  · exact ok_23
  · exact ok_29
  · exact ok_31
  · exact ok_37
  · exact ok_41
  · exact ok_43
  · exact ok_47
  · exact ok_53
  · exact ok_59
  · exact ok_61
  · exact ok_67
  · exact ok_71
  · exact ok_73
  · exact ok_79
  · exact ok_83
  · exact ok_89
  · exact ok_97
  · exact ok_101
  · exact ok_103
  · exact ok_107
  · exact ok_109
  · exact ok_113
  · exact ok_127
  · exact ok_131
  · exact ok_137
  · exact ok_139
  · exact ok_149
  · exact ok_151
  · exact ok_157
  · exact ok_163
  · exact ok_167
  · exact ok_173
  · exact ok_179
  · exact ok_181
  · exact ok_191
  · exact ok_193
  · exact ok_197
  · exact ok_199
  · exact ok_211
  · exact ok_223
  · exact ok_227
  · exact ok_229
  · exact ok_233
  · exact ok_239
  · exact ok_241
  · exact ok_251
  · exact ok_257
  · exact ok_263
  · exact ok_269
  · exact ok_271
  · exact ok_277
  · exact ok_281
  · exact ok_283
  · exact ok_293
