import OMAReductions.R_oeis_a279143_R3_H2_R1_H1_R1

-- Reduction oeis-a279143.R3.H2.R1.H1.R1.H2.R1 of step oeis-a279143.R3.H2.R1.H1.R1.H2
-- Credit: @tch1001

namespace OMA.R_oeis_a279143_R3_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a279143 OMA.R_oeis_a279143_R3

-- Finite cone certificate adapted from the seed certificate by @mw079 in R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a279143.R1.lean
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private lemma seeds : ∀ i : Fin 4, cell 137 (12+3*i.val) 7 0 = true := by
  let row : ℕ → ℕ
    | 0 => 0x1
    | 1 => 0x0
    | 2 => 0x100000000005
    | 3 => 0x800000
    | 4 => 0x10000000000100000000015
    | 5 => 0x180000c00002800000
    | 6 => 0x1000000000050000080001100002000055
    | 7 => 0x8000000000200000400008800000
    | 8 => 0x1000000000010000000000500000c000110000200015d
    | 9 => 0x180000c000068000310001a8000c50002a800014
    | 10 => 0x10000000000500000800001000000000040000000011000020000541
    | 11 => 0x8000000000600003c0001e8000f10003ac000470008b80001c
    | 12 => 0x1000000000010000000001500000c000050000000010500000000151000200015d5
    | 13 => 0x180000c000028000010001a8000f10003e800070001aa800c04002aa800140
    | 14 => 0x100000000005000008000110000200005400000000104000020005050008800115100200005415
    | 15 => 0x80000000002000004000088000010002ac00071000b880005000222800404008aa8001c0
    | 16 => 0x1000000000010000000000500000c000110000200005500008800115000220005450008800115100220015d55
    | 17 => 0x180000c000068000310001a8000c500068800300001a2000c400068880301001a2280c40402a8a801400
    | 18 => 0x1000000000050000080000100000000004000000000100000200005500008c001150002200054500088011151020200541d5
    | 19 => 0x8000000000600003c0001e8000f10007ac003c7001e8800f01007a2803c4101e8880f01003a2280440408baa801d40
    | 20 => 0x1000000000010000000001500000c000050000000000500000000015000028000540000800011400022010545000880155510208015d415
    | 21 => 0x180000c000028000010001a8000f10007e8003f0001fa800fc0007e8003f0101fa2c0fc4103e888070101aa228c00042aa2a8141c0
    | _ => 0
  let pred (t : ℕ) (x y : ℤ) := if t=0 then decide (x=0 ∧ y=0) else
    if (t:ℤ) < |x|+|y| then decide (t%2=1) else (row t).testBit (22*x.natAbs+y.natAbs)
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) := (137 : ℕ).testBit
    ((f x y).toNat+2*((f (x+1) y).toNat+(f (x-1) y).toNat+(f x (y+1)).toNat+(f x (y-1)).toNat))
  have check (t : Fin 21) (x : Fin 22) : ∀ y : Fin 22,
      step (pred t) x y = pred (t.val+1) x y := by
    fin_cases t <;> fin_cases x <;> decide +kernel
  have eqn (t : ℕ) (ht : t≤21) : cell 137 t = pred t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext x y
      have ac : cell 137 (t+1) x y = cell 137 (t+1) |x| |y| := by
        rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
          simp [abs_of_nonneg,abs_of_nonpos,hx,hy,mirrorX,mirrorY]
      have ap : pred (t+1) x y = pred (t+1) |x| |y| := by
        rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
          simp [pred,abs_of_nonneg,abs_of_nonpos,hx,hy]
      rw [ac,ap]
      by_cases out : ((t+1:ℕ):ℤ) < |x|+|y|
      · rw [outside _ _ _ (by simpa only [abs_abs] using out)]
        simp only [pred,Nat.succ_ne_zero,if_false,abs_abs,out,if_true]
      have lx : x.natAbs<22 := by have := Int.natCast_natAbs x; have := abs_nonneg y; omega
      have ly : y.natAbs<22 := by have := Int.natCast_natAbs y; have := abs_nonneg x; omega
      change step (cell 137 t) |x| |y| = _
      rw [ih (by omega)]
      simpa only [Int.natCast_natAbs] using check ⟨t,by omega⟩ ⟨x.natAbs,lx⟩ ⟨y.natAbs,ly⟩
  intro i
  rw [eqn _ (by have := i.isLt; omega)]
  fin_cases i <;> decide +kernel


private theorem dark_even_birth (t : ℕ) (x y : ℤ) (hp : (x+y)%2=0)
    (hc : cell 137 t x y=false) : cell 137 (t+1) x y=true := by
  have east := local_rules.1 t (x+1) y (by omega)
  have west := local_rules.1 t (x-1) y (by omega)
  have north := local_rules.1 t x (y+1) (by omega)
  have south := local_rules.1 t x (y-1) (by omega)
  simp only [add_sub_cancel_right,sub_add_cancel,hc] at east west north south
  have e : cell 137 t (x+1) y=false := by grind
  have w : cell 137 t (x-1) y=false := by grind
  have n : cell 137 t x (y+1)=false := by grind
  have s : cell 137 t x (y-1)=false := by grind
  simp only [cell,hc,e,w,n,s]
  decide

private theorem sync_of_pulse (t : ℕ) (x : ℤ) (odd : x%2=1)
    (pulse : ∃ k : Fin 3, cell 137 (t+k.val) x 0=true) :
    cell 137 t x 1 = cell 137 t (x-1) 0 := by
  have before (s : ℕ) (h : cell 137 (s+1) x 0=true) :
      cell 137 s x 1=false ∧ cell 137 s (x-1) 0=false := by
    rw [local_rules.2.2.2 s x,if_neg (by omega)] at h
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at h
    exact ⟨h.2,h.1.1⟩
  obtain ⟨k,h⟩ := pulse
  fin_cases k
  · change cell 137 t x 0=true at h
    have a := local_rules.1 t x 0 (by omega) h
    exact a.2.2.1.trans a.2.1.symm
  · change cell 137 (t+1) x 0=true at h
    obtain ⟨a,b⟩ := before t h
    rw [a,b]
  · change cell 137 (t+1+1) x 0=true at h
    obtain ⟨a,b⟩ := before (t+1) h
    cases ha : cell 137 t x 1 <;> cases hb : cell 137 t (x-1) 0
    all_goals first | rfl | exact (by simpa [a] using dark_even_birth t x 1 (by omega) ha : False).elim | exact (by simpa [b] using dark_even_birth t (x-1) 0 (by omega) hb : False).elim

/-- At depths 10 through 14, the edge alone supplies the synchronizing pulse. -/
theorem edge_sync (t : ℕ) (x : ℤ) (hx : 1 ≤ x) (hd : x+10 ≤ (t:ℤ))
    (hu : (t:ℤ) ≤ x+14) (hr : x%8=7) :
    cell 137 t x 1 = cell 137 t (x-1) 0 := by
  obtain ⟨m,rfl⟩ := OMA.R_oeis_a279143_R3_H2_R1.mod8_seven x (by omega) hr
  have pulses (n : ℕ) (hn : n=18 ∨ n=21) (m : ℕ) :
      cell 137 (n+8*m) (8*(m:ℤ)+7) 0=true := by
    induction m with
    | zero =>
      simp only [Nat.add_zero,Nat.cast_zero,mul_zero,zero_add]
      rcases hn with rfl | rfl
      · exact seeds 2
      · exact seeds 3
    | succ m ih =>
      have move := edge_certificate.2.1 (n+8*m) ((n:ℤ)-7) (by omega) (by omega)
      have htime : n+8*(m+1) = (n+8*m)+8 := by omega
      have hnext : (((n+8*m+8 : ℕ):ℤ)-((n:ℤ)-7)) = 8*((m+1:ℕ):ℤ)+7 := by
        push_cast; ring
      have hprev : (((n+8*m : ℕ):ℤ)-((n:ℤ)-7)) = 8*(m:ℤ)+7 := by
        push_cast; ring
      rw [hnext,hprev] at move
      rw [htime,move,ih]
  apply sync_of_pulse t _ (by omega)
  by_cases h : t ≤ 18+8*m
  · refine ⟨⟨18+8*m-t,by omega⟩,?_⟩
    simpa only [show t+(18+8*m-t)=18+8*m by omega] using pulses 18 (Or.inl rfl) m
  · refine ⟨⟨21+8*m-t,by omega⟩,?_⟩
    simpa only [show t+(21+8*m-t)=21+8*m by omega] using pulses 21 (Or.inr rfl) m

/-- With equal centers, an odd population in the four nonshared sites is
exactly what makes the next pair differ. -/
theorem step_balance (t : ℕ) (x : ℤ) (hx : x%2=1)
    (h : cell 137 t x 1=cell 137 t (x-1) 0) :
    (cell 137 (t+1) x 1=cell 137 (t+1) (x-1) 0) ↔
    ((cell 137 t (x+1) 1).toNat + (cell 137 t (x-1) 1).toNat +
     (cell 137 t x 2).toNat + (cell 137 t (x-2) 0).toNat) % 2=0 := by
  cases ha : cell 137 t x 1 with
  | false =>
    have hb := h.symm.trans ha
    have dark (z w : ℤ)
        (f : cell 137 t z w=true → False) : cell 137 t z w=false := by
      cases hzw : cell 137 t z w
      · rfl
      · exact (f hzw).elim
    have e := dark (x+1) 1 (fun he => by simpa [ha] using (local_rules.1 t (x+1) 1 (by omega) he).2.1)
    have w := dark (x-1) 1 (fun hw => by simpa [ha] using (local_rules.1 t (x-1) 1 (by omega) hw).1)
    have n := dark x 2 (fun hn => by simpa [ha] using (local_rules.1 t x 2 (by omega) hn).2.2.2)
    have d := dark (x-2) 0 (fun hd => by
      have a := (local_rules.1 t (x-2) 0 (by omega) hd).1
      simp [show x-2+1=x-1 by omega,hb] at a)
    rw [dark_even_birth t x 1 (by omega) ha,dark_even_birth t (x-1) 0 (by omega) hb,e,w,n,d]
    decide
  | true =>
    have hb := h.symm.trans ha
    rw [local_rules.2.2.2 t (x-1),if_pos (by omega),hb]
    simp only [cell,ha]
    simp only [sub_add_cancel,show x-1-1=x-2 by omega,show (1:ℤ)+1=2 by decide,show (1:ℤ)-1=0 by decide]
    cases cell 137 t (x+1) 1 <;> cases cell 137 t (x-1) 1 <;> cases cell 137 t x 2 <;>
      cases cell 137 t (x-2) 0 <;> cases cell 137 t x 0 <;> decide

/-- A single lit site among the four remaining neighbors would desynchronize the pair. -/
def H1 : Prop := ∀ (t : ℕ) (x : ℤ), 1 ≤ x → x + 14 ≤ (t : ℤ) → x % 8 = 7 →
  ((cell 137 t (x+1) 1).toNat + (cell 137 t (x-1) 1).toNat +
     (cell 137 t x 2).toNat + (cell 137 t (x-2) 0).toNat) ≠ 1

/-- Three lit sites give the other odd population. -/
def H2 : Prop := ∀ (t : ℕ) (x : ℤ), 1 ≤ x → x + 14 ≤ (t : ℤ) → x % 8 = 7 →
  ((cell 137 t (x+1) 1).toNat + (cell 137 t (x-1) 1).toNat +
     (cell 137 t x 2).toNat + (cell 137 t (x-2) 0).toNat) ≠ 3

theorem necessary (allSync : OMA.R_oeis_a279143_R3_H2_R1_H1_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro t x hx hd hr bad
  all_goals
    have prev := allSync t x hx (by omega) hr
    have next := allSync (t+1) x hx (by omega) hr
    have even := (step_balance t x (by omega) prev).1 next
    rw [bad] at even
    omega

theorem main : H1 → H2 → OMA.R_oeis_a279143_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 t
  induction t with
  | zero => intro x hx hd hr; omega
  | succ t ih =>
    intro x hx hd hr
    by_cases hb : ((t+1 : ℕ):ℤ) ≤ x+14
    · exact edge_sync _ x hx hd hb hr
    have deep : x+14 ≤ (t:ℤ) := by omega
    apply (step_balance t x (by omega) (ih x hx (by omega) hr)).2
    have h₁ := h1 t x hx deep hr
    have h₃ := h2 t x hx deep hr
    have bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have := bound (cell 137 t (x+1) 1)
    have := bound (cell 137 t (x-1) 1)
    have := bound (cell 137 t x 2)
    have := bound (cell 137 t (x-2) 0)
    omega

end OMA.R_oeis_a279143_R3_H2_R1_H1_R1_H2_R1
