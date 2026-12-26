import OMAReductions.R_mse_4815847_R1_H2_R1_H1_R1

-- Credit: @YOHSUKE-TAKAHASHI (the finite slice proof and the first 25 even rows)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R1.H2.R2.lean
-- Credit: @gaogentleman-beep (extension to 550, generation and verification of the new chains)

/- In each slope cone, both closed sides through a specified pivot contain
strictly more than half the weight. Any integer cut contains one such closed
side in its entirety. Each record stores n-i in four bits and j
in nine bits. Successive pivots give the shared cone boundary, checked
like every other endpoint. The final endpoint is rounded up to cover n/4. -/

namespace EvenPascal

open Finset OMA.S_mse_4815847

private def mass (n : ℕ) (u v d : ℤ) : ℕ :=
  ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), Nat.choose p.1 p.2

private def total (n : ℕ) := 2^(n+1) - 2*(n+1)

private def row (r : ℕ) (u v d : ℤ) : ℕ :=
  ∑ k ∈ Ioc 0 (r-1), if u*(r:ℤ)+v*k ≤ d then Nat.choose r k else 0

private lemma mass_rows (n : ℕ) (u v d : ℤ) :
    mass n u v d = ∑ r ∈ range (n+1), row r u v d := by
  unfold mass entries row
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  have he : ((range (n+1)).filter (fun k => 1 ≤ k ∧ k+1 ≤ r)) = Ioc 0 (r-1) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [← he, sum_filter]

private lemma mass_zero (u v d : ℤ) : mass 0 u v d = 0 := by simp [mass, entries]

private lemma mass_succ (n : ℕ) (u v d : ℤ) :
    mass (n+1) u v d = mass n u v d + row (n+1) u v d := by
  simp only [mass_rows, sum_range_succ _ (n+1)]

private def rowPrefix (r k : ℕ) := ∑ x ∈ Ioc 0 k, r.choose x

private lemma rowPrefix_zero (r : ℕ) : rowPrefix r 0 = 0 := by simp [rowPrefix]
private lemma rowPrefix_step (r k : ℕ) : rowPrefix r (k+1) = rowPrefix r k + r.choose (k+1) := by
  exact sum_Ioc_succ_top (a := 0) (b := k) (by omega) _

private lemma full_row (n : ℕ) : rowPrefix (n+1) n + 2 = 2^(n+1) := by
  have h := Nat.sum_range_choose (n+1)
  rw [sum_range_succ] at h
  have hh : ∑ x ∈ range (n+1), (n+1).choose x = 1 + rowPrefix (n+1) n := by
    have he : range (n+1) = insert 0 (Ioc 0 n) := by ext x; simp
    rw [he,
      sum_insert (by simp), Nat.choose_zero_right, rowPrefix]
  rw [hh,Nat.choose_self] at h
  omega

private lemma total_eq (n : ℕ) : mass n 0 0 0 = total n := by
  induction n with
  | zero => simp [mass_zero,total]
  | succ n ih =>
    rw [mass_succ, ih]
    have h : row (n+1) 0 0 0 = rowPrefix (n+1) n := by simp [row,rowPrefix]
    rw [h]
    have h₁ := full_row n
    have h₂ : n+1 ≤ 2^n := Nat.lt_two_pow_self (n := n)
    unfold total
    rw [pow_succ 2 (n+1),pow_succ 2 n]
    omega

private lemma complement (n : ℕ) (u v d : ℤ) :
    mass n u v d + mass n (-u) (-v) (-d-1) = total n := by
  rw [← total_eq, mass_rows, mass_rows, mass_rows, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [neg_mul, zero_mul, zero_add, le_refl, if_true]
  split_ifs <;> omega

private lemma reflect_mass (n : ℕ) (u v d : ℤ) :
    mass n (u+v) (-v) d = mass n u v d := by
  rw [mass_rows,mass_rows]
  refine sum_congr rfl fun r hr => ?_
  unfold row
  apply sum_nbij' (fun k => r-k) (fun k => r-k)
  · intro k hk
    simp only [mem_Ioc] at *
    omega
  · intro k hk
    simp only [mem_Ioc] at *
    omega
  · intro k hk
    simp only [mem_Ioc] at hk
    omega
  · intro k hk
    simp only [mem_Ioc] at hk
    omega
  · intro k hk
    simp only [mem_Ioc] at hk
    have hkr : k ≤ r := by omega
    rw [Nat.choose_symm hkr, Nat.cast_sub hkr]
    congr 1
    ring_nf

private lemma rowPrefix_le_row {n k : ℕ} {u v d : ℤ} (hk : k ≤ n-1)
    (H : ∀ x, 0 < x → x ≤ k → u*(n:ℤ)+v*x ≤ d) :
    rowPrefix n k ≤ row n u v d := by
  unfold rowPrefix row
  calc
    _ = ∑ x ∈ Ioc 0 k, (if u*(n:ℤ)+v*x ≤ d then n.choose x else 0) := by
      apply sum_congr rfl
      intro x hx
      rw [if_pos (H x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)]
    _ ≤ _ := sum_le_sum_of_subset (fun x hx => mem_Ioc.mpr
      ⟨(mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2.trans hk⟩)

-- The row-prefix proof adapts @YOHSUKE-TAKAHASHI's finite_slice.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R1.H2.R2.lean
-- Store complementary suffixes. A left shift and two additions advance an entire row.
private def base : ℕ := 2^552
private def den : ℕ := base - 1
private def packed (r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun t w => (w <<< 552) + w + 2^t) r
private def val (r k : ℕ) := 2^r - (((packed r >>> (552*k)) &&& den) + 1)

private lemma rowPrefix_pascal (r k : ℕ) :
    rowPrefix (r+1) (k+1) = rowPrefix r k + rowPrefix r (k+1) + 1 := by
  induction k with
  | zero => simp [rowPrefix_step,rowPrefix_zero,Nat.choose_succ_succ,Nat.choose_zero_right]; omega
  | succ k ih =>
    rw [rowPrefix_step (r+1) (k+1),ih,rowPrefix_step r (k+1),Nat.choose_succ_succ]
    rw [rowPrefix_step r k]
    simp only [Nat.succ_eq_add_one]
    omega

private def F (r k : ℕ) := rowPrefix r k + 1
private lemma F_zero (k : ℕ) : F 0 k = 1 := by
  have e : rowPrefix 0 k = 0 := by
    unfold rowPrefix
    apply Finset.sum_eq_zero
    intro i hi
    exact Nat.choose_eq_zero_of_lt (Finset.mem_Ioc.mp hi).1
  simp only [F,e]
private lemma F_first (r : ℕ) : F r 0 = 1 := by simp [F,rowPrefix_zero]
private lemma F_next (r k : ℕ) : F (r+1) (k+1) = F r k + F r (k+1) := by
  simp only [F,rowPrefix_pascal]; omega
private lemma F_bound (r k : ℕ) : F r k ≤ 2^r := by
  induction r generalizing k with
  | zero => simp [F_zero]
  | succ r ih =>
    cases k with
    | zero => rw [F_first]; exact (show 0 < 2^(r+1) by positivity)
    | succ k => rw [F_next,pow_succ]; have := ih k; have := ih (k+1); omega
private def G (r k : ℕ) := 2^r - F r k
private lemma G_zero (k : ℕ) : G 0 k = 0 := by simp [G,F_zero]
private lemma G_first (r : ℕ) : G (r+1) 0 = G r 0 + 2^r := by
  have h := F_bound r 0
  rw [F_first] at h
  simp only [G,F_first,pow_succ]
  omega
private lemma G_next (r k : ℕ) : G (r+1) (k+1) = G r k + G r (k+1) := by
  have h := F_bound r k
  have h' := F_bound r (k+1)
  simp only [G,F_next,pow_succ]
  omega
private lemma base_eq_den : base = den+1 := by decide +kernel
private lemma cap_den (r : ℕ) (hr : r ≤ 550) : 2^r < den :=
  (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr).trans_lt
    (by decide +kernel : 2^550 < den)
private lemma digit_lt (r k : ℕ) (hr : r ≤ 550) : G r k < base := by
  have h := cap_den r hr
  have hb := base_eq_den
  dsimp only [G]
  omega
private lemma packed_step (r : ℕ) (_hr : r+1 ≤ 550) :
    packed (r+1) = (base+1)*packed r + 2^r := by
  change (packed r <<< 552) + packed r + 2^r = _
  rw [Nat.shiftLeft_eq_mul_pow, add_mul, one_mul, Nat.mul_comm (packed r), base]
private def word (r k : ℕ) := ∑ i ∈ range k, base^i * G r i
private lemma wzero (r : ℕ) : word r 0 = 0 := by simp [word]
private lemma wstep (r k : ℕ) : word r (k+1) = word r k + base^k * G r k := by
  simp only [word,sum_range_succ]
private lemma wbound (r k : ℕ) (hr : r ≤ 550) : word r k < base^k := by
  induction k with
  | zero => simp [wzero]
  | succ k ih =>
    rw [wstep,pow_succ]
    have g := Nat.mul_le_mul_left (base^k) (digit_lt r k hr)
    rw [Nat.mul_succ] at g
    omega
private lemma next_word (r k : ℕ) :
    (base+1)*word r (k+1) + 2^r = word (r+1) (k+1) + base^(k+1)*G r k := by
  induction k with
  | zero =>
    simp only [wstep,wzero,pow_zero,pow_one,one_mul,zero_add,G_first]
    ring
  | succ k ih =>
    rw [wstep r (k+1),wstep (r+1) (k+1),G_next,pow_succ base (k+1)]
    nlinarith only [ih]
private lemma lowword (r k : ℕ) (hr : r ≤ 550) : ∃ q, packed r = word r k + base^k*q := by
  induction r with
  | zero =>
    have ez : packed 0 = 0 := by decide +kernel
    exact ⟨0, by simp [word,ez,G_zero]⟩
  | succ r ih =>
    cases k with
    | zero => exact ⟨packed (r+1),by simp [wzero]⟩
    | succ k =>
      obtain ⟨q,h⟩ := ih (by omega)
      refine ⟨G r k + (base+1)*q,?_⟩
      rw [packed_step r hr,h,mul_add,add_right_comm ((base+1) * word r (k+1)),next_word]
      ring
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma valid (r k : ℕ) (hr : r ≤ 550) (_hk : k ≤ r) : val r k = rowPrefix r k := by
  obtain ⟨q,h⟩ := lowword r (k+1) hr
  have e : packed r = word r k + base^k*(G r k+base*q) := by
    rw [h,wstep,pow_succ]; ring
  have bp : 0 < base := by decide +kernel
  have mask (x : ℕ) : x &&& den = x % base := by
    unfold den base
    exact Nat.and_two_pow_sub_one_eq_mod x 552
  dsimp only [val]
  rw [mask,Nat.shiftRight_eq_div_pow,show 2^(552*k)=base^k by simp only [base,pow_mul],
    e,Nat.add_mul_div_left _ _ (pow_pos bp _),Nat.div_eq_of_lt (wbound r k hr),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit_lt r k hr)]
  have hF := F_bound r k
  dsimp only [G,F] at hF ⊢
  omega

private def atPt (s : (ℤ × ℕ)) (r k : ℕ) := s.1*(r:ℤ)+(s.2:ℤ)*k
private def mirror (s : (ℤ × ℕ)) : (ℤ × ℕ) := ⟨-s.1-s.2,s.2⟩
private def det (l h : (ℤ × ℕ)) := h.1*l.2-l.1*h.2
private def loOk (l : (ℤ × ℕ)) (u v : ℤ) := l.1*v ≤ u*l.2
private def hiOk (h : (ℤ × ℕ)) (u v : ℤ) := u*h.2 ≤ h.1*v

private lemma between {l h : (ℤ × ℕ)} {u v X Y : ℤ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (h₁ : l.1*X+(l.2:ℤ)*Y ≤ 0) (h₂ : h.1*X+(h.2:ℤ)*Y ≤ 0) :
    u*X+v*Y ≤ 0 := by
  have m₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h₁
  have m₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h₂
  apply nonpos_of_mul_nonpos_right _ hd
  dsimp [det]
  linarith only [m₁,m₂]

private lemma location {l h : (ℤ × ℕ)} {u v : ℤ} {i j r x : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (h₁ : atPt l r x ≤ atPt l i j) (h₂ : atPt h r x ≤ atPt h i j) :
    u*(r:ℤ)+v*x ≤ u*i+v*j := by
  unfold atPt at h₁ h₂
  have H := between (X := (r:ℤ)-i) (Y := (x:ℤ)-j) hd hl hh
    (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [H]

private def cap (s : (ℤ × ℕ)) (i j r : ℕ) : ℕ :=
  if s.2 = 0 then
    if s.1*r ≤ s.1*i then r-1 else 0
  else ((atPt s i j - s.1*r) / (s.2:ℤ)).toNat

private lemma cap_safe (s : (ℤ × ℕ)) (i j r x : ℕ) (hx : 0 < x) (h : x ≤ cap s i j r) :
    atPt s r x ≤ atPt s i j := by
  unfold cap at h
  split at h
  next hb =>
    split at h
    next hh => simpa [atPt,hb] using hh
    next => omega
  next hb =>
    have hp : 0 < (s.2:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    have he : (x:ℤ) ≤ (atPt s i j-s.1*r)/(s.2:ℤ) := by omega
    have ht := (Int.le_ediv_iff_mul_le hp).mp he
    unfold atPt
    unfold atPt at ht
    linarith only [ht]

private def roof (s : (ℤ × ℕ)) (i j r : ℕ) : Bool :=
  decide (s.1*2+s.2 ≤ atPt s i j) &&
    decide ((s.1+s.2)*r-s.2 ≤ atPt s i j)

private lemma roof_safe {s : (ℤ × ℕ)} {i j r t x : ℕ} (hr : roof s i j r)
    (ht : t ≤ r) (hx : 0 < x) (hxt : x < t) : atPt s t x ≤ atPt s i j := by
  simp only [roof,Bool.and_eq_true,decide_eq_true_eq] at hr
  have hx' : (x:ℤ) ≤ t-1 := by omega
  have hd := mul_le_mul_of_nonneg_left hx' (Int.natCast_nonneg s.2)
  unfold atPt at hr ⊢
  by_cases h : 0 ≤ s.1+s.2
  · have he := mul_le_mul_of_nonneg_left (show (t:ℤ) ≤ r by exact_mod_cast ht) h
    linarith only [he,hd,hr.2]
  · have he := mul_le_mul_of_nonpos_left (show (2:ℤ) ≤ t by omega) (le_of_not_ge h)
    linarith only [he,hd,hr.1]

private lemma roof_total {l h : (ℤ × ℕ)} {u v : ℤ} {i j r : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v)
    (rl : roof l i j r) (rh : roof h i j r) :
    mass r u v (u*i+v*j) = total r := by
  rw [← total_eq r]
  apply congrArg (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, p.1.choose p.2)
  ext p
  simp only [mem_filter,zero_mul,zero_add,le_refl,and_true]
  constructor
  · exact And.left
  · intro hp
    obtain ⟨⟨hp₁,hp₂⟩, hk,ht⟩ := (show (p.1 < r+1 ∧ p.2 < r+1) ∧
      1 ≤ p.2 ∧ p.2+1 ≤ p.1 by simpa [entries] using hp)
    exact ⟨hp,location hd hl hh (roof_safe rl (by omega) hk (by omega))
      (roof_safe rh (by omega) hk (by omega))⟩

private def enough (l h : ℤ × ℕ) (i j r : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun need => need == 0) (fun r prev need =>
    if need = 0 then true else
    if roof l i j (r+1) && roof h i j (r+1) then decide (need ≤ total (r+1)) else
    let k := min r (min (cap l i j (r+1)) (cap h i j (r+1)))
    prev (need-val (r+1) k)) r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma enough_sound (valid : ∀ r k, r ≤ 550 → k ≤ r → val r k = rowPrefix r k)
    {l h : (ℤ × ℕ)} {u v : ℤ} {i j : ℕ}
    (hd : 0 < det l h) (hl : loOk l u v) (hh : hiOk h u v) (r need : ℕ)
    (hr : r ≤ 550) (H : enough l h i j r need) :
    need ≤ mass r u v (u*i+v*j) := by
  induction r generalizing need with
  | zero => simp [enough] at H; omega
  | succ r ih =>
    simp only [enough] at H
    split at H
    · omega
    split at H
    next hr' =>
      obtain ⟨rl,rh⟩ := Bool.and_eq_true_iff.mp hr'
      rw [roof_total hd hl hh rl rh]
      exact of_decide_eq_true H
    next =>
      let k := min r (min (cap l i j (r+1)) (cap h i j (r+1)))
      have hk : k ≤ r := min_le_left ..
      have HL : k ≤ cap l i j (r+1) := (min_le_right ..).trans (min_le_left ..)
      have HH : k ≤ cap h i j (r+1) := (min_le_right ..).trans (min_le_right ..)
      have ha := ih (need-val (r+1) k) (by omega) H
      rw [valid _ _ hr (by omega)] at ha
      have hb : rowPrefix (r+1) k ≤ row (r+1) u v (u*i+v*j) :=
        rowPrefix_le_row (by omega) fun x hx hxk => location hd hl hh
          (cap_safe _ _ _ _ _ hx (hxk.trans HL)) (cap_safe _ _ _ _ _ hx (hxk.trans HH))
      rw [mass_succ]
      omega

private def target (n : ℕ) := total n / 2 + 1

private def good (n : ℕ) (l h : (ℤ × ℕ)) (i j : ℕ) : Bool :=
  decide (0 < det l h) && decide (j ≤ i) &&
    enough l h i j n (target n) &&
    enough (mirror h) (mirror l) i (i-j) n (target n)

private lemma mass_mono (n : ℕ) (u v : ℤ) {s t : ℤ} (hst : s ≤ t) :
    mass n u v s ≤ mass n u v t := by
  unfold mass
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,h.trans hst⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma good_sound (valid : ∀ r k, r ≤ 550 → k ≤ r → val r k = rowPrefix r k)
    (n : ℕ) (hn : n ≤ 550) (l h : (ℤ × ℕ)) (i j : ℕ) (u v d : ℤ)
    (hl : loOk l u v) (hh : hiOk h u v) (H : good n l h i j) :
    2*mass n u v d ≠ total n := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨hdet,hji⟩,H₁⟩,H₂⟩ := H
  by_cases hs : u*(i:ℤ)+v*j ≤ d
  · have hle := (enough_sound valid hdet hl hh n _ hn H₁).trans (mass_mono _ _ _ hs)
    unfold target at hle
    omega
  · let u' := -u-v
    have hd' : 0 < det (mirror h) (mirror l) := by
      dsimp [det,mirror] at hdet ⊢
      linarith
    have hl' : loOk (mirror h) u' v := by
      dsimp [hiOk,loOk,mirror,u'] at hh ⊢
      linarith
    have hh' : hiOk (mirror l) u' v := by
      dsimp [hiOk,loOk,mirror,u'] at hl ⊢
      linarith
    have ht : u'*(i:ℤ)+v*((i-j:ℕ):ℤ) ≤ -d-1 := by
      rw [Nat.cast_sub hji]
      dsimp [u']
      linarith
    have hle := (enough_sound valid hd' hl' hh' n _ hn H₂).trans (mass_mono _ _ _ ht)
    have hr := reflect_mass n (-u) (-v) (-d-1)
    have hm : mass n u' v (-d-1) = mass n (-u) (-v) (-d-1) := by
      simpa [u',sub_eq_add_neg] using hr
    rw [hm] at hle
    have hc := complement n u v d
    unfold target at hle
    omega

private def coverPoints (n : ℕ) (ps : List ((ℕ × ℕ) × (ℤ × ℕ))) (l : ℤ × ℕ) : Bool :=
  (List.zipWith (fun (left : ℤ × ℕ) item => match item with
    | some (pt,right) => good n left right pt.1 pt.2
    | none => decide ((n:ℤ)*left.2 ≤ 4*left.1))
    (l :: ps.map Prod.snd) (ps.map some ++ [none])).all id

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma coverPoints_sound (valid : ∀ r k, r ≤ 550 → k ≤ r → val r k = rowPrefix r k)
    (n : ℕ) (hn : n ≤ 550) (ps : List ((ℕ × ℕ) × (ℤ × ℕ))) (l : (ℤ × ℕ)) (u v d : ℤ)
    (hl : loOk l u v) (edge : (n:ℤ)*l.2 ≤ 4*l.1 → l.1*v < u*l.2) (hv : 0 ≤ v) (cutoff : 4*u < (n:ℤ)*v)
    (H : coverPoints n ps l) : 2*mass n u v d ≠ total n := by
  induction ps generalizing l with
  | nil =>
    have e : decide ((n:ℤ)*l.2 ≤ 4*l.1) = true := by simpa [coverPoints] using H
    have ht := of_decide_eq_true e
    have ge := mul_le_mul_of_nonneg_right ht hv
    have le := mul_le_mul_of_nonneg_right cutoff.le (Int.natCast_nonneg l.2)
    have he := edge ht
    nlinarith only [ge,le,he]
  | cons p ps ih =>
    obtain ⟨H₁,H₂⟩ := Bool.and_eq_true_iff.mp H
    by_cases hh : hiOk p.2 u v
    · exact good_sound valid n hn _ _ _ _ u v d hl hh H₁
    · exact ih _ (le_of_not_ge hh) (fun _ => lt_of_not_ge hh) H₂

-- The numeric checker is adapted from @YOHSUKE-TAKAHASHI's finite_slice.
private def decode (n count bits : ℕ) : List ((ℕ × ℕ) × (ℤ × ℕ)) :=
  let coord := fun (idx : ℕ) =>
    let w := bits >>> (13 * idx)
    (n - w % 16, (w >>> 4) % 512)
  let gap := fun (x y : ℕ) => (x - y) + (y - x)
  (List.range count).map fun t =>
    let p := coord t
    let q := coord (t + 1)
    let u := if t + 1 < count then gap p.2 q.2 else (n + 3) / 4
    let v := if t + 1 < count then gap p.1 q.1 else 1
    (p, ((u : ℤ), v))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row252 : ∃ ps, coverPoints 252 ps ⟨1,1⟩ = true := by
  exact ⟨decode 252 62 0xbc09c12f826c4c009a13082644c409713182584c809513282504cc09313382484d009113482404d408f13582384d808d13682304dc08a13782244e0088138821c4e408613982144e808313a82084ec08113b82004f007f13c82350f407e13d82008f80814, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row254 : ∃ ps, coverPoints 254 ps ⟨1,1⟩ = true := by
  exact ⟨decode 254 63 0x2784be09d13002704c209b13102644c6098132025c4ca09613302544ce094134024c4d209213502444d6090136023c4da08e13702344de08b13802284e208913902204e608713a02184ea08413b020c4ee08213c02044f208013d0224cf607f13e02048fa0824, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row256 : ∃ ps, coverPoints 256 ps ⟨1,1⟩ = true := by
  exact ⟨decode 256 63 0x27c4c009e13082744c409c13182684c809913282604cc09713382584d009513482504d409313582484d809113682404dc08f13782384e008c138822c4e408a13982244e808813a821c4ec08513b82104f008313c82084f408113d8228cf808013e82088fc0834, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row258 : ∃ ps, coverPoints 258 ps ⟨1,1⟩ = true := by
  exact ⟨decode 258 64 0x3002804c209f13102784c609d132026c4ca09a13302644ce098134025c4d209613502544d6094136024c4da09213702444de090138023c4e208d13902304e608b13a02284ea08913b02204ee08613c02144f208413d020c4f608213e022ccfa08113f020c8fe0844, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row260 : ∃ ps, coverPoints 260 ps ⟨1,1⟩ = true := by
  exact ⟨decode 260 64 0x3082844c40a0131827c4c809e13282704cc09b13382684d009913482604d409713582584d809513682504dc09313782484e009113882404e408e13982344e808c13a822c4ec08a13b82688f008713c82184f408513d82104f808313e8230cfc08213f82109000854, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row262 : ∃ ps, coverPoints 262 ps ⟨1,1⟩ = true := by
  exact ⟨decode 262 65 0xa313102884c60a113202804ca09e13302744ce09c134026c4d209a13502644d6098136025c4da09613702544de094138024c4e209213902444e608f13a02384ea08d13b02304ee08b13c02244f208813d021c4f608613e02144fa08413f0234cfe08314002149020864, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row264 : ∃ ps, coverPoints 264 ps ⟨1,1⟩ = true := by
  exact ⟨decode 264 65 0xa4131828c4c80a213282844cc09f13382784d009d13482704d409b13582684d809913682604dc09713782584e009513882504e409313982444e809013a823c4ec08e13b82344f008c13c82284f408913d82204f808713e82184fc08513f8238d0008414082189040874, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row266 : ∃ ps, coverPoints 266 ps ⟨1,1⟩ = true := by
  exact ⟨decode 266 66 0xc60a513202904ca0a313302884ce0a0134027c4d209e13502744d609c136026c4da09a13702644de098138025c4e209613902544e609413a02484ea09113b02404ee08f13c02384f208d13d022c4f608a13e02244fa08813f021c4fe086140023cd02085141021c9060884, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row268 : ∃ ps, coverPoints 268 ps ⟨1,1⟩ = true := by
  exact ⟨decode 268 66 0xc80a613282944cc0a4133828c4d00a113482804d409f13582784d809d13682704dc09b13782684e009913882604e409713982584e809513a824c4ec09213b82444f009013c823c4f408e13d82304f808b13e82284fc08913f82205000871408240d0408614182209080894, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row270 : ∃ ps, coverPoints 270 ps ⟨1,1⟩ = true := by
  exact ⟨decode 270 67 0x2a04ca0a713302984ce0a5134028c4d20a213502844d60a0136027c4da09e13702744de09c138026c4e209a13902644e609813a025c4ea09613b02504ee09313c02484f209113d02404f608f13e02344fa08c13f022c4fe08a14002245020881410230906087142022490a08a4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row272 : ∃ ps, coverPoints 272 ps ⟨1,1⟩ = true := by
  exact ⟨decode 272 67 0x2a44cc0a8133829c4d00a613482904d40a313582884d80a113682804dc09f13782784e009d13882704e409b13982684e809913a82604ec09713b82544f009413c824c4f409213d82444f809013e82384fc08d13f823050008b14082285040891418234908088142822890c08b4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row274 : ∃ ps, coverPoints 274 ps ⟨1,1⟩ = true := by
  exact ⟨decode 274 68 0x3302a84ce0a913402a04d20a713502944d60a4136028c4da0a213702844de0a0138027c4e209e13902744e609c13a026c4ea09a13b02644ee09813c02584f209513d02504f609313e02484fa09113f023c4fe08e140023450208c141022c50608a142023890a089143022c90e08c4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row276 : ∃ ps, coverPoints 276 ps ⟨1,1⟩ = true := by
  exact ⟨decode 276 68 0x3382ac4d00aa13482a44d40a813582984d80a513682904dc0a313782884e00a113882804e409f13982784e809d13a82704ec09b13b82684f009913c825c4f409613d82544f809413e824c4fc09213f824050008f140823850408d141823050808b142823c90c08a143823091008d4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row278 : ∃ ps, coverPoints 278 ps ⟨1,1⟩ = true := by
  exact ⟨decode 278 69 0xad13402b04d20ab13502a84d60a8136029c4da0a613702944de0a4138028c4e20a213902844e60a013a027c4ea09e13b02744ee09c13c026c4f209a13d02604f609713e02584fa09513f02504fe0931400244502090141023c50608e142023450a08c143024090e08b144023491208e4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row280 : ∃ ps, coverPoints 280 ps ⟨1,1⟩ = true := by
  exact ⟨decode 280 69 0xae13482b44d40ac13582ac4d80a913682a04dc0a713782984e00a513882904e40a313982884e80a113a82804ec09f13b82784f009d13c82704f409a13d82644f809813e825c4fc09613f82545000941408248504091141824050808f142823850c08d143824491008c144823891408f4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row282 : ∃ ps, coverPoints 282 ps ⟨1,1⟩ = true := by
  exact ⟨decode 282 70 0xd20af13502b84d60ad13602b04da0aa13702a44de0a8138029c4e20a613902944e60a413a028c4ea0a213b02844ee0a013c027c4f209e13d02744f609b13e02684fa09913f02604fe0971400258502094141024c506092142024450a090143023c50e08e144024891208d145023c9160904, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row284 : ∃ ps, coverPoints 284 ps ⟨1,1⟩ = true := by
  exact ⟨decode 284 70 0xd40b013582bc4d80ae13682b44dc0ab13782a84e00a913882a04e40a713982984e80a513a82904ec0a313b82884f00a113c82804f409f13d82784f809c13e826c4fc09a13f8264500098140825c5040951418250508093142824850c091143824051008f144824c91408e14582409180914, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row286 : ∃ ps, coverPoints 286 ps ⟨1,1⟩ = true := by
  exact ⟨decode 286 71 0x2c84d60b113602c04da0af13702b84de0ac13802ac4e20aa13902a44e60a813a029c4ea0a613b02944ee0a413c028c4f20a213d02844f60a013e027c4fa09d13f02704fe09b14002685020991410260506096142025450a094143024c50e0921440244512090145025091608f146024491a0924, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row288 : ∃ ps, coverPoints 288 ps ⟨1,1⟩ = true := by
  exact ⟨decode 288 71 0x2cc4d80b213682c44dc0b013782b84e00ad13882b04e40ab13982a84e80a913a82a04ec0a713b82984f00a513c82904f40a313d82884f80a113e82804fc09e13f827450009c140826c50409a1418264508097142825850c095143825051009314482485140911458254918090146824891c0934, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row290 : ∃ ps, coverPoints 290 ps ⟨1,1⟩ = true := by
  exact ⟨decode 290 72 0x3602d04da0b313702c84de0b113802bc4e20ae13902b44e60ac13a02ac4ea0aa13b02a44ee0a813c029c4f20a613d02944f60a413e028c4fa0a213f02844fe09f140027850209d141027050609b142026850a098143025c50e0961440254512094145024c516092146025891a091147024c91e0944, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row292 : ∃ ps, coverPoints 292 ps ⟨1,1⟩ = true := by
  exact ⟨decode 292 72 0x3682d44dc0b413782cc4e00b213882c04e40af13982b84e80ad13a82b04ec0ab13b82a84f00a913c82a04f40a713d82984f80a513e82904fc0a313f82885000a0140827c50409e141827450809c142826c50c099143826051009714482585140951458250518093146825c91c09214782509200954, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row294 : ∃ ps, coverPoints 294 ps ⟨1,1⟩ = true := by
  exact ⟨decode 294 73 0xb713702d84de0b513802d04e20b313902c44e60b013a02bc4ea0ae13b02b44ee0ac13c02ac4f20aa13d02a44f60a813e029c4fa0a613f02944fe0a414002885020a1141028050609f142027850a09d143027050e09a1440264512098145025c516096146025451a094147026091e09314802549220964, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row296 : ∃ ps, coverPoints 296 ps ⟨1,1⟩ = true := by
  exact ⟨decode 296 73 0xb813782dc4e00b613882d44e40b313982c84e80b113a82c04ec0af13b82b84f00ad13c82b04f40ab13d82a84f80a913e82a04fc0a713f82985000a5140828c5040a214182845080a0142827c50c09e143827451009b14482685140991458260518097146825851c095147826492009414882589240974, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row298 : ∃ ps, coverPoints 298 ps ⟨1,1⟩ = true := by
  exact ⟨decode 298 74 0xde0b913802e04e20b713902d84e60b413a02cc4ea0b213b02c44ee0b013c02bc4f20ae13d02b44f60ac13e02ac4fa0aa13f02a44fe0a8140029c5020a614102905060a3142028850a0a1143028050e09f144027851209c145026c51609a146026451a098147025c51e0961480268922095149025c9260984, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row300 : ∃ ps, coverPoints 300 ps ⟨1,1⟩ = true := by
  exact ⟨decode 300 74 0xe00ba13882e44e40b813982dc4e80b513a82d04ec0b313b82c84f00b113c82c04f40af13d82b84f80ad13e82b04fc0ab13f82a85000a914082a05040a714182945080a4142828c50c0a214382845100a0144827c51409d145827051809b146826851c0991478260520097148826c92409614982609280994, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row302 : ∃ ps, coverPoints 302 ps ⟨1,1⟩ = true := by
  exact ⟨decode 302 75 0x2f04e20bb13902e84e60b913a02e04ea0b613b02d44ee0b413c02cc4f20b213d02c44f60b013e02bc4fa0ae13f02b44fe0ac14002ac5020aa14102a45060a8142029850a0a5143029050e0a314402885120a1145027c51609e146027451a09c147026c51e09a1480264522098149027092609714a026492a09a4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row304 : ∃ ps, coverPoints 304 ps ⟨1,1⟩ = true := by
  exact ⟨decode 304 75 0x2f44e40bc13982ec4e80ba13a82e04ec0b713b82d84f00b513c82d04f40b313d82c84f80b113e82c04fc0af13f82b85000ad14082b05040ab14182a85080a9142829c50c0a614382945100a4144828c5140a2145828051809f146827851c09d14782705200a52488268524099149827492809814a826892c09b4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row306 : ∃ ps, coverPoints 306 ps ⟨1,1⟩ = true := by
  exact ⟨decode 306 76 0x3902f84e60bd13a02f04ea0bb13b02e44ee0b813c02dc4f20b613d02d44f60b413e02cc4fa0b213f02c44fe0b014002bc5020ae14102b45060ac14202ac50a0aa14302a050e0a714402985120a514502905160a3146028451a0a0147027c51e09e14802745220a6249026c52609a14a027892a09914b026c92e09c4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row308 : ∃ ps, coverPoints 308 ps ⟨1,1⟩ = true := by
  exact ⟨decode 308 77 0x7305f89d017c27505e89d817827705d09e017227905c09e816e27b05b09f016a27d05a09f816627f0590a001622810580a0815e2830570a1015a2850560a181542870548a201502890538a2814c28b0528a3014828d0510a3814228f0500a4013e29104f0a4814e4930569a7052809b14a827c92c09a14b827093009d4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row310 : ∃ ps, coverPoints 310 ps ⟨1,1⟩ = true := by
  exact ⟨decode 310 77 0xc113a03004ea0bf13b02f84ee0bd13c02ec4f20ba13d02e44f60b813e02dc4fa0b613f02d44fe0b414002cc5020b214102c45060b014202bc50a0ae14302b450e0ab14402a85120a914502a05160a7146029851a0a5147028c51e0a214802845220a0149027c5260a824a029492a09c14b028092e09b14c027493209e4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row312 : ∃ ps, coverPoints 312 ps ⟨1,1⟩ = true := by
  exact ⟨decode 312 77 0xc213a83044ec0c013b82fc4f00bd13c82f04f40bb13d82e84f80b913e82e04fc0b713f82d85000b514082d05040b314182c85080b114282c050c0af14382b85100ac14482ac5140aa14582a45180a8146829c51c0a614782905200a314882885240a114982805280a924a829892c09d14b828493009c14c827893409f4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row314 : ∃ ps, coverPoints 314 ps ⟨1,1⟩ = true := by
  exact ⟨decode 314 78 0xea0c313b03084ee0c113c03004f20be13d02f44f60bc13e02ec4fa0ba13f02e44fe0b814002dc5020b614102d45060b414202cc50a0b214302c450e0b014402bc5120ad14502b05160ab14602a851a0a914702a051e0a714802945220a4149028c5260a214a028452a0aa24b029c92e09e14c028893209d14d027c9360a04, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row316 : ∃ ps, coverPoints 316 ps ⟨1,1⟩ = true := by
  exact ⟨decode 316 78 0xec0c413b830c4f00c213c83044f40bf13d82f84f80bd13e82f04fc0bb13f82e85000b914082e05040b714182d85080b514282d050c0b314382c85100b114482c05140ae14582b45180ac14682ac51c0aa14782a45200a814882985240a514982905280a314a82b892c0ab24b82a093009f14c828c93409e14d82809380a14, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row318 : ∃ ps, coverPoints 318 ps ⟨1,1⟩ = true := by
  exact ⟨decode 318 79 0x3184ee0c513c03104f20c313d03084f60c013e02fc4fa0be13f02f44fe0bc14002ec5020ba14102e45060b814202dc50a0b614302d450e0b414402cc5120b214502c45160af14602b851a0ad14702b051e0ab14802a85220a9149029c5260a614a029452a0a414b02bc92e0ac24c02a49320a014d029093609f14e028493a0a24, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row320 : ∃ ps, coverPoints 320 ps ⟨1,1⟩ = true := by
  exact ⟨decode 320 79 0x31c4f00c613c83144f40c413d830c4f80c113e83004fc0bf13f82f85000bd14082f05040bb14182e85080b914282e050c0b714382d85100b514482d05140b314582c85180b014682bc51c0ae14782b45200ac14882ac5240aa14982a05280a714a829852c0a514b82c09300b734c82a89340a114d82949380a014e828893c0a34, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row322 : ∃ ps, coverPoints 322 ps ⟨1,1⟩ = true := by
  exact ⟨decode 322 80 0x3c03204f20c713d03184f60c513e030c4fa0c213f03044fe0c014002fc5020be14102f45060bc14202ec50a0ba14302e450e0b814402dc5120b614502d45160b414602c851a0b114702c051e0af14802b85220ad14902b05260aa14a02a452a0a814b029c52e0a614c02c49320ad24d02ac9360a214e029893a0a114f028c93e0a44, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row324 : ∃ ps, coverPoints 324 ps ⟨1,1⟩ = true := by
  exact ⟨decode 324 80 0x3c83244f40c813d831c4f80c613e83104fc0c313f83085000c114083005040bf14182f85080bd14282f050c0bb14382e85100b914482e05140b714582d85180b514682cc51c0b214782c45200b014882bc5240ae14982b45280ab14a82a852c0a914b82a05300a714c82c49340ae24d82b09380a314e829c93c0a214f82909400a54, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row326 : ∃ ps, coverPoints 326 ps ⟨1,1⟩ = true := by
  exact ⟨decode 326 81 0xcb13d03284f60c913e03204fa0c713f03144fe0c4140030c5020c214103045060c014202fc50a0be14302f450e0bc14402ec5120ba14502e45160b814602dc51a0b614702d051e0b314802c85220b114902c05260af14a02b852a0ac14b02ac52e0aa14c02a45320a814d02c89360af24e02b493a0a414f02a093e0a315002949420a64, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row328 : ∃ ps, coverPoints 328 ps ⟨1,1⟩ = true := by
  exact ⟨decode 328 81 0xcc13d832c4f80ca13e83244fc0c813f83185000c514083105040c314183085080c1142830050c0bf14382f85100bd14482f05140bb14582e85180b914682e051c0b714782d45200b414882cc5240b214982c45280b014a82bc52c0ad14b82b05300ab14c82a85340a914d82cc9380b024e82b893c0a514f82a49400a415082989440a74, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row330 : ∃ ps, coverPoints 330 ps ⟨1,1⟩ = true := by
  exact ⟨decode 330 82 0xf60cd13e03304fa0cb13f03284fe0c8140031c5020c614103145060c4142030c50a0c2143030450e0c014402fc5120be14502f45160bc14602ec51a0ba14702e451e0b814802d85220b514902d05260b314a02c852a0b114b02c052e0ae14c02b45320ac14d02ac5360aa14e02d093a0b124f02bc93e0a615002a89420a5151029c9460a84, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row332 : ∃ ps, coverPoints 332 ps ⟨1,1⟩ = true := by
  exact ⟨decode 332 82 0xf80ce13e83344fc0cc13f832c5000c914083205040c714183185080c5142831050c0c314383085100c114483005140bf14582f85180bd14682f051c0bb14782e85200b914882dc5240b614982d45280b414a82cc52c0b214b82c45300af14c82b85340ad14d82b05380ab14e82d493c0b224f82c09400a715082ac9440a615182a09480a94, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row334 : ∃ ps, coverPoints 334 ps ⟨1,1⟩ = true := by
  exact ⟨decode 334 83 0x3404fa0cf13f03384fe0cd14003305020ca14103245060c8142031c50a0c6143031450e0c4144030c5120c214503045160c014602fc51a0be14702f451e0bc14802ec5220ba14902e05260b714a02d852a0b514b02d052e0b314c02c85320b014d02bc5360ae14e02b453a0ba24f02d893e0b325002c49420a815102b09460a715202a494a0aa4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row336 : ∃ ps, coverPoints 336 ps ⟨1,1⟩ = true := by
  exact ⟨decode 336 83 0x3444fc0d013f833c5000ce14083345040cb14183285080c9142832050c0c714383185100c514483105140c314583085180c1146830051c0bf14782f85200bd14882f05240bb14982e45280b814a82dc52c0b614b82d45300b414c82cc5340b114d82c05380af14e82b853c0bb24f82dc9400b425082c89440a915182b49480a815282a894c0ab4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row338 : ∃ ps, coverPoints 338 ps ⟨1,1⟩ = true := by
  exact ⟨decode 338 84 0x3f03484fe0d114003405020cf14103345060cc142032c50a0ca143032450e0c8144031c5120c614503145160c4146030c51a0c2147030451e0c014802fc5220be14902f45260bb14a02e852a0b914b02e052e0b714c02d85320b514d02d05360b214e02c453a0b014f02bc53e0bb25002b05420b525102cc9460aa15202b894a0a915302ac94e0ac4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row340 : ∃ ps, coverPoints 340 ps ⟨1,1⟩ = true := by
  exact ⟨decode 340 84 0x3f834c5000d214083445040d014183385080cd142833050c0cb14383285100c914483205140c714583185180c5146831051c0c314783085200c114883005240bf14982f85280bc14a82ec52c0ba14b82e45300b814c82dc5340b614d82d45380b314e82c853c0b114f82c05400bc25082b45440b625182d09480ab15282bc94c0aa15382b09500ad4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row342 : ∃ ps, coverPoints 342 ps ⟨1,1⟩ = true := by
  exact ⟨decode 342 85 0xd514003505020d314103485060d1142033c50a0ce143033450e0cc144032c5120ca14503245160c8146031c51a0c6147031451e0c4148030c5220c214903045260c014a02fc52a0bd14b02f052e0bb14c02e85320b914d02e05360b714e02d853a0b414f02cc53e0b215002c45420bd25102b85460b725202f4d4a0ac15302c094e0ab15402b49520ae4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row344 : ∃ ps, coverPoints 344 ps ⟨1,1⟩ = true := by
  exact ⟨decode 344 86 0x1ac28106a8a081a82830698a101a42850680a1819e2870670a2019a2890660a2819628b0650a3019228d0640a3818e28f0630a4018a2910620a481862930610a501822950600a5817c29705e8a6017829905d8a6817429b05c8a7017029d05b0a7816a29f05a0a801662a10590a8817c4a30578a9015c2c135282f8d4c0ad15382c49500ac15482b89540af4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row346 : ∃ ps, coverPoints 346 ps ⟨1,1⟩ = true := by
  exact ⟨decode 346 86 0x1020d714103585060d5142035050a0d2143034450e0d0144033c5120ce14503345160cc146032c51a0ca147032451e0c8148031c5220c614903145260c414a030c52a0c214b030452e0bf14c02f85320bd14d02f05360bb14e02e853a0b914f02dc53e0b615002d45420b415102cc5460b115202c054a0af15302f8d4e0ae15402c89520ad15502bc9560b04, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row348 : ∃ ps, coverPoints 348 ps ⟨1,1⟩ = true := by
  exact ⟨decode 348 86 0x1040d8141835c5080d6142835450c0d314383485100d114483405140cf14583385180cd146833051c0cb14783285200c914883205240c714983185280c514a831052c0c314b83085300c014c82fc5340be14d82f45380bc14e82ec53c0ba14f82e05400b715082d85440b515182d05480b215282c454c0b015382fcd500af15482cc9540ae15582c09580b14, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row350 : ∃ ps, coverPoints 350 ps ⟨1,1⟩ = true := by
  exact ⟨decode 350 87 0x3685060d9142036050a0d7143035850e0d4144034c5120d214503445160d0146033c51a0ce147033451e0cc148032c5220ca14903245260c814a031c52a0c614b031452e0c414c030c5320c114d03005360bf14e02f853a0bd14f02f053e0bb15002e45420b815102dc5460b615202d454a0b315302c854e0b11540300d520b015502d09560af15602c495a0b24, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row352 : ∃ ps, coverPoints 352 ps ⟨1,1⟩ = true := by
  exact ⟨decode 352 87 0x36c5080da142836450c0d8143835c5100d514483505140d314583485180d1146834051c0cf14783385200cd14883305240cb14983285280c914a832052c0c714b83185300c514c830c5340c214d83045380c014e82fc53c0be14f82f45400bc15082e85440b915182e05480b715282d854c0b415382cc5500b215482e49540b115582d49580b015682c895c0b34, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row354 : ∃ ps, coverPoints 354 ps ⟨1,1⟩ = true := by
  exact ⟨decode 354 88 0x42037050a0db143036850e0d914403605120d614503545160d4146034c51a0d2147034451e0d0148033c5220ce14903345260cc14a032c52a0ca14b032452e0c814c031c5320c614d03105360c314e030853a0c114f030053e0bf15002f85420bd15102ec5460ba15202e454a0b815302dc54e0b515402d05520b315502e89560b215602d895a0b115702cc95e0b44, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row356 : ∃ ps, coverPoints 356 ps ⟨1,1⟩ = true := by
  exact ⟨decode 356 89 0x8506e8a181b828706d8a201b428906c0a281ae28b06b0a301aa28d06a0a381a628f0690a401a22910680a4819e2930670a5019a2950660a581962970650a601922990640a6818e29b0628a7018829d0618a7818429f0608a801802a105f8a8817c2a305e0a901762a505d0a981722a706412a016c2a905a8aa81682ab05d92b01662ad0590b0115c0b215782d09600b54, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row358 : ∃ ps, coverPoints 358 ps ⟨1,1⟩ = true := by
  exact ⟨decode 358 90 0x1be28606f0a1c1ba28806e0a241b628a06c8a2c1b028c06b8a341ac28e06a8a3c1a82900698a441a42920688a4c1a02940678a5419c2960668a5c1982980658a6419429a0648a6c19029c0630a7418a29e0620a7c1862a00610a841822a20600a8c17e2a405e8a941782a605d8a9c1742a806412a416e2aa05b0aac16a2ac05e12b41682ae0598b0515e0b315802d49620b64, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row360 : ∃ ps, coverPoints 360 ps ⟨1,1⟩ = true := by
  exact ⟨decode 360 90 0x1c028706f8a201bc28906e8a281b828b06d0a301b228d06c0a381ae28f06b0a401aa29106a0a481a62930690a501a22950680a5819e2970670a6019a2990660a6819629b0650a7019229d0638a7818c29f0628a801882a10618a881842a30608a901802a505f0a9817a2a705e0aa01762a906492a81702ab05b8ab016c2ad05e92b816a2af05a0b091600b415882d89640b74, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row362 : ∃ ps, coverPoints 362 ps ⟨1,1⟩ = true := by
  exact ⟨decode 362 92 0x4383845100e0144837c5140de14583745180db146836851c0d914783605200d714883585240d514983505280d314a834852c0d114b83405300cf14c83385340cd14d83305380cb14e832853c0c814f831c5400c615083145440c4151830c5480c2152830454c0bf15382f85500bd15482f05540ca25582e45580b815682dc55c0be257830cd6c2b005a8b0d1620b515902dc9660b84, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row364 : ∃ ps, coverPoints 364 ps ⟨1,1⟩ = true := by
  exact ⟨decode 364 92 0x4403885120e114503805160df146037451a0dc147036c51e0da14803645220d8149035c5260d614a035452a0d414b034c52e0d214c03445320d014d033c5360ce14e033453a0cc14f032c53e0c915003205420c715103185460c5152031054a0c3153030454e0c015402fc5520be15502f45560bb15602e855a0b915702e055e0bf2580310d6e2b105b0b359640b615982e09680b94, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row366 : ∃ ps, coverPoints 366 ps ⟨1,1⟩ = true := by
  exact ⟨decode 366 94 0x1c82890718a281c428b0708a301c028d06f0a381ba28f06e0a401b629106d0a481b229306c0a501ae29506b0a581aa29706a0a601a62990690a681a229b0680a7019e29d0670a7819a29f0658a801942a10648a881902a30638a9018c2a50628a981882a70610aa01822a90600aa817e2ab05f0ab01782ad05d8ab81742af05c8ac01804b10629ae05640b71601acc18cab715a02e496a0ba4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row368 : ∃ ps, coverPoints 368 ps ⟨1,1⟩ = true := by
  exact ⟨decode 368 94 0x1ca28a0720a2c1c628c0710a341c228e06f8a3c1bc29006e8a441b829206d8a4c1b429406c8a541b029606b8a5c1ac29806a8a641a829a0698a6c1a429c0688a741a029e0678a7c19c2a00660a841962a20650a8c1922a40640a9418e2a60630a9c18a2a80618aa41842aa0608aac1802ac05f8ab417a2ae05e0abc1762b005d0ac41824b20631ae45660b81609ad018eab815a82e896c0bb4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row370 : ∃ ps, coverPoints 370 ps ⟨1,1⟩ = true := by
  exact ⟨decode 370 95 0x2281cc28b0728a301c828d0718a381c428f0700a401be29106f0a481ba29306e0a501b629506d0a581b229706c0a601ae29906b0a681aa29b06a0a701a629d0690a781a229f0680a8019e2a10668a881982a30658a901942a50648a981902a70638aa018c2a90620aa81862ab0610ab01822ad0600ab817c2af05e8ac01782b105d8ac81844b30639ae85680b91611ad41888b915b02ec96e0bc4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row372 : ∃ ps, coverPoints 372 ps ⟨1,1⟩ = true := by
  exact ⟨decode 372 95 0x22c1ce28c0730a341ca28e0720a3c1c42900708a441c029206f8a4c1bc29406e8a541b829606d8a5c1b429806c8a641b029a06b8a6c1ac29c06a8a741a829e0698a7c1a42a00688a841a02a20670a8c19a2a40660a941962a60650a9c1922a80640aa418e2aa0628aac1882ac0618ab41842ae0608abc17e2b005f0ac417a2b205e0acc1864b40641aec56a0ba1619ad818a8ba15b82f09700bd4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row374 : ∃ ps, coverPoints 374 ps ⟨1,1⟩ = true := by
  exact ⟨decode 374 96 0x748a301d028d0738a381cc28f0728a401c62910710a481c22930700a501be29506f0a581ba29706e0a601b629906d0a681b229b06c0a701ae29d06b0a781aa29f06a0a801a62a10690a881a22a30678a9019c2a50668a981982a70658aa01942a90648aa81902ab0630ab018a2ad0620ab81862af0610ac01802b105f8ac817c2b305e8ad01884b5067a2f056c0bb1621adc18c8bb15c02f49720be4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row376 : ∃ ps, coverPoints 376 ps ⟨1,1⟩ = true := by
  exact ⟨decode 376 95 0x3a851a0e914703a051e0e714803985220e4149038c5260e214a038452a0e014b037c52e0de14c03745320dc14d036c5360da14e036453a0d814f035c53e0d615003545420d4151034c5460d2152034054a0cf153033854e0cd15403305520cb15503285560c9156031c55a0c6157031455e0c4158030c5620c115903005660bf15a02f856a0c525b030c96e0bc1629ae018e8bc15c82f89740bf4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row378 : ∃ ps, coverPoints 378 ps ⟨1,1⟩ = true := by
  exact ⟨decode 378 96 0x4683ac51c0ea14783a45200e8148839c5240e514983905280e314a838852c0e114b83805300df14c83785340dd14d83705380db14e836853c0d914f83605400d715083585440d515183505480d3152834454c0d0153833c5500ce15483345540cc155832c5580ca156832055c0c715783185600c515883105640c215983045680c015a82fc56c0c625b83109700bd1631ae41908bd15d02fc9760c04, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row380 : ∃ ps, coverPoints 380 ps ⟨1,1⟩ = true := by
  exact ⟨decode 380 96 0x4703b051e0eb14803a85220e9149039c5260e614a039452a0e414b038c52e0e214c03845320e014d037c5360de14e037453a0dc14f036c53e0da15003645420d8151035c5460d6152035454a0d3153034854e0d115403405520cf15503385560cd156033055a0cb157032455e0c8158031c5620c6159035c9660c315a030856a0c115b030056e0c725c03149720be1639ae81928be15d83009780c14, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row382 : ∃ ps, coverPoints 382 ps ⟨1,1⟩ = true := by
  exact ⟨decode 382 97 0xee14783b45200ec14883ac5240ea14983a05280e714a839852c0e514b83905300e314c83885340e114d83805380df14e837853c0dd14f83705400db15083685440d915183605480d7152835854c0d4153834c5500d215483445540d0155833c5580ce156833455c0cc15783285600c915883205640c7159835c9680c415a830c56c0c215b83045700c825c83189740bf1641aec1948bf15e030497a0c24, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row384 : ∃ ps, coverPoints 384 ps ⟨1,1⟩ = true := by
  exact ⟨decode 384 97 0xef14803b85220ed14903b05260eb14a03a452a0e814b039c52e0e614c03945320e414d038c5360e214e038453a0e014f037c53e0de15003745420dc151036c5460da152036454a0d8153035c54e0d515403505520d315503485560d1156034055a0cf157033855e0cc158032c5620ca15903245660c815a031856a0c515b031056e0c315c03085720c925d031c9760c01649af01968c015e830897c0c34, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row386 : ∃ ps, coverPoints 386 ps ⟨1,1⟩ = true := by
  exact ⟨decode 386 98 0x1200f014883bc5240ee14983b45280ec14a83a852c0e914b83a05300e714c83985340e514d83905380e314e838853c0e114f83805400df15083785440dd15183705480db152836854c0d915383605500d615483545540d4155834c5580d2156834455c0d0157833c5600cd15883305640cb15983285680c915a831c56c0c615b83145700c415c830c5740ca25d83209780c11651af41988c115f030c97e0c44, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row388 : ∃ ps, coverPoints 388 ps ⟨1,1⟩ = true := by
  exact ⟨decode 388 98 0x1220f114903c05260ef14a03b852a0ed14b03ac52e0ea14c03a45320e814d039c5360e614e039453a0e414f038c53e0e215003845420e0151037c5460de152037454a0dc153036c54e0da15403645520d715503585560d5156035055a0d3157034855e0d115803405620ce15903345660cc15a032c56a0ca15b032056e0c715c03185720c515d03105760cb25e032497a0c21659af81a8cc215f83109800c54, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row390 : ∃ ps, coverPoints 390 ps ⟨1,1⟩ = true := by
  exact ⟨decode 390 99 0x3cc5240f214983c45280f014a83bc52c0ed14b83b05300eb14c83a85340e914d83a05380e714e839853c0e514f83905400e315083885440e115183805480df152837854c0dd15383705500db15483685540d8155835c5580d6156835455c0d4157834c5600d215883445640cf15983385680cd15a833056c0cb15b83245700c815c831c5740c615d83145780cc25e832897c0c31661afc1946c316003149820c64, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row392 : ∃ ps, coverPoints 392 ps ⟨1,1⟩ = true := by
  exact ⟨decode 392 99 0x3d05260f314a03c852a0f114b03c052e0ee14c03b45320ec14d03ac5360ea14e03a453a0e814f039c53e0e615003945420e4151038c5460e2152038454a0e0153037c54e0de15403745520dc155036c5560d9156036055a0d7157035855e0d515803505620d315903485660d015a033c56a0ce15b033456e0cc15c03285720c915d03205760c715e031857a0cd25f032c97e0c41669b001966c416083189840c74, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row394 : ∃ ps, coverPoints 394 ps ⟨1,1⟩ = true := by
  exact ⟨decode 394 100 0x4983d45280f414a83cc52c0f214b83c45300ef14c83b85340ed14d83b05380eb14e83a853c0e914f83a05400e715083985440e515183905480e3152838854c0e115383805500df15483785540dd15583705580da156836455c0d8157835c5600d615883545640d4159834c5680d115a834056c0cf15b83385700cd15c832c5740ca15d83245780c815e831c57c0ce25f83309800c51671b041986c5161031c9860c84, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row396 : ∃ ps, coverPoints 396 ps ⟨1,1⟩ = true := by
  exact ⟨decode 396 100 0x4a03d852a0f514b03d052e0f314c03c85320f014d03bc5360ee14e03b453a0ec14f03ac53e0ea15003a45420e8151039c5460e6152039454a0e4153038c54e0e215403845520e0155037c5560de156037055a0db157036855e0d915803605620d715903585660d515a035056a0d215b034456e0d015c033c5720ce15d03305760cb15e032857a0c915f032057e0cf26003349820c61679b0819a6c616183209880c94, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row398 : ∃ ps, coverPoints 398 ps ⟨1,1⟩ = true := by
  exact ⟨decode 398 102 0x1f029507b8a581ec29707a8a601e82990790a681e229b0780a701de29d0770a781da29f0760a801d62a10750a881d22a30740a901ce2a50730a981ca2a70720aa01c62a90710aa81c22ab0700ab01be2ad06e8ab81b82af06d8ac01b42b106c8ac81b02b306b8ad01ac2b506a8ad81a62b70690ae01a22b90680ae819e2bb0668af01982bd0658af81942bf0648b001902df46083389840c71681b0c19c6c7162032498a0ca4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row400 : ∃ ps, coverPoints 400 ps ⟨1,1⟩ = true := by
  exact ⟨decode 400 102 0x1f229607c0a5c1ee29807b0a641ea29a0798a6c1e429c0788a741e029e0778a7c1dc2a00768a841d82a20758a8c1d42a40748a941d02a60738a9c1cc2a80728aa41c82aa0718aac1c42ac0708ab41c02ae06f0abc1ba2b006e0ac41b62b206d0acc1b22b406c0ad41ae2b606b0adc1a82b80698ae41a42ba0688aec1a02bc0670af419a2be0660afc1962c00650b041922d8361033c9860c81689b1019e6c8162832898c0cb4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row402 : ∃ ps, coverPoints 402 ps ⟨1,1⟩ = true := by
  exact ⟨decode 402 103 0x2581f429707c8a601f029907b8a681ec29b07a0a701e629d0790a781e229f0780a801de2a10770a881da2a30760a901d62a50750a981d22a70740aa01ce2a90730aa81ca2ab0720ab01c62ad0710ab81c22af06f8ac01bc2b106e8ac81b82b306d8ad01b42b506c8ad81b02b706b8ae01aa2b906a0ae81a62bb0690af01a22bd0678af819c2bf0668b001982c10658b081942d936183409880c91691b141a06c9163032c98e0cc4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row404 : ∃ ps, coverPoints 404 ps ⟨1,1⟩ = true := by
  exact ⟨decode 404 103 0x25c1f629807d0a641f229a07c0a6c1ee29c07a8a741e829e0798a7c1e42a00788a841e02a20778a8c1dc2a40768a941d82a60758a9c1d42a80748aa41d02aa0738aac1cc2ac0728ab41c82ae0718abc1c42b00700ac41be2b206f0acc1ba2b406e0ad41b62b606d0adc1b22b806c0ae41ac2ba06a8aec1a82bc0698af41a42be0680afc19e2c00670b0419a2c20660b0c1962da362034498a0ca1699b181a26ca16383309900cd4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row406 : ∃ ps, coverPoints 406 ps ⟨1,1⟩ = true := by
  exact ⟨decode 406 104 0x7e8a601f829907d8a681f429b07c8a701ee29d07b0a781ea29f07a0a801e62a10790a881e22a30780a901de2a50770a981da2a70760aa01d62a90750aa81d22ab0740ab01ce2ad0730ab81ca2af0720ac01c62b10708ac81c02b306f8ad01bc2b506e8ad81b82b706d8ae01b42b906c0ae81ae2bb06b0af01aa2bd06a0af81cc4bf0688b001a02c10678b0819c2c30668b101982db362834898c0cb16a1b1c1a46cb16403349920ce4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row408 : ∃ ps, coverPoints 408 ps ⟨1,1⟩ = true := by
  exact ⟨decode 408 104 0x7f0a641fa29a07e0a6c1f629c07d0a741f029e07b8a7c1ec2a007a8a841e82a20798a8c1e42a40788a941e02a60778a9c1dc2a80768aa41d82aa0758aac1d42ac0748ab41d02ae0738abc1cc2b00728ac41c82b20710acc1c22b40700ad41be2b606f0adc1ba2b806e0ae41b62ba06c8aec1b02bc06b8af41ac2be06a8afc1a62c00690b041a22c20680b0c19e2c40670b1419a2dc363034c98e0cc16a9b201a66cc16483389940cf4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row410 : ∃ ps, coverPoints 410 ps ⟨1,1⟩ = true := by
  exact ⟨decode 410 104 0x4c83fc5340fe14d83f45380fc14e83ec53c0f914f83e05400f715083d85440f515183d05480f315283c854c0f115383c05500ef15483b85540ed15583b05580eb15683a855c0e915783a05600e715883985640e4159838c5680e215a838456c0e015b837c5700de15c83745740dc15d83685780d915e836057c0d715f83585800d4160834c5840d216183445880d0162833c58c0ce16383509900cd171b3241a86cd165033c9960d04, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row412 : ∃ ps, coverPoints 412 ps ⟨1,1⟩ = true := by
  exact ⟨decode 412 104 0x4d04005360ff14e03f853a0fd14f03f053e0fa15003e45420f815103dc5460f615203d454a0f415303cc54e0f215403c45520f015503bc5560ee15603b455a0ec15703ac55e0ea15803a45620e8159039c5660e515a039056a0e315b038856e0e115c03805720df15d03785760dd15e036c57a0da15f036457e0d8160035c5820d516103505860d3162034858a0d1163034058e0cf16403549920ce16da3281aa6ce16583409980d14, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row414 : ∃ ps, coverPoints 414 ps ⟨1,1⟩ = true := by
  exact ⟨decode 414 105 0x10214d840453810014e83fc53c0fe14f83f05400fb15083e85440f915183e05480f715283d854c0f515383d05500f315483c85540f115583c05580ef15683b855c0ed15783b05600eb15883a85640e915983a05680e615a839456c0e415b838c5700e215c83845740e015d837c5780de15e837057c0db15f83685800d916083605840d616183545880d4162834c58c0d216383445900d016483589940cf16e232c1ac6cf166034499a0d24, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row416 : ∃ ps, coverPoints 416 ps ⟨1,1⟩ = true := by
  exact ⟨decode 416 105 0x10314e040853a10114f040053e0ff15003f45420fc15103ec5460fa15203e454a0f815303dc54e0f615403d45520f415503cc5560f215603c455a0f015703bc55e0ee15803b45620ec15903ac5660ea15a03a456a0e715b039856e0e515c03905720e315d03885760e115e038057a0df15f037457e0dc160036c5820da16103645860d7162035858a0d5163035058e0d316403485920d1165035c9960d016ea3301ae6d0166834899c0d34, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row418 : ∃ ps, coverPoints 418 ps ⟨1,1⟩ = true := by
  exact ⟨decode 418 106 0x13810414e840c53c10214f840454010015083f85440fd15183f05480fb15283e854c0f915383e05500f715483d85540f515583d05580f315683c855c0f115783c05600ef15883b85640ed15983b05680eb15a83a856c0e815b839c5700e615c83945740e415d838c5780e215e838457c0e015f83785800dd16083705840db16183685880d8162835c58c0d616383545900d4164834c5940d216583609980d116f23341b06d1167034c99e0d44, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row420 : ∃ ps, coverPoints 420 ps ⟨1,1⟩ = true := by
  exact ⟨decode 420 107 0x27420a29e0820a7c2062a00810a842022a207f8a8c1fc2a407e8a941f82a607d8a9c1f42a807c8aa41f02aa07b8aac1ec2ac07a8ab41e82ae0798abc1e42b00788ac41e02b20778acc1dc2b40768ad41d82b60758adc1d22b80740ae41ce2ba0730aec1ca2bc0720af41c62be0710afc1c22c006f8b041bc2c206e8b0c1b82c406d8b141b22c606c0b1c1ae2c806b0b241aa2ca06a0b2c1a62cc06c93341a42df4670364da42cf072cb509a00d54, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row422 : ∃ ps, coverPoints 422 ps ⟨1,1⟩ = true := by
  exact ⟨decode 422 108 0x838a7820c29f0828a802082a10818a882042a30800a901fe2a507f0a981fa2a707e0aa01f62a907d0aa81f22ab07c0ab01ee2ad07b0ab81ea2af07a0ac01e62b10790ac81e22b30780ad01de2b50770ad81da2b70760ae01d42b90748ae81d02bb0738af01cc2bd0728af81c82bf0718b001c42c10700b081be2c306f0b101ba2c506e0b181b42c706c8b201b02c906b8b281ac2cb06a8b301a82cd06d13381a62e04678368da62d0070bb549a20d64, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row424 : ∃ ps, coverPoints 424 ps ⟨1,1⟩ = true := by
  exact ⟨decode 424 108 0x840a7c20e2a00830a8420a2a20820a8c2042a40808a942002a607f8a9c1fc2a807e8aa41f82aa07d8aac1f42ac07c8ab41f02ae07b8abc1ec2b007a8ac41e82b20798acc1e42b40788ad41e02b60778adc1dc2b80760ae41d62ba0750aec1d22bc0740af41ce2be0730afc1ca2c00720b041c62c20708b0c1c02c406f8b141bc2c606e8b1c1b62c806d0b241b22ca06c0b2c1ae2cc06b0b341aa2ce06d933c1a82e1468036cda82d106eab589a40d74, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row426 : ∃ ps, coverPoints 426 ps ⟨1,1⟩ = true := by
  exact ⟨decode 426 109 0x9f0848a802102a10838a8820c2a30828a902062a50810a982022a70800aa01fe2a907f0aa81fa2ab07e0ab01f62ad07d0ab81f22af07c0ac01ee2b107b0ac81ea2b307a0ad01e62b50790ad81e22b70780ae01de2b90768ae81d82bb0758af01d42bd0748af81d02bf0738b001cc2c10728b081c62c30710b101c22c50700b181be2c706f0b201b82c906d8b281b42cb06c8b301b02cd06b8b381ac2cf06e13401aa2e65688370daa2d206f2b5c9a60d84, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row428 : ∃ ps, coverPoints 428 ps ⟨1,1⟩ = true := by
  exact ⟨decode 428 109 0xa00850a842122a20840a8c20e2a40830a942082a60818a9c2042a80808aa42002aa07f8aac1fc2ac07e8ab41f82ae07d8abc1f42b007c8ac41f02b207b8acc1ec2b407a8ad41e82b60798adc1e42b80788ae41e02ba0770aec1da2bc0760af41d62be0750afc1d22c00740b041ce2c20730b0c1c82c40718b141c42c60708b1c1c02c806f8b241ba2ca06e0b2c1b62cc06d0b341b22ce06c0b3c1ae2d006e93441ac2e75690374dac2d306fab609a80d94, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row430 : ∃ ps, coverPoints 430 ps ⟨1,1⟩ = true := by
  exact ⟨decode 430 110 0x2182a10858a882142a30848a902102a50838a9820a2a70820aa02062a90810aa82022ab0800ab01fe2ad07f0ab81fa2af07e0ac01f62b107d0ac81f22b307c0ad01ee2b507b0ad81ea2b707a0ae01e62b90790ae81e22bb0778af01dc2bd0768af81d82bf0758b001d42c10748b081d02c30738b101ca2c50720b181c62c70710b201c22c907b13281bc2cb06e8b301b82cd06d8b381b42cf06c8b401b02d106f13481ae2ec6698378dae2d40702b649aa0da4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row432 : ∃ ps, coverPoints 432 ps ⟨1,1⟩ = true := by
  exact ⟨decode 432 109 0x10d151043054610b152042854a109153041c54e1061540414552104155040c556102156040455a10015703fc55e0fe15803f45620fc15903ec5660fa15a03e456a0f815b03dc56e0f615c03d45720f415d03cc5760f215e03c057a0ef15f03b857e0ed16003b05820eb16103a85860e916203a058a0e6163039458e0e4164038c5920e216503805960df166037859a0dd167037059e0db16803685a20d9169037c9a60d816a037cdb02d5070ab689ac0db4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row434 : ∃ ps, coverPoints 434 ps ⟨1,1⟩ = true := by
  exact ⟨decode 434 110 0x14410e151843454810c152842c54c10a153842055010715484185541051558410558103156840855c10115784005600ff15883f85640fd15983f05680fb15a83e856c0f915b83e05700f715c83d85740f515d83d05780f315e83c457c0f015f83bc5800ee16083b45840ec16183ac5880ea16283a458c0e716383985900e516483905940e316583845980e0166837c59c0de16783745a00dc168836c5a40da16983809a80d916a8380db22d60712b6c9ae0dc4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row436 : ∃ ps, coverPoints 436 ps ⟨1,1⟩ = true := by
  exact ⟨decode 436 110 0x14610f152043854a10d153043054e10b1540424552108155041c556106156041455a104157040c55e102158040456210015903fc5660fe15a03f456a0fc15b03ec56e0fa15c03e45720f815d03dc5760f615e03d457a0f415f03c857e0f116003c05820ef16103b85860ed16203b058a0eb16303a858e0e8164039c5920e616503945960e4166038859a0e1167038059e0df16803785a20dd16903705a60db16a03849aa0da16b0384db42d7071ab709b00dd4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row438 : ∃ ps, coverPoints 438 ps ⟨1,1⟩ = true := by
  exact ⟨decode 438 111 0x444548110152843c54c10e153843455010c15484285541091558420558107156841855c1051578410560103158840856410115984005680ff15a83f856c0fd15b83f05700fb15c83e85740f915d83e05780f715e83d857c0f415f83cc5800f216083c45840f016183bc5880ee16283b458c0ec16383ac5900e916483a05940e716583985980e5166838c59c0e216783845a00e0168837c5a40de16983745a80dc16a83889ac0db16b8388db62d80722b749b20de4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row440 : ∃ ps, coverPoints 440 ps ⟨1,1⟩ = true := by
  exact ⟨decode 440 111 0x44854a111153044054e10f154043855210c155042c55610a156042455a108157041c55e1061580414562104159040c56610215a040456a10015b03fc56e0fe15c03f45720fc15d03ec5760fa15e03e457a0f815f03dc57e0f516003d05820f316103c85860f116203c058a0ef16303b858e0ed16403b05920ea16503a45960e8166039c59a0e6167039059e0e316803885a20e116903805a60df16a03785aa0dd16b038c9ae0dc16c038cdb82d9072ab789b40df4, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row442 : ∃ ps, coverPoints 442 ps ⟨1,1⟩ = true := by
  exact ⟨decode 442 112 0x52844c54c1121538444550110154843c55410d155843055810b156842855c10915784205601071588418564105159841056810315a840856c10115b84005700ff15c83f85740fd15d83f05780fb15e83e857c0f915f83e05800f616083d45840f416183cc5880f216283c458c0f016383bc5900ee16483b45940eb16583a85980e916683a059c0e716783945a00e4168838c5a40e216983845a80e016a837c5ac0de16b83909b00dd16c8390dba2da0732b7c9b60e04, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row444 : ∃ ps, coverPoints 444 ps ⟨1,1⟩ = true := by
  exact ⟨decode 444 113 0xa608a0a9c2262a80890aa42222aa0880aac21c2ac0868ab42182ae0858abc2142b00848ac42102b20838acc20c2b40828ad42082b60818adc2042b80808ae42002ba07f8aec1fc2bc07e8af41f82be07d8afc1f42c007c8b041ee2c207b0b0c1ea2c407a0b141e62c60790b1c1e22c80780b241de2ca0770b2c1d82cc0758b341d42ce0748b3c1d02d00730b441ca2d20720b4c1c62d40710b541c22d60700b5c1be2d807293641bc2da0729b785b60e757013701cf2e14, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row446 : ∃ ps, coverPoints 446 ps ⟨1,1⟩ = true := by
  exact ⟨decode 446 114 0x22c2a708a8aa02282a90898aa82242ab0888ab021e2ad0870ab821a2af0860ac02162b10850ac82122b30840ad020e2b50830ad820a2b70820ae02062b90810ae82022bb0800af01fe2bd07f0af81fa2bf07e0b001f62c107d0b081f02c307b8b101ec2c507a8b181e82c70798b201e42c90788b281e02cb0770b301da2cd0760b381d62cf0750b401d22d10738b481cc2d30728b501c82d50718b581c42d70708b601c02d907313681be2db0731b7c5b80e857093741d12e24, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row448 : ∃ ps, coverPoints 448 ps ⟨1,1⟩ = true := by
  exact ⟨decode 448 114 0x22e2a808b0aa422a2aa08a0aac2262ac0888ab42202ae0878abc21c2b00868ac42182b20858acc2142b40848ad42102b60838adc20c2b80828ae42082ba0818aec2042bc0808af42002be07f8afc1fc2c007e8b041f82c207d8b0c1f22c407c0b141ee2c607b0b1c1ea2c807a0b241e62ca0790b2c1e22cc0778b341dc2ce0768b3c1d82d00758b441d42d20740b4c1ce2d40730b541ca2d60720b5c1c62d80710b641c22da073936c1c02dc0739b805ba0e957113781d32e34, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row450 : ∃ ps, coverPoints 450 ps ⟨1,1⟩ = true := by
  exact ⟨decode 450 115 0x2a02302a908b8aa822c2ab08a8ab02282ad0890ab82222af0880ac021e2b10870ac821a2b30860ad02162b50850ad82122b70840ae020e2b90830ae820a2bb0820af02062bd0810af82022bf0800b001fe2c107f0b081fa2c307e0b101f42c507c8b181f02c707b8b201ec2c907a8b281e82cb0798b301e42cd0780b381de2cf0770b401da2d10760b481d62d30748b501d02d50738b581cc2d70728b601c82d90718b681c42db07413701c22dd0741b845bc0ea571937c1d52e44, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row452 : ∃ ps, coverPoints 452 ps ⟨1,1⟩ = true := by
  exact ⟨decode 452 115 0x2a42322aa08c0aac22e2ac08b0ab422a2ae0898abc2242b00888ac42202b20878acc21c2b40868ad42182b60858adc2142b80848ae42102ba0838aec20c2bc0828af42082be0818afc2042c00808b042002c207f8b0c1fc2c407e0b141f62c607d0b1c1f22c807c0b241ee2ca07b0b2c1ea2cc07a0b341e62ce0788b3c1e02d00778b441dc2d20768b4c1d82d40750b541d22d60740b5c1ce2d80730b641ca2da0720b6c1c62dc0779b741c42de0749b885be0eb57213801d94e54, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row454 : ∃ ps, coverPoints 454 ps ⟨1,1⟩ = true := by
  exact ⟨decode 454 117 0x11b1550468556119156046055a117157045855e114158044c562112159044456611015a043c56a10e15b043456e10c15c042c57210a15d042457610815e041c57a10615f041457e104160040c582102161040458610016203fc58a0fd16303f058e0fb16403e85920f916503e05960f716603d859a0f516703d059e0f216803c45a20f016903bc5a60ee16a03b45aa0eb16b03a85ae0e916c03a05b20e716d03985b60e516e03905ba0f036f038c5be0ea3718b801d8ae5270839d5dd6e64, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row456 : ∃ ps, coverPoints 456 ps ⟨1,1⟩ = true := by
  exact ⟨decode 456 115 0x47055611b156046855a119157046055e1171580454562114159044c56611215a044456a11015b043c56e10e15c043457210c15d042c57610a15e042457a10815f041c57e1061600414582104161040c586102162040458a10016303f858e0fd16403f05920fb16503e85960f916603e059a0f716703d859e0f516803cc5a20f216903c45a60f016a03bc5aa0ee16b03b05ae0eb16c03a85b20e916d03a05b60e716e03985ba0e516f03c4dbe0e417003acdc82e1076ab989c40e85, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row458 : ∃ ps, coverPoints 458 ps ⟨1,1⟩ = true := by
  exact ⟨decode 458 116 0x55847455811c156846c55c11a15784645601171588458564115159845056811315a844856c11115b844057010f15c843857410d15d843057810b15e842857c10915f842058010716084185841051618410588103162840858c10116383fc5900fe16483f45940fc16583ec5980fa16683e459c0f816783dc5a00f616883d05a40f316983c85a80f116a83c05ac0ee16b83b45b00ec16c83ac5b40ea16d83a45b80e816e839c5bc0e616f83c8dc00e517083b0dca2e207ac39c9c60e95, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row460 : ∃ ps, coverPoints 460 ps ⟨1,1⟩ = true := by
  exact ⟨decode 460 118 0x15811e156847455c11c157846c56011a1588460564117159845856811515a845056c11315b844857011115c844057410f15d843857810d15e843057c10b15f842858010916084205841071618418588105162841058c103163840859010016483fc5940fe16583f45980fc16683ec59c0fa16783e45a00f816883dc5a40f516983d05a80f316a83c85ac0f116b83bc5b00ee16c83b45b40ec16d83ac5b81053750b742006e916f03a05be0e717003ccdc20e617103b4dcc2e3078b3a09c80ea5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row462 : ∃ ps, coverPoints 462 ps ⟨1,1⟩ = true := by
  exact ⟨decode 462 117 0x120156847c55c11e157847456011c158846c564119159846056811715a845856c11515b845057011315c844857411115d844057810f15e843857c10d15f843058010b16084285841091618420588107162841858c1051638410590103164840459410016583fc5980fe16683f459c0fc16783ec5a00fa16883e45a40f816983d85a80f516a83d05ac0f316b83c85b00f016c83bc5b40ee16d83b45b80ec16e83e09bc0f526f83a45c00e817083d0dc40e717183b8dce2e407933a49ca0eb5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row464 : ∃ ps, coverPoints 464 ps ⟨1,1⟩ = true := by
  exact ⟨decode 464 117 0x121157048055e11f158047856211d159047056611a15a046456a11815b045c56e11615c045457211415d044c57611215e044457a11015f043c57e10e160043458210c161042c58610a162042458a108163041c58e10616404145921041650408596101166040059a0ff16703f859e0fd16803f05a20fb16903e85a60f916a03dc5aa0f616b03d45ae0f416c03cc5b20f116d03c05b60ef16e03b85ba0ed16f03e49be0f627003a85c20e917103d4dc60e817203bcdd02e5079b3a89cc0ec5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row466 : ∃ ps, coverPoints 466 ps ⟨1,1⟩ = true := by
  exact ⟨decode 466 118 0x15c1221578484560120158847c56411e159847056811b15a846856c11915b846057011715c845857411515d845057811315e844857c11115f844058010f160843858410d161843058810b162842858c10916384205901071648418594105165840c598102166840459c10016783fc5a00fe16883f45a40fc16983ec5a80f916a83e05ac0f716b83d85b00f516c83d05b40f216d83c45b80f016e83bc5bc0ee16f83e89c00f727083ac5c40ea17183d8dc80e917283c0dd22e607a33ac9ce0ed5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row468 : ∃ ps, coverPoints 468 ps ⟨1,1⟩ = true := by
  exact ⟨decode 468 118 0x15e1231580488562121159048056611f15a047456a11c15b046c56e11a15c046457211815d045c57611615e045457a11415f044c57e1121600444582110161043c58610e162043458a10c163042c58e10a1640424592108165041c596105166041059a103167040859e10116804005a20ff16903f85a60fd16a03f05aa0fa16b03e45ae0f816c03dc5b20f616d03d45b60f316e03c85ba0f116f03c05be0ef17003ec9c20f827103b05c60eb17203dcdca0ea17303c4dd42e707ab3b09d00ee5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row470 : ∃ ps, coverPoints 470 ps ⟨1,1⟩ = true := by
  exact ⟨decode 470 119 0x494560124158848c564122159848456812015a847856c11d15b847057011b15c846857411915d846057811715e845857c11515f84505801131608448584111161844058810f162843858c10d163843059010b16484285941091658420598106166841459c104167840c5a010216884045a410016983fc5a80fe16a83f45ac0fb16b83e85b00f916c83e05b40f716d83d85b80f416e83cc5bc0f216f83c45c00f017083f09c40f927183b45c80ec17283e0dcc0eb17383c8dd62e807b33b49d20ef5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row472 : ∃ ps, coverPoints 472 ps ⟨1,1⟩ = true := by
  exact ⟨decode 472 119 0x498562125159049056612315a048856a12115b047c56e11e15c047457211c15d046c57611a15e046457a11815f045c57e1161600454582114161044c586112162044458a110163043c58e10e164043459210c165042c59610a166042459a107167041859e10516804105a210316904085a610116a04005aa0ff16b03f85ae0fc16c03ec5b20fa16d03e45b60f816e03dc5ba0f516f03d05be0f317003c85c20f117103f49c60fa27203b85ca0ed17303e4dce0ec17403e95d82e907bb3b89d40f05, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row474 : ∃ ps, coverPoints 474 ps ⟨1,1⟩ = true := by
  exact ⟨decode 474 121 0xb10938ac824c2b30928ad02482b50918ad82422b70900ae023e2b908f0ae823a2bb08e0af02362bd08d0af82322bf08c0b0022e2c108b0b0822a2c308a0b102262c50890b182222c70880b2021e2c90870b2821a2cb0860b302162cd0850b382102cf0838b4020c2d10828b482082d30818b502042d50808b582002d707f8b601fa2d907e0b681f62db07d0b701f22dd07c0b781ec2df07a8b801e82e10798b881e42e307f13901f64e50778b981dc2e707d1ba01da2e907dabb45d40f137d3bbc9d60f15, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row476 : ∃ ps, coverPoints 476 ps ⟨1,1⟩ = true := by
  exact ⟨decode 476 121 0xb20940acc24e2b40930ad424a2b60920adc2442b80908ae42402ba08f8aec23c2bc08e8af42382be08d8afc2342c008c8b042302c208b8b0c22c2c408a8b142282c60898b1c2242c80888b242202ca0878b2c21c2cc0868b342182ce0858b3c2122d00840b4420e2d20830b4c20a2d40820b542062d60810b5c2022d80800b641fc2da07e8b6c1f82dc07d8b741f42de07c8b7c1ee2e007b0b841ea2e207a0b8c2044e407f93941f84e60780b9c1de2e807d9ba41dc2ea07e2bb85d60f237dbbc09d80f25, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row478 : ∃ ps, coverPoints 478 ps ⟨1,1⟩ = true := by
  exact ⟨decode 478 122 0x2542b30948ad02502b50938ad824c2b70928ae02462b90910ae82422bb0900af023e2bd08f0af823a2bf08e0b002362c108d0b082322c308c0b1022e2c508b0b1822a2c708a0b202262c90890b282222cb0880b3021e2cd0870b3821a2cf0860b402142d10848b482102d30838b5020c2d50828b582082d70818b602042d90808b681fe2db07f0b701fa2dd07e0b781f62df07d0b801f02e107b8b881ec2e307a8b902064e50861b981fa4e70788ba01e02e908123a81de2eb07eabbc5d80f337e3bc49da0f35, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row480 : ∃ ps, coverPoints 480 ps ⟨1,1⟩ = true := by
  exact ⟨decode 480 122 0x2562b40950ad42522b60940adc24e2b80930ae42482ba0918aec2442bc0908af42402be08f8afc23c2c008e8b042382c208d8b0c2342c408c8b142302c608b8b1c22c2c808a8b242282ca0898b2c2242cc0888b342202ce0878b3c21c2d00868b442162d20850b4c2122d40840b5420e2d60830b5c20a2d80820b642062da0810b6c2002dc07f8b741fc2de07e8b7c1f82e007d8b841f22e207c0b8c1ee2e407b0b942084e6080139c1fc4e80790ba41e22ea081a3ac1e02ec07f2bc05da0f437fc3c89dc0f45, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row482 : ∃ ps, coverPoints 482 ps ⟨1,1⟩ = true := by
  exact ⟨decode 482 123 0x2d02582b50958ad82542b70948ae02502b90930ae824a2bb0920af02462bd0910af82422bf0900b0023e2c108f0b0823a2c308e0b102362c508d0b182322c708c0b2022e2c908b0b2822a2cb08a0b302262cd0890b382222cf0880b4021e2d10868b482182d30858b502142d50848b582102d70838b6020c2d90828b682082db0818b702022dd0800b781fe2df07f0b801fa2e107e0b881f42e307c8b901f02e507b8b9820a4e708093a01fe4e90798ba81e42eb0852bb01e22ed08133c45dc0f53814bcc9de0f55, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row484 : ∃ ps, coverPoints 484 ps ⟨1,1⟩ = true := by
  exact ⟨decode 484 121 0xb50968ad82582b70958ae02542b90948ae824e2bb0930af024a2bd0920af82462bf0910b002422c10900b0823e2c308f0b1023a2c508e0b182362c708d0b202322c908c0b2822e2cb08b0b3022a2cd08a0b382262cf0890b402222d10880b4821c2d30868b502182d50858b582142d70848b602102d90838b6820c2db0828b702082dd0810b782022df0800b801fe2e107f0b881f82e307d8b901f42e507c8b981f02e708313a02044e908013a81e82eb0798bb02088ed0790bb8206cf217783d8de00f65, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row486 : ∃ ps, coverPoints 486 ps ⟨1,1⟩ = true := by
  exact ⟨decode 486 122 0x25e2b60970adc25a2b80960ae42562ba0950aec2502bc0938af424c2be0928afc2482c00918b042442c20908b0c2402c408f8b1423c2c608e8b1c2382c808d8b242342ca08c8b2c2302cc08b8b3422c2ce08a8b3c2282d00898b442242d20888b4c21e2d40870b5421a2d60860b5c2162d80850b642122da0840b6c20e2dc0830b7420a2de0818b7c2042e00808b842002e207f8b8c1fa2e407e0b941f62e607d0b9c1f22e808313a42064ea08093ac1ea2ec07a0bb420a8ee0798bbc1fa8f317803dcde20f75, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row488 : ∃ ps, coverPoints 488 ps ⟨1,1⟩ = true := by
  exact ⟨decode 488 123 0x4c056e12f15c04b857212d15d04b057612b15e04a457a12815f049c57e1261600494582124161048c586122162048458a120163047c58e11e164047459211c165046c59611a166046459a118167045c59e11616804545a2114169044c5a611216a04405aa10f16b04385ae10d16c04305b210b16d04285b610916e04205ba10716f04145be104170040c5c210217104045c610017203f85ca0fd17303f05ce0fb17403e85d210727504109d61022760424dec2ed07a8bb820c8ef07a0bc01fc8f417883e0de40f85, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row490 : ∃ ps, coverPoints 490 ps ⟨1,1⟩ = true := by
  exact ⟨decode 490 124 0x5b84c457013015c84bc57412e15d84b457812b15e84a857c12915f84a058012716084985841251618490588123162848858c121163848059011f164847859411d165847059811b166846859c11916784605a011716884585a411516984505a811316a84445ac11016b843c5b010e16c84345b410c16d842c5b810a16e84245bc10816f84185c010517084105c410317184085c810117283fc5cc0fe17383f45d00fc17483ec5d410827584149d810e3768428dee2ee07b0bbc2026f007a8bc41fe8f517903e4de60f95, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row492 : ∃ ps, coverPoints 492 ps ⟨1,1⟩ = true := by
  exact ⟨decode 492 124 0x5c04c857213115d04c057612f15e04b857a12c15f04ac57e12a16004a4582128161049c586126162049458a124163048c58e1221640484592120165047c59611e166047459a11c167046c59e11a16804645a2118169045c5a611616a04545aa11416b04485ae11116c04405b210f16d04385b610d16e04305ba10b16f04285be109170041c5c210617104145c6104172040c5ca10217304005ce0ff17403f85d20fd17503f05d610927604189da10e377042cdf02ef07b8bc02046f107b0bc82008f617983e8de80fa5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row494 : ∃ ps, coverPoints 494 ps ⟨1,1⟩ = true := by
  exact ⟨decode 494 124 0x9a0ae42662ba0990aec2622bc0980af425e2be0968afc2582c00958b042542c20948b0c2502c40938b1424c2c60928b1c2482c80918b242442ca0908b2c2402cc08f8b3423c2ce08e8b3c2382d008d8b442342d208c8b4c2302d408b8b5422c2d608a8b5c2262d80890b642222da0880b6c21e2dc0870b7421a2de0860b7c2162e00850b842102e20838b8c20c2e40828b942082e60818b9c2022e80800ba41fe2ea07f0bac1fa2ec08513b420e4ee08213bc2044f007c0bc42066f207b8bcc2028f717a03ecdea0fb5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row496 : ∃ ps, coverPoints 496 ps ⟨1,1⟩ = true := by
  exact ⟨decode 496 124 0x9a8ae82682bb0998af02642bd0988af82602bf0970b0025a2c10960b082562c30950b102522c50940b1824e2c70930b2024a2c90920b282462cb0910b302422cd0900b3823e2cf08f0b4023a2d108e0b482362d308d0b502322d508c0b5822e2d708a8b602282d90898b682242db0888b702202dd0878b7821c2df0868b802182e10858b882122e30840b9020e2e50830b9820a2e70820ba02042e90808ba82002eb07f8bb021e4ed08593b82104ef08293c02064f107c8bc82086f307c0bd02048f817a83f0dec0fc5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row498 : ∃ ps, coverPoints 498 ps ⟨1,1⟩ = true := by
  exact ⟨decode 498 125 0xba09b0aec26a2bc09a0af42662be0990afc2622c00978b0425c2c20968b0c2582c40958b142542c60948b1c2502c80938b2424c2ca0928b2c2482cc0918b342442ce0908b3c2402d008f8b4423c2d208e8b4c2382d408d8b542342d608c8b5c2302d808b0b6422a2da08a0b6c2262dc0890b742222de0880b7c21e2e00870b8421a2e20860b8c2142e40848b942102e60838b9c20c2e80828ba42062ea0810bac2022ec0800bb42204ee08613bc2124f008313c42084f207d0bcc20a6f407c8bd42068f917b03f4dee0fd5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row500 : ∃ ps, coverPoints 500 ps ⟨1,1⟩ = true := by
  exact ⟨decode 500 125 0xbb09b8af026c2bd09a8af82682bf0998b002622c10980b0825e2c30970b1025a2c50960b182562c70950b202522c90940b2824e2cb0930b3024a2cd0920b382462cf0910b402422d10900b4823e2d308f0b5023a2d508e0b582362d708d0b602322d908b8b6822c2db08a8b702282dd0898b782242df0888b802202e10878b8821c2e30868b902162e50850b982122e70840ba020e2e90830ba82082eb0818bb02042ed0808bb82224ef07f0bc02144f108393c820a4f307d8bd020c6f507d0bd82088fa17b83f8df00fe5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row502 : ∃ ps, coverPoints 502 ps ⟨1,1⟩ = true := by
  exact ⟨decode 502 127 0x4e457813815e84dc57c13615f84d458013416084c858413116184c058812f16284b858c12d16384b059012b16484a859412916584a0598127166849859c12516784905a012316884885a412116984805a811f16a84785ac11d16b84705b011b16c84685b411816d845c5b811616e84545bc11416f844c5c011217084445c4110171843c5c810e17284305cc10b17384285d010917484205d410717584145d8104176840c5dc10217784489e00ff17883f862e6f208413cc20c4f407e0bd420e6f607d8bdc20a8fb17c03fcdf20ff5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row504 : ∃ ps, coverPoints 504 ps ⟨1,1⟩ = true := by
  exact ⟨decode 504 126 0x2742bd09c8af82702bf09b8b0026c2c109a8b082662c30990b102622c50980b1825e2c70970b2025a2c90960b282562cb0950b302522cd0940b3824e2cf0930b4024a2d10920b482462d30910b502422d50900b5823e2d708f0b6023a2d908e0b682362db08c8b702302dd08b8b7822c2df08a8b802282e10898b882242e30888b902202e50878b9821a2e70860ba02162e90850ba82122eb0840bb020c2ed0828bb82082ef0818bc02244f10800bc81fe2f308493d020e4f507e8bd82106f707e0be020c8fc17c8400df41005, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row506 : ∃ ps, coverPoints 506 ps ⟨1,1⟩ = true := by
  exact ⟨decode 506 127 0x2f42762be09d0afc2722c009c0b0426e2c209b0b0c2682c40998b142642c60988b1c2602c80978b2425c2ca0968b2c2582cc0958b342542ce0948b3c2502d00938b4424c2d20928b4c2482d40918b542442d60908b5c2402d808f8b6423c2da08e8b6c2382dc08d0b742322de08c0b7c22e2e008b0b8422a2e208a0b8c2262e40890b942222e60880b9c21c2e80868ba42182ea0858bac2142ec0848bb420e2ee0830bbc20a2f00820bc42264f20808bcc2002f408513d42104f607f0bdc2126f807e8be420e8fd17d0404df61015, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row508 : ∃ ps, coverPoints 508 ps ⟨1,1⟩ = true := by
  exact ⟨decode 508 127 0x2f82782bf09d8b002742c109c8b082702c309b0b1026a2c509a0b182662c70990b202622c90980b2825e2cb0970b3025a2cd0960b382562cf0950b402522d10940b4824e2d30930b5024a2d50920b582462d70910b602422d90900b6823e2db08f0b7023a2dd08d8b782342df08c8b802302e108b8b8822c2e308a8b902282e50898b982242e70880ba021e2e90870ba821a2eb0860bb02162ed0850bb82102ef0838bc020c2f10828bc82284f30810bd02022f508593d82124f707f8be02146f907f0be82108fe17d8408df81025, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row510 : ∃ ps, coverPoints 510 ps ⟨1,1⟩ = true := by
  exact ⟨decode 510 128 0x9f0afc27a2c009e0b042762c209d0b0c2722c409b8b1426c2c609a8b1c2682c80998b242642ca0988b2c2602cc0978b3425c2ce0968b3c2582d00958b442542d20948b4c2502d40938b5424c2d60928b5c2482d80918b642442da0908b6c2402dc08f8b7423a2de08e0b7c2362e008d0b842322e208c0b8c22e2e408b0b9422a2e608a0b9c2262e80888ba42202ea0878bac21c2ec0868bb42182ee0850bbc2122f00840bc420e2f20830bcc22a4f40818bd42042f608613dc2144f80800be42166fa07f8bec2128ff17e040cdfa1035, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row512 : ∃ ps, coverPoints 512 ps ⟨1,1⟩ = true := by
  exact ⟨decode 512 128 0x9f8b0027c2c109e8b082782c309d8b102742c509c0b1826e2c709b0b2026a2c909a0b282662cb0990b302622cd0980b3825e2cf0970b4025a2d10960b482562d30950b502522d50940b5824e2d70930b6024a2d90920b682462db0910b702422dd0900b7823c2df08e8b802382e108d8b882342e308c8b902302e508b8b9822c2e708a8ba02282e90890ba82222eb0880bb021e2ed0870bb821a2ef0858bc02142f10848bc82102f30838bd020a2f50820bd82062f708693e02164f90808be82186fb0800bf021490017e8410dfc1045, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row514 : ∃ ps, coverPoints 514 ps ⟨1,1⟩ = true := by
  exact ⟨decode 514 129 0xc00a00b0427e2c209f0b0c27a2c409e0b142762c609c8b1c2702c809b8b2426c2ca09a8b2c2682cc0998b342642ce0988b3c2602d00978b4425c2d20968b4c2582d40958b542542d60948b5c2502d80938b6424c2da0928b6c2482dc0918b742442de0908b7c23e2e008f0b8423a2e208e0b8c2362e408d0b942322e608c0b9c22e2e808b0ba422a2ea0898bac2242ec0888bb42202ee0878bbc21c2f00860bc42162f20850bcc2122f40840bd420c2f60828bdc2082f808713e42184fa0810bec21a6fc0808bf421690117f0414dfe1055, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row516 : ∃ ps, coverPoints 516 ps ⟨1,1⟩ = true := by
  exact ⟨decode 516 129 0xc10a08b082802c309f8b1027c2c509e8b182762c709d0b202722c909c0b2826e2cb09b0b3026a2cd09a0b382662cf0990b402622d10980b4825e2d30970b5025a2d50960b582562d70950b602522d90940b6824e2db0930b7024a2dd0920b782462df0910b802402e108f8b8823c2e308e8b902382e508d8b982342e708c8ba02302e908b8ba822c2eb08a0bb02262ed0890bb82222ef0880bc021e2f10868bc82182f30858bd02142f50848bd820e2f70830be020a2f908793e821a4fb0818bf021c6fd0810bf821890217f8418e001065, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row518 : ∃ ps, coverPoints 518 ps ⟨1,1⟩ = true := by
  exact ⟨decode 518 130 0x2862c20a10b0c2822c40a00b1427e2c609f0b1c2782c809d8b242742ca09c8b2c2702cc09b8b3426c2ce09a8b3c2682d00998b442642d20988b4c2602d40978b5425c2d60968b5c2582d80958b642542da0948b6c2502dc0938b7424c2de0928b7c2482e00918b842422e20900b8c23e2e408f0b9423a2e608e0b9c2362e808d0ba42322ea08c0bac22e2ec08a8bb42282ee0898bbc2242f00888bc42202f20870bcc21a2f40860bd42162f60850bdc2102f80838be420c2fa08813ec21c4fc0820bf421e6fe0818bfc21a903180041ce021075, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row520 : ∃ ps, coverPoints 520 ps ⟨1,1⟩ = true := by
  exact ⟨decode 520 130 0x2882c30a18b102842c50a08b182802c709f8b2027a2c909e0b282762cb09d0b302722cd09c0b3826e2cf09b0b4026a2d109a0b482662d30990b502622d50980b5825e2d70970b6025a2d90960b682562db0950b702522dd0940b7824e2df0930b8024a2e10920b882442e30908b902402e508f8b9823c2e708e8ba02382e908d8ba82342eb08c8bb02302ed08b0bb822a2ef08a0bc02262f10890bc82222f30878bd021c2f50868bd82182f70858be02122f90840be820e2fb08893f021e4fd0828bf82206ff0820c0021c9041808420e041085, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row522 : ∃ ps, coverPoints 522 ps ⟨1,1⟩ = true := by
  exact ⟨decode 522 131 0x30c28a2c40a20b142862c60a10b1c2822c80a00b2427c2ca09e8b2c2782cc09d8b342742ce09c8b3c2702d009b8b4426c2d209a8b4c2682d40998b542642d60988b5c2602d80978b6425c2da0968b6c2582dc0958b742542de0948b7c2502e00938b8424c2e20928b8c2462e40910b942422e60900b9c23e2e808f0ba423a2ea08e0bac2362ec08d0bb42322ee08b8bbc22c2f008a8bc42282f20898bcc2242f40880bd421e2f60870bdc21a2f808f93e42142fa0848bec2102fc08913f42204fe0830bfc2227000828c0421e9051810424e061095, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row524 : ∃ ps, coverPoints 524 ps ⟨1,1⟩ = true := by
  exact ⟨decode 524 131 0x31028c2c50a28b182882c70a18b202842c90a00b2827e2cb09f0b3027a2cd09e0b382762cf09d0b402722d109c0b4826e2d309b0b5026a2d509a0b582662d70990b602622d90980b6825e2db0970b7025a2dd0960b782562df0950b802522e10940b8824e2e30928b902482e50918b982442e70908ba02402e908f8ba823c2eb08e8bb02382ed08d8bb82342ef08c0bc022e2f108b0bc822a2f308a0bd02262f50888bd82202f70878be021c2f909013e82162fb0850bf02122fd08993f82224ff0838c002247010830c082209061818428e0810a5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row526 : ∃ ps, coverPoints 526 ps ⟨1,1⟩ = true := by
  exact ⟨decode 526 133 0x148162851c58c1461638514590144164850c594141165850059813f16684f859c13d16784f05a013b16884e85a413916984e05a813716a84d85ac13516b84d05b013316c84c85b413116d84c05b812f16e84b85bc12d16f84b05c012b17084a85c412917184a05c812617284945cc124173848c5d012217484845d4120175847c5d811e17684745dc11c177846c5e011917884605e411717984585e811517a84505ec11217b84445f011017c843c5f412127d84305f810b17e84285fc11427f8448a001081808434a48d020838c0c222907182042ce0a10b5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row528 : ∃ ps, coverPoints 528 ps ⟨1,1⟩ = true := by
  exact ⟨decode 528 132 0xa48b182902c70a38b2028c2c90a28b282882cb0a10b302822cd0a00b3827e2cf09f0b4027a2d109e0b482762d309d0b502722d509c0b5826e2d709b0b6026a2d909a0b682662db0990b702622dd0980b7825e2df0970b8025a2e10960b882562e30950b902522e50938b9824c2e70928ba02482e90918ba82442eb0908bb02402ed08f8bb823c2ef08e8bc02362f108d0bc82322f308c0bd022e2f508b0bd822a2f70898be02242f90888be82202fb09093f021a2fd0860bf82162ff08a94002265010848c0821c5030840c102249081828430e0c10c5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row530 : ∃ ps, coverPoints 530 ps ⟨1,1⟩ = true := by
  exact ⟨decode 530 133 0xc60a50b1c2922c80a40b2428e2ca0a30b2c28a2cc0a18b342842ce0a08b3c2802d009f8b4427c2d209e8b4c2782d409d8b542742d609c8b5c2702d809b8b6426c2da09a8b6c2682dc0998b742642de0988b7c2602e00978b8425c2e20968b8c2582e40958b942542e60940b9c24e2e80930ba424a2ea0920bac2462ec0910bb42422ee0900bbc23e2f008f0bc42382f208d8bcc2342f408c8bd42302f608b8bdc22c2f808a0be42262fa0890bec2222fc09113f421c2fe0868bfc21830008b14042285020850c0c21e5040848c142269091830434e0e10d5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row532 : ∃ ps, coverPoints 532 ps ⟨1,1⟩ = true := by
  exact ⟨decode 532 134 0x18e14b16405285921491650520596147166051859a144167050c59e14216805045a214016904fc5a613e16a04f45aa13c16b04ec5ae13a16c04e45b213816d04dc5b613616e04d45ba13416f04cc5be13217004c45c213017104bc5c612e17204b45ca12c17304ac5ce12917404a05d212717504985d612517604905da12317704885de12117804805e211f17904745e611c17a046c5ea11a17b04645ee11817c045c5f211517d04505f611317e04485fa12327f043c5fe10e18004346021172810454a0610b1820440a0a10a1830434a2eb0a1838438e1010e5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row534 : ∃ ps, coverPoints 534 ps ⟨1,1⟩ = true := by
  exact ⟨decode 534 136 0xa68b202982c90a58b282942cb0a48b302902cd0a30b3828a2cf0a20b402862d10a10b482822d30a00b5027e2d509f0b5827a2d709e0b602762d909d0b682722db09c0b7026e2dd09b0b7826a2df09a0b802662e10990b882622e30980b9025e2e50970b9825a2e70960ba02542e90948ba82502eb0938bb024c2ed0928bb82482ef0918bc02442f10908bc82402f308f0bd023a2f508e0bd82362f708d0be02322f908c0be822c2fb08a8bf02282fd0898bf82222ff0880c0021e3010870c0821a3223818458a0810c1828444a0c10b1838438a30b0b184043ce1210f5, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row536 : ∃ ps, coverPoints 536 ps ⟨1,1⟩ = true := by
  exact ⟨decode 536 136 0xa70b2429a2ca0a60b2c2962cc0a50b342922ce0a38b3c28c2d00a28b442882d20a18b4c2842d40a08b542802d609f8b5c27c2d809e8b642782da09d8b6c2742dc09c8b742702de09b8b7c26c2e009a8b842682e20998b8c2642e40988b942602e60978b9c25c2e80968ba42562ea0950bac2522ec0940bb424e2ee0930bbc24a2f00920bc42462f20910bcc2422f408f8bd423c2f608e8bdc2382f808d8be42342fa09b93ec22e2fc08b0bf422a2fe08a0bfc2243000888c042203020878c0c21c323382045ca0a10d1830448a0e10c184043ca32b0c1848440e141105, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row538 : ∃ ps, coverPoints 538 ps ⟨1,1⟩ = true := by
  exact ⟨decode 538 137 0xc90a78b2829c2cb0a68b302982cd0a58b382942cf0a40b4028e2d10a30b4828a2d30a20b502862d50a10b582822d70a00b6027e2d909f0b6827a2db09e0b702762dd09d0b782722df09c0b8026e2e109b0b8826a2e309a0b902662e50990b982622e70980ba025e2e90970ba82582eb0958bb02542ed0948bb82502ef0938bc024c2f10928bc82482f30918bd02442f50900bd823e2f708f0be023a2f908e0be82362fb08c8bf02302fd08b8bf822c2ff08a8c002263010890c082223030880c1021e32e4828460a0c10e183844ca1010d1848440a34b0d1850444e161115, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row540 : ∃ ps, coverPoints 540 ps ⟨1,1⟩ = true := by
  exact ⟨decode 540 136 0x65054059614f166053859a14d167053059e14b16805245a2148169051c5a614616a05145aa14416b050c5ae14216c05045b214016d04fc5b613e16e04f45ba13c16f04ec5be13a17004e45c213817104dc5c613617204d45ca13417304cc5ce13217404c45d213017504b85d612d17604b05da12b17704a85de12917804a05e212717904985e612517a04905ea12317b04845ee12017c047c5f211e17d04745f611c17e04685fa11917f04605fe1171800458602114181044c606112182044460a1101830464a0e10f1840450a1210e1850444a36b0e1858448e181125, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row542 : ∃ ps, coverPoints 542 ps ⟨1,1⟩ = true := by
  exact ⟨decode 542 137 0x1521658544598150166853c59c14e16785345a014b16885285a414916985205a814716a85185ac14516b85105b014316c85085b414116d85005b813f16e84f85bc13d16f84f05c013b17084e85c413917184e05c813717284d85cc13517384d05d013317484c85d413117584bc5d812e17684b45dc12c17784ac5e012a17884a45e4128179849c5e812617a84945ec12417b84885f012117c84805f411f17d84785f811d17e846c5fc11a17f8464600118180845c6041151818450608113182844860c1111838468a101101848454a1410f1858448a38b0f186044ce1a1135, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row544 : ∃ ps, coverPoints 544 ps ⟨1,1⟩ = true := by
  exact ⟨decode 544 137 0x153166054859a151167054059e14f16805385a214c169052c5a614a16a05245aa14816b051c5ae14616c05145b214416d050c5b614216e05045ba14016f04fc5be13e17004f45c213c17104ec5c613a17204e45ca13817304dc5ce13617404d45d213417504cc5d613217604c05da12f17704b85de12d17804b05e212b17904a85e612917a04a05ea12717b04985ee12517c048c5f212217d04845f612017e047c5fa11e17f04705fe11b18004686021191810460606116182045460a114183044c60e112184046ca121111850458a16110186044ca3ab101868450e1c1145, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row546 : ∃ ps, coverPoints 546 ps ⟨1,1⟩ = true := by
  exact ⟨decode 546 138 0x198154166854c59c15216785445a0150168853c5a414d16985305a814b16a85285ac14916b85205b014716c85185b414516d85105b814316e85085bc14116f85005c013f17084f85c413d17184f05c813b17284e85cc13917384e05d013717484d85d413517584d05d813317684c45dc13017784bc5e012e17884b45e412c17984ac5e812a17a84a45ec12817b849c5f012617c84905f412317d84885f812117e84805fc11f17f847460011c180846c60411a1818464608117182845860c11518384506101131848494e14112185845ca181111868450a3cb111870454e1e1155, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row548 : ∃ ps, coverPoints 548 ps ⟨1,1⟩ = true := by
  exact ⟨decode 548 138 0x19a155167055059e15316805485a215116905405a614e16a05345aa14c16b052c5ae14a16c05245b214816d051c5b614616e05145ba14416f050c5be14217005045c214017104fc5c613e17204f45ca13c17304ec5ce13a17404e45d213817504dc5d613617604d45da13417704c85de13117804c05e212f17904b85e612d17a04b05ea12b17b04a85ee12917c04a05f212617d04945f612417e048c5fa12217f04845fe120180047860211d181047060611b182046860a118183045c60e11618404546121141850498e161131860460a1a1121870454a3eb121878458e201165, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private lemma row550 : ∃ ps, coverPoints 550 ps ⟨1,1⟩ = true := by
  exact ⟨decode 550 139 0x55c59c15616785545a0154168854c5a415216985405a814f16a85385ac14d16b85305b014b16c85285b414916d85205b814716e85185bc14516f85105c014317085085c414117185005c813f17284f85cc13d17384f05d013b17484e85d413917584e05d813717684d85dc13517784cc5e013217884c45e413017984bc5e812e17a84b45ec12c17b84ac5f012a17c84a45f412717d84985f812517e84905fc12317f8488600121180847c60411e181847460811c182846c60c11918384606101171848458614115185849ce181141868464a1c1131878458a40b13188045ce221175, by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem finite_slice (n : ℕ) (hl : 252 ≤ n) (hu : n ≤ 550) (even : n % 2 = 0) (u v d : ℤ)
    (ha : v<u) (hv : 0<v) (hcut : 4*u<(n:ℤ)*v) :
    (∑ p ∈ (entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2), p.1.choose p.2) ≠
     ∑ p ∈ (entries n).filter (fun p => u*(p.1:ℤ)+v*p.2 ≤ d), p.1.choose p.2 := by

  have certificates (r : ℕ) (lo : 252 ≤ r) (hi : r ≤ 550) (par : r % 2 = 0) :
      ∃ ps, coverPoints r ps ⟨1,1⟩ = true := by
    obtain ⟨k,hk₁,hk₂,rfl⟩ : ∃ k : ℕ, 126 ≤ k ∧ k ≤ 275 ∧ r = k*2 :=
      ⟨r/2, by omega⟩
    interval_cases k
    · exact row252
    · exact row254
    · exact row256
    · exact row258
    · exact row260
    · exact row262
    · exact row264
    · exact row266
    · exact row268
    · exact row270
    · exact row272
    · exact row274
    · exact row276
    · exact row278
    · exact row280
    · exact row282
    · exact row284
    · exact row286
    · exact row288
    · exact row290
    · exact row292
    · exact row294
    · exact row296
    · exact row298
    · exact row300
    · exact row302
    · exact row304
    · exact row306
    · exact row308
    · exact row310
    · exact row312
    · exact row314
    · exact row316
    · exact row318
    · exact row320
    · exact row322
    · exact row324
    · exact row326
    · exact row328
    · exact row330
    · exact row332
    · exact row334
    · exact row336
    · exact row338
    · exact row340
    · exact row342
    · exact row344
    · exact row346
    · exact row348
    · exact row350
    · exact row352
    · exact row354
    · exact row356
    · exact row358
    · exact row360
    · exact row362
    · exact row364
    · exact row366
    · exact row368
    · exact row370
    · exact row372
    · exact row374
    · exact row376
    · exact row378
    · exact row380
    · exact row382
    · exact row384
    · exact row386
    · exact row388
    · exact row390
    · exact row392
    · exact row394
    · exact row396
    · exact row398
    · exact row400
    · exact row402
    · exact row404
    · exact row406
    · exact row408
    · exact row410
    · exact row412
    · exact row414
    · exact row416
    · exact row418
    · exact row420
    · exact row422
    · exact row424
    · exact row426
    · exact row428
    · exact row430
    · exact row432
    · exact row434
    · exact row436
    · exact row438
    · exact row440
    · exact row442
    · exact row444
    · exact row446
    · exact row448
    · exact row450
    · exact row452
    · exact row454
    · exact row456
    · exact row458
    · exact row460
    · exact row462
    · exact row464
    · exact row466
    · exact row468
    · exact row470
    · exact row472
    · exact row474
    · exact row476
    · exact row478
    · exact row480
    · exact row482
    · exact row484
    · exact row486
    · exact row488
    · exact row490
    · exact row492
    · exact row494
    · exact row496
    · exact row498
    · exact row500
    · exact row502
    · exact row504
    · exact row506
    · exact row508
    · exact row510
    · exact row512
    · exact row514
    · exact row516
    · exact row518
    · exact row520
    · exact row522
    · exact row524
    · exact row526
    · exact row528
    · exact row530
    · exact row532
    · exact row534
    · exact row536
    · exact row538
    · exact row540
    · exact row542
    · exact row544
    · exact row546
    · exact row548
    · exact row550
  obtain ⟨ps,hps⟩ := certificates n hl hu even
  have hb : 2*mass n u v d ≠ total n :=
    coverPoints_sound valid n (by omega) ps ⟨1,1⟩ u v d (by dsimp [loOk]; omega)
      (by simp; omega) hv.le hcut hps
  have hf : (OMA.S_mse_4815847.entries n).filter (fun p => d < u*(p.1:ℤ)+v*p.2) =
      (OMA.S_mse_4815847.entries n).filter (fun p => (-u)*(p.1:ℤ)+(-v)*p.2 ≤ -d-1) := by
    apply Finset.filter_congr
    intro p _
    simp only [neg_mul]
    omega
  rw [hf]
  change mass n (-u) (-v) (-d-1) ≠ mass n u v d
  have hc := complement n u v d
  omega

end EvenPascal

theorem OMA.solution : OMA.R_mse_4815847_R1_H2_R1_H1_R1.H1 := by
  intro n hn hmax he a b d _ hb _ _ _ _ hba hq
  have hc : 4*a < (n:ℤ)*b := by
    by_contra! no
    have h := mul_le_mul_of_nonneg_right no (show 0 ≤ (n:ℤ)*b by positivity)
    nlinarith only [h,hq,sq_nonneg a]
  exact EvenPascal.finite_slice n (by omega) hmax he a b d hba hb hc
