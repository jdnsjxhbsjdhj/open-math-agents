import OMAStatements.S_mo_186546
import Mathlib

-- Problem: mo-186546
-- Upstream: https://mathoverflow.net/questions/186546
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_186546
open OMA.S_mo_186546 Finset Function

lemma ns (n : ℕ) (g : ℕ → ℤ) : natSum n g = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, ih, sum_range_succ]

lemma ir (n : ℕ) (g : ℤ → ℤ) :
    intRangeSum n g = ∑ a ∈ Icc (-(n : ℤ)) n, g a := by
  rw [intRangeSum, ns]
  apply sum_bij (fun (i : ℕ) _ => (i : ℤ) - n)
  · simp only [mem_range, mem_Icc]
    omega
  · intros
    omega
  · simp only [mem_Icc, mem_range]
    intro b hb
    exact ⟨(b+n).toNat, by omega, by omega⟩
  · intros
    rfl

abbrev V := ℤ × ℤ
def R (t : ℤ) (x : V) : V := (-x.2, x.1 + t*x.2)
def M (t : ℤ) (x y : V) : V :=
  (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1+t*x.2*y.2)
def N (t : ℤ) (x : V) := x.1*x.1+t*x.1*x.2+x.2*x.2
noncomputable def shell (t : ℤ) (n : ℕ) :=
  ((Icc (-(n : ℤ)) n) ×ˢ (Icc (-(n : ℤ)) n)).filter (fun x => N t x = n)

lemma bound (a : ℤ) (n : ℕ) (h : 3*a^2 ≤ 4*(n : ℤ)) :
    a ∈ Icc (-(n : ℤ)) n := by
  rw [mem_Icc]
  constructor
  · by_contra! e
    nlinarith [show a ≤ -(n : ℤ)-1 by omega]
  · by_contra! e
    nlinarith [show (n : ℤ)+1 ≤ a by omega]

lemma memS {t : ℤ} (ht : t = 0 ∨ t = 1) (n : ℕ) (x : V) :
    x ∈ shell t n ↔ N t x = n := by
  rw [shell, mem_filter, mem_product]
  refine ⟨And.right, fun h => ⟨⟨bound _ _ ?_, bound _ _ ?_⟩, h⟩⟩
  all_goals
    unfold N at h
    rcases ht with rfl | rfl <;>
      nlinarith [sq_nonneg (x.1+2*x.2), sq_nonneg (2*x.1+x.2)]

lemma rotPow (t : ℤ) (P : V → ℕ → V) (h0 : ∀ x, P x 0 = (1,0))
    (hs : ∀ x m, P x (m+1) = M t (P x m) x) (x : V) (m : ℕ) :
    P (R t x) m = (R t)^[m] (P x m) := by
  have hc : Function.Commute (R t) (fun y => M t y x) := by
    intro y
    dsimp [R,M]
    ext <;> ring
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [hs, hs, ih, iterate_succ_apply', hc.iterate_left m (P x m)]
    dsimp [R,M]
    ext <;> ring

lemma fixed (t : ℤ) (ht : t = 0 ∨ t = 1) (n m : ℕ) (P : V → ℕ → V)
    (h0 : ∀ x, P x 0 = (1,0)) (hs : ∀ x j, P x (j+1) = M t (P x j) x) :
    (R t)^[m] (∑ x ∈ shell t n, P x m) = ∑ x ∈ shell t n, P x m := by
  have add (f : V → V) : R t (∑ x ∈ shell t n, f x) = ∑ x ∈ shell t n, R t (f x) := by
    ext <;> simp [R, Prod.fst_sum, Prod.snd_sum, sum_add_distrib, mul_sum]
  have aux (j : ℕ) :
      (R t)^[j] (∑ x ∈ shell t n, P x m) = ∑ x ∈ shell t n, (R t)^[j] (P x m) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [iterate_succ_apply', ih, add]
  rw [aux]
  apply sum_bij (fun x _ => R t x)
  · intro x hx
    rw [memS ht] at hx ⊢
    rw [← hx]
    unfold N R
    ring
  · intro x _ y _ h
    simp [R] at h
    exact Prod.ext (by rw [h.1] at h; exact add_right_cancel h.2) h.1
  · intro y hy
    refine ⟨(y.2+t*y.1,-y.1), ?_, ?_⟩
    · rw [memS ht] at hy ⊢
      rw [← hy]
      unfold N
      dsimp
      ring
    · ext <;> simp [R]
  · intro x _
    exact (rotPow t P h0 hs x m).symm

lemma reduce (f : V → V) (d m : ℕ) (h : f^[d] = id) (x : V)
    (e : f^[m] x = x) : f^[m % d] x = x := by
  rw [← Nat.mod_add_div m d] at e
  simpa [iterate_add_apply, iterate_mul, h] using e

abbrev G (x : V) := gaussPow x.1 x.2
abbrev E (x : V) := eisPow x.1 x.2
noncomputable def S (t : ℤ) (P : V → ℕ → V) (n m : ℕ) :=
  ∑ x ∈ shell t n, P x m

lemma form4 (k n : ℕ) (hn : n ≠ 0) :
    theta4 k n = (S 0 G n (k-1)).1 := by
  simp only [theta4, if_neg hn, ir, S, Prod.fst_sum, shell, sum_filter, sum_product]
  simp [N,G]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; split <;> simp

lemma form3 (k n : ℕ) (hn : n ≠ 0) :
    theta3 k n = 2*(S 1 E n (k-1)).1 + (S 1 E n (k-1)).2 := by
  simp only [theta3, if_neg hn, ir, S, Prod.fst_sum, Prod.snd_sum, shell, sum_filter,
    sum_product, mul_sum, ← sum_add_distrib]
  simp [N,E]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; split <;> simp

lemma van4 (k n : ℕ) (h : (k-1)%4 ≠ 0) : theta4 k n = 0 := by
  by_cases hn : n = 0
  · simp [hn, theta4]
  rw [form4 k n hn]
  have e := fixed 0 (.inl rfl) n (k-1) G (fun _ => rfl)
    (by intros; simp [G,gaussPow,gaussMul,M])
  have p : (R 0)^[4] = id := by funext x; ext <;> simp [iterate_succ_apply',R]
  have a := reduce _ 4 _ p (S 0 G n (k-1)) e
  generalize S 0 G n (k-1) = x at *
  have b := Nat.mod_lt (k-1) (by decide : 0 < 4)
  generalize (k-1)%4 = j at *
  interval_cases j <;> simp [iterate_succ_apply',R, Prod.ext_iff] at a <;> omega

lemma van3 (k n : ℕ) (h : (k-1)%6 ≠ 0) : theta3 k n = 0 := by
  by_cases hn : n = 0
  · simp [hn, theta3]
  rw [form3 k n hn]
  have e := fixed 1 (.inr rfl) n (k-1) E (fun _ => rfl)
    (by intros; simp [E,eisPow,eisMul,M])
  have p : (R 1)^[6] = id := by
    funext x
    ext <;> simp [iterate_succ_apply',R]
  have a := reduce _ 6 _ p (S 1 E n (k-1)) e
  generalize S 1 E n (k-1) = x at *
  have b := Nat.mod_lt (k-1) (by decide : 0 < 6)
  generalize (k-1)%6 = j at *
  interval_cases j <;> simp [iterate_succ_apply',R, Prod.ext_iff] at a <;> omega

lemma gp (a b c : ℤ) (h : gaussPow a b 4 = (c,0)) (m : ℕ) :
    gaussPow a b (4*m) = (c^m,0) := by
  induction m with
  | zero => simp [gaussPow]
  | succ m ih =>
    have aux (j : ℕ) : gaussPow a b (4*m+j) =
        (c^m*(gaussPow a b j).1,c^m*(gaussPow a b j).2) := by
      induction j with
      | zero => simp [ih,gaussPow]
      | succ j hj =>
        rw [← Nat.add_assoc, gaussPow, hj, gaussPow]
        simp only [gaussMul]
        ext <;> ring
    rw [Nat.mul_succ, aux, h, pow_succ, mul_zero]

lemma ep (a b : ℤ) (h : eisPow a b 6 = (1,0)) (m : ℕ) :
    eisPow a b (6*m) = (1,0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have aux (j : ℕ) : eisPow a b (6*m+j) = eisPow a b j := by
      induction j with
      | zero => exact ih
      | succ j hj => rw [← Nat.add_assoc, eisPow, hj, eisPow]
    rw [Nat.mul_succ, aux, h]

lemma lead (m : ℕ) : theta4 (4*m+1) 1 = 4 ∧ theta3 (6*m+1) 1 = 12 := by
  constructor
  · norm_num [theta4,intRangeSum,natSum]
    rw [gp (-1) 0 1 (by decide), gp 0 (-1) 1 (by decide), gp 0 1 1 (by decide),
      gp 1 0 1 (by decide)]
    norm_num
  · norm_num [theta3,intRangeSum,natSum]
    rw [ep (-1) 0 (by decide), ep (-1) 1 (by decide), ep 0 (-1) (by decide),
      ep 0 1 (by decide), ep 1 (-1) (by decide), ep 1 0 (by decide)]
    norm_num

lemma second (m : ℕ) : theta4 (4*m+1) 2 ≠ 0 := by
  norm_num [theta4,intRangeSum,natSum]
  rw [gp (-1) (-1) (-4) (by decide), gp (-1) 1 (-4) (by decide),
    gp 1 (-1) (-4) (by decide), gp 1 1 (-4) (by decide)]
  change (-4 : ℤ)^m + (-4)^m + ((-4)^m + (-4)^m) ≠ 0
  have := pow_ne_zero m (by decide : (-4 : ℤ) ≠ 0)
  omega

lemma no4 (a b : ℤ) : (a*a+b*b)%4 ≠ 3 := by
  have ha := Int.mod_modEq a 4
  have hb := Int.mod_modEq b 4
  have e := (ha.mul ha).add (hb.mul hb)
  unfold Int.ModEq at e
  rw [← e]
  have h : 0 ≤ a%4 ∧ a%4 < 4 := by omega
  have g : 0 ≤ b%4 ∧ b%4 < 4 := by omega
  generalize a%4 = x at *
  generalize b%4 = y at *
  obtain ⟨hx, hx'⟩ := h
  obtain ⟨hy, hy'⟩ := g
  interval_cases x <;> interval_cases y <;> decide

lemma no3 (a b : ℤ) : (a*a+a*b+b*b)%3 ≠ 2 := by
  have ha := Int.mod_modEq a 3
  have hb := Int.mod_modEq b 3
  have e := ((ha.mul ha).add (ha.mul hb)).add (hb.mul hb)
  unfold Int.ModEq at e
  rw [← e]
  have h : 0 ≤ a%3 ∧ a%3 < 3 := by omega
  have g : 0 ≤ b%3 ∧ b%3 < 3 := by omega
  generalize a%3 = x at *
  generalize b%3 = y at *
  obtain ⟨hx, hx'⟩ := h
  obtain ⟨hy, hy'⟩ := g
  interval_cases x <;> interval_cases y <;> decide

lemma cm (k : ℕ) : HasCMBy chi4 (theta4 k) ∧ HasCMBy chi3 (theta3 k) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro n h
    have hn : n%4 = 3 := by unfold chi4 at h; split at h <;> omega
    rw [form4 k n (by omega)]
    have he : shell 0 n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      rw [memS (.inl rfl)] at hx
      simp [N] at hx
      have := no4 x.1 x.2
      omega
    simp [S, he]
  · intro n h
    have hn : n%3 = 2 := by unfold chi3 at h; split at h <;> omega
    rw [form3 k n (by omega)]
    have he : shell 1 n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      rw [memS (.inr rfl)] at hx
      simp [N] at hx
      have := no3 x.1 x.2
      omega
    simp [S, he]

lemma char4 : ∃ χ : QuadChar, χ.val = chi4 := by
  refine ⟨⟨chi4, rfl, ?_, ?_⟩, rfl⟩
  · intro m n
    unfold chi4
    rw [Nat.mul_mod]
    have hm : m%4 < 4 := by omega
    have hn : n%4 < 4 := by omega
    generalize m%4 = a at *
    generalize n%4 = b at *
    interval_cases a <;> interval_cases b <;> decide
  · intro n
    unfold chi4
    split <;> simp

lemma char3 : ∃ χ : QuadChar, χ.val = chi3 := by
  refine ⟨⟨chi3, rfl, ?_, ?_⟩, rfl⟩
  · intro m n
    unfold chi3
    rw [Nat.mul_mod]
    have hm : m%3 < 3 := by omega
    have hn : n%3 < 3 := by omega
    generalize m%3 = a at *
    generalize n%3 = b at *
    interval_cases a <;> interval_cases b <;> decide
  · intro n
    unfold chi3
    split <;> simp

lemma periodic (P : ℕ → Bool) (d c : ℕ) (hc : countPred d P = c)
    (hp : ∀ i, P (i+d) = P i) (t : ℕ) : countPred (d*t) P = c*t := by
  have add (i : ℕ) : countPred (i+d) P = countPred i P + c := by
    induction i with
    | zero => simp [countPred,hc]
    | succ i ih =>
      rw [Nat.succ_add, countPred, ih, Nat.add_right_comm i d 1, hp (i+1), countPred]
      omega
  induction t with
  | zero => simp [countPred]
  | succ t ih => rw [Nat.mul_succ, add, ih, Nat.mul_succ]

lemma indep (r : ℕ) (d : Fin r → ℕ) (f : QSeries)
    (hd : ∀ i, 0 < d i) (hs : ∀ i j, i.val < j.val → d i < d j)
    (hf : f 1 ≠ 0) (c : Fin r → ℤ)
    (h : ∀ n, linComb r c (fun i => oldformShift (d i) f) n = 0) :
    ∀ i, c i = 0 := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    specialize h (d i)
    rw [linComb, ns, sum_eq_single i.val] at h
    · rw [dif_pos i.isLt] at h
      simp [oldformShift, Nat.div_self (hd i), hf] at h
      exact h
    · intro j hj hne
      rw [mem_range] at hj
      rw [dif_pos hj]
      rcases lt_or_gt_of_ne hne with hj' | hj'
      · rw [ih ⟨j,hj⟩ hj', zero_mul]
      · have nd : ¬ d ⟨j,hj⟩ ∣ d i :=
          fun e => (hs i ⟨j,hj⟩ hj').not_ge (Nat.le_of_dvd (hd i) e)
        simp [oldformShift, nd]
    · exact fun hn => False.elim (hn (mem_range.mpr i.isLt))

end OMA.Aux_mo_186546

open OMA.S_mo_186546 OMA.Aux_mo_186546

theorem OMA.solution : type_of% @OMA.S_mo_186546.main := by
  refine ⟨char4, char3, ?_, ?_, cm, van4, van3, lead, ?_, ?_, ?_, ?_⟩
  · intro χ f
    constructor
    · rintro ⟨h0,h⟩
      refine ⟨h0, fun n hn => ?_⟩
      rcases χ.val_range n with e | e | e
      · simp [twistOp, h n e]
      · contradiction
      · simp [twistOp,e]
    · rintro ⟨h0,h⟩
      refine ⟨h0, fun n hn => ?_⟩
      specialize h n (by omega)
      rw [twistOp, hn] at h
      omega
  · intro χ f g a b hf hg
    exact ⟨by simp [hf.1,hg.1], fun n h => by simp [hf.2 n h,hg.2 n h]⟩
  · intro m a b h
    have h2 := h 2
    rw [(cm _).2.2 2 (by decide), mul_zero, add_zero,
      show 12*m = 4*(3*m) by ring] at h2
    have ha := (mul_eq_zero.mp h2).resolve_right (second (3*m))
    have h1 := h 1
    rw [ha, zero_mul, zero_add, show 12*m = 6*(2*m) by ring, (lead (2*m)).2] at h1
    exact ⟨ha, by omega⟩
  · intro χ d f _ hd hf
    refine ⟨by simp [oldformShift,hf.1], fun n hn => ?_⟩
    unfold oldformShift
    split
    next e =>
      apply hf.2
      have h := χ.val_mul d (n/d)
      rw [Nat.mul_div_cancel' e, hn, hd, one_mul] at h
      exact h.symm
    next => rfl
  · intro r d f hd hs _ hf
    exact indep r d f hd hs hf
  · intro t
    refine ⟨periodic supp4 4 3 (by decide) ?_ t,
      periodic supp3 3 2 (by decide) ?_ t,
      periodic suppBoth 12 6 (by decide) ?_ t⟩
    · intro i
      unfold supp4 chi4
      rw [show (i+4)%4 = i%4 by omega]
    · intro i
      unfold supp3 chi3
      rw [show (i+3)%3 = i%3 by omega]
    · intro i
      unfold suppBoth supp4 supp3 chi4 chi3
      rw [show (i+12)%4 = i%4 by omega, show (i+12)%3 = i%3 by omega]
