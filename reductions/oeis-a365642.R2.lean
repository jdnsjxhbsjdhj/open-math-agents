import OMAStatements.S_oeis_a365642
import Mathlib

-- Credit: @erubboli
namespace OMA.R_oeis_a365642_R2

open OMA.S_oeis_a365642 Finset Filter
open scoped Classical

/-- The attained values have positive upper density. No bound on the
positions of those values is required. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ N ≥ B,
    c * N ≤ ((Icc 1 N).filter fun x => ∃ n, x ∈ lst n).card

/-- At the scale pN, multiples of a fixed prime p are not underrepresented
by a positive fraction of N. The count on the right uses their quotients. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (((Icc 1 (p*N)).filter fun x => ∃ n, x ∈ lst n).card : ℝ) ≤
      (p : ℝ) * ((Icc 1 N).filter fun x => ∃ n, p*x ∈ lst n).card + ε * N

-- The prefix bookkeeping below adapts both accepted subproofs of R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad0298199b1514245b5645a8e7b8d42d69618462/proofs/oeis-a365642.R1.H1.lean#L8-L55 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad0298199b1514245b5645a8e7b8d42d69618462/proofs/oeis-a365642.R1.H2.lean#L8-L64 (via LTS Wiki)
-- Credit: @mjkang-estrella (Codex)
lemma history : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) ∧ Set.InjOn a (Set.Ici 1) ∧
    ∀ n x, x ∈ lst n → ∃ i ∈ Set.Ici 1, a i = x := by
  have can (x y : ℕ) (t : List ℕ) (hp : 0 < x) (hq : 0 < y) :
      ∃ z, step (x::y::t) = z :: x :: y :: t ∧ 0 < z ∧ z ∉ x::y::t := by
    let l := x :: y :: t
    have big : l.sum < (x+y)^(l.sum+1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt
        (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ x+y) _)))
    have h : {b : ℕ | 0 < b ∧ b.primeFactors ⊆ (x+y).primeFactors ∧ b ∉ l}.Nonempty := by
      refine ⟨(x+y)^(l.sum+1), by omega, ?_, fun hm => big.not_ge (List.le_sum_of_mem hm)⟩
      rw [Nat.primeFactors_pow _ (by omega)]
    exact ⟨_, rfl, (Nat.sInf_mem h).1, (Nat.sInf_mem h).2.2⟩
  have shape (k : ℕ) : ∃ x y t, lst k = x :: y :: t ∧ 0 < x ∧ 0 < y := by
    induction k with
    | zero => exact ⟨2,1,[],rfl,by decide,by decide⟩
    | succ k ih =>
      obtain ⟨x,y,t,h,hp,hq⟩ := ih
      obtain ⟨z,hz,hh,_⟩ := can x y t hp hq
      rw [lst, h]
      exact ⟨z,x,y::t,hz,hh,hp⟩
  have push (k : ℕ) : ∃ y, lst (k+1) = y :: lst k ∧ 0 < y ∧ y ∉ lst k := by
    obtain ⟨x,y,t,h,hp,hq⟩ := shape k
    rw [lst, h]
    exact can x y t hp hq
  have len (n : ℕ) : (lst n).reverse.length = n + 2 := by
    rw [List.length_reverse]
    induction n with
    | zero => rfl
    | succ k ih =>
      obtain ⟨y, hy, _⟩ := push k
      rw [hy, List.length_cons, ih, Nat.add_right_comm]
  have nd (n : ℕ) : (lst n).Nodup := by
    induction n with
    | zero =>
      change ([(2:ℕ),(1:ℕ)]).Nodup
      decide
    | succ k ih =>
      obtain ⟨y, hy, _, hf⟩ := push k
      rw [hy]
      exact List.nodup_cons.mpr ⟨hf, ih⟩
  have read (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
      a n = (lst k).reverse[n - 1]'(by rw [len]; omega) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [a, List.getD_eq_getElem _ _ (by rw [len]; omega)]
    | succ k h ih =>
      have hpre : (lst k).reverse <+: (lst (k + 1)).reverse := by
        obtain ⟨y, hy, _⟩ := push k
        rw [hy, List.reverse_cons]
        exact List.prefix_append _ _
      exact ih.trans (hpre.getElem (i := n - 1) (by rw [len]; omega))
  have positive (n : ℕ) : ∀ t ∈ lst n, 0 < t := by
    induction n with
    | zero =>
      change ∀ t ∈ [2, 1], 0 < (t : ℕ)
      simp
    | succ k ih =>
      obtain ⟨y, hy, hp, _⟩ := push k
      rw [hy]
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hp
      · exact ih t ht
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    have hl : n-1 < (lst n).reverse.length := by rw [len]; omega
    rw [a, List.getD_eq_getElem _ _ hl]
    exact positive _ _ (List.mem_reverse.mp (List.getElem_mem hl))
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [read i (i+j) hi (by omega), read j (i+j) hj (by omega)] at he
    have hnd : (lst (i+j)).reverse.Nodup := List.nodup_reverse.mpr (nd _)
    have := hnd.getElem_inj_iff.mp he
    omega
  · intro n x hx
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_reverse.mpr hx)
    have hi' : i < n + 2 := (len n) ▸ hi
    refine ⟨i+1, Nat.succ_pos _, ?_⟩
    by_cases h : i+1 ≤ n
    · rw [read (i+1) n (by omega) h]
      exact he
    · have old (k : ℕ) (hk : n ≤ k) : (lst k).reverse[i]'(by rw [len]; omega) = x := by
        induction k, hk using Nat.le_induction with
        | base => exact he
        | succ k hk ih =>
          obtain ⟨z, hz, _⟩ := push k
          have pref : (lst k).reverse <+: (lst (k+1)).reverse := by
            rw [hz, List.reverse_cons]
            exact List.prefix_append _ _
          exact (pref.getElem (i := i) (by rw [len]; omega)).symm.trans ih
      rw [read (i+1) (i+1) (by omega) le_rfl]
      exact old _ (by omega)

/-- A new label cannot skip a positive divisor, since that divisor is a
smaller candidate with a subset of the same prime factors. -/
lemma lower_mem {m x n : ℕ} (hm : 0 < m) (hx : x ∈ lst n) (hxpos : 0 < x)
    (hd : m ∣ x) : m ∈ lst n := by
  induction n with
  | zero =>
    have h := Nat.le_of_dvd hxpos hd
    simp [lst] at hx ⊢
    omega
  | succ n ih =>
    rw [lst] at hx ⊢
    generalize lst n = l at hx ⊢ ih
    match l with
    | [] | [_] => exact ih hx
    | u :: v :: t =>
      let C := {b : ℕ | 0 < b ∧ b.primeFactors ⊆ (u+v).primeFactors ∧ b ∉ u::v::t}
      change x ∈ sInf C :: u :: v :: t at hx
      change m ∈ sInf C :: u :: v :: t
      rcases List.mem_cons.mp hx with h | h
      · have nonempty : C.Nonempty := by
          by_contra h0
          rw [Set.not_nonempty_iff_eq_empty.mp h0, Nat.sInf_empty] at h
          omega
        by_cases hmem : m ∈ u::v::t
        · exact List.mem_cons_of_mem _ hmem
        have hs : x ∈ C := h.symm ▸ Nat.sInf_mem nonempty
        have le : sInf C ≤ m := Nat.sInf_le (show m ∈ C from
          ⟨hm, (Nat.primeFactors_mono hd hxpos.ne').trans hs.2.1, hmem⟩)
        exact List.mem_cons.mpr (.inl (by have := Nat.le_of_dvd hxpos hd; omega))
      · exact List.mem_cons_of_mem _ (ih h)

/-- If a multiple of d was attained but its p-fold enlargement was not,
then d times its index is a distinct defect in the p-sample at scale dN. -/
lemma missing_injection (P : ℕ → Prop) (down : ∀ x y, 0 < x → 0 < y → x ∣ y → P y → P x)
    (p d N : ℕ) (hp : 0 < p) (hd : 0 < d) :
    let F := fun a b : ℕ => (Icc 1 b).filter fun x => P (a*x)
    (F p (d*N)).card + (F d N).card ≤ (F 1 (d*N)).card + (F (p*d) N).card := by
  intro F
  have sub (a b : ℕ) (ha : 0 < a) : F (p*a) b ⊆ F a b := by
    intro x hx
    obtain ⟨h, hpx⟩ := mem_filter.mp hx
    have hx' : 0 < x := (mem_Icc.mp h).1
    rw [mul_assoc] at hpx
    exact mem_filter.mpr ⟨h, down _ _ (by positivity) (by positivity) (dvd_mul_left _ _) hpx⟩
  have h₁ := sub d N hd
  have h₂ : F p (d*N) ⊆ F 1 (d*N) := by simpa using sub 1 (d*N) one_pos
  have hcard : (F d N \ F (p*d) N).card ≤ (F 1 (d*N) \ F p (d*N)).card := by
    apply card_le_card_of_injOn (fun x => d * x)
    · intro x hx
      obtain ⟨h, bad⟩ := mem_sdiff.mp hx
      obtain ⟨hxN, good⟩ := mem_filter.mp h
      have hdx : d*x ∈ Icc 1 (d*N) := mem_Icc.mpr
        ⟨Nat.mul_pos hd (mem_Icc.mp hxN).1, Nat.mul_le_mul_left d (mem_Icc.mp hxN).2⟩
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hdx, by simpa using good⟩, ?_⟩
      intro hb
      exact bad (mem_filter.mpr ⟨hxN, by rw [mul_assoc]; exact (mem_filter.mp hb).2⟩)
    · exact fun _ _ _ _ h => Nat.mul_left_cancel hd h
  rw [card_sdiff_of_subset h₁, card_sdiff_of_subset h₂] at hcard
  have := card_le_card h₂
  omega

/-- A one-sided prime marginal estimate propagates through arbitrary
products, with coefficient one on the remaining multiple count. -/
lemma product_estimate (A : ℕ → ℕ → ℝ)
    (sub : ∀ d n, 0 < d → A d n ≤ A 1 n)
    (inj : ∀ p d n, 0 < p → 0 < d → A p (d*n) + A d n ≤ A 1 (d*n) + A (p*d) n)
    (pr : ∀ p : ℕ, p.Prime → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      A 1 (p*n) ≤ p * A p n + ε * n)
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A 1 (m*n) ≤ ((m:ℝ)-1) * A 1 n + A m n + ε * n := by
  induction m using Nat.strong_induction_on generalizing ε with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      filter_upwards with n
      simpa using mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)
    obtain ⟨p, hp, d, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd : 0 < d := Nat.pos_of_mul_pos_left hm
    have hlt : d < p*d := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have grow : Tendsto (fun n : ℕ => d * n) atTop atTop := by
      apply tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id
    filter_upwards [ih d hlt hd (ε / 2 / p) (by positivity),
      grow.eventually (pr p hp (ε / 2 / d) (by positivity))] with n prev top
    change A 1 (p*(d*n)) ≤ p * A p (d*n) + ε / 2 / d * (↑(d*n) : ℝ) at top
    rw [Nat.cast_mul, ← mul_assoc (ε / 2 / d), div_mul_cancel₀ _ hd'.ne'] at top
    rw [mul_assoc, Nat.cast_mul]
    have cnt := inj p d n hp.pos hd
    have incl := sub (p*d) n hm
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    calc
      _ ≤ _ := top
      _ ≤ (p:ℝ) * (((d:ℝ)-1) * A 1 n + A (p*d) n + ε / 2 / p * n) + ε / 2 * n := by
        apply add_le_add_left
        exact mul_le_mul_of_nonneg_left (by linarith) hp'.le
      _ = (p:ℝ) * ((d:ℝ)-1) * A 1 n + p * A (p*d) n + ε*n := by
        field_simp
        ring
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr incl)]

/-- A linear loss under one fixed dilation forces zero upper density. -/
lemma contraction (f : ℕ → ℝ) (mono : Monotone f) (bound : ∀ n, f n ≤ n)
    (m : ℕ) (hm : 0 < m)
    (loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      f (m*n) ≤ ((m:ℝ)-1) * f n + ε*n)
    (c : ℝ) (hc : 0 < c) (dense : ∀ B : ℕ, ∃ n ≥ B, c*n ≤ f n) : False := by
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₀ : 0 < (m:ℝ) := by positivity
  let δ := c / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨b, hb⟩ := eventually_atTop.1 (loss δ hδ)
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hδ
    (show ((m:ℝ)-1)/m < 1 by rw [div_lt_iff₀ h₀]; linarith)
  rw [div_pow, div_lt_iff₀ (by positivity)] at ht
  let D := m ^ t
  have hd : 0 < D := pow_pos hm _
  obtain ⟨N, hN, low⟩ := dense (D * (b+1))
  let X := N / D + 1
  have hx : b ≤ X := by
    have := (Nat.le_div_iff_mul_le hd).mpr (show (b+1)*D ≤ N by rwa [mul_comm])
    unfold X
    omega
  have hdx : N < D*X := Nat.lt_mul_div_succ N hd
  have hdx' : D*X ≤ 2*N := by
    have := Nat.mul_div_le N D
    have hdn : D ≤ N := (Nat.le_mul_of_pos_right _ (Nat.succ_pos b)).trans hN
    unfold X
    rw [Nat.mul_add, mul_one]
    omega
  have iterate (j : ℕ) : f (m^j*X) ≤ ((m:ℝ)-1)^j * X + δ * (m:ℝ)^j * X := by
    induction j with
    | zero =>
      simp only [pow_zero, one_mul, mul_one]
      exact (bound X).trans (le_add_of_nonneg_right (by positivity))
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      have h := hb (m^j*X) (hx.trans (Nat.le_mul_of_pos_left _ (pow_pos hm _)))
      push_cast at h
      rw [pow_succ, pow_succ]
      nlinarith only [h, mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h₁)]
  have upper := low.trans ((mono hdx.le).trans (iterate t))
  have two : (m:ℝ)^t * X ≤ 2 * (N:ℝ) := by exact_mod_cast hdx'
  have hx' : 0 < (X:ℝ) := by unfold X; positivity
  have gap := mul_lt_mul_of_pos_right ht hx'
  have scaled := mul_le_mul_of_nonneg_left two hδ.le
  unfold δ at *
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365642.main := by
  rintro ⟨c, hc, high⟩ balance
  obtain ⟨pos, inj, seen⟩ := history
  refine ⟨pos, inj, ?_⟩
  intro m hm
  change 0 < m at hm
  let P (x : ℕ) := ∃ n, x ∈ lst n
  have down (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hxy : x ∣ y) (h : P y) : P x := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, lower_mem hx hn hy hxy⟩
  suffices P m by
    obtain ⟨n, hn⟩ := this
    exact seen n _ hn
  by_contra absent
  let F := fun a b : ℕ => (Icc 1 b).filter fun x => P (a*x)
  let A := fun a b : ℕ => ((F a b).card : ℝ)
  have count (n : ℕ) : A 1 n = (((Icc 1 n).filter P).card : ℝ) := by simp [A,F]
  have sub (d n : ℕ) (hd : 0 < d) : A d n ≤ A 1 n := by
    rw [count]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨h, hdx⟩ := mem_filter.mp hx
    have hx' : 0 < x := (mem_Icc.mp h).1
    exact mem_filter.mpr ⟨h, down _ _ hx' (mul_pos hd hx') (dvd_mul_left _ _) hdx⟩
  have step (p d n : ℕ) (hp : 0 < p) (hd : 0 < d) :
      A p (d*n) + A d n ≤ A 1 (d*n) + A (p*d) n := by
    unfold A
    exact_mod_cast missing_injection P down p d n hp hd
  have pr (p : ℕ) (hp : p.Prime) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, A 1 (p*n) ≤ p * A p n + ε * n := by
    filter_upwards [balance p hp ε he] with n h
    rw [count]
    exact h
  have zero (n : ℕ) : A m n = 0 := by
    have empty : F m n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨h, hmx⟩ := mem_filter.mp hx
      exact absent (down _ _ hm (mul_pos hm (mem_Icc.mp h).1) (dvd_mul_right _ _) hmx)
    simp [A, empty]
  refine contraction (A 1) ?_ ?_ m hm ?_ c hc ?_
  · intro x y h
    rw [count, count]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter P (Icc_subset_Icc_right h)))
  · intro n
    rw [count]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (by simp))
  · intro ε he
    filter_upwards [product_estimate A sub step pr m hm ε he] with n h
    simpa only [zero, add_zero] using h
  · intro B
    obtain ⟨n, hn, hn'⟩ := high B
    exact ⟨n, hn, by rw [count]; exact hn'⟩

end OMA.R_oeis_a365642_R2
