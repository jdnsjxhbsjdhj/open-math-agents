import OMAStatements.S_mo_281240
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith

noncomputable section
open OMA.S_mo_281240

namespace BanachProof

abbrev Move (n : ℕ) :=
  ∀ (h : Fin (n + 1) → ℝ), (∀ i, 0 < h i) →
    (∀ i : Fin n, h i.succ < h i.castSucc) →
    {r : ℝ // 0 < r ∧ r < h (Fin.last n)}

lemma play (s : Strategy1) (t : Strategy2) :
    ∃ (x : ℕ → ℝ) (hx : IsLegalPlay x), FollowsS1 s x hx ∧ FollowsS2 t x hx := by
  classical
  have turns (n : ℕ) : ∃ f : Move n,
      (∀ k, n = 2 * k → HEq f (t.next k)) ∧
      (∀ k, n = 2 * k + 1 → HEq f (s.next k)) := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · refine ⟨t.next k, ?_, ?_⟩
      · intro j h
        have : j = k := by omega
        subst j
        rfl
      · intro j h
        omega
    · refine ⟨s.next k, ?_, ?_⟩
      · intro j h
        omega
      · intro j h
        have : j = k := by omega
        subst j
        rfl
  choose f hf hg using turns
  let rule : ∀ n : ℕ, (Fin n → ℝ) → ℝ
    | 0, _ => s.first.val
    | n + 1, h =>
      if hp : ∀ i, 0 < h i then
        if hd : ∀ i : Fin n, h i.succ < h i.castSucc then (f n h hp hd).val
        else 0
      else 0
  let step := fun (n : ℕ) (g : ∀ j, j < n → ℝ) => rule n (fun i => g i.val i.isLt)
  let x := fun n => Nat.strongRecOn (motive := fun _ => ℝ) n step
  have recEq (n) : x n = rule n (fun i => x i.val) := Nat.strongRecOn_eq step n
  have first : x 0 = s.first.val := recEq 0
  have next (n : ℕ) (hp : ∀ j ≤ n, 0 < x j) (hd : ∀ j < n, x (j+1) < x j) :
      x (n+1) = (f n (fun i => x i.val) (fun i => hp i.val (by omega))
        (fun i => hd i.val i.isLt)).val := by
    rw [recEq (n+1)]
    dsimp only [rule]
    have p : ∀ i : Fin (n+1), 0 < x i.val := fun i => hp i.val (by omega)
    have d : ∀ i : Fin n, x i.succ.val < x i.castSucc.val := fun i => hd i.val i.isLt
    rw [dif_pos p, dif_pos d]
  have ok (n : ℕ) : (∀ j ≤ n, 0 < x j) ∧ (∀ j < n, x (j+1) < x j) := by
    induction n with
    | zero =>
      constructor
      · intro j hj
        rw [Nat.eq_zero_of_le_zero hj, first]
        exact s.first.property
      · intro j hj
        omega
    | succ n ih =>
      have h : 0 < x (n+1) ∧ x (n+1) < x n := by
        rw [next n ih.1 ih.2]
        exact (f n _ _ _).property
      constructor
      · intro j hj
        rcases eq_or_lt_of_le hj with rfl | hl
        · exact h.1
        · exact ih.1 _ (by omega)
      · intro j hj
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hl
        · exact h.2
        · exact ih.2 _ hl
  have hx : IsLegalPlay x := ⟨fun n => (ok n).1 n le_rfl,
    fun n => (ok (n+1)).2 n (by omega)⟩
  refine ⟨x, hx, ⟨first, ?_⟩, ?_⟩
  · intro k
    have e : f (2*k+1) = s.next k := eq_of_heq (hg _ k rfl)
    have h := next (2*k+1) (ok _).1 (ok _).2
    rw [e] at h
    exact h
  · intro k
    have e : f (2*k) = t.next k := eq_of_heq (hf _ k rfl)
    have h := next (2*k) (ok _).1 (ok _).2
    rw [e] at h
    exact h

lemma exclusive (A : ℝ → Prop) : ¬ (Player1Wins A ∧ Player2Wins A) := by
  rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  obtain ⟨x, hx, h, g⟩ := play s t
  obtain ⟨r, hr, ha⟩ := hs x hx h
  exact ht x hx g r hr ha

lemma mono (A B : ℝ → Prop) (h : ∀ r, A r → B r) :
    (Player1Wins A → Player1Wins B) ∧ (Player2Wins B → Player2Wins A) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, fun x hx hf => ?_⟩
    obtain ⟨r, hr, ha⟩ := hs x hx hf
    exact ⟨r, hr, h r ha⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, fun x hx hf r hr ha => ht x hx hf r hr (h r ha)⟩

variable {x : ℕ → ℝ} {r M : ℝ}

lemma increasing (hx : IsLegalPlay x) : Monotone (partialSum x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [partialSum]
  exact le_add_of_nonneg_right (hx.1 n).le

lemma below (hx : IsLegalPlay x) (hr : HasSeriesSum x r) (k : ℕ) :
    partialSum x k ≤ r := by
  by_contra! h
  obtain ⟨N, hN⟩ := hr _ (sub_pos.mpr h)
  have h₁ := (abs_lt.mp (hN (max N k) (le_max_left _ _))).2
  have h₂ := increasing hx (le_max_right N k)
  linarith

lemma above (hr : HasSeriesSum x r) (h : ∀ n, partialSum x n ≤ M) : r ≤ M := by
  by_contra! h'
  obtain ⟨N, hN⟩ := hr _ (sub_pos.mpr h')
  linarith [(abs_lt.mp (hN N le_rfl)).1, h N]

lemma converge (hx : IsLegalPlay x) (h : ∀ n, partialSum x n ≤ M) :
    ∃ r, HasSeriesSum x r := by
  let S := Set.range (partialSum x)
  have ne : S.Nonempty := ⟨_, 0, rfl⟩
  have bd : BddAbove S := ⟨M, by rintro _ ⟨n, rfl⟩; exact h n⟩
  refine ⟨sSup S, fun ε he => ?_⟩
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup S) he)
  refine ⟨N, fun n hn => abs_lt.mpr ?_⟩
  have hu : partialSum x n ≤ sSup S := le_csSup bd ⟨n, rfl⟩
  have hl := increasing hx hn
  constructor <;> linarith

lemma two (hx : IsLegalPlay x) (hr : HasSeriesSum x r) : x 0 + x 1 ≤ r := by
  simpa [partialSum] using below hx hr 2

def small (u d : ℝ) (hu : 0 < u) (hd : 0 < d) : {v : ℝ // 0 < v ∧ v < u} :=
  ⟨min (u / 4) (d / 4), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩

lemma tailBound (hx : IsLegalPlay x) (m : ℕ) {d : ℝ}
    (h : ∀ k, x (2*k+m) = min (x (2*k+m-1) / 4) (d / 4)) :
    ∀ n, partialSum x n ≤ partialSum x m + d := by
  have bound (k : ℕ) :
      partialSum x (2*k+m) + 4 * x (2*k+m) ≤ partialSum x m + d := by
    induction k with
    | zero =>
      have h₀ := (h 0).le.trans (min_le_right _ _)
      simp only [mul_zero, zero_add] at h₀ ⊢
      linarith
    | succ k ih =>
      have h₁ := (h (k+1)).le.trans (min_le_left _ _)
      rw [show 2*(k+1)+m-1 = 2*k+m+1 by omega,
          show 2*(k+1)+m = 2*k+m+1+1 by omega] at h₁
      rw [show 2*(k+1)+m = 2*k+m+1+1 by omega, partialSum, partialSum]
      linarith [hx.2 (2*k+m), hx.1 (2*k+m)]
  intro n
  apply (increasing hx (show n ≤ 2*n+m by omega)).trans
  linarith [bound n, hx.1 (2*n+m)]

def slow (d : ℝ) (hd : 0 < d) : Strategy2 where
  next k h hp _ := small (h (Fin.last (2*k))) d (hp _) hd

lemma positive (A : ℝ → Prop) (h : Player1Wins A) : ∃ r, 0 < r ∧ A r := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨x, hx, hf, _⟩ := play s (slow 1 one_pos)
  obtain ⟨r, hr, ha⟩ := hs x hx hf
  exact ⟨r, lt_of_lt_of_le (add_pos (hx.1 0) (hx.1 1)) (two hx hr), ha⟩

lemma divSum {c : ℝ} (hc : 0 < c) :
    HasSeriesSum (fun n => x n / c) (r / c) ↔ HasSeriesSum x r := by
  have ps (n : ℕ) : partialSum (fun j => x j / c) n = partialSum x n / c := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih => simp only [partialSum, ih, add_div]
  have e (n : ℕ) : |partialSum (fun j => x j / c) n - r / c| =
      |partialSum x n - r| / c := by
    rw [ps, ← sub_div, abs_div, abs_of_pos hc]
  constructor
  · intro h ε he
    obtain ⟨N, hN⟩ := h _ (div_pos he hc)
    refine ⟨N, fun n hn => ?_⟩
    have hu := hN n hn
    rw [e, div_lt_div_iff_of_pos_right hc] at hu
    exact hu
  · intro h ε he
    obtain ⟨N, hN⟩ := h _ (mul_pos he hc)
    refine ⟨N, fun n hn => ?_⟩
    rw [e, div_lt_iff₀ hc]
    exact hN n hn

def scaleMove {n : ℕ} {c : ℝ} (hc : 0 < c) (f : Move n) : Move n :=
  fun h hp hd =>
    let v := f (fun i => h i / c) (fun i => div_pos (hp i) hc)
      (fun i => div_lt_div_of_pos_right (hd i) hc)
    ⟨c * v.val, mul_pos hc v.property.1, by
      have hlt := mul_lt_mul_of_pos_left v.property.2 hc
      rwa [mul_div_cancel₀ _ hc.ne'] at hlt⟩

lemma legalDiv (hx : IsLegalPlay x) {c : ℝ} (hc : 0 < c) :
    IsLegalPlay (fun n => x n / c) :=
  ⟨fun n => div_pos (hx.1 n) hc, fun n => div_lt_div_of_pos_right (hx.2 n) hc⟩

lemma scaleI {c : ℝ} (hc : 0 < c) {A : ℝ → Prop} (h : Player1Wins A) :
    Player1Wins (fun r => A (r / c)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨⟨⟨c * s.first.val, mul_pos hc s.first.property⟩,
    fun k => scaleMove hc (s.next k)⟩, fun x hx hf => ?_⟩
  have g : FollowsS1 s _ (legalDiv hx hc) := by
    constructor
    · change x 0 / c = _
      rw [hf.1]
      exact mul_div_cancel_left₀ _ hc.ne'
    · intro k
      change x (2*k+2) / c = _
      rw [hf.2 k]
      exact mul_div_cancel_left₀ _ hc.ne'
  obtain ⟨r, hr, ha⟩ := hs _ _ g
  refine ⟨c*r, (divSum hc).mp ?_, ?_⟩
  · rwa [mul_div_cancel_left₀ _ hc.ne']
  · change A (c*r/c)
    rwa [mul_div_cancel_left₀ _ hc.ne']

lemma scaleII {c : ℝ} (hc : 0 < c) {A : ℝ → Prop} (h : Player2Wins A) :
    Player2Wins (fun r => A (r / c)) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨fun k => scaleMove hc (t.next k)⟩, fun x hx hf r hr => ?_⟩
  have g : FollowsS2 t _ (legalDiv hx hc) := by
    intro k
    change x (2*k+1) / c = _
    rw [hf k]
    exact mul_div_cancel_left₀ _ hc.ne'
  exact ht _ _ g _ ((divSum hc).mpr hr)

lemma scaling (c : ℝ) (hc : 0 < c) (A : ℝ → Prop) :
    (Player1Wins (fun r => A (r / c)) ↔ Player1Wins A) ∧
    (Player2Wins (fun r => A (r / c)) ↔ Player2Wins A) := by
  refine ⟨⟨?_, scaleI hc⟩, ⟨?_, scaleII hc⟩⟩
  · intro h
    simpa [div_inv_eq_mul, hc.ne'] using scaleI (inv_pos.mpr hc) h
  · intro h
    simpa [div_inv_eq_mul, hc.ne'] using scaleII (inv_pos.mpr hc) h

def budget (z : ℝ) : ℝ := if 0 < z then z / 2 else 1

lemma budgetPos (z : ℝ) : 0 < budget z := by
  unfold budget
  split <;> linarith

lemma wide {a b : ℝ} (hb : 0 < b) (h : 2*a ≤ b) :
    Player1Wins (fun r => a < r ∧ r < b) := by
  let s : Strategy1 :=
    { first := ⟨b / 2, by linarith⟩
      next := fun k y hp _ =>
        small (y (Fin.last (2*k+1))) (budget (b - (y 0 + y 1))) (hp _) (budgetPos _) }
  refine ⟨s, fun x hx hf => ?_⟩
  have e : x 0 = b / 2 := hf.1
  have hu : 0 < b - (x 0 + x 1) := by linarith [hx.2 0]
  have bd := tailBound hx 2 (d := budget (b - (x 0 + x 1))) (fun k => hf.2 k)
  obtain ⟨r, hr⟩ := converge hx bd
  refine ⟨r, hr, ?_, ?_⟩
  · linarith [two hx hr, hx.1 1]
  · have le := above hr bd
    simp only [partialSum, zero_add, budget, if_pos hu] at le
    linarith

def Avoids (u : ℝ) (A : ℝ → Prop) (t : Strategy2) : Prop :=
  ∀ (x : ℕ → ℝ) (hx : IsLegalPlay x), FollowsS2 t x hx → x 0 = u →
    ∀ r, HasSeriesSum x r → ¬ A r

lemma respond {A : ℝ → Prop} (h : ∀ u : ℝ, 0 < u → ∃ t, Avoids u A t) :
    Player2Wins A := by
  choose t ht using h
  refine ⟨⟨fun k y hp hd => (t (y 0) (hp 0)).next k y hp hd⟩, fun x hx hf =>
    ht (x 0) (hx.1 0) x hx ?_ rfl⟩
  exact hf

lemma gap {u d : ℝ} {A : ℝ → Prop} (hd : 0 < d)
    (h : ∀ r, u < r → r ≤ u + d → ¬ A r) : ∃ t, Avoids u A t := by
  refine ⟨slow d hd, fun x hx hf e r hr => ?_⟩
  subst u
  have bd := tailBound hx 1 (d := d) (fun k => hf k)
  apply h
  · linarith [two hx hr, hx.1 1]
  · simpa [partialSum] using above hr bd

lemma narrow {a b : ℝ} (h : b < 2*a) :
    Player2Wins (fun r => a < r ∧ r < b) := by
  apply respond
  intro u hu
  by_cases ha : u < a
  · exact gap (sub_pos.mpr ha) (fun r _ hr hr' => by linarith [hr'.1])
  · have lt : max (b-u) 0 < u := max_lt (by linarith) hu
    obtain ⟨v, hv, vu⟩ := exists_between lt
    have vp := lt_of_le_of_lt (le_max_right _ _) hv
    let t : Strategy2 :=
      { next := fun k y hp _ =>
          if hl : v < y (Fin.last (2*k)) then ⟨v, vp, hl⟩
          else small (y (Fin.last (2*k))) 1 (hp _) one_pos }
    refine ⟨t, fun x hx hf e r hr hr' => ?_⟩
    have e₁ : x 1 = v := by
      have hvx : v < x 0 := e.symm ▸ vu
      have g := hf 0
      simp only [t, mul_zero, zero_add, Fin.val_last, dif_pos hvx] at g
      exact g
    linarith [two hx hr, le_max_left (b-u) 0, hr'.2]

lemma intervals (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    (Player1Wins (fun r => a < r ∧ r < b) ↔ 2*a ≤ b) ∧
    (Player2Wins (fun r => a < r ∧ r < b) ↔ b < 2*a) := by
  have hb := ha.trans_lt hab
  exact ⟨⟨fun h => le_of_not_gt (fun g => exclusive _ ⟨h, narrow g⟩), wide hb⟩,
    ⟨fun h => lt_of_not_ge (fun g => exclusive _ ⟨wide hb g, h⟩), narrow⟩⟩

lemma ray (a : ℝ) (ha : 0 ≤ a) : Player1Wins (fun r => a < r) := by
  have w : Player1Wins (fun r => a < r ∧ r < 2*a + 1) := wide (by linarith) (by linarith)
  exact (mono _ _ (fun _ hr => hr.1)).1 w

lemma listGap (u : ℝ) (F : List ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ r, u < r → r ≤ u + d → r ∉ F := by
  induction F with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a F ih =>
    obtain ⟨d, hd, he⟩ := ih
    refine ⟨min d (budget (a-u)), lt_min hd (budgetPos _), ?_⟩
    intro r hr hr' hm
    rcases List.mem_cons.mp hm with e | h
    · subst r
      have hb := min_le_right d (budget (a-u))
      have hpos := sub_pos.mpr hr
      simp only [budget, if_pos hpos] at hb hr'
      linarith
    · exact he r hr (hr'.trans (add_le_add_right (min_le_left _ _) _)) h

lemma finite (F : List ℝ) : Player2Wins (fun r => r ∈ F) := by
  apply respond
  intro u _
  obtain ⟨d, hd, h⟩ := listGap u F
  exact gap hd h

lemma examples :
    (∃ A B : ℝ → Prop, Player1Wins A ∧ Player1Wins B ∧ Player2Wins (fun r => A r ∧ B r)) ∧
    (∃ A B : ℝ → Prop, Player2Wins A ∧ Player2Wins B ∧ Player1Wins (fun r => A r ∨ B r)) ∧
    (∃ (A : ℝ → Prop) (t : ℝ), Player1Wins A ∧ Player2Wins (fun r => A (r - t))) := by
  have loss : Player2Wins (fun r => 2 < r ∧ r < 3) := narrow (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun r => 0 < r ∧ r < 3, fun r => 2 < r ∧ r < 6,
      wide (by norm_num) (by norm_num), wide (by norm_num) (by norm_num), ?_⟩
    exact (mono _ _ (fun _ hr => ⟨hr.2.1, hr.1.2⟩)).2 loss
  · refine ⟨fun r => 3 < r ∧ r < 5, fun r => 4 < r ∧ r < 7,
      narrow (by norm_num), narrow (by norm_num), ?_⟩
    have win : Player1Wins (fun r => 3 < r ∧ r < 7) := wide (by norm_num) (by norm_num)
    refine (mono _ _ ?_).1 win
    intro r hr
    by_cases h : r < 5
    · exact Or.inl ⟨hr.1, h⟩
    · exact Or.inr ⟨by linarith, hr.2⟩
  · refine ⟨fun r => 0 < r ∧ r < 1, 2, wide (by norm_num) (by norm_num), ?_⟩
    refine (mono _ _ ?_).2 loss
    rintro r ⟨h, g⟩
    constructor <;> linarith

end BanachProof

open BanachProof

theorem OMA.solution : type_of% @OMA.S_mo_281240.main :=
  ⟨⟨exclusive, mono, positive, scaling⟩, ⟨intervals, ray⟩, finite, examples⟩
