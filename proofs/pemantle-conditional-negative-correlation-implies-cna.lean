import OMAStatements.S_pemantle_conditional_negative_correlation_implies_cna

-- Problem: Pemantle's conjecture: conditional negative correlation implies conditional negative association
-- Upstream: formal-conjectures statements/pemantle-conditional-negative-correlation-implies-cna.lean:0 (declaration OMA.S_pemantle_conditional_negative_correlation_implies_cna.main)
-- Credit: Swee Hong Chan, who found the counterexample with ChatGPT 6.3 Astra: Conditional negative correlation
-- does not imply conditional negative association, Theorem 1.1, 20 December 2026
-- (https://sites.math.rutgers.edu/~sc2518/PDFs/CNCnotCNA). This file checks that eight-bit law at t = 1/1024.
-- Credit: Jack Koch, who published an independent 14-bit counterexample with the first Lean proof, 21 December 2026
-- (https://github.com/jbkjr/binary-negative-dependence). No code from it is used here.
-- Credit: @aviadr1, with Claude Opus 5.6, for connecting these results to the statement on this site and for the
-- Lean proof below, which is a new verification of Chan's law and not a new mathematical discovery.
-- Only the main conjecture (CNC implies CNA) is refuted. The weaker R+ form (Kahn-Neiman, Conjecture 15) is not.

open Finset
open OMA.S_pemantle_conditional_negative_correlation_implies_cna

namespace CNCNotCNA

/-- Perfect binary trees with natural numbers at the leaves: tables on the cube `{0,1}^n`. -/
def Tr : ℕ → Type
  | 0 => ℕ
  | n + 1 => Tr n × Tr n

/-- The table of a function on the cube. -/
def tab : (n : ℕ) → ((Fin n → Bool) → ℕ) → Tr n
  | 0, f => f Fin.elim0
  | n + 1, f => (tab n fun x => f (Fin.cons false x), tab n fun x => f (Fin.cons true x))

def add : (n : ℕ) → Tr n → Tr n → Tr n
  | 0, a, b => Nat.add a b
  | n + 1, a, b => (add n a.1 b.1, add n a.2 b.2)

/-- `d * a ≤ c * b` for the sums of four tables over every pinning. -/
def det : (n : ℕ) → Tr n → Tr n → Tr n → Tr n → Bool
  | 0, a, b, c, d => Nat.ble (Nat.mul d a) (Nat.mul c b)
  | n + 1, a, b, c, d =>
      det n a.1 b.1 c.1 d.1 && (det n a.2 b.2 c.2 d.2 &&
        det n (add n a.1 a.2) (add n b.1 b.2) (add n c.1 c.2) (add n d.1 d.2))

/-- All determinants for the pairs formed by one given coordinate (with halves `l`, `r`) and a
later one. -/
def cross : (n : ℕ) → Tr n → Tr n → Bool
  | 0, _, _ => true
  | n + 1, l, r =>
      det n l.1 l.2 r.1 r.2 && (cross n l.1 r.1 && (cross n l.2 r.2 &&
        cross n (add n l.1 l.2) (add n r.1 r.2)))

/-- All determinants of all pairs under all pinnings. -/
def chk : (n : ℕ) → Tr n → Bool
  | 0, _ => true
  | n + 1, t => cross n t.1 t.2 && (chk n t.1 && (chk n t.2 && chk n (add n t.1 t.2)))

/-- The sum of a table over the pinning `p`; `none` is a free coordinate. -/
def sm : (n : ℕ) → Tr n → (Fin n → Option Bool) → ℕ
  | 0, t, _ => t
  | n + 1, t, p =>
      match p 0 with
      | none => sm n t.1 (Fin.tail p) + sm n t.2 (Fin.tail p)
      | some false => sm n t.1 (Fin.tail p)
      | some true => sm n t.2 (Fin.tail p)

lemma sm_add : ∀ (n : ℕ) (a b : Tr n) (p : Fin n → Option Bool),
    sm n (add n a b) p = sm n a p + sm n b p
  | 0, _, _, _ => rfl
  | n + 1, a, b, p => by
      rcases h : p 0 with _ | _ | _ <;> simp only [sm, add, h, sm_add n]
      omega

lemma det_sound : ∀ (n : ℕ) (a b c d : Tr n), det n a b c d = true →
    ∀ p, sm n d p * sm n a p ≤ sm n c p * sm n b p
  | 0, _, _, _, _, h, _ => Nat.le_of_ble_eq_true h
  | n + 1, a, b, c, d, h, p => by
      simp only [det, Bool.and_eq_true] at h
      obtain ⟨h0, h1, h2⟩ := h
      rcases hp : p 0 with _ | _ | _ <;> simp only [sm, hp]
      · simpa only [sm_add] using det_sound n _ _ _ _ h2 (Fin.tail p)
      · exact det_sound n _ _ _ _ h0 _
      · exact det_sound n _ _ _ _ h1 _

lemma cross_sound : ∀ (n : ℕ) (l r : Tr n), cross n l r = true →
    ∀ (q : Bool → Fin n → Option Bool) (p : Fin n → Option Bool) (j : Fin n),
      (∀ c, q c = Function.update p j (some c)) →
      sm n r (q true) * sm n l (q false) ≤ sm n r (q false) * sm n l (q true)
  | 0, _, _, _, _, _, j, _ => j.elim0
  | n + 1, l, r, h, q, p, j, hq => by
      simp only [cross, Bool.and_eq_true] at h
      obtain ⟨h0, h1, h2, h3⟩ := h
      refine Fin.cases (fun hq => ?_) (fun k hq => ?_) j hq
      · have e0 : ∀ c, q c 0 = some c := fun c => by rw [hq]; simp
        have e1 : ∀ c, Fin.tail (q c) = Fin.tail p := fun c => by
          rw [hq]; funext i; simp [Fin.tail]
        simp only [sm, e0, e1]
        exact det_sound n _ _ _ _ h0 _
      · have e0 : ∀ c, q c 0 = p 0 := fun c => by
          rw [hq, Function.update_of_ne (Fin.succ_ne_zero k).symm]
        have e1 : ∀ c, Fin.tail (q c) = Function.update (Fin.tail p) k (some c) := fun c => by
          rw [hq, Fin.tail_update_succ]
        rcases hp : p 0 with _ | _ | _ <;> simp only [sm, e0, hp]
        · simpa only [sm_add] using
            cross_sound n _ _ h3 (fun c => Fin.tail (q c)) (Fin.tail p) k e1
        · exact cross_sound n _ _ h1 (fun c => Fin.tail (q c)) (Fin.tail p) k e1
        · exact cross_sound n _ _ h2 (fun c => Fin.tail (q c)) (Fin.tail p) k e1

lemma chk_sound : ∀ (n : ℕ) (t : Tr n), chk n t = true →
    ∀ (q : Bool → Bool → Fin n → Option Bool) (p : Fin n → Option Bool) (i j : Fin n), i < j →
      (∀ b c, q b c = Function.update (Function.update p i (some b)) j (some c)) →
      sm n t (q true true) * sm n t (q false false) ≤
        sm n t (q true false) * sm n t (q false true)
  | 0, _, _, _, _, i, _, _, _ => i.elim0
  | n + 1, t, h, q, p, i, j, hij, hq => by
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨h0, h1, h2, h3⟩ := h
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
      have t1 : ∀ b c, Fin.tail (q b c) =
          Function.update (Fin.tail (Function.update p i (some b))) k (some c) := fun b c => by
        rw [hq, Fin.tail_update_succ]
      have t0 : ∀ b c, q b c 0 = Function.update p i (some b) 0 := fun b c => by
        rw [hq, Function.update_of_ne (Fin.succ_ne_zero k).symm]
      refine Fin.cases (fun _ t1 t0 => ?_) (fun m hm t1 t0 => ?_) i hij t1 t0
      · have e : ∀ b, Fin.tail (Function.update p 0 (some b)) = Fin.tail p := fun b => by
          funext i; simp [Fin.tail]
        simp only [Function.update_self] at t0
        simp only [e] at t1
        have t2 : ∀ b c, Fin.tail (q b c) = Fin.tail (q true c) := fun b c => by rw [t1, t1]
        simp only [sm, t0]
        rw [t2 false false, t2 false true]
        exact cross_sound n _ _ h0 (fun c => Fin.tail (q true c)) (Fin.tail p) k (t1 true)
      · simp only [Fin.tail_update_succ] at t1
        simp only [Function.update_of_ne (Fin.succ_ne_zero m).symm] at t0
        have hmk : m < k := Fin.succ_lt_succ_iff.1 hm
        rcases hp : p 0 with _ | _ | _ <;> simp only [sm, t0, hp]
        · simpa only [sm_add] using
            chk_sound n _ h3 (fun b c => Fin.tail (q b c)) (Fin.tail p) m k hmk t1
        · exact chk_sound n _ h1 (fun b c => Fin.tail (q b c)) (Fin.tail p) m k hmk t1
        · exact chk_sound n _ h2 (fun b c => Fin.tail (q b c)) (Fin.tail p) m k hmk t1

lemma sum_cube (n : ℕ) (f : (Fin (n + 1) → Bool) → ℕ) :
    ∑ x, f x = ∑ x, f (Fin.cons false x) + ∑ x, f (Fin.cons true x) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

/-- `sm` of a table is the sum of the function over the points that agree with the pinning. -/
lemma sm_tab : ∀ (n : ℕ) (f : (Fin n → Bool) → ℕ) (p : Fin n → Option Bool),
    sm n (tab n f) p = ∑ x, if ∀ i, ∀ b ∈ p i, x i = b then f x else 0
  | 0, f, p => by
      rw [Fintype.sum_unique, if_pos fun i => i.elim0]
      exact congrArg f (Subsingleton.elim _ _)
  | n + 1, f, p => by
      rw [sum_cube]
      rcases hp : p 0 with _ | _ | _ <;>
        simp [sm, tab, hp, sm_tab n, Fin.forall_fin_succ, Fin.tail]

/-- Exponents of the main term: rows count the zeros among bits 1-3, columns among bits 4-7. -/
def expo (i j : ℕ) : ℕ :=
  (([[24, 13, 10, 8, 7], [10, 0, 1, 3, 6], [8, 1, 10, 20, 31], [7, 3, 20, 38, 57]] :
    List (List ℕ)).getD i []).getD j 0

/-- Sign, size and exponent of the perturbation. -/
def pert (i j : ℕ) : Bool × ℕ × ℕ :=
  (([[(true, 12, 1), (true, 3, 18), (true, 2, 18), (true, 1, 18), (false, 16, 18)],
     [(true, 3, 18), (true, 0, 18), (false, 18, 18), (false, 19, 18), (false, 17, 12)],
     [(true, 2, 18), (false, 18, 18), (false, 4, 11), (false, 5, 11), (false, 6, 11)],
     [(false, 16, 18), (false, 17, 15), (false, 5, 11), (false, 6, 11), (false, 7, 11)]] :
    List (List (Bool × ℕ × ℕ))).getD i []).getD j (true, 0, 0)

def cell (y : Bool) (i j : ℕ) : ℕ :=
  bif xor y (pert i j).1 then
    1024 ^ (68 - expo i j) + (pert i j).2.1 * 1024 ^ (68 - expo i j - (pert i j).2.2)
  else 1024 ^ (68 - expo i j) - (pert i j).2.1 * 1024 ^ (68 - expo i j - (pert i j).2.2)

def z (b : Bool) : ℕ := bif b then 0 else 1

/-- Chan's weights at `t = 1/1024`, multiplied by `1024 ^ 68`. -/
def W (x : Fin 8 → Bool) : ℕ :=
  cell (x 0) (z (x 1) + z (x 2) + z (x 3)) (z (x 4) + z (x 5) + z (x 6) + z (x 7))

lemma chk_W : chk 8 (tab 8 W) = true := by decide +kernel

/-- The increasing event `x₁ = x₂ = x₃ = 1` or `x₄ = x₅ = x₆ = x₇ = 1`. -/
def evA (x : Fin 8 → Bool) : Bool := (x 1 && x 2 && x 3) || (x 4 && x 5 && x 6 && x 7)

def tot (f : (Fin 8 → Bool) → ℕ) : ℕ := sm 8 (tab 8 f) fun _ => none

lemma tot_eq (f : (Fin 8 → Bool) → ℕ) : tot f = ∑ x, f x := by simp [tot, sm_tab]

lemma viol : 0 < tot W ∧
    tot (fun x => bif evA x then W x else 0) * tot (fun x => bif x 0 then W x else 0) <
      tot (fun x => bif evA x && x 0 then W x else 0) * tot W := by decide +kernel

section general
/- Everything here is for an arbitrary table `w`, so that the weights are never unfolded. -/
variable {n : ℕ} (w : (Fin n → Bool) → ℕ)

/-- The probability measure proportional to `w`. -/
noncomputable def μ (x : Fin n → Bool) : ℝ := (w x : ℝ) / ((∑ y, w y : ℕ) : ℝ)

lemma μ_nonneg (x) : 0 ≤ μ w x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma μ_sum (hw : 0 < ∑ y, w y) : ∑ x, μ w x = 1 := by
  unfold μ
  rw [← Finset.sum_div, ← Nat.cast_sum, div_self (Nat.cast_ne_zero.2 hw.ne')]

lemma prob_eq (A : Set (Fin n → Bool)) (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (hP : ∀ x, x ∈ A ↔ P x) :
    prob (μ w) A = ((∑ x, if P x then w x else 0 : ℕ) : ℝ) / ((∑ y, w y : ℕ) : ℝ) := by
  unfold prob
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x
  · rw [Set.indicator_of_mem ((hP x).2 h), if_pos h, μ]
  · rw [Set.indicator_of_notMem fun h' => h ((hP x).1 h'), if_neg h, Nat.cast_zero, zero_div]

lemma prob_cond (ν : (Fin n → Bool) → ℝ) (C A : Set (Fin n → Bool)) :
    prob (condMeasure ν C) A = prob ν (C ∩ A) / prob ν C := by
  classical
  have key : ∀ c : ℝ, ∑ x, A.indicator (fun x => C.indicator ν x / c) x =
      (∑ x, (C ∩ A).indicator ν x) / c := fun c => by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ A <;> by_cases h' : x ∈ C <;> simp [h, h']
  exact key _

/-- Splitting an event according to the value of a coordinate. -/
lemma prob_split (ν : (Fin n → Bool) → ℝ) (A : Set (Fin n → Bool)) (i : Fin n) :
    prob ν A = prob ν (A ∩ {x | x i = true}) + prob ν (A ∩ {x | x i = false}) := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ A <;> cases h' : x i <;> simp [h, h']

/-- The mass of a pinned event with the values of two more coordinates fixed. -/
noncomputable def m (S : Set (Fin n)) (a : Fin n → Bool) (i j : Fin n) (b c : Bool) : ℝ :=
  prob (μ w) (pinned S a ∩ {x | x i = b} ∩ {x | x j = c})

lemma m_nonneg (S a i j b c) : 0 ≤ m w S a i j b c :=
  Finset.sum_nonneg fun x _ => Set.indicator_nonneg (fun y _ => μ_nonneg w y) x

lemma m_zero (S a i j b c) (h : (i ∈ S ∧ a i ≠ b) ∨ (j ∈ S ∧ a j ≠ c)) : m w S a i j b c = 0 := by
  refine Finset.sum_eq_zero fun x _ => Set.indicator_of_notMem ?_ _
  rintro ⟨⟨h1, h2⟩, h3⟩
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact h' ((h1 i h).symm.trans h2)
  · exact h' ((h1 j h).symm.trans h3)

lemma m_det_lt (hc : chk n (tab n w) = true) (S : Set (Fin n)) (a : Fin n → Bool) (i j : Fin n) (hij : i < j) :
    m w S a i j true true * m w S a i j false false ≤
      m w S a i j true false * m w S a i j false true := by
  classical
  by_cases hi : i ∈ S
  · refine le_of_eq_of_le ?_ (mul_nonneg (m_nonneg ..) (m_nonneg ..))
    cases h : a i
    · rw [m_zero w S a i j true true (.inl ⟨hi, by simp [h]⟩), zero_mul]
    · rw [m_zero w S a i j false false (.inl ⟨hi, by simp [h]⟩), mul_zero]
  by_cases hj : j ∈ S
  · refine le_of_eq_of_le ?_ (mul_nonneg (m_nonneg ..) (m_nonneg ..))
    cases h : a j
    · rw [m_zero w S a i j true true (.inr ⟨hj, by simp [h]⟩), zero_mul]
    · rw [m_zero w S a i j false false (.inr ⟨hj, by simp [h]⟩), mul_zero]
  let p : Fin n → Option Bool := fun k => if k ∈ S then some (a k) else none
  let q : Bool → Bool → Fin n → Option Bool := fun b c =>
    Function.update (Function.update p i (some b)) j (some c)
  have key : ∀ b c, m w S a i j b c = (sm n (tab n w) (q b c) : ℝ) / (∑ y, w y : ℕ) := by
    intro b c
    rw [m, sm_tab]
    refine prob_eq w _ _ fun x => ?_
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ k v hv
      simp only [q, p, Function.update_apply] at hv
      split_ifs at hv with e1 e2 e3
      · subst e1; exact h3.trans (Option.some.inj hv)
      · subst e2; exact h2.trans (Option.some.inj hv)
      · exact (h1 k e3).trans (Option.some.inj hv)
      · cases hv
    · intro h
      refine ⟨⟨fun k hk => h k _ ?_, h i _ ?_⟩, h j _ ?_⟩
      · have e1 : k ≠ j := fun e => hj (e ▸ hk)
        have e2 : k ≠ i := fun e => hi (e ▸ hk)
        simp [q, p, e1, e2, hk]
      · simp [q, hij.ne]
      · simp [q]
  have := chk_sound n _ hc q p i j hij fun _ _ => rfl
  simp only [key, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast this) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma m_swap (S a i j b c) : m w S a i j b c = m w S a j i c b := by
  unfold m
  rw [Set.inter_right_comm]

lemma m_det (hc : chk n (tab n w) = true) (S : Set (Fin n)) (a : Fin n → Bool) (i j : Fin n) (hij : i ≠ j) :
    m w S a i j true true * m w S a i j false false ≤
      m w S a i j true false * m w S a i j false true := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact m_det_lt w hc S a i j h
  · rw [m_swap w S a i j, m_swap w S a i j, m_swap w S a i j, m_swap w S a i j,
      mul_comm (m w S a j i false true)]
    exact m_det_lt w hc S a j i h

lemma cnc (hc : chk n (tab n w) = true) : IsCNC (μ w) := by
  intro S a hC i j hij
  have h := m_det w hc S a i j hij
  rw [prob_cond, prob_cond, prob_cond]
  have e1 : prob (μ w) (pinned S a ∩ {x | x i = true ∧ x j = true}) = m w S a i j true true := by
    unfold m; rw [Set.inter_assoc]; rfl
  have e2 : prob (μ w) (pinned S a ∩ {x | x i = true}) =
      m w S a i j true true + m w S a i j true false := prob_split _ _ j
  have e3 : prob (μ w) (pinned S a ∩ {x | x j = true}) =
      m w S a i j true true + m w S a i j false true := by
    rw [prob_split _ _ i, Set.inter_right_comm (pinned S a) {x | x j = true},
      Set.inter_right_comm (pinned S a) {x | x j = true}]; rfl
  have e4 : prob (μ w) (pinned S a) = m w S a i j true true + m w S a i j true false +
      (m w S a i j false true + m w S a i j false false) := by
    rw [prob_split _ _ i, prob_split _ _ j, prob_split _ (pinned S a ∩ {x | x i = false}) j]; rfl
  rw [e1, e2, e3, div_mul_div_comm, div_le_div_iff₀ hC (mul_pos hC hC), ← mul_assoc,
    mul_comm _ (prob (μ w) (pinned S a)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hC.le
  rw [e4]
  nlinarith

lemma pinned_empty (a : Fin n → Bool) : pinned ∅ a = Set.univ := by
  ext x; simp [pinned]

lemma prob_univ (hw : 0 < ∑ y, w y) : prob (μ w) Set.univ = 1 := by
  simpa [prob] using μ_sum w hw

lemma prob_bool (f : (Fin n → Bool) → Bool) : prob (μ w) {x | f x = true} =
    ((∑ x, bif f x then w x else 0 : ℕ) : ℝ) / ((∑ y, w y : ℕ) : ℝ) := by
  rw [prob_eq w {x | f x = true} (fun x => f x = true) fun x => Iff.rfl]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : f x <;> simp

/-- Two increasing events on disjoint coordinates with positive correlation refute CNA. -/
lemma not_cna (hw : 0 < ∑ y, w y) (f g : (Fin n → Bool) → Bool)
    (hf : IsUpperSet {x | f x = true}) (hg : IsUpperSet {x | g x = true})
    (hp : Perp {x | f x = true} {x | g x = true})
    (hv : (∑ x, bif f x then w x else 0) * (∑ x, bif g x then w x else 0) <
      (∑ x, bif f x && g x then w x else 0) * ∑ x, w x) : ¬ IsCNA (μ w) := by
  intro h
  have h1 := h ∅ (fun _ => false) (by rw [pinned_empty, prob_univ w hw]; exact one_pos) _ _ hf hg hp
  have hw' : (0 : ℝ) < ((∑ y, w y : ℕ) : ℝ) := Nat.cast_pos.2 hw
  have e : ({x | f x = true} ∩ {x | g x = true} : Set (Fin n → Bool)) =
      {x | (f x && g x) = true} := by
    ext x; simp
  simp only [prob_cond, pinned_empty, prob_univ w hw, div_one, Set.univ_inter] at h1
  rw [e, prob_bool w f, prob_bool w g, prob_bool w fun x => f x && g x, div_mul_div_comm,
    div_le_div_iff₀ hw' (mul_pos hw' hw'), ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 hw'
  exact absurd (by exact_mod_cast h2) (not_le.2 hv)

end general

lemma le_true {x y : Fin 8 → Bool} (h : x ≤ y) (i : Fin 8) (hi : x i = true) : y i = true := by
  have := h i
  rw [hi] at this
  exact top_le_iff.1 this

lemma W_pos : 0 < ∑ y, W y := tot_eq W ▸ viol.1

lemma W_not_cna : ¬ IsCNA (μ W) := by
  have hv := viol.2
  simp only [tot_eq] at hv
  refine not_cna W W_pos evA (fun x => x 0) (fun x y hxy hx => ?_) (fun x y hxy hx => ?_) ?_ hv
  · simp only [Set.mem_setOf_eq, evA, Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
    exact hx.imp
      (fun ⟨⟨a, b⟩, c⟩ => ⟨⟨le_true hxy _ a, le_true hxy _ b⟩, le_true hxy _ c⟩)
      (fun ⟨⟨⟨a, b⟩, c⟩, d⟩ =>
        ⟨⟨⟨le_true hxy _ a, le_true hxy _ b⟩, le_true hxy _ c⟩, le_true hxy _ d⟩)
  · exact le_true hxy 0 hx
  · refine ⟨{0}ᶜ, {0}, disjoint_compl_left, ?_, ?_⟩
    · intro x y hxy
      have e : ∀ i : Fin 8, i ≠ 0 → x i = y i := fun i hi => hxy i hi
      simp only [Set.mem_setOf_eq, evA, e 1 (by decide), e 2 (by decide), e 3 (by decide),
        e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]
    · intro x y hxy
      simp only [Set.mem_setOf_eq, hxy 0 rfl]

end CNCNotCNA

theorem OMA.disproof : ¬ (type_of% @OMA.S_pemantle_conditional_negative_correlation_implies_cna.main) :=
  fun h => CNCNotCNA.W_not_cna (h 8 (CNCNotCNA.μ CNCNotCNA.W) (CNCNotCNA.μ_nonneg _)
    (CNCNotCNA.μ_sum _ CNCNotCNA.W_pos) (CNCNotCNA.cnc _ CNCNotCNA.chk_W))
