import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Exhaustive one-vertex extension with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1_H1

open SimpleGraph Finset
/-! ### Triangular edge codes and kernel loops -/

private def edgeBit (p i j : ℕ) : Bool :=
  i != j && p.testBit (max i j * (max i j - 1) / 2 + min i j)

private theorem edgeBit_symm (p i j : ℕ) : edgeBit p i j = edgeBit p j i := by
  by_cases h : i = j
  · subst h; rfl
  · have h1 : (i != j) = true := bne_iff_ne.mpr h
    have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [edgeBit, max_comm i j, min_comm i j, h1, h2]

private theorem edgeBit_self (p i : ℕ) : edgeBit p i i = false := by simp [edgeBit]

private def tb (m n : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m n) 2) 1

private theorem tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have e : tb m n = Nat.beq (m >>> n % 2) 1 := rfl
  rw [e, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> rw [h] <;> rfl

private noncomputable def lorB (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => Nat.lor (f n) ih) N

private noncomputable def allB (f : ℕ → Bool) (N : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => and (f n) ih) N

private noncomputable def lorL (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor (f a) ih) l

private noncomputable def fc {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

private theorem fc_eq {α : Type} (n : ℕ) (f : ℕ → α) : fc n f = f n := by cases n <;> rfl

private theorem lorb {a b s : ℕ} (h : (Nat.lor a b).testBit s = true) :
    a.testBit s = true ∨ b.testBit s = true := by
  have h' : (a ||| b).testBit s = true := h
  rwa [Nat.testBit_or, Bool.or_eq_true] at h'

private theorem landb {a b s : ℕ} (h : (Nat.land a b).testBit s = true) :
    a.testBit s = true ∧ b.testBit s = true := by
  have h' : (a &&& b).testBit s = true := h
  rwa [Nat.testBit_and, Bool.and_eq_true] at h'

private theorem lorB_spec {f : ℕ → ℕ} {N s : ℕ} :
    (lorB f N).testBit s = true ↔ ∃ n < N, (f n).testBit s = true := by
  induction N with
  | zero => simp [lorB]
  | succ n ih =>
    have e : lorB f (n + 1) = f n ||| lorB f n := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨a, b, c⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨a, by omega, c⟩
    · rintro ⟨a, b, c⟩
      by_cases h : a = n
      · exact Or.inl (h ▸ c)
      · exact Or.inr ⟨a, by omega, c⟩

private theorem allB_spec {f : ℕ → Bool} {N : ℕ} (h : allB f N = true) : ∀ n < N, f n = true := by
  induction N with
  | zero => intro n hn; omega
  | succ n ih =>
    have e : allB f (n + 1) = (f n && allB f n) := rfl
    rw [e, Bool.and_eq_true] at h
    intro a ha
    by_cases h' : a = n
    · exact h' ▸ h.1
    · exact ih h.2 a (by omega)

private theorem lorL_spec {f : ℕ → ℕ} {l : List ℕ} {s : ℕ} (h : (lorL f l).testBit s = true) :
    ∃ a ∈ l, (f a).testBit s = true := by
  induction l with
  | nil => simp [lorL] at h
  | cons a t ih =>
    rcases lorb (show (Nat.lor (f a) (lorL f t)).testBit s = true from h) with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, hh⟩ := ih h
      exact ⟨b, by simp [hb], hh⟩

private theorem condb {c : Bool} {x s : ℕ} (h : (cond c x 0).testBit s = true) :
    c = true ∧ x.testBit s = true := by
  cases c
  · simp at h
  · exact ⟨rfl, h⟩

private theorem one_bit (u v : ℕ) : (Nat.shiftLeft 1 u).testBit v = decide (u = v) := by
  change (1 <<< u).testBit v = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

/-- Force the values `f 0, ..., f (k-1)` to literals and pass their list on. -/
private noncomputable def mk (f : ℕ → ℕ) (k : ℕ) (c : List ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) c (fun n ih l => fc (f n) (fun x => ih (x :: l))) k []

private theorem mk_eq (f : ℕ → ℕ) (k : ℕ) (c : List ℕ → Bool) : mk f k c = c ((List.range k).map f) := by
  have go : ∀ (k : ℕ) (l : List ℕ),
      Nat.rec (motive := fun _ => List ℕ → Bool) c (fun n ih l => fc (f n) (fun x => ih (x :: l))) k l =
        c ((List.range k).map f ++ l) := by
    intro k
    induction k with
    | zero => intro l; rfl
    | succ k ih =>
      intro l
      change fc (f k) _ = _
      rw [fc_eq, ih, List.range_succ, List.map_append, List.append_assoc]
      rfl
  have := go k []
  rw [List.append_nil] at this
  exact this

private theorem getD_map {f : ℕ → ℕ} {k u : ℕ} (h : u < k) : ((List.range k).map f).getD u 0 = f u := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ### Sets of neighbourhoods as numbers with 2^k bits -/

private def full (k : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.pow 2 k)) 1

private theorem full_bit (k s : ℕ) : (full k).testBit s = decide (s < 2 ^ k) := by
  have e : full k = 2 ^ (2 ^ k) - 1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one]

private noncomputable def fX (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun k ih u =>
    cond (Nat.beq u k) (Nat.shiftLeft (full k) (Nat.pow 2 k))
      (fc (ih u) (fun x => Nat.lor x (Nat.shiftLeft x (Nat.pow 2 k))))) k

private noncomputable def fY (k u : ℕ) : ℕ := Nat.xor (full k) (fX k u)

/-- Sets whose part inside `M` has at least `t` elements. -/
private noncomputable def fC (M k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun t => Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) t)
    (fun k ih t => cond (tb M k)
      (Nat.rec (motive := fun _ => ℕ) (full (Nat.succ k))
        (fun a _ => Nat.lor (ih (Nat.succ a)) (Nat.shiftLeft (ih a) (Nat.pow 2 k))) t)
      (fc (ih t) (fun x => Nat.lor x (Nat.shiftLeft x (Nat.pow 2 k))))) k

private theorem shl_bit {x k s : ℕ} (h : (Nat.shiftLeft x (Nat.pow 2 k)).testBit s = true) :
    ∃ d, s = 2 ^ k + d ∧ x.testBit d = true := by
  change (x <<< (2 ^ k)).testBit s = true at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨s - 2 ^ k, by omega, h.2⟩

private theorem lt_of_bit {d k u : ℕ} (hd : d < 2 ^ k) (h : d.testBit u = true) : u < k := by
  by_contra hh
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (not_lt.mp hh)))
  rw [this] at h
  exact Bool.noConfusion h

private theorem fX_succ (k u : ℕ) : fX (k + 1) u = cond (Nat.beq u k) (Nat.shiftLeft (full k) (Nat.pow 2 k))
    (Nat.lor (fX k u) (Nat.shiftLeft (fX k u) (Nat.pow 2 k))) := by
  change cond _ _ (fc (fX k u) _) = _
  rw [fc_eq]

private theorem fX_bit (k : ℕ) : ∀ u < k, ∀ s, (fX k u).testBit s = true ↔ s < 2 ^ k ∧ s.testBit u = true := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu s
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [fX_succ]
    cases hb : Nat.beq u k with
    | true =>
      have := Nat.eq_of_beq_eq_true hb
      subst this
      constructor
      · intro h
        obtain ⟨d, rfl, hd⟩ := shl_bit h
        rw [full_bit, decide_eq_true_eq] at hd
        refine ⟨by omega, ?_⟩
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]
        rfl
      · rintro ⟨h1, h2⟩
        have ge : 2 ^ u ≤ s := Nat.ge_two_pow_of_testBit h2
        change (full u <<< (2 ^ u)).testBit s = true
        rw [Nat.testBit_shiftLeft, full_bit]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
    | false =>
      have ne := Nat.ne_of_beq_eq_false hb
      have lt : u < k := by omega
      change (Nat.lor _ _).testBit s = true ↔ _
      constructor
      · intro h
        rcases lorb h with h | h
        · obtain ⟨a, c⟩ := (ih u lt s).mp h
          exact ⟨by omega, c⟩
        · obtain ⟨d, rfl, hd⟩ := shl_bit h
          obtain ⟨a, c⟩ := (ih u lt d).mp hd
          exact ⟨by omega, by rw [Nat.testBit_two_pow_add_gt lt]; exact c⟩
      · rintro ⟨h1, h2⟩
        change (fX k u ||| fX k u <<< (2 ^ k)).testBit s = true
        rw [Nat.testBit_or, Bool.or_eq_true]
        by_cases hs : s < 2 ^ k
        · exact Or.inl ((ih u lt s).mpr ⟨hs, h2⟩)
        · right
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by omega, (ih u lt _).mpr ⟨by omega, ?_⟩⟩
          have e : s = 2 ^ k + (s - 2 ^ k) := by omega
          rw [e, Nat.testBit_two_pow_add_gt lt] at h2
          exact h2

private theorem fY_bit {k u s : ℕ} (hu : u < k) (h : (fY k u).testBit s = true) : s.testBit u = false := by
  have h' : (full k ^^^ fX k u).testBit s = true := h
  rw [Nat.testBit_xor, full_bit] at h'
  by_contra hh
  rw [Bool.not_eq_false] at hh
  by_cases hs : s < 2 ^ k
  · rw [(fX_bit k u hu s).mpr ⟨hs, hh⟩] at h'
    simp [hs] at h'
  · have : (fX k u).testBit s = false := by
      by_contra h2
      rw [Bool.not_eq_false] at h2
      exact hs ((fX_bit k u hu s).mp h2).1
    rw [this] at h'
    simp [hs] at h'

/-- Number of elements below `k` of the set `f` that lie in `M`. -/
private def cn (M : ℕ) (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cn M f k + (if (M.testBit k && f k) = true then 1 else 0)

private theorem cn_congr {M : ℕ} {f g : ℕ → Bool} {k : ℕ} (h : ∀ i < k, f i = g i) : cn M f k = cn M g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cn]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem fC_spec (M k : ℕ) : ∀ t s, (fC M k t).testBit s = true → s < 2 ^ k ∧ t ≤ cn M s.testBit k := by
  induction k with
  | zero =>
    intro t s h
    cases t with
    | zero =>
      have e : fC M 0 0 = full 0 := rfl
      rw [e, full_bit, decide_eq_true_eq] at h
      exact ⟨h, by omega⟩
    | succ t =>
      have e : fC M 0 (t + 1) = 0 := rfl
      simp [e] at h
  | succ k ih =>
    intro t s h
    have p2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have up : ∀ d, cn M (2 ^ k + d).testBit k = cn M d.testBit k := fun d =>
      cn_congr (fun i hi => Nat.testBit_two_pow_add_gt hi d)
    have top : ∀ d, d < 2 ^ k → (2 ^ k + d).testBit k = true := fun d hd => by
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hd]; rfl
    cases hM : tb M k with
    | false =>
      have e : fC M (k + 1) t = Nat.lor (fC M k t) (Nat.shiftLeft (fC M k t) (Nat.pow 2 k)) := by
        change cond (tb M k) _ (fc (fC M k t) _) = _
        rw [hM, fc_eq]
        rfl
      rw [e] at h
      rcases lorb h with h | h
      · obtain ⟨a, c⟩ := ih _ _ h
        exact ⟨by omega, by simp only [cn]; omega⟩
      · obtain ⟨d, rfl, hd⟩ := shl_bit h
        obtain ⟨a, c⟩ := ih _ _ hd
        exact ⟨by omega, by simp only [cn, up]; omega⟩
    | true =>
      cases t with
      | zero =>
        have e : fC M (k + 1) 0 = full (k + 1) := by
          change cond (tb M k) _ _ = _
          rw [hM]; rfl
        rw [e, full_bit, decide_eq_true_eq] at h
        exact ⟨h, by omega⟩
      | succ t =>
        have e : fC M (k + 1) (t + 1) = Nat.lor (fC M k (t + 1)) (Nat.shiftLeft (fC M k t) (Nat.pow 2 k)) := by
          change cond (tb M k) _ _ = _
          rw [hM]; rfl
        rw [e] at h
        rcases lorb h with h | h
        · obtain ⟨a, c⟩ := ih _ _ h
          exact ⟨by omega, by simp only [cn]; omega⟩
        · obtain ⟨d, rfl, hd⟩ := shl_bit h
          obtain ⟨a, c⟩ := ih _ _ hd
          refine ⟨by omega, ?_⟩
          simp only [cn, up, top d a, ← tb_eq M k, hM]
          simp only [Bool.and_self, if_true]
          omega

/-- Intersect `acc` with the members of `T` selected by the bits of `a`. -/
private noncomputable def sel (T : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun x _ ih a acc => fc (Nat.div a 2) (fun a' =>
      cond (Nat.beq (Nat.mod a 2) 1) (fc (Nat.land x acc) (fun z => ih a' z)) (ih a' acc))) T

private theorem sel_spec {s : ℕ} (T : List ℕ) : ∀ a acc, (sel T a acc).testBit s = true →
    acc.testBit s = true ∧ ∀ u < T.length, a.testBit u = true → (T.getD u 0).testBit s = true := by
  induction T with
  | nil => intro a acc h; exact ⟨h, fun u hu => absurd hu (by simp)⟩
  | cons x T ih =>
    intro a acc h
    have e : sel (x :: T) a acc =
        cond (Nat.beq (a % 2) 1) (sel T (a / 2) (Nat.land x acc)) (sel T (a / 2) acc) := by
      change fc (Nat.div a 2) (fun a' => cond (Nat.beq (Nat.mod a 2) 1)
        (fc (Nat.land x acc) (fun z => sel T a' z)) (sel T a' acc)) = _
      rw [fc_eq, fc_eq]
      rfl
    rw [e] at h
    have b0 : a.testBit 0 = Nat.beq (a % 2) 1 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> rfl
    have rest : ∀ {P : Prop} {acc' : ℕ}, (sel T (a / 2) acc').testBit s = true →
        (acc'.testBit s = true → acc.testBit s = true ∧ (a.testBit 0 = true → x.testBit s = true)) →
        acc.testBit s = true ∧ ∀ u < (x :: T).length, a.testBit u = true →
          ((x :: T).getD u 0).testBit s = true := by
      intro _ acc' h1 h2
      obtain ⟨c, d⟩ := ih _ _ h1
      refine ⟨(h2 c).1, fun u hu hh => ?_⟩
      cases u with
      | zero => exact (h2 c).2 hh
      | succ u =>
        rw [List.getD_cons_succ]
        refine d u (by simpa using hu) ?_
        rwa [Nat.testBit_succ] at hh
    cases hb : Nat.beq (a % 2) 1 with
    | true =>
      rw [hb] at h
      exact rest (P := True) h (fun c => ⟨(landb c).2, fun _ => (landb c).1⟩)
    | false =>
      rw [hb] at h
      exact rest (P := True) h (fun c => ⟨c, fun hh => by rw [b0, hb] at hh; exact Bool.noConfusion hh⟩)

/-! ### Rooted one-vertex extension -/

/-- `H` contains the sparse pattern `c`: every non-edge of the pattern goes to a non-edge. -/
private def Fit (c : ℕ × ℕ) {k : ℕ} (H : SimpleGraph (Fin k)) : Prop :=
  ∃ f : Fin c.1 ↪ Fin k, ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false → ¬ H.Adj (f i) (f j)

/-- Triangle-free, avoids all patterns of `F`, and the first `b` vertices induce the graph `B`. -/
private structure Gd (b B : ℕ) (F : List (ℕ × ℕ)) {k : ℕ} (H : SimpleGraph (Fin k)) : Prop where
  tri : ∀ x y z, H.Adj x y → H.Adj x z → H.Adj y z → False
  av : ∀ c ∈ F, ¬ Fit c H
  bs : ∀ x y : Fin k, x.val < b → y.val < b → (H.Adj x y ↔ edgeBit B x.val y.val = true)

private theorem Gd.mono {b B k : ℕ} {F : List (ℕ × ℕ)} {H D : SimpleGraph (Fin k)} (h : Gd b B F H)
    (le : H ≤ D) (t : ∀ x y z, D.Adj x y → D.Adj x z → D.Adj y z → False)
    (bs : ∀ x y : Fin k, x.val < b → y.val < b → D.Adj x y → H.Adj x y) : Gd b B F D where
  tri := t
  av := fun c hc ⟨f, hf⟩ => h.av c hc ⟨f, fun i j ne hb a => hf i j ne hb (le a)⟩
  bs := fun x y hx hy => ⟨fun a => (h.bs x y hx hy).mp (bs x y hx hy a), fun a => le ((h.bs x y hx hy).mpr a)⟩

private theorem Gd.permute {b B k : ℕ} {F : List (ℕ × ℕ)} {H : SimpleGraph (Fin k)} (h : Gd b B F H)
    (σ : Equiv.Perm (Fin k)) (fix : ∀ x : Fin k, x.val < b → σ x = x) : Gd b B F (H.comap σ) where
  tri := fun x y z a c d => h.tri _ _ _ a c d
  av := fun c hc ⟨f, hf⟩ => h.av c hc ⟨f.trans σ.toEmbedding, fun i j ne hb a => hf i j ne hb a⟩
  bs := fun x y hx hy => by
    rw [SimpleGraph.comap_adj, fix x hx, fix y hy]
    exact h.bs x y hx hy

/-- In a maximal graph, a non-edge outside the base has a common neighbour. -/
private theorem wit {b B k : ℕ} {F : List (ℕ × ℕ)} {H : SimpleGraph (Fin k)}
    (hm : Maximal (fun D : SimpleGraph (Fin k) => Gd b B F D) H) {x y : Fin k} (ne : x ≠ y)
    (nb : ¬ (x.val < b ∧ y.val < b)) (na : ¬ H.Adj x y) : ∃ z, H.Adj x z ∧ H.Adj y z := by
  by_contra no
  push Not at no
  let D : SimpleGraph (Fin k) :=
    { Adj := fun u v => H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
      symm := ⟨fun u v h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact H.loopless.irrefl u h
        · exact ne (h1.symm.trans h2)
        · exact ne (h2.symm.trans h1)⟩ }
  have le : H ≤ D := fun u v h => Or.inl h
  have hD : Gd b B F D := by
    refine hm.1.mono le ?_ ?_
    · have t := hm.1.tri
      have s : ∀ {u v}, H.Adj u v → H.Adj v u := fun h => h.symm
      have l : ∀ u, ¬ H.Adj u u := fun u => H.loopless.irrefl u
      intro u v w h1 h2 h3
      rcases h1 with h1 | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with h2 | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
        rcases h3 with h3 | ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> subst_vars
      all_goals first
        | exact t _ _ _ h1 h2 h3
        | exact ne rfl
        | exact l _ (by assumption)
        | exact no _ (by assumption) (by assumption)
        | exact no _ (s (by assumption)) (by assumption)
        | exact no _ (by assumption) (s (by assumption))
        | exact no _ (s (by assumption)) (s (by assumption))
    · rintro u v hu hv (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact (nb ⟨hu, hv⟩).elim
      · exact (nb ⟨hv, hu⟩).elim
  exact na (hm.2 hD le (show D.Adj x y from Or.inr (Or.inl ⟨rfl, rfl⟩)))

private def wt (b W i : ℕ) : ℕ := if i < b then W else 1

private noncomputable def gk (b W : ℕ) {k : ℕ} (H : SimpleGraph (Fin k)) (v : Fin k) : ℕ :=
  open Classical in ∑ y : Fin k, if H.Adj v y then wt b W y.val else 0

/-- Number form of the key of a vertex set. -/
private def ky (b W : ℕ) (f : ℕ → Bool) (k : ℕ) : ℕ :=
  W * cn (2 ^ b - 1) f k + cn (2 ^ 32 - 2 ^ b) f k

private theorem ky_eq {b W : ℕ} (f : ℕ → Bool) : ∀ k ≤ 32, b ≤ 32 →
    ky b W f k = ∑ y : Fin k, if f y.val = true then wt b W y.val else 0 := by
  intro k
  induction k with
  | zero => intro _ _; simp [ky, cn]
  | succ k ih =>
    intro hk hb
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega) hb]
    have h1 : (2 ^ b - 1).testBit k = decide (k < b) := Nat.testBit_two_pow_sub_one b k
    have h2 : (2 ^ 32 - 2 ^ b).testBit k = decide (¬ k < b) := by
      have e : 2 ^ 32 - 2 ^ b = 2 ^ b * (2 ^ (32 - b) - 1) := by
        rw [Nat.mul_sub, ← pow_add, mul_one]; congr 2; omega
      rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
      by_cases hh : k < b
      · simp [hh, not_le.mpr hh]
      · have : k - b < 32 - b := by omega
        simp [hh, this, not_lt.mp hh]
    unfold ky
    simp only [cn, h1, h2, wt]
    by_cases hh : k < b <;> cases f k <;> simp [hh] <;> ring

/-- The graph `p` with a new vertex `k` joined to `s`; the edges inside `s` are removed. -/
private def exb (p s k i j : ℕ) : Bool :=
  if i = j then false else if i = k then s.testBit j else if j = k then s.testBit i
  else edgeBit p i j && !(s.testBit i && s.testBit j)

private def Cov (b B : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin k), Maximal (fun D : SimpleGraph (Fin k) => Gd b B F D) H →
    ∃ p ∈ A, ∃ e : Fin k ≃ Fin k, (∀ x, (e x).val < b ↔ x.val < b) ∧
      ∀ x y, H.Adj x y ↔ edgeBit p (e x).val (e y).val = true

private def St (b W : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ) (p : ℕ) : Prop :=
  ∀ s < 2 ^ k,
    (∀ i j, i < j → j < k → (i < b ↔ j < b) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true) →
    (∀ v, b ≤ v → v < k → s.testBit v = false → ky b W s.testBit k ≤ ky b W (edgeBit p v) k) →
    (∀ i j, i ≤ k → j ≤ k → i ≠ j → ¬ (i < b ∧ j < b) → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) →
    (∃ c ∈ F, ∃ f : Fin c.1 ↪ Fin (k + 1), ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false →
      exb p s k (f i).val (f j).val = false) ∨
    (∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < b ↔ x.val < b) ∧
      ∀ i j, exb p s k i.val j.val = edgeBit c (g i).val (g j).val)

private theorem ordered_code {b k p : ℕ} (P : SimpleGraph (Fin k)) (S : Finset (Fin k))
    (prev : ∃ e : Fin k ≃ Fin k, (∀ x, (e x).val < b ↔ x.val < b) ∧
      ∀ x y, P.Adj x y ↔ edgeBit p (e x).val (e y).val = true) :
    ∃ e : Fin k ≃ Fin k, (∀ x, (e x).val < b ↔ x.val < b) ∧
      (∀ x y, P.Adj x y ↔ edgeBit p (e x).val (e y).val = true) ∧
      ∀ i j : Fin k, i < j → (i.val < b ↔ j.val < b) →
        (∀ c < k, edgeBit p i.val c = edgeBit p j.val c) → e.symm j ∈ S → e.symm i ∈ S := by
  classical
  let cost (e : Fin k ≃ Fin k) := ∑ x ∈ S, (e x).val
  let admissible (m : ℕ) := ∃ e : Fin k ≃ Fin k, ((∀ x, (e x).val < b ↔ x.val < b) ∧
    ∀ x y, P.Adj x y ↔ edgeBit p (e x).val (e y).val = true) ∧ cost e = m
  have existsCost : ∃ m, admissible m := by
    obtain ⟨e, code⟩ := prev
    exact ⟨cost e, e, code, rfl⟩
  obtain ⟨e, ⟨base, code⟩, optimal⟩ := Nat.find_spec existsCost
  refine ⟨e, base, code, fun i j lt cls twins hj => ?_⟩
  by_contra hi
  let sw := Equiv.swap i j
  have preserves (a c : Fin k) : edgeBit p (sw a).val c.val = edgeBit p a.val c.val := by
    by_cases ha : a = i
    · subst a
      simpa [sw] using (twins c.val c.isLt).symm
    by_cases hb : a = j
    · subst a
      simpa [sw] using twins c.val c.isLt
    rw [show sw a = a from Equiv.swap_apply_of_ne_of_ne ha hb]
  have swb (a : Fin k) : (sw a).val < b ↔ a.val < b := by
    by_cases ha : a = i
    · subst a
      simpa [sw] using cls.symm
    by_cases hb : a = j
    · subst a
      simpa [sw] using cls
    rw [show sw a = a from Equiv.swap_apply_of_ne_of_ne ha hb]
  let new := e.trans sw
  have newCode (x y : Fin k) : P.Adj x y ↔ edgeBit p (new x).val (new y).val = true := by
    change P.Adj x y ↔ edgeBit p (sw (e x)).val (sw (e y)).val = true
    rw [preserves, edgeBit_symm p (e x).val (sw (e y)).val, preserves, edgeBit_symm]
    exact code x y
  have unchanged : ∑ x ∈ S.erase (e.symm j), (new x).val =
      ∑ x ∈ S.erase (e.symm j), (e x).val := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hnj, hxS⟩ := Finset.mem_erase.mp hx
    have hxi : e x ≠ i := fun he => hi (e.eq_symm_apply.mpr he ▸ hxS)
    have hxj : e x ≠ j := fun he => hnj (e.eq_symm_apply.mpr he)
    exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne hxi hxj)
  have oldCost := Finset.sum_erase_add S (fun x => (e x).val) hj
  have newCost := Finset.sum_erase_add S (fun x => (new x).val) hj
  have oldAt : e (e.symm j) = j := e.apply_symm_apply j
  have newAt : new (e.symm j) = i := by
    change sw (e (e.symm j)) = i
    simp [sw]
  rw [oldAt] at oldCost
  rw [newAt, unchanged] at newCost
  have lower := Nat.find_min' existsCost (show admissible (cost new) from
    ⟨new, ⟨fun x => (swb (e x)).trans (base x), newCode⟩, rfl⟩)
  have lt' : i.val < j.val := lt
  dsimp [cost] at optimal lower
  omega

private theorem step {b B W k : ℕ} {F : List (ℕ × ℕ)} {A A' : List ℕ} (hb : b ≤ k) (hk : k ≤ 31)
    (cov : Cov b B F k A) (hs : ∀ p ∈ A, St b W F k A' p) : Cov b B F (k + 1) A' := by
  classical
  intro H hm
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun v : Fin (k + 1) => b ≤ v.val) (gk b W H) ⟨Fin.last k, by simp [hb]⟩
  replace hv0 : b ≤ v0.val := (Finset.mem_filter.mp hv0).2
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap (Fin.last k) v0
  have σσ : ∀ x, σ (σ x) = x := fun x => Equiv.swap_apply_self _ _ x
  have fix : ∀ x : Fin (k + 1), x.val < b → σ x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => by rw [h, Fin.val_last] at hx; omega)
      (fun h => by rw [h] at hx; omega)
  have σb : ∀ x : Fin (k + 1), (σ x).val < b ↔ x.val < b := fun x =>
    ⟨fun h => by have := fix _ h; rw [σσ] at this; rwa [← this] at h, fun h => by rwa [fix x h]⟩
  let H' := H.comap σ
  have adj' : ∀ x y, H'.Adj x y ↔ H.Adj (σ x) (σ y) := fun _ _ => Iff.rfl
  have hm' : Maximal (fun D : SimpleGraph (Fin (k + 1)) => Gd b B F D) H' := by
    refine ⟨hm.1.permute σ fix, fun D hD hle => ?_⟩
    have h1 : H ≤ D.comap σ := fun x y h => hle (show H.Adj (σ (σ x)) (σ (σ y)) by rwa [σσ, σσ])
    have h2 := hm.2 (Gd.permute hD σ fix) h1
    intro x y h
    exact h2 (show D.Adj (σ (σ x)) (σ (σ y)) by rwa [σσ, σσ])
  have wσ : ∀ x : Fin (k + 1), wt b W (σ x).val = wt b W x.val := fun x => by
    unfold wt
    by_cases h : x.val < b
    · rw [if_pos h, if_pos ((σb x).mpr h)]
    · rw [if_neg h, if_neg (fun hh => h ((σb x).mp hh))]
  have key : ∀ v, gk b W H' v = gk b W H (σ v) := fun v => by
    unfold gk
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun y _ => by rw [adj', wσ, σσ]
  have hmin' : ∀ u : Fin (k + 1), b ≤ u.val → gk b W H' (Fin.last k) ≤ gk b W H' u := fun u hu => by
    rw [key, key, show σ (Fin.last k) = v0 from Equiv.swap_apply_left _ _]
    refine hmin (σ u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have := σb u
    omega
  have g' := hm'.1
  have hP0 : Gd b B F (H'.comap Fin.castSucc) :=
    { tri := fun x y z a c d => g'.tri _ _ _ a c d
      av := fun c hc ⟨f, hf⟩ => g'.av c hc
        ⟨f.trans Fin.castSuccEmb, fun i j ne hb a => hf i j ne hb a⟩
      bs := fun x y hx hy => g'.bs x.castSucc y.castSucc hx hy }
  obtain ⟨P, leP, hP⟩ := (Set.toFinite {D : SimpleGraph (Fin k) | Gd b B F D}).exists_le_maximal hP0
  obtain ⟨p, hp, lab⟩ := cov P hP
  let S : Finset (Fin k) := Finset.univ.filter fun i => H'.Adj (Fin.last k) i.castSucc
  have memS : ∀ i, i ∈ S ↔ H'.Adj (Fin.last k) i.castSucc := fun i => by simp [S]
  obtain ⟨e, base, code, ord⟩ := ordered_code P S lab
  -- the saturated extension equals the host
  let D : SimpleGraph (Fin (k + 1)) :=
    { Adj := fun x y => H'.Adj x y ∨ ∃ i j, x = Fin.castSucc i ∧ y = Fin.castSucc j ∧ P.Adj i j ∧
        ¬ (i ∈ S ∧ j ∈ S)
      symm := ⟨fun x y h => by
        rcases h with h | ⟨i, j, h1, h2, h3, h4⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨j, i, h2, h1, h3.symm, fun h => h4 ⟨h.2, h.1⟩⟩⟩
      loopless := ⟨fun x h => by
        rcases h with h | ⟨i, j, h1, h2, h3, _⟩
        · exact H'.loopless.irrefl x h
        · exact h3.ne (Fin.castSucc_injective _ (h1.symm.trans h2))⟩ }
  have dl : ∀ i, D.Adj (Fin.last k) (Fin.castSucc i) ↔ i ∈ S := fun i => by
    rw [memS]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨a, _, h1, _⟩)
    · exact h
    · exact ((Fin.castSucc_lt_last a).ne h1.symm).elim
  have dd : ∀ i j, D.Adj (Fin.castSucc i) (Fin.castSucc j) ↔ P.Adj i j ∧ ¬ (i ∈ S ∧ j ∈ S) := by
    intro i j
    constructor
    · rintro (h | ⟨a, c, h1, h2, h3, h4⟩)
      · refine ⟨leP h, fun hh => ?_⟩
        exact g'.tri _ _ _ ((memS i).mp hh.1) ((memS j).mp hh.2) h
      · rw [Fin.castSucc_injective _ h1, Fin.castSucc_injective _ h2]
        exact ⟨h3, h4⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨i, j, rfl, rfl, h1, h2⟩
  have hD : Gd b B F D := by
    refine g'.mono (fun x y h => Or.inl h) ?_ ?_
    · have t := hP.1.tri
      intro x y z
      refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y <;>
        refine Fin.lastCases ?_ (fun l => ?_) z <;> intro h1 h2 h3
      · exact h1.ne rfl
      · exact h1.ne rfl
      · exact h2.ne rfl
      · exact ((dd _ _).mp h3).2 ⟨(dl _).mp h1, (dl _).mp h2⟩
      · exact h3.ne rfl
      · exact ((dd _ _).mp h2).2 ⟨(dl _).mp h1.symm, (dl _).mp h3⟩
      · exact ((dd _ _).mp h1).2 ⟨(dl _).mp h2.symm, (dl _).mp h3.symm⟩
      · exact t _ _ _ ((dd _ _).mp h1).1 ((dd _ _).mp h2).1 ((dd _ _).mp h3).1
    · rintro x y hx hy (h | ⟨i, j, rfl, rfl, h3, _⟩)
      · exact h
      · exact (g'.bs _ _ hx hy).mpr ((hP.1.bs i j hx hy).mp h3)
  have eqD : ∀ x y, H'.Adj x y ↔ D.Adj x y := fun x y =>
    ⟨fun h => Or.inl h, fun h => hm'.2 hD (fun x y h => Or.inl h) h⟩
  -- the neighbourhood as a number
  let s := Nat.ofBits (n := k) (fun i => decide (e.symm i ∈ S))
  have hs2 : s < 2 ^ k := Nat.ofBits_lt_two_pow _
  have bit : ∀ i : Fin k, s.testBit i.val = decide (e.symm i ∈ S) := fun i => by
    exact Nat.testBit_ofBits_lt (fun i : Fin k => decide (e.symm i ∈ S)) i.val i.isLt
  have bite : ∀ i : Fin k, s.testBit (e i).val = true ↔ i ∈ S := fun i => by rw [bit]; simp
  let g : Fin (k + 1) ≃ Fin (k + 1) :=
    finSuccEquivLast.trans (e.optionCongr.trans finSuccEquivLast.symm)
  have gl : g (Fin.last k) = Fin.last k := finSuccEquivLast.injective (by simp [g])
  have gc (i : Fin k) : g i.castSucc = (e i).castSucc := finSuccEquivLast.injective (by simp [g])
  have gb : ∀ x, (g x).val < b ↔ x.val < b := by
    intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · rw [gl]
    · rw [gc]; exact base i
  have lift : ∀ x y, H'.Adj x y ↔ exb p s k (g x).val (g y).val = true := by
    intro x y
    rw [eqD]
    have nk : ∀ i : Fin k, (e i).val ≠ k := fun i => (e i).isLt.ne
    refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y
    · simp [exb]
    · rw [gl, gc, dl, ← bite]
      simp [exb, (nk j).symm]
    · rw [gl, gc, D.adj_comm, dl, ← bite]
      simp [exb, nk i]
    · rw [gc, gc, dd, ← bite, ← bite, code]
      by_cases hij : e i = e j
      · simp [exb, hij, edgeBit_self]
      · have : (e i).val ≠ (e j).val := fun h => hij (Fin.ext h)
        have e1 : exb p s k (e i).castSucc.val (e j).castSucc.val = (edgeBit p (e i).val (e j).val &&
            !(s.testBit (e i).val && s.testBit (e j).val)) := by
          unfold exb
          rw [Fin.val_castSucc, Fin.val_castSucc, if_neg this, if_neg (nk i), if_neg (nk j)]
        rw [e1]
        cases edgeBit p (e i).val (e j).val <;> cases s.testBit (e i).val <;>
          cases s.testBit (e j).val <;> simp
  have back : ∀ x y, H'.Adj (g.symm x) (g.symm y) ↔ exb p s k x.val y.val = true := fun x y => by
    simpa using lift (g.symm x) (g.symm y)
  have we : ∀ i : Fin k, wt b W (e i).val = wt b W i.val := fun i => by
    unfold wt
    by_cases h : i.val < b
    · rw [if_pos h, if_pos ((base i).mpr h)]
    · rw [if_neg h, if_neg (fun hh => h ((base i).mp hh))]
  have key0 : gk b W H' (Fin.last k) = ky b W s.testBit k := by
    rw [ky_eq _ k (by omega) (by omega), ← Equiv.sum_comp e]
    unfold gk
    rw [Fin.sum_univ_castSucc, if_neg (H'.loopless.irrefl _), add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [we, Fin.val_castSucc]
    exact if_congr (((bite i).trans (memS i)).symm) rfl rfl
  have key1 : ∀ i : Fin k, i ∉ S → gk b W H' i.castSucc = ky b W (edgeBit p (e i).val) k := by
    intro i hi
    rw [ky_eq _ k (by omega) (by omega), ← Equiv.sum_comp e]
    unfold gk
    rw [Fin.sum_univ_castSucc, if_neg (fun h => hi ((memS i).mpr h.symm)), add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [we, Fin.val_castSucc]
    refine if_congr ?_ rfl rfl
    rw [eqD, dd, code]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hh => hi hh.1⟩⟩
  refine Or.elim (hs p hp s hs2 ?_ ?_ ?_) ?_ ?_
  rotate_left 3
  · rintro ⟨c, hc, f, hf⟩
    exfalso
    refine g'.av c hc ⟨f.trans g.symm.toEmbedding, fun i j ne hbit a => ?_⟩
    have := (back (f i) (f j)).mp a
    rw [hf i j ne hbit] at this
    exact Bool.noConfusion this
  · rintro ⟨c, hc, h, hb', hh⟩
    refine ⟨c, hc, σ.trans (g.trans h), fun x => ((hb' _).trans (gb _)).trans (σb x), fun x y => ?_⟩
    have h1 : H.Adj x y ↔ H'.Adj (σ x) (σ y) := by rw [adj', σσ, σσ]
    rw [h1, lift, hh]
    simp only [Equiv.trans_apply]
  · intro i j lt hj cls tw hsj
    have h1 := ord ⟨i, lt.trans hj⟩ ⟨j, hj⟩ lt cls tw
    have h2 := bit ⟨i, lt.trans hj⟩
    have h3 := bit ⟨j, hj⟩
    simp only at h2 h3
    rw [h3, decide_eq_true_eq] at hsj
    rw [h2, decide_eq_true_eq]
    exact h1 hsj
  · intro v hbv hv hsv
    have h1 : e.symm ⟨v, hv⟩ ∉ S := by
      have := bit ⟨v, hv⟩
      simp only at this
      rw [hsv] at this
      exact of_decide_eq_false this.symm
    have h2 := key1 _ h1
    rw [Equiv.apply_symm_apply] at h2
    rw [← key0, ← h2]
    refine hmin' _ ?_
    have := base (e.symm ⟨v, hv⟩)
    rw [Equiv.apply_symm_apply] at this
    simp only [Fin.val_castSucc] at this ⊢
    omega
  · intro i j hi hj ne nb hx
    have hi' : i < k + 1 := by omega
    have hj' : j < k + 1 := by omega
    have b1 := gb (g.symm ⟨i, hi'⟩)
    have b2 := gb (g.symm ⟨j, hj'⟩)
    rw [Equiv.apply_symm_apply] at b1 b2
    obtain ⟨z, h1, h2⟩ := wit hm' (x := g.symm ⟨i, hi'⟩) (y := g.symm ⟨j, hj'⟩)
      (fun h => ne (congrArg Fin.val (g.symm.injective h)))
      (fun h => nb ⟨b1.mpr h.1, b2.mpr h.2⟩)
      (fun h => by
        have := (back ⟨i, hi'⟩ ⟨j, hj'⟩).mp h
        simp only at this
        rw [hx] at this
        exact Bool.noConfusion this)
    refine ⟨(g z).val, Nat.le_of_lt_succ (g z).isLt, ?_, ?_⟩
    · have := (lift _ _).mp h1
      rwa [Equiv.apply_symm_apply] at this
    · have := (lift _ _).mp h2
      rwa [Equiv.apply_symm_apply] at this

/-! ### The kernel checker -/

private noncomputable def mat (k p : ℕ) : ℕ :=
  lorB (fun i => lorB (fun j => cond (tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j))
    (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 i) j)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 j) i))) 0) i) k

private theorem tri_bit {p i j : ℕ} (h : j < i) :
    tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j) = edgeBit p i j := by
  have ne : (i != j) = true := bne_iff_ne.mpr (by omega)
  rw [tb_eq, edgeBit, ne, Nat.max_eq_left h.le, Nat.min_eq_right h.le, Bool.true_and]
  rfl

private theorem mat_bit {k p i j : ℕ} (hi : i < k) (hj : j < k) (hk : k ≤ 32) :
    (mat k p).testBit (32 * i + j) = edgeBit p i j := by
  apply Bool.eq_iff_iff.mpr
  unfold mat
  rw [lorB_spec]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨c, hc, h⟩ := lorB_spec.mp h
    obtain ⟨h1, h2⟩ := condb h
    rw [tri_bit hc] at h1
    rcases lorb h2 with h | h
    · rw [one_bit, decide_eq_true_eq] at h
      change 32 * a + c = _ at h
      have e1 : a = i := by omega
      have e2 : c = j := by omega
      rwa [e1, e2] at h1
    · rw [one_bit, decide_eq_true_eq] at h
      change 32 * c + a = _ at h
      have e1 : c = i := by omega
      have e2 : a = j := by omega
      rw [e1, e2, edgeBit_symm] at h1
      exact h1
  · intro h
    rcases lt_trichotomy i j with lt | e | lt
    · refine ⟨j, hj, lorB_spec.mpr ⟨i, lt, ?_⟩⟩
      change (cond (tb p (Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i)) _ 0).testBit _ = true
      rw [tri_bit lt, edgeBit_symm, h]
      change (_ ||| Nat.shiftLeft 1 (32 * i + j)).testBit _ = true
      rw [Nat.testBit_or, one_bit, one_bit]
      simp
    · rw [e, edgeBit_self] at h
      exact Bool.noConfusion h
    · refine ⟨i, hi, lorB_spec.mpr ⟨j, lt, ?_⟩⟩
      change (cond (tb p (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) _ 0).testBit _ = true
      rw [tri_bit lt, h]
      change (Nat.shiftLeft 1 (32 * i + j) ||| _).testBit _ = true
      rw [Nat.testBit_or, one_bit]
      simp

private def rr (m v : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (Nat.mul 32 v)) 4294967296

private theorem rr_bit {k p i j : ℕ} (hi : i < k) (hj : j < k) (hk : k ≤ 32) :
    (rr (mat k p) i).testBit j = edgeBit p i j := by
  have e : rr (mat k p) i = (mat k p >>> (32 * i)) % 2 ^ 32 := rfl
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, mat_bit hi hj hk]
  have : j < 32 := by omega
  simp [this]

private noncomputable def cr (M w k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i ih => cond (and (tb M i) (tb w i)) (Nat.succ ih) ih) k

private theorem cr_eq (M w k : ℕ) : cr M w k = cn M w.testBit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : cr M w (k + 1) = cond (tb M k && tb w k) (cr M w k + 1) (cr M w k) := rfl
    rw [e, ih, tb_eq, tb_eq, cn]
    cases (M.testBit k && w.testBit k) <;> simp

private def nib (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 5 i)) 32

private noncomputable def okF (k w N : ℕ) : Bool :=
  allB (fun i => and (Nat.ble (nib w i) k) (allB (fun j => not (Nat.beq (nib w i) (nib w j))) i)) N

private theorem okF_spec {k w N : ℕ} (h : okF k w N = true) :
    ∃ f : Fin N ↪ Fin (k + 1), ∀ i, (f i).val = nib w i.val := by
  have hh := allB_spec h
  have le (i : Fin N) : nib w i.val < k + 1 := by
    have := hh i.val i.isLt
    rw [Bool.and_eq_true] at this
    exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this.1)
  have ne (i j : ℕ) (hi : i < N) (hj : j < i) : nib w i ≠ nib w j := by
    have := hh i hi
    rw [Bool.and_eq_true] at this
    have := allB_spec this.2 j hj
    intro e
    rw [e] at this
    simp at this
  refine ⟨⟨fun i => ⟨nib w i.val, le i⟩, ?_⟩, fun _ => rfl⟩
  intro i j e
  have e' : nib w i.val = nib w j.val := congrArg Fin.val e
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact (ne _ _ j.isLt h1 e'.symm).elim
  · exact Fin.ext h1
  · exact (ne _ _ i.isLt h1 e').elim

private def con (m k x y : ℕ) : ℕ :=
  cond (Nat.beq x k) (Nat.shiftLeft 1 (Nat.add 32 y)) (cond (Nat.beq y k) (Nat.shiftLeft 1 (Nat.add 32 x))
    (cond (tb m (Nat.add (Nat.mul 32 x) y)) (Nat.lor (Nat.shiftLeft 1 x) (Nat.shiftLeft 1 y)) 0))

private def g0 (X : List ℕ) (u : ℕ) : ℕ := X.getD u 0

private noncomputable def pE (F : List (ℕ × ℕ)) (k m : ℕ) (X Y : List ℕ) (U t : ℕ) : ℕ :=
  fc (Nat.mod t 32) (fun x => fc (Nat.div t 32) (fun w =>
    fc (F.getD x (0, 0)).1 (fun n => fc (F.getD x (0, 0)).2 (fun q =>
    cond (and (Nat.ble (Nat.succ x) F.length) (okF k w n))
      (fc (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) 0
          (con m k (nib w i) (nib w j))) i) n)
        (fun c => sel X (Nat.mod c 4294967296) (sel Y (Nat.shiftRight c 32) U))) 0))))

/-- Refutations by saturation, domination, twins and the minimal key. -/
private noncomputable def pM (b W k m M1 M2 : ℕ) (X Y C D : List ℕ) (t : ℕ) : ℕ :=
  fc (Nat.mod t 4) (fun a => fc (Nat.mod (Nat.div t 4) 32) (fun i => fc (Nat.div (Nat.div t 4) 32) (fun j =>
    cond (Nat.ble (Nat.succ i) k)
      (cond (Nat.beq a 0)
        (cond (and (Nat.ble (Nat.succ j) k) (and (not (Nat.beq i j))
            (and (not (and (Nat.ble (Nat.succ i) b) (Nat.ble (Nat.succ j) b)))
              (not (tb m (Nat.add (Nat.mul 32 i) j))))))
          (Nat.land (g0 X i) (sel X (Nat.land (rr m i) (rr m j)) (g0 Y j))) 0)
      (cond (Nat.beq a 1) (sel Y (rr m i) (g0 Y i))
      (cond (Nat.beq a 2)
        (cond (and (Nat.ble (Nat.succ (Nat.succ i)) k) (and (not (Nat.beq (Nat.succ i) b))
            (Nat.beq (rr m i) (rr m (Nat.succ i)))))
          (Nat.land (g0 X (Nat.succ i)) (g0 Y i)) 0)
        (cond (and (Nat.ble b i) (Nat.ble (Nat.succ (Nat.add (Nat.mul W (cr M1 (rr m i) k))
            (cr M2 (rr m i) k))) (Nat.add (Nat.mul W (Nat.mod j 32)) (Nat.div j 32))))
          (Nat.land (g0 Y i) (Nat.land (g0 C (Nat.mod j 32)) (g0 D (Nat.div j 32)))) 0)))) 0)))

private def bq (a b : Bool) : Bool := cond a b (not b)

private theorem bq_eq {a b : Bool} (h : bq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

/-- An edge of the extended graph for positions `j < i`. -/
private def ex (m s k i j : ℕ) : Bool :=
  cond (Nat.beq i k) (tb s j) (and (tb m (Nat.add (Nat.mul 32 i) j)) (not (and (tb s i) (tb s j))))

private noncomputable def pI (b k m : ℕ) (A : List ℕ) (len t : ℕ) : ℕ :=
  fc (Nat.mod t 2097152) (fun s => fc (Nat.mod (Nat.div t 2097152) 8192) (fun x =>
    fc (Nat.div (Nat.div t 2097152) 8192) (fun w => fc (g0 A x) (fun c =>
      cond (and (Nat.ble (Nat.succ x) len) (and (okF k w (Nat.succ k))
        (allB (fun i => and (bq (Nat.ble (Nat.succ (nib w i)) b) (Nat.ble (Nat.succ i) b))
          (allB (fun j => bq (ex m s k i j) (edgeBit c (nib w i) (nib w j))) i)) (Nat.succ k))))
        (Nat.shiftLeft 1 s) 0))))

private theorem exb_symm (p s k i j : ℕ) : exb p s k i j = exb p s k j i := by
  unfold exb
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), edgeBit_symm p i j, Bool.and_comm (s.testBit i)]
    by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]

private theorem ex_eq {k p s i j : ℕ} (hk : k ≤ 32) (hi : i < k + 1) (hj : j < i) :
    exb p s k i j = ex (mat k p) s k i j := by
  unfold exb ex
  rw [if_neg (by omega : i ≠ j), if_neg (by omega : j ≠ k)]
  cases hb : Nat.beq i k with
  | true => rw [if_pos (Nat.eq_of_beq_eq_true hb), cond_true, tb_eq]
  | false =>
    have := Nat.ne_of_beq_eq_false hb
    rw [if_neg this, cond_false, tb_eq, tb_eq, tb_eq]
    change _ = ((mat k p).testBit (32 * i + j) && _)
    rw [mat_bit (by omega) (by omega) hk]

private theorem g0_spec {f : ℕ → ℕ} {n u s : ℕ} (h : (g0 ((List.range n).map f) u).testBit s = true) :
    u < n ∧ (f u).testBit s = true := by
  by_cases hu : u < n
  · rw [g0, getD_map hu] at h; exact ⟨hu, h⟩
  · rw [g0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hu)] at h
    simp at h

private theorem pE_sound {F : List (ℕ × ℕ)} {k p s t : ℕ} (hk : k ≤ 31)
    (h : (pE F k (mat k p) ((List.range k).map (fX k)) ((List.range k).map (fY k)) (full k) t).testBit s = true) :
    ∃ c ∈ F, ∃ f : Fin c.1 ↪ Fin (k + 1), ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false →
      exb p s k (f i).val (f j).val = false := by
  unfold pE at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := condb h
  rw [Bool.and_eq_true] at h1
  obtain ⟨hx, hf⟩ := h1
  generalize Nat.mod t 32 = x at *
  generalize Nat.div t 32 = w at *
  have hx' : x < F.length := Nat.le_of_ble_eq_true hx
  have mem : F.getD x (0, 0) ∈ F := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.getElem_mem hx'
  generalize F.getD x (0, 0) = c at *
  obtain ⟨n, q⟩ := c
  obtain ⟨f, ff⟩ := okF_spec hf
  refine ⟨(n, q), mem, f, ?_⟩
  obtain ⟨h3, sX⟩ := sel_spec _ _ _ h2
  obtain ⟨_, sY⟩ := sel_spec _ _ _ h3
  have key : ∀ i j : Fin n, j.val < i.val → edgeBit q i.val j.val = false →
      exb p s k (f i).val (f j).val = false := by
    intro i j lt hq
    have use (u : ℕ) (hu : (con (mat k p) k (nib w i.val) (nib w j.val)).testBit u = true) :
        (lorB (fun i => lorB (fun j => cond (tb q (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) 0
          (con (mat k p) k (nib w i) (nib w j))) i) n).testBit u = true := by
      refine lorB_spec.mpr ⟨i.val, i.isLt, lorB_spec.mpr ⟨j.val, lt, ?_⟩⟩
      change (cond (tb q (Nat.add (Nat.div (Nat.mul i.val (Nat.sub i.val 1)) 2) j.val)) 0 _).testBit u = true
      rw [tri_bit lt, hq]
      exact hu
    have out (u : ℕ) (hu : u < k)
        (h : (con (mat k p) k (nib w i.val) (nib w j.val)).testBit (32 + u) = true) : s.testBit u = false := by
      have := sY u (by simpa using hu) (by
        change (_ >>> 32).testBit u = true
        rw [Nat.testBit_shiftRight]
        exact use _ h)
      rw [getD_map hu] at this
      exact fY_bit hu this
    have inn (u : ℕ) (hu : u < k)
        (h : (con (mat k p) k (nib w i.val) (nib w j.val)).testBit u = true) : s.testBit u = true := by
      have := sX u (by simpa using hu) (by
        change (_ % 2 ^ 32).testBit u = true
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, use _ h⟩)
      rw [getD_map hu] at this
      exact ((fX_bit k u hu s).mp this).2
    have ne : nib w i.val ≠ nib w j.val := by
      rw [← ff i, ← ff j]
      intro e
      have := f.injective (Fin.ext e)
      rw [this] at lt
      omega
    have xi : nib w i.val < k + 1 := ff i ▸ (f i).isLt
    have xj : nib w j.val < k + 1 := ff j ▸ (f j).isLt
    rw [ff i, ff j]
    generalize nib w i.val = x at *
    generalize nib w j.val = y at *
    unfold exb
    rw [if_neg ne]
    by_cases hx : x = k
    · rw [if_pos hx]
      refine out y (by omega) ?_
      unfold con
      rw [hx, Nat.beq_refl, cond_true, one_bit]
      exact decide_eq_true rfl
    · have bx : Nat.beq x k = false := by
        cases h : Nat.beq x k
        · rfl
        · exact (hx (Nat.eq_of_beq_eq_true h)).elim
      rw [if_neg hx]
      by_cases hy : y = k
      · rw [if_pos hy]
        refine out x (by omega) ?_
        unfold con
        rw [bx, cond_false, hy, Nat.beq_refl, cond_true, one_bit]
        exact decide_eq_true rfl
      · have yx : Nat.beq y k = false := by
          cases h : Nat.beq y k
          · rfl
          · exact (hy (Nat.eq_of_beq_eq_true h)).elim
        rw [if_neg hy]
        cases he : edgeBit p x y with
        | false => rfl
        | true =>
          have e : tb (mat k p) (Nat.add (Nat.mul 32 x) y) = true := by
            rw [tb_eq]
            change (mat k p).testBit (32 * x + y) = true
            rw [mat_bit (by omega) (by omega) (by omega)]
            exact he
          have c : con (mat k p) k x y = Nat.shiftLeft 1 x ||| Nat.shiftLeft 1 y := by
            unfold con
            rw [bx, yx, e]
            rfl
          rw [inn x (by omega) (by rw [c, Nat.testBit_or, one_bit]; simp),
            inn y (by omega) (by rw [c, Nat.testBit_or, one_bit, one_bit]; simp)]
          rfl
  intro i j ne hq
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [exb_symm]
    exact key j i lt (by rw [edgeBit_symm]; exact hq)
  · exact key i j lt hq

private theorem pI_sound {b k p s t : ℕ} {A : List ℕ} (hk : k ≤ 31)
    (h : (pI b k (mat k p) A A.length t).testBit s = true) :
    ∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < b ↔ x.val < b) ∧
      ∀ i j, exb p s k i.val j.val = edgeBit c (g i).val (g j).val := by
  unfold pI at h
  rw [fc_eq, fc_eq, fc_eq, fc_eq] at h
  obtain ⟨h1, h2⟩ := condb h
  rw [one_bit, decide_eq_true_eq] at h2
  rw [h2, Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨hx, hf, hb⟩ := h1
  generalize Nat.mod (Nat.div t 2097152) 8192 = x at *
  generalize Nat.div (Nat.div t 2097152) 8192 = w at *
  have hx' : x < A.length := Nat.le_of_ble_eq_true hx
  obtain ⟨f, ff⟩ := okF_spec hf
  have hb' : ∀ i : Fin (k + 1), _ := fun i => (Bool.and_eq_true _ _).mp (allB_spec hb i.val i.isLt)
  refine ⟨g0 A x, ?_, Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective), ?_, ?_⟩
  · rw [g0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
    exact List.getElem_mem hx'
  · intro i
    change (f i).val < b ↔ _
    have := bq_eq (hb' i).1
    rw [ff i]
    constructor
    · intro h; exact Nat.le_of_ble_eq_true (this ▸ Nat.ble_eq_true_of_le h)
    · intro h; exact Nat.le_of_ble_eq_true (this.symm ▸ Nat.ble_eq_true_of_le h)
  · have key (i j : Fin (k + 1)) (lt : j.val < i.val) :
        exb p s k i.val j.val = edgeBit (g0 A x) (f i).val (f j).val := by
      rw [ex_eq (by omega) i.isLt lt, ff i, ff j]
      exact bq_eq (allB_spec (hb' i).2 j.val lt)
    intro i j
    change _ = edgeBit (g0 A x) (f i).val (f j).val
    rcases lt_trichotomy i.val j.val with lt | e | lt
    · rw [exb_symm, edgeBit_symm]
      exact key j i lt
    · rw [Fin.ext e, edgeBit_self]
      simp [exb]
    · exact key i j lt

private theorem pM_sound {b W k p s t : ℕ} (hb : b ≤ k) (hk : k ≤ 31)
    (h : (pM b W k (mat k p) (2 ^ b - 1) (2 ^ 32 - 2 ^ b) ((List.range k).map (fX k)) ((List.range k).map (fY k))
      ((List.range (b + 2)).map (fC (2 ^ b - 1) k)) ((List.range (k + 2)).map (fC (2 ^ 32 - 2 ^ b) k))
      t).testBit s = true)
    (ord : ∀ i j, i < j → j < k → (i < b ↔ j < b) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true)
    (key : ∀ v, b ≤ v → v < k → s.testBit v = false → ky b W s.testBit k ≤ ky b W (edgeBit p v) k)
    (mx : ∀ i j, i ≤ k → j ≤ k → i ≠ j → ¬ (i < b ∧ j < b) → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) : False := by
  unfold pM at h
  rw [fc_eq, fc_eq, fc_eq] at h
  generalize Nat.mod t 4 = a at *
  generalize Nat.mod (Nat.div t 4) 32 = i at *
  generalize Nat.div (Nat.div t 4) 32 = j at *
  obtain ⟨hi, h⟩ := condb h
  replace hi : i < k := Nat.le_of_ble_eq_true hi
  have xx : ∀ {u}, (g0 ((List.range k).map (fX k)) u).testBit s = true → s.testBit u = true := fun h =>
    ((fX_bit k _ (g0_spec h).1 s).mp (g0_spec h).2).2
  have yy : ∀ {u}, (g0 ((List.range k).map (fY k)) u).testBit s = true → s.testBit u = false := fun h =>
    fY_bit (g0_spec h).1 (g0_spec h).2
  have old : ∀ {u v}, u < k → v < k →
      exb p s k u v = (edgeBit p u v && !(s.testBit u && s.testBit v)) := by
    intro u v hu hv
    unfold exb
    by_cases e : u = v
    · subst e; simp [edgeBit_self]
    · rw [if_neg e, if_neg hu.ne, if_neg hv.ne]
  have new : ∀ {u}, u < k → exb p s k u k = s.testBit u := by
    intro u hu
    unfold exb
    rw [if_neg hu.ne, if_neg hu.ne, if_pos rfl]
  cases h0 : Nat.beq a 0 with
  | true =>
    rw [h0, cond_true] at h
    obtain ⟨c, h⟩ := condb h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    have hj : j < k := Nat.le_of_ble_eq_true c1
    have ne : i ≠ j := Nat.ne_of_beq_eq_false c2
    have nb : ¬ (i < b ∧ j < b) := fun ⟨u, v⟩ => by
      rw [Nat.ble_eq_true_of_le (show Nat.succ i ≤ b from u), Nat.ble_eq_true_of_le (show Nat.succ j ≤ b from v)] at c3
      exact Bool.noConfusion c3
    have no : edgeBit p i j = false := by
      rw [← mat_bit hi hj (by omega), ← tb_eq]; exact c4
    obtain ⟨h1, h2⟩ := landb h
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h2
    have si := xx h1
    have sj := yy h3
    obtain ⟨c, hc, e1, e2⟩ := mx i j hi.le hj.le ne nb (by rw [old hi hj, no]; rfl)
    rcases Nat.lt_or_eq_of_le hc with hc | rfl
    · rw [old hi hc, si, Bool.and_eq_true] at e1
      rw [old hj hc, Bool.and_eq_true] at e2
      have := h4 c (by simpa using hc) (by
        change (rr (mat k p) i &&& rr (mat k p) j).testBit c = true
        rw [Nat.testBit_and, rr_bit hi hc (by omega), rr_bit hj hc (by omega), e1.1, e2.1]; rfl)
      rw [xx this] at e1
      exact Bool.noConfusion e1.2
    · rw [new hj, sj] at e2
      exact Bool.noConfusion e2
  | false =>
  rw [h0, cond_false] at h
  cases h1 : Nat.beq a 1 with
  | true =>
    rw [h1, cond_true] at h
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h
    obtain ⟨c, hc, e1, e2⟩ := mx i k hi.le le_rfl hi.ne (by omega) (by rw [new hi]; exact yy h3)
    rcases Nat.lt_or_eq_of_le hc with hc | rfl
    · rw [old hi hc, Bool.and_eq_true] at e1
      rw [exb_symm, new hc] at e2
      have := yy (h4 c (by simpa using hc) (by rw [rr_bit hi hc (by omega)]; exact e1.1))
      rw [this] at e2
      exact Bool.noConfusion e2
    · simp [exb] at e2
  | false =>
  rw [h1, cond_false] at h
  cases h2 : Nat.beq a 2 with
  | true =>
    rw [h2, cond_true] at h
    obtain ⟨c, h⟩ := condb h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
    obtain ⟨c1, c2, c3⟩ := c
    have hj : i + 1 < k := Nat.le_of_ble_eq_true c1
    have nb : i + 1 ≠ b := Nat.ne_of_beq_eq_false c2
    have eq := Nat.eq_of_beq_eq_true c3
    obtain ⟨u, v⟩ := landb h
    have := ord i (i + 1) (by omega) hj (by omega) (fun c hc => by
      rw [← rr_bit hi hc (by omega), ← rr_bit hj hc (by omega), eq]) (xx u)
    rw [yy v] at this
    exact Bool.noConfusion this
  | false =>
  rw [h2, cond_false] at h
  obtain ⟨c, h⟩ := condb h
  rw [Bool.and_eq_true] at c
  have hbi : b ≤ i := Nat.le_of_ble_eq_true c.1
  have lt := Nat.le_of_ble_eq_true c.2
  rw [cr_eq, cr_eq] at lt
  obtain ⟨u, v⟩ := landb h
  obtain ⟨v, w⟩ := landb v
  have k1 := key i hbi hi (yy u)
  have k2 := (fC_spec _ _ _ _ (g0_spec v).2).2
  have k3 := (fC_spec _ _ _ _ (g0_spec w).2).2
  have r1 : ∀ M, cn M (rr (mat k p) i).testBit k = cn M (edgeBit p i) k := fun M =>
    cn_congr (fun c hc => rr_bit hi hc (by omega))
  rw [r1, r1] at lt
  unfold ky at k1
  have k4 := Nat.mul_le_mul_left W k2
  change W * cn (2 ^ b - 1) (edgeBit p i) k + cn (2 ^ 32 - 2 ^ b) (edgeBit p i) k + 1 ≤
    W * (j % 32) + j / 32 at lt
  change W * (j % 32) ≤ _ at k4
  change j / 32 ≤ _ at k3
  omega

private noncomputable def one (b W k M1 M2 : ℕ) (F : List (ℕ × ℕ)) (A : List ℕ) (len : ℕ) (X Y C D : List ℕ)
    (U : ℕ) (d : ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  fc (mat k d.1) (fun m => Nat.beq (Nat.lor (lorL (pE F k m X Y U) d.2.1)
    (Nat.lor (lorL (pM b W k m M1 M2 X Y C D) d.2.2.1) (lorL (pI b k m A len) d.2.2.2))) U)

/-- One check for a batch of parent graphs; the bit tables are shared. -/
private noncomputable def bat (b W : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) : Bool :=
  fc (Nat.sub (Nat.pow 2 b) 1) (fun M1 => fc (Nat.sub (Nat.pow 2 32) (Nat.pow 2 b)) (fun M2 =>
  mk (fX k) k (fun X => mk (fY k) k (fun Y => mk (fC M1 k) (Nat.add b 2) (fun C => mk (fC M2 k) (Nat.add k 2) (fun D =>
  fc (full k) (fun U => fc A.length (fun len =>
    List.rec (motive := fun _ => Bool) true (fun d _ ih => and (one b W k M1 M2 F A len X Y C D U d) ih) ds))))))))

private theorem bat_ok {b W k : ℕ} {F : List (ℕ × ℕ)} {A : List ℕ} (hb : b ≤ k) (hk : k ≤ 31)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) (h : bat b W F k A ds = true) :
    ∀ p ∈ ds.map (fun d => d.1), St b W F k A p := by
  unfold bat at h
  rw [fc_eq, fc_eq, mk_eq, mk_eq, mk_eq, mk_eq, fc_eq, fc_eq] at h
  induction ds with
  | nil => intro p hp; simp at hp
  | cons d ds ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    intro p hp
    rw [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro s hs ord key mx
      unfold one at h1
      rw [fc_eq] at h1
      have hU := congrArg (fun x => x.testBit s) (Nat.eq_of_beq_eq_true h1)
      rw [full_bit, decide_eq_true hs] at hU
      rcases lorb hU with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inl (pE_sound hk h)
      rcases lorb h with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact (pM_sound hb hk h ord key mx).elim
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inr (pI_sound hk h)
    · exact ih h2 p hp

private theorem st_append {b W k : ℕ} {F : List (ℕ × ℕ)} {A l m : List ℕ} (h : ∀ p ∈ l, St b W F k A p)
    (g : ∀ p ∈ m, St b W F k A p) : ∀ p ∈ l ++ m, St b W F k A p := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

private theorem cov_base (b B : ℕ) (F : List (ℕ × ℕ)) : Cov b B F b [B] := fun H hm =>
  ⟨B, by simp, Equiv.refl _, fun _ => Iff.rfl, fun x y => hm.1.bs x y x.isLt y.isLt⟩

private theorem gdQ {k c : ℕ} : (fun D : SimpleGraph (Fin k) => Gd 0 0 [(10, c)] D) = fun D =>
    (∀ x y z, D.Adj x y → D.Adj x z → D.Adj y z → False) ∧ ¬ Fit (10, c) D := by
  funext D
  refine propext ⟨fun h => ⟨h.tri, h.av _ (by simp)⟩, fun h => ⟨h.1, fun q hq => ?_, fun x _ hx => absurd hx (Nat.not_lt_zero _)⟩⟩
  rw [List.mem_singleton] at hq
  subst hq
  exact h.2

private def CovQ (c k : ℕ) (A : List ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin k), Maximal (fun D : SimpleGraph (Fin k) =>
    (∀ x y z, D.Adj x y → D.Adj x z → D.Adj y z → False) ∧ ¬ Fit (10, c) D) H →
    ∃ p ∈ A, ∃ e : Fin k ≃ Fin k, ∀ x y, H.Adj x y ↔ edgeBit p (e x).val (e y).val = true

private theorem covQ {k c : ℕ} {A : List ℕ} : CovQ c k A ↔ Cov 0 0 [(10, c)] k A := by
  unfold CovQ Cov
  rw [gdQ]
  constructor
  · intro h H hm
    obtain ⟨p, hp, e, he⟩ := h H hm
    exact ⟨p, hp, e, fun x => by simp, he⟩
  · intro h H hm
    obtain ⟨p, hp, e, _, he⟩ := h H hm
    exact ⟨p, hp, e, he⟩

set_option maxRecDepth 9999 in
private def TA : List ℕ := [0x7f83fc3fc7f9feffff0000000, 0x180000fff001f87e3f3f7ff8000, 0x1c001f000fc1f87e3f3f7ff8000, 0x1e000f000fc1f87e3f3f7ff8000, 0x1e00007c07df07c01f1f3effc00, 0x1f0007807800f83e1f1f3effc00, 0x18f038038000f83e1f1f3effc00, 0x180fb003001f07c01f1f3effc00, 0x1f80003c03c079e0f0f01e7bfc0, 0x1c079c01c03801e0f0f01e7bfc0, 0xc1fff000000007e3f3f7ff8000, 0x1300600087ef003fe01f3effc00, 0x13806000c3e7801ef0f01e7bfc0, 0x12386000fc207f000f0f1e7bfc0, 0x1207e000c3e78600f0f01e7bfc0, 0x1380600107df01c01f1f3effc00, 0x13c0600063f3801e0f70e07bfc0, 0x1270600107df06001f1f3effc00, 0x10f8600063f3831f8f00007bfc0, 0x11f0600087ef043e001f3effc00, 0x1c0000fdf03e007e3f3f7ff8000, 0x380700043d781e00ff01e7bfc0, 0x14c058007c33801e0f0f1e7bfc0, 0x143858007c3c001e0f0f1e7bfc0, 0x1407cc0103f801e0f0f01e7bfc0, 0x14c0580203c383e1f00f1e7bfc0, 0x11e0700031d9c670070771c1df8, 0x1183f00031d9c670c0c071c1df8, 0x1438580203cc03e1f00f1e7bfc0, 0x107c700031d9c670c7c70001df8, 0x1e00007cf81f07c01f1f3effc00, 0x70066011c00781ff00f1e7bfc0, 0x6606c010e00380ec7c771c1df8, 0x6186c003c007f800f0f1e7bfc0, 0x3c066011c10781e700f1e7bfc0, 0x170047020e003bf1f8070e39df8, 0x11e040e3c006398e070771c1df8, 0x12384e021c207f000f0f1e7bfc0, 0x3807000b808f83e1fe03effc00, 0x19e030030001f87e3f3f7ff8000, 0x14305800783c003e1f1f3effc00, 0x10787000f001f87e3f3f1e78000, 0x12704c023820fe001f1f3effc00, 0x1e000f00f001f87e3f3f7ff8000, 0x70066011c03801ff00f1e7bfc0, 0x6186c003c0607800f0f1e7bfc0, 0x700660083c07b1e7070e07bfc0, 0x6606c0031c03e0e383871c1df8, 0x6186c0103c07980f0f01e7bfc0, 0x5c0780023c07ae0700fe07bfc0, 0xf00780007c0fbc1e01f3effc00, 0x103c780007c0fbc1e01f3e39c00, 0x14381e0263f0001e0f70e07bfc0, 0x1f00007c07cf03c1e01f3effc00, 0xc0c5e0001cf00f078070e39df8, 0x819fc003000781ef0f01e7b300, 0x700670081c03b8e383871c1df8, 0x603e70081d00780383871c1df8, 0x66060e101c03e003f3f7ff8000, 0x780730041c03870c73871c1df8, 0x70c76001e03000fe0070e39df8, 0x70c760081c038c06078f039df8, 0x5e0730041c03c70073871c1df8, 0x7c05e021c00781e0f70e07bfc0, 0xf807c0003c079e0f0f01e7bfc0, 0x18039f027031c00e073871c1df8, 0x10cc601c1e03c0fe7f67ce00000, 0x6601c1ece003870c0c071c1df8, 0x14c0183f9c007b018070e07bfc0, 0x70051826000f83fe01f3effc00, 0x53051826000fc3f801f3effc00, 0x1f0007007001f87e3f3f7ff8000, 0xe002cc0c3c079e0c0c01e7bfc0, 0xc0c398181c03b01801f3effc00, 0xa182cc0c3e07980c0c01e7bfc0, 0x70061c1600c001ff00f1e7bfc0, 0x66060e1c018000ec7c771c1df8, 0x78068c13006001e0ff01e7bfc0, 0x5c061c16020041e700f1e7bfc0, 0xf005e0003cf80e0700f1e7bfc0, 0xc706381c038003e1f1f3effc00, 0x14c019c383c38301800f1e7bfc0, 0x1c701c01c038003e1f1f3effc00, 0x1f80fc01fc3f8fe0f0f1e00000, 0x186000fcc1de3f8e383871c0000, 0xcc047c003f3831f8f00007bfc0, 0x9e04ce001de3f8e000071c1df8, 0x9980fc330187e1e00001e7bfc0, 0x4f847c203f0031f8f00007bfc0, 0x70017c0e3cc781e7000007bfc0, 0x5801bc1c3e0780000f01e7bfc0, 0x16000fc1c3d879e000001e7bfc0, 0x7f0387f87c00000001f3effc00, 0x180001ffe003f8fe7f7ffe00000, 0x10f0780007c0f83e1f1f3effc00, 0x1c001e001fc3f8fe7f7ffe00000, 0x11c070001fc3f8fe7f7ffe00000, 0xff87fc7fcffbffff000000000, 0x7801c3efc0079e000001e7bfc0, 0x7c01fc383c38000000f1e7bfc0, 0x7381fc383cc0000000f1e7bfc0, 0xe0fff80000000001f1f3effc00, 0x8604c03000a3d7047b80fc1df8, 0x184c0c03000bc50e7887c039df8, 0x18438c03000a3d7047b881c1df8, 0x5404e03000b841e700f1e7bfc0, 0x6404e03000b841e700f1e7bfc0, 0x7004e03000f801e700f1e7bfc0, 0x8c04983000bc50f1807f039df8, 0x881cb03000f841f300c1e7bfc0, 0x84c4983000bc50f1887c039df8, 0x8704e03000ec44e58270e3e1f8, 0x9604e03000dc48e38470fc1df8, 0x18818b03000f841f300c1e7bfc0, 0x184c0983000bc50f1887c039df8, 0x5804cc30007841ec00f1e7bfc0, 0x6804cc30007841ec00f1e7bfc0, 0x86048e3000dc48f80470fc1df8, 0x84c481f000c3cf18078c039df8, 0x8704963000ec44f80270e3e1f8, 0x8e048e30007c60ec0380e39df8, 0x9c04c63000bc50e6007f039df8, 0x981ccc3000f841ec00c1e7bfc0, 0x94c4c63000bc50e6087c039df8, 0x6404bc3000b841f000f1e7bfc0, 0x94c49e3000bc50f0087c039df8, 0x943c91f000a3d7100b881c1df8, 0x919c83f00087de100f01e7b300, 0x807c3c300099d9933cc061b300, 0x8c1ccc3001a19788c0c81e0cde, 0x8b84f0300069e5813035860f1e, 0x1e00031cce1e0780070771c1df8, 0x1e00031cce183e0ec0c071c1df8, 0x9e0470f00099d98330c618331e, 0x1300e03800ac14e0727b03e1f8, 0x2a00e038009c10e470771c1df8, 0x18218e03800b811e0f0fe063fc0, 0x181c0e03800ac14e2727b1381f8, 0xb85302c0216026d3835860f1e, 0x2a05302c021c00ec78771c1df8, 0x2e05302c021c00ec70771c1df8, 0x6a05302c001c00ec78771c1df8, 0x901d0c23030620730cc679b31e, 0x88650c23030620733c0679b31e, 0xb8504ec0216180d3835860f1e, 0x2c05262c02038c0f8780e39df8, 0x28c5262c02038c0f8e00e39df8, 0x2e0510ec02460607333666331e, 0x3c05862602038c00778f039df8, 0x4c05262c02038c0f8780e39df8, 0x48c5262c02038c0f8e00e39df8, 0x4b050e2c0203980f8980e39df8, 0x5c05862602038c00778f039df8, 0xb01d40e3030606130cc679b31e, 0xb05302c006c63027074e3e1f8, 0xac50c2c00787800f071e3bdc0, 0x2b05302c006c43027074e3e1f8, 0x6805c02301181e00f0f1e7bfc0, 0x61850c2c00607800f0f1e7bfc0, 0x6a05302c00584600f0f1e7bfc0, 0x93050626003c3c198070e39df8, 0x1604633800d809e0f430783fc0, 0x1584783800c60e64313066331e, 0x14c46638003c30f0760c039df8, 0x15841b3800f003e0f1f1e98c00, 0x50c58626023000e071f3effc00, 0x55047838008c0ce47070ec61f8, 0x1f0007801e03c03e1f1f3e39c00, 0x941c6320c306387403061e0cde, 0x9584782033c00e64313066331e, 0x94c46621830c30f0760c039df8, 0x861c0f2c00787e00f0f1860cc0, 0x99858323031820603c01e7bfc0, 0x7049626022c44f80270e3e1f8, 0x5c49626022c44f80270f381f8, 0x47049626020c44f80270e3e1f8, 0x4e04cc23021841ec00f1e7bfc0, 0x5804cc23021841ec00f1e7bfc0, 0x5184cc23028041ec00f1e7bfc0, 0x54049c26023841f000f1e7bfc0, 0x5c049c26023841e000f1e7bfc0, 0xa8048e23021c40ec0f80e39df8, 0x128048e23021c40ec0f80e39df8, 0x126048e26021c40f80470fc1df8, 0x1301c028626004e07d84e3e1f8, 0x14184300c3d87fe000001e7bfc0, 0x561862982c000e071f26fcc00, 0x1581982832c00260373866331e, 0x1581832982c0026031f1efbc00, 0x1e018328c26020603301e7bfc0, 0x1430460181f03830181f3effc00, 0x2c14c28c26001f0fc01e3bdc0, 0x3c14628626004f27c04e381f8, 0x12c14c28c26001f07c01e3bdc0, 0x34014628623000f0760f039df8, 0xa8014c28c26001f0fc01e7bfc0, 0x2581983600360198c130698f1e, 0x981703c0029826ac0c2760f1e, 0x2981703c0029806ac0c2760f1e, 0x1e00041c31d1c1f0c7f80001df8, 0x3301703c002380e98380ec1df8, 0x8601703c002380eb8380fc1df8, 0xe002ce0ce0039f0c0c00e39df8, 0x3879c3dfc3f800000001e7bfc0, 0xa803c028000781ef0f01e7bfc0, 0x1819bc03c000781ef0f01e7b300, 0xb8604cf026065813035860f1e, 0xf06260d823060e98180e39df8, 0x4c1e10ccc2187184340e06331e, 0x4b060e0f024060e38180e39df8, 0x4b8604cf024065813035860f1e, 0x4e0601cf03001f038380e39df8, 0x5e0601cf0200670070771c1df8, 0xd01e40c3c21859930cc061b31e, 0xc86640c3c21859933c0061b31e, 0x16038f03ce060180070771c1df8, 0x2a043330c186418c3836180cde, 0x2a840cf03181c06f0a01e7b300, 0x2a843c3c0019846cc8c061b31e, 0xaa84cc003c79946c3831863300, 0x86640cfc000781ef0f0061b300, 0x10cc3801660c380e7860c039df8, 0x562861660c3c0e60608038dd8, 0x8cc1e1e01f300301860c039df8, 0x2161e03461300800707f038dd8, 0x10161e03461300c00707f038dd8, 0x140c1e03461300c00707f039df8, 0xb81f02f02098582c0c2618f1e, 0x2f01d82d820383098180e39df8, 0x11e0401f0e1e078038380e39df8, 0xa0c178278203c0187183039df8, 0xa8613c23c281c01c3301860cde, 0xa1c1f02f020380038380e39df8, 0x7e05f0201c1c07038070e39df8, 0x198013c23c281c18c33c1860cde, 0x190193c23c281c19c03c1860cde, 0x1c00061d81c3c3319860c039df8, 0x18018c3303198660c0c01e7bfc0, 0x140c061f81c303319860c039df8, 0x10198c3303d98660c0c01e7b300, 0xc0c3e01e003000e0778f039df8, 0xb003e02600380e00f0f1e7bfc0, 0x10781c005cd5e178438c066001e, 0x983b31f0e180600c0c071c1df8, 0x18c0318119d83930f8780e001f8, 0xce0271d81c1c3f1f8000001df8, 0x17826c1ec3060860343066331e, 0x33c67818630c30180070e39df8, 0xe3871c71c1f87e3f3871c0000, 0x1c0001e061fc003e1f78f039c00, 0x1e00003cc307878033331e7b300, 0xe002c1cc1c60670c0c071c1df8, 0xf00087c07c3c30f8078f039c00, 0xf8014cc0cc07818f0c01e7b300, 0xe0c119c19d03c01e01f3ec6000, 0x3f81fcfc1f87e00f0f1e00000, 0x1e00031cce01f87ec7c771c0000, 0x1660401cce01f87ec7c771c0000, 0x4c7c7c183f383018000007bfc0, 0xf81cc0dce5e0868c0c066001e, 0x2f01d80d9e7c00e98180e001f8, 0x9878fc33019866000001e7bfc0, 0xc0ae10c6030011f700fe063e80, 0xc0e610c6030011f700fe063cc0, 0x16061c06030011f300f607bfc0, 0x40aa20e4c3000e78c43e06321c, 0x422a1c2703001a72c135840f1c, 0x44a21c2703001a72c135060e1e, 0x4c425827030018f380760c1df8, 0xc28620c4330009fb0439903fc0, 0xc2a623040f0009fb04c8703ec0, 0xc26620c4c3000e78c43e00331e, 0x14161602663000f107600e38dd8, 0x1844218241f0018f38c060c1df8, 0x28a21c24730019123c0461b0de, 0x30a21c24730019123c0461b0de, 0x442a1c244f001a72cc05060f1c, 0x44a21c244f001a72cc05060e1e, 0x46221c244f001a72cc05040f1e, 0x482a1c244f001a72cc05860f1c, 0x1042a1c244f001a72cc05060f1c, 0x1082a1c244f001a72cc05860f1c, 0x130221c2473001b123c0461b0de, 0x1098223244f0003fe00c26fbc00, 0x48a27025330009fb0031f83ec0, 0x40ba6325330009fb0038783e00, 0x44aa60e50f000e78c30c06321c, 0x4a8260e50f0009fb00c9903fc0, 0x4aa26325330009fb0038703ec0, 0x4ca26325330009fb0038783ec0, 0x42aa53250f000e78c30e60321c, 0x42e25c250f0009fb00c9e03cc0, 0x44a250e533000f98330d000cde, 0x1848253250f000e78c30c60331e, 0x8c1d10e0c1a1e608c0ce06331e, 0x998540e300999e0c30c186331e, 0x10b0501ec0063f80381870c1df8, 0x114c618061f0c30f0760c0c61f8, 0x20aa20e0f300095b04f9980c80, 0x145819023c30011f308f007bfc0, 0x15422e23630014f50a701381f8, 0x780cc30c0a1d18438c066331e, 0x1c0c09807038008e98380ec1df8, 0xc0ae08c703800a6ac2c276421c, 0xc0e608c703800a6ac2c276401e, 0x108a608c703800a6ac28276421e, 0x1122608c703800a6a82c274431e, 0xc12604c703800b8a323391e01e, 0x1032604c703800b8a323381e01e, 0x11306070703800a68c2c2664c1e, 0xb80f0330089c58130c5860f1e, 0x2c00d8318083c300718cec61f8, 0x2e00cc30c0a1c18430c666331e, 0x18600cc30c0a1d18438c666331e, 0x3e0670081e1c00e383871c1df8, 0x5882b2862c00f1e0070438998, 0x30c02b2862c00c1e0070638dd8, 0x34802b2862c00d160070638dd8, 0x43082b2862c00f1e00706309d8, 0x1c0184c083260078f0cc0618cde, 0x56601c862c00f1e0070638dd8, 0x70c5e001e0f000e07070e39df8, 0xc60610c83218319b04307e0cde, 0xca0620c83218319b00381e0cde, 0x30a01b287260211c023461c0de, 0x161382a623023160070e38dd8, 0x1109a70290e062870c301f83f00, 0x1506070290e18287300c666331e, 0x4c82a0e90e062870c209983fc0, 0x1481c3c140e78419f00c061b31e, 0x9c0526201d4c40e601fc0ffc00, 0x98c526201d4c40e6087c0ffc00, 0x1980101e0e103c70c03f7ff8000, 0x26458281e6020fc0187081dd8, 0x8c4458281e6020fc01060c1df8, 0x115015423c3800464c8c061b31e, 0x2380cca0e81cc01c9cc0c3018, 0xa884b0a628c4c00782c030d98, 0x2a860c0703801404f0f1f03fc0, 0x1198403f30198660c0c01e7bfc0, 0xc088950c336001e03c36103e80, 0x650780021c0fa80781fb039c00, 0x1018a130b83c004e0758301a198, 0x54c278207e000ce671f0ec6000, 0x10c1015580ce1a18f0301843e80, 0x618130dc31e000003031863fc0, 0x1a010854f0321918080f6183e80, 0x1a100854f0321918080f6183e80, 0x618600d03060600c3c31863fc0, 0x1560503210c980e6334f1e03300, 0x89830d80ec18e18c60606331e, 0x18818331832c6087b0400783fc0, 0x180882b19823c00f98678600198, 0x11e000ff3e183e0e38380e38000, 0x11e040f070f66266330c618001e, 0x107c301ff001c0703f3f0e38000, 0xb830cc0ca7d664cb01983200, 0x61814ce8f081c18c3cc618001e, 0x180a030cc0ca7d664cb01983200, 0xc3981ca7eb39316018c0c6000, 0x703d8e071cfc381c0000001df8, 0x2c39c1cd9e4f8c09818c0c6000, 0x1c0510150c26060053ac2760f0c, 0x60560150c06060053ac2760f0c, 0x250b05308c6060053ac256421e, 0x1050b05308c6060053ac256421e, 0x60c309708c6060053ac276411c, 0xa0c309608c6060053ac276411c, 0x180c309708c6060053ac276411c, 0x1028d030a827060058873031d98, 0x428c1150c2466006c93c010f1c, 0x490861508e466006c12c09c31c, 0x245109508e466006c93c09c30c, 0x942109508e466006893c09c31c, 0x1045109508e466006c93c09c30c, 0x1085109508e466006c91c09c30c, 0x1421109508e466006c93c08c31c, 0x108491910b241e006394c0c40d6, 0x1084a1910b241e006394c0c40d6, 0x848a0950b24c6007887c038998, 0x114420950b24c6007087c0389d8, 0x94828910b24c6004887c038dd8, 0x1220a8910b24c6005887c030dd8, 0x822a0552c2706006c931890e1c, 0x12128a4128e49e0043ac816431c, 0x2488a912b24e60058a3811c09e, 0x12088a912b24e60058a3811c09e, 0x12148a112b24e60058a3811c0d6, 0x1948058308061e1843831863fc0, 0x222c543800199100f0f6713300, 0x602c5538001c1840f0b7940cc0, 0x850c5538001e1860f0b39408c0, 0x8d045538001e1860f0b3940cc0, 0x1805128515207e003cc339408c0, 0x1884128515207e003cc339408c0, 0x1920300c454a66608c808780c9c, 0x15401054650b878013035060e1c, 0x54210d0650b878013035060e1e, 0x142108a70a10a487800fe061ac0, 0x4e016407410ac87800f4063e80, 0xe6130c3fd780780f330000000, 0xa18481442b0520b30c02760f0c]


private abbrev Ds := List (ℕ × List ℕ × List ℕ × List ℕ)

private abbrev mp (l : Ds) : List ℕ := l.map (fun d => d.1)

private theorem s0 : Cov 0 0 [(10, 17635291972269)] 0 [0] := cov_base _ _ _

set_option maxRecDepth 9999 in
private def da_0_0 : Ds := [
(0,[],[],[0])]

set_option maxRecDepth 9999 in
private def da_1_0 : Ds := [
(0,[],[1],[0x8000000001])]

set_option maxRecDepth 9999 in
private def da_2_0 : Ds := [
(1,[],[1],[0x100800000001,0x110000000002,0x208000000003])]

set_option maxRecDepth 9999 in
private def da_3_0 : Ds := [
(6,[],[2,5,8199],[0x6208000000003,0x4308000200004,0x6208000200007])]

set_option maxRecDepth 9999 in
private def da_4_0 : Ds := [
(30,[],[10,2,13,12303,12295,5],[0x82020c00000003,0x106208000200005,0x8830800000000c,0x10620800040000f]),
(56,[],[8203,6,1,8195,9],[0x106208000000007,0xc8208000400008,0x10620800040000f])]

set_option maxRecDepth 9999 in
private def da_5_0 : Ds := [
(504,[],[14,2,6,12299,9,16403,17],[0x2906208000000007,0x2906100800200009,0x1948208000400018,0x290620800060001f]),
(348,[],[12307,12291,17,400,128,13,256,9,1],[0x940220c00200003,0x80a410c00200005,0x94830080020000c,0x90a018800200012,0x906228000200018,0x290620800060001f]),
(960,[],[8207,10,6,2,13],[0x290620800040000f,0x2146208000600010,0x290620800060001f])]

set_option maxRecDepth 9999 in
private def da_6_0 : Ds := [
(7672,[],[18,14,2,6,16407,21,9,16395],[0x31040629000000007,0x6188a101000200009,0x5188c40800020000b,0x52040311800200019,0x33148208000000038,0x6290620800040003f]),
(12760,[],[12311,2,12295,5,12299,21,16403,17,16399,13,9],[0x3118a40800060000c,0x23148308000800018,0x3214c208000600030,0x6290620800040003f]),
(16320,[],[12303,10,6,2,18,13,20503,21],[0x6290620800000000f,0x62904100c00800011,0x43146208000a00030,0x6290620800040003f]),
(31744,[],[8211,14,10,6,13,8195],[0x62906208000a0001f,0x53106208000400020,0x6290620800040003f])]

set_option maxRecDepth 9999 in
private def da_7_0 : Ds := [
(507840,[],[22,18,10,6,2,16399,13,20507,25],[0xe6290620800000000f,0xe41984101400200011,0xe52186208000400013,0xa620c4101c00200031,0x873146208000600070,0xe6290620800080007f]),
(1576734,[],[12315,10,2,16399,13,16391,5,25,16407,408,532,21,17],[0xa43986208000a00030,0x6611c2029000400043,0xe62906208000c00045,0x66388a40800040004c,0xe6290620800080007f]),
(2064384,[],[8215,18,14,10,6,2,21],[0xe62906208000e0003f,0xc72906208000800040,0xe6290620800080007f]),
(638720,[],[12303,10,12295,2,13,16411,5,20503,25,512,21,17],[0x473142020c01000030,0x4531c8308001000060,0xe6290620800080007f]),
(802240,[],[12315,12303,664,25,268,6,9,2,13,20499,21],[0x83298e208001000018,0x673148208001200030,0x873146208001000060,0xe6290620800080007f]),
(1047552,[],[12307,14,10,6,2,9,22,24603,25],[0xe6290620800060001f,0xe628c4101001200021,0xa73106208000e00060,0xe6290620800080007f])]

set_option maxRecDepth 9999 in
private def da_8_0 : Ds := [
(31965120,[],[26,22,18,10,6,2,20511,29,20495,13],[0x1062081073140000000f,0x20a419c4101800200011,0x204101cc520c00400013,0x1ca41a0c208000200017,0x20c520c4101c00400031,0x20e62906208000600033,0x1cc2080a41a000200071,0x110731462080000000f0,0x20e629062080008000ff]),
(201581048,[],[12319,16407,540,14,6,2,17,16395,9,29,20507,25,21,284],[0x18a83906208000a00060,0x20e62906100800c00089,0x19072906208000e00098,0x20e629062080008000ff]),
(140918720,[],[16415,2,16391,18,10,13,16399,5,29,20503,21,25,412,768,904],[0x20e62906208001000015,0x14883982018800600043,0x15033102011c00c00051,0x90720c2031400e00070,0x1504398620800060008c,0x14683104708000c00094,0x8e820cc508000e000b0,0x20e629062080008000ff]),
(66059264,[],[16403,14,10,6,2,26,22,17,24607,29],[0x20e6290620800000001f,0x20a438c4101801200021,0x20833882031400e00023,0x18e520c4102001200061,0x150731062080014000e0,0x20e629062080008000ff]),
(266338304,[],[8219,22,18,14,10,6,2,25],[0x20e6290620800160007f,0x1d062906208000800080,0x20e629062080008000ff]),
(108920862,[],[12311,18,16399,10,21,16391,2,13,5,20511,768,29,25],[0x907080c520c018000c0,0x20e629062080008000ff]),
(146280220,[],[16415,16387,412,512,29,13,780,656,25,21,9,276,1,152,17,5,648,900],[0x5072980220c00c00013,0x8640a00639401000015,0x864404e501801000025,0x5073148300800c0002c,0xd023142039001000031,0xd02298e408001000034,0x4a30204731000c00043,0x4042890638c00c00045,0x825181073100100004a,0x4a3400c411c00c0004c,0x4a2418e32000100008a,0x4c2410a019c00c00092,0x46521cc810000c000a8,0x48030d0538800c000b0,0x90619c20290010000c2,0x90638ca4080010000c8,0x20e629062080008000ff]),
(134184960,[],[12311,18,14,10,6,2,26,21,28703,29],[0x20e6290620800140003f,0x20e620c4101401a00041,0x190729062080016000c0,0x20e629062080008000ff]),
(118463488,[],[12307,14,12299,6,2,9,16415,17,24603,29,20503,25,21],[0xd073148208001c00060,0x15073106208001e000c0,0x20e629062080008000ff]),
(101694464,[],[12319,12307,796,400,29,10,13,6,2,25,24599,17],[0x14863a06208001c00030,0x11073146208001a00060,0x15073106208001c000c0,0x20e629062080008000ff])]

set_option maxRecDepth 9999 in
private def da_9_0 : Ds := [
(8387558400,[],[30,26,22,2,6,10,14,20499,17,24611,33],[0x4a0e6290620800000001f,0x498a440c4101c00200021,0x494834082039800400023,0x4148349cc208000400027,0x49cc520c4102000600061,0x4a0e62882020c00800063,0x3a0c520c41024002000e1,0x2a5073106208000a001e0,0x4a0e62906208000c001ff]),
(51556130296,[],[12323,18,14,20503,6,2,288,9,20511,21,672,776,33,29,25],[0x399282906208000e000c0,0x3a4c81040520c00400107,0x4a0e6188a101001000109,0x4a0e6188a40800120010b,0x4a0c72040311401200119,0x3a5062906208000400138,0x4a0e62906208000c001ff]),
(41003752952,[],[16419,16415,800,22,14,6,2,25,284,33,17,9,29,20499,1044,908],[0x4a0e62906100801400029,0x2a0c311d2101001200089,0x20d262a0e208000800098,0x2990748c4101001200121,0x22468398a208000800160,0x4a0e62906208000c001ff]),
(13722170112,[],[16407,18,16391,2,26,10,21,20511,5,29,13,20495,33,144,20515,640],[0x4a0e62906208001600033,0x4a0e6080a418801800045,0x4a0a4188e608001800054,0x12507080c520c01a0010c,0x4a0e6188a408001c00144,0x124c520d0708001a001c0,0x4a0e62906208000c001ff]),
(68451041280,[],[8223,26,22,18,14,10,6,2,29],[0x4a0e62906208001e000ff,0x424e62906208000c00100,0x4a0e62906208000c001ff]),
(27900510712,[],[12315,22,16395,6,2,25,20511,17,532,14,9,24611,33,29],[0x2a50419cc208002000180,0x4a0e62906208000c001ff]),
(37782544856,[],[16419,16415,2,16391,5,16407,33,29,540,17,276,13,25,21,9,392,160,780,156,1040,1024],[0x10cc5491070800180002c,0x4a0e6290620800220004c,0x125073148308002400058,0x1a4483948608001800064,0x49d03110c508002200068,0x80c54910718801c0008c,0x4a0e62906208002600091,0x1a507118a408002800098,0x41d2400cc508802600111,0x1a125218e208002800150,0x9808390a918801c00160,0x41c4448cc508002200190,0x4a0e62906208000c001ff]),
(60145033720,[],[16419,16411,22,14,544,25,6,2,9,288,33,916,29,17,1024],[0x3888940cc101402200029,0x1a5073148208002a00098,0x3248341ca2080024000a8,0x20d28398a208001a000e0,0x4a0e3118a101002800109,0x2a50419cc208002c00118,0x4a0e62906208000c001ff]),
(5778062976,[],[16419,16387,928,768,33,29,412,25,1,536,17,13,9,160,5,20503,16395],[0x81263a06511001800015,0x4a0e62906208002e00026,0x3a0a93102218002e00029,0xa4083986229001800043,0x804438ca941802600051,0x88e6190092a002200070,0xa500398a41880180008c,0x2a08930c0708802600094,0x9c8219928014022000b0,0xa126380a32080180010a,0x90033890532402600142,0x90e61892041402200160,0x29068324e200402600188,0x988219d09280022001a0,0x4a0e62906208000c001ff]),
(51572654016,[],[12323,16411,672,18,10,6,2,16399,21,13,33,24607,29,25,416],[0x3992829062080030000c0,0x4a0e62904100c02400111,0x3a5062906208002a00130,0x4a0e62906208000c001ff]),
(17045618688,[],[16407,18,14,10,6,2,30,26,21,33,28707],[0x4a0e62906208000a0003f,0x498a820c4101c03200041,0x494881882039802a00043,0x3a0c520c41024032000c1,0x3250729062080034001c0,0x4a0e62906208000c001ff]),
(34357641216,[],[12315,22,18,14,10,6,2,30,25,32803,33],[0x4a0e6290620800340007f,0x4a0e520c4101803600081,0x3a5062906208001e00180,0x4a0e62906208000c001ff]),
(8538316800,[],[12299,6,2,16411,22,9,16403,14,25,17,24611,24607,33,29],[0x1a5073148208003800180,0x4a0e62906208000c001ff]),
(25902940160,[],[12323,12311,928,532,14,17,10,6,2,21,33,28699,29],[0x315283906208003a00060,0x2a50731062080036000c0,0x31d092906208003a00180,0x4a0e62906208000c001ff]),
(30197383168,[],[12311,18,12303,10,6,2,13,16419,21,28703,33,24603,29,25],[0x21d093146208003a000c0,0x325072906208003c00180,0x4a0e62906208000c001ff]),
(32344604672,[],[12311,18,14,12299,6,2,21,20515,9,780,33,28703,29,25],[0x1a5073148208003c000c0,0x19d091040629003c00180,0x4a0e62906208000c001ff])]

set_option maxRecDepth 9999 in
private def da_10_0 : Ds := [
(0x1f1f3effc00,[0x250730c4509000],[34,30,26,22,24615,2,6,10,14,37,17,24595],[0x520c41029283980000001f,0xa398a448c4102000200021,0xa18820498a441c00400023,0x918820520e629000400027,0x9398a4520620800020002f,0xa3148838c4102400400061,0xa290694082039800600063,0xa2906941cc208000800067,0x941cc520c41028004000e1,0xa39841014834a0008000e3,0x940c4101cc5228002001e1,0x55250731062080000003e0]),
(0x1800fe07bfc0,[0x250730c4509000],[12327,20511,804,22,18,10,6,2,25,20495,13,420,24611,37,33,29],[0x83a9262906208000a00180,0xa4a0e41984101400c00211,0xa4a0e52186208000e00213,0xa4a0e620c4101401000231,0x8524e62906208001200270]),
(0x1c00771c1df8,[0x250730c4509000],[16423,20515,292,6,2,14,18,9,26,672,37,29,21,1048,33,20511,1152],[0xa4a0e6188a101001400049,0x54a0ea20cc208001000148,0x9428e629062080008001c0,0x9520e62906208000600207,0x9518202910311c00e00209,0xa4a0a4188e60800160020b,0x7328624148102400e00219,0x8524e62906208001800238]),
(0x130c01e7bfc0,[0x250730c4509000],[16423,16419,932,26,18,10,6,2,416,29,13,21,37,33,24599,1176,1040],[0xa4a0e62904100c01a00051,0x92a8833204101c01000111,0x9428e62906208001c00130,0x9514c820c4101c01000241,0x9520a43986208001c002c0]),
(0x781f3e39c00,[0x250730c4509000],[16403,14,20519,780,22,30,17,2,6,25,292,33,9,37,24611,1180,532],[0x850c474840521801600039,0xa4a0e62906208001e00078,0xa4a0e3118a101002000089,0xa4a0e628c41010022000a1,0xa4a0e520c4101802400281,0x5525073106208002600380]),
(0x3f3f7ff8000,[0x250730c4509000],[20503,18,14,10,6,2,26,30,34,21,28711,37],[0xa4a0e6290620800000003f,0xa398a920c4102002800041,0xa314891882041c01200043,0xa290691040839801800047,0xa41cc520c4102402a000c1,0xa290e6188204a001c000c3,0x849cc520c41028028001c1,0x6525072906208002c003c0]),
(0x1ff000000000,[0x20060952419c40,0x4801984a29d00],[8227,30,26,22,18,14,10,6,2,33],[0xa4a0e62906208002e001ff]),
(0xc7f80001df8,[0x524418e200ca0],[12319,26,20503,18,14,6,2,21,20491,9,24615,1060,668,37,33,29],[0xa4a0a4188e1018030000c9,0x8524e62906208003200300]),
(0x130c02760f1e,[0x250730c4509000],[16423,16419,10,20495,2,20487,13,5,37,33,20511,796,164,25,17,672,29,21,420,416,512,1160,1152],[0x62a8874a02018802000070,0x62a8e442462080020000b0,0x65152821c20188020000d0,0x65150939062080020000e0,0xa4a0e62906208003400105,0x5228e64a06208003000130,0xa424a43986208003400205,0x55112839862080030002c0,0x6524e82142018801400303,0x8524a41006709803400305,0x652507290620800140030c]),
(0x123c0276431e,[0x250730c4509000],[16419,16407,10,20495,2,20487,13,5,33,25,768,37,920,544,148,17,1168,29,21,796,1032,640],[0xa4a0e629020188036000a1,0xa4a0e629020188038000c1,0x53990951062080020000e0,0xa3148941c6208003600114,0x1020c951ca418801600123,0xa4a0e62906208003a00125,0x552504398620800160012c,0xa3148941c6208003800214,0x34a8c71202029002400250,0x338909518a4080024002c0,0x54a8873202018802000310]),
(0x2c98c038dd8,[0x21250044721860],[16423,16419,16415,800,2,20487,33,37,25,29,17,412,21,13,5,9,20503,20499,256],[0x312886414e90800220002c,0xa4a0e62906208003c00031,0x4a0e6290620a803c00049,0x851523110c70800380008c,0x3509262a0e408002200098,0x8524a430c4708003800124,0x352448398a408002200160,0x34a88831ca208002200250,0x84a8e41984508003800290,0x849d461106508003800340]),
(0x33331e7b300,[0x524418e200ca0],[20519,34,26,20511,2,18,10,20503,37,21,29,13,5,416,144,928,664,136,384,1176,912,1160,640],[0x25242020d0731401e0000f,0x6080a45212718801600017,0x20814941c8331401e00033,0xa18928080e629003e00045,0xa188e62912808003e00054,0x70812a310a810c03600055,0x6291481882049c01600071,0x2525073142020c01e000f0,0x6520a40806249c0160010d,0xa4a0623982029003e00111,0xa398624a0a408003e00114,0x74a8202a0c410c03600115,0xa398a4080624a003e00141,0x73112a080432a003600145,0x74a8c410c202a003600151,0x710cc44a8a808003600154,0x65206249ca4080016001d0,0x241d49080c520c01e0030c,0x6189482912708001600344,0x241cc520d4908001e003c0]),
(0x540f7940cc0,[0xcc80900538920],[16423,16411,676,152,2,5,37,13,1044,21,384,400,9,17,20511,276,20499,25],[0x312928398a408004000054,0xa4a0e62906208004200098,0x74a14629062080042000a4,0x2525073148308004400130,0xa4a0e62906208004600150,0x35250731444080048001c0,0x34292231c8508004000228,0xa320e92144308004600320,0x33a50a2988208004800380]),
(0x1f78f039c00,[0x250730c4509000],[16403,14,16395,6,2,30,22,9,20515,17,25,512,24603,37,140,24615,33],[0xa498a838403110048000a1,0xa4a0e629062080044000a8,0x3525073148208004a00260,0xa4a0e62906208004c002a0,0x5525073106208004e00380]),
(0x1500f671b300,[0x250730c4509000],[16423,16399,10,16391,2,13,5,20511,25,17,512,33,784,29,21,676,408,776,24611,1180,136],[0x9520e62902018804600051,0x9520a43986208004600054,0x2525073142020c04c00130,0x5229283986208005000150,0xa4a0e629062080052001a0,0x2524c541c8308004c001c0,0x54994741062080040002a0,0x4524c541c6208004800320,0x4525073142018804800380]),
(0xffff0000000,[0xcc80900538920],[12319,26,22,18,14,10,6,2,34,29,36903,37],[0xa4a0e629062080054000ff,0xa4a0c520c4101c05600101,0x8524e62906208002e00300]),
(0x3ff80e38000,[0xcc80900538920],[12311,18,14,16395,6,2,21,24611,908,26,29,37,28711,33,9],[0x3525071040629005800300]),
(0x4c8cc01e1d8,[0x21250044721860],[16423,16419,16415,800,2,156,5,33,29,25,280,9,21,16407,37,17,20499,13,24591,160],[0x312928398a408005a0004c,0x2525073148308005c00058,0x3524483948608004600064,0x350887499050800520008c,0x151cc4020a918805a00098,0xa4a0e62906208005e00150,0x12140931d0a18804800160,0xa1a4483948608004200228,0x33a4c55208208004600290,0x1315472250018804800310]),
(0x118c01f83dc0,[0x524418e200ca0],[16423,16419,16411,672,6,2,9,16395,37,33,21,408,17,29,524,1152,1024,292,24607,288,1172],[0x321cca2a50208004400058,0xa4a0e62906208005c00098,0x35250731482080060000b0,0x450d28314e2080044000c8,0xa4248329cc208005c000d0,0x419cca2a50208004c00118,0x71206a3112101405e00121,0x452503398a208006200130,0x74088930d4101405e00221,0x44a8c53a062080062002a0,0x438d282994208004c002c0,0x940caa21cc208005c00320]),
(0x918cc03e198,[0x250730c4509000],[16423,16419,16407,16395,5,37,20511,33,788,156,9,1,21,29,16,20499,160,20495,25,17,13,664],[0x1389035188901405e00058,0x148087519051880460008c,0x102487520c219404600091,0x1494680188750805e00098,0xa4a0e62906208006400111,0x1114e41a0c052404600150,0x51a406520871040640020c,0x1288e41990950004600248]),
(0x1308c26fbc00,[0x250730c4509000],[16423,16403,804,400,10,13,2,17,16391,29,37,25,5,20515,160,33,904,24599,21,164,1152],[0x2198a441d4908004600034,0x93a0643154208005e000a4,0xa398882a42018805a000b0,0x25250731483080062000e0,0x1020e6524a418805000130,0x928d0621c2050805e00141,0x22a1263a82020c06200160,0x2394c820c2052404600241,0x149d0a30062290050002c0,0xa490c541c6208005a00340]),
(0x1c00f6183fc0,[0x250730c4509000],[16423,16415,26,1048,18,29,676,2,6,10,420,33,13,37,21,1152],[0x81954921c4101805c00051,0x4525073146208006600130,0x7514894186208006000150,0x5229283986208004a001c0,0xa4a0833984101406200211,0x6524a441c6208006800230]),
(0x138077ff8000,[0x21250044721860],[16407,18,14,16395,6,2,26,21,28703,9,37,29,20519,33,292,1036,1152],[0x9218a81894101c05a00049,0x54a0c720d4208006200148,0x35250731482080068001c0,0x5424c7104041a806200241,0x34a90710406290068002c0]),
(0x26158662680,[0x250730c4509000],[16423,16387,16419,928,33,668,29,21,384,9,17,16411,536,1,25,16395,37,13,5,128],[0x1381265206511004200015,0x101d264286520804200026,0x13a4085186229004200043,0x13a4682900251804200070,0x152500398a41880420008c,0x152126380a32080420010a,0x14a0a720d42300042001a0,0x14292601ca311004200209,0x1424a71914201804200290,0x14152419d4011804200340]),
(0xcff00003fc0,[0x524418e200ca0],[12319,26,16399,10,6,2,29,20515,21,664,18,13,28711,37,33],[0x6524a441c6208006a00300]),
(0x1801fc0ffc00,[0x20060952419c40],[12327,16415,804,22,16403,14,17,10,6,2,25,33,28707,37,29,548],[0x83a9262906208006c00180,0xa4a0e628c4101006000221,0x8524e62906208006600260]),
(0x7f7ffe00000,[0xcc80900538920],[16411,22,18,14,10,6,2,34,30,25,32807,37],[0xa4a0e62906208002c0007f,0xa3992520c4102006e00081,0xa315241882041c06600083,0x849cc520c4102806e00181,0x7525062906208005400380]),
(0xc07f7e00000,[0x524418e200ca0],[12327,12315,1060,664,18,21,14,10,6,2,37,33,32799,25],[0x73292829062080070000c0,0x6525072906208005600180,0x7425462906208007000300]),
(0x3fcf6180000,[0xcc80900538920],[12303,10,6,2,16415,26,13,16407,18,29,21,28711,28707,37,33],[0x4525073146208007200300]),
(0x9f7fc000000,[0xcc80900538920],[12315,22,12307,14,10,6,2,17,28711,25,896,37,32803,33,29],[0x7525062906208007400180,0x5525073106208007000300]),
(0xf07f1e00000,[0xcc80900538920],[12315,22,18,12303,10,6,2,25,20519,13,32803,37,24607,33,29],[0x4425473146208007400180,0x7525062906208007600300])]

set_option maxRecDepth 9999 in
private def da_11_0 : Ds := [
(0x7e3f3f7ff8000,[0x140820d4730440],[38,34,30,26,18,14,10,6,2,24599,21,28715,41],[0x16a4a0e6290620800000003f,0x168398aa20c4102400200041,0x1673148a188204a000400043,0x1631040a4a0e629000600047,0x1473148b4a0620800040004f,0x1673152820c41028008000c1,0x166291491882041c00a000c3,0x168399492906208000c000c7,0x14941cc520c4102c008001c1,0x16a498a41882041c00e001c3,0x12a41cc520c4102c002003c1,0xcb5250729062080010007c0]),
(0x6000ff01e7bfc0,[0x140820d4730440],[12331,26,22,18,24607,10,6,2,424,1184,29,13,24611,41,37,33],[0x1285a8e62906208001200300,0x12b42862080e62900040040f,0x16a4a0a419c4101801400411,0x16a4a04101cc520c01600413,0x16a4a0a419cc208001800417,0x16a424c520c4101c01600431,0x16a4a0e62906208001a00433,0x16a424c2080a419c01800471,0x12b520e629062080004004f0]),
(0x700700f1e7bfc0,[0x140820d4730440],[16427,20519,808,22,18,30,2,6,10,25,420,13,33,1180,41,37,24611,1296],[0x16a4a0e41984101401c00091,0xea4256520c4101801800281,0x1075a9262906208000e00380,0x14b390662a04102401600411,0x16a49cc52206208001e00413,0x16a498a820c4101c02000431,0x10b3a9262906208000a00470]),
(0x780070771c1df8,[0x140820d4730440],[20523,20519,34,26,928,18,14,6,2,37,29,680,9,41,21,24587,1176,1292,1280],[0x16a29128188e101802200049,0xea29109189660800220004b,0x16a2912838c4101802400059,0x16a4a0a4080c311c02200109,0x16a4a0a4080c71880240010b,0xea424a43040312c02200119,0x16a4a0e6188a101002600149,0x12b3a883104062a0020001c1,0x12b20cea3150208002000348,0x16a4a0e629062080028003c0,0x4b081492906839800c00407,0x14b290203992312001a00409,0x16a398a41892808002a0040b,0x16a290e64040312402a00419,0x4b5242041cc520c00c00438]),
(0x60ec0c071c1df8,[0x140820d4730440],[16423,34,20491,6,2,26,18,14,9,24599,21,37,1152,24607,41,288,1304,29],[0x16a29128188e101802c00049,0x16a4a0e620ca208002e00148,0x1285a8e62906208002800307,0x12a290620810732c02a00309,0x16a3152820ce208003000448,0x10b3994929062080032004c0]),
(0x31ff000007bfc0,[0x140820d4730440],[12323,30,20495,10,6,2,22,18,25,24603,13,28715,1192,800,41,37,33],[0x16a498a41a04101c03400191,0x12b520e62906208003600600]),
(0x4c18027b03e1f8,[0x140820d4730440],[16427,16423,20511,548,14,6,2,17,9,20491,41,37,552,33,25,664,24603,1280,1152,292,24611,1292],[0x128594ca3906208002e000e0,0x16a4a0e62906208003800160,0x12b428e53106208002e001a0,0x169518a839062080038001c0,0x16a4a0e62906100803a00209,0xc55a0ea4906208003400260,0x169518a83906100803a00409,0xcb2a9283906208003400580,0x12b518a31110101c03a00609,0x16a4a0e62906208003c00618]),
(0x487800fe063fc0,[0x140820d4730440],[16423,20523,20511,676,18,10,2,21,13,156,37,420,41,5,25,424,768,33,29,1288,24611,928,1168],[0x16a4a0e61882029003e00141,0x16a4a0e61882029004000181,0x16a4a0e629062080042001c0,0x16a4a0e62906208004400214,0x16a4a0e62906208004600215,0x16a4a0e6290620800480021c,0x16a4a0e6188a408004a00234,0xa44a16a080e618802a00243,0x16a4a0e62902018804c00251,0xeb524c82906208004e00270,0x16a4a0e62906208005000414,0xeb329282906208005200580,0x10a598e9080622900220060c,0x12a590462a06708004400614,0x16a4a0e62906208005400630]),
(0x4718027b1381f8,[0x140820d4730440],[16423,16407,20523,808,14,6,2,20491,17,9,37,33,532,41,25,1052,292,916,1152,21,1304,652],[0x16a4a0e629062080056000a8,0x16a4a0e62906208005800188,0x1064a8e55906208002e001a0,0x14b4a0e5110c100c04c00229,0xc55a9283906208005a00238,0x124518a858c4101c03e00241,0x16a4a0e628c4101005c00441,0xcb525072906208005e00540,0xc82a9275906208003000580,0x1454a0e65906208003800640]),
(0x7000f70e07bfc0,[0x140820d4730440],[16427,20515,30,1180,424,10,6,2,22,18,13,25,33,41,28699,37,1280],[0x14941d641984101403c00091,0x16a4a0e52186208006000290,0x1495a0e62906208006200380,0x16a498a41a04101c06400411,0x16a49cc52206208004e00413,0x16a498a820c4101c06600431,0x12b520e62906208006800470]),
(0xe1c0135860f1e,[0x140820d4730440],[16427,16423,20515,548,10,2,164,5,37,41,24591,33,29,13,25,656,21,936,17,1052,20507,1048],[0x16a4a0e62906208006a00045,0xa459cc85246208002c00070,0x16a4a0e62906208006c00094,0xab4a0ea3106208005c00160,0xab229283986208002c001c0,0x12b518a441c6208004000230,0x12a5a0e43146208004000580,0x10b524e62906208002600603,0x12a59040304a819c04600605,0xab525043986208006e0060c]),
(0x5073043e06331e,[0x140820d4730440],[20523,20519,18,20503,10,2,1040,21,804,156,37,928,5,41,896,33,29,1304,13,424,25,144,1288,1160],[0x16a4a0e62906208007000015,0x4a4a0e62146b00407000055,0x128595473106208002600093,0x16a4a0e62906208007200095,0x12b3a8413146801007200115,0x12b428a70806231002600131,0x8951905080623ac04a00181,0x16a4a0e62906208007400183,0x4951903080853ac04400185,0x6b52502398a408004e0018c,0x8a4a0c53ac6208004a00190,0x16a4a0e62902018807600191,0x4a4a0c33ac8508004400194,0x16951d0608062290074001b0,0xeb519282906208002a00243,0x16a4a0e6188a408007800244,0x16a4a0e6080a418807a00245,0xca3ad28290620800740024c,0xe65a9282906208007c00283,0xeb328830810512404c00285,0x4752d090808331405a0028c,0x16951d06080a418807800444,0xc752568080622900740044c,0x16951d06188a408007a00454,0xea5a4c80806229002a00470,0x4a3a1693148308005a0050c,0x68115275a8c408004c00514,0xeb325480806229007c00530,0x107525662906208006e0060c,0x10b524c72902018802400640,0xe4329691890508004800644]),
(0x780073871c1df8,[0x140820d4730440],[20523,20519,296,6,2,14,18,26,30,33,676,9,41,37,21,1176,1280,20515],[0x12a3040b2910311c05400049,0xea494881896608006e0004b,0xe650c4b4148102404200059,0x16a4a0a4188e101806e000c9,0x6b525073148208006800238,0xea498ab20d0208006600248,0xea498ab4106208006400258,0xeb524c520d0208005a002c8,0x1495948341cc208000c003c0,0x14b4882041cc520c00c00407,0xe95082020d062ac06600409,0xea5882020d0931405a0040b,0xe950820410662ac06400419,0x6a588203148941c06800438]),
(0xb130c01e3bdc0,[0x140820d4730440],[16427,16423,16419,932,6,2,20491,37,41,29,33,21,544,25,17,9,13,24603,24599,16399],[0x835a928398a208007e00058,0x16a4a0e62906100808000061,0x4a4a0e62906102c08000091,0x12b2a883320e208005800118,0x8b195274194208007e00130,0x12b514c820ce208005800248,0x8b28d0649d4208007e002c0,0x855a90931c6208007e004a0,0x12a59cc440ca208005800520,0x12a3ad03310a208005800680]),
(0x78030301e7bfc0,[0x140820d4730440],[16423,34,20523,928,26,18,37,680,10,6,2,29,21,20495,13,41,1176,1296],[0x16520d274184102807e00051,0x1255a8833204101c03800111,0x1673150a20c4102405a00341,0x16a4a0e629062080082003c0,0x14b314833a44102005e00411,0xcb2914941c6208008400430]),
(0xf0781f3e39c00,[0x140820d4730440],[20523,38,30,22,14,20499,6,2,1060,41,17,268,33,9,25,780,292,1308,532,1280,512],[0x14730c495840522007c00039,0xa41ad4941cc208008600078,0x10101d231296521807400089,0x12101d0312d462900740008b,0x1652292838c41018088000a1,0x1652292838c4608008a000a3,0xc1024e42a90312c078000a9,0x1262a90419d6208005a000e8,0x6941cc522d42080082001e0,0x10a58c474840521807400221,0x12b50c474040629007400223,0x16a49068398a208008c00228,0xc920c4852ce101404a00229,0x1662a0e41a92208008c00288,0xcb3a1431248101404a00289,0xca410a93840312c078002a1,0xea5a0c321522080056002a8,0x1275906a418a208005a003a0,0x1410256311cc522007c00681,0xa73250b5106208008600780]),
(0x1606c73860031e,[0x4a040d4239920],[16427,16411,16407,1192,10,408,21,2,13,5,164,29,37,17,25,24611,41,33,20511,148],[0xa45a9283986208008e000b0,0x16a4a0e62906208009000150,0x16a4a0e62906208009200290,0xab525043986208009400380,0xab525072186208009600700]),
(0x1606c1f1e98c00,[0x140820d4730440],[16427,16403,1064,400,10,13,2,20487,41,25,33,20519,17,648,21,29,37,5,24607,20507],[0xa45a92839862080098000b0,0x16a4a0e62902018809a000c1,0x4a4a0e6290201ac09a00121,0x16a4a0e62906208009c00290,0x4b525073142020c09e00380,0xa65a5474106208009800540,0x16449d053286208009c00700]),
(0x5803c4f1f80cc0,[0x140820d4730440],[16427,16399,10,20507,1064,13,18,20503,21,2,5,37,20487,29,33,25,920,41,400,168,1312,776,1280],[0x14b4a0e4188c5080092000c4,0x14b4a0e43146208009c000d0,0xe65a928290620800a0002c0,0x16a4a0e6188202900a200301,0x4b525073142020c0a400380,0x16a4a0e6188202900a600501,0xeb52506188a408009400700]),
(0x1f03f3f0e38000,[0x250730c4509000],[16407,18,14,20511,26,34,21,28711,6,2,29,20491,9,37,41,664,908],[0x16a4a062290e101809400109,0x16a4a0e61040419409e00141,0x16a4a0c51040419c0a400501,0x6b52507104062900a800700]),
(0x6001fe03effc00,[0x140820d4730440],[12331,20515,936,26,22,2,6,10,14,29,20499,17,552,41,37,33],[0x1285a8e6290620800aa00300,0x16a4a0a438c410180ac00421,0x14b41c834882031406400423,0xea4a0c520c4102c06000461,0x12b520e6290620800ae004e0]),
(0x4c1801f3effc00,[0x140820d4730440],[16427,16423,1064,30,22,804,41,14,10,6,2,33,25,20499,17,37,1308,1172],[0x16a4a0e628c410100b0000a1,0x14b3948648c4102006000221,0x1495a0e6290620800b200260,0x1475992520c4102006000481,0x14b498a8390620800b200580]),
(0xfe7f7ffe00000,[0x140820d4730440],[20507,22,18,14,10,6,2,30,34,38,25,32811,41],[0x16a4a0e6290620800100007f,0x1683994520c410240b400081,0x16731544188204a00ae00083,0x166291431040941c06800087,0x16941cc520c410280b600181,0x1662a0e4188205240b200183,0x12a41cc520c4102c0b400381,0xeb52506290620800b800780]),
(0x3ffff000000000,[0x1cc1120a41ac00,0x140820d4730440],[12323,30,26,22,18,14,10,6,2,41003],[0x16a4a0e6290620800ba001ff]),
(0x1e073bc066001e,[0x140820d4730440],[16407,18,20523,20511,10,20495,21,2,13,5,168,41,25,29,33,24615,400,37,1060,640,20507,424,1288],[0xe42a5630810a11807a00035,0xe65a928290620800bc000f0,0x1073256a2902018808e001c0,0x1074994b2906208008e002c0,0xeb524c82902018809600340,0xeb4a9062906208009600380,0x16a4a0e6080a41880be00405,0x4b52507080c520c0c000700]),
(0x38ff8000001df8,[0x140820d4730440],[12323,30,26,20503,18,14,33,20491,6,9,17,2,28715,1152,41,37],[0x6b508204a0e62900c200600]),
(0x20b30c02760f1c,[0x140820d4730440],[16427,16423,20515,20511,160,41,37,5,796,13,416,33,29,25,20503,21,17,532,1,9,292,8,680,920],[0x205a8e6208a91a00be00105,0x16a4a0e6290620800c40010a,0x2b028e64a0a41880be00130,0x16a4a0e6290620800c600205,0x169520e6100650900c600430,0x16a4a0e6290620800c80060a,0xa5a4e81106129804600642,0xa5a507208a618404600688,0x27200a958d0a11807a006c0,0xcb524e82142018806a00702,0xcb525072906208006a00708]),
(0x1492cc0311c0de,[0x140820d4730440],[16427,16419,20519,288,2,168,41,5,33,13,520,25,9,20511,17,424,29,21,37,796,20503,808,548,160,404],[0x2052d04394c91880a6000a4,0x16a4a0e6290620800ca000c4,0x2b38109518a41880a6002c0,0x8b525053986208007600503,0x16a4a0e6290620800cc00509,0xc051489104eb1a00cc00511,0x6b3984a4a0a408004800518])]

set_option maxRecDepth 9999 in
private def da_11_1 : Ds := [
(0x1892cc0311c0de,[0x182438c054a900],[16427,16419,16407,20519,2,20487,41,21,13,548,17,9,5,37,20511,25,33,24603,29,20495,160,1024],[0x14b4a0e6290620800ca000a4,0x6222d27514c808009c000c4,0x6a4ac87120c508009c00250,0x2b38109518a41880a2002c0,0x4b1a0c951ca408007a00528,0x1093a8a2598830800ca00610]),
(0x24b23c0276431c,[0x140820d4730440],[20523,20483,424,768,1036,920,13,41,544,1168,668,1284,29,292,9,8,148,33,37,17,25,5,21,1],[0x853082b3a80940c07200045,0x2a5a4e81140321804c00053,0x429cca4a02b10c07000055,0x471902b3280941404600063,0x1308ab4248a38c07000065,0x86289611814849c072000a2,0x86289611814849c070000a3,0x404a8c140c853ac046000a5,0x8102126194e25a8070000aa,0x2b52507300a418804c000ac,0x8850163088a63a4072000c1,0x8850163088a63a4070000c3,0x140090e53212b1880cc000c5,0x8a4006b49447304072000e0,0x143424a23900132c0cc000e1,0xa341d444880132c0cc000e2,0x8a4006b49447304070000e4,0x2b3980a4a06229004c00113,0x400a069518eb21404600115,0x8608c0512d2752007200118,0x8130ca04256a3880700011a,0x628c8112d4849c0700011c,0x23014e24256a31004c00123,0x20391632894849804c00125,0x410212329cc45a80460012a,0x275994020d0512404c0012c,0x8559d461050302407200205,0x82199072a54b00407200214,0xa852c03390291180cc00215,0x71944922d0a0980700021c,0x14938c2b418052080cc00245,0x4a5a4e80146121804600251,0x82199072a54b00407000254,0x452505398430ac07000285,0x2a408ab49c8600c04c0028c,0x82395233200152c070002c1,0x4a400ab49c86184046002c4,0x8559d461050302407000305,0x4932c80504a819c0460030c,0x8a5a4a800cc111c07200310,0x8a5a4a800cc111c07000311,0x1482ac03488272180cc00314,0x14659524008e11a00cc00318,0x834054231d654800720040a,0x834054231d654800700041a,0x8b29cca4a02018807200422,0x1450182858ce91100cc0042a,0x2850965190e032404c00452,0xa224a8588c119c07000462,0x3119072a5445840700048a,0x14b4a0e62902010c0cc004a2,0x4b5250730ca4080046004a8,0x4520cc80a92059c046004c2,0x87114695810a098070004e0,0x8b525053986208007200508,0xaa0182858d272080cc0050a,0x4b3986a4a02029004600512,0x14b3148941c430800cc00518,0x8b29cca4a02018807000522,0x8b525053986208007000528,0x45405441996748004600618,0x2540d440196748804c00650,0x2828c8a12cc938004c00688,0x24281063a54b10c04c006c0,0xa42c444946730407000708,0x852c8208ca63a407000710]),
(0x622c98c038998,[0x140820d4730440],[16427,16423,16419,16415,800,33,37,28,1,29,9,256,41,20503,5,20499,25,136,392,21,17,13],[0x2202886414e91ac09a0002c,0x201288641cab1a409a00031,0x22501262a0e41ac09a00098,0x2b52408398a418809a00160,0x2b4a88831ca018809a00250,0x295a888314e218009a00448]),
(0x2a0f0a0061b31e,[0x140820d4730440],[16427,16419,936,160,2,10,5,412,33,13,41,29,512,21,25,17,20519,20507,37,640],[0x2032d2a3a0a418808a00150,0xca595074906208009000260,0x16a315074906208009000290,0x2b3014941ca418808a004a0]),
(0x66f0ac0678300,[0x140820d4730440],[16407,16399,10,16391,2,13,5,20523,21,1064,17,33,904,25,41,29,512,20519,24603],[0x4b525073142020c0ce00150,0x16a4a0e6290620800d000260,0x12a5a0e6290620800d000290,0x4952ca7320830800ce004c0,0x16a4a0e6290620800d200540,0xab52507218620800d400700]),
(0x130540f4940cc0,[0x4a040d4239920],[16427,16423,16415,680,2,156,5,41,9,21,20515,256,13,17,392,33,16411,37,29,25],[0x6b12928398a40800d000054,0x625a909398850800d000098,0x4b52507314830800d600130,0x694296231c850800d000228,0x694188551d620800d000380,0x684a84b31ca40800d000424,0x68498a451c4b0800d000540]),
(0x1501f78a039c00,[0x140820d4730440],[16427,16415,808,284,6,2,9,41,17,24615,25,512,532,21,13,20515,408,24599,29],[0x834a965399020800ce000a8,0x16a4a0e6290620800d600130,0x10a4ace6290620800d600148,0x6b52507314820800d800260,0x16a4a0e6290620800da002a0,0x8b5250730ca20800dc00380,0x8b4a8672a0c20800ce00450,0x1674a14530c820800da00640,0x8852566394620800dc00700]),
(0x2a0540f7940cc0,[0x4a040d4239920],[16427,16423,16399,16395,2,5,16391,37,13,776,21,9,676,1308,17,920,384,41,24611,33,29,25,400],[0x6b12928398a40800d200054,0x4b52507314830800da00130,0x625a928398a40800de00150,0x6b52507314440800e0001c0,0x16a4a0e6290620800e200320,0x6b52507314820800e400380]),
(0x1601f7c9818c00,[0x140820d4730440],[16427,16403,1192,144,2,5,384,10,13,41,37,24611,25,21,784,17,404,20511,668],[0x625a928398a40800d4000b0,0x1253110752c620800d000150,0x4b52507314830800dc00260,0x16a4a0e6290620800e0002a0,0x4b525073142020c0e600380,0x1674a145310620800e400640,0xab52507310620800e800700]),
(0x7ef0f01e78000,[0x250730c4509000],[16407,18,16399,10,6,2,34,26,13,20519,29,21,640,28703,41,37,400],[0x16a3992820c410140e600141,0x16a4a0e6290620800d800150,0x8b52507314620800ea004c0,0x16a4a0e6290620800ec00540,0xcb52507290620800ee00700]),
(0x5401f78b039c00,[0x140820d4730440],[16427,16403,14,16395,6,2,9,17,20515,21,652,29,37,916,25,808,512,284,896,1312],[0x14b498a8384031100e0000a1,0x14b4a0e6290620800da000a8,0x6b52507314820800ec00260,0xc55a928390620800f0002a0,0x16a4a0e6290620800f200340,0xab52507310620800f400380,0xca3ad09290620800ce00540,0xab51cc9410620800e600640,0xab52507310620800dc00700]),
(0x7ef8f80e38000,[0x250730c4509000],[16407,18,14,16395,6,2,34,21,24615,26,9,37,268,24607,41,29,640],[0x16a39928104041940dc00141,0x16a4a0e620ca20800dc00148,0x6b52507314820800ee004c0,0x16a4a0e6290620800f400540,0x6b41d49104062900ee00700]),
(0x7ec3b319e0000,[0x140820d4730440],[16407,18,16399,10,16391,2,21,37,20519,5,25,768,41,33,13,28715,29,24611,676,416,912,136],[0x16a4a0e6188202900de00141,0x16a39928188a40800de00144,0x89315075a8620800e000490,0x4b525073142020c0f0004c0,0x4b52507080c520c0f600540,0x8941cc55a8201880e000610,0x16a4a0e6290620800f800680,0x4b41d49314830800f000700]),
(0x341500f271b300,[0x140820d4730440],[16427,16423,16399,10,2,16391,13,5,20511,29,21,552,17,25,33,28707,41,20507,37,640,136],[0x4b525073142020c0f200130,0xab22928398620800f800150,0xa45a90931c620800f8001a0,0x4b524c541c830800f2001c0,0xab49947410620800d2002a0,0xa9598ea220620800d200450,0x169298ea220620800d000700]),
(0x1feffff0000000,[0x140820d4730440],[16415,26,22,18,14,10,6,2,38,34,29,41,36907],[0x16a4a0e6290620800b8000ff,0x1683a8c520c410240fa00101,0x169428a4188203980fc00103,0x12a41cc520c4102c0fa00301,0x10b524e6290620800ba00700]),
(0x300ff7f0000000,[0xc813140752c40,0x140820d4730440,0xc0a090c728960],[12331,12319,1192,796,22,18,25,14,10,6,36899],[]),
(0xff8f70e000000,[0x464580a7120c0,0x250730c4509000,0x4650088732160],[12303,10,6,2,16411,22,18,13,28711,1024,30],[]),
(0x461800fc09bf00,[0x140820d4730440],[16427,16423,1064,420,10,13,2,16391,37,29,33,17,16415,5,41,20507,25,28695,21,512,168,412],[0x4b525073142020c0fe00130,0x485256531c830800fe00160,0xab22927320620800de00190,0x623a169518a40800f800230,0x2b4980851c622900f800260,0xa92296831c201880de00540,0x27028cb4a0622900e800580]),
(0x13118c00f83dc0,[0x140820d4730440],[16427,16423,16419,932,6,2,288,9,37,29,808,13,28691,25,41,33,24599,17,292,16399],[0x834292b298e20800fe00098,0x6b5250731482080100000b0,0x8b50d28314e20800da000c8,0x8b19cca2a5020800f200118,0x8b41ca3499420800fe00130,0x16a4a0e629062080102002a0,0x8530d47425620800e6002c0,0x16450d28314e20800d600450,0x8851ccb494620800da00520,0x8732d05524620800e600620]),
(0x2a04c8cc01e1d8,[0x140820d4730440],[16427,16423,16415,16407,2,5,16391,29,9,788,280,37,160,21,13,20515,41,1300,24595,24591,33,25,17],[0x250248a5a0c71880de0004c,0x4b525073148308010200058,0x6b52448394860800e200064,0x255a4e8028c41880de00098,0x625a928398a408010400150,0x2b2140931d0a1880e000160,0x6b3a4c5520820800e200290,0x2b31547225001880e000310]),
(0x461801fc0fbc00,[0x140820d4730440],[16427,16423,16415,804,2,6,10,16399,13,41,37,25,540,21,33,656,1280,29,424,28707,420,1304],[0x8541d66524620800d8000b0,0x16a4a0e62906208010000130,0x8b525073146208010600160,0xab22927320620800d800190,0x1695148641c62080100001a0,0xa441d66524620800ec00230,0x103491672a84101810200241,0xab524883986208010800260,0x1091954722c4101810200441,0xaa59cc84906208010800540,0xa8229263ac620800ec00580,0x1492196541c6208010000640]),
(0x4c118277ef8000,[0x140820d4730440],[16427,16407,936,532,14,17,6,2,16395,21,33,41,29,9,20519,292,37,1036,28699,25,296,1280],[0x64398a942d420800da00068,0x148490a732c6208010200148,0x16839526510620800fe00160,0x6b5250731482080108001c0,0x834a0eb518a20800f000260,0x1672a9064840311010400281,0xab525073106208010a002c0,0x893a1462840312c0de00481,0x8a42567198a20800f600580,0x10a394c9590620800fe00680]),
(0x222918cc03e198,[0x140820d4730440],[16427,16423,16407,16395,5,20483,41,808,37,33,20515,29,25,13,392,21,17,1,9,128,20511,512],[0x221a4c55208b01c0e200058,0x2a018a75a1231100e200091,0x2259ca6020835240e200098,0x20514c91a0eb1100e200111,0x2b114e41a0c05240e200150]),
(0x7001f60c0ffc00,[0x140820d4730440],[16427,16419,30,1180,552,14,10,6,2,22,33,37,9,41,32795,25,1280],[0x12432d4540c4101c100000a1,0xab51cc9410620800fc00260,0x10b3154939062080106002a0,0xc55a928390620800ea00380,0x16a4948838c4101810800421,0xeb518a94106208010c00460]),
(0x4e00f7ffe00000,[0x140820d4730440],[16411,22,18,16399,10,6,2,30,13,32803,33,25,41,20523,37,424,1168,1280],[0x147299241a04102c0fe00091,0xca49d0522c6208010800290,0x8b525073146208010c00380,0x16a4a0e520c4101810a00481,0xeb525062906208010e00580]),
(0xfff00f1e00000,[0x250730c4509000,0x148132c6811c00],[12315,22,18,16399,10,6,2,25,24615,1040,30,33,41,37,13],[]),
(0x33fe00000ffc00,[0x250730c4509000],[12323,30,16403,14,10,6,2,33,20519,25,796,22,17,41,37],[0xeb518a94106208011000600]),
(0x6003fc07ff8000,[0x140820d4730440],[12331,16419,936,26,16407,18,21,14,10,6,2,29,41,37,33,680],[0x1285a8e62906208011200300,0x16a4a0e620c4101410600441,0xeb51928290620800fc004c0]),
(0x27effc00000000,[0xc812816641c40,0x866014e45a020,0x140820d4730440],[12319,26,12311,18,14,10,6,2,21,32811,36903,16419],[]),
(0xff9f60c000000,[0x8a831d6120060,0x140820d4730440,0xc870816641440],[12307,14,10,6,2,16419,30,17,16411,22,32811],[])]

set_option maxRecDepth 9999 in
private def da_11_2 : Ds := [
(0x23effe00000000,[0x10c83886502c20,0x140820d4730440],[12319,26,22,12307,14,10,6,2,29,28715,36903,20515,41,17],[]),
(0x3e0ff0f0000000,[0x4aa3006411d60,0x140820d4730440,0x2cc13900811460],[12319,26,22,18,12303,10,6,2,29,24619,13,36903,41,24611,37],[])]

set_option maxRecDepth 9999 in
private def da_12_0 : Ds := [
(0x1f87e3f3f7ff8000,[0xd223942852c00],[42,38,34,30,26,28719,2,6,10,14,18,45,28695,21],[0x18a41882062d4941c0000003f,0x3128398ab20c4102800200041,0x30831040b41cc552400400043,0x30831040b5250731400600047,0x2c831040c525073140040004f,0x2d28398ac510620800020005f,0x31073154920c4102c004000c1,0x30e62916a188204a0008000c3,0x30620816a4a0e629000a000c7,0x30e62916a4a06208000c000cf,0x314941cc520c4102c006001c1,0x3128398a4188205a800a001c3,0x316a4a0e62906208000e001c7,0x2d4941cc520c41030004003c1,0x312818820398a45a800c003c3,0x2d44188204a0e62b0002007c1,0x198b525072906208000000fc0]),
(0x30003fe01f3effc00,[0xd223942852c00],[12335,24615,1068,30,26,22,14,10,6,2,556,17,33,1316,45,41,37],[0x292c5a0e62906208001000600,0x316a498a440c4101c01200821,0x316a494834082039801400823,0x316a4948341cc208001600827,0x316a49cc520c4102001800861,0x316a4a0e62882020c01a00863,0x316a4a0c520c4101c01c008e1,0x298b4a0e62906208001e009e0]),
(0x38001ef0f01e7bfc0,[0xd223942852c00],[16431,24619,428,10,6,2,18,22,26,13,34,936,29,1312,37,45,41,24615,1408],[0x316a4a0a419c4101802000111,0x1d6a4b0c52206208001c00510,0x2d4c4a0e62906208000c00700,0x2d8a4a0e6290620800080080f,0x2d88398a41a84102401400811,0x316a41c41024c520c02200813,0x316a398a41a50208002400817,0x316a41cc520c4102402600831,0x316a4a0e62906208002800833,0x250c3994520c4102c01600871,0x298b4a0e62906208002a008f0]),
(0x2387000f0f1e7bfc0,[0xd223942852c00],[20527,20523,1196,34,30,22,18,10,6,2,37,424,45,25,13,41,1436,1296,24603],[0x316a315241a04101c02c00091,0x316a399252206208002e00093,0x316a3152820c4101c030000b1,0x2cec490662a04102803000191,0x2d0c10407324a41a801600411,0x256a104083b08331402600413,0x2d2c10408398a41a802400431,0x2d4c3148941c6208000a00470,0x2d8839922080a41a801600881,0x254b41d820808331402600883,0x2d8941cc2080a41a802400981,0x2d8a4a0e62906208000a00b80]),
(0x3801c01f1f3effc00,[0xd223942852c00],[16431,20523,940,26,22,34,14,10,6,2,29,552,17,37,1312,45,41,28711,1428],[0x316a4a0a438c4101803200121,0x2cec428c520c4102401c00501,0x2d4c4a0e62906208003400700,0x2d88290e650c4102401800821,0x2d8920cc55082041c02600823,0x316a3992520c4102003600861,0x2d8a4a0e629062080038008e0]),
(0x3c001e0f70e07bfc0,[0xd223942852c00],[20527,20515,30,1308,38,22,18,33,10,6,2,428,41,25,45,13,28699,1060,1424,1408],[0x31662a9241a04101c03a00091,0x2d8102503128e629002e00093,0x31662a92820c4101c03c000b1,0x316a498a41a04101c03e00211,0x316a49cc52206208004000213,0x1d69518a820c4103003e00231,0x316a4a0e41984101404200291,0x256a61cc520c4102002400381,0x2985221673246208003600690,0x316a4a0e62906208004400780,0x2d86290683a84102401a00811,0x2d8520407328624a002800813,0x3168398aa20c4102404600831,0x258b520e62906208004800870]),
(0x303870383f7ff8000,[0xd223942852c00],[20523,38,20491,6,2,30,26,18,14,9,24599,41,292,21,28707,45,33,1280,1420],[0x31673148a1892102004a00049,0x31673148a1892808004c0004b,0x29673148c48c4102004c00059,0x3167328a41892102004e000c9,0x316a498a820ce208005000248,0x316a49488188e101805200249,0x316a498a83906208005400258,0x1d69520c520d82080050002c8,0x316a4a0e62906208005600607,0x25683906a104062b004600641,0x218732d492906208000e00838,0x3168398aa20d2208005800848,0x3168398aa4906208005a00858,0x31683a8c520d2208005c008c8,0xd8b525073148208005e009c0]),
(0xf831f8f00007bfc0,[0xd223942852c00],[16419,30,24623,796,22,18,38,33,10,6,2,25,24591,13,41,1444,45,28715,1040],[0x3168398a41a84102406000191,0x29873040522d2818802800193,0x3168398aa20c41024062001b1,0x20ea4b16629062080044001f0,0x316a498a41a04101c06400211,0x316a4a0e520c4101806600281,0x316a49cc520c4102006800a01,0x258b520e62906208006a00e00]),
(0x3f8fe7f7ffe00000,[0xd223942852c00],[24603,22,18,14,10,6,2,42,38,34,30,25,32815,45],[0x316a4a0e6290620800000007f,0x31283996520c4102806c00081,0x3107315641882052401e00083,0x30e6291631040a4a002a00087,0x2ce62918a4a06208002a0008f,0x31073292520c4102c06e00181,0x30e62a504188205a803800183,0x30c522d431040941c04800187,0x2d4941cc520c4103006e00381,0x3128398a4188205a803400383,0x296941cc520c4103006c00781,0x1d8b525062906208007000f80]),
(0x187fe000001e7bfc0,[0xcab4988740820],[12327,34,24607,26,22,18,10,6,2,416,13,28719,29,1448,24591,45,41,37],[0x316a398a41a44102007200311,0x316a41c41024c520c07400313,0x314b41cc520c4102407400331,0x298b4a0e62906208007600c00]),
(0x26060047b80fc1df8,[0xd223942852c00],[16431,16427,24615,296,6,2,18,14,9,21,24599,45,300,41,920,680,24603,37,33,1420,1408,1024],[0x20ec3256a1040520c066001c0,0x20ec4994b29062080066002c0,0x21875a8c91040520c06600340,0x218752d262906208006600380,0x316a4a0e6188a101007800409,0x1ccc4a16a29062080072004c0,0x314b39928188a101007800809,0x1d865a9282906208007200b00,0x218b4a8c71040520c02000c07,0x298b398a41892102007800c09,0x316a4a0e6188a408007a00c0b,0x316a424c72040311407a00c19,0x218b524e62906208002000c38]),
(0x24c6007887c039df8,[0xd223942852c00],[16427,20527,20511,812,22,14,6,2,296,9,25,1068,41,1060,45,17,29,24595,33,1280,1428,908,24615],[0x316a4a0e4198a208007c00288,0x316a4a0e4198a208007e00308,0x316a4a0e62906208008000380,0x316a4a0e628c4101008200421,0x316a4a0e628c4408008400423,0x316a4a0e62906100808600429,0x316a4a0e520c4101808800461,0x316a4a0e3118a101008a00489,0x18ac4a9641a0e208006000498,0x2d8a4a0a43040311c07a00821,0x21875a9262906208007400b00,0x296c214e640c4102408200c21,0x256c3a144198a208003a00c60]),
(0x243e0047b881c1df8,[0xd223942852c00],[16427,16415,24623,812,1180,18,14,6,2,21,680,1060,9,45,33,41,24587,37,896,29,1432,1292],[0x28ec49566104041a007c00281,0x316a4a0e61040419408c00301,0x1d2852d862906208006600380,0x28ab31d8920d0208007c00448,0x1cc94316a1040520c02400487,0x28ec215660812312008a00489,0x316a4a0e6188a408008e0048b,0x2187598a448c4102808e00499,0x1d8b5192829062080024004b8,0x310732d4920ca208008c00848,0x1d6c424ca1040520c06800940,0x1d2652d882906208006800b00,0x1d6c3250a1040520c06600c40]),
(0x219e000ff01e7b300,[0xc414980a21d00],[16427,20503,18,20487,2,26,10,936,21,24611,5,29,13,45,424,1184,640,37,33,41,144,1060,1304,1288],[0x316a4a0a41882039809000301,0x316a42420398a418809000310,0x250c5a8e62906208009200433,0x316a4a0e6188a408009400444,0x316a4a0e6080a418809600445,0x316a4a0e6290620800980044c,0x316a424a4188e608009600454,0x316a42462080e6290098004c4,0x316a4a0e6188a408009a00844,0x25885a8e62906208009c00b00,0x216c4a862080a439804a00c0c,0x296c310e9188a808009400c44,0x216c524a43986208004a00cc0]),
(0x7070058270e3e1f8,[0xd223942852c00],[16431,16427,20519,808,664,14,556,45,37,21,6,2,17,29,24587,9,41,25,33,24611,24607,680,1180],[0x316a4a0e62906100809e00089,0x18ac3a12a59062080064000e0,0x316a4a0e628c410100a000141,0x2987599054906208008c002a0,0x19855a9283906208006400380,0x298b398a84906208007e00460,0x296c4a0a63906208007e00b00,0x298b390651190102408600c09,0x1d8b429262906208004200c18]),
(0x281d81300c1e7bfc0,[0xd223942852c00],[20527,20523,20519,26,932,18,10,2,424,29,37,41,160,1024,33,5,1296,1176,45,1416,21,13,24599,20515,684],[0x316a4a0e6290620800a200055,0x316a4a0e6188202900a400141,0x316a4a0e6290620800a600143,0x1d4c12065218204ac08600151,0x1d4c320a4188204ac088001c1,0x314b424a4080623980a400241,0x1d8a4192b0806229008800243,0x96a41d2c080a619008600245,0x314b42420188a43980a6002c1,0x250b530a43982018802e00303,0x28e562c890806232008400341,0x256862862080e629002e003c0,0x31285a820290e61880a400414,0x1c48530204ac6521808600415,0x1cc8530204aca41880880041c,0x31285a862080e62900a600434,0x40a5b0624a0a439802800503,0x1ca8530624ac2021808e00511,0x56c028a4398624a002800530,0x310952c62398a40800a400814,0x310952ca4398201880a60081c,0x1d06628622912b08008800834,0x1d02628861952b08008600854,0x58b50128188e629002800a0c,0x1d8a4152b1888608008e00a44,0x54062ce62912818802800ac0,0x258a5a0e62906208002e00c0c,0x296c29c20224c818808400c14,0x254c42c20188a439802e00c30]),
(0x24c4c11887c039df8,[0xd223942852c00],[20527,20523,20519,22,804,14,6,2,296,25,37,17,540,41,908,45,9,1172,29,1440,932,24611,33,1068,1408,1280],[0x316a4a0e6290610080a800029,0x316a4a0e6290620800aa0002b,0x316a4a0e6290610080ac000a9,0x20ec2a96931062080042000b8,0x96a4a0e530c810300a800129,0x29875904830ca10240ac00229,0x21875a8a41a4c208004200268,0x316a4a0e4198a20800ae00288,0x1d4c291010256311808400289,0x316a4a0e6290620800b000298,0x314b3a126290620800ae002a0,0x1d8a410a958403118084002a1,0x316a4a0e6290620800b2002a8,0x314b3a124198a20800b0002e0,0x28ec291610190312408e00489,0x18ac4a9641a0e208006200498,0x316a4a0e520c410180b400501,0x25885a8c3104072900a600503,0x316a4a0e3118a10100b600509,0x198b2a9283906208004600518,0x314b3a123114810180b400901,0x250c3296100c472900a600903,0x314b3a12628c410100b600921,0x196c4a8a41a0e208004600960,0x2987590a64040312408e00a21,0x19855a9283906208006200a60,0x258b520e62906208003c00d00,0x298b3a0c31148102408800d01]),
(0xe06608c0c07e0cde,[0xd223942852c00],[16431,20523,20519,936,172,2,18,21,10,37,684,45,796,5,41,13,29,33,1040,25,928,24591],[0x316a4a0e6080a41880b800105,0x1ccc5a928290620800ba001c0,0x316a4a0e6188a40800bc00244,0x298b39928188a4080090004c0,0x2d4c21927100612a00a200815,0x58b524083986229004000a03,0x2d4c19526080474100aa00a05,0x2d4c1952611c204100ac00a11,0x2d4c41927080622900a600a30,0x198b524e80806229005200c03,0x298b188c4080e92a009600c05,0x58b40149398a418804c00c0c]),
(0xa66608c808780cde,[0xd223942852c00],[16419,20527,1324,672,18,10,2,13,168,21,5,33,400,25,41,37,45,160,776,1168,24607,1424,1288],[0x316a4a0e6290620800be00115,0x1d4c194460812b2200aa00145,0x1ccc5a928290620800c00014c,0x316a4a0e6290620800c200183,0x212659d8a290620800c2002c0,0x1d8a314434ac202200aa00311,0x1d864292b188a40800c000330,0x1d8b51928290620800c400c80]),
(0xb878013035860f1e,[0xd223942852c00],[20527,20523,20519,10,2,552,1040,37,25,928,680,33,29,788,17,21,45,41,5,24591,13,1176,1444,544,1436,664,152,1196,940,416,1416,1288,1032,1408,1280,768],[0x316a4a0e6290620800c600045,0x2d8a29128100e30980be00065,0x8ea4aca6620201900ac00071,0x96a4a0e62906c0040c600095,0x316a39928214201880c600105,0x2d8a4a0a40082638c0be00115,0x8ea2992b430640800ac00134,0x316a4a0e6290620800c800145,0x148c5a928398620800ca00170,0x2d4c020444942638c0be00185,0x316a4a0e6290620800cc00194,0x256c22905398201880b6001d0,0x96a39928214011b00c600225,0x2d4c110082a4e30980be00245,0x316a39928214201880cc00261,0x94762d06494201900ac002c1,0x258b314ea410620800b600360,0x9474198b2a4640800ac00384,0x15843a8c85a4620800ca003c0,0x58b019493a06229005200413,0x316a4a0e6290620800ce00415,0x316a39928214201880ce00425,0x58b5240641ca41880520042c,0x316a4a0e6290620800d000430,0x316a4a0e6290201880d200431,0x316a39928214620800d200434,0x56c399090286229005200883,0x314b2a08649c620800ce00885,0x314b218a83a4201880ce00a05,0x56c424e6500a418805200a0c,0x314b2a08649c620800d000a80,0x314b2a08649c201880d200a81,0x314b218a83a4620800d200a84,0x158b51128398620800d400c03,0x316a4a0e6290620800d600c05,0x158b4a14431c201880d400c0c]),
(0x1e0780070771c1df8,[0xd223942852c00],[20527,42,34,24615,26,928,18,14,6,2,9,45,680,37,29,21,296,1176,1420,1408],[0x30e62916a189210200d800049,0x24e62914b189880800d80004b,0x30e61890a4948102c0c000059,0x30e65a8a4081031240d800109,0x30e642862081692900c00010b,0x24e652ca4404031300d800119,0x30a43a8c8189610240ca00149,0x24c55b107104041a8062001c1,0x24c541d6c20d4208006200348,0x20e662d49290620800da003c0,0x256c20cea315020800b000448,0x298b081061892521c0a600449,0x298b20ce9418a20800b000458,0x256c3a883104062a00b000501,0x298b3a483104083140b000503,0x298b41820290e31240a600509,0x316a4a0e6290620800dc00540,0x256c3a8a6104041a00ae00541,0x256c298ea20d020800ae00548,0x154920d8b1040839805600c07,0x3128290203996312809200c09,0x2c20399282918a18809200c0b,0x2c204a0e650c4523009200c19,0x154962c8341cc208005600c38]),
(0x3019e130cc061b31e,[0xd223942852c00,0x30832a560384c0],[20527,20519,1068,26,932,18,10,2,21,664,29,1312,912,37,45,1152,5,41,24591,13,144,1176,33,1416,1288],[0x316a4a020398a41880de00015,0x2d8a10528398650100ce00055,0x116a3a12c188202980b600071,0x116a4a02031cac10c0de00115,0x1ccb620204a86229005200213,0x316a4a020398a41880e000215,0x316a4a0e6188202900e200241,0x316a4a0e6290620800e400243,0x194b41c43080854b009600245,0x150a5912c31c2010c0d200251,0x194b41c20290624b0098002c1,0x192851c625b0202900a6002d0,0x98b4a82041c8331405c00503,0x316a4a062080e62900e600505,0x316a4a0e6290620800e80050c,0x250c5a8e6290620800ea00603,0x316a4a062080e62900ec00605,0x98b52507080c520c05a0060c,0x316a4a0a4188e60800ee00904,0x2d28530a4398620800c00090c,0x316a4a062398a40800f000914,0x258b428e6290620800f200930,0x214b624e6080a418804c00c0c,0x218b4a8203986229004e00d00,0x298b320a4080e918809800d04]),
(0xe00e6bc3c066001e,[0xd223942852c00,0x30892acc308800],[16431,16407,18,20511,1196,21,1316,45,144,2,5,10,41,37,24591,33,25,29,13,24611],[0x316a4a0e6080a41880f400105,0x1ccc5a928290620800f6001c0,0x316a4a0e6188a40800f800244,0x98b52507080c520c0fa00700,0x316a4a0e6290620800fc00e00]),
(0xb060ec08070c1df8,[0x31074ac4408c00,0xc414980a21d00,0x21664b04309000],[16431,16423,16419,1324,808,33,556,14,25,9,6,288,37,45,17,2,41,21,24607,29,544],[0x198b2a928390620800fe004c0])]

set_option maxRecDepth 9999 in
private def da_12_1 : Ds := [
(0x2c00cef8780e001f8,[0x2cc92b00410c20,0xd223942852c00],[16431,16411,22,20491,6,2,25,14,24595,9,17,41,28715,768,29,24615,796,916,556,24611,45,33,1420],[0x316a4a0e4198a208010000608,0x158b5250419cc208010200700,0x316a4a0e4198a208010400a08,0x298b4a0e6290620800fe00e00]),
(0xe3bf1f8000001df8,[0xc414980a21d00],[16419,30,26,20491,6,2,38,33,28715,18,14,9,21,24599,1024,45,152,41],[0x316a488203150419c0fa00209,0x3169418aa20ce20800fe00248,0x316a494833990208010200a08,0xd8b508204a0e629010600e00]),
(0xf01cf780730001f8,[0x19676144408c00,0xd223942852c00],[16411,22,20527,20511,556,14,25,6,2,17,20491,9,45,33,532,41,28715,768,1192,29,24611,300,1420],[0x24ca395810110312c0e600069,0x20ec5a92629062080108001e0,0x316a4a0e3118a101010a00809,0x158b5250419cc208010c00e00]),
(0x1c7fe00000007bfc0,[0x30e14a04601460,0xc414980a21d00],[12327,34,30,20495,10,6,2,37,28715,796,25,22,18,13,41],[]),
(0xb04c18007b03e1f8,[0x2d874a84408c00,0xc414980a21d00,0x2d81524e301040],[16431,16427,16423,1064,292,6,2,41,33,9,14,24595,17,37,29,21,20511,45,28699,25,296],[]),
(0x1064c18027b03e1d8,[0xd223942852c00],[16431,16427,20519,20511,548,2,45,20487,41,5,17,1052,37,33,25,13,24603,296,392,9,29,21,684,788,164],[0xc4c5a0e52194908010a0020c,0x316a4a0e62906208010e00211,0xd825a0ea498a408010a00260,0x316a4a0e6290620801100040c,0x314b4a0e3110c508011000860,0x316a4a0e62906208011200c11,0x316a4a0e62906208011400d10,0x526028e56110b1880e600d80,0x316a4a0e62906208011600e10]),
(0x30c0c18027b03e1f8,[0xd223942852c00],[16427,16423,20527,1068,676,37,788,41,296,6,9,14,2,45,33,25,17,28691,29,21,20511,804],[0x316a4a0e629062080118000a8,0x316a4a0e62906208011a00260,0x3169518a83906208011a00580,0x258b518a31110101c11400609,0x18ac5a9283906208011c00618,0x2d8a4a0e62906100811600809,0x19855a9283906208011e00860,0x316a4a0e62906208012000940,0x198b2a0ea4906208011e00980]),
(0xa84e18023981b31e,[0x2d27628a308800,0xd223942852c00],[16431,16423,20523,548,428,10,2,5,37,20487,13,17,45,24611,29,684,33,25,21,41,928,168,940,420],[0x316a4a0e62906208012200a05,0x316a4a0e62906208012400a0c,0x316a4a0e62906208012600a24]),
(0xc84e18023981b31e,[0xd223942852c00,0x31275a8a308800],[16431,16423,20523,548,1040,10,2,172,5,45,25,17,24591,21,33,13,784,41,37,29,24607,420,640,1160],[0x148b62927320620800fc00190,0x158b229283986208012800580,0x8eb32864414014b00ce00a05,0x19874a16a290201880f000a60]),
(0xe0487800f6063fc0,[0xd223942852c00],[16431,16423,20523,936,684,18,37,10,13,412,21,2,25,5,29,20487,45,41,33,172,768,28707,420],[0x1ccc5a9282906208012a001c0,0x1d683292c2902018812a00580,0x316a4a0e62902018812c00a11,0x31265a0ea2906208012c00a14,0x1d8b524c82906208012e00a30]),
(0x10a487800fe063ec0,[0xd223942852c00],[16431,20523,20519,20511,2,20487,41,5,768,25,45,21,684,296,33,17,1052,37,272,29,520,9,1324,13,420,1292,928,1172],[0xc4c5a928398a408013000214,0x316a4a0e62906208013200228,0x316a4a0e62906208013400414,0x316a4a0e62906208013600829,0x196728d8a111280800d200843,0x114c4a0e21982502c12200861,0x2d8a4a0e61882029012200941,0xd8b525073148208013800960,0x1c4b328640052c4140ce00981,0x25865a0ea2906208012c009c0,0x316a4a0e62906208013a00c28,0x98b52123290e608009600c88,0x316a4a0e62906208013c00d20,0xd8b12928398a408013e00d80,0x218a598e9188a40800b800e08,0x316a4a0e62906208014000e20]),
(0x10ac87800fe063e80,[0xd223942852c00],[20527,20523,20519,20511,676,28,37,17,512,41,9,428,45,29,928,5,296,1,25,768,13,1164,1432,1172,520,1412,172,33,21,552,1420,1292,1052,1296,896],[0x10cb51d282b0430040a200095,0x116651d2c2a0401840a2000c3,0x18871058a02d0928c0c6000d1,0x316a4a0e62906208014200115,0x316a4a0e62906208014400126,0x314b4a0e42986110014200143,0x16a4a0e620c222b011200151,0x54b4a0e32180513011400170,0x316a4a0e62906208014600181,0x258b428e6080a41880be00183,0x256c428e0098a32080be00185,0x258b42825188e02180c800186,0x24c51216c2280309c13600191,0x2cc53912c42803088136001c1,0x316a4a0e629062080148001d0,0x40641d4c4ac4419409600215,0x152208d0c5a8c03900c800226,0x30c43952b4280208c14600228,0x19203850c5a88228c0be0022a,0x18093850a5b08510c0be0022c,0x316a4a0e62906208014a00234,0x4c041d4b4b04321409600243,0x212500d8b128c43840d600251,0x314b4a0e42986110014a00262,0x58b52408398a418814c00270,0x316a4a0e62906208014e00414,0x905091403256c38c1420042c,0x1d865a08a188a908012200434,0x58b52500398a41880960048c,0x188a600470aca34240ce00494,0x1d4220d6c4180909412200514,0x56a4a0e62906203013c00530,0x30c43952b4280208c14a00584,0x316a4a0e62906208015000590,0x196c51d242a0611000a20060c,0x18eb10584029234140ce00614,0x2d4c4a0e52184118013600628,0x8eb328644142c02415000630,0x8a8091493016760c1420082a,0x314b4a0e42986110014e00842,0x1ccc5a0821a8a148012200862,0x56c52506380a32080960088a,0x19446004b09ca81a40ce008c2,0x1c4a20d664300149412200942,0x54b4a0e42986013013c00960,0x30863952a42c0110c14a00982,0x314b4a0e429861100150009c0,0x198b51d28290620800a200a0a,0x2d8a4a0e62144308013600a28,0x19671058a011281940ce00a42,0x967328654102062415000a60,0x1488119691b14700411200c28,0x216a60809194243980d600c88,0x4663912a42d8510011400d20,0x50601d4c4ac4419414c00d80,0x194b6004409c692a00c600e08,0x256a395864106208014800e20]),
(0x10e487800fe063cc0,[0xd223942852c00],[20527,20523,20519,10,20495,2,520,45,172,13,17,25,5,768,41,33,37,21,676,1052,1408,1288,936,424,29,928,1172,1324,1448,536,784,136],[0x118b525073146208013800170,0x14b430e60a48510c0be00185,0x316a4a0e629062080152001d0,0x148641d4c4ac620800980021c,0xc93850a62c8510c0be00225,0x316a4a0e62906208015400234,0x14c441d4b4b02018809800243,0x314b4a0e42982018815400261,0x158b524883986208015600270,0x314b404e6024a41880c2003a0,0x316a4a0e6290620801580041c,0x1d865a08a188a908012600434,0x158b52504398620800980048c,0x1d4220d6c418a908012600514,0x98b525073148308015a00530,0x30c43952b4286208015400584,0x314b4a0e42982018815800843,0x1ccc5a0821a8202a412600861,0x156c525063902018809800883,0x1c4a20d66430202a412600941,0x96c5250531c2020c15a00960,0x30863952a42c2018815400981,0x10e54194c4ac6208013800d20,0x150621d4c4ac6208015600d80,0x30c43952b4286208015200e20]),
(0x10e4878033998301e,[0xd223942852c00],[16403,20527,812,1296,680,10,2,5,152,17,41,29,13,24591,37,21,928,45,20519,144,520,24611,33,25,1448,676,1052,768],[0x192c5904509d0a00c13600095,0x2d8a4a0e6188a408014a00215,0x148c5a9283986208015c0021c,0x2d8a4a0e6188a408015400234,0x1d865a08a2a4620801240041c,0x316a4a0e62906208015e00434,0x1488599893a84308012600494,0x58b5212039862290098004b0,0x158b525073106208016000940]),
(0x12a499800fe01bec0,[0xd223942852c00],[20527,20523,20519,2,20487,5,428,37,24595,45,168,164,9,780,1152,284,13,904,1296,29,24599,41,1428,21,25,17,33,520,20511,1052,1280,928,1048],[0x316a4a0e62906208016200094,0x10c71058a02ca34240ce00095,0xd42610cb2a0e9080096000cc,0x316a4a0e629062080164000d4,0x316a4a0e62906208016600148,0x2c4951868214ec08012c0014c,0x158958c48310ea08011400154,0x316a4a0e62906208016800168,0x98b525073148308016a00170,0x18893a8a810d6c0800e000184,0x152b1b044320ea0800aa0018c,0x10a96096830cea08012600194,0x304951868214eb080166001c0,0x2ca95188810cec080126001c4,0x25862216a188e508015e001c8,0x304951868214eb080168001d0,0x250500d8b128e13100d600215,0x316a4a0e62906208016c00221,0x298b4a0e43146208015400223,0x298b4a0e43140218414a00229,0x62424253116a3b016c00231,0x5804a16a290e61880ec0024c,0xc4c5a928398a408016e00254,0x10624a8a74198b08014c00268,0xd8b52448398a408017000270,0x304951868214eb08016c00411,0x284959068298ec08015400413,0x316a4a0e62906208017200414,0x296960808198e409412200415,0x14811569218233b016c00431,0x284959008298ec18414a00491,0x2969608a8198e408012600494,0x316a4a0e62906208017400514,0x56921d8a3200518817000530,0x18893a8a810d6c0800de00584,0x116911d8a320a308014c00590,0x156c51923410470800ac00603,0x256a608061a0a409c12200611,0x29634a0e42998208016800614,0x248c518a240c0b09c12200621,0x8eb328644158908013c00630,0x304951868214eb08016200828,0x10623a8a1581864240ce00829,0x19874a16a188a40800e000848,0x114c4a0e21996508012600868,0xd655192c410470800aa008c8,0x304951868214eb08016400928,0x2d8a4a0e61888508012600948,0x154b4a0e32184c08011400960,0xd2c12ce4414ca08009600988,0x2d8a4a0e62906208012c009c0,0x304951868214eb08017200a20,0x288c4a0e230c0b09412200a21,0x288c4a0e230cab08012600a28,0x19874a16a188a40800de00a48,0x304951868214eb08017400a60,0x1c6222d21501864140d600c21,0xc8b620aa31d2208016e00d20,0xca4129074998b0800ec00d80,0x284919188314eb08016800e20]),
(0x281d800fcc6183fc0,[0xd223942852c00],[20527,20523,20511,26,18,10,2,680,29,5,428,424,45,1176,41,1024,37,33,1416,21,13,152,1288,1060,1184,1424,1296],[0x92a3206c214203ac17400051,0x2ce6514624102062415000055,0x292c42cc72902018805200143,0x92a3206c214203ac17200151,0x949418eb214201b017200251,0x29895a0622902031c052002c1,0x316a4a0a41882039817600301,0x314b424202906239812e00303,0x316a4a0623982029017800311,0x98b525073142020c17a00330,0x314b424e61882029017600340,0x2d49418ec1882029012400341,0x314b424a43982018817800350,0x316a4a0e62906208012e003c0,0x316a4a062398a408017c00414,0x316a4a020398a418814c00415,0x316a4a0a4398620801560041c,0x316a4a0a4188e608017e00434,0x148b53128080e61880ea00503,0x316a4a0623982029017000511,0x98b5242041cc520c18000530,0x314b42420398a418817c00814,0x314b42420398622901560081c,0x314b42420188e629017e00834,0x2d4c324823a0a308014c00854,0x96c4a88341cc508018000a30,0x314b424a43982018817000a50,0x156462862080e64a00ea00ac0,0x258b520e62906208004000c0c,0x298b394203248818813800c14,0x316a4a0e62906208018200c30]),
(0x20a487800fe063ec0,[0x24050ace410d00],[16431,16423,20511,676,548,2,37,156,45,21,13,428,41,5,29,33,272,25,17,9,1068,928,152,768],[0x2d8a4a0e62906208013400214,0xc4c5a928398a408018400414,0x316a4a0e62906208018600428,0xd6c118883a8a908018400580,0x2d2a610462a06708013400980,0x2d8a4a0e62144308013a00a28,0x96a618893a0a308014c00a60,0x218a598e9188a40800b800e08,0x316a4a0e62906208014000e20]),
(0xe199ff00c0003fc0,[0xd223942852c00,0x30c93ac2411460],[16415,26,20515,20495,10,18,24599,13,29,21,2,20487,45,5,33,1416,41,37,664,28715,428,1192,408,912,1024],[0x316a4a062398a408013e000d4,0x316a4a0a41882039812800601,0x2d0a4b0e62902018812a00700,0x2d86220623a8a908018400814,0x98b5242041cc520c18800e00]),
(0x318087800fe063fc0,[0xd223942852c00],[16423,20527,1068,420,10,18,2,13,164,37,41,5,28695,25,21,33,45,896,29,804,424,1308,1288,768],[0x2ce64a18a2902018814000091,0x1c4b328644142c02415000215,0x24ea620cb2902018805200243,0x1c4b328644142062413c00251,0x1d8b524c82906208018200270,0x316a4a0e62906208018a00580,0x24cb620ea290620800520060c,0x1c643284b4158908013c00614,0x4095a18a290e618818200630,0x2d8a4a0e62906208014000814,0x30e64a16a2902018818a00940,0x1d8b329282906208018c00980]),
(0x544718027a1381f8,[0xc414980a21d00],[16431,16423,20523,420,300,6,2,9,45,17,33,24611,37,13,928,25,556,29,21,41,804,1068,808,532],[0x106b6152641d42080104000a8,0x316a4a0e62906208018e00188,0x11881a927598a208010400580,0x254b608a3220c101c12600a11,0x2584518a858c4101c12600a41,0x11883ac69518a208015a00a50]),
(0xc44718027a1381f8,[0xd223942852c00],[16431,16423,16407,20523,808,37,420,21,6,2,13,20491,25,9,17,1152,33,916,556,45,28707,41,29,292],[0x2d8a4a0e62906208018e000a8,0x106c5a928398a208019000188,0x10e95a9851990208019000540,0x11691a905618e208010000580,0x316a4a0e62906208019200a30,0x254758ca86188208018e00c40]),
(0x33010f1887c0c61f8,[0xd223942852c00],[20527,20519,1068,22,20507,14,6,2,25,300,9,1316,45,41,800,1408,33,1044,29,17,932,540,276,908],[0xd283944b5188103016800029,0x1984114e95a14308012c0002b,0xd283944b5188103016600129,0x24cc52d031040521c0d400161,0x2984114eb4a0c100c12c00229,0x316a4a0e4198a208019400288,0x218621d231296101413e00289,0x316a4a0e62906208019600298,0x25883a9662906208011c00498,0xd8b525073148208019800518,0x11494186c59ca208016a00528,0x218b524e62906208019a00560,0x316a4a0e4198a208019c00608,0x316a4a0e62906208019e00618,0x2d28398aa6106208019200628,0x20eb4a984198a208005a00660,0x254b3a184198a208005400680,0x218552ce41a4c208015a00688,0x29283944b610c100c17200829,0x14e44ad41020c313016e00889,0x158b5250419cc20801a000898,0x192a3a16100c4523017e00901,0x316a4a0c520c4708015c00903,0x112a2a161018e313017c00909,0x194b2a5841a0e208018000918,0x316a4a0e6290620801a200920,0x29283996c20c4101412400921,0x316a4a0e6290620801a400928,0x2d28628e62906208019e00960]),
(0x2284598033991831e,[0x15874ac8308800,0x15845a4e308800,0xd223942852c00],[16431,16423,16407,20511,804,37,536,45,5,10,24591,2,13,25,17,20487,29,41,33,24619,24611,21,404,648],[]),
(0x23c6006798ce001f8,[0x19482b00410c20,0x19486140311020,0xd223942852c00],[16427,16411,22,20515,936,25,1436,532,14,45,17,6,2,37,9,20491,29,1184,41,780,1280],[0x1d2b530a41990208019000308])]

set_option maxRecDepth 9999 in
private def da_12_2 : Ds := [
(0x1607000f70607bfc0,[0xd223942852c00],[16431,16427,20515,808,920,18,684,45,33,10,6,2,21,37,412,29,13,25,41,424,1184,1424,1280],[0x298941d6620c41014120000c1,0x1ccc5a928290620801a6002c0,0x316a4a0e6290620801a800310,0x1d865a928290620801aa00380,0x316a4a0e620c410141ac00441,0x316a4a0e6290620801ae004c0,0x316a4a0e6290620801b000910,0x316a4a0e6290620801b200b00,0x2c6a4a18629c4101016a00c11,0x1d0c5a8c92906208019800c30]),
(0x307b018070e07bfc0,[0xd223942852c00],[16427,38,20495,10,6,2,30,22,18,13,28699,25,24611,41,1280,45,420,1436,33],[0x2d0629d841a84102411e00091,0x2d2a620e5218620801b200290,0x2568390662a84103005c00611,0x316732925220620801aa00890,0x25883ad46290620801b400980]),
(0x2c04c0876730c61f8,[0xd223942852c00],[16431,20523,20511,556,14,22,6,2,9,300,1052,45,17,41,25,37,804,1172,33,1408,640,1420,1280],[0x2989418a75906208011a001a0,0x2d8a498a8390620801ac00320,0x316a4a0e6290620801b600380,0x316a4a0e3118a10101b800409,0x20ec5a926290620801ba00580,0x116a4a0a3118e103017800809,0x314b3a501018a41881380080b,0x196a4a0e520c4103017600819,0x2d2a320e56106100811400829,0x118b52468398a208017a00a18,0x314b3a504198a208016a00a28,0x21275a984198a208005c00a60,0x2c8a49d831190101417800c09,0x316a4a0e6290620801bc00c18]),
(0x24c4c087e700c61f8,[0xd223942852c00],[16415,20527,1068,796,22,14,6,2,9,20491,17,41,1280,37,24615,33,45,296,29,28691,25,1172,1440,908],[0x14cb520e960c820801a4000a8,0x2ce6521231148103013c000a9,0x14cb520e9610620801a2000b8,0x31075a544198a208015a000e8,0x316a4a0e6290620801be00228,0x1d8a4a166290620801bc00298,0x1d8b510a930d020801a4002a8,0x24ea5a184198a2080050002e0,0x2d8a49c831190101417000489,0x106a5a5862a0e208018000498,0x316a4a0e520c410181c000501,0x24e6521831148102c18a00901,0x218b524e6290620801c200b00,0x2cea4a186290620801b600d00]),
(0x3c001e7070e07bfc0,[0xd223942852c00],[20527,20519,34,30,22,18,812,37,10,6,2,428,1308,41,45,25,13,1408],[0x2d49315841a04101c1bc00091,0x2d49399852206208018200093,0x1d493156820c410301b6000b1,0x316a498a41a04101c11c00191,0x118b52507314620801c400470,0x316a39925220620801c600490,0x316a39928290620801c8004b0,0x218b51cc52246208019800590,0x2d4c3148941c6208005e00780,0x316a29067324410201ca00811,0x316a104083a4c520c18000813,0x214b10409398a41b01ca00831,0x1d8b3148a4a0620801cc00870]),
(0x228e1c0135840f1c,[0xcab4988740820],[16431,16427,16423,20515,548,37,656,41,45,936,5,33,20507,29,24591,21,17,13,152,1,20491,9],[0x40c59cc8208aa1a40f400045,0x316a4a0e6290620801ce0004a,0x58059cc8524a41880f400070,0x58b02928398a41880f4001c0,0x218b524e6290620800c800e02,0x58b52500398a41881d000e08]),
(0x4a0e1c0135060e1e,[0xd223942852c00],[16431,16427,16423,20515,548,37,272,45,41,656,1,172,33,21,2,25,13,5,788,9,20511,392,29],[0xd8259cc8524a40800f800070,0xc4b611263a0aa0800f800094,0xd8b12928398a40800f8001c0,0xd27230c8588aa0801d000e08]),
(0x78660438c066331e,[0xd223942852c00],[20527,20523,20519,2,168,18,10,21,5,668,932,37,45,41,29,25,33,28687,1440,1304,1168,1280,13,912,1408,920,20515,936,768,144],[0x1c86509611b10502414800015,0x31275a146188a40801d000017,0x316a4a0e6080a41881d000035,0x316a4a0e6290620801d200055,0x1d8a30c8b1250508012c000d4,0x1cca62169188a408004c000f0,0x314b39928290620801d200115,0x1d66530891890508015200144,0x116a4a0e6080ac10c1d000145,0x30ca4a167290201880c20014c,0x24e46196240caa0801d000154,0x98b525073148308011c0028c,0x1d6a314626250408011400294,0x212662967188202900d4002b0,0x1d4c22cc31250508012c00314,0x1d465a588188a408004c00330,0x1d8b32149080a418804c00443,0x1cc460d4b0810512412c00445,0xd695090c080a43981820048c,0x316a4a0e6290620801d4004c0,0x2187590aa18926080138004c4,0x1d6c524c8080a418804c00903,0x1c8652d830810512412c00905,0xd2b43142080a439818200a0c,0x314b39928290620801d400b00,0x20ec2a9641892608013800b04,0x218b4a8c7290201880d400c03,0x1cc3595420810462411400c05,0x948625670808331411c00c0c]),
(0xad073043e06321c,[0xd223942852c00],[16431,20523,20519,20515,804,45,940,520,256,33,21,20483,5,37,41,25,29,156,17,1,9,13,672,1196,296,20,24591,1304],[0x40c5a928398a41881d600015,0x820424a71b0c45a81440001a,0x828015275a8c41b014400029,0x58b524e83144020c0aa00862,0x964515804a0e30980be008a2,0x114b130600a4e53200be00922,0x1ccb6148100d0a48813600982,0x487328a010d0b4b015000988,0x1ccc590a14890a00c136009a0,0x216c52441398650100ce00a42,0x502280ca38c895b014200a48,0x1ccc22ca008d0a48814a00a82,0x4c7230a21810a4ac12c00a88,0x5051180a5b08938c14200c48,0x216a60921010653980ce00c60,0x4c4395824ad0a18012c00d08,0x1cc4615604890a08c14a00d20,0x198959d48290620801d200e08,0x218b524c7290201880be00e40]),
(0x4ad073043c06321c,[0xd223942852c00],[16403,20527,1196,1296,1040,17,804,41,9,928,25,1,37,156,29,296,33,21,5,45,8,144,20503,13,784,24591,1440,1304,1160,1412],[0x94720d285858029814400029,0xc4451580424eb3040be00055,0x316730d28508202901440005a,0x258859547310620800ce00093,0x403308ac3a9245a015400095,0x156c22849098e30200be00132,0x316a4a0e6290620801d800192,0x148c4a0413a8c302c12200194,0x2d4861127100a6184142001b0,0x2d8951903080a438814200415,0x312758941010683141d800454,0x256a60901010653980ce00470,0x152220d805a8c809c12200514,0x4c50106b4292261c15400530,0x58b52507300a41881da00a08]),
(0xc1d073040e06331e,[0x250730c4509000],[16419,20527,1196,804,416,10,18,21,2,33,152,5,13,41,640,45,37,29,25,808,684,1424,1152],[0x296c42487184a610014200115,0x148c4254b398201880e800183,0x92b32903080853b012c00185,0xd8a5a122080a439812e0018c,0x212b31d4c290201880c2004c0,0x24cb621470806229015c0050c,0xd481192762c8508015400514,0x15482312b080623980c000530,0x1d8b51928290620801dc00a40]),
(0xca5193048c018cde,[0xd223942852c00],[20527,20523,20519,2,552,912,17,684,9,33,29,1044,21,41,428,37,13,45,25,808,5,292,1160,804,1304,1420,24583,672,288,540,412,1176,1428,1296,908,1032,1408,1280,1152,1024,896],[0x2d8a4a0e6290011881d800099,0x258859547310620800d20009c,0x2d8951d06004a41881d800125,0x250562966208e30800d200134,0x56a4a0c03b0a418812400183,0x16951901290ec10c12200185,0x16a4a0c13b0a410c12200191,0x4074a88c5a0c518815800194,0x2d2c3a900314241881d800245,0x24a85316431c430800d20024c,0x54b424c70158418812400283,0x12b3290509c8c10c12200285,0x14b424c70958410c12200289,0x4e05248b619051881580028c,0x2d2762140090c51881d800451,0x256a61503110e60800d200470,0x548599276100518812400503,0x1265a1452302710c12200511,0x148599276102510c12200521,0x4ea0112b4158618815800530,0x2ce943141018851881d800829,0x254b2b10219c860800d200868,0x50a32d2c3808518812400a03,0xc942d442858710c12200a09,0x10a32d2c3848510c12200a41,0x547201285b0a618815800a48,0x5065256c214e018812400c03,0xc84a96461ca110c12200c21,0x1065256c214e110c12200c41,0x48a49c0542ccc18815800c60]),
(0x1285070c439903fc0,[0xd223942852c00,0x304519d4140160],[16431,20523,20515,20511,10,20495,2,41,5,156,29,13,33,21,684,17,20507,45,536,1032,896,37,1324,172,1152,25,416],[0x316a4a0e6290620801de00450,0x2022280ca490e35b014200825,0x18ec22d494142018815800883,0x2d2c518471a02029015e008a1,0x18a94114c10c2059c15e00981,0x96a4a0c3290ec08015400984,0xd8b52502398a4080156009a0,0x150649d8452c6208013e00d20,0x30e4329694146208015200e20]),
(0x12a519034c8703ec0,[0xd223942852c00],[20527,20523,20515,2,20487,29,5,256,17,24599,9,428,808,25,536,37,13,908,160,136,45,928,1436,1296,904,33,21,41,1024,544,1172,520,20511,676],[0x150c524411ac8031c0ce00055,0x1588525641882031c0ce0008d,0x4140d463ac854b014600095,0x258b428a7188c40800cc00107,0x258b3a8411a0043141d800115,0x256c3a900188243141d800185,0xc439562428234b014600191,0x8e322d095158608013a00194,0x158b525043986208014c001b0,0xd8b50928398a40800e60024c,0x404515864ad0718813e00254,0x8c828d4962ce40801d000268,0xc4b424ca214ec08012c00270,0x480515684b0c718813e0028c,0x1483388cc5216908014c00294,0xd62424a72194c08012c002a8,0x947230c540d69080192002b0,0xd8a5a448290e60800f000443,0x316a4a0e6290620801e000450,0x316a4a0e6290620801e200451,0x1c69409462158b08015400470,0x14811804c52d0931c0ce00511,0x50649d8452c0518813e00530,0xcea230cb4144908012c00630,0x1d8622d494146208015400650,0xd4c5a487289060800f00080b,0x314b4a08329cc20801e000888,0x314b4a08329cc20801e200889,0x1d23408ac228cb080154008a8,0x1424181685098931c0ce00981,0x4c849d605308518813e009a0,0x1ccc22ca34292208015400a88,0xd47230a24196908012c00aa0,0xd05390cc525620800e600d20,0x2087525662b0430801d000e20]),
(0x278207f00c061b31e,[0xd223942852c00],[20523,20515,1192,26,928,18,10,2,29,164,33,13,21,680,5,45,1048,24623,1296,37,41,428,904,640,1416,1152],[0x1c83328205b04941416400015,0x1cca20d6c0810512416400045,0x188b2818708d0a48814a00055,0x24833282062c472a016400115,0x188b28d870810a48815400145,0x2ce953020291061880ca001c4,0x29875a4a4418620800d400213,0x1c83328205b04941416200215,0x18a322c2061d2242815400415,0x2d4c3a4a4080624180ca00431,0x24ca20d8b080a811c16400445,0x316a4a0a4188203981e400601,0x316a4a0e6290620801e600603,0x116851462080c74b013e00605,0x1d6a618a44a0201880ea0060c,0x192851ca45b0201880e400610,0x1d4922c206186241415800611,0x192851c625b0850800e200614,0x290962ca4398620800c000630,0x1cca20d6c0810512416200845,0x296961d06290201880d40084c,0x1d865a928290620800ea00903,0x31285a862290e60801e400904,0x11455a0201892c31c13e00905,0x31285a8a4398201881e60090c,0x19474a16c290620800e400940,0x19474a16c188202140e200941,0x1c8b525860810518815800944,0x298b424e6290201880c0009c0,0x92a5b02041cc520c19a00a03,0x24c5430201888b51c16e00a05,0x96c4a9070808331419a00a0c]),
(0x260600271f4efe000,[0xd223942852c00],[16431,16427,1196,680,548,14,17,41,908,21,28707,45,37,28699,9,6,25,33,20491,29,2],[0x158b52507310620801e800160,0x316a4a0e628c410101ea00181,0x116a4a0e628c410301ea00241,0x2cec3150a4906208019000460,0x18ac5a928390620801ec004c0,0x2d87428c54906208019000920,0x19854a16a390620801ec00b00]),
(0x320b130c01e1adc0,[0xcab4988740820],[16431,16427,16423,16419,932,37,416,13,9,268,33,776,41,45,24599,5,172,29,24595,25,21,17],[0xd825a928398a40801ea00058,0xc4c5a92831c850801ea00064,0xd8b11527419440801ea00130,0xc8b2890649d4c0801ea002c0,0xc855a90931c4c0801ea004a0,0xca45a909399820801ea00890]),
(0x1e078030301e7bfc0,[0xd223942852c00],[20527,42,20519,34,26,928,18,10,6,2,13,424,29,45,37,21,680,416,1176,1424,1408,1152],[0x30c520d6a4a04101c1ee00051,0x30e62916a4a0620801f000053,0x118b52507314620801f2000f0,0x24c53ac835204103019e00111,0x2ce6628a44a06208012e00113,0x24833aca65204103019c00151,0x28e6430a45a462080198001d0,0x31073152b20c4102819a00341,0x18a462d4941c620801f4003c0,0x24eb3154820c4103019e00441,0x2d8a399282906208012e00443,0x24eb20d482984103019c00451,0x290c399692906208019800470,0x316a4a0a4398620801f600510,0x2ca63b083428410241a200511,0x31285a8e6290620801f600540,0x2cec2990a20c410241a200541,0x216a3b126214620801b000550,0x30c541c834ac4102819a00c11,0x198b29107524620801f400c30]),
(0x33801e0f7ffe00000,[0x18a32300a12420,0xc414980a21d00],[16411,22,18,20495,10,6,2,38,41,24619,13,30,33,25,32803,804,45],[0x30ca424e520c4102c1e800281]),
(0x6398e3f3f71c0000,[0xd223942852c00,0x58a100a721860,0x118628c4b0a800],[20503,18,14,20491,6,2,26,42,34,21,24623,9,45,29,37,896,28711,680,268,512,280,1420],[0x28624ac20399852201e600109,0x2020524622918b3980e80010b,0x2420520626148732c0e800119,0x30c55a92820ce20801f800148,0x28204acc7291831201e400149,0x28c55a483104083b019a001c1,0xd8b52507104062901f4003c0,0x24eb20d48104062b019600441,0x2ce920d0a1040c31419600443,0x254820ceb3158208019600448,0x214c189662912101c15c00449,0x2d0a20ce9618a208019600458,0x31285a8c51040419c1f800501,0x28c74ac20189052301e400509,0x24eb29948104041b019400541,0x2548298eb20d8208019400548,0x290c399691040520c1a000740,0x28835a4c541d8208019a00d08,0xd075258b314820801f400f00]),
(0x16009e0f736603300,[0xd223942852c00],[16431,16411,1324,408,10,18,680,13,21,25,24615,45,41,136,33,2,37,29,24611,5,904],[0x40a5a12c290e61881f0002c0,0x316a4a0e6188202901fa00301,0x2c89520ec188202981fa00481,0x58b52500290e61881f000d00]),
(0x14189e4c73e003300,[0xd223942852c00],[16391,2,20527,1152,428,10,5,37,24619,13,18,29,20503,21,33,45,41,24611,20511,25],[0x1ccc5a928290620801fc00283,0x316a4a0e6290620801fe00340,0x196a4a0ec290620801fe004c0,0x98b525073148308020000d00]),
(0x1503c140070ec61f8,[0x2d265302400c40,0xc414980a21d00,0x25655302311000],[16431,16423,1068,292,6,2,14,9,24595,17,45,33,25,20523,37,29,24607,21,20507,41],[]),
(0xc6387330061e001e,[0x24050ace410d00,0x20a621d8300820,0x10ea4144160060],[16419,16407,18,20527,1196,21,144,2,33,13,10,420,5,29,37,25,904,45,156],[0x98b52507080c520c202002c0,0x30e951968080a41881fe00540])]

set_option maxRecDepth 9999 in
private def da_12_3 : Ds := [
(0xa81606c23860031e,[0xd223942852c00],[16431,16427,16411,1196,932,45,152,2,29,37,10,13,20495,5,41,20515,33,16407,25,512,17],[0x4c049d0c5a8622901fe000b0,0x4064a0eb628622901fe00150,0x4cb4292c01ca41881fe00700,0x5664254061ca41881fe00a80]),
(0x1481606c73860031e,[0x28a83304018560,0xd223942852c00,0x15445b00230c20],[16431,16427,16411,16407,1192,41,404,10,25,13,2,20487,5,37,21,33,24611,29,17,24607,45,1440,784],[]),
(0xe0178f333006001e,[0x118659ca208c00,0xd223942852c00,0x316629c0220c20],[16431,16415,1324,412,10,18,648,21,13,2,20487,45,41,5,29,28711,24611,25,800,33,156],[]),
(0xb8178f383006001e,[0x1166614e308800,0xd223942852c00],[16415,16407,18,20527,1040,21,172,2,33,5,10,20495,13,640,25,24619,29,648,28711,41,796],[0x196852587080a41881fe002c0,0x98b52507080c520c20400e00]),
(0xc609e3f436780000,[0x10c80958012c60,0xc414980a21d00,0xd680898029880,0x96808ca623000],[16407,18,16399,10,20527,1032,13,812,21,45,1296,25,37,28711,29,33,41,2,20487,5],[0x316a4a0e62906208020600a40]),
(0x62160631f16c3000,[0x125185825a880,0x5261804462d40,0xc414980a21d00,0x9662282362400],[16431,16427,16403,1064,272,41,776,9,5,136,2,17,45,37,1196,24607,33,13,384,29],[]),
(0x1481606c1f1e98c00,[0xc060954261160,0xd223942852c00,0xc060954c59040],[16431,16427,16399,10,20507,13,20503,41,532,25,2,20487,33,37,21,29,5,17,24615,24611,45,28703,172,1408],[0x15845a92839862080206000b0]),
(0xb018e3f1f70c0000,[0x9872acc408c00,0x88619cac0ac00,0xd223942852c00,0x15661b02402840,0xd865944402820],[16431,16407,1196,276,6,2,9,14,20499,45,29,37,24619,21,768,41,33,25,28707,17,20511],[]),
(0x7e21ecff00000cc0,[0xce83300511020,0x1c6a13081300a0,0xd223942852c00],[16415,26,16399,10,20503,18,29,2,20487,5,21,37,28719,45,41,24619,33,13,1032,936,28711,1304,400,896],[]),
(0x1885800f636663300,[0x164628c228c20,0x14662c8228c20,0xd223942852c00],[16431,16427,16391,2,20507,5,1064,10,13,20495,25,17,684,33,37,29,544,45,41,28711,21,136,24607],[]),
(0x2c00ce9f1fc0c6000,[0x1830ace611480,0x5676004621460,0xcab4988740820,0x662158159c40],[16431,16395,6,2,20511,1196,9,22,20507,14,25,29,33,20499,41,276,1052,45,37,17,1420],[]),
(0x2885800f636663300,[0x5845a8c3008a0,0xd223942852c00],[16431,16391,2,20523,1196,5,384,10,13,45,37,24611,21,768,17,33,25,29,920,680,41,796],[]),
(0xc78fe7f70e000000,[0x8050b08831c60,0xc414980a21d00,0x676110509840],[16399,10,6,2,20515,30,38,13,32811,22,18,20507,33,412,45,41,25],[]),
(0x18ffc000003effc00,[0x250730c4509000],[12327,34,20499,14,10,6,2,26,22,29,28703,17,932,45,41,37,1324],[0x316a398a448c4102020800321,0x298b4a0e62906208020a00c00]),
(0x2606004fb01f83fc0,[0xd223942852c00],[16431,16427,20515,680,18,10,6,2,20495,13,21,45,41,684,37,29,796,28703,1408,1280,424,28711,1424],[0x298b31d28290620801b2001c0,0x2d8a4a0c7290620801ae002c0,0x296c4a0c7290620801b200340,0x2d4c31d28290620801ae00380,0x316a4a0e62904100c20c00411,0x1ccc4a16a29062080208004c0,0x314b399282904100c20c00811,0x1d865a9282906208020800b00,0x298b398832a44102020c00c11,0x316a4a0e62906208020e00c30]),
(0x38003ee0e03effc00,[0xd223942852c00],[16431,20519,34,1312,556,14,10,6,2,26,22,17,29,37,45,32799,41,1408],[0x2d49430a438c4101820e00121,0x316a4a0c53906208021000520,0x2d4c4a0e62906208021200700,0x256a398a440c410301c800821,0x316a41cc54882020c17a00823,0x256a3990520c410301c600861,0x298b4a0e6290620801c4008e0]),
(0x584c1801f1efbc00,[0xd223942852c00],[16431,16427,16423,1064,548,41,912,17,37,20495,10,6,2,29,33,21,9,45,25,28699,656],[0x148c5a92839862080214000b0,0x316a4a0e62904100c216000c1,0xd6a4a0e62904103021600121,0x296c414c449c620801a800230,0x1584329093ac6208021400260,0x29686112531c620801a800490,0x1586224ea42c6208021400580,0x14cc5a5474106208021400940,0x28ec418a922c620801a800a40,0x29075a4c42b0620801a800d00]),
(0x3c00c0601f3effc00,[0xd223942852c00],[16427,38,20527,1060,30,22,41,812,14,10,6,2,33,25,20499,17,45,1308,1428],[0x30c52290938c4102c214000a1,0x28eb6148648c410201ae00221,0x31073256520c4102819800681,0x316a4a0e6290620801f200780,0x31273148858c410281a600821,0x1d862ad494106208021800860]),
(0x30007fc03f7ff8000,[0xcab4988740820],[12335,20519,1068,30,26,20503,18,21,14,10,6,2,33,684,45,41,37],[0x292c5a0e62906208021a00600,0x316a498a820c4101c21c00841,0x2d286148a188203981c800843,0x216a49cc520c41030210008c1,0x298b4a0e62906208021e009c0]),
(0x2606003f3f7ff8000,[0xd223942852c00],[16431,16427,1196,34,680,18,14,10,6,2,37,26,21,29,45,41,32799,1440,1304],[0x316a4a0e620c4101422000141,0x2d88314ea20c4102421000441,0x2d4c4a0e629062080222004c0,0x2d0c3a8c520c4102421000901,0x2d8a399282906208022200b00]),
(0x7f9feffff0000000,[0xd223942852c00],[20511,26,22,18,14,10,6,2,34,38,42,29,36911,45],[0x316a4a0e629062080070000ff,0x31283acc520c4102822400101,0x310732ca41882052421e00103,0x30e62ac831040a4a01c400107,0x314941cc520c4102c22600301,0x30e64a0a4188205a822200303,0x296941cc520c4103022400701,0x218b524e62906208022800f00]),
(0xffbffff000000000,[0x1cc41944c0a000,0xd223942852c00],[16419,30,26,22,18,14,10,6,2,41007,40999,1316],[0x316a4a0e629062080228001ff]),
(0x99c78c3cc618001e,[0xd223942852c00],[20511,26,20503,18,10,2,20495,29,152,5,21,144,904,24623,896,13,648,41,33,1196,24619,408,400,640,24611,45,37],[0x10ab520620812c31c0f000035,0x10aa5a12c31c620800f000053,0x10aa4990b10cec0041e200055,0x114542d2c31c201880f00005c,0x11482ac201892c31c0f0000c5,0x9696282020d0731410800330,0x96c4a9073142020c10800503,0x316a4a0e62906208022a00700,0x98b525073148308010800a0c,0x314b424e62902018822a00b00,0x98a5a4830810731410800cc0,0x31485a420188e629022a00d00,0x310a4ac20188a439822a00e00,0x218b524a4188e60801fc00f00]),
(0x20a1864fb31983200,[0xd223942852c00],[16431,16391,2,20511,20507,5,20503,45,24619,21,13,424,41,33,37,24615,9,17,24611,29,25,20499,256,796,920],[0xc4c5a928398a408022c00414,0x316a4a0e62906208022e00428,0x98b525073148308023000700,0x316a4a0e62906208023200b00]),
(0xc393f6718c0c6000,[0xd223942852c00],[16395,6,2,20515,20511,22,20507,9,14,25,17,20499,45,1428,41,37,768,512,28715,812,1420,28711,556],[0x250753164198a208020200380,0x250a3ad862906208020200580,0x218b51d24198a208020400680,0x218a5a4e62906208020400700,0x316a4a0e62906208023000828,0xd8b525073148208023400e00]),
(0x3ff1e7070e000000,[0x250730c4509000,0xc040b0c92a040],[12303,10,6,2,20519,34,30,13,20507,22,18,37,25,41],[]),
(0x8520b30c02760f0c,[0xd223942852c00],[16431,16427,16423,20511,20507,45,41,20503,37,164,1,9,300,21,17,29,8,25,24611,13,5,20499,388],[0x5805a8e6208a91a022e00105,0x40c5a8e62092540c22e0010a,0x58b028e64a0a418822e00130,0x316a4986141c450101ce001c0,0x198b52507290620801ce00f00]),
(0x102a0b30c02760f1c,[0xcab4988740820],[16431,16427,20519,1068,20511,45,160,5,33,552,24587,41,37,13,17,21,420,25,29,9,1,20507,20503,940],[0x5805a8e6208a91a023200105,0x40c52c82398a91a023200205,0x8c5425446016309c1d800c0a,0x204359181498e50281e200c30,0x206222d26604e50281e200cc0]),
(0x30520b30c02760f0c,[0xd223942852c00],[20527,20483,20523,680,1152,532,21,1,41,292,37,29,45,940,9,13,920,33,1028,20487,5,796,416,1296,25,17,8,1036,160],[0x58b524e82980220c11200053,0x18e51050c5906a4801ce00066,0x18a700d8442d420a41ce00099,0x58b5250731483008112000ac,0xa112069598ea61013600107,0x316a4a0e6290620802360010a,0x180b51cac0a5041881d80010b,0xa11212332d843a81360010d,0x180b51d85484624101d80010e,0x56c4a8063a04321413a00113,0x180a59cac209011a41d80011a,0x180a59d85110694041d80012a,0x56c4a8c041c8510c13a0012c,0xc71902b6204951413600132,0xc7191614314512413600138,0x314b424a43984300423600205,0x19603a8292b08810c1d800207,0x6621d250ad824281360020b,0x19603a921614432201d80020d,0x25408cb48c8c51c1360020e,0x58b524e80186229013a00243,0x19403ac822b02848c1d800245,0x19403ac44615230a01d800285,0x58b52507300a418813a0028c,0xe620d880ad222a8136002c1,0xe620d0c584aa488136002c4,0x12b53065098e241013600303,0x1925409616014321c1d800305,0x18a9121805846a3901d80030a,0x12b530a3305043881360030c,0x28289663b1432241360041a,0x28288cb61c8950c1360042a,0x31485a4a41844701823600430,0x19670282940c851301d800432,0x1967029211a04c2141d800438,0x58a5a4e81106029813a00452,0x194702c8240c254b01d800470,0x58a5a507208a618013a004a8,0x194702c441a12c0941d8004b0,0xe430d88129212ac136004d0,0xe430d0c508ab484136004e0,0x18a24a1805106b3841d80050a,0x16c4a8263a04321413600512,0x16c4a8c141c8510c13600528,0x19282896119d4c2001d800530,0x408289663b14322413a0060a,0x4a8209663b1401a411200642,0x4a8208cb61c6950011200688,0x448281443b16332413a006c0,0x101114ec5986a49013600845,0x54c4ac443a00331413a00851,0x102094ec5106b49813600870,0x1011158732d241a813600885,0x54c4ac8241cc500c13a008a4,0x10209587229261ac136008b0,0x310a4ac61290e2300236008c0,0x18eb501030a4a46081d8008c1,0x18eb50068485822901d8008c4,0x18ea58103208a16241d8008d0,0x18ea58068111892841d8008e0,0x500114ec5986a49013a00905,0x505110ec5980a48c11200911,0x5051118732d2302811200924,0x502014ec5106b49813a00930,0x1845425446016309c1d800a05,0x18b524e80986229013600a41,0x18b52507304a418813600a84,0x1909114675858a0101d800ac0,0x18482a54419d6c0801d800c30,0x18a5a4e81106129813600c50,0x18a5a507208a618413600ca0,0x1902494675118b0041d800cc0,0x198b52507290620801ce00f00]),
(0x621492cc0311c0de,[0x2c03090a942980,0xd223942852c00,0x2c2400d2562140],[16431,16427,16419,20519,288,33,168,2,41,5,13,24607,25,9,556,17,37,29,24603,21,404,20503,45],[])]

set_option maxRecDepth 9999 in
private def da_12_4 : Ds := [
(0x2849492cc0311c0d6,[0xd223942852c00],[20527,20483,556,896,1040,796,17,45,33,160,1,408,25,41,13,9,21,548,284,1284,684,808,288,29,1304,652,1152,12,5,1168,1032,1412,37,640,168,36,1428,404,904],[0x52a5b0a220d0601c1260005c,0x58b52507300a4188126000a3,0x4e911943400ab610136000a9,0xd270a8c02890462c142000ac,0x316a4a0e629062080238000c9,0xca7588c84a984004136000cc,0x48a388ac4a06602c1220011c,0x4aa5a12031d8410c12600123,0x4aa38c8032c4962012200129,0x569008ec5186829015e0012c,0x30e41186a0a0ab02414400238,0x58932d045140718812200283,0x58b4008a49c62314136002c1,0x300a1212331d6121414400305,0x4085b065118893a813600449,0x5664b00238d0a29012200458,0x31625250730c0129014400486,0x4064a1655118710c12200503,0x40620ce55244b62012600509,0xc244a0025b14731413600512,0x4e62080c5a06a2a412600518,0x58a410cb49ca018815e00603,0xd642818a0a04732414200612,0xc45230080a96749814200641,0x4ca415830088959c15e00650,0x50b515832092638012600854,0x4475106b300a9430122008a2,0x46049c465316821415e008a4,0x467514484b086580122008c4,0x1c814a0cb1b0a250023800912,0xd8b3984a4a0a408013600914,0xcc75b0a02044942813600922,0xd0139942281245b014200924,0x48b40d861140951c13600a12,0x509301833896a21412200a50,0x44431c695140b43012600a82,0x464300485b0ea49412600ac0,0x3102501650912638c14400c60]),
(0x3c3c147183e01c00,[0x8b1a14c11820,0xd223942852c00],[16411,16403,14,16395,6,2,9,20527,17,1196,25,21,37,1024,29,45,652,33,20523,28703],[0x316a4a0e62906208023a004c0,0x296c4a0e62906208023a00520,0x158b525073106208023c00980]),
(0x13006690ac0678300,[0xd223942852c00],[16431,16423,940,1060,160,2,5,37,1308,21,13,424,20499,10,428,640,25,41,33,29,17],[0x98b525073142020c23a00150,0x148c5a9283986208023e00260,0x98952ca73208308023a004c0,0x158b229283986208024000890,0x1589399682286208024000d00]),
(0x2a0066f0ac0678300,[0x4e92806c11160,0xd223942852c00,0xe95858511060,0xc892880762c20],[16431,16407,16399,10,16391,2,13,5,24619,21,556,17,29,20519,1444,25,912,41,640,24611,45],[]),
(0x39be13c031e60000,[0xcca2098809400,0xd223942852c00,0x104719900604a0,0x50a2004519980],[16407,18,16399,10,16391,2,21,13,24623,5,768,45,33,24619,29,1048,25,37,24615,24607,668],[0x1d2c32d0a2906208024000540]),
(0x981501f48a039c00,[0xc414980a21d00],[16431,16427,16419,812,928,45,412,13,29,1192,9,272,536,6,296,2,37,25,21,41,33,17],[0x11834a9653990208023a000a8,0x106c4ad453a0c208023a00130,0xd8b525073148208024200260,0x114b4b0672a0c208023a00450,0x114b3a0c92b06208023a00700,0x116a48d872990208023a00848,0x116a3990928d8208023a00a80]),
(0xa807ef0a01e78000,[0x10b1152c09060,0xca81248c0ac00,0xd223942852c00,0x44b224a81b000,0x80922d051b020],[16431,16419,940,416,10,6,2,13,45,21,28715,29,640,664,25,17,20519,540,33],[0x316a4a0e62906208024200260,0x256a620e62906208024200290]),
(0x1501501f78a039c00,[0x1881a8eb09040,0x2d881a84609000,0xc414980a21d00,0x875a06a13020],[16431,16427,16403,16399,1192,41,268,6,9,2,17,13,25,20515,37,33,780,21,20511,45,1440],[]),
(0xb007ef8980e38000,[0x692216c09440,0x9885952408c00,0xd223942852c00,0xd822156701820],[16431,16407,1324,276,6,2,9,512,14,17,45,41,24615,29,25,916,21,536,20515,800],[0x19475a1256106208023a002a0]),
(0xa807ef0ac0678000,[0xd6c1112509c00,0x82702c8c2a460,0xd223942852c00,0x82700d892ac80],[16431,16407,16403,1324,148,2,5,17,400,10,45,21,420,20519,24611,13,640,20511,160],[]),
(0x1501601f7c9818c00,[0x11455b0c018440,0xc81058458d40,0xc414980a21d00,0x31475910308800],[16431,16427,16403,1192,144,2,5,41,384,13,10,37,24611,25,17,404,24607,21,812,45],[]),
(0x1902a0540f7940cc0,[0x58911c6b51800,0xc414980a21d00,0x28471a56c09400],[16431,16427,16399,16395,16391,2,5,13,20519,37,17,556,45,21,28707,25,33,29,9,20511,41,20507],[]),
(0x1501581f7ca018c00,[0x46a1208059d80,0xc414980a21d00,0xc060956261c80,0x304821d6500c20],[16431,16403,16399,10,16391,2,13,5,20523,41,904,25,37,812,29,21,28711,45,33,24611,17,1440,532],[]),
(0xb007ee78730c0000,[0x82c0156721860,0x10cb28c4c0a000,0xd223942852c00,0x48619cac02c40],[16431,16407,1324,532,14,17,268,6,9,2,28711,916,41,37,1036,33,29,21,25],[0x1947495686106208023a002a0]),
(0xb807efc8c0618000,[0x14070988c12060,0xc0609cab13080,0xd223942852c00,0x14681102601d80],[16407,18,16399,10,16391,2,21,5,20527,1040,33,45,41,940,25,29,28715,13,28711,37],[]),
(0x3fbc1e01f3e00000,[0x100a0b12511860,0xc414980a21d00,0x8c104ca2a460,0x8a3258119440],[16411,22,16403,14,10,6,2,38,30,17,20523,33,32803,25,532],[]),
(0x2a007ef0b01e78000,[0x82c00d692a080,0xca92216103040,0xcab4988740820,0x4a81248b1b000],[16431,16407,18,16399,10,6,2,13,21,20519,784,29,1048,25,940,1444,800,400],[]),
(0x3fbe1f00f1e00000,[0xc0c088aa32480,0xd223942852c00,0x8aa3258009060],[16411,22,18,16399,10,6,2,38,25,24619,144,13,32815,28707,30],[]),
(0x3fb317807ce00000,[0x18480958022860,0x8c92b14408c00,0xd223942852c00,0x188a1b04502020],[16411,22,16403,14,16395,6,2,9,17,20523,908,29,32815,45,33,1152,24611,292,512,808],[]),
(0x1a05401f38b039c00,[0x24050ace410d00,0x86821d4b0b000,0x58752d0311000],[16431,16427,16403,14,16395,6,2,9,17,20515,25,33,684,21,37,29,32807,45,41,268],[0x158b525073106208024400380,0x30ca3ad092906208023a00e00]),
(0x2a007ef8b80e38000,[0x2c07130612a480,0xcab4988740820,0x148b60c0611c20,0x450b1691a080],[16431,16407,18,14,16395,6,2,21,9,24615,33,780,25,41,1048,37,940,268,288,1024,1444],[0x316a4a0e62906208024400680,0x1d68625462906208023c00a80]),
(0x3fb311f60ce00000,[0x46a208cc020a0,0x4c82888a03060,0xd223942852c00,0x4861a980120a0],[16411,22,16403,14,16395,6,2,9,20523,908,32815,17,1024,28711,45,532,41,25,296,804],[]),
(0x34007e43b319e0000,[0x14030a56713080,0xd223942852c00,0x104019d6562420,0x14030a56461c40],[16431,16407,18,16399,10,2,16391,21,45,25,20519,33,37,768,13,5,29,32811,41,24611,20511,136],[0x1ccc5a9282906208024600680]),
(0x3000ff807ffe00000,[0x14cb20c4c0a400,0xcab4988740820,0x2d202b0c110c80],[12335,16423,1068,30,16411,22,25,18,14,10,36907,16391],[]),
(0x26007effff0000000,[0x1d6620c4c09400,0xccb114870b000,0xc072142b33040,0xd223942852c00],[16431,16415,26,1304,684,18,14,10,6,2,21,34,36903],[]),
(0x2306001fc070f9c00,[0xd8b5204509000,0x24050ace410d00,0x98852c6121c00,0x6722d4c12020],[16431,16427,1196,552,14,17,932,41,652,45,284,29,6,9,288,33,16419,21],[]),
(0x98461800fc0fbc00,[0xce912c8c0a800,0x820591493b060,0xd223942852c00,0x4b3a54c09060,0xceb6254408040,0x12a11d8309160],[16431,16427,16423,1064,420,10,6,13,2,41,33,940,32791,29,804,540,37],[0x30ab2292732062080242008a0]),
(0x15013118c00f83dc0,[0x80c50d2b0a0c0,0x9830990a02560,0xd223942852c00,0x808305891a960,0x5691a84c020c0],[16431,16427,16419,16411,672,33,408,13,9,268,6,2,25,292,20519,41,45,28703,1312,37],[]),
(0x98479800fc0f8c00,[0x4e902c8a1b040,0x250730c4509000,0x98b1a4e409400,0xd650918049c40],[16431,16423,16415,804,540,37,144,2,5,17,428,28707,10,168,45,29,13],[]),
(0x2306003fc07ef8000,[0x102c0090a59460,0xc0c208282ad40,0x88a5958102060,0x40c5946412900,0xd223942852c00],[16431,16427,16419,936,672,41,788,1,556,14,45,10,6,2,17,32807],[]),
(0x2604604f7f7e00000,[0x46b3088c028a0,0x8251818a21960,0xaa20c2613160,0xd223942852c00,0x584119602a860],[16431,16411,1068,664,18,21,1312,25,1168,424,45,10,6,2,13,32799],[]),
(0x260470477f7e00000,[0x15661b0040a440,0x4cb03062228a0,0x8250196c1a880,0xd223942852c00,0x2cc9030a118880],[16431,16411,1068,664,18,14,21,6,2,16395,296,45,9,24619,24615,25,32799],[]),
(0x27003effff0000000,[0xccb3888c09400,0xc87088cb030a0,0xd223942852c00],[16415,26,22,16403,14,10,6,2,34,17,36903,20527,1300,556],[]),
(0x27801effff0000000,[0x1c6a11181300a0,0xcab2300711820,0xd223942852c00],[16415,26,22,18,16399,10,6,2,34,29,36903,428,24623,1300],[])]

set_option maxRecDepth 9999 in
private def da_12_5 : Ds := [
(0x7ffc01f1f0000000,[0x1d833148912020,0xc414980a21d00],[12319,26,22,16403,14,10,6,2,29,24619,1172,34,37,45],[]),
(0x19ff8000007ff8000,[0x146c205004a840,0xc414980a21d00],[12327,34,16407,18,14,10,6,2,37,20523,29,928,26,21],[])]

set_option maxRecDepth 9999 in
private def da_13_0 : Ds := [
(0x1fc3f8fe7f7ffe00000,[0x44059949194e0],[46,42,38,34,30,22,18,14,10,6,2,28699,25,32819,49],[0x6b16a4a0e6290620800000007f,0x6a9283998520c4102c00200081,0x6a50731584188205a800400083,0x6906208188398ab52400600087,0x61062081ab525073140060008f,0x62507315ab510620800040009f,0x6a50732d4520c4103000800181,0x6a0e62b1641882052400a00183,0x69cc5231631040a4a000c00187,0x69cc52316a4a06208000e0018f,0x6ad4941cc520c4103001000381,0x6a928398a41882062c01200383,0x6b16a4a0e31040629001400387,0x62d4941cc520c4103400800781,0x6b168398a41882052401600783,0x5b14941cc520c4103400200f81,0x3b58b525062906208001801f80]),
(0x30000ffc01f1f3effc00,[0x44059949194e0],[12339,34,30,26,22,28711,1200,1324,28719,2,6,10,14,37,17,28691,49,45,41],[0x5a9ac4a0e62906208001a00c00,0x5b54c20c41025073140040101f,0x6b16a398a448c4102001c01021,0x6b16a18820498a441c01e01023,0x6b16a188204a0e629002001027,0x6b16a398a44a0620800220102f,0x6b14b3148838c4102401e01061,0x6b16a290694082039802401063,0x6b16a2906941cc208002601067,0x6b14b41cc520c41024020010e1,0x6b14b39841014834a0026010e3,0x6b14b40c4101cc5224022011e1,0x5b58a4a0e629062080004013e0]),
(0x3800f003e1f1f3effc00,[0x44059949194e0],[16435,24623,1072,30,26,22,38,14,10,6,2,33,556,17,1444,41,49,45,28715,1556],[0x6b16a498a440c4101c02800221,0x4b14b69cc520c4102002200a01,0x525ac5a0e62906208001600e00,0x63528398a450c4102c01e01021,0x6b169414835082039802a01023,0x6b1694148351cc208002c01027,0x6b16941cc520c4102802e01061,0x6b16a4a0e62882020c03001063,0x6b1683a8c520c41024032010e1,0x5352c5a0e62906208000a011e0]),
(0x23838003e1f1f3effc00,[0x44059949194e0],[20531,20527,1328,38,34,26,22,14,10,6,2,556,41,49,29,45,17,1568,1428,28703],[0x6b167328a448c4102003400121,0x6b1683a8c54882020c03600123,0x6b1673292520c4102003800161,0x621aa290e648c4102c03800321,0x625a62910750c4102c02000821,0x629a2080e6594834a002c00823,0x625a62914838c4102c03200861,0x62da73154941062080012008e0,0x635283a8c520c4102c02001101,0x6354732c41014834a002c01103,0x6352a41cc520c4102c03201301,0x6356a4a0e62906208001201700]),
(0x3c000781ef0f01e7bfc0,[0x44059949194e0],[20531,24623,42,1192,34,26,22,18,10,6,2,944,45,37,13,49,1440,29,28687,1552,1536],[0x6b0e65a8a41a44102003a00111,0x634835244102d0731403600113,0x6b1075a8c520c4102403c00131,0x6b16a39841020a41a403a00411,0x6b16a41c41024c520c03c00413,0x6354920d073144102c03600431,0x6b16a4a0a419c4101803e00511,0x4b16d41c62080c522803200701,0x4b1075b4c52286208003200d10,0x6b16a4a0e62906208004000f00,0x5352862c62080e629000c0100f,0x63528398a41ac4102802401011,0x634833144102d0752403001013,0x6b128398a41ad4208004201017,0x634c520d075244102c03001031,0x6b16a4a0e62906208004401033,0x6b0e64a142080a41ac04201071,0x5358b4a0e62906208000c010f0]),
(0x31c1c07000f0f1e7bfc0,[0x44059949194e0],[20527,42,24627,808,22,18,2,6,10,25,34,30,45,432,1296,13,49,1564,28711,37],[0x6b107315641a84102404600091,0x6b128399652286208004800093,0x6b1073156a20c4102404a000b1,0x4b107598a41a84103404a00191,0x6b16a3992520c4102004c00481,0x6b16a41d22080c520c04e00483,0x6b16a315241a04101c05000491,0x6b16a49cc520c4102005200581,0x5b0e6290694344102804200c11,0x5b4c5104041b14941c03000c13,0x6b1282906b3984102805400c31,0x6b16a4a0e62906208005600c70,0x6352839942080a41ac02601081,0x6b14941d62080c520c05801083,0x6b12859cc520c4102805a01181,0x334a462d4941c6208001401380]),
(0x303d80600f0f01e7bfc0,[0x44059949194e0],[16431,42,24591,10,6,2,34,26,22,18,13,28703,29,424,1568,1408,45,28711,49,37],[0x6b0e65a8a41a44102005c00111,0x6b16a4a0c521c6208005e00510,0x5a9ac4a0e62906208004000c0f,0x6b128398a41ac4102806000c11,0x6b14941c4102cc520c06200c13,0x5b14941c833144103405800c31,0x6b1075a8c52246208006401110,0x5352862ce62906208006601300]),
(0x71c1f87e3f3871c0000,[0x44059949194e0,0x206d31c4a0a400,0x1da34184b0a800,0x92d0050438cc0,0x5a910105390c0],[20515,30,26,20491,6,2,42,38,18,14,33,28719,9,280,21,28695,49,1024,45],[0x6b16a4a0e629062080068001c7,0x6b10758820315441a406a00209,0x6b0c55106941d6208006a00248,0x6b0e65948a1892102006c00249,0x6b107598aa4906208006e00258,0x6b1241882041d662a806e00609,0x1b58b508204a0e629007001038,0x6b128594833994208007201208,0x6b1285948351cc208007401218,0x6b147308204a16520c07401608,0x1b528398a462d4208007001e00]),
(0x187ff0000001f3effc00,[0x44059949194e0],[12331,38,24595,14,10,6,2,30,26,22,1060,33,28719,17,1456,49,45,41],[0x6b168398a450c4102407600621,0x6b169414835082039807800623,0x6b16941cc520c4102807a00661,0x5b58a4a0e62906208007c01800]),
(0x26030011f700fe07bfc0,[0x204b3112c194e0],[16435,16431,24615,812,22,18,10,6,2,25,24591,13,49,816,45,928,428,28707,41,37,1552,1536],[0x5a9a7431262906208005e00380,0x6b16a4a0e62906208007e00580,0x5b54c49d062906208005e00680,0x6ad883a9262906208007e00700,0x6b16a4a0e41984101408000811,0x41daa4b1662906208007600980,0x6ad883a9241984101408001011,0x434ec5a9262906208007601600,0x5b588398a41a84102408001811,0x6b16a4a0e52186208008201813,0x6b16a4a0e620c4101408401831,0x6b16a4a0e62906208008601870]),
(0x27030018f380771c1df8,[0x44059949194e0],[16431,20531,24615,684,18,14,26,6,2,300,9,21,1316,45,928,49,29,1048,33,1420,1408,768,1328,1536],[0x6b16a4a0e62906208008800540,0x6b16a4a0e62906208008a00640,0x6b16a4a0e62906208008c00700,0x6b16a4a0a4188e101808e00809,0x6b16a4a0a4188e60800900080b,0x6b16a4a0a438c4101809200819,0x6b16a4a0e6188a101009400849,0x6b16a4a0e620ca208009600948,0x4a1ab530e629062080060009c0,0x6356a498202910311c08201009,0x4b50c5a8e62906208007801600,0x531a84ace61040520c03a01807,0x5b1a7320a41894102408e01809,0x6b16a4a0a4188e60800980180b,0x6b16a4a0a438c4101809a01819,0x6b16a4a0e62906208009c01838]),
(0x241f0018f38c071c1df8,[0x44059949194e0],[16431,20515,24627,944,26,18,14,6,2,684,1192,9,21,1312,49,29,33,1560,37,24587,1420,1024,45],[0x6b16a4a0c51040419c09e00501,0x6b16a4a0c51040419c0a000601,0x5a1aa4b0e62906208008c00700,0x6b16a4a0e620ca20800a200848,0x6b16a4a0e6188a10100a400849,0x6b16a4a0e6290620800a600858,0x6b16a4a0c520ce20800a8008c8,0x3996a6b1281040520c04200907,0x6b16a4a0a4188e10180aa00909,0x6b16a4a0a4188e60800ac0090b,0x6b16a4a0a438c410180ae00919,0x4b58b428e6290620800b000938,0x6b16a4a0e620ca20800b201048,0x4b50c5a8e6290620800b401600,0x5b1a5320e920d420800a201848,0x531a84ace61040520c04c018c0]),
(0x24c30021ef0c01e7bfc0,[0x44059949194e0],[16431,20531,20515,944,26,18,672,33,10,6,2,21,428,13,29,1316,49,24615,45,41,1408,1560,1040],[0x6b16a4a0a4398620800b600310,0x6b16a4a0a4398620800b800610,0x6b16a4a0e6290620800ba00700,0x6b16a4a0e620c410140bc00841,0x6356a498e81882029009200843,0x6b16a4a0e62904100c0be00851,0x6b16a4a0c520c4101c0c0008c1,0x6356a498832a04101c09600911,0x4a1ac5a8e6290620800c200930,0x6356a494c820c4101c08401041,0x4b50c5a8e62906208007a01600,0x5b1a62a0ea20c410240bc01841,0x6b16a4a0e6290620800c4018c0]),
(0x21e30003fe01f3e39c00,[0x11691b40611420,0x116968c2511800,0x44059949194e0],[16431,20499,14,24627,780,22,30,17,6,2,300,25,1316,33,24615,49,9,41,28707,532,45,1564,1408],[0x6b16a498a8390620800c600620,0x6356a48c47404052180ac00839,0x525ac5a0e6290620800c800878,0x6b16a4a0e520c460800ca00883,0x6b16a4a0e628c410100cc008a1]),
(0x23c30011f708f007bfc0,[0x44059949194e0],[16431,16415,24627,1072,1180,1316,45,428,10,6,2,22,18,13,25,41,49,28699,37,912,29,1568,1408],[0x5a1a649d85228620800b600290,0x6b16a4a0e5218620800ce00610,0x5216c49da62906208005e00680,0x59988395a41a84102409600891,0x6356a49cc3120a40800ae00893,0x6b16a4a0e620c410140d0008b1,0x41dac5a926290620800d2008f0,0x599883a9a520c4102408800901,0x6b16a4a0e520c410180d401101,0x4358b524e6290620800d601500,0x428ec5a5a62906208006401600,0x61d6a4a1a62906208007e01900]),
(0x38000fbc1e01f3effc00,[0x44059949194e0],[16435,24619,38,1444,560,14,10,6,2,30,26,22,17,33,41,32803,49,45,1536],[0x62d49698a440c4101c08600221,0x6b16a49cc5410620800d800a20,0x62daa4a0e6290620800da00e00,0x6b168398a450c410240dc01021,0x6b16941483508203980de01023,0x6b1694148351cc20800b001027,0x6b16941cc520c410280e001061,0x6b16a4a0e62882020c0e201063,0x6b1683a8c520c410240e4010e1,0x5b58a4a0e6290620800e6011e0]),
(0x7038008eb8380fc1df8,[0x44059949194e0],[16435,16431,24619,812,920,1200,49,18,14,6,2,9,304,45,29,33,41,21,28695,1316,1312,37,25],[0x6b16a4a0e6188a10100e800109,0x399a94298b2906208005c001c0,0x6b16a4a0e620ca20800ea00248,0x3b56a4b106290620800d400580,0x3b4cc5a9282906208005c00700,0x5b588399492906208008a008c0,0x5b1aa499072906208008a01600,0x5358b4a0e62906208003e01807,0x5b588398a41894102409401809,0x6b16a4a0e6188a40800ec0180b,0x6b16a4a0e628c410100ee01819,0x3b58b51928290620800f001838]),
(0x2862c00f1e0070e39df8,[0x1d681b081300a0],[20531,20527,24619,812,22,30,14,2,6,25,548,1192,45,49,17,33,304,9,1308,1164,41,37,1556,24611,1428,1536,1408],[0x6b16a4a0e3118a10100f200089,0x6b16a4a0e6290610080f4000a9,0x6b16a4a0e3118a10100f600289,0x5a9a762124198a208005000298,0x6ad89518a3120e10100f600489,0x5b54c398a41a12208005000588,0x6b16a498a41a0e20800f800608,0x32d8851481025a311c09200609,0x6b16a4a0e6290620800fa00618,0x6ad89520e4198a20800f800680,0x3316a425a10148311c09200681,0x6b16a4a0e4198a20800fc00688,0x6ad89510662a0e20800fa00780,0x5b1a7404064948312809800821,0x6b16a4948838c460800fe00823,0x62da5504043250311c0ec00829,0x6b16a49cc520c4102010000861,0x32d8850405225a311c0ae00a09,0x525ab610662a0e208006200a18,0x5b588394864840312809801021,0x6ad8950c48394860800fe01023,0x6ad8950c4521cc102010001061,0x6356a2a5043040311c0ec010a1,0x3316a425a52040311c0ae01481,0x5352c5a0e62906208006201580,0x6b16a4a0e62906208010201807,0x5b588394864840312809001821,0x6b16a4948838c4608010401823,0x5358b4a0e62906208003c01860,0x5b58940c473148102810001861]),
(0x281e6020fc03871c1df8,[0x44059949194e0,0x2ccd0250410c20],[20527,20519,24627,1072,26,18,14,6,2,292,9,936,29,49,1304,45,21,1152,41,37,1316,1440,684,1420],[0x6b16a4a0e6188a101010600049,0x6b16a4a0e6188a40801080004b,0x2b16a4a0c7189a101010800149,0x5a5a4618a7081431200f600249,0x6b16a4a0e6188a101010a00449,0x6b16a4a0c51040419c10c004c1,0x6b16a4a0c51040419c10e00601,0x6b16a4a0c51040720c11000603,0x3ad8952062080c52340fe00609,0x6b16a4a0e62906208011200640,0x629a95a0e5104041980fc00641,0x3316a41d2d20ca20800a600648,0x6b16a4a0e629062080114006c0,0x6b16a4a0c520ce208011600908,0x6b16a4a0a4188e101811800909,0x6b16a4a0c53906208011a00918,0x3998b6a9282906208005400a07,0x5a1a761820189452240ac00a09,0x6b16a4a0a4188e608011c00a0b,0x4b50c398a450c4102c0ac00a19,0x4358b524e62906208011e00a38,0x6b16a4a0c520ce208012001108,0x6b16a4a0c53906208012201118,0x6b16a4a0e620ca208012401148,0x4b1aa42ce61040520c05a011c0,0x2a8e85a58d20cc20800d001448,0x4b50c5a8e629062080126014c0,0x531a85a4e61040520c05201900,0x5b1a7424c520d420800a801908]),
(0x2862c040e6078f039df8,[0x44059949194e0],[20531,20527,20519,816,22,30,2,6,14,1060,9,25,49,300,1308,45,41,1408,1556,37,1164,17,33,28691],[0x6b16a4a0e629061008128000a9,0x6b16a4a0e4198a208012a00288,0x42da5490c31298101c0a400289,0x6b16a4a0e62906208012c00298,0x42da7498a41a9820800a800388,0x6b16a4a0e4198a208012e00488,0x4356a3a584198a20800c000498,0x1b16a425a6390a20800be004a8,0x5a12c698a419d4208012200588,0x6b16a4a0e62906208013000618,0x5990c69d24195420800a600688,0x5b54c4a0e62906208004e00780,0x6b16a4948838c4101813200821,0x6356a39486484081880fe00823,0x6b16a48c48398a101013400829,0x6b16a49cc520c4102013600861,0x599886840311d452240ae00a09,0x525ac5a0e62906208013800a18,0x5b5883148750c4102409a01021,0x6356a394864840818810401023,0x6b16a49cc520c4102013a01061,0x6356a2250538c410180ee010a1,0x2358b1a928398a20800e201460,0x3b56a2a586410620800d0014a0,0x52d2c6a0e4198a208005801580,0x5b5883148750c4102409201821,0x6256a6a0e4198a208013001860]),
(0x20cf8001ef0f01e7b300,[0x340c0a86541120,0x34070a969220a0,0x44059949194e0,0x2ca3209a709800,0x465111a95a000,0x1690a1a411460,0x9a41a1690b000],[20527,20487,2,24627,34,26,944,18,10,5,640,21,41,1416,428,1312,45,144,37,49,29,1152,13,1560,1192,1432],[0x4ada7320625302029011800113,0x6b16a4a0e61882029013c00141,0x6b16a4a0e6080a418813e00145,0x6b16a4a0e62902018814000151,0x4316a398a4188204b413a00431,0x6b16a4a0a43986208014200510,0x6b16a4a0623982029014400511,0x6b16a4a0e61882029014600541,0x2316a4b4e8298201880cc00550,0x6b16a398a4188204a014800701,0x5b58a4a0e6290620800440080f,0x6356a290623a50608011c00817,0x5a9ac4a0e62906208014a00833,0x6b16a399282906208014c0084c,0x6b16a18928398a408014e00854,0x6b16a4a0e6188a408015001144,0x1358b5250731483080152014c0,0x6b16a4a0e62906208015401540,0x5b54c4a0e62906208015601700,0x531ab080e6290624a00480180c,0x5b1a70810a290c91880ca01844,0x6b16a4a0e629062080158018c0]),
(0x3c00079e0f0f01e7bfc0,[0x44059949194e0],[20531,24623,432,10,6,2,38,34,26,22,18,13,940,49,1440,1536,29,45,24619,41],[0x5b107334a41a84102409c00111,0x62d483b441024c520c10200113,0x4ad483b0833144103413000131,0x6b16a398a41a4410200f000311,0x4b1683b4c5228620800e400910,0x53169434a4398620800e000930,0x4b58b41cc5228620800d200b10,0x62daa4a0e62906208000e00f00,0x6356a4a0e62906208000c0100f,0x6b168398a41a84102415a01011,0x63542080a41ace64a00b001013,0x6b168398a41a92208011e01017,0x6b16520d283984102815c01031,0x5b1a2080833150752413801033,0x4ad820814520d0733415a01071,0x5b58a4a0e62906208015e010f0]),
(0xe028c4c00707f039df8,[0x44059949194e0],[16435,20527,20523,1196,932,816,22,41,49,14,6,2,17,28683,25,45,9,29,37,552,33,928,1428,1292],[0x6b16a4a0e628c4101016000121,0x6b14b424e3118a101016000209,0x41dac5a9262906208016200380,0x5b50c3a544198a20800a000580,0x5b58849d46290620800a000a80,0x62da241d46214610240f401029,0x5b50c218a101d231280a401409,0x5356c424e4198a208005001418,0x5b588310a7484031280a401821,0x5358b4a0e62906208005001860])]

set_option maxRecDepth 9999 in
private def da_13_1 : Ds := [
(0xc0e985800c0c1e7bfc0,[0x352c42ca1380c0,0x350c4a8e128080,0x44059949194e0,0x352c428e128080,0x350c4aca1380c0],[20531,20527,20523,1196,26,18,10,2,164,41,33,5,1024,29,49,21,940,37,45,24599,160,1432,1296,13,28687,1544],[0x6b16a4a0e62906208016400055,0x6b16a4a0e6080a418816600145,0x6b16a4a0e62906208016800154,0x6b16a4a0a4188e608016a001c4,0x6b14b42420398a418816600215,0x531a64a062290eb08016a00234,0x1316a4a0c72146d08016800254,0x4a1ac5a8e62906208016c00303,0x4acad31c202206253010800311,0x4ada5398880806253010800341,0x4b56a11c204308619412800415,0x4b56a430203986229013a00503,0x5b52c2182041c622a810a00511,0x4b50c52ca43986208004800530,0x4b54b3890c0808619412800845,0x4b54b620e60806229013a00a03,0x5b58931107080622a810a00a41,0x4b5885a8e62906208004800ac0,0x5b1a6188a9220ea08013e01054,0xb16a034624a0e62901580140c,0x6b16a4a062398a408016e01414,0x5b1aa4a020398a418814801430,0xb14b68128188e62901580180c,0x6b14b424e6188a408016e01844,0x5b14d424e6080a4188148018c0]),
(0xa628c4c00787c039df8,[0x44059949194e0],[20531,20527,20523,1196,22,14,6,2,812,25,17,540,932,41,49,29,1556,33,1292,9,45,28683,1568,1428,908,940,1576],[0x6b16a4a0e62906100817000029,0x6356a31447491030801680002b,0x6b16a4a0e628c4101017200039,0x6a8ec4a163118a101017200069,0x6b16a4a0e62906100817400129,0x6ad87425462906100817400229,0x5a4ad31181020e312810800289,0x41d2d5a984198a208004a00298,0x6b16a4a0e520c4101817600301,0x6196a4a1a520c4708016a00303,0x51c8d2a583120c102c17200309,0x535872a48830c4102c17200321,0x2316a324e1021a31140ee00489,0x5b52c3a144198a208010c00498,0x5952c219a1020e312810800509,0x424ec52da4198a208004a00518,0x5b589310a83840312810800a21,0x435875a9262906208004a00a60,0x6b16a4a0e62906208017800a80,0x3b14b6a12520c4101810400a81,0x5b1a5219283840312810801121,0x431a952ce62906208004a01160,0x6ad87425462906208017801500,0x3a9894356520c4101810401501,0x228ec32568684031140ee01821,0x5b14d3a1262906208010c01860]),
(0x703801604f0f1f83fc0,[0x44059949194e0],[16435,16431,20523,940,796,1200,49,18,688,41,25,45,10,6,21,2,24591,33,13,29,37,1040,812,1312],[0x6b16a4a0e62904100c17a00111,0x399ac5a9282906208017c001c0,0x6b16a4a0e620c4101417e00281,0x5b4ec428c9290620800ce00540,0x3b4c84a96c2906208017c00700,0x5b58839949290620800b8008c0,0x5b1a9518e8290620800b801600,0x5b588290c33a8410240be01811,0x6b16a4a0e62906208018001830]),
(0x3381806001f1f3effc00,[0x44059949194e0],[16431,42,24627,936,26,22,34,14,10,6,2,29,24595,17,45,37,1568,49,32807,1428],[0x6a0e64a8a458c4103017c00121,0x59dac428c520c4102407e00501,0x6a928290e660c4102c0c200c21,0x6ad4920cc56082041c13800c23,0x6b1283996520c4102818200c61,0x6b16a4a0e62906208018400ce0,0x635074acc520c410280d601101,0x5352862ce62906208018601300]),
(0x24c2604610fc01e7bfc0,[0x44059949194e0],[20531,20527,20523,1196,26,18,10,6,2,24591,29,13,21,1064,672,45,1304,49,1040,41,33,1572,28703,37,1200,1536,1408],[0x6b16a4a0e62904100c18800051,0x6b16a4a0e62906208018a00053,0x6b16a4a0e62904100c18c00151,0x535864ad072906208018000170,0x1b16a4a0c72144103418800251,0x6ad884a8a43984100c18c00451,0x531ab498a441c62080180004d0,0x6b16a4a0a43986208018e00510,0x42da62a4835304101c0a600511,0x6b16a4a0e62906208019000530,0x6ad884a8e62906208018e00540,0x435692994c20c4101c0a600541,0x6b16a4a0e62906208019200550,0x6ad884a8a439862080190005c0,0x59da533083428410240d000911,0x4a1aa5b0a43986208018200930,0x6b16a4a0c520c4101c19400a01,0x5b589520622902039813a00a03,0x6b16a4a0833984101419600a11,0x4b5885a8e62906208019800a30,0x6ad884a8833144101c19401201,0x5b1a8524a41882039813a01203,0x6ad884a8e620c4101419601241,0x4b1aa5a0a439862080198012c0,0x5b4ec3150a20c410240d001441,0x4b50c5a8e629062080182014c0,0x6b16a4a0e62906208019a01a00,0x5b58851c83314410240c001a01]),
(0x3c00701c01f1f3effc00,[0x44059949194e0],[20531,20527,42,1192,34,26,22,45,944,14,10,6,2,37,29,560,49,17,1440,1556,1536],[0x6b0e65a8a448c4102019c00121,0x6b1075a8c54882020c19e00123,0x430e652d2520c4103419c00161,0x5b10d290e650c410240c400421,0x5a5ac314835082041c13000423,0x62d4d3992520c4102019a00461,0x62d4d4a0a438c4101818000521,0x6b16a41cc5490620801a000720,0x6a507530c520c4102c0d200d01,0x5a9ac4a0e62906208018400f00,0x6b128398a458c410281a201021,0x6348331507588205240e201023,0x6b1283996520c4102819801061,0x5352862ce6290620801a4010e0]),
(0xe03302301807f039df8,[0x25875340611420,0x29a76244609400,0x44059949194e0,0x352b530e509840],[16435,20527,20523,1068,304,6,2,22,25,14,9,808,41,45,1172,49,37,33,816,28691,29,17,1060,24607],[0x62da23a9051988102412801029,0x62da53a904484031180f601421,0x62da93a904198a208012c01460]),
(0xa63302310087c039df8,[0x2d2c3b40410c20,0x312b5340611420,0x44059949194e0,0x1da14ad4301040],[16423,20531,1456,804,22,14,548,6,2,17,9,25,304,37,29,45,1300,41,49,908,292],[0x6b16a4a0e6290610081a600229]),
(0xe033010e076730c61f8,[0x44059949194e0],[16435,20527,20511,1328,808,22,14,25,560,45,29,6,2,17,41,1172,37,24587,33,816,9,49,932],[0x6b16a4a0e3118a10101a800209,0x41dac5a926290620801aa00380,0x6b16a4a0e520c410181ac00501,0x5b5883a924198a20800c600980,0x5b1a5191223994102012801029,0x62da431d41024a312018a01409,0x2358b52468398a208019e01418,0x435673106a6152208018c01428,0x4a16c51da62906208012201460,0x5b58629c83121410240cc01809,0x6b16a4a0e6290620801ae01818]),
(0xc0f6001e0ccc6183fc0,[0x589181a23acc0,0x1d69199ac08800,0x589180ed12cc0,0x44059949194e0,0x481a56669c20,0x1c6a12581680c0,0x1d691984d0b000],[20531,20527,20519,932,26,18,2,10,164,29,49,45,5,1304,37,21,1024,41,33,944,172,28695,13,24591,676,1560,1408],[0x5b1a2004c41a8e54a016400055,0x6b16a4a0e6290201881b000251,0x4a1ac5a8e6290620801b200303,0x531a6214203a46242c18a00311,0x6b16a4a0e6290620801b40050c,0x435673114c2a46208018a00650,0x4b50a5b020290623981b2006c0,0x4b58b428e6290620801b60180c,0x6b16a4a062398a40801b801814,0x6b16a4a0e6290620801ba01830]),
(0xb83c004e0758303e1f8,[0x44059949194e0,0x5a91010c3aca0],[20531,20527,20515,812,14,6,2,24587,33,41,920,25,29,1308,37,684,21,45,1172,49,17,9,1060,1576,676,1568,796,788,28691,1072,284,1548,1420,1536,1408,896],[0x6b16a4a0e6290610081bc00089,0x5b58312504315470801660008b,0x635662a9231208101c1a6000c9,0x4ada5510cc38c4102010a000e1,0x53583125043156101c16600129,0x6b16a4a0e6290610081be00209,0x6356a49cc41150100c1b000229,0x531a620d0559d2208018c00268,0x6b16a4a0e6290610081c000289,0x315ac5a928390620801c2002e0,0x62da4488ca3950100c1b000309,0x6b16a4a0e6290620801c400328,0x4ada5620ca39062080124003a0,0x1316a4a0e628c810341be00449,0x62da3289265208101c1a600489,0x6b16a4a0e628c410101c6004c1,0x4b56c51cc520c4102010a00581,0x535873216929062080196006c0,0x5358522d0619d2208018c00708,0x334a859d2c510620801c200780,0x5b58520c4641d4102414000829,0x6b16a4a0e6290610081c800849,0x3316a495a8390620801ae00858,0x6b16a4a0e6290620801ca00860,0x5b5873148a40c4102414400861,0x6b16a4a0e6290620801cc00868,0x5b1a62204519d4102414001109,0x6ad86494ea410610081c801409,0x32d8849daa290620801ae01418,0x6ad86494ea410620801ca01500,0x5b1aa3208728c4102414401501,0x6ad86494ea410620801cc01508,0x6b16a4a0e6290610081ce01809,0x3358b524a8390620801d001818]),
(0x1e03c001e0f70e07bfc0,[0x18859c6511020],[20531,46,24579,38,28715,30,22,18,10,6,2,24591,13,25,1060,49,41,33,812,1308,428,1536,24611,1552],[0x6a0e62b1641a8410241d200091,0x6a50102d43130e629016c00093,0x6a0ec598a41a8410241d400211,0x6a50a58405230623981b200213,0x4a0eb618aa20c410341d400231,0x698a859d241b0410281c200291,0x5a50c69cc520c4102812600381,0x52507331a522c6208018200690,0x4a0ed62d46290620801d600780,0x531a5221673246208019000890,0x5b5841a4e62a84102012c00891,0x5b5852214939862080190008b0,0x4adaa61cc520c4102011400a01,0x5b58951062080c541c0fa00a03,0x42d2c518a419c4103412200a11,0x6b16a4a0e6290620801d800a80,0x4adaa618e520c4102011200a81,0x531a63a1652246208018e00a90,0x6a926290683b04102c0c801811,0x6ad4520407330624a014a01813,0x6a928398ac20c4102c1da01831,0x4b58b520e6290620801dc01870]),
(0x2860f04cf80070ec61f8,[0x19892b40811c20,0x19a96144809c00,0x44059949194e0,0x35023a58430ca0,0x3128034e2304a0,0x312811da0284c0],[20531,20519,1328,804,22,30,14,6,2,33,24587,25,1044,796,37,49,1448,17,9,45,1164,28691,41,1536,1408],[0x6b16a4a0e3118a10101de00089,0x635641292838cc10141c8000a9,0x2b1694106a698e2080196001a8,0x5b585304094114311c16e00229,0x3b56862546290620801ae00298,0x29d666254868c820801cc002a8,0x4b567429862906208011a002e0,0x2316a49d03114c10341de00489,0x5b587414810194312415400a09,0x6b16a49cc520c480801e001403,0x6b16a4a0e520c410181e201481,0x5358b4a0e6290620801e401580]),
(0x3e000781e7070e07bfc0,[0x25033b40b12820,0x44059949194e0,0x1c0b0b54348900],[20519,34,30,24627,1436,42,22,18,37,10,6,2,432,45,25,49,13,32795,1192,1552,1536],[0x5b0a4081a7328624a015800093,0x6b16a29067324410201e600411,0x4314b29069398410341e600431,0x62d49315a41a04101c1ae00491,0x5b54c1040520d0732411e00781,0x530e64a1a522c6208019800c90,0x6b16a4a0e6290620801dc00f80,0x634c5104083ac8352415201013]),
(0x1c00e181ef0301863fc0,[0x21890344719820,0x1a96202611c60,0x10254006b51c40,0x9a64b10b08c00],[16435,20515,1456,928,26,18,28695,10,29,13,152,2,5,45,432,49,24619,33,41,944,37,21],[0x6b16a4a062398a40801e800114,0x5358b4a0a43986208006c0180c]),
(0x180ce1a18f0301863fc0,[0x58a401a3308e0,0x5896810719840,0x18a40483388c0,0x34c93a90501020,0x34471a90b0a400,0x34050b14238cc0],[20531,20523,1072,1448,26,928,18,10,2,5,152,29,13,45,41,49,33,28695,37,944,384,21,1544,896,1560,1280],[0x6b16a4a062398a40801ea00017,0x6b16a4a0e6290620801ec00055,0x3316a4a0623b4850801ea00314,0x6b16a4a0e6290620801ee00330,0x4a1ac5a8e6290620801f000603,0x3b1a65a820188a44a01b60110c,0x6b16a4a062398a40801f201114,0x6b16a4a0e6188a40801f401144,0x4a96d430e6188202901e0011c0,0x6b16a4a062398a40801f601814,0x1358b52507314830801f801830]),
(0xcc0e1e1ec0001863fc0,[0x192c41c4509000,0x1a96206711820,0x1a34312611c20],[16419,20531,1456,928,26,18,672,10,29,5,2,152,21,37,45,416,13,28715,49],[0x5356722062331250801f200314,0x6a96962020188a43981ee0050c]),
(0xe0303930181fc0ffc00,[0x25875340509840,0x46a2258713400,0x30ea1b44b09000,0x44059949194e0,0x1d891b40b11020,0x88a1a58768400],[16435,20523,20519,1456,940,816,22,49,14,41,6,2,9,292,45,25,33,24595,37,17],[0x6b16a4a0e6290620801fa01828]),
(0xf03219180c0f6183fc0,[0x469128ed33000,0x182801d4368920,0x9aa3b0cb08c00,0x344a3b0cb08c00,0x34cc3a8690a000,0x923330e402820,0x1d43489a60a000,0x3523530c509000,0x34ec328690a000],[20531,20523,20519,932,18,10,2,20487,5,37,29,1052,800,33,49,41,168,25,13,688,45,408,21,176,1048,164,1436,676,1552,1168,1536,1280],[0x63567310402a8694041ec00055,0x53567310402b1230a01ec00095,0x3998a6aca9189040801f4001c4,0x6b16a4a0e6290620801fc00215,0x6b16a4a0e6290620801fe00254,0x6b16a4a0e62906208020000294,0x6b16a4a0e6188a408020200544,0x1316a498a7190204341c800611,0x4b5683a8cc188202901e200740,0x2b58452d283986208006c0088c,0x6b16a4a0e62906208020401015,0x6b16a4a0e62906208020601403,0x6b16a4a0e62902018820801411,0xb16a4a00d290623981ba01430]),
(0xc63039308087c0ffc00,[0x31275340509840,0x25845344609400,0x258351c4609400,0x86a231270b400,0x346a2300b09c40],[16423,20531,1456,292,6,2,22,9,812,14,41,17,33,20499,25,45,49,804,1280,37,1036,24607],[0x6356a49065408e101820000229]),
(0x181f03870383f7ff8000,[0x11a928c4c0ac00,0x582580a721860,0x4b098aa22460,0x5ab100aa22460,0xca92184c0ac00],[24627,46,38,24619,30,26,18,14,6,2,684,21,41,292,9,49,33,1068,1548,1280,1060,268,1560,1304,640],[0x6a5073148c1896102820a00049,0x6a5073148c1896a08020c0004b,0x625073148d58c4102820c00059,0x625073148d58c4a08020a0005b,0x6a507330a41896102820e000c9,0x6a507330a41896a080210000cb,0x69cc9430a45040312c210000d9,0x59ccd614834a1420800540020f,0x6a0ec598aa20d2208021200248,0x69ccc5948a1892102021400249,0x51ccb48c4d614810201e000259,0x4a0eb628c520da2080212002c8,0x69ccc5a8a418921020216002c9,0x41ccd62d491040520c06800607,0x5a9283906c104062b41da00641,0x6a928398ac1040b20c21800643,0x5a9262b107104041b40c8006c1,0x1b58b518a41040941c1dc007c0,0x5b587314831040942805400839,0x6b168398aa104041a421200841,0x6b1673148a0810312421400849,0x52d2730c4d0810c2901e00084b,0x4ad883a8c5104041b4212008c1,0x6b167328a408103124216008c9,0x6b16a494831040732021a00a01,0x5b1a9514831040839821a00a03,0x6a92c594833990208021a00a08,0x531a9588203150419c11000a09,0x531a9588203150720c10e00a0b,0x5a54c6948341cc208021a00a18,0x5256c68820390662a010e00a19,0x42d2c51067104062b411a00a41,0x6b16a498a81040720c21c00a43,0x4314b49067315a208011a00a48,0x62daa49488188e101820600a49,0x6a92c598a83906208021c00a58,0x42d2c51c83104062b411600ac1,0x4314b49c83315a208011600ac8,0x4b56c5148341cc208011e00bc0,0x4358732d492906208006801838,0x5a0ea4906c315a20801da01848,0x6a0ea498ac5906208021801858,0x598aa4b10720da20800c8018c8,0x1ad4d618a44a0e20801dc019c0]),
(0x3800c383fe01830ffc00,[0x9890346821c20,0x30e44344509800,0x250730c4509000,0x9a9600670a080],[16435,20515,30,20491,6,2,22,14,9,560,28715,33,25,17,45,816,24615,284,1556,49,37,1192,1316],[0x6b16a498a83906208021e01038,0x635651a926410e20801fa010a8,0x4b58a590662a0e208006a01818]),
(0x3060c3c0fe01830ffc00,[0x31093b40611420,0x450a98339100,0x212d61c4609400,0x34060a98438d00,0x3026115a0424e0,0x306d0212711420,0x5a5100e941180],[20531,20515,30,20491,6,2,14,22,9,552,33,24619,1024,41,1572,284,49,816,45,1292,25,17,1308,1556,268],[0x6b16a48c48398a101022000029,0x3b5652254830d820801fa004a8,0x2b58b5106941cc208007400a18,0x6b16a49068398a208022200a28,0x6b16a49068398a208022400c28,0x1b58b525073148208022600c60,0x6b16a498a83906208022801220,0x6b16a4948838c4101822a01221,0x4ad8d520e6290620801f801860,0x5358b498a83906208006e01a00,0x63567498a85106208021e01a20])]

set_option maxRecDepth 9999 in
private def da_13_2 : Ds := [
(0x2980c3c3f801830ffc00,[0x1a30b12712080,0x212c69c4609400,0x1033a58611420,0x31272206d00440,0x1a96044722060,0x4871a12c03440,0x589101a71a080,0x312d1a08101c40],[20531,20519,1328,292,6,2,30,22,14,33,1024,9,1448,284,49,45,28699,25,37,1172,17,796,1420],[0x5356720c46624a10201f600229,0x1358a584073250520c07400a18,0x6356829067524c208022400a28,0x5358b4a0e62906208022c01580]),
(0x303c380e07f7ffe00000,[0x82d00ccb2a880,0x1a4104cb2a860,0x4ca2ac8d00860,0x44059949194e0,0xc8d2acc20a800],[20527,42,20495,10,6,2,34,30,22,18,13,24603,25,32807,49,424,1552,45],[0x5b107315aa20c410241f8000b1,0x334a44a0ec5a86208007001070,0x6b1283996a29062080226010b0]),
(0x19823c00f9867ce001f8,[0x19896944408c00,0xcb2b12410c20,0x34a83314218480,0x15a73314120860,0x1cc82b14120060],[20531,20507,22,24623,30,1068,14,6,2,25,532,17,49,560,33,9,276,1548,1536,45,1192,41,1436,780,1444],[0x6b16a49483120e101822e00069,0x6b16a4a0e629061008230000a9,0x525ac5a0e62906208023200660,0x6b16a49483120e101823401009,0x6b16a49483120e60802360100b,0x6b16a48c48398a101023801029,0x3ad2a4106c698a208012c01038,0x63567314831214102423401069,0x5b58a498a8390620801d201078,0x2298b2a121018e313414e01089,0x6b16a4a0e520c4101823a01881,0x2b58b5250419cc208023c01980]),
(0x9e23c40f8067ce001f8,[0x24cb2b40410c20,0x44059949194e0,0x196d4944408c00,0x244408dab300a0,0x15a73254220460,0x18ed2a54120060,0x1a3104cc2ad20],[20519,20507,22,24627,30,1072,14,6,2,25,548,17,9,33,1300,49,1164,808,1436,45,37,304,1576,41,1196,1536,768],[0x6b16a4a0e3118a101023e00089,0x6b16a4a0e629061008240000a9,0x3a56a40c45231a101811c00269,0x525ac598a41a0e208021800278,0x6b16a4a0e3118a101024200289,0x524ec6ad06290620801c200298,0x2316a49d03114c103423e00489,0x4b58b390662a9020801d000988,0x5b1a8398a41a54208021c00a08,0x3b16849483129a101823600a09,0x6b16a4a0e62906208024400a80,0x6b16a4a0e520c4101824600a81,0x6b16a4a0e4198a208024800a88,0x6b16a4a0e62906208024a00b80,0x6b16a49cc520c4808024c01403,0x6b16a4a0e520c4101824e01881,0x2b58b5250419cc208025001980]),
(0xe00bc1ce670730001f8,[0x14c06b0e410c20,0x19a76144408c00,0x10254006b51c40],[16435,16411,22,20511,1328,1448,25,1044,49,14,560,45,17,29,6,2,37,41,24587,33,9],[0x6b16a4a0e3118a101025200209]),
(0xb00dc38f070001c1df8,[0x21a03b0c509040,0x21a661c4408c00,0x10254006b51c40],[16435,16419,16415,1456,1196,304,29,6,2,37,21,18,9,672,14,896,28715,33,45,25,284],[]),
(0x2c007c38ec7380001df8,[0x19a03b10511020,0x1da86184509000,0x44059949194e0],[16435,16415,26,24611,1328,1448,29,664,18,14,6,2,21,45,9,24587,37,1184,304],[0x63568398a41894102423a010c9]),
(0xfc1c7f1e0000007bfc0,[0x20e14b40619440,0x44059949194e0],[16423,34,30,24603,22,18,42,32815,37,10,6,2,25,24591,13,1456,1576,49,45],[0x6b1282906732c4102823c00391]),
(0x30001ff803f3f7ff8000,[0x44059949194e0],[12339,24619,1200,34,30,26,18,14,10,6,2,688,21,37,1448,49,45,41],[0x5a9ac4a0e62906208025400c00,0x6b16a398a920c4102025601041,0x635493148b1882041c0dc01043,0x635492906b1040839815a01047,0x6b16a41cc520c41024258010c1,0x6356a290e6188204a01a2010c3,0x4b16a41cc520c410340d8011c1,0x5b58a4a0e62906208025a013c0]),
(0x3800e007e3f3f7ff8000,[0x44059949194e0],[16435,20527,1072,30,26,2,6,10,14,18,684,33,38,21,41,1444,49,45,32811,1560],[0x6b16a498a820c4101c25c00241,0x6352859cc520c410280d800a01,0x62daa4a0e62906208025e00e00,0x635262a0eb20c4102825801041,0x6354521ccb188204a00e001043,0x629a62a50720c4102c1a0010c1,0x6356a4a0e629062080260011c0]),
(0x3fc7f9feffff0000000,[0x44059949194e0],[24607,26,22,18,14,10,6,2,46,42,38,34,29,36915,49],[0x6b16a4a0e629062080018000ff,0x6a9283b0c520c4102c26200101,0x6a507330a4188205a825a00103,0x6a0e62b0831040b5240e600107,0x69cc5230620816a4a015e0010f,0x6a5075a8c520c4103026400301,0x6a0e6524a41882062c26000303,0x69cc562c831040a4a01a400307,0x62d4941cc520c4103426400701,0x6a928398a41882062c25e00703,0x5b14941cc520c4103426200f01,0x4358b524e62906208026601f00]),
(0xf00e3df007380001df8,[0x1d8969881188a0,0x44059949194e0],[16415,26,20531,24615,304,6,2,29,18,14,9,21,24599,49,280,1448,28715,908,688,37,41,33],[0x6b16a4a0a4188e1018268000c9,0x4a1ac5a8e62906208026a003c0,0x6b16a4a0a4188e101826c01009,0x6356a398a41892102026c010c9,0x4358b524e62906208026e01c00]),
(0xe60fc70e60000039df8,[0x1d896a02511800,0x250b3b40410c20,0x250730c4509000],[16419,30,20519,24627,816,22,33,14,24595,6,2,25,9,284,49,28715,17,41,796,1024,37,1556,1164],[0x6b16a49483120e101827000389,0x3156c6a9241a0e208023200398,0x2b58b5106941cc208027201c00]),
(0x1c3ff800000001e7bfc0,[0x250730c4509000,0x25015340611460],[12331,38,34,24607,26,22,18,24591,10,13,6,29,2,936,1456],[0x6b168398a41a84102426e00711]),
(0x10c26060053ac2760f1e,[0x44059949194e0,0x35855a92010460,0x35666290208c00],[16435,16431,20523,24615,168,2,10,5,24591,49,13,45,24611,41,796,936,25,176,33,17,684,29,37,21,944,424],[0x6b16a4a0e62906208027400405,0x291ac4a0e65a86208026c00430,0x2b48c4a16a3986208026c004c0,0x6b16a4a0e62906208027601805,0x2b5845a9283986208026801b00,0x4358b4a8c7214201880e801c03,0x5358b398a4100690a027401c05,0x4358b524e6290620800e801c0c]),
(0x308c6060053ac276431e,[0x15a75a92118040,0x15496ace010460,0x44059949194e0,0x2dac2a92018440],[16431,16427,20503,24627,560,10,24591,45,41,2,13,5,148,33,25,1060,796,1196,49,936,37,29,21,17,24615,1552,640],[0x6b16a4a0e62906208027800c14,0x189ac4a8c75a02029022e00c23,0x6b16a4a0e62906208027a00c25,0x4358b524e6290620800ec00c2c,0x6b16a4a0e62906208027c01014]),
(0xa827060058873039df8,[0x31a852cc118880,0x31a65a90218480,0x44059949194e0],[16435,16427,20527,680,304,6,2,14,17,9,24595,41,21,49,24615,816,33,25,1060,556,24607,45,296],[0x6b16a4a0e62906100827e01409]),
(0xc827060058873039df8,[0x2d496340311020,0x31676a82400c40,0x44059949194e0,0x31a252ce400c20],[16435,16427,20527,680,1172,816,49,14,552,29,17,6,2,25,24587,45,9,37,21,33,28707,20511,41],[0x619a55a0433914102423001409]),
(0xe024c6007807c039df8,[0x30eb5342410c00,0x250730c4509000,0x1d895340410c20,0x2d496340611420,0x29676340611420],[16435,16427,20527,1068,304,6,2,41,22,25,24603,9,14,29,17,33,24595,45,49,37,560,28711],[]),
(0x10c2466006c93c098f1e,[0x1da95308308800,0x1d846a92308800,0x44059949194e0,0x31ab3a92200c20],[16435,20527,20523,20511,812,10,2,412,45,13,5,49,176,656,29,556,33,21,25,41,37,17,1456,24615,168,1060,1432,904,1280],[0x6b16a4a0e62902018828000441,0x6b16a4a0e62906208028201045,0x6b16a4a0e62906208028401085,0x3b50c4a966290620802380108c,0x6356a4a0e4188c508027e01284,0x331a55a0445246708023001304,0x5b58a4a0a62082019c27801841]),
(0x108e466006c93c09c31e,[0x44059949194e0,0x29ab3948308800,0x29ac29cc118040,0x34eb5148308800,0x34ac51cc118040],[20531,20527,20523,20511,10,412,2,45,49,13,172,29,5,21,640,41,33,808,1184,25,1060,37,148,1552,1432,904,24615,17,1564,1456,1580,552,1304,1296],[0x3a9ac21403404464ac28200125,0x6b16a4a0e62906208028600185,0x6ad8a424a43982018828600225,0x2d8a424a13988d10c28200285,0x6b16a4a0e62906208028800305,0x32d886952451c4308016600324,0x331682b5474902010c16600381,0x189ac524e65a02029023600423,0x6b16a4a0e62906208028a00425,0x6b16a4a0e62906208028c00450,0x6b16a4a0e62902018828e00451,0x6ad8a424a43986208028e00454,0x6b16a4a0e62902018829000461,0x6ad8a424a43982018828a00485,0x1b44c4a968398a40802360048c,0x6ad8a424a43986208029000494,0x2914d3216961c2018814400823,0x6b16a4a0e62902018829200851,0x6b16a4a0e62902018829400861,0x6b16a4a0e62902018829600921,0x1b58b4a848398a40800ca00960,0x1b5423b1694142021814000b01,0x6ad8a424a43986208029201054,0x2a88d419875a4620801440108c,0x6ad8a424a43986208029401094,0x6ad8a424a43986208029601284,0x1b1ab524e6120202900ca01290,0x1a9a261d055a48608014001304,0x6b16a4a0e62906208029801850,0x4a98d3110559c2018816e01940,0x4b14d219674146208016e01a10,0x29d845a12a6986208024601b00]),
(0x10b24c6007887c038dd8,[0x44059949194e0,0x292d00c2539040],[20531,20527,20523,20511,2,24583,49,29,812,17,45,41,25,1060,21,560,33,20491,9,168,1280,13,5,392,1304,684,276,912,268,908,1564,37,1560,1432,1552,24615,1184],[0x11d8b4292530c8d0801280012c,0x424ca3ada220cac0801660018c,0x130eb429a51988908012800198,0x6b16a4a0e62906208029a0022c,0x2ad4d209033a5860802780028c,0x6ad8a4a0462146708029a00298,0x6b16a4a0e62906208029c00308,0x514c742da220d2c0802920030c,0x535895a0e6290620801a600318,0x531a95a046214670801a600328,0x43587590aa199220801c000330,0x4b5681b1473148208016800384,0x518a742d821912d08029200388,0x6356a4a0e628c4020428a00425,0x808a2ada641d2c18814e0042c,0x6b16a4a0e62906208029e00431,0x6b16a4a0e6290620802a000441,0x5b1aa424c71904508028e00443,0x388080a9a520ccc4ac29e00449,0x6b16a4a0e6290620802a200451,0x6ad8a4a046214670802a200461,0x6b16a4a0e6290620802a40048c,0x62daa4a0061944720428a00491,0x900a2ad863a12d18814e00498,0x6b16a4a0e6290620802a600824,0x6b16a4a0e6290620802a800825,0x6b16a4a0e6290620802aa00861,0x1218b4a866390ad08014000924,0x1b58b4a848398a40800cc00960,0x6b16a4a0e6290620802ac00a24,0x1b5423b1694148608013e00b04,0x335855a12a3906208024000b20,0x299ac4a84440ceb08023000c24,0x62daa4a0051984709028200c41,0x3b1ab428462146908012800c60,0x6ad8a4a046214670802aa01051,0x6ad8a4a046214670802a601090,0x6ad8a4a046214670802a801091,0x1b1ab4a88831ca20800cc01150,0x1310b4a9a621ca308014001190,0x6ad8a4a046214670802ac01290,0x331a55a04a21c6908024001310,0x1a9a23b0c92a08b08013e01380,0x6356a4a0e530c4009028201441,0x3b58b429262906208012801450,0x2b4cc4a9641a0e208023001490,0x6b16a4a0e6290620802ae01841,0x3b16d10d04329250801ce01940,0xa8c03b1a8224ab18815001b00,0x3b16d10d04329250801bc01c40]),
(0x11c2466003cc36060cde,[0x19a952ce509000,0x1da9530c200c20,0x1da66292308800,0x19676a92509000,0x44059949194e0],[20531,20527,20523,20511,18,684,10,2,45,29,168,25,784,49,5,21,432,41,904,13,37,24611,1424,1544,33,1060,1280,1184],[0x6b16a4a0e6290620802b000215,0x12d896a0ea298640801a600314,0x4b5683b1462906208016a003c0,0x5b58a4a040310a309c2a200415,0x6356a4a0e23142020c29000451,0x62daa4a047080c520c29000485,0x3a8ac189a84ac202182ac00851,0x6b16a4a0e6290620802b200a50,0x3954c1890d0812b2182ac01085,0x6ad8a4a0c7188a40802b201284]),
(0x12c2706006c931898f1e,[0x31486acc010460,0x2d496b08308800,0x19656290118040,0x31a65a90110060,0x2da56290010460,0x11875a92308800],[20531,20527,20523,10,24591,2,24583,13,5,41,49,816,532,21,428,424,1536,45,920,1184,1424,1416,33,24599,37,29,25,17,1288,1280,1060,1180],[0x114cc4a9674346408023000134,0x118ac5250d59c20190230002c1,0x6b16a4a0e6290620802b400405,0x5b58a424a31188708029000407,0x5b1aa4a04628c2021c2900040d,0x5b58a424a10088730c28a00415,0x5b58a4a04519cc40802a400434,0x5b1aa4a002284c321c28a00445,0x291ac524e65a02018823a004b0,0x5b1aa42467114203102a4004c1,0x2b48c4a9683986208023a004e0,0x6b16a4a0e6290620802b600814,0x6b16a4a0e6290620802b800815,0x5b14d10d2829c8608027e00834,0x6b16a4a0e6290620802ba00914,0x62daa4244038c2431428400c05,0x3b1ab428a4498201880f600c0c,0x5316d10ce62a48808027e00c14,0x6ad8a424a4398201882b601041,0x6ad8a424a4398201882b801045,0x5a98d188a74a02021827e010c1,0x6ad8a424a4398201882ba01241,0x3b58b52126290620800f601403,0x6356a4a0e3100c509028401405,0x52d8d188a93982022027e01441,0x5b58a4a0a10088619c27a01805,0x2b5845a9283986208027001b00,0x32d2d291883a82018810601c03,0x52d8d100a4398291a02b401c05,0x3256d214ea6206208010601c0c]),
(0xc825c60058878039df8,[0x298569cc118880,0x28e66b0a220460,0x110b01c4648540],[16435,16427,16415,24623,812,1180,29,560,14,49,17,6,2,25,21,24587,1280,9,33,41,28707,296,1456],[0x52c4d38d85219010242a401489,0x334e94316a2906208012401498])]

set_option maxRecDepth 9999 in
private def da_13_3 : Ds := [
(0x128e49e0053ac816431e,[0x15ab3a92118040,0x29a63948308800,0x44059949194e0,0x1dac2a92118040,0x2823009a6390a0,0x28e6291a308800,0x1461101ab524e0,0x1d6d2a92118040,0x1ccd5148308800,0x1da85148308800,0x154b3a5a118040],[20523,20511,20503,10,24591,2,24583,13,5,29,49,640,560,812,1180,424,1428,33,1288,21,1060,912,1304,41,45,25,24627,37,17,1184],[0x218e94316a6942018810a00123,0x6b16a4a0e6290620802bc00290,0x6b16a4a0e6290201882be00291,0x6a0c5230eb524620802be00294,0x6b16a4a0e6290201882c0002a1,0x6b16a4a0e6290201882c200301,0x131656a0c74a82019024000311,0x514c742da260c2022429400321,0x228c53b1a85a46208014600380,0x62d2d115483982020c2ac00381,0x62d2d31148394201882b200390,0x6b16a4a0e6290620802c400444,0x38028229856892b19828a00445,0x38868229856992b08029000454,0x620471ada4524c50802ba00464,0x6a0c5230eb524620802c000494,0x291073352c5a82018811c004a3,0x6b16a4a0e6290620802c6004a5,0x2b58b511283986208011c004ac,0x6a0c5230eb524201882c400821,0x3a8ad10181410664ac28a00825,0x6b16a4a0e6290620802c800845,0x620a732da25242020c29600861,0x428e33304d5a48508014000864,0x5150732da260c2022429600921,0x4316d10ce42a8204981ce00941,0x3a8ad30983410204ac29000a21,0x428892b1a659c2018816e00b20,0x62c8a4a1a238c203142ba00c21,0x431ab4a8471982021414000c41,0x62c4a4a1a53988308029600c44,0x6a0c5230eb524620802c201014,0x2310b4a9a629c2018814601090,0x6150732d49688830802ac01094,0xb10b4a9a601c6229015401150,0x2310b4a9a629c2018813c01190,0x120e9530cb2b46408024001214,0x611072ad49698620802b201290,0x6b16a4a0e6290620802ca01310,0x228c53b1a85a46208013c01380,0x2314d299674a06208010a0140c,0x52c4c195a63a08908029401414,0x52c4c195a83988908029601444,0x430cb3a9a44946208016e01450,0x40c85530eb689260801ce01844,0x29d095308b6986208024e01940,0xa8c03b1a85a4a418815401b00]),
(0xd0266600833c6180cde,[0x30c53b46050440,0x44059949194e0,0x19885340338820],[16435,16427,20511,20507,1456,412,10,13,2,5,18,49,172,29,45,21,24599,25,37,33,680,24615,1060,41],[]),
(0x3c00079e033331e7b300,[0x35014b14719840,0x35054b16238cc0,0x21a44b16230ce0,0x44059949194e0,0x1a80b14519040,0x11a82b161380c0],[20531,24623,432,10,34,2,26,18,684,944,49,29,13,1160,37,21,5,1560,144,1544,928,1448,45,41,1280,1424,640,1176],[0x6b16a4a062398a40802cc00114,0x229285b0203b4432982ba00115,0x6b14b4a0a4080623982cc00141,0x495844196d080433a82be00145,0x229095b043298203b42ba00151,0x4948c418433a96d0802be00154,0x6b16a29128188e60802ce00344,0x3316a424623b4850802cc00514,0x3314b42485080623b42cc00941,0x4a1aa39862080a45b021600c01,0x5a9ac4a062080a439820e00c03,0x4a14d398a45b06208021600c10,0x6b16a290624a0203982d000c11,0x5a98d4a0a43986208020e00c30,0x6b16a4a0a4188203982d200d01,0x6b14b4a020398a41882d200d10,0x5a9ac4a0e6290620802d400f00,0x4b50c5a862080e629014a0100f,0x41ccd290205a58a18811c01017,0x131ab081493148341c21801033,0x6b16a29128188e60802d601044,0x6b16a18928080e62902d801045,0x6b16a39928290620802da0104c,0x4292c1896d2902031c2d60104d,0x6b14b188e6291280802d801054,0x491650818d418ea10c2c001055,0x41da62918a188205a411c01071,0x6b14b39862081282902da010c4,0x6b16a4a0e6290620802dc010cc,0x32d87080624254d2902d6010d4,0x4b5885a8e62906208014a010f0,0x4b50a5b020188a43982140110c,0x434c75a420290626281180110d,0x3148c4342051d6910c2c401115,0x6b16a4a0e6188a40802de01144,0x6b16a4a0e6080a41882e001145,0x534cb424ec080622902d00114c,0x315844356910c2051c2c401151,0x6b14b4a0a4188e60802e001154,0x4b5485b0a439820188214011c0,0x5356642462290ec0802d0011c4,0x434e65a46262820290118011d0,0x5b54c39820188a44a020a0130c,0x635062912b188ea0802d601344,0x5b58a398a44a02018820a013c0]),
(0x114207e0033cc671b300,[0x1a85308328820,0x9a9530c138060,0x1846a90328820,0x44059949194e0,0x15a22314b0a000,0x1da03314b1a440],[16435,20523,1456,20495,10,2,136,45,13,5,940,33,37,24615,49,21,680,176,17,784,41,24595,25,1060,29,1184],[0x6b16a4a0e6290620802e2004a0,0x6b16a4a0e6290620802e4018a0,0x4356c4a8a4398201881e801c20,0x4356c524e6290620801e801c80]),
(0x115207e003cc37940cc0,[0x2986688e508c00,0x9846a90128060,0x1c49530c508c00,0x19823b54b0a400,0x19824a9ab09c00,0x186911da40a800,0x9861b54809400,0x34040986752440,0x29ac30ce408800,0x18671352402820,0x292d3882400cc0],[20531,20523,20507,688,2,20487,5,49,13,432,25,9,33,1432,256,17,45,41,21,1060,288,936,136,1308,1300,176,24615,140,1556,1536,37,29,1032,1184,776],[0x316a4a022314833b42aa0010d,0x6b16a4a0e6290620802e600145,0x6b16a4a0e6290620802e800305,0x3b56661462411490801fe00318,0x131602b48a1a50131c1ec00341,0x189ac5a928398a40802ea00454,0x6b16a4a0e6290620802ec00498,0x6b16a4a0e6290620802ee004a0,0x6b16a4a0e6290620802f0004a1,0x1316d19487321490801fa00930,0x4352c5a8e6290620802e00100b,0x6b16a4a0e6290620802f201029,0x6b16a4a0e6290620802f4010a1,0x2d8a4a0e128c823342f201109,0x1ad8d218a23a9090801b801128,0x391662b10d10c014a820401301,0x6b16a4a0e6290620802f601308,0x6b16a4a0e6290620802f8018a0,0xb16d310ea2a5001881f601a80,0x1b5825a928398a40802fa01b00]),
(0x113219e000ff01e1b300,[0x28270198328880,0x4cc501a228c80,0x11a662921380a0,0x34070994328880,0xcc504e328880,0xc85046569040,0x28a3209a601c20,0x2827019a328880,0x34451b14b0a000],[20531,20523,18,2,10,21,25,13,49,45,5,37,640,41,776,29,664,784,936,1184,176,1060,33,1580,1536],[0x6b16a4a0e6290620802fc00215,0x6b16a4a0e6188a40802fe004c4,0x6a9682a48c398620801ee00780,0x1356c525073148308021e00ac0,0x3b58b525062906208030001103]),
(0x214207e0033cc671b300,[0x28070998413460,0x30651214d0a400,0x250730c4509000],[16435,16427,20495,10,20487,2,13,5,24615,680,45,37,33,552,17,41,25,944,49,784,29,21,1072,1184,384],[0x6356a4a0c7214620802e4014a0,0x4356c4a8a4398201881e801c20,0x4356c524e6290620801e801c80]),
(0xccd87fe000001e7b300,[0x24270348240ca0,0x250730c4509000,0x52a4344519000],[16423,34,20503,18,20487,2,26,5,24607,21,10,29,24591,13,49,928,1160,37,41,144],[]),
(0x230707005827063e1d8,[0x44059949194e0],[16435,16431,16427,20519,808,300,41,45,1072,49,680,37,17,428,33,21,24607,25,1,24595,9,2,24583,13,5],[0x189ac3a1252194b0802520008c,0x6b16a4a0e62906208030200091,0x1b44c3a12a598a4080252000e0,0x1b5825a928398a408025200380,0x3b58b42926290620801c001c10]),
(0x540707004c23261b31e,[0x204b3112c194e0,0x29a55b08208c00,0x29846aca200c20],[16435,16431,16427,20519,808,664,41,49,536,45,432,37,10,21,13,1,17,916,24611,33,29,5],[]),
(0x15681d81300c1e53e80,[0x2c0c11c6669120,0x204c0142669140,0x248c30ce268160,0x28cc204a268100,0x44059949194e0,0x29241a04c68400,0x2d022a48c69cc0,0x21603a8cc69480,0x25460ac0c68c40],[20531,20527,20523,20519,680,36,41,17,9,512,45,49,272,37,25,1,33,776,21,1028,29,800,428,1048,1180,24,24583,1424,13,5,1300,1420,1288,1152,932,300],[0x81ac5a928398a418830400055,0x6b16a4a0e62906208030600066,0x6b10952ca43982018830600099,0x182852ced4b0432142e600143,0x3b54c12065218204ac2aa00151,0x6b16a4a0e62906208030800183,0x3b54c320a4188205a42b0001c2,0x3b58a4092b080861942aa00245,0x3356a41d89080a41882b000283,0x19015a88510d2c3b42e6002c1,0x6b14b42420188a4398308002c2,0x230ca5b4e92a04018416400303,0x534e562c890806232028800341,0x4b56862862080e6290164003c0,0x3b448530204ac652182aa00415,0x3b4c8530205a4a41882b00042c,0x194b0a043214ed4b02e600434,0x6b1285a862080e629030800438,0x3b4a8530624ac202182c800511,0x196a4052c3b48510c2e60081c,0x6b10952ca4398201883080082c,0x3b50662862291690802b000838,0x3b502628861952b0802aa00854,0x3b58a4152b188860802c800a44,0x4b58a5a0e62906208016400c0c,0x5358b394623208908028800c14,0x2316d32840184e92a016400c30,0x52cc56b1213808240c2f401182,0x52ca663503208e04842f401282,0x2c4a634684848629c1ec01302,0x2d426b0a7219211a01ec01380,0x52dac3148240d213802f401428,0x32ce46b061101092a820401502,0x32dac391092a86110020401520,0x52d8d298e0485032082f401828,0x32d8d21c40184aa42420401a08,0x32c87634aa4244018420401a80,0x2dac509211a0a72181ec01c08,0x2d8d1288629c684841ec01c20]),
(0x542985810c03671b31e,[0x31a952ca200c20,0x110b01c4648540,0x31a85a8e118040,0x31a55a92308800],[16435,20527,20523,20519,424,10,37,2,13,24583,41,5,45,944,24595,49,29,17,1200,25,784,33,536,21,24611,172,1180,1044,1288,1408],[0x628e66ac692a082080292010a4,0x6b16a4a0e62906208030a012a0,0x628e56ac293200220c2a801405,0x2356c2a8e64a0620801440140c,0x531ab39483488c80802ac01424,0x628e26ac291a0043142b801805]),
(0x50e81d81300c1e63fc0,[0x24671198168160,0x3568628e3208a0,0x44059949194e0,0x34cc428e128080,0x35616292419440],[20531,20527,20523,812,18,10,2,152,25,37,1176,680,45,1416,21,768,49,29,33,428,5,24611,13,41,1180,928,1296,1572],[0x3002852ced4b0432142e600055,0x6356a4a0c72906208030800095,0x2912a6b10b0806239824c00143,0x498ad12067228205b024000151,0x3b58a409690808619429a00285,0x6b16a4a0e61882029030c002c1,0x134e852c204b0642982aa00415,0x5b54c2a42021cc340828800815,0x2a8e66ac691102043029200851,0x2ad266a8671110c08028e00854,0xb54062d28290e618814c00ac0,0x49968628ed080a418816a01380,0x2ad2a6b104080623981e00140c,0x6250d30c822a8eb0802e001414,0x32dac3a9092906208020601430,0x2a0c969c6a1116c0802be01814,0x6250d59d46080a41882d201a80]),
(0xb24c4c11887c038dd8,[0x44059949194e0],[16435,20527,20523,20519,1064,2,24583,45,49,33,41,816,276,676,25,37,17,29,5,21,9,560,13,268,412,912,1072,296,1440],[0x189ac5a928398a408030e0002c,0x6b16a4a0e62906208031000031,0x6b14b3a124198a208031000049,0x6b16a4a0e62906208031201051,0x130cb391aa495030801b0010d0,0xb58b525073148018818a01150,0x13166690e5429230801b001250,0x3994c291021ad2d08029201290,0x3998a410ab4886d080292012c0,0x2b4cc4a9641a0e208024001490,0x531ab3a004198a20a42aa01501,0x3b1ab4104a48cc50801c801510,0x5316d020e6290620a42aa01901,0x3b16d11103329250801c801940,0x2b5865a9283906208024001a40,0x4b58b520e6290620801a601d00]),
(0xae4c4c11887c0391e0,[0x25453ada203020,0x1d634a9ac08800,0x583101ab524e0,0x585101aa59d20,0x1ca26a92400c20,0x44059949194e0,0x34eb5144408c00,0x352a58c4609400,0x15461ac8168100],[20531,20527,20523,20519,2,20487,49,5,640,944,21,13,41,33,1068,45,17,29,25,804,408,168,1564,780,37,540,172,1572,1408,1280,9,24587,1456,1328,1440,532,1580,1576],[0x189ac5a928398a40803140002b,0x6b16a4a0e629062080316000cc,0x1356a4a0e530c8103031200129,0x6b14b3a124198a208031600234,0x4b1a85a8e31040531030800505,0x4b10d3a96100c4531030800905,0x5356c320e520c410242b000d01,0x32ced1218449543080200010d0,0x32da7620455112308020001250,0xadac514c9011071881f201484,0x52dac31524120670802f601490,0xad8d31544424071881f201a04,0x52d8d494c8190470802f601a40]),
(0x2b24c4c118878038dd8,[0x98509d6d4a800,0x98509d6a481a0,0x8230154b6a4e0,0x24260158768960,0x110b01c4648540,0x1d634a8a0105a0,0x2cec1182548c00,0x1d6a48c2611400,0x25450aced13000],[20531,20527,20523,684,2,24583,21,1172,45,29,37,268,1064,41,49,25,13,9,560,17,912,668,804,296,33,5,1440,1416,1328,1572,1068,1180,1176,1288],[0x6356a4a0e5310620803160004b,0x1892d219853a90b080242000ac,0x434ec2a969310620801c8000b8,0x62d2d02144114670982b0000d1,0x3984c191a9428ab0801b00012c,0x3b1a65a845411230801b000270,0x2b54b399231310009028800291,0x3b58a410a958c46080294002a4,0x6b16a4a0e629062080318002b0,0x28a73058d5912810c286002c1,0x62d2d121451988708029a002e0,0x534ec29161020c21a42c800491,0x5180b0a1a2190ac3a42e600505,0x1d8a410a9585a610c2860080d,0x6354b399241a0a208029a0082c,0x2ad2d031481186709028800905,0x6354b39523120800982b000909,0x6a8ec111632a0c908031800924,0x4316d110e3329250801c800960,0x3a8ad30d825912808029400a24,0x1b5825a928398a408024200a60,0x52da6610051a0413a42e601211,0xadac514c9011071881f401403,0x5300b095a3120863a42f201411,0x52dac32004114613a42f201501,0x3304b191aa4950708020801510,0x5316d120e6010251a42c801901]),
(0xa827043140873039df8,[0x25875b40410c20,0x44059949194e0,0x312a5b42400c40],[16435,20527,20523,680,304,6,2,14,17,9,560,49,24607,25,41,45,21,1068,33,29,676,796,37,1164],[0x31d4c291095886103429201049,0x5316d20ce6289010242ba01809]),
(0xa624c4c10087c039df8,[0x312a5b40611420,0x250730c4509000,0x292c3b40410c20,0x254b3b44301020],[16423,20531,1328,1064,292,6,2,37,22,14,25,9,24603,17,45,24595,33,49,41,29],[0x5b1a9520462146101c29a00229]),
(0xaa24c4c110878039df8,[0x44059949194e0],[20531,20527,20523,684,6,2,24587,25,17,37,13,916,816,29,21,45,49,41,33,9,1068,560,1176,1064,1440,1552,1292,424,804,420,1312,668,540,1560,1428,912,1164,1536,1408,1280,1152,896],[0x6356a4a0e628c81008318000b1,0x434ec2a969310620801cc000b8,0x62d2d399452206100831800249,0x41cad5a5861a8820801cc00268,0x3b54c291031256101829600289,0x3b58a410a958c41018296002a1,0x20da96196a414e2080248002a8,0x3a9a560d044896101829600489,0x3b1a8524a41ac4101829600491,0x2346c4a9662a0e208024800498,0x62567695464106100831800509,0x414eb6998950c820801cc00518,0x628ed48d642a0c100831800921,0x4316d290e3329220801cc00960,0x3a8ad40d825912101829600a21,0x3b10d2a54b1106101829600a41,0x235835a928398a208024800a60,0x61d4969163414c100831801051,0x42d8568ce4519220801cc01150,0x395486898322d2101829601411,0x3a1856ad492086101829601501,0x231ab1a12a31ca208024801510,0x3950a609ab48c8101829601841,0x3a0ac52da21a48101829601901,0x2316d4a0672a8c208024801940]),
(0x1502464610c8361e0cde,[0x25a75b0c509000,0x10254006b51c40,0x1da66292208c00,0x1da9530c308800],[16435,20527,20519,20511,1068,176,2,18,29,10,37,21,13,412,5,45,24599,41,1168,904,25,49,24619,432,676,33],[0x629ab3a00920cc50882aa01015,0x629ab3a049080c520c29401085]),
(0x14c27041960831898f1e,[0x25a75b08308800,0x25846ace200c20,0x44059949194e0,0x344119d6649580,0x34411918849560,0x1a50a54c3ac80,0x2423009a761160,0x3083089a758120,0x1a2091874a960],[20531,20527,20519,20511,10,2,24591,29,17,1068,13,37,544,21,816,1160,49,41,5,920,45,420,916,25,668,1424,24583,33,932,1440,532,1280,168,404,1536,1408],[0x6b16a4a0e62906208031a00025,0x2b4eb419841892a0801c8000e4,0x29dab410461b12a0801c800134,0x316a4a0e6290430b431a00145,0x435875a8a9310620801c60022c,0x53587590432a50608031800234,0x3b1aa40cc41152b08028e00294,0x531a758d2428906080318002a4,0x3b54c2910959820188298002b0,0x534ec29166424201882ca004b0,0x6b16a4a0e62902018831c00541,0x6b16a4a0e62906208031e00905,0x2b56c4a888398620801e20090c,0x33069135075a8202142e000911,0x6b16a4a0e62906208032000914,0x53587590a3124c80802be00a14,0x6ad8a4988829c6208031e01045,0x2adac4a0ca390620801e20104c,0x30d8911d4d5a0202142e0010c1,0x6ad8a4988829c62080320010c4,0x531a758d24114c80802be01284]),
(0x450e0606b020199b21e,[0x2ce92b40a09180,0x44059949194e0,0x148285ac22ce0,0x1492858769160],[16435,16431,20523,20519,936,428,45,37,300,49,5,176,2,41,13,1024,25,29,24603,21,24599,9],[0x3358b524e8188a40801fe01c08,0xb58b40149398a41881ea01c20])]

set_option maxRecDepth 9999 in
private def da_13_4 : Ds := [
(0x30c106198c3fc0000cde,[0x18812b163389a0,0x44059949194e0,0x194259c80285a0,0x1da232c60204a0],[16415,26,20531,20527,1200,152,2,29,21,18,684,5,49,37,1296,45,10,41,24591,33,13,1024],[]),
(0x940e0618a0300760cde,[0x110b01c4648540,0x2da54b08110060,0x31a542ce110060,0x344a198a93a080],[16435,16431,20523,20519,944,172,2,49,29,13,420,10,41,5,33,1032,21,24603,45,17,536,37],[]),
(0x454a66608c808780c9c,[0x15493918368960,0x691048a69900,0x21664882569000,0xd6638985511a0,0x44059949194e0,0x6112548690c0,0xa1219626a120,0x28a13996268d80],[20531,20527,20523,20519,424,44,37,33,13,688,17,25,1044,1,1028,9,21,556,780,45,8,49,29,276,41,5,24583,1168,776,416,1428,1424,1292,1436,524,1280,24607,816,684,1448,296,1572,804,32,1564,400,648],[0x256c32907214430b42b000095,0x290c810cea5a5ac0043060011a,0x2910650ce26b16900430600126,0x6b16a4a0e62906208032200182,0x4012659daa214430b0322002c1,0xb1ab52464018472a020000443,0x6b16a4a0e62906208032400445,0x6b16a4a0e6290620803260044c,0x2258b2a906004433b42fc00485,0x2256c3290510c013b42fc00891,0xb16d2246a11c062a020000a03,0x6b14b320e9188a408032400a11,0x6b14b320e9188a408032600a30,0x6b16a4a0e62906208032800c03,0x6b16a4a0e62906208032a00c81,0x4b56c32907290620802b001128,0x5a9ac100a1219071a430801148,0xadac42464398402a81fc01242,0x6b16a4a0e62906208032c012c0,0x5a98d080a241c861a430801320,0xb58b52507300a418832e01442,0x6b16a4a0e62906208033001448,0xb56c3a50a290c018832e01a02,0x6b14b320e9188a408033001a20,0x6b16a4a0e62906208033201c02]),
(0x30c10658103f01860cde,[0x1d49599a1200a0,0x158b491a230ce0,0x34c83a80409560,0x44059949194e0],[20531,20527,432,10,26,940,18,2,21,664,29,13,1032,41,45,1280,33,5,168,1296,24615,944,1544,912,49,37,1560],[0x53040285ab219071a430800055,0x6b14942ce6080622901ee00603,0x425ac52c20398a41881ee00b00,0x4b107214625b42032831400c11,0x1896d628e6290204a02dc00c30,0xb56062928290e6188210012c0]),
(0x60ca66608c008180cde,[0x44059949194e0],[16419,16415,20531,1456,1324,1184,33,424,10,13,2,29,21,5,156,18,1024,684,20507],[0x3998d52169188202901b400183,0x5a5ac28d460804741031600185,0x5a58d30d4511c2041031600191,0x3b58b524c82906208033401240,0x3b5486192b2906208033401c00]),
(0x73278419c3300000cde,[0x10254006b51c40,0x18411a8e469500],[16415,26,20523,20515,20503,18,29,1552,21,2,5,24583,13,10,416,49,45,33,41,24623,37,152],[0x4a90c6ace62906208033400700]),
(0x114b878013035840f1c,[0x21a333047490a0,0x9861b50a4aca0,0x15641a1426a580,0x44059949194e0,0x98668d2a2ad00],[16435,20527,20523,20519,552,300,37,944,29,17,49,45,680,33,41,788,21,5,20515,13,24591,152,25,24,1072],[0xa0061958d22c4a49c2e601130,0x4a1ac21802284eb50c30601222,0xa0c02156d1b04a49c2e601380,0x358b099493a0622901fc01412,0xb1ab39900208aa1a41ec01428,0x531ab080624a0e62902e801430,0x356c399090a8622901fc01882,0xb16d218403a0aa1a41ec01a08,0x5316d4810208ce62902e801a80]),
(0x514b878013025840f1c,[0x19476a02520800,0x19646a02938800,0x19806a02939480,0x218269867490a0,0x21496986428040,0x21656986748040,0x44059949194e0],[20531,20527,20523,20519,552,300,37,25,17,944,21,9,680,41,33,29,1036,1,44,1024,772,49,45,13,5,24591,1572,928,544,32,1564,1176,664,280,1556,1552,24583,1444,1436,1200,1416],[0x1002a4acc76906c41430600066,0x310a810d69035413b030600119,0x80e6620656892b5102ec00145,0x6b16a48500398a41883360014a,0x9c061958822d424b42ec00170,0x3110500da912d413b030600189,0x1280121dab2b1061a430600198,0x101416ac874986c41430600246,0x320856a403604eb50830600262,0x9cc0215681b1424b42ec003c0,0xb58b019493a0622901fe00413,0x2ad21208e36a80861832c00419,0x2ad2138c825358602032c00426,0xb58b5240641ca41881fe0042c,0xb56c39909028622901fe00883,0x1a8266916511c0862432c00889,0x1a826595a43898902032c00a06,0xb56c424e6500a41881fe00a0c,0xadac39909110602a81fe01092,0x18546691654240261c32c01098,0x18546595a44a18700832c01222,0xadac424e6208aa1801fe01228,0xb58b50128398a418833801c02,0xb58b4a14031c6229033801c08]),
(0x3c00218668c3c67e001e,[0x34030ad892a080,0x34411a58b2a880,0x340a0acc549100,0x34481a4e459540,0x31611340728c80,0x31230344628480,0x44059949194e0,0x34862b12308800,0x1a20ad892a080,0x34872b16018440,0x9a01a58b2a880],[20531,20527,816,684,18,10,2,24591,45,37,21,25,1168,41,920,5,33,29,49,1316,1192,1424,13,1440,24583,944,676,1024,424,160,1288],[0x418656348b0044a49c2e600115,0x4198d19564005271282e600415,0x398656208b081424b42ec00505,0x1358b52507080c520c33a005c0,0x4acea20c456342041829a00611,0x6b16a4a0e6188a408033c00644,0x4ac833a8a26350608029a00914,0x6b1285a8c71882029033c00981,0x6356851927290620802d000a30,0x225ac521671882029824200b01,0x5b106290e96a86208030c00b10,0x225486b0eb188a608024200e04,0x5b0a4419276a82018830c00e10,0x399ac5a9282906208033e00f00,0x6b16a4a0e629062080340010c0,0x6b16a4a0e618820290342010c1,0x6b1285a8c7188a4080342010c4]),
(0x650b878013035060e1e,[0x21ac11867490a0,0xda61310b4a8a0,0xda44a90c2ac40,0x110b01c4648540,0x21ab29c6649040,0x352a4106729840,0x34ab41c6649040,0x3408088cb3a880,0x344c41867490a0,0x3408094ec32880,0xda72ad0c4a840,0x21aa4906729840,0x34080a48b330e0,0x34030956451980,0x34030898451d60,0x35241a90c2ac40,0x34030a54759980,0x34461b10b4a8a0,0x34a71ad0c4a840],[20531,20527,20523,20519,2,24583,37,21,9,552,41,17,656,25,49,5,45,940,33,29,284,13,816,1176,24611,1200,300,680,1572,1556,1416,1536,1408,1280],[0x6b16a4a0e62906208034400109,0x6a0c2614e95906a0803360010b,0x5040241dac2acc41a430600119,0x5080121dab2b0c81a430600149,0x1b44c5a928398a408033c00170,0x5004121d6d430c51a430600189,0x189ac5a909218a708033c00194,0x4b56c229053986208031c001d0,0x316a4a0e6290620b434400225,0x1b5823a8c85a4a408033c003c0,0xb58b019493a0a418820200413,0x6b16a4a0e62906208034600415,0x6ad8a4a0c71106508034600431,0x6b16a4a0e62906208034800434,0x5358b41820208e51a430600509,0xb56c39909028a418820200883,0x6b14b2a08649c6208034600885,0x5356c21840404e51a430600909,0x6ad4c120874986508034600a81,0x6b14b2a08649c6208034800a84,0x1a506595a22314708033c00c0c,0xadac39928228a018820201043,0x6a98b2a0c411c6908034601061,0x52dac21802284e81a430601109,0x6a96c120e42986908034601241,0x6a98b2a0c411c6908034801260,0x1a1265944d3b14408033c01428,0x1a0c93958d5894408033c01a08,0x494c838d8d22d4208031c01c08]),
(0x1054b878013035860e1c,[0x304619cad4ad00,0x14e33098d41120,0x9844a9036aca0,0xcc26112129d00,0x112a400a769840,0x34c33ad0160120,0x308b32428694e0,0x25072acc368980,0x15641a14c6a440,0x9844a90d2ac60],[20531,20527,20519,20515,544,656,45,33,17,940,25,21,49,272,9,29,176,1,41,5,804,37,1300,1180,1032,768,1176,912,13,664,424,1416,1160,256,24,1556,1444,1540],[0x1018b099493a06d2141fc00095,0x5b58a4a0a40082638c32600115,0x329ab10c202b0883a42f200134,0x59521208e36a90061832c00149,0x6356a4a0e62906208034600194,0x4b58b3a8c52202018831e001d0,0x5b54c110082a46709832c00249,0x329ab080a4124683b02fc00305,0x11d88205aa0152b19828800384,0x6b16a4a0e62906208034a0042a,0x1116a2b528198ec00432800885,0x6b16a4a0e62906208034c00a05,0xb56c424e6500a418820400a0c,0x22d42634292a0e301832400a81,0x11968385aa00d2c2142e800a84,0x6b16a4a0e62906208034e00c05,0xb58b52500398a418835000c0c,0x11541219ab3a50060c3080102a,0x19ca400589335425a02f001062,0x531ab29020488e640c2fc01422,0x429ab39820208ac48c1ec01428,0x6b16a4a0e62906208035201a80]),
(0x10c0b878013035860f1e,[0x110b01c4648540,0x1c290216469980],[16435,20527,20519,20515,544,432,10,25,2,37,5,13,24583,45,29,33,928,24619,41,176,21,17,49,816,1072],[0x629ab080624a0e62902e801045,0x629ab18820424a43982e801105,0x118eb4148d1a92c00435201805,0x6b16a4a0e62906208035401a80]),
(0x10d0b87801c0c461a0de,[0x2184494e1680c0,0x312342cc1680e0,0x30a742cc0485a0,0x44059949194e0],[20531,20527,20519,20515,2,24583,29,25,300,45,37,21,9,816,940,33,648,17,49,41,932,13,432,1052,5,544,1176,1172,1040,928,788,1416,1180,1548,1280,424,1444,1436,664,1536,1408,1024,640],[0x5b58a291281002638c32400065,0x1984c3b5285954408020800074,0x6112b2a80168c483982fc00119,0xa80c110cd42ce91942f200131,0x1b44c5a928398a408034200170,0x5b58a4a0c71102019434600191,0x4b58b3a8c522062080320001d0,0x329ab18820424ec2142e800225,0x6356a399282146208034800264,0x1354762d0649464080318002c4,0x119833ad096a8850802e000360,0x5904a2b5096040638c32400885,0x1b56c39909128a40802080088c,0x3090b1a80169d2c2142e800a05,0x6188a3b50958ca208034800a84,0x629ab29020488683982fc01019,0x5a04a4b4e66048019434601049,0x4a88b3b4a660d02080320010c8,0x6090b1a80169cc92902e601109,0x629ab18820418e92902e601111,0x910c129a601d691942f201809,0x1a8ec5b509114c408034201888,0x12da339928611450802e001a80]),
(0x7c3980868c0c0660cde,[0x11a651d2240ca0,0x1c681194d2ac80,0x21aa324e128080,0x150323446524e0,0x212769941200a0,0x1d232344829940,0x11a2518692a0e0,0x44059949194e0,0x148651d23409a0,0x20a1201aa49cc0,0x19412340541d20,0x10ad120663a540,0x2868124ed2b080,0x11a029d23428c0,0x20a12340a49cc0],[20523,20519,20515,20511,18,10,2,20503,21,37,25,812,1436,41,664,29,49,33,676,13,45,24591,1312,1576,1200,160,5,1168,784,400,1544,1416,1024],[0x6b16a4a0e62906208035600015,0x63566524820810519c32e00185,0x62da4124ca0810519c32e00505,0x4a0cd595841882051c33c00581,0x6b168524c70806229035000885,0x6ad863a50a0806229035001405]),
(0x3014b878013035860f1c,[0x19a921ca160100,0x19a53912160100,0x20a76a48230d80,0x21a261867490a0,0x2124694e330980,0x204b3112c194e0,0x1120634253a0c0,0x14e26346641120,0x202d62483394c0,0x248263467418a0,0x300d3202939480,0x304d41867490a0,0x11214340c314e0,0x1cad4052031180,0x19806a025224e0,0x14e33344c49100,0x248d30ce241580],[20531,20519,20515,20511,20507,25,37,20503,21,1436,29,45,532,17,1,49,1548,1040,8,552,1540,256,33,928,432,5,24,680,544,41,172,1444,1196,288,13,176],[0x5b58a29128100e309833000065,0x1296c29c01690693202c800071,0x5b58a4a0a40082638c33000115,0x1296c004a7234c81a42c800134,0x5b54c020444942638c33000185,0x5b54c110082a4e309833000245,0x1298b69c81280693202c8002c1,0x1298b205a7014c81a42c800384,0x6356a4a0e62906208034e00415,0x6356a399282142018834e00425,0x6354b2a08649c6208034e00885,0x6354b218a83a42018834e00a05,0x81ac5a928398a418835800c05,0x6b16a4a0e62906208035a00c0a,0x6b16a4a0e62906208035c0100a,0x6b16a4a0e62906208035e0140a,0x358b099493a06229020401412,0x358b5242641ca418820401428,0x308eb4148d1a92c00435201430,0x6356a4a0e62904300435e0180a,0x356c399090a86229020401882,0x356c424e6504a418820401a08,0x309671954d4112c00435201a80,0x2358b515283986208035601c02,0x2358b4a14531c2018835601c08]),
(0x1c0166198033c6180cde,[0x44059949194e0],[16435,20519,1456,932,26,18,684,29,10,2,5,21,152,45,49,24591,13,37,688,41,944,24619,33,1176],[0x6b16a4a062080e629036000405,0x4a1ac5a8e62906208036200700,0x6b16a4a0a4188e608036400904,0x6b0c85a420208a33a830401015,0x52ca3391ac1242032029a01051,0x3b54b33128080622901b201803,0x6b0a75a0620808951831401805,0x4b507214625b02032824201811,0x4a98b6a0a43986208024c01830]),
(0x71ce3bf1f8000001df8,[0x1dab418a220460,0x44059949194e0,0x216d31ca120060,0x5a31010a3a4c0,0x1da94184509000,0x212d31c4408c00,0x11a028d0c3acc0],[20515,30,26,24599,18,14,46,2,6,38,33,24587,21,9,49,41,28723,1324,664,280,896,1572,1036],[0x618a838820525a41ac218001c9,0x6a0ec58820315441a436600209,0x520eb60820315a920c3660020b,0x4a0eb618ad20d4208024a00248,0x51ccc59489189a102024c00249,0x6b1683882020d262a836600809,0x52d8838820490662b436600819,0x4ad88398ad104041a824a00841,0x53167314890810313424c00849,0x6a16748820315841a833a00a09,0x6b16a49cc82906208036800a40,0x4ad87418ad104041a824400a41,0x49d0b618ad20d4208024400a48,0x531a9414831040732c25000e01,0x5250c694833996208025001a08,0x1b58b508204a0e629036a01e00]),
(0x1501e0500070771c1df8,[0x10254006b51c40,0x29885b46228080,0x31495b4a020860],[16435,16427,1200,296,6,2,14,18,24599,9,21,49,41,20527,37,29,24611,33,25,24607,45],[]),
(0x15306187c033610321e,[0x11862b56a0a400,0x19843b40858c20,0x10e53256d08800,0x30872b42a02560,0x44059949194e0,0x3584598a801c20,0x1a7230c50a560],[16435,20527,20519,1068,164,2,5,37,1312,29,13,896,49,784,552,41,33,45,9,1200,25,24599,408,21,24587,1328],[0x3154b41c012358910c2f401209,0x3b4cb62149188a408020001288]),
(0x953061878033610321e,[0x30c53b56800c20,0x11862a56d0a800,0x19843b42800d60,0x1984394035a020,0x2d84698a809c00],[16411,20531,1328,1432,152,2,5,25,896,37,552,29,9,432,13,1164,45,17,41,33,1068,49,408,24599,164,284,1048],[0x11ccb6212a1b48508020000154,0x62daa1052838c0629032400249,0x6b16a4a0e62906208036c00950]),
(0x943181990cc36100cde,[0x19895b40338820,0x30c83b56118040,0x44059949194e0,0x2ce8331a118040,0x2cad6190718040],[16435,20527,20511,20507,1328,2,10,412,13,5,21,41,168,49,29,688,33,432,17,45,25,536,37,24615,176,1068,932,1440,904],[0x2994b41c434b0012342f401025]),
(0x90f019e130cc060331e,[0x30c83b56328880,0x44059949194e0,0x18822a560385a0,0x2da06190728c80],[16411,20531,1328,1432,664,18,10,21,424,25,13,2,5,45,24583,49,37,29,932,912,41,408,24615,1440,1552],[0x62daa31d282902018832600055,0x3354b41c43080854b02f600245]),
(0x15431801f038c671b300,[0x9a95b0c0184e0,0x30270256d19440,0x4cc6816819040,0x30c1381a918960,0x30c11340919d60,0x44059949194e0,0x52b6806511180,0x86d01c2961960],[20531,20527,20519,1068,10,420,2,37,5,13,20487,384,25,800,408,49,688,144,45,33,29,812,21,512,24607,41,1308,17,1168,140,1160],[0x3b58a218622a12b08031c00017,0x329ab2a4883b0430802f800254,0x6b16a4a0e62906208036e005a0,0x6b16a4a0e62906208037000650,0x1358b5250731483080222006c0,0x2b58b229283986208037200903,0x2b1ab41d245186208037201023,0x4194b624ed214620801ea01c80])]

set_option maxRecDepth 9999 in
private def da_13_5 : Ds := [
(0x1433019e130c0061b31e,[0x1d0c599a220ca0,0x152b611a1300e0,0x152b690c1600e0,0x1d0c698a220d60,0x44059949194e0],[20531,20527,20519,1068,26,932,18,10,2,21,29,664,33,416,5,45,1032,13,28715,49,41,37,912,1152,24583,1176,1040],[0x5b58a105283986501034a00055,0x2ad4c23420188e64a021000930,0x2a96c6906208128398210012c0,0x4354b624e6080a41881ee01c00]),
(0xfc3981980303061b31e,[0x24ea321a228c80,0x1d2b4344531060,0x24ea33483408a0,0x19a4388a34ad00,0x250730c4509000,0x20e4329a328920,0x21a04994720ca0,0x25032344a394c0,0x1d2b419a519040],[20519,34,20511,26,18,20503,10,2,37,24591,21,13,912,1192,45,29,144,1432,1312,41,1544,5,940],[0x4314918885080c75b42fa00845]),
(0x19431801f03cc671b300,[0x30270344859460,0x2c481b58709800,0x34070a58411460,0x34481916602420,0x2c2601dac1a040,0x1a462ca208d00,0x30451a1a70ac00,0x2c681340761820,0x30681156909c00,0x31a9580e818440,0x2c270198819040,0x2da46090708c00,0x3068595a201c20,0x30cd584e818040],[20531,20527,20495,10,2,20487,13,5,24615,136,17,1068,144,21,512,688,420,1432,33,49,24607,45,1172,24603,37,25,41,29,1312,1160,1564],[0x131ab2a1263a82020c22400530,0x6356a4a0e62906208037000550,0x5b1aa21ca849820188370006a0,0x1358b5250731483080224006c0,0x4354b624e6290620801f600cc0,0x231ab2a1263a82018822000d10,0x429ab21d25330201881f601520,0x2358b525073146208022001680,0x2ad262350c51c201882ea01980,0x4354b624e6290620801f201c80,0x429ab21d25330201881f201d00]),
(0x2503018790cb01e78cc0,[0x30671256128080,0x3467124a060480,0x11a95b0c3388a0,0x1c66125602b080],[16435,20519,20503,18,20495,10,2,21,24583,37,13,5,41,24623,25,688,648,29,45,33,49,432,164,1152],[0x3358b525072902018822a01680]),
(0x254301999c02c6100cde,[0x30c53a5a110060,0x1d2b619a010460,0x110b01c4648540,0x24c56b08118040,0x1d286180208da0,0x30ca3a40208da0],[20531,20519,20511,548,10,2,20495,13,17,784,25,5,768,24583,29,776,33,45,420,152,412,1040,432,408,1296,37,21,49,164,24623,1152,41],[0x3048702da8514434b02f000055,0x314b4a0c5090ed10c31e000c5,0x3354b41c20214434b02f000215,0x3b4cb6212a2902018820200243,0x12d0a610e61952d00434600245,0x6356a4a0e62902018836c00251,0xb58b5240641ca418822a00630,0x810932daa61ca418822a00950,0x1b56c128e64a0a4080372009c0,0x2b58b525073106208037401083,0x6b16a4a0e62906208037601085,0x42c896154d398201883540108c,0x18282ad89510ed10c31e01205,0x19d2a331a25a0a408037201620]),
(0x2c0c787983030061b31e,[0x112c41441380c0,0x350c49061300e0,0x340309d6549100,0x9a01996c49d00],[20519,34,20511,26,18,24599,10,2,37,160,5,21,24627,29,1176,912,1152,45,13,24591,49,1576,41,1324,144,1544,1416],[0x6b16a188204a0e629037800015,0x32d8a2912d188203a01e200071,0x3316a4b4a43a0201881e200113,0x229684b0ed2982010c32000151,0x32cea634a4424620802d2001d0,0x31d6a2918d080624242d200341,0x42d89398202906253414c003c1,0x43169080e65346229014c003d0,0x3316a18820424ed21437800415,0x1358b5242041c8331422c00c03,0x6b16a290620812839837200c05,0x5a98d29020188e64a021000c0c,0x5b14d080a44a0e61882100140c,0x6ad8a188a43992808037201414,0x131ab081493148341c22c01430,0x5358b39928188a40801f00180c,0x6b16a4a0e62906208037a01c00,0x5b589398a40810a18830001c04]),
(0x450e009eb3231983200,[0x2cc41b44c0a400,0x2cc41944d0b000,0x44059949194e0],[16435,16431,16391,2,20511,1196,5,512,45,432,49,13,24619,41,37,768,29,25,24611,33,24599,21,20491,9],[]),
(0x4cd1e1f8c3cc000001e,[0x14e93206120040,0x1163094c8381a0,0x34c83942320800],[16415,26,16407,18,20487,2,21,24627,29,1040,5,10,24591,49,45,41,33,37],[]),
(0x940e009eac3c0700cc0,[0x94128d6769180,0x110b01c4648540,0x82501d6d19980],[16435,16431,16399,10,20511,1196,13,548,49,45,176,2,5,41,29,796,17,24619,21,24611,37],[]),
(0xe004face6718c0c6000,[0x5a3130e621400,0x250730c4509000,0x1a8604c410ca0,0x886195a101d80,0x8a4034660a180],[16435,16395,6,2,20515,1328,9,560,14,49,17,22,24603,33,37,45,41,28719,25,29,28711],[]),
(0x3800e00e6bc3c066001e,[0x35662b08308800,0x10254006b51c40],[16435,16407,18,20527,1072,928,21,172,2,29,25,10,33,24591,1544,5,784,28715,37,49,13,45,432],[]),
(0x160233c00f8780e001f8,[0x15a762882184c0,0x44059949194e0,0x358732880184a0],[16435,16427,1456,296,6,2,22,768,25,9,14,24595,49,45,17,28711,1548,24611,928,552],[]),
(0x1882c003ed8780e39c00,[0x11801b56611c20,0x2c260358920860,0x110b01c4648540],[16435,16431,16403,14,20491,6,2,17,9,24615,29,21,944,512,41,816,49,32811,24611,45,33],[]),
(0x2c001fbf0f8070e38000,[0x11881b4c1388a0,0x14821b1a709800,0x148c1b40711820,0x44059949194e0],[16435,16407,18,14,20491,6,2,21,26,24607,32815,9,28715,28711,41],[]),
(0x2882c003ed8780e39c00,[0x11856ace2184c0,0x110b01c4648540],[16435,16403,14,20527,1328,268,17,6,2,9,29,21,24615,41,384,816,25,928,24611,49,45,33,812],[]),
(0x1fdc7f1e7070e000000,[0x466101a82a480,0x44059949194e0,0x1a71890549820],[16399,10,6,2,20507,22,18,42,13,32815,24615,400,25,34,30,640],[]),
(0x99e3c30f9860c0001f8,[0x15093984408c00,0x20cb69c4309000],[20515,30,20507,22,33,25,14,6,2,9,284,276,1036,1024,780,45,17,1580,49,41,1316,768],[0x42d2a61481018e313437200069,0x4298b48405218e313437200189,0x2b58b5106941cc208037c00660,0x1b58b525073148208037e01418,0x2ad4d6250419cc208037c01980]),
(0x20c0c613f6c13c098c00,[0x1c691308d0a000,0x110b01c4648540,0xc250208c11da0],[16435,16399,10,20511,20499,1328,13,136,2,5,49,25,816,24623,41,1052,33,21,24615,37,17,172,29],[]),
(0xce09fdf007c00e38000,[0x14801b50709840,0x250730c4509000,0x14881b40911c20,0x14606902641c40],[16407,18,14,20515,20491,6,2,21,26,24607,9,29,49,1560,1184,640,45],[]),
(0x845064c18027b03e198,[0x1c2803162515a0,0x10254006b51c40,0x35633890560540],[16435,16431,16427,20511,20503,552,41,45,304,49,5,24615,1052,164,21,1,9,33,24603,17,24591,29,928],[]),
(0x1031064c18027b03e1d8,[0x31a74aca609000,0x2da5530e809000,0x44059949194e0,0x1ab131453a420],[16435,16431,20523,1200,20511,548,49,2,5,20487,37,17,33,24611,41,45,25,24603,13,29,392,24587,9,21,684],[]),
(0x3045064c18027b03e198,[0x5ac01d2b2a840,0x5a93818b2a840,0x5ab1154c3a400,0x5aa2896c3a400,0x96d3a54c09400,0x154d3a56c08800,0x1d2d2a98b10020,0x1d2d12d800a8a0,0x15493902802c40,0x24ed030a610c20],[20531,20527,20523,1200,20511,548,45,41,176,5,37,49,29,664,268,21,1,9,36,1052,1568,812,1428,1288,424,512,944,33,24603],[0x142641d4c1a5641342f40020d,0x4a16c105a0228c329c32400215,0x6b16a4a0e6290620803800021c,0x4a18b105a61a80429c32400231,0x14c141d4b225831342f400261,0x6b14b4a0e3110c508038000270,0x4ad02600816994728c3240040d,0x4a83306752d2d1102f400415,0x6ad89518a838c8008838000419,0x4b10259861681472903240048c,0x18a80ac875312d10c2f400584,0x6a98958c483988009438000588,0x505330696acea1102f400831,0x6ad2c518a400d0708838000851,0x4ac486008a3982d28c32400861,0x4b0485986a3802d290324008e0,0x19050ac896b0ea10c2f4009a0,0x6a92c58c4401907094380009c0,0x8105330696acea1102f800c11,0x424012ace26a86c31035a00d10,0x990502c896b0ea10c2f800d80,0x20262a5ac19d641282f40108c,0x20c12a5ab21d831282f4010e0,0x6a56a610062a06209c3800110c,0x6a54b61003120c509c38001160,0x4896c428e0204c32b432401184,0x4898b428e6184042b4324011a0,0xa0062a5ac19d641282f80120c,0x40125089ab38d4433035a01248,0xa0c02a5ab21d831282f801260]),
(0x3441064c18027b03e1d8,[0x1d2a62c4d09400,0x9874a8ad08c00,0x1d2b628a308800,0x5a93818b2a840,0x293b58b128a0,0x1d2d2a98b08040,0x1d2d12d800a8a0,0x12d09d8b128a0,0x15874ac4d09800,0x31456a4e308800,0x31626a4e609400,0x1d2a62c4609400,0x40b115493b1a0,0x154c588043a020],[20531,20527,432,684,2,172,5,45,1292,41,13,788,37,296,164,49,9,1152,21,1168,25,1052,392,20511,816,29,1432,33,944],[0x519ac4ac68394820801fe001a4,0x494063850b2298368833200215,0x494c03850c1a96468833200231,0x31d2228d0d5316408033800234,0x4a0012ace26a86c31035a00c11,0x189ac5a928398a408038200d10,0xb526028e56110b18837000d80,0x6b16a4a0e6290620803840110c,0x6b14b4a0e3110c508038401160,0x51dac4ac683148208020001184,0x51d8d4ac6411506080200011a0,0x1944a21dac419690801f60120c,0x1954221dab499880801f601260]),
(0x3840060c18027b03e1d8,[0x154c49c4d0ac00,0x44059949194e0,0x5ac49c4a02ca0,0x14c6942b124e0],[16431,16427,16423,20531,1072,676,37,45,816,41,432,5,940,296,9,29,21,28691,176,17,2,49],[0x8126391a56290b18836e00e10]),
(0x2a30c0c18027a03c1f8,[0x44059949194e0],[16435,16427,16423,20527,1068,676,37,41,812,49,404,9,6,304,13,33,29,17,2,25,20511,45],[0x20dac5a928398a2080386000a8,0x231235a9a53990208038600860,0x2312b194ea6990208038600980,0x6b16a4a0e62906208038801610]),
(0x9830c0c18027b03e1f8,[0x44059949194e0,0x29a74b04408c00,0x1aa2b1270ac40,0x8e95a8ac03420],[16435,16427,20527,812,304,6,2,41,9,14,28691,33,17,45,25,936,49,20519,37,29,21,560,1548],[]),
(0x7833010f180730c61f8,[0x1ac3a56611420,0x1ab49d8511820,0x829034ac32ce0,0x256561c4408c00,0x34ac32c2801c40,0x52b11d8569800,0x19876944a0a400],[20531,20527,20519,1068,22,800,14,25,6,2,9,300,1300,41,45,49,33,37,1536,1436,32787,1572,1044,1328,20511,17],[0x498e4695810290312c36e00069,0x6b16a4a0e62906100838a000a9,0x41d6d4b144198a20801f8001e0,0x6ad883a9262906100838a00229,0x6b16a4a0e4198a208038c00288,0x6b16a4a0e3118a101038e00289,0x62928398ab69062080388002a8,0x42cec53524198a20801f800660,0x5b588394831194102438201809,0x2b58b5250419cc208039001818]),
(0x21e30010f1867f0001f8,[0x80d0a56c31ca0,0x19a95944408c00,0x44059949194e0,0x18a16ad2410c00],[16431,16411,22,20519,1068,276,25,6,2,9,14,28691,29,17,24627,33,41,1300,24607],[0x6256a694e41990208038600288]),
(0x25030c0c18027b03e1f8,[0x44059949194e0,0x31a55244408c00,0x52b01daa130a0],[16435,16427,16423,20511,804,296,6,2,9,14,41,37,28691,17,25,21,29,45,33,24623,49,560,1548],[])]

set_option maxRecDepth 9999 in
private def da_13_6 : Ds := [
(0x2814a84e18023981b31c,[0x1893ac8d2a820,0xe20a54569160,0x1dab228ac0a000,0x14e60a58b68080,0x44059949194e0,0x2da74a8a308800,0x11463950068580,0x30060a0aa3b480,0x1890ac876a8a0],[20531,20527,20523,20519,548,428,49,41,17,16,37,5,45,176,256,29,928,664,21,1,544,1436,1548,1328,940,24603,1164,1556,8,164,1280,168,788,1168,33,1540,1284],[0x110ea614c84ac6d0042b000095,0x6b16a4a0e62906208039200115,0x1b14d12ce8024a40982e800191,0x6b16a4a0e62906208039400194,0x81a641d4c1952b1102f400215,0x2b106228276ac6248032600581,0x480eb185a61214c21433000a28,0x2882658d076914c02433000c0a,0x6b16a4a0e6290620803960102a,0x6b16a4a0e6290620803980140a,0x12c0c52124334a33842f201482,0x6b16a4a0e62906208039a01508,0x229ac4a0e25806609439201828,0x5b049518a83b46408038001c08]),
(0x2830a84e18023981b31e,[0x1d2c2a88b08800,0x5893ac8d2a800,0x4aa22d8d3a400,0x1dab228ac0a000,0x2d276a8a208c00,0x1d8b228ad0a000,0x1aa22d850a4e0,0x2d456a4e300820],[20531,20527,816,940,10,2,20487,5,49,1280,41,164,664,45,33,29,25,28687,17,37,21,13,684,1052,788,168,1168,1328,544,1040,1576,548,1560,1416],[0x634ea20d662a50208039400095,0x6b16a4a0e62906208039c00194,0x624e4518a35b50208039401025,0x69169518a83b06208039c01064]),
(0x2890a84e18023981a31e,[0x2d85524ed08c00,0x158b224ed09800,0x2da74a8a308800,0x15446a4eb08800,0x114562c0838c20,0x1d456916803020,0x1008098e9615a0,0x1ac59149094e0,0x116c2a8020a4e0,0x1d2c2a88b08800],[20531,20527,816,940,2,20487,5,1280,41,45,664,25,49,17,37,9,33,432,21,164,29,1164,13,1052,1168,544,916,1420,176,168,788,428,548,1560,1040],[0x24eb185a61218a21433000a09,0x4b004518a35b50209c39201209,0x481812ace24354331035e01409,0x1b58b52507118a408039e01508]),
(0x1900f81673c03186001e,[0x10030a1a729980,0x10254006b51c40],[16435,16407,18,20515,20511,21,20507,1456,1,10,25,172,2,13,45,37,24591,5,28715,49,33,29,400],[]),
(0x240f0019ef0cc0003fc0,[0x19a35b025110e0,0x204b3112c194e0],[16431,16415,26,20531,1200,664,29,18,5,2,164,21,37,49,1068,33,10,41,20495,45,13,428],[]),
(0x2850e0499800f601bec0,[0xc2d0196c49c40,0x1d2a131a608c00,0x98b3a46d09800,0x1c2801943609a0,0x9436a4eb09000,0x44059949194e0,0xd46089803ada0,0x352c5a86501020,0x98b3a5a608c00,0x29285b081680a0],[20531,20527,816,1324,2,168,25,5,1152,37,1048,45,428,9,284,29,164,272,13,552,17,776,688,796,936,49,1556,904,1280,804,1548,1536],[0x4a88228d8d3acc808032e000d4,0x3ac4a611a640ca908038400154,0x130eb291aa1a12608038a001d0,0x1a90221dab331250801f20024c,0x4a8c7115ac22d0308035000254,0x62d4d195264104708031600303,0x2ad4d1b126410470803160090c,0x281814a88258da831c34a01029,0x131436a12b290e60802f6010c8,0x1b44c5a928398a40803a0011c0,0x511ac4a0e230c0b09439401221]),
(0xf0281d800f0c6183fc0,[0x4d1a18609d40,0xcea3304d0ac00,0x468101ac3a8c0,0x82d02d4619d80,0xcc3a86d0a040,0x44059949194e0,0x1c090ad03309a0],[20531,20527,20523,940,26,18,2,10,29,1048,33,428,5,41,176,49,28711,424,13,28695,1456,1432,1416,1024],[0x6b16a4a0e6290620803a200055,0x6ad88524e6290620801b40060c,0x52d886a4e6290620801b401203]),
(0x240f06067c0306778300,[0xc0c0a8a813520,0x44059949194e0],[16399,10,20531,20519,20515,688,13,2,20487,49,5,33,29,24623,21,940,45,25,17,1316,41,37,28699,1192],[]),
(0x8a10a487800fe061ec0,[0x24e612c030a980,0x1c28029a358980,0x149385ab13060,0x96969c0c0a860],[16435,16431,20523,20511,20507,2,152,41,5,49,45,552,25,428,21,33,17,652,1052,24615,29,37,13],[]),
(0x10510a487800fe063ec0,[0x31a74ac6609400,0x44059949194e0,0xdac12d2a09c00,0x31606a4e609460],[16435,16431,20519,1324,20511,2,20487,45,5,25,768,33,41,676,29,21,37,424,17,1052,9,28691,49,272,1072],[]),
(0x20a50a487800fe061ac0,[0x2c450a80c19d20,0x1626a4e609460,0x549381836ac40,0x1276ac4519820,0x19404256c690a0,0x8ca49c8168180,0x158022d2a6a0c0,0x280c1a04b694e0,0x1cac5890368140,0x1d2b0a8026b060,0x9691b00a69c20],[20531,20527,1200,1324,49,37,45,41,9,13,21,29,1,17,25,5,33,176,424,928,272,896,256,1564,1288,1448,812,676,1560,1300,1164,772,296,412,136],[0x234cb51d282b04300430600095,0x22d4d3306541c0910430600185,0x2b48641d4c4ac430802fc0021c,0x81a641d4c5a4821942e800229,0x4898500d0b0a8c469c34a00234,0x5a92d608033208709439600238,0x2096531daa60d2800433000261,0x8ce84b145219a25803960041c,0x98b5212168ce62142fc0042c,0x2b123399a41216a08039400434,0x2a583019a44094b09c39200438,0x99006a44b61c6a2142e800843,0x214c258d0c51c0d48433000861,0x5b58a4a0e61882021439600942,0x2990d22c6961c2a1002fc00982,0x494026288158da831c34a009c0,0x31c4b681245046c41434c00c28,0x1358b52123290e60802f400c88,0x890428d4c325603b438000d20,0x2d4260ccd0a0893942fc010c2,0x28c09609682182d51c39201142,0xa123398442b16a68039601182,0x28cec4a1422182d580394011c0,0x12d4d610c51a0293802f401206,0x32da71058a2010919434c01242,0x90a24240660cea5b438001250,0x42d8a68c292888039835e01484]),
(0x10b241e001fe038fcc00,[0x16a4048d1b040,0x106d1314802c20,0x100d0ad481b040,0xd8a4088d0ac00,0xd8d2090b0a800,0x44059949194e0,0x56a401ac19040,0xd8a409ab01020],[20531,20527,20523,20515,10,2,20495,49,45,808,13,5,156,552,176,33,41,1184,29,648,1536,1580,896,37,1456,1552,1424,1304,1416,136],[0x531a958c85404c70081fc00305,0x19270a14c5b48510c33200445,0x6b16a4a0e6290620803a401850,0x4b16d31147414201881b801910,0x6b16a4a0e6290620803a601a40,0x2b5845a928398620803a801b00]),
(0x30a10a487800fe061ec0,[0xd8d12d2a09c00,0x1d2d12d8a08c00,0x24ed1186c09000,0x306d118e909000,0x2c463a58302820,0x9693b58a00c20,0x96c1b52a09c00,0x8c3634e909000,0x8c74b46c09000,0x340a094e919960,0x3404088c361d20,0x34040958b30d20,0x34240212b61cc0,0x340a0a0663b160,0x340a0896c3a460,0xd8b49c24008c0],[20531,20527,20519,1324,2,20487,5,768,25,45,296,49,41,17,37,21,520,33,1052,652,1568,1172,944,172,9,420,29,13,1432,136],[0x6b16a4a0e6290620803aa00228,0x6b16a4a0e6290620803ac00229,0x6b16a4a0e6290620803ae0022c,0x3a481180c252dac41434c00261,0x1b58b52448398a40803b000270,0x6b16a4a0e6290620803b200414,0x2b4885998910cea08039c00434,0x1b58b52502398a40802e40048c,0x2ac88688e930d8a08039c00514,0x1358b52507314830803b400530,0x3984b681245046c41434c00829,0x4b088594ca10ced08034800843,0x5a58a68c26408e029039800861,0x5b58a4a0e61882029039800941,0x1b58b52507314820803a400960,0x3b44b328640052c41434c00981,0x189062a5ac3ad440803b000c28,0x1358b52123290e60802f800c88,0x1950611d4c4ada40803b000d80,0x38c814a9a202ccc41434c01141,0x1a98b69ca8498440803b001150,0x6a56a61466410e20803aa01180,0x6a56a61466410e20803ac01181,0x6a56a61466410e20803ae01184,0x1a0462a5ac3ad440802e401214,0x124643a1ac2ad460802f801250]),
(0x34810a487800fe063ec0,[0x5874ac4d19800,0x4e91984d62c00,0x3024008c768d20,0xc2a0096c6a4e0,0x24e612d8a08c00,0x96c1b52a09c00,0x1da612d830a800,0x1d2d12d8a08c00,0x24ed1186c09000,0x346612d8a09c00,0x358b1186909000,0x31a71186909000,0x1d2b1186c09000],[20531,20527,560,428,2,172,5,45,37,816,1296,25,17,41,296,9,29,928,1564,49,676,1164,13,1048,1172,1432,520,1292,33,21,944,1052,1408,768],[0x494c03850c52c4468c32800229,0x5184740d2c5b48508032e0022c,0x3a481180c252dac41434e00261,0x1050428d4c325603b438000829,0x48d68115ac228e608020800843,0x4954220d6c4180d09c39a00861,0x5b58a4a0e61882029039a00941,0x1b58b52507314820803a600960,0x3b44b328640052c41434e00981,0x12d89518a8190203b438001141,0x4898b428e6080a468c32801181,0x5118d4ad0219cc508032e01184]),
(0x1708787fcc306718000,[0x4691308d2a000,0x691308829c20,0x9ac220a608c00,0x1183489ab09400,0x34260110919440,0x9a51b08809c00,0x34491ac2621ca0,0x11832b44b0a400,0xd846882801ca0,0x344a1b0c1400e0,0x340b09183488a0],[20531,20515,20503,1428,10,2,160,13,45,21,20495,49,648,5,536,17,37,412,24603,33,944,404,25,1424,41,29,1072,904,1536,1192,1316],[0x290e86354b3246208022a0005c,0x22cea2a5066b02018833c000ac,0x4b0a65b54821c6208038e00740,0x49d06530855b46208034201103,0x1b58b52507308a40803a801580,0x4118b298435342049c35001601,0x5b50a4b0e6290620803a001700,0x2a0c75312b690620803b0018a0,0x2358a594e64a0620802fa01a20,0x1358b525073142020c3b601e00]),
(0x38800a087800fe063ec0,[0x2c461b4070a920,0x546181a249d60,0x44059949194e0,0x14c185ab3a440],[16431,16423,20531,1072,420,560,37,45,172,2,41,5,20523,816,25,33,21,17,20511,13,28695,20491],[0x499ab620ea290620801fe00e08,0x189855a92d3208708038e00e20]),
(0x4550ac87800ae063e80,[0x30050ad2730da0,0x1c680a80c6ac40,0x4e91984b031a0,0xd0c3854268160,0x110b01c4648540,0x9643814140da0,0x184c01428491a0,0x20653916068940,0x5463a563609a0],[20531,20527,20523,20519,1068,420,45,33,29,1,944,24595,5,9,41,896,49,13,172,37,296,1296,772,136,1560,25,32,1172,12,1052,1328,1292,21,17,812,424,1572],[0x2356651d2c2a040184308000c3,0x410a7030695844a69832200126,0x20865031aa3ad0930432a00143,0x3b56a6100640c222a438000151,0x8989518a81900d3ac38400170,0x4b56c428e0098a320832600185,0x384a4519236200d588396001c1,0x694886004b484663a832c00226,0x3356c51d242a0611003080060c,0x4312b089a51a8e031034a00614,0x98eb234684944c0283a200630,0xb1206888b40caa3982fc00843,0x5b58a4a0e61882029039200941,0x3b44a20d664300149439600942,0x3892c518a41a02d02c38000960,0xa8cd02ce21a0ac2242fc00981,0x2002a330674144d4ac30800982,0x1982c12d2051da541032a009c0,0x42d20399ac0a88228c322010d0,0x6a56c428e0098a320832c01490,0x3040a610474146d4ac30801608,0x30ca2591015012d61c34a01620,0x48c486008a304ad3ac32601842]),
(0x4990ac878009e062680,[0x44059949194e0,0x250328026111a0],[16395,16391,20531,1456,812,1288,9,424,5,37,552,13,16,29,1,900,45,25,33,20519,21],[0x80ad3a1632292c30831600126,0x215691058d020e650c32c00186,0x215a86004b0a46651c32c00226]),
(0x6050ac87800ee063e80,[0x1874b46611020,0x300b1186939020,0xcca08969601a0],[16435,20527,20523,20519,36,1024,49,432,45,5,25,768,41,13,152,37,9,17,304,21,24607,1,560,29],[0x130654914d42c070982f001214,0x130a34914b434013982f001242,0x358b52501398a41882e80140c,0x62cc53912d428030883ac01414,0x1a58b428e6080a468832801430,0x356c52506384a32082e80180a,0x62ca63912a434011883ac01842,0x1a56c428e0098ad20832801860]),
(0x7410ac87800f4063e80,[0x1ac3a44419820,0x24ec0346611020,0x30e91b40b12820,0x204b3112c194e0,0x30e968c0b0a840],[16415,20531,688,412,284,29,788,25,1432,5,45,520,9,17,172,1,41,13,20523,33,20519,49,28707,1572],[0x300ea115ac22c2940c1ec00095,0x30147115ab2302848c1ec000c3,0x3952b184066288d40832c00186,0x3098b015a7228694041ec0048c,0x4112b10586028a768c32800494,0x6b16a4a0e6290620803b800590,0x3096c015aa21c684841ec0088a,0x411691058a018ad38c328008c2,0x6b14b4a0e4298611003b8009c0]),
(0x8d10ac87800fe062e80,[0x2c0a0a06d618e0,0x4e91984c6ac00,0x162624ed19820,0x2c0a0a0666b0e0,0x1cca60d0168160,0x162624e668460,0x44059949194e0],[20531,20527,20523,20511,20507,424,13,41,9,284,25,1,49,136,45,5,16,37,1048,928,29,48,896,684,420,1164,1412,28,552,1560,812,1576,1428,768,1420,1292,33,816,1536],[0x1a84d610c542c2901c2f400095,0x356a4a0e620c222b038000151,0x484a4130e33200d5a839600191,0xb4c041d4b4b0432142f600243,0x4312500dab128c438434e00251,0x2086509daa62d0930033200262,0x6256d194264100a11c31600388,0x10a71a0ca605696883080082a,0x414e208c8c519a05a433000862,0x41c24180cb509a562434e00960,0x180ca58828214ed4b02e600a0a,0x4ad4d60803418e409439600a28,0x22d8531daa1892808032600a42,0x158242426190ea6ac38000a60,0x180e9230255a0cd5082f400c28,0x4284538dab4b08600435201043,0x42d20185ac3288229c33001051,0x344940d6a0b0c721430801091,0x204083992a10da55b032601141,0x218093850a5b1a510c33201150,0x1a58d12ce82902a0182e601181,0x2258651d0b080ad18835201842,0x90a33a04b625406982f601940]),
(0x1152864063c337f58000,[0x2c4c224ad09800,0x304b1a4ad0a000,0x142a0344c22c60,0x118258c0929c20,0x54d2808c1ac40,0x15ac20d6a00820,0x146b6918a00820,0x48c2a5a358800,0x152d08d6261000],[20531,20527,20503,20499,2,20487,5,9,1072,416,33,256,41,17,25,13,812,280,164,1300,136,49,45,1548,1424,21,24615,432,29,936,1032,776,37],[0x525ac410ab08c0231c20400055,0x5352c42ca40806231c2040010d,0x810a4b56c218a71882fa00454,0x21d432adac424c208033800498,0xa00a4b16d214c71882fa0050c,0x52ce22b48c4192308035800544,0x1358b52507314830803ba005c0,0x290230094b6b10931c34e00a41,0x2848302d426a18931c34e01301,0x19d2461568335420802f8018a0,0x1a0a7219496b16208037001a80]),
(0x10510ac87800fe063e80,[0x31a74ac0619420,0x44059949194e0,0x2c0a0a0666b0e0],[16435,20527,20519,20511,676,28,37,13,25,512,45,432,5,29,172,21,1,17,24619,49,9,1200,41,772,33,1072,688,24587,48,944,928,1172,136],[0x1a50260081328a76ac32401141,0x5b0c53912d428030883ac01181,0x5b1aa4a0e6214430803ac01228,0x1a42a219880096769432401828,0x32548105ac01c8b28c37601842])]

set_option maxRecDepth 9999 in
private def da_13_7 : Ds := [
(0x16410ac87800fc063e80,[0x30e91984d0ac00,0x24ec1186d09000,0x1d2b0282468860,0x184b0142969180,0x18640940c6ad20,0x1d840a8036ac40,0x204b3112c194e0,0x964181416b0e0,0x308b484a2680c0],[20531,20527,20519,940,688,156,37,29,17,9,304,1052,5,45,25,520,1,16,424,49,13,420,1164,536,1556,784,1544,1456,1580,1412,512,296],[0x499443958d42c0208c20400095,0x256240d8d0a8c4394164000c3,0x499443958d42c0208c1fc000d1,0x30d8112d27501a829032a00143,0x2b58958c48310203a838000151,0x4b58b428e6080a418832a00183,0x2858600d02491ab3a838000191,0x6356a4a0e6290620803b8001d0,0x48148115ac22cc708c20400251,0x31481180e252dac42434e00270,0x495611a807619a820832c00309,0x5356c424e0098a320832c0030a,0x50da91150c590e60803a20042c,0x3348a600470aca342434e00494,0x3814b115a6231230a01ec0060c,0x395834a144309ab08039400628,0x49d643158d428401842040088a,0x49d643158d428401841fc008c2,0x2ac8968c483300151c38000942,0x2808608d024b16d51c38000982,0x6248a6a0e62ac430043b8009c0,0x3316a68047090654a034e00c88,0x4b56c428e0098a320832c01105,0x515611a407619a820832c01106,0x3a544194cd5b0020a01ec01224,0x38d84494cd5a8404041ec01228,0x3898b015a6228694041ec0140c,0x3b5865a08a188a908039401424,0x3316d524e42a0611003a201620,0x48968015ac228e618420401842,0x30d61280e25118d4a034e01860]),
(0x7410e487800f4063cc0,[0x44059949194e0,0x1c28028c368960],[16415,20531,688,412,10,2,156,17,25,13,5,788,29,1328,41,1176,45,33,1436,21,548,49,1288,520,1408,768],[0x354b430e60a48510c32c00185,0x291ac5a928398620803bc001d0,0x2258a399ab2a06208038e00590,0x2254c399a82ac2018838e009c0,0x1ace8129ac324202903bc00d80]),
(0x8d10e487800fe062cc0,[0x30461adaa01c20,0x30481ada1500e0,0x1c28029a358980,0x549381ac1ac40,0xcc76898402420,0x30461ac2702920,0x1d6260daa0a000,0x18484ac81680a0,0x2c6839940605a0],[20531,20527,20523,20511,2,20487,41,5,768,424,25,17,9,284,21,29,45,13,37,684,33,256,1328,136,524,1292,1288,49,432,24615,172,1448,1052,1428,1324,296,1408],[0x490a641d4c6ac430042fc000a5,0x6a56c19845410ea08031600388,0x1b58b52502398a40802fe0048c,0x52d2d60803320e409439600825,0x3a4602844c520c45b4308008a1,0x62daa4a0e6214620803ae01418,0x3094740d2c6ac8508032e01510]),
(0x113281c600f3c7f98000,[0xd8a289ab01020,0x1469131a158080,0x142902da360880,0x56a281a413060,0x44059949194e0,0x340b0a46c2a080],[20531,20527,20503,18,10,20495,2,49,776,13,176,25,33,5,45,1024,37,41,676,1168,29,21,1536,24619,428,936,1416,136],[0x624c70ac0a6a06229032a00095,0x324ea4356c290620803a801a80,0x5b5893a146290620803bc01c80]),
(0x10710e487800fe063cc0,[0x242501183688c0,0x4063a563609a0,0x1c080a98368960,0x344c198e909000,0x344c1ad2a09c00,0x44059949194e0],[20531,20527,20519,1324,10,2,20487,45,5,768,25,33,17,424,41,37,21,676,29,49,1564,936,13,152,172,1052,1172,1408,1200,1448,928,944,1572,536,784,136,1288,1160,904,520],[0x184a6511276204d58039600145,0x356a430e90984321432600185,0x35263850b6284321432600225,0x184e84b1452184d58039600825,0x5b0c53912d428620803ae01184,0x5b1aa4a0e6214620803ae01224,0x5952a621a431c2018834201260,0x59487699894282018834201980]),
(0x10e243e001fe030f9c00,[0x86c21d0d02820,0x8672314d02020,0x94c0a0e468c00,0x20e46284602420,0x346c21c0a11420,0x34672304802c20],[20531,20523,1456,20515,14,6,2,20491,49,45,17,21,896,556,9,29,37,1420,25,808,1536,652,1184,304,41,33,1060,1304,668,268],[0x131696a143390a101832e00309,0x4b147335654106208038c003a0,0x314e9431aa5906208021e00438,0x128e81a58d590a101832e00449,0x3356c524a83906208021e00918,0x52c862b1a938c4102039e010c1,0x534ec4996520c4102039e01281,0x2b58b52507310620803be012c0,0x3b14d2a5664106208038c01c40]),
(0x240f181870cc0198331e,[0x142c028e823520,0x4a622d2d3a000,0x14ca391a160120,0x58b481a5310e0,0x44059949194e0,0x12b3a0c5091a0,0x14ea4a180205a0],[20531,20519,20515,944,18,10,2,416,5,21,49,688,25,24623,37,940,45,33,152,804,41,1192,1312,29,672,1564,816,1040,1024],[0x1140342cc44b14169c34a00095,0x1106032d0569d414b034a00215,0x429ac3acc9188a40801b400e80]),
(0x10d10e4878033998201e,[0x14c76916908800,0x1a63a56561020,0x308b698e30a400,0x2c2a020a66b0e0,0x1422029276ac80,0x242300984694c0,0x1a45a4ec29820,0x2c862b02702920,0x1c280298569160,0x34030a12b61cc0,0x30ad398090a160],[20531,20527,20519,1324,2,20487,5,768,25,9,33,37,41,45,1052,936,13,49,29,17,676,21,432,152,144,524,1564,1428,812,1172,776,928,280,912,1448,1572],[0x204e84b1456886602c39600099,0x1018b521213986d2142fc00825,0x2354c4a0e2094c302c39600845,0x11d2852d86005a32142fc01089]),
(0x10f241e00738ce06001e,[0x250730c4509000,0x10a66a90300820],[16407,18,20527,20523,1580,400,10,21,33,5,2,176,13,45,49,28711,808,37,41,29,1060,25],[]),
(0x2512a499800fc01bec0,[0x1d2b1286d09000,0x30e95880a0a060,0x1d825b46a0a000,0x1a93b04b1a820,0x304a1b56909800,0x1a261d2b0a860],[16435,20527,20523,20519,548,432,2,5,176,49,41,37,33,25,780,21,17,540,1072,24587,45,29,13,9,1328,928,168],[0x2a92261c8d1acc808032e01620]),
(0x3512a499800f401bec0,[0x30e95b46a0a000,0x2d276286d09400,0xdab49d8209800,0x1d2b1342619000,0x44059949194e0,0x2d876a86801420],[16415,20531,1200,676,412,2,156,29,5,41,788,17,1280,25,33,45,21,552,1420,37,49,24611,9,24587,684,168],[0x410a700d86129216ac32600491,0x2254228d8d3acc808032e009c0]),
(0x5212a4998007e01bec0,[0x31a74a84509000,0x1d2b1286c09000,0x1aa1b169088e0,0x40d60d49588e0,0x4e25a54d00d80],[16435,20527,20523,20519,420,688,2,41,5,20487,17,37,21,560,49,9,45,13,944,28699,33,416,25,284,1456,684,1428,904],[0x22da9518a81898708039c01a20,0x518623b105591a908035001c20]),
(0x5a12a4998007e019ec0,[0x943624ed09000,0x1da250d8b0a000,0x10254006b51c40,0xd425b42839400,0x4a0ada33a580],[16399,20531,560,1296,1164,2,140,13,5,37,268,21,45,680,33,1428,9,41,25,17,904,49,1052,29,1572,1580,168],[0x324e568c444296c08038a0014c,0x4984752c652218d0802000018c,0x501ab4a0e33118209438000229]),
(0x12a24c6001fe00efdc00,[0x82d0116a60d00,0x1a31214c22c20,0x214c1ac8113400,0x80d0a14c1ac80,0x214d22c6013020,0x46b2314d12000,0x116d4298310020,0x214b1b02711000,0x306d22c2812400,0x1040a9ab13060,0x214c1b56101040,0x11636290610020,0x8046a14c0ac60,0x214c1ac8011420],[20531,20527,20523,20515,6,2,20491,9,45,41,540,296,1184,49,404,1408,652,1552,1560,684,37,816,33,28703,13,416,29,560],[0x5352c41d66290620801fa00198,0x2306543567524c208022400498,0x2906a599093b5820803ba004d0,0x2b14343567498820803ba00b20,0x50d895910531da20801fa01310,0x218a35a50a3b58208022401b00]),
(0x8852a499800fe01bac0,[0xd49589ac09c00,0x44059949194e0,0x569389ac1a800,0x2c480a86d600e0,0x1c28031a358940,0x34080b0e250d60],[16435,20527,20523,20511,20495,552,41,5,49,176,24599,9,17,29,20,1,13,25,272,33,816,37,21,45,1456,24615,560,164,684,40,928,1420,1284],[0x12c8531daa1b0014a033001016,0x490e1180c25a9056b034c01412,0x490e1180c25a9056b034e01510,0x43169105aa018e329032401848,0x1a4063850b5308568833201940]),
(0x24c306067c00f6778300,[0x242a0358419440,0x2464134ac0a800,0x29695841ac40,0x8696b0a702820,0xac0b44b49060,0x88d48caa03020,0xc406b0a74a820,0x14d4846511180,0x44059949194e0,0x158d1106102d20,0xac6846b11120,0x98568d2a09c00,0x9a74814560460,0x24ed1054518180],[20531,20519,20503,816,10,404,2,13,5,176,172,1536,648,412,1044,49,21,1316,37,41,24623,45,904,29,1408,24595,33,25,17,1192,1168],[0x320836ac4c394204a835000251,0x1898432ca83a54d0802f600324,0x291a6430ea4ac620802fa00330,0x3ada5229064b06208038200550,0x6b16a4a0e6290620803c000610,0x6208d3156951c2018839e00650,0x31c456b08b40d2a08035000704,0x320eb615a95102018839e00710,0x19ca93218b110205342f601241,0x2a4eb429ac218201882fa01640]),
(0x154298418330f7f78000,[0x46a101ab230a0,0xc290356411580,0x4a1b48b2b020,0x4ab035841a840,0xd84134ab02420,0xc09089a561160,0x48c0356a19440,0xd651348c0a400,0x44059949194e0,0x411a9ab2b080,0x58d0116512860,0x118d1286809400,0x2cad0242c19c40,0x308d2ac2918800,0xd64615a908800],[20531,20527,20503,812,10,2,20495,13,536,17,172,168,41,5,520,400,944,1280,21,1556,24615,28707,49,45,37,1060,1160],[0x218e20a80b28dac42434e00055,0x5a8e22b48c48c2041835800451,0x214611014b31d096b034e00845,0x5a465111ac51d0608035800a44]),
(0x10512a491800fe01bec0,[0x4e95898d1a800,0x98a1b4e909800,0x2828388cc28160,0x1ac12d271a820,0x1da35304b0a000,0x5aa609633a400],[16435,20527,20523,1200,816,2,168,5,37,49,280,25,688,33,45,21,41,1072,13,176,9,928,17,676],[0x3a56a20da6120ac08039c011c0,0x62da9518a820ce208038401a20]),
(0x14512a491800be01bec0,[0x31435a4ed01420,0x98a1b4e60a400,0x2c4c3b46a0a000,0x44059949194e0,0xd876896909800,0xda060969098e0,0x2c4c3b4081a820],[16395,20531,688,1428,1160,2,136,9,5,41,1068,37,928,33,25,29,13,20523,45,17,21,24603,49,408,680,676],[0x29ccd5a9234104c08038a00614]),
(0xd02e04608333186331e,[0x11ac32ce909400,0x40d6196a29c80,0x1d66228ac08800,0x4aa201ab330e0,0x34cc3ad4509000],[16435,20527,20523,808,432,10,18,21,688,2,49,1048,41,29,13,45,172,25,5,33,804,37,1168,20511,1052],[]),
(0xd4298418230f7f78000,[0x46a1308d2ac00,0x308d2ad4308800,0x94b28d8d09000,0x44059949194e0,0xc8c6aca202420,0x2d5958a19040,0xd4b289a408180],[16403,20531,944,400,10,2,144,13,17,41,1308,5,37,1160,25,29,20527,45,812,20503,1296,21,1044,1576],[]),
(0x2862c003f8760c0ffc00,[0x82d011833ad00,0x86c2040d42ce0,0x88d1b16809c00,0x5023adac18080,0xeb4086c23420,0x21672306d08800,0x44059949194e0,0x1ac204eb40c40],[20531,20527,20515,30,22,812,14,6,2,9,304,540,33,1164,300,17,1308,45],[]),
(0x114281c18333c7f78000,[0x15ac2016112860,0x82902da561060,0xd4d2888c0ac00,0x142b0118d1a840,0x44059949194e0,0x8a9231a018560,0x56a181a2230a0],[16435,20527,20503,20499,1072,10,2,160,5,45,13,33,20495,37,29,49,944,17,25,176,41,1456,784,1160,24619,420,1024],[0x6b16a4a0e6290620803b0018a0]),
(0x113281c60c3f0180331e,[0x302b024ed2a080,0x56a281ac390c0,0x10254006b51c40,0x340b0a4ec2a080],[16411,20531,1072,1432,940,18,664,21,10,25,2,5,160,45,13,28687,41,676,29,776,49,24619,152,1024],[0x61448498ea080646ac38000055]),
(0x2862038f0677ffe00000,[0x184b095a023060,0x8ca2b58408c00,0x18ac1b40b11020,0x8aa301a408d80,0x180b0b4622b080,0x44059949194e0,0x6d230222a8c0],[20531,20507,22,20499,14,30,6,2,9,20491,17,296,1164,45,1280,816,37,49,24623,41,32803,25,1560],[0x6b16a4a0e6290620803ba008a8]),
(0x30c081d800fcc6183fc0,[0x56c1804d3a8c0,0xccd3a98b08800,0xc0d0ad823a8c0,0x194c19c4d0ac00,0x34ca62c2919c40,0x10254006b51c40],[20531,20527,1072,940,26,18,10,2,5,428,29,45,33,20487,41,13,424,1280,1176,32791,49,1200,1024,21],[0x6256d2a8873202018838e00053,0x32567291ac428230083b800055,0x625ab514623202021c38e000d1,0x4b58b520e6290620801ba00c0c,0x5356c29c62324880803a600c14,0x4a1ac5a8e6290620803c200c30,0x6ad893a0a4518620803bc0101c,0x6156d1a8472202049838a01051]),
(0x243f00067c0306778300,[0x46412d2d020a0,0xc270296d12500,0x44059949194e0],[16431,16399,10,20519,940,812,13,648,45,21,164,2,29,28723,25,24619,160,33,5,41,37],[]),
(0x10a20a487800fe061ec0,[0x204b3112c194e0,0x30660812269d60,0x24e61b0225a800,0x34660312209d60],[16435,16431,16423,20511,676,304,37,49,1068,45,420,29,33,560,13,21,25,784,5,136,2,17,9,152],[])]

set_option maxRecDepth 9999 in
private def da_13_8 : Ds := [
(0x87c3ff0e6078f000000,[0x4881b52511800,0x1a30a4c712080,0x250730c4509000,0x8881802669520],[16395,6,2,20519,20507,22,9,1556,548,14,25,30,33,49,24611,45,284],[]),
(0x160318087800fe063fc0,[0x31ab4986401420,0x10254006b51c40,0xcc7089ac5a400],[16435,16423,20527,1068,432,10,37,164,2,13,18,5,25,28695,41,21,33,45,24619,29,24607,688,49,1552],[]),
(0x23c08199ff00c0003fc0,[0xc0b089ac324e0,0x4e93306d12000,0x44059949194e0],[16415,26,20527,20515,1196,1316,29,408,10,13,18,49,33,28695,5,41,2,45,37,20487,21],[]),
(0x620544718027a1381f8,[0x31a55a44609000,0x44059949194e0],[16435,16431,16423,20523,420,300,6,2,9,45,17,37,28707,33,13,25,688,808,21,41,29,532,24607],[]),
(0x23830013f5887003fc00,[0x86921d8b0b400,0x10ec5b40311820,0x204b3112c194e0],[16431,16415,16403,14,20531,1072,17,684,29,1180,49,37,780,21,25,6,20491,33,2,45],[]),
(0x28c0c44718027a1381f8,[0x158b3a44d08c00,0x2d855244d09800,0x44059949194e0,0x29275b1a011820,0x2d85525a009840],[20531,20527,432,1324,6,2,20491,9,13,1164,49,1536,25,916,29,804,41,33,808,652,292,304,412,45,1432,17,21,816,420,37,1152],[0x1b58b52507314820803c400158,0x3a8c9115a41ad8102035000229,0x21923428ad3ad820803b600238,0x30da452ca9620e20803ba00258,0x3a96c691282986208038800590,0x3b58b518a84906208038800930,0x20ccd2a18a4ace208022200a30,0x3a86d1152c32c8102035000a41,0x218e54286c4ada20803b600a50,0x3892652c646958102035001089,0x3288d1a1892ace20803ba01148,0x2206932ced2a9820803b601188,0x511674a18268cc101439c01209,0x511ac4a0e658c4101439c01241,0x1b1a83ac89514c20803b401248,0x389a352ccc4948102035001441,0x220a732d2c1a9a20803b601540,0x215a61ad2a620e208022201580]),
(0xa830c10f408730ffc00,[0x1ab4b0e408c40,0x25871b40a11020,0x46722d2c13400,0x44059949194e0],[16435,20527,20519,816,1068,14,6,2,292,45,33,9,17,25,676,41,21,20499,1036,1328,24607,544,1408],[0x4b5883a9662906208038c014c0]),
(0xa633010f0087c0c61f8,[0x8a732d2c0b400,0x250730c4509000,0x4cb29d8d02440,0x2d2c3b40309040,0x25653b44400c20,0x34a732c2c02040,0x30cb2b40a12020],[16423,20531,1456,1068,292,6,2,37,22,14,9,20507,17,25,41,28691,33,49,45,1044],[]),
(0x330087c610fc06183fc0,[0x82d00d4c3a0c0,0x8e83314d08c00,0xc2d0298741840,0x46641d8d12800,0x29874186410020,0x548131a601c60],[20531,20523,1200,1064,26,932,18,2,6,10,13,20495,29,37,1176,45,672,49],[0x629283996d290620803c400c50,0x4a18a5b4a43986208022600cc0]),
(0x3180c3c318760c0c61f8,[0x82d02986414e0,0x21aa61c4408c00,0x5053998a13400,0x1ac504e511900,0x44c534e641400,0x29864144708c00,0x1a511cc80b140,0x80d628e609500,0x8ad020cc09d40,0x314403462404e0],[20531,20523,1200,1064,30,22,2,6,14,9,804,49,304,1536,33,540,17,1308,276,45,41,1172],[0x6290d590662a4e208033a00588,0x2996961067429a20803b600c28]),
(0x18830c10f408730ffc00,[0x40d6256438c40,0x1ab4b023110e0,0x116960c4d0a000,0x110b01c4648540,0x8233916903580],[16435,20527,20519,1072,932,14,544,45,17,6,2,33,9,20491,25,29,21,1036,28715,28699,41,1408],[0x4b5883a9662906208038c014c0,0x3250a2b4eb610620803b6018c0]),
(0x18633010f0087c0c61f8,[0x4cb29da012580,0x250730c4509000,0x4cb29c0d12580,0x25653b44400c20,0x1da25a58301020,0x34a732c2c02040],[16423,20531,1072,932,800,22,14,25,540,29,9,6,2,17,276,37,41,33,1068,1044,49,45],[0x51d634a1a2610c101438400229]),
(0x30e083d8107387ff8000,[0x28881b40b11420,0x4a68468230a0,0x10622b5490ac00,0x282b034622a080,0x44059949194e0,0x14606904b52420,0x403688882b140],[20523,20503,18,14,26,6,2,20491,21,9,32799,304,49,676,45,1164,1536,33,37,1448,24611,29,1572],[0x634c43a548189610143a000449,0x4b4e54296c104041983b600541,0x52d886a4e61040520c390009c0,0x4a14569d6c20cc20803b600c48,0x6b16a4a0e6290620803c600d00,0x4b10b699471040520c3be00d40]),
(0x24832010f1887c0c61f8,[0x8ac09ccd4ac00,0x158b3340912820,0x44059949194e0,0x158b4b40a09840,0x1da162d2410c00],[16435,20527,1328,300,6,2,14,9,552,41,25,49,640,17,20519,800,37,28707,33,29,21,560,20511,45,680],[]),
(0x24a32010f1887c0c41f8,[0x30a7334090a840,0x1ccb6144a0a400,0x158b4b40612820,0x1a5399690b040,0x30a74b40a11820,0x358b494e201820],[16407,20531,560,1172,276,6,2,9,21,41,20527,45,13,1328,37,33,28707,25,49,17,932,1300,29,300,1180,1048],[0x40d855248d3acc20803b400628,0x49d4b215a3620c20801fa00660]),
(0x380067a60f0cf0003fc0,[0x4c938c4d03140,0x31a33984509000,0x298d324e110060,0x250730c4509000],[16435,16415,26,20523,1072,1184,29,664,18,41,37,10,6,21,2,20495,13,33],[]),
(0xc41607000f60607bfc0,[0xd670b10d12800,0x204b3112c194e0,0x5ac59d401a040,0x18b6a14309c40],[16435,16431,16427,20515,816,920,49,45,684,29,552,33,1,424,32807,41,25,10,21,17,13],[0x6b0ca4a167290620803c401c20]),
(0x2c0067be0f00f0003fc0,[0x80d08ce932980,0x31a33984509000,0x10254006b51c40,0xcca3a58d10400],[16435,16415,26,20495,10,6,2,29,18,28695,13,21,32815,24619,1048,896,33,688],[]),
(0x1181607002758303e1f8,[0x2da56284408c00,0x40a3adac120a0,0x44059949194e0,0x1ac0ace542840],[16435,16431,20523,944,556,14,33,6,2,284,45,17,21,49,29,9,28711,1060,41,37,25,304,684,788],[]),
(0x1301606000f70607bfc0,[0x4475a14c03460,0x2cec0886a43400,0x2da36284509000,0x10254006b51c40],[16435,16431,16427,1200,424,10,6,2,49,37,13,18,28695,21,41,20515,20511,45,33],[]),
(0x2441607000f60607bfc0,[0xd8812ced0a800,0xcea0ad8d02040,0x44059949194e0,0x9886acea08060],[16435,16427,20527,1200,424,10,6,2,13,41,25,17,20515,688,21,808,33,552,20511,37,684,796],[]),
(0x2c00607000f70607bfc0,[0x29a362c4509000,0x10254006b51c40,0xd6c69d4202020],[16435,16431,944,1324,1180,424,10,6,2,49,18,13,21,29,28695,37,25,45,41,24611,33,688],[]),
(0xe3df87e00000007bfc0,[0x468101aa3ad20,0x44059949194e0,0x25a241c0509860],[16423,34,30,20495,10,6,2,42,37,28719,1576,25,13,22,28699,18,412,45],[]),
(0xe02c04c0076730c61f8,[0x1d6a2b42901840,0x8ca2b0ed02c20,0x204b3112c194e0,0x1d6a2b40909840],[16435,16431,20523,1196,932,560,14,49,25,22,804,41,29,300,9,6,17,32803,45,37],[]),
(0x10c2c0418931fc0fbc00,[0x44059949194e0,0x30890356718440,0x46a101ac3ac80,0x889031a718560,0x22231ab1a8e0],[16435,16431,20511,812,684,176,2,5,49,45,412,10,25,21,41,37,24619,33,1160,29,13,17,172,168,1072],[]),
(0x278103bcf980000c61f8,[0x182b115a03a500,0x250730c4509000,0x218569c4408c00,0x4ac301a712120],[16419,30,20507,22,20491,6,2,33,14,9,28691,17,1172,25,284,1316,45,304,1036,1024],[]),
(0x3060c04c0876730c61f8,[0x8cd2a9800ace0,0x1ac59caa088c0,0x4ca29d6c13400,0x15a75b00612420,0x44059949194e0],[16431,20531,1072,812,22,14,6,2,300,9,45,41,32787,25,37,17,33,49,20523,29,1052,936,1172],[]),
(0x8a24c4c087e700c41f8,[0x98d0154b098e0,0x80d3ad4609580,0x1d6a2b02911800],[16435,16415,20527,1068,796,6,2,20491,29,49,25,17,668,560,13,9,41,37,404,296,28711,33,1456],[0x635075a543214c20803b4010d0,0x1b48a5a5862a0e20803ba01490]),
(0x150246460c3b3006331e,[0x4aa619ab39000,0x10254006b51c40,0x1ac09d6a29880,0x198a234e502c20,0x14e902da161880],[16435,16415,20527,1068,176,2,29,668,18,21,10,13,25,28687,49,5,24619,168,41,904,432],[]),
(0x26623030fe70000c61f8,[0x90c384ad32c00,0x10254006b51c40,0x1d8d120a00acc0,0x90c384cb680a0,0x4ec434a232c00],[16419,30,20527,20507,22,1300,33,300,6,2,25,14,17,540,24627,45,9,796],[]),
(0x3c000f9c0e0e03effc00,[0x112c40c4d0a800,0x88a1852d43000,0x44059949194e0,0x9205310d08c80],[20531,20523,38,34,1440,26,22,41,944,14,10,6,2,560],[]),
(0x1c036001e30cf6183fc0,[0x98d0256619c20,0x4cb38c4963400,0x44d01d661a580,0x44059949194e0,0x1ab3a58608860],[16435,20527,20519,688,18,26,20511,29,45,1304,10,6,2,21,428,41,13,1552,1060],[]),
(0x18c36001f00cf6183fc0,[0x4461b12d02ce0,0xc0d0892c32ce0,0x46961d6d01840,0xced32d2113000,0x44059949194e0,0x196911c6c03420],[16423,20531,1072,420,10,6,2,26,18,13,20511,32791,428,1304,20527,29],[])]

set_option maxRecDepth 9999 in
private def da_13_9 : Ds := [
(0x2c021c20e3fc07ff8000,[0x11881b40a11420,0x40c408ad1ac80,0x8b621a508c40,0x44059949194e0,0x5ac100ab22060,0xc0a095826a080],[16435,20515,944,26,672,18,14,21,6,2,304,1184,300,9,45,1408,1560,24619],[]),
(0x23c0079feffff0000000,[0x15a03906612c20,0x8270348c30ca0,0x250730c4509000,0x14e33104d0ac00,0xc27008cc2b480],[20511,26,22,18,20495,10,6,2,38,34,29,36907,432,13,24627],[]),
(0x128228e1c0135800f0c,[0x2c4160da849540,0x204b3112c194e0,0x21272a9a258d80],[16435,16431,16427,16423,20515,548,37,49,424,45,17,944,21,664,20507,41,33,20491,29],[0xb58b52500398a418833601e00]),
(0x5c61e064cb01983e00,[0x548680c711060,0x1666850919040,0x58268067424c0,0x44059949194e0,0x34050a926208e0,0x34050ace222120,0x34050b0863a120,0xc8c11960505a0,0x24654118168160,0xd2a4196168180],[20531,20527,20523,20519,2,164,41,5,896,49,512,45,384,25,796,29,13,272,9,1288,140,1568,33,28695,1440,21,17,1560,1152,37,1072,1444,1564,1548,1196,1420],[0x6b16a4a0e6290620803360002b,0x4b58b398825150308033600164,0x1a4c7234ac5204b08036e002b0,0x1b58b12149398a40801ea0044c,0x130c83a54d20d6508031600464,0xb165681493208718838e004b0,0x1b56c52448398a40801ea0090c,0x13106534e920d6508031600924,0xb0ab525a03208718838e00a30,0x1adac524c4388a80801ea01148,0x121865346521d6908031601160,0x958b525073348018838e012a0,0x4358b4a8c7188a408033801c08,0x120c362d47225a508038801c20]),
(0x15478660438c064321c,[0x20eb2852669180,0x8a322926381a0,0x288332ce168040,0x1d032898469920,0x1820996869540,0x52a4018469560,0x44059949194e0],[20531,20483,944,1408,1068,1308,29,1,45,1184,33,37,9,808,17,516,280,25,688,21,916,41,800,5,168,1172,1568,20,912,1412,1284,1280,1304,1168,144,640,28687,13,1048,1416,49,1328,1196,40,1160],[0x6ad8a494022202638c3220001a,0x6994c009254102b19c32200029,0x680ca4a1672142c10c32200148,0xb58b525073148300838a0028c,0x424065918329c2a68833200294,0xb1aa5806511c8849838a0048c,0x400ca4b5672142c10c332004c4,0x98872a5636b10a0083b800a0c,0x4194c009256902b19c33200c05,0xb548625670088331438a00c0c,0x8d6c41d492988d10038a01288,0x428c060d6439429134332012a0,0xa8e458ca9635061003b801488,0xa06b515a03248c38838a01a08,0x4314659d2d2902018833201b00,0x42d8a494022342638c33201c02,0x8d0a59d891008d29838a01c08]),
(0x130078660438c066331e,[0x44059949194e0,0x1266050d22ca0,0x340909d06228a0,0x348b2a90709800],[16435,20527,20519,20515,20503,18,45,21,10,912,176,5,2,37,13,432,41,29,24603,33,25,49,688,1048],[0x620ca4b5672902018832801015,0x51d0d4b1662902018837401b00]),
(0x283260219c030611b2c6,[0x214b60da709800,0x44059949194e0],[16391,2,20531,20527,20523,1068,5,1192,45,33,49,420,17,20511,9,25,21,24603,29,13,24599,41,37,24595,24587],[]),
(0x6484ad073041c06321c,[0x106224a768820,0x110b01c4648540,0x2925620c368960,0x4453990968080,0x34a73200b0a880,0x4463952869000,0x34a73248b0b000,0x34a33218458540,0x34c32a54160160,0x2c46195286a980,0x2c451990c6a540],[20531,20527,20523,20519,552,272,37,17,9,1,172,45,5,33,1028,48,29,21,49,25,41,804,640,688,20,24607,808,1444,1440,1304,1160,1032,1544,672,540,28,536,1556,784,1548,1292],[0x2b56c22849098e302032400132,0x2da9519012906261c3940018a,0xada9519002906261c39c0018c,0x2b16d510414a0e301832400243,0x25ab3290509c626103940028a,0xa5ab3290501c6261039c0028c,0x29c2a20cc0589884b439600415,0x20803334e15312b41430600458,0x4b16a689010106539834600470,0x2910d3312050ceb088306004d0,0x25a65a1452304338439800514,0xb0c40146d4292259c3ae00530,0xb54961163118a041c36c00862,0x1d84518412a50d1ac3960090a,0xb0861146d42d2051c3ac00922,0x2c69519012904d61c39600982,0x9c4a20cc05b50c49439400988,0x1187328450ad0d1a439600a0a,0xad47289286b0602183ac00a42,0x246b3290509c4d61039600a82,0x1187328650ad026a439400a88,0x2a006228e90b0435b432400d20,0x2a827190cb0358848839601015,0x1c86688682856953030601029,0x4a96c135000986539034601061,0x2b5046192a008eb08c306010a1,0x30e142c442a54369839801205,0xa967281286b0623103ae01241,0x2892d1918b01cc80a839601405,0x2b52220d805a8c809c39601414,0x29808510e14b4435b032401a40]),
(0x45e864868cc06183e00,[0x2c643a40c099a0,0x44059949194e0],[16391,2,20527,20519,20515,940,5,1308,33,13,37,804,552,25,49,41,1576,45,29,9,432,17,28695,21,256],[]),
(0xb0f019e130cc000331e,[0x44059949194e0,0x1ca222560305a0],[16415,26,20527,20503,18,20487,2,29,45,5,1280,13,10,24591,21,49,41,24627,33,24615,37,688],[0x4a9885b4e62902018833400b00]),
(0x1141285070c439903fc0,[0x110b01c4648540,0x344519d6160100],[16435,16431,20515,20511,20495,10,29,13,540,33,2,172,5,17,49,21,24619,37,41,25,24615,24603,45,1072],[]),
(0x11412a519034c8703ec0,[0x44059949194e0,0x2c4a1a1ac09c00,0x306512120684e0],[16435,20527,20515,20511,20495,2,20487,29,5,9,33,304,24619,17,13,45,37,1200,21,688,41,25,24603,49,1072,176,1448,160,136,1024],[0x134e322d09515860803ae01184,0x6b16a4a0e6290620803c801888]),
(0x11452a519034c8703e80,[0x300509da240d60,0x2c4a1a1ac09c00,0xd09589a1600e0,0x4e6601ab1a040,0x10254006b51c40,0x2c451a1a138180],[20531,20527,20515,20511,20499,176,49,5,33,9,428,17,1,12,13,45,24599,29,25,260,21,41,37,160,412,136,256,304,44,1568,1172,912,24619,940,32,1052,1040,1420,904,1540,928,284,8,1024],[0x2b1a8525641882031c3460008d,0x11c2950164195a86183ac00095,0x2b58a42d24188c708034600107,0x104ea4ac04195866a03ac00115,0x11da41a169514206183ac00191,0x134e322d09515860803ac00194,0x1b54c5a487289060803760080b,0x6b16a4a0e6290620803ca00889,0x2b02418168509a931c34600981,0x1a9ab61127288204183760100e,0x6ad8951d06290201883ca01106,0x2858322c08508c76a434601184,0x9d265898a180a82343c80180a,0x200eb518254358910c37601888,0x1a8272812b609a441837601902]),
(0x19021e3013c03679801e,[0x158d2290118040,0xca72198d42840,0x10254006b51c40,0x11a8530a118040,0x11836a90128040],[16435,20523,1456,1068,424,10,18,2,13,172,45,29,5,49,20503,21,28711,25,24607,41,37,33,432,176],[]),
(0x180e78201f00c061b31e,[0x11022a981380c0,0x15ac520e0204c0,0x15046a981380c0,0x1da462903288c0,0x19a06290329c80],[16427,20531,1456,1068,424,10,26,18,21,20511,41,2,13,5,29,20503,37,45,33,49,1048,688,928],[0x2150c52c201892d31c3a000605]),
(0x26030008e3f477fc0000,[0x4a02186d13160,0x11ab28c4a0a000,0xcc501161131a0,0x44059949194e0],[16435,16431,1328,812,680,18,14,21,45,1036,25,32807,49,32799,2,5,176,672,20491],[]),
(0x64260600330f46fb000,[0x8ad00d4b0b080,0x2c651308d0a400,0x44059949194e0],[16435,16431,16427,1196,680,420,41,10,13,17,28707,21,544,29,24607,28699,2,5,20487,49],[]),
(0x31804383ee77f3000000,[0x198d0940221c60,0x204b3112c194e0,0x10ed00cc22b020],[16411,22,16403,14,20531,1428,25,944,17,1164,49,29,284,28715,45,32803,41,37],[]),
(0x1600738ce9f1f00c6000,[0x8851982703580,0x204b3112c194e0,0x30e40b40519840],[16435,16415,1456,796,22,556,14,25,17,29,28715,49,276,6,9,41,28711,45,28707,33],[]),
(0x140c679983f3c6180000,[0x9a40302629c60,0x44059949194e0,0x8872982d1b000],[16391,2,20531,1280,944,26,5,24611,29,18,21,688,49,41,33,28719,28711,45,37,10,20495,13],[]),
(0x1e03c00c0601f3effc00,[0x100d0892c52c60,0x100d0896962860,0x46d4b14022c40,0xd4b4b04d09000,0x44059949194e0],[20531,46,20483,20523,38,30,22,14,10,6,2,20499,17,812,1060],[]),
(0x7c0f80fe7f0f1e00000,[0xc0d0888c2acc0,0x8ab3308103460,0xc260348c2ac40,0x82d5998501060,0x44059949194e0,0x18a32340811c20],[20507,22,18,20495,10,6,2,30,46,38,13,24627,33,25,1040,32811,49],[]),
(0x150198460c0801e7bfc0,[0x25a34300409440,0x10254006b51c40,0x310b4b46511000],[16435,16419,1456,672,18,428,10,6,2,13,21,33,49,29,1280,45,25,20519,41,28703,37],[]),
(0x16004f83ef8780039c00,[0x2828388cc28160,0x11a760c4609400,0x10e26b00609460],[16435,16415,1456,284,6,2,22,9,24603,25,49,1024,29,45,28715,37,41,33,17],[]),
(0xc41600e6236c780001e,[0x11865b441180a0,0xc0a2898469960,0x44059949194e0],[16435,16431,16411,1324,536,944,25,17,428,10,45,13,5,2,144,49,24615,640],[]),
(0x43ce6267f000061b300,[0x20e1301a519040,0x250730c4509000,0x2064115a709800,0x106c415a0384c0,0x20c0385a228c80],[20515,20511,26,20503,18,10,2,20495,29,21,13,5,144,136,664,24627,45,904,512,33,408,1200,928,912,384,1448],[0x6b16a4a0e6290620803cc00d00,0x6ad8952020290623983cc01300]),
(0xd014189e0c33e003300,[0x1896988328820,0x44059949194e0,0x182802c6569040],[16435,16411,1328,936,1432,684,25,18,5,2,16391,29,21,37,10,20495,13,49,20519,45],[]),
(0x141c4f930e7e000c6000,[0x250730c4509000,0x34e81048619400,0x4a3b4a408cc0],[16395,6,2,20523,20515,20511,9,1192,768,22,25,14,17,49,45,20499,37,41,33,29],[]),
(0xd81cc43e0007cec6000,[0x5ac4886621400,0x44059949194e0,0x8046a58509860],[16423,16395,6,2,20531,1328,9,512,14,37,22,25,808,17,33,41,29,1044,49,24623,28703,544],[]),
(0xa1cb3b3f1800c0c6000,[0x21a71048619400,0x250730c4509000,0x50368045218e0],[16419,16395,6,2,20519,1444,9,768,22,49,25,14,20499,17,45,41,1568,37,33],[])]

set_option maxRecDepth 9999 in
private def da_13_10 : Ds := [
(0x2900c609e3f436780000,[0x10254006b51c40,0x10a06b04a1a020,0x34641010129980],[16435,16407,18,16399,10,20515,21,24623,13,944,33,2,172,29,25,41,37,45,24619,5,49,1536],[]),
(0xf00e7de00f300003fc0,[0x82d00d0c3a8c0,0x8cc3a9a00a060,0x10254006b51c40,0xc4c401a751820],[16415,26,20531,20515,688,18,29,24619,13,10,6,408,2,21,1448,37,33,664],[0x4a1ac5a8e62906208037e003c0]),
(0x1c7ff000000003effc00,[0x868091406ad20,0x110b01c4648540],[12331,38,34,20499,14,10,6,2,41,28719,928,29,26,17],[]),
(0x1062606004fb01f83dc0,[0x86c0996d42800,0x96a4186d0b000,0x58a00da812cc0,0x44059949194e0,0x50a1196303580,0x80d32d480b060,0x5aa5984803060],[16435,16431,20523,20515,680,6,2,20491,9,49,45,21,1184,41,37,29,17,28703,428,524,13,920,816,33],[]),
(0x30c0606004fb01f83fc0,[0x196c0886a43400,0x90a0996c03460,0x44059949194e0,0xc4d0214c09960,0xdab3214203020,0x4465b14803460],[16431,16427,20531,1200,808,920,41,45,428,10,13,18,6,2,1444,21,32791,37,29,1440,33,936],[0x6b16a4a0e6290620803ce00150]),
(0x16038003ee0603effc00,[0x86c2256d0a000,0x102d009681a580,0x1ac125630a080,0x44059949194e0,0x310d088041ad20],[16435,16431,20519,940,1052,816,22,49,37,14,10,6,2,544,17,29,1316],[]),
(0x307d80600e0e03effc00,[0x40d1894822560,0x44059949194e0,0x48d00c4b42920,0x48a4ad0013460],[16431,42,20499,14,10,6,2,34,26,22,17,32799,29,24615,552,45,1568,37],[]),
(0x26030009e3f4f7f80000,[0x8a620c2d5b000,0x4a62080b63460,0x44059949194e0],[16435,16431,1328,812,680,18,21,1040,45,25,20495,10,6,41,2,33,37,32807,32799,49],[]),
(0x320584c1801f0ebbc00,[0x82b2254d60c00,0x25400b06d12c80,0x204b3112c194e0,0x9490ac8303580],[16435,16431,16427,16423,1064,548,41,17,912,13,400,37,45,28699,49,304,9,28695,140],[]),
(0x33800f83effff0000000,[0x1066104ed030a0,0x10cc28c4d09c00,0x44059949194e0],[16415,26,22,20499,14,10,6,2,24627,1428,42,36903,29],[]),
(0x18ffe0000003f7ff8000,[0x148a10d2d0ac00,0xc2a289a022d20,0x44059949194e0],[12331,38,20503,18,14,10,6,2,24623,1060,30,26],[]),
(0x26030013f601fc0ffc00,[0x40d209871ad20,0x86909d8b03480,0x10400a56d19d80,0x1169030e20b460,0x204b3112c194e0],[16435,16431,20519,812,22,932,45,1052,17,14,560,49,10,6,25,2],[]),
(0x38001fb81c03f7ff8000,[0x152c20c4d0a800,0x10231140d4b140,0x10254006b51c40],[16435,20523,38,1444,688,18,14,10,6,2,36899,36895,41],[]),
(0x582606003f1f7ef8000,[0x10611296d2b000,0xac1888d52c20,0x204b3112c194e0,0xd850888d52c00,0x8012296d19580],[16435,16431,16427,1196,680,944,41,21,532,14,45,10,6,17,32803,37,25,32795],[]),
(0x3c00601803f3f7ff8000,[0x148b10d4d0b000,0x154c20c4d0ac00,0x44059949194e0],[16431,42,20531,1192,34,688,18,14,10,6,2,36895,800],[]),
(0x30003ff007f7ffe00000,[0x14cc20c4d0a800,0x8cc534a418400,0x44059949194e0],[12339,20523,1200,34,30,20507,22,18,25,14,10,6,36911,8],[]),
(0x2603000fe7f7ffe00000,[0x14cc20c4d0ac00,0x5ab600a3208c0,0x44059949194e0],[16435,16431,1328,38,812,22,18,14,10,6,2,36899,932],[]),
(0x7fcffbffff000000000,[0x150119c4433400,0x10254006b51c40],[20515,30,26,22,18,14,10,6,2,41011,41007,41003,33],[0x6b16a4a0e629062080266001ff]),
(0x1c0099878c3cc618001e,[0x30a7219a308800,0x44059949194e0],[16435,20511,26,20503,18,10,20495,29,21,13,2,5,20487,688,24623,41,37,1316,24615,144,33,408,904,640],[0x6a16c4a8a4188203983cc01900]),
(0xc3c99d8630c06160300,[0x80a0ad0969c60,0x44059949194e0,0x4641350901ca0],[16399,10,16391,2,20519,20515,13,24623,5,640,21,28723,45,41,49,944,29,25,17,24619,24603,33,1184],[]),
(0x10a20a1864fb31981200,[0x4c56116d008e0,0x523381a45b0a0,0x34e322c29030a0,0x44059949194e0],[16435,16431,16391,2,20511,5,20507,24615,49,45,384,37,33,28715,13,24611,21,20503,41,20499,29,20491],[]),
(0x20a0c393f6718c0c4000,[0x80c1a08d094e0,0x110b01c4648540,0x1a560cc711020],[16435,16395,6,2,20515,20511,9,20507,49,28719,25,556,17,45,37,41,28715,13,21,28711,33,928],[]),
(0x2c020a1864fb31983200,[0x1856ac83098e0,0x44059949194e0],[16435,16391,2,20527,1328,20511,5,424,9,17,796,45,680,41,21,37,28711,33,25,28707,49,29,13,20499,20491],[]),
(0xc3c9fd9e30c06180000,[0xa921d020b460,0x250730c4509000,0x1251050669c60],[16399,10,6,2,20519,20515,13,20511,26,18,29,21,20503,49,1552,41,896,640,688],[]),
(0x42b0520b30c02760f0c,[0x204b3112c194e0],[16435,20527,20523,20519,1068,49,20511,41,21,17,796,37,1,416,560,25,45,9,29,20503,20491,33,5,1440,908,772],[0x81ac5a928398a41883d00010a,0x6b16a4a0e6290620803d201205,0x358b524e8098622903ac01241,0x358b52507304a41883ac01284,0x5a9a9620e6184450103d201430,0x358a5a4e8110612983ac01450,0x358a5a507208a61843ac014a0,0x3501114ec5986a4903ac01805,0x3502094ec5106b4983ac01830,0x4086d22cc90b14029c3ca018c0]),
(0x326849492cc021140d6,[0x44059949194e0,0x20e42a840185a0,0xd25320ea69000,0x2c61124a6391a0,0x24405a8e4331a0,0x28412018369900,0x18608d25521a0,0x80c1ad07698a0,0x14cc3a163101a0,0x826290e86b160,0x2c043b0c5485a0,0x10a9129636a180,0x306942d45209a0,0x30ea5a125089a0],[20531,20483,304,1152,1032,932,9,1,37,544,49,45,29,1424,17,25,33,812,13,41,5,1328,21,684,424,172,1200,556,1576,168,1572,548,288,32,1180,1432,24,1168,1040,1292,904],[0x9c0d5b049414c450c392000a9,0xad453a50c134c3010392000ac,0x948b03502624663a8392000cc,0xb1a42a169518433803920011c,0xa96c6a12511c8019839200123,0x80e92898d42c6a21839200129,0xb58932d045140718839200283,0x9d44414626812b618392002c1,0x94e6625485904068c39200449,0xb5664b00238d0a29039200458,0x90a24a1ab6014730c39200503,0xa4a3688ec019045a839200518,0xac03134882a98749839200641,0xa90d62c8600d2239439200854,0xb1052344019d6a324392008a2,0xb467514484b086580392008c4,0xb0ca19d222a0046ac39200a50,0xa86011cc962cad41039200a82,0x892a5a0ad20d8601c39201114,0xa180389a51912652c39201124,0x8da8608a74a80b31039201502,0x992813160690e51a839201602,0x9982424ea28d6d20039201610,0x890b52587300a41b439201822,0xa0470312b329a321439201824,0x8c4c43404598a951c39201a10]),
(0x13003c24147183e01c00,[0x46022ccc53440,0x8cb6b00408d00,0x204b3112c194e0,0x86822c2a03580,0x4440314b6a060],[16435,16427,1072,1192,548,14,17,1440,41,780,25,9,304,28703,6,300,24599],[]),
(0x3e1e050e383f0038000,[0xca121d6d11800,0x2312ce9230a0,0x444034ec2a460],[16415,16407,18,14,16395,6,2,21,24627,9,1328,29,49,780,33,41,25,1152,37,20527],[]),
(0x30d38518033f6060000,[0xca722c026b020,0x250730c4509000,0x102d030c228d40],[16407,18,16399,10,16391,2,13,20531,21,768,49,5,1456,45,1176,41,1324,25,28707,33,37],[]),
(0x6c061d18330f01e0000,[0x10254006b51c40,0x1060128eb69420,0x102202ce56a860],[16415,16407,18,16399,10,20531,21,1040,13,176,29,2,5,33,20527,20523,49,37,25],[0x3b58b524c8290620803d401c00]),
(0x980a807e90a01e78000,[0x46b008a8491a0,0x204b3112c194e0,0x46d1008542580],[16435,16431,16423,944,1060,684,17,49,1312,33,532,13,428,28699,10,25,41,29],[]),
(0x1a02a007e78b80e38000,[0x98303561220a0,0x142700da25b080,0x44059949194e0],[16435,16431,16407,18,14,16395,6,2,21,9,24615,25,780,37,36907,24611,49,41,268,24607],[]),
(0x3fce1c66cc3c0000000,[0x1caa089a0190c0,0x10254006b51c40,0x4691100629da0,0x19a419c0a088a0],[16415,26,16407,18,16399,10,29,24623,21,1048,160,33,2,45,13,36915,41,24619,49],[])]

set_option maxRecDepth 9999 in
private def da_14_0 : Ds := [
(0x1fc1fc3f8fe7f7ffe00000,[0x212b531a701880],[50,46,42,38,34,30,32823,22,18,14,10,6,2,53,25,32795],[0x7314831040e6b16a4a00000007f,0xe5a928399a520c4103000200081,0xe29062081aa4a0e662c00400083,0xe29062081a941ccc5a800600087,0xd29062081cc5a9283980060008f,0xd29062081cc5a9283980040009f,0xd5a928399cc29062080002000bf,0xe525073316520c4103400400181,0xe4a0e62b584188205a800800183,0xe20c4103588398ab52400a00187,0xe20c410358b5250731400c0018f,0xe4a0e62b58b5106208000e0019f,0xe4a0e662d4520c4103400600381,0xe41cc55a924188206b000a00383,0xe398a46b1631040a4a001000387,0xe398a46b16a4a0620800120038f,0xd62d4941cc520c4103800600781,0xe5a928398a4188206b000c00783,0xe52503104073148d62c01200787,0xd62d4941cc520c4103800400f81,0xe5a8831040941cc56b000e00f83,0xd614831040b5250733800201f81,0x77358b525062906208000003f80]),
(0x60000ffe007e3f3f7ff8000,[0x5ab100a721860],[12343,28719,1332,38,34,30,26,1456,18,14,10,6,2,28695,21,41,53,49,45],[0xc5b9aa4a0e62906208001401800,0xe6b168398aa20c4102401602041,0xe6b1673148a188204a001802043,0xe6b1631040a4a0e629001a02047,0xe6b1673148a4a06208001c0204f,0xe6b1673152820c4102801e020c1,0xe6b166291491882041c020020c3,0xe6b16941cc520c41028022021c1,0xe6b16a498a41882041c024021c3,0xe6b16a41cc520c41024026023c1,0xc7356a4a0e629062080028027c0]),
(0x700007df07c01f1f3effc00,[0x212b531a701880],[16439,28723,564,14,10,6,2,42,1576,22,26,30,34,1200,17,37,45,53,49,28719,1664],[0xe6b16a398a448c4102002a00421,0x96b16e41cc55106208002601420,0xd6396a4a0e62906208000e01c00,0xd7316a4a0e6290620800080201f,0xd72928398a460c4102c01802021,0xe6b14918820598a441c02c02023,0xe6b149188205a0e629002e02027,0xe6b128398a45a8620800300202f,0xe6b1493148838c4102c03202061,0xe6b16a290694082039803402063,0xe6b16a2906941cc208003602067,0xe6b14941cc520c4102c038020e1,0xe6b16a4a0a41882039803a020e3,0xb5392861cc520c4103401c021e1,0xc7356a4a0e62906208003c023e0]),
(0x78007800f83e1f1f3effc00,[0x212b531a701880],[20535,24627,1076,30,26,22,42,38,14,10,6,2,33,560,17,1572,1684,53,49,28719,45],[0xe6b107598a450c4102403e00221,0xe6b128594835082039804000223,0xe6b12859cc520c4102804200261,0xe6b168398a450c4102404400621,0xd5392858c4101cc523001c01201,0xb6b14970c41018a441c03801203,0xd5b94940c4101cc523003001601,0xd6396a4a0e62906208000c01e00,0xd728c52250758c4103001a02021,0xe6b107314835882052404602023,0xb634a41a0e67292208004602027,0xd72cc5220ea48c4103002e02061,0xe6b0a41ad494082039804802063,0xe6b1283acc520c4102804a020e1,0xd7316a4a0e62906208000a021e0]),
(0x7000f001f87e3f3f7ff8000,[0x212b531a701880],[16439,24627,1204,34,30,26,42,18,14,10,6,2,37,688,21,1576,45,53,49,32815,1688],[0xe6b16a398a920c4102004c00441,0xd4b94c41cc520c4102c02601401,0xd6396a4a0e62906208004e01c00,0xd72928398ac20c4102c01e02041,0xd72d073148c1882052403202043,0xd72d491040c2906839804602047,0xe6b14941cc520c4102c050020c1,0xe6b16a4a0e618820290052020c3,0xe6b12859cc520c41028054021c1,0xd7316a4a0e629062080056023c0]),
(0x780007c0fbc1e01f3effc00,[0x212b531a701880],[20535,24619,38,1572,46,30,26,22,14,10,6,2,564,49,41,33,17,53,1324,32803,1684,1664],[0xe6a0ec598a450c4102405800221,0xd71cca58820614834a004000223,0xe6a50c59cc520c4102805a00261,0xe6b168398a450c4102405c00821,0xe6b169414835082039805e00823,0xe6b16941cc520c4102806000861,0xe6b16a498a440c4101c06200a21,0xb6b1c941cc520c4102803000e01,0xa6a50c71cc55906208005401a20,0xe6b16a4a0e62906208006401e00,0xd72928398a460c4102c02002021,0xd7250731483608205a803402023,0xd71cc94082062d4520c04802027,0xd71cc52250b50c4103005202061,0xe6b16a4a0e62882020c06602063,0xe6a9283b0c520c4102c068020e1,0xb7358a4a0e62906208006a021e0]),
(0x7c0003c079e0f0f01e7bfc0,[0x29234380c12c20,0x28834244c0ac00,0x286c12dc140120],[24631,24627,46,1324,38,34,26,22,18,10,6,2,41,49,948,1568,53,28687,13,1664,29,1680],[0xe6a9283b04102cc520c06c00113,0xe6ad49430e62906208006e00133,0xb6a92c41c410388331406c00313,0xe6b168398a41a84102407000811,0xe6b168398a41a92208007200817,0xe6b16520d283984102807400831,0x96ad883994520c4103807000871,0xe6b167328a41a44102007600911,0xe6b1683a841024c520c07800913,0xe6b1683a8c520c4102407a00931,0xe6b16a398a41a44102007c00b11,0xc729a629062081283ac04a00f01,0xb6a9283b8c52306208006801910,0xc71cc52356a4a06208005201930,0xe6a92c41cc522c6208007e01b10,0xe6b16a4a0e62906208008001f00,0xd7316a4a0e6290620800100200f,0xd72502080a41b0e65a803602013,0xe6a928398a41b16208008202017,0xe6b1620814941cc520c08402033]),
(0x603dc03801e0f0f01e7bfc0,[0x82e00d0c4ad40,0x8090b90b1b140,0x52b5310313800,0x212b531a701880,0x56e0298812460],[20531,46,24591,10,6,2,38,34,26,22,18,13,28715,1696,428,41,53,32799,49],[0xe6a50c398a41ac4102808600311,0xc5b9aa4a0e6290620800800180f,0xe6a92c41cc522c6208008802310,0xd7316a4a0e62906208001202700]),
(0x47038001f87e3f3f7ff8000,[0x212b531a701880],[20535,20531,1460,42,38,30,26,1072,53,18,14,10,6,2,45,33,688,49,21,1700,1560],[0xe6b107598aa20c4102408a00241,0xd728e66148b188204a006000243,0xe6b1075a8c520c4102408c002c1,0xd4b9662a0ea20c4103008c00641,0xd538e62a50c20c4102c02201041,0xd5b8c5220ec1882052403801043,0xd538e62ad2820c41030054010c1,0xd6396a4a0e62906208008e011c0,0xd7292861cc520c4102c02202201,0xd72d07618a41882052403802203,0xd7296941cc520c4103005402601,0xd7310732d492906208008e02e00]),
(0x6381c038003e1f1f3effc00,[0x212b531a701880],[20531,46,24631,940,26,22,38,34,49,1332,14,10,6,2,29,41,53,17,28691,1696,1556],[0xe6a507330a458c4102809000121,0xe6a9283b0c55882020c09200123,0xe6a5073316520c4102809400161,0xa6a50c398a458c4103809400321,0xe6b1683a8c520c4102409600901,0xe6b169428a41882039809800903,0xe6b167328a448c4102009a00921,0xe6b16a41cc520c4102409c00b01,0xe6a9262910760c4102c09e01821,0xc72502080e6694835a804801823,0xd720e62916a48c4103007e01861,0xe6b16a4a0e6290620800a0018e0,0xd720ea4b0c520c4102c02402101,0xd71cc9430a4188205a803a02103,0xe6a92c41cc520c4102c0a202301,0xd7316a4a0e6290620800a402700]),
(0xfc01fc3f8fe0f0f1e00000,[0x18a32380912020,0x212b531a701880,0x21c049ccb230a0,0x10080b8e3288c0,0x194e21521400e0],[20507,22,18,24615,34,30,46,42,10,6,2,37,28687,25,1168,32819,796,13,53,1704,49],[0xc69483525c83984102c082000f1,0xe6b16a4a0e6290620800a6003f0,0xe6ad4c29062081283980a802403]),
(0x1f8187f0f800001f3effc00,[0x54d4808619440],[16427,38,28727,1060,30,26,22,46,2,6,10,14,33,28691,17,1708,49,41,53,1300],[0xe6a928398a460c4102c0aa00621,0xe6ad4941483608203980ac00623,0xc72507314836ad4208003a00627,0xe6ad4941cc520c410300ae00661,0xe6a9283b0c520c4102c0b0006e1,0xa4b16e6a0e629062080064007e0,0xe6b168398a450c410240b200821,0xe6b16a49cc520c410200b400a01,0xe6b16941cc520c410280b602801,0xb7358a4a0e6290620800b803800]),
(0x3fc3fc7f9feffff0000000,[0x467100c92a080],[28703,26,22,18,14,10,6,2,50,46,42,38,34,29,36919,53],[0xe6b16a4a0e629062080000000ff,0xe5a9283b4c520c410300ba00101,0xe52507334a41882062c02800103,0xe4a0e62b4831040c5a803c00107,0xe20c410358b525073140bc0010f,0xd4a0e62b98b5106208003c0011f,0xe5250762cc520c410340be00301,0xe4a0e65a8a4188206b005600303,0xe41cc56b0831040b52406a00307,0xe62d4941cc520c410340c000701,0xe41ccb524a4188206b008e00703,0xe52507314831040d62c0a400707,0xd62d4941cc520c410380be00f01,0xe5a928398a4188206b004e00f03,0xc6ad4941cc520c410380ba01f01,0x87358b524e6290620800c203f00]),
(0x307ff80000001f1f3effc00,[0x56c5008619440],[12335,42,28711,34,30,26,22,14,10,6,2,552,17,1712,37,32819,28691,53,49,45],[0xe6b128398a458c410280c400c21,0xe6b14918820598a441c0c600c23,0xe6b149188205a0e62900c800c27,0xe635493148838c4102c0c600c61,0xe6354941cc520c4102c0c800ce1,0xc7356a4a0e6290620800ca03000]),
(0x4c0300087de00ff01e7bfc0,[0x58a0350519040],[16439,16435,28719,432,10,6,2,26,22,18,948,29,13,1060,28711,53,49,944,45,41,1680,1664],[0xa4b90b6b062080e62900b400700,0xa4b968634e6290620800b400b00,0xa725ac42c62080e62900b400d00,0xa7258d5a0e6290620800b400e00,0xe6b16a4a0a419c410180cc01011,0x94396a6b0e6290620800c401300,0xe635285a8a419c410180cc02011,0x9721ac5a8e6290620800c402c00,0xa7356c42462080e629002a0300f,0xc73528398a41ac410280cc03011,0xe6b16a4a04101cc520c0ce03013,0xe6b16a4a0a419cc20800d003017,0xe6b14b424c520c4101c0ce03031,0xe6b14b424c2080a419c0d003071,0xa7358b4a0e62906208002a030f0]),
(0x4e03000f841e700f1e7bfc0,[0x212b531a701880],[16435,20535,24615,820,22,18,30,10,6,2,432,25,1324,13,1444,49,53,33,37,1180,1552,1536,28707,1680],[0xe6b16a4a0e6290620800d200a80,0xe6b16a4a0e6290620800d400c80,0xe6b16a4a0e6290620800d600e00,0xe6b16a498a41a04101c0d801011,0xe6b16a49cc5220620800da01013,0xe6b16a498a820c4101c0dc01031,0xe6b16a4a0e4198410140de01091,0xe6b16a4a0e520c410180e001281,0x83b96c6a926290620800aa01380,0xd7316a390662a0410240ce02011,0xa725ac5a0e6290620800c602c00,0xc6b8e8498a41a84102c0d803011,0xe6b16a49cc5220620800e203013,0xe6b16a498a820c4101c0e403031,0xb6b92a620e62906208005803070]),
(0x49c3000f841f800f1e7bfc0,[0x212b531a701880],[16435,20519,24631,1076,30,22,18,804,10,6,2,25,13,432,1324,41,53,37,33,1444,1692,1536,49,1168],[0xe6b16a49cc5220620800e600a10,0xe6b16a49cc5220620800e800c10,0xc4b96a6a0e6290620800d600e00,0xe6b16a4a0e520c410180ea01081,0xe6b16a4a0e2080c520c0ec01083,0xe6b16a4a0e4198410140ee01091,0xe6b16a49cc520c410200f001181,0xe6b16a498a41a04101c0f201211,0xe6b16a49cc5220620800f401213,0xe6b16a498a820c4101c0f601231,0xa4b96c6a0e62906208009e01270,0xd7316a39902080a41a40d002081,0xa725ac5a0e6290620800c802c00,0xc6b8c74a14520c4102c0ea03081,0xb6b92a620e62906208009603180]),
(0x483f00087de100f01e7bfc0,[0x212b531a701880],[16435,16423,28727,1076,1444,1324,944,26,22,18,49,33,10,6,2,29,13,53,41,28687,1552,37,1696,1152],[0xc4b9676a062080c52280d200a01,0xe6b16a4a062080c521c0f800c01,0x95a98d720e6290620800b400e00,0xc3b50972cc5228620800d201110,0x942d4e6b062080e62900300120f,0xc4b8c76a04102ca41a80e001211,0xe6b16a4a04101cc520c0fa01213,0xe6b16a4a0a419cc20800fc01217,0xe5250d62cc520c4101c0fa01231,0xe6b16a4a0e6290620800fe01233,0xa725a83996520c410300fc01271,0x9735885a8e629062080030012f0,0xe5250d62cc521c620800f802110,0x96b94b43062080e62900b602500,0x95a18d728e6290620800b602c00,0x96b90b53062080e62900b403100]),
(0x4f0300063e70070771c1df8,[0x1d8a3380912020,0x258b4386729880,0x258b720a619c80,0x1dca618490a000,0x212b531a701880],[16435,24631,24615,34,928,26,18,14,688,1324,29,6,2,37,1460,9,53,21,28683,1448,1676,1664],[0xe6b16a398a448c480801000101b,0xe6b16a29128188e60801020104b,0xe6b14b4a0a43040311c10201119,0xe6b16a4a0e6188a101010401149,0xd7316a3a483104062a00f6011c1,0xd7314b20ce9315020800f601348,0xb539ac4a0e629062080106013c0]),
(0x4c1f00063e70c0c071c1df8,[0x258b43862204a0,0x25cb620a220460,0x31274184408c00],[16435,20519,34,24587,6,2,26,28703,37,18,14,9,688,21,1324,28719,53,41,1332,1688,29],[0xb539ac4a0e62906208010801307,0xe6b16a398a41892102010a01309]),
(0xe03800b811e0f0fe07bfc0,[0x212b531a701880],[16439,16435,24623,1072,928,1332,22,18,820,53,45,10,6,2,25,37,29,28687,13,1448,49,1444,41,1680,28711],[0xe6b16a4a0e41984101410c00211,0x83b92a5b1a6290620800b200380,0xe6b16a4a0e520c4101810e00501,0xc725a851d66290620800f800a80,0x871dac5a926290620800b200e00,0xc735283a966290620800d401180,0xc6b96a3a126290620800d402c00,0xc73528398a41a84102c0de03011,0xe6b16a4a0e52186208011003013,0xe6b16a4a0e620c4101411203031,0x97354c5a0e62906208006203070]),
(0x5302c021c00ec7c771c1df8,[0x212b531a701880],[20535,20531,24623,688,18,14,34,26,2,6,308,1304,53,21,49,9,940,41,1664,1548,1440,45,37,29,28711],[0xe6b16a4a0e6188a101011400149,0xe6b16a4a0e62906208011600540,0x9638aa31d6d20d020800ee00548,0xe6b16a4a0e629062080118005c0,0x96390a3996d290620800f000740,0xe6354b399281040520c11600940,0x9731455b4c7104041a00ee00941,0x9731485b4e61040520c0f0009c0,0xe6354b399281040520c11800b40,0xc5b94d399281040520c09800cc0,0xe6b16a4a0e62906208011a00d40,0xc72daa4a0e62906208009800f00,0xc6b909080e6189652280e201009,0xe6b16a398a41892808011c0100b,0xe6b16a398a448c4102011e01019,0xd638cb08149188e522011001049,0x9638ea20d6d315020800fa01448,0x94398d3996a1040520c0ac014c0,0xc73528398202914312c0e202009,0xe6354b290e60810918811e0200b,0xe6354b290e64040312411c02019,0xd73166524202910311c11002109,0x9731475b483104062a00fa02901,0x9721ac5a8e6290620800ac02b00,0xb7358a4a0e62906208004003007,0xc6b909080e6189652280da03009,0xc73548290620816939811e0300b,0xc6b90a188a449cc102c11e03019,0xb6b94c399281040520c04003038]),
(0x501ec021c180c7c771c1df8,[0x212b531a701880],[20531,20523,24631,948,26,34,18,14,6,2,1192,9,1440,53,688,45,49,37,1280,41,1688,21,1548,28683,29],[0xe6b16a4a0e6188a101012000149,0xe6b16a4a0c51040419c12200501,0xe6b16a4a0c51040720c12400503,0xe6b16a4a0a4188e101812600509,0xe6b16a41cc5104041a412800701,0xe6b16a4a0c51040419c12a00901,0xe6b16a4a0c51040720c12c00903,0xe6b16a4a0e61040419412e00941,0xe6b16a41cc5104041a413000b01,0xc3a5ae42883104062ac0ec00d01,0xb531ae4a0e62906208009800f00,0xe5a9ac3152820ce208012201048,0xe5a9ac29128080c311c12601049,0xe5a9ac315283906208012401058,0xe5a9ac3150720d22080128010c8,0x9431ae5a8e62906208004801407,0xc4b90d080a4189673280f401409,0xe6b16a398a4189280801320140b,0xe5a9ac290e64040312413201419,0x96b90c3996a1040520c04801438,0xe5a9ac3152820ce208012a02048,0xe5a9ac315283906208012c02058,0xe5a9ac3150720d22080130020c8,0xe5a9ac3992820ca208012e02148,0x7735865a9281040520c03a028c0,0x9731475b4c8290620800fc02940,0x7619cd4a16a2906208003a02b00,0xc6b8e920d0a315620800ec03048,0xb6b94c399281040520c098030c0])]

set_option maxRecDepth 9999 in
private def da_14_1 : Ds := [
(0x50c2c00787800f0f1e7bfc0,[0x2189234a1380c0],[20535,20531,24623,944,26,34,18,10,6,2,28687,29,680,53,49,1296,21,13,1560,1440,41,1196,45,37,948,1688,24619,1664,1536],[0xe6b16a4a0833984101413400111,0xe6b16a4a0e62904100c13600151,0xe6b16a4a0833984101413800511,0xc5b90d4a8a43986208009a00530,0xe6354b398834a04101413800911,0xc72da8398a44a86208009a00b10,0xe6b16a398a44a06208013a00c10,0x9638ea20cc55b4410200ec00c11,0xe6b16a4a0e62906208013c00c30,0xe6354b4a0a43986208013a00d00,0x9731475b4c520c410200ec00d01,0xe6b16a4a0a43986208013e00d10,0xe6354b290e64a06208013c00f00,0xc6b8e920d0a3144102c0e401041,0xd731683992a1882029011e01043,0xd638ab20cc85244101c11201051,0xe6b16a41cc520c41024140010c1,0xc4b8ed20cc54284102c0fa01411,0x94398d290e65a8620800ae01430,0xc735273150a20c4102c0e402041,0xd6390b1892a3982029011e02043,0xe6354b20cc541c41024140020c1,0xd73165524c820c4101c11202141,0xc725a7428c520c4102c0fa02901,0x9721ac5a8e6290620800ae02b00,0xc735273150a20c4102c0dc03041,0xc735492910b0806239811c03043,0xb7358a4a0e62906208005a030c0,0xc7354920d073144102c140030c1]),
(0x41e3800f003e1f1f3e39c00,[0x118b1b80611420,0x38ad32d0450d20,0x11cb60c4609400,0x308d19c4609400,0x306821dc0284c0,0x3166038a220460,0x15a64b140404e0],[20531,24631,24623,1072,30,38,22,2,6,14,532,25,780,17,1444,53,41,1324,49,45,9,1564,28683,33,1664,1692,1536],[0xe6b16a4948838c4101814200221,0xe6b16a48c48398a101014400229,0xe6b16a498a41a0e208014600268,0xe6b16a4a0e628c41010148002a1,0xe6b168398aa4906208014a00838,0x76b14b70c452212101810200a09,0xe6b16a49068398a208014c00a28,0x96a9c62906b620e208007a00e20,0xd7316730c495040522013201039,0xc5b9aa4a0e62906208014e01078,0xe6b16522923120e60801500108b,0xe6b16312928398a1010152010a9,0xe6b1662a9241a0e2080154010e8,0xe6b16941cc520c4a08015601183,0xe6b1673148a48c41020158011a1,0xa7352c5a0e629062080066011e0,0xc725a850c410148732c0fe02a01,0xc6b964198a83a92208006c03007]),
(0x49c26023841f800f1e7bfc0,[0x212b531a701880,0x30ee22541300a0],[20531,20519,24631,1332,1444,30,1068,22,18,10,6,2,33,25,53,432,13,49,1168,1436,45,37,1576,28699,1536],[0xe6b16a4a0e41984101415a00091,0xe6b16a4a0e620c4101415c000b1,0xc538a7699041a44102c13800291,0x56b16a49d041984103815c00491,0xe6b16a4a0e41984101415e00891,0xe6b16a49cc52206208016000990,0xe6b16a49cc52206208016200a10,0xc53907690662ac4102412400a11,0xe6b16a49cc82906208016400a30,0xe6b16a4a0e62906208016600a80,0xd5b8c96214520c4101c11a00a81,0xd5b949620c521c6208013e00a90,0xe6b16a4a0e62906208016800b80,0xc4b8e8690662a84102c0f601211,0xb729a849481030e618813201213,0xd7316a398a920c4102015401231,0x83b58b729262906208007e01270,0xe6b16a49cc520c4102016a01401,0xc4b54b71062080c541c14a01403,0xc3b509710662a84102c14601411,0xe6b16a49cc520c4102016c02401,0xa5b92d620e20808331413002403,0xe6b16a4a0e520c4101816e02481,0xa6b96c4a0e6290620800a202580,0xc725a63a142080a41ac0fc02881,0x871dac5a926290620800b002980,0xb6b92a620e62906208009c03400,0xc6b90a49cc520c4102c0f003401]),
(0x1c028c26001e0ff01e7bfc0,[0x212b531a701880],[16439,20531,20527,1328,1064,948,26,45,53,18,692,49,10,6,21,2,29,9,28687,33,41,37,1060,28711,1560,1424],[0xe6b16a4a0e620c4101417000241,0xe6ad89520833984101417000411,0x9439ac5a8e62906208017200700,0xc725a852ca4398620800e800b00,0xc7352a42ce6290620800e801500,0xd6386942ce53104102813602051,0xc725a6394834284102c0ee02811,0xb731a9520a43986208009a02830,0xc735273150a20c4102c0ee03041,0xb7358a4a0e62906208009a030c0]),
(0x1862982c000e071f3effc00,[0x394d4b0c440ce0,0x392d52d0430ca0,0x212b531a701880,0x394d4ad0430ca0,0x392d530c440ce0],[20535,20531,20527,1328,552,14,30,22,6,2,45,37,1072,17,33,1164,53,25,41,49,28683,9,548,1564,1428,28699,1664],[0xe6b16a4a0e629061008174000a9,0xe6b16a4a0e3118a101017600289,0xe6b16a4a0e628c41010178002a1,0xe6b16a49cc520c4102017a00381,0xe6ad8950c48398a101017600429,0xb6b90a4948730c4103017a00461,0x46b16a49d0530c41038178004a1,0xa4b9ac5a0e62906208017c00618,0x9615c74106652da208015c00628,0x9638a8399441ada208015c00688,0xa7316540c49690c101c12000829,0xc729a9590662a0e208013000a18,0xc725a63906a4156208015e00a28,0xa725ab618a83906208009200a60,0xa72d882a5a3110c101c12001089,0xc7354b498a41a0e208013001418,0xc73527329041956208015e01488,0xa7352c5a0e62906208009201580,0xc6b8862a14748c4102c148020a1,0xc69dc8484065148312c10202821,0xa6a5cb610662a0e208007a02860,0xc6b8e9419410148312c10203081,0xa6b92c598a41a0e208007a03180]),
(0x14c28c26001f0fc01e7bfc0,[0x212b531a701880],[20535,20531,20527,1328,1064,26,948,18,10,6,2,21,33,29,45,28687,53,49,41,13,1560,1040,684,1700,1424,1688,1072,1708,28711],[0xe6b16a4a0e62904100c17e00051,0xd731673110a2a42018817800053,0xe6b16a4a0e620c4101418000071,0xe5a1aa4b08339841014180000d1,0xe6b16a4a0e62904100c18200251,0xe6350952ce62904100c18200451,0xc495c7334835204102c15c00511,0x9429cc5b4a43986208009400530,0xe6b16a4a0c520c4101c18400601,0xd4316a4b8e62902018817a00603,0xb415c65348349c4103018000611,0xb735065152720c4103018000641,0xc729a53a08332c4102412e00911,0xc725a852ca43986208016000930,0xc2a5a63b8835204102c15c00a11,0x9521ab638a43986208009400a30,0xc735273154820c4102c15c01441,0x97350c5a8e629062080094014c0,0xe6b16a4a0e62906208018601500,0xc7354b3a0c520c4102412c01501,0xc6b8a63a54820c4102c15c02241,0x96b94b620e629062080094022c0,0xe6350952ce62906208018602a00,0xc6b9075a8c520c4102412c02a01,0xc6a1c53a8cb20c4102412e03041,0xc6adc8524e629062080160030c0]),
(0x1c033011c07007f80e39df8,[0x29a85b80711820,0x354c5b80711820,0x354c58c4709800,0x29a872c4609c00],[16439,20531,24623,1200,308,6,2,26,29,948,18,14,9,1304,41,936,49,45,28695,21,37,1192,53],[0xd638a85a486080e312811402049,0xd638c85a4aa1040419c13802841,0xd639485a4e61040520c118028c0,0xa7358b424e61040520c07603007]),
(0x18636003c0c1e0070e39df8,[0x354c5b80811c20,0x298b4b80410c20,0x314d4b80410c20,0x29a95b80811c20,0x314d4944408c00,0x10c92a98819dc0,0x20cb2a9a3710e0],[20535,20531,20523,1064,30,22,14,552,6,2,33,53,49,1436,41,9,17,1164,45,37,28683,1076,560,28699],[0xc734831292831ca102c174000a9,0xe6b16a4a0e3118a101018800489]),
(0x1703c002380eb8380fc1df8,[0x212b531a701880,0x354e1b16028480,0xdc82916c3b540],[20535,20531,24623,816,1304,18,14,6,2,1192,45,33,944,29,1052,37,41,25,53,1440,28695,49,21,9,28683,1708,808,1700,928,1460,1204,1676,1548,1664,1536],[0xe6b16a4a0e6188a101018a00109,0xc734c552487081681881760010b,0xd731075a8a4188c102418800189,0x9638ab31da8104041a815e001c1,0xb734c5524870818312017600249,0xe6b1285a8c70808311418a00409,0xc73549314e440c4102c17600419,0xd7316a41c850812311818800449,0x9638c72ad0d20d4208015e004c8,0xe6b16a4a0e6188a101018c00509,0x7339ac5a9282906208018e005c0,0xd6388a29d680812311818800609,0xe6b16a4a0e620ca208019000648,0x9638cd51d681040520c16e00740,0xb73549314e41890103017600889,0xd638a72290b188c102418800909,0xe6b1285a8c71040419419000981,0x9731ab41ca6104041a815e00b01,0x9639473350b2906208016e00d80,0x9731076acc520d4208015e00e08,0x77192c429ab2906208018e00f00,0xc734c541c890816312814401049,0xc73507315241894102c14401089,0xe6b16a4a0e629062080192010c0,0xc734c541d69104041a814c010c1,0xc735073152b20d4208014c010c8,0xc6b88549cc80816312814402209,0xc6b927215061894102c14402809,0xe634ea321692906208019202a00,0xc6b96549cc8104041a814c02a01,0xc6b9275950620d4208014c02a08,0x77354662d091040520c07c03007,0xc73528398a41896102810403009,0xc6b88549cc80816a1881520300b,0xc735073152450c4102c15203019,0x77358b519282906208007c03038]),
(0x3c03c000781ef0f01e7bfc0,[0x11ab628e1300a0,0x310e0346511020],[20535,50,28675,42,28719,34,1192,53,26,22,18,10,6,2,944,13,29,45,37,1440,432,1680,1664],[0xe4a0e66b0a41ac4102819400111,0xe5248362c410350731417c00113,0xe4a1ac39841028a41ac19400411,0xe5258b20d073144103417c00431,0xe3992c428a41b44102c18e00511,0xb41dae52462080c52300b000701,0xb41d496b8c5230620800b000d10,0xa4a1cd62ce62906208019600f00,0x9639075b4c52286208016801110,0xc734e65204102ca41a411801111,0xc734a452ce64a06208013c01130,0x96396d41c62080c522816801401,0xc7354b29062080e64a013c01403,0xc73548398a41a44102c11801411,0xe6b16a4a0e62906208019801500,0x96396d3a062080c522816601501,0x9638e85b4c52286208016601510,0xa7352862c62080e62900800300f,0xe5a928398a41b44103010603011,0xe62c83314410350752414e03013,0xc4a0e65a841039a520c10803017,0xe62cc520d075244103414e03031,0xe6b16a4a0e62906208019a03033,0xc4a16a399a520c4103810803071,0xa7358b4a0e629062080080030f0]),
(0x601cf0260670070771c1df8,[0xec32d4912020,0x25ab4386729880,0x25ab7206629c80,0x38c53ada240520,0x38cc3ac490a000,0x19c33ada240520,0xce432da148100,0x356e424a721860,0x21ab480a721860],[20527,24631,1332,1196,34,26,18,14,6,2,300,29,37,928,9,49,1576,1176,45,1408,53,21,1548],[0xe6b16a4a0e6188a101019c00149,0xe6b16a4a0c51040419c19e001c1,0x8535c93996c1040520c07600847,0x96356a3a062080c523815000909,0xe6b16a4a0a4188e60801a00090b,0xe6b16a4a0e6104041941a200941,0xb2b5c9330e81040a20c14c00943,0xe6b16a4a0e6188a10101a400949,0xe6b16a39928290620801a600b40,0x85a989315ae20ce208012400b48,0xe6b16a4a0e6290620801a800bc0,0xc435c9080e62914312c10a01809,0xe6b16a398a4189280801aa0180b,0xe6b16a398a448c410201ac01819,0x87358b524e62906208008201838,0xb7354c4a0e6290620801ae024c0]),
(0x40cfc000781ef0f01e7b300,[0x16c504c92a080,0x112c4144b0a800,0x388d2a0e158140,0x38070ad89220a0,0x3543589c741920,0x154e23161380c0,0x50e0312519040,0x20ad224c158140,0x390c4906b0a800,0x250e0342b1a840,0x282d02c4549100,0x2d4e234a93a0c0,0x3083289c609c00,0x3027019c220ca0,0x3507499c358940,0x380d0a86549100,0x465111c962000,0x14e1301cb62880,0x246b129c168100,0x2ce9321c569140],[24631,24627,24623,42,34,1192,26,18,2,10,144,640,5,21,53,1440,45,37,49,944,160,1672,29,680,1688,13,1544,1560,948],[0x8634624a8205b8a439815800113,0xe6b0a45a928188203981b000141,0xe6b0625a928080e62901b200145,0x86b0a452d2e1882031c1b00014d,0xe6b16a29020399281881b000414,0x86352a188a4398205b815800431,0xe6b16a188e6291280801b200454,0x86b14b2902031d2e1881b0004d4,0xe6b16a4a062398202901b400511,0x86b16e39820188a44a815800701,0x86b0e65b8a44a82018815800d10,0x27342062cc520d4941c0840100f,0xd730e6290624ad480801aa01017,0xd638a4080e65a8624a019a01033,0xe6b0620816a4a0e62901b601055,0xd730a439948080624ac1aa01071,0xe6b16a4a0e6290620801b8010cc,0x27358b0814941cc520c084010f0,0xe634a4080e65a8624a01b8020cc,0x26b88341cc50814962c0840230c,0xe635282916a188e60801b602544,0xd6392b08062399482901aa02704,0x26b90720d4962cc508008402cc0,0xd638204ad48290623981aa02d40,0xd7316a4a0e62906208019a02f00,0xc735285a862080e629006e0300c,0xc734e62912b1890a08010003044,0xc734622914b081283981560304c,0xc7356a4a0e62906208006e030c0,0xc734a4189283994b080156030c4]),
(0x3801660c380e7860c039df8,[0x1dc04352311020,0x29ab1b8a831c80,0xdcb6a8a7220c0,0x28cd4b0e102080],[16439,20515,30,24627,1308,1192,820,22,33,14,49,17,6,2,25,28683,9,45,24595,41,1196,1556],[0xb4b4c870c4101d8522815002189,0xe6b16a4a0e6290620801ba02198]),
(0x300dcc186018c0c01e7bfc0,[0x5aa181c24b100,0x216d524c128080,0x11cb6a8e92a0c0,0x2163525c509000,0x258a1a04e0b400,0x29074ac81700a0,0x392c4342519040],[20535,20523,1588,1192,34,26,18,672,37,10,2,21,176,49,53,41,5,1408,29,45,28703,1204,13,936,1696],[]),
(0x2861660c3c0e6060c039df8,[0x250c3b80410c20,0x1dc0425a311020,0x1d0d4a84400c20,0x11a950dc539900,0x390b3a54220460,0xda95100639500,0x11ab70d4831ca0,0x212d381c410c20],[20535,20519,1332,1572,1064,30,22,14,6,2,540,17,33,25,49,37,28683,45,1164,9,1036,53,41,1076,1684],[0xe6b16a4a0e6290610081bc000a9,0xa4b9ac5a0e6290620801be00a18]),
(0x1c030e16018007f80e39df8,[0x29a95b86128880,0x35475b8a118880,0x102b600ad30920],[16439,20527,20523,1588,1200,308,6,2,53,26,45,18,14,21,680,28703,41,29,9,49],[]),
(0x186301dc03006078f039df8,[0x25685380408c40,0x35485b80611420,0x2d2d5384408c00,0x80a6a5670a1c0,0x25aa3b80c12020,0x212b531a701880,0x39a95a84609400,0x1dca6a42c02040],[20535,20527,20523,1588,1200,30,2,6,296,22,14,9,41,49,37,820,17,1164,28707,1684,53,45,556,1408],[]),
(0x1e03461300c00707f039df8,[0x354c5b80410c20,0x10ca2ad2e43460,0x2dc0534e309040,0x354c5944408c00,0x39465b50220460],[20535,20527,20523,1192,1572,22,14,6,2,556,17,45,37,41,932,1052,53,29,25,308,33,564,9,28699,1676,1420],[0xd7310728c465a8810241bc00129,0x97310728c4b311410341bc00229,0xe6b16a4a0e6290610081c000429,0xb730e62a083125a102819c00c09,0xe6b16a4a0e6290610081c202029,0xb730e62a083125a10281a402809,0xe6b16a4a0e6290620801c402818]),
(0x17030e16040107380e39df8,[0x354c5b80511020,0x29a65b86128880,0x212b531a701880],[16427,20535,1588,680,18,14,26,24607,45,33,6,2,21,28683,29,1048,20527,49,28711,296],[]),
(0x1f02f020387038380e39df8,[0x292c4380711820,0x2ced338692a080,0x246e42961380c0,0x1c0e32d4448d00,0x2d87698a120060,0x21c34a962384c0,0x214d4ac4709800,0x196c3a8a922060,0xca8200ed5b0c0,0x24625a90709800,0x2ced300a922060,0x19c03ad4549100,0x4608d2d53100,0x1c0552cc922060,0x292c40c4709800,0x310e0354309040,0x34ce1b161200a0],[24631,24627,24623,34,1196,26,2,6,18,14,688,37,936,1304,29,1440,53,9,308,49,21,1708,45,24619,41,1664,1548],[0xe6b16a4a0e6188a10101c600149,0x97314d41c83598a20801ba004d8,0xe6b16a4a0c520ce20801c8005c8,0x83b16a315cd104041a415400741,0xb539ac4a0e6290620801ca007c0,0x861d4b734c520d22080154009c8,0x9639aa20d071040b3141ba00b03,0xe6354b315281040419c1c800b41,0xb7298d399281040520c1ca00bc0,0xa73588399692906208007c01078,0xe6b16a41cc5490620801cc01418,0xe6b16a398a448c410201ce01419,0xe6b16a4a0e6290620801d001438,0x8735495b0e61040520c07c02107,0xe6354b315071040920c1cc02803,0xe6354b399281040520c1d002807,0xe6354b290e6081091881ce0280b,0x87358b524e6290620801d203007,0xe6b16a398a4189210201d403009,0xe6b16a398a4189280801d60300b,0xe6354b290e6404031241d603019,0x86b96c399491040520c1d203038]),
(0x31c31c1c07000f0f1e7bfc0,[0x1ab6286811c20,0x14d5b06409440,0x10cc2812b428e0,0x467111ab62800,0x1d2a400cd2b080,0x46411d6d53000,0x2ce32284609400],[24631,50,24623,42,34,30,1200,22,18,10,6,2,37,45,808,53,25,13,432,1692,1424,424,1664,1408],[0xe52507315a41b04102c1d800091,0xe5a928399a5230620801da00093,0xe52507315ac20c4102c1dc000b1,0xe5a928399ac290620801de000b3,0xe41d49610662b44102c1dc00191,0xe4a16a61487334620801de00193,0xb52507698ac20c410381d8001b1,0xb3998e4a1a520c410281a800481,0xe525ac41d62080c520c1e000483,0xd399cc4a16520d420801a800487,0xd41d8e20d462ac410241ba00491,0xc41dcd525662906208007e004f0,0xe4a16a10407330a41b410800c11,0xd62cc5104041b94941c14e00c13,0xe5a8e61040c4a0a41b41ca00c31,0x6291cd4a0ec5a8620800a600c70,0xb638e629069434410281a801011,0xe6b149104083acc520c1e001013,0xd730e62906942d420801a801017,0xd63907315641a8410241ba01091,0xc735073148a4ac6208007e01390,0xe6b16a314883a4620801e201410,0xb6390929067334410281a601411,0xb6b92a104041b10731414a01413,0xc6b94b3148941c620801e201430,0xe5a9ac41d26290620801e201480,0xb4258e399a520c410281a601481,0xb4a9ae20d820810731414a01483,0xb6b92c399452206208016401490,0xd6396a315241a04101c1c401491,0xb6b92c3994829062080162014b0,0xc52dae4a0e6290620801e201580,0xb4b1ae414873286208016201590,0xe5a92839982080a41b410803081,0xd3158b20dc20814941c14e03083,0xe3996a62502080a41b41ca03181,0x6734a462d4941c620800a603380]),
(0x606181f303018078f039df8,[0x80b6b8e90a900,0x35285380609440,0x296d7244408c00,0x1cb68509128e0,0x212b531a701880,0x3569428e013820],[20535,20523,38,24623,820,22,30,14,6,2,41,292,9,1580,1684,53,45,556,1420,33,1292,28707,25,1564],[0x27358102d4941cc520c0a801980,0xb7312520c48504073341aa02621,0x47346c598aa4a0e208008402660])]

set_option maxRecDepth 9999 in
private def da_14_2 : Ds := [
(0x5300ce383870c0c00e39df8,[0x25aa4380511020,0x350b4b86128880,0x256e6a0a120060,0xd2b419a1200a0,0x11c028d074ada0],[20535,20519,34,24619,1460,26,18,14,6,2,21,24599,37,1192,9,28683,29,49,1580,944,1164,53,41,1304,1316],[0xb7312829062399a10281ac02309]),
(0x1c0071d7c1f007380001df8,[0x19c33b522200a0,0x44e021ab3a8c0,0x212b531a701880,0x1aa7204659c20],[16439,16415,26,24615,1460,1580,29,1048,18,14,9,28695,6,41,308,33,2,21,1328,45,1588,1576],[0xe6b16a4a0a4188e10181e4020c9]),
(0x160303d80400f0701e7bfc0,[0x2dc76a8c2204a0,0x116332009285a0,0x29a75b8a230c80],[16439,16431,16427,1588,1072,820,22,18,41,33,13,424,10,45,6,53,25,2,49,29,28711,808],[]),
(0x3c01c1c63870c0c071c1df8,[0x25aa7204509000,0x1264354410c20,0x21c34b56228480,0x5cd500e8124c0,0x29a83a4c113800,0x29ae008e932020,0x44e029a93a0c0],[20535,20519,34,24619,692,18,14,26,6,2,37,288,9,308,53,21,28723,1152,1664,49,1676,28703,1560,29],[0xb539ac4a0e6290620801e600f00,0xd730e62916a189210201e402049,0xe6b16a3152820ce20801e803048,0x87358b39949290620801ea030c0]),
(0x38619e0f030180070e39df8,[0x2d4c4b80410c20,0x148d1b8ea424c0,0x10ab30dc851d20,0x196e1954849c80,0x14c971d481b480,0x212b531a701880,0x38ab311271a140,0x188d195c93a900,0x392c5356611420,0xdc02156851920],[20523,38,24631,24623,820,22,30,14,6,2,25,41,28683,804,53,17,33,9,556,1300,1420,1564,45,28707,1684,1456],[0xe6b16520c4a4a0e10181ec00629,0x95b14520c47335c10201aa00e09,0xc5b9aa4a0e6290620801ee00e18]),
(0x580063df83e00f00007bfc0,[0x1d026b80609460,0x1dc96a082304a0,0x212b531a701880],[16439,16419,30,24591,10,6,2,18,22,28699,13,25,32819,53,1456,1180,37,1316,41,820],[0xd73128398a41ac410281e802191]),
(0x1c3dfc3f800000001e7bfc0,[0x25c4520c3288e0,0x212b531a701880],[16427,38,34,24591,10,6,2,46,32819,41,26,22,18,13,29,28703,1588,1708,53],[0xe6a928398a41b04102c1ea00711]),
(0x71c71c1f87e3f3871c0000,[0x1dc34184b0a800,0x5c910105390c0,0x206e31c4a0a400,0x92e0050438cc0,0x218e31d4048560,0x190c3816250520,0x19cc41d6248540,0x2913104394c0,0x1d824a0cb0a800,0x4c098a821c60,0x206b01d42484c0,0x29c05a50d3b0c0,0x4908d05390c0,0x9253048819c00,0x11c628c4d0b000,0xca62244d0b000],[24611,30,26,24587,6,2,14,18,38,42,50,33,28719,9,45,21,53,640,280,1700,1024,688,1432,1676],[0xd398a41ad4e4a1820801ca0004f,0xe6b16a4a0e6290620801f0001c7,0xe5250768820315841ac1f200209,0xd5250770820618ab20c1f20021b,0xe524c56106b41da20801f200248,0xe4a0e66948c189610281f400249,0xd39928608202906b5381ca003c1,0xd525862ac8341dc20801f2006c8,0xc734a41a0e61040a4ac1d201039,0xa634410250e2906732c1d001041,0xe6b0a41a50b399420801f601048,0xa63441020ee20d262ac1cc01049,0xb634a41a50e51cc20801f601058,0xd62841039282906b3981d0010c3,0xe6b0e6508202906942c1f601201,0xe6b10758820315441a41f801209,0xa63483498ab104083b81cc01241,0xe6b0c55106941d620801f801248,0xe6b0e65948a189210201fa01249,0xe6b107598aa490620801fc01258,0xb6354730820290694381f601601,0xe6b1241882041d662a81fc01609,0xc734410292b290683981d201e40,0x37358b508204a0e62901fe03038,0xe5a928694833998208020003208,0xe5a9286948361cc208020203218,0xe5a987308204a1a520c20203608,0x373528398a462d420801fe03e00]),
(0x380087c3c30f8078f039c00,[0x11ae1a40611420,0x1c70b56440c40,0x250730c4509000,0x9ab704e301100],[16439,20519,1588,292,6,2,30,28707,9,22,25,512,14,17,28699,37,820],[]),
(0x3c014cc07818f0c01e7b300,[0x140b09d0e53480,0x21a90384419420,0x1527411c150160,0x4a920d4d03900,0x182b01d042b540],[20535,20523,1192,692,18,26,10,2,20487,21,5,28703,640,41,53,28687,29,33,1440,45,1032,180,37],[]),
(0x306119d03c01e01f3ec6000,[0x28c428c4b09c00,0x15cb6a900304e0,0x29ab338e128100,0x19a12a9c712000],[16427,20535,1588,296,6,2,30,1072,9,22,25,14,768,45,17,49,24595,33,1064,53],[]),
(0x1fcfc1f87e00f0f1e00000,[0xc050b88b33040,0x18a32380912020,0x250730c4509000],[20507,22,18,20495,10,6,2,46,42,28723,13,34,30,32807,37,49,53,25],[]),
(0x70000fc63e70c7c771c0000,[0x146b6b90220520,0x11ae28c490a000,0x148d1b80912020,0x116332009285a0],[16439,20503,18,14,20491,6,2,34,26,21,1204,28715,948,9,28719,29,37],[]),
(0x63000fe03e70c7c771c0000,[0x146b6b90120920,0x1cd10467228a0,0x10a168dc812400,0x14cd1904b0a000,0x348a1b80911420,0x430b9a629c80],[20535,20503,18,14,20491,6,2,34,26,21,9,28711,684,896,268,53,29,1332,37],[]),
(0x1e00e3ef801e7000007bfc0,[0x82e00d2d42ce0,0x250730c4509000,0x4eb435221b800,0x92d1850e3ac00,0xc2e025a811d60],[16419,30,20535,24615,820,22,18,33,10,6,2,25,24591,13,796,41,412],[0xa4b9ac5a0e62906208020400780]),
(0x1f00f1f9c00e000071c1df8,[0x192b4380a11c20,0x25aa720a220460,0xd0c4b541200a0,0x1c0a0992272d00],[16423,34,24631,24619,308,6,2,26,18,14,9,21,28695,37,288,29,53,1580,41,28719,1164,45,1304,1664],[0xe6b16a29128188e101820600349,0xe6b16a3152820ce208020800748,0x94358e5a8e6290620801e6007c0]),
(0x1cc1c3df818000001e7bfc0,[0x80e08d2b43540,0x90b4b54103860,0x29234380511020,0x212b531a701880],[16423,34,20523,24631,948,26,37,1448,1580,416,10,13,18,6,21,2,29,28695,41,1688],[0xd73168314833a84102420800711,0xb539ac4a0e62906208020a00730]),
(0x387ff8000000001f3effc00,[0x88b1854e4b000,0x250730c4509000,0x254572d0030ce0],[12335,42,38,24595,14,10,6,2,32819,33,1060,30,26,17,22],[]),
(0x16026030001f700fe07bfc0,[0xc4b4b4ee0b000,0x82c3b52b1b800,0x35c362c4509000,0x102b600ad30920],[16439,16435,16431,1328,428,10,6,2,49,41,936,13,22,18,25,820,1536,24615,812,37],[]),
(0x21826030014f5827b03e1f8,[0x8ad09d8e4ac00,0x44e015ab61d20,0x8ad09d8e5a400,0x8ee0b16d2a400,0x1d8e4ada011420,0x212b531a701880,0x52b61c0e2b440],[16439,16435,20527,24615,556,14,6,2,24587,17,9,53,49,28715,45,1052,788,948,33,688,25,940,37],[]),
(0x610c6030011f700fe063fc0,[0xc2d009cc4ace0,0x663b1c25a420,0x1d8e5a46d08800,0xcec1256e0b400,0x19c862d40204a0,0x212b531a701880,0x31cd32d4128080],[16435,16431,24631,24615,1068,432,10,49,18,13,684,45,21,2,1192,1328,928,53,5,37,152,29,25,41,768,33,24603],[0xe6b16a4a0e62906208020c01815,0xe6b16a4a0e62906208020e0181c]),
(0x60e06030014f5827b1381f8,[0x8ec0a56e2b400,0x1d8d2882b4b800,0x2dc76144408c00,0x212b531a701880,0x12b115ae09d80,0x52b139872b400],[16435,16431,20503,24631,820,532,14,49,45,6,2,308,9,17,41,33,1316,1052,1200,53,940,25,28715,21],[]),
(0x61c06030011f700fe07bfc0,[0xcec1256e0b400,0x1d8d0892b03860,0x212b531a701880,0x12b10dcd61c20,0x86e4ada13b000,0xd2c6adc700820],[16435,16431,24631,1332,940,1052,1200,49,45,22,18,13,816,10,6,2,41,53,432,33,25,1316,37],[0xe6b16a4a0e52186208021000290]),
(0x15027030010f380771c1df8,[0x35c762c4509000,0x102b600ad30920,0x256e3b0c00b440,0x16c72427119a0],[16439,16431,20531,812,692,18,14,29,6,2,24587,53,21,37,28715,1192,45,41,9,1408,304],[]),
(0x19027030010f380771c1df8,[0x316a6b86228480,0x1dc96984b0a000,0x102b600ad30920,0x35c762c0508c40],[16439,16431,20531,812,1304,948,45,300,6,2,9,18,14,21,25,28695,304,1664,28711,53],[]),
(0x1c027030018e380771c1df8,[0x31696b80409440,0x8cc3b52b0b800,0x116332009285a0],[16439,16431,20531,1200,692,18,14,45,26,24607,29,37,21,6,2,33,24587,9,1048],[]),
(0x23024c3000e78c43666331e,[0x4ac219ae4ac00,0x4ae2316d024c0,0x21a772d4511060,0x116332009285a0,0x4ac219ae5a400,0x35cc42d4511060,0x1c4335690b0a0,0x5ab498ac23800],[16439,20531,20527,24615,428,10,18,2,49,24599,13,5,53,180,920,21,33,24603,29,1040,45,37,816,172,1588],[]),
(0x220e4c3000e78c43e06331e,[0x188e2b16d02420,0x1ab484ce230a0,0x180e0b569230a0,0x118e3152d0ac00,0x118b494ce0b400,0x11850342232920,0x216a734e411460,0x158b491cd09800,0x5ab481cc29880],[20535,20531,20527,24615,428,10,18,2,53,49,24599,13,21,1040,45,176,33,5,29,896,692,1192,37,41,1688,1536,1316,1560,1588,1712,1680,1416],[0xb7354c31c44424201941c000611,0xe6b16a4a0e62906208021200815,0xc7356a49887080a818820e03044]),
(0x21324c3000e78c43e60331e,[0x19c95b0a208c00,0x4ce03569230a0,0x19ab484ac03880,0x11c66ad2801420,0x256d230a608800,0x118b494ce0b400,0x4ac219ae02560,0xac239a64ac20,0x1cd311850ad20,0x48c299ab4b800],[20535,20531,20527,20507,1076,18,2,10,176,53,49,21,1192,25,408,45,13,776,5,940,33,1316,28715,37,1588,1536,24599,1712,172],[]),
(0x21c2703001a72c135860f1e,[0x31697348300820,0x356a7310110060,0x116332009285a0,0x198772d2509000,0x19a472d2809c00,0x1cb484ed33080,0x56e024ed33080,0x11ab4998e09c00,0x256e3b0c00b480,0x1cd21d860ad20,0x1cc391a60ad20,0x40d21d864adc0,0x2d4e1186429d00],[20535,20531,20527,24615,428,10,2,5,24583,53,49,45,13,33,21,1048,804,29,560,1664,180,37,1416,1192,1692,656,1696,1536,688,41,25,664,1408],[0xd7316a4a0a41006730421200815,0xe6b16a4a0e62906208021400845,0x5235c73250a62c620801e400870,0xd6396a488044146730421200885,0xe6b16a4a0e62906208021600894,0x5691c73316a4a0620801e4009c0,0xc6b96a49040304a819c20c03005,0x57348c5a9283986208020603600,0x86b1c42a56a31c2018818a03803]),
(0x25827030018f380770c1df8,[0x3569730e408c40,0x80e09d8b69920,0x316a734a120860,0x1d866ac4408c00,0x80c3b9a64ac20,0x82e0256d3b0c0,0x256e3b0c00b440,0x4ec3356913800,0x8ec0a56e69800,0x256e334013b040,0x1d866ad2310020],[20535,20531,20527,24615,556,14,6,2,9,304,49,45,300,17,1052,564,24607,1536,53,1676,1556,41,948,1420,25,33,1316,1176],[0xe6b16a4a0e62906208021800988,0x6715ab53128390620801e8009c0,0x6734ac5a9283906208020803600])]

set_option maxRecDepth 9999 in
private def da_14_3 : Ds := [
(0x620c4c3000e78c43e06331e,[0x872b1c65a420,0x21c76ad4519040,0x158d091cb30120,0x118e3152d0ac00,0x4095b8c7230a0,0x18ac2256e0b400,0x212b531a701880,0x1d8872d4010460,0x19cb491850b400],[16431,20531,24631,24615,1068,816,18,10,2,684,5,1316,21,49,13,33,1040,45,896,156,29,53,1200,28687,24607,1688],[0xe6b16a4a0e6188a408021a01844,0xe6b16a4a0e6080a418821c01845,0xe6b16a4a0e62906208021e0184c]),
(0x61304c3000e78c43e60331e,[0x4ac2256e33400,0xae231ab49820,0x2dcc418e519040,0x5cd300ab23120,0x212b531a701880,0x4ac219ae02560,0x1cb491850b4c0],[16431,20531,20507,24631,948,18,24599,49,10,2,5,172,45,1332,29,21,33,13,1316,1040,41,1200,53,25,1580,408],[]),
(0x60e07030018f380771c1df8,[0x8ec3256e0b400,0x4ec301cd12560,0x4ce3b1a04ac40,0x19c95b4070a040,0x212b531a701880],[16431,20531,24631,1332,940,26,18,14,6,2,9,300,49,45,304,29,1048,33,21,32791,53,41,1316,24615],[0xb535c9430e62906208007601807]),
(0x1602663000f107600e39df8,[0x2d886b80611420,0x35c362d22284c0,0x19a72b96c22460,0x2d8868c4609400,0x2dc5434e118880],[16439,16431,24627,940,308,6,2,22,25,24603,45,14,9,564,29,1316,1204,53,24611,17,816,1428,41],[0xe6b16a4a0e62906100822002829]),
(0x1a02663000f107600e39df8,[0x21aa5b80410c20,0x316a6b80611420,0x35607310611420,0x212b531a701880,0x390c5b44408c00],[16439,16431,20515,24627,940,1308,45,820,22,33,25,6,2,29,28683,9,17,14,1408,544,37,28711,49,1556],[]),
(0x218241f0018f38c070c1df8,[0x21ca5b4a118880,0x19ab3b80c12420,0x1dcb6984c0a400,0x212b531a701880,0x1c95b4c20a0e0,0x35cc42d4118080,0x2da74384309000],[16439,20527,1588,20515,944,816,14,564,53,33,6,2,49,9,17,24587,37,25,41,45,308,29,28715,21,1192,556],[0xe6b16a4a0e62906208022203088]),
(0x21c244f001a72cc05860f1e,[0x4895b4c83b800,0x2da4720e308800,0x52b3a0ce23400,0x10250190971d60,0x38e83348c0a400,0x2d283348c09c00,0x1dcb3348c0a400,0x256e3348c09c00,0x10c9720e50ac00,0x1c0c099a44adc0],[20535,20527,20515,24627,944,10,2,160,5,33,53,49,428,1192,45,37,25,788,21,28715,1416,13,29,17,1560,656,1076,1564,548,1436,41,1040,1664,1024],[0xe6b16a4a0e62902018822400511,0xe6b16a4a0e62902018822600611,0xe6b16a4a0e62906208022800885,0xe6b16a4a0e62906208022a00894,0xe6b16a4a0e62906208022c008c4,0xe6b16a4a0e62906208022e00905,0xe6b16a4a0e62906208023002085,0x671d6a6b128214201881a402103,0xe6b16a4a0e62906208023202105,0xd7316a4a0c510c2021c22002501,0xe6b16a4a0e62902018823402601,0x671d6a6b1282142018819c02903,0xb6a1c2030242986a3a422e02905]),
(0x216241f0018f38c07101df8,[0x34c84ac470b000,0x8e84ada60b800,0x20cd5b80408c40,0x34c84b80713020,0x2dc0320e311020,0x9690b4ce3a000,0x8e83356903820,0x34c83b82c02440,0x19ab4b80c11c20,0x190772c4408c00,0x19095b80311020],[20535,20527,1588,14,53,6,2,49,17,9,25,45,536,41,1564,288,37,1696,780,684],[]),
(0x238241f000cf98600ec61f8,[0x2da64380410c20,0x21c76ad4220460,0x212b531a701880,0x80d5a505099c0,0x1c84ada611420,0x38a83340c12420,0x38a83356c12420],[20535,20527,1588,20515,816,22,14,6,2,49,288,53,25,29,556,33,17,45,916,1420,9,1024,24615,41,1192,37,1316],[0xd7316a4a04730ca101022c00829,0xe6b16a4a0e3118a101023602109]),
(0x270250f000e78c30666331e,[0x35697302328880,0x102c039ab498a0,0xa82396d32420,0x21a772d4110060,0x1282adc40b4c0,0x14cc0b5cb20120,0x488281cd32560,0x2dc4434c308800,0x35c062d2328880,0x212b531a701880,0x21ca5b4e110060,0x100c0952672da0],[20535,20527,24627,24615,428,10,18,2,180,21,45,684,53,688,5,920,49,1024,33,13,1424,1416,804,25,29,1552,1672,1312,37],[0xd7316a4a0403986509022e00815,0xe6b16a4a0e6080a418823800905,0xd5a1c2031490906539822e02015,0xd5a1c523149080c718823602807,0xd7316a4a0403986509023202815,0xd7316a4a0a4188c708023602834,0xe5a1a733149188a408023803014]),
(0x260e50f000e78c30e06331e,[0x18882b96903420,0x3569730c220ca0,0x5690388831ca0,0x316a734e419440,0x19806ad2328880,0x256c339a028480,0x198e205ab480a0,0x1690b8c7220a0,0x256c0b4062b880,0x2c2d008a831c80,0x2c2d008c829c80,0x2c23009c6410e0,0x14cc2256e0b400,0x1dcc42d4018440,0x569700a732080,0x2d2e220a009cc0,0x112b7142c034c0,0x49584c829c80,0x112b2882d33000,0x112b2b8cd0b000],[20527,24631,24627,24615,428,10,18,2,684,21,45,156,688,53,896,5,33,49,1048,1552,13,1416,29,1316,37,1064,1564,800,25,820,1424,41,1672],[0xe6b16a4a0e6080a418823a00835,0x441d255b58610d4e08023a00854,0x83a56a639a62906208015200893,0xe6b16a4a0e62906208023c00895,0x57116a6b109398201881ac00943,0xe6b16a4a0e6188a408023e00944,0xe6b16a4a0e6080a418824000945,0x7329287358b290201881d600983,0xe6b16a4a0e6080a418824200985,0x96b98a59d040806229814401831,0xb6a1c5230e9080ca18823602144,0x86ad26730ea2902018815002870]),
(0x253250f000e78c30e60331e,[0x40d3392b220a0,0x198072d2328880,0x19a84adc501020,0x152b238cd0b000,0x4a8201cd5a4c0,0x142c011cb69920,0x2d88718e411460,0x152b2380d33020,0xa84adcd090c0,0x256e334ac09000,0x212b531a701880,0x2dcc418e118040,0x1803089c941160,0x152b699c40b000],[20527,20507,24631,948,1176,18,10,2,1316,684,45,21,49,160,53,1552,13,776,25,1064,5,37,1436,33,1024,432],[0xe6b16a4a0e62906208024400855,0xe6b16a4a0e6188a408024600874,0xe6b16a4a0e62902018824800891,0x57116a6b109398201881aa00943,0xd7316a4a0a20808730c24200945,0x84b5ca1158b19c2021823402091,0xe6b16a4a0e62906208024a03090]),
(0x501ec0063f80383871c1df8,[0x1c2d119c043120,0xca3b9880a440,0x192c4380d11c20,0x1d2c4184e0b400,0x8ca3818972020,0x212b531a701880,0x258d121c1380c0,0x1d0c3380d12420],[20531,24631,24619,948,26,34,18,14,6,2,1196,1440,37,9,53,296,1280,688,49,45,41,1448,1688,29],[0xe6b16a29128188e608024c0104b,0xe6b16a398a41892102024e010c9,0xe6b16a4a0e620ca208025002148]),
(0x418241f0018f38c070c1df8,[0x35c742c4408c00,0x80e699070a560,0x116332009285a0],[16439,16431,20515,24615,684,948,45,1564,53,288,6,2,17,14,29,564,24603,9,33,21,49,41,37,940],[0xd7316a4a0c7190a208022202888,0xb721a7330622154102423802909,0x87358b4a8e62906208025002918]),
(0x1c1cf1f9c180000071c1df8,[0x8ea3052e42c00,0x21275380411420,0x8ee3296902020,0x116332009285a0],[16423,34,20523,24607,26,1688,296,6,2,37,672,53,28719,29,18,14,45,9],[]),
(0xd027030021eb0301e7bfc0,[0x31636b80509040,0x82c4352b1b800,0x212b531a701880,0x1cd4ad830a040],[16439,16431,20531,812,436,10,6,2,18,21,13,28695,45,25,28715,53,41,928,24611,29,24615,948,688],[]),
(0x19027030021eb0301e7bfc0,[0x35c862c2511060,0xc2b101cc425a0,0x116332009285a0,0xd0c101cb0b520],[16439,16431,20531,812,1176,948,45,684,18,33,37,1052,21,10,6,2,25,13,24591,53,29],[]),
(0x1c024c30001ef0c01e7bfc0,[0x2dc36a04509000,0x102b600ad30920,0x1cd4ad830a040],[16439,16431,20531,1328,436,10,6,2,45,26,29,28703,13,18,33,21,41,28695,49,53,37,692,28711],[]),
(0x21824630024ed8c04e3e1f8,[0x8ad0a18e4ac00,0x80e431692b420,0x21c56ac4408c00,0x80e0a1854ada0,0x212b531a701880,0x4c415a90b960],[16439,20531,20527,20515,944,14,544,49,6,2,17,9,304,788,25,45,1588,24599,33,29,948,28715,1192],[]),
(0x21624c30021ef0c01e3bdc0,[0x50e0316913460,0x218e4ada310020,0x9ab48c0c0b900,0x82e0256c43460,0x92b08dac43800,0x218b68c4a0a400,0x218e0044b48da0,0x50c101cb68d20,0x4c40da90b960,0x46d0218b13920],[20535,20531,20527,20515,944,6,2,24587,33,1192,13,692,17,1316,432,45,672,9,1076,1408,300,25,400,780,1436,28715,1696,1684],[0x872da532483530e208022200318,0xc6b96a49c851a0c208021800918]),
(0x23824630030e78603039df8,[0x80e431693b420,0x21c76ac4408c00,0x9ab49d0e0b000,0x21a772d2309040,0x218b69c2912800,0x21c95b4e408c40],[20535,20531,20527,20515,816,22,14,6,2,9,916,53,300,49,33,29,25,564,45,1036,28715,1676,37,17,1316],[]),
(0x6c0103c7878030301e7bfc0,[0xc2e0090d5a920,0x92a4356e08c00,0xc0e0ada952040,0x96d1852e42800,0x90e029230b560,0x2da95202019040,0x390a4b42711860],[20535,20519,34,24623,948,26,18,10,6,2,37,29,24591,928,13,32791,49,1580,53,1448],[0x9439ac5a8e62906208020a01b00]),
(0x63004c30021ef0c01e7bfc0,[0x82d181cc42d20,0x2dac4380509060,0x44b6b10903860,0x39a342c4509000,0x212b531a701880],[16431,20535,1332,1068,1576,672,18,49,45,26,944,33,13,10,6,21,2,29,24591,41,684,53,24615],[]),
(0x1a026630003f60070effc00,[0x11a958c4e0a000,0x1daa5b8a440cc0,0x212b531a701880,0x31696b82601440],[16439,16431,20499,14,24627,940,17,22,816,53,25,1036,49,6,2,33,24587,29,9,300,32811,1408,24615,41],[]),
(0x780007cf00f0781f3e39c00,[0x11ab1b80611420,0x29ab7244809c00,0x5cd5806912880,0x29ab4b8070a040,0x82e02daa22460,0x8891a9ae0ac00,0x392653581408e0,0x4509c8a6a460,0x52e0114d10d60,0x56d11c8a1a400,0x10eb68c4609400,0x11ab70c4601420,0x2daa225c200c20],[20535,24623,1076,30,38,24619,22,14,6,2,308,9,41,1580,53,33,25,17,1692,1664,532,816,1308],[0xa4a1c73040c68c4522c1d602039,0x26b1c101ccb5250520c20202078,0xe6b1662a9241a0e2080252020e8,0xa6ad2e618a41a0e20801ba02207]),
(0x220e0f30009fb04f9980cc0,[0x2c6811da028480,0x9c95b42531060,0x98b48cce0b400,0xd69138c509000,0x182e0356c1a440,0x67131660a5c0,0x186e1316d0a400,0x2c4819c80285c0,0x38a12256a13460,0x9c06ad25190c0],[20535,20527,18,10,2,53,49,5,13,21,29,41,37,45,400,812,1316,436,896,1068,668],[0xe6b16a4a0e62906208025400415]),
(0x22c21b30003fe01f1e98c00,[0xc050988e5b440,0x44c191ab03920,0x52b6906c13800,0x106c1392b09400,0xd691348e09800,0xd691380609480,0x98b48c8e0b400,0x256c1348608c00,0xc054adcd20440],[20535,20527,20499,1076,10,20495,2,13,24583,53,45,820,25,1552,648,17,172,408,1408,5,436,1316,24615,37,532,49],[]),
(0x19023c30011f308f007bfc0,[0x82c3b52b1b800,0x35606094549d00,0x35c359c4509000],[16439,16431,16415,24627,1072,1180,29,692,18,53,10,6,21,2,24591,13,33,25,49,32811,37,428,1588],[0xb71988395a32284102421802891,0xe6b16a4a0e629062080256028b0]),
(0x22e23630014f58a701381f8,[0x82e0256c3b4a0,0x14ec5b80408c40,0x256c3b4ae10400,0x15a762d200b840,0x256e2b4ec08040,0x1dc95944408c00,0x256d3b04508c00,0x1cb484ac3b440,0x1d692b80410c20,0x92b0b8ad3b000],[20527,20511,20503,24631,820,14,2,6,24587,9,17,29,532,1072,652,1440,45,920,300,21,1180,1408,1556,1316,49],[0xe6b16a4a0e629062080258002a8,0xc6b96a4944419d01018242008a9,0x62b9ac5a8e941062080252008b8])]

set_option maxRecDepth 9999 in
private def da_14_4 : Ds := [
(0x660083e3841f8070e07bfc0,[0x9093b56e08c00,0x82e00d6d424e0,0x82e02da819d20,0xc2d424eb13800,0x2da849c6410020,0x5ae1ad2811c00],[20535,20519,24623,1332,1064,30,22,18,10,6,2,13,436,1564,49,33,41,1308,1580,804,53],[0x75a9866a5c52206208025601890,0xa4b58b720e62906208008801980]),
(0x45022e30018f388701c1df8,[0x2dc669c4408c00,0x212b531a701880,0x8cd0a56e3b000,0x19ac3b92b08040],[16439,16431,16415,24615,1068,308,6,2,53,45,9,18,14,28695,21,33,25,37,49,41,28723,1328,812,1048,29,668,908],[]),
(0x47c3000c7ce18f00007bfc0,[0x1d007306511820,0x30e14380611460,0x28cd4b0e102080,0x94c1850e3b400],[16435,16419,30,24619,1200,1700,33,796,22,18,53,10,6,25,2,24591,13,45],[]),
(0x2c038000fbc0e01f3effc00,[0x1022181ca625a0,0x106d1298e0a400,0x100c4b5c112860,0x212b531a701880,0x5a3125cc20140],[16439,16435,24619,1072,1184,948,26,22,53,14,10,6,2,29,24595,17,33,1448],[]),
(0x607d803003c1e01f3effc00,[0x104b081c962860,0x102e00d4c4ac40,0x212b531a701880,0x104b7258102860],[16435,46,24595,14,10,6,2,38,30,26,22,17,32803,33,556,1700,28715],[]),
(0x580260107b1e7070e07bfc0,[0x82e0218d19d20,0x80e08d093b1a0,0xd2e1358801c20,0xd2d11d8e0a000,0xc2d480ec13900,0x212b531a701880],[16439,20531,24615,820,22,18,30,10,6,2,436,13,1316,25,1068,1436,28719,1328],[]),
(0x5302c0063e0e383871c1df8,[0x8ed3052e43000,0x82e01da643120,0x12e431a609c40,0x8ed3218e0a400,0x80e0a58d3a0c0,0x12c404ce134e0,0x212b531a701880,0x1da64b10e00440],[20535,20531,24615,34,1440,26,18,14,6,2,304,37,1304,936,9,32791,49,29,692,28715],[0xb7358a4a0e62906208005e03007]),
(0x50c2c0207980f0f01e7bfc0,[0xc0e0890a6b120,0x8680a9ac4b800,0xd0e4b1a00a840,0x29ae0050c48c40,0xc28039aa13120,0x212b531a701880],[20535,20531,20523,948,26,34,18,10,6,2,24591,1440,13,1196,680,53,1296,41,28719,944],[]),
(0x41e38000fbc1e01f3e39c00,[0x86d2040c53920,0x54c4888d03860,0x88e1b58a0a400,0x88d1a58e0a800,0x1cd2044c50d20,0x29892346e08800,0x212b531a701880,0x386d22c4649540],[20531,20499,14,24631,780,22,38,30,6,2,17,308,25,1324,1444,41,49,32803,28719,9,1072],[]),
(0x49c260107f1e0070e07bfc0,[0x90c38d2e0b400,0x50e3b1a012460,0x40e1a18713520,0xc09088ed73100,0x212b531a701880],[16423,20531,24631,1332,1060,30,22,18,10,6,2,13,24591,45,1436,432,32795],[]),
(0x780007cf03c1e01f3effc00,[0x102e02daa1a440,0x114d48c4e0ac00,0xc2a2096d03920,0x212b531a701880],[20535,24623,42,38,1572,564,14,10,6,2,36899,30,17,26,22],[]),
(0x4c0703800a6ac0c2760f1e,[0x11a85a40c0b8c0,0x102b600ad30920,0x3967634a118040,0x35c762d4110060],[16439,16435,16431,24619,812,688,45,180,2,53,5,10,28687,49,41,29,13,21,24615,560,940,33,1332,1312],[0xa7358b4a0e62906208018c03803,0xb73588398a41006a0a421403805,0x57358b511283986208025a0380c]),
(0x9807038008e98380ec1df8,[0x356a730e120860,0x31a572d4218480,0x212b531a701880],[16439,16435,16431,24619,812,920,45,304,6,49,2,53,9,14,29,28691,41,17,21,24615,1076,676,1312],[0xb73588398a410d4102421603809,0xe6b16a4a0e62906208025c03818]),
(0x608c703800a6ac2c276431e,[0x2d0c3148e09c00,0x310b4948e0a800,0x102d0390c4acc0,0x15ca5b0e018440,0x1ae2052c42cc0,0x15c762d4110060,0x25686180221420,0x44e010a961960,0x1c2090a961960],[20531,20527,24631,24619,812,10,2,920,5,1200,53,148,640,49,41,33,29,1316,45,37,25,28687,13,1312,21,1436,1576,1680,928,24611,24599,564,1544,1416],[0xb6a9c219586390204241c2001c1,0xb6b94c31443390204241c200701,0x65b988188e4514204b4248008a1,0x65b1c720903514204b424801421,0x5635c449cc85a82018815201813,0xb635c4308e3424aa08021c01814,0xe6b16a4a0e62906208025e01815,0xe6b16a4a0e6290620802600181c,0x5235c649d68628201881ec01823,0x96890c215c11814732c24401825,0x1635c7401465a46229024c0182c,0xe6b16a4a0e62906208026202114,0xe6b16a4a0e62906208026402244,0x66396a4b4e44146208024a02580]),
(0x6070703800a6ac2c2764c1e,[0x48d0390c4acc0,0x11c662d2200c20,0x21693348e09c00,0x11c95b0c308800,0x11ab430ca0a400,0x21864b48e0a800,0x1cd2052c42cc0,0x486035cc42d20,0x198e0216923420,0x1cd4ad040b0c0,0x1023009c962160,0x25686180221420,0x1023009c861960],[20531,20527,20499,24631,692,10,2,400,5,49,45,41,172,53,1312,1040,29,37,176,17,33,520,25,13,928,1572,1432,1328,940,1536,544],[0x85b9a5218471a54c08022c00154,0x85b5c2390a61a54c08022a00254,0x85b5c2398a41a54c08022c00314,0x7639a83152452c6208015201813,0xd4890c215c152ce301824401815,0x521d4d425c65b06208024c0181c,0xe6b16a4a0e62902018826601821,0xe6b16a4a0e62902018826802061,0xe6ad87321492902018826802221,0xe6b16a4a0e62906208026a02260]),
(0xf0330083c70073871c1df8,[0x1cd4298709840,0x8ec3350a03820,0x80a0b8cc3b500,0x116332009285a0,0x38cd3b04902020,0x44c521a601dc0,0x314e4344400c20,0x38cc3b44a02c20],[20535,20531,24623,1072,1184,26,932,18,14,29,6,2,9,37,45,304,53,1432,49,21,1664,1536,1448,32791,1176,1708,1704],[0xe6b16a4a0a4188e101825a000c9,0xe6b16a4a0e6188a101026c00149,0x94396a6b0e629062080086003c0,0xe635285a8e6188a101026c00449,0xe6b16a4a0c520ce208026e00508,0xe6b16a4a0a4188e101827000509,0xd62d493990e20ca208025c00548,0x9721ac5a8e62906208008600cc0,0xb7358a4a0e62906208007c03007,0xe6b16a4a0a4188e101827203009,0xc6b8e8518201896929024c0300b,0x65a5aa6202038c4523827203019,0x87358b524e62906208027403038]),
(0x2c2982c00d98c130698f1e,[0x35c962d4308800,0x1d682b0c413860,0x35606094549d00,0x1da54384a1b0c0,0x18a8734eb12460,0x18a2734e942c60,0x34eb4384c1a8c0,0x34ac3384942c60],[16439,20531,20527,24619,428,10,2,13,28679,49,45,5,540,24607,53,1076,17,532,41,29,676,33,24615,25,1312,37,560],[0x66b1c55910a3a42018826c03803,0xb7358839481008c91a821203805,0xa7358b4a0e6290620801880380c]),
(0x2b2862c00f1e0070638dd8,[0xd843ad022b8c0,0x118342cee334a0,0x21672306d300a0,0x2ced2a4c370880,0x2d02324ad71060,0x104d1992771560,0x1da24154671180,0x1d681b082280c0,0xda22152871960,0x204d3994570d80,0x1c80a5826ad40,0x1c70a58b13540],[20535,20531,20527,20491,1076,2,1312,9,49,684,29,45,25,53,28679,13,33,816,17,21,936,41,37,5,1168,564,548,284,1544,1164,1588,1708,1696,1688,276],[0xe6b16a4a0e629062080276000b1,0x6ad89510662a0e20b8276000d1,0xe6ad89510662a0e208027600129,0x6b16a4a0e6290620b827600149,0x849dc260ca452ccd0801bc00298,0x869dc26146a219690801bc00318,0x84b8ec12cc450cad0801bc00588,0x86b8ec1196a214690801bc00590,0xe6b16a4a0e62906208027800618,0xe6b16a4a0e62906208027a00690,0xe1316a49d0530c8d08027a00708,0xe6ad89510662a0e208027800780,0xb439a5110c1480ec1a823000825,0xa5b9a71212430cac0801c20082c,0xe6b16a4a0e62906208027c00861,0xb439a5510c33892c08023400a0c,0xb435c2280e1490cc1a823001025,0xe6ad89510662a0e208027c01061,0xa5b5c238ca43212c0801c2010a4,0xb435ca28923390cc08023401484,0xa5b9a71212430cac0801c001824,0x3639a41292831cab08017401860,0xb639a51188909c081a823002841,0xa639a7125062146b0801c202850,0xb639a5518871a44808023402a10,0xb635c229c09098881a823003041,0xa635c2394662250b0801c203140,0xb635ca2a4471988808023403500,0xa639a7125062146b0801c003840]),
(0xac2982c00d90c130698f1e,[0xccc2b4ee42c40,0x34eb438ca1b040,0x15c23ad0432460,0xd0b3b4ae130c0,0x15c859cc919040,0x1d682b0ce19040,0x2ced28069110c0,0x34eb4384c32860,0x316a7348308800,0x19cd3ad051a440,0x35c85b0c118040,0x38ad3ad0911860],[20535,20531,20527,944,1308,10,2,428,29,49,13,45,28679,41,37,21,53,540,17,820,932,33,1176,1312,656,25,560],[]),
(0x1a02e023023078070e39df8,[0x2d896b80410c20,0x29a96380611420,0x102b600ad30920,0x35c65b10218480],[16439,20531,20527,940,308,6,2,22,25,820,14,53,28711,9,33,45,560,49,29,17,556,1300],[]),
(0x1862862c00c1e0070e39df8,[0x354b6380811c20,0x316a6b80611420,0x29a96380811c20,0x2d896b80611420,0x212b531a701880],[20535,20531,20527,1328,812,22,30,14,6,2,33,552,41,17,45,1076,49,53,25,1164,9,1692,28683,37,1556],[0xd7316a4a0e629061008278000a9]),
(0x1a82982c00b118070e39df8,[0x35c85b0c120860,0x316a6b80410c20,0x35606094549d00,0x386a225062ace0,0xdcb3b4ac32080,0x10cc2b4ee42c60,0x110b3b4ae33060],[20535,20531,20527,944,1180,14,6,2,560,17,21,45,1076,37,33,53,300,49,556,29,1548,41,9,684,1688,1176,24619,25,680,1420,1564,1428,1664],[0xd7316a4a0e3218a100827a000c9,0x27316a4a0e3214c103427a00129]),
(0x220e83218319b04381e0cde,[0x31cd3a90128080,0x344c1a90e2a480,0xd8b289c4434e0,0x304e428ed218a0,0x34862a58270d40,0x212b531a701880,0x2dcc49cc308800,0x110a3b5c228d80,0x20ab69dcc11060,0x146a4304e234e0],[20535,20531,20511,1204,1072,18,2,10,420,53,49,13,680,29,156,21,45,896,5,1296,37,24623,41,1688,1568,1160,1700,24619,25,812,1440,1588],[0x85b9a5105232180753023000095,0xb735883a4ca2902018821e03140]),
(0x24c283260078f0cc0618cde,[0xd8b389cd218a0,0x184a1b1c5391a0,0x15ab391cc11860,0x18aa235c338980,0x983234aa300e0,0x216a7312409400,0x30e1321a471540],[20535,20531,24623,24619,26,936,18,10,2,53,436,1040,21,49,688,1160,13,37,33,41,45,5,1304,29,1552,1672,172,24615],[0xd7316a481073148308827c00055,0x87358b524e62902018824e03403,0x9411a5730cb1882051c24603441,0xe6b16a4a0e62906208027e03803]),
(0x601c862c00f1e0070e39df8,[0x1d6d320ae23060,0x188e1b1a542ce0,0x18871b1ae2ad00,0x216d31dc51b080,0x386c6ad04324a0,0x212b531a701880,0xcc92b56772080],[20531,20527,24631,1332,812,22,30,14,6,2,33,1072,17,1164,49,556,41,1308,1564,9,45,25,32779,53,1204],[0xd531c7599010148312427000099,0xe6b16a4a0e629061008280000a9,0xd5398b394810190312427000189,0xa4b9ac5a0e62906208028201807,0xe6b16a4948838c4101828401821,0x74292c5948d70c4608028401823,0xb539ac4a0e62906208007801860,0xc439aa484073148312c24e01861,0xd7316a49cc520c4102027e02061,0xd331c559101028e312426c02089]),
(0x620c83218319b04381e0cde,[0x116d3950e1b040,0x206e131ab21ca0,0x208e2adac11c60,0x2dc63a58300820,0x116e414ed1b040,0x98322ca0418e0,0xd8d389c82ac80,0x2dcc49cc308800,0x156d391cc12060],[20531,20527,20511,24631,820,18,2,10,156,49,45,21,680,1296,41,13,5,37,1160,53,420,896,29,1552,24619,1440,24615,1456,1688,1416],[0x85b5c22852301c8653022800095,0x73292e6a18b080a418824e01883,0xe6b16a4a0e62906208028601940,0xd4910c7196a1882039424601981,0xc6b96a28c874a04608026802054]),
(0x1c284e60227c02c5860f1e,[0x2ccd2250e09400,0x35606094549d00,0x21cb3348703020,0x34cb3b80c0a900,0x2dcc4b4a110060,0x25ca5b4a118040,0x1cc07348c42820],[16439,20527,20519,24627,1072,1316,10,2,5,180,53,24599,37,29,41,936,49,45,33,13,28687,25,656,21,17,684,664],[0xb6a1ca60c44298203a422402601,0x671d8b6a928290620801c602a03]),
(0x18e84e60227c02c586431e,[0x212659c8e0b400,0x5a5201c859d20,0x25cd2ad4118040,0x25052082d59c00,0x212659dc403420,0x2c23034a8491c0,0x20a471d6603020,0x14e33258170140,0x38030a967498a0,0x1d6c219a170100,0x1c2090a65a120,0x2503209c1581a0],[20535,20527,20519,20503,1076,10,2,148,53,5,29,37,28687,41,21,25,17,49,1316,13,45,33,936,1568,1072,1708,1692,664,684,1700,1696,640,1680,1152],[0xe6b16a4a0e62902018828800611,0xb125ca60ce46942032027a00681])]

set_option maxRecDepth 9999 in
private def da_14_5 : Ds := [
(0x11c284e60207c02c5860f1e,[0x212659c8e0b400,0x2ccd2250e09400,0x2dc46a50308800,0x21cb3348c09c00,0x1d28719aa09000,0x21c46996c09c00,0x15a41a96e4b040,0x2d412b48270d20,0x40e3acc923500,0x24cd2082a01560,0x1c9411a709960,0x2127599a409400,0x25841ad4d2b840],[20535,20527,20519,20499,1588,10,2,164,17,45,33,49,28687,21,25,53,5,37,41,948,552,656,556,29,1308,788,664,1712,1068,1192,1700,1692],[]),
(0x1382a623023160070e39df8,[0x356c4b80410c20,0x2dc84b4e120860,0x15c9334ec22060,0x11661b8ad424e0,0x1da55992e22060,0x212b531a701880,0xdc53b4cb22500,0x25021b80469d60,0x2502201c359da0,0x2c612380849da0,0x34040b8624b160],[20535,20527,20519,24627,1072,22,2,6,14,17,548,37,53,25,940,564,1308,33,45,1676,41,28683,1712,9,49,1164,28699,1316,1408],[0xe6b16a4a0e62906100828a00029,0xb438ed498810158312815202a09,0x8725aa62ce6290620801c802a18]),
(0x1a02a623023160070e39df8,[0x29a96380611420,0x1ccb2a50e22860,0x39a75a50218480,0x212b531a701880,0x196c215c341da0],[16439,20527,24627,940,308,6,2,22,25,820,14,17,24615,9,45,564,53,1300,49,29,41,37,1072,1068,548],[0xd5a1ca60d2221cc101422402029]),
(0x1862a623030160070e39df8,[0x10cb2a50a1b8e0,0x354b6380611420,0x186d230ea438a0,0x2d4d4b80410c20,0x116332009285a0,0x11aa38dc82acc0,0x38ab32503228e0,0x11a940dc639560],[20535,20527,20523,948,1068,22,14,6,2,296,17,45,53,25,820,33,1072,24615,49,41,552,37,29,9,1708,1300,1292],[0xd7316a4a06731041014288000a9,0x57316a4a0663888103428800129]),
(0x190281e6020f803871c1df8,[0x25a65b80511020,0x352c5b860204a0,0x116332009285a0,0x25aa5b86128880],[16439,20527,20519,1588,1072,816,18,14,692,29,53,9,6,2,49,292,21,45,25],[]),
(0x1b0281e6020f003871c1df8,[0x35285b80511020,0x250730c4509000,0x25a75b82301440],[16423,20535,1588,1072,676,18,14,26,29,24607,37,45,9,6,21,2,24587,49,53,33,41,308],[]),
(0x260281e3020f6018cec61f8,[0x21ab2b80c11820,0x4cb2a50e03440,0xcb2a50d0a840,0x29c9634e621460,0x34c928c4c0a800],[16439,20519,24627,1072,564,14,22,6,2,308,9,17,928,53,49,37,25,41,1316,1588,24603,1300,1152,808,932],[]),
(0x270290e18287300c666331e,[0x4ab2250e33400,0xab2250d32820,0x25ca5b4e018440,0x25c76ad4118040,0x388b29c2c428c0,0x388b2a50d0a800,0x39255b4c200c20,0x2989734e519040,0x21253388b09c00,0x38832a58668540,0x388b2a40a33420,0x388329da662140,0x9c61a96d3b120,0x2125591c609c00,0x8a32258668140],[20535,20519,24627,1072,1316,18,10,2,928,37,180,5,53,29,21,33,680,49,45,1408,13,1296,920,41,25,1152,428,1564,1672,1416],[0x65b1a74254e0806229021e006c0,0xe6b16a4a0e6188a408028c02207,0xa619a772169214620801b402213,0x57358b511283986208024e0260c,0x92350c399c30814512c23a02a05,0xe6b16a4a0e62906208028e02a0c]),
(0x246281e3020f6080cec61f8,[0x21265b80410c20,0x8ab3250d03820,0x8c92adae0a000,0x250d5b80311020,0x35092b8060b040,0x15c03350a13020,0x28cd4b0e102080,0x9ab0a125019c0,0x38ab3240d0a840,0x38ab6a04603020],[20535,20519,20515,948,1316,22,2,6,14,288,53,37,41,17,1300,544,25,49,24603,1036,33,1568,9],[]),
(0x2a0e90e18287308ce06331e,[0x182d038892ad00,0x20ab2380d33020,0x388b29d0c02820,0x380d0a8c929c80,0x18a922dcd0a000,0x182d0390b2a480,0x20ab238cd0b000,0x200c0b5c62ac80,0x18ab2250d0a800,0x202d030cb21ca0,0x1c2098e859520,0x190b2a5cd09000,0x2c03089c8498e0,0x20cd0b1c022ca0,0x21c7311650b400,0x2146601a728880,0x3483289c861940,0x19ca401a122ca0,0x18ee0212459420,0x214e21980285a0,0x44e018e859120,0x2d263a1c208c00,0x180d0a12b2b880,0x250e31d6308800,0x382302965490e0,0x2ce8499c200c20,0x20ab2198e0b400,0x1c61101cc5a920,0xcc09cab42480,0x2d2871cc208c00,0x3548619c228c80,0x30ce429a328880,0x3586521c220ca0,0x38a321da160140,0x11092a82d33000,0x35c66290328880,0x18e84916a08800,0x1d6c4a9c118040,0x2865111c969d80,0x11092882d33000,0x180d088ab22500,0x29a961dc519040],[24631,24627,24623,18,10,2,24599,1296,1068,21,156,896,45,804,1192,5,944,1688,1568,41,29,53,49,37,13,436,33,1672,25,1416,144],[0x4425aa62dc531c201881c600193,0x4615a67256a3a02018815200253,0x46b10e4954b1882031c1c600471,0x7735865a928290620801aa00943,0x93a18a6adc6290620801ec00983,0xe6b16a4a0e6188a408029000984,0x57118b6a928398620801d600a43,0x61894b2a48e081076b024000a45,0x7339ac5a9282906208029200a83,0x97350c398830814512c24200a85,0x241d8d52d2e0808331425200a8c,0x46b98b2a8c9188203a015201131,0x8629c7699690806229024c0188c,0xa6b98b324e8290201881b001903,0x762dc96a0ca080622901aa02170,0x66a98b720e9290201881b002270,0xe5a5a761948080a418829002444,0x8638ed4ad46080622901ec02470,0x87358b524e62906208024c0260c,0x8735895a8e6290620801a002940,0xd7316a4a086188a708028c02944,0x3514c7135697310408024003114,0x5635c92216a080623981d603130,0x2629093b9ab314830802520340c,0x941dc468d8612d4508024203414,0x76acc97218a0806229029203430]),
(0x501e70103f80383871c1df8,[0x240d0b8cc38900,0x24ec3380d0a040,0x409708ec32900,0x18e97204b03420,0x2562680e430d00,0x20e93380d12c20,0x470b8cc4a900,0x30ce4a80311020,0x52a1010e3b0c0,0x1d2b4184e0b400,0x4908d0c3a8c0,0x190938c4d0ac00],[24631,24627,24623,2,6,304,30,26,18,14,1068,33,1432,296,49,1280,53,9,1700,45,41,21,692,1324,1200,1676,1548],[0x762d49438a4189a608028e000cb,0xd62d494148e188e101828e00249,0xc5b92d51cc82906208007c00447,0xc72da9508202906732007c009c1,0xa7352c5a0e62906208008201207,0xe6b16a488203150419c29401209,0xe6b16a488203150720c2960120b,0xa4b96d620e61040520c1d201407,0x83b1aa5882020d2e3142520140b,0xe6354b490673150208029402248,0xe6354b49c8331502080296022c8,0xa6b9895882029068398082023c0,0x861d4d5b8c520d22080252028c8,0xa725ab61483104083981d2029c0,0xb6a9cc488202906839827403038,0xb7358a4a0e62906208007203200,0xe6b16a494833990208029803208,0x95a9ac7148341cc208029803218]),
(0x460281e3020f6018cec61f8,[0x25ca5b4e218480,0x5ae0212659440,0x116332009285a0,0x25c76ad4018480],[16439,20527,20519,24619,1068,564,14,22,37,6,2,41,9,24587,17,25,45,820,49,1300,28703,29,1152,1072],[0xb721a7618810154312423e02a09,0x7731aa5a504198a208029402a18]),
(0x446281e3020f6080cec61f8,[0x80e6a12609560,0xcb2a50d12820,0x21265b82410c00,0x34470a96671520,0x4ae02cc913500,0x8ab3250d03820,0x9a8081cb2a4c0],[20535,20527,20519,20515,1332,22,2,6,14,808,41,53,17,37,25,24587,1300,1152,45,49,29,292,544,9,1692,33,1704,1316],[]),
(0x458281e6020fc01870c1df8,[0x2da84b80311020,0x25c56ad4120860,0x21275984e09400,0x1d286984e0a800,0x231296649da0,0x344408dc758120,0xdc62258d2ad40,0x2d41201c548da0,0x2c040b868489a0],[20535,20527,20519,24619,1068,14,2,6,24587,9,41,21,37,672,1152,948,25,1308,49,45,17,1304,53,808,1704,28691,292,33,664,1428,29,1316,280,1676],[0xe6b16a4a0e62906100829a00049,0xe6b16a4a0e62906208029c01188,0xb721a7618622154102424002a09,0x4731aa5a4e3418a208029602a18]),
(0x2c1dc1e60070c0c071c1df8,[0x256a4380511020,0x2d0c4b86128880,0x80e0a96641d20,0x21624a9c400c20,0x216a4984408c00,0x258e5a0a118080],[20527,20519,34,24619,1580,26,2,6,18,14,944,37,9,1192,28695,21,29,280,1332,1688,49,45,41],[0x96b14b39862081052381d600b09]),
(0x2b2862c040e6078a038dd8,[0x258e42ce00b440,0x21670b12e13400,0x40e134e962d00,0x2ced1392508c00,0x258b3b4480a800,0x21c93b44c0a800,0x9a70a58b03900,0x9cc3ad0908c00,0x390b3b52c0a800,0x240408da259dc0,0x9c03ad0349420],[20535,20531,20527,20519,816,2,24583,49,53,45,21,9,932,668,41,37,13,29,276,5,172,392,1312,908,1168,1308,33],[]),
(0xa82982c040e1878b039df8,[0x35c85b04408c00,0x35c662d4220460,0x1da96380a12020,0x35606094549d00],[16439,20531,20527,24619,300,6,2,14,9,41,28691,17,45,49,1076,668,24607,53,1548,1408,560,1312,24615,21],[]),
(0xa62862c040e6078c039df8,[0x82c4b4eb03900,0x21c03b52a0b040,0x358072d0611420,0x25c859c4408c00,0x102b600ad30920,0x90d3ad8e0a400,0x21c969c4c0a800],[20535,20531,20527,944,1308,22,14,6,2,300,49,29,41,9,1556,540,908,816,24615,33,53,37],[]),
(0x1282982c040e1878b039df8,[0x35c85b02410c00,0x258e42ced08040,0x35c962c4408c00,0x212b531a701880,0x1cb3b52813020],[16439,20531,20527,20519,560,14,37,6,2,24587,17,9,49,45,28715,1064,53,1408,25,820,936,1676,668,1312,1548],[]),
(0x1862862c000e6078f039df8,[0x90b3b52e0b000,0x258b3b80a12020,0x4406a58b438e0,0x8ee42d806a420,0x50b625a713800,0x2d8968c4609400,0x31687340511820],[20535,20531,20527,1328,300,6,2,30,22,14,33,41,45,1192,37,820,49,25,1308,24611,9,816,32787,53],[]),
(0x2302832184878073666331e,[0x35cc4a82328880,0x4ab625c4034c0,0x1cd0a58b29880,0x212b531a701880],[16439,20531,20519,1072,944,180,2,37,18,10,21,13,676,49,41,436,53,5,24603,45,1160,1296,24623,172,29],[]),
(0x22c298206427801f1efbc00,[0x82a235c960060,0x1ab191c24b020,0x18b1a5cd20820,0x348a039811a440,0xc2a009c969180,0x46b101cd4b080,0xc0a0b849611a0,0x102b600ad30920,0x35cb131230a800,0x9801a5c46a820,0x4b1b88d4b020],[20535,20531,20519,1072,10,24591,2,49,24583,37,53,25,41,45,29,1288,804,13,17,172,1408,33,21,912,560,656,5,1204,680],[]),
(0x24c283260606300c79e0cde,[0x312a099c06a0e0,0x21c962ce509000,0x258b3390d09c00,0x31cd42825390c0,0x212b531a701880,0x50d0398932ce0],[20535,20531,20519,688,18,26,10,2,180,37,29,1040,33,21,436,53,936,45,49,5,1160,13,1408,24619,1552,41,172],[]),
(0x5e0201f300301878f039df8,[0x202c11dcb48140,0x10d3b96912820,0x1d4b4b80c12020,0x392b5350511820,0x1c2c0392242d40,0x212b531a701880,0x10d3856a72440],[20523,38,24631,24627,308,6,2,30,22,14,9,41,804,1420,25,560,1664,49,45,53,1068,1564,33],[0xa4b9873040b68c4829024e00623,0x7535852212b70c4101824c006a1,0x76b1062adc951062080252016a0,0xc5b5c4198a83a92208008401780]),
(0x44c283260606300c79e0cde,[0xee32d8d42420,0x40e4358b3a4c0,0x25c86ace300820,0x350e32ce908800,0x21ac4840b3b8c0,0x212b531a701880,0x39a54a96619c40],[20535,20527,20519,20515,1332,26,2,18,10,172,29,33,45,37,672,1160,1040,53,49,5,420,21,24627,13,24607,1408,176,1304],[]),
(0x5420f380066cc8c671801e,[0x11a62b84058460,0x11a95b80228c20,0x34c53b84c1a960,0x116332009285a0,0x11a62b84958460],[16439,20527,20503,20499,1588,816,10,2,180,53,5,13,49,400,41,21,37,24619,45,1192,33,1064,29,17,812],[]),
(0x55203f80078c3837940cc0,[0xccd138040a160,0x18671296e02020,0x9a61b8055a420,0x18671380859020,0x34471b80959420,0xd4b709a902020,0x19a23b96a03020,0x2ccd70ce408800,0x1c6a599a201020,0x2c25011a271860,0x9a4198a1581c0],[20535,20527,20507,1204,1316,2,24583,25,33,45,556,9,49,21,256,53,37,13,24627,5,17,416,1064,1036,692,28703,29,1428,1160,1588,1560,1424],[]),
(0x5520f38001ef0a01e58cc0,[0x9c95a06609000,0x46c1350e4ac00,0xdcd42d2209000,0x344c1b92b01420,0x21691306e09800,0x1867129682b880,0x350b4b80c1a820,0x384c1a82449500,0x2d0d11c2619000,0x19a83918b71540],[20535,20527,20515,692,1312,2,172,45,33,53,41,13,552,17,21,5,404,1536,9,49,25,816,1408,280,292,400,1160,1316,648,28703,1432,37,1460,1676],[0xb731a70810a2906232425401841])]

set_option maxRecDepth 9999 in
private def da_14_6 : Ds := [
(0x150230f8001ef0b01863fc0,[0x2d42d2e11860,0x34671102c5a400,0x35c062d2519040,0x19aa5b881280e0],[16439,20527,20487,2,24627,896,5,18,688,21,10,49,29,24591,13,53,180,768,33,1204,25,45,41,692,1048,428,1316,37],[]),
(0x15423c380046cc8c061b31e,[0x48c2b50e02d20,0x348c2b92b09c00,0x52b4348e2b000,0x25682b08d08800,0x150d22d2e09800,0x250d230ae0a800,0x348c2b80b49c20,0x142601d0d23960,0x35c95b0a308800,0x25c5611aa0a000,0x144e234c05a4e0],[20535,20527,20503,20499,1296,10,2,172,17,5,45,41,28687,53,37,13,21,25,49,33,1204,24603,540,29,916,692,1048,1316,800,1424,556,552,912,1072],[0xd7316a480a41890730425400905,0xe6b16a4a0e62906208029e022a0]),
(0x15420f380046cc8c671801e,[0x348c2b80208d20,0x348c2b92b08c00,0x102b600ad30920,0x1061121662a9c0],[16403,20535,1588,1424,400,10,2,176,17,13,5,648,41,45,33,816,25,49,1204,21,144,1316,29,812,1408],[]),
(0x1702c3260406303079e0cde,[0x21a75b80348820,0x35054b84118160,0x4eb3350e03120,0xc892a1aa13960,0x21a75b92308800,0x35055b88918440,0x116332009285a0,0x2506734eb00c20,0x242200ccd43960,0x2c40184884b9a0,0xc05138895a1a0],[20535,20527,20519,20515,1588,26,2,18,10,420,33,13,5,53,176,49,37,1160,45,416,28703,1408,684,41,180,172],[]),
(0x7c0003c19866f0f01e7b300,[0xd2d4380b12820,0x246c1394058500,0x25414380c1ac40,0xc4b0394d48500,0x21c64898350560,0x204c1916150120,0xd2d409cb0a800,0x246c121c050560,0x39415b52719840,0xd2d4182b12800,0x21ae1246b0a800,0xc4e505604b500,0xd8e4096150120,0x9c41a1a902c20,0x380a0b06549100,0x1615212c11860,0x3427019c220ca0,0x3165511c83a4c0],[24631,24627,436,10,42,2,34,26,18,688,13,1416,45,5,144,21,1568,1672,49,936,53,1152,29,37,1432,640,1688,1552],[0xb718a43a4206350a1881ec00117,0x76216610c20538856a424800515,0x7431a92154e0804359824800545,0x65b4624a98e080e82901ec00d44,0xd6396a188e6290204a01da01303,0x65a9ac4b88541c6208023e01550,0xa4b5cb080e62906262015801701,0xe634205212b188a439829201d40,0x5239281896a398206b019a01f00,0x5711ac080e65a8624a019a0200f,0xe6b0e6290624ad4808029202017,0x652c20189072152e6b023e02055,0xa6a588188a43982072c1580240d,0xd73128080a4398625a81da02c0c]),
(0x24320ce6001ecfc36183300,[0xdab389c60b000,0x10d5852328880,0x180a0b1c268ce0,0x10758445191c0,0x34290296729880,0x184a1b5c0604e0,0x9c01a828330e0],[20535,20487,2,24627,640,18,26,10,21,432,5,49,33,1032,41,13,53,1304,936,45,24623,37,29,416,1664,28711,1196],[0xc5b9a72a9062246208028c02053,0x17358b50128188e6290156020c3]),
(0x254230e060663f2f7960000,[0x342c028ae11c60,0x140c091ab1b840,0x9c51b48c02820,0x348e10c0c0a8a0,0x58b181cd208a0,0x24280296d308e0,0xd6e2888d0b000,0x3808090e230d60,0x102c0386b118a0,0x380c0a867119a0,0x11ca2818b10460],[20535,20499,1204,948,1552,10,2,156,5,29,768,53,424,1428,1664,24619,25,13,152,24599,45,180,17,21,49,1196],[]),
(0x454203f80066cc8c671b300,[0x34651256e0a800,0x2c27019ae11060,0x2c070b84569060,0x2c65111a701820,0x3427029691b840,0x15cb491ac02020,0x58e2812d42c80,0x1c95b48328820,0x382c0288340920],[20535,20527,20487,2,24619,10,24591,5,684,33,41,1024,25,37,1204,17,49,53,136,800,45,28703,13,21,1316,1432,1424,556,160],[0x8731a92916a398620801b602823]),
(0x419f8000fbc1e01f3ec6000,[0x80a6386509880,0x112c1b80d12820,0x8662398902820,0x8662140a0a580,0x5c96008619440],[20531,20491,6,2,24619,38,30,22,14,9,1072,276,25,24603,41,53,24595,17,49,33,560,1444],[]),
(0x55020cf8001ef0b01e7b300,[0x1a95b84519020,0x465101c95a1a0,0xc4b4b9ac0a000,0x82c0390d4ac60,0x342702dc228c80,0x4086b92b19440,0x4e95804469460,0x2dc6680e120ca0,0x35632384709400,0x2c2601dc2234a0,0x4641150d03960],[20535,20527,20487,2,24615,18,10,24599,5,21,812,33,144,1048,13,45,1316,1416,428,53,160,948,640,37,29],[]),
(0x30cf03d80600f0f01e7b300,[0x465101c952160,0x116c538c0284e0,0xc2d0390b4a840,0x250730c4509000,0x1495b84519020,0x1c80a9251ac40,0x1485a48313820,0x2d47099c228080],[20527,42,20487,2,24599,18,34,26,10,45,24591,13,29,1416,28711,5,424,144,936,21,640],[]),
(0x63000cf8001ef0f01e7b300,[0x5ae02d2419440,0x1c20b50449460,0xc29031ab13900,0x54b681c9220a0,0x1436850571120,0x212b531a701880,0x1687346411420,0x38070a969220a0,0x54370125411a0,0x2c070b8c228c80],[20535,20527,1332,428,10,34,26,18,2,680,5,45,37,144,21,1544,49,13,1416,24615,1312,32799,53],[]),
(0x580270103b8e383871c1df8,[0x20c96b80712c20,0x826025ae3b100,0x204b4b5c1380c0,0x204b099c9381a0,0x212b531a701880,0x1dcb125a0404c0],[16439,24627,24623,304,6,2,30,26,18,14,692,1192,33,1324,9,49,1536,1060,1676,1436],[0xd7316849483399420802980200f,0xc72d463948d081281882840204b,0xd73167328a418921020272020c9,0xb7358a4a0e62906208007003007]),
(0x53020e203e003f3f7ff8000,[0x11aa1b80b11420,0x54d0386c28880,0x1cd5048c28860,0x11ca68c4b09400,0x250730c4509000,0x11aa28c4e0ac00,0x403129ac2b880],[20535,20523,1204,34,680,18,14,26,6,2,21,24587,304,41,53,9,32799,1304,1696],[]),
(0x7c0003c781e0f0f01e7bfc0,[0x25c05202b1b040,0x82b0390d50d20,0x25635204e0b000,0xc281012e5b540,0x212b531a701880],[24631,24627,436,10,6,2,18,22,26,42,38,34,45,24623,13,36895,1568,1664],[0xd5384102ca41b12839827400117,0xe6b1075244102cc520c28200313,0xe6b168398a41a84102427400711]),
(0x4c0e02864c01303d898f1e,[0x312a338451ada0,0x35cb530e308800,0x35606094549d00],[16439,16435,20527,20523,1196,560,49,656,53,948,41,13,432,10,45,29,17,5,24611,2,28679,37,25],[]),
(0x5062180c3b0ff8000039df8,[0x10ac30dca42ce0,0x20ed6380410c20,0x116332009285a0],[16419,30,20535,20531,1460,1196,33,796,22,49,25,6,2,28683,41,17,37,14,53,45,24595,9],[]),
(0x154c0e985800c0c1e53e80,[0x2189234ca3b8a0,0x19a44b10b2b8e0,0x10e228189720c0,0x24a1381a471900,0x2d49134030b1c0,0x212b531a701880,0x2d460b003135c0,0x28c120d0c70800,0x2c8130d2c70800,0x1d4b2a584721a0,0xea4890672c80,0xab204ca72120,0x194b21c45621c0,0x2923409a4081c0,0x388d32d00488e0,0x392a3b1062ada0],[20535,20531,20527,20523,1196,164,41,33,1,560,25,49,17,272,45,37,776,53,9,24,5,21,1028,29,24607,13],[]),
(0x550c3281d8030207940cde,[0x25886982e02ce0,0x350c4a8ee08c00,0x56a381c66a580,0x19477218408800,0x1c2e02d0c33520,0x310d328ee09000,0x90572d4919880,0x34ca3b82b02580,0x29682b84c23460,0x212b531a701880,0x34ca4b1cb09c00],[20535,20531,20527,20523,1196,2,168,45,37,25,53,5,928,20515,49,33,17,688,41,13,9,21,296,29,544,416,776,1444,1432,1460,1164,1436,1552,1280],[]),
(0x550c0e985800c081e5bec0,[0x2d491b80c68820,0x29681b80d13020,0x2d49135c303020,0x244742c81301c0,0x21a44a8e1700a0,0x34832ad47625c0,0x588181cd52c40,0x35606094549d00,0x11c74312a308a0,0x1d247310d2acc0,0x1891856a709a0,0x8e33296871180,0x344952dcc00c20,0x9a85a9c303020,0x2968689c30b000],[20535,20531,20527,20523,1196,2,164,49,41,33,1024,5,37,21,25,548,9,28687,17,45,29,53,928,692,272,1576,1692,1544,1580,1588,1712,1436,1432,1684,1296],[]),
(0x5c0c0e86460c0807860cde,[0x192a5a0e509000,0x2dc7499a501020,0x34c93b80c5a820,0x588381cd32d40,0x30a7234c370960,0x24c35a080285c0,0x2907734c200c20,0x34c952dc70b000,0x21a5525c118040,0x38872b4c258d80],[20535,20531,20527,20523,1196,18,2,10,164,5,41,49,25,784,33,684,21,53,13,436,45,29,1288,28703,1424,1312,1152],[]),
(0x50c23018661803031e7bfc0,[0x1d2a42cce2b480,0x150b4a88c3b8c0,0x20c33b1a471520,0x192a42ced28880,0x20832b58671d20,0x10ec3390a2ad20,0x15aa391c95a0c0],[20535,20531,1460,1200,34,26,2,18,10,172,37,49,29,928,53,5,45,21,24599,41,13,1696,28687,1204,1568,1688,1552],[0xb68883730c829c204a827800151]),
(0x5140c0ee04183030671b31e,[0x21676b84118120,0x25881b4ce3ac40,0x25066b8e018440,0x2d054b80368820,0x21674b4c118040,0x354b724a70a000,0x25a64384138060,0x2d04495c20b400,0x21266a861381c0,0x216649dcd10060],[20535,20527,20519,20515,1580,10,2,164,33,5,41,49,432,13,45,53,25,1152,784,28691,37,428,692,1684,804,536,1692],[]),
(0xb0a628c4c00787c038dd8,[0x35606094549d00,0x11c568d2a41cc0,0xda5238ca49d00,0x18a47346c42d20,0x38c742c8c69520],[16439,20531,20527,20523,1196,932,2,41,28679,17,49,29,53,276,688,45,37,1076,33,25,5,820,21,1588],[0x77212d5a984198a20801bc02290,0xc5b9a220c06414ea0a427602301,0x77250c52da4198a20801bc02510,0x7735885a926290620801bc02a40,0xb6b98848d473088508022602a80,0x7731a952d06290620801bc03140,0xb6b1ca1a5073088508022603500]),
(0xf0a32864c01393c098c1e,[0x1dcd2296308800,0x1dcb511a300820,0x1cc14a96270da0,0x10c129d8258dc0,0x28c1411a370980,0x38411b0e552080,0x35606094549d00,0x29cd21d8308800,0x2d01338056a580,0x38411b4893a140],[20535,20531,20527,20523,1196,10,2,424,45,13,53,904,49,520,29,17,25,41,5,37,28679,21,1076,1288,688,1432,1424,1704,1700,1568,1688,1560,408],[0xe6b16a4a0e6290201882a00004d,0xa6b98732448290201ac2a000321,0x451cae4a18d32c2018826a03840]),
(0x4b0a628c4c00783c038dd8,[0x306142d4671440,0x34a131d845a5c0,0x2921209a3720e0,0x1cc14a963711a0,0x8811b0e8515c0,0x2d012b44971980,0x212b531a701880,0x344952c2c038e0,0x30e61340a0b960,0x30e56882a03960],[20535,20531,20527,20523,1196,2,932,41,17,1072,29,49,33,28679,37,53,9,13,45,21,288,5,25,820,688,552,1568,1688,1432,1428,1296,912,268,1700,1556,1292,1204],[0xe6b16a4a0e6290620802a200151,0x6b16a4a0e6290620b82a200229,0x472d8749943121a50802680048c,0x4629c51b569408c708026801504,0x471d4b4998868c4508026801824,0x4531c5408e91b4cb08026802490,0x43b94b68ca84984c08026802a80,0x4514ec409cd3246b08026803840]),
(0xd00a3286460038361e0cde,[0x102b600ad30920,0x388029d8368960],[16439,20531,20527,20523,1196,804,692,18,41,53,49,10,21,424,45,13,29,5,2,28679,25,904,800,37,1552,1424,1288],[0xb639a220c09320a70a827602015]),
(0x2a00a628c4c00787c039df8,[0x2da76380611420,0x102b600ad30920,0x1949415cd23060,0xd89710ad428c0],[16439,20531,20523,24623,564,14,22,41,812,49,17,6,2,25,308,28711,33,9,45,820,37,29,1428,53],[0xd5b98848d473088101422602029]),
(0x460703801604f071f83dc0,[0x8036ad4c0b8c0,0x8cc08dae02960,0x212b531a701880],[16439,16435,16431,20523,940,432,45,692,53,1064,49,800,25,29,1200,6,24587,21,9,41,28691,13,24579],[])]

set_option maxRecDepth 9999 in
private def da_14_7 : Ds := [
(0x70008c08799ecff00003fc0,[0x4e634233a0c0,0x31ae10cc00a0e0,0x212b531a701880],[16439,16415,26,20531,1204,1060,29,1432,53,692,18,33,49,21,32811,13,24591,10,2,24583,45],[]),
(0xa807038013047270ec61f8,[0x44e2b4065a980,0x212b531a701880],[16439,16435,16431,20523,940,796,45,560,14,49,53,668,41,25,1172,17,21,9,28707,24587,6,24579],[]),
(0x60c0703801604f0f1f83fc0,[0xdac12d4e09800,0xdab130ce0a800,0x296d1882c038c0,0x198d1046e52c00,0xc4e004cc6ad40,0x296d6186410020],[20535,20531,948,1328,1436,18,10,6,2,24591,29,25,1064,920,33,13,800,1204,812,53,32791,940,49],[0xe6b16a4a0e6290620802a400550,0xb734ec428c92906208025602540]),
(0x1cc2cc207980c0c01e7bfc0,[0x25434380511020,0x92c4354303820,0xc0e0a9a962040,0x212b531a701880,0x25c25200419420,0x5cd500491a180],[20523,20519,34,24631,1460,26,18,10,6,2,24591,37,21,1296,13,680,1440,1560,944,49,1576,1328],[0xd3a12e314835304102c25200711,0xb539ac4a0e6290620802a600730]),
(0x3383381806001f1f3effc00,[0x100e08d4d5b040,0x100e08d8b129a0,0xd6c1354e09000,0x212b531a701880],[20527,42,24631,50,1200,34,45,2,6,10,14,552,936,26,53,17],[]),
(0x1f81c7f8f80000003effc00,[0x88a1852e43400,0x112d40c4e0a800,0x28cd4b0e102080],[16427,38,34,24595,14,10,6,2,28727,928,26,36915,17],[]),
(0x1624c2604610fc01e3bdc0,[0x40e4316a1b440,0x40e68d8b52040,0x218e52c6013420,0x44c4346e02d40,0x212b531a701880,0x86d0218a0b960],[16439,20531,20527,20523,1196,1064,6,2,45,24587,37,41,53,948,9,20495,21,29,25,780,17,672,544,33],[]),
(0x14e4c2604610fc01e63f00,[0xc2d0296e13100,0x5ae1016c42860,0xc4862d4e03420,0x218b0b40a13860,0x86e52d880b400,0x296e6202d18800,0x35606094549d00,0x2d441380d08d00,0x5a01a18a13960],[20535,20531,20527,20523,1196,10,2,20487,53,5,49,768,25,1076,17,672,45,176,936,41,33,172,13,24591],[]),
(0x5624c2604610f801e3bdc0,[0x80e08dab52180,0x82c4346b03940,0xdcb6204a09800,0x218b5380610c20,0x82862d4e03460,0x296e0310113460,0xda862d4012420,0x310d1b80a11820],[20535,20531,20527,816,1304,6,2,24587,25,49,33,41,400,1196,780,1064,800,408,13,672,432,936,1460,53],[]),
(0x1502702185010f301e7bfc0,[0xd0d1316e0a800,0x29a36380509040,0x1cc435411ac40,0x212b531a701880,0x86862d4d03820],[16439,20531,20527,812,436,10,6,2,18,21,13,692,24611,25,41,948,20523,33,49,1196,29,1460],[]),
(0x14c24c2604010fc01e7bfc0,[0x21c05a82519040,0x9880ad4e03460,0x102b600ad30920,0xc2d4316a13800],[16427,20535,1460,1196,424,10,6,2,41,26,18,13,29,28703,21,49,28695,53,45,33,37,20531,1424],[]),
(0x15424c2604410f801e7bfc0,[0xd4b1350e0b000,0xd4d12d8e0a000,0xd6a1310e0b400,0x58b1a1ae02840,0x1cc5a9a21a020,0x116332009285a0],[20535,20531,20527,816,1048,10,6,2,24591,25,948,29,49,1196,672,21,13,556,936,692,1200,45,552,800,37,17],[]),
(0x2a02462304310760f039df8,[0x40e4316a134e0,0x116332009285a0,0x94b69dc143000,0x35c86284609400],[16439,20531,20523,20515,1200,308,6,2,22,33,14,41,25,17,544,9,49,28699,45,1300,1036,29,24623,564,808],[]),
(0x29827020c58107184e3e1f8,[0x40e2b56c12900,0x40e4316a134a0,0x35c05310309040,0x35c86284301020,0x218b6944a08c00,0x94b6942c43800],[20535,20531,20523,20515,1200,14,2,6,24587,33,21,17,41,676,25,948,1292,552,45,800,9,24623,53,300,1556],[]),
(0x50c0f038798030301e7bfc0,[0x80e0a58d1a140,0x25ca6a02619c40,0xd0e4b1a00a840,0x1cd4b1020a860,0x5cc400491b540,0x212b531a701880],[20535,20523,1460,1192,34,26,18,10,6,2,24591,13,1176,680,37,29,928,1296,24627,49],[]),
(0x68004c2604610fc01e7bfc0,[0x296d10d0e0b000,0x2da24386409400,0x1cd5a82313100,0x356a7204519020,0x212b531a701880,0x14b0a18e13460],[16439,20531,692,18,1040,944,26,33,10,6,2,21,24591,29,13,49,20527,948,1304,1424,32807],[]),
(0x1c033008781ecf306183fc0,[0xd0d1198e09c00,0x8261a1ac3b800,0x350e184e033040,0x212b531a701880],[16439,20531,20515,1460,940,26,18,29,692,49,1304,33,1060,10,6,24591,41,2,45,37,32807,1064],[]),
(0x18636000f80f8760c0ffc00,[0x50e3b04023460,0x218e01c43091a0,0x90c38da40b800,0x21872346e08800,0x212b531a701880],[20535,20531,20515,30,1436,22,14,560,33,6,2,1292,17,24587,41,1164,32795,53,1588],[]),
(0x1e03601300c01f1f3effc00,[0x8801b54c5b820,0xc0e0896d23140,0xd6c1114e0b400,0xd8b129a103880,0x212b531a701880],[20535,20531,20527,1200,1316,30,22,14,10,6,2,820,1068,17,552,49,45],[]),
(0x7000f01879e030301e7bfc0,[0x92c40c0d0b940,0x82d50d0e4b000,0x523431cd10140,0x25c36a04709800,0x212b531a701880,0x250a6b80611c60],[16439,20519,34,24627,928,26,18,37,688,10,6,2,29,436,1448,13,1328],[]),
(0x7c0007c0f9c0e0e03effc00,[0x112d40c4e0a800,0x4692094d03900,0x212b531a701880,0x100e0a9a81a440],[20523,38,34,24631,1568,46,26,22,41,948,14,10,6,2,49,564,17],[]),
(0x8b0a63302310087c038dd8,[0x44e0352c52ce0,0x40e52d2d3b040,0x29c76242501840,0x2d2c3b84408c00,0x29696882e3b000,0x102b600ad30920,0x44d71d8902960,0x29c7625a509800,0x9ca5a58301c20,0x2921730e611400,0x2d283b460205c0,0x118740da671560,0x2cc041d8470da0],[20535,20531,20527,20523,556,2,24583,45,41,53,25,17,37,912,29,13,816,49,21,9,300,5,164,648,1172,428,1332,688],[]),
(0x8c0e0306126031fc0fbc00,[0x1c2690ec0ac60,0x212b531a701880,0x11ae61c201ac40,0x40b191a261dc0],[16439,16435,20527,20511,1328,556,49,820,53,13,1076,41,432,10,45,25,2,24583,33,29,5,24615],[]),
(0x618081cc3bcf980000c61f8,[0x212e09ccd28040,0x212b531a701880],[16419,30,20535,20507,22,1556,1204,33,540,14,25,53,17,28719,37,32811,6,49,24587,45,2,9],[]),
(0x1500e03181064333186331e,[0x5872ac8e034c0,0x1566091cc034e0,0x212b531a701880],[16439,16435,20527,20511,1328,808,49,436,10,53,21,18,45,680,13,29,1168,25,5,28707,24583,2],[]),
(0x6060e033010e076730c61f8,[0x1829128ee2b1a0,0x1d8e0356511820,0x8ab31d8e0b400,0x8c02adae0b0e0,0x212b531a701880],[20535,20531,1076,816,22,14,6,2,24587,25,37,808,32787,29,1328,1172,20511,1436,53,49,9,1700],[]),
(0x950c336001e03c36103ec0,[0x1d6a099a360800,0x2ccd1306e09000,0x46c134cb038e0,0x1d6e019a208d80,0x344c1b80b0a0e0,0x1c090a84c335c0,0xc29020cd72c40,0x1dc26982c1a800,0x2cee0202568860],[20535,20531,20527,20511,556,2,24583,45,49,29,17,9,436,25,37,1164,41,33,13,53,5,1308,21,536,560,1304,1032,520,1552,816,300,932],[0xe6b16a4a0e6290620802a801811]),
(0x630003d8679803036183fc0,[0x1dae1190018520,0x19ab19c490a000,0xd20404ee33440,0x1d013380c1a440,0x1c4b1b82832400],[20535,20519,34,20511,26,18,692,29,10,2,37,5,152,21,53,1176,1560,24591,49,13,928,45,180,24623,1664],[]),
(0x1430c0f600060cc06183fc0,[0x1d661b44e0b000,0xceb3204e0a800,0x1c2c0284e1a4c0,0x4e832c6e13400,0x46d124ee32000,0x102b600ad30920,0x82a030cb3b860,0x184d1a42e3a800],[20535,20531,20527,20523,180,2,26,18,5,10,936,53,45,29,13,21,680,49,41,20495,1152],[]),
(0x1c0ef00079980c0c6183fc0,[0xec3286812420,0x194349dcb02020,0x1c0d0b8491a0c0,0x202502dc651d20,0x1a8184cc3b840,0x1d424980e0ad00,0x380b094ea43120],[20519,34,20511,26,20487,2,18,10,37,28695,29,5,21,28687,53,49,1432,940,1152,45,41,24619,948],[]),
(0x6140c0f06066303c7f78000,[0x346e120aa0a400,0x90548dae0a800,0x6b120ad22420,0x589201c512c60,0x6b1208973420,0x545481a81b840,0x342e028a91a040,0x380a09c6b6a120],[20535,20519,20495,10,20487,2,13,5,24627,37,1024,49,41,25,45,33,1288,24623,29,53,1176,784,692,432,172,1684,804,24595,1692,1408],[0xd7316a4a0a4080e61882a800245]),
(0x60c0c0f6001e0ccc6183fc0,[0x190249dae0a800,0xcc13adae03040,0x469120ce6ac00,0x1da33384902820,0x1d036982912800,0x182c0386d124e0,0x1d03699ca02420,0x244e02826690e0],[20535,20519,20511,26,20487,2,18,10,29,5,24591,37,41,172,676,944,1304,932,24623,49,1560,24611,13],[])]

set_option maxRecDepth 9999 in
private def da_14_8 : Ds := [
(0x230b83c004e0758203e1d8,[0x34eb4182a024a0,0x1c76890c0aca0,0x40e2b0ed42c40,0x2e42ced2b040,0x1da22b80642420,0xda72392b33140],[16439,20531,20527,20515,812,920,2,412,49,180,53,33,41,21,45,25,5,37,17,392],[]),
(0x830b83c004e0358303e1d8,[0x9ae015870a160,0x35606094549d00,0x35cc3ad0609400,0x21cd1158702420,0x9ab4398501c20,0x50d12cec2b800],[16439,20531,20527,20515,812,304,2,1332,25,29,41,24583,53,45,33,49,684,21,17,5,24615,20511,37],[]),
(0xa30b83c004e0358203e1d8,[0x50e02ced2b040,0x30eb4344e0a800,0x21cd1158702420,0x21cc289a909c00,0x15875a04e0b400,0x21676140d11020,0x1c75a0ac13420,0x1c76144b0b500,0x14090990d3adc0,0x2d0e134242b000],[20535,20531,20527,20515,812,2,24583,45,21,25,29,304,33,53,41,13,1160,37,9,896,5,692,684,156,28691,1308,412,676,796,292,788,1332,1704],[]),
(0x780021c33a307867f0001f8,[0x19aa2b80410c20,0x8c929d4e0b400,0x8a7325aa0b800,0xc72a5aa13020,0x19ca6944408c00,0x38a83358220460,0x342410dc029cc0,0x80e29cc96a820,0x40e5352539840],[20535,20523,1076,808,22,14,6,2,24587,41,25,49,28691,33,53,9,17,816,1576,1556,45,1572],[0xe6b16a4a0e4198a20802aa00c88]),
(0xca0b83c004e0750303c1f8,[0x2cec2b4460b800,0x30eb4344e02820,0x21676144e08c00,0x2cec2b5c610020,0x35606094549d00,0x25cd19c8831540,0x11c83312d1ad40,0x394b4948831c60,0x38cc4a08751460,0x386d49c88514c0,0x394522d2d33060,0x38672352c52cc0,0x38c82312d52c60],[20535,20531,20527,20515,820,6,2,24587,25,13,45,21,432,920,33,41,49,29,37,9,17,53,1312,684,788,1308,28711,1332,1704,1548,948,932,1552],[0x470dac5a928398a20802aa002e0,0x41b9ac5a545399020802aa00328,0x972da5620ca3906208029c003a0,0x46b8685a4e5519820802aa00780,0x4524ec338656ad020802aa01818,0x44a8ec30dc86aca20802aa02850,0x43a548339a51ad820802aa03410,0x931d0a235c55b06208029c03810]),
(0x1340b83c0046134c181b31e,[0x40e2b0ed42c80,0x11a76150e02c20,0x48e034ec42ca0,0x358572d0208c00,0x11c859d8509800,0x15c859da409800,0x15876902b00900,0x38411a1696a980,0x21cc3b48909400,0x15870a16d23800,0x2dc56348300820,0x11ae0216709580,0x3568730a300820,0x158e011a809d60],[20535,20531,20527,20515,812,10,2,33,664,21,1328,37,53,25,180,49,17,41,29,13,5,45,28687,552,1204,560,1308,1180,796],[]),
(0x2130b83c004e0758301e1d8,[0x4eb430ad13800,0x9cc3ad0509800,0x20090a8ac3b9a0,0x44d2b0ee02d00,0x8ec2ad0e09800,0x3429028ae3b100,0x20090a8ac688e0,0x20e26b80a0a4a0,0x21c23b0aa03420,0x40d138ec42ca0],[20535,20531,20515,20511,796,2,24583,49,9,29,25,664,53,37,21,1328,41,33,280,1184,5,1428,1680,1064,676,45,684,268],[0xe6b16a4a0e6290620802ac02031]),
(0x2180b83c004e0758303e1f8,[0x20ec6b80912820,0x212b531a701880,0x1cd2b0e112d00,0x15ab4384702420],[16439,20531,20515,20511,796,308,6,2,37,14,33,9,17,28691,49,41,29,1308,24623,45,564,25,21,53,1204,948],[]),
(0x21a0b83c004e0758303c1f8,[0x90b6958e09c00,0x21ac3b80a12420,0x15ab4380911c20,0x2167134ae0b000,0x8ad0b0ee02d00,0x30eb4382d02840,0x212b531a701880,0x34ac4380712420],[20535,20531,20515,20511,432,6,2,24587,37,21,33,41,49,13,1204,1328,29,652,25,53,1312,1060,796,936,24623,9,564,1064,1172,1680,556,1044],[]),
(0x6030b83c004e0758303e1d8,[0x20090a8ae6b0e0,0x14290190b3b9a0,0x14e26b8060a500,0x9ac3ad050b800,0x9ac3ad0509800,0x20090b8a23b1a0,0x1cd1050c3aca0,0x1d0669541481c0,0x346e49c88514c0,0x35c43a0c550520,0x35c43954830520],[20535,20515,20511,20503,2,24583,53,5,24627,41,25,1328,21,49,33,1428,1664,13,812,37,664,1064,268,29,1184,1680,1060,28687,564,904],[0xc5b5c44184719549080240023a0]),
(0x17839804380f180730c61f8,[0x8cd2b12703820,0x244a0acee2b4c0,0xac334e912c20,0x152831d62505c0,0x28c428dc959d00,0x1c4a0a12c338a0,0x1c0a0b8ac30920],[20519,20511,20507,22,24631,14,6,2,24587,25,45,9,33,1460,812,1044,29,41,1564,1444,1204,1192,49],[0xa49d86715a41ad020802aa00688,0xb6b90c4a8e4198a2080296006e0]),
(0x3801660cc00e7860c039df8,[0x21a93b80410c20,0x8ec42dae0a400,0x31607352509840,0x35676384601420,0x212b531a701880,0x4eb4312e03440],[16439,20515,30,24627,1308,308,6,2,22,33,25,820,9,14,17,24615,49,45,41,1324,28691,1428],[]),
(0x3800e1cc38ce1860c0c61f8,[0x25ae0050639440,0x20e96b80309040,0x250730c4509000,0x9a70a5c601500,0x25ae2a0c708040],[16439,20519,1588,1060,30,816,22,33,14,25,540,17,6,2,24587,9,41],[]),
(0xe3ce3df87e00000007bfc0,[0x25033b80611420,0x82e00d2a42ce0,0x25433a04509000,0x258e3a0a1200c0],[20519,34,30,24591,10,6,2,50,42,22,18,28699,37,13,1456,32823,25,45,1704],[0xd5a92810407330a41b820200391]),
(0x2a01e028001e0f70e07bfc0,[0x2da36384509800,0x356a6388130ca0,0x102b600ad30920],[16439,16431,1332,428,10,6,2,22,18,28699,13,25,53,45,20531,28711,33,49],[]),
(0x386219cc03c1e0070ec61f8,[0x2d464b80309040,0x1c50ada932840,0x470adaa324a0,0x19cb6944809c00,0x82e02daa324a0,0x2daa3244709400,0x430954d59920,0x86d584ca2a400,0x15ab30c4809c00,0x2daa325c101440,0x5cd580aa32440],[20527,24631,1588,812,22,38,2,6,30,14,1328,9,33,41,25,1044,17,1420,292,45,53,1572],[0x95a9c41b1a8398a20801f8008e0,0xe6b1662a9241a0e20802ae008e8,0xb6b1c41a928398a20801f2009e0,0x93a1cd5b144198a208029400a98,0xc7250100c4732da522829200e09]),
(0x3e03e000781e7070e07bfc0,[0xc0e0892d3b100,0x25033b80b12820,0x1c71852c13500,0x92c434ee08c00,0x2a1892d3b100,0x98e025a809c60,0x4a0912d430e0,0xc890890d3b000,0x24833a04b0a800],[24631,50,24615,34,30,42,22,18,10,6,2,1436,37,432,45,13,53,816,1680],[0xb525ae29062081073301d200781,0xe5a8a462507334620802a600d90,0x6291cd62d4941c620801fe00f80]),
(0x2c2980c643f801306fbc00,[0x46b111ac03920,0xd270b1c023440,0x302801dae19040,0x80808dc46a580,0x212b531a701880],[16439,20531,20519,1328,420,10,2,13,24583,37,33,1076,20499,53,1424,41,21,904,49,29,820,412,5],[]),
(0x500e83078660c0cc061b31e,[0x116c4950e0b400,0x11c963427418a0,0x34c83a58220ca0,0x208e2ad890b400,0x192c69ca3209c0,0x15487100661c20,0x8a2ad8972020,0x38c8385aa2b080],[20535,20519,20503,18,24627,26,10,420,2,21,53,5,168,37,1160,24619,664,45,29,49,33,13,24607,1680,1072,676,1280],[0xc735641054941c660142ac00055,0x7731a65a8a41892808015602330]),
(0x5302830d84678043066331e,[0x1427020ce23580,0x5ac498ab03880,0x48b299ac4b800,0x1589234ce0a000,0x116332009285a0,0x48e2ad8933400,0x3861115674a1a0],[20535,20519,20507,1076,1432,18,672,10,21,2,25,37,28687,808,24583,5,1160,53,49,904,420,796],[]),
(0x586078333b0180070ec61f8,[0x92d504ae030c0,0x19c02b54811c20,0x8ae331aa02420,0x29a9330ae08800,0x28cd4b0e102080,0x38622198851d20,0x25ac2a84e09800],[20523,38,20507,22,24631,30,14,548,41,6,2,17,308,1044,25,796,804,24627,9,49],[]),
(0x1c030e08380e3fc07ff8000,[0x21ae080ac20860,0x8ad2306e0a000,0x144b08dc06a080,0x150b7354118880,0x212b531a701880],[16439,20515,1460,1568,684,18,14,26,21,948,49,1292,45,6,24587,9,32807,1064,24579],[]),
(0x541c0087866cc80671b300,[0x34832b80b0a580,0x465111a803980,0x35606094549d00,0x39403b0666ac40],[16439,16435,20515,1460,416,10,136,2,45,13,5,53,812,49,1204,1316,21,37,17,688,28703,41],[]),
(0x14d80c87a60ccc06703300,[0xc070b14e32040,0x2827034ce1a440,0x19a03b84b1b140,0x31483b86b69840,0x2064115cc0b400,0x286b124e1701a0,0x212b531a701880,0x382702c6931140],[20535,20531,20523,1072,1448,10,416,2,49,5,13,136,33,45,384,53,640,21,768,17,536,148,28703,1204,1700,29],[]),
(0x15580ce1a18f0301843e80,[0x1c4a4102e030c0,0x214238cce0b400,0x21c238ccd0b000,0x1c4d0302641060,0x21423a4ce0b400,0x186a11dc80b000,0x31423accd215c0,0x29802b8cd22ce0,0x8e930dc80b000,0x300b4106771840,0x5897010711860],[20535,20531,20523,1072,1448,928,41,33,156,1,29,772,49,25,9,5,12,28695,17,45,24591,13,53,272,948,21,808,1692],[0x26116e0b5491980541c2ac011c0,0xe6b16a4a0e6290620802b002182]),
(0xcc180ce1a18c0001863fc0,[0x8e930c0d43020,0x15a8710ca3ad80,0x1d2d519c409400,0x20220312771860,0x390a0342230ce0],[16419,20535,1460,1324,1568,432,10,33,26,29,936,13,18,5,152,37,2,21,1040],[]),
(0x130dc31f806003031863fc0,[0x186551d0170120,0x8eb30d490a000,0x1daa2990e23120,0x258a2a1cd390c0,0x28c238c0972020],[20523,20519,34,20511,26,18,10,2,24591,37,29,13,5,28695,152,53,49,416,24631,45,41,928,1588,1192,1176,21,136],[0xb7354c290e64a062080156007c0,0xe6b16a4a0e6290620802b200c30]),
(0x454180c87a60cc80671b300,[0x5ae0214919440,0x15486900e4ac20,0x4691154e6a000,0x88d40cac01820,0xd61389c6531a0,0x29813346712dc0,0x1c76844552460],[20535,20523,20515,1460,416,10,2,136,13,5,45,33,1580,688,53,49,808,17,144,37,536,1448,41,29,436,1184,1684,432,1672,1544],[]),
(0x454180ce1a60cc0c610331e,[0x19ac52060104e0,0x4a649c8e43400,0x34cb3b84050460,0x1c43a4cd42820,0x19ac5384038460,0x50d228ae49800,0x50a234ce49400],[20535,20523,20511,20507,692,10,2,5,20487,53,25,21,28687,49,45,17,13,41,37,168,33,1052,180,24623,556,152,29,1304,784,1684],[]),
(0x614180c87a60ccc0671b300,[0x4691154e6a000,0x465125aa43800,0x34651390a09c00,0x34451a40742820,0x4ae4288d00920,0xc0c09d0d129c0,0x5c4680aa48d00,0x20046b023289c0,0x5a27106901500],[20535,20523,20515,1448,416,10,2,136,13,5,17,49,1556,33,24599,1192,53,41,432,1692,536,1684,28699,37,948,25,784],[])]

set_option maxRecDepth 9999 in
private def da_14_9 : Ds := [
(0x301ce1d0c3c0601830ffc00,[0x8ea4116e0a400,0x52e02c8851c40,0x21c959c4609400,0x80b4b8e440c20,0x250438c4d09400,0x9a1481c339100],[20527,20519,1580,1060,30,22,14,6,2,284,9,33,32795,53,37,1692,1076,24619,49,564,41,25,1676],[]),
(0x60a0e0303930181fc0fdc00,[0x82961d4400da0,0x9a30b0ea23800,0x35c451c490a000,0x1d434b8080b440,0x11cd61c4b08c00,0x5471112e6b000,0x2c3a88d1a440,0x1c36b0e112880,0x1d8d1a48203820],[20535,20531,6,2,9,37,296,304,29,49,1052,41,53,17],[]),
(0x854f0321918080f6183e80,[0x1d861340b0b860,0x94708d2c038c0,0x4693a84d33800,0x18034b44e3a820,0x30e40ac0d10dc0,0x212b531a701880,0x9a9181c1330e0,0x1c34b0ca11020,0x2848014c44b1c0,0x1d89199cd00440],[20535,20531,20523,20519,932,1436,49,53,164,41,5,37,1052,29,800,9,25,16,1,300,776,13,28,1172,520,1704,1284],[0xe6b16a4a0e6290620802b403402,0xe6b16a4a0e6290620802b603420]),
(0x950f0321918080f6103ec0,[0x1c608d2c134e0,0x94708d2c038c0,0x4c34b44a3b800,0x1d891b84d0ac00,0x19871246e09000,0x344a1b8070ad80,0x212b531a701880,0x18040894371d20,0x392332c243a040,0xdc661c4d0ac00,0x16a185c269d80],[20535,20531,20523,20519,932,2,20487,5,53,49,41,33,1052,29,37,800,25,17,45,9,536,272,13,780,21,1416,164,1332,688,1704,1304,1664],[]),
(0xa50f0321918080f4183ec0,[0x30ed1286909000,0x94708d2c038c0,0x34ec3286803820,0x4d3a86933820,0x30ed1386b09000,0xc2e02ccd130e0,0x523330ee02840,0x19c76a46a02020,0x569181cc3b440,0xdc1134ec02cc0,0x102304ea4b5c0],[20535,20531,20523,20519,1460,2,168,5,37,29,45,53,33,49,41,17,9,25,13,21,156,176,1160,1688,676,1436,1416,1076],[]),
(0x1540f03219403023186331e,[0x4cd230ee2a800,0x19c5490080a8e0,0xaa3a48e0b4c0,0x11a661cae0ac00,0x30ea2b88d0ac00,0x1ccd224ae0a000,0x112c3082801d40,0x25866a82370800,0x11a02b8cc0ace0],[20535,20531,20523,948,1436,10,2,168,5,29,53,45,28687,41,17,37,1152,33,13,25,49,560,21,804,1052,180,1552],[]),
(0x4054f03219180c0f6183e80,[0x503481aa338e0,0x1d4248cce0b400,0x244d0202e390c0,0x28e46810129920,0x4ec338491b400,0x182e034493a860,0x28e5311ae48100,0x1a2330ee1a820,0x1d43489a0090c0,0x4693a84d33800,0x194249dcd0a000],[20535,20523,20519,20511,1576,1052,41,29,176,53,1,37,776,5,28695,49,16,9,25,808,36,24623,1280,1676,896,33,1460,1328,1708],[]),
(0x500cf03219180c0f6183fc0,[0xd2b309c0684e0,0xc2d02cce3b040,0x1c080b5c3488c0,0x469128ee33000,0x5ac301c71a440,0x116332009285a0,0x1cd08923330e0,0x9c9181ac304e0],[20535,20519,20511,20507,18,28695,10,2,53,37,24591,13,25,21,5,164,41,1152,24623,45,33,1672,1052,29,928,1048,820,24627,800,49,688,940,1700],[0xc73567310402a8694042b000055,0xa73567310402b1230a02b000095]),
(0x5050f0326106030f6183ec0,[0x1da2338091a020,0xc090a8ec33840,0x1d860b44e1ac00,0x186d1202a3a400,0x1ccb135c30a400,0x1dc26812b30460,0x1d404b44e1a0c0,0xd00309aa4b8e0,0x344b1b8e909800,0xdcd1012c384c0,0x9ac3b8061a420],[20535,20519,20511,20507,2,24583,37,13,53,20491,41,692,33,9,29,432,49,1052,24627,5,940,45,25,272,904,932,1292,808],[]),
(0x700003c78660c3c31863fc0,[0x1480b56719840,0x9661b5490a000,0x29ab0384709860,0x1cb6a82619c40,0x9ca6ac690a000,0x960735480a460,0x48b6a86711800,0xc8a6ac490a000],[16439,24627,436,10,944,26,34,2,18,1204,13,24619,37,5,29,152,1580,21,49,1576],[0x1701ac5a928188e62901da0200f,0xc7354b29128398201881f4020c3,0x869dc662969188a408028e02170,0xc7356a4a0a4398620801f40230c]),
(0x600d03078660c3c31863fc0,[0xd8d589c048500,0xd8a708095a020,0x5ab7014719840,0x1ac5048230ce0,0x5ac501c238cc0,0x38451b1a140120,0xd8a589c80a400,0x5ab501c719840],[20535,20531,1332,1200,34,26,2,18,10,936,13,53,37,29,416,5,49,152,41,21,45,1568,948,1688,28695,1672,1536],[0xa694c46392b080e810c28800145,0xe6b16a4a0e6290620802b800c30,0x10398d4a16a188a43981de01803,0x1701ac5a928188e62901de0240c]),
(0x30c303c60600c3c31863fc0,[0x196d51c4509000,0x214d5a40519040,0x39004a84559060,0x1cb6a84619c20,0x5427356601c60,0x9ca6ac090a060],[20535,20527,948,26,1196,34,18,2,10,29,152,37,13,21,53,45,288,41,424,5,1424,172,1408,49,1204],[0xe62daa4a020188a43982b80140c,0xd7316a4a0e6290620802b801803]),
(0x20cf03c60660c3c31863300,[0x4a3229c701960,0x12a4046511160,0x2c280248228dc0,0x144c5992120100],[20527,20503,18,20487,2,34,24615,5,26,10,21,37,13,24607,29,53,384,41,672,28723,144,45,136,948,1688,49,1168],[0x7331cd290620816a4a01b800833,0xa5b5cc188a44a0203982b201c00]),
(0x3800e60cc03e60070effc00,[0x25a21b80821c20,0xc271200e225a0,0x352c20c4809c00,0x35212380811c60],[16439,20519,1588,1060,30,304,6,2,33,9,22,25,28699,14,49,53,24595,17,1692,1076],[]),
(0x3c00b306601e30f0061bfc0,[0x25a81380719820,0x46b1312e43400,0x9c86a40719820,0x44b1b120435c0,0xd6e4b50201820,0x212b531a701880,0x3525191c2380c0,0x11c22a5aa32ce0,0xc2601d0d13920],[20535,20519,1588,932,26,18,2,10,176,37,5,49,29,28695,41,45,1176,13,24591,53,1196,180,1312,24611,33,1424,684],[0xa7358b424a4398201881fa03003]),
(0x2cc0b306661e00c0061bfc0,[0x190d49c0511060,0x9c04b50619c20,0x9c86a46709800,0x312a4396128080,0x246b1102741800,0xc2601d0e13520],[16423,20515,24631,1588,932,26,18,10,2,21,672,33,13,164,29,5,28715,45,1176,1552],[0xb73589520a4188e60801ce00b03]),
(0x466201f3033198070effc00,[0x2c8d1b80811c20,0x354b4b80611420,0x27131691a880,0x3826131a450d20,0x11ae58c4809c00,0x354b49c4609400,0x2c4809dcd18080,0x296e6a44609400,0x34060b8ab48940,0x10ae1ad81400e0,0x3446095cb50120,0x2c8d1944809c00,0x28ee4b581280c0,0x38280316a22460,0xd692304809c00,0x2d2e011a311c20,0x1c71048a5b460],[24631,24627,1460,38,1328,30,22,2,6,14,1068,9,49,292,41,1548,17,1572,33,512,25,1152,796,53,45,1436,1684],[0x831da1010ab4b143138290000a9,0x762d4d718a41a1220801c80020f,0x869ccc52d2428403138290002a1,0xb7250523583104073281d600899,0x5735841ad4941cc208020200998,0x93a1c4198ac53562080296009a8,0xd639652250730c4a0801f40101b,0xb725062906c51da2080252011a8,0x37358b51487325020802a6011e0,0x9618ad70c8a41d62080258012a8,0xb425c76b144198a2080252012e0,0xd5b98311cc94148a0801f401603,0x9720ed5b14629062080296022e0,0xb425c100c4d614873281d602621,0x5635c73250b5106208020202660,0x6715ac590683a9220801ee02807,0xa4adc41a0ec698a20801fc02820,0xa4a1c31040c69cc522c1ce02821,0xa72d262b1a8390620801fc02880,0xa72127331a100c4522c1ce02881,0xb71da62a548610620802ae028a0,0xe6b1652292838c410182ba028a1]),
(0x2c01f026000e073871c1df8,[0x2da96386128880,0x102b600ad30920,0x35666380408c40],[16439,20527,1332,300,6,2,26,24607,41,18,14,29,9,21,28695,932,49,24627,1664,24615,37,33,308],[]),
(0x2c61a624000e0787c0ffc00,[0x8d1b0e80ac40,0x35676380609440,0x1c8d1b80a12420,0x2c861b122401c0,0x88d1b0eb081c0],[16431,20499,14,24631,1332,300,6,2,37,22,17,25,9,28699,45,1036,33,49,812,53,41,29,1072,1180],[]),
(0x42638003383fe01f0ec6000,[0x1c96348511820,0xcc92904c09c00,0x80e0b1a428cc0,0x5890386511880,0x1841392519820,0x152c7180a0b440],[20535,20531,1460,20507,22,14,6,2,276,25,9,29,24595,17,916,49,796,908,33,1072,768,1316,41,53,45],[]),
(0x2c31800fc278c738663000,[0x44919984039a0,0x30ad20d2e01c20,0xc8a634e010500,0x31cd2092309c00,0x586711a248c00],[16439,20531,20499,1460,400,10,2,136,13,5,940,41,668,53,24619,45,21,1200,37,29,28707,17,33],[]),
(0x2a831800fc0f18678ec6000,[0x8891998e0b400,0x10cc68c4a0a000,0xdca634e220500,0x40413869619a0,0x112d60c4e09c00,0x38891944a09c00],[20535,20531,20499,14,20491,6,2,9,17,41,29,24619,512,1200,932,21,820,540,1292,33,944,28707,916,53,49,1704,1300,272],[]),
(0x32831800fc0f98678ec6000,[0x86921981039a0,0x82e0348919980,0x11cd60c4809c00,0x5a5038cc11120,0x40311989215a0,0x186135c309120,0x82370089619a0,0x44e034a34b0c0,0x403135c662480,0x826634a349000],[20535,20531,20499,14,20491,6,2,9,28715,268,17,1200,1564,944,49,808,276,1304,53,37,552,1292],[]),
(0x60c0c3e07f8030307ff8000,[0x92a415a303820,0x40e1292469460,0xca82344e0a800,0x35c34a04709800,0x5054a80313480],[20535,20519,34,20495,10,6,2,26,18,13,24599,416,37,948,45,1440,1196,24619,29,1576,49,1424],[]),
(0x4a0306033c0f601f3ec6000,[0x1c30b52521840,0xcc92904d0a800,0x38041282669460],[16439,20507,22,20491,6,2,14,24595,25,9,41,1076,24615,45,29,932,17,276,49,33],[]),
(0x4b0303039c87304f1e03300,[0x4a920d8e33400,0x112d3144c09c00,0x18a3224070b1c0,0x40c699c220ca0],[20535,20507,920,180,2,18,10,20503,21,5,24591,144,53,13,1680,45,37,49,692,33,41,1288,29,640,25,1072,776],[]),
(0x598061f0fb01801830ffc00,[0x128535c311020,0x1d4d4a04609400,0xd4d4b80c11020,0xc2c011c24b540,0x46e0094d21d20],[20523,38,20491,6,2,30,24611,22,14,9,41,28699,33,25,292,284,1300,24595,17,1280,1548,49,1460],[]),
(0x331832c6087b0430783fc0,[0x2dc66b12509000,0x184b1b1270b800,0x40e12c6c4b4c0,0x258258dae09800,0x38451b4e950500,0xd89708070a0c0,0x38451b4e040540,0x1065134e940140,0xda67080a4a020,0x44e1ad2d030c0,0x20a3209cd530e0,0x19a3589c00b120,0x2d89734c409400,0x11c02a16a69d80,0x106513141400e0],[20535,20531,24623,24619,816,18,10,2,1076,49,416,5,13,53,180,29,41,920,1032,1316,33,21,1664,1704,45,1536,1700,684,25,1204,1696,1424,136],[0xe6b16a4a0e6188202902bc0010d,0x451dac495661882043826003101,0xe6b16a4a0e6290620802be03103,0x921d8d321c35142012c21c03111,0x93a98d42dc6188a408024c03130,0x7735885a926188a40801ec03803,0x921d0d331c35142012c24003811,0x24298d4adc73142020c29603830]),
(0x2b19823c00f986786001d8,[0x1cc82b14220060,0x34ab3312e09000,0x2cad1312e09c00,0x19c26952a09000,0x9cb2b12309c00,0x19897142410c00,0x44e034ab4b0c0,0x9c96156708c00,0x40e32cac13520,0x38a83346150080,0x158a418e018480,0x1da240d6a71180],[20535,20531,20507,20503,916,2,24583,53,49,9,13,284,25,5,29,21,564,41,17,33,148,940,45,176,1316,784,37,1688,268,1712,640],[0xe6b16a4a0e6290620802c003011])]

set_option maxRecDepth 9999 in
private def da_14_10 : Ds := [
(0x41e181fcc0c06067ce001f8,[0x154b4984408c00,0x38aa3244400c20,0x38a83258218480,0x354b4b80811c20,0x8d188e651520,0x34080b8eb48940],[20523,38,24631,24603,22,30,14,532,6,2,17,41,292,25,548,28723,9,780,49,1152,53,33,1292,1708,1692,276],[0xd73127304031214b2901ce0060b,0x5735841ad4941cc20802c201860,0xe6b1673292520c410202c402681,0x57358b5250419cc20802c602780]),
(0x4301832c6087b0430783fc0,[0x186b1312e09c00,0x34e94394511060,0x2d89734c509000,0x212b531a701880,0x44e1ad2d030c0,0xc466b8084a820],[16439,20495,10,24627,24623,1032,13,18,684,2,21,5,41,24583,45,33,692,53,796,904,49,29,436,37,25,24619,176,24615,1316,1424],[0xa21dac4acae188204182600210d]),
(0x420d832c6087b0438183fc0,[0xc0d0a8ce11d20,0x6b1312831c20,0x1dac5388328900,0x242a034eb11860,0xd6a309c068520,0x86d3a50070540,0x380d0984b1b120,0x9c41a50668540,0xc8e12500519a0],[20535,20511,1460,412,10,18,2,684,13,53,136,29,5,45,21,1032,49,33,896,816,41,1192,1688,37,1072],[]),
(0x42c1c02f00266c0c1898f1e,[0x4ed22d0e03120,0x52c42cee23400,0x1dc96202521800,0x2588234eb08800,0x34eb438064a820,0x1dc04312509880,0x35c85b12208c00,0x39033b4a9500c0,0x38e343144284c0,0x1c75a18d0a480],[20535,20531,1076,944,10,28687,2,33,24583,53,5,29,49,25,1416,800,13,41,21,45,1308,1044,37,920,1192,816,656,24595,17,820,936,1316,556],[]),
(0x63018c21e0878c73666001e,[0x11a62b12208c00,0x11a62b92208c00,0x242a039a622ca0,0x34882b94118040,0x28491b9a821ca0,0x34882b84150060,0x38872b14111860,0x1c9099ac22ca0,0x14866b8020a920],[20535,20503,18,24627,21,10,2,13,5,49,648,180,664,53,1664,176,400,41,1316,37,1440,1536,25,1076,1192],[0x449d0d328ab0818e10c24002035,0x7719ac5a928290620802c402630]),
(0x30e23e003f803f3f0e38000,[0x15aa1904709800,0x14801b94609c40,0x288c1b80512c20,0x38892b562384c0,0x8240386d2b140,0x10a070c4652c20,0x2cea338682a480],[20503,18,14,24631,21,34,26,6,2,29,9,664,53,1664,49,45,308,1448,908,1688,1568],[0x8531a93156e1040419c29600079,0xb539ac4a0e6290620802c600c38]),
(0x2c09b236427801f1e98c00,[0x44b1b124039a0,0xc26015ae11120,0x6b1312a0b480,0x244b1b80521820,0xd66089c0491a0],[16439,20519,20499,1332,1576,804,10,13,20495,53,49,41,2,24583,33,5,1076,45,29,21,17,532,560],[]),
(0x2b09e23c40f806786001d8,[0x18230104d4b8a0,0x24230104d2acc0,0x80309ccc2adc0,0x24cb2b80410c20,0x25422046e334a0,0x2cad1312e09c00,0x24030b8ad32c40],[20535,20519,20507,20503,916,2,24583,53,21,284,29,9,1332,13,37,41,25,640,5,564,1196,17,304,148,1436,1164,1304,1680,45,268,1704],[]),
(0xac09b236427001f1e98c00,[0x246b11c2621400,0x40e2352c1ac40,0xc050988e13520,0xce12892a219c0,0x46b1312e23400,0x18884a9c228ce0,0x25413104e19ca0],[20535,20519,932,436,10,2,24583,13,29,17,520,21,53,5,41,49,33,912,45,532,1288,25,1328,37,1444,1688,400],[]),
(0x2a009e23c40f0067ce001f8,[0x15ca4b48230460,0x8cc2adae0a400,0x352c3144408c00,0x19896944e0a800],[16439,20519,1588,1328,548,14,22,6,2,17,304,25,33,20507,9,29,564,37],[]),
(0x2b008f21e4870073666001e,[0x10ac4b4c200c20,0xca821dae52440,0x11c66a4a308800,0x48b2b12e034c0,0x34a82394110060],[20535,20519,1588,1328,18,20503,10,2,21,420,49,41,29,5,784,37,13,1664,180,1160,680,664,1296,53,45,33,25,1440],[]),
(0x2a809e22c40f001f3e39c00,[0x88b1b12e0b400,0xdca4b4a1208c0,0x86c22da903820,0xdc56a541208c0,0x28cd4b0e102080],[20535,20519,1076,932,14,20499,6,2,41,268,21,17,33,45,1292,49,53,29,652,1564,25,804,532,37,9,1328,820,684,552,1688],[]),
(0x2e009e23c40e0067ce001f8,[0x15c06a44331020,0x15c36a54230480,0x212b531a701880,0x25a02b82331040],[16423,20535,1588,1328,292,6,2,30,22,25,28707,33,37,9,768,17,14,564,28719,41,49,45],[]),
(0x500c8f21e600c0cc679801e,[0x1448185aa23920,0x1aa484482ac80,0x346812ca771920,0x152e2290308800,0x140d08d0a23920],[20535,20523,1460,1196,26,28703,18,10,2,21,680,53,1160,420,37,13,1576,41,5,49,45,29,1696,33,24583,1444],[]),
(0x63008f21e4878073666001e,[0x15ae2254118040,0x152e234c308800,0x24ab238c308800,0x152a6b84120060,0x15a64b80320820,0x9c950da829c80,0x15a64a82320800,0x2d3388c4aca0,0x15c0234c34a820,0x24020b8862ada0,0x34a82394110060],[20535,20519,20503,18,24619,10,2,24591,21,13,5,24583,1160,1664,664,680,1444,37,53,796,28703,1068,41,1300],[]),
(0x13e23e203e003f3f0e38000,[0x11451b80711820,0x146b538c1208e0,0x1ca104ad1b080,0x11451ac4709800,0x148a1b80711820,0x1dca598a922060,0x150e190c138160],[20523,20503,18,14,24623,34,26,24607,21,6,2,24587,45,9,37,29,32807,53,41,684,1304,49,1576],[]),
(0x8c0e00b613e0f13c098c00,[0x5c469d8200d60,0x1c6b1348e0a000,0x212b531a701880],[16439,16435,16399,10,20511,1328,13,520,49,1076,17,1456,45,53,28711,41,24603,29,25,24599,5,24583,24579,33],[]),
(0x30fff00000003f3f7ff8000,[0x148b10d4e0b000,0x15cc58c4a09000,0x250730c4509000],[12335,42,24599,18,14,10,6,2,34,30,26,1192,37,28723,21],[]),
(0x4c030008fdc01fe03effc00,[0xd8a1350e09000,0xd0d1118e0a800,0xc88101cd0a980,0x94c1840e23500,0x28cd4b0e102080],[16439,16435,24619,944,26,22,14,10,6,2,24595,29,17,948,1060,560,32807],[]),
(0x49830010fbc1801f3effc00,[0x80e08d49231a0,0xc8d4880c0b940,0x58e0292413460,0x44a725a01b080,0x212b531a701880],[16435,20535,20519,1076,30,1316,37,1448,560,14,10,6,2,33,17,22,32795],[]),
(0x70000fde07803f3f7ff8000,[0x154d20c4e0ac00,0xcae009ab22820,0x35606094549d00],[16439,24623,42,1576,692,18,14,10,6,2,49,36903,36899,36895,21],[]),
(0xe03800b013e1f1fc0ffc00,[0x34ee00c2262c80,0x88d3840b1b980,0x212b531a701880,0x471918b0b5c0,0xc876804b0b980],[16439,16435,20527,1072,928,1332,53,820,22,45,29,1196,49,17,14,25,24595,10,2,6,33,41],[]),
(0x67018030007e3f3f7ff8000,[0x148010c2d63960,0x98d1902b038a0,0x212b531a701880],[16435,46,24631,1068,30,26,38,1332,49,18,14,10,6,2,33,684,21],[]),
(0x7800700e007e3f3f7ff8000,[0xca01118e5b420,0x146d6104b03820,0x212b531a701880],[20535,20531,46,1324,38,30,26,49,1076,18,14,10,6,2,692],[]),
(0x60001ffc00fe7f7ffe00000,[0x14cd20c4e0ac00,0x396d30c4509000,0x212b531a701880],[12343,24623,1332,38,34,30,22,18,14,10,6,2,820,1580,25],[]),
(0x7000e003f8fe7f7ffe00000,[0x14cd20c4e0b000,0x14cc20c4e0b400,0x212b531a701880],[16439,20531,1204,34,30,1456,42,25,22,18,820,14,10,6,1692,24579],[]),
(0x7fc7fcffbffff000000000,[0x14e33104e0a000,0x212b531a701880],[24611,30,26,22,18,14,10,6,2,41015,41011,41007,1200,1316,33],[0xe6b16a4a0e6290620800c2001ff]),
(0x3c0cc0b9d78438c066001e,[0x34aa2310308800,0x18aa2310e01c20,0x15a67102300900,0x19a45158e0a000,0x118971461100e0],[20535,20531,20503,18,53,49,21,10,2,13,5,400,144,1700,1696,45,41,436,1672,1664,180,944,37,33,816,652,644],[0xe6b16a4a0e6080a41882c800035,0x7339ac5a928290620802ca000f0,0x7719ac4a16a290620802ca00330,0xe6b16a4a0e6080a41882cc03005,0x27358b52507080c520c2ce03c00]),
(0x131e3e183e70c0c00001df8,[0x192a41c4408c00,0x1d2a7184401420],[20519,34,20511,26,37,29,18,14,6,2,21,9,1152,896,1164,664,53,676,1588,1324],[0xe6b128398a4189610282ca000c9,0xe4a1ac290e6189610282ca00309,0x87358b39949290620802d000cc0,0x862dcd524e6290620802d003300]),
(0x4300cc0b9d78438c066001e,[0x10070a4c82b5c0,0x20aa234ce0a400,0x102b600ad30920],[16439,16407,18,24627,24615,176,2,21,10,24591,5,13,53,28719,49,1324,41,45,916,796,33,25,37,29,1460],[0xd7316a4a082080a71982cc02035,0x5711286b16a398620802ca02330]),
(0x1f00f1efc00e38000001df8,[0x20e93380511020,0x18e97204a01420,0x21a77184408c00,0x212b531a701880],[16419,30,26,24631,24619,308,6,2,33,18,14,9,24599,21,41,32819,45,1456,672,24615,37],[0xe6b16a488203150419c2ce001c9,0xa4b16e6a0e6290620802d0007c0]),
(0xbc0ec0de4e60c43066001e,[0x348a2b10018440,0x15897100330820,0x24ab2380831c20,0x15a77106140040,0x18270392c22ca0,0x2069138ea2b480,0x1caa2390919840,0x24ab238c809c00,0x388a2b0e111860,0x31c66956300820,0x388b2b5230a000,0x691050d2b080,0x82700ccd2b080,0x88a2b4e018500],[20503,18,24631,10,2,21,13,5,400,640,648,29,432,180,37,1184,920,33,25,144,1696,1324,1448,1444,1308,1544,1664],[0x94296c714ed080861881b6000f4,0x1021ab53989188a43982c4002f0,0xa4a18b3b9a6080622141b600331,0x57116c6a928398620802c4003b0,0x27358b52507080c520c2d203c00])]

set_option maxRecDepth 9999 in
private def da_14_11 : Ds := [
(0x13e0fe21fe0007070e38000,[0xdc62a921208e0,0x250730c4509000],[16407,18,14,20523,24615,34,1696,21,936,26,9,6,2,308,29,45,53,37],[]),
(0x10150c26060053ac2760f1c,[0x2ce82b1c368920,0x34090a16671180,0x21c06accc22420,0x212b531a701880,0x196e5208d0b000,0x1d6e524ad1b040],[16439,16435,16431,24619,24615,168,53,1060,49,424,45,13,5,24607,556,304,29,25,820,33,21,17,48,684,37,948],[0xe6b16a4a0e6290620802d40380a,0x67358b4a8e82142018821403902,0x67358b525072906208021403a08,0x1735805a928398a41882c803b00]),
(0x60150c26060053ac2760f1c,[0x2d49730a010460,0x31a272ce818520,0x314972ce018440,0x2da2730a14a060,0xdcb3958d4a840,0x5cc2196d42800,0x9ab390662a920,0x196e5208d0b000,0x1d6e524ad1b040,0x30ae3ac604a040],[20535,20531,20527,1332,24615,168,49,45,41,40,5,53,436,13,1,37,29,25,256,21,17,9,33,1076,796,532,944,684,1184,1676,1292,1288,1668,1284,1700,1424,24607,556],[0xe6b16a4a0e6290620802d600c0a,0xe6ad8a4a0a4398620802d60140a,0x10358e20928398ab1a82cc01805,0xd6394b39928184450102d40180a,0x1735805a928398a41882cc01b00,0xd7316a4a0e6290430042d40240a,0x1681cc4a0825a8a71982cc02430,0x16b80c4a16a208a71982cc024c0,0xd5b98a4a0a4184470182d60280a,0xb6b98a4a0a4184e23002d60300a]),
(0x305308c6060053ac276421e,[0x29a272ce1180a0,0x15c75b44048460,0xdcd1158b4a8e0,0x2da47290508c00,0xdcb3a54d2b040,0x15c952ce118040,0xdca49d6d2b040,0x15c26a92138060,0x11aa41c2c32400],[20535,20527,20523,1588,2,24583,640,45,41,13,49,560,5,21,436,29,9,37,1184,920,53,272,1308,1068,1444,808,17,1676,180,1684,24615,20503],[0xe6b16a4a0e6290620802d8004a1,0xe6b14b39928290620802d800a21,0xe6b16a4a0e6290620802da020a1,0x6634ae011681282919c2c0020c1,0xe6b14b39928290620802da02221,0x6635c55a0041282919c2c002301]),
(0x309708c6060053ac276431c,[0x31497344639060,0x35667302920d00,0x35487302730c80,0x31677344849060,0x9ae1958b4a8e0,0x29c300444598a0,0x58e201ab428c0,0x29c42882758c00,0x5cd02cc542880,0x15c110c0959d40,0x154972ce010460,0x15677292010460,0x1c2090a65a140,0x82e28c0959d40,0x44e010a859940,0x212b531a701880,0x1d6e524ad1b040,0x2dcd0290520820,0x35c162cc920d00,0x100c0b5ca42cc0,0x40d7290522cc0,0xcad131ca4ace0,0x31c06acc342480,0x1d6d139851a920],[20527,20523,24631,24627,24615,808,41,428,45,17,13,53,180,256,560,796,644,49,5,25,29,21,936,37,33,920,1544,9,148,1,1444,1440,1292,24579,1552,1420,1424,1296,1676,1068,304],[0x56a4482302e5a80638c24400c13,0x6424a20b88d5a80c38c25e00c15,0xe6b16a4a0e6290620802dc00c18,0x40052742cca615cd10c2dc00c1a,0x4081275a1461b8a26b02dc00c1c,0x1480e41b8cd4304b51424000c23,0x102487699c32898a5a024000c25,0x64a045691c11814762c25e00c2a,0x54b448611c11814732c24400c2c,0xe6b16a4a0e6290620802de01418,0xe6b14b39928290620802de01818,0xa6b16e190e62a1220802de02418,0xa6b1cb398642a1220802de02818,0xe6b16a4a0e6290620802e003018]),
(0x405308c6060053ac276421e,[0x290b3148e0b400,0x212b531a701880,0x380208c8d51560],[16439,16431,16427,20503,24615,808,41,428,45,552,53,13,948,25,29,28723,2,148,5,33,37,17,24611,21],[0x87358b524e62906208026202c28]),
(0x5030a827060058873039dd8,[0x9ac4a96509c00,0x2d496380311020,0x29a3730a130080,0x94972cec00c20,0x9ac4a96e09c00,0x156741923691c0,0x2d496344e09000,0x314872cc220460],[20535,20531,20527,20523,680,2,176,53,45,21,5,41,404,17,49,268,564,33,13,29,25,796,1060,1536,1568,9,676,1688,1424,37,556,552,392,920,1420,1460,1680],[0xe6b16a4a0e6290620802e202051,0xa6b98b398a1020821a42da02811]),
(0x11110c241e00639cc0c30de,[0x2ce81a5a470980,0x212b531a701880],[16439,16435,20527,20511,812,564,53,656,49,432,29,5,304,45,2,13,24583,17,21,24619,9,37,1184,24611,33,424],[]),
(0x41150c2466006c93c090f1c,[0x1ac21d6a0b920,0x1d6a481ae23020,0x1d6e4a98d09000,0x254c22ced09400,0x254c22cee0b400,0x35854910159dc0,0x1dc95308308800,0x1c46292638820,0x118a4b4083ac20],[20535,20531,1332,1456,20511,812,41,53,24,1,45,49,436,25,29,21,9,256,17,33,37,24615,13,1060,5,168,656,176,1696,1580,1692,908,904,24599,1460],[0xc5a9cd10c054248609c2e200451,0xe6b16a4a0e6290620802e400851,0x20358b4a8683848533825400861,0xc7356a4a0e4188a60802e201288,0x5331ae01048524670ac2c001841,0x262c0d09dc45250530c25402188,0x73354c29101009691b82e402288,0x56b8cc4a963201070882c002488]),
(0x42150c2466006c93c098f1c,[0x2dc06b08849820,0x1ac21d6a0b920,0x9c56290031c60,0x2d497340621420,0xd626b0a132500,0x158a4344e32c60,0x358572c6930500,0x2c64324ae6b100,0x29cb3b08308800,0x2d48224a1701a0,0x31cd1290730060,0x1d497308300820,0x2d84734060a120,0xd6a309a82b1c0,0x1a75a92521820,0xd6a409ae330a0],[20535,20531,1332,1456,24615,808,49,41,53,1060,45,168,25,5,29,412,9,33,24607,21,17,37,1,44,13,1428,1668,256,1432,180,656,1700,1548,1280,816,1184,1284,1580,1560,1676],[0xb7358a4a0a62082019c2da01841,0xb629cd208034a0e53042da0240a,0xb639aa42407190453042de02842]),
(0x61508e466006c12c09c31c,[0x214c29cce18040,0x158a4344b1b8c0,0x2ced0302e4a080,0x1a75a92e21420,0x30a73244d42c60,0x8e67158a40060,0x290d138c019ca0,0x21a758d26615c0,0x19a27214b2b060,0x1a75a921215c0,0x19c01ac4d2b100,0x214b1b0a733840],[20535,20531,20527,20523,1068,552,49,45,40,33,29,41,436,1,21,908,37,53,9,692,25,5,148,304,1184,13,684,17,1552,1408],[0x312c0d09dc4518a84b025400125,0x36894e20169614c141c25400823,0xe6b16a4a0e6290620802e600921,0x37358b4a848398a408025400960,0x35b8e2431a1014c922825400b01]),
(0xc1508e466006892c09c31c,[0x1a952cee21420,0x9a8530a733860,0x158a4344b33860,0x1d6a4b40e23020,0x3003498eb72040,0x1ca95104d70400,0x102b600ad30920,0x14e85180d70c40,0x6b105072a9c0,0x14820980b73540,0x18a4844b710e0,0x282096a71d20,0x298139483709a0],[20535,20531,20527,20523,296,1160,45,49,808,53,21,9,904,41,29,1,412,13,33,37,692,25,5,17,40,560,148,1588,1460,812,292,32],[]),
(0x109508e466006c93c09c31c,[0x344b1a4ce61d00,0x2ce823981481a0,0x35497302339880,0x9a56290731060,0x35c75b02849880,0x9a5629071b8c0,0x11ca4b40c3ac20,0x340e4b02859c80,0x302e6a08359920,0x24883adc068580],[20535,20531,20527,20511,812,684,45,29,49,560,21,53,5,1180,13,41,1304,25,1060,37,9,1,33,552,436,17,8,908,1668,1408,1428,24587,948,1184,1432,1580,808,1688],[0x2299cc5248158c0d3a02c000285,0xe6b16a4a0e6290620802e80048a,0xe6b16a4a0e6290620802ea01284,0xe6b16a4a0e6290620802ec0208a,0xe6b16a4a0e6290620802ee0210a,0xa5b1cd10c082848649c2e202442,0xe6b16a4a0e6290620802f002842]),
(0x114108e466006c93c01c31e,[0x29252340c09d60,0x35cc29d0110060,0x58a481cd22ce0,0x39a44192359580,0x39072b0666ac40],[16439,20531,20527,20511,812,180,2,49,29,10,13,24591,5,45,53,640,21,33,24619,37,25,17,1588,436],[]),
(0x11510b241e00639cc0440de,[0x16740526615a0,0x30a7335cb0a000,0x30a9335c058500,0x202902dc569980,0x158a4380b0b4c0,0x1cc95304170080,0x14e8719a202820,0x25ca59c8c1b440,0x56a400ad331c0,0x380b08d076a8a0,0x214e6140b0b4c0,0x1d6a4b86d13080,0x310469921581c0,0x358341520585c0],[20535,20531,20527,20511,812,2,156,45,25,21,53,436,9,29,5,652,13,49,37,41,560,17,1184,33,24615,1432,1428,1456,1460,1552,776,896],[]),
(0x11910b241e00639cc0c40de,[0x31cb3a080485a0,0x34481b1c759120,0x1d6a4b86d23040,0x3148734c709000,0x34c441d6048580,0x202902dc569980,0x30a9335c058500,0x38cd29d0a08800,0x38e66a98400c20,0x34481b12723960,0x31ab3a08070520],[20535,20531,20527,20511,812,2,156,45,53,5,29,436,13,21,9,652,41,560,37,896,1184,49,17,1664,280,552,33,1432,1428,1060,24619,1552,180,24615,1460,944,1708],[0xb531cd10c08284e92182e202029,0xe6b16a4a0e6290620802f202109]),
(0x21510b241e00639cc0440de,[0x29261b04723560,0x2985399ae09000,0x14e85380208da0,0x29cd31ca408800,0x158a4380b099a0,0x342900d8a395c0,0x30a7439a60ac00,0x1cac5242368800,0x158a419ab03820,0x38cd51ca408800],[20535,20531,20523,1456,2,24583,896,41,53,684,45,21,13,37,404,29,9,49,5,17,25,33,436,552,1184,1564,1560,944,652,1712,412],[]),
(0x21910b241e00639cc0c40de,[0x1dc95306068480,0x1d6a4b44e23060,0x3148734c709000,0x34ac71d0a08c00,0x9c75a92521860,0x31490a0ee69800,0x212b531a701880,0x14eb51861101c0,0x39ab3a08148180,0x1ca95344170060,0x1dc26a92120060,0x10e26ad4c72460],[20535,20531,20523,1456,2,24583,896,41,53,13,45,37,436,812,9,5,29,552,49,17,560,1696,652,1560,33,1068,1704,1564,404,1060,1184,156,1552,20511,1304],[0x1358b4a8683982e21425401045,0xe6b16a4a0e6290620802f402109]),
(0x24910b241e006398c0e40de,[0x31486b8c409c00,0x1dc95306168080,0x1d6a4b44e23060,0x34ac51cce08c00,0x290d29cce08800,0x30a73242b6a000,0x3409091c63a980,0x98548d07591c0],[20535,20531,20523,1456,2,24583,896,41,9,29,812,5,45,49,37,296,13,53,21,560,436,1032,33,17,1184,1700,652,288,404,552,284,1676,1688,1288],[0xd7316a4a0e6290201882e600185,0x62daa42461390c51382e200285,0xd72d8a424a4398620802ea00485]),
(0x614108e466006c93c01c31e,[0x14e66b94118040,0x1ca95380368820,0x14e85384068460,0x1ca46b80350820,0x14e66b84118140,0x14e66a90118040,0x29a429dc208c00,0x29a6395c110060],[20535,20523,20511,20503,1564,10,2,148,29,21,5,49,13,432,45,37,17,53,33,25,1204,24603,41,1060,1304,904,552,1296,640,684,404],[]),
(0x8b10b24c6005087c038dd8,[0x254c13803094e0,0x352a638eb0a000,0x1ca609a93ac20,0x29826b8e609000,0x292d138e508c00,0x1dc26292d01020,0x1d6a4b44c0a000,0x31c75b52602020,0x1d630a92d13800,0x314972ce603420,0x1d640a98e009a0,0x380408da23a540],[20535,20531,20527,20523,1200,2,24583,49,37,29,13,33,808,45,21,41,53,676,17,5,948,9,25,540,300,1060,1164,1708],[]),
(0xc210b24c6007087c038dd8,[0x2d496b80611420,0x35cc52ce209400,0x1d6a4b44c0a000,0x31496b806090e0,0x1c030904d73140,0xda8538c229c80],[16439,20531,20527,20523,424,1164,820,53,49,45,908,29,17,540,41,25,2,24583,5,21,9,692,13,28707],[]),
(0x10c50b24c6007887c038998,[0x58a489cd3ac00,0x30483adc0485a0,0x98a4b8eb0b400,0x3048035c758520,0x5aa481cb130e0,0x2ce80a5c268180,0x204c7192369560,0x18037214c2ac80,0x29cd00c2539040,0x18e57214d1b080,0x212b531a701880,0x2428035c259d80,0x9875b94d02420],[20535,20531,20527,20511,812,684,45,29,276,49,53,9,13,392,21,1,48,41,25,17,512,33,37,168,1060,1184,5,1284,24619,1180,308,808,1560,1432,1552,1676],[]),
(0x11050b24c6007887c030dd8,[0x35cc1202359520,0x19aa4386c2ac80,0x3048035c149d60,0x58a489cb034e0,0x212b531a701880],[16439,20531,20527,20511,812,308,29,180,53,9,45,560,13,49,1160,21,17,24619,5,33,1060,40,37,692,41,436,168,1184],[]),
(0x11450b24c6007887c030d98,[0x24283adc2601a0,0x8895340538c20,0x98a4b8eb0b400,0x98a485cb3b400,0x31cd0202459920,0x34080b98758920,0x24480b1c059da0,0x30480b92059da0,0x5aa481cc3ac40,0x440b1493adc0,0x58a489cb034e0,0x1aa59c2e4b040],[20535,20531,20527,20511,812,24,29,53,436,1,9,45,268,49,168,41,25,560,21,13,33,17,24619,37,1184,5,1060,1408,1416,16,24615,1692,1684],[]),
(0x12310b24c6007887c038dd8,[0x9a75a9250b800,0x31a75b80849820,0x242803987589a0,0x1da26292403820,0x35c45b0a132500,0x2428039a259d80,0x3548730a130080,0x24280396261da0,0x212b531a701880,0x214e3346c2ac80],[20535,20531,20527,24619,2,24583,53,5,21,24615,17,808,49,1664,33,45,540,648,1552,25,1428,1060,180,944,1560,300,168,37,416,9,1432,24607,29],[0x2424c52358e3a86b00425e03841,0x2635cb4a8c53910308024003940,0x1425405b1c4314ed1881b603b00,0x64adae10d045158708029a03c40])]

set_option maxRecDepth 9999 in
private def da_14_12 : Ds := [
(0x20910b24c6007887c038dd8,[0x29826b806090e0,0x2da26392809800,0x212b531a701880,0x35c85306031c80,0x9ab3b8030a920,0x39ab3a02349180],[16439,20531,20523,20511,24623,436,2,41,24583,53,25,5,13,812,33,49,29,268,560,17,45,180,21,1076,9,820,1184,808,1060],[]),
(0x20950b24c6007887c0389d8,[0xd856a907238c0,0x31c06ace849820,0x29cd29cc220060,0x31497340639020,0x188b69583429c0,0x1ab3898e4a820,0x1a26292439820,0x31c75b40809920,0x298371cc168080,0x522629cd3ac00,0x38e56888152460,0xd8e2290569cc0,0x38eb6a02460d20,0x18e853061201a0],[20535,20531,20523,20511,24623,812,53,41,29,540,49,25,392,21,1700,24587,17,5,45,908,13,180,1668,37,24599,1704,33,1184,1536,20,1560,560,1060,268,808,1564,1432,1552,1284,640,1280],[0xc72daa4a006194472042ec00491,0xe6b16a4a0e6290620802f601091,0xc7356a4a0e530c400902e401441,0xe6b16a4a0e6290620802f802288,0xe3a8ac189a0585282182f602442,0xc0286b11dc1691282982ec03042]),
(0x21850b24c6007887c0309d8,[0x9854a96d09c00,0x34030904c3b940,0x1ae3ad4c12420,0x1dc06a92309040,0x98a481ab3b820,0x881181a53b940,0xd857290d21cc0,0x1c75a92611420,0x29c413060684e0,0x8e56806970540,0x5ca481ab3b040,0x1d640b40e48980],[20535,20531,20523,20511,20491,816,49,1,41,24,53,9,25,640,21,29,17,45,1076,33,168,37,13,5,300,1552,908,1696,1588,268,1060,1304,1672],[0x23316e010e5429230b42a801051,0x7595ae010495186c0a02ac0210c,0x5a8e22b5c14246c2182b002304]),
(0x28910b24c6005887c038dd8,[0x31496acee09800,0x35c85306131c80,0x29826b8e601020,0x31c75b52801820,0x1d827292403420,0x254c12cee09400,0x29a53888170060,0x212b531a701880,0x2dcd4a98209400,0x1cc22006e531a0,0x823014eb72540],[20535,20531,20523,680,180,2,49,944,29,21,41,53,812,24623,13,33,5,1664,25,560,1180,1060,17,1696,908,1304,168,912,24587,1560,392,37,9],[0xd3a8cc291c0585281882e400c41,0xe6b16a4a0e6290620802fa01290,0xe6b16a4a0e6290620802fc02441]),
(0x61050b24c6007887c030dd8,[0x29c411ca0185a0,0x35c53888950460,0x9c95340538c20,0x1dc06a92410c20,0x4ac11d6d4a800,0xca771048519a0,0x1dc95340410c20,0x9c06a92508ce0,0x29c53888168060,0x1ab3b9824a820,0x40d7254b130e0,0x28e6695c120860,0x52a701ac3ac40],[20535,20523,20511,20491,24627,560,53,41,9,1416,684,33,17,29,21,1696,1700,412,37,25,1668,5,912,180,276,24603,13,1284,24,908,1,268,1184,1280,24615,808],[0xc7356a4a0e628c402042f000425,0xc72daa4a006194472042f000491,0xc5356e098e828c402242f002224,0xc019072ad4d4848e10c2f002290,0x8639ab524a62040219c25e02486,0x8124c52358e3a86b00425e0248c]),
(0x8551c24660028c36060c9c,[0x1ae0a54b330e0,0x25c66102800960,0x198a4b40b0b8e0,0x48c31d6e4a800,0x298639423709a0,0x2ce40a00d4b0c0,0x19250296121dc0,0x31483a460105c0,0x19875a92e0b400,0x38034b4413ad80],[20535,20531,20527,20523,552,948,49,9,296,37,29,41,17,412,45,44,1,53,13,25,1160,33,5,804,21,40,664,24611,432,168],[]),
(0x29411c2466002cc36060cde,[0x34872b14b1a040,0x29853b841181a0,0x31483b84168060,0x31496b80338820,0x1d6a4b4cc0a000,0x198e524243ac00],[20535,20531,20523,1456,10,2,41,13,5,17,45,49,25,33,37,29,168,53,180,548,920,788,904,1664,432,21,932,1280],[]),
(0x10152c2706006c931898f1c,[0x1dc95340621420,0x15c85344731060,0x2dc46340848c20,0x28cd4b0e102080,0x29cc2b44419cc0,0x39855a90018440,0x21c5634491acc0,0x34080b96449d80,0x29cb3b40621420,0x20491b5c661560,0x2428035c459d80],[16439,20531,20527,24619,24615,424,49,53,1060,25,820,40,5,29,45,13,21,556,37,33,656,17,8,41,176,9,1,256,1588,1420,1540],[0xb6b98a4a0a101cc41882d802818,0xb6b1ca42407284623102d803042,0xb7358a4a0a1008c438c2dc0380a]),
(0x20512c2706006c931898e1e,[0x2d497308308800,0x31c65b44940460,0x212b531a701880,0xccb2b1cd42840,0x35c8530a1180c0,0x1cc235670a920],[16439,20531,20523,24623,692,176,2,41,53,5,520,24587,13,436,49,25,9,1076,33,29,45,796,21,296,1184,17,37,24607,1536,428,1420],[0xd5b98a4a0a101c861882d802409,0xd5b98a4a0a101c861882da03409,0x67216d2152a61c6208022c03448]),
(0x20552c2706006c931898e1c,[0x214b2b1cd19840,0x34471b94c320a0,0x314872cc118040,0x31c26acc940460,0x29cd11c60290c0,0x254b3b08e0b400,0x2d493b08608c00,0x308d020224b960,0x14c4688e850dc0,0x1867429cc688a0,0xcee321422b1a0,0x244d58504601c0],[20535,20531,20523,20491,1204,424,9,49,41,1060,53,40,1,37,33,29,45,17,168,25,5,796,21,24623,13,428,920,532,1712,1292,1280,272,1288,1540,672,1668,256,1560,1420,24607],[0xb731aa4a002284c321c2ec00445,0xe6b16a4a0e6290620802fe01045,0xd028ab31d814a08e10c2fe0240a,0xb1a80c095a64244e3902ec0300a]),
(0x24512c2706006c831898e1e,[0x290d11c642b8c0,0x254b3b08d09800,0x11ab3b92502820,0x1d846a92e01820,0x25c7611ab0a000,0x308d5b80848820,0x2d497308308800,0x314972da308800,0x11ab3b8050a920,0x188d28ce870940,0x1da47292501820,0x11875b80808920],[20535,20531,20523,552,436,2,24583,49,17,33,816,21,53,13,41,5,656,25,1280,9,296,428,24615,45,796,29,168,520,1588,176],[0xb731aa4a04628c2021c2f20040d,0xb7358a424a10088730c2ea00415,0x763808229a6184454ac2ee00445]),
(0xa4128e49e0043ac816431e,[0x11a73394c02020,0x10a63a14e02420,0x1d6a4b4682b040,0x1da42b80208d40,0x34853382853000,0x2dc5635261a040],[16439,20523,20503,24627,560,436,10,21,2,5,180,53,1168,13,49,33,45,37,808,25,1432,24607,41,17,552,29,1588,1076,424,1288],[0xe6b16a4a0e62906208030002425]),
(0xa512b24e60048a3811c0de,[0x10a63a14e12460,0x292d3b8a408800,0x254b3b0ae09000,0x29073148e1b440,0x15c969d6302820,0x254b3b8a408800,0x34ec2982a58c00,0x352a730ab0a000,0x352a5b8ac0a000,0x38c14158268d60,0x2861101c4298e0,0x1423009cb524e0],[20535,20523,20519,436,808,2,164,53,41,25,676,37,21,13,33,5,9,548,17,1280,1428,29,1296,560,1076,24607,168,684,1552,692,552,1432,45,812],[0xa72c4c195a63a0202242f401411]),
(0xa912b24e60058a3811c0de,[0x15a971d6302820,0x35c36290130080,0x19ca4344c22c60,0x29c63b44120060,0xdcd1290731480,0x1da27148050460,0x254b3b98201420,0x15875a92d09800,0x2dca4b4a803020,0xdc5218ed52040,0x298269cc170080,0x31c75b52809800,0xc08509a731480,0x18026a14c22c60,0x2c8e6a4c040580,0x35c56296609000,0x28e62b44170060,0x3806091676a980,0x35835a901700c0],[20535,20523,24627,24623,2,24583,53,41,436,1184,5,24611,17,9,33,37,808,25,45,540,13,1664,560,684,1428,1676,1160,49,912,1280,652,292,29,21,812,1704,1432],[0xe6b16a4a0e62906208030200491,0xc7150732d496882020c2fc01091,0xe6b16a4a0e62906208030402411,0xe6b16a4a0e62906208030602429,0x431620b4e62906a4b830402449,0x3735281316a31ca408024602458,0x96ad8070c222154741830002489,0xd720c5230eb5242018830402491,0x322c4c321a74954e08023a02498,0xe51cad48983590c808030602c41,0xe51cad48983590c808030203011,0xd29d4e201013256c18830403411,0x90048d71d6a6144341830003441,0x3635243396a114e808023a03450]),
(0xc112b24e60058a3811c0de,[0x1c03089ae524a0,0x1dc42b44118140,0x1cc2b5275a820,0x158a59dae0a400,0x35c56296609000,0x102b600ad30920],[16439,20523,20511,20503,24627,560,2,41,24583,25,5,49,13,820,24615,53,21,17,9,436,1280,33,292,1460,1588,45,37],[]),
(0x111128e49e0053ac814431e,[0x1ccd5148e08800,0x11c73354c0a000,0x19aa4380c22c20,0x102b600ad30920,0xd6a49dcc2b440,0x35c42a0eb02420,0x2468135c761560],[16439,20511,20503,24627,560,1428,2,21,156,5,45,53,776,436,49,13,304,33,37,29,9,25,1460,1180,41,1588,948,812,424],[0xa61d250b5c3590023202f802821]),
(0x129528e49e0053ac816431c,[0x5cd0290531c80,0xdcd115875a920,0x9cc29d6a18120,0x1c2090a6520e0,0x21c06b02b32480,0xdca4aced2b040,0x5c5218ed02140,0x35c162c8940cc0,0x35c34192460560,0x1c851cc209480,0x9c01a54b3b0a0,0x21c931160605a0,0x25c75b0ad1a040,0x15cb3a92118040,0x44e010a6520e0,0x9ae1958a59d20,0x1ae0a90531c80,0x15c110c093ad40,0xc0e1254c2ace0,0x340e4302b32480,0x82e28c093ad40,0x6e50446390a0,0x344e6206659120,0x302e6ac8940cc0,0x292e3806428440,0xd0e489a761560,0x30ae5b44849860,0x290e01cc520820,0x31c26a06659120,0x254e1aced130a0,0x18ee2214d0b000,0x2cee4b0ad1a040,0x10ae098ed52000,0x214e3340c22c20,0x58e201aa41cc0,0x158e11d6a48060,0x116e3058a68100,0x1d6e2a92118040,0x2c8e624c368900,0x206e6992460560,0x24ce58d0568980,0x1cce5148308800,0x192e4116168180,0x148e3882950c00,0x2468709a759580,0x29073148d0ac00,0x190a7340c22c20,0x2d85734464a060,0x280370444298e0,0x1d497006428440,0x1ca47082950c00,0x11cc081aa31d00,0x28e67148300820,0x188b7058a401a0,0x2dc648d05609a0,0x10c77214c0b400,0x3164724c3409a0,0x254e3acad1b040,0x18ee5208d0b000,0x2cec2b4414a860,0x15875a92d19840,0x10ae3994d02020,0x5c3010a8518e0,0x2cee2b12d1a040,0x148208c0d518e0,0xc0e5244b3b0a0,0x214e034cc22c20,0x1aa41ccc22420,0x254b3b0a418040,0x30ad1206758120,0x1cc52082c52000,0x1cce2154308800,0x444298eb50c00,0x5806a90b30c80,0x25c01acec2b440,0x340e0b10b32480,0x290e31c8508800,0x19245858568d00,0xdc6489a761560,0x10a63a14908800,0x302e22da940cc0,0x1161601a9408c0,0x9a561d6849060,0x30ae1356849860],[24631,24579,436,1024,1292,1184,808,932,1432,540,684,1552,148,304,8,1668,53,13,41,17,49,29,5,9,37,25,45,33,1,21],[0x4494c20b8ed4300b50c23c00123,0x1635cb4a845190063a024200153,0x46a4a20b90c5a80638c24400193,0x4315227046052dac41c23c002a2,0x42a5a2704603998a5a0244002a5,0x17358b52500398a4188242002ac,0xd2886649d0a7016c09030000321,0xd2802649d0a70d6c11030600322,0xd188a63a48b0b14072030000382,0x7288645b50a7012c09830000385,0x7188a46acc90b14072030000391,0x4004ca2ad8869d2e10c23c00445,0x16b9280316a114c321c24200453,0x4494230344e430cb51c24400463,0x1724073350c5a86229024200493,0x4004a74994b621ae10c24400495,0x43040a59469139076b023c00498,0x13012470ca252dac41c242004a3,0x1025c7698832898a5a0242004a5,0x409523680e652dcc408244004aa,0x14b9a8600e620d4512c242004ac,0x42a5c7698411818a5a023c00825,0xd00524594c74298e18830600845,0xd028ec285644984343830000861,0xd5b1ca42403088c429c30000905,0xd62d230b9483980520830600921,0xd62d201b9483984520430000922,0x4635cb4a803088a63a023c00941,0x16b1422b9694008730c24200a2c,0x46b1401b9694144730423c00b20,0x44b5c8614411814732c24400c2c,0xd10d24594c74298e00430000c44,0x7029ac285265904343830000c62,0x710d664948d4298e00430000c68,0xd5a4611300e520a731030001045,0x7534ae101814986b22030001095,0xd1a5616088531dc850030001098,0x74ac611300e520ad21830001115,0x41216d30d272a80163824401151,0x46b98b52505104e30182440128c,0x71ad21608c5235c850030001294,0x74b1ca42c03088862b430001305,0x77312a5a1a42986208030001390,0x44b9a8614e61054302c23c0140c,0xd51cae101815906932030001414,0xd29d4e18101324445b030601418,0xd6390732d491848201430601444,0xd6390732d4900c8111430001448,0x46b9282b16a00cc111c23c01450,0x4628611340e5a4e829823c01844,0x1628a32344e5a4e801824201a0c,0x410ce55212b6998e00424401b04,0xd394481a9c06052b2183000208a,0x4724a73350c5a82018823c02092,0xd720c5230eb5244308030602098,0x1531a27146431d2042c24202152,0xd21902704604a98b39430002222,0xd7316a4a0e62902010c30602282,0x47358b525053986208023c02288,0xd7316a4a0e62906208030002290,0x4531a070c2231d2542c23c02302,0xd48c442ac2c038ea41830002418,0x7694481a9c0605693103000242a,0x758c462a42c039aa4103000244a,0x4735282b16a31c2018824402452,0x731102704605a9896943000282a,0x7625601b9486904530430002862,0x41890959caa0b0c073424402942,0x4731463b5694146208024402a28,0x76390d2254b00cc111430002c48,0x450c463b02d0390b49423c03018,0x13a16e111250286663424203150,0x43a98070c222a1a959824403310,0x419d41608a84adcd30024403848,0x12154661c084adae10c24203940,0x141c892adc268d4c30024203a08,0x1390a05212b7098d19824203b00]),
(0x211528e4960053ac814431c,[0x1d6d129202b860,0x29201844d3b8a0,0x10a63a14e0b400,0x10a63a14d0a400,0x3441190ae3b140,0x158e19d6a13520,0x2882094c773400,0x34030a54e2a0e0,0x9a01b8a93b140],[20535,20523,20511,20503,20491,1076,53,9,1,424,29,32,33,41,21,45,1408,37,25,49,17,540,13,1552,684,280,1184,5,1332,1292,560,1288,28,1712,1304],[]),
(0x4c4128e49e0043ac816431e,[0x154b3b84068460,0x29a42b80338820,0x10a63a14e0a400,0x2d496b0ae11860,0x102b600ad30920,0x35cc29d6a10060],[20535,20523,20511,20503,10,24591,2,13,5,24583,53,45,25,29,37,17,1544,49,640,1460,812,912,1180,21,1288,424,548,1428,41,1688,148,24623,432,160],[]),
(0x543c0019998c383610331e,[0x1dcb634c018440,0x3147299a40b800,0x19ab6384138060,0x102b600ad30920,0x1927431641b840,0x35074b84a59460],[16439,20531,20507,1332,432,10,2,168,13,5,41,37,692,53,1432,21,49,560,45,33,24615,29,17,688],[]),
(0x5c30c061e18c3831863fc0,[0x30090a1a613860,0x34671298e0ac00,0x302903847199a0,0x30290106769840,0x9c86b16018520,0x3067119a80b800,0x2465111cd5b100,0x38812b1483a4c0,0x38832b5075a920,0x19ae628e509000,0x1c40b4c238d40,0x1c25011cd530c0,0x21ae62d2519040,0xd211380b6a180,0x4e30384a69980],[20535,20531,24623,944,18,28695,10,2,49,24591,53,29,21,800,5,37,1204,25,1072,1324,13,33,1704,41,1460,1560,1572,1692,45],[0xa5990e3a58d188a40801ec03083,0xa32da9638e8188202901ec0320c,0x84994d71d6c290620802be03280,0x54998a22da71882072026003281,0x54994c69c8b189c808026003284,0xe6b16a4a0e62906208030803290]),
(0x35030c041c18333379e001e,[0x118a694e308800,0x118b6952118040,0x1cc534c539020,0x342900ce471580,0x9cc5b50549060,0x35056388919c40,0x38892b16d18440,0x28080ace4315c0,0x2c6612925411c0,0x11c62b14d08c00,0x1c66a98539020],[20535,20531,24623,948,18,684,10,2,49,176,5,13,29,33,1536,45,37,53,1204,25,1544,1432,41,432,21,1312,812,1064],[0x351d68225ac2984e0042f400055,0x351d0b6b089298011382f400115,0x44b9aa418430058b39430403015,0x67316d52507080622902ba03280,0x8690ce4aca71882062828c03281,0x8691c629d2b1898a08028c03284]),
(0x3503c0041878cc8c6180cde,[0x34c53b98010460,0x8a7219ab62060,0x19aa6380338820,0xca7219ab63840,0x35074b1c509000,0x19aa638e308800,0x35034b1c0204a0,0x34c56388718440],[20535,20531,20507,1204,408,10,18,2,25,164,5,21,49,1552,13,24599,1536,53,29,37,776,24611,180,688,672,45,41],[])]

set_option maxRecDepth 9999 in
private def da_14_13 : Ds := [
(0x303f3c18060033331e7b300,[0x2ca32380751820,0x56c5380519040,0x114d5b8c0284e0,0x2c270388228d40,0x214d5a483388c0,0x11c82a9a132ce0,0x8e030c895a140,0x186411c095a140,0x154d591c0384c0,0x2ca32094709800],[20527,42,24607,26,24599,18,34,2,10,424,45,13,28727,29,37,5,1432,21,24583,1712,1416,1176,53,1588],[]),
(0x45030c061e18c3831863fc0,[0x19ac5380539020,0x1ca634c338820,0x9cb6350018520,0x38832b16641d20,0x21ac5b92519040,0x2cee6a14928880,0x34cb3b94028480,0x350a480a220d60,0x25c04358512c60,0x2d0a4b5c220ca0,0x19ae628e509000,0x21ae62d2519040,0x34c9508a138080],[16439,24627,692,18,24623,10,436,800,2,24611,21,5,13,53,136,41,45,29,33,1572,1564,25,1204,49,944,784,1324,1304],[0x25a90930c87634ae0042ea02095,0x25a92821cc3634012b82ea02215,0x94194d3b98b290620802be022b0,0x62256510d4e41c206b023a02491,0x6224ab5384341dac08023a02a14]),
(0x454303078606f0a0061b31e,[0x21ac5b92308800,0x350a4b84158060,0x290d71d6619040,0x31a87112709400,0x21ac5b80348820,0x21a44b9830ac00,0x38030a925591a0,0x35075b94918440,0x212b531a701880,0x38060a0ab62480,0x9c01a92659da0,0x38451b4cb524e0],[20535,20515,948,692,416,10,2,33,148,13,5,21,53,29,49,776,25,41,1324,17,552,1408,1564,1200,45,37,1664,180,1032,1572,1040,1448],[0x13a08a4ac451980e6b02ee00095]),
(0x443330007e600f03679b300,[0x9a850d60304e0,0x11c86b161480a0,0x19cd4292258ce0,0x350a4b8c4594e0,0x38070a14519040,0x21ac5b887498a0],[20535,20515,180,2,1440,10,26,18,928,53,29,21,5,640,33,13,45,49,37,1200,1032,24591,1448,1664,41,1688,1572,672],[0x33a08a4ac4e6b0a60042f200055,0xd72c2c028e6188a44a02b801e00]),
(0x4333c00079e03333061b300,[0x8a860c80384c0,0x8a960ce0704c0,0xca6044571060,0x38ca3852c11460],[20511,26,20495,10,24631,2,180,29,34,18,13,5,692,21,37,53,1204,45,41,24627,912,384,49,408,1696,136,664],[0xb531cd4a020290623981b8010cc,0xa5b9ac29128188e60802b201c00,0xe5a9ac29128188e60802b203300]),
(0x4543800199980f0f671b300,[0x1ca6348328820,0x9c66b160184e0,0x9cb634c138060,0x1c46b14328820,0x21c04b14629c80,0x25c04348b29d40,0x35606094549d00,0x11ae628a90a000,0x19ae62ce91a040,0x38a65312140080,0x38e45b12240cc0,0x38ab2350050520,0x38ea3350248d60,0x39432b1a402020,0x1c681258b335c0,0x1429021a473140,0x21c24b165390c0,0x38c13b58b1a440,0x386a111a603020,0x25c2434ca39560],[20535,20531,1204,1072,10,24591,2,37,136,53,33,49,21,29,13,5,932,41,45,17,25,24623,688,784,1324,1692,1556,536,948,1448],[0xe6b16a4a0e62906208030a00445,0xe6b14b4a0a43982018830a00815,0xd639272150b32862080308011a0,0xd7316a2910931c62080308022a0]),
(0x45538001e1860f0b7940cc0,[0x9234314e29880,0x18040a1c712d80,0x10250206b61840,0x9c81b14028480,0x18a021c4963900,0x1c4d62dc801820,0x39034b48b51ca0,0x9c8198a020580,0x39014b164394c0],[20531,20515,20507,20491,2,24583,33,49,672,21,5,1684,25,37,9,536,41,256,13,53,17,1324,24623,1052,45,1072,288,776,944,1176,136,29,692,1068,1448,1564,1556,1440,784],[0xc4380369c2a491623142f400445,0xe6b16a4a0e62906208030c00c05,0x521c6c588ce005a84a82ac00c41,0xe6b16a4a0e62906208030e010a1,0x31250c71ccb515a408028c01154,0xe6b16a4a0e629062080310011a0]),
(0x128114207e0033cc271b300,[0x30c14a8471ada0,0x382b025a340980,0x15aa6100e0ad00],[16439,16435,20495,10,20487,2,24623,13,5,940,49,45,564,53,784,29,21,688,33,24619,37,25,17],[]),
(0x628114207e0033cc271b300,[0x444195ae53000,0xc2601dae13140,0x34060a54e12060,0x8260254c1a1a0,0x2826039a519040,0x34641214e0a400,0x34641394909800,0x34e03304b1a540],[20535,20531,20523,1456,10,20495,2,136,13,5,49,41,33,536,812,45,21,1076,944,17,29,25,432,1700,53,1204,936],[]),
(0x51515207e003c827940cc0,[0x1a66292e08ce0,0x340b09523628e0,0x198a488ee0a000,0x18671382402140,0xa918502629c0,0x4a619c4c73540,0x198a4b82802ce0,0x292238cce0b400,0x340b0b9233a980,0x30cd02c283a5c0],[20535,20531,20523,1072,180,936,41,25,33,416,5,49,53,32,13,1,564,17,37,784,9,45,29,21,688,1060,12,1308,136],[0x8395ae0102c4a8c312c2ac0010d,0x7621ae00c2a491623142f40100b,0xc128662b48e0056742430c01109,0x76ad8e010262a9091882a801128]),
(0xc1515207e0038c27940cc0,[0x1a9530ce08ce0,0x29c0688e430c20,0x1c6608e34a020,0x19823b80b4b420,0x285246771840,0x18695384d09000,0x19823a92e0b400,0x28cd4b0e102080,0xcc85140d71040,0x18a021c4d72d40],[20535,20531,20523,20507,688,24,49,13,5,1024,53,25,936,9,1,180,33,41,37,276,21,29,17,436,24615,784,140,536,292,32,1300,1676],[0x87352c5a8e62906208030c0100b,0x26946b2314e004e64a030e0240a,0x7531a91ac262a08e0082b403028]),
(0x40cf03078606f0ac0678300,[0xc2d0292513960,0x4681316e49400,0x2c2a034a91a040,0x246c120ad0ac00,0x4e82a48360800,0x80d0a92419560,0x90548d8b03420,0x282d01d6519040],[20503,20495,10,20487,2,24631,13,5,512,21,1076,17,904,29,1440,49,552,1200,53,33,25,41,136,45,37,1448,404],[0x77250c32d456906208028c0002f]),
(0x126115207e003cc34940cc0,[0x9c61b5450a000,0x19824b8076ac20,0x563481c63b580,0x198a69dc902c20,0x9861b54801420,0x19ca69c4b0a400,0x56a481cd3b0c0,0x186911c0472820,0x254e3302b034e0,0x1dc91998a01020],[20535,20531,20511,692,2,20487,5,53,9,308,13,33,1032,29,17,49,21,1436,45,384,680,41,812,1060,536,25,37,1556,24619,1548,416,1684],[]),
(0x128115207e003cc33940cc0,[0x34040a14c1a440,0x35c61a44c0a000,0x19824b9ab09c00,0x19824a9ae01c20,0x38471b1450a000],[16439,20531,20507,688,180,2,5,1428,53,384,13,49,17,536,45,25,24619,33,9,37,21,668,41,648],[]),
(0x128515207e003cc339408c0,[0xcc50900e13540,0x14240214c13860,0x198a488ed0a000,0x30471a5cd0a000,0x15aa4384b1b080,0x562481ac71cc0,0xd2a609cd0a000,0x254e6182b034e0,0x39844990768560,0x9250900d19940,0x34a12304e1ad00],[20535,20531,20507,688,180,1428,25,21,260,9,1,8,49,13,53,5,384,45,17,33,536,41,37,24619,24611,1536,288,784,29,1548],[0x87352c5a8e62906208030e0100b,0x86b92c52c8531c2018830e0200e,0xe6b16a4a0e6290620803120300a,0xe6b16a4a0e62906208031403108,0xe6356a4248531c2018831403202]),
(0x40a515207e003cc379408c0,[0x34040ac4732540,0x2900204ae13460,0x1c4b525c0305a0,0x4a619c4e53000,0x1ac30ce20a920,0x29c50900613460,0x198a4b40e3ac20,0x1ac338ea08920,0x3824014c353040],[20535,20523,20507,20491,20487,20483,53,41,5,640,9,33,1428,49,21,388,1,45,17,25,37,13,176,288,308,812,180,1308,536,776,29,684,1060,280,1300,784,1152],[0x248d462b48802c2773030c02106]),
(0x428515207e003cc339408c0,[0xcc50900e13540,0x1c49530ce09400,0xcc8515a023840,0x5c3301a951c40,0xcc85388168040,0x8ed0102e31540,0x18671254d0a000,0x34aa4186e22c40],[20535,20523,20507,20503,1204,1060,21,9,276,1,25,24,5,53,13,37,49,936,33,41,432,29,24627,45,17,1432,140,288,136,8],[]),
(0x4c2115207e0034c37940cc0,[0x487101a3538c0,0x18a021c4e6ad40,0x29ae30ce408800,0x19a95380438820,0x8e530da020540,0x18671354e09000,0x25a33302772c00,0x1c2e02d4c6a4c0],[20535,20523,20507,20495,1460,2,140,5,53,13,256,45,9,21,1580,41,688,1308,25,33,17,1176,1300,176,524,24607,1664,1032,680,1432,1536,29,804,776],[]),
(0x628115207e003cc33940cc0,[0xc240214c139a0,0x28240186e11da0,0x34040a14c1a440,0x344953803090c0,0xc24015ac53840,0x29c33008768440,0x354830dc120040,0x2824039a611c60,0x35ca10cc809000,0x186911daa01020],[20535,20523,20507,20495,1432,2,140,5,13,256,53,21,41,536,288,24627,17,176,1700,25,9,136],[]),
(0x5700fc7e61ef0a00618000,[0xc0609d0523840,0xc060a0a913880,0x82e0192441460,0x106e1150709800,0x4b1b50709520,0x46b1350e49400,0x11c74144130060,0x104a194c0385c0,0x4082a48d1ac40],[20515,20503,1568,148,2,10,20495,13,5,512,21,412,1712,25,800,420,33,17,948,180,1160],[]),
(0x85513219e000af01e1b200,[0x144c5242e21800,0x314909c0e2b480,0x8a32214e0a400,0x30c03b88b4b4a0,0xc8505c419440,0x212b531a701880,0x15c14a98601c80,0x39441944d09800,0x298228c8e0b400,0x380709943208a0],[20535,20531,20523,1456,40,640,41,1,300,21,37,520,49,53,5,144,17,676,664,776,25,644,29,1184,45,24611,936,176,536],[]),
(0x13411c207e0033cc461b300,[0x4681158e6a800,0x9c66292038460,0xcc504e419440,0x1daa6186e12d20,0xc8c509c601c20,0x29cd208a709800,0x3060121c909da0,0x5c46a903008a0],[20535,20531,20495,10,20487,2,13,5,24623,45,53,684,17,25,944,136,540,41,21,29,776,408,33,1060,788,1708,37,436,1456,1672,1536,49],[]),
(0x23320cf0001ff00f061b300,[0x2cc1381c228c80,0x206a1118032ce0,0x2cae20d01300e0,0x116a2b901300e0,0x20ee3356a230a0],[20527,20511,26,20503,18,10,24591,21,2,29,24583,13,5,53,49,41,1068,904,640,28711,45,1316,33,664,912,1192],[0xe6b145590e64a0201882b200f00]),
(0x244230707005827043e198,[0x29255b40e13020,0x212b531a701880,0x28232ac4c701a0],[16439,16435,16431,16427,20519,808,41,664,45,556,1,49,308,17,28,24607,53,1076,33,5],[]),
(0x5032c02600603c2b79580c6,[0x35453ad880a400,0x2d891b5c501020,0x358b724a709800,0x2d8d1b8a408800,0x354b3b92809800,0x47185c552d80,0x105485ca69d60,0xc33854d625c0,0x35453ac2803920,0x29a34b02e018e0],[20535,20531,2,5,53,49,45,9,33,41,25,17,37,13,29,21,816,172,1444,1292,692,1564,1536,1408,1280,1552,1664,180,176],[]),
(0x19815681d81300c1e42680,[0x28cc121c428020,0x140b519c122040,0x1c3329240a040,0x25461b84d0b000,0x102b600ad30920,0x34a0611c742d40,0x21603a9cc69480,0x30471952172960,0x29241a1cc68400,0x11cb408ea280c0,0x21613a9cd29180,0x390b308e028480,0xad328e140880],[20535,20531,20527,20523,812,1176,45,25,680,37,5,276,1,33,53,1076,32,9,41,21,49,29,17,13,152,556],[]),
(0x60c15681d81300c1853e80,[0x34ea3308b2a500,0x112511da05b8c0,0x34e22a48e5b0c0,0x14476a16e228c0,0x86a4902d72c00,0x1da8580ae32480,0x168484c3708e0,0x248c30dc0589a0,0x340512dc3224c0,0x29616a06471580],[20535,20531,20527,20523,940,296,45,29,37,776,1,25,1176,49,41,552,9,17,16,33,5,53,13,24611,1152,1300,1332,556],[]),
(0x4a80542985810c03271b31e,[0x2dc6634e010460,0x29c56b08308800,0x35845a92300820,0x2968635c010460,0x2d496b1c208c00,0x35845a9c200c20,0x31a752dc118040,0x29656b08300820,0x38441850c52da0],[20535,20531,20527,20523,10,24591,2,13,5,24583,53,45,49,41,37,25,17,24615,33,21,29,804,536,432,180,672,1544,1664,1044,1288],[0xa731ab39483008c80a42f601405,0x45b1cd41d464946208029e0140c,0xa731ab39483488c80802fa01424,0xa7316d11c04314291a02fe01805,0xa5b5cc280e4308291a02fe02405,0x46b98b5150931c2018829e02803,0xa6396d29c40190293202f602805,0xa6396d29c49190203202fa02841])]

set_option maxRecDepth 9999 in
private def da_14_14 : Ds := [
(0xb405c2985810c03461b31e,[0x296861461101a0,0x2968639a118040,0x2d496b98208c00,0x2d4969c2360800,0x1d4b7198412060,0x156a711a901820,0x35220a96e61400,0x2965639a308800,0x9ca5a18619da0],[20535,20531,20527,20523,812,10,2,664,41,5,13,24591,17,25,45,33,944,37,21,49,172,29,540,53,424,1408,1576,1288,1296,1572],[]),
(0x49826023042780131e9bf00,[0x346411c285a800,0xc496b16e0a800],[16399,10,20535,20531,20527,1328,13,1196,49,804,53,41,24611,17,5,28703,21,29,2,24583,33,25,45,37],[]),
(0xc40b24c4c11887c038998,[0x254b3b04e0b400,0x212b531a701880,0x1d6a481a263820],[16439,16435,20527,20523,20519,1064,49,932,41,37,540,53,33,308,45,816,29,9,24599,13,25,24591,24583,5,20483],[]),
(0x41440b24c4c11887c030d98,[0x1ac1254e3ac20,0x98b3b40a0b920,0x1d6a481ac13820,0x212b531a701880,0x25453adc16b040,0x2923090403b1c0,0x248172ce661400,0x1d6a481a263820,0x52d029cb130e0],[20535,20531,20527,20523,20519,1064,45,49,41,932,9,1,33,540,53,16,17,37,25,29,13,21,300,648,5,768,1416,1332,1456,1692,1172,1708,1700,1696,1440,1176,1408,1328,1580,1564],[]),
(0x4982602304278013389f01e,[0x2d874b48308800,0x35272380258c20,0x25ae5b06010480,0x2cc47352712060,0x31652182270d20,0x352722023589c0],[20535,20531,20527,1328,1196,10,2,13,20495,5,49,45,24583,41,21,29,53,37,25,804,33,24607,180,17,428,420,436,1664,24595,1672,432,176,1704,1536],[]),
(0x3300ae4c4c1188740191c0,[0x254b3b44e0b000,0x1d6a48c0e09840,0xca1046b3a5c0,0x240e099a229d60,0x2d497144d0a000,0x28a268dc402020,0x212b531a701880,0x82e0306b3a540,0x585481c259da0],[20535,20531,20527,20523,812,2,180,25,5,29,384,13,21,17,49,1204,37,1064,896,33,45,9,41,676,1408,304,416,796,540,1456,1068],[]),
(0xac02b24c4c108878038dd8,[0x292d3b04e09000,0x1c75a92d13020,0x9c969d630a800,0x2dc2635260a000,0x352a5b80613020,0x2c250184d4b1c0,0x2d496b80c12020,0x116332009285a0,0x34230204c72d40,0x39646a8c060500],[20535,20531,20527,20523,684,2,24583,45,9,41,21,276,13,53,37,25,1064,20519,49,33,5,17,29,436,560,1572,804,1068,820,1576,668,412,1688,1676,1672],[0x660c4e505205b4e821430c01211,0x610d8a701213b56821430c01411]),
(0x954c27041960831898b1c,[0x1d6a481ac0b880,0x212b531a701880,0x1d6e4a98d09000,0x88c70c054a160,0x30830a5c768160],[16439,20531,20527,20519,20511,1068,45,17,48,33,436,53,29,49,820,25,13,1280,41,37,292,564,5,21],[]),
(0x15114c270407608806c30de,[0x2461135c459d80,0xdcb389a44a980,0xd2a59dcc13480,0x340309d6563920,0x102b600ad30920,0x48c701256a160,0x11884a96371c40,0x380309d26615a0],[20535,20531,20527,20519,2,24583,29,17,9,20511,37,5,1068,1152,45,544,53,49,288,41,33,13,164,25,692,816,916,1692,1560,292,1544,564,424,1680],[]),
(0x24154c27041960821898f1c,[0x1d6a4b40c0b880,0x34050988e3b140,0x308208c0e5b520,0x118e4a96d09c00,0x192a61423389a0,0x5cc21d6d4a800,0x340623149385c0,0x344119d86495c0],[20535,20531,20519,20511,20499,816,49,53,17,1424,1,37,13,668,33,25,29,9,48,21,45,436,41,920,1280,5,292,32,1164,8,1712,916,24583,532,1160,276],[0x131067131cb481a851431401045,0x670d8911d4d5a02021430e010c1,0x1218e37304d4156950031402038,0x61b92c51c41015ab22030e02218]),
(0x24514c27041960831898e1e,[0x192a6140268ce0,0x30a1325c238da0,0x118a4b8eb00820,0x1d6a4b48e0b000,0x308d4b8eb08800,0x1cd231490ace0,0x11ab3b80a49420,0x1dc95308d09800,0x348c3b92a09400,0x2403089c461d60,0x300608ceb6a5c0],[20535,20531,20519,20511,2,24583,53,37,20499,17,21,13,816,29,9,25,5,49,45,33,41,1204,1564,1684,420,436,944,668,1160,920,916,1164,1168,912,1068,932,292],[]),
(0x608454a66608c008380c9c,[0x35606094549d00,0x35c50308a59920,0xdc43b50a130a0,0x21ae218a910060,0x39a7228a012c60,0x25450b5c660160],[16439,20531,20527,20523,20519,936,820,37,25,49,13,284,21,53,540,41,408,9,1,20515,17,45],[]),
(0x1114454a66608c808780c9c,[0x14274918e6a160,0xd2269d0e2b080,0xd683b88c6a8a0,0xd68389ac2a880,0x11826b86b2a4e0,0xd68609aa3b8a0,0x14032344972d00,0x15447344b3b060,0x34a1231c349d60],[20535,20531,20527,20519,20515,1324,49,13,33,424,53,17,672,37,45,41,29,548,25,9,21,816,1,5,16,648,24587,1428,1168,1676,1292,684,676,1668],[]),
(0x1130454a66608c808780c9c,[0x1427491885b9a0,0x2d074b8a068480,0x24e02848c42da0,0x34c40ad0e4b000,0x11802b96768d20,0x15cb41d2268c80,0x35455a4e0605c0,0x38e82806b23440,0x3922090cb03500,0x38812b10748da0],[20535,20531,20527,20519,20515,1324,49,45,672,21,33,37,40,17,512,1,1692,8,53,524,816,9,648,5,948,1168,1036,1424,29,1028],[]),
(0x300c454a66608c808780c9c,[0xd222988c6b900,0x10c51246e68100,0x35071308e29860,0x35072304e2a460,0x35606094549d00,0x21c512460219a0,0x244b680a8219c0,0x11883a46e2ada0,0xdc8398aa6b040,0x10c7415c913460,0x92740dcd29880,0x3482299c941c60],[20535,20531,20519,20515,20507,20503,53,49,37,25,1428,17,556,13,33,45,416,21,9,41,1,29,280,16,5,1712,424,1288,1200,688,1560],[0x23356c4246a3b8202902b601242,0x2394835a54c7180143431402340,0xe6b16a4a0e62906208031603240]),
(0x3204454a66608c808580c9c,[0x34e81a4462b080,0x10c51246e68100,0xd222988e6b100,0x20ed218ae18040,0x20ed1246e200a0,0x19aa430411a5c0,0x250b6b086704a0,0x14274918873560,0x39076b046184a0],[20535,20531,20519,20515,944,180,33,1,804,37,25,9,17,29,49,53,21,45,41,13,5,556,296,1668,1712],[]),
(0x4b00454a66600c800780c9c,[0x11487140b69c40,0x20ed180ae21840,0x20ed2806e22440,0xae2044b6a500,0x1c057308a49960,0x4ed601c951960,0x9c4180a6429a0,0x18a13a18248dc0,0x1c6913086728a0,0x212b531a701880,0x20ee218a01a440,0x2d0c204ad70120,0x114569dcb10060],[20535,20527,20523,20519,436,44,37,25,33,296,13,776,9,1,41,556,45,29,17,53,21,24627,688,49,1044,5,160,1668,20511,1180,1280,1288],[]),
(0x85cac321a61008c8663218,[0x11850a50e30800,0x4ac22909038c0,0x21c62b08d0ac00,0x288c4b80231c20,0x18450212e0b080,0x21446142e33400,0x102b600ad30920,0x102b01d02724a0,0x25c61154709000,0x384d4b0e118140],[20531,20523,20519,1456,684,2,168,5,21,45,37,804,49,41,300,29,53,25,9,17,916,540,136,272,1704,912,176,1164],[]),
(0x5120454a66608c808780c9c,[0x140742c49239a0,0xa1219a24b900,0x1027015c95a1a0,0x244b4048e69800,0x24e02848e5b1a0,0x20e02988268d20,0x346b124e8238a0,0x216e4882569000,0x2d0c204ad70120,0x140371d0d22c40],[20535,20527,20519,20515,1324,296,33,9,776,21,37,684,45,25,40,53,1,41,13,49,948,29,17,512,1572,5,1692,1668,176,1200,556,1556],[]),
(0x7008454a66608c808780c9c,[0x10c500d2e409a0,0xa6205ae4ad00,0x20e02988e10da0,0x11c36a0e02a440,0x21a1125c531000,0x350e1246628080,0xa6205a942c40,0x11a742c40724a0,0xd27409a62b880,0x244b68488019c0],[20535,20519,20515,20507,20503,1428,25,37,53,556,21,13,416,49,33,45,44,1,9,41,17,29,1560,1028,256,1692,1292,1044,28679,276,1548,1200,1424,1288],[]),
(0xb0cc331819800f00000cde,[0x1d2c72c03088c0,0x102b600ad30920],[16423,16415,26,20531,1712,152,2,29,1460,37,676,21,18,5,45,13,24619,428,10,49],[]),
(0xac05c61e064cb01981200,[0x10c911dca0b400,0x2541610ad3adc0,0x30491b5ca59900,0x2141599cd13060,0x2ce24a9c5231a0,0x30471b5cb32140,0x2ce82b5c462920,0x1067115cb0a800,0x212b531a701880,0x24c541dcc0b400,0x20e2499cc0b400],[20535,20531,20527,20523,2,20487,53,49,1152,5,45,896,41,640,512,37,29,21,17,1076,33,25,13,816,9,428,296],[]),
(0x45c70f81898b0201983218,[0x28444950c03820,0x21ca324e208c00,0x28e82a48e0b400,0x11ca1150b0b000,0x212b531a701880,0x20a25188e09c00,0x20030b92432840,0x1dca3150d0ac00,0x29247150c0b400,0x10ca11c2e02d00,0x8ee4248608c00,0x28474900343020],[20523,20519,20515,20511,1572,2,20487,5,37,9,304,49,17,45,29,25,768,53,13,1704,148,41,21,33,544,1432,136,812,1692,1328,256],[]),
(0x78002600fac0671fcec6000,[0x8ca2918e0b400,0x1c51358331020,0x5ac028c3110a0,0xdc55344409c00,0x194d7142c12c00,0x11cd50c2712400,0x35842b80809840],[20535,20531,948,304,6,2,22,14,24603,49,9,1324,1436,53,29,33,17,41,25,45,37,1280],[]),
(0x1943c002181ea03c1f60cc0,[0x34815b1c511c60,0xc050ad8e125a0,0x48d7006911980,0x8e928d4c23560,0xce1289cb611a0,0x2d892b88d19c40,0x8e928c8c5b5c0,0x246a12080585c0,0x1cb0906613120],[20535,20531,20527,816,428,10,2,45,13,536,17,37,1168,25,53,24583,29,33,5,41,49,21,948,1316,944,420,520],[]),
(0x70c3cd661f8333c000001e,[0x1521191c2334e0,0x14eb3342320800,0x1d63099c02a080,0x14eb3388308800,0x1ca82242270cc0,0x8ec335c549060,0x14ed32c6170080,0x1587238cd12c60,0x11ca2996301c20],[20511,26,20503,18,24631,2,24583,10,29,1048,33,53,1176,37,13,49,5,684,45,1424,21],[]),
(0x4303c00218668c3c67e001e,[0x4a8219ae4b000,0x116332009285a0,0x38a8234024ac20],[16439,20527,20519,20503,18,24627,21,1332,45,2,37,176,41,10,33,1076,25,29,436,13,28699,5,49,180,688],[0xc3396969d48080622902ba02a30]),
(0x4343c0038078830f5878cc0,[0x244a1a00469560,0x52c581cd1a840,0x34812adc912060,0x244a1a1c469560,0xc290156c139a0,0x6a11dac59020,0x671298b0b5c0],[20535,20527,20519,20495,10,2,24583,37,13,45,33,29,17,5,49,25,21,41,53,1192,1160,1196,1076,1440,1416,428,1684,1444],[0x4434cb71d256286208028c02a0c]),
(0x424650b878013025060e16,[0x212b531a701880,0x28e5591c168040,0x8ca435c7224a0,0x2483395c643440,0x14ec435c4488c0,0x29211b5c560960,0x2ca0131c953460,0x28cb2302d71400],[16439,20531,20527,20523,20519,552,41,17,16,21,692,9,53,896,37,29,284,45,768,49,25,5,24611,1588],[])]

set_option maxRecDepth 9999 in
private def da_14_15 : Ds := [
(0x1054650b878013035060e1c,[0x344c42cae49c60,0x5246810c3acc0,0x524681cc32ce0,0x1568609ae4a860,0x34030a5c659d80,0x2924180ac72c40,0x392119965621a0,0x34050a5c762cc0,0x14e230c89435c0,0x14ec439a2490c0,0x24a619d826b900],[20535,20531,20527,20519,20511,688,49,21,1300,9,29,45,37,788,25,1,300,17,41,53,180,5,33,13,1052,948,1180,656,1416,1684,1160,1668],[0x22396a2b528198ec00431600885,0xe6b16a4a0e62906208031802a80]),
(0x10d0650b878013035060e1e,[0x524681cb3b0c0,0x35c65b0e908c00,0x30ea6b80959820,0x1d88599c168120,0x2cca3b1c90b400,0x35606094549d00,0x21ca49067118a0,0x3428025cb330e0,0x196461dcd02420,0x3809089aa590e0,0x3809095aa610c0,0x38230098459d40,0x39656a92018580],[20535,20531,20527,20519,2,24583,37,25,49,20511,21,688,29,9,45,5,788,33,53,17,13,300,41,1076,24619,1180,1676,1196,424,932,1688,1416,1664],[0xe6b16a4a0e62906208031a00a84,0xc311ca425a712ca308031a01260,0x2598ec4a9ae20d0508031002a80,0x259ccc4a9cd28d0408031003240]),
(0x10a9054b87801303586060c,[0x34a74918e30900,0x34280308e3acc0,0x186d29d814b900,0x196838da148180,0x30e568cce4ad00,0x200c225a23b8c0,0x34a041dc933080,0x1120405ae314e0],[20535,20531,20527,20519,20515,172,45,5,288,21,17,9,33,388,53,49,772,37,29,25,1,520,13,41,664,24,1588,308,1680,768],[]),
(0x2815054b878012035860e1c,[0x1ca14308e6a4c0,0x14e33352e61100,0x308e6a4253a0c0,0x308969cae30500,0x352e6106629d00,0x24837304629d00,0x25a2638a741860,0x2023395c669180,0x212b531a701880],[20535,20531,20519,1332,932,680,37,29,1436,53,33,788,17,49,520,25,24587,21,768,1040,1540,5,176,1692,24591,24579,820,1456,1580,676],[]),
(0x3015054b878013035860e1c,[0x35072852e610c0,0x1121401ae388c0,0x308e32428694e0,0x3524614e3438c0,0x1121401a5388c0,0x14e230dcd43120,0x3521438e560cc0,0x21657344c19d20,0x9844a90b28dc0],[20535,20531,20519,20515,20511,25,24583,37,21,292,17,9,520,29,680,53,768,1540,49,656,13,1456,33,788,436,28675,928,1436,932],[]),
(0x2150b0f818980cb01903ec0,[0x246a09d0e019a0,0x35434b90709400,0x2405091a6538e0,0x200e0b12250da0,0x1d0469941480a0,0x40e3344919d00],[20535,20523,20519,20515,2,20487,5,41,24627,29,896,49,17,25,796,53,536,45,9,37,272,33,168,136,1676,436,1060,1312,1712,28695,548,1280,1576,1692,256],[]),
(0x6a01054b878013035860e1c,[0x214c118642b520,0x352a4106e29840,0x1403221466b840,0x44651dae22c00,0x35c11194821400,0x14227214c69880,0x356851061101c0,0x358271066404a0,0x25ab2b04672060],[20535,20515,20507,20503,20499,20491,53,33,9,1416,25,1,45,1324,37,21,29,17,1176,49,13,41,5,1040,688,1696,1676,300,288,1668,272,820,680,540,1688,1160,180,1052,1556],[0xc7356a4a0e62906208031800194]),
(0x6a010c0b878013035860f1e,[0x1da9231c030500,0x39496b0a018440,0x30c33ad0170120,0x39845b4e300820,0x212b531a701880,0x31c85b52110060,0x35002a8c270c80],[20535,20531,20515,20507,10,24591,2,33,25,152,13,5,53,49,24623,544,804,1040,17,37,21,29,1052,41,664,1072,928,788,1664,436,1672,24619,180,432,1688,176,1196,1696,1076,816],[0x512da34a0e62314e00430e01045,0x512da3399286100153830e01105,0x55886d2218649d4e00430e02045,0x55886d618883a40153830e02105,0x2331671954e4112d00431803005,0x96b96c128a3390204182fa03141,0x97358b20cea289060802fa03144]),
(0x547c3980868c0c0660c9c,[0x28c3411ae2a4e0,0x1d2e40cca234a0,0x1d234348e29940,0x204d224e02b940,0x212b531a701880,0x28c24388d3a4a0],[16439,20523,20519,20515,20511,1572,37,796,21,25,664,49,29,41,24623,45,53,548,13,436,16,33,256,32],[]),
(0x170fc0c26018b03019832c6,[0x14e3a4a65a020,0x202b324ee00d40,0x56e518a8024e0,0x21635182703920,0x20a33a40b0a8c0,0x16609d2e51500,0x54938d6643800,0x20a9599c051c20,0x24220386a42cc0,0x286e49d000acc0,0x40e4286b49cc0],[20527,20523,20519,20515,2,20487,5,45,640,28683,29,944,148,37,816,140,28723,25,1304,41,1708,796,33,288,1700,552,20511],[]),
(0x302b014b878013035860f0c,[0x30e530dae48500,0x352440182338e0,0x1120405ac3b8c0,0x184c69120438a0,0x15c44a18230da0,0x18a141dcd62480,0x3428030eb32880],[20535,20531,20519,20515,20511,25,24579,37,21,432,768,29,17,1,49,13,53,680,28715,1540,552,656,308,33,140,1032,1664,664,1444,5,940],[]),
(0x402b014b878013035860f0c,[0x34672ad0a60920,0x186d6112e28500,0x202d6248e38cc0,0x3428038eb32880],[16439,20519,20515,20511,20507,20503,37,29,1436,45,21,532,25,53,24627,41,17,1332,1,9,33,13,1204,1036,49],[]),
(0x502a014b878013035860f0c,[0x3428030eb32880,0x1ca0405ae33080,0x11214018e334e0,0x248230dac2b900,0x20c2225cc69ca0,0x21c4494e3688c0,0x190063425224e0,0x202d6248e30ce0,0x31c72850a30c80,0x14e2339046b120],[20535,20531,1460,1328,53,49,37,29,45,21,17,41,13,5,9,1,33,25,768,692,1200,1196,1032,1036,564],[]),
(0x1141c016611830c36100cde,[0x312b3b80268c20,0x35606094549d00,0x258a3b8c308800],[16439,16435,20519,1456,420,10,776,13,2,5,24583,49,45,21,24619,53,24611,37,33,24607,24599,29],[]),
(0x2330f3181e7800006180cde,[0xce43152b409c0,0x116332009285a0],[16423,34,20511,26,24631,1432,160,2,37,29,18,21,24599,5,45,1552,53,49,10,24591,41,13],[]),
(0x2501c01581e0038c061b31e,[0x312e33464114e0,0x116332009285a0,0x19ae624e3208a0],[16439,16435,20519,1456,692,18,10,21,428,53,13,2,24583,5,49,37,24619,25,24611,800,29],[]),
(0x380119c33831e01f3ec6000,[0x19ae2a8070a040,0x29a92b8060a040,0x1543334070a040,0x5c96804619480],[16439,20523,1588,296,6,2,30,1072,9,22,24603,17,14,25,33,24595,1676,1076],[]),
(0x2c0071c63bf0f8000001df8,[0x250730c4509000,0x21a3338a0204e0,0x35023b8c500c20],[16439,16419,1588,288,6,2,20511,26,53,49,1200,21,18,9,14,692,41,33,45,37,29],[]),
(0x1fc1fdc7f1e7070e000000,[0xc050b88832440,0x86809125018e0,0x25033b80d13020,0x18a32380b12820],[20495,10,6,2,24615,34,30,50,42,22,18,24603,13,37,32823,45,53,25],[]),
(0x2540953061878023610321e,[0x15cb4b08d0a800,0x2dc53308809c00,0x2584698a303820,0x348c4b8aa08800,0x2dc4618a809c00,0x24e46980370820,0x1462852c73480,0x212b531a701880,0x39ab4b0aa08c00,0x182800969710e0,0x509581cc31c80],[20535,20531,20519,1072,180,2,5,37,25,804,17,1328,33,53,9,896,29,552,41,49,13,432,45,308,24623,1536,512,21,1176,272],[]),
(0x16815431801f030c271b300,[0xc2901dab63840,0xc260256c139a0,0x34290198e11060,0x2d20331ae19c40,0x116332009285a0,0x88768dc030520,0x30c13b4491a960,0x346e1118909800],[20535,20531,20527,20519,1068,10,2,420,37,5,13,29,384,20487,25,33,45,928,53,49,800,41,412,640,408,512,1024,944],[]),
(0x19415431801f038c671b300,[0x4451a18b6b800,0x9a95b8e018580,0x481956c6a420,0x34455b80708d80,0x2c070b46813980,0x3868111a901820,0x1c46aca208d00,0xce0709666a580],[20535,20531,20527,20495,10,2,20487,13,5,25,24615,1068,136,45,420,33,800,49,688,384,408,53,1692,29,21,948,144],[]),
(0x35023c007c78c3831860cc0,[0x34ac2052e19c40,0x20ac2392b19840,0xac20467119a0,0x9a81b920204a0,0x24ac221ae1ac40],[20535,20515,948,1568,668,18,10,2,21,784,33,13,384,5,400,28715,53,29,692,152,24615,25,664,648,45,41,37,1444],[]),
(0x4ac300cc67004c708018cde,[0x306e124c829c80,0x30ae220c919c40,0x8882b4e662860,0x11ac514ce1ac40,0x11063958e1a440],[20523,20511,20503,18,20495,10,2,21,13,28679,5,41,29,24631,436,684,1280,1168,896,168,156,1444,49,1032,680,37,24627,424],[0x519c825b12a7180143431400095,0x56296920c477180143431400415]),
(0x421654301999c02c6100cdc,[0x14ca5a503209a0,0x10e53344e5a060,0xd4b489ac2b880,0x34481b8c522560,0x9a723969194c0,0x25cd12860230a0,0x19c269c8818560,0xd46489a573080,0xd02314e473560,0xd46289ae23120],[20535,20519,20507,20499,20495,20491,53,37,13,25,180,5,9,17,8,1,49,29,41,33,24627,1040,21,552,45,688,432,256,1700,536,1164,1168,420,1668,1204,292,408,1160,548],[0x67048702da8514434b031200055,0x67354b41c20214434b031200215,0x619c8103568508ae6243120204a,0x61ad4d404e0208ae6243120220a]),
(0x5420f18199ecc8c6100cc0,[0x182b010ee1a040,0x491b1c7099a0,0x5601b0466b8e0,0x250730c4509000],[16439,20507,1332,1204,1432,164,2,5,10,13,384,21,37,53,1024,41,45,672,24607,400,160,49],[]),
(0x7000c0c787983030061b31e,[0x34c93806411500,0x19a27312439460],[16439,20519,34,20511,26,24627,180,2,29,37,5,18,24599,21,10,436,49,32811,45,13,912,928],[0xe5358b39928188a40802b20240c]),
(0x1c1ef001f9f038380e38000,[0xd254104709800,0x5cc100a922060,0xc807142763440],[20503,18,14,20491,6,2,34,26,24615,21,9,37,268,288,928,908,29,45,1328,1576],[]),
(0x133e3c187e60c0c00003fc0,[0x192341c4509000,0xc080b98711920,0xc2a101c9320e0,0xc4e0058641d20],[20519,34,20511,26,37,29,18,10,6,2,13,416,408,672,664,21,1328,1576],[]),
(0x873045064c18027b03e098,[0x15493818d0ac40,0x154c0344b3b820,0x1d2b134ae0b000,0x5003954e6b160,0x18a2ac4e0b4e0,0x1c055316e089a0,0x4aa039a25a4e0,0x2c480b4e071540,0x18b095c9688e0,0x48d7154202560],[20535,20531,20527,304,820,1288,45,9,168,41,5,49,53,25,1,17,37,21,33,164,29,52,944,172,1568,284],[])]

set_option maxRecDepth 9999 in
private def da_14_16 : Ds := [
(0x20f26330013f6013c0f8c00,[0x44c1b48e01d20,0xc08094e45b840,0x1060130e54b820,0x40b4b84d230e0,0x6d11dcb09120,0x1d691b44e0a000,0x116332009285a0,0x8695b8253a080,0x4ec181c24ac80,0xc2801dc911160],[20527,20519,812,420,10,2,20487,13,5,33,21,24631,53,948,648,37,45,1556,656,1052,1032,560],[]),
(0x4433041064c18023b03e1d8,[0x40e29d2d62c40,0x56c688ae3a800,0xee2a98b13420,0xae3a56c089a0,0x4aa689693b800,0x154c01d2b0b440,0x15874ac4e09800,0x1c0e0a1ac50960,0x4e55256e68800],[20535,20531,1332,816,296,2,168,5,49,41,1432,25,45,33,9,1160,53,37,1068,928,648,29,548,948,21,1536],[]),
(0x61806030010f5807b03fc00,[0x39801904a59820,0x212b531a701880,0x46921c0b139a0],[16435,16431,16403,14,20535,1332,17,1076,49,304,45,6,9,2,21,41,24615,37,24607,33,25,28699],[]),
(0x58402a30c0c18027a03c1f8,[0x29a93b80810c20,0x9a93b0ae0ac00,0x31a95b80612020,0x354b3944e08c00,0x40c2ad2d71c40,0x15cb4b40608c40,0x35606094549d00,0x1dc06a9630a040,0x1d2b5144e08c00,0x1d817354b12000],[20535,20531,436,1456,1292,6,2,304,9,13,49,41,33,1152,37,25,812,21,936,53,17,24611,412,804,676,404,1076,1068],[]),
(0x2b07833010f180720c41d8,[0x9a509c0b4b8c0,0x25cc2b44a09800,0x2cac3b44e0a000,0x54b481a6615c0,0x255a5cc3b440,0x44e034ec4acc0,0x2cac3904808c00,0x25c2330aa03420],[20535,20531,20527,20519,1068,2,176,5,21,33,640,41,13,32787,25,29,45,932,37,300,9,820,148,392,1304,49,1436,1536,24619,1204,280,940,412,1300],[]),
(0xa806630c10f400780ffc00,[0x118710dc00b520,0x116938c4e0a000,0x35606094549d00,0xdc2234ea02020,0x38861b10268140],[16439,20531,20527,20519,1076,304,6,2,33,9,41,45,1316,17,14,552,21,25,20511,668,1036],[]),
(0xac063306127401380fbc00,[0xd870880d23920,0x96938c2e02080,0x46e130e04b480,0x40e2352c12c60,0x30ed238050a560,0x35606094549d00,0x38491942a3a080,0x1c050a08270d60],[20535,20531,20527,20519,1068,10,2,176,13,45,49,5,520,424,37,1316,29,21,532,17,676,400,668,916,1672,1032,1552,1288],[]),
(0xce30e083d8007c07ff8000,[0x142b125481b880,0x8d2a9c808c40,0x282412c0d2b860,0x212b531a701880,0x14622380b42540,0x82a7008c2b460],[20523,20515,20503,18,14,2,6,20491,26,21,9,308,36895,1664,1184,53,24631,49,1536,24623,41,304],[]),
(0x456814a84e18022981b21c,[0x1d2e2a88d0ac00,0x154e3a5806ac20,0x1d2a281a40b960,0x15446818b0b8e0,0x35606094549d00,0x28e208c0d73160,0x1dcd0316451420,0x15493916e0b000,0x348b624e671420,0x11660144171d20,0x5c46818a2ace0],[20535,20531,20527,560,1332,1168,45,17,428,37,1,36,41,53,144,29,49,21,664,928,1416,5,640,24611,296,1152],[]),
(0x652814a84e18023901b21c,[0x1d2b228a808800,0x52a29dae59000,0x56469d2e2a800,0x1dcb228ac0a000,0x15c74b00d21820,0x2c8d3a8ae08800,0x25455982270da0,0x8a322cc7481c0,0x1ca80a88b70180],[20535,20531,20527,560,1332,1168,45,9,944,29,41,17,284,37,40,1,52,176,21,53,49,25,5,28707,33,16,940,1328,1688],[]),
(0x40aa814a84e18023981930c,[0x5ae015445a4e0,0x2c874a8ae0b400,0x2927105a303960,0x2c8a2b42e3a400,0x15cb20c0c09920,0x1893ac8e0a8a0,0x212b531a701880,0x24e6015a122dc0,0x1dcb228ad0a000],[20535,20527,20523,20519,1576,548,41,37,424,17,5,13,140,53,1,16,29,21,49,33,25,45,1040,9,928,664,24603,1328,168,164,1416],[]),
(0x502a814a84e18023981b30c,[0x18d0ac8a2b8e0,0x24e6038812ada0,0x1aa285c9590e0,0x2c822a927005a0,0x34222b96749000,0x154d0916e030e0,0x1166038a169d20,0x14416916e49800,0x2c822b80149da0],[20535,20527,20519,20511,420,140,29,53,1076,5,17,37,684,1,40,8,45,21,49,512,20,928,41,664,24627,24619,1156,688,1436],[]),
(0x5422814a84e18023981b31c,[0x44501d2a6b960,0x1d2c591cd080a0,0x14e6025cb68480,0xc74ac826b8a0,0x144169169018e0,0x1aa285c45a4e0,0x11a74b00e29820,0x1d2c6b82b28080,0x3566091c7480a0],[20535,20527,20519,20511,420,1052,37,29,164,45,21,684,49,8,1,17,664,512,16,41,5,1556,24587,53,1164,176,168,1420,9],[]),
(0x652830a84e18023901b21e,[0x58e02c8d3a8a0,0x5893b48e028a0,0x15cb2340c09920,0x29515cc59da0,0x2c8d4a8a708800,0x31272a88e0b400,0x28833ad0170040,0xaa22d890b8e0,0x3026020aa71c80],[20535,20531,20527,816,940,2,20487,5,17,37,9,284,25,45,1152,664,1280,29,41,53,33,13,49,28707,144,21,1588,1576,1688,1332,168],[]),
(0x5070b02666000fb00783cc0,[0x44b1b58e01900,0xc27010cc53840,0x46b101ca61900,0x2a4384b1b4c0,0x214d138cc08c00,0x4ea4006d11980,0x2904331c018440,0x86c7290709000],[20531,20523,20515,680,416,10,2,13,20487,5,29,17,53,45,21,1664,520,37,1408,904,41,33,1176,20507,25,180,49,688,948,172,24631,1424,1032],[]),
(0x21724c30007ecc0f6718000,[0x4401a56c2b880,0x140e0a0695b480,0xc0609c8e5b040,0x4c51816e13080,0x11a34ac0e0a0a0,0x212b531a701880,0x18ac21dc81ac40],[20531,20527,1200,940,548,10,2,412,13,5,176,648,17,1040,49,1544,404,800,21,32811,45,1044,1408,25,1664,37],[]),
(0x154f0281d800f0c6103e80,[0x5603b0ce1b440,0x30ca1902e12c00,0x4cc3a86e12000,0x1875184e09060,0x28ec0b86d12000,0x4830344862540,0xc3728e412020,0x382902d0230ce0,0x8241818671d40,0x20650a54671da0],[20535,20531,20527,20523,940,560,41,33,29,180,1,17,1028,25,45,53,5,428,9,49,48,28711,13,284,408,28695],[]),
(0x61410b241e001fe0387cc00,[0xd8a4082e22c00,0x467429c2011a0,0x82b521c023460,0x286e11c8d09400,0x2907181c468820,0x44c19c8a03500,0xd481348e09400,0x98d20c0b52020],[20535,20523,20515,808,536,10,2,20495,13,5,49,45,20487,33,25,17,53,1204,29,156,1416,37,24607,552,1696,1296],[]),
(0x69010b241e001fe038fcc00,[0x44c191cd02900,0xc25235c052040,0x35050a9c019040,0x5a85304e21c00,0x10020adac1b900,0x286d11c8e09400,0x102202dac52060,0x10a11a14e12da0,0xc4d2394802c20],[20535,20523,20515,808,10,20495,2,13,20487,5,49,29,45,21,1184,41,33,176,428,552,1304,1416,1536,648,24607,53],[]),
(0x2f08cc3ff604c4f8600000,[0x92628c8e09c00,0x4aa2344e32400,0x469134a602880,0xc8c2a9c130040,0x4d199c551020],[20507,20503,18,20495,10,2,20487,21,13,49,53,24631,904,784,5,412,164,29,1560,1544,672,41,37,1448,664,1040],[]),
(0x8a30a10a487800fe061ec0,[0x35606094549d00,0x35c231c2802d80,0x2c463b9aa08c00,0x18b10dae0a4e0],[16439,20531,20527,20511,20507,2,20487,5,45,25,24619,41,17,33,24615,9,49,1052,29,28695,53,308,37,21,1460,180,1572,908],[]),
(0x8a70a10a487800fe061ac0,[0x1a362c460b8e0,0x8c74b4040b980,0x503681cc39960,0x250730c4509000,0x18e95b1cd0a000,0x8c36392d09000,0x340e0a04b618e0,0x3169399cd0a000,0x8b484a2730c0],[20535,20531,20527,20511,20507,5,24591,53,45,25,1072,49,1,9,1164,29,17,172,548,41,21,13,37,33,44,256,1688,1460,928,180,1572,1564,1044,1672],[0xe6b16a4a0e62906208031c02842,0x25b98d521251902638031202882,0x50214b685c6624e410c31602940,0x25a4a40a1cc1b54638031203042]),
(0x8b30a10a487800fe060ec0,[0x316439941401a0,0x1cc26b80b62020,0x2d836b8e809800,0x1c362c4d39820,0x342a021cc39960,0x184d4b80561020,0x1dcc1b44b0a800,0x31cd118e909000,0x31696b80732020,0x316231c2d021c0,0x502681cb39980,0x184b4b42c71000],[20535,20531,20527,304,812,2,20487,5,45,9,904,25,21,41,17,664,53,49,33,29,37,1288,13,136,1072,172,1572],[]),
(0x628114281c18333c3f78000,[0xc0b0a4ad63840,0x16d2844c23860,0x44a1a08e031a0,0x106a115ae0ac00,0x118d1a84b09400,0x1c20b4aa22060,0xc2e02dac11480,0x682284e095a0],[20535,20531,20503,1204,1300,10,420,2,5,13,20487,33,49,1536,37,1024,24623,21,556,176,1568,784,45],[]),
(0x10530a10a487800fe061ec0,[0x212b531a701880,0x35cc5a42500cc0,0x26135c748d80,0x35c93982b02180,0x4e61a562039a0],[16439,20531,20527,20519,1324,2,20487,5,45,25,768,33,1076,21,24587,49,29,37,13,520,53,20511,41,136],[]),
(0x61410a243e001fe0307dc00,[0x98a00ce46a020,0x9830a90e01c80,0x3487188080b940,0x40e520e410da0,0x21cd60c4b09000,0x29c438c4d09400,0x4074298d20c40,0x30672382802c40,0x86c6900a0b900,0x214c081c323440],[20535,20531,6,2,9,53,17,284,41,21,1696,13,1700,304,29,1420],[]),
(0x29c87c3ff0e6078b000000,[0x104a0b4a91b8c0,0x46e21cc02a440,0xce6110ae0a400,0x192520c4d0a800,0x11c530c4d0a800,0x272152371840],[20519,20507,1560,688,1700,14,6,2,20491,17,564,916,9,21,41,37,28715,33,25],[]),
(0x16407410ac87800f4063e80,[0x34ec02c4e09860,0x44e19987481a0,0x46d1198703920,0x1ae49d8111860,0x30c36b82b49400,0x5a061d2b13860,0x358e1984b48400,0x5891984b6b800,0x34e91984e0ac00,0x2562681c660460,0x212b531a701880],[20535,20531,20527,20519,940,692,37,29,412,9,45,5,25,796,49,48,17,32803,1,53,172,13,308,152,1328,1436,1164,520],[0x93b9643158d428401842b6008c2,0xe6b16a4a0e62906208031e009c0]),
(0x22a2862038f0677fae00000,[0x82c215ae00cc0,0x40e61146115a0,0x4062b46a13080,0x443694ce23000,0x194460dae10400,0x80e0b08d2a8c0,0x8e330622b420,0x184c1b4ae09000],[20535,20531,20507,20503,1204,6,2,20491,9,13,37,420,908,53,1680,25,564,944,1316,45,29,820,1164],[]),
(0x213240f0007eb03c1f98000,[0xda20b009238a0,0x152b191cc08800,0x58d181c2224a0,0x116332009285a0,0x8862a5c118180,0x882a5c208da0,0x38892986712d80],[20535,20531,20527,1204,940,18,668,37,10,2,53,49,21,20495,13,160,5,1068,33,25,41,776,912,1152,29,692,1024],[0x7734cc5a9282906208032003600])]

set_option maxRecDepth 9999 in
private def da_14_17 : Ds := [
(0x21e241f0007fc0387e38000,[0x8882b56e0a400,0x144608dc022560,0x112b28c4c09800,0x1426039621a480,0x10464b96128060],[20527,20519,940,1316,18,14,20503,6,2,49,20491,9,308,21,1588,37,24603,25,53,45,780],[]),
(0x18424c306047c00f6778300,[0x44b191ae2a400,0x64615c24b420,0x8a7031c16a460,0x116332009285a0,0x30a7035c910460,0x44b1b52e030a0],[16439,20531,20503,816,404,10,2,13,20487,21,29,45,1296,24595,33,41,5,1076,24615,49,692,17,37,820,24623],[]),
(0x1c0ef000799830306183fc0,[0x46a3a1c600920,0x1c2d499c818040,0x250730c4509000,0x24e03284e0ad00,0x25860a06e12800,0x1d064b40e12c60,0x4cc389c91a000],[20519,34,20511,26,20495,10,18,2,5,20487,29,53,49,36887,45,41,37,13,948,432,24631,1280,1672],[]),
(0x5180c42386004fa09e03fc0,[0x90a1b0cb03820,0x4cd52dcc10060,0xc486196a03820,0x80e08d066a960,0x31a35a84e09c00,0x2d486344019c20],[20535,20531,564,1456,1296,10,6,2,20495,13,936,1564,536,784,552,20515,544,948,1196],[]),
(0x34030e003d8107387ff8000,[0x142b10dc053480,0x116332009285a0,0xca02394912c20,0x5cc2a9a410c00,0x144908da0229c0],[16439,20503,18,14,20491,6,2,26,21,32799,9,29,24627,948,33,1068,24623,45,1164,37,1536,49],[]),
(0x62211412a519034c8703ec0,[0xdab331c20a400,0x300909dcb1a040,0x29865b5c809400,0x824025cc68cc0,0x1903509cd01020,0x116332009285a0,0x2007095ca63560,0xdab1398901820],[20535,20531,20515,20491,2,20487,5,53,9,24623,49,33,1204,37,21,520,17,29,45,688,25,24603,41,1700,1052,1684,1696,1040,1664,1024,1076,940,1072,1672,408,180,176,160,136,13,680],[]),
(0x22251452a519034c8503e80,[0xd09588a138180,0x250328964634e0,0xd09589c038580,0x2845321c1201a0,0x284b321cd09000,0x1dab231c9408a0,0x308369dc512120,0x2506289cc69c80,0x2c451a1c0604e0,0x300509dc240d60,0x39a7500a141880,0x4ea1a1cc00960,0x3409509c8204c0,0x118a4a1c7289a0],[20535,20531,20515,20511,180,540,53,5,16,49,33,9,29,1,24623,17,308,25,45,13,41,37,428,21,24599,1072,1696,1672,1304,1028],[0x23b123680ca0ac8871431c00095,0x261d440a1696986071431c00191,0x2599236818a09c882b831c03006,0x232d440a0e96b0602b831c03102]),
(0x340043c66067f000061b300,[0x2007098a220dc0,0x250730c4509000,0x34c53858220dc0],[16439,16419,1588,1200,928,26,33,664,18,29,2,5,20487,21,384,10,45,37],[]),
(0x5430c0606004fa01f03fc0,[0xc0d089c652160,0x35606094549d00,0x58b1a1a603840],[16439,16431,16427,20531,1200,808,41,944,45,428,53,10,13,6,29,17,2,37,21,20515,32791,49,33],[]),
(0x60a1052606064cb01981e18,[0x35606094549d00,0x4083acc971180],[16391,2,20535,20531,20527,1332,5,20519,49,1060,25,29,936,45,9,300,17,20507,53,33,37,28695,41,13],[]),
(0x481442b0520b30c02760f0c,[0x10e852dcc698a0,0x2969299cd610e0,0x3581391c532d40,0x212b531a701880,0x18a06b1c75a880,0x1c82315cd5a980,0x2d48315cc21da0,0x18a1635c752c80,0x31a221dca598a0,0x14c8391cc5a9a0],[20535,20531,20527,20523,20511,25,24579,53,45,29,680,41,21,1152,49,13,9,1,33,532,17,37,5,24611,796,1460,560,1576,1692,820,940,1436,1688,1432,1284],[0xe6b16a4a0e62906208032201430,0x629cd5a4e81102331431c01450,0x7358a5a507208a618431c014a0,0x391024ad8e6a82619431c01830,0x120875a5aa6382619431c018c0,0x408e44adcc534a330431c02430,0x21c485a54d730a330431c024c0,0x6b94c4ac443a02331431c02850,0x531ae4ac8241ca618431c028a0,0xe52d8d424a439862080322028c0]),
(0xbc070e660660f3c0000000,[0x1868280e470820,0x102b600ad30920,0x142c00c4621dc0],[16415,26,16407,18,16399,10,24631,29,1176,21,180,13,2,5,53,24627,24623,37,45],[])]

set_option maxRecDepth 9999 in
private def La_1 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_0_0 : ∀ p ∈ mp da_0_0, St 0 1 [(10, 17635291972269)] 0 La_1 p :=
  bat_ok (by decide) (by decide) da_0_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_0 : (mp da_0_0) = [0] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_1 : Cov 0 0 [(10, 17635291972269)] 1 La_1 :=
  step (W := 1) (by decide) (by decide) s0 (ea_0 ▸ ga_0_0)

set_option maxRecDepth 9999 in
private def La_2 : List ℕ := [1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_1_0 : ∀ p ∈ mp da_1_0, St 0 1 [(10, 17635291972269)] 1 La_2 p :=
  bat_ok (by decide) (by decide) da_1_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_1 : (mp da_1_0) = La_1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_2 : Cov 0 0 [(10, 17635291972269)] 2 La_2 :=
  step (W := 1) (by decide) (by decide) ca_1 (ea_1 ▸ ga_1_0)

set_option maxRecDepth 9999 in
private def La_3 : List ℕ := [6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_2_0 : ∀ p ∈ mp da_2_0, St 0 1 [(10, 17635291972269)] 2 La_3 p :=
  bat_ok (by decide) (by decide) da_2_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_2 : (mp da_2_0) = La_2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_3 : Cov 0 0 [(10, 17635291972269)] 3 La_3 :=
  step (W := 1) (by decide) (by decide) ca_2 (ea_2 ▸ ga_2_0)

set_option maxRecDepth 9999 in
private def La_4 : List ℕ := [30,56]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_3_0 : ∀ p ∈ mp da_3_0, St 0 1 [(10, 17635291972269)] 3 La_4 p :=
  bat_ok (by decide) (by decide) da_3_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_3 : (mp da_3_0) = La_3 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_4 : Cov 0 0 [(10, 17635291972269)] 4 La_4 :=
  step (W := 1) (by decide) (by decide) ca_3 (ea_3 ▸ ga_3_0)

set_option maxRecDepth 9999 in
private def La_5 : List ℕ := [504,348,960]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_4_0 : ∀ p ∈ mp da_4_0, St 0 1 [(10, 17635291972269)] 4 La_5 p :=
  bat_ok (by decide) (by decide) da_4_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_4 : (mp da_4_0) = La_4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_5 : Cov 0 0 [(10, 17635291972269)] 5 La_5 :=
  step (W := 1) (by decide) (by decide) ca_4 (ea_4 ▸ ga_4_0)

set_option maxRecDepth 9999 in
private def La_6 : List ℕ := [7672,12760,16320,31744]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_5_0 : ∀ p ∈ mp da_5_0, St 0 1 [(10, 17635291972269)] 5 La_6 p :=
  bat_ok (by decide) (by decide) da_5_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_5 : (mp da_5_0) = La_5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_6 : Cov 0 0 [(10, 17635291972269)] 6 La_6 :=
  step (W := 1) (by decide) (by decide) ca_5 (ea_5 ▸ ga_5_0)

set_option maxRecDepth 9999 in
private def La_7 : List ℕ := [507840,1576734,2064384,638720,802240,1047552]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_6_0 : ∀ p ∈ mp da_6_0, St 0 1 [(10, 17635291972269)] 6 La_7 p :=
  bat_ok (by decide) (by decide) da_6_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_6 : (mp da_6_0) = La_6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_7 : Cov 0 0 [(10, 17635291972269)] 7 La_7 :=
  step (W := 1) (by decide) (by decide) ca_6 (ea_6 ▸ ga_6_0)

set_option maxRecDepth 9999 in
private def La_8 : List ℕ := [31965120,201581048,140918720,66059264,266338304,108920862,146280220,134184960,118463488,101694464]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_7_0 : ∀ p ∈ mp da_7_0, St 0 1 [(10, 17635291972269)] 7 La_8 p :=
  bat_ok (by decide) (by decide) da_7_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_7 : (mp da_7_0) = La_7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_8 : Cov 0 0 [(10, 17635291972269)] 8 La_8 :=
  step (W := 1) (by decide) (by decide) ca_7 (ea_7 ▸ ga_7_0)

set_option maxRecDepth 9999 in
private def La_9 : List ℕ := [8387558400,51556130296,41003752952,13722170112,68451041280,27900510712,37782544856,60145033720,5778062976,51572654016,17045618688,34357641216,8538316800,25902940160,30197383168,32344604672]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_8_0 : ∀ p ∈ mp da_8_0, St 0 1 [(10, 17635291972269)] 8 La_9 p :=
  bat_ok (by decide) (by decide) da_8_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_8 : (mp da_8_0) = La_8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_9 : Cov 0 0 [(10, 17635291972269)] 9 La_9 :=
  step (W := 1) (by decide) (by decide) ca_8 (ea_8 ▸ ga_8_0)

set_option maxRecDepth 9999 in
private def La_10 : List ℕ := [0x1f1f3effc00,0x1800fe07bfc0,0x1c00771c1df8,0x130c01e7bfc0,0x781f3e39c00,0x3f3f7ff8000,0x1ff000000000,0xc7f80001df8,0x130c02760f1e,0x123c0276431e,0x2c98c038dd8,0x33331e7b300,0x540f7940cc0,0x1f78f039c00,0x1500f671b300,0xffff0000000,0x3ff80e38000,0x4c8cc01e1d8,0x118c01f83dc0,0x918cc03e198,0x1308c26fbc00,0x1c00f6183fc0,0x138077ff8000,0x26158662680,0xcff00003fc0,0x1801fc0ffc00,0x7f7ffe00000,0xc07f7e00000,0x3fcf6180000,0x9f7fc000000,0xf07f1e00000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_9_0 : ∀ p ∈ mp da_9_0, St 0 1 [(10, 17635291972269)] 9 La_10 p :=
  bat_ok (by decide) (by decide) da_9_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_9 : (mp da_9_0) = La_9 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_10 : Cov 0 0 [(10, 17635291972269)] 10 La_10 :=
  step (W := 1) (by decide) (by decide) ca_9 (ea_9 ▸ ga_9_0)

set_option maxRecDepth 9999 in
private def La_11 : List ℕ := [0x7e3f3f7ff8000,0x6000ff01e7bfc0,0x700700f1e7bfc0,0x780070771c1df8,0x60ec0c071c1df8,0x31ff000007bfc0,0x4c18027b03e1f8,0x487800fe063fc0,0x4718027b1381f8,0x7000f70e07bfc0,0xe1c0135860f1e,0x5073043e06331e,0x780073871c1df8,0xb130c01e3bdc0,0x78030301e7bfc0,0xf0781f3e39c00,0x1606c73860031e,0x1606c1f1e98c00,0x5803c4f1f80cc0,0x1f03f3f0e38000,0x6001fe03effc00,0x4c1801f3effc00,0xfe7f7ffe00000,0x3ffff000000000,0x1e073bc066001e,0x38ff8000001df8,0x20b30c02760f1c,0x1492cc0311c0de,0x1892cc0311c0de,0x24b23c0276431c,0x622c98c038998,0x2a0f0a0061b31e,0x66f0ac0678300,0x130540f4940cc0,0x1501f78a039c00,0x2a0540f7940cc0,0x1601f7c9818c00,0x7ef0f01e78000,0x5401f78b039c00,0x7ef8f80e38000,0x7ec3b319e0000,0x341500f271b300,0x1feffff0000000,0x300ff7f0000000,0xff8f70e000000,0x461800fc09bf00,0x13118c00f83dc0,0x2a04c8cc01e1d8,0x461801fc0fbc00,0x4c118277ef8000,0x222918cc03e198,0x7001f60c0ffc00,0x4e00f7ffe00000,0xfff00f1e00000,0x33fe00000ffc00,0x6003fc07ff8000,0x27effc00000000,0xff9f60c000000,0x23effe00000000,0x3e0ff0f0000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_10_0 : ∀ p ∈ mp da_10_0, St 0 1 [(10, 17635291972269)] 10 La_11 p :=
  bat_ok (by decide) (by decide) da_10_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_10 : (mp da_10_0) = La_10 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_11 : Cov 0 0 [(10, 17635291972269)] 11 La_11 :=
  step (W := 1) (by decide) (by decide) ca_10 (ea_10 ▸ ga_10_0)

set_option maxRecDepth 9999 in
private def La_12 : List ℕ := [0x1f87e3f3f7ff8000,0x30003fe01f3effc00,0x38001ef0f01e7bfc0,0x2387000f0f1e7bfc0,0x3801c01f1f3effc00,0x3c001e0f70e07bfc0,0x303870383f7ff8000,0xf831f8f00007bfc0,0x3f8fe7f7ffe00000,0x187fe000001e7bfc0,0x26060047b80fc1df8,0x24c6007887c039df8,0x243e0047b881c1df8,0x219e000ff01e7b300,0x7070058270e3e1f8,0x281d81300c1e7bfc0,0x24c4c11887c039df8,0xe06608c0c07e0cde,0xa66608c808780cde,0xb878013035860f1e,0x1e0780070771c1df8,0x3019e130cc061b31e,0xe00e6bc3c066001e,0xb060ec08070c1df8,0x2c00cef8780e001f8,0xe3bf1f8000001df8,0xf01cf780730001f8,0x1c7fe00000007bfc0,0xb04c18007b03e1f8,0x1064c18027b03e1d8,0x30c0c18027b03e1f8,0xa84e18023981b31e,0xc84e18023981b31e,0xe0487800f6063fc0,0x10a487800fe063ec0,0x10ac87800fe063e80,0x10e487800fe063cc0,0x10e4878033998301e,0x12a499800fe01bec0,0x281d800fcc6183fc0,0x20a487800fe063ec0,0xe199ff00c0003fc0,0x318087800fe063fc0,0x544718027a1381f8,0xc44718027a1381f8,0x33010f1887c0c61f8,0x2284598033991831e,0x23c6006798ce001f8,0x1607000f70607bfc0,0x307b018070e07bfc0,0x2c04c0876730c61f8,0x24c4c087e700c61f8,0x3c001e7070e07bfc0,0x228e1c0135840f1c,0x4a0e1c0135060e1e,0x78660438c066331e,0xad073043e06321c,0x4ad073043c06321c,0xc1d073040e06331e,0xca5193048c018cde,0x1285070c439903fc0,0x12a519034c8703ec0,0x278207f00c061b31e,0x260600271f4efe000,0x320b130c01e1adc0,0x1e078030301e7bfc0,0x33801e0f7ffe00000,0x6398e3f3f71c0000,0x16009e0f736603300,0x14189e4c73e003300,0x1503c140070ec61f8,0xc6387330061e001e,0xa81606c23860031e,0x1481606c73860031e,0xe0178f333006001e,0xb8178f383006001e,0xc609e3f436780000,0x62160631f16c3000,0x1481606c1f1e98c00,0xb018e3f1f70c0000,0x7e21ecff00000cc0,0x1885800f636663300,0x2c00ce9f1fc0c6000,0x2885800f636663300,0xc78fe7f70e000000,0x18ffc000003effc00,0x2606004fb01f83fc0,0x38003ee0e03effc00,0x584c1801f1efbc00,0x3c00c0601f3effc00,0x30007fc03f7ff8000,0x2606003f3f7ff8000,0x7f9feffff0000000,0xffbffff000000000,0x99c78c3cc618001e,0x20a1864fb31983200,0xc393f6718c0c6000,0x3ff1e7070e000000,0x8520b30c02760f0c,0x102a0b30c02760f1c,0x30520b30c02760f0c,0x621492cc0311c0de,0x2849492cc0311c0d6,0x3c3c147183e01c00,0x13006690ac0678300,0x2a0066f0ac0678300,0x39be13c031e60000,0x981501f48a039c00,0xa807ef0a01e78000,0x1501501f78a039c00,0xb007ef8980e38000,0xa807ef0ac0678000,0x1501601f7c9818c00,0x1902a0540f7940cc0,0x1501581f7ca018c00,0xb007ee78730c0000,0xb807efc8c0618000,0x3fbc1e01f3e00000,0x2a007ef0b01e78000,0x3fbe1f00f1e00000,0x3fb317807ce00000,0x1a05401f38b039c00,0x2a007ef8b80e38000,0x3fb311f60ce00000,0x34007e43b319e0000,0x3000ff807ffe00000,0x26007effff0000000,0x2306001fc070f9c00,0x98461800fc0fbc00,0x15013118c00f83dc0,0x98479800fc0f8c00,0x2306003fc07ef8000,0x2604604f7f7e00000,0x260470477f7e00000,0x27003effff0000000,0x27801effff0000000,0x7ffc01f1f0000000,0x19ff8000007ff8000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_11_0 : ∀ p ∈ mp da_11_0 ++ (mp da_11_1 ++ (mp da_11_2)), St 0 1 [(10, 17635291972269)] 11 La_12 p :=
  st_append (bat_ok (by decide) (by decide) da_11_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_11_1 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_11_2 (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_11 : (mp da_11_0 ++ (mp da_11_1 ++ (mp da_11_2))) = La_11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_12 : Cov 0 0 [(10, 17635291972269)] 12 La_12 :=
  step (W := 1) (by decide) (by decide) ca_11 (ea_11 ▸ ga_11_0)

set_option maxRecDepth 9999 in
private def La_13 : List ℕ := [0x1fc3f8fe7f7ffe00000,0x30000ffc01f1f3effc00,0x3800f003e1f1f3effc00,0x23838003e1f1f3effc00,0x3c000781ef0f01e7bfc0,0x31c1c07000f0f1e7bfc0,0x303d80600f0f01e7bfc0,0x71c1f87e3f3871c0000,0x187ff0000001f3effc00,0x26030011f700fe07bfc0,0x27030018f380771c1df8,0x241f0018f38c071c1df8,0x24c30021ef0c01e7bfc0,0x21e30003fe01f3e39c00,0x23c30011f708f007bfc0,0x38000fbc1e01f3effc00,0x7038008eb8380fc1df8,0x2862c00f1e0070e39df8,0x281e6020fc03871c1df8,0x2862c040e6078f039df8,0x20cf8001ef0f01e7b300,0x3c00079e0f0f01e7bfc0,0xe028c4c00707f039df8,0xc0e985800c0c1e7bfc0,0xa628c4c00787c039df8,0x703801604f0f1f83fc0,0x3381806001f1f3effc00,0x24c2604610fc01e7bfc0,0x3c00701c01f1f3effc00,0xe03302301807f039df8,0xa63302310087c039df8,0xe033010e076730c61f8,0xc0f6001e0ccc6183fc0,0xb83c004e0758303e1f8,0x1e03c001e0f70e07bfc0,0x2860f04cf80070ec61f8,0x3e000781e7070e07bfc0,0x1c00e181ef0301863fc0,0x180ce1a18f0301863fc0,0xcc0e1e1ec0001863fc0,0xe0303930181fc0ffc00,0xf03219180c0f6183fc0,0xc63039308087c0ffc00,0x181f03870383f7ff8000,0x3800c383fe01830ffc00,0x3060c3c0fe01830ffc00,0x2980c3c3f801830ffc00,0x303c380e07f7ffe00000,0x19823c00f9867ce001f8,0x9e23c40f8067ce001f8,0xe00bc1ce670730001f8,0xb00dc38f070001c1df8,0x2c007c38ec7380001df8,0xfc1c7f1e0000007bfc0,0x30001ff803f3f7ff8000,0x3800e007e3f3f7ff8000,0x3fc7f9feffff0000000,0xf00e3df007380001df8,0xe60fc70e60000039df8,0x1c3ff800000001e7bfc0,0x10c26060053ac2760f1e,0x308c6060053ac276431e,0xa827060058873039df8,0xc827060058873039df8,0xe024c6007807c039df8,0x10c2466006c93c098f1e,0x108e466006c93c09c31e,0x10b24c6007887c038dd8,0x11c2466003cc36060cde,0x12c2706006c931898f1e,0xc825c60058878039df8,0x128e49e0053ac816431e,0xd0266600833c6180cde,0x3c00079e033331e7b300,0x114207e0033cc671b300,0x115207e003cc37940cc0,0x113219e000ff01e1b300,0x214207e0033cc671b300,0xccd87fe000001e7b300,0x230707005827063e1d8,0x540707004c23261b31e,0x15681d81300c1e53e80,0x542985810c03671b31e,0x50e81d81300c1e63fc0,0xb24c4c11887c038dd8,0xae4c4c11887c0391e0,0x2b24c4c118878038dd8,0xa827043140873039df8,0xa624c4c10087c039df8,0xaa24c4c110878039df8,0x1502464610c8361e0cde,0x14c27041960831898f1e,0x450e0606b020199b21e,0x30c106198c3fc0000cde,0x940e0618a0300760cde,0x454a66608c808780c9c,0x30c10658103f01860cde,0x60ca66608c008180cde,0x73278419c3300000cde,0x114b878013035840f1c,0x514b878013025840f1c,0x3c00218668c3c67e001e,0x650b878013035060e1e,0x1054b878013035860e1c,0x10c0b878013035860f1e,0x10d0b87801c0c461a0de,0x7c3980868c0c0660cde,0x3014b878013035860f1c,0x1c0166198033c6180cde,0x71ce3bf1f8000001df8,0x1501e0500070771c1df8,0x15306187c033610321e,0x953061878033610321e,0x943181990cc36100cde,0x90f019e130cc060331e,0x15431801f038c671b300,0x1433019e130c0061b31e,0xfc3981980303061b31e,0x19431801f03cc671b300,0x2503018790cb01e78cc0,0x254301999c02c6100cde,0x2c0c787983030061b31e,0x450e009eb3231983200,0x4cd1e1f8c3cc000001e,0x940e009eac3c0700cc0,0xe004face6718c0c6000,0x3800e00e6bc3c066001e,0x160233c00f8780e001f8,0x1882c003ed8780e39c00,0x2c001fbf0f8070e38000,0x2882c003ed8780e39c00,0x1fdc7f1e7070e000000,0x99e3c30f9860c0001f8,0x20c0c613f6c13c098c00,0xce09fdf007c00e38000,0x845064c18027b03e198,0x1031064c18027b03e1d8,0x3045064c18027b03e198,0x3441064c18027b03e1d8,0x3840060c18027b03e1d8,0x2a30c0c18027a03c1f8,0x9830c0c18027b03e1f8,0x7833010f180730c61f8,0x21e30010f1867f0001f8,0x25030c0c18027b03e1f8,0x2814a84e18023981b31c,0x2830a84e18023981b31e,0x2890a84e18023981a31e,0x1900f81673c03186001e,0x240f0019ef0cc0003fc0,0x2850e0499800f601bec0,0xf0281d800f0c6183fc0,0x240f06067c0306778300,0x8a10a487800fe061ec0,0x10510a487800fe063ec0,0x20a50a487800fe061ac0,0x10b241e001fe038fcc00,0x30a10a487800fe061ec0,0x34810a487800fe063ec0,0x1708787fcc306718000,0x38800a087800fe063ec0,0x4550ac87800ae063e80,0x4990ac878009e062680,0x6050ac87800ee063e80,0x7410ac87800f4063e80,0x8d10ac87800fe062e80,0x1152864063c337f58000,0x10510ac87800fe063e80,0x16410ac87800fc063e80,0x7410e487800f4063cc0,0x8d10e487800fe062cc0,0x113281c600f3c7f98000,0x10710e487800fe063cc0,0x10e243e001fe030f9c00,0x240f181870cc0198331e,0x10d10e4878033998201e,0x10f241e00738ce06001e,0x2512a499800fc01bec0,0x3512a499800f401bec0,0x5212a4998007e01bec0,0x5a12a4998007e019ec0,0x12a24c6001fe00efdc00,0x8852a499800fe01bac0,0x24c306067c00f6778300,0x154298418330f7f78000,0x10512a491800fe01bec0,0x14512a491800be01bec0,0xd02e04608333186331e,0xd4298418230f7f78000,0x2862c003f8760c0ffc00,0x114281c18333c7f78000,0x113281c60c3f0180331e,0x2862038f0677ffe00000,0x30c081d800fcc6183fc0,0x243f00067c0306778300,0x10a20a487800fe061ec0,0x87c3ff0e6078f000000,0x160318087800fe063fc0,0x23c08199ff00c0003fc0,0x620544718027a1381f8,0x23830013f5887003fc00,0x28c0c44718027a1381f8,0xa830c10f408730ffc00,0xa633010f0087c0c61f8,0x330087c610fc06183fc0,0x3180c3c318760c0c61f8,0x18830c10f408730ffc00,0x18633010f0087c0c61f8,0x30e083d8107387ff8000,0x24832010f1887c0c61f8,0x24a32010f1887c0c41f8,0x380067a60f0cf0003fc0,0xc41607000f60607bfc0,0x2c0067be0f00f0003fc0,0x1181607002758303e1f8,0x1301606000f70607bfc0,0x2441607000f60607bfc0,0x2c00607000f70607bfc0,0xe3df87e00000007bfc0,0xe02c04c0076730c61f8,0x10c2c0418931fc0fbc00,0x278103bcf980000c61f8,0x3060c04c0876730c61f8,0x8a24c4c087e700c41f8,0x150246460c3b3006331e,0x26623030fe70000c61f8,0x3c000f9c0e0e03effc00,0x1c036001e30cf6183fc0,0x18c36001f00cf6183fc0,0x2c021c20e3fc07ff8000,0x23c0079feffff0000000,0x128228e1c0135800f0c,0x5c61e064cb01983e00,0x15478660438c064321c,0x130078660438c066331e,0x283260219c030611b2c6,0x6484ad073041c06321c,0x45e864868cc06183e00,0xb0f019e130cc000331e,0x1141285070c439903fc0,0x11412a519034c8703ec0,0x11452a519034c8703e80,0x19021e3013c03679801e,0x180e78201f00c061b31e,0x26030008e3f477fc0000,0x64260600330f46fb000,0x31804383ee77f3000000,0x1600738ce9f1f00c6000,0x140c679983f3c6180000,0x1e03c00c0601f3effc00,0x7c0f80fe7f0f1e00000,0x150198460c0801e7bfc0,0x16004f83ef8780039c00,0xc41600e6236c780001e,0x43ce6267f000061b300,0xd014189e0c33e003300,0x141c4f930e7e000c6000,0xd81cc43e0007cec6000,0xa1cb3b3f1800c0c6000,0x2900c609e3f436780000,0xf00e7de00f300003fc0,0x1c7ff000000003effc00,0x1062606004fb01f83dc0,0x30c0606004fb01f83fc0,0x16038003ee0603effc00,0x307d80600e0e03effc00,0x26030009e3f4f7f80000,0x320584c1801f0ebbc00,0x33800f83effff0000000,0x18ffe0000003f7ff8000,0x26030013f601fc0ffc00,0x38001fb81c03f7ff8000,0x582606003f1f7ef8000,0x3c00601803f3f7ff8000,0x30003ff007f7ffe00000,0x2603000fe7f7ffe00000,0x7fcffbffff000000000,0x1c0099878c3cc618001e,0xc3c99d8630c06160300,0x10a20a1864fb31981200,0x20a0c393f6718c0c4000,0x2c020a1864fb31983200,0xc3c9fd9e30c06180000,0x42b0520b30c02760f0c,0x326849492cc021140d6,0x13003c24147183e01c00,0x3e1e050e383f0038000,0x30d38518033f6060000,0x6c061d18330f01e0000,0x980a807e90a01e78000,0x1a02a007e78b80e38000,0x3fce1c66cc3c0000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_12_0 : ∀ p ∈ mp da_12_0 ++ (mp da_12_1 ++ (mp da_12_2 ++ (mp da_12_3 ++ (mp da_12_4 ++ (mp da_12_5))))), St 0 1 [(10, 17635291972269)] 12 La_13 p :=
  st_append (bat_ok (by decide) (by decide) da_12_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_12_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_12_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_12_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_12_4 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_12_5 (by decide +kernel))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_12 : (mp da_12_0 ++ (mp da_12_1 ++ (mp da_12_2 ++ (mp da_12_3 ++ (mp da_12_4 ++ (mp da_12_5)))))) = La_12 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_13 : Cov 0 0 [(10, 17635291972269)] 13 La_13 :=
  step (W := 1) (by decide) (by decide) ca_12 (ea_12 ▸ ga_12_0)

set_option maxRecDepth 9999 in
private def La_14 : List ℕ := [0x1fc1fc3f8fe7f7ffe00000,0x60000ffe007e3f3f7ff8000,0x700007df07c01f1f3effc00,0x78007800f83e1f1f3effc00,0x7000f001f87e3f3f7ff8000,0x780007c0fbc1e01f3effc00,0x7c0003c079e0f0f01e7bfc0,0x603dc03801e0f0f01e7bfc0,0x47038001f87e3f3f7ff8000,0x6381c038003e1f1f3effc00,0xfc01fc3f8fe0f0f1e00000,0x1f8187f0f800001f3effc00,0x3fc3fc7f9feffff0000000,0x307ff80000001f1f3effc00,0x4c0300087de00ff01e7bfc0,0x4e03000f841e700f1e7bfc0,0x49c3000f841f800f1e7bfc0,0x483f00087de100f01e7bfc0,0x4f0300063e70070771c1df8,0x4c1f00063e70c0c071c1df8,0xe03800b811e0f0fe07bfc0,0x5302c021c00ec7c771c1df8,0x501ec021c180c7c771c1df8,0x50c2c00787800f0f1e7bfc0,0x41e3800f003e1f1f3e39c00,0x49c26023841f800f1e7bfc0,0x1c028c26001e0ff01e7bfc0,0x1862982c000e071f3effc00,0x14c28c26001f0fc01e7bfc0,0x1c033011c07007f80e39df8,0x18636003c0c1e0070e39df8,0x1703c002380eb8380fc1df8,0x3c03c000781ef0f01e7bfc0,0x601cf0260670070771c1df8,0x40cfc000781ef0f01e7b300,0x3801660c380e7860c039df8,0x300dcc186018c0c01e7bfc0,0x2861660c3c0e6060c039df8,0x1c030e16018007f80e39df8,0x186301dc03006078f039df8,0x1e03461300c00707f039df8,0x17030e16040107380e39df8,0x1f02f020387038380e39df8,0x31c31c1c07000f0f1e7bfc0,0x606181f303018078f039df8,0x5300ce383870c0c00e39df8,0x1c0071d7c1f007380001df8,0x160303d80400f0701e7bfc0,0x3c01c1c63870c0c071c1df8,0x38619e0f030180070e39df8,0x580063df83e00f00007bfc0,0x1c3dfc3f800000001e7bfc0,0x71c71c1f87e3f3871c0000,0x380087c3c30f8078f039c00,0x3c014cc07818f0c01e7b300,0x306119d03c01e01f3ec6000,0x1fcfc1f87e00f0f1e00000,0x70000fc63e70c7c771c0000,0x63000fe03e70c7c771c0000,0x1e00e3ef801e7000007bfc0,0x1f00f1f9c00e000071c1df8,0x1cc1c3df818000001e7bfc0,0x387ff8000000001f3effc00,0x16026030001f700fe07bfc0,0x21826030014f5827b03e1f8,0x610c6030011f700fe063fc0,0x60e06030014f5827b1381f8,0x61c06030011f700fe07bfc0,0x15027030010f380771c1df8,0x19027030010f380771c1df8,0x1c027030018e380771c1df8,0x23024c3000e78c43666331e,0x220e4c3000e78c43e06331e,0x21324c3000e78c43e60331e,0x21c2703001a72c135860f1e,0x25827030018f380770c1df8,0x620c4c3000e78c43e06331e,0x61304c3000e78c43e60331e,0x60e07030018f380771c1df8,0x1602663000f107600e39df8,0x1a02663000f107600e39df8,0x218241f0018f38c070c1df8,0x21c244f001a72cc05860f1e,0x216241f0018f38c07101df8,0x238241f000cf98600ec61f8,0x270250f000e78c30666331e,0x260e50f000e78c30e06331e,0x253250f000e78c30e60331e,0x501ec0063f80383871c1df8,0x418241f0018f38c070c1df8,0x1c1cf1f9c180000071c1df8,0xd027030021eb0301e7bfc0,0x19027030021eb0301e7bfc0,0x1c024c30001ef0c01e7bfc0,0x21824630024ed8c04e3e1f8,0x21624c30021ef0c01e3bdc0,0x23824630030e78603039df8,0x6c0103c7878030301e7bfc0,0x63004c30021ef0c01e7bfc0,0x1a026630003f60070effc00,0x780007cf00f0781f3e39c00,0x220e0f30009fb04f9980cc0,0x22c21b30003fe01f1e98c00,0x19023c30011f308f007bfc0,0x22e23630014f58a701381f8,0x660083e3841f8070e07bfc0,0x45022e30018f388701c1df8,0x47c3000c7ce18f00007bfc0,0x2c038000fbc0e01f3effc00,0x607d803003c1e01f3effc00,0x580260107b1e7070e07bfc0,0x5302c0063e0e383871c1df8,0x50c2c0207980f0f01e7bfc0,0x41e38000fbc1e01f3e39c00,0x49c260107f1e0070e07bfc0,0x780007cf03c1e01f3effc00,0x4c0703800a6ac0c2760f1e,0x9807038008e98380ec1df8,0x608c703800a6ac2c276431e,0x6070703800a6ac2c2764c1e,0xf0330083c70073871c1df8,0x2c2982c00d98c130698f1e,0x2b2862c00f1e0070638dd8,0xac2982c00d90c130698f1e,0x1a02e023023078070e39df8,0x1862862c00c1e0070e39df8,0x1a82982c00b118070e39df8,0x220e83218319b04381e0cde,0x24c283260078f0cc0618cde,0x601c862c00f1e0070e39df8,0x620c83218319b04381e0cde,0x1c284e60227c02c5860f1e,0x18e84e60227c02c586431e,0x11c284e60207c02c5860f1e,0x1382a623023160070e39df8,0x1a02a623023160070e39df8,0x1862a623030160070e39df8,0x190281e6020f803871c1df8,0x1b0281e6020f003871c1df8,0x260281e3020f6018cec61f8,0x270290e18287300c666331e,0x246281e3020f6080cec61f8,0x2a0e90e18287308ce06331e,0x501e70103f80383871c1df8,0x460281e3020f6018cec61f8,0x446281e3020f6080cec61f8,0x458281e6020fc01870c1df8,0x2c1dc1e60070c0c071c1df8,0x2b2862c040e6078a038dd8,0xa82982c040e1878b039df8,0xa62862c040e6078c039df8,0x1282982c040e1878b039df8,0x1862862c000e6078f039df8,0x2302832184878073666331e,0x22c298206427801f1efbc00,0x24c283260606300c79e0cde,0x5e0201f300301878f039df8,0x44c283260606300c79e0cde,0x5420f380066cc8c671801e,0x55203f80078c3837940cc0,0x5520f38001ef0a01e58cc0,0x150230f8001ef0b01863fc0,0x15423c380046cc8c061b31e,0x15420f380046cc8c671801e,0x1702c3260406303079e0cde,0x7c0003c19866f0f01e7b300,0x24320ce6001ecfc36183300,0x254230e060663f2f7960000,0x454203f80066cc8c671b300,0x419f8000fbc1e01f3ec6000,0x55020cf8001ef0b01e7b300,0x30cf03d80600f0f01e7b300,0x63000cf8001ef0f01e7b300,0x580270103b8e383871c1df8,0x53020e203e003f3f7ff8000,0x7c0003c781e0f0f01e7bfc0,0x4c0e02864c01303d898f1e,0x5062180c3b0ff8000039df8,0x154c0e985800c0c1e53e80,0x550c3281d8030207940cde,0x550c0e985800c081e5bec0,0x5c0c0e86460c0807860cde,0x50c23018661803031e7bfc0,0x5140c0ee04183030671b31e,0xb0a628c4c00787c038dd8,0xf0a32864c01393c098c1e,0x4b0a628c4c00783c038dd8,0xd00a3286460038361e0cde,0x2a00a628c4c00787c039df8,0x460703801604f071f83dc0,0x70008c08799ecff00003fc0,0xa807038013047270ec61f8,0x60c0703801604f0f1f83fc0,0x1cc2cc207980c0c01e7bfc0,0x3383381806001f1f3effc00,0x1f81c7f8f80000003effc00,0x1624c2604610fc01e3bdc0,0x14e4c2604610fc01e63f00,0x5624c2604610f801e3bdc0,0x1502702185010f301e7bfc0,0x14c24c2604010fc01e7bfc0,0x15424c2604410f801e7bfc0,0x2a02462304310760f039df8,0x29827020c58107184e3e1f8,0x50c0f038798030301e7bfc0,0x68004c2604610fc01e7bfc0,0x1c033008781ecf306183fc0,0x18636000f80f8760c0ffc00,0x1e03601300c01f1f3effc00,0x7000f01879e030301e7bfc0,0x7c0007c0f9c0e0e03effc00,0x8b0a63302310087c038dd8,0x8c0e0306126031fc0fbc00,0x618081cc3bcf980000c61f8,0x1500e03181064333186331e,0x6060e033010e076730c61f8,0x950c336001e03c36103ec0,0x630003d8679803036183fc0,0x1430c0f600060cc06183fc0,0x1c0ef00079980c0c6183fc0,0x6140c0f06066303c7f78000,0x60c0c0f6001e0ccc6183fc0,0x230b83c004e0758203e1d8,0x830b83c004e0358303e1d8,0xa30b83c004e0358203e1d8,0x780021c33a307867f0001f8,0xca0b83c004e0750303c1f8,0x1340b83c0046134c181b31e,0x2130b83c004e0758301e1d8,0x2180b83c004e0758303e1f8,0x21a0b83c004e0758303c1f8,0x6030b83c004e0758303e1d8,0x17839804380f180730c61f8,0x3801660cc00e7860c039df8,0x3800e1cc38ce1860c0c61f8,0xe3ce3df87e00000007bfc0,0x2a01e028001e0f70e07bfc0,0x386219cc03c1e0070ec61f8,0x3e03e000781e7070e07bfc0,0x2c2980c643f801306fbc00,0x500e83078660c0cc061b31e,0x5302830d84678043066331e,0x586078333b0180070ec61f8,0x1c030e08380e3fc07ff8000,0x541c0087866cc80671b300,0x14d80c87a60ccc06703300,0x15580ce1a18f0301843e80,0xcc180ce1a18c0001863fc0,0x130dc31f806003031863fc0,0x454180c87a60cc80671b300,0x454180ce1a60cc0c610331e,0x614180c87a60ccc0671b300,0x301ce1d0c3c0601830ffc00,0x60a0e0303930181fc0fdc00,0x854f0321918080f6183e80,0x950f0321918080f6103ec0,0xa50f0321918080f4183ec0,0x1540f03219403023186331e,0x4054f03219180c0f6183e80,0x500cf03219180c0f6183fc0,0x5050f0326106030f6183ec0,0x700003c78660c3c31863fc0,0x600d03078660c3c31863fc0,0x30c303c60600c3c31863fc0,0x20cf03c60660c3c31863300,0x3800e60cc03e60070effc00,0x3c00b306601e30f0061bfc0,0x2cc0b306661e00c0061bfc0,0x466201f3033198070effc00,0x2c01f026000e073871c1df8,0x2c61a624000e0787c0ffc00,0x42638003383fe01f0ec6000,0x2c31800fc278c738663000,0x2a831800fc0f18678ec6000,0x32831800fc0f98678ec6000,0x60c0c3e07f8030307ff8000,0x4a0306033c0f601f3ec6000,0x4b0303039c87304f1e03300,0x598061f0fb01801830ffc00,0x331832c6087b0430783fc0,0x2b19823c00f986786001d8,0x41e181fcc0c06067ce001f8,0x4301832c6087b0430783fc0,0x420d832c6087b0438183fc0,0x42c1c02f00266c0c1898f1e,0x63018c21e0878c73666001e,0x30e23e003f803f3f0e38000,0x2c09b236427801f1e98c00,0x2b09e23c40f806786001d8,0xac09b236427001f1e98c00,0x2a009e23c40f0067ce001f8,0x2b008f21e4870073666001e,0x2a809e22c40f001f3e39c00,0x2e009e23c40e0067ce001f8,0x500c8f21e600c0cc679801e,0x63008f21e4878073666001e,0x13e23e203e003f3f0e38000,0x8c0e00b613e0f13c098c00,0x30fff00000003f3f7ff8000,0x4c030008fdc01fe03effc00,0x49830010fbc1801f3effc00,0x70000fde07803f3f7ff8000,0xe03800b013e1f1fc0ffc00,0x67018030007e3f3f7ff8000,0x7800700e007e3f3f7ff8000,0x60001ffc00fe7f7ffe00000,0x7000e003f8fe7f7ffe00000,0x7fc7fcffbffff000000000,0x3c0cc0b9d78438c066001e,0x131e3e183e70c0c00001df8,0x4300cc0b9d78438c066001e,0x1f00f1efc00e38000001df8,0xbc0ec0de4e60c43066001e,0x13e0fe21fe0007070e38000,0x10150c26060053ac2760f1c,0x60150c26060053ac2760f1c,0x305308c6060053ac276421e,0x309708c6060053ac276431c,0x405308c6060053ac276421e,0x5030a827060058873039dd8,0x11110c241e00639cc0c30de,0x41150c2466006c93c090f1c,0x42150c2466006c93c098f1c,0x61508e466006c12c09c31c,0xc1508e466006892c09c31c,0x109508e466006c93c09c31c,0x114108e466006c93c01c31e,0x11510b241e00639cc0440de,0x11910b241e00639cc0c40de,0x21510b241e00639cc0440de,0x21910b241e00639cc0c40de,0x24910b241e006398c0e40de,0x614108e466006c93c01c31e,0x8b10b24c6005087c038dd8,0xc210b24c6007087c038dd8,0x10c50b24c6007887c038998,0x11050b24c6007887c030dd8,0x11450b24c6007887c030d98,0x12310b24c6007887c038dd8,0x20910b24c6007887c038dd8,0x20950b24c6007887c0389d8,0x21850b24c6007887c0309d8,0x28910b24c6005887c038dd8,0x61050b24c6007887c030dd8,0x8551c24660028c36060c9c,0x29411c2466002cc36060cde,0x10152c2706006c931898f1c,0x20512c2706006c931898e1e,0x20552c2706006c931898e1c,0x24512c2706006c831898e1e,0xa4128e49e0043ac816431e,0xa512b24e60048a3811c0de,0xa912b24e60058a3811c0de,0xc112b24e60058a3811c0de,0x111128e49e0053ac814431e,0x129528e49e0053ac816431c,0x211528e4960053ac814431c,0x4c4128e49e0043ac816431e,0x543c0019998c383610331e,0x5c30c061e18c3831863fc0,0x35030c041c18333379e001e,0x3503c0041878cc8c6180cde,0x303f3c18060033331e7b300,0x45030c061e18c3831863fc0,0x454303078606f0a0061b31e,0x443330007e600f03679b300,0x4333c00079e03333061b300,0x4543800199980f0f671b300,0x45538001e1860f0b7940cc0,0x128114207e0033cc271b300,0x628114207e0033cc271b300,0x51515207e003c827940cc0,0xc1515207e0038c27940cc0,0x40cf03078606f0ac0678300,0x126115207e003cc34940cc0,0x128115207e003cc33940cc0,0x128515207e003cc339408c0,0x40a515207e003cc379408c0,0x428515207e003cc339408c0,0x4c2115207e0034c37940cc0,0x628115207e003cc33940cc0,0x5700fc7e61ef0a00618000,0x85513219e000af01e1b200,0x13411c207e0033cc461b300,0x23320cf0001ff00f061b300,0x244230707005827043e198,0x5032c02600603c2b79580c6,0x19815681d81300c1e42680,0x60c15681d81300c1853e80,0x4a80542985810c03271b31e,0xb405c2985810c03461b31e,0x49826023042780131e9bf00,0xc40b24c4c11887c038998,0x41440b24c4c11887c030d98,0x4982602304278013389f01e,0x3300ae4c4c1188740191c0,0xac02b24c4c108878038dd8,0x954c27041960831898b1c,0x15114c270407608806c30de,0x24154c27041960821898f1c,0x24514c27041960831898e1e,0x608454a66608c008380c9c,0x1114454a66608c808780c9c,0x1130454a66608c808780c9c,0x300c454a66608c808780c9c,0x3204454a66608c808580c9c,0x4b00454a66600c800780c9c,0x85cac321a61008c8663218,0x5120454a66608c808780c9c,0x7008454a66608c808780c9c,0xb0cc331819800f00000cde,0xac05c61e064cb01981200,0x45c70f81898b0201983218,0x78002600fac0671fcec6000,0x1943c002181ea03c1f60cc0,0x70c3cd661f8333c000001e,0x4303c00218668c3c67e001e,0x4343c0038078830f5878cc0,0x424650b878013025060e16,0x1054650b878013035060e1c,0x10d0650b878013035060e1e,0x10a9054b87801303586060c,0x2815054b878012035860e1c,0x3015054b878013035860e1c,0x2150b0f818980cb01903ec0,0x6a01054b878013035860e1c,0x6a010c0b878013035860f1e,0x547c3980868c0c0660c9c,0x170fc0c26018b03019832c6,0x302b014b878013035860f0c,0x402b014b878013035860f0c,0x502a014b878013035860f0c,0x1141c016611830c36100cde,0x2330f3181e7800006180cde,0x2501c01581e0038c061b31e,0x380119c33831e01f3ec6000,0x2c0071c63bf0f8000001df8,0x1fc1fdc7f1e7070e000000,0x2540953061878023610321e,0x16815431801f030c271b300,0x19415431801f038c671b300,0x35023c007c78c3831860cc0,0x4ac300cc67004c708018cde,0x421654301999c02c6100cdc,0x5420f18199ecc8c6100cc0,0x7000c0c787983030061b31e,0x1c1ef001f9f038380e38000,0x133e3c187e60c0c00003fc0,0x873045064c18027b03e098,0x20f26330013f6013c0f8c00,0x4433041064c18023b03e1d8,0x61806030010f5807b03fc00,0x58402a30c0c18027a03c1f8,0x2b07833010f180720c41d8,0xa806630c10f400780ffc00,0xac063306127401380fbc00,0xce30e083d8007c07ff8000,0x456814a84e18022981b21c,0x652814a84e18023901b21c,0x40aa814a84e18023981930c,0x502a814a84e18023981b30c,0x5422814a84e18023981b31c,0x652830a84e18023901b21e,0x5070b02666000fb00783cc0,0x21724c30007ecc0f6718000,0x154f0281d800f0c6103e80,0x61410b241e001fe0387cc00,0x69010b241e001fe038fcc00,0x2f08cc3ff604c4f8600000,0x8a30a10a487800fe061ec0,0x8a70a10a487800fe061ac0,0x8b30a10a487800fe060ec0,0x628114281c18333c3f78000,0x10530a10a487800fe061ec0,0x61410a243e001fe0307dc00,0x29c87c3ff0e6078b000000,0x16407410ac87800f4063e80,0x22a2862038f0677fae00000,0x213240f0007eb03c1f98000,0x21e241f0007fc0387e38000,0x18424c306047c00f6778300,0x1c0ef000799830306183fc0,0x5180c42386004fa09e03fc0,0x34030e003d8107387ff8000,0x62211412a519034c8703ec0,0x22251452a519034c8503e80,0x340043c66067f000061b300,0x5430c0606004fa01f03fc0,0x60a1052606064cb01981e18,0x481442b0520b30c02760f0c,0xbc070e660660f3c0000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_13_0 : ∀ p ∈ mp da_13_0 ++ (mp da_13_1 ++ (mp da_13_2 ++ (mp da_13_3 ++ (mp da_13_4 ++ (mp da_13_5 ++ (mp da_13_6 ++ (mp da_13_7))))))), St 0 1 [(10, 17635291972269)] 13 La_14 p :=
  st_append (bat_ok (by decide) (by decide) da_13_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_4 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_5 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_6 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_13_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_13_1 : ∀ p ∈ mp da_13_8 ++ (mp da_13_9 ++ (mp da_13_10)), St 0 1 [(10, 17635291972269)] 13 La_14 p :=
  st_append (bat_ok (by decide) (by decide) da_13_8 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_13_9 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_13_10 (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_13 : (mp da_13_0 ++ (mp da_13_1 ++ (mp da_13_2 ++ (mp da_13_3 ++ (mp da_13_4 ++ (mp da_13_5 ++ (mp da_13_6 ++ (mp da_13_7)))))))) ++ ((mp da_13_8 ++ (mp da_13_9 ++ (mp da_13_10)))) = La_13 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_14 : Cov 0 0 [(10, 17635291972269)] 14 La_14 :=
  step (W := 1) (by decide) (by decide) ca_13 (ea_13 ▸ (st_append ga_13_0 ga_13_1))

set_option maxRecDepth 9999 in
private def La_15 : List ℕ := [0x7f83fc3fc7f9feffff0000000,0x180000fff001f87e3f3f7ff8000,0x1c001f000fc1f87e3f3f7ff8000,0x1e000f000fc1f87e3f3f7ff8000,0x1e00007c07df07c01f1f3effc00,0x1f0007807800f83e1f1f3effc00,0x18f038038000f83e1f1f3effc00,0x180fb003001f07c01f1f3effc00,0x1f80003c03c079e0f0f01e7bfc0,0x1c079c01c03801e0f0f01e7bfc0,0xc1fff000000007e3f3f7ff8000,0x1300600087ef003fe01f3effc00,0x13806000c3e7801ef0f01e7bfc0,0x12386000fc207f000f0f1e7bfc0,0x1207e000c3e78600f0f01e7bfc0,0x1380600107df01c01f1f3effc00,0x13c0600063f3801e0f70e07bfc0,0x1270600107df06001f1f3effc00,0x10f8600063f3831f8f00007bfc0,0x11f0600087ef043e001f3effc00,0x1c0000fdf03e007e3f3f7ff8000,0x380700043d781e00ff01e7bfc0,0x14c058007c33801e0f0f1e7bfc0,0x143858007c3c001e0f0f1e7bfc0,0x1407cc0103f801e0f0f01e7bfc0,0x14c0580203c383e1f00f1e7bfc0,0x11e0700031d9c670070771c1df8,0x1183f00031d9c670c0c071c1df8,0x1438580203cc03e1f00f1e7bfc0,0x107c700031d9c670c7c70001df8,0x1e00007cf81f07c01f1f3effc00,0x70066011c00781ff00f1e7bfc0,0x6606c010e00380ec7c771c1df8,0x6186c003c007f800f0f1e7bfc0,0x3c066011c10781e700f1e7bfc0,0x170047020e003bf1f8070e39df8,0x11e040e3c006398e070771c1df8,0x12384e021c207f000f0f1e7bfc0,0x3807000b808f83e1fe03effc00,0x19e030030001f87e3f3f7ff8000,0x14305800783c003e1f1f3effc00,0x10787000f001f87e3f3f1e78000,0x12704c023820fe001f1f3effc00,0x1e000f00f001f87e3f3f7ff8000,0x70066011c03801ff00f1e7bfc0,0x6186c003c0607800f0f1e7bfc0,0x700660083c07b1e7070e07bfc0,0x6606c0031c03e0e383871c1df8,0x6186c0103c07980f0f01e7bfc0,0x5c0780023c07ae0700fe07bfc0,0xf00780007c0fbc1e01f3effc00,0x103c780007c0fbc1e01f3e39c00,0x14381e0263f0001e0f70e07bfc0,0x1f00007c07cf03c1e01f3effc00,0xc0c5e0001cf00f078070e39df8,0x819fc003000781ef0f01e7b300,0x700670081c03b8e383871c1df8,0x603e70081d00780383871c1df8,0x66060e101c03e003f3f7ff8000,0x780730041c03870c73871c1df8,0x70c76001e03000fe0070e39df8,0x70c760081c038c06078f039df8,0x5e0730041c03c70073871c1df8,0x7c05e021c00781e0f70e07bfc0,0xf807c0003c079e0f0f01e7bfc0,0x18039f027031c00e073871c1df8,0x10cc601c1e03c0fe7f67ce00000,0x6601c1ece003870c0c071c1df8,0x14c0183f9c007b018070e07bfc0,0x70051826000f83fe01f3effc00,0x53051826000fc3f801f3effc00,0x1f0007007001f87e3f3f7ff8000,0xe002cc0c3c079e0c0c01e7bfc0,0xc0c398181c03b01801f3effc00,0xa182cc0c3e07980c0c01e7bfc0,0x70061c1600c001ff00f1e7bfc0,0x66060e1c018000ec7c771c1df8,0x78068c13006001e0ff01e7bfc0,0x5c061c16020041e700f1e7bfc0,0xf005e0003cf80e0700f1e7bfc0,0xc706381c038003e1f1f3effc00,0x14c019c383c38301800f1e7bfc0,0x1c701c01c038003e1f1f3effc00,0x1f80fc01fc3f8fe0f0f1e00000,0x186000fcc1de3f8e383871c0000,0xcc047c003f3831f8f00007bfc0,0x9e04ce001de3f8e000071c1df8,0x9980fc330187e1e00001e7bfc0,0x4f847c203f0031f8f00007bfc0,0x70017c0e3cc781e7000007bfc0,0x5801bc1c3e0780000f01e7bfc0,0x16000fc1c3d879e000001e7bfc0,0x7f0387f87c00000001f3effc00,0x180001ffe003f8fe7f7ffe00000,0x10f0780007c0f83e1f1f3effc00,0x1c001e001fc3f8fe7f7ffe00000,0x11c070001fc3f8fe7f7ffe00000,0xff87fc7fcffbffff000000000,0x7801c3efc0079e000001e7bfc0,0x7c01fc383c38000000f1e7bfc0,0x7381fc383cc0000000f1e7bfc0,0xe0fff80000000001f1f3effc00,0x8604c03000a3d7047b80fc1df8,0x184c0c03000bc50e7887c039df8,0x18438c03000a3d7047b881c1df8,0x5404e03000b841e700f1e7bfc0,0x6404e03000b841e700f1e7bfc0,0x7004e03000f801e700f1e7bfc0,0x8c04983000bc50f1807f039df8,0x881cb03000f841f300c1e7bfc0,0x84c4983000bc50f1887c039df8,0x8704e03000ec44e58270e3e1f8,0x9604e03000dc48e38470fc1df8,0x18818b03000f841f300c1e7bfc0,0x184c0983000bc50f1887c039df8,0x5804cc30007841ec00f1e7bfc0,0x6804cc30007841ec00f1e7bfc0,0x86048e3000dc48f80470fc1df8,0x84c481f000c3cf18078c039df8,0x8704963000ec44f80270e3e1f8,0x8e048e30007c60ec0380e39df8,0x9c04c63000bc50e6007f039df8,0x981ccc3000f841ec00c1e7bfc0,0x94c4c63000bc50e6087c039df8,0x6404bc3000b841f000f1e7bfc0,0x94c49e3000bc50f0087c039df8,0x943c91f000a3d7100b881c1df8,0x919c83f00087de100f01e7b300,0x807c3c300099d9933cc061b300,0x8c1ccc3001a19788c0c81e0cde,0x8b84f0300069e5813035860f1e,0x1e00031cce1e0780070771c1df8,0x1e00031cce183e0ec0c071c1df8,0x9e0470f00099d98330c618331e,0x1300e03800ac14e0727b03e1f8,0x2a00e038009c10e470771c1df8,0x18218e03800b811e0f0fe063fc0,0x181c0e03800ac14e2727b1381f8,0xb85302c0216026d3835860f1e,0x2a05302c021c00ec78771c1df8,0x2e05302c021c00ec70771c1df8,0x6a05302c001c00ec78771c1df8,0x901d0c23030620730cc679b31e,0x88650c23030620733c0679b31e,0xb8504ec0216180d3835860f1e,0x2c05262c02038c0f8780e39df8,0x28c5262c02038c0f8e00e39df8,0x2e0510ec02460607333666331e,0x3c05862602038c00778f039df8,0x4c05262c02038c0f8780e39df8,0x48c5262c02038c0f8e00e39df8,0x4b050e2c0203980f8980e39df8,0x5c05862602038c00778f039df8,0xb01d40e3030606130cc679b31e,0xb05302c006c63027074e3e1f8,0xac50c2c00787800f071e3bdc0,0x2b05302c006c43027074e3e1f8,0x6805c02301181e00f0f1e7bfc0,0x61850c2c00607800f0f1e7bfc0,0x6a05302c00584600f0f1e7bfc0,0x93050626003c3c198070e39df8,0x1604633800d809e0f430783fc0,0x1584783800c60e64313066331e,0x14c46638003c30f0760c039df8,0x15841b3800f003e0f1f1e98c00,0x50c58626023000e071f3effc00,0x55047838008c0ce47070ec61f8,0x1f0007801e03c03e1f1f3e39c00,0x941c6320c306387403061e0cde,0x9584782033c00e64313066331e,0x94c46621830c30f0760c039df8,0x861c0f2c00787e00f0f1860cc0,0x99858323031820603c01e7bfc0,0x7049626022c44f80270e3e1f8,0x5c49626022c44f80270f381f8,0x47049626020c44f80270e3e1f8,0x4e04cc23021841ec00f1e7bfc0,0x5804cc23021841ec00f1e7bfc0,0x5184cc23028041ec00f1e7bfc0,0x54049c26023841f000f1e7bfc0,0x5c049c26023841e000f1e7bfc0,0xa8048e23021c40ec0f80e39df8,0x128048e23021c40ec0f80e39df8,0x126048e26021c40f80470fc1df8,0x1301c028626004e07d84e3e1f8,0x14184300c3d87fe000001e7bfc0,0x561862982c000e071f26fcc00,0x1581982832c00260373866331e,0x1581832982c0026031f1efbc00,0x1e018328c26020603301e7bfc0,0x1430460181f03830181f3effc00,0x2c14c28c26001f0fc01e3bdc0,0x3c14628626004f27c04e381f8,0x12c14c28c26001f07c01e3bdc0,0x34014628623000f0760f039df8,0xa8014c28c26001f0fc01e7bfc0,0x2581983600360198c130698f1e,0x981703c0029826ac0c2760f1e,0x2981703c0029806ac0c2760f1e,0x1e00041c31d1c1f0c7f80001df8,0x3301703c002380e98380ec1df8,0x8601703c002380eb8380fc1df8,0xe002ce0ce0039f0c0c00e39df8,0x3879c3dfc3f800000001e7bfc0,0xa803c028000781ef0f01e7bfc0,0x1819bc03c000781ef0f01e7b300,0xb8604cf026065813035860f1e,0xf06260d823060e98180e39df8,0x4c1e10ccc2187184340e06331e,0x4b060e0f024060e38180e39df8,0x4b8604cf024065813035860f1e,0x4e0601cf03001f038380e39df8,0x5e0601cf0200670070771c1df8,0xd01e40c3c21859930cc061b31e,0xc86640c3c21859933c0061b31e,0x16038f03ce060180070771c1df8,0x2a043330c186418c3836180cde,0x2a840cf03181c06f0a01e7b300,0x2a843c3c0019846cc8c061b31e,0xaa84cc003c79946c3831863300,0x86640cfc000781ef0f0061b300,0x10cc3801660c380e7860c039df8,0x562861660c3c0e60608038dd8,0x8cc1e1e01f300301860c039df8,0x2161e03461300800707f038dd8,0x10161e03461300c00707f038dd8,0x140c1e03461300c00707f039df8,0xb81f02f02098582c0c2618f1e,0x2f01d82d820383098180e39df8,0x11e0401f0e1e078038380e39df8,0xa0c178278203c0187183039df8,0xa8613c23c281c01c3301860cde,0xa1c1f02f020380038380e39df8,0x7e05f0201c1c07038070e39df8,0x198013c23c281c18c33c1860cde,0x190193c23c281c19c03c1860cde,0x1c00061d81c3c3319860c039df8,0x18018c3303198660c0c01e7bfc0,0x140c061f81c303319860c039df8,0x10198c3303d98660c0c01e7b300,0xc0c3e01e003000e0778f039df8,0xb003e02600380e00f0f1e7bfc0,0x10781c005cd5e178438c066001e,0x983b31f0e180600c0c071c1df8,0x18c0318119d83930f8780e001f8,0xce0271d81c1c3f1f8000001df8,0x17826c1ec3060860343066331e,0x33c67818630c30180070e39df8,0xe3871c71c1f87e3f3871c0000,0x1c0001e061fc003e1f78f039c00,0x1e00003cc307878033331e7b300,0xe002c1cc1c60670c0c071c1df8,0xf00087c07c3c30f8078f039c00,0xf8014cc0cc07818f0c01e7b300,0xe0c119c19d03c01e01f3ec6000,0x3f81fcfc1f87e00f0f1e00000,0x1e00031cce01f87ec7c771c0000,0x1660401cce01f87ec7c771c0000,0x4c7c7c183f383018000007bfc0,0xf81cc0dce5e0868c0c066001e,0x2f01d80d9e7c00e98180e001f8,0x9878fc33019866000001e7bfc0,0xc0ae10c6030011f700fe063e80,0xc0e610c6030011f700fe063cc0,0x16061c06030011f300f607bfc0,0x40aa20e4c3000e78c43e06321c,0x422a1c2703001a72c135840f1c,0x44a21c2703001a72c135060e1e,0x4c425827030018f380760c1df8,0xc28620c4330009fb0439903fc0,0xc2a623040f0009fb04c8703ec0,0xc26620c4c3000e78c43e00331e,0x14161602663000f107600e38dd8,0x1844218241f0018f38c060c1df8,0x28a21c24730019123c0461b0de,0x30a21c24730019123c0461b0de,0x442a1c244f001a72cc05060f1c,0x44a21c244f001a72cc05060e1e,0x46221c244f001a72cc05040f1e,0x482a1c244f001a72cc05860f1c,0x1042a1c244f001a72cc05060f1c,0x1082a1c244f001a72cc05860f1c,0x130221c2473001b123c0461b0de,0x1098223244f0003fe00c26fbc00,0x48a27025330009fb0031f83ec0,0x40ba6325330009fb0038783e00,0x44aa60e50f000e78c30c06321c,0x4a8260e50f0009fb00c9903fc0,0x4aa26325330009fb0038703ec0,0x4ca26325330009fb0038783ec0,0x42aa53250f000e78c30e60321c,0x42e25c250f0009fb00c9e03cc0,0x44a250e533000f98330d000cde,0x1848253250f000e78c30c60331e,0x8c1d10e0c1a1e608c0ce06331e,0x998540e300999e0c30c186331e,0x10b0501ec0063f80381870c1df8,0x114c618061f0c30f0760c0c61f8,0x20aa20e0f300095b04f9980c80,0x145819023c30011f308f007bfc0,0x15422e23630014f50a701381f8,0x780cc30c0a1d18438c066331e,0x1c0c09807038008e98380ec1df8,0xc0ae08c703800a6ac2c276421c,0xc0e608c703800a6ac2c276401e,0x108a608c703800a6ac28276421e,0x1122608c703800a6a82c274431e,0xc12604c703800b8a323391e01e,0x1032604c703800b8a323381e01e,0x11306070703800a68c2c2664c1e,0xb80f0330089c58130c5860f1e,0x2c00d8318083c300718cec61f8,0x2e00cc30c0a1c18430c666331e,0x18600cc30c0a1d18438c666331e,0x3e0670081e1c00e383871c1df8,0x5882b2862c00f1e0070438998,0x30c02b2862c00c1e0070638dd8,0x34802b2862c00d160070638dd8,0x43082b2862c00f1e00706309d8,0x1c0184c083260078f0cc0618cde,0x56601c862c00f1e0070638dd8,0x70c5e001e0f000e07070e39df8,0xc60610c83218319b04307e0cde,0xca0620c83218319b00381e0cde,0x30a01b287260211c023461c0de,0x161382a623023160070e38dd8,0x1109a70290e062870c301f83f00,0x1506070290e18287300c666331e,0x4c82a0e90e062870c209983fc0,0x1481c3c140e78419f00c061b31e,0x9c0526201d4c40e601fc0ffc00,0x98c526201d4c40e6087c0ffc00,0x1980101e0e103c70c03f7ff8000,0x26458281e6020fc0187081dd8,0x8c4458281e6020fc01060c1df8,0x115015423c3800464c8c061b31e,0x2380cca0e81cc01c9cc0c3018,0xa884b0a628c4c00782c030d98,0x2a860c0703801404f0f1f03fc0,0x1198403f30198660c0c01e7bfc0,0xc088950c336001e03c36103e80,0x650780021c0fa80781fb039c00,0x1018a130b83c004e0758301a198,0x54c278207e000ce671f0ec6000,0x10c1015580ce1a18f0301843e80,0x618130dc31e000003031863fc0,0x1a010854f0321918080f6183e80,0x1a100854f0321918080f6183e80,0x618600d03060600c3c31863fc0,0x1560503210c980e6334f1e03300,0x89830d80ec18e18c60606331e,0x18818331832c6087b0400783fc0,0x180882b19823c00f98678600198,0x11e000ff3e183e0e38380e38000,0x11e040f070f66266330c618001e,0x107c301ff001c0703f3f0e38000,0xb830cc0ca7d664cb01983200,0x61814ce8f081c18c3cc618001e,0x180a030cc0ca7d664cb01983200,0xc3981ca7eb39316018c0c6000,0x703d8e071cfc381c0000001df8,0x2c39c1cd9e4f8c09818c0c6000,0x1c0510150c26060053ac2760f0c,0x60560150c06060053ac2760f0c,0x250b05308c6060053ac256421e,0x1050b05308c6060053ac256421e,0x60c309708c6060053ac276411c,0xa0c309608c6060053ac276411c,0x180c309708c6060053ac276411c,0x1028d030a827060058873031d98,0x428c1150c2466006c93c010f1c,0x490861508e466006c12c09c31c,0x245109508e466006c93c09c30c,0x942109508e466006893c09c31c,0x1045109508e466006c93c09c30c,0x1085109508e466006c91c09c30c,0x1421109508e466006c93c08c31c,0x108491910b241e006394c0c40d6,0x1084a1910b241e006394c0c40d6,0x848a0950b24c6007887c038998,0x114420950b24c6007087c0389d8,0x94828910b24c6004887c038dd8,0x1220a8910b24c6005887c030dd8,0x822a0552c2706006c931890e1c,0x12128a4128e49e0043ac816431c,0x2488a912b24e60058a3811c09e,0x12088a912b24e60058a3811c09e,0x12148a112b24e60058a3811c0d6,0x1948058308061e1843831863fc0,0x222c543800199100f0f6713300,0x602c5538001c1840f0b7940cc0,0x850c5538001e1860f0b39408c0,0x8d045538001e1860f0b3940cc0,0x1805128515207e003cc339408c0,0x1884128515207e003cc339408c0,0x1920300c454a66608c808780c9c,0x15401054650b878013035060e1c,0x54210d0650b878013035060e1e,0x142108a70a10a487800fe061ac0,0x4e016407410ac87800f4063e80,0xe6130c3fd780780f330000000,0xa18481442b0520b30c02760f0c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_14_0 : ∀ p ∈ mp da_14_0 ++ (mp da_14_1 ++ (mp da_14_2 ++ (mp da_14_3 ++ (mp da_14_4 ++ (mp da_14_5 ++ (mp da_14_6 ++ (mp da_14_7))))))), St 0 1 [(10, 17635291972269)] 14 La_15 p :=
  st_append (bat_ok (by decide) (by decide) da_14_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_4 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_5 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_6 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_14_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_14_1 : ∀ p ∈ mp da_14_8 ++ (mp da_14_9 ++ (mp da_14_10 ++ (mp da_14_11 ++ (mp da_14_12 ++ (mp da_14_13 ++ (mp da_14_14 ++ (mp da_14_15))))))), St 0 1 [(10, 17635291972269)] 14 La_15 p :=
  st_append (bat_ok (by decide) (by decide) da_14_8 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_9 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_10 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_11 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_12 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_13 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_14_14 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_14_15 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_14_2 : ∀ p ∈ mp da_14_16 ++ (mp da_14_17), St 0 1 [(10, 17635291972269)] 14 La_15 p :=
  st_append (bat_ok (by decide) (by decide) da_14_16 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_14_17 (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_14 : (mp da_14_0 ++ (mp da_14_1 ++ (mp da_14_2 ++ (mp da_14_3 ++ (mp da_14_4 ++ (mp da_14_5 ++ (mp da_14_6 ++ (mp da_14_7)))))))) ++ ((mp da_14_8 ++ (mp da_14_9 ++ (mp da_14_10 ++ (mp da_14_11 ++ (mp da_14_12 ++ (mp da_14_13 ++ (mp da_14_14 ++ (mp da_14_15)))))))) ++ ((mp da_14_16 ++ (mp da_14_17)))) = La_14 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_15 : Cov 0 0 [(10, 17635291972269)] 15 La_15 :=
  step (W := 1) (by decide) (by decide) ca_14 (ea_14 ▸ (st_append ga_14_0 (st_append ga_14_1 ga_14_2)))

private theorem goal : CovQ 17635291972269 15 TA := covQ.mpr ca_15

theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1.H1 := goal

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1.H1 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1_H1.leaf
