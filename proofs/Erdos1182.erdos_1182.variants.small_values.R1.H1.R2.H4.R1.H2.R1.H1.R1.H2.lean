import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Exhaustive one-vertex extension with a bit-parallel certificate checker.

namespace OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1_H2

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



/-! ### Gluing: vertex 0 has exactly `j` neighbours, and the new vertex is one of them -/

private structure Gv (j : ℕ) (F : List (ℕ × ℕ)) {k : ℕ} (z : Fin k) (H : SimpleGraph (Fin k)) : Prop where
  tri : ∀ x y z, H.Adj x y → H.Adj x z → H.Adj y z → False
  av : ∀ c ∈ F, ¬ Fit c H
  nb : ∃ S : Finset (Fin k), S.card = j ∧ ∀ x, x ∈ S ↔ H.Adj z x

private theorem Gv.mono {j k : ℕ} {F : List (ℕ × ℕ)} {z : Fin k} {H D : SimpleGraph (Fin k)} (h : Gv j F z H)
    (le : H ≤ D) (t : ∀ x y z, D.Adj x y → D.Adj x z → D.Adj y z → False)
    (nb : ∀ y : Fin k, D.Adj z y → H.Adj z y) : Gv j F z D where
  tri := t
  av := fun c hc ⟨f, hf⟩ => h.av c hc ⟨f, fun i j ne hb a => hf i j ne hb (le a)⟩
  nb := by
    obtain ⟨S, h1, h2⟩ := h.nb
    exact ⟨S, h1, fun x => (h2 x).trans ⟨fun a => le a, nb x⟩⟩

private theorem Gv.same {j k : ℕ} {F : List (ℕ × ℕ)} {z : Fin k} {H D : SimpleGraph (Fin k)} (h : Gv j F z H)
    (d : Gv j F z D) (le : H ≤ D) (y : Fin k) (a : D.Adj z y) : H.Adj z y := by
  obtain ⟨S, h1, h2⟩ := h.nb
  obtain ⟨T, h3, h4⟩ := d.nb
  have sub : S ⊆ T := fun x hx => (h4 x).mpr (le ((h2 x).mp hx))
  have : S = T := Finset.eq_of_subset_of_card_le sub (by omega)
  exact (h2 y).mp (this ▸ (h4 y).mpr a)

private theorem Gv.permute {j k : ℕ} {F : List (ℕ × ℕ)} {z : Fin k} {H : SimpleGraph (Fin k)} (h : Gv j F z H)
    (σ : Equiv.Perm (Fin k)) (fix : σ z = z) : Gv j F z (H.comap σ) where
  tri := fun x y z a c d => h.tri _ _ _ a c d
  av := fun c hc ⟨f, hf⟩ => h.av c hc ⟨f.trans σ.toEmbedding, fun i j ne hb a => hf i j ne hb a⟩
  nb := by
    obtain ⟨S, h1, h2⟩ := h.nb
    refine ⟨S.map σ.symm.toEmbedding, by rw [Finset.card_map, h1], fun x => ?_⟩
    rw [SimpleGraph.comap_adj, fix, ← h2, Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨σ x, hx, by simp⟩

/-- In a maximal graph, a non-edge away from vertex 0 has a common neighbour. -/
private theorem witv {j k : ℕ} {F : List (ℕ × ℕ)} {o : Fin k} {H : SimpleGraph (Fin k)}
    (hm : Maximal (fun D : SimpleGraph (Fin k) => Gv j F o D) H) {x y : Fin k} (ne : x ≠ y)
    (nx : x ≠ o) (ny : y ≠ o) (na : ¬ H.Adj x y) : ∃ z, H.Adj x z ∧ H.Adj y z := by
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
  have hD : Gv j F o D := by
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
    · rintro v (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact (nx h1.symm).elim
      · exact (ny h1.symm).elim
  exact na (hm.2 hD le (show D.Adj x y from Or.inr (Or.inl ⟨rfl, rfl⟩)))


private def CovV (j : ℕ) (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ) : Prop :=
  ∀ (z : Fin k), z.val = 0 → ∀ H : SimpleGraph (Fin k), Maximal (fun D : SimpleGraph (Fin k) => Gv j F z D) H →
    ∃ p ∈ A, ∃ e : Fin k ≃ Fin k, (∀ x, (e x).val < 1 ↔ x.val < 1) ∧
      ∀ x y, H.Adj x y ↔ edgeBit p (e x).val (e y).val = true

private def StV (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ) (p : ℕ) : Prop :=
  ∀ s < 2 ^ k,
    (∀ i j, i < j → j < k → (i < 1 ↔ j < 1) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true) →
    s.testBit 0 = true → (∀ u < k, edgeBit p 0 u = true → s.testBit u = false) →
    (∀ i j, i ≤ k → j ≤ k → i ≠ j → i ≠ 0 → j ≠ 0 → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) →
    (∃ c ∈ F, ∃ f : Fin c.1 ↪ Fin (k + 1), ∀ i j, i ≠ j → edgeBit c.2 i.val j.val = false →
      exb p s k (f i).val (f j).val = false) ∨
    (∃ c ∈ A, ∃ g : Fin (k + 1) ≃ Fin (k + 1), (∀ x, (g x).val < 1 ↔ x.val < 1) ∧
      ∀ i j, exb p s k i.val j.val = edgeBit c (g i).val (g j).val)

private theorem stepV {j k : ℕ} {F : List (ℕ × ℕ)} {A A' : List ℕ} (hb : 1 ≤ k)
    (cov : CovV j F k A) (hs : ∀ p ∈ A, StV F k A' p) : CovV (j + 1) F (k + 1) A' := by
  classical
  intro z hz H hm
  let o : Fin k := ⟨0, hb⟩
  have oz : o.castSucc = z := Fin.ext hz.symm
  subst oz
  obtain ⟨v0, hv0⟩ : ∃ v0, H.Adj o.castSucc v0 := by
    obtain ⟨S, h1, h2⟩ := hm.1.nb
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact ⟨x, (h2 x).mp hx⟩
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap (Fin.last k) v0
  have σσ : ∀ x, σ (σ x) = x := fun x => Equiv.swap_apply_self _ _ x
  have fixo : σ o.castSucc = o.castSucc := Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last o).ne hv0.ne
  have fix : ∀ x : Fin (k + 1), x.val < 1 → σ x = x := fun x hx => by
    have : x = o.castSucc := Fin.ext (by
      have h0 : o.castSucc.val = 0 := rfl
      omega)
    rw [this, fixo]
  have σb : ∀ x : Fin (k + 1), (σ x).val < 1 ↔ x.val < 1 := fun x =>
    ⟨fun h => by have := fix _ h; rw [σσ] at this; rwa [← this] at h, fun h => by rwa [fix x h]⟩
  let H' := H.comap σ
  have adj' : ∀ x y, H'.Adj x y ↔ H.Adj (σ x) (σ y) := fun _ _ => Iff.rfl
  have hm' : Maximal (fun D : SimpleGraph (Fin (k + 1)) => Gv (j + 1) F o.castSucc D) H' := by
    refine ⟨hm.1.permute σ fixo, fun D hD hle => ?_⟩
    have h1 : H ≤ D.comap σ := fun x y h => hle (show H.Adj (σ (σ x)) (σ (σ y)) by rwa [σσ, σσ])
    have h2 := hm.2 (Gv.permute hD σ fixo) h1
    intro x y h
    exact h2 (show D.Adj (σ (σ x)) (σ (σ y)) by rwa [σσ, σσ])
  have ol : H'.Adj o.castSucc (Fin.last k) := by
    rw [adj', fixo, show σ (Fin.last k) = v0 from Equiv.swap_apply_left _ _]
    exact hv0
  have g' := hm'.1
  have hP0 : Gv j F o (H'.comap Fin.castSucc) :=
    { tri := fun x y z a c d => g'.tri _ _ _ a c d
      av := fun c hc ⟨f, hf⟩ => g'.av c hc
        ⟨f.trans Fin.castSuccEmb, fun i j ne hb a => hf i j ne hb a⟩
      nb := by
        obtain ⟨S, h1, h2⟩ := g'.nb
        refine ⟨Finset.univ.filter fun x => x.castSucc ∈ S, ?_, fun x => by simp [h2]⟩
        have e : S = insert (Fin.last k) ((Finset.univ.filter fun x : Fin k => x.castSucc ∈ S).map Fin.castSuccEmb) := by
          ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [h2, ol]
          · simp [(Fin.castSucc_lt_last i).ne]
        have := congrArg Finset.card e
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at this
        omega }
  obtain ⟨P, leP, hP⟩ := (Set.toFinite {D : SimpleGraph (Fin k) | Gv j F o D}).exists_le_maximal hP0
  have sameP : ∀ y, P.Adj o y → H'.Adj o.castSucc y.castSucc := fun y a => hP0.same hP.1 leP y a
  obtain ⟨p, hp, lab⟩ := cov o rfl P hP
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
  have hD : Gv (j + 1) F o.castSucc D := by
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
    · intro y
      refine Fin.lastCases (fun _ => ol) (fun i h => ?_) y
      exact sameP i ((dd _ _).mp h).1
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
  have gb : ∀ x, (g x).val < 1 ↔ x.val < 1 := by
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
  have eo : (e o).val = 0 := by have := (base o).mpr (show o.val < 1 by simp [o]); omega
  refine Or.elim (hs p hp s hs2 ?_ ?_ ?_ ?_) ?_ ?_
  rotate_left 4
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
  · have := (bite o).mpr ((memS o).mpr ol.symm)
    rwa [eo] at this
  · intro u hu a
    by_contra hh
    rw [Bool.not_eq_false] at hh
    have h1 : P.Adj o (e.symm ⟨u, hu⟩) := (code _ _).mpr (by rw [Equiv.apply_symm_apply, eo]; exact a)
    have h2 : e.symm ⟨u, hu⟩ ∈ S := (bite _).mp (by rw [Equiv.apply_symm_apply]; exact hh)
    exact g'.tri _ _ _ ol (sameP _ h1) ((memS _).mp h2)
  · intro i j hi hj ne ni nj hx
    have hi' : i < k + 1 := by omega
    have hj' : j < k + 1 := by omega
    have go : ∀ (i : ℕ) (hi' : i < k + 1), i ≠ 0 → g.symm ⟨i, hi'⟩ ≠ o.castSucc := fun i hi' ni h => by
      have b1 := (gb (g.symm ⟨i, hi'⟩)).mpr (by rw [h]; simp [o])
      rw [Equiv.apply_symm_apply] at b1
      simp only at b1
      omega
    obtain ⟨z, h1, h2⟩ := witv hm' (x := g.symm ⟨i, hi'⟩) (y := g.symm ⟨j, hj'⟩)
      (fun h => ne (congrArg Fin.val (g.symm.injective h))) (go i hi' ni) (go j hj' nj)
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
private noncomputable def pMv (k m : ℕ) (X Y : List ℕ) (t : ℕ) : ℕ :=
  fc (Nat.mod t 4) (fun a => fc (Nat.mod (Nat.div t 4) 32) (fun i => fc (Nat.div (Nat.div t 4) 32) (fun j =>
    cond (Nat.ble (Nat.succ i) k)
      (cond (Nat.beq a 0)
        (cond (and (Nat.ble (Nat.succ j) k) (and (not (Nat.beq i j))
            (and (and (Nat.ble 1 i) (Nat.ble 1 j))
              (not (tb m (Nat.add (Nat.mul 32 i) j))))))
          (Nat.land (g0 X i) (sel X (Nat.land (rr m i) (rr m j)) (g0 Y j))) 0)
      (cond (Nat.beq a 1) (cond (Nat.ble 1 i) (sel Y (rr m i) (g0 Y i)) 0)
      (cond (Nat.beq a 2)
        (cond (and (Nat.ble (Nat.succ (Nat.succ i)) k) (and (Nat.ble 1 i)
            (Nat.beq (rr m i) (rr m (Nat.succ i)))))
          (Nat.land (g0 X (Nat.succ i)) (g0 Y i)) 0)
        (cond (Nat.beq i 0) (g0 Y 0) (cond (tb m i) (g0 X i) 0)))) ) 0)))

private theorem pMv_sound {k p s t : ℕ} (hk : k ≤ 31)
    (h : (pMv k (mat k p) ((List.range k).map (fX k)) ((List.range k).map (fY k)) t).testBit s = true)
    (ord : ∀ i j, i < j → j < k → (i < 1 ↔ j < 1) → (∀ c < k, edgeBit p i c = edgeBit p j c) →
      s.testBit j = true → s.testBit i = true)
    (z0 : s.testBit 0 = true) (zu : ∀ u < k, edgeBit p 0 u = true → s.testBit u = false)
    (mx : ∀ i j, i ≤ k → j ≤ k → i ≠ j → i ≠ 0 → j ≠ 0 → exb p s k i j = false →
      ∃ c ≤ k, exb p s k i c = true ∧ exb p s k j c = true) : False := by
  unfold pMv at h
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
    have ni : i ≠ 0 := by have := Nat.le_of_ble_eq_true c3.1; omega
    have nj : j ≠ 0 := by have := Nat.le_of_ble_eq_true c3.2; omega
    have no : edgeBit p i j = false := by
      rw [← mat_bit hi hj (by omega), ← tb_eq]; exact c4
    obtain ⟨h1, h2⟩ := landb h
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h2
    have si := xx h1
    have sj := yy h3
    obtain ⟨c, hc, e1, e2⟩ := mx i j hi.le hj.le ne ni nj (by rw [old hi hj, no]; rfl)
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
    obtain ⟨ci, h⟩ := condb h
    have ni : i ≠ 0 := by have := Nat.le_of_ble_eq_true ci; omega
    obtain ⟨h3, h4⟩ := sel_spec _ _ _ h
    obtain ⟨c, hc, e1, e2⟩ := mx i k hi.le le_rfl hi.ne ni (by omega) (by rw [new hi]; exact yy h3)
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
    have nb : 1 ≤ i := Nat.le_of_ble_eq_true c2
    have eq := Nat.eq_of_beq_eq_true c3
    obtain ⟨u, v⟩ := landb h
    have := ord i (i + 1) (by omega) hj (by omega) (fun c hc => by
      rw [← rr_bit hi hc (by omega), ← rr_bit hj hc (by omega), eq]) (xx u)
    rw [yy v] at this
    exact Bool.noConfusion this
  | false =>
  rw [h2, cond_false] at h
  cases h3 : Nat.beq i 0 with
  | true =>
    rw [h3, cond_true] at h
    rw [yy h] at z0
    exact Bool.noConfusion z0
  | false =>
  rw [h3, cond_false] at h
  obtain ⟨c, h⟩ := condb h
  have e : edgeBit p 0 i = true := by
    rw [← mat_bit (by omega) hi (by omega), Nat.mul_zero, Nat.zero_add, ← tb_eq]; exact c
  have h6 := xx h
  rw [zu i hi e] at h6
  exact Bool.noConfusion h6

private noncomputable def oneV (k : ℕ) (F : List (ℕ × ℕ)) (A : List ℕ) (len : ℕ) (X Y : List ℕ)
    (U : ℕ) (d : ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  fc (mat k d.1) (fun m => Nat.beq (Nat.lor (lorL (pE F k m X Y U) d.2.1)
    (Nat.lor (lorL (pMv k m X Y) d.2.2.1) (lorL (pI 1 k m A len) d.2.2.2))) U)

private noncomputable def batV (F : List (ℕ × ℕ)) (k : ℕ) (A : List ℕ)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) : Bool :=
  mk (fX k) k (fun X => mk (fY k) k (fun Y => fc (full k) (fun U => fc A.length (fun len =>
    List.rec (motive := fun _ => Bool) true (fun d _ ih => and (oneV k F A len X Y U d) ih) ds))))

private theorem batV_ok {k : ℕ} {F : List (ℕ × ℕ)} {A : List ℕ} (hk : k ≤ 31)
    (ds : List (ℕ × List ℕ × List ℕ × List ℕ)) (h : batV F k A ds = true) :
    ∀ p ∈ ds.map (fun d => d.1), StV F k A p := by
  unfold batV at h
  rw [mk_eq, mk_eq, fc_eq, fc_eq] at h
  induction ds with
  | nil => intro p hp; simp at hp
  | cons d ds ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    intro p hp
    rw [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro s hs ord z0 zu mx
      unfold oneV at h1
      rw [fc_eq] at h1
      have hU := congrArg (fun x => x.testBit s) (Nat.eq_of_beq_eq_true h1)
      rw [full_bit, decide_eq_true hs] at hU
      rcases lorb hU with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inl (pE_sound hk h)
      rcases lorb h with h | h
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact (pMv_sound hk h ord z0 zu mx).elim
      · obtain ⟨t, _, h⟩ := lorL_spec h
        exact Or.inr (pI_sound hk h)
    · exact ih h2 p hp

private theorem stV_append {k : ℕ} {F : List (ℕ × ℕ)} {A l m : List ℕ} (h : ∀ p ∈ l, StV F k A p)
    (g : ∀ p ∈ m, StV F k A p) : ∀ p ∈ l ++ m, StV F k A p := by
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · exact h p a
  · exact g p a

/-! ### Start of the gluing: vertex 0 is isolated -/

private theorem isoFit {m T : ℕ} (iso : ∀ i < 10, edgeBit T 10 i = false) {D : SimpleGraph (Fin (m + 1))}
    (hz : ∀ y, ¬ D.Adj 0 y) (h : Fit (11, T) D) : Fit (10, T) (D.comap Fin.succ) := by
  obtain ⟨f, hf⟩ := h
  change Fin 11 ↪ Fin (m + 1) at f
  change ∀ i j : Fin 11, i ≠ j → edgeBit T i.val j.val = false → ¬ D.Adj (f i) (f j) at hf
  have far : ∀ j : Fin 11, ¬ D.Adj (f 10) (f j) := fun j a => by
    by_cases e : j = 10
    · rw [e] at a; exact D.loopless.irrefl _ a
    · exact hf 10 j (Ne.symm e) (iso j.val (by omega)) a
  obtain ⟨g, g0, hg⟩ : ∃ g : Fin 11 ↪ Fin (m + 1), (∀ i, i ≠ 10 → g i ≠ 0) ∧
      ∀ i j : Fin 11, i ≠ j → edgeBit T i.val j.val = false → ¬ D.Adj (g i) (g j) := by
    by_cases ex : ∃ x, f x = 0
    · obtain ⟨x, hx⟩ := ex
      refine ⟨(Equiv.swap x 10).toEmbedding.trans f, fun i hi h => ?_, fun i j ne hb a => ?_⟩
      · have h1 : Equiv.swap x 10 i = x := f.injective (h.trans hx.symm)
        have h2 : i = 10 := by
          have := congrArg (Equiv.swap x 10) h1
          simpa using this
        exact hi h2
      · change D.Adj (f (Equiv.swap x 10 i)) (f (Equiv.swap x 10 j)) at a
        by_cases i1 : i = x
        · rw [i1, Equiv.swap_apply_left] at a; exact far _ a
        by_cases i2 : i = 10
        · rw [i2, Equiv.swap_apply_right, hx] at a; exact hz _ a
        by_cases j1 : j = x
        · rw [j1, Equiv.swap_apply_left] at a; exact far _ a.symm
        by_cases j2 : j = 10
        · rw [j2, Equiv.swap_apply_right, hx] at a; exact hz _ a.symm
        rw [Equiv.swap_apply_of_ne_of_ne i1 i2, Equiv.swap_apply_of_ne_of_ne j1 j2] at a
        exact hf i j ne hb a
    · exact ⟨f, fun i _ h => ex ⟨i, h⟩, hf⟩
  have n10 : ∀ i : Fin 10, i.castSucc ≠ (10 : Fin 11) := fun i => (Fin.castSucc_lt_last i).ne
  refine ⟨⟨fun i => (g i.castSucc).pred (g0 _ (n10 i)), fun i j h => ?_⟩, fun i j ne hb a => ?_⟩
  · exact Fin.castSucc_injective _ (g.injective (Fin.pred_inj.mp h))
  · change D.Adj (Fin.succ (Fin.pred (g i.castSucc) (g0 _ (n10 i)))) (Fin.succ (Fin.pred (g j.castSucc) (g0 _ (n10 j)))) at a
    rw [Fin.succ_pred, Fin.succ_pred] at a
    exact hg i.castSucc j.castSucc (fun h => ne (Fin.castSucc_injective _ h)) hb a

private theorem startV {m T : ℕ} {A A' : List ℕ} (iso : ∀ i < 10, edgeBit T 10 i = false)
    (cov : Cov 0 0 [(10, T)] m A)
    (sh : ∀ c ∈ A, ∃ c' ∈ A', (∀ x < m + 1, edgeBit c' 0 x = false) ∧
      ∀ x < m, ∀ y < m, edgeBit c' (x + 1) (y + 1) = edgeBit c x y) : CovV 0 [(11, T)] (m + 1) A' := by
  classical
  intro z hz H hm
  have z0 : z = 0 := Fin.ext hz
  subst z0
  have no : ∀ y, ¬ H.Adj 0 y := fun y a => by
    obtain ⟨S, h1, h2⟩ := hm.1.nb
    rw [Finset.card_eq_zero] at h1
    have := (h2 y).mpr a
    rw [h1] at this
    simp at this
  have hK0 : Gd 0 0 [(10, T)] (H.comap Fin.succ) :=
    { tri := fun x y z a c d => hm.1.tri _ _ _ a c d
      av := fun c hc => by
        rw [List.mem_singleton] at hc
        subst hc
        rintro ⟨f, hf⟩
        change Fin 10 ↪ Fin m at f
        change ∀ i j : Fin 10, i ≠ j → edgeBit T i.val j.val = false → ¬ H.Adj (f i).succ (f j).succ at hf
        refine hm.1.av (11, T) (by simp) ⟨⟨Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => (f i).succ) 0, ?_⟩, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> intro h
          · rfl
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact ((Fin.succ_ne_zero _) h.symm).elim
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact ((Fin.succ_ne_zero _) h).elim
          · simp only [Fin.snoc_castSucc] at h
            rw [f.injective (Fin.succ_injective _ h)]
        · intro i j
          change i ≠ j → edgeBit T i.val j.val = false → ¬ H.Adj
            (Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => (f i).succ) 0 i)
            (Fin.snoc (α := fun _ => Fin (m + 1)) (fun i => (f i).succ) 0 j)
          refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> intro ne hb
          · exact (ne rfl).elim
          · rw [Fin.snoc_last]; exact no _
          · rw [Fin.snoc_last]; exact fun a => no _ a.symm
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hf i j (fun h => ne (congrArg _ h)) hb
      bs := fun x y hx => absurd hx (Nat.not_lt_zero _) }
  obtain ⟨K, leK, hK⟩ := (Set.toFinite {D : SimpleGraph (Fin m) | Gd 0 0 [(10, T)] D}).exists_le_maximal hK0
  let D : SimpleGraph (Fin (m + 1)) :=
    { Adj := fun x y => ∃ u v, Fin.succ u = x ∧ Fin.succ v = y ∧ K.Adj u v
      symm := ⟨fun x y ⟨u, v, h1, h2, h⟩ => ⟨v, u, h2, h1, h.symm⟩⟩
      loopless := ⟨fun x ⟨u, v, h1, h2, h⟩ => h.ne (Fin.succ_injective _ (h1.trans h2.symm))⟩ }
  have ds : ∀ x y : Fin m, D.Adj x.succ y.succ ↔ K.Adj x y := fun x y => by
    constructor
    · rintro ⟨u, v, h1, h2, h⟩
      rw [← Fin.succ_injective _ h1, ← Fin.succ_injective _ h2]
      exact h
    · exact fun h => ⟨x, y, rfl, rfl, h⟩
  have dz : ∀ y, ¬ D.Adj 0 y := fun y ⟨u, _, h, _, _⟩ => Fin.succ_ne_zero _ h
  have le : H ≤ D := fun x y a => by
    revert a
    refine Fin.cases (fun a => (no _ a).elim) (fun x => ?_) x
    refine Fin.cases (fun a => (no _ a.symm).elim) (fun y a => ?_) y
    exact (ds x y).mpr (leK a)
  have hD : Gv 0 [(11, T)] 0 D :=
    { tri := fun x y z => by
        refine Fin.cases (fun a => (dz _ a).elim) (fun x => ?_) x
        refine Fin.cases (fun a => (dz _ a.symm).elim) (fun y => ?_) y
        refine Fin.cases (fun _ a => (dz _ a.symm).elim) (fun z a c d => ?_) z
        exact hK.1.tri _ _ _ ((ds _ _).mp a) ((ds _ _).mp c) ((ds _ _).mp d)
      av := fun c hc h => by
        rw [List.mem_singleton] at hc
        subst hc
        have := isoFit iso dz h
        have e : D.comap Fin.succ = K := by
          ext x y
          exact ds x y
        rw [e] at this
        exact hK.1.av _ (by simp) this
      nb := ⟨∅, rfl, fun x => by simp [dz x]⟩ }
  have eq : H = D := le_antisymm le (hm.2 hD le)
  obtain ⟨p, hp, e, _, code⟩ := cov K hK
  obtain ⟨q, hq, q0, qs⟩ := sh p hp
  let g : Fin (m + 1) ≃ Fin (m + 1) :=
    (finSuccEquiv m).trans (e.optionCongr.trans (finSuccEquiv m).symm)
  have gz : g 0 = 0 := by simp [g]
  have gc (i : Fin m) : g i.succ = (e i).succ := by simp [g]
  refine ⟨q, hq, g, fun x => ?_, fun x y => ?_⟩
  · refine Fin.cases ?_ (fun x => ?_) x
    · rw [gz]
    · rw [gc]; simp
  · rw [eq]
    refine Fin.cases ?_ (fun x => ?_) x
    · rw [gz]
      constructor
      · intro a; exact (dz _ a).elim
      · intro a
        have := q0 (g y).val (g y).isLt
        rw [Fin.val_zero, this] at a
        exact Bool.noConfusion a
    · refine Fin.cases ?_ (fun y => ?_) y
      · rw [gz]
        constructor
        · intro a; exact (dz _ a.symm).elim
        · intro a
          have := q0 (g x.succ).val (g x.succ).isLt
          rw [edgeBit_symm, Fin.val_zero, this] at a
          exact Bool.noConfusion a
      · rw [ds, code, gc, gc, Fin.val_succ, Fin.val_succ, qs _ (e x).isLt _ (e y).isLt]

private noncomputable def shOk (m : ℕ) (c : ℕ × ℕ) : Bool :=
  allB (fun x => and (not (edgeBit c.2 0 (Nat.succ x)))
    (allB (fun y => bq (edgeBit c.2 (Nat.succ x) (Nat.succ y)) (edgeBit c.1 x y)) x)) m

private theorem sh_ok {m : ℕ} (Z : List (ℕ × ℕ)) (h : ∀ c ∈ Z, shOk m c = true) :
    ∀ c ∈ Z.map Prod.fst, ∃ c' ∈ Z.map Prod.snd, (∀ x < m + 1, edgeBit c' 0 x = false) ∧
      ∀ x < m, ∀ y < m, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := by
  intro c hc
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
  refine ⟨z.2, List.mem_map.mpr ⟨z, hz, rfl⟩, ?_, ?_⟩
  · intro x hx
    rcases x with _ | x
    · exact edgeBit_self _ _
    · have := allB_spec (h z hz) x (by omega)
      rw [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1
  · have key : ∀ x < m, ∀ y < x, edgeBit z.2 (x + 1) (y + 1) = edgeBit z.1 x y := fun x hx y hy => by
      have := allB_spec (h z hz) x hx
      rw [Bool.and_eq_true] at this
      exact bq_eq (allB_spec this.2 y hy)
    intro x hx y hy
    rcases lt_trichotomy x y with lt | rfl | lt
    · rw [edgeBit_symm, edgeBit_symm z.1]; exact key y hy x lt
    · rw [edgeBit_self, edgeBit_self]
    · exact key x hx y lt

/-- When all chains are empty on 21 vertices, no vertex has degree `d`. -/
private theorem noDeg {d T : ℕ} (cov : CovV d [(11, T)] 21 []) (C : SimpleGraph (Fin 21))
    (ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False) (av : ¬ Fit (11, T) C) (v : Fin 21)
    (S : Finset (Fin 21)) (hS : S.card = d) (hv : ∀ x, x ∈ S ↔ C.Adj v x) : False := by
  classical
  let σ : Equiv.Perm (Fin 21) := Equiv.swap 0 v
  have h0 : Gv d [(11, T)] (0 : Fin 21) (C.comap σ) :=
    { tri := fun x y z a c e => ht _ _ _ a c e
      av := fun c hc => by
        rw [List.mem_singleton] at hc
        subst hc
        rintro ⟨f, hf⟩
        exact av ⟨f.trans σ.toEmbedding, fun i j ne hb a => hf i j ne hb a⟩
      nb := by
        refine ⟨S.map σ.symm.toEmbedding, by rw [Finset.card_map, hS], fun x => ?_⟩
        rw [SimpleGraph.comap_adj, show σ 0 = v from Equiv.swap_apply_left _ _, ← hv, Finset.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨σ x, hx, by simp⟩ }
  obtain ⟨P, _, hP⟩ := (Set.toFinite {D : SimpleGraph (Fin 21) | Gv d [(11, T)] 0 D}).exists_le_maximal h0
  obtain ⟨p, hp, _⟩ := cov 0 rfl P hP
  simp at hp

private abbrev Ds := List (ℕ × List ℕ × List ℕ × List ℕ)

private abbrev mp (l : Ds) : List ℕ := l.map (fun d => d.1)

private theorem isoT : ∀ i < 10, edgeBit 17635291972269 10 i = false := by decide +kernel

set_option maxRecDepth 9999 in
private def da_15_0 : Ds := [
(0x7f83fc3fc7f9feffff0000000,[0x467100c92a080],[54,50,46,42,38,34,36923,26,22,18,14,10,6,2,32799,29,57],[0x1ee6b16a4a0e629062080000000ff,0x1ec5a9283b8c520c4103400200101,0x1eb52507338a4188206b000400103,0x1e520c410394941ccd62c00600107,0x1e520c41039ac5a9283980080010f,0x1c520c4103dac5a9283980060011f,0x1cb5250733dac290620800040013f,0x1eb525076b0c520c4103800a00301,0x1ea4a0e6734a41882062c00c00303,0x1e941cc5734831040c5a800e00307,0x1ea4a0ed62cc520c4103801000701,0x1e941ccc5a8a41882073401200703,0x1e8398ae6b0831040b52401400707,0x1cd62d4941cc520c4103c01000f01,0x1ec5a928398a41882073401600f03,0x1ee6b107314831040b52401800f07,0x1cd62d4941cc520c4103c00a01f01,0x1ee6a928398a41882062c01a01f03,0x1ae62d4941cc520c4103c00203f01,0x10f7358b524e62906208001c07f00]),
(0x180000fff001f87e3f3f7ff8000,[0x1dcd4196150120,0x5cc100a721860],[12347,42,38,34,30,26,32815,1464,1588,32823,18,14,10,6,2,45,21,32791,57,53,49],[0x1ac7b96a4a0e62906208001e03000,0x1af638a4188205a9283980040403f,0x1ee6b128398ab20c4102802004041,0x1ee6b0831040b41cc552402204043,0x1ee6b0831040b5250731402404047,0x1ee6b0831040b525073140260404f,0x1ee6b128398ab510620800280405f,0x1ee635073154920c4102c022040c1,0x1ee6b0e62916a188204a002a040c3,0x1ee6354941cc520c4102c024041c1,0x1ee6354941cc520c4102c026043c1,0x1ee63544188204a0e62ac028047c1,0x1af7316a4a0e62906208000404fc0]),
(0x1c001f000fc1f87e3f3f7ff8000,[0x5cd100a721860],[16443,28727,1336,38,34,30,26,46,1708,1588,2,6,10,14,18,41,21,32791,49,57,53,1816],[0x1ee6b168398aa20c4102402c00841,0x16e635e941cc520c4102802802801,0x18b7b9aa4a0e62906208001a03800,0x1cf5a928398ac20c4103402204041,0x1ee6ad473148c188204a002e04043,0x1ee6ad431040c4a0e629003004047,0x1ee6ad473148c4a0620800320404f,0x1ee6ad473152820c41030034040c1,0x1ee6b166291491882041c036040c3,0x1ee6ad4941cc520c41030038041c1,0x1ee6b16a498a41882041c03a041c3,0x1ee6a92c41cc520c4102c03c043c1,0x18f5b9aa4a0e62906208000c047c0]),
(0x1e000f000fc1f87e3f3f7ff8000,[0x25846942a30860],[20539,24631,1208,34,30,26,46,42,18,14,10,6,2,37,692,21,1704,1816,57,53,32819,49],[0x1ee6a50c398ab20c4102803e00441,0x1ee6a92c3148b1882041c04000443,0x1ee6a92c41cc520c4102c042004c1,0x1ee6b128398ab20c4102804400c41,0x1cb7a92c41cc520c4103402602401,0x1cc7a50d18820398a45a803202403,0x1cb7b14941cc520c4103403c02c01,0x1cd7b16a4a0e62906208001603c00,0x1cf59cc55250c20c4103402404041,0x1cf618a44a0ed188205a803004043,0x1ee6ad4941ccc2906208004604047,0x1cf61cc54a16a20c41034038040c1,0x1ee698a462d491882041c048040c3,0x1ee6a92861cc520c4102c04a041c1,0x1cf6b16a4a0e629062080012043c0]),
(0x1e00007c07df07c01f1f3effc00,[0x25846942a30860],[20539,28727,50,1456,42,34,30,26,22,1208,45,14,10,6,2,53,1704,37,17,57,32787,1812,1792],[0x1ee4a1ac398a458c4102804c00421,0x1cf41d6c18820698a452404000423,0x1ee525ac3148838c4102c04e00461,0x1ee6b1281882051cc522c04c01021,0x1ee6b14918820598a441c04e01023,0x1cf5b1073148a48c4103404001061,0x1ee6b16a398a448c4102005001421,0x16e6bd4920c41020e62b003c01c01,0x16e525af41cc56106208003c03420,0x1ee6b16a4a0e62906208005203c00,0x18f5a9cd20c410250731400e0401f,0x1cf5a928398a468c4103002a04021,0x1cf41d4918820698a462c03604023,0x1cf41d49188206b16629004804027,0x1ee5a928398a46b0620800540402f,0x1cf525073148c58c4103403604061,0x1ee6b16a290694082039805604063,0x1ee6b16a2906941cc208005804067,0x1cf5250762cc520c41034048040e1,0x1ee5a9ac39841014834a0058040e3,0x1ee4a16a60c4101cc5234054041e1,0x18f7356a4a0e62906208000e043e0]),
(0x1f0007807800f83e1f1f3effc00,[0x2d484bcad3b0c0,0x2c084a8ed330a0,0x290d3b1e559920],[24635,24631,50,1456,42,38,2,6,10,14,30,26,22,45,568,53,1700,57,17,33,32803,1812,1792],[0x1ee5a92869cc520c4103005a00261,0x1ee62d496a0e62882020c05c00263,0x18e5a9a94148730c4103c05a00661,0x1ee6b128398a458c4102805e01021,0x1ee6b107314835882052406001023,0x16e63507314837a92208006001027,0x1ee6b1283acc520c41028062010e1,0x1ee6b107598a450c4102406401221,0x1ee6b128594835082039806601223,0x1ee6b12859cc520c4102806801261,0x1ee6b168398a450c4102406a01621,0x1af5b8e62a9286106208004a01e20,0x1ae4a16a79cc520c4103005403201,0x1af5250770c41018a462c04803203,0x1ee5a9a941cc520c4103006c03601,0x1ee6b16a4a0e62906208006e03e00,0x1cf41cc52292c58c4103403a04061,0x1cf4a04101ccb514836b005804063,0x1ee5a9283b4c520c41030070040e1,0x16f525cd620e629062080014041e0]),
(0x18f038038000f83e1f1f3effc00,[0x20aa33d2d5b0e0,0x1ccf2a14c5b520,0x216c535262bce0,0x25846942a30860,0x158f32daa3a500],[20535,50,28731,1072,30,26,22,42,38,14,10,6,2,33,568,53,1828,32815,57,45],[0x1ee525a8398a460c4102c07200621,0x1ee5a9283b4c520c41030074030e1,0x1ac7b96a4a0e62906208006e031e0,0x1ee5a9a941cc520c4103007604601,0x16f525cd620e62906208001804e00]),
(0x180fb003001f07c01f1f3effc00,[0x102f0096c53460,0x102f0098a1ada0,0x885185ab62800,0x40f5356313080],[16439,50,28691,14,10,6,2,42,1464,1832,32827,1200,57,34,30,17,26,22],[0x1ac7b96a4a0e6290620800520301f]),
(0x1f80003c03c079e0f0f01e7bfc0,[0x29034bc0c0b440,0x35875bc8a324a0,0x208a2a581581a0,0x290f0242c1ac40,0x356f230c83a4a0,0x2da16014549100],[24631,50,46,24619,38,34,26,22,18,10,6,2,32799,41,1324,53,32783,13,28731,57,952,29],[0x18e5a9e941c62080c523407000f01,0x18e4a0eb53cc52346208007003910,0x1ee6b16a4a0e62906208007803f00,0x1ee29062081ac5a92839807a04033]),
(0x1c079c01c03801e0f0f01e7bfc0,[0x2de46b0e230ca0,0x1eb1858a125a0,0x25846942a30860,0x40f10d2c52d00],[20535,50,46,24591,10,6,2,38,34,26,22,18,32799,53,29,1824,1336,13,32827,57,41],[0x1ee6b16a4a0e62906208007c0380f]),
(0xc1fff000000007e3f3f7ff8000,[0x148c10d6f0b400,0x31a61ac4509000,0x15845b5e110060],[12339,46,28695,18,14,10,6,2,38,34,30,26,1324,32823,21,1720],[]),
(0x1300600087ef003fe01f3effc00,[0xdab1392f09000,0xd2e111af0ac00,0x1ee6ac2920860,0x10201adaf13920,0x5251b9ab11000],[16443,16439,28719,1076,30,26,22,14,10,6,2,568,17,564,1316,33,28711],[]),
(0x13806000c3e7801ef0f01e7bfc0,[0x96d08d2f43800,0x90e4846d03d60,0xd0e12daf0a400,0x9ab4b90f08c00,0x924438030ada0,0x920439ab0bc60],[16439,20539,28719,948,26,22,18,34,2,6,10,436,13,440,1312,28711],[0x18e7a96d4a062080e629004c0600f]),
(0x12386000fc207f000f0f1e7bfc0,[0x24ae31de443560,0x356a3bc89320a0,0x152a5b5e821cc0,0x10c76ade542920,0x216d49ccf2b880,0x25846942a30860],[16439,24635,24619,1208,34,30,22,18,10,6,2,436,1456,37,1576,25,41,1296,28699,1824],[0x1ee6b16a3152820c4101c07e020b1,0x1ee6b16a498a41a04101c08002191,0x1ee6b16a41cc520c4102408202381,0x18e7a96d3148941c6208005e06380]),
(0x1207e000c3e78600f0f01e7bfc0,[0x90a48c0f6ac20,0x8281b56f4a800,0x10f4a96d08c40,0x4d1850a4ade0,0x5ab1012a41060,0x25480ada313c00],[16439,20523,28731,1208,34,1576,1456,948,26,22,18,37,10,6,2,13,57,1824,28687],[0x1286b1ee5a862080e62900540240f]),
(0x1380600107df01c01f1f3effc00,[0x106a12daf0b800,0x54e10d6d03c80,0xd4e111af0ac00,0x250730c4509000,0x44d5bd4303880],[16439,20539,24619,952,26,22,34,1192,14,10,6,2,29,948,568,17],[]),
(0x13c0600063f3801e0f70e07bfc0,[0x1de0434491a820,0x80f0a1cd19d60,0x292c6bc872a0c0,0xc2812daf038e0,0x25846942a30860,0xc47005ae42de0],[16439,24635,24611,30,1308,38,22,18,820,1456,33,10,6,2,41,440,1060,13,32819],[]),
(0x1270600107df06001f1f3effc00,[0x106d5882f03940,0xc2f0114b6b840,0x116d08c4f029c0,0x8b6b9421bc20,0x25846942a30860],[16439,20523,24635,1208,34,1448,1580,564,41,14,10,6,2,37,17,32799,26,22],[]),
(0x10f8600063f3831f8f00007bfc0,[0x20e16bc0619040,0xc020bdab3b900,0x96d1850f3b800,0xc47005ae42de0,0x10e3856d19040],[16439,20515,30,28731,796,22,18,38,10,6,2,25,1332,28687,33,1040,1456,13,1828,32819],[]),
(0x11f0600087ef043e001f3effc00,[0x116d10d2f0b800,0x112e10d6d0bc00,0xdab0392f20440,0xc0d5a5c123c40,0x25c55b44408c00],[16439,16423,28731,1336,1444,1580,564,14,10,6,2,49,32803,30,17,26,22],[]),
(0x1c0000fdf03e007e3f3f7ff8000,[0x156e20c4f0b000,0x104f00c2b730a0,0xd865b84509000],[16443,28723,46,1708,696,18,14,10,6,2,53,36907,38,34,30,21,26],[]),
(0x380700043d781e00ff01e7bfc0,[0x2daa10d0f0b800,0xd0e12daf0a800,0x250730c4509000,0xc2a6ade013900,0xded021cb12820,0x80b4394f1b420],[16443,16439,28723,1076,1184,1464,26,22,18,10,6,2,13,440,29,1580,32799,49,1576,41,57,37,45],[0x1ee6b16a4a0c521c6208008400910,0x18f7356a4a0e6290620800500600f,0x1ee6b16a4a0a419cc208008606017]),
(0x14c058007c33801e0f0f1e7bfc0,[0x29a9438ef29880,0x154d4990e3bc80,0x18ee4154d23d20,0x21cf29d2d31140,0x194f4b5c7220a0,0x19003b9aa2a480,0x18af229ae424e0,0x188f2a1c74b540],[20539,20535,28723,820,22,18,38,30,10,6,2,25,1068,1436,32783,1572,13,41,1328,33,824],[0x18f7356a4a0e62906208004e06070]),
(0x143858007c3c001e0f0f1e7bfc0,[0x20ae31de44b540,0x154b4b5e821cc0,0x1d4d4bc8e320a0,0x214d49ccf2b880,0x190b395ea6a480,0x25846942a30860,0x352f3ad04280c0,0x188a2bd2d42ce0],[20535,24635,24623,1080,30,38,22,18,10,6,2,1328,1572,41,25,812,57,1424,436,53,49,1580,45,1820,33],[0x1ee6b1662a92820c4101c088020b1,0x1ee6b168398a41a84102408a02191,0x1cf6b0eb51902080a41a408604281]),
(0x1407cc0103f801e0f0f01e7bfc0,[0x92d42d4f08c00,0x82f00d0d4ad40,0xc0f0a968125a0,0x296f125a00a060,0x92f4354b08c00,0x29696a06410020],[20535,20527,28731,1336,1580,1200,34,26,22,18,10,6,2,13,948,57,37,1568,428,1832,53],[0x128735ec5a8e62906208006c0280f,0x1ee6b16a398a41a50208008c02817,0x1ee6b16a4a0c521c6208008e04510,0x16e7b14d4a062080e629007604700]),
(0x14c0580203c383e1f00f1e7bfc0,[0xc0f5b9a912820,0x80f0a9a91b960,0x80f08d2d52dc0,0xd6e125af0a800,0x16e08d2f53440,0x25846942a30860],[20539,20535,24623,824,22,18,38,2,6,10,30,28687,25,13,1328,1572,1068,1436,57,820,28723,53],[]),
(0x11e0700031d9c670070771c1df8,[0x82f02dae3a8c0,0x96d5040e3bcc0,0x250c6bc67218a0,0x8ef339ab02820,0x54d59dc613c00,0x80f09dc653560,0x25ec6a06629c80,0x19c75356008c40],[20535,24635,24607,26,1176,34,42,2,6,18,14,308,1576,29,37,1464,45,32791,9,312,1456],[]),
(0x1183f00031d9c670c0c071c1df8,[0x25ac43c6128880,0x1d4d33c0e12c20,0x969535e701820,0x5ea680e932040,0x352640c4509000,0x1d6d5184f0b800,0x352743c4509000,0x24c5021a220460],[20535,24615,34,24587,6,2,42,26,18,14,948,1576,9,37,28719,45,21,57,1152,32791,288,1456,29,1816],[]),
(0x1438580203cc03e1f00f1e7bfc0,[0xd2d5080e0bd60,0x82a1adcf03520,0x40f5b9aa1a440,0xc2a101ed5b920,0x29ae1242b1bc00,0x25846942a30860],[20535,20527,24635,1080,30,38,1324,22,18,10,6,2,1572,436,13,57,1424,32795,45],[])]

set_option maxRecDepth 9999 in
private def da_15_1 : Ds := [
(0x107c700031d9c670c7c70001df8,[0x8ee3054f5b400,0xde82358649ca0,0x34e933c62204a0,0x96d504ef33800,0x4ee3016d50c40,0x2daa3b8cf08800,0x1475b5ee30820],[20535,20511,26,28731,664,18,14,42,34,6,2,29,308,21,1576,28719,45,53,9,1824],[0x16f729ac399281040520c058020c7]),
(0x1e00007cf81f07c01f1f3effc00,[0xd6f5398110080,0x116e50c4f0b000,0x46c1016e51480,0x6c0916f53840],[20539,28727,568,14,10,6,2,46,42,34,30,26,22,17,1204,1704,28723],[0x1cf6b16a4a0e62906208000e0401f]),
(0x70066011c00781ff00f1e7bfc0,[0x190d3a9cf2ac80,0x396d3bc882b0c0,0x190f3b5642b940,0x25846942a30860,0x1dea72ccc2a080,0x11462b96f3b500],[16443,20535,24627,1332,1192,1080,30,22,18,10,6,2,25,824,49,33,32783,37,45,1564,1196],[0x18f7356a4a0e62906208006406070]),
(0x6606c010e00380ec7c771c1df8,[0x29e35b52629c80,0x25ab2a14f23860,0x21ea72ca91b080,0x15492396d43c60,0x356e500a721860,0x114f2b9634b500,0x29e96ac6629c80],[20539,20535,24627,1332,936,26,34,18,14,6,2,696,21,29,45,49,1432,57,41,940,32779,37,1844,948],[0x18f7356a4a0e62906208006606038]),
(0x6186c003c007f800f0f1e7bfc0,[0x21ab3a4cf2b880,0x1c8f2b96d41920,0x1d2f435662b880,0x1c862b96f43520,0x3c8e5b5253a8c0,0x25846942a30860],[20539,20535,24627,948,26,34,1200,18,10,6,2,29,680,53,37,21,1332,57,49,1580,1824,1296,32783,13,1568,45,1720,1448],[0x1ee6b16a4a0c520c4101c09000131,0x1ee6b16a4a0e62904100c09200151,0x1ed7296c20cc54a04101c09000311,0x1ee6b16a41cc520c41024094008c1,0x1ee6b16a4a0833984101409600911,0x1af7290720d2b3144103008006041,0x1ee6b16a399282906208009806043,0x18f7356a4a0e629062080068060c0,0x1af72d4920d073144103008a060c1]),
(0x3c066011c10781e700f1e7bfc0,[0x11ee52da72a0c0,0x11ed5a9c831ca0,0x188b2bced53900,0x25846942a30860,0x3cee434a9228c0,0x194e2ada879c80,0x394f5b4c128080,0x3ced4388b330a0],[20539,20535,24627,1332,1192,30,1060,22,18,10,6,2,25,33,37,820,49,57,1564,1808,13,53,32783,1680,1580,1180,1840,1836],[0x1ee6b16a498a41a04101c09a00191,0x1cf6b1262a16419c4102809600491,0x1497ad8d720e62906208007200780,0x1cd794c96216419c4102809600891,0x1ee6b16a49cc520c4102009c00c01,0x1af72968390662a44103009000c11,0x1ee6b16a4a0e520c4101809e00c81,0x14f4b9ac5a0e62906208007201980,0x1af72909390662ac4103007e06011,0x1ee6b16a49cc5220620800a006013,0x1af72d093906a3144103008806031,0x18f7356a4a0e62906208006a06070]),
(0x170047020e003bf1f8070e39df8,[0x1c8c299e342dc0,0x2dcd33c67220a0,0x1d6c2b9e440cc0,0x15cd42de721860,0xcae5910d3bcc0,0x25846942a30860],[20539,24631,24627,692,18,14,38,30,26,6,2,312,1444,33,1328,57,21,45,1792,1560,49,1068,1676,53],[0x1ee6b16941483104073280a204039,0x1cf6b10101ccb4948312809804059,0x1884b9e312ca4399410340a0040c9,0x18f7356a4a0e62906208006006038]),
(0x11e040e3c006398e070771c1df8,[0x290e4acad23c60,0x1dac33c0912020,0x292e43c6d2ac80,0x112c439eb1a8a0,0x121431a438cc0,0x29e35a1cd224a0,0x3d0e4b06729880,0x156c511e972060,0x3d024b1a4314e0,0x248f1b4a65a140],[24635,24631,24627,1460,42,34,26,18,14,6,2,928,1176,37,53,1704,29,1548,688,32779,21,57,45,1792,24615,1464],[0x16d7a48341d8e518a208008a00358,0xed72d2a3158f20d0208008800748,0x1af639285a8e62906208006601138,0x1ee6b16a4a0e6104041940a402541,0x16d7a50a3998e1040520c08c02740,0x12e7a0e65a9ac1040520c05802f00]),
(0x12384e021c207f000f0f1e7bfc0,[0x2d0d3bc89338a0,0x2c8e2bce64b500,0x10cb794ed42920,0x1d2b7a0cc2b880,0x2d857112038500,0x10ab33cea43520,0x1d047a4ce5b0a0,0x34ef5a8c0204a0,0x156a3112f434e0,0x216c49ccf2b880,0x10cb2812d428e0,0x1d2b400ce2b080],[24635,24631,24627,1460,34,30,22,18,10,6,2,1200,37,808,25,1296,57,53,1564,13,1836,1328,41,49,440,1792,1664],[0x1ee6b16a498a820c4101c0a6001b1,0x1ac7a56e41d462906208006a004f0,0xee6b16a315241a04103c0a600891,0x1af63969314883a86208006a01390,0x1ab7a50e1040a398a41b008c02431,0x16a7b1ae3148941c6208007402470,0x1ee6b16a29067324410200a802811,0x1ee6b16a29069398410200aa02831,0x16f729ac4a0e62906208007002870,0x1ed7296c3992520c410200a804881,0x1ed7296c49cc520c410200aa04981,0x16e7b1aa3148941c6208007004b80,0x1af5b90951cc2080a41b008c05181,0x16f539ac4a0e62906208007405380,0x18f7356a4a0e62906208006206800,0x1af72969290683984103008206801,0x1cf6b16a29062080e64a00a206803]),
(0x3807000b808f83e1fe03effc00,[0x358203d0e18480,0xd0e111af0b000,0x25846942a30860,0x80d20d0e0b1e0,0x31af180440a1c0],[16443,16439,24627,1204,1060,1464,952,26,22,57,49,14,10,6,2,29,28691,17,37,45,1328],[]),
(0x19e030030001f87e3f3f7ff8000,[0x146c1100f6b820,0x35c61b04509000,0x40f10d846b8a0],[16439,50,28731,1200,34,30,26,42,18,14,10,6,2,28695,21,45,1832],[]),
(0x14305800783c003e1f1f3effc00,[0xc2f0096e231a0,0x86d6100e0bd60,0x58f135c022c60,0xd6e111af0b000,0x25846942a30860],[20539,20535,24627,1076,30,38,1328,22,14,10,6,2,812,1428,17,564,1572,57,1080,24623,53],[]),
(0x10787000f001f87e3f3f1e78000,[0xc2f015c413580,0x35e02902611c60,0x8af239ac18020,0x34ae2204709800,0x4441b1ae2bc00,0x1ee2846463440,0x15036904709800],[20535,24635,24627,1204,34,42,26,18,10,6,2,664,912,13,28687,29,57,1456,21,1576],[]),
(0x12704c023820fe001f1f3effc00,[0x86e5102d63c00,0x118d10d4f0b800,0x58f1b5ca20040,0xd4e111af0b000,0x25846942a30860],[20535,20523,24635,1464,1576,34,1200,26,22,14,10,6,2,564,17,936,57,53],[]),
(0x1e000f00f001f87e3f3f7ff8000,[0x35cf13080184a0,0x144c20c2f039a0,0x25846942a30860],[20539,24631,50,1456,42,34,30,26,1208,53,18,14,10,6,2,696,21],[]),
(0x70066011c03801ff00f1e7bfc0,[0xd2e131af0ac00,0x2dc163c071a040,0x98d181eb72420,0x44c6adc91bc00,0x25846942a30860],[16443,20535,24627,1332,440,10,6,2,30,33,1080,22,18,13,1436,45,1068,32795,41,49,28711,1324],[]),
(0x6186c003c0607800f0f1e7bfc0,[0x356353c0511020,0xd4e131af0ac00,0xc2f031aa12dc0,0x1ed1a9cc12c20,0x356e5184509000],[20539,20535,20527,1196,34,1568,26,18,10,6,2,37,692,45,440,53,13,21,1680,32799,1208,1296,41],[]),
(0x700660083c07b1e7070e07bfc0,[0x4481a5cf034e0,0xd2e11daf0a000,0x396d600c7220a0,0x9cd7a46809c00],[16443,20535,24615,1592,1072,30,1436,53,22,18,33,824,1196,37,10,6,2,25,28687,13,45,41],[]),
(0x6606c0031c03e0e383871c1df8,[0x4ce3892f03500,0x52d4080e3bcc0,0x1dcf0184143520,0x25a83b8cf08800,0x25846942a30860,0x29e35b587218a0],[20539,20535,24623,1196,34,1568,26,18,14,6,2,948,37,53,1304,29,1208,32791,45,28683],[]),
(0x6186c0103c07980f0f01e7bfc0,[0xc480a9cf03520,0x86a721af0a400,0xd4e121af0a400,0x9ca08d0d4bc00,0x25846942a30860],[20539,20535,20523,1592,1200,34,26,18,10,6,2,28687,1440,37,45,1196,952,41,32791,57],[]),
(0x5c0780023c07ae0700fe07bfc0,[0xcee129af0a400,0xd2d138ef0a800,0x8613b92f53400,0x8696a9e00b8e0,0x5401352e3bc60,0x29a971c6410020],[20539,20535,24619,1076,1184,22,18,820,10,6,2,41,45,1572,37,1436,49,948,13,1052,1832,28687,1060,1336,57,33],[0x1ee6b16a4a0e5218620800ac00c90,0x16d79dca431262906208008e00e80]),
(0xf00780007c0fbc1e01f3effc00,[0x102f009a972860,0xc0f0892e53480,0x829729a403c60,0x885185ca6a400],[20539,54,28675,28715,38,1572,46,57,30,26,22,14,10,6,2,564,17,1076,41,1324],[]),
(0x103c780007c0fbc1e01f3e39c00,[0x80f091cd48d40,0x88e1852d03d40,0x12f535c410c20,0x52d5008e1ac40,0xde02354609440,0x80f0a9ae1a480,0x92d5046e03c80,0x25aa1b88009c40,0x10e968c4609400,0x2c8e1b00549940,0x348e19c4609400,0x154d4980c22c60],[24635,24631,24619,38,46,1572,30,2,6,22,14,532,780,41,308,1820,17,1324,57,9,53,1080],[0x1af7292c5a0e62906208005c06007]),
(0x14381e0263f0001e0f70e07bfc0,[0xc0f5b9a811c20,0x90d38c0e5bc20,0x296c7a4a7220c0,0x1dcb4104a0a400,0x40e588ef1b500],[20527,24635,1592,1068,30,38,28715,22,18,10,6,2,13,1060,812,1424,33,1308,28687,41,53,1436],[]),
(0x1f00007c07cf03c1e01f3effc00,[0x82f02dc91a880,0x114e48c4f0ac00,0x46a1100f5b920,0x2ca34a84d0b000],[24635,24623,42,38,1700,50,30,26,22,45,14,10,6,2,568,53,36899,17,57],[]),
(0xc0c5e0001cf00f078070e39df8,[0x292b73c070a040,0x1de563889428c0,0x14692398d39900,0x1d04731e92a8c0,0x190f3b5851b880,0x1de37310a324a0,0x3ce242dc349140,0x31063bc6a2a480,0x2003730ca3a4a0,0x3c6e635042acc0],[20539,24631,24627,1456,1080,30,38,2,6,22,14,1308,33,41,820,49,17,1420,53,9,1812],[0x8f7346c5a928398a208005c041e0]),
(0x819fc003000781ef0f01e7b300,[0xc080b98d13d20,0x31a903c4519020,0x2c07628892a0c0,0x3c8e2a4e150160,0x1635058449500,0x21e07304a4ac60,0x2c27628a97a080,0x3d4d5b8a9320e0],[20531,24635,1720,1456,42,34,1192,26,18,10,2,45,37,5,692,21,144,53,49,13,680],[0x1ee6b16a4a0e6290620800ae010cc]),
(0x700670081c03b8e383871c1df8,[0x202c12dcf3a4c0,0x8ed3392f02020,0x31e35b94829c80,0x396d600a622060,0x204c099e03a5c0,0x8070a5cd43cc0],[16443,24631,24627,1204,696,18,14,30,26,1080,33,6,2,1316,1196,9,28683,49],[]),
(0x603e70081d00780383871c1df8,[0x396d63c672a080,0x24480b80d3bcc0,0xcae6858801140,0x200c09d627a4c0,0x312a72ca719880],[16431,24635,1720,1068,30,26,18,14,692,33,1560,41,49,308,6,2,9,21,684,53,1280],[]),
(0x66060e101c03e003f3f7ff8000,[0x48f1b4a053840,0x11ca28c4f0b000,0x114e28c4f0ac00,0x8aa2346f0b800,0x25846942a30860],[20539,20523,1592,1704,688,18,14,34,26,6,2,1420,28683,21,45,684,32807,32799,49,57],[])]

set_option maxRecDepth 9999 in
private def da_15_2 : Ds := [
(0x780730041c03870c73871c1df8,[0x1c4b0b10e33d40,0x8ee534c803c20,0x1d4e4184f0ac00,0xd8d5b92729880,0x396d63c6629c80,0x8ef3354043820],[20539,24631,24627,1076,1440,26,940,18,14,29,6,2,49,1316,1204,45,9,1192,952,32791,1840,41,1184,1560],[]),
(0x70c76001e03000fe0070e39df8,[0x11ca30ced2bd00,0x20cb2b08e3bd40,0x118658d0f524e0,0x1d265208c1aca0,0x2dc963c0811c20,0x10cb2a4ef53460,0x21ab31c6f238a0,0xde72156653500],[20527,24635,556,14,1164,30,1080,22,6,2,17,37,32779,33,564,1564,1676,53,28699,300,1068,41,49],[0x1ee6b16a4a0e6290610080b0008a9]),
(0x70c760081c038c06078f039df8,[0x202b1312e3bd40,0x4ef4354e48040,0x8ed425ca03c20,0x21aa11d2f0b800,0x354e4944408c00,0x354e4bc4408c00],[20523,20519,24635,1592,1700,30,1072,22,14,6,2,552,33,1436,45,37,28683,9,32795,49,1324],[]),
(0x5e0730041c03c70073871c1df8,[0x284b0b10e33ce0,0x8ce3b54803c20,0x2dea4b105310e0,0x204b0a54d3bcc0,0x316e4bc6729880,0xed3390a0b040,0x1d0c32922585e0,0x1c6f3292158180,0x256d620a721860,0x82a03cce434e0,0x40e429a779840,0x19e33a18258520,0x206231c2b52400,0x2ce433c6a62120],[24635,24631,24627,1076,26,18,14,6,2,944,29,1176,1336,45,1576,1440,33,1696,312,1592,1700,9,37,21],[0x1ee6b16a4a0e620ca20800b200d48,0x18e7a1ab524e61040520c0aa00dc0]),
(0x7c05e021c00781e0f70e07bfc0,[0xc2f0090d638e0,0x30ee43c0a12460,0x90e3b58f08c00,0xc0f0b1a7121c0,0x31a871c6410020,0x691050e634e0,0x10e3b58112c60,0x208f3b16250120],[24635,24631,24627,1460,38,30,1068,22,18,10,6,2,33,824,41,1436,1328,1572,13,57,53,436,1840],[0x12d5a98e79cc520c4102008c01381,0x1ee6b16732925220620800b401690,0x18f5b9aa4a0e6290620800b601780]),
(0xf807c0003c079e0f0f01e7bfc0,[0xc0f0890e4b540,0x292343c0c12c20,0xc2a03d0e4b440,0x94d4b90f08c00,0x2b1892e53500,0x40f6a9c912060,0x4b0914e4b500,0xc8a0892e43400,0x28834244c0ac00],[24635,54,28675,46,28723,38,34,26,22,18,10,6,2,1324,13,948,49,41,436,57,1568,1808],[0x18b539e941c62080c523407400f01,0x1ec5a92e41cc5234620800b601b10,0x1ac5bdca4a0e62906208007c01f00,0x1af7316a4a0e6290620800780600f,0x1ec5a928398a41b9a20800b806017]),
(0x18039f027031c00e073871c1df8,[0x29cc4bc6829c80,0x2c2e03cc2434e0,0x20eb33c0a12420,0x82603d6c3b500,0x218b31c4a0a400,0x1deb4184a0a400,0x286f4b98629c80,0x3d2b538e531100,0x3cc53b1c150920,0x406788ed5b100],[24635,24627,1464,1328,38,30,26,18,14,6,2,1060,33,1708,41,1304,57,32791,9,53,49,45],[0x10e6a96c79483104073240aa003c1,0x18f72daa4a0e6290620800ba049c0]),
(0x10cc601c1e03c0fe7f67ce00000,[0x9c403cac32c20,0xd855904809c00,0x184d095e01b880,0x5e3700cc2ac40,0x3d6460c4809c00,0x4409ccb2b060,0x382a125e661560,0x256d60d41400e0,0x348a1a5e639500,0x3ce6409ac22c60,0x39865bc4a0a400,0x142d03c821b8c0],[24635,24627,46,24595,14,38,30,1036,22,6,2,300,49,17,9,57,53,1536,1564,1828,25,1336,1072],[0xaf7106d62d4941cc208007a02078]),
(0x6601c1ece003870c0c071c1df8,[0x21e34b962204a0,0x392d43c62204a0,0x9064b14e0bc00,0x192c41c4b0a800,0x92c41dca0bc00,0x961501e8324e0,0x218a7244309000],[20539,20519,34,24623,1592,26,940,37,18,14,6,2,9,288,29,1712,53,57,32791,21,1720],[]),
(0x14c0183f9c007b018070e07bfc0,[0x94c4a1cf08c00,0x39e35244609400,0x92853023038e0,0x29eb7248130ca0,0x80f1858a3b900,0x25e45396130ca0],[20539,20523,38,24591,10,6,2,30,22,18,13,32795,420,41,28707,25,57,45,1712,49],[]),
(0x70051826000f83fe01f3effc00,[0x46f4b88063440,0x9ac225c11bc00,0xd81135e04b880,0x25846942a30860,0x10097044f1b580],[16443,20535,20531,1460,1196,1080,30,49,824,22,57,53,14,10,6,2,25,33,28691,17,41,1328],[]),
(0x53051826000fc3f801f3effc00,[0xc2f4b84023580,0xc2f72480131a0,0x4801358e4bc60,0x86f724800b580,0x25846942a30860],[20539,20535,20531,1460,1196,30,1080,37,22,14,10,6,2,28691,25,33,816,17,57,1336],[]),
(0x1f0007007001f87e3f3f7ff8000,[0x102f00c4c2b5c0,0x158e20c4f0b400,0x25846942a30860],[20535,50,24635,1456,42,38,30,26,53,1080,18,14,10,6,2,28695,21],[]),
(0xe002cc0c3c079e0c0c01e7bfc0,[0x468101ea4b5c0,0x4491a9cf03500,0x549139ed18100,0x28e26adc40a400],[16443,20519,34,24631,1440,1324,952,26,37,18,53,672,57,21,10,6,2,29,28687,13,45],[]),
(0xc0c398181c03b01801f3effc00,[0x25af0282371040,0xdcf091404b440,0x88e1854d4bc00,0x258e5a8e428cc0],[20539,20523,38,24631,1444,556,14,30,41,22,6,2,25,804,1548,17,560,57,45,28683,1080,53,9],[]),
(0xa182cc0c3e07980c0c01e7bfc0,[0x9a81a42a03dc0,0xc2f0090a4b5c0,0x25a81394103c60,0xd4e121af0a400,0x28e26adc40a400,0xdcf129a90a000],[20539,20523,1464,1704,1196,34,26,18,10,6,2,672,21,28687,13,41,29,32799,57,45],[]),
(0x70061c1600c001ff00f1e7bfc0,[0x2dca63c82284c0,0xd2e131af0ac00,0x31e972c4519000,0xcae6858801140,0x396d63c4509860],[16443,20531,20527,1720,1332,440,10,6,2,57,30,49,22,18,25,812,45,37,32803,13],[]),
(0x66060e1c018000ec7c771c1df8,[0x396963c6228480,0x2dca63c6128880,0x314e5bca719880,0x25846942a30860],[20539,20531,20527,1720,1332,34,1204,45,26,18,14,6,2,312,21,9,57,684,49,53,41,28703,37],[]),
(0x78068c13006001e0ff01e7bfc0,[0x31af02dc818440,0x2dc263c0509060,0xd001396f63420,0x396d6184509000,0x396d63c0411420,0x44c6adc81bc00],[20539,20531,20527,1324,1704,26,948,18,10,6,2,21,688,49,684,428,37,45,1552,1592,13,696,57],[]),
(0x5c061c16020041e700f1e7bfc0,[0x396a63c82304a0,0x2dc363c2511800,0x25846942a30860],[16431,20539,1720,812,22,18,1552,30,1076,49,37,428,10,53,6,25,2,13,32811,33,57,1180],[]),
(0xf005e0003cf80e0700f1e7bfc0,[0xc0f0896d4b940,0x94d4b96f08c00,0xd4e1352f0ac00,0x82f02dca1a5a0,0x96e1854f4b400,0x52d5396219c00,0x29c07a46811c20],[20539,24631,24619,38,1060,30,22,18,10,6,2,440,1580,41,33,1460,13,49,32795,53],[0x18b7b9aa4a0e6290620800bc01e00]),
(0xc706381c038003e1f1f3effc00,[0xc0f0888e5b580,0xc2f011cc6ac40,0x106d6396203c20,0x851898d5b820,0x5cc6ac8818800],[24635,54,24627,46,38,34,1332,26,22,14,10,6,2,940,17,28691,57,49],[]),
(0x14c019c383c38301800f1e7bfc0,[0x39424bc0609460,0xd2d5080e0bd60,0x82f029a95b860,0x5cb03daa1a440,0x25846942a30860,0x86e5852d03d40],[20539,20523,38,24623,1592,30,1068,41,22,18,10,6,2,440,25,804,1436,13,1712,1296,53],[]),
(0x1c701c01c038003e1f1f3effc00,[0x118e58c4f0b400,0xc8d1056e63c00,0x58e5808d19440,0x31a45bc0519840],[20535,50,46,28731,940,26,22,38,34,53,1336,14,10,6,2,29,28691,17,1824],[]),
(0x1f80fc01fc3f8fe0f0f1e00000,[0x18a223c081a420,0xc2f008ce2b480,0x19a32144809c00,0x467100ce2b480,0x1e4104cd1b8a0,0xd46088ae23400,0x194f2152138100],[24603,22,18,28731,54,46,42,1588,34,30,10,6,2,25,408,37,13,57,1832],[0x1cc59483525e8398410340b8000f1,0x1ec5a0e67292520c410340be001f1,0x1ee6b16a4a0e6290620800c0003f0]),
(0x186000fcc1de3f8e383871c0000,[0x80773d0509120,0x38a820c4b0a800,0x404139e91a0a0,0x38881bc0b11420,0x5e4700492a060],[20539,20491,6,2,24599,18,14,42,34,26,28711,9,32815,21,29,49,640,45,57,37],[]),
(0xcc047c003f3831f8f00007bfc0,[0xc0f0896d438e0,0x21cb79c2611460,0x38ed4002511060,0x82f02dc819da0,0x4ef0350313960,0x31cf214c851d20,0xcef4344103960],[20539,20515,30,28727,796,22,18,38,10,6,2,25,33,28687,824,13,32811,1700,1456,1808,53],[0x18b7b9aa4a0e6290620800c201980]),
(0x9e04ce001de3f8e000071c1df8,[0x1c2c119e043520,0xdea231c95a0a0,0x310b4bc6729880,0x25cc7a061208a0,0x12d438e410c20,0x10ae60de95a140],[20519,34,24635,24627,312,6,2,42,26,18,14,37,672,21,9,1704,1456,49,1792,1560,57,45,29],[0x1ee6b1073156a20d220800c401348,0x1ac7b96a4a0e6290620800c6013c0]),
(0x9980fc330187e1e00001e7bfc0,[0x80f08d2e63500,0x258343c0511020,0xc2f031c96a040,0x92d4398f08c00,0x312343c0511020,0x25846942a30860],[20519,34,24635,24627,952,26,42,18,10,6,2,29,28687,37,928,21,13,688,1704,32815,1552,57,1816],[0x1cf6a907314834b04102c0c401311,0x1ac7b96a4a0e6290620800c801330]),
(0x4f847c203f0031f8f00007bfc0,[0x20e35bc0611420,0x82f00cee5b500,0x2ce243c0509860,0x21a359c4509000,0x216c79ca220cc0,0x2d0d3806511020,0x641056e434e0],[20527,20515,30,28731,1592,1708,38,22,18,10,6,2,1332,33,25,416,13,1700,28699,53,49],[0x1ee6b168398a41a8410240ca00991,0x107735ea4b166290620800b6009f0]),
(0x70017c0e3cc781e7000007bfc0,[0x46f4b900134e0,0x92e1850f3b400,0x25846942a30860,0x8ed4006973c20],[16443,16419,30,24615,1592,1712,1308,33,796,22,18,57,53,25,10,6,2,28687,13,49,41],[])]

set_option maxRecDepth 9999 in
private def da_15_3 : Ds := [
(0x5801bc1c3e0780000f01e7bfc0,[0x29e87242419840,0x80f1854d4b900,0x28e26adc40a400],[16443,16427,16423,1720,1460,440,10,6,2,37,45,29,932,26,41,22,13,18,53],[]),
(0x16000fc1c3d879e000001e7bfc0,[0x21e4724a2304e0,0x152c42dc723cc0,0x24024394409460,0xd0d4894f0b800,0x12d4054e19040,0x94e1852f43400],[16443,16423,34,28715,1592,1712,928,26,37,22,18,10,6,2,29,440,13,1448],[]),
(0x7f0387f87c00000001f3effc00,[0x114e48c4f0ac00,0x88b1854f4b800,0x54e4808b19440],[16431,42,38,28707,30,26,22,50,36919,45,1840,17,14,10,6,2,33,1060,28691],[]),
(0x180001ffe003f8fe7f7ffe00000,[0x14ce20c4f0b000,0x3d8e30c4509000,0x398730c4509000],[12347,28723,1464,42,38,34,30,22,18,14,10,6,2,824,1712,25],[]),
(0x10f0780007c0f83e1f1f3effc00,[0x2cee425e551980,0x214d4bcac3acc0,0x29885a4ef338a0,0x20aa31d8d5bd20,0x25846942a30860],[24635,24631,1592,46,42,38,30,26,22,14,10,6,2,49,564,1828,28707,57,1688,33],[0x1ee6a50762cc520c410280cc002e1,0x1ee6ad4941cc520c410300ce00661,0x1ca7b0c52250758c410340cc00e21]),
(0x1c001e001fc3f8fe7f7ffe00000,[0x14ce20c4f0b400,0x8a33102f6b800,0x25846942a30860],[16443,24631,1336,38,34,30,46,1588,22,18,14,10,6,2,28699,25],[]),
(0x11c070001fc3f8fe7f7ffe00000,[0x14ce20c4f0b400,0x14cd20c4f0b800,0x25846942a30860],[20539,20535,1592,46,42,820,22,18,14,10,6,2,36903,57],[]),
(0xff87fc7fcffbffff000000000,[0x14803a0461bc20,0x110938c4609400],[28707,30,26,22,18,14,10,6,2,41019,54,50,46,42,38,33],[0x1ee6b16a4a0e62906208001c001ff]),
(0x7801c3efc0079e000001e7bfc0,[0xd0c4b9420bc00,0x80f1854c4b900,0x152d410c05b8e0,0x188f3adc86a4a0,0x15cf22ce8325a0],[16423,34,20539,28719,440,10,6,2,26,22,18,13,29,28703,416,1712,952,32819,37,41],[0x16a7b9ac4a0e6290620800d000f00]),
(0x7c01fc383c38000000f1e7bfc0,[0x829181ed5b940,0x80f0adca1a5a0,0x3d454b90330480,0x96e1854f4b400,0x25846942a30860],[16427,38,24635,24623,824,22,18,30,10,6,2,25,28687,13,804,41,33,1712,32819,28707,1808],[0x1ee6b1673292520c410200d200e81,0x1076b9ec5a926290620800c200f80]),
(0x7381fc383cc0000000f1e7bfc0,[0x80f08d4d4b960,0x190b3954f4b080,0x29225bc0419820,0x2d4d4806511020,0x2d2153c0411860],[16427,38,20527,28731,1080,30,1708,41,1588,420,10,6,2,33,22,18,13,25,1820,28699],[0x1496b9ec5a0e6290620800bc00e70]),
(0xe0fff80000000001f1f3effc00,[0x56d5008c19440,0x296263c861a020,0x88c1856f53400],[12339,46,42,28711,34,30,26,22,28691,14,17,10,6,2,37,1200,1720],[]),
(0x8604c03000a3d7047b80fc1df8,[0x10ee2a5ac1bd60,0xca04b48762dc0,0x118f1ad2d3b8a0,0x156c6a48f1b8e0,0x9ac0a1ee32800,0x298673da808040,0x11ed49dc51b160,0x5ac7a04e028c0],[16443,16439,20531,28719,304,6,2,18,14,28695,9,21,57,53,1060,1184,1080,49,920,820,37,33,25,29,1200],[]),
(0x184c0c03000bc50e7887c039df8,[0x92d0ad8f3b800,0x1d8b6bc0309040,0x31e969c4408c00,0x25846942a30860,0x106a7b50c31ca0,0x82f01dcd5b120],[16439,16435,24635,24607,824,22,14,540,53,6,2,25,9,308,1060,49,1200,1324,57,33,28719,41,29,908],[]),
(0x18438c03000a3d7047b881c1df8,[0x35e63b04509000,0x58a0350730c40,0x152d22d8f3b860],[16439,16435,20511,28731,824,284,6,2,53,18,14,9,21,28695,1332,688,1324,49,896,1460,28707,29,1816,1708,1704],[0x1ee6b16a4a0e628c410100d403099,0x14f7358b4a0e629062080086030b8]),
(0x5404e03000b841e700f1e7bfc0,[0x39e06b06509840,0x25846942a30860,0x2b725ac1bc40],[16443,16435,20535,944,440,10,6,2,33,22,18,28699,57,13,41,28719,45,28715,28711,25,820],[]),
(0x6404e03000b841e700f1e7bfc0,[0x358b73c0511860,0x1ed62dc112460,0x250730c4509000,0x39e86b0c2204a0],[16443,16435,20535,944,1436,1080,816,22,49,18,37,45,1184,25,10,6,2,29,13,28687,57],[]),
(0x7004e03000f801e700f1e7bfc0,[0x358a73c83308a0,0x18ed4394c23ca0,0x25846942a30860],[16443,16435,20535,1332,440,10,6,2,49,30,28707,33,41,13,22,18,37,28699,25,1180],[]),
(0x8c04983000bc50f1807f039df8,[0x8ee0a5af5b000,0x10cf2b58e42860,0xdec720cd2a880,0x8ee0a5af62c00,0x25846942a30860,0x92d79dc103160],[16443,20535,20531,24615,1076,312,6,2,22,53,14,17,9,564,57,824,25,37,28703,560,33,49,1448,28715,1676,1720],[]),
(0x881cb03000f841f300c1e7bfc0,[0xc2e025af13160,0x14cd3a1cf23140,0x398a7b4e328880,0x19ac51caf23900,0x5cc5812f13460,0x2d8d0382919840,0x14ef3358e42880,0x31ed4a06709800,0x298f720c42b4e0,0x25eb6382611c60,0x114c720af334e0,0x5cc7806d12d20],[20539,20535,20531,24615,1076,2,160,26,18,10,53,57,688,21,932,13,49,1448,37,33,29,5,28715,1024,1176,1720],[]),
(0x84c4983000bc50f1887c039df8,[0x8ee0a5af5b000,0x1de96b04408c00,0x9ac5a40e0bce0,0x8ef0398d4ac20,0x31e03b52311020,0x25846942a30860,0x52f0358e3ac40,0x44e381e96b160],[20539,20535,20531,24615,1076,2,6,28683,22,14,53,57,25,9,17,564,908,37,49,824,304,29,1172,1324,1676,28719,45,1696,1720],[]),
(0x8704e03000ec44e58270e3e1f8,[0x40f2b98d4ac40,0x92f0358b2b820,0x82f015c96b160,0x398b7b44408c00,0x2d8f4b44e080a0,0x92d095cf03160,0x44f025ac595c0,0x25846942a30860,0x8ae0a5af62c00,0x298f338ed20d00,0x10ce1a1ac79d40],[20539,20535,20531,24615,820,2,6,28683,14,17,53,49,560,568,664,29,21,9,1448,37,932,1184,28715,25,668,45,1804,57,1324],[]),
(0x9604e03000dc48e38470fc1df8,[0x35807b8c509040,0x398a7b502204a0,0x146f221a7531c0,0x82f019c96b160,0x82f02d8e4b4c0,0x298f434ee20ca0,0x40f6a5cc11960,0x11c71b14d400a0,0x21af71c8c50ca0,0x148f1a98e3b500,0x1690b1ed138c0],[20539,20535,20531,28719,688,18,14,6,2,21,9,28683,49,57,692,1080,1184,29,1688,304,796,28703,53],[0xef719ac5a928290620800d206c00]),
(0x18818b03000f841f300c1e7bfc0,[0x14ed3298e43c80,0x31ed4a06709800,0x298f439a729880,0x25846942a30860,0x298f720c42b4e0,0xc0e089ed5b120],[16435,20535,24635,24615,1332,432,10,26,18,2,53,688,21,1448,13,49,29,37,1176,944,160,45,57,1024,33,24611],[]),
(0x184c0983000bc50f1887c039df8,[0x31e03b52309040,0x398b4bc0511820,0x19ae215e343140,0x31cd4a04609400,0x1dab63c0410c20],[16435,20535,24635,24615,1332,304,6,2,22,14,9,17,816,25,53,28719,540,908,49,29,1172,28707,57],[]),
(0x5804cc30007841ec00f1e7bfc0,[0x1ed62dc112460,0xd2e1358f0ac00,0x31e37244509000,0x31a273c2719800,0x25846942a30860],[16443,16435,24631,1072,440,10,6,2,26,29,28703,49,18,13,696,33,1448,1336,24615,45,944],[]),
(0x6804cc30007841ec00f1e7bfc0,[0x1ed62dc112460,0x358373c0711820,0x21ca63cc939480,0x250730c4509000,0x358b73c2719840],[16443,16435,20519,24631,1072,1440,952,26,57,37,676,18,21,10,6,2,28687,29,1688],[]),
(0x86048e3000dc48f80470fc1df8,[0x25eb6384509000,0x31c74bc6128880,0x25e67304408c00,0x96c780ce0b520,0xcae6858801140,0x1dcf628882b460],[16443,20531,1720,20519,1076,948,312,6,2,57,37,18,14,28695,9,21,53,33,28719,25,28715],[]),
(0x84c481f000c3cf18078c039df8,[0x25eb63881308a0,0x1d2a63c0311020,0x94c424ef0b800,0x21ec71c4d0a800,0x25846942a30860,0x186e225af2b160,0x39884bc0611420,0x493b9880a9e0],[20539,20531,1720,20519,1076,2,6,292,22,14,53,57,17,9,816,28715,37,49,25,29,1556,28691,824,1448,1844],[]),
(0x8704963000ec44f80270e3e1f8,[0x8af0398d0ad20,0x52f0358b2b840,0x25e07316311020,0x96c7152f0b400,0x25eb6382410c00,0x82c595cd4bc00,0x31493b8c823460,0x25eb638a309040],[20539,20531,20519,24631,1076,2,6,28683,14,17,37,548,9,49,53,304,1324,33,568,28719,41,57,25,668,28703,1164,21,1804],[]),
(0x8e048e30007c60ec0380e39df8,[0x31c74bc6228480,0x398a4bc6128880,0x250730c4509000,0x50e125af03160],[20539,20531,1720,20519,948,26,18,14,6,2,312,33,37,29,676,21,304,57,9,53,1048,49,41,1164],[])]

set_option maxRecDepth 9999 in
private def da_15_4 : Ds := [
(0x9c04c63000bc50e6007f039df8,[0x31c87a4c220460,0x35807b8e611420,0x10a933d8a43860,0x92e3b58f0ac00,0x82f02d8d3b920,0x82f01dcc6a560,0x31e54b90220460,0x8ee0ad8f4b400,0x25c17b16301040,0x25846942a30860,0x10c928d8e7a900,0x19c82bd8d1a880,0x188d195e8531c0],[20539,20531,24631,24615,820,22,14,6,2,312,9,304,57,49,1324,25,1052,17,1444,1804,53,37,41,1684,28703,1792,1164,28691],[]),
(0x981ccc3000f841ec00c1e7bfc0,[0x31a97a06701820,0x25c07b16519040,0x46813d8d02d20,0x14e933d8e42880,0x398a7b4a230ce0,0x21a47b141380c0,0x1ccf6288e434a0,0x681058d4ade0,0x25846942a30860,0x31e64b903208a0,0x82e00de96b160,0x188d29de8531c0,0x380f1286469960],[20531,24635,24631,24615,948,26,18,10,2,432,1324,49,29,1024,160,57,5,33,53,1444,37,1688,1168,13,1800,1560,1064,45,696,21,1544],[0x1ee6b16a4a0e6290201880d601151,0x1ed7314b42420188e62900d601215,0x1ee6b16a4a062398202900d801311,0x1af7316a390c8080a91880d406044]),
(0x94c4c63000bc50e6087c039df8,[0x1d2d63c0309040,0x398b7b44609400,0x258b3bc0410c20,0x80f09dcc5a5a0,0xde523147424c0,0x80f6a5c75b020,0x1dc96b16009440,0x2d8d4b8ef00440,0x106a63d07324a0,0x1d8b7a44309000],[20531,24635,24631,24615,820,22,14,6,2,304,1324,25,49,540,57,908,17,9,37,1444,1184,1536,29,1556,1080,552,1824],[0x1285316d79dc6290620800a4010b8,0x1cf6b16a49c83119010140d801289,0xc55bd2a731a41a0e20800ca01298]),
(0x6404bc3000b841f000f1e7bfc0,[0x1ed62dc112460,0x25cb6006511020,0x39e36244509000,0x18ee2a12f62880],[16443,16435,16423,28727,1076,1444,824,22,18,49,10,6,2,25,13,28687,432,33,29,57,1720,1536,37],[0x10f4ad4e6b0e62906208008e05270]),
(0x94c49e3000bc50f0087c039df8,[0x258b3bc0410c20,0x31c77a44609400,0x1d8d4bc0311020,0x212a63880284c0,0x3d8a4b881308a0,0x10c728d8a7a120,0x82f01dc95b1a0,0x8097ad8d0b8e0,0x10c72bd881a920],[20531,20519,24635,24607,824,22,14,6,2,304,9,25,1336,49,57,804,41,37,1696,1536,17,1324,29,908,28707,1812,1172,1076],[0x1ee6b16a4a0e3118a10100da01289,0xc55396c7a5a41a0e20800c401298]),
(0x943c91f000a3d7100b881c1df8,[0x31e63a44509000,0x2d8d4b8e51bc80,0x31e049cc411420,0x1dc96b16f19480,0x31283bc0411420,0x31283984408c00,0x18e84a98013c20],[20531,20519,20511,28731,824,2,6,284,18,14,9,37,696,896,21,1076,1692,29,1824,688,53,1324,1176,1444],[0xe65250f5b9ac1040520c08c01287,0x189238a8799a7081631280d801289,0x1ee6b16a4a0e6188a40800dc0128b,0x1ea41cce4b58b204031140dc01299,0xef735865a9282906208008c012b8]),
(0x919c83f00087de100f01e7b300,[0x152d63cc038480,0x31e84806511020,0x24a323c0609d80,0x242703c8328980,0x58a03c4541060,0x1280b14519040,0x4441950963c00,0xc2e009e953100],[20531,20519,24599,18,24583,2,26,10,28703,21,5,420,144,640,28727,1160,49,37,1560,1448,1072,1696,1332,13,29,1076],[0x1287b9ac5a8e6290620800de01233]),
(0x807c3c300099d9933cc061b300,[0x30a9209c0304e0,0x9cc58ccd4bce0,0x19eb6386439520,0x10681140761820,0x11ac5150f0b800,0x1ea634a340820,0xea60483289e0,0xed6046579040,0x3083289e1300e0],[20531,24635,26,18,10,2,13,5,53,57,29,21,1844,1200,1324,45,41,1072,1448],[0x1ee6b0e33096a4a0a40800ae01f00]),
(0x8c1ccc3001a19788c0c81e0cde,[0x1468124ee23d80,0xc8d29dcf5b040,0x24ea63c0409500,0x58a4352f31c00,0x15ac5906f3b840,0xcae6858801140,0x1de46b16118040,0x3c8d2a86972160],[20531,20511,24635,1208,1692,2,18,676,10,29,180,21,432,49,37,1040,1544,33,28715,672,13,1324,25],[]),
(0x8b84f0300069e5813035860f1e,[0x1008094ef634c0,0x1d8a33c0922020,0x1c080a48f638c0,0x218b4bc4619ca0,0x21e22b16619120,0x1ec504ce3b480,0xdec5890e4b4a0,0x298e334e509000,0x31e72a48240cc0,0x21c57b16919c40,0x2d8e4352411460,0x48e01dac79940,0x21a97b16519040,0x18414918839400,0xca6388938820,0xcae125ac7a160,0x140920cc243580,0x184129d8922000],[20531,24635,24631,24615,564,10,2,432,1324,49,1040,37,17,928,29,33,692,1544,1536,788,21,25,5,28719,1820,1208,1828,952],[0x1ee6b16a4a0e6290620800e001145,0x1ee6b16a4a0e6290620800e201194,0x1ee6b14b39928214201880e201261]),
(0x1e00031cce1e0780070771c1df8,[0x2dcc7a84509000,0x21e34b9a629c80,0x1dcc33c0912020,0x2dcd53c60204a0,0x1665398410c20,0xdee6952a42c80,0x480a8ec72cc0,0x4808ceb728c0,0x25cd7a06729880,0x35ca4ad0523c60],[20539,24623,42,28727,312,6,2,14,18,34,26,696,21,9,45,1588,57,1176,1792,37,29,944,296,1804,1408],[0x16f4a8c56b907104041b00ca041c1,0x16f524c541dae20d820800ca04348,0x10f734e662d49290620800e4043c0]),
(0x1e00031cce183e0ec0c071c1df8,[0x25cd43c6128880,0x39074bc0409440,0x39274184408c00,0x9cc0bc083a4c0,0x198e38c4b0a800,0x2dcd7a86729880,0x35cf42d23228a0,0x198e79c4a02c20],[20539,24615,34,28727,952,26,42,18,14,6,2,696,1432,37,21,45,1588,29,9,1576,1816,1804,1712],[0x10e6bce662d491040520c0b804307,0x1ee6b128398a4189610280e604309,0x1ee6b128398a41896a0800e80430b,0x1ee63528080e650c4522c0de04319]),
(0x9e0470f00099d98330c618331e,[0x30e43390308800,0x58a43c8729800,0x30e533c0208d00,0x30e533d0908c00,0x246813d8b334e0,0x1ccb63d2118040,0x11ec5140d0b900,0x140d0bdcc22140,0x21ea600a721820,0x19e23b1614a060,0x100d095ec72140],[20531,24635,26,18,10,2,29,5,432,57,152,896,33,1544,1324,49,41,1800,1064,1792,21],[0x1ee6b16a4a062080e62900ea010c5]),
(0x1300e03800ac14e0727b03e1f8,[0x82d62de7015c0,0x8ae09daf62c00,0x2462704c55b140],[16443,16439,16435,24623,1072,692,1336,57,944,49,436,53,17,6,2,28683,45,41,14,29,9,21,820,28711],[]),
(0x2a00e038009c10e470771c1df8,[0x4ef1358672c00,0x8ce09daf62c00,0x25846942a30860],[16443,16439,16435,24623,1072,928,1332,53,808,57,49,696,18,21,29,14,45,25,9,28711,6,2,28683],[]),
(0x18218e03800b811e0f0fe063fc0,[0x4665b1e7009a0,0x35c67b14220ca0,0x19ea63501200a0,0xced13c0e62c20,0x6613da70ad80,0x3da76382511060,0xc0e089ec3b560,0xcae6858801140,0x1daf62c6e08800,0xced12d8f0b800,0x39ed4b1472a080],[20535,20531,24635,24623,1072,2,18,10,688,21,49,768,57,440,53,692,25,928,45,37,29,5,33,28679,932,1800,1552,1448,13,1332,1704,1680],[0x1ee6b16a4a0e6290620800ec03015,0x1ee6b16a4a0e6290620800ee0301c]),
(0x181c0e03800ac14e2727b1381f8,[0x158b6bc0410c20,0x96f031cd094e0,0xef0b5cc11560,0x82f015cc3b560,0x15eb6342311000,0x8ed0ad8e03ca0,0x312d414c723c60,0x2d8e69c4508c00,0x1ee69c4c09560],[20535,20531,24635,24623,1072,2,6,14,28683,17,49,532,652,53,816,9,57,1332,37,928,29,1180,45,21,684,824],[]),
(0xb85302c0216026d3835860f1e,[0x48c5b8cd3bc00,0x31aa7b8a018440,0x19a723c0809560,0x39e96354010460,0x310e29c6411940,0x1ed391cc59820,0x29ee4312511860,0x21c57b54912c60,0x29af4b10e188a0,0x19c47b16702820],[20539,20535,20531,24623,688,2,28679,10,53,21,49,432,17,57,13,45,532,33,5,25,41,1040,800,180,1544,1308,664,28703,29,1444],[]),
(0x2a05302c021c00ec78771c1df8,[0x39e76b02511000,0x21ca6bc6b224a0,0x39e9634a220460,0x25846942a30860],[16443,20535,20531,24623,688,18,14,45,6,2,28683,21,9,49,28715,936,53,1664,1076,800,57,1208,1444,37,25],[]),
(0x2e05302c021c00ec70771c1df8,[0x31a773c0509040,0x358b73c0511020,0xee3358b0a040,0x39eb6344309400],[20539,20535,20531,1076,1440,2,6,28683,26,18,14,688,57,49,53,33,9,28703,21,45,1668,41,308],[]),
(0x6a05302c001c00ec78771c1df8,[0x358b73c0409440,0x39e963482184a0,0x11c82a9af1b120,0x29ac4386922ca0,0x152e431af22860],[20539,20535,20531,1460,688,18,14,6,2,300,53,57,1548,49,21,24619,936,41,29,45,25,308],[]),
(0x901d0c23030620730cc679b31e,[0x1daa3392f1ac40,0x35ee4ac61380c0,0x29ac33c471b920,0x25877b54110060,0x202f0398b234a0,0x25846942a30860,0x8ec6a9e64b860,0x15af4102c5b800],[20539,20535,24627,24623,432,10,26,18,2,57,696,1152,53,13,1296,180,1432,45,21,5,29,41,37,940,1808,1664,1824,24619],[0x1ee6b16a4a0e6290620800f00610c,0x1ae7b16431d49188a80800ee06144]),
(0x88650c23030620733c0679b31e,[0x21eb634a308800,0x2de8734a601c20,0x1c4b1b9ea325a0,0x48d2a1cf03160,0x39ed52d24394c0,0xdcc389ed51920,0x4ad221cf62c00,0x21cc5840f234a0,0x25846942a30860],[20539,20535,24627,24623,1200,2,26,18,10,940,57,53,180,1296,13,21,1032,416,41,49,29,33,1432,45,28695,5,1664,1076,1844,1828],[0x1ee6b16a4a0e6290620800f206203]),
(0xb8504ec0216180d3835860f1e,[0x15cf121891b540,0x48b638ca03ce0,0x390c4bd4d12c60,0x316a3388d09c00,0xd0c4b8ad53c40,0x9e81a9ae2b120,0x194723d850a000,0x1dec3388d0ac00,0x1466111ac7a900,0x35897a1c611460,0x310e2806611140],[20539,20531,20523,24631,948,2,168,10,49,25,53,28687,57,41,21,5,45,13,1064,33,17,800,664,432,532,1444,1040],[]),
(0x2c05262c02038c0f8780e39df8,[0x358873c0511820,0x31e5538e120860,0x39e06b12611420,0x9ac4a9cf0a000,0xcae6858801140,0x10ca5b1ee194e0],[16443,20531,24631,24623,304,6,2,22,14,568,25,9,1052,28703,49,45,820,1684,1292,33,1444],[]),
(0x28c5262c02038c0f8e00e39df8,[0x218d53c0410c20,0x44d5390c03d20,0x390c4944d0ac00,0x390c4bc0d12c20,0x218953c0410c20,0x242b121ca681e0,0x10a83296c19de0,0x39e96344509800,0x14c470dec5b4e0],[20539,20531,24631,24623,304,6,2,22,14,45,9,1036,57,544,17,820,49,24619,41,25,33,1444,1440,37],[]),
(0x2e0510ec02460607333666331e,[0x31e6728a308800,0x15c623c0b0b580,0x39eb6342220ca0,0x16a2b1ee31020,0x14cd0b9ec58080,0x31e4538c308800,0x39e06b16220ca0,0x25846942a30860],[20539,20531,24631,24623,944,2,18,10,432,13,49,57,796,1208,45,41,1544,1280,25,692,5,800,1444,1800,28679,21,53,1680,1048,1192],[0x1ee6b16a4a0e6188a40800f405007,0x1ee6b16a4a0e6290620800f605015,0x1ec538cd3a12b080a41880f405034]),
(0x3c05862602038c00778f039df8,[0x358873c0611420,0x31e55392120860,0x148d62de3724c0,0x31aa70c4609400,0x316a30de523920,0x19c92bd8b23460,0x29c863c0410c20],[20539,20531,24631,1200,312,6,2,30,22,14,17,1436,57,45,820,24619,53,1792,1684,9,25,1068,552,1292,37],[0x18d73c865040549d0312c0f405029])]

set_option maxRecDepth 9999 in
private def da_15_5 : Ds := [
(0x4c05262c02038c0f8780e39df8,[0x358873c0611420,0x39e96284408c00,0x5c803daa13120,0x25846942a30860,0x10af3296c1b8e0,0xdee3954622d80],[16443,20531,20523,24631,820,22,14,552,41,6,2,17,28683,9,53,25,824,57,28719,29,28711,1684,1292],[]),
(0x48c5262c02038c0f8e00e39df8,[0x82d5390c4bc00,0x218d53c0311020,0x80f535890a1c0,0x29af4b10013820,0x92c4394f0b400,0x25846942a30860],[20539,20531,20523,24631,820,22,14,6,2,41,28683,57,25,17,544,1036,9,33,24611,304,1444,53,28711,1812,1292,1820],[]),
(0x4b050e2c0203980f8980e39df8,[0x94d0b90f4b000,0x31e7538a120860,0x31e5728e218480,0x40f7218d12540,0x316a338a723460,0x106b63cca2b8e0,0x390f4b1aa00820,0x2dee328e819480,0x52c4384d03d40],[20539,20531,20523,24631,948,2,6,28683,14,17,41,1064,568,57,33,21,49,29,816,1044,28711,9,1536,1820,1444,1804,304,1688],[0x1ee6b16a4a0e6290620800f804608,0x1c26b1495bcc72910100c0d605409,0x10f4b1ae5a8e6290620800a405418]),
(0x5c05862602038c00778f039df8,[0x29c863c0410c20,0x358873c0611420,0x31e9728c120860,0x25846942a30860,0x11cb6246a2bcc0,0x25ec5a8c722060],[20539,20531,20523,24631,820,22,30,14,6,2,17,28683,41,57,37,1180,1292,1536,1064,49,9,28691,45,304],[]),
(0xb01d40e3030606130cc679b31e,[0x296c7a50709800,0x398b7b50328880,0x20aa23c0e62c20,0x35877b92411460,0x25637a9a1380c0,0x1daa33c4e1ad20,0xccc3bd2e13540,0xd2e13daa3b0c0,0xc4f6a9cc324e0,0x1e80b169228a0,0x186b11dea725a0,0x14887ad8e03420,0x8ec30dee4b540,0x21255118608800,0x1e40b16a2a500,0x18b7850a224a0,0x316f228a142400,0x2441181ed61940,0x116c7942e43400,0x392f12c6d390c0,0x14807ad8e0b500,0x380f4356628880],[24635,24631,24627,26,28703,18,10,2,1432,432,692,164,1152,57,49,1544,1680,1312,41,45,5,13,53,37,21,1700,172,1080,936,29],[0x882ad8d724201894f31c0ea01505,0x1272a98f710620816d3200dc01605,0x1cf6b16a21928188a70800f404544,0x8d731682a54f31c201880ea04950,0x12f731472916d320620800dc06850]),
(0xb05302c006c63027074e3e1f8,[0x39eb6344408c00,0x8ae0ad8f53400,0x15cf0094d0ad80,0x8ae0a9af62c00,0xcae6858801140],[16443,20535,20531,24623,560,14,6,2,28683,17,53,49,9,24619,936,1208,692,25,1044,1676,41,33],[]),
(0xac50c2c00787800f071e3bdc0,[0x46f0394b13580,0x5cf00d6a131a0,0x82a6b16f00dc0,0x40f1b9aa5b040,0x98d52c2f00dc0,0x40a6b16f13860,0x28e26adc40a400,0x16c129a30bdc0,0x9cf08d4b03580,0x386f62c2253400],[20539,20535,20531,20495,1208,2,6,28683,57,1444,944,13,45,37,17,820,53,1292,49,25,9,552,29,1068,952,1840],[]),
(0x2b05302c006c43027074e3e1f8,[0x39e06b16408c40,0x825729af5b000,0x15cf029a15b040,0x39eb6344408c00,0x112c438cd3bc60,0x14261218b7b540,0xcae6858801140,0x358b7b8a311020],[20539,20535,20531,1076,1440,2,6,28683,14,33,53,560,37,57,45,1676,21,664,28699,952,564,1308,25,49],[]),
(0x6805c02301181e00f0f1e7bfc0,[0x39e96b0c128880,0x56e131aa03c60,0x25846942a30860,0x148f721ac324e0],[16443,20535,20531,1072,440,10,6,2,26,29,952,18,57,28715,13,37,49,692,53,33,21,1208,1432,45],[]),
(0x61850c2c00607800f0f1e7bfc0,[0xd4e1358f0ac00,0x316e53c4509060,0xd8b1354f0b800,0xd6e131af0a800,0x358b73c6709840,0x25846942a30860],[20539,20535,20531,1460,944,26,34,18,10,6,2,37,428,45,21,1208,53,13,28715,1552,684,1688],[]),
(0x6a05302c00584600f0f1e7bfc0,[0xd8b1354f0b800,0x39e06b06409440,0xd6e131af02820,0xd4d0b96f03040,0x150c4b8cf3b480,0x82e5358f1ac00,0x25846942a30860],[20539,20535,20531,1076,1312,2,6,10,18,692,21,1208,57,28687,37,25,13,952,816,41,29,24623,33],[]),
(0x93050626003c3c198070e39df8,[0x54f0358b13920,0x9cc5a54f0b400,0x29af5b1c910020,0x25eb6340511820,0x39013a9a379160,0x25846942a30860,0x31c953c0309040],[20539,20535,24627,24623,1068,30,22,14,2,6,304,9,33,57,53,25,552,1684,804,1172,1804,1436,1292,45,41,37,24619,1204,17,1336],[]),
(0x1604633800d809e0f430783fc0,[0x38ed4314220ca0,0xc2801dc663c40,0x9ac58dcf09800,0x1dc643d8512860,0x39e26b16509000,0x10ed4392c28940],[16443,20531,24631,49,33,2,57,1080,41,13,10,440,18,45,37,796,53,29,5,696,25,816],[]),
(0x1584783800c60e64313066331e,[0x58b334af03880,0x8ed439261b140,0x2cae234cf0a400,0x31670a08f2b8c0,0x39ea6350018440,0x18ab63c0809c80,0x15c47b16809800,0x10ad33d6c01c20,0x3d8b3a4c32a080,0x3ced42c6651520],[20539,20531,24631,24623,432,10,2,28679,49,33,57,45,37,1080,21,548,13,1172,17,672,29,53,540,5,1448,25,812,1680,41,564],[]),
(0x14c46638003c30f0760c039df8,[0x38ef4358b08040,0x9cf01dac5a020,0x21eb61c4408c00,0x310e3944408c00,0x39eb6340511820,0x1d8b43c0410c20,0x90d3b82c03d60],[20539,20531,24631,24623,816,22,14,6,2,28683,25,57,45,1336,1036,544,33,1448,940,17,9,53,1444,1812,29,41],[]),
(0x15841b3800f003e0f1f1e98c00,[0x44d191cc03d60,0xc250188e63c40,0xc26015cf11180,0x9ac58c2f03880,0x58b1b44f03880,0x28e26adc40a400,0xd8b13c0609480,0xde01316571820],[20539,20531,20499,1336,1448,2,28679,10,17,49,944,21,24591,57,45,13,1168,1816,1720,24599,5,404,25],[]),
(0x50c58626023000e071f3effc00,[0x2dc46bc0809c40,0x39ea6b102304a0,0x29ee4b103310a0,0x308e1944a0a400,0x308e1bc0a12420,0x8d1b96f13020],[20539,20531,24631,1200,312,6,2,30,22,14,37,49,804,33,9,1436,57,1068,45,53,1292,552,1556,41,1792,25,1336,820],[]),
(0x55047838008c0ce47070ec61f8,[0x31a573c0410c20,0x358b73c0311020,0x10ed4392c1bd40,0x8ce2b58f0ac00,0xd0d3b92623140,0x15e03316809c40,0xde971da823140],[20539,20531,24631,944,1436,2,6,14,560,33,57,1080,37,49,308,29,796,1336,41,25,1548,9,564,800,1204],[]),
(0x1f0007801e03c03e1f1f3e39c00,[0x35845bc0912820,0x31cd7ac4809c00,0x82f035cc22c60,0x450b5cc22c60,0x80e6bc6b0b080,0x35cb2306f08800,0x3cac3350450d20,0x214e4bcac32ce0,0x290d3bd2561960,0x28ed42586595e0,0xdcd7900509840,0x2910d8e591a0],[24635,24631,1080,30,46,24627,38,2,6,22,14,49,564,25,1700,780,41,53,17,1820,57,9,1564,28683,1068],[0x16e6250d79cc5204031280de03a01]),
(0x941c6320c306387403061e0cde,[0x386d12d482bc80,0x284d1a5cf230a0,0x1d8b424c308800,0x58b3b50f32400,0x38ed414c378960,0x31e64a023008e0,0x286d13c8c2a5c0,0x11c92bd4b13460,0x182e021ac79d60,0x1d0f3256c08800,0x38862a1a3589e0,0x1dc143163309e0],[20519,24635,1080,1700,416,10,18,2,904,13,29,180,33,1576,684,49,24623,412,1424,1816,1152],[0x1ee6b16a4a0e6290620800fa00295]),
(0x9584782033c00e64313066331e,[0x118b2b4cf0a400,0x198b2b88f0a000,0x40c5bcae33480,0x286c13cee43520,0x34ee4ad4f19040,0x216a79dc511860,0x14c961101381e0,0x1d6c7a4c3208a0,0x2de66b88308800,0x2d8e2b4c402420,0x212e3986c11540,0x3c41199a75a1c0,0x256a79da511060,0x9eb521a71a5c0,0x18270208f638a0,0x16c0a8ae33480,0x2c03089e5699c0],[24635,24631,24627,10,28687,2,1416,1328,684,49,1172,824,17,37,920,1168,800,1700,29,1044,21,540,1824,1204,1576,428,1428,25,1816,904,5],[0xa822d8a73da9398201880ea010f0,0xc722d8a6b9e9194204080e201321,0x1ee6b16a4a0e6290620800fc014d0]),
(0x94c46621830c30f0760c039df8,[0x218e3bc0410c20,0x2d8e3b50f08800,0x21a77316f08800,0x2da773c0509840,0x248d1bcac51cc0,0x28cc2bc6d4b880,0x80f0ad8e434e0,0x80f0a1a773160,0x24c72b1ea23460,0x1d8b7a02301040,0x392f6ad41300a0,0x310e3a84408c00,0x35c95a9e0304a0,0x39a87ac0511820,0x204400deb3b980,0x2d8e3b50012420,0x2c06115e871da0],[24635,24631,24627,22,28699,14,6,2,1428,1328,544,1036,53,49,1180,940,17,1080,1700,33,9,45,1832,57,308,29],[0xa93a98b69903139e10100dc01189,0xa851ccd5b12e78c410100dc06821]),
(0x861c0f2c00787e00f0f1860cc0,[0x306d1194509000,0x306f11d4509000,0xaa2046711980,0x8ea30d8509000,0x3067119e0204a0,0x30240154719840,0x3081281e3308e0,0x38aa22de81a440,0x9ac58d4f0b800,0x30c3389e1200a0,0x24cb3b9e5411a0],[24635,24631,24627,34,26,2,18,10,13,152,5,57,45,1440,400,53,49,1196,41,37,1328,21,1720,1832],[0x1ee6b062398a45a9280800ae01f00]),
(0x99858323031820603c01e7bfc0,[0xc290290f63840,0x50f0398b1b440,0x21414bc4419580,0x9ac58d0e09800,0x290763c8248ca0,0xdac5882f03900,0x2965725e238cc0,0x86b6182942800,0x204d1bc0c5a420,0x352e2ade8310e0],[20515,24635,1336,1696,424,10,26,2,18,33,692,13,45,28703,1040,1432,49,5,37,1068,420,41],[0x12e6b16a7a0e6188a40800f200b0c]),
(0x7049626022c44f80270e3e1f8,[0x4496b16f015c0,0x8ae0ad8f4b400,0x52d115cc5bc00,0x39eb6244408c00,0x25846942a30860,0x25af62c022b820],[16443,20531,20519,24631,1332,1444,14,560,37,45,57,668,940,17,53,1080,6,2,33,41,29,9,788,25,28683,21],[]),
(0x5c49626022c44f80270f381f8,[0x40f7158d4ac40,0x38af0082b63520,0x31ee2a44408c00,0x82c595cd4bc00,0x58d02de971440,0x80f0a5a573160,0x25846942a30860],[20539,20531,20519,20503,1336,2,6,28683,14,57,17,532,37,21,45,1704,804,9,49,940,1440,1164,28707,1840,1332,1832,1816,652],[]),
(0x47049626020c44f80270e3e1f8,[0x31e04b8a408c40,0x98b0b52e2bc00,0x25cb63c0408c40,0x2d8d4bc0611420,0x25846942a30860,0x31e67254218080,0x92d2b96f0b000],[20539,20531,20519,24631,1332,2,6,28683,14,25,49,548,17,1164,37,45,788,9,24599,812,57,53,1432,1068,29,21,1720],[]),
(0x4e04cc23021841ec00f1e7bfc0,[0x39e04b02511060,0xd8b1352f0b800,0x31e87254220ca0,0x25ac5b84019820,0x25ae5b04f08c00,0x25ae5b1e010c20],[20539,20531,20519,24631,1332,26,948,49,18,10,6,2,21,420,1168,37,33,696,1444,13,57,1720,1832],[0x1897a1c7514833344102c0a405211,0x12f5358b720e6290620800b405230]),
(0x5804cc23021841ec00f1e7bfc0,[0xd2e1358f0ac00,0x9a91b16e0bc00,0x1ed4b96c10460,0x25846942a30860],[16443,20531,24631,1072,440,10,6,2,26,29,952,18,21,24615,13,696,33,676,45,1328,24623,41],[])]

set_option maxRecDepth 9999 in
private def da_15_6 : Ds := [
(0x5184cc23028041ec00f1e7bfc0,[0x25e05b02419440,0xd2d1396f0b000,0xd6c1392f0b400,0x396c6bc0711860,0x198258c8a0a000],[20539,20531,20527,1080,1328,2,6,10,428,26,18,29,57,49,21,940,41,1332,684,1424,13,688,53,1816],[]),
(0x54049c26023841f000f1e7bfc0,[0x31e04b82411860,0x25c763c83304a0,0xda90b16e13c00,0x25846942a30860],[16443,20531,20519,1720,1332,948,440,10,6,2,33,57,25,22,804,49,13,18,53],[]),
(0x5c049c26023841e000f1e7bfc0,[0x392a63c8228cc0,0x250730c4509000,0x3d614b4071a040,0xdee4b58102c40],[16423,20539,1720,1332,420,10,6,2,30,33,28707,37,49,25,22,13,18,28699,53,57,41],[]),
(0xa8048e23021c40ec0f80e39df8,[0x31ca4bc6228480,0x39e96ac4709800,0x2d8e1352f0a000,0x25846942a30860,0x25eb6384509000],[16443,20519,24631,1332,312,6,2,26,18,14,9,676,21,37,28703,53,1432,33,29,1720,24627,1164,45,940],[]),
(0x128048e23021c40ec0f80e39df8,[0x39eb6244509000,0x21cf4b58b10020,0x2462704c55b140,0x10e9331e572860,0x35c85bc0711820],[16443,20531,20519,24623,1328,312,6,2,26,37,18,14,45,21,28695,9,940,1432,1792,1164,952,1332],[]),
(0x126048e26021c40f80470fc1df8,[0x39eb6240509040,0x4ce12d8f03520,0x39884bc6128880,0x2d8d4880f0b8c0,0x98b4b5c603c20,0x2462704c55b140,0x292861ca623c60],[20539,20531,20519,24623,1328,2,6,28683,18,14,25,28695,9,37,1164,45,808,1440,1080,57,53,940,676,49,1436],[]),
(0x1301c028626004e07d84e3e1f8,[0x350f62c0171440,0x25846942a30860,0x82d42d8573c00],[16443,16439,20531,20527,1328,692,952,57,568,53,14,45,49,17,1064,33,820,21,9,28711,6,28683,29],[]),
(0x14184300c3d87fe000001e7bfc0,[0xd2a4082f035c0,0x25846942a30860,0x2a439a91bc40],[16423,34,20539,20535,1592,1328,928,37,26,53,1460,57,18,28695,41,29,13,10,21,28687,6,45],[]),
(0x561862982c000e071f26fcc00,[0x291386d23160,0x40f5b08d13860,0x15c74b54b33d00,0x346e13d6c09c00,0x11a30b16e13c00,0x80509d6d7b060,0x10290296c7b860,0x44e1b48c5bc00,0x300a09c8d78860],[20539,20535,20531,20527,1328,2,28679,49,57,41,552,13,45,37,1168,53,21,29,420,17,9,5,33,904,1464],[]),
(0x1581982832c00260373866331e,[0x4cf034ab23980,0x19a50ad8e23c00,0x30cd2b88f0a800,0x35ec5b88308800,0x19ec591c901420,0x1dc96a86f43040,0x25846942a30860],[20539,20535,20531,20527,1328,2,28679,10,49,57,41,428,25,45,13,37,17,808,53,29,21,5,948,668,540,33,1568,1176,1300,916,912],[]),
(0x1581832982c0026031f1efbc00,[0x46e2344f02d80,0x46d1316f71000,0xd8b13c8e0a800,0x46f1340e22d80,0x388a0806b13580,0x306d1388f0a800,0x80908dee5b080],[20539,20535,20531,20527,1328,2,28679,10,53,424,45,17,37,13,1160,21,49,29,548,1080,57,5,812,33,1720,1832],[]),
(0x1e018328c26020603301e7bfc0,[0x40f4386d12d80,0x44f0346c43960,0x31ee4346709800,0x5c802d8f13460,0x25846942a30860],[20539,20535,20531,20527,1328,2,28679,26,18,10,13,424,45,53,33,37,1048,29,57,696,5,944,49,1160],[]),
(0x1430460181f03830181f3effc00,[0x5cf0344448d40,0x943491af0b800,0x12f0914e10da0,0x39434b04809c00,0x292286f6b840,0x1d2b530af438c0],[20539,20535,1592,1332,38,30,1080,22,14,41,6,2,560,53,25,804,1700,9,1708,28683,57,1828,45,33],[]),
(0x2c14c28c26001f0fc01e3bdc0,[0x82e1ad8f6a000,0xcae6858801140,0x98b0350f70c20,0x9c36a02b03d80,0x44d4316373c00,0x2f70da813160],[16443,20535,20531,20527,1328,1064,6,2,28683,45,21,53,33,1204,696,57,24591,49,41,37,9,524,25],[]),
(0x3c14628626004f27c04e381f8,[0x8286ad8503dc0,0x21ec5944408c00,0x5cf015ab62040,0x96c6a02e2bc00,0x80f6a1c562c20,0xcae6858801140,0x20ae7ad8408c00],[20539,20535,20531,20527,1328,2,6,28683,14,49,57,17,1036,33,556,53,948,1560,9,45,1204,692,1336,21,1420],[]),
(0x12c14c28c26001f07c01e3bdc0,[0x40f70d686b040,0x9c30a1af5b000,0x9c100de86b160,0x411b9eb43580,0xdc11316f03500,0x2462704c55b140,0x16c121a30bdc0,0x21ab63c6e08800,0x80b635030bdc0,0x58b0386f43440],[20539,20535,20531,20527,1328,2,6,28683,49,1064,948,33,53,45,416,13,17,25,1164,21,29,9,684,57,780],[]),
(0x34014628623000f0760f039df8,[0x8086b16e3bc20,0x25846942a30860,0x80c5bdc809da0],[16443,20535,20531,20527,1328,936,824,22,45,53,14,556,29,57,49,25,1,33,1036,17,28711,28683,9,6,2,932,1684,1556,1420],[]),
(0xa8014c28c26001f0fc01e7bfc0,[0x21c35bc0511020,0x1ee62c430a1a0,0xcae6858801140,0x86f08168731a0],[16443,20535,20527,24627,696,18,1040,53,952,26,45,440,10,6,21,2,29,32811,13,33,49,41],[]),
(0x2581983600360198c130698f1e,[0x1650b14e23520,0x34ae3b1041bc40,0xccd2b8ef43040,0x35eb6388308800,0x48f0394d5b120,0xcec438ad13cc0,0x2d407b52809c80,0x204a1acad7b8e0,0x31e47352200c20,0x11ca6a56f0b000],[20539,20535,20531,24623,816,2,28679,10,49,25,564,41,37,45,29,656,57,1172,21,33,1076,53,13,5,1436,1440,1064,1464,1208],[]),
(0x981703c0029826ac0c2760f1e,[0xc4f714ec5b540,0x29e3438a9598e0,0x35e96388308800,0x2d8a69c6e28040,0x39ec534eb1a440,0x2dee29da81a840],[16443,20535,20531,24623,816,692,1208,53,10,37,28687,25,57,45,944,49,41,1052,13,2,28679,29,33,1312,1192],[]),
(0x2981703c0029806ac0c2760f1e,[0x11c86992f0b000,0x39e76b16010460,0x35eb638a010460,0x9ea69c6e5b0a0,0x48f0390c4b4c0,0x1daa189ec5b8a0,0x314d3b8af11860,0x2dee29da81a840,0x25846942a30860,0x182a01d2c7b900,0x2c481a4ae535e0],[20539,20535,20531,24623,816,2,28679,10,49,25,692,41,29,17,1044,21,57,37,928,33,45,5,53,1204,13,1316,808,28687,1464,552,1208,944,1816],[0x18f73528398a41006b0a80e007005]),
(0x1e00041c31d1c1f0c7f80001df8,[0x1ccb73c0409440,0x38e933c6228480,0x146f235cc3a4c0,0x250730c4509000,0x348a2ad2661de0],[20539,20511,26,24631,1080,18,14,28695,6,2,9,53,28683,29,41,1568,49,1708,21,1456,1432,1208,940,45,37,57,33,1704],[]),
(0x3301703c002380e98380ec1df8,[0x35c963c0410c20,0x2189718070bc40,0xdea62c8d2b8e0,0x39a863c0410c20,0x10ef1b54e2b160,0x250730c4509000,0x3d4d3a4865a0a0,0x118a1adee3b4a0],[20539,20535,20531,24623,816,2,6,28683,14,45,29,920,33,57,25,1052,53,9,21,17,49,692,41,28691,952,1444,1824,1172,808,1664],[0x18f73528398a410d610280e207009,0xcf7358b51d28290620800b207018]),
(0x8601703c002380eb8380fc1df8,[0x31c66bc0411420,0x1dcc5bc682a880,0x396d500a922060,0x25cd43c0a12c20],[16443,20535,24627,1336,808,696,18,14,33,6,2,45,28683,9,21,29,1460,53,1192,25,1080,41,312],[]),
(0xe002ce0ce0039f0c0c00e39df8,[0x146b73cc8224e0,0x250a73c0309440,0x2dcf190a8324e0,0x25ea7204509000,0x250730c4509000],[16443,20519,34,24623,1720,312,6,2,26,37,29,948,9,18,14,53,21,28695,1560,952,1456],[]),
(0x3879c3dfc3f800000001e7bfc0,[0x292343c0711820,0x4641014c4ad00,0x194d4b90723ca0,0x14e03114e4b500],[20523,38,34,28703,26,22,18,54,46,10,6,2,28687,13,1588,41,1836,49,29,57],[0x1ec5a928398a41b8410340e400711]),
(0xa803c028000781ef0f01e7bfc0,[0x35e06384609460,0x18ea6ad8f2b880,0xcae6858801140],[16443,16435,1464,432,10,6,2,20535,57,45,1068,952,29,26,13,22,18,28715],[]),
(0x1819bc03c000781ef0f01e7b300,[0x34832b1e609c00,0x20ae224c050560,0x188e2bd4d5b0e0,0x1c8e299ec5b540,0xc0e089ed43120,0x15aa63cc1200e0,0x282e02c4441520,0x3d896b82719840,0x34070bd8228c80,0x34a323d8709800,0xc2e03d0d4b040,0x1cf1852d13100,0x46413d896a000,0x3d8b6b8a238cc0],[24631,50,24599,18,42,28719,34,26,10,2,144,5,1192,21,640,53,944,680,160,24583,952],[0x1ee6b16a4a0e6290620800fe03033]),
(0xb8604cf026065813035860f1e,[0x356619cae4bd00,0x2de57312118040,0x150c4bd6613460,0x21c6114eb68d20,0x1028014ec32de0,0x2daf4b10e188a0,0x38cc3bc090b540,0x5ee2296701980,0x24ae435661bc40,0x282d238c07b0e0],[20539,20527,24631,1332,1196,2,10,172,45,37,57,28687,29,5,25,21,952,17,656,53,544,33,1068,1052,13,1408,664,49,1556,1836,804],[0x18d4bdc1208071a14532c0fa04a05]),
(0xf06260d823060e98180e39df8,[0x40f721895b440,0x396d63c0311020,0x390c6ac4909400,0x25ee4344601420,0x390b6b12f08800,0x1ccc2ad4823c60,0x430a58d72160],[20539,20527,24631,1332,1196,2,6,22,14,28683,45,25,17,568,57,1068,9,49,1172,1804,37,804,1436,1832,24627,1720,1336],[0x18f435c9290c311d610280ea05809])]

set_option maxRecDepth 9999 in
private def da_15_7 : Ds := [
(0x4c1e10ccc2187184340e06331e,[0x1c8342da148040,0x4ac22d4f32000,0x31063bd6308800,0x282d03906230a0,0x282d039ec218a0,0x352f438e519040,0x180e0bc8c52ca0,0x118d315e070540,0x218d5bc4038460,0x1d895a1e110060,0x4ab2310a33c00],[20515,24635,1592,672,18,10,432,2,21,5,29,49,45,1332,1040,1432,33,1196,1024,1692],[]),
(0x4b060e0f024060e38180e39df8,[0x2da97204709800,0x2dc963c0309040,0x5ab4b10f03840,0x352e43c0711820,0x10ae330ef52c60,0x396d63c2400c40,0x3cc23ada541120,0x16d1390f4b020,0x3d2c4384d01c20],[20539,20527,952,812,57,45,14,6,2,29,25,17,37,9,33,49,53,932,21,1420,556,1052,41,1044,568,1688],[]),
(0x4b8604cf024065813035860f1e,[0x25881b56f138a0,0x25ab43c47198a0,0x14661112c5bd00,0x1d6a33c0922020,0x344619cae43d20,0x1d6a798880a400,0x14e342da411920,0x146613d2b431a0,0x3cce23425520e0],[20527,20507,24635,664,532,2,10,440,25,21,1208,17,45,37,152,57,29,1704,33,53,1052,13,172,932,24627,1176,688,1040,820],[]),
(0x4e0601cf03001f038380e39df8,[0x2dc763c6128880,0x396d63c6028880,0x12c52dc809840,0x10ec3396f2b460,0x390c4a84f0b400,0x31e072d4510c20],[20539,20527,1720,1332,300,6,2,26,18,14,692,33,45,9,53,29,28703,21,49,57,37],[]),
(0x5e0601cf0200670070771c1df8,[0x396d63c6128880,0x1d6a33c0912020,0x2cec30c490a000,0x356f4248729860,0x5ee5a80761840,0x8cc3b96a03c20],[16431,24635,1720,1332,684,18,14,34,26,6,2,29,28683,21,9,49,28711,37,57],[]),
(0xd01e40c3c21859930cc061b31e,[0x19ab73c4439460,0x9e61a5cb3b1a0,0x2cac2250709800,0x34ea339e328880,0x202e03c8c2ad40,0x34ca3bdc928c80,0xccc389ee4b560,0x156a7902741800,0x28ac23c0e43420,0x38ea321a3208a0,0x24a222da0304e0,0x34ea33dc328880,0xea305ab224a0,0x3c8c2a54d09c00],[24635,24631,24623,1332,26,940,18,10,2,664,21,164,912,29,1152,1824,57,1576,37,640,53,1432,1204,13,1328],[0x1ee6b16a4a0e62906208010004170]),
(0xc86640c3c21859933c0061b31e,[0x38a923cca684e0,0x34ca3bdc228c80,0x38a923da1300e0,0x156a2390709800,0x19ab3bd2511060,0x24cc3bc4d1b960,0x10a873d4701820,0xc4d5bcc83b120,0x4047a1cb2b140,0x282d03dc82b080,0x96d78cc84b0e0,0x10e7848c52ca0,0x14807b90d51820,0x3c832ada8384c0,0x1cc27b5654b860,0x2daf330e34a040],[24635,24631,24623,1332,26,940,18,10,2,664,21,1032,672,1040,33,1208,1408,45,29,912,1432,1576,49,13,1572,57,53,1328],[]),
(0x16038f03ce060180070771c1df8,[0x154e5912f43460,0x196c51c490a000,0x1d4c798490a000,0x150f4b5ca22c60,0x3cc53adc248500,0x12d4046651d60,0x112d4146f5b940],[20527,42,24631,24615,34,928,26,18,14,6,2,37,9,296,29,692,45,1192,1176,53,21,1408,57],[]),
(0x2a043330c186418c3836180cde,[0x394c5b4e509000,0x204d1a9262bc80,0x346b4a9cf220a0,0x29c85bc8169ca0,0x29c85bc80285a0,0x146b135c87a480],[16443,24631,24627,18,2,21,696,10,13,440,1312,29,49,45,776,25,41,33,37,1592],[]),
(0x2a840cf03181c06f0a01e7b300,[0xc2b035e872440,0x5a01b04f4b900,0x441b1e943820,0x21cc13c034b420,0x246c1390d0ac00],[20539,20515,1464,1568,428,10,2,24583,33,45,57,49,1288,21,13,41,24631,640,5,29,512,53,17,1204,424,1040],[]),
(0x2a843c3c0019846cc8c061b31e,[0xad2390c49c20,0x1cce5316413c60,0x192341de551160,0x2d8a3b4cf1b840,0x20e1325eb2a880,0x39e76b16110060,0x250e234af0a800,0x39e9634a308800,0x388d2bc0c49c20,0x96c538c93b460],[20539,24631,24627,24623,1196,10,2,1316,696,37,21,45,1048,788,25,33,952,57,1296,41,17,49,540,53,29,13,552,1440,800,664,28679,916,1192,912],[0x1ee6b16a4a0e62906208010204aa0]),
(0xaa84cc003c79946c3831863300,[0x282b021a411860,0x348e30cef0a800,0x382b025a51bc40,0x346713c0b0a9c0,0x1c2c03c8e334a0,0x2c4c1bd2d53900,0x342b029cf11860,0xc8b7890150120,0x21e64a8ab20d80,0x10c97954141d80,0x1e6734a208ce0,0x3447199cb0a800,0x342b029c711860,0x202c024c328880,0xdca7b52110160],[24635,24631,24619,696,10,2,1172,820,136,21,512,144,5,17,416,1048,33,672,1032,37,1828,25,1704,1296,24583,1304,384,13,49,1580,1168,57,53,1456],[]),
(0x86640cfc000781ef0f0061b300,[0x394f585a449500,0x20ee32543589a0,0x286e12d0669d20,0xcad609e1380c0,0x350649de258d40,0xd064b1a178040,0x524431c200de0,0x3027019e220ca0],[24635,24631,24623,42,34,26,18,10,2,408,904,144,13,1192,37,5,640,45,57,21,1440,24607,49,29,53],[0x1ee6b0e6188a45a8204a00ae01f00,0x18f7356a4a0e6290620800ae07000]),
(0x10cc3801660c380e7860c039df8,[0x90c3b9af0a400,0x186e2314d2bd60,0xdeb6a8a821cc0,0x242b1298879dc0,0x52d101ec438e0,0x350c3944408c00,0x3dc463562284c0,0x288e1a4c859de0,0x31c07b52611420],[20535,24635,1336,1588,1064,30,22,2,6,14,816,41,33,1316,37,28683,1308,45,17,1196,28719,1684],[]),
(0x562861660c3c0e60608038dd8,[0x218f01dc20a5a0,0x20a95088f3b460,0x218309de04b440,0x24230104f438e0,0x20e11b8444a800,0x8030952c3b5e0,0x80509d896a1e0],[20539,20535,20519,1332,1572,2,28679,53,41,1064,37,29,57,17,544,21,33,912,49,5,13,276,24599,9,1196,392,1720,25,1824,1308],[]),
(0x8cc1e1e01f300301860c039df8,[0x256f0a8ee10100,0x244c09500538e0,0x54712d2e03d00,0x29e87244509800],[20523,38,20515,30,24635,1564,22,14,6,2,33,28683,41,25,17,804,1464,49,1060,1308,540,57,9,1036],[]),
(0x2161e03461300800707f038dd8,[0x354c5942400c40,0x21a91b8af22cc0,0x354c5b84f09000,0x56f0314d138e0,0x354c5bc4408c00,0x1c8c4052b729e0,0x2c2302047539e0,0x1ea62c2e3b440,0xdc5428cf4ac80],[20539,20535,20527,20523,1192,2,28679,57,53,680,45,17,41,37,932,21,564,29,33,13,5,25,49,9,556,1080,1200],[]),
(0x10161e03461300c00707f038dd8,[0x2c28010ed53dc0,0x354c5942410c00,0x2565519e443860,0x54d3b16e03c40,0x29a75bc0410c20,0x38280256f3b140,0x2d8a089cd03ce0,0x88c184ab6a9e0,0x39e43ad2040540,0x82500d8b7a9a0],[20539,20527,20523,24631,1192,2,28679,57,45,932,33,53,564,13,41,1068,25,648,17,29,28695,1840,1424,824,9,268,21,1460,1816],[0x1cc6bc071890a2a48b3040fa04c11]),
(0x140c1e03461300c00707f039df8,[0x39e03a9880a440,0x96e0b14f3b400,0x28eb70c480a400,0x2067239e551920,0x2de76a84408c00,0x206e21caf4ad40],[20539,20523,24631,1080,928,2,6,22,14,28683,37,41,57,1180,33,29,17,552,1292,9,24627,1316,1812,824,1832],[]),
(0xb81f02f02098582c0c2618f1e,[0x310e2354f09400,0x2964384ce4bd00,0x280609c8c4b900,0x292c43c0721820,0x29a86248f0b800,0x18e459523409e0,0x240609c8e43d40,0x35eb638a010460,0x292c4388f09c00,0x1468110ed7b0c0,0x2d87699cf11460],[20539,24631,24627,24623,1328,10,2,936,1208,672,41,25,564,656,17,21,1044,33,536,57,5,1708,1444,1820,49,1556],[]),
(0x2f01d82d820383098180e39df8,[0x1ccd2b16a1bc80,0x2ccd2b8ef22460,0x1c881a96c33ca0,0x25aa7204b03c20,0x39a963c0410c20,0x29a96204f09c00,0x4509d2d43140,0x11a61bcae5b0e0,0x430ad89721a0,0x2c881bcae3b4c0,0x1cad33c685a880,0xc8e3ad86795a0,0x14c93ad43411e0,0x292c43c2511800,0x254e42c4609400,0x19042bc6a5a4e0],[24635,24631,24627,22,28699,14,6,2,308,45,29,1464,944,1196,33,1308,1576,1828,1440,17,25,1460,24611,53,9,1172,928,1804,948,288,1300,1548,1664,1024],[0xea3218d73d241aca20800b200668,0xee7b5885192b290620800b205038]),
(0x11e0401f0e1e078038380e39df8,[0x2dcd53c62204a0,0x396c53c0511020,0x148f1b5c751960,0x34eb33c692a080,0xca0235c751960,0xdea2b5c659c80,0x2d8f7284408c00,0x3c070b58b4a900,0x29cd5a0a018880,0x35c659d4523c60,0xdee69147598a0,0x2daf5388028460],[24635,24631,1592,1460,42,34,2,6,26,14,18,944,45,296,1696,53,57,21,664,9,29,37,1152,1704,1560],[0x1ee6b14941cc51040b20c10402c03,0x1cf5a928080e6189a52300e804c09]),
(0xa0c178278203c0187183039df8,[0x1909391cf5a8a0,0x90c3b54f0b800,0x29c23bc0541820,0xdca590ed324a0,0x390d3bc0611420],[20539,20523,1720,1460,808,22,30,14,6,2,25,308,57,1436,24611,45,33,28691,37,9,1068],[]),
(0xa8613c23c281c01c3301860cde,[0x110e52c0230ce0,0x144e19d2a23d60,0xc8d2b16a13d20,0x24ac2354b13860,0x15a7491e370960,0x354943c4018580,0x29c83bcc509000,0xcc3b54e0bd00],[20523,24635,1720,1460,680,18,26,2,10,13,180,29,21,53,33,1708,1432,45,49,37,5],[]),
(0xa1c1f02f020380038380e39df8,[0x390d4bc0b11c20,0x18e05a9c341120,0x354e63c2511000,0x19aa59c6f238a0,0x19e552c893a060],[16427,24635,1720,1460,296,6,2,34,26,18,14,37,684,21,9,908,53,45,49,57],[]),
(0x7e05f0201c1c07038070e39df8,[0x19e93b16551100,0x292c5bcc1408e0,0x29ec5a4e1408c0,0x30ee33c6a2a480,0x148c1bccd438e0,0x18e04316551120,0x18e5431ea22460,0x30ee33c6a2a080,0x200a3316438d20],[24627,24623,1840,1068,30,26,2,6,38,18,14,312,33,1572,41,21,28695,1432,57,49,1460,53,45],[]),
(0x198013c23c281c18c33c1860cde,[0x2cad2392719840,0x1ccf7296128080,0x38a123d4332ce0,0x28ec33d0e09400,0x2cad23c4719920,0x38a022d4238cc0,0x9ee48cac23560,0x148f72d43388c0,0x18e873d4509000,0x15c923c4a59c60,0x38cb53ce028480],[20539,24623,24619,1708,26,2,18,10,29,21,13,440,1432,1328,1060,57,680,1792,45,41,33,1312],[]),
(0x190193c23c281c19c03c1860cde,[0x148f72d43388c0,0x28ec33c0e41420,0x9eb1a5cd2b080,0x38882bd4b30ce0,0x292879d8509000,0x148f5b92719840,0x1ccb53dc028480,0x18eb525c028480,0x392619c4b2bc80,0x2cad23c4719920,0x38a823ce330940,0x10aa5bdc938cc0,0xd2e788ad23160,0x388f52ce3288c0],[24635,24623,24619,1708,26,18,680,10,2,164,1152,37,1168,21,1432,1824,940,45,29,1076,896,440,13,57,1328,41,1296],[]),
(0x1c00061d81c3c3319860c039df8,[0x80f72c2851d20,0xd89239a7320a0,0x21cb3bc0410c20,0x15a7339891a880,0x394748c4609400,0x1c87ac490a8e0],[16443,24623,824,22,1068,30,38,1336,14,6,2,1580,41,25,540,33,9,49,1460,53],[])]

set_option maxRecDepth 9999 in
private def da_15_8 : Ds := [
(0x18018c3303198660c0c01e7bfc0,[0xd685244f0b800,0x298e6ac81300e0,0x1cf1046952160,0x21ae624c028480,0x31cd23cc93a0a0,0x3d445b0c0385a0,0x25a3621e409400],[20539,24631,1208,34,1460,42,26,2,18,10,37,672,45,176,57,1536,5,29,13,1832,1464,49,692,944],[]),
(0x140c061f81c303319860c039df8,[0x2dcf0044849d40,0x9093a96f0b800,0x2dca3bd2808800,0x29eb7244609400,0x2462704c55b140,0x5093a84b73c00],[20539,20527,1592,1324,38,30,1072,22,14,6,2,45,28683,41,25,57,17,9,28699,28691,33,1812,1820],[]),
(0x10198c3303d98660c0c01e7b300,[0x1cf1046952160,0x116c514e0684c0,0xd685244f0b800,0x242e03d0519040,0x10d4bca308880,0x451bd0b0a920],[20487,2,24635,1664,1208,34,42,26,18,10,5,1460,21,45,37,936,168,53,672,13,1408,57],[]),
(0xc0c3e01e003000e0778f039df8,[0x2dc23bc090a900,0x90c3b56f0b800,0x2dcc41c4a0a400,0x90d3b1cb0bc00,0x390d3bc0a12420],[20539,20527,1720,1324,38,30,28707,22,14,6,2,41,57,308,25,9,45,564,33,1444,24627,1336],[]),
(0xb003e02600380e00f0f1e7bfc0,[0xd4e1356f0b000,0xdaa0ad8e13c00,0x1ee5356113060,0x25846942a30860,0x3d617280819c40],[16443,20531,1464,816,22,18,24631,45,1196,57,440,10,6,2,25,33,30,13,1064,24619,824],[]),
(0x10781c005cd5e178438c066001e,[0x21aa019c509160,0x4ab229a803cc0,0x48a2ad0f034c0,0x348c2bce110060,0x352613c8c28ce0,0x1dec2b52411860,0x242c40d44715e0,0x352613ce3230a0,0x15c77906012120],[20535,20503,18,24635,21,10,2,5,37,57,144,33,25,180,1192,53,672,29,1800,1588,440,184],[]),
(0x983b31f0e180600c0c071c1df8,[0x216c5244408c00,0x569531e711800,0x1c2e119e05b140,0x1ea604c9120e0,0x4b08ce9520c0],[20527,42,24615,34,45,37,26,18,14,29,6,2,296,9,1408,21,680,288,57,1420],[0x1ee6b1073156a20d2208010604c48,0x10f7358b399492906208010804cc0]),
(0x18c0318119d83930f8780e001f8,[0x19aa7144408c00,0x4a9321c253c00,0x18a173d4301040,0x15e07184309140,0x282b03ca2321c0,0x8c82a54f0b800,0x19c72bc6120960,0x82d501e541920],[20539,20507,22,24631,25,14,6,2,9,276,1804,57,768,17,568,45,41,1572,37,1312],[0x10f3b9ac5a9262906208010604c60]),
(0xce0271d81c1c3f1f8000001df8,[0x21cb31c4408c00,0x96f004ca424e0,0x19e341cab20980,0x297adc851c40,0x82f02dc751920],[20515,30,26,24635,33,38,57,18,14,6,2,280,9,45,49,41,312,1700],[0x18b7b9aa4a0e629062080108019c0]),
(0x17826c1ec3060860343066331e,[0x18ac2356f0a400,0x2cac238cf0a000,0x34ee4b14f11860,0x292e3b50511060,0x38ed4314f12c60,0x1c832bd4642d20,0x28451bced4b900,0x18070a56c234a0,0x2c2703c8e330a0,0x2d46404ee2bc80,0x116929900385e0,0x194b480ed23ca0,0x9e01a9896a1c0],[24635,24631,24623,1332,18,10,2,24599,21,1080,804,680,37,1296,1204,1440,29,1688,41,1836,796,25,33,1436,432,1664,1832,13,5],[0x862b14b7b9a9188203a00fc00331,0x10a49ccd7b965080626100fc004b1,0x12f5b147335c829062080100008f0]),
(0x33c67818630c30180070e39df8,[0x258d5a84609400,0x148c1bce9428c0,0x20ae31de361160,0x10cd28de849d40,0xcd2846b4b140,0x354e4bc0410c20,0x258d7a84609400,0x292f2b4c120060,0x3cae31d6341180],[24627,46,24619,38,30,22,14,6,2,49,41,1556,33,804,812,17,1280,25,1300,1720,1844,304],[]),
(0xe3871c71c1f87e3f3871c0000,[0x11e928da1609c0,0x19ec41d6150920,0x5ec100a821c60,0x29e05a4ed33900,0x2543581c861da0,0xca62244d0b000,0x35e0730ab22860,0x18ec40d6048540,0x286862cee4b4c0,0x4c098a821c60,0x35e67316551120,0x31a67016551120,0x2543599c861da0,0x25405b10e334e0,0x4c0a4a721860,0xca62304e0b400,0x206b01d42484c0,0x286f4ad87699c0,0xde62904e03420,0x5e910105390c0,0x25e35a9c869d80],[28731,54,50,42,38,28719,30,26,18,14,6,2,280,57,9,640,21,45,33,1060,1456,688,268,1432,1804,1828,1024],[0x6f73441018a462d4941c0c00003f,0x1a520c410316f525c83980be0004f,0x1a8398410316e7a92520c0b80005f,0x1a20810733d4962dc520c0b8000cf,0x62081ee6b16a3148941c0c0001c7,0x1e520d6a708204a1a733010a00209,0x1c520d6a788206a50c39810a0021b,0x1e520d2869ccc5a9c208010a00248,0x1a2080c57a0ec525c41ac10400249,0x1a20818b7a0e62906a4b80be003c1,0x1a20818b7148341ccf5240b8003c3,0x1c520da9430e65a9e208010a006c8,0x1a8399ea494831040c5b80b8007c1,0x6f7358b52507104062900c000fc0,0x1ac5bc410148341cca4b80be01039,0x1ac5b841020e62906f5240b80103b,0x1eb538a41a50d1040733010a01041,0x1e9434a41ad4e3998208010a01048,0x1a62bc410292e41d841ac10401049,0x1cb53ca41b5281040c39810a010c3,0x1e9434e6608202906b53810a01201,0x1a83b0c57882020d6a4b810401209,0x1a62bd076106b1040a4b810401241,0x1a41ad07618af525c208010401248,0x1e9438e66948c1896102810c01249,0x1ac5bd073292e1040520c0be01e40,0x1ac5b8a41bd49104083980b801ec0,0x1af52507308202906c5b80b803039,0x1cd4a0a41ad4f61cc208010a03058,0x1cd4a187308202906b53c10a03601,0x1af524a41b16e41cc20800b803e40,0x6c5a9ee688204a0e62900c007038,0x1a83998b78820525c520c0be07208,0x1a520d8b708207a9283980b807218,0x1a520dea4a0e662dc20800b807608,0x6c5a928398a47b9a20800c007e00]),
(0x1c0001e061fc003e1f78f039c00,[0x490b9a339100,0x2dcf1900611420,0x35c23bc0a42420,0x9ed70023410e0,0x867235cb0bc00,0x9cd0bce400d00],[16443,24631,824,22,308,6,2,38,30,14,1336,17,24623,41,25,9,33,1700],[]),
(0x1e00003cc307878033331e7b300,[0x10a8639a1380c0,0x4ab20d8f53800,0x308b2bc070b540,0x140d09d4e23d80,0x280d0bc832ad80,0xd607b9490a040,0x156651180685e0],[20539,24631,184,2,1204,34,26,10,18,5,640,21,1708,41,1456,13,37,49,1704,45],[0x1cf6b16a4a0e62906208010c04033]),
(0xe002c1cc1c60670c0c071c1df8,[0x2dcf4240309440,0x396243c0549020,0x2dc143c0449440,0x28e26adc40a400],[16443,20527,1720,300,6,2,24615,34,1332,9,18,14,696,29,37,26,28703,21],[]),
(0xf00087c07c3c30f8078f039c00,[0xde54b942204c0,0x88b1a12f0b800,0x392720c4609400,0x9093916f0b800,0x25ca23c62304a0,0x4881adc903c40],[20539,20519,1720,292,6,2,30,22,14,820,37,28707,25,9,1448,53,17,24595,45,824,33,49],[]),
(0xf8014cc0cc07818f0c01e7b300,[0x14c83856e53c80,0x288c2bcc15a0e0,0x16e504c9220a0,0xc0c0b50e13d20,0x206b12920605e0,0x282702c897a0a0,0x11cb2a9e1380c0],[20523,20515,24635,1576,1440,2,184,26,18,10,41,49,1196,29,696,21,45,13,53,33,952,37,1072,1068,5],[]),
(0xe0c119c19d03c01e01f3ec6000,[0x282712c03290c0,0x15eb728c138900,0x4057a9c3110c0,0x8662394f0a400,0xdeb4a9a220580,0x94e780a408cc0,0x3d491388509800],[16427,24635,1720,296,6,2,30,1076,22,14,17,45,9,33,1064,49,53,25,37],[]),
(0x3f81fcfc1f87e00f0f1e00000,[0xc2b03d4561840,0x18a323c0912020,0x6c1342551160,0x316353c0e13420,0x447180cb228a0,0xc0c0bc4651560],[24603,22,18,24591,10,6,2,54,46,42,34,30,28723,13,25,1832,49,37,57],[]),
(0x1e00031cce01f87ec7c771c0000,[0x15cf190490a000,0x38480808729860,0x148e1bc0912020,0x4a0b98538cc0,0x11ee28c4d0a400,0x38050bc6611c80],[20539,24599,18,14,24587,6,2,26,42,34,28711,21,9,29,952,37,49,1588],[]),
(0x1660401cce01f87ec7c771c0000,[0xde8239a2484a0,0x146f2384802420,0x5ae00867218a0,0x148e1a04d0a400,0x284b0358438cc0,0x30ee33c0b12820,0x9a1780a621c60,0xcad7288148100,0x15e470c490a000,0x25ae7a0aa22c60,0xcaa239a040520,0x106f2b9a140920],[24635,24631,1592,692,18,14,2,6,42,34,26,24587,21,9,896,49,37,1676,1688,29],[]),
(0x4c7c7c183f383018000007bfc0,[0x1d434a04509000,0xd0d3a5600bc40,0x40f1890d3a960,0x82f00da851d20],[20523,38,20515,30,41,33,22,18,10,6,2,25,13,1296,1280,796,1024,420,804,412],[]),
(0xf81cc0dce5e0868c0c066001e,[0x38ac2354110060,0x282748d0e2bc80,0x1c481994f234a0,0x40533d2b43480,0x202a01d262bc80,0x10e33d6409520,0x208b2bd2732820,0x11c77944050460,0x1e55852e434c0,0x4ce025a579160,0x20ab23cca09c00],[20503,18,24635,21,10,2,5,57,53,29,33,41,180,184,1316,648,920,13,45,25,928,144],[]),
(0x2f01d80d9e7c00e98180e001f8,[0x15a87184408c00,0x8cb2b90f48400,0x8ae32c2f02120,0x52f021c659440,0x445025eb438c0,0x82f025a571960,0x34cc2b8e120060],[20507,22,24635,25,14,6,2,9,276,17,532,53,568,29,37,41,1068,57,1440],[0xcf2b58e5a9283906208010600760]),
(0x9878fc33019866000001e7bfc0,[0x21635244709800,0x92d42d8f08c00,0x82f00da95a140,0xc4f0058d4ad00],[20519,34,24627,24623,42,37,45,18,26,10,6,2,416,928,13,29,688,1588],[]),
(0xc0ae10c6030011f700fe063e80,[0x30e41984e58400,0x18640940e63d60,0x86c3902f03560,0xdeb49c0d13820,0x2de3030e409840,0x1d8d0384f48460,0x9870342f19120,0x4ec1984f5b800,0x316903c6411820,0x2d261902d00980,0x6613c275a580,0x244e185a03b1e0],[20531,20527,24635,49,45,17,9,53,29,57,25,5,33,37,308,1,440,772,1556,520,1328,1192,272,1200,1576,13,436,1572],[0x1ee6b16a4a0e62906208010e01826,0xc42a4ea6216f6b84100c10e01829,0x1ee6b16a4a0e6290620801100182a,0x1ed7316a4a0e4298611001100182c]),
(0xc0e610c6030011f700fe063cc0,[0x302d0112b11860,0x2d2403c4119d80,0x9cb48cef0b400,0x2c6f118ec09000,0x6e61de20ad20,0x8c958c2f61000,0x5ac3804f1b920,0xc244ade011d80,0xd2b11d8f0b400,0x4876016f19840,0xcc76082b01120],[20531,20527,24635,1720,10,2,49,45,25,5,57,33,53,17,13,41,29,688,1316,940,37,184,1792,1328,1200],[0x1af7316a4a0e43146110011001825]),
(0x16061c06030011f300f607bfc0,[0x86f0058d72560,0xcae6858801140,0x1ee3b1a20a460],[16443,16435,16431,24631,1332,940,1052,45,432,49,10,57,6,13,18,2,41,33,21,32791,25,1720,1080],[]),
(0x40aa20e4c3000e78c43e06321c,[0x192b2b08e0b400,0x1584701af30520,0x1e95b087088c0,0x11e95b4022a0c0,0x244e7994468180,0x388c2a8c86bd20,0x1dab53c4c1b900,0x15e0710c80b520,0x380d0a8cf49d80,0x380d0bccc49ca0,0x9cb53c6d430e0,0x216a7b4e519040],[20539,20535,20531,24623,57,49,53,21,33,37,45,29,5,17,9,41,1,824,812,672,564,1192,1536,13,696,272,300],[0x18d73d6a494871850610011007048])]

set_option maxRecDepth 9999 in
private def da_15_9 : Ds := [
(0x422a1c2703001a72c135840f1c,[0x1d864ac8e0b400,0x1d867012d0bc80,0x35e2731011a540,0x30ce0348f48820,0x142a209cb79980,0x380a0bda749180,0x218b53c4e2b460,0x3849431e369540,0x2d8879864104a0,0x82800ccc5b5e0,0x25e46b0ee0a800,0x1c2b4a00e335e0],[20539,20535,20531,24623,57,53,5,49,21,9,25,33,17,1,45,41,37,29,172,13,952,948,560,280,1052,656,1192,256,1824,1544,1692,1796],[0x125218ea634437050f58010e0700a,0x10f7358b524e6290620800e007202]),
(0x44a21c2703001a72c135060e1e,[0x11c76182502d20,0x19e95b8e809400,0x31a473c030a920,0x39e56b10018540,0x30cd2392f09400,0x34a9139e860d40,0x218b695ea1b840,0x34a91b10253dc0,0x39697b4c30a000,0x250c78547699c0,0x15ab53d0c13860],[20539,20535,20531,24623,2,57,5,33,53,9,49,21,29,25,41,45,17,172,37,1316,13,176,180,688,1552,1664,1420,1792,824],[0x18e6bd6a494413010419c10e07009]),
(0x4c425827030018f380760c1df8,[0x44c3b8066ad20,0x827734cf03120,0x44e399ab4bc00,0x242f6998071c40,0x35c163d2402840,0x9cd09d8603d20,0x1d866ac4f08c00,0x92b03cee33020],[20539,20535,20531,24623,57,53,6,2,41,9,13,21,564,568,29,664,688,412,304,1676,1692],[]),
(0xc28620c4330009fb0439903fc0,[0x2c6c11cce0a000,0xc0d0a12b13dc0,0x46c11cce5bc00,0x186c1256f03420,0x5ab4804f33860,0x56903c4733060,0x2d2733c0360820,0x1de862d4128080],[20539,20527,57,45,10,2,13,5,33,53,156,37,25,41,49,416,1068],[]),
(0xc2a623040f0009fb04c8703ec0,[0x384d1a12b09c00,0x2c0c0906f120c0,0xc0c0a56f33840,0xdeb48181138c0,0x15eb5218d238e0,0x344e3212b01020,0x58d181eb30920,0x384d1a12f09c00,0x182c0106f13560,0x15ee21dac42d40,0x180c0906813560,0x1eb4844d33860,0x196913c0c19020,0x21e4734e028540],[20527,24635,2,49,17,5,45,25,172,53,1316,29,33,1024,57,160,9,41,1408,13,440,1680,1576,1820,908],[0x624bd6a611c12b5063800fa00855,0x6913d6a611a82b8263800fa0088d,0x1ee6b16a4a0e62906208011201868]),
(0xc26620c4c3000e78c43e00331e,[0x4ac21cce5bc00,0x140d099cf22d20,0x5ab480ae33c80,0x1569238cd0a000,0x2de73218519040,0x11e0339690b4a0,0x382d021272bc80,0x388a2a500685e0,0x8ac20c0d5a0c0],[20527,20507,24635,952,1688,2,156,18,10,21,436,5,33,45,684,37,28715,57,29,25,49,776,53],[]),
(0x14161602663000f107600e38dd8,[0x34ec215c332d20,0x316a6bc0611420,0x21aa5bc0410c20,0x316a6b84f09800,0x118b49dae2bcc0,0x9ea5b10d09400,0x1d2b320af23860,0x152222de619da0,0x15691b4ef30880,0x3ca11a1a459c40],[20535,20527,24635,2,45,21,29,9,33,53,13,37,57,564,49,5,25,688,568,812,416,276,936,1436,824,1316,1308,268],[0x1ee6b16a4a0e62906208011402851]),
(0x1844218241f0018f38c060c1df8,[0x448335c901d60,0x5cf01d0612560,0x44b4a0cf035c0,0x21ea5b86228480,0x256d3080e0bce0,0x4ee1256d03cc0,0x12812da60b8e0],[20539,20535,20527,57,53,33,45,6,2,9,13,21,556,49,41,1336,25,1316,1560,37],[]),
(0x28a21c24730019123c0461b0de,[0x1d2b3348e1b040,0x390c5b4af08c00,0x316a73c0609ca0,0x9c41a56f3b4c0,0x2d8873ca609c00,0x38895b06533ce0,0x29c863c090b4a0,0xc8e134cf4a0e0,0x296c43ca408800,0x39ec5b4a708c00],[20539,20535,20527,53,57,45,2,37,13,17,21,25,41,49,33,9,5,944,436,940,29,1844,816],[]),
(0x30a21c24730019123c0461b0de,[0x1d095b4801b840,0x396c434af08c00,0x39e862c2629c00,0x1d061a56d13c80,0x2da543dc208c00,0xd8b789c9334e0,0x40f7296c434a0,0x15ab621cf0a800,0x34c83a86c13d20],[20539,20535,20527,20515,24627,2,28679,57,53,33,13,300,17,944,45,29,49,9,41,25,37,5,21,172,1408,1076,788,552,1804],[]),
(0x442a1c244f001a72cc05060f1c,[0x11a6038e80bd20,0x140a5b84619100,0x19095b8050bc80,0x38491a9e5621a0,0x39ed2a46661140,0x1d095b48f08800,0x34a9139e352180,0x21ea5b84129060,0x4095b8e833480,0x35ee1246051d80],[20539,20535,20515,24627,944,284,33,568,57,53,656,5,45,180,29,9,21,25,49,37,824,17,1,52,41,13,28687,428,664,1316,1824,1808,1664,1816],[0x1ee6b16a4a0e6290620801160610a,0x1ae7b16a4a0a60102238c11406502,0x1ee6b16a4a0e62906208011806508]),
(0x44a21c244f001a72cc05060e1e,[0x25e471c0d33020,0x18848547719a0,0x39ec42460505a0,0x1d095b48f08800,0x242f0308e3b4c0,0x4cb4a0ee03c80,0x3cc84b48e0b000,0x11c70ad2f020c0,0x11e95a0c209400,0x11a67ad220a0e0],[20539,20535,20515,24627,944,2,160,33,5,57,696,21,49,9,788,53,29,17,308,25,520,45,37,41,13,28715,656,1316,428,1564,1560,272],[]),
(0x46221c244f001a72cc05040f1e,[0x11a60ad2803ce0,0x11e95b8c502020,0x19075bc0520820,0x38491bda552180,0x21e56ad4110060,0x25e4699cc09c00,0x250671c2d02880,0x9887ad47198a0],[20539,20535,20515,24627,944,2,160,33,5,53,284,9,57,568,21,49,25,656,45,29,788,37,428,41,13,1316,17,24623,1192,1560,1564,28715,1076,1792],[]),
(0x482a1c244f001a72cc05860f1c,[0x256c234c1381c0,0x1c8d301cf4ac20,0x380c099af490e0,0x52b3a0cf23400,0x308d328e54bdc0,0x584700ed33d20,0x1cb4a0ed0bc80,0x1cb4a0cd22820,0x21ea5b4a118040,0x19a44adcf38020,0x21c27ad4428460,0x11ab499ee38400,0x1025019075a5e0],[20539,20535,24627,24623,57,53,5,33,49,21,37,45,25,1,180,656,696,17,664,944,29,8,1804,948,940,1808,52,1812,1420],[]),
(0x1042a1c244f001a72cc05060f1c,[0x4895b4c8038e0,0x4a77008f32160,0x4895b4cf020e0,0x2c0e3942f30880,0x112b320ef0b800,0x4a071d065bc80,0x4ee0256d23cc0,0x38eb4942f230c0,0x308d328e57b920],[20539,20527,20515,24631,57,45,33,5,53,29,9,49,21,25,37,1,41,17,816,180,8,940,1564,1592,1828,1696,532,1080,300,1436],[0x4f48d6a634e8718a40800fa04912]),
(0x1082a1c244f001a72cc05860f1c,[0x1cc0734895b020,0x1ca13256f231c0,0x242e0308f334e0,0x118072d2533ce0,0x52b3a0cf23400,0x2c0e094e833c80,0x11c0320e50bd60,0x19072380b49420,0x2de64380508c80,0x112832de703820,0x3cad5806411900,0x19075b80520c20],[20539,20527,24631,57,45,21,29,49,53,17,33,1,37,41,940,184,25,816,948,1316,1028,544,1832,788,1420,1416,5,1668,1192,8,256],[0x1cf6b16a4a0e6290430041160488a]),
(0x130221c2473001b123c0461b0de,[0x2d2e3a0c223460,0x14e83048c73d60,0x9c958c8f320e0,0x15ea7218b09000,0x21ca5bc0428c20,0x1ca27256f33080,0x21e56ad4300820,0xce8309cf22560,0x190959de323840,0x1d067a5cd18880],[20539,20527,20515,24631,57,33,2,17,9,29,53,49,21,25,5,45,37,944,1032,296,940,1408,13,1820,1036,816,1592,1564],[]),
(0x1098223244f0003fe00c26fbc00,[0x2d2871003089a0,0x4481b56923c00,0xc2c01d2b73c40,0xc4472d2f09c00,0xc070b16973c40,0xd2b1388c09c00,0xc4473c070b120,0x10481b56903c20,0x106d1212f0ac00,0x248e0302d1bc40,0x4684ade203880],[20539,20527,24631,1588,10,2,57,5,45,180,13,29,812,49,37,1316,1836,1792,532,432,684],[]),
(0x48a27025330009fb0031f83ec0,[0x384c1852602da0,0x46d3304e4bc00,0x46f0256e33440,0x22734cf4b060,0x35691306f09000,0x19ab7082f02460,0xcd089cb4bc60,0x240f6998370820,0xdcb4882d03cc0,0x31e4734e1524a0,0xd8f7082969800],[20539,20535,24627,24623,2,53,57,5,1816,13,176,696,564,272,17,49,520,1820,37,1684,684,952,1316],[]),
(0x40ba6325330009fb0038783e00,[0x5691346f31000,0x198268d2f0b800,0xc8f598e010500,0x80809ccc59060,0x82801ccf59060,0x242f0384d33060,0x242a0388668d80,0x2c2801ccf11060,0x31ee224a0505a0,0x38892bd4869d80,0x4e67804c59060,0x52b3106f13400],[20499,24635,824,440,1680,2,144,17,5,908,33,284,1816,25,176,1564,13,904,45,820,37],[]),
(0x44aa60e50f000e78c30c06321c,[0x1c432d2f2a020,0x102d030cf29d20,0x4453996f22000,0x52b2a08e03cc0,0x4463950403160,0x19806848e2bd20,0x1da862d4f19040,0x31041b4ee13d40,0x9c451daf62060,0x300e228a7489a0,0x1c40ad2f320a0,0x388a2bd86485a0,0x1981681cf29120,0x198f485a4700a0,0x192b2a08f0b800,0x2d273082d21400,0x4453996820c00,0x9e01910d3b160],[20499,24635,1080,1680,1552,688,17,800,53,9,944,45,33,25,156,308,29,1,540,1428,1688,21,1316,520,1796,5],[0x10c381c14bda3110cb5140fa00293,0x10f6ad26730ea290201880fa02870]),
(0x4a8260e50f0009fb00c9903fc0,[0x8667256d0b000,0xc0d099cb13d20,0x46811ccf5b800,0x5a04adc613c60,0x5ab4806f138c0,0xd2f71980105a0,0x380d0b04f19d20,0x6811ccc0b960,0x19816ad241bc40,0x25c613c0d1b020],[20539,24631,24627,24623,10,2,13,5,29,952,57,1564,896,156,25,1688,37,53,45,784,49,820,684,1312],[]),
(0x4aa26325330009fb0038703ec0,[0x18080906f5b440,0xc495b8c703c20,0x12b09cce13060,0x52b03c4e33460,0xde012d2809cc0,0xc0809cce5bc40,0x240a0bd8670da0,0x9837ad2701020,0x144a5b101200e0,0x316a7b4e128080,0x24ed78143609c0,0x2c4730c81401e0,0x110c7ad42298e0,0x31c47b4e9504a0,0x344e3302403d20,0x296f2b10e3b480,0x142a01da362dc0,0x2988711ed3a4a0],[24635,24631,24627,2,24583,1408,28715,29,5,1192,292,17,684,45,440,820,536,908,176,9,1820,904,1680,1536,944,1160,37,13,25,1428,24607,560,1316,1312],[0x12f7358b520a7188c40800e201207]),
(0x4ca26325330009fb0038783ec0,[0x384d1b0c14bc00,0x256e1346f09800,0x184e1bd280ac00,0x2d88788a038480,0x182f00da272d20,0x1c20a56d33060,0x182f0256e1b440,0x52f0198270da0,0x39a363c0a49420,0x6d0998b70920,0x4cc1bdc202d20,0xda272d2133c00,0x256d138c708c00,0xdaf089c032d20,0x1250998270da0,0x44f339691b400,0xda272d2f09800,0x240a0b9e369980,0x256e1346430020,0x240a0bda260dc0,0xc08099ee12560,0xda272d21014c0,0x388f6a4a050580],[24635,24631,24627,2,24583,1408,28715,5,1192,176,45,292,684,440,820,1812,520,1680,1564,908,1048,1536,13,25,9,53,37,57,24623,944],[]),
(0x42aa53250f000e78c30e60321c,[0x40d338884aca0,0x20a208c0f33960,0x8a820c0f5b0c0,0x380c0a8a86bd20,0x300e228af68920,0x15ab4bc0e23020,0x19e9580a222020,0x2d33c882ad20,0x18095bca808880,0x24ef6954470580,0x34ce030244bca0,0x1cca5b10419440,0x29e938da870980,0x35e16388a29d20,0xcd5bca808880,0x2d282882433c00,0x15047a561038c0,0x15a64bc0e23020,0x20a208c075b8c0,0x3d644082730c00,0xc2c409cb518e0,0x2d4f3006410500],[24635,24631,24627,24623,57,1,9,37,49,1796,1692,1664,160,1552,520,53,52,1812,304,1556,1080,780,1192,940,1428,17,25,804,5,21,948,45,1176,1024],[0x873016163d43409cd4940e00085a,0xef5b8cd1914c488202a00e002612]),
(0x42e25c250f0009fb00c9e03cc0,[0x1866846f13920,0x184f1a12b01020,0x242f030ce1b440,0x48d581e819840,0x256c3348118040,0x4895804f32060,0x2d88798e3208a0,0x18b4846e134c0,0x9030102532960,0x348e7a4e250d80,0x3c040946e5a0c0,0x3125691c378940,0x10ca5b10228de0,0x3c0c0a8684b9a0,0x14e67a96e23100,0x29e9395a4621c0],[24635,24631,24627,10,24591,2,520,184,1024,17,57,1792,5,33,948,788,432,1436,1176,1316,1544,53,940,13,45,1192,1312,37,25,804,24623,1552],[0x18f3b96a4890d080c428c11402885]),
(0x44a250e533000f98330d000cde,[0x18ee58c2440800,0x348e1306f49ca0,0xdab4984f238a0,0x2dc733c0309500,0x396a3310f09400,0xcaf3356913880,0x9c4199af2a120,0x2d88798e501020,0x3c8e130672b520],[20539,20507,24631,948,696,2,152,25,57,1176,37,17,29,13,440,33,53,5,49,9,21,688,912,768,684,45,904,1720],[])]

set_option maxRecDepth 9999 in
private def da_15_10 : Ds := [
(0x1848253250f000e78c30c60331e,[0x4c47356903ca0,0x19e0720a208d60,0x4cf711055a400,0x2cc773c4119500,0x2de53388308800,0x38ca5bc4018500,0x180209509591c0,0x38884ac050bcc0,0x12b091cd33ca0,0x142c03dab21920],[20539,20527,20507,24615,940,2,24583,10,5,45,696,37,57,17,13,776,28687,556,1316,25,21,160,1704,1828,784,33,1336,1332],[]),
(0x8c1d10e0c1a1e608c0ce06331e,[0x18250390c4a880,0x140d0b9064bc80,0x212c29ccf0b400,0x342e42d2f29c80,0x24ac23d0d0b8c0,0x4073214979580,0x382d32d2f2a880,0x20ac21ccd0ac00,0x248c2bc0d33900,0x3c8329dc068560,0x188c2a42e03d00,0x340e42d2728880,0x2cc77354411460,0x30e67a90300820,0x24ac208ce0b400,0x212c29ccd09000,0x18ac2290e0ac00],[24635,24631,24627,18,10,2,21,5,156,1280,49,168,1816,928,57,1572,684,948,33,29,432,41,25,1832,824,1076,896,37,1544],[]),
(0x998540e300999e0c30c186331e,[0x48a2b90701980,0x11c8394cf0b400,0x4ec328af43800,0x200f0a4ec228a0,0x20050a4ec228c0,0x126604af22900,0xec3288e42c20,0x3cc33a5c55a1a0,0x3d2a6b16519040,0x8e3329a05a1c0,0x1546610020a500],[24635,24631,24627,26,18,2,10,37,21,29,692,1680,676,53,1280,1184,1432,1544,1168,1192,940,49,432,1336,1832,33,1048],[]),
(0x10b0501ec0063f80381870c1df8,[0x4ef0092c33900,0x4403390c4bce0,0x58f02547119c0,0x29eb638a120860,0x1c0f4b101138c0,0x1d4862441038c0,0x80f09d46621c0,0x40f7194762440],[20539,20531,24619,24615,688,14,6,2,24587,9,952,53,33,21,672,1464,788,49,1068,25,41,1828,29,1440,1560],[]),
(0x114c618061f0c30f0760c0c61f8,[0x96d038e641420,0x56f009c831ca0,0x56f038e611500,0x2dae3990f08800,0x80f0a0c773560,0x21ae3bc0311020,0x19ae794490a800,0x80f0ada6438e0,0x38e54184f0ac00,0x430adae39900,0x2cc829dcf08800,0x8a73202f03960,0x39eb3144c0a800,0x1dab7a00311020],[24635,24631,22,14,2,6,25,1172,1336,1436,9,1704,1824,33,932,1036,45,29,1664,53,1332],[]),
(0x20aa20e0f300095b04f9980c80,[0x192f1b04e0b400,0x11ca5b4ef28d00,0x14ca1a04e6ac80,0xd6913cc409400,0x9c03256f1b420,0x21eb5388d2b0e0,0x19691b04f03820,0x340510d467a480,0x2c6f11cc509000],[20539,20535,20527,1588,300,648,45,48,9,53,512,57,21,400,13,49,1,17,896,37,41,29,820,5,156,25],[]),
(0x145819023c30011f308f007bfc0,[0x9a95b8ef08c00,0x1d8b10c2f025a0,0x2de669d0128c80,0x80f185874b5c0,0x82b481ec3b860,0x250730c4509000],[20535,20527,20511,24635,1080,18,10,6,2,24591,33,13,1568,812,1076,25,1176,932,29,668,796,1680,57,1712],[]),
(0x15422e23630014f50a701381f8,[0x2c5a5c511da0,0x82d2b92f62c00,0x256c3b4a20bc00,0x31e57244d02820,0x80f0b0ee4b4a0,0x457256c3b420,0x58f01dab11520,0x98b4b8af03420,0x1de95944408c00,0x1eb4b8ed0b040,0x11ee1ad4731500,0x98b01dc57a420],[20539,20527,24631,6,2,45,9,17,300,312,420,29,820,1556,49,1836],[]),
(0x780cc30c0a1d18438c066331e,[0x34ac538cf0ac00,0x31e96b8e110060,0x200f0a54c2b880,0x348c538cb00820,0x242342d84715e0,0x118a7942901cc0,0x29847180d08900],[20539,20535,20531,24623,1072,18,684,49,10,2,5,21,1168,57,180,53,37,45,912,29,13,1336,1448,41,1564,1664,1184,32783,1836,1536],[]),
(0x1c0c09807038008e98380ec1df8,[0x2d866bc0309040,0x25a66204f0a800,0x31cd4bc0a09440,0x21e0734ca09c40,0x35cb43c2702840,0x25a66204a08c00],[20535,20531,20527,24635,1336,14,6,2,300,41,9,29,57,21,32787,45,53,49,920,17,24603,664,1316,1312,1076,1408,1200,952,696,1536],[]),
(0xc0ae08c703800a6ac2c276421c,[0x310b4948e0a800,0x380d0a8c543d20,0x340e228c24bd00,0x250c33c0e23420,0xdec3a96d138a0,0x2d0c3148f09c00,0x1e52044961960,0x21ea324e4685c0,0xdeb51d8d2b840,0x40e23d0b33120,0x2d0c3082f21c00,0xded289cb530e0,0x35e651d2270d00,0xdee115ab3b140,0x310b4948f0a800,0x2de11148700d80,0xc2d289cc3ad40,0x2ca47882301d80,0xd2b51d8e2b440,0x3ca46082302960,0x21e47342732920],[24635,24631,24627,57,1,9,25,29,45,53,940,644,1672,256,928,1680,796,1192,20,1432,1572,640,184,49,696,564,1328,33,1312,41,21],[0x410290c48d672bcc473410e0181a,0x2a400467b8ad61c8b48c10e06248]),
(0xc0e608c703800a6ac2c276401e,[0x380d0a8c543d20,0x11cb430ca0a400,0x10a663c0308960,0x288e79d23409a0,0x4ec3256e02080,0x192b43c0d0b880,0x3c4e195ab530e0,0x20ad71941381e0,0x25e64388d0a800,0x1503730e178140,0x296f61cae13460,0x4cc7a56e02080],[20499,24635,696,1680,148,2,10,436,5,53,17,33,13,1024,29,37,812,45,25,24623,41,57,21,1312,640,49,520,1432,1064,928,160],[]),
(0x108a608c703800a6ac28276421e,[0x2ca6611c203c20,0x2c0309d8f718a0,0x30230296f724a0,0x2ca47082301d80,0x19885a48f0b800,0x240d0a8ce431e0,0x35e34384939940],[20539,20531,20527,24619,812,2,24583,45,5,29,304,41,33,9,1032,57,640,49,928,25,53,21,148,17,1200,1316,1424,13,1336,1820,1816,1832,1312],[]),
(0x1122608c703800a6a82c274431e,[0x2c0309d8f718a0,0x3023009c92bd60,0x31e272d4428460,0x38030a96f2a180,0x152762d4018440,0x30e1139e32a960,0x1af204ce43120,0x39ec4148a01c20,0x2d40184ec73ca0,0x1502730e178140,0x38cc4148f01c20],[20539,20531,20527,24619,812,2,24583,45,5,29,920,41,57,640,49,1052,9,33,53,25,304,568,148,21,28727,17,1832,436,1824,13,1572,1160],[0x16e63da710ca64254408011205818]),
(0xc12604c703800b8a323391e01e,[0x21693348f19c40,0x21864b48a1bc40,0x39ed2286148100,0xccc691e84b840,0x21e36b84a49cc0,0x39a44006a49cc0,0x184e19d2f42da0,0x246e128cc6bd00,0x21e46b86a31d20,0x3dcc3914809800],[20539,20499,24631,692,440,2,144,17,57,1040,37,25,53,1200,812,9,24627,512,928,1436,13,1576,544,1316,33,920,1792,1804],[]),
(0x1032604c703800b8a323381e01e,[0x310b4846f229c0,0x11e8638411ad20,0x38412296802580,0x10ec78c08599c0,0x3023009cf21560,0xc8f4ad0c33840,0x9cd23d2b1b100,0x39eb510e90a000],[20539,20531,20527,20499,24619,2,28679,57,45,13,428,33,25,29,784,17,41,920,49,9,1200,512,53,37,5,300,544,1436,1576,1544],[]),
(0x11306070703800a68c2c2664c1e,[0x11c663c0258c20,0x396863c8200c20,0x2d0c3388708800,0x11c95bc0308980,0x30e452c6f71440,0x2c23009e4619c0,0x11e95b0c303820,0x1467850c6b920],[20539,20531,20527,20499,24619,2,172,10,5,45,784,41,25,29,21,424,1408,57,49,13,664,37,53,400,17,1040,520,1572,1824,184,1168,1328,1792],[]),
(0xb80f0330089c58130c5860f1e,[0x30ed4388f0a400,0x19c83bc090ad40,0x1da47180b0bd40,0x3003095c46a1e0,0x11c8530ef0b400,0x31e96b8a110060,0x100f094ed33100,0x31e57352118040,0xcae6858801140],[20539,20535,20531,24623,1072,10,2,176,5,49,57,32783,37,25,45,29,1184,53,1332,33,21,13,41,932,672,1432,532,1592,1664],[]),
(0x2c00d8318083c300718cec61f8,[0x4ac321cf12800,0x4af3350e50040,0x250730c4509000,0x1c87844d2b0c0],[16443,20535,20531,24623,1072,928,824,22,53,49,1172,25,14,9,308,6,37,17,2,45,29,32787,57,936],[]),
(0x2e00cc30c0a1c18430c666331e,[0x19ca0a00c2bc80,0x29c62b48f0ac00,0x180f09cad53100,0x4802b14f438c0,0x342301dc6629e0,0x1029021c67a8a0,0x25846942a30860],[20539,20535,20531,24623,1072,18,684,49,10,2,5,53,1168,180,21,37,29,33,796,928,25,41,936,1308,920,32783,45,1840],[]),
(0x18600cc30c0a1d18438c666331e,[0x15a85100b33820,0x4ac2350a03cc0,0x142b0254823dc0,0x282e32c0d2bc80,0x11e02b8cb42420,0x282b03dcd218a0,0x4ad229ee32000,0x405419cf23140,0x31c77b52010460,0x15c623d4902c20,0x38aa2082b42400,0x28ad208ce0ac00,0x282402d0d2bdc0,0x148673c0942d40],[20539,24631,18,10,2,21,37,5,45,49,796,33,57,25,180,440,1704,1536,684,1184,1800,1792],[]),
(0x3e0670081e1c00e383871c1df8,[0x8ed4392b0bc00,0x1c2a125eb400c0,0x21a649c4f0a800,0x1d624180f4b020,0x24480a80f3b4c0,0x1da84984a08c00,0x2c28008cf3b920,0x4ed425eb01840,0x24280284d38cc0,0x190b38c2c4a800,0x80b0bccd4b900],[24635,24631,24627,1204,30,26,18,14,6,2,308,33,1064,1304,9,1836,41,688,1560,49,1332,1700,1792],[]),
(0x5882b2862c00f1e0070438998,[0x344a5b12f0b800,0x296c481cf0b440,0x9a30a96073120,0x380f6892a5b020,0x296f0b12e13400,0x380f1342b52580,0x34480994f72d80,0x380f6898b52420,0x38080bd89509a0],[20539,20535,20531,20527,20491,1076,53,1312,49,1,45,9,936,57,28,21,25,17,824,29,33,41,684,13,37,5,392,548],[]),
(0x30c02b2862c00c1e0070638dd8,[0x316a7202669400,0xd842a8cf408e0,0x2d4e4bc4d09000,0x386c3090b3bca0,0x296c4bc4d09000,0x1da5408cf629c0,0x1e97296c13420],[20539,20535,20531,20527,1328,2,28679,49,41,812,33,53,17,45,552,21,9,13,57,312,1076,29,5,25,37,688],[]),
(0x34802b2862c00d160070638dd8,[0x38e362d02280c0,0x316a7344f09800,0x2d8973c4603420,0x8070954e7ad80,0x150b3b88f1b0c0,0x38030984d7b160,0x1ee52d8d12420],[20539,20535,20531,20527,944,2,28679,49,9,29,284,45,21,57,820,53,17,13,33,5,25,37,41,688,812,304],[]),
(0x43082b2862c00f1e00706309d8,[0x34464b16e0a800,0x1183338ad3bd00,0x1de42b8c243060,0x296c4b80f089a0,0x21672306f334a0,0xd843ad022bcc0,0x28617b127121c0,0x8ca284e07ad80,0x31e269c2672140,0x30803b4a8339e0],[20539,20535,20531,20491,1076,1416,53,1312,9,57,49,936,45,33,21,17,172,25,13,37,1,24615,29,548,41,5,816,1708],[]),
(0x1c0184c083260078f0cc0618cde,[0x1d662b48f1b040,0x35e96296709800,0x1967234ac18040,0x15ae190eb33c40,0x34e13258250de0,0x3cc43a06a2b1c0],[20535,20531,20527,24635,1336,26,936,45,18,10,2,53,49,1208,29,688,41,13,436,21,1040,5,37,33,1304,1160,32775,1560,1552,1424,1672],[0x1287b9ac5a8e62906208011a03803]),
(0x56601c862c00f1e0070638dd8,[0x21672306e2bcc0,0x1dc56b08f32900,0xdc56ad0923cc0,0x1d681b08f308a0,0x38a1325845b5e0,0x110f6acee198a0,0x3583411ee398a0,0x154b39848635e0,0x10af1b8e66ad00,0x19e442dac1b8a0,0x25846942a30860],[20539,20531,20527,24631,1332,2,32775,49,45,1204,57,25,816,53,29,1064,13,41,37,33,9,21,648,17,24587,568,5,936,284,420,1164,1312,276,1168],[0x1ee6b16a4a0e62906208011c05803,0x16f539ac4a0e6290620800b005840,0x128088ad700eb790cc50c11805841])]

set_option maxRecDepth 9999 in
private def da_15_11 : Ds := [
(0x70c5e001e0f000e07070e39df8,[0x2925190ef32d00,0x18871b92f434a0,0x29c4424cc3bca0,0x1da9320af23860,0x10a932ced53c60,0x15e9198ed51100,0x24871b0ab40140,0x29033accf23120,0x2868230cb3bd20,0x1da92a0ce20060],[24635,24631,24627,820,22,38,30,14,6,2,1080,1444,41,17,1420,45,1324,1572,1676,564,36875,1568,1688,1820,33],[0x1cc7a9a52250730c4102c11a00199,0x1cc5a92d7a0e62906100811c002a9,0x1ee6b16941cc520c4102811a00661]),
(0xc60610c83218319b04307e0cde,[0x98d40c872adc0,0x1c451b1ab43c80,0x14ee4286f6b080,0xc456b8ef22500,0x11286944f72860,0x2065131ab3bc80,0xcee424ab6bc40,0x3d4b7312509000,0x15c76b06f42880,0x9a772c8940060],[20539,24631,24627,18,10,2,13,37,21,45,184,428,29,920,1792,420,1416,1204,1568,57,1332,1296,53],[0x1cb231a541d2a33c2018811804115]),
(0xca0620c83218319b00381e0cde,[0x34af2250e1a840,0x106c721e22b4e0,0x204f1b1ab21ca0,0x38af224ed1a840,0x39893a96509000,0x29e9638c401420,0x94768caf225c0,0x3c4a185a772d20],[20539,20511,24631,820,1048,2,184,18,10,21,5,13,24599,49,45,41,37,33,25,1552,1416,24591,29,688,1160,24619,1820,57,428],[0x18b7b9a51242a310e01a011604095]),
(0x30a01b287260211c023461c0de,[0x1ee52d850a5a0,0x1967138851bd00,0x388c1b4cb43ce0,0x296c4bca408800,0xcae6858801140,0x39e56b16702020,0xd847090533ce0],[20539,20535,20527,20523,440,2,28679,57,45,1068,33,53,17,41,680,25,21,13,948,9,37,5,564,29,49,24627,300,556],[]),
(0x161382a623023160070e38dd8,[0x44e4b16a6bc00,0x34240212f5b1c0,0x35e41386058520,0x28e26adc40a400,0x19e42b86c428e0],[16443,20535,20527,20519,24627,1072,2,28679,45,33,29,952,57,24587,49,37,41,25,1316,5,17,53,28699,28695,24595],[]),
(0x1109a70290e062870c301f83f00,[0x2c2501da64a080,0x46b1250f33400,0x10651258168140,0x96c30ce0405c0,0x180e0bd0b12460,0x11cd3a58f2ad40,0xc2e030cf43440,0x386511de652180,0x246b110ca03420,0x54b6988348800,0xed585e64a080,0x28076b123208a0,0x4e3581e432500,0x3469110cc0a800,0x30cd429ee19c40],[24635,24631,1464,10,2,29,57,45,13,41,1288,17,1568,920,804,1052,512,49,53,560,424,944,1072,684],[]),
(0x1506070290e18287300c666331e,[0x388f29c2c428c0,0x4a022dcd33d00,0x34030a96511120,0x140c0a90f73480,0x182f01cab425c0,0x21255b8070bcc0,0x3c832a58169940,0x11c9434c503020],[20535,24635,952,692,18,10,2,180,21,29,412,5,37,928,1680,920,25,680,33,49,57,45,1152],[]),
(0x4c82a0e90e062870c209983fc0,[0xdcf120cd0b000,0x44b1a50e03cc0,0x86871ccc0a800,0x4491adcf020c0,0xc2d030ce13d00,0x342a3306f121c0,0x3465111cf62140,0x9ec72141199a0],[20539,20515,1208,1316,1696,2,24583,10,57,37,896,5,24591,53,33,13,29,25,45,1592,696],[]),
(0x1481c3c140e78419f00c061b31e,[0x148f521c1380c0,0x38e933c4561060,0x1dc833d432b080,0x1cca6390328880,0x28ad23c0741820,0x11e62a981381c0,0x28ad23c0e41c20,0x38c93bc4562860,0x11ee2a981300e0,0x30cb3a5ee19040,0x208b2b5e602820,0x29872a1c0204c0,0x3c411a12659da0,0x140f21c2643940,0x314f20ca6708e0,0x3c23031a459520,0x38cf3b143208a0,0x214d2ade709800,0x396f61d2411460],[24635,24627,24619,1456,26,18,10,2,1068,1208,928,1048,29,41,688,33,21,1552,1704,49,640,5,164,57,1332,904,13,1672,1152],[]),
(0x9c0526201d4c40e601fc0ffc00,[0x104c0a92e1bce0,0x86b235cf02420,0x48f1b4e013920,0x48d1a5c703c40,0x38060a9a458ca0,0x2dea6b900284c0],[20539,24631,24623,24619,1204,22,14,6,2,1060,568,41,9,17,24587,1832,1292,45,1052,32795,49,53,37,1336,1412],[]),
(0x98c526201d4c40e6087c0ffc00,[0x88d1b92703c20,0x244c0a0ed23c60,0x440a0ed4ac60,0x256468c4809400,0x25676900813c20,0x12e11da3091e0,0xd697900812820,0x3c683a54160880,0x24801b4ef0a040,0x2dc87b541288c0,0x3c06121c3591a0,0x1c0c0bc6223920,0x31497a0e519880,0x1446029a458dc0],[24635,24631,24623,22,14,24595,6,2,1292,300,17,1204,41,1060,544,1308,1832,9,49,45,1408,1324,57,1696,53,29,25,952,28723,512],[0xad72de953104198e20800b20080f]),
(0x1980101e0e103c70c03f7ff8000,[0x11c928c4d0ac00,0x144b0b5c923c60,0x8050b92a23c60,0x15834904f0b400,0x403125ca230a0,0x2dc87b545390c0,0x298b7b901388c0,0x8040bdcc2a860],[20539,24631,26,18,14,6,2,952,49,21,9,692,41,1280,1060,1816,45,1324],[]),
(0x26458281e6020fc0187081dd8,[0x15ac48dcf22d40,0x34040a96f49dc0,0x2462704c55b140,0x6e1052f599a0],[16443,20535,20527,20519,24619,1068,2,24583,45,21,5,41,436,37,33,780,57,696,268,49,29,53,17,28723,1792,292],[]),
(0x8c4458281e6020fc01060c1df8,[0x490a96671da0,0x2de56b86120920,0x1e7734cb0a440,0x39eb3240512820,0x3961499a411400,0x34cb7244f0a800],[20539,20535,20527,20519,24619,6,2,24587,41,21,13,37,9,1152,45,57,53,1816,17,292,436,1308,420,696,1192,1692,1676],[]),
(0x115015423c3800464c8c061b31e,[0x50d22d2e2bc00,0x88d30caa3b960,0x52e2b08d03d00,0x2de7734c018440,0x1845191ae5a8e0,0x25682bc8d09c00,0x11a85a4af09c00,0x4c9201ee42ca0,0x2d2e2882d21c00,0x39867ad4010460],[20539,20527,20499,24631,1296,2,172,10,17,5,57,28687,45,41,29,37,13,25,692,800,33,21,1316,49,184,568],[0x16f7358a4a0e62906208010204813]),
(0x2380cca0e81cc01c9cc0c3018,[0x1d827348a5bc60,0x296f3b08e1b440,0x384f52c8c3b460,0x28e26adc40a400,0x296f708e41b1a0,0x10ce11560605e0],[20539,20535,20531,20527,20523,2,168,45,57,896,53,29,5,512,49,256,17,9,1208,13,41,1076,816,33],[]),
(0xa884b0a628c4c00782c030d98,[0x30e26a96f70020,0x296071d820bda0,0x5e76296d03840,0x1d8f52c020b9a0,0x380f3b02d12960,0x1d8f689c00ad40,0x28e26adc40a400,0x1a279d845a820],[20539,20535,20531,20527,20523,1196,45,932,29,9,1,1072,37,17,32,33,41,53,57,288,49,512,25,13,5,820,440,688,1588,940,1828,1568],[]),
(0x2a860c0703801404f0f1f03fc0,[0xc4c3394d0bc00,0xc0f089ca5b580,0x58b199cf12800,0x80f08d4b331a0,0x82b5380f63460,0x25846942a30860],[20539,20535,20531,948,1328,10,6,2,24591,29,552,45,784,13,17,1208,1432,684,53,1204,37,1200,940],[]),
(0x1198403f30198660c0c01e7bfc0,[0x90e4ad830bc00,0x396353c0711820,0x82f0392a1ad80,0xc0f089c952160,0x4661016872540,0x828181ea63920,0x4641012a63900],[24635,24627,24623,42,34,26,18,10,6,2,24591,1696,1204,1704,1816,37,13,952,45,29,1840],[]),
(0xc088950c336001e03c36103e80,[0x1cb389a60bc60,0x380908ccf3b440,0x50c19d626b800,0xd8e008eb33c20,0x1d061852f135c0,0x182a02583389e0,0x8e833c6170120],[20539,20535,20511,20507,1076,1564,25,416,57,9,1164,33,53,13,312,17,45,49,52,1,37,29,512,41,184,5,1812,936,904,1844,408],[]),
(0x650780021c0fa80781fb039c00,[0x10460b1af1a9c0,0x8871b54e03c20,0x44e5346723c00,0xcae6858801140,0x112d10c0a0bdc0,0x3826131a923c60],[20539,20535,20523,1080,552,14,6,2,24587,17,21,41,1576,948,668,9,1200,49,57,33,652],[]),
(0x1018a130b83c004e0758301a198,[0x20cd715424bce0,0x1d854344f0a800,0x216561c4f0b800,0x30ae03c4d09160,0x21ec2b44909c00,0x25846942a30860,0x5e7009ac42ca0],[20539,20531,20515,20511,560,184,29,288,57,9,21,656,33,49,1328,25,17,41,1428,45,1,53,37,1184,13,5,24631,776,392,1312,1072,1576,1060],[]),
(0x54c278207e000ce671f0ec6000,[0x86e219ab0bc00,0x8851b96f0b400,0x396d2bc0809840,0x2c2811c0428cc0,0x2da470c4a0a400,0x11cb78c4d0a800,0xdea5b4e120920,0x2e5bcc410ca0],[20527,24635,1336,1196,22,24603,14,6,2,29,276,17,1588,1712,908,37,45,916,540,1068,9,49,41,53,25,796],[]),
(0x10c1015580ce1a18f0301843e80,[0x1687046a13d20,0x390b0312613c60,0x1e33242a43840,0x31422bdc75b480,0x2847704802a4c0,0x10651196073d80],[20539,20531,20523,1072,1448,800,41,152,1,57,25,900,49,33,28,9,37,45,260,28695,5,29,13,1208,17,384,21,1048,1588],[]),
(0x618130dc31e000003031863fc0,[0x1daa418af23920,0x29c53bcc148100,0x25846942a30860],[16427,20539,1720,1588,1192,34,416,10,37,2,5,24583,29,18,21,13,24599,26,896],[]),
(0x1a010854f0321918080f6183e80,[0x102310ef4a9c0,0x1dc110d2b03cc0,0x94e090cc03d20,0x18e91a84f0b400,0x180d1202e1a4e0,0x246a13cce09c00],[20539,20519,20511,20507,20491,20483,1,57,24631,29,37,520,41,33,17,53,180,49,45,9,25,696,5,21,436,13,24627,1048,304,940,1172,272,808,1180,1804],[]),
(0x1a100854f0321918080f6183e80,[0x102310ef4a9c0,0x94e090cf03120,0x82f02cc33b1c0,0x4e91a9cf034c0,0x28e26adc40a400,0x169190ef131c0],[20539,20519,20511,20507,20491,20487,1,29,24627,37,1080,33,48,49,9,41,25,53,17,45,560,5,57,1688,948,1836,24623,1304,13,820,940,1180,1172],[]),
(0x618600d03060600c3c31863fc0,[0x8ae20d0a4ada0,0x20eb3248e2b580,0x1eb7286711820,0x19ed628a0204e0,0x25487b56419440,0x3cc33ac2451400,0x3d074a9a3208a0],[20539,20535,20531,1332,1208,34,26,18,10,2,424,49,37,57,13,21,944,5,29,41],[]),
(0x1560503210c980e6334f1e03300,[0x46d1156f33800,0x116e3144d09c00,0x4ab20daf33800,0x1e23396519020,0x18070b1a328880,0x244819deb51980,0x15e77358020500],[20507,24635,1176,1700,18,24599,10,2,420,1544,13,49,37,21,53,45,29,940,33,796,57,5,1336,41,664,1448,1696,1312,784],[])]

set_option maxRecDepth 9999 in
private def da_15_12 : Ds := [
(0x89830d80ec18e18c60606331e,[0x390b53047181a0,0x31a75a1cf11060,0x396a63c4569860,0x3045199af71d60,0x314b3b46f121c0,0x3465111c863d60,0x31a75bc4471460,0x3c030b909518e0,0x1560711ed33120],[20539,20535,20531,24623,24619,2,168,49,10,57,53,428,21,5,41,688,37,25,29,13,17,33,45,1204,1696,1208,1820,1316,1812,1552,816],[0x168524ee335e5610620800fc07820]),
(0x18818331832c6087b0400783fc0,[0x44b1b12833c00,0x2d09634c509000,0xd6a309e0485c0,0x2d066bc0509180,0xc0e0a8cf12120,0x1ed3258308960,0x39093bd4519040,0x3c81299ae61d60,0xc0e09d2813cc0,0x1cc485e230d60,0x21e76b14128080,0x1dcc521e228c80,0x11e02a1676a980],[20515,24635,1464,416,10,18,684,2,13,5,136,33,29,53,41,25,24603,21,1032,45,816,1316],[]),
(0x180882b19823c00f98678600198,[0x24cb2b44e0a800,0x8ab338030bd20,0x24cb2b44f0a800,0xc2a111cf330a0,0x9a50b80b4bcc0,0x34ab33c040a920,0x2586595a20bc00],[20539,20507,20503,20491,24631,1332,57,916,21,9,29,17,13,25,1,41,37,268,53,432,1824,1192,5,1836,644,20,776,184,820,1316,780,1796],[]),
(0x11e000ff3e183e0e38380e38000,[0x116253dc629c60,0x25119c91a080,0xd254104709800],[20503,18,14,24635,24607,26,42,34,1176,6,2,29,9,37,268,21,32823,664,908,45,53,928,57],[]),
(0x11e040f070f66266330c618001e,[0x82c00ca771880,0x38aa23d8110060,0x202903da4394c0,0x2cad23d0e0b000,0x38aa2198018440,0x50e03d6729880,0x14807b90258c20,0x34eb33d0a0a400,0x247a1c65b4a0,0x304b1bc892a9c0],[24635,24611,1336,672,18,26,10,2,400,1704,13,904,896,29,408,184,21,152,5,1792,648,1040,33,1572,53,1460,45,1456,1708],[0x4f731ab525073142020c10602903,0x49639aa5bc2020d0731410605830]),
(0x107c301ff001c0703f3f0e38000,[0xd655104709800,0x146123d8701840,0x308e1bc0d11420,0x8050bc6e22d80,0x3c692ada2384c0,0x214d58d20304e0,0x251198b1a880,0x3cc3389aa2ac80,0x10607958d11820],[24623,42,24607,26,34,18,14,24599,6,2,296,45,21,908,1432,29,1408,57,9,664,1712,53,640,1824],[0x4d7b8205258b2906839810803038,0x4f6b98b5242041cc520c10805007]),
(0xb830cc0ca7d664cb01983200,[0x382a034c919500,0x35e47312a28d60,0x1069115ed0b000,0x20a648dee0b400,0x388a3b5e55a580,0x34ea4b1e471560,0x1c64315ee0b000],[20539,20535,20531,24615,816,2,24583,49,57,53,5,9,17,13,384,45,33,25,41,37,29,21,140,148,640,1828,920,1552,1700,944,1696,1548,520,1076,1324,1448],[0x1272918a1b84f5990d08011207028]),
(0x61814ce8f081c18c3cc618001e,[0x4e5321ec03940,0x10e93146a58040,0x2dc56bc4719920,0x2c23509e629c80,0x19ea71c2360800,0x2c23509e5310e0],[20539,20511,26,24623,1080,408,10,18,29,2,21,184,13,5,57,400,24599,936,144,896,49,53,41,904,45,440,940],[]),
(0x180a030cc0ca7d664cb01983200,[0x24734e34a0a0,0x80a0b10f190c0,0x242b0388f3a0a0,0x1c69315cf0b000,0x1e50b88638d20,0x24ae220ef0b400,0x38471bc0a0a0c0,0x80a0b4c41bd00,0x1067114cd0b000,0x206e124cd0a800],[20539,20487,2,24631,5,53,49,57,21,13,29,25,144,136,688,1060,1336,33,37,9,17,41,1464,436,1448],[0xe92918a1b84f32da80801120402b]),
(0xc3981ca7eb39316018c0c6000,[0xc72a50e12820,0x10e21bd2b03420,0x19402bd0e13020,0x44403ce619520,0x1cc34104f0b400,0x8c72a5007a820,0x282c1390933ca0,0x3c0a0b84430ca0,0x3c68228e00a440,0x28a03250e0bc40],[20491,6,2,24635,9,57,53,22,14,25,17,768,512,33,820,29,45,49,568,1336],[]),
(0x703d8e071cfc381c0000001df8,[0x194849c4408c00,0x1d0233da501020,0x20ed33c0511020,0x821850a3a4c0],[20515,30,26,24619,38,33,41,18,14,6,2,9,280,1280,21,1292,664,768,49],[0x16f7358a4a0e62906208011e061c0]),
(0x2c39c1cd9e4f8c09818c0c6000,[0x8aa31d2103d00,0x8881a4e103d40,0x1e70a08612540,0x50510cc702920,0x202b03caa49cc0],[20491,6,2,24619,24615,24611,22,14,24603,9,24595,25,17,1828,57,1684,53,1804,768,1692,512,948,45,41,33,49,37,820,1316],[]),
(0x1c0510150c26060053ac2760f0c,[0x9aa48dcc3aca0,0x31e06acc30a500,0x2cc90bd0069180,0x308343c2668160,0x31e65b40940c20,0x1ea405cc22cc0,0x35497ace4184a0,0x31c17acc940800,0x34441a0a95b1e0,0x2cc9231e168100],[20535,20531,20527,24635,53,49,45,1,9,13,5,41,57,17,21,37,33,29,25,168,556,1080,532,820,1292,304,920],[0x20394895a06e13d865341120380a,0x69310a76280f0b96243410e03902,0x69290c7531a27050f58010e03a08,0x29394806286e13d6643411203b00]),
(0x60560150c06060053ac2760f0c,[0x214c2196e0b400,0x29e75b444184a0,0x254f2b1a21ace0,0x196f0b94803080,0x254c2b86d13ce0,0x1d6d1254f2b060,0xdcb3a92d13ca0,0x358541126705e0,0x196e0918f42800],[20539,20535,20531,1332,1448,49,45,41,53,57,13,5,37,33,21,17,29,25,9,1,1076,1184,312,944,40],[]),
(0x250b05308c6060053ac256421e,[0x2cc52354e0a000,0x20664858f72da0,0x9ab3b8af1b120,0x380c091ab43cc0,0x214c039e122cc0,0x15c75a92f18440,0x1ca4196d23c20,0x316d120644bdc0,0x1cf429ab090c0,0xdeb3a54d130a0,0x11ab3380c0bd00],[20539,20535,20527,53,57,45,13,5,25,41,29,49,17,9,21,1,37,33,560,1068,272,1804],[]),
(0x1050b05308c6060053ac256421e,[0x642996d51c20,0x15c75a92f18440,0x10611196f531c0,0x58a401cf33480,0x446581cf51480,0x1dcd1158f1a920,0x31e26b8e61a120,0x25475b0af1b840,0x2c68105257a9c0],[20539,20527,20523,24631,1588,44,45,1208,41,57,1060,25,29,49,1,424,13,53,33,21,37,936,9,17,5,184,148,520,436,560,1796,1068],[]),
(0x60c309708c6060053ac276411c,[0x11ca4196d0b000,0x31677b44849060,0x4442996f53800,0x35667b02342480,0x31497b446190e0,0x4442a14f5b800,0x35487b02730c80,0x1dee189aa61520,0x3c4428c0951d60,0x3c23010a65a140,0x188e7858a401a0,0x82301d6e515e0,0x1667b88209500,0x82301d6f538a0],[20539,24579,24631,436,184,524,696,57,1,9,1552,37,304,29,21,49,33,936,41,13,1440,17,45,1444,148,1668,24623,8,25,5,808,920,1800,1796,53,1792,1068],[0x2f7358b4a8e80146231011005141,0x2f6b98b5250720ca6100110062a0]),
(0xa0c309608c6060053ac276411c,[0x29261b982694e0,0x2cc5429c403c20,0x82301d6f2b940,0x1d6c2b44e1bd20,0xc075b0a413d40,0x4442a14f5b800,0x214e2340f0b0c0,0x196d0302a43c80,0x11eb3214c0b400],[20539,20527,20523,1720,1576,57,45,41,37,33,49,17,13,53,9,5,29,25,21,1,400,1308,436,304,556,148],[]),
(0x180c309708c6060053ac276411c,[0x290532c2f71000,0x154f1240758dc0,0x394901d6f118a0,0x446291cb03d40,0x2ce04a843730a0,0x38603ac4f524a0,0x290b3148f0b800,0x82301d6e53ca0,0x2ce04a8ad10dc0,0x282200dcf590a0],[20539,20527,20523,24615,808,428,41,524,57,25,952,29,37,45,17,1068,33,13,5,53,676,148,28723,1,21,9,1820,556,1424],[]),
(0x1028d030a827060058873031d98,[0x38075a92f0b040,0x18953446090e0,0x2cce2090063c60,0x30ab3388a1bd00,0x312a58c2f72040,0x19e85346021ca0,0x2d496344f09000,0xce47b0a2538c0],[20539,20531,20527,20523,1708,680,45,176,1,41,44,49,57,29,21,768,25,53,5,920,37,33,556,17,13,9,1460,1060,676,428,552],[]),
(0x428c1150c2466006c93c010f1c,[0x4647254c6bce0,0x254c22ced09400,0x11cb381af0a920,0x214c2b8cf1b440,0x298d13dc039860,0x1ac23d275a820],[20539,20535,20531,1332,1456,816,53,1208,41,49,1060,57,25,948,29,37,1,17,168,45,33,9,21,684,5,13,532,1184,256,1336,1840,1796],[]),
(0x490861508e466006c12c09c31c,[0x254b3b40f23820,0x39e9534e620c20,0x290d138a71bcc0,0x1d6a4b80f23020,0x340c0bd2522960,0x25846942a30860,0x340c0b96a4bc80,0xd6a789a8330a0],[20539,20535,20531,20523,1456,312,41,936,29,49,812,57,53,45,13,156,33,21,37,5,1204,1,9,25,1060,17,552,412,24599,1208,1684,1544],[]),
(0x245109508e466006c93c09c30c,[0x30a37344b43cc0,0x1dc1601af48880,0x34ac58dc143cc0,0x35c75bc8861920,0x2d806bc864a1c0,0x5806a92758c80,0x96373cc041580],[20539,20535,20531,20527,24615,24611,57,53,24607,25,812,29,13,45,696,21,5,1,49,9,148,17,284,41,568,436,8,33,1564,1792,1668,28715,37,944],[]),
(0x942109508e466006893c09c31c,[0x340c0acee23d20,0x254d0302223ce0,0x340f0b1c722560,0x2c61310ac73540,0x1d6a4bc0d23020,0x10a77254b0bc00,0x58e481af21d60,0x292e3948f08800,0x3d4e3948308800,0x192e60d6243da0],[20539,20535,20527,24627,56,820,57,53,436,13,908,1,45,29,684,41,9,33,21,37,560,5,49,17,148,25,1080,1160,292,24619,1844],[]),
(0x1045109508e466006c93c09c30c,[0x2ce52382c52400,0x158a4386f32c40,0x1923589af63900,0x344b1a4c743d80,0x214d2b1ee188c0,0x302b3a0834bda0,0x1101601ae5bd20,0x2962780c4285c0,0x8c01b9e82b140,0x1eb3b82222920],[20539,20531,20527,24631,1336,57,49,45,9,29,1,13,37,41,33,53,5,21,17,25,1208,808,284,568,1428,1544,1828],[]),
(0x1085109508e466006c91c09c30c,[0x104d7058a38120,0x1d6a4b82f23000,0x110e681815bd20,0x24c16110e6bd60,0x2cef2200d0b120,0x5cd03d674a880,0x1d6f4a980205c0,0x14e600dc153c40],[20539,20531,20527,20511,812,156,45,1028,5,29,57,304,49,21,25,1284,13,41,552,53,17,33,9,1184,1,37,1060],[]),
(0x1421109508e466006c93c08c31c,[0x88538c0f531c0,0x110161d6f4b9a0,0x344b1a4c743d80,0x44952ce621400,0x5e75a92621400,0x21ee330ad1ac40,0x382c00d2a39480,0xc0c520e513dc0,0x35c163d2820ce0,0x10417254c03ce0,0x2c644058669520],[20539,20531,20511,24631,696,560,57,1428,49,29,412,21,45,44,17,13,41,5,25,816,53,1,152,37,33,9,256,1080,436,948,1824,1184],[]),
(0x108491910b241e006394c0c40d6,[0x386f1314922ce0,0x38020ad4d330a0,0x2cef2204d4b060,0x158a4380f32c20,0x1d6a4b86f23040,0x110e69d6f48d80,0x2dec1b9a249480,0xcc9291027a960],[20539,20531,20527,20511,812,412,45,1036,13,29,57,284,49,21,1292,25,1,33,41,1708,17,53,552,9,5,37,1184,1580,1820],[])]

set_option maxRecDepth 9999 in
private def da_15_13 : Ds := [
(0x1084a1910b241e006394c0c40d6,[0x20e66958908c00,0x1c8530af09cc0,0xc24009a53bd40,0x214c2b4cf08c00,0x1d6a4b86f23040,0xd8a4808f3a1a0,0x9837292623ce0],[20539,20531,20523,1456,1704,696,41,944,13,29,28,49,57,1,1208,45,21,33,37,1060,53,9,416,25,17,5,1820,48],[]),
(0x848a0950b24c6007887c038998,[0x292408d826b8e0,0x254c1340e3bc20,0x184d2a14f72c60,0x1c75a92f09440,0x18e56a14c1bc80,0x29ee208c7180a0,0x214b1bccd710a0,0x35e363889404c0,0x3d4c1102339400,0x11c733c68515a0],[20539,20535,20523,24627,57,41,53,5,25,49,45,21,1,17,9,29,13,33,37,180,412,816,1332,1700,1204,168,1336,1184,1280,640],[0x1ee6b16a4a0e62906208012006442,0xee2bd283316a6886120011606448]),
(0x114420950b24c6007087c0389d8,[0x38eb5304f09000,0x18037214c2ac80,0x254b3bc0d08c40,0xd8a41ccf225a0,0x15845a90f301c0,0x386c2ac8f408c0,0x254b3bc2d10c00,0x1ab3b92a0bd80,0x25c75b40f0a180,0x11ee1b0a7434c0],[20539,20531,20523,24631,312,816,57,41,560,49,17,1060,24615,33,1,37,168,29,21,45,53,13,9,25,5,40,812,268,540,944,1704],[]),
(0x94828910b24c6004887c038dd8,[0x15a2238e61a140,0x282600de269dc0,0x25c75bc0512020,0x39e35b4a030500,0x214b1bccd710a0,0x292d138ef09400,0x18ee2214f6b060],[20539,20535,20523,24627,680,2,180,57,53,5,33,944,13,21,49,45,41,25,29,17,37,9,412,808,392,1720,676,1664,1280,1076,168],[]),
(0x1220a8910b24c6005887c030dd8,[0x1d6a4b44e0b000,0xd856b8c743c80,0x4ac101cf4a960,0x18e85306f201a0,0x39e129d6349040,0x502601cd5bd20,0x19235b4ac78100,0x1d6d4a98203c20,0x3c6920907728a0,0x1cac184827a9c0],[20539,20531,20511,24631,57,49,29,17,45,25,1,41,21,9,37,53,33,13,5,560,568,1804,180,168,944,1300,1796,1172,268,392],[0x8f6b1cb524463946808011405282]),
(0x822a0552c2706006c931890e1c,[0x2907199c26b0a0,0x2907191a22bdc0,0x19c26a90f19ca0,0x4a07254f234e0,0x29ee0142638880,0x254b3b08f0b400,0x380d2254b3bc20,0x2460405ee63560,0x29ed11c64300a0,0x1cc23d270a960],[20539,20535,20523,24627,57,41,53,13,45,5,49,1,9,17,25,29,21,37,33,180,768,1700,272,1336,1824,1804,1712,796],[0x1ee6b16a4a0e6290620801220640a]),
(0x12128a4128e49e0043ac816431c,[0x352a5806c2a040,0x380c0a4cf41c80,0x254b3b0af19040,0xc0952cef2b440,0x30ae1206f5b520,0x39a93116f40580,0x2ced4b0af13860,0x38481916f61d20,0x352a5806813ca0,0x14c76882f52c00,0x214e0302f33480,0x14879cc520820,0x35e110c0c2ad40],[20535,24579,24635,952,1588,53,49,13,41,17,436,548,29,57,25,37,21,5,304,1820,1796,1296,180,184,1076,676,33],[]),
(0x2488a912b24e60058a3811c09e,[0x35835a900704c0,0x2163609a933dc0,0x11ca4344c1bcc0,0x1c75a92f2b420,0x344c191c732900,0x390133d83589a0,0x30c1401cf69160,0x29e63b44120060,0x11636290f301a0,0x1ca4b4ac7ac20,0x39ed12c6931500],[20539,20535,24627,24623,24619,57,53,13,5,41,33,21,49,37,9,1,17,45,1160,1332,25,812,808,1552,1664,560,1184,16,1804,312,1668,1720,652],[]),
(0x12088a912b24e60058a3811c09e,[0x2c8e6a4cf40180,0x1163629006bcc0,0x25a56380f5a020,0x10a63b44f50060,0x9e472907194c0,0x38020a0ab3b120,0x44b381cf2a920,0xd64789ae414c0,0x34e853061201e0,0x148e5246f100e0,0x38020bcac3ad20,0x1e80916a69d80,0x350a3006c7ac80,0x254c3ade508800,0x82828d27729e0,0x1cd4bd6761420,0x3c60134e652080],[20539,24579,824,440,1152,1304,1592,57,25,1060,13,49,5,16,41,652,37,53,952,1676,1,17,540,33,168,45,1428,560,1804,1796],[]),
(0x12148a112b24e60058a3811c0d6,[0x18ec135c342880,0x1cd495870bd60,0x292d38c2f28800,0xc22010ad3bd40,0x29073148f13460,0x4d3846f524a0,0x158a59da90bc00,0x35c36290123cc0,0x18ed1214f23860,0x344c1ac8f31500,0x192d7116f60900,0x1da953c0428c20,0x9ae1bcc542880,0xde269cc520140,0x29073148b1b440,0x46952ced018a0,0x4695080469ca0],[20535,24579,24635,952,1076,53,33,21,45,13,29,1,1160,37,9,292,57,41,5,564,180,48,816],[]),
(0x1948058308061e1843831863fc0,[0x88e48cad43160,0x4671298f039a0,0xc090a1ae13d80,0x31614bc48191a0,0x9e86b92118160,0x1ea638e3088c0,0x3c833ad8a69520,0x3c812b8eb520c0,0x3d664b883408a0,0x2d8f6a04419520],[20535,20531,24635,564,696,2,10,24591,17,53,49,136,25,33,29,37,13,5,21,41,45,57,560,1448,1460],[]),
(0x222c543800199100f0f6713300,[0x38491a1ac584e0,0x314e0202f29880,0x38491a1ac3bd60,0x394c4850d2bc80,0x19ac580ea13c60,0x312143ca7219c0,0x348228d4e0a400,0x3d61394686a5c0],[20539,20535,20531,1332,440,1064,49,52,25,41,768,33,57,692,17,53,29,1,9,184,37,13,5,45,21,1568],[]),
(0x602c5538001c1840f0b7940cc0,[0x9ca6248129900,0x9234314f218a0,0x9c530d0123d80,0x3148198a013c80,0x39643bd0d484c0,0x258b73cc4414e0,0x118a709e829860],[20539,20531,20515,20507,20491,1720,57,692,33,9,25,1204,49,21,41,45,536,53,13,5,48,37,1,29,136,17,1536,824,1064,1068,300,1444],[]),
(0x850c5538001e1860f0b39408c0,[0x19ac588ee0a800,0x9234314623ca0,0xcc50900f13980,0x244b2350f71540,0x21a651dc54bd60,0x100a620662bc40],[20539,20515,20507,20503,184,1172,57,25,1684,21,536,9,33,260,5,41,53,1568,13,49,29,37,1,1332,45,17,1072,1408,288,1052],[]),
(0x8d045538001e1860f0b3940cc0,[0x8ee6102831400,0x48b101ec30dc0,0x19ee3896c02020,0x186713c0463820,0xde57314020440,0x15cc53c4d22460,0x398b134ca08c00,0x39e61ac4d0a800,0x3c29015633b1a0],[20539,20507,20491,24631,692,2,24583,25,9,1032,33,41,5,21,916,57,37,568,17,29,49,53,45,13,648,1068,1208,668,1072,1324,296,136],[]),
(0x1805128515207e003cc339408c0,[0x5cc30cea00920,0x1617292f394c0,0x8e400dcf504a0,0x8ef0102e514c0,0x1c4952c0533dc0,0x9e853860218a0,0xdcd2bc8a10100],[20539,20507,20503,1688,56,916,21,308,1,57,9,1032,25,53,416,37,33,5,49,13,1208,45,29,17,41,1824,12,8,256],[]),
(0x1884128515207e003cc339408c0,[0x8e400dcf504a0,0x14cc720e458920,0x1c4952c2573cc0,0x15aa43c4b1b080,0x192a088ef035c0,0x1de602c254b1c0,0x3867118a403d40,0x1c8c701662a9e0],[20539,20507,20503,1688,180,1428,25,260,21,1,9,8,5,384,53,45,49,13,57,1208,37,140,41,17,288,1828,48,1672],[]),
(0x1920300c454a66608c808780c9c,[0x1d0a2898d71060,0x10c51246043da0,0x146e6ac4f3b080,0x1145720ef10060,0xdc62b5e741040,0x144b1bc88734e0,0xc0511d0a73c80,0xde8398aa6b040],[20539,20515,20503,20499,20495,20491,9,21,24631,57,33,184,45,37,1,41,25,24627,49,13,16,17,53,29,5,280,548,512],[]),
(0x15401054650b878013035060e1c,[0x38ec228c808800,0x392a4304f29860,0x140850c8f131c0,0x38ec228cf08800,0x1568609af1a920,0x8250214723dc0,0x194773c0c21420],[20539,20531,20507,20503,20491,1416,49,25,904,57,9,1080,21,37,440,45,29,1,1300,41,13,53,5,33,17,284,656,1796,680,1684],[]),
(0x54210d0650b878013035060e1e,[0x348b330ee01420,0x300f08ccb729a0,0x28cb73d8409400,0x38ec234cf0a000,0x30ee5982f6a400,0x1948611e1700a0,0x35c762ccf08c00,0x354663c030adc0,0x38ea3308d0a400,0x38ea33c8d0a000,0x19ee3b4890a000],[20539,20535,20531,20507,24623,2,24583,57,53,33,13,664,5,21,1080,25,45,37,17,9,41,49,29,1200,1076,1804,1580,1576,1180],[]),
(0x142108a70a10a487800fe061ac0,[0x8a171d2f1a800,0x8c36382f49000,0x96e0b06d3bc00,0x1a93984f62c20,0x306403c4171d20,0x24e613d8303820,0x28e26adc40a400,0x3d850900d488c0],[20539,20531,20511,20491,20483,24631,1,640,57,49,29,180,33,21,45,1080,25,9,53,41,1428,17,37,520,13,5,1168,24619,296,56,44,20,1840,1564,896],[0x6c72d4d79825220e910012005085]),
(0x4e016407410ac87800f4063e80,[0x34e91984f0ac00,0x8a34a9a473d80,0x9e30282771180,0x3962625af09460,0xa2685cf49980,0xc2e029af61c40,0x2462704c55b140,0x241a4ed7b840,0xca0685cf4ad80],[20539,20535,20531,20519,20495,20491,1,49,24607,45,696,29,25,53,21,156,57,17,41,5,28,9,37,13,24623,1708,24619,424,36899,24603,1796,1536,1580,1576],[]),
(0xe6130c3fd780780f330000000,[0x46a299e438800,0x14c33b42923c40,0x196419c4f0a000,0x15641b84f0b400,0x4e43386a03ca0,0x28e26adc40a400,0x140223cce38460],[20511,26,20503,18,20495,10,2,20487,5,57,45,24635,29,1048,33,41,1280,37,24631,49,1416,24615],[]),
(0xa18481442b0520b30c02760f0c,[0x3988309e959c00,0x10e15a9ec694c0,0x9a958de5720e0,0x1864385e9539a0,0x1c22539ed19920,0x3403239e60ad00,0x8c501de963960,0x31c4119e959c00,0x25846942a30860,0x1d0a135ee2ac60,0x184a01dee62d20],[20539,20535,20527,20511,20507,24627,25,29,45,24619,57,53,24615,49,24611,33,41,13,1,37,288,21,9,17,5,24599,24595,24591,952,1844,1836,1692,1688,24583,948,812,1828,1436],[0x1ee6b16a4a0e629062080124068c0])]

set_option maxRecDepth 9999 in
private def da_16_0 : Ds := [
(0x1fe07f83fc3fc7f9feffff0000000,[0x256f521c168180,0x467100c92a080],[58,54,50,46,42,38,34,36927,26,22,18,14,10,6,2,61,36895,29],[0x20e6290620820f7358b524000000ff,0x41ac5a9283bcc520c4103800200101,0x40c520c4103d8b5250773400400103,0x40c520c4103d6a4a0ee6b000600107,0x40c520c4103dcd62d4941c0080010f,0x3cc520c41041cd62d4941c0060011f,0x3cc520c41041cd62d4941c0040013f,0x3dac5a9283c1c6290620800020017f,0x418b52507734c520c4103c00400301,0x416a4a0e67b8a4188206b000a00303,0x40a4188207b94941ccd62c00c00307,0x416a4a0ee6b0c520c4103c00600701,0x414941ccd62ca4188207b800c00703,0x4128398af734831040c5a800e00707,0x41cd62d4941cc520c4103c00800f01,0x3dcd62d4941cc520c4104000601f01,0x3dcd62d4941cc520c4104000403f01,0x3dc629062081ac5a9283c000207f01,0x220f7358b524e6290620800000ff00]),
(0xc00003ffe001fc3f8fe7f7ffe00000,[0x14cf20c500b400,0x3da730c4509000,0x10c5080706bc40],[12351,32823,1596,46,42,38,34,30,1720,22,18,14,10,6,2,32795,25],[]),
(0xe00001fbf03f001f87e3f3f7ff8000,[0x158f20c500b400,0x48c28db013c00,0xda663c4509000],[16447,32827,700,18,14,10,6,2,1844,42,38,34,30,26,21,1464,1840],[0x3e0e6b16a4a0e62906208000a0803f]),
(0xf0003e000fc0fc1f87e3f3f7ff8000,[0x298f5a5103b4c0,0x28eb4a19033da0,0x1d2d4198f58140,0x1a0b49d886bd40],[20543,28731,1340,38,34,30,26,50,46,18,14,10,6,2,41,696,1836,32823],[0x3e0e6b16a4a0e62906208000c087c0]),
(0x8781e0000fc0fc1f87e3f3f7ff8000,[0x310f4aa0769960,0x256e540cd430e0,0x2da9629103bcc0,0x24ea321b05b980,0x18e5111cc42c00],[24639,24635,1724,50,46,42,34,30,26,18,14,10,6,2,53,696,1960,32807,61,1820,37],[0x41ee5250d61cc520c4102c010005c1,0x41ee62d4941cc520c4103401200cc1,0x3d7069cc55250c20c4103801001c41]),
(0xe0007c001fc1fc3f8fe7f7ffe00000,[0x14cf20c500b800,0x8c32141073c20,0x3dc730c4509000],[16447,28731,1468,42,38,34,30,50,1840,1720,2,6,10,14,18,22,32795,25],[]),
(0xf00001f80fdf03e007e3f3f7ff8000,[0xcaf5902c04040,0x1030008ab1b1e0,0xd865bc4509000],[20543,28723,46,1836,54,700,18,14,10,6,2,57,36907,38,34,21,30,26,1588],[]),
(0xf80000f807cf81f07c01f1f3effc00,[0x97053d8018480,0x116f50c500b000,0x46c1016f51480,0xc2c2096f04140,0x30a352c4e0b400],[24639,28731,54,1588,46,42,34,30,26,22,14,10,6,2,1212,1832,17,32787,57,49],[0x3e0e6b16a4a0e62906208000e0801f]),
(0xf0003c001fc1fc3f8fe7f7ffe00000,[0x14cf20c500b800,0x14ce20c500bc00,0x18e5111cc42c00],[20543,24635,1340,38,34,30,46,50,1720,22,18,14,10,6,2,32795,25],[]),
(0xf8001e00f000fc1f87e3f3f7ff8000,[0x830010ad7b860,0xca0235ee14020,0x246bdc628860],[24639,24635,54,1588,46,42,34,30,26,18,14,10,6,2,700,57,36903,21,61],[]),
(0xfc0000f807c07cf03c1e01f3effc00,[0x114f48c500ac00,0x88b185504bc00,0x12f5848a13060,0x2a015a48d13860,0x2de91a85009000],[24623,42,38,28735,1828,54,50,2,6,10,14,57,572,17,61,30,26,22,1940],[]),
(0xc780e0070000fc1f87e3f3f7ff8000,[0x10a010c306bdc0,0xca0235ee14020,0x39e61b44509000],[20539,54,28735,1204,34,30,26,46,42,18,14,10,6,2,700,21,36915,1960],[]),
(0x1fc070fb87f87c00000001f3effc00,[0x2d225402821c60,0x1cd02a1ab629c0,0x88b185504bc00,0x18e5111cc42c00],[20527,42,38,28707,30,26,22,54,50,36923,45,14,10,6,2,1968,1852,32787,57,61],[]),
(0x3f80c1fe0fc0000007e3f3f7ff8000,[0x20d03a5ab531c0,0x148c10d700bc00,0xca0131f022c20,0x18e5111cc42c00],[16435,46,32831,1324,38,34,30,26,54,1972,1852,684,18,14,10,6,2],[]),
(0x3fe0ff87fc7fcffbffff000000000,[0x18e02a05019020,0x110938c4609400],[32803,30,26,22,18,14,10,6,2,41023,58,54,50,46,42,38,33],[0x41ee6b16a4a0e629062080000001ff]),
(0x607ffe000000001f87e3f3f7ff8000,[0x148d10d900b800,0x35c61b04509000,0x2da683d89428e0],[12343,50,32815,42,38,34,30,26,18,14,10,6,2,688,1976,21,36923],[]),
(0x9801800107ef800ffc01f1f3effc00,[0xdcc13d5009000,0xd4f111d00b000,0x250e69cb05bcc0,0x46553dcc11000,0x94f090101b980,0x1d285be0e315a0],[16447,16443,32823,568,14,10,6,2,34,30,26,22,1212,1324,17,37,1464,32819],[]),
(0x9c018001f8207cf003e1f1f3effc00,[0x11ae10d700bc00,0x116f10c30039a0,0xd6f111d00b400,0x3d656b84408c00,0x1ee22e030b440],[16443,20543,28719,1084,30,26,22,38,14,10,6,2,568,1588,33,17,1708,1444],[]),
(0x91c18001f8207f8003e1f1f3effc00,[0x103000dae7ac40,0x16083b9864ad40,0x88b7b9a104060,0xd6f1048d74000,0x192b4160a3b1c0,0x18e5111cc42c00],[16443,24639,24623,1340,38,34,26,22,940,14,10,6,2,568,1588,41,32823,17],[]),
(0x93c18001f8207f0003e1f1f3effc00,[0x81008c8b7b9a0,0x10101046d73d60,0xc4f58490035c0,0xdcd13d7009000,0x2de56b84408c00],[16443,20527,28735,1340,38,1708,1588,568,14,10,6,2,49,41,17,30,26,22,32803,1956],[]),
(0x903f800107ef82007c01f1f3effc00,[0x1cb0325ae7ad00,0x106e129700b000,0x20cb4960d73ce0,0x1caf5c1ae424c0,0x18e5111cc42c00,0x87052d8e09000],[16443,16431,32831,1340,1708,1588,1208,34,30,26,22,49,14,10,6,32787,2],[]),
(0x9e018000c3f3c00781ef0f01e7bfc0,[0x3a004a04a0ac60,0x19ae3954f5c080,0x3a045a8c92a0e0,0xc30025ee62040,0x392f4104b0a800],[16443,24639,28719,42,1192,34,26,22,18,952,1588,37,1724,10,6,2,45,13,32783],[]),
(0x1c01c00178087c0f83fe01f3effc00,[0xc8013d300b9a0,0xd2f111d00b400,0x3d256b84408c00,0x196f539882c0e0,0x19503bd6e2a180],[16447,16443,28727,1336,1192,1596,1084,30,26,22,61,14,10,6,2,33,32787,17,41,49,1460,1208,1708],[]),
(0xa60160043c003d87e1ef0f01e7bfc0,[0xd3043dc00b440,0xd0f489b00b800,0x1cb02196c539e0,0xd0f135d00a400,0x40d709241bd00,0x1d455ba0f610c0],[20543,20539,28727,952,26,22,18,42,34,10,6,2,444,1568,29,13,1204,1704,53],[]),
(0xa0e1600403ce01f87e00f0f1e7bfc0,[0xc300094e5b1e0,0x44b1b1f003940,0x21ae3c0892bcc0,0x15ac4ba0831c80,0x21263b5cf240a0,0x18e5111cc42c00,0x2dd01a82203d80],[20539,24639,24627,1212,34,30,42,22,18,10,6,2,440,1704,1456,13,1552,32795,45,1952],[]),
(0xa01f60043c0c0187e1ef0f01e7bfc0,[0x9cd08d3043000,0x196e51c8f640a0,0xc300092c6b900,0x15ec5b946240e0,0x14f07b16e31140,0x18e5111cc42c00,0x80808d2d73200],[20539,20531,28735,1212,34,1456,42,26,22,18,10,6,2,1704,952,1952,37,32783],[]),
(0xa6016000f833800f83e1f1f3effc00,[0xdcd13d9009000,0x104f60c30039a0,0x10411b5cf64000,0xd8f111d00b400,0x3d856b84408c00],[20543,20539,28727,952,26,22,42,34,14,10,6,2,32787,29,1200,1568,1704,17,1460,956,61,57],[]),
(0x8f01c0019c063cc781e0f70e07bfc0,[0xc100a1e76b840,0x1dc2440090a860,0x156e619504bc80,0x25cc5408831ca0,0x9103bdc01b420,0x394f480c821ca0],[20539,24639,28727,824,22,18,46,38,30,10,6,2,1060,1308,41,32783,32819,1080,1724,1964],[]),
(0xa1c16000f83c000f83e1f1f3effc00,[0x10411b5d063c00,0x1061131ee041a0,0x5ec139a324000,0x192c441ca3aca0,0x18e5111cc42c00],[20539,24639,24627,1212,34,42,1468,26,22,14,10,6,2,1208,568,17,1704,1556,1460,944,49,61],[]),
(0x83e1c0019c063cc7b1f8f00007bfc0,[0x8ef40c0e0c1a0,0x260e628af22cc0,0x46e6891003ce0,0x196763a09228a0,0x1e024380519820,0x18902b98752120,0x10f385ae19040],[20539,24611,30,28735,796,22,18,46,38,10,6,2,25,1336,1708,33,1596,1040,32783],[])]

set_option maxRecDepth 9999 in
private def da_16_1 : Ds := [
(0x93c1300478207f0003e1f1f3effc00,[0x861235d003d60,0x10300086f73560,0x46d73d6224000,0x116f0880d74060,0x2de56b84408c00],[20539,20527,28735,1596,1708,1332,38,30,26,22,14,10,6,2,568,17,1068,61,1956],[]),
(0x3801980238007c0ffc01f1f3effc00,[0xd4f111b00b800,0xd4f111d00b400,0x3d507346208080,0x18e5111cc42c00,0x90105ca7b460],[16447,20539,24631,1464,1324,1212,34,26,22,956,53,61,14,10,6,2,29,32787,49,17,1588],[]),
(0x3301b0021c003c07b1f8f70e07bfc0,[0xd0e13cf00b400,0x90f38c2e041a0,0x25cc329702bc80,0x194e4adec2c080,0xc0e6850f140e0,0x29cc8256f310a0,0x18e5111cc42c00,0x1a71ba0143c40],[20543,20539,24631,1464,1068,30,38,1340,22,18,10,6,2,1564,49,824,1072,13,1700,32783,53],[]),
(0x30c1b00078007fc003e1f1f3effc00,[0xd6f111d00b400,0x3d7000861235c0,0x10620adf0039a0,0x35d05bc2019040,0x35cf20c500ac00,0x35e1320eb010a0],[20543,20539,24631,1080,30,1460,2,6,10,14,38,22,1340,32787,25,41,17,812],[]),
(0x1e01980238107c0f9c01f1f3effc00,[0x11500bdc013460,0xd4f111d00b400,0x4801b5d013d40,0x11c21b60f50020,0xa001848a7b5c0,0x18e5111cc42c00],[20543,20539,24631,1464,1324,1596,34,2,6,10,14,26,22,956,29,1204,17,32787],[]),
(0xa00f70047000e01f87e3f3f7ff8000,[0x1d8f341285b940,0x102f10e0e680a0,0x8040b9ac2c060,0x29ec5a5103b4c0,0x1dee5b20a424c0,0x35d01944f09000,0x100f141a11b8a0,0x18e5111cc42c00,0x1d6e531f0424c0],[24639,24635,24631,1080,30,26,42,38,18,14,6,2,700,1536,308,1700,1816,1456,49],[]),
(0x8f01038780063cc781e0f70e07bfc0,[0x4f043dc013460,0x90f38c106b820,0x152d53e0c32c80,0x316f4c08a338a0,0x9ae185103bc00,0x390f3ac4a0a400,0x29ac824a732080],[24639,24635,24631,1592,46,38,30,22,18,10,6,2,1060,1308,1680,33,820,32783,53,13,1596],[]),
(0x91c1380438207f8003e1f1f3effc00,[0xc4122df0039a0,0x1060135cf0c160,0x9b00b9e01ac80,0x468209ee02da0,0xd6f111d00b400,0x5ac239e302c40],[24639,24635,24631,1592,38,34,1332,26,22,14,10,6,2,940,1428,17,568,61,1696,57,45,1596],[]),
(0x380198023c03c007fe00f0f1e7bfc0,[0x18a93adf043880,0x31e36c00812420,0x3d8e690490a000,0x18b05bce44b900,0x18907ad0e494e0],[16447,20539,28727,1464,444,10,6,2,34,26,22,18,13,1568,37,1200,32799,49,440],[]),
(0x3301b0007c01c33801e0f0f1e7bfc0,[0x190f3a5ca2c080,0x190f3949053920,0x14f043d4433920,0x96f0b5d01b000,0x3067411e1680c0,0x110a2bcee34120],[20543,20539,24627,1328,38,1700,2,6,10,30,1080,41,22,18,49,444,33,1564,32795,1852],[]),
(0x2e01e00043c03d781e00ff01e7bfc0,[0x1d2f335d02b080,0xc415b94f44000,0x1c902a5ec734c0,0xd4e13d100ac00,0xc105b94243c20,0x90f0adca1c000,0x18e5111cc42c00],[20543,20539,28727,1080,1568,1456,26,22,18,10,6,2,1208,53,41,1316,952,45,1964,1704,29,32783,1724,1468,1192,37],[]),
(0x7801e00007c07df07c01f1f3effc00,[0x20b031d8f6b920,0x103000c4f53960,0x1070009eb72820,0x24f0735ec31500,0x18e5111cc42c00],[20543,58,32771,32823,50,1456,42,34,30,26,22,1208,45,14,10,6,2,53,568,1704],[]),
(0xc01e7804c033c00781ef0f01e7bfc0,[0x196e51db02bc80,0x19505b9ed390a0,0x18b022dca3bda0,0x11ee534cb3a0a0,0x15475ba0f311a0,0xc101052d63900],[20535,24635,28735,1596,1460,42,34,1192,26,22,18,37,952,49,29,57,10,2,61,436],[]),
(0x8781e00031c31d9c670070771c1df8,[0x1470225e8639a0,0x2dca3bcd008800,0x110f4958e6c060,0x1a003b96812420,0xf033dcb0a840,0x22034b9a729880,0x56e508103bcc0,0x38050a5e719880,0x31cf434b01a480],[24639,24635,28727,50,1456,42,34,26,2,6,18,14,928,1176,696,29,32779,700,1960],[]),
(0x860fe00031c31d9c670c0c071c1df8,[0x25cd44062204a0,0x1d4e3400f12c20,0x1470235cf4b100,0x80b0c0c83a540,0x11ae615104bc60,0xdb0639e9220a0,0x39274184408c00,0x4c938a0b72800,0x1c4f0994083960],[24635,24615,34,28735,288,6,2,50,42,26,18,14,1456,37,1704,45,9,700,61,32799,952],[]),
(0x6061780003cf00781e00f0f1e7bfc0,[0xd8f129d00ac00,0x3d9000c4a72c20,0x15ed3920e41920,0x1d104b9a623ca0,0x3e035a8490a000,0x188a2bdae49d00],[20543,24635,24627,1212,34,1440,42,26,18,10,6,2,37,45,1704,32783,1460,1552,956,696,1852,13],[]),
(0x40f1f00001c780f003e1f1f3e39c00,[0x48013c705b980,0x16076b94430d00,0x354548d0c3acc0,0x86f22dd00b000,0x26057b4ec52d00,0x2127539af2c0c0,0x86f200305b980],[24639,24635,24631,1588,46,38,1324,30,22,14,6,2,49,532,780,1572,57,17,564,25,53,1080,556],[]),
(0x38019c021c01c007fe00f0f1e7bfc0,[0x83000dae53d80,0x18f0439242bd60,0x36037b04702420,0x25ec22da6414e0,0x14c722dee4c100],[16447,24635,24631,1464,444,10,6,2,34,30,1212,37,22,18,13,32811,1456,32795,49,45,41],[]),
(0x3c018e020e00e003bf1f8070e39df8,[0x2df01a1c621ca0,0x360063d4809c40,0x208d1c1eb314e0,0x36097b04809c00,0x18e5111cc42c00,0x242b031cd50a00],[20543,24635,24631,1464,316,6,2,38,30,26,18,14,1076,1072,1560,33,49,32791,1920,53,1324,21],[]),
(0x28e19c021c200207f000f0f1e7bfc0,[0x2ca733c9043920,0x360a7b0491a020,0x11ab6150a480e0,0x24cd2218582ce0],[16435,24639,1852,1200,34,30,1692,22,18,824,432,10,6,57,2,37,32815,13,53,1296],[]),
(0x3c01cc011c01c00781ff00f1e7bfc0,[0xd8e13d300b400,0x14f04396f510c0,0x1dcb3214f2c080,0x1d6f520cc240a0,0x3067411e1680c0,0x5ae1a5f003040,0x208c3354f5c0e0],[20543,24635,24631,1336,1576,30,1072,22,18,10,6,2,33,53,32783,1084,1196,1972,1692,1192,32795,49,45,1328],[]),
(0x3981d8010e00e00380ec7c771c1df8,[0x1c4b0a9ae34180,0x248c2b54f5c100,0x29a56410749960,0x98e3bcd00b400,0x150a4b96f24060,0x35405c1883a4c0,0x1ae63cc90a040,0x4cf38a0c73400],[24639,24635,24631,1336,34,1204,26,18,14,6,2,936,1432,1972,1568,49,45,1708,700,53,41,316,952,1212,940],[]),
(0x3861d8003c030007f800f0f1e7bfc0,[0x39835400511020,0x360a7b0491a020,0x29ec1882e6c000,0x25055c0cd230e0,0x31cd5204509000,0x24af234ec42e00,0x44e6a9f003060,0x24cc3a16f240a0],[20531,24639,688,18,1296,1212,34,26,10,6,2,21,41,32783,49,1696,696,24635,13,1952],[]),
(0x2f01cc011c01c10781e700f1e7bfc0,[0x26006b04819c20,0xd2113d906b800,0x18ef4396a240a0,0x2cac3354f3c100,0x10ef4396a2a4c0,0x312b8354240ce0,0x194f2adc881c80,0x25ae6284809c00],[24639,24635,24631,1336,30,1076,22,18,10,6,2,33,1180,49,1468,1692,1576,32783,1828,1708,1832,13,37],[]),
(0x3e01780403c3c0781e00f0f1e7bfc0,[0x81008d4e63d60,0x1d2f439a62c080,0x352f4408b3a8c0,0xc100b1eb129c0,0x56e53d9018800,0x18903b5c87a4a0,0x2124834cb2a8e0,0x152e43ced32880],[24639,24635,28727,1592,42,1460,34,26,22,18,10,6,2,1200,45,1704,37,444,1568,952],[]),
(0x7c01f0007807800f83e1f1f3effc00,[0x81008c8e63da0,0x810091cd7b060,0x11d0035e113060,0x2d484c0ad330e0,0x4851880d7b1c0],[24639,58,28727,50,1456,42,38,30,26,22,14,10,6,2,1080,17,572,53],[]),
(0xa0e07c0703ce00380e00f0f1e7bfc0,[0x94e58c0f64020,0x99003dca1ac20,0x24e5441ab228c0,0x4471816c539e0,0x82a1b1f003960,0x1d04824cf6aca0],[24639,24627,1724,1456,42,34,30,22,18,10,6,2,1192,37,1844,45,1552,440,49,1576,13,57],[]),
(0x3300b38383c03c38301800f1e7bfc0,[0x29d00246112de0,0x94e1ade90c000,0x86a0bd7003920,0x96f185504b800,0x35e1320eb010a0],[20543,20523,38,24623,1724,1844,2,6,10,30,22,18,804,25,41,1068,32783,61,45,13],[]),
(0x38e1638403ce01c07000f0f1e7bfc0,[0x2d835400611420,0xc300096e53d80,0x15b0218eb4a900,0x34af240e64ad00,0x25053c1af33880,0x2dc36284509000,0x14cc6c1495a080,0x316e5006511020,0x96e53d800c060],[24627,24623,42,28735,1724,34,30,22,18,10,6,2,816,45,1208,1820,444,25,1556,49,53],[0x35907b96a4a0e62906208001401c70])]

set_option maxRecDepth 9999 in
private def da_16_2 : Ds := [
(0xa600678703c3c1806000f0f1e7bfc0,[0x2de15400719840,0x154d5a5e7240c0,0x1435bd8409440,0x14903992f6a900,0x19e93920b6a8a0],[20543,20527,42,28723,1724,1844,2,6,10,34,26,22,18,936,61,13,29,32783,1824,49,37],[]),
(0x7e01f80003c03c079e0f0f01e7bfc0,[0x29234400d13020,0x2e046b0e92a8c0,0x18b021daf63960,0xc2a0410f4b840,0x46b1012e53d00,0x29c34244c0ac00,0x81008d2f53900,0x6b1114f43920,0x10ab81daf638c0],[28735,58,28727,50,46,38,34,26,22,18,10,6,2,1324,952,53,41,440,61],[0x41ac72d4629062081283bc01401f01,0x41ac3148e5a9283bc6208001403b10,0x41ee6b16a4a0e62906208001603f00]),
(0x998001f8f1cf1d83e0e383871c0000,[0x2080bce511120,0x120028ded0ac40,0x3c2c100881a4a0,0x4e533e0902040,0x354f5c06c2b880,0x160478c4d0b000,0x8277820540d20],[24639,24599,18,14,24587,6,2,26,50,42,34,1432,9,936,21,640,32823,61,45,29,57,53,28719,37,1724],[]),
(0x701fc079c01c03801e0f0f01e7bfc0,[0x356564083308e0,0x29234400f13820,0xc2d1400a5a580,0x31a082c4609c60,0x35c35b04509000,0x464101a862960],[24631,50,46,28687,10,6,2,58,38,34,26,22,18,32799,53,1336,13,32831,29,41],[0x358b83dca4a0e6290620800160380f]),
(0x453128c6000de243cc00787c039df8,[0xde9410cd2a960,0x186e23d285c0a0,0x94e09ded04180,0x2a0c69c4408c00,0x9ed61c0e54020,0x148e6ae034a0c0,0x190e2160d48d60,0x356a4c06521900,0x360951d0118880,0x20a332db023d20],[20535,24639,22,14,6,2,17,29,41,308,1456,37,952,1208,1952,1292,53,33,1828],[]),
(0x43c128c6000de243cc087073039df8,[0x24cd2bd0b23860,0x39af3c00509840,0x82f3a9d003580,0x116d4a8af44060,0x209019d6a334a0,0x8100a9c77b580,0x20d0b94f130e0,0x186e21d2d820a0,0x10aa48e0b419a0],[20535,24639,22,14,6,2,25,29,57,17,824,308,1456,796,1812,49,1956,928,9],[]),
(0x478121c60007e303b8038070e39df8,[0x20a9239b03acc0,0x14ea40e066ac80,0x2ce443cce1c0a0,0x3dae5400408c40,0x146622daf3a900],[20535,24639,1852,24619,1080,30,26,18,14,6,2,308,33,28719,1976,1192,41,21,700,1292,37,9,1176,61,1580],[]),
(0x1300380700043d381e00f701e7bfc0,[0xd0e12db00a800,0x39ac83c82300a0,0x18e5111cc42c00],[16447,16443,16439,28723,1076,1184,1464,940,53,444,61,10,6,57,2,37,49,13,22,18,25,29,32795,952,45,41],[]),
(0xc10e380700051d5c17047b881c1df8,[0x3a063b44509000,0x96d0a1d0028c0,0x25d03bda32b080,0x11301b9e72b580,0x147021ded63920,0x20a720265b440,0x1dc91b581200a0,0x216d518500bc00],[20539,20535,24607,28735,828,18,14,32791,6,2,9,284,41,1204,1464,1456,896,61,1592,1060,1576,49,1836],[]),
(0x453148c4181c633010e0787c039df8,[0x206523d2d32d40,0x8103bdac5b820,0x188e1bd28540a0,0x8105b9af0b0e0,0x9ed61c3003960,0xc8b4a0e6815a0,0x19ae216034a140,0x320b73c4609400,0x11261c147434a0,0x254d31d051b880,0x2daf3a04408c00,0x208f4aa0d28cc0,0x386f4b147300a0],[24639,24635,24631,22,2,6,14,540,17,556,1420,45,816,1440,53,1468,49,308,1952,1336,1208],[]),
(0x4cc160c46011e0f000f98070e39df8,[0x10ab33d4819da0,0x570039ac13d20,0x20a433d501b8e0,0x28d02ad0923460,0x98d72c2f4c000,0x150d3a48c538c0,0xd27690d02ad40,0x190d3a48e540a0,0x39af4c00611420,0x10cb28e0851da0],[24639,24635,24631,30,2,6,14,22,37,25,572,824,1420,1812,1448,308,49,45,1444,1580,1828],[]),
(0x540f483c30141e60471c03871c1df8,[0x36084ac4509000,0x410408cb3b540,0x31ae5bd3021460,0x28ed3402f43840,0x3a097b0a619c80,0x212a59db008800,0x8104296669c20,0x4ed32d5040800,0x25eb7358524060,0xc862adc9635e0,0x8100a0ed32d40],[24631,24623,24615,28735,26,956,18,14,6,2,292,9,1152,1560,1456,1832,1332,1068,700,45,1952,1336],[]),
(0x8b01407cc0103f800e0f0701e7bfc0,[0x2e007b44619420,0xd4f125b00a000,0xc10089696a1e0,0x29636a05009c00,0x29696a02710060],[20543,20535,20527,28723,1332,936,22,18,10,6,2,1212,28687,13,49,1572,928,32795,1052,29,940],[]),
(0x33060c6c001e043ec08707c039df8,[0x2a0c69c4408c00,0x81079d8a0b5c0,0x31ae53ce20c000,0x1df06b0400b940,0x54e031b03bc40,0x18e5111cc42c00,0x82a71ded64000],[20543,20539,20535,24627,820,22,14,564,57,6,2,25,61,53,32779,49,17,1676,1292,1208,41,9,1468,1080,24607,29,1212],[]),
(0x2b06186c003c007f800f071e3bdc0,[0x9d00282d1bd80,0x82a73c6d64000,0x1d702b88933d00,0x830029c37b580,0x1d46825af22ca0,0x260543ccc5b8e0,0x82f1b58a041c0,0x18e5111cc42c00,0x11e829a075b520],[20543,20539,20535,24627,948,820,6,2,32779,53,408,700,61,57,25,1208,37,21,1300,13,33,1448,17,49,45,9,524,28707],[]),
(0x14c060c66001e003bc198070e39df8,[0x21a72387033ca0,0x360a7244609400,0x9f00258e0b540,0x3067411e1680c0,0x80c6a9d00bd20],[20543,20539,20535,24627,820,22,30,1072,53,61,14,6,2,17,57,32779,33,49,25,41,37,9,1172,572,1292,1564,1080,1324,1812],[]),
(0x12c06606c0036003e3027074e3e1f8,[0x35905384079420,0x3e0a7344408c00,0x29d02bd8013420,0x54e115ec041a0,0x4432bdaa031c0,0x3e0c6b84408c00,0x31aa794500b800],[20543,20539,20535,24627,948,696,14,572,6,2,17,53,32779,21,57,61,49,41,1308,1208,37,1804,9,33,1080],[]),
(0xc2066186300cc007f800f0c1e7bfc0,[0x3d0c4adc4314e0,0x1ca0b5881c040,0x2de8291303a8c0,0x24b0239ed320e0,0xd8d1400f72820,0x3a0d6206709800,0x1588790ea34160,0x2dc53bd1033120,0x188e2a60b43ce0,0x60c6806e12140],[24639,24635,26,2,18,10,21,53,41,57,1680,33,1816,944,680,444,1024,1928,1324,1828,1560,1296,160,1332,1592],[]),
(0x3c033061814614390f18073039df8,[0x82d61df003920,0x11701b4ce53d00,0x5e7131ae04120,0x2c702314f338a0,0x248251de669600,0x29c66ac8f18100],[20543,20539,20535,24627,1332,952,22,796,61,53,14,6,2,17,25,1172,37,568,57,1696,32779,33,1840,28719,29,1204,1964,1960],[]),
(0x1a0036063010e10380e38f80e39df8,[0x14ef538cb24060,0x3067411e1680c0,0x10ee32df01a8a0,0x25d06344878020],[16447,20539,20535,24627,1332,1064,956,26,57,53,1176,61,696,18,49,14,37,29,1,21,6,32779,2,33,9,1068],[]),
(0x19803c066010e10380e38470fc1df8,[0x5ac13cce04120,0x35ea7408228460,0x8cf0a5d06b000,0x31af7245009800,0x18e5111cc42c00,0xe0d5a9c7220a0],[20543,20539,20535,24627,1332,1192,18,14,696,37,49,6,2,21,32779,57,61,25,808,9,1084,1804,1568,1932,1180,1580,1676,1456,1564,920],[]),
(0xc20636063014c10781f300c1e7bfc0,[0x10cd3b94b2bd00,0x14cd3b94b24100,0x3cac2256a340e0,0x1d48798b05a480,0xa001a5cc0bda0,0x29735901a040,0x2ce87b9502b080,0x114e7a20729960,0x21ee52da621ca0,0x1ca922a0b321e0],[24639,24635,26,2,18,10,33,29,696,1836,1560,61,1192,1024,444,692,1680,1204,1840,1176,932,1332,928],[]),
(0x880f58040e201e600703f3f7ff8000,[0x11cb28c4f0b000,0x88a2b5d002c20,0x39a55400709840,0x11cb28c500b000,0x3d4b3a2066b120,0x19ae4b20f3a140,0x46a2400b71440,0x3e065b1a549100],[24639,24635,34,2,6,14,18,26,61,1972,1816,952,1932,21,688,1548,49,1196,57,1668],[]),
(0x4ac11e0401fc007c13038180e39df8,[0x82f525d002160,0x5ea1393003160,0x1c881a4af6c0c0,0x8287256c53c00,0x29897205009400,0x19e53b59022460,0x25c87a81058820,0x25d00a1e012960,0x1468228f0339a0,0x40a7b92313160,0x1cc3835892a080],[24639,24635,24627,24619,14,6,2,28683,956,696,1180,672,1300,1832,21,1956,45,1176,9,928,33,944],[]),
(0x1f128c498246243cc087870039df8,[0x4f003d8a135c0,0x10a33353041d60,0x207023ccd4a960,0x354f3c00311020,0x148c1ba0b324e0,0x1dac5144408c00,0x29d0635e209c00],[20511,24639,1468,1212,1692,1572,22,14,6,2,816,25,32779,916,1964,1952,45,28691,1852,1972,908,1292,1556],[]),
(0x560136040e2b020387007f80e39df8,[0x39887c00511020,0x1cad2297033d20,0x14ec339eb24060,0x410539ac13d00,0x1cad21a034bd60,0x18e5111cc42c00],[20543,24635,24627,24619,1464,1068,26,956,18,14,6,2,41,21,28695,49,37,1304,1192,1060,9,32779,53,1548,1824,1960,1460],[]),
(0x538136040e2b020387107380e39df8,[0x32087b94511020,0x21ae5400711820,0x21ea7359008800,0x15091916e330e0,0x398b7c0a218480,0x24e333d70228a0,0x1a0a5a504694e0,0x3dc362601200a0],[24639,24635,24627,24619,26,936,18,14,6,2,1048,1212,33,29,1440,49,53,1316,688,1548,1340,41,9,21,1836,28727,1304,1464],[])]

set_option maxRecDepth 9999 in
private def da_16_3 : Ds := [
(0x19805c0780023c07a60700f607bfc0,[0x8604b8f00bd40,0xd4f3b52204020,0x5c91bd4d14000,0x5e219dc96c000,0x82f525c71c000,0x18e5111cc42c00],[20543,20539,20535,24619,1084,1184,18,10,6,2,33,28687,49,13,820,1052,21,1596,920,37,696,29,1448,1060,61],[]),
(0x2198819fc000000781ef0f0061b300,[0x2daa2b89033ce0,0x4481bd904b400,0x21ac1240e1c020,0x18e5111cc42c00,0xa036380749900],[16435,24639,1852,1720,1456,42,1192,34,26,18,37,948,29,408,5,2,24599,13,144,10],[]),
(0x115870c76001e02000fe0070638dd8,[0x9415b92701580,0xcaa3a5025c080,0x1de553890430c0,0x29a81bcb0224c0,0x204a2996e1c0e0,0x15e723950434c0,0x29a7240af1a4c0,0x1183424f053d60],[20527,24639,684,276,1340,2,32775,29,13,9,45,21,41,952,564,1084,17,33,556,49,24635,1164,1564,1080,1408,1812,1936,268],[]),
(0x1ac05e0730041c03c30071870c1df8,[0x1c4b0b10f540c0,0x202b125503b4c0,0x11301b96d2bd80,0x8ce43d5001c20,0x25443416829d80,0x390f5341011420,0x8a70054d438c0,0x2a077184c09400,0x158d5c06622920,0x2a00338e513020,0x3104341674a8a0,0x35e87404408c00],[24639,24635,24631,24627,14,6,2,28683,49,1076,37,1184,29,1564,1336,25,672,956,1968,41,45,1700,696,1812,768],[]),
(0x27807605b020c007a60300f1e7bfc0,[0x35c37c00411420,0xc300098d4b940,0xc30009e96a9c0,0x2ccd3bd102a880,0x31a3724500a000,0x8697281063c20,0x18f0a9c911860,0x29ac7a4411ac00,0x116c2b8ef33500],[24639,24635,24631,24627,26,944,18,2,6,10,436,1076,1460,1060,33,1448,1824,1072,1340,1196,1592,13,1444],[]),
(0x4f01c38003de03c001e0f70e07bfc0,[0xd8e5a1e20c000,0x3d636400511820,0x83000d0c72ce0,0x444181875a1e0,0x320d7aca220cc0,0x2de361c4509000,0x352c54087320a0],[24639,24627,46,28731,1708,38,30,1076,22,18,10,6,2,828,49,13,1308,33,53,1692,1940,1976],[]),
(0xb00f0e018e1f03e000e073871c1df8,[0x29ee4c0672a080,0x34cc3c0080bc40,0x34300090c3acc0,0x21cd31c4a0a400,0x320d72c4509000,0x20b0b5c861c40,0xe0f7112b2b140,0x3d2d540c5410e0,0x1dcd8204902820,0x416a6388128860],[24635,28735,1724,1336,38,46,30,26,18,14,6,2,1588,1060,9,61,33,49],[]),
(0xb00e3e078e0700e000e073871c1df8,[0x260353d872a080,0x28125ab330e0,0x20ed3400a12420,0x29cf5a4b023060,0x398d5c04409400,0x8070c1ac42cc0],[24627,46,24619,38,28735,30,26,18,14,6,2,300,1060,41,9,61,1324,21,1844,1304,57,33],[]),
(0x8f00c07e7c1803000e0700f1e7bfc0,[0x98d5a9f008c00,0xc100892b6b140,0x25835a84809c00,0x158e5990f3c080],[20531,46,24639,28715,38,1060,30,22,18,10,6,2,428,13,1828,33,1068,1972,1844],[]),
(0x4c71c0387018e31c00e073f7ff8000,[0x15b01904a0a400,0x34291008b2b060,0x34ab20c4a0a400,0x2923839a821ca0,0x346c2400a0a440,0x18e0435e95a980,0x40c5435cb53120,0x31ed82c470a000,0x25cd828862a060],[24631,28735,1852,1588,46,38,2,6,30,26,18,14,696,9,49,41,57,21,61,1700],[]),
(0x7e01f80fc01fc3f8fe0f0f1e00000,[0x18a32400912020,0x20d105e571860,0x46a101c5699e0,0x3a007b44c0ac60,0x467100ce2b480],[28735,58,54,46,42,32819,34,30,22,18,10,6,2,28687,13,25,796,1964,61,28699,49,37],[0x3dac825073148b538620800140201f]),
(0x83e0c07f9c0600c031f8f00007bfc0,[0x1d835a04509000,0x98d5a1e30c000,0x83000dac42ce0,0x810185687b580],[20531,46,24611,30,49,33,38,22,18,10,6,2,25,812,13,1340],[]),
(0x2cc0e3049e001dcc3300767ce001f8,[0x15ca7984408c00,0x4105894f334a0,0x8cd2bd5058400,0x570029e6115a0,0x20ec7406f4b480,0x169104cd53ca0,0x3dcb6c00811c20,0x10e64412f63860,0x19ea8144408c00,0xe0e61126414e0,0x35cb83c4801c20],[24639,24635,24603,22,30,14,2,6,25,532,572,37,61,9,1792,57,312,780,49,1704,53,1456],[]),
(0x86718038f00f01e3f8e000071c1df8,[0x21a66244408c00,0x2060bd2c134e0,0x15cd1c1485a480,0x2caf22a0e68d80,0x1c4e09a0043d20,0x10d4be0709840,0x608780ed33040,0x15cc80d4822560],[24631,50,24615,34,42,2,6,26,18,14,21,9,53,304,672,57,61,37],[]),
(0x7e1e600cc0cc187e1e00001e7bfc0,[0x21a36244709800,0x9ae625f008c00,0xc100890d73d20,0xc10089ee6a180,0x1cad241485a4c0,0x44a181896b9e0],[24631,50,24615,34,42,2,6,10,944,26,57,1468,53,37,1976,61,932,1692],[]),
(0x1cc063c51e281cc000f9867ce001f8,[0x19e95944408c00,0x530008ce2b560,0x2ccd2c1240a840,0xe0b610cf520a0,0x2dc5698224c000,0x3a097b44809c00,0x28a83418b22460,0x4ad339624c000,0x21ea3c06d23980,0x2cad3412311000,0x118b1c0c72a140,0x19ea8148060460],[24639,24623,30,2,6,14,22,25,1556,556,17,816,1920,41,49,9,316,768,1420,1840,45,1192],[]),
(0x28e14384e0003e07f000f0f1e7bfc0,[0x24cf2b96c3c100,0x25a75a0d02bc80,0x18a822ced4c180,0x218b49cd02b880,0x220b49ccf2b880,0x24ae332043ad00,0x10ac3016a434e0,0x30a93396a440e0,0x2ca923ccd38100,0x1d2c400af5b880,0x188b2c10a63520],[24639,24635,24631,1592,2,6,10,34,30,1208,22,18,37,808,25,1296,1328,1708,1972,36879,1820,1680],[]),
(0x26610783c033000781e0f0f1e7bfc0,[0x1d505b52f29880,0x2d2643c90538e0,0x29a83acd02bc80,0x208a2a4f05b0c0,0x292743c8e30160,0x1d8b2992d44080,0x114c5b52729a00,0x29a832cef28080,0x28eb3388f48100,0x2cc93b89043d40,0x10c93b160434a0],[24639,24635,24631,1464,42,34,26,18,10,6,2,1208,45,21,956,1568,1680,1824,1552,688,37,1960,1588,1948,36879],[0x41ee6b14941cc520c4102c018003c1,0x41ee6b16a4a0e62904100c01a00551,0x3dcb835073154920c4103001800c31]),
(0x261f1f8303f3c18060000001e7bfc0,[0x21635244509000,0xd6c525d010400,0x83000dc95a140,0x83000d8b4a900],[20527,42,20519,34,45,37,10,2,424,936,6,29,26,13,22,932],[]),
(0x17807601be271c1c20e07380001df8,[0x8ee3342802de0,0x1550190cc4bce0,0x8cd3b96104100,0x1070525e661ca0,0x112f1a9c629d80,0x91002dc669c20,0x28ec33d251c080,0x8305b8ef43400,0x450021eb69dc0,0xcac229c979a00],[20511,26,24639,29,18,14,33,280,6,2,21,664,9,41,61,316],[]),
(0x61398498c03000a9d5853ac8164c1e,[0x32063b48308800,0xc4b635242c0e0,0x18a0b50734080,0x2d4298f240c0,0xd2d12d8e3c0a0,0x1530135c71b160,0x20e663c900a400,0x5a8011e733140,0x31702912d11c60,0x1c4b6352428060],[20535,20531,24607,24595,28735,700,10,2,400,53,13,49,188,5,896,520,824,29,17,28731,1324,1448,1460,1060,1568,1200,37,25],[]),
(0x22a89864cc3000f841ec0031e5bec0,[0x150e23cc9530e0,0x2d8f0b5221c000,0x5706a5c3009e0,0x24e228c9043d80,0x18ec508ad24100,0x2f125ac5c060,0x1d487408d2bcc0,0x3c4e4b4030c160,0x208a640e22a4c0,0x4027b5305b860,0x2c106a5c278c20,0x18a23920e42980,0x1cac540ce23d00,0x3c8d2acf072540,0x31a98200619c40],[24639,24635,24631,24627,2,28679,61,9,53,184,1672,1792,948,57,700,176,1692,1036,1956,1172,1948,820,280],[]),
(0x26a09984f03000e64660c03671b31e,[0x352f238b058400,0x1da67a1c354040,0x3d8b6b8a308800,0x35e47400358820,0x2d8d4bc90004a0,0xcf01298f438c0,0x3da77414010460,0x2c300352e23ca0,0x358b8388308800,0x1a0a62069110e0,0x258b240a809800,0x15c47a5b058400,0x286b13a0679da0,0x4102ad8f4b480,0x384b1c1e769940,0x298f43a0611c60],[24639,24635,24631,24627,2,28679,10,436,1180,956,184,1680,536,1672,1792,61,432,57,1544,1444,1536,1324],[]),
(0x256097049b3000b652700931898f1e,[0x31c57a50018440,0xcd01212a2bd80,0x570011e971da0,0x15ec5250334040,0x2d8f4b60401c20,0x398b4bc8308800,0x298f2b8c81c040,0x2070119c57b140,0xcce115ec42540,0x2f21dcc5a5a0,0x2d8e4b42704080,0xd091298e33ca0,0x2dc96c08f0a800,0x212a63ca614060,0x144719a0a62120,0x16c6c0ee0bc80,0x1d8d4c00621420],[24639,24635,24627,10,2,420,188,1920,1696,57,176,1196,1808,1536,41,680,1300,29],[]),
(0x2546949c94f000a9d5900ac816431e,[0x314941cd020400,0x2d8d4b8f028c40,0x18e84a99020400,0x31283c08308800,0x352e3bcb010d60,0x100f0b14732500,0x146012d8e4b4e0,0x25903948308800,0x36057b96a1a040,0x3002090a8498e0,0x1280b147214c0,0xcb012d8d3b920,0x220c5180f0b880,0x15e7725b012c60,0x35e5740481a960],[24627,24615,24607,24599,2,28679,10,432,1324,1444,824,1568,1692,1076,1544,37,640,21,1176,572,5,49,13,28735,45,29,1448],[0x41ee6b16a4a0e62906208001c012a5]),
(0x901f980103e3c3801e033331e7b300,[0x2c2704083708a0,0x31214404f53460,0x298e140091a020,0x3d25441ac3a8c0,0x40c7414b11460,0x156f240c0385a0,0x1a043b5c92bd60,0x2d24439a3388c0,0x256f820c268ce0,0x360b798a9220e0,0xd8b540490a000,0x120d714c138160,0x286f1320148100,0x34cc3c1e549100,0xd50131c90a000],[24635,24623,28735,1340,2,34,26,18,10,428,952,1588,1708,37,57,1416,13,1832,176,416,1176,5,45],[]),
(0x228a8b84f0300069e5813025840f1c,[0x19e062025224e0,0x34ce23c1051420,0x3d0d4b8a75c060,0x1da67802e54080,0x9e87146d5c120,0x2d8e435251c040,0x90b638b018120,0x14e22258f34100,0x30a04088930e00],[24639,24635,24631,24627,61,49,9,1,57,53,32,33,280,312,308,1828,1684,928,664,952,956,256,564,1948,1940,1936,8,1212],[])]

set_option maxRecDepth 9999 in
private def da_16_4 : Ds := [
(0x23288b84f0300069e5813035060e1e,[0x150d4bc465b060,0x86c5912d2c100,0x18080a49063ce0,0x9e96a1d059460,0x8c32251029d80,0x246c5984f440a0,0x1008088cd640e0,0x280b0c1c4799a0,0x25a8788705b8a0,0x54c040ef234c0,0x152d43c5019960,0x20f399cc09140,0x298d3bc9009800,0x88980ce543580],[24639,24635,24631,24627,2,28679,9,57,29,37,308,53,49,1536,17,21,1548,272,176,804,904,1944,700,1956,1820,312,1448,1180],[]),
(0xc380303e0e071ce3bf1f8000001df8,[0x21ed31c4408c00,0xe0b2b9e722180,0x3430008ca424e0,0x20c43c1c2184a0,0x20ed3400e11420,0x29ed8242b13000,0x2e0363dca224a0],[24639,24611,30,26,46,38,18,14,6,2,700,33,57,1932,53,41,21,1720,1844,1324,280],[]),
(0x998198010ce33019e18c3c3618331e,[0x158e23d490a000,0x149063d4802420,0xc505b5c8324e0,0x15ee6400922020,0x25eb441a519040,0x1dcd340411a960,0x1ccd7416110060,0x282b040cc395c0,0x2c6a141cd324e0,0x2c6a135c93a0c0,0x25eb440451b1a0,0x3c8d2c10048580,0x29cc804a701880],[24639,24635,34,2,26,10,18,29,1808,5,1928,1920,61,1588,1324,57,672,440,896,1576,1800,41],[]),
(0x918798010ce33218618c3c3618331e,[0x158e2400f52420,0x2dae140c93a060,0x3d0a4c083634a0,0x1dd032d4308800,0x156a231c80a400,0x316f815a048500,0x282f0418629c80,0x38e53414b08c00,0xa0e68cef32560,0x3d0a4c183208a0,0x96f1b60641d20,0x30ad2410a78520,0x382202965390c0],[24635,24623,28735,1340,2,172,34,26,18,10,1196,696,21,1712,1440,1408,29,936,5,1808,1568,176,49],[]),
(0x20b898644f300099d9833c0671801e,[0x244d1bcc85b0e0,0x5d0521a579000,0x39102b48f08140,0x158a2400208d00,0xae411e20b140,0x2e411ec540a0,0x244d1bcd03a160,0x184d1b93039160,0x1c80bc8d2c140,0x390f234ab0a800,0x20230088f2a980,0x390d23d5009400,0x4102a98f43880],[24639,24635,24627,10,2,61,57,648,1952,21,404,1808,824,1820,944,700,41,1212,1060,53,5,180,536,1940],[]),
(0x602b8218e03800b811e0f0fe063e80,[0x2d8e03c4d38460,0x18640940f641a0,0x352c500b032c80,0x3c8b29d504a1c0,0x9a70317009060,0xd6c3c00f13820,0x260752164719e0,0x154e341047b520,0x2d8e03c5038460,0xced12d900b800,0x31640820710da0,0x160d4298f238c0,0x1e027b8281a560,0xa01034ec59060,0x3a054bc8742d40,0x1609311ed53100,0x412c7350a22ca0],[24639,24635,24631,61,17,53,29,57,49,512,1924,444,1556,1052,1704,1324,1444,1932,928,440,944,1800,768,828,272,568,692],[]),
(0x60398218e03800b811e0f0fe063cc0,[0x346f1196c09000,0x34701196c09000,0x2126731472c080,0x2926735102ac80,0x20ce291ec4c140,0xced1400b63820,0x3a0a391e248d00,0xc0e090ec13560,0x3dc64c0ab51d00,0x346511a0160080,0xc040c04762da0,0x1cc282d8903c20,0x11ed4aa0e320a0],[24639,24635,24631,10,2,61,17,57,1920,33,1072,1800,29,1332,25,41,768,152,1564,1708,928,1448,932,37,1444,1556,13],[]),
(0xc218901d0c23030620730c0679b31e,[0x3daa5a5c0384c0,0x247013dac328e0,0x28f0331c91bc40,0x2c30039ed220a0,0x30b02250f0a800,0x96970ce86c0c0,0x142a040887ad80,0x220b634a208c00,0xcec3404d4b940,0x416c7a48601c20],[24639,24635,26,2,18,10,13,5,53,1664,33,57,1032,1808,680,1432,45,432,956,164,29,1944,1544,1152,1296,1964,1464],[]),
(0xc40688650c23030620730c0679b31e,[0x158b2390f0a800,0x140f0a90e24180,0x1c4e1ad2f6c0c0,0xcec325f053440,0x4ad221cc5c000,0xded524f033040,0x21cc584102b480,0x1c70139ed32540,0x2b63909240a0,0x21cc5c081034a0],[24639,24635,26,2,18,10,1964,49,680,1432,1152,1200,1696,1032,53,33,164,57,1336,956,37],[]),
(0xa0262e0510ec02580184f0f1f83f00,[0xd6c138cf0b400,0xc2f034d013960,0x198b0bc0a1c040,0x1dc82a9ac24120,0x44a190ce64000,0x196c1a8500bc00,0x4a1c18e32c20,0x21ca6bc8b4c0a0,0x214d3bc9029920,0x39e06b16514060,0x3c8b3a4c5429a0,0x408d52ca048500,0x98d0adc680060],[24639,24635,10,2,17,564,512,49,168,57,696,444,1672,1196,41,1440,1960,920,1812,1564,1556,948,1208,688,800,1048],[]),
(0xa02a2e0510ec02460607333666321c,[0x1e40b16a718a0,0xdaa4b10e3c040,0x1c4f1993053100,0x21c74bc501ada0,0x1d637a9b049900,0x1145038d008980,0x102d040a65b1c0,0x58b03c8a2c0c0,0x142e3340f24160,0x144122d8d74000,0x2dc623c0d2a420],[24639,24635,61,9,41,57,49,25,53,45,692,944,188,440,1940,1548,1284,1828,1440,1680,1280,796,1444,272,1924,1684,564,432,8,1564,1804,1208,1724,1796],[]),
(0x8c104b050e2c0203980f0980e39df8,[0x390a6b12f08800,0x4497a9ac44000,0x3e056b162304e0,0x9cf4a0306a800,0x1c6f234b033960,0x32037a8c0204a0,0x44a6a1d003d20,0x2d88395a3311e0],[20543,20531,24635,61,49,6,2,21,9,13,25,572,948,57,420,1064,1820,37,952,45],[]),
(0x52a941c6320c306387403041e0c9c,[0x316230c0e3bd00,0x8c940c0e3c180,0x2d8d401e70c0c0,0x24c2091903b400,0x21a70b16f34000,0x2490130a019d40,0x25c72807023440,0x392f20db0508a0,0x3505311f070160,0x316208c1043ce0,0x31103a4c308800,0x344e4ad40240a0,0x15c91b45023d40,0xcc9428ef13980,0x160b511e9689c0,0x30a75213013c60],[24639,24635,24631,24627,57,53,37,1,49,17,45,13,33,61,29,288,1700,1036,1428,1816,312,1800,1664,1032,444,1968,1080,1204,16,1156,1824],[]),
(0x29a09584782033c00464313066331e,[0x2c5a08f338a0,0xd5013cee4b500,0x206c119303b940,0x1827028b023980,0x158b23cd00a400,0x3d4d42d3013860,0x2dc47c1a308800,0x1e04428a930d80,0x14270209063cc0,0x86553cee43520,0x1dc4424c350980,0x19213c0882a980,0x3c61141686a5c0,0x20d311c50b160,0x118b8140909cc0],[24639,24635,24631,24623,2,28679,10,428,41,37,28723,17,53,1212,1336,13,1700,1080,1704,1416,548,1680,672,556,1816,1332],[]),
(0x6067819bc03c000781ef0f01e7b300,[0x1caf21a0c5b540,0x3d435c10649dc0,0x46514189021a0,0x34070c08228d80,0x282e02c4541120,0xd2d4404f0b800,0x31e07350719840,0x3d435ba0649d00,0x112c4144b0a800,0x39274414278d60,0x118b6c0c0284e0,0x282702d88224a0,0x21b01a40f13820,0x246a141c078500,0x5896820519040],[28735,58,28675,50,28727,42,34,26,18,10,2,640,440,61,1424,21,160,944,1192,1152,144,1672,1948],[]),
(0x82e0d01e40c3c218599308c061b31e,[0xdb012dc93bcc0,0x246011d8d79960,0x28e8685cf2c080,0x202e019502ac80,0xd704b58779840,0x280e0c08c2bd00,0x38832c0ea321a0,0x3ccc6ac7011d20,0x342e01d4923ca0,0x31e84ae0300820,0x28ac23d0e0b400,0xcf033dc96ac40],[24639,24631,24623,1332,2,28679,18,10,940,53,668,1152,25,37,1432,1724,13,1440,1948,29,812,1048,164,49,912,45,144],[]),
(0x95402a843c3c00098464c8c061b31e,[0x21c4695e90ac00,0x348e7a58a02020,0x4ad23d2c04100,0xd6c538cd140e0,0xccd3b95013160,0x52c43cad04080,0x298b79c441c0c0,0x21c4694104ac20,0x11c86241029c20,0x19a77ac501a140,0x242a02c85439a0,0x20e13258a2ac80,0x3d6c540c813460,0x34ef5c14e1a440,0x390c4c00d2ac20,0x250e234af0a800,0xc8d30a07531e0],[24639,24635,10,2,45,33,25,21,41,37,29,17,61,57,684,1296,800,1180,1068,540,1720],[]),
(0x4c310f0600181c33bc1e0070ec61f8,[0x206f21970634e0,0x9454bdb00b800,0x35e93144809c00,0x8c92b9b00bc00,0x2920839ab11020],[20535,24639,1852,1592,1076,30,38,2,6,22,14,312,33,17,41,28715,1676,49,28699,25,45],[]),
(0x8f00833b61ce613c0f00760c0001f8,[0x3d063944408c00,0x810584ec53d00,0x1a0c7944408c00,0x830029e762160,0x106f4c0ae321a0,0x30cb2bc500b400,0x80c0c1e7328a0,0x1650a9e762040],[24639,24611,30,22,14,2,6,33,284,9,1932,572,276,1024,540,25,768,1328,1576,1172,49,1192],[]),
(0x438ef03e0e0700e03f1f8000001df8,[0x198859c4408c00,0x1e0d4184509000,0x3430008ca424e0,0x5666344a4c000,0xe062910c3bdc0,0x284f0a60063560],[24627,46,24611,30,26,49,38,33,18,14,6,2,1024,9,1536,1548,21,684,280,41],[]),
(0xe0001e0301f0e1e0780070771c1df8,[0x2a0073c4409560,0x2313dc751960,0x31e1340093a040,0x22066bd8548ce0,0x2de253a0501020],[16447,24635,1212,34,312,6,2,42,26,18,14,700,28723,21,9,29,37,53,316],[]),
(0xf800019803cc307878033331e7b300,[0xc0e0a5505bc40,0x194f61c0e2b480,0x14ea305af64080,0x30ab2400753420,0x24cb38db073d00,0x34ea3408e624a0,0x386c136085a540],[24639,24635,1592,1456,2,28679,34,26,18,10,1708,45,41,1332,1832,57,952,53,1560,944,29,13,5,1212],[]),
(0x304cc0ae10c6030011f700fe062680,[0x2de50048361cc0,0x2868491cc6c1e0,0x380d0bc70498e0,0x206a399b07adc0,0x9c06b0e54c060,0x340e13c643c120,0x14661103063560,0x5696406511800,0xcec0a57013800,0x1865010305bd80,0x24ec1902f13400,0x3d88034c950c80,0x5e0730e64c060,0x418809162300a0],[24639,24635,24631,24627,61,49,29,21,9,53,5,57,25,45,428,37,272,152,1,1440,1436,1676,148,1200,648,768,824,1796,564,1944,1932,13,572,1420,33],[]),
(0x3054c0ae10c6030011f700fe061680,[0x24ec1bc2e13400,0xde1681c24c0e0,0x3c2d0385039920,0xcc029d905b820,0x8a01902d5c180,0x1845010305bd80,0x342f1b850494e0,0x14ea199ab70500,0x6076380619520,0x102862ca230200,0x3ca73350472a00],[24639,24635,24631,24627,61,57,13,21,49,29,45,53,17,9,512,1672,316,24,440,37,1676,1920,824,692,828,1796,272,404,1576,1928,1,5,1572],[]),
(0x30d0c2a623040f0009fb04c8601ec0,[0x3c6d1212b09c00,0x2c2c0107032040,0xc2c0257033840,0x3c6d1393009c00,0x4e60256e1bc40,0x82c0107033d60,0x142c010685b4c0,0xd693385009400,0x106a5c0e628980,0x3d6a134e120100,0x256e1346609000,0x360473ca142540,0x3204198e9588a0,0x2c8060c4531e00],[24639,24635,24631,24623,2,24583,21,5,1408,45,25,29,1440,13,440,172,9,820,316,1936,160,37,652,49,520,664,1024,1576],[])]

set_option maxRecDepth 9999 in
private def da_16_5 : Ds := [
(0x50a34161602663000f107600e30d98,[0x148233d6919da0,0x15c333c8c3c120,0x11876b8a034120,0xc076a0c25c080,0xdc523cd03a120,0xd8b488cf2c1a0,0x150d3888f1c160,0x14095b090688c0,0x190d3806e24160,0x316a6bc0514020,0x9cb5350c04020,0x296c43c070c040,0x2e0e6a0c220c00],[24639,24635,24631,61,1,17,57,33,53,29,45,9,49,25,21,37,568,816,512,1808,268,1036,544,392,1556,444,1940,1816,1436,688,416],[]),
(0xc214442a1c244f001a72cc05060f0c,[0x3da54994770180,0x1dc03348c0c120,0x1817b4d038920,0x11ab4a0f00b800,0x190f0940e24160,0x1041799653c000,0x18eb4940c7c080,0x169234d03a020,0x1d0f0889003560,0xded2a18b14140,0x118032d30395e0,0x300e3a82f68920,0x102f014f05a0c0,0x32037b84929940],[24639,24635,61,1,53,9,33,57,5,45,37,49,21,25,29,52,944,8,664,256,1560,1040,32,948,1420,568,1564,1812,17,1312,1692],[]),
(0xca10442a1c244f001a72cc05060f1c,[0x1817b4d038920,0x1c7234d00a120,0x19095b80524020,0x1041799653c000,0x3dcb4942c34080,0x4443a1f003560,0x580335f03b920,0x1deb3348c0a400,0x3dc722d250c0c0,0x34a91c14272180,0x218b5404e2b460,0x3dc032d3021420],[24639,24635,316,824,568,1672,664,9,61,948,45,53,1040,1,32,33,256,1596,180,1664,24627,29,656,944,1028,1560,284,52,24623,1668,1024,1940],[]),
(0xe605864f000f07819803030618cde,[0xd24434f02ac40,0x24902b06a320e0,0x14441b92d340e0,0x15843a8ce44120,0x1c641391033ca0,0x8c43b5001bca0,0x29214396561200],[24639,24635,24631,24627,34,1200,26,18,10,2,1440,952,37,45,13,1560,428,1336,1672,1928,680,1300,36871],[]),
(0xb006056601c862c00f1e0070638dd8,[0xde43ada2340a0,0x1dc56b08a34100,0x10a61b9f042da0,0x19256adee1c080,0x21672306e340a0,0x34443a4aa1c1e0,0x1507308907b060,0x3dc7228d06a500,0x20467b0702a8e0,0x18443adec2c060,0x24a11a96d83c40,0x18e5111cc42c00],[24639,24635,316,1720,2,1080,36871,61,21,9,1416,1332,684,33,284,268,944,1308,428,1204,1568,1808,29,816,556,13,1576,1432,1072,1340],[]),
(0x3c0f71c071c7e0e0381c0000001df8,[0x194849c4408c00,0x10a81c1eb328e0,0x29608244d61020,0x1d0f34061238a0,0x406141c93a900],[24623,42,38,24611,30,26,18,14,6,2,24599,292,45,33,280,9,1420,664,1024,21,1036,680],[]),
(0xc884848a0950b24c6007887c028998,[0x254b3b04d09000,0x1075913079580,0x24a17b8085c040,0x1af0912a640e0,0x254c134100b8e0,0x19ee22c6c2c100,0xc2471cc26c140,0x113060c0d3a1e0,0x1c75a93011420,0x2c702a4cf70900,0x11c733d456a060,0x248b3a00d7c180,0xc2471cc26a540,0xcc771208515a0,0xd6a408d073ca0,0x36030a14c724c0,0x186b23a0d2a900,0x88129e0353c00,0x4028131c748160],[24639,24579,24635,512,1208,57,17,37,1,61,49,25,21,45,9,1204,40,29,5,1560,908,1432,1184,412,4,1712],[]),
(0xc814822a0552c2706006c931890e0c,[0x9af18110628c0,0x38c12a5506a0e0,0x1587429e230da0,0x214c2acd01b840,0x2925099c03c1a0,0x1d6a481d023c20,0x24417b0905a000,0x380d20cf052c20,0x291019c4e334a0,0xcf052025719a0,0x9af18101628c0,0x348838d212a9c0,0x3d4b3118711400,0x50763a0b48da0,0xab53c4681c80,0x1cf0893022960],[24639,24579,24635,1080,1280,1184,296,33,1700,41,21,13,57,9,1836,53,17,532,29,5,956,520,1420,24,1588,1812],[]),
(0xd180a18481442b0520b30c02760f0c,[0x3cc8491cc0a800,0x248e7990c0a800,0x88e7ac2c41400,0xc8e7b40a09500,0x39eb4a20310400,0x39484b60719820,0x39eb4a18310400,0x344a7152b1a0e0,0x2ded110602b100,0x8c54ad40638e0,0xc0d1060943dc0,0xd8112a0549de0,0x31a2316043a960,0x296129a0c69c80,0x306449607509e0,0x256a01e0e608c0,0x344a716083ac60,0x3dcc180e14a040,0xd6a714c8688e0,0x35e61920552020,0x306b79e09128a0,0x20c26820171160,0x56a71208301a0,0x31061120503d60,0xd8e50a0f494e0,0x28441b20979ca0,0x29067b40520c20],[24639,24579,24635,61,17,53,57,21,45,41,25,49,29,37,13,9,33,5,1,1940,1456,1556,1680],[])]

set_option maxRecDepth 9999 in
private def da_17_0 : Ds := [
(0x1ff03fe0ff87fc7fcffbffff000000000,[0x1071018a2404e0,0x110938c4609400],[62,58,54,50,46,42,38,41027,30,26,22,18,14,10,6,2,36899,33],[0x8c1ee6b16a4a0e629062080000001ff]),
(0xc00000fffc001fc1fc3f8fe7f7ffe00000,[0x316753e0d4c500,0x14d020c510b800,0x3085135707a140,0x1891004432ba00],[12355,50,46,42,38,34,30,36919,1728,1852,36927,36891,22,18,14,10,6,2],[]),
(0xe0003f0003f81fc1fc3f8fe7f7ffe00000,[0x14d020c510bc00,0x1011088c32be00,0x41e730c4509000],[16451,32831,1600,46,42,38,34,30,1976,22,18,14,10,6,2,828,25,1972],[]),
(0xf0001f0003f81fc1fc3f8fe7f7ffe00000,[0x14d020c510bc00,0x14cf20c510c000,0x41e730c4509000],[20547,28735,1472,42,38,34,30,54,50,22,18,14,10,6,2,828,36923,25,1968],[]),
(0x8780f00003f81fc1fc3f8fe7f7ffe00000,[0x35103c56972980,0xc31114c0241e0,0x1061308117c0a0,0x3085135707a140],[24643,24639,1856,54,50,46,38,34,30,1340,22,18,14,10,6,2,2092,36891,25],[]),
(0xf000007e01fbf03f001f87e3f3f7ff8000,[0x3e113392859d40,0x2d474a1f1341c0,0x159020c510b400,0x3085135707a140],[20547,32831,58,1720,50,1472,42,38,34,30,26,53,36887,18,14,10,1968,6],[]),
(0xf8000f803e000fc0fc1f87e3f3f7ff8000,[0x15d020c510bc00,0x24d13b60c52d00,0x22f8388309440,0x31a85c4ee53d20,0x3085135707a140],[24643,28735,58,1720,50,46,38,34,30,26,18,14,10,6,2,704,36907],[]),
(0xfc00003e00f807cf81f07c01f1f3effc00,[0x1dd16c1e641520,0x21f06a4ae3c4c0,0x11825c14104460,0x31435c40e13c80,0x250f399b0744a0,0x3085135707a140],[28739,28735,58,54,1588,46,42,34,30,26,22,1216,49,14,2,36883,10,6],[]),
(0x28e0a1c1380007e07f8003e1f1f3effc00,[0x81173c8182c60,0x1061139eb04600,0x28ef341ac44520,0x35474ad0f344a0,0x1d8b445a9328a0,0x3085135707a140],[24643,24639,24635,1724,1460,38,34,1344,26,22,14,10,6,2,952,2096,36883,1816,1956,1600,53],[]),
(0x266083c0f00660007c0f83e1f1f3effc00,[0x8811b611039e0,0x861241b103dc0,0x3168524ef344a0,0x20cb2c131638e0,0x19272c56d42980,0x3085135707a140],[24643,24639,24635,1596,46,38,1340,30,22,14,10,6,2,1088,1700,41,36883,1964,1812,820,2080],[]),
(0x8c70801f9c031c31c1c07000f0f1e7bfc0,[0x42206b0491a020,0x8310416d1b1c0,0x3d063c48d4b0a0,0x3ccc2912b3a900,0x25f13a0cd2b080,0x970535d108c00,0x10c82a92e3ade0,0x441856c535c0,0x29608b84419420],[28739,28735,1856,1724,50,42,34,30,22,18,10,6,2,824,45,53],[]),
(0x3f007e01f80003c03c079e0f0f01e7bfc0,[0x41e37440711820,0x1c9129970639a0,0x4b1852f43940,0x29234440d13020,0x8090c50f1c140,0x1c8d344b05bd80],[28739,62,58,32823,50,46,38,34,26,22,18,10,6,2,1324,32783,960],[]),
(0x9e0233103c1e019830c00e07070e39df8,[0x4116ba0c12de0,0x10e51a12c544c0,0x21e331d4b4c4a0,0x1a072154d4c460,0x22075312e24460,0x25033c0d153880,0x3085135707a140],[24643,24639,24635,24631,1336,38,30,2,6,22,14,576,1436,33,45,1548,1072,1564,49,1432,812,1684,36875,1080],[]),
(0x55826610783c033000780e0f071e3bdc0,[0x470131ed74400,0x81163e0d08dc0,0x2169530ee244a0,0x29a932cf12bc80,0x5d10360363c40,0xe0f639a20c400,0x190a23ca33c560,0x25a83b0d1240a0,0x11e5344ed50d60,0x1cc5540914bd60,0x3085135707a140],[24643,24639,24635,24631,1464,6,2,36875,1216,1340,24627,57,424,33,13,1836,1080,1824,1944,1964,828,61,960,692,1832,560,400,1960,704],[]),
(0x12a52546949c94f000a9d5900ac816431c,[0x21306288034420,0x2d0250db0745e0,0xc0d62cb13a440,0x34cb40d50745e0,0x2d0350a0d745e0,0x20c525060c480,0x1dc96b1632c440,0x1d2d6006428440,0x352e3bcb11ac40,0x10a63a1200c580,0x19a4705ea44600,0x82302d893c4a0,0x11c17821141940,0x5e083148244c0,0xc502c5cc6a560,0x31283c48308800,0x146112d8d4b8e0,0x2c711352f3b8a0,0x3cb0128716adc0,0x314941cc124400,0x8ad49dc01b160,0x400f0b891520c0,0x2868599b183dc0,0x24e68802560880,0xc0d62c472a620],[28739,28675,448,1280,1548,1448,1072,1196,1696,804,948,8,1816,540,696,572,644,1928],[])]

set_option maxRecDepth 9999 in
private def da_18_0 : Ds := [
(0x1ff01ff03fe0ff87fc7fcffbffff000000000,[0x3d325c22a731a0,0x150131c1219040,0x340458a3078d20],[66,62,58,54,50,46,42,38,41031,40995,30,26,22,18,14,10,6,2],[])]

set_option maxRecDepth 9999 in
private def La_16 : List ℕ := [0x1fe07f83fc3fc7f9feffff0000000,0xc00003ffe001fc3f8fe7f7ffe00000,0xe00001fbf03f001f87e3f3f7ff8000,0xf0003e000fc0fc1f87e3f3f7ff8000,0x8781e0000fc0fc1f87e3f3f7ff8000,0xe0007c001fc1fc3f8fe7f7ffe00000,0xf00001f80fdf03e007e3f3f7ff8000,0xf80000f807cf81f07c01f1f3effc00,0xf0003c001fc1fc3f8fe7f7ffe00000,0xf8001e00f000fc1f87e3f3f7ff8000,0xfc0000f807c07cf03c1e01f3effc00,0xc780e0070000fc1f87e3f3f7ff8000,0x1fc070fb87f87c00000001f3effc00,0x3f80c1fe0fc0000007e3f3f7ff8000,0x3fe0ff87fc7fcffbffff000000000,0x607ffe000000001f87e3f3f7ff8000,0x9801800107ef800ffc01f1f3effc00,0x9c018001f8207cf003e1f1f3effc00,0x91c18001f8207f8003e1f1f3effc00,0x93c18001f8207f0003e1f1f3effc00,0x903f800107ef82007c01f1f3effc00,0x9e018000c3f3c00781ef0f01e7bfc0,0x1c01c00178087c0f83fe01f3effc00,0xa60160043c003d87e1ef0f01e7bfc0,0xa0e1600403ce01f87e00f0f1e7bfc0,0xa01f60043c0c0187e1ef0f01e7bfc0,0xa6016000f833800f83e1f1f3effc00,0x8f01c0019c063cc781e0f70e07bfc0,0xa1c16000f83c000f83e1f1f3effc00,0x83e1c0019c063cc7b1f8f00007bfc0,0x93c1300478207f0003e1f1f3effc00,0x3801980238007c0ffc01f1f3effc00,0x3301b0021c003c07b1f8f70e07bfc0,0x30c1b00078007fc003e1f1f3effc00,0x1e01980238107c0f9c01f1f3effc00,0xa00f70047000e01f87e3f3f7ff8000,0x8f01038780063cc781e0f70e07bfc0,0x91c1380438207f8003e1f1f3effc00,0x380198023c03c007fe00f0f1e7bfc0,0x3301b0007c01c33801e0f0f1e7bfc0,0x2e01e00043c03d781e00ff01e7bfc0,0x7801e00007c07df07c01f1f3effc00,0xc01e7804c033c00781ef0f01e7bfc0,0x8781e00031c31d9c670070771c1df8,0x860fe00031c31d9c670c0c071c1df8,0x6061780003cf00781e00f0f1e7bfc0,0x40f1f00001c780f003e1f1f3e39c00,0x38019c021c01c007fe00f0f1e7bfc0,0x3c018e020e00e003bf1f8070e39df8,0x28e19c021c200207f000f0f1e7bfc0,0x3c01cc011c01c00781ff00f1e7bfc0,0x3981d8010e00e00380ec7c771c1df8,0x3861d8003c030007f800f0f1e7bfc0,0x2f01cc011c01c10781e700f1e7bfc0,0x3e01780403c3c0781e00f0f1e7bfc0,0x7c01f0007807800f83e1f1f3effc00,0xa0e07c0703ce00380e00f0f1e7bfc0,0x3300b38383c03c38301800f1e7bfc0,0x38e1638403ce01c07000f0f1e7bfc0,0xa600678703c3c1806000f0f1e7bfc0,0x7e01f80003c03c079e0f0f01e7bfc0,0x998001f8f1cf1d83e0e383871c0000,0x701fc079c01c03801e0f0f01e7bfc0,0x453128c6000de243cc00787c039df8,0x43c128c6000de243cc087073039df8,0x478121c60007e303b8038070e39df8,0x1300380700043d381e00f701e7bfc0,0xc10e380700051d5c17047b881c1df8,0x453148c4181c633010e0787c039df8,0x4cc160c46011e0f000f98070e39df8,0x540f483c30141e60471c03871c1df8,0x8b01407cc0103f800e0f0701e7bfc0,0x33060c6c001e043ec08707c039df8,0x2b06186c003c007f800f071e3bdc0,0x14c060c66001e003bc198070e39df8,0x12c06606c0036003e3027074e3e1f8,0xc2066186300cc007f800f0c1e7bfc0,0x3c033061814614390f18073039df8,0x1a0036063010e10380e38f80e39df8,0x19803c066010e10380e38470fc1df8,0xc20636063014c10781f300c1e7bfc0,0x880f58040e201e600703f3f7ff8000,0x4ac11e0401fc007c13038180e39df8,0x1f128c498246243cc087870039df8,0x560136040e2b020387007f80e39df8,0x538136040e2b020387107380e39df8,0x19805c0780023c07a60700f607bfc0,0x2198819fc000000781ef0f0061b300,0x115870c76001e02000fe0070638dd8,0x1ac05e0730041c03c30071870c1df8,0x27807605b020c007a60300f1e7bfc0,0x4f01c38003de03c001e0f70e07bfc0,0xb00f0e018e1f03e000e073871c1df8,0xb00e3e078e0700e000e073871c1df8,0x8f00c07e7c1803000e0700f1e7bfc0,0x4c71c0387018e31c00e073f7ff8000,0x7e01f80fc01fc3f8fe0f0f1e00000,0x83e0c07f9c0600c031f8f00007bfc0,0x2cc0e3049e001dcc3300767ce001f8,0x86718038f00f01e3f8e000071c1df8,0x7e1e600cc0cc187e1e00001e7bfc0,0x1cc063c51e281cc000f9867ce001f8,0x28e14384e0003e07f000f0f1e7bfc0,0x26610783c033000781e0f0f1e7bfc0,0x261f1f8303f3c18060000001e7bfc0,0x17807601be271c1c20e07380001df8,0x61398498c03000a9d5853ac8164c1e,0x22a89864cc3000f841ec0031e5bec0,0x26a09984f03000e64660c03671b31e,0x256097049b3000b652700931898f1e,0x2546949c94f000a9d5900ac816431e,0x901f980103e3c3801e033331e7b300,0x228a8b84f0300069e5813025840f1c,0x23288b84f0300069e5813035060e1e,0xc380303e0e071ce3bf1f8000001df8,0x998198010ce33019e18c3c3618331e,0x918798010ce33218618c3c3618331e,0x20b898644f300099d9833c0671801e,0x602b8218e03800b811e0f0fe063e80,0x60398218e03800b811e0f0fe063cc0,0xc218901d0c23030620730c0679b31e,0xc40688650c23030620730c0679b31e,0xa0262e0510ec02580184f0f1f83f00,0xa02a2e0510ec02460607333666321c,0x8c104b050e2c0203980f0980e39df8,0x52a941c6320c306387403041e0c9c,0x29a09584782033c00464313066331e,0x6067819bc03c000781ef0f01e7b300,0x82e0d01e40c3c218599308c061b31e,0x95402a843c3c00098464c8c061b31e,0x4c310f0600181c33bc1e0070ec61f8,0x8f00833b61ce613c0f00760c0001f8,0x438ef03e0e0700e03f1f8000001df8,0xe0001e0301f0e1e0780070771c1df8,0xf800019803cc307878033331e7b300,0x304cc0ae10c6030011f700fe062680,0x3054c0ae10c6030011f700fe061680,0x30d0c2a623040f0009fb04c8601ec0,0x50a34161602663000f107600e30d98,0xc214442a1c244f001a72cc05060f0c,0xca10442a1c244f001a72cc05060f1c,0xe605864f000f07819803030618cde,0xb006056601c862c00f1e0070638dd8,0x3c0f71c071c7e0e0381c0000001df8,0xc884848a0950b24c6007887c028998,0xc814822a0552c2706006c931890e0c,0xd180a18481442b0520b30c02760f0c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_15_0 : ∀ p ∈ mp da_15_0 ++ (mp da_15_1 ++ (mp da_15_2 ++ (mp da_15_3 ++ (mp da_15_4 ++ (mp da_15_5 ++ (mp da_15_6 ++ (mp da_15_7))))))), St 0 1 [(10, 17635291972269)] 15 La_16 p :=
  st_append (bat_ok (by decide) (by decide) da_15_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_4 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_5 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_6 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_15_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_15_1 : ∀ p ∈ mp da_15_8 ++ (mp da_15_9 ++ (mp da_15_10 ++ (mp da_15_11 ++ (mp da_15_12 ++ (mp da_15_13))))), St 0 1 [(10, 17635291972269)] 15 La_16 p :=
  st_append (bat_ok (by decide) (by decide) da_15_8 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_9 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_10 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_11 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_15_12 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_15_13 (by decide +kernel))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_15 : (mp da_15_0 ++ (mp da_15_1 ++ (mp da_15_2 ++ (mp da_15_3 ++ (mp da_15_4 ++ (mp da_15_5 ++ (mp da_15_6 ++ (mp da_15_7)))))))) ++ ((mp da_15_8 ++ (mp da_15_9 ++ (mp da_15_10 ++ (mp da_15_11 ++ (mp da_15_12 ++ (mp da_15_13))))))) = TA := by decide +kernel

set_option maxRecDepth 9999 in
private def La_17 : List ℕ := [0x1ff03fe0ff87fc7fcffbffff000000000,0xc00000fffc001fc1fc3f8fe7f7ffe00000,0xe0003f0003f81fc1fc3f8fe7f7ffe00000,0xf0001f0003f81fc1fc3f8fe7f7ffe00000,0x8780f00003f81fc1fc3f8fe7f7ffe00000,0xf000007e01fbf03f001f87e3f3f7ff8000,0xf8000f803e000fc0fc1f87e3f3f7ff8000,0xfc00003e00f807cf81f07c01f1f3effc00,0x28e0a1c1380007e07f8003e1f1f3effc00,0x266083c0f00660007c0f83e1f1f3effc00,0x8c70801f9c031c31c1c07000f0f1e7bfc0,0x3f007e01f80003c03c079e0f0f01e7bfc0,0x9e0233103c1e019830c00e07070e39df8,0x55826610783c033000780e0f071e3bdc0,0x12a52546949c94f000a9d5900ac816431c]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_16_0 : ∀ p ∈ mp da_16_0 ++ (mp da_16_1 ++ (mp da_16_2 ++ (mp da_16_3 ++ (mp da_16_4 ++ (mp da_16_5))))), St 0 1 [(10, 17635291972269)] 16 La_17 p :=
  st_append (bat_ok (by decide) (by decide) da_16_0 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_16_1 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_16_2 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_16_3 (by decide +kernel))
    (st_append (bat_ok (by decide) (by decide) da_16_4 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_16_5 (by decide +kernel))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_16 : (mp da_16_0 ++ (mp da_16_1 ++ (mp da_16_2 ++ (mp da_16_3 ++ (mp da_16_4 ++ (mp da_16_5)))))) = La_16 := by decide +kernel

set_option maxRecDepth 9999 in
private def La_18 : List ℕ := [0x1ff01ff03fe0ff87fc7fcffbffff000000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_17_0 : ∀ p ∈ mp da_17_0, St 0 1 [(10, 17635291972269)] 17 La_18 p :=
  bat_ok (by decide) (by decide) da_17_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_17 : (mp da_17_0) = La_17 := by decide +kernel

set_option maxRecDepth 9999 in
private def La_19 : List ℕ := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ga_18_0 : ∀ p ∈ mp da_18_0, St 0 1 [(10, 17635291972269)] 18 La_19 p :=
  bat_ok (by decide) (by decide) da_18_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ea_18 : (mp da_18_0) = La_18 := by decide +kernel

set_option maxRecDepth 9999 in
private def La_20 : List ℕ := []

set_option maxRecDepth 9999 in
private def Z0 : List (ℕ × ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z0 : Z0.map Prod.fst = [] ∧ ∀ c ∈ Z0, shOk 20 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y0 : ∀ c ∈ [], ∃ c' ∈ Z0.map Prod.snd, (∀ x < 21, edgeBit c' 0 x = false) ∧
    ∀ x < 20, ∀ y < 20, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z0.1 ▸ sh_ok Z0 z0.2

set_option maxRecDepth 9999 in
private def Z1 : List (ℕ × ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z1 : Z1.map Prod.fst = [] ∧ ∀ c ∈ Z1, shOk 19 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y1 : ∀ c ∈ [], ∃ c' ∈ Z1.map Prod.snd, (∀ x < 20, edgeBit c' 0 x = false) ∧
    ∀ x < 19, ∀ y < 19, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z1.1 ▸ sh_ok Z1 z1.2

set_option maxRecDepth 9999 in
private def Lg1_21 : List ℕ := []

set_option maxRecDepth 9999 in
private def Z2 : List (ℕ × ℕ) := [(0x1ff01ff03fe0ff87fc7fcffbffff000000000, 0x7fc03fe03fe07fc1ff0ff8ff9ff7fc00000000000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z2 : Z2.map Prod.fst = La_18 ∧ ∀ c ∈ Z2, shOk 18 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y2 : ∀ c ∈ La_18, ∃ c' ∈ Z2.map Prod.snd, (∀ x < 19, edgeBit c' 0 x = false) ∧
    ∀ x < 18, ∀ y < 18, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z2.1 ▸ sh_ok Z2 z2.2

set_option maxRecDepth 9999 in
private def dg2_19_0 : Ds := [
(0x7fc03fe03fe07fc1ff0ff8ff9ff7fc00000000000,[0x530116ae02905c0,0x6c22a93d6e64c00,0x19120288e834c20],[3,6,10,14,18,22,26,30,34,70,66,62,58,54,50,46,42],[])]

set_option maxRecDepth 9999 in
private def Lg2_20 : List ℕ := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg2_19_0 : ∀ p ∈ mp dg2_19_0, StV [(11, 17635291972269)] 19 Lg2_20 p :=
  batV_ok (by decide) dg2_19_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg2_19 : (mp dg2_19_0) = Z2.map Prod.snd := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg2_21 : List ℕ := []

set_option maxRecDepth 9999 in
private def Z3 : List (ℕ × ℕ) := [(0x1ff03fe0ff87fc7fcffbffff000000000, 0x3fe03fe07fc1ff0ff8ff9ff7fc00000000000), (0xc00000fffc001fc1fc3f8fe7f7ffe00000, 0x1800000fefe0007f03f83f87f1fcfefe0000000), (0xe0003f0003f81fc1fc3f8fe7f7ffe00000, 0x1c0003f0001fc07f03f83f87f1fcfefe0000000), (0xf0001f0003f81fc1fc3f8fe7f7ffe00000, 0x1e0001f0001fc07f03f83f87f1fcfefe0000000), (0x8780f00003f81fc1fc3f8fe7f7ffe00000, 0x10f00f00001fc07f03f83f87f1fcfefe0000000), (0xf000007e01fbf03f001f87e3f3f7ff8000, 0x1e000007e00fcfc07e001f83f0fc7e7efc00000), (0xf8000f803e000fc0fc1f87e3f3f7ff8000, 0x1f0000f801f0003f01f81f83f0fc7e7efc00000), (0xfc00003e00f807cf81f07c01f1f3effc00, 0x1f800003e007c01f1f01f03e007c3e3e7df0000), (0x28e0a1c1380007e07f8003e1f1f3effc00, 0x51c0a1c09c0001f40fb8001f07c3e3e7df0000), (0x266083c0f00660007c0f83e1f1f3effc00, 0x4cc083c0780198000f80f81f07c3e3e7df0000), (0x8c70801f9c031c31c1c07000f0f1e7bfc0, 0x118e0801ece00c706381c038003c1e1e3cf7800), (0x3f007e01f80003c03c079e0f0f01e7bfc0, 0x7e007e00fc0000f0078078f03c1e01e3cf7800), (0x9e0233103c1e019830c00e07070e39df8, 0x13c0233081e078033030c00701c0e0e1c73b80), (0x55826610783c033000780e0f071e3bdc0, 0xab0266083c0f0066000780703c0e1e1cf3800), (0x12a52546949c94f000a9d5900ac816431c, 0x254a25464a4d2536000a9aac4015880b1061a0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z3 : Z3.map Prod.fst = La_17 ∧ ∀ c ∈ Z3, shOk 17 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y3 : ∀ c ∈ La_17, ∃ c' ∈ Z3.map Prod.snd, (∀ x < 18, edgeBit c' 0 x = false) ∧
    ∀ x < 17, ∀ y < 17, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z3.1 ▸ sh_ok Z3 z3.2

set_option maxRecDepth 9999 in
private def dg3_18_0 : Ds := [
(0x3fe03fe07fc1ff0ff8ff9ff7fc00000000000,[0x20468100eb328a0,0x414e3310520a400,0x2912a40c4709800],[3,6,10,14,18,22,26,30,34,66,62,58,54,50,46,42,37],[0x128c1ee6b16a4a0e629062080000003ff,0x12398a41883162d49441ee6800020041f]),
(0x1800000fefe0007f03f83f87f1fcfefe0000000,[0x18407145e932080,0x310f1194520bc00,0x4ac108c90d63940,0x18831218a093ce0],[3,6,10,14,18,22,26,54,50,46,42,38,34,964,2208,2108,2180,29,1856],[]),
(0x1c0003f0001fc07f03f83f87f1fcfefe0000000,[0x184071460932080,0x19ca1218128c040,0x5a54f6b012445c0,0x4b572431c07c540],[3,6,10,14,18,22,26,58,50,46,42,38,34,1732,2208,2104,960],[]),
(0x1e0001f0001fc07f03f83f87f1fcfefe0000000,[0x184071460932080,0x31ca120c528c000,0x4b1b2745e052160,0x482516a16e63d40,0x302478c06508880],[3,6,10,14,18,22,26,34,38,42,46,58,54,1604,2100,2208,2180,960],[]),
(0x10f00f00001fc07f03f83f87f1fcfefe0000000,[0xc45204c83c220,0x2c2233105209c00,0x5a9b06480f4b900,0x21ca0346030c840,0x8c46880ac238e0,0x20cc13945004a20,0x6b1114c80b7a9c0,0x804480caa3a0c0],[3,6,10,14,18,22,26,34,38,42,58,54,50,1472,2224,2080,69,964,29,2052],[]),
(0x1e000007e00fcfc07e001f83f0fc7e7efc00000,[0x24ea445e258580,0x5c22f525123b000,0x190a011832745a0,0x62df1525123c000,0x188802b62e0c8c0],[3,6,10,14,18,22,62,30,34,38,42,46,54,1852,2100,2204,2180,1604,836],[]),
(0x1f0000f801f0003f01f81f83f0fc7e7efc00000,[0x80ac208667c600,0x311f1194520c000,0x401b171d4c4bd60,0x4a9b2645c758100,0x1062f180c829c80,0x6340b748ef4c140,0x118a4182500be20],[3,6,10,14,18,22,62,30,34,38,42,54,50,1852,2204,69,836,2180],[]),
(0x1f800003e007c01f1f01f03e007c3e3e7df0000,[0x89915808d2b860,0x1df17193042d40,0x2919158c520b400,0x524123422f3b900,0x73c0a848cc42d20,0x208ac185b104960,0x4a0f001941745e0,0x8a0e43006a12420],[3,6,10,14,18,62,58,50,46,2092,38,34,30,26,69,708,2180,2072],[0x128b16a4a0f0798a473462080004201cf]),
(0x51c0a1c09c0001f40fb8001f07c3e3e7df0000,[0x1be068b04509000,0x2922f1b0520c000,0x31c0b749a853120,0x8d892444f81400,0x5a8f0445d203520,0x2907113e120b000,0x115920c60f20060,0x1062c800aa22460,0x1041163c8619ca0,0x41d6f531b233800],[3,6,10,14,18,42,38,30,26,1084,2084,1944,1476,2212,1560,1988,1600,2228,65,69,1840,2236,1724,708],[]),
(0x4cc083c0780198000f80f81f07c3e3e7df0000,[0x41ec208251ba20,0x2c5c120c1213e00,0x6352a440f104960,0x88882806e7c220,0x32dec3a80e4c900,0x20ca08b8527c020,0x425af6024b3a8c0,0x5313044807599a0],[3,6,10,14,18,50,26,42,34,1732,1832,2208,1472,1944,2096,2236,1976,1816,2224,700],[]),
(0x118e0801ece00c706381c038003c1e1e3cf7800,[0x212b540cd2b8e0,0x800ed3154c4ad00,0x8088189cc8ada0,0x20d915b9f200820,0x42612028ae334e0,0x4652098d7b960,0x63d640482619440,0x702508b54249100],[3,6,10,14,54,46,38,34,26,22,1856,1988,17,49,2092,956,61],[]),
(0x7e007e00fc0000f0078078f03c1e01e3cf7800,[0x48518a0a7a620,0x18ef4322d2ba00,0x802418bc4819c80,0x298e94018f741a0,0x888c1817154120,0x10c120917154120,0x41cb2019b063dc0],[3,6,10,14,22,26,30,66,62,54,50,42,38,17],[]),
(0x13c0233081e078033030c00701c0e0e1c73b80,[0x220933ce153160,0x1c5807b8326c040,0x225ca2a0f233400,0x52d004c08f3c8c0,0x398aa241325b800,0x1205539613c4c0,0x4914d5824629d00,0x10e2e7b2400b600,0x602506bdc912060,0x181e40b8506b220],[3,6,10,18,42,26,34,960,2088,1680,1212,1476,1960,1816,1568,2192,1712,1972,53,2232,1560,61,1808,49,1696,1952,452],[]),
(0xab0266083c0f0066000780703c0e1e1cf3800,[0x8a24041af1b1c0,0x10c120c48e7b600,0x112257b81068c20,0x5262b33d0d64800,0x9b00bdca24460,0x62a0943cf25c400,0x59d202c15241180,0x418e02c57263940,0x10068245cf83420,0x282484b9443b4c0],[3,6,10,1604,1600,532,2216,1340,1968,1824,2092,1700,540,1816,1468,2208,1704,1088,836,1956,1688,556,1820,564,53,1936,2224,57,696,1092,548,1812,2108,824,400],[]),
(0x254a25464a4d2536000a9aac4015880b1061a0,[0x3e045c467625c0,0x61a087a9c304880,0xb56a4a0f211400,0x5c43013ca74c800,0x70e26821e464800,0xa0e628c52029a0,0x394500062d5a920,0x1071321ed72980,0x82587715eb04a20,0x4102c6b95200cc0,0xd812395043cc0,0x8816449dc578a00,0x7b8ec4917204600,0x6116389a0e7c800,0x11d0952da1048a0,0x100a63a5516ac20,0x49c0f2c96d88600,0x49c018adb013ca0,0x41e57312488d60,0x288110c8ed4a160,0x5048518812419a0,0x83c0774a2c58d20,0x1040b6c8a64a0e0],[3,388,1456,448,1576,1700,1208,1308,1824,956,1044,1944,704,2192,172,564,2060,324,776],[])]

set_option maxRecDepth 9999 in
private def dg3_19_0 : Ds := [
(0x7fe03fe03fe07fc1ff0ff8ff9ff7fc00000000000,[0x2040910ceb32900,0x414e3310530a400,0x741aa8bd7264c00],[75,3,6,10,14,18,22,26,30,34,66,62,58,54,50,46,42],[]),
(0x7c0021f0000fe01fc07f03f83f87f1fcfefe0000000,[0x3141314a2338480,0x20ccd28a3209c00,0x4a14e62e13049e0,0x20e282c80711820],[75,3,2336,34,38,42,46,62,58,54,6,10,14,18,22,26],[]),
(0x400fe1f80638ec71ce3871c00380701c7070e000000,[0x806f144ae234c0,0x68c48005d139120,0x4461aa2921ca0,0xa627121a304dc0,0x5b01253d24418e0,0x18924444ee0b400,0x53248582703bd20,0x7c0ac218135c540],[75,3,62,54,6,10,18,22,46,42,34,30,1192,1564,49,37,13,412,25,2116],[])]

set_option maxRecDepth 9999 in
private def Lg3_19 : List ℕ := [0x7fe03fe03fe07fc1ff0ff8ff9ff7fc00000000000,0x7c0021f0000fe01fc07f03f83f87f1fcfefe0000000,0x400fe1f80638ec71ce3871c00380701c7070e000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg3_18_0 : ∀ p ∈ mp dg3_18_0, StV [(11, 17635291972269)] 18 Lg3_19 p :=
  batV_ok (by decide) dg3_18_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg3_18 : (mp dg3_18_0) = Z3.map Prod.snd := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg3_20 : List ℕ := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg3_19_0 : ∀ p ∈ mp dg3_19_0, StV [(11, 17635291972269)] 19 Lg3_20 p :=
  batV_ok (by decide) dg3_19_0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg3_19 : (mp dg3_19_0) = Lg3_19 := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg3_21 : List ℕ := []

set_option maxRecDepth 9999 in
private def Z4 : List (ℕ × ℕ) := [(0x1fe07f83fc3fc7f9feffff0000000, 0x1fe03fc0ff07f87f8ff3fdfe000000000), (0xc00003ffe001fc3f8fe7f7ffe00000, 0xc00001fdf8003f83f87f1fcfefe0000000), (0xe00001fbf03f001f87e3f3f7ff8000, 0xe00000fcfc07e001f83f0fc7e7efc00000), (0xf0003e000fc0fc1f87e3f3f7ff8000, 0xf0001f0003f01f81f83f0fc7e7efc00000), (0x8781e0000fc0fc1f87e3f3f7ff8000, 0x8780f00003f01f81f83f0fc7e7efc00000), (0xe0007c001fc1fc3f8fe7f7ffe00000, 0xe0003e0007f03f83f87f1fcfefe0000000), (0xf00001f80fdf03e007e3f3f7ff8000, 0xf00000fc03f3e03e003f0fc7e7efc00000), (0xf80000f807cf81f07c01f1f3effc00, 0xf800007c01f1f01f03e007c3e3e7df0000), (0xf0003c001fc1fc3f8fe7f7ffe00000, 0xf0001e0007f03f83f87f1fcfefe0000000), (0xf8001e00f000fc1f87e3f3f7ff8000, 0xf8000f003c001f81f83f0fc7e7efc00000), (0xfc0000f807c07cf03c1e01f3effc00, 0xfc00007c01f00f8f01e07803e3e7df0000), (0xc780e0070000fc1f87e3f3f7ff8000, 0xc7807001c0001f81f83f0fc7e7efc00000), (0x1fc070fb87f87c00000001f3effc00, 0x1fc0387ce1f70f8000000003e3e7df0000), (0x3f80c1fe0fc0000007e3f3f7ff8000, 0x3f8060fd83f00000003f0fc7e7efc00000), (0x3fe0ff87fc7fcffbffff000000000, 0x3fe07fc1ff0ff8ff9ff7fc00000000000), (0x607ffe000000001f87e3f3f7ff8000, 0x607eff0000000001f83f0fc7e7efc00000), (0x9801800107ef800ffc01f1f3effc00, 0x9800c00041f5f000fbe007c3e3e7df0000), (0x9c018001f8207cf003e1f1f3effc00, 0x9c00c0007e040f8f001f07c3e3e7df0000), (0x91c18001f8207f8003e1f1f3effc00, 0x91c0c0007e040fb8001f07c3e3e7df0000), (0x93c18001f8207f0003e1f1f3effc00, 0x93c0c0007e040fb0001f07c3e3e7df0000), (0x903f800107ef82007c01f1f3effc00, 0x903ec00041f5f02003e007c3e3e7df0000), (0x9e018000c3f3c00781ef0f01e7bfc0, 0x9e00c00030f67800780f3c1e01e3cf7800), (0x1c01c00178087c0f83fe01f3effc00, 0x1c00e0005e010f80f81f7803e3e7df0000), (0xa60160043c003d87e1ef0f01e7bfc0, 0xa600b0010f0007987b0f3c1e01e3cf7800), (0xa0e1600403ce01f87e00f0f1e7bfc0, 0xa0e0b00100f1c01f83f003c1e1e3cf7800), (0xa01f60043c0c0187e1ef0f01e7bfc0, 0xa01eb0010f0180187b0f3c1e01e3cf7800), (0xa6016000f833800f83e1f1f3effc00, 0xa600b0003e067000f81f07c3e3e7df0000), (0x8f01c0019c063cc781e0f70e07bfc0, 0x8f00e0006700c78c780f03ce0e03cf7800), (0xa1c16000f83c000f83e1f1f3effc00, 0xa1c0b0003e078000f81f07c3e3e7df0000), (0x83e1c0019c063cc7b1f8f00007bfc0, 0x83e0e0006700c78c798f63c00003cf7800), (0x93c1300478207f0003e1f1f3effc00, 0x93c098011e040fb0001f07c3e3e7df0000), (0x3801980238007c0ffc01f1f3effc00, 0x3800cc008e000f80fbe007c3e3e7df0000), (0x3301b0021c003c07b1f8f70e07bfc0, 0x3300d80087000780798f63ce0e03cf7800), (0x30c1b00078007fc003e1f1f3effc00, 0x30c0d8001e000fbc001f07c3e3e7df0000), (0x1e01980238107c0f9c01f1f3effc00, 0x1e00cc008e020f80f8e007c3e3e7df0000), (0xa00f70047000e01f87e3f3f7ff8000, 0xa00eb8011c001c01f83f0fc7e7efc00000), (0x8f01038780063cc781e0f70e07bfc0, 0x8f0081c1e000c78c780f03ce0e03cf7800), (0x91c1380438207f8003e1f1f3effc00, 0x91c09c010e040fb8001f07c3e3e7df0000), (0x380198023c03c007fe00f0f1e7bfc0, 0x3800cc008f0078007bf003c1e1e3cf7800), (0x3301b0007c01c33801e0f0f1e7bfc0, 0x3300d8001f003833800f03c1e1e3cf7800), (0x2e01e00043c03d781e00ff01e7bfc0, 0x2e00f00010f0079780f003de01e3cf7800), (0x7801e00007c07df07c01f1f3effc00, 0x7800f00001f00f9f03e007c3e3e7df0000), (0xc01e7804c033c00781ef0f01e7bfc0, 0xc01e3c0130067800780f3c1e01e3cf7800), (0x8781e00031c31d9c670070771c1df8, 0x8780f0000c706399c33801c0e70e073b80), (0x860fe00031c31d9c670c0c071c1df8, 0x860ef0000c706399c3383018070e073b80), (0x6061780003cf00781e00f0f1e7bfc0, 0x6060bc0000f1e00780f003c1e1e3cf7800), (0x40f1f00001c780f003e1f1f3e39c00, 0x40f0f8000070f00f001f07c3e3e1c70000), (0x38019c021c01c007fe00f0f1e7bfc0, 0x3800ce00870038007bf003c1e1e3cf7800), (0x3c018e020e00e003bf1f8070e39df8, 0x3c00c70083801c0039f87e00e0e1c73b80), (0x28e19c021c200207f000f0f1e7bfc0, 0x28e0ce00870400207b8003c1e1e3cf7800), (0x3c01cc011c01c00781ff00f1e7bfc0, 0x3c00e60047003800780f7c01e1e3cf7800), (0x3981d8010e00e00380ec7c771c1df8, 0x3980ec0043801c00380731d8e70e073b80), (0x3861d8003c030007f800f0f1e7bfc0, 0x3860ec000f0060007bc003c1e1e3cf7800), (0x2f01cc011c01c10781e700f1e7bfc0, 0x2f00e60047003810780f1c01e1e3cf7800), (0x3e01780403c3c0781e00f0f1e7bfc0, 0x3e00bc0100f0780780f003c1e1e3cf7800), (0x7c01f0007807800f83e1f1f3effc00, 0x7c00f8001e00f000f81f07c3e3e7df0000), (0xa0e07c0703ce00380e00f0f1e7bfc0, 0xa0e03e01c0f1c003807003c1e1e3cf7800), (0x3300b38383c03c38301800f1e7bfc0, 0x330059c0e0f0078381806001e1e3cf7800), (0x38e1638403ce01c07000f0f1e7bfc0, 0x38e0b1c100f1c01c038003c1e1e3cf7800), (0xa600678703c3c1806000f0f1e7bfc0, 0xa60033c1c0f07818030003c1e1e3cf7800), (0x7e01f80003c03c079e0f0f01e7bfc0, 0x7e00fc0000f0078078f03c1e01e3cf7800), (0x998001f8f1cf1d83e0e383871c0000, 0x998000fc3c71e3983b070e07070e000000), (0x701fc079c01c03801e0f0f01e7bfc0, 0x701ee03c7003803800f03c1e01e3cf7800), (0x453128c6000de243cc00787c039df8, 0x453094618001bc243a6001d0ec01c73b80), (0x43c128c6000de243cc087073039df8, 0x43c094618001bc243a6021c0e301c73b80), (0x478121c60007e303b8038070e39df8, 0x478090e18000fc3039c00e00e0e1c73b80), (0x1300380700043d381e00f701e7bfc0, 0x13001c01c000879380f003ce01e3cf7800), (0xc10e380700051d5c17047b881c1df8, 0xc10e1c01c000a395c0b811d7080e073b80), (0x453148c4181c633010e0787c039df8, 0x4530a46106038c33008701d0ec01c73b80), (0x4cc160c46011e0f000f98070e39df8, 0x4cc0b06118023c0f00076600e0e1c73b80), (0x540f483c30141e60471c03871c1df8, 0x540ea41d0c0283a602387007070e073b80), (0x8b01407cc0103f800e0f0701e7bfc0, 0x8b00a03d300207b800703c0e01e3cf7800), (0x33060c6c001e043ec08707c039df8, 0x3303061b0003c043b6021c0ec01c73b80), (0x2b06186c003c007f800f071e3bdc0, 0x2b030c1b00078007bc003c0e1e1cf3800), (0x14c060c66001e003bc198070e39df8, 0x14c0306198003c0039e06600e0e1c73b80), (0x12c06606c0036003e3027074e3e1f8, 0x12c03301b0006c003b1809c0e4e1d83b80), (0xc2066186300cc007f800f0c1e7bfc0, 0xc20630c18c0198007bc003c181e3cf7800), (0x3c033061814614390f18073039df8, 0x3c0198186028c1438874600e301c73b80), (0x1a0036063010e10380e38f80e39df8, 0x1a001b018c021c1038070e1f00e1c73b80), (0x19803c066010e10380e38470fc1df8, 0x19801e0198021c1038070e08e0ee073b80), (0xc20636063014c10781f300c1e7bfc0, 0xc2061b018c029810780f4c0181e3cf7800), (0x880f58040e201e600703f3f7ff8000, 0x880eac01038403a600380fc7e7efc00000), (0x4ac11e0401fc007c13038180e39df8, 0x4ac08f0100778007c0980e0300e1c73b80), (0x1f128c498246243cc087870039df8, 0x1f0946126048c243a6021d0e001c73b80), (0x560136040e2b020387007f80e39df8, 0x56009b0103856020383801df00e1c73b80), (0x538136040e2b020387107380e39df8, 0x53809b0103856020383841c700e1c73b80), (0x19805c0780023c07a60700f607bfc0, 0x19802e01e000478079301c01e603cf7800), (0x2198819fc000000781ef0f0061b300, 0x219840cdf0000000780f3c1e0060cc6000), (0x115870c76001e02000fe0070638dd8, 0x11583861d8003c0200077800e061c33980), (0x1ac05e0730041c03c30071870c1df8, 0x1ac02f01cc0083803a1801c30706073b80), (0x27807605b020c007a60300f1e7bfc0, 0x27803b016c04180079300c01e1e3cf7800), (0x4f01c38003de03c001e0f70e07bfc0, 0x4f00e1c000f3c03c000f03ce0e03cf7800), (0xb00f0e018e1f03e000e073871c1df8, 0xb00e87006383e03e000701c7070e073b80), (0xb00e3e078e0700e000e073871c1df8, 0xb00e1f01e380e00e000701c7070e073b80), (0x8f00c07e7c1803000e0700f1e7bfc0, 0x8f00603d9f03003000701c01e1e3cf7800), (0x4c71c0387018e31c00e073f7ff8000, 0x4c70e01c1c031c31c00701c7e7efc00000), (0x7e01f80fc01fc3f8fe0f0f1e00000, 0x7e00fc03f003f83f87f03c1e1e0000000), (0x83e0c07f9c0600c031f8f00007bfc0, 0x83e0603de700c00c018f63c00003cf7800), (0x2cc0e3049e001dcc3300767ce001f8, 0x2cc071812780039cc19801ccece0003b80), (0x86718038f00f01e3f8e000071c1df8, 0x8670c01c3c01e01e3bc70000070e073b80), (0x7e1e600cc0cc187e1e00001e7bfc0, 0x7e0f300330198187b0f000001e3cf7800), (0x1cc063c51e281cc000f9867ce001f8, 0x1cc031e14785038c0007660cece0003b80), (0x28e14384e0003e07f000f0f1e7bfc0, 0x28e0a1c1380007a07b8003c1e1e3cf7800), (0x26610783c033000781e0f0f1e7bfc0, 0x266083c0f0066000780f03c1e1e3cf7800), (0x261f1f8303f3c18060000001e7bfc0, 0x261e8fc0c0f678180300000001e3cf7800), (0x17807601be271c1c20e07380001df8, 0x17803b006f84e381c10701c70000073b80), (0x61398498c03000a9d5853ac8164c1e, 0x6138c24c3006000a9aac14d5880b1301b0), (0x22a89864cc3000f841ec0031e5bec0, 0x22a84c313306000f820f300061e2cf5800), (0x26a09984f03000e64660c03671b31e, 0x26a04cc13c06000e623303006668cc61b0), (0x256097049b3000b652700931898f1e, 0x25604b8126c6000b629340126184c361b0), (0x2546949c94f000a9d5900ac816431e, 0x25464a4d2536000a9aac4015880b1061b0), (0x901f980103e3c3801e033331e7b300, 0x901ecc0040f4783800f00cc661e3cc6000), (0x228a8b84f0300069e5813025840f1c, 0x228a45c13c0600069b2c04c045820361a0), (0x23288b84f0300069e5813035060e1e, 0x232845c13c0600069b2c04c065030341b0), (0xc380303e0e071ce3bf1f8000001df8, 0xc380181d8380e38e39f87e000000073b80), (0x998198010ce33019e18c3c3618331e, 0x9980cc00433466019b0c30d8660c0c61b0), (0x918798010ce33218618c3c3618331e, 0x9186cc0043346621830c30d8660c0c61b0), (0x20b898644f300099d9833c0671801e, 0x20b84c3113c600099acc0cd80668c001b0), (0x602b8218e03800b811e0f0fe063e80, 0x602ac10c3807000b808f03c1ee030f5000), (0x60398218e03800b811e0f0fe063cc0, 0x6038c10c3807000b808f03c1ee030f1800), (0xc218901d0c23030620730c0679b31e, 0xc218480d4304603061034c18066ccc61b0), (0xc40688650c23030620730c0679b31e, 0xc40644314304603061034c18066ccc61b0), (0xa0262e0510ec02580184f0f1f83f00, 0xa026170144358025800c13c1e1ec0f6000), (0xa02a2e0510ec02460607333666321c, 0xa02a17014435802460301cc666630c41a0), (0x8c104b050e2c0203980f0980e39df8, 0x8c1025814385802038c03c1300e1c73b80), (0x52a941c6320c306387403041e0c9c, 0x52a4a0d18c4183061c35006040f0311a0), (0x29a09584782033c00464313066331e, 0x29a04ac11e04063c002310c260630c61b0), (0x6067819bc03c000781ef0f01e7b300, 0x6066c0ccf0078000780f3c1e01e3cc6000), (0x82e0d01e40c3c218599308c061b31e, 0x82e0680d9030782182cc4c118060cc61b0), (0x95402a843c3c00098464c8c061b31e, 0x954015410f078000982313118060cc61b0), (0x4c310f0600181c33bc1e0070ec61f8, 0x4c3087818003038339e07800e0e6183b80), (0x8f00833b61ce613c0f00760c0001f8, 0x8f00419cd871cc13c07801cc0c00003b80), (0x438ef03e0e0700e03f1f8000001df8, 0x438e781d8380e00e01f87e000000073b80), (0xe0001e0301f0e1e0780070771c1df8, 0xe0000f00c0761c1e03c001c0e70e073b80), (0xf800019803cc307878033331e7b300, 0xf80000cc00f1860783c00cc661e3cc6000), (0x304cc0ae10c6030011f700fe062680, 0x304c60558430c030008f5c01ee03095000), (0x3054c0ae10c6030011f700fe061680, 0x305460558430c030008f5c01ee03055000), (0x30d0c2a623040f0009fb04c8601ec0, 0x30d0615188c081b0004f6c098860075800), (0x50a34161602663000f107600e30d98, 0x50a2a0b05804cc30007841cc00e1833180), (0xc214442a1c244f001a72cc05060f0c, 0xc2142214870489b000d34b1805030360a0), (0xca10442a1c244f001a72cc05060f1c, 0xca102214870489b000d34b1805030361a0), (0xe605864f000f07819803030618cde, 0xe602c313c001e0780cc00c06060c319b0), (0xb006056601c862c00f1e0070638dd8, 0xb00602b180710c2c00787800e061c33980), (0x3c0f71c071c7e0e0381c0000001df8, 0x3c0eb8e01c70fc0e01c070000000073b80), (0xc884848a0950b24c6007887c028998, 0xc884424482521624c3001e10ec01423180), (0xc814822a0552c2706006c931890e0c, 0xc81441148152582703001b1261848340a0), (0xd180a18481442b0520b30c02760f0c, 0xd18050c12050853051054c18026b0360a0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem z4 : Z4.map Prod.fst = La_16 ∧ ∀ c ∈ Z4, shOk 16 c = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem y4 : ∀ c ∈ La_16, ∃ c' ∈ Z4.map Prod.snd, (∀ x < 17, edgeBit c' 0 x = false) ∧
    ∀ x < 16, ∀ y < 16, edgeBit c' (x + 1) (y + 1) = edgeBit c x y := z4.1 ▸ sh_ok Z4 z4.2

set_option maxRecDepth 9999 in
private def dg4_17_0 : Ds := [
(0x1fe03fc0ff07f87f8ff3fdfe000000000,[0x62570501e2705a0,0x20468100ea324a0],[3,6,10,14,18,22,26,30,38,42,46,50,54,58,62,65,33,2084,1028],[0x8c1ee6b16a4a0e629062080000001ff,0x8b9ac5a92881cc520c4178000200203,0x89cc520c418358b5250f70000400207,0x89cc520c418316a4a1ee6800060020f,0x89cc520c4183dcd62d494000080021f,0x89cc520c4183dcd62d4940000a0023f,0x89cc520c4183dcd62d4940000c0027f,0x8b9ac5a92883ce62906208000e002ff,0x8b58b5250f71cc520c4180000400603,0x8b16a4a0f0798a41882e68001000607,0x898a4188307ad4941dcd6000120060f,0x8b16a4a1ee69cc520c4180000600e03,0x8ad4941dcd618a41883078001200e07,0x8a92839a0f71483105ac58001400e0f,0x8bdcd62d4941cc520c4180000801e03,0x8bdcd62d4941cc520c4180000a03e03,0x8bdcd62d4941cc520c4180000c07e03,0x8bce6290620b9ac5a92880000e0fe03,0x8a0e6290620c1ee6b16a4800001fe01]),
(0xc00001fdf8003f83f87f1fcfefe0000000,[0x80467100c92a080,0x310f0194510b800,0x241c838c4609400,0x822e80cc2290e0],[3,6,10,14,18,22,26,50,46,42,38,34,960,2052,65,1976,2080,29,1724],[0x8c1ee6b16a4a0e629062080016040ff,0x8c1ee6b16a4a0e629062080018100ff,0x8c1ee290620b5283998b50001a1010f]),
(0xe00000fcfc07e001f83f0fc7e7efc00000,[0x1060d180c829c80,0x2920d1b85109800,0x311b0194510b800,0x20dc76c04609400,0x2846e110d16c000,0x189c7241a609400],[3,6,10,14,18,22,54,46,42,38,34,30,832,2052,1972,65,2076,25,1596,57],[0x8c1ee6b16a4a0e62906208001c0607f,0x8c1ee6b16a4a0e62906208001e1007f,0x8c1ed61483105cb525073000201008f]),
(0xf0001f0003f01f81f83f0fc7e7efc00000,[0x18025141e732080,0x42d916c1c051d20,0x5250b381c16c180,0x5a9b0625113b800,0x3b60e0316850520,0x4a1c16c18b3a800,0x5360c4b9113ac00,0x4ad0051db1641c0],[3,6,10,14,18,22,54,50,42,38,34,30,1472,2076,1968,2052,45,828,65,57],[0x8c1ee6b16a4a0e62906208002207f81,0x8c1eb525ac41cc520c4170002410383,0x8c1ea4a1cd398a41882c58002610387,0x8c1ee6b16a4a0e62906208002810f81]),
(0x8780f00003f01f81f83f0fc7e7efc00000,[0x4451c1ec32c80,0x4280e3c56963da0,0x6b9305022859d80,0x5810e3c12268580,0x180440be082a4c0,0x5258f5c40e434e0,0x6b1103b82a5a400,0x3b1ed02d4248500,0x4a18f5a82e3b400],[3,6,10,14,18,22,54,50,46,38,34,30,1856,2092,1948,61,41,2052,828,1924,57,65],[0x8c1e8399cc5a92520c4168002a00983,0x8c1eb525cd41cc520c4160002c00b83,0x8be0c5a928399c520c4168002a01883,0x8c1ed62d4941cc520c4170002e01983,0x8be0d41ccb525c520c4160002c03883,0x8c1ee6b16a4a0e62906208003007f81,0x8c1e941cce62d4520c4168003208383,0x8c1e8398ae5a9241882d60003408387,0x8c1ee6b16a4a0e62906208003608781,0x8be0e62d4941cc520c4168003213803,0x8be0e5a928398a41882d60003413807,0x8be0a4a0ee6b1662906208003617801]),
(0xe0003e0007f03f83f87f1fcfefe0000000,[0x80467100c92a080,0x2145109c60341e0,0x190ed300457c020,0x30c117c0e1208a0,0x241e838c4609400,0x2be033105109c00],[3,6,10,14,18,22,26,54,46,42,38,34,1600,2080,1972,2052,29,956,65],[0x8c1ee6b16a4a0e629062080038080ff,0x8c1ee69483105283998b50003a0a00f,0x8c1ee6b16a4a0e62906208003c100ff,0x8c1ed620e62b8831056a48003e1010f]),
(0xf00000fc03f3e03e003f0fc7e7efc00000,[0x1060c180c829c80,0x2920c1b45109800,0x10cce285b001180,0x20ca03320d0c440,0x20da76404609400,0x118a020d906c420,0x189a72418609400],[3,6,10,14,18,22,58,30,34,38,42,50,1720,1968,2052,2076,832,25,65,53],[0x8c1ee6b16a4a0e6290620800400307f,0x8c1ee6b0a41882941ccb50004207007,0x8c1ee6b16a4a0e6290620800441007f,0x8c1cd62c83105ea4a0e62800461008f]),
(0xf800007c01f1f01f03e007c3e3e7df0000,[0x48e18965641a0,0x291915c1a118040,0x104035c1a629c80,0x6b1650442f1b880,0x10c25201865c1a0,0x8cac209b004560,0xb20d02ca620860,0x49d013004a1be00,0x189a66416509000],[3,6,10,14,18,58,26,30,34,38,50,46,1720,1964,2052,2072,65,21,704,53],[0x8c1ee6b16a4a0e6290620800480383f,0x8c1ee62d4520c414a0e668004a07803,0x8c1ee6b16a4a0e62906208004c1003f,0x8c1cd525041882f62ce628004e1004f,0x8c1ee4a0e6291ac5a862080050100cf,0x8c1ee4a0ed618a45a862080052101cf]),
(0xf0001e0007f03f83f87f1fcfefe0000000,[0x241e838c4609400,0x2be033105109c00,0x218a11be0704440,0x48513e03330e0,0x310510960f38060,0x8a0f180892a0c0,0xc50784cc234a0],[3,6,10,14,18,22,26,34,38,42,54,50,1472,1968,2080,29,956,61,2052],[0x8c1ee6b16a4a0e629062080054080ff,0x8c1ed63907314831056a4800560900f,0x8c1ee6b16a4a0e629062080058100ff,0x8c1ed62d4943883104e628005a1010f]),
(0xf8000f003c001f81f83f0fc7e7efc00000,[0x180ab305d0111e0,0x23e0e28c5109800,0x20de77404609400,0x33a1103c6228480,0x288c0191f174020,0x8064141e829cc0,0x5b40a644ee4bd00,0xbc05138cc1ac80,0x189e7241c609400],[3,6,10,14,18,22,58,30,34,38,50,46,1720,2076,1964,65,25,832,61],[0x8c1ee6b16a4a0e62906208005c0c07f,0x8c1cd62de8398a41882a48005e0c807]),
(0xfc00007c01f00f8f01e07803e3e7df0000,[0x4ad209435c180,0x291715418118040,0x44b20d50618a0,0x5b0035442e2bc80,0xae0c028a620860,0x6822673d0b4b0e0,0x189865c14509000,0x581446046e2b440,0x1844b2915064400],[3,6,10,14,18,58,54,46,42,1960,34,30,26,1588,2072,65,21,1540,704,61,49],[0x8c1ee6b16a4a0e62906208006001c3f,0x8c1ac7ad4941cc520c4170006203c03,0x8c128398a47b9ac5a862080064100cf,0x8c18b52507798a473462080066101cf]),
(0xc7807001c0001f81f83f0fc7e7efc00000,[0x180a7305d0111e0,0x311d0194510bc00,0x23e0e28c5109800,0x20deb7404609400,0x2903100c4e83cc0,0x1060e180cc2ac80,0x524f1021af63960,0x785c6100a821c60,0x3a92c0456f6b900,0x189eb241c609400],[3,6,10,14,18,22,58,30,34,38,1336,50,46,2092,832,65,25],[]),
(0x1fc0387ce1f70f8000000003e3e7df0000,[0x10570500ac21860,0x291715418118040,0x41d310194e63d60,0x52da703102484c0,0x424d101dab729e0,0x605655008719840,0x2888c1857154000],[3,6,10,14,18,58,54,46,42,34,30,26,1192,37,1560,2100,21,704],[]),
(0x3f8060fd83f00000003f0fc7e7efc00000,[0x68586100a821c60,0x3106d115910c000,0x520113ad8f6b920,0x42dae53d913a400,0x424f102dcc535e0],[3,6,10,14,18,22,58,30,34,38,42,50,1456,1692,1668,53,2104,832],[]),
(0x3fe07fc1ff0ff8ff9ff7fc00000000000,[0x20468100eb328a0,0x494e14104604460,0x2912a40c4709800],[3,6,10,14,18,22,26,30,34,62,58,54,50,46,42,37],[0x8c1ee6b16a4a0e629062080068003ff,0x898a4188305a9283bdcd60006a0041f]),
(0x607eff0000000001f83f0fc7e7efc00000,[0x705a6100a821c60,0x3106e115b10bc00,0x62d4e425b13c000,0x5b0094460e534e0],[3,6,10,14,18,22,54,820,46,42,38,34,30,1820,57,1588,1796,49,25,1984,2108],[]),
(0x9800c00041f5f000fbe007c3e3e7df0000,[0x19e83c18148940,0x19431011af82c40,0x4a811320f0639e0,0x190310156d7c040,0x29070135f10ac00,0x424d1532003bdc0,0x4a1903a9f133800,0x324ee7c19152000],[3,6,10,14,18,38,34,30,26,1344,700,1944,2052,1844,1924,41,2072,1456,21,65,1592,1708],[]),
(0x9c00c0007e040f8f001f07c3e3e7df0000,[0x18986241ee09400,0x49cca435f104160,0x2b20f20c510b800,0x291f01b8510b000,0x285d113e0c18080,0x29070139f10b000,0x780e33320b12820,0x3a4cf4023053560,0x4a1503b5f132c00],[3,6,10,14,18,42,34,30,26,700,1924,1720,1944,1216,61,1576,2072,37,1840,21,1460,2068],[]),
(0x91c0c0007e040fb8001f07c3e3e7df0000,[0x1b20673c4509000,0x2b20f20c510b800,0x18989241ee09400,0x20dee1419109400,0x291f01b8510b000,0x188310148f73200,0x3a1ed045265b140,0x105ee600a721860,0x4a8f0402265bda0,0x29070139f10b000,0x781434b20711820,0x320093c5ac5bd40],[3,6,10,14,18,42,38,30,26,700,1924,1720,1956,1072,61,1560,2084,21,704,45,1076,49],[]),
(0x93c0c0007e040fb0001f07c3e3e7df0000,[0x1b20673c4509000,0x49d515b1af30100,0x20dee1419109400,0x2b20f20c510b800,0x105ee600a721860,0x115cf1903064400,0x4254c59c117b4c0,0x41d2d798115b140],[3,6,10,14,18,42,34,30,26,700,1924,1720,1960,1200,61,1560,2088,49,37,704,1204,21],[]),
(0x903ec00041f5f02003e007c3e3e7df0000,[0x600c93bdc150900,0x20daf1317109400,0x3a50c83dd1028c0,0x3a4d1029cc43e00,0x2141108c4c5bda0,0x2822d62c4123c60],[3,6,10,14,18,38,34,30,26,1340,688,1944,1540,1720,61,1964,49,21,41,1840,692,1472],[]),
(0x9e00c00030f67800780f3c1e01e3cf7800,[0x315093816e641e0,0x189454c1ed09000,0x5240d7c42c22c60,0x398112b20b43dc0,0x189514c1ed08080,0x2260f1a8510b400,0x398af4022e64160,0x189af205514c000,0x29dcc43e3030160],[3,6,10,14,46,38,30,26,22,1324,1084,1924,1720,1940,61,1088,41,1332,33,2052,17,49,1572],[]),
(0x1c00e0005e010f80f81f7803e3e7df0000,[0x808040bdc7198a0,0x22a117b840184a0,0x3a01132e0c7b520,0x4b5f1332003ad00,0x8c8d2804f72a00,0x4a1703b5f133000,0x425b103d9039960,0x291ea1b8510c000],[3,6,10,14,18,34,30,26,1216,1212,2072,1328,1944,1844,2052,1964,1856,61,1592,2108,21,1448,704,2100],[]),
(0xa600b0010f0007987b0f3c1e01e3cf7800,[0x14cb7c1a2404e0,0x3b6115bd80414c0,0x20c3102a0913dc0,0x31c112a18d5be00,0x2083100d4e7c120,0x189514c1ee08080,0x41db032df12b000,0x19130139f10a800],[3,6,10,14,46,38,30,26,22,576,2052,1700,1084,1940,1836,2068,1924,1336,1588,33],[])]

set_option maxRecDepth 9999 in
private def dg4_17_1 : Ds := [
(0xa0e0b00100f1c01f83f003c1e1e3cf7800,[0x236115bd8118040,0x60d13d8822460,0x10c310116f83580,0x539f03822641520,0x299ee045074b540,0x111915be0d08060,0x189b00056523d80,0x191b012df10b000,0x400ae7c0c148940,0x424d03822f71540,0x2bdcd544083a4c0],[3,6,10,14,46,38,34,26,22,572,1924,1836,1344,2080,1684,1952,61,1588,2052,952,53,17],[0x8c1ee6ad431058941cc520006c0a067]),
(0xa01eb0010f0180187b0f3c1e01e3cf7800,[0x18eb2b60f40580,0x205514b5cf18040,0x3a1915be00334a0,0x100291bdcd51480,0x398112a16d63e00,0x2081108d2d53dc0,0x3b6115bd85400c0,0x34a65bd82404e0,0x4360f59cd12b000,0x3b60063d68344a0,0x10d2d0822e229e0],[3,6,10,14,46,38,30,26,22,1084,1940,1836,564,1668,2084,61,1956,53,1088,568],[0x8c1ee6b16a4a0e62906208006e0a067]),
(0xa600b0003e067000f81f07c3e3e7df0000,[0x189a6241ee09400,0x3aa0963d6834400,0x1948073e0d14420,0x2b9f16c06020440,0x3215049d9103d60,0x3a01132a0f5a580,0x191b1141e00b8a0,0x804d83dc629c60,0x29070139f10b400,0x41d504adf133000],[3,6,10,14,18,46,26,30,38,1088,1700,2072,1084,1836,1944,2052,1924,33,1592,1844,21,700],[]),
(0x8f00e0006700c78c780f03ce0e03cf7800,[0x335ec5c15129c00,0x10c310260f221c0,0x880e7c10619480,0x52c0d7c4a8324e0,0x398112ae0f629a0,0x10d114c1e023820,0x402224bdca22c60,0x425e18804b22860,0x399af614105c540],[3,6,10,14,50,42,34,26,22,1192,1440,2052,2068,956,1940,1840,1924,61,1208,576,960],[]),
(0xa1c0b0003e078000f81f07c3e3e7df0000,[0x8a6205ee1c1a0,0x20dd10be0d100a0,0x2920f1b4510b800,0x189a9241ee09400,0x2906273e0d0c400,0x4a80f5c4d0430e0,0x3214d4822b7b0e0,0x9f06848629c60,0x4a8f04022663d60,0x531f102d103a4c0,0x28831011cf83460,0x29070139f10b400,0x801434b9ec12c20],[3,6,10,14,18,46,26,30,38,1076,2084,1688,1340,1836,1956,1924,1720,704,21,65,57,2052],[]),
(0x83e0e0006700c78c798f63c00003cf7800,[0x5304086573c80,0x239f14412118040,0x31c112bda852560,0x7810b4a8c128ce0,0x20d31441ee10020,0x425ee0444621c60,0x4a1ee0806621440,0xa20913dc01a880,0x5a8f03022563da0,0x189cf2053144000,0x29cca881696a180,0x190490822e7c100],[3,6,10,14,50,42,34,26,22,928,1468,1840,1960,1172,2088,1208,1924,576,17],[]),
(0x93c098011e040fb0001f07c3e3e7df0000,[0x105ee600a721860,0x20dee1419109400,0x41d4f5b1a9044c0,0x1008a28c2f831c0,0x3a0d1025af5b140,0x21411089cf1b200,0x291f01b8510b000,0x424113358b3a9e0,0x3a55103d6c69900],[3,6,10,14,18,42,26,30,34,1200,1560,2100,1592,1832,1724,1924,704],[]),
(0x3800cc008e000f80fbe007c3e3e7df0000,[0x8c0e788b059880,0x195c223c0b84420,0x8c89281cb13e00,0x4022d8312733d40,0x1888f2ae0e0c400,0x41daf4c19132800,0x1121102de12b860,0x800e3339ea12420,0x41d4f4b21133400,0x3213153da0640e0,0x41d80341b153d20],[3,6,10,14,18,38,26,30,1088,2084,1460,1084,1944,1828,2108,1968,1836,1720,65,2072,57,1856,21,45,1344,700],[]),
(0x3300d80087000780798f63ce0e03cf7800,[0x3db0604e92a0c0,0x1a60873c5109000,0x8d2a4400413dc0,0x39580341af5c540,0x399af541912ac00,0x602256bd69320e0,0x239f108d0014120,0x19485bdb061ca0,0x399405bdb1640a0,0x315515bda03c180,0x102090b9ea1ac80],[3,6,10,14,42,34,26,22,956,1832,1940,1984,1696,1844,2088,37,1200,2104,61,2068,1596,2052],[]),
(0x30c0d8001e000fbc001f07c3e3e7df0000,[0xc18828c04139e0,0x191910c1cf100a0,0x194817b84c84400,0xbdc62004564060,0x4a17153db0380c0,0x4a0ea341b103d60,0x290618304e045e0,0x4a0f1341af58140,0x110317b9802c060,0x4a9ed42c113c0c0,0x1002e7c1881a480],[3,6,10,14,18,42,26,34,1216,2088,1560,956,1952,1832,2104,1840,49,1588,57,1944,696,2108,2080,21],[0x8c1ee6b16a4a0e6290620800701803f,0x8c1ee6b1285a8e61882520007218107]),
(0x1e00cc008e020f80f8e007c3e3e7df0000,[0x8c4b800af71880,0x2920f1ac510b800,0x1ae0c280440b9e0,0x28e1102c8e105e0,0xc4b804ad239e0,0x290411c17103dc0,0x105cf580aa22460,0x12e117b880184a0,0x41d504bdb133000,0x3a0ca0452f641a0,0x31d4f4c18d04500,0x8a0b78087198a0,0x291601c03173c40,0x320a7a4e1408c0],[3,6,10,14,18,38,26,30,1088,1444,2072,1084,1828,1944,2104,1856,57,1336,2100,45,1580,1468,21,61,704,2108,1968],[0x8c1ee6b16a4a0e6290620800741803f,0x8c1ee6b16941cca1882520007618047]),
(0xa00eb8011c001c01f83f0fc7e7efc00000,[0x795a60106811c20,0x5300d844eb4b900,0x3a54f5c4106b100,0x339f01822228480,0x1880e7c48d304a0,0x700460c06b2a880,0x2060303dc829cc0,0x4022a4b60f59d80,0x29ec3c1a441520,0x4b60f5440c42ce0,0x2b9f00c40230c80,0x291cf0443019840,0x1bdcd2440611420,0x6290e4822783560,0x4822a41d8f5b600,0x5cf234ab1a840],[3,6,10,18,22,46,42,34,30,832,2064,1668,1212,1832,1948,57,2076,53,1936,440,1588,49,13,65,1796,1704],[0x8c1ee698a462923105683800780a187,0x8be0d72d071882c524c520007814c31]),
(0x8f0081c1e000c78c780f03ce0e03cf7800,[0x105304008a1bdc0,0x189ee4c11109000,0x4a00e7c44b22860,0x281505b9a9320e0,0x1892c441ee09000,0x6b0cf3823059540,0x239f14412118040,0x139e54c10408c00,0x782214244a22c60,0x31d8e6822b828a0,0x2996e6414d044e0,0x6ae11628af300e0,0x105cf1812641480,0x394cc8816e6c140,0x399ae6157154000],[3,6,10,14,50,42,34,26,22,1192,1440,2052,952,1812,1968,1824,572,65,57,2096,1728,1428,17,37,45,1924,61],[0x8c1ee62d4941da62906208007a14067]),
(0x91c09c010e040fb8001f07c3e3e7df0000,[0x188a9201cc83c20,0x20dee1419109400,0x105ee600a721860,0x291f01b8510b000,0x2888f70c1164020,0x1898d241ee09400,0x139e91c18509000,0x41c0a3452c6bd60,0x104650320f71880,0x1040374189228a0,0x188906143173c00,0x20d90115f10b800,0x5a408544d06b8e0,0x2920f1b0510b800,0x5822e69a074a140],[3,6,10,14,18,42,38,30,26,1464,1072,1560,2100,1828,1592,704,21,1724,49,61,1924],[0x8c1ee6b16a4a0e62906208007c0503f,0x8c1ee6b16a4a0e62906208007e1803f,0x8c1ee6b128398a41882b5000801a007]),
(0x3800cc008f0078007bf003c1e1e3cf7800,[0x41af714890a840,0x239ed10c105c420,0x702216c0891a840,0x419e93a8ac04600,0x12e110b5e023860,0x39ed82c8609440,0x41d90325f12a800,0x2822a7a50733200],[3,6,10,14,38,30,26,22,576,2084,1588,2052,1700,2108,65,1580,41,17,1924,1336,1968,1940,1856,1084],[]),
(0x3300d8001f003833800f03c1e1e3cf7800,[0x41af7148b12820,0x399512bd7048100,0x260d3a16653ca0,0x702216c08b1a840,0x191b013dd10b000,0x329f102ce92a200,0x139ea1b60c09000,0x39ed8306609480,0x20d80141b173c20,0x4a0ed3022f59540],[3,6,10,14,42,34,26,22,1472,2088,1568,1212,1832,1952,2052,1924,45,1460,37,1968,572,2104,17,1984],[]),
(0x2e00f00010f0079780f003de01e3cf7800,[0x89ec0412621460,0x398b102a0d439e0,0x1b1eb111310c000,0x1260a1adec09000,0x3010c541a72bdc0,0x41d50339f12b400,0x20c11089904bd60,0x399d12bdb050100,0x1916f141310b000],[3,6,10,14,30,26,22,1856,1212,2104,1204,2096,1836,1956,1448,1340,1588,1324,1192,1700,1088],[]),
(0x7800f00001f00f9f03e007c3e3e7df0000,[0x19ed81d2150900,0x10c11091eb2b200,0x5201131dd04bda0,0x1db073d2642d40,0x2901108d905bc40,0x8ad2057063c60,0x4a1cf541b101cc0,0x41e0d7b8ca4c400],[3,6,10,14,18,62,26,30,34,38,54,46,1340,1588,2052,700],[]),
(0xc01e3c0130067800780f3c1e01e3cf7800,[0x301093956e63e00,0x39a0e63d712a000,0x54f4b84b1b080,0x1894f4b9b109000,0x5b007844aa32500,0x11071035ca7a420,0x31c0b2ba0f60500,0x32df0730a744400,0x20c310092f6b940,0x7b8c42806811c20,0x3a0f595093b0c0,0x29d7163e0e30100,0x58225641ca424e0,0x301682ba0138980],[3,6,10,14,46,38,30,26,22,1324,568,1796,2100,1836,1572,57,1088,61,33,1284,49,2068,1724],[0x8c1ee6b16a4a0e6290620800820c067]),
(0x8780f0000c706399c33801c0e70e073b80,[0x2b9ed5413121800,0x281af7114b34120,0x188110a20763d60,0x4a9ee0448831ca0,0x105103818f1a560,0x891038d915bc00,0x35f04b8aa31c80,0x189043c1ec0ac00,0x315cf6901054520,0x1b1f03ac510a000,0x260f7288d2acc0,0x189103adf10b000,0x32a0f6a4b123800,0x344a838cb230a0,0x3c460aa072a080,0x235ee01547484c0,0x1898f585113c000],[3,6,10,18,22,30,54,38,46,1588,1060,1836,1308,2064,1924,1936,2052,832,828,1564],[]),
(0x860ef0000c706399c3383018070e073b80,[0x2d484b04e1b420,0x7814849c6511020,0x2b9ed5413121800,0x10c110bd8a3a500,0x682247414c32ca0,0x21550499d16bc00,0x35ee4a8a2204c0,0x4a80e7c483304a0,0x3a050182215bd80,0x480a32284e7b420,0x7022a834ac22cc0,0x42df10305019c20],[3,6,10,18,22,54,46,38,30,420,1588,1284,41,1836,1948,2076,1936,828,832,2064,1540,61,25,1084],[0x8c1ec5a928398a41b9a208008408617]),
(0x6060bc0000f1e00780f003c1e1e3cf7800,[0x380ab341c853d20,0x31ee22c430c1a0,0x191b012df10b000,0x416f61c6912820,0x525d1040cb430e0,0x41a92096363c20,0x10dab2418f04420,0x482258390c3ad40,0x41d514bdd0300a0,0x4a9c5044ec32d00],[3,6,10,14,46,38,30,22,1572,1088,1684,2084,53,1588,1084,49,2092,2076,17,1720,1836],[]),
(0x40f0f8000070f00f001f07c3e3e1c70000,[0x39675112d33100,0x120e195820bda0,0x719a961d6501140,0x6004b0ba0569140,0x11211095af60060,0x28a922ccc3b5c0,0x71d890194459500,0x582278390c4b540,0x780b02206711820,0x3822a7b92431500,0x4a0c03c1d153d60,0x58229740ec43540],[3,6,10,18,50,26,42,34,664,1456,1704,53,65,1808,45,21,61,13,1472,1212,696],[])]

set_option maxRecDepth 9999 in
private def dg4_17_2 : Ds := [
(0x3800ce00870038007bf003c1e1e3cf7800,[0x41af7146a12420,0x4a0ad831c601d40,0x239ed10d710c000,0x702216c08a1a040,0x33211029e83a4a0,0x191b013dd10ac00,0x5320d2c40749900,0x705a40416912060,0x3b20a2980f4c500],[3,6,10,14,38,34,26,22,576,2080,1588,2052,1696,2108,41,1580,65,57,1328,17,1924,2104],[]),
(0x3c00c70083801c0039f87e00e0e1c73b80,[0x41af7106712020,0x200ef4418e324a0,0x10daf5c1510b800,0x4258e241a6014e0,0x215113bd2033200,0x582216bdca1b040,0x3150f3c19122400,0x567541a373c40,0x600a9234ca42ce0,0x424ae3360c3c400,0x1896e541b10bc00,0x189b053dd10ac00],[3,6,10,18,22,42,34,30,448,1576,2052,2108,1692,2076,1588,37,57,1200,49,53,1924,13,1960],[]),
(0x28e0ce00870400207b8003c1e1e3cf7800,[0x36077154148900,0x681054ad4e304e0,0x31c0c6c50b49540,0x1b9ed111710c000,0x73601880881a440,0x31c26c06822820,0x4822e6360751900,0x1022f6c16e18480,0x20d6f6c2200b840,0x1022e7b60b20c20,0x48146431b02b8e0],[3,6,10,14,38,34,26,22,564,1696,940,2080,1428,1668,1332,53,41,1984,956,57,1940,29,17,576,45,2104,1464,1468],[]),
(0x3c00e60047003800780f7c01e1e3cf7800,[0x41af7146812420,0x20e0d1282f74400,0x741a4044281a440,0x24ed3396564100,0x12a0b1b5ee09000,0x19011089cf541a0,0x3ae0c2980f4c500,0x399114bd9028160,0x44407624cd5b8a0],[3,6,10,14,34,26,22,1216,2080,1328,2104,1824,1468,1324,1960,1204,57,53,1460,17,1840,960,1708],[]),
(0x3980ec0043801c00380731d8e70e073b80,[0x41af7106912820,0x81103b9ed1b040,0x2014f4ae0c334a0,0x3a04c1adcf045a0,0x10daf440f10b800,0x62dc56912702140,0x4e9441a313dc0,0x524cd2b97064400,0x4b20d22dc501940,0x6b96364409428e0,0x291603419153d20,0x1890e3c1b10bc00,0x62dc56c4074a140,0x3b5e94396308800,0xb9ed188f044400],[3,6,10,18,22,38,30,1336,1828,1964,1436,1856,2084,1084,49,33,53,57,13,1948,1592,1460,448],[]),
(0x3860ec000f0060007bc003c1e1e3cf7800,[0x41af71c8a0a440,0x1b9ed208100c560,0x5bda30442511880,0x1020b0b5ee1a480,0x312552d0e334e0,0x5250d3b8d104180,0x625686a8ae044c0,0x41ca03419153d20,0x3314b482276a0a0],[3,6,10,14,38,30,22,1344,2084,1428,828,1828,1940,1332,820,53,2104,1964,1840,45,17,1456,1088,1704],[]),
(0x2f00e60047003810780f1c01e1e3cf7800,[0x550139e823460,0x580ed3298f41520,0x1103102a0d1b9e0,0x89ee0414621460,0x3993043d9102ca0,0x3992f441712b000,0x6822c5396448d00,0x9ee0b60b22860,0x20c110b9ea13600,0x191af540510b800,0x4822542cca3b580,0x394093450f5c180,0x81af7288912060],[3,6,10,14,34,26,22,1208,1324,1460,1840,2104,1588,1960,1312,1600,65,1824,1468,53,576],[0x8c1ee6b16a4a0e62906208008606701]),
(0x3e00bc0100f0780780f003c1e1e3cf7800,[0x298eb4013073d40,0x10089185b05bd80,0x41d504bdc6044a0,0x1898f5c1b109000,0x188110b60b231e0,0x5b0026c42a22460,0x3a0b1039ea32600,0x83c48080e430ca0,0x525c5880cb430e0,0x83cc42806811c20,0x1058f5c1a01b880,0x15504bdc6434e0],[3,6,10,14,46,38,30,26,22,1592,1332,576,1084,1836,1700,65,2104,61,1300],[0x8c1ee6b16a4a0e62906208008818067]),
(0x7c00f8001e00f000f81f07c3e3e7df0000,[0x1a0c7a90138920,0x192d41d905bd40,0x1103100dcf2c1a0,0x4a0d101d905bd40,0x1888a281af0c1c0,0x10c11095ee23600,0x81ed808a719880,0x20dcf141b109400,0x105cf680ab22860,0x3218f5c149044e0,0x49c06445505bd80],[3,6,10,14,18,62,26,30,34,54,46,42,1212,1832,65,57,2052],[]),
(0xa0e03e01c0f1c003807003c1e1e3cf7800,[0x56f608881c1a0,0x18a0d63d7109000,0x152f535cb330e0,0x5b0028442a22460,0x42926045cb2b0e0,0x40127535cb2b0c0,0x4706898f21560,0x581820c1a91a080,0x39a28281cd4bd40,0x58222641aa22060,0x428064c4b0730e0,0x189b0205915bc00,0x681630bd8521840],[3,6,10,14,46,38,34,26,22,1324,948,1684,2104,1708,1568,576,53,49,61,17,1300,65,1852,2056,41],[0x8c1ee6b16a4a0e62906208008a0381f,0x8c1ee6ad431058941cc520008c0a067]),
(0x330059c0e0f0078381806001e1e3cf7800,[0x141852056303d40,0x293042cac3b4c0,0x20d90129f10ac00,0x395485b9b134000,0x801415b88711460,0x3992a441b12b800,0x52e2d800e428cc0,0x580225418621460,0x31cb1035cb4a900,0x189902057153c00,0x2b608045ca3acc0],[3,6,10,14,42,34,26,22,936,960,1568,2068,1576,1428,49,2104,45,1968,1460,61,1212,17,1984,65,29],[]),
(0x38e0b1c100f1c01c038003c1e1e3cf7800,[0x10485181706bd80,0x1898f5c1b109000,0x2822b3b9aa32580,0x314ee02d4c4b500,0x398117154b4b100,0x208310360c7ac60,0x5822e6b0c3390a0,0x18ac439aa3a560,0x31d885a9b12b800,0x56f6344521860,0x29dcd302285a980,0x10e0b7b8890a000,0x3381129d4b43120],[3,6,10,14,46,38,34,26,22,948,1684,2104,1836,1724,1952,1540,29,576,49,61,928,65],[0x8c1ee6b16a4a0e62906208008e038e1]),
(0xa60033c1c0f07818030003c1e1e3cf7800,[0x5860d6008619440,0x3998e5aa112a000,0x8d915be0013480,0x3a14b341312b800,0x320b101d5072d20,0x5c405640c4404e0,0x1046c2360f5c400],[3,6,10,14,46,38,30,26,22,1068,1588,1700,1856,1976,1556,33,2052,49,1708,572],[]),
(0x7e00fc0000f0078078f03c1e01e3cf7800,[0x298e94018f6c1c0,0x1006c205305bd40,0x19031009504bd60,0x4181129daf641c0,0x2de44a86c0b440,0x399cf6c1912a000,0x83c48080e430ca0,0x10629201505bc60,0x83cc42806811c20,0x46c1156f4c140,0x2a0ee0458f6c0c0],[3,6,10,14,62,54,50,42,38,30,26,22,65,57,1828,45,2068,1924],[0x8b9b062d494106209cc578009003e03,0x8b9aa4a20c59cc57906208009007621,0x8c1ee6b16a4a0e62906208009207e01,0x8c1e6290620b9ac5a92838009418067]),
(0x998000fc3c71e3983b070e07070e000000,[0x8046d100ca2a480,0x11063946c12c20,0x316110106e13420,0x80451ae0821cc0,0x810c92806e13420,0x6b990880ab23cc0,0x482303a8480bc60],[3,6,10,18,22,400,54,46,38,30,1068,772,13,25,41,57,1852,65],[0x8c1ee6b16a4a0e6290620800961007f]),
(0x701ee03c7003803800f03c1e01e3cf7800,[0x29901381d06bd80,0x1892e205ab62800,0x6b988044a438cc0,0x46f2092e53560,0x31cae0459043da0,0x185ab7262c10080,0x1103100d4c4b560,0x8c51011c9629a0,0x10485181ca6a580],[3,6,10,14,62,54,50,42,38,30,26,22,560,1084,57,1812,33,65,17],[0x8c1ee6b16a4a0e6290620800980701f]),
(0x453094618001bc243a6001d0ec01c73b80,[0x469441cf13560,0x42c0d7442419440,0x9100ade46b860,0x1a2116b9eb10020,0x10c3102de86ba00,0x61c8f2c14934400,0x2900c744cb52120,0x290cb3a131029c0,0x31d023d28328e0,0x12de8839b108c00,0x3814c740a130920,0x331d0244053a920,0x248c7414132ce0,0x1a20e684115bc40,0x3980e644af4c140,0x4022d72c4419420],[3,6,10,18,26,440,1796,1588,1816,960,1040,2072,684,1424,1944,2092,57,1472,33,29,1340,688,2084,1312,45,13,1960,448,1084],[0x8c1ee6b16a4a0e62906208009a04931,0x8c1ee6b16a4a0c520c4138009c04933]),
(0x43c094618001bc243a6021c0e301c73b80,[0x122066b9eb08c00,0x122116b9e00ac60,0x700a7221414acc0,0x10c3102de86ba00,0x226072b99152c00,0x31d8e520914bc00,0x290c73d21308e0,0x1051002dee6a460,0x3b988525e531000,0x12de8839b108c00,0x4b8c53ad4804480,0x2900e6452a3c0c0,0x2b98b5260701880,0x3a88f28229638c0],[3,6,10,18,26,440,1796,1588,1424,956,1944,704,1048,2064,1832,57,1060,1952,29,2092,45,1960,1444,1200,33,13,2088,1344,1708],[]),
(0x478090e18000fc3039c00e00e0e1c73b80,[0x12de46ba0a08c00,0x8d7103dcd14140,0x2992b441cc04480,0x701043ad21328a0,0x39eb6286811c20,0x18411541cf5b440,0x3a4aa2440c419c0,0x10c3102a0b7b9a0,0x5c1cd0442511860,0x4a1853ba2f30080,0x582227414419420,0xc1cf5b46511000,0x300a8231d03ad20],[3,6,10,18,22,34,30,440,832,1308,2064,1796,1588,1212,1948,1424,41,45,2052,1448,13,1960,2092,37,1984,1924,448,53],[]),
(0x13001c01c000879380f003ce01e3cf7800,[0x801ea2b9a2384c0,0x20c497ac3064400,0x125eb1901163820,0x1112f1c0110adc0,0x31d102a9f173400,0x1912f131d10ac00,0x29c116b9ea34100],[3,6,10,14,26,22,576,572,568,2052,1072,1924,1324,1828,17,2104,65,57,1952,61,1728,1832,1796,1080,2108,29,53,1460,1940,1184,1596,960],[]),
(0xc10e1c01c000a395c0b811d7080e073b80,[0xb96f4a0e012860,0x89e9039843a060,0x8c11731077a440,0x11c31639601bd20,0x11a933a082bd40,0x2a9ed7411121800,0x10d2f0b1d13ac00,0x3b1cb188110bd20,0x1396f4a0f108c00,0x311b103a0f520a0,0x7200a7c483304a0,0x19d2f131d10ac00,0x46411d097b1c0,0x11de91adcc0c400,0x3154f235d104100],[3,6,10,18,22,1336,416,1324,1028,2076,1972,956,1316,1208,1968,1820,1708,61,13,1448,1808,832,1596,1064,29],[]),
(0x4530a46106038c33008701d0ec01c73b80,[0x2d8a49dd0218a0,0x58f122041b9a0,0x131e8839b108c00,0x398b023d315a800,0x7022a62123208a0,0x8340c7c42711860,0x1220a6b9e303020,0x2022b2b8e84b140,0x202262a56e3b140,0x7b6288006711820,0x1b1e16ba0814400,0x408f4b5613b0c0,0x51dd1598af48080,0x52d2f2822e390c0,0x4022d7302419440,0x398912bd2d50160],[3,6,10,18,26,1552,948,672,1040,2092,1688,1836,1952,1468,1796,57,1084,1064,440,61,33,1216,2096,664,2084,1340,1964,448],[0x8c1ee6b16a4a0c520c4138009e05133])]

set_option maxRecDepth 9999 in
private def dg4_17_3 : Ds := [
(0x4cc0b06118023c0f00076600e0e1c73b80,[0x105861bdcd54000,0x12a0c7b9b108c00,0x131e46ba0a00c20,0x59549010ee33100,0x6822a83d8912060,0x595497122c300e0,0x415eb490d03c400,0x53dcd0442711860,0x59148714d1030e0,0x21c95c0e1208a0,0x3012e4288f5b4e0,0x31d2543a2f58080,0x221d1024e534160,0x59d887188a2c400,0x594870450e33120],[3,6,10,18,34,26,956,1552,1944,704,2064,1324,1204,1696,1796,440,49,1304,1960,2096,1580,53,41,13,1332,1712,1444,1328],[]),
(0x540ea41d0c0283a602387007070e073b80,[0x1390c5a93108c00,0x1890e3b1710a400,0xdae0a54762040,0x2b5cf6415121800,0x5a0033c43013d20,0x600261388950ca0,0x782246c1472a0c0,0x5022d730a230c80,0x398b5242511060,0x810c3b92b13c60,0x1896a4b0f10b800,0x38ec5a84509060,0x3141122a0c7b9a0,0x1254862cee08c00,0x602295382611460,0x480ec4382b1c040,0x7822a834a7220c0,0x81c762c4a49060],[3,6,10,18,22,30,1284,424,2084,1076,1692,1836,1808,1340,1200,1964,824,1028,832,2064,13,412,57,49],[0x8c1ee6b16a498a41a0e20800a005417]),
(0x8b00a03d300207b800703c0e01e3cf7800,[0x100851858972a00,0xad8a7246012080,0x189612413103940,0x10d510393020560,0x298116b9ec3c100,0x209d10298182c60,0x2083100d2c5b940,0x1920b139510b000,0x31d102b5d163c00],[3,6,10,14,26,22,560,1540,1080,1068,2100,1568,1344,1060,33,17,1464,1712,1700,1812,1960,956,1824],[]),
(0x3303061b0003c043b6021c0ec01c73b80,[0x8066441ed72c40,0x135d10c1001bd60,0x105a41b8105bd00,0x5a1cd0442519040,0x398902bd9153800,0x78221839a719840,0x31d31539802bc80,0x51cb023d9132400,0x312093958e88140],[3,6,10,18,26,960,1040,2104,2096,684,1808,1204,1944,1472,1724,65,2088,1456,1956,61,1696,57,1960,1816,53,13,1976,2072,448,1424,1704],[0x8c1ee6b16a4a0e6290620800a21c00f]),
(0x2b030c1b00078007bc003c0e1e1cf3800,[0x86c2402f6b960,0x1bd60140910b9a0,0x101cd092051ade0,0x331ca2c0eb04500,0x5260763ccd44400,0x429cc3a4d12bc00,0x105a61b80f81160,0x18831035cf5c080,0x4195163930380a0,0x5260541e2f600c0,0x4686b9eb81040,0x415ec39a2e48140,0x192117ac4e68020,0x19201135cb045e0,0x1ade0135d181020],[3,6,10,1600,2108,548,2104,1204,1824,1704,684,1948,1432,532,2088,1344,1956,57,1808,65,1976,61,1456,1816,2080,540,1960,440,1952,13],[0x8c1ee6b16a4a0e6290620800a41c00f,0x8c1ee6b16a4a0e6290411800a61c103]),
(0x14c0306198003c0039e06600e0e1c73b80,[0x21c923cb0384c0,0x3d668284373420,0x1c141135cf04560,0x82c0d7442419440,0x31c882bd9103920,0x399314398f28080,0x4a0b123d90380c0,0x10d500adf16b800,0x3a1cc324af04480,0x4a0f13418f28080],[3,6,10,18,34,26,1216,1304,2108,696,2064,1696,1816,956,1952,57,1856,1976,65,61,1424,2092,2080,45,1972,13,1576,53,1808,1712,1944,448],[0x8c1ee6b16a4a0e6290620800a81c00f]),
(0x12c03301b0006c003b1809c0e4e1d83b80,[0x4646b84682de0,0x12df1040c11b9a0,0x2912e540ef04500,0x3d698184e08da0,0x46a5be0e119a0,0x7022183d6411460,0x214f063d0904540,0x3b1c90448b418a0,0x135d103d6134060,0x88d01b5d102de0,0x514ef6412804480,0x7002b7c0c419440],[3,6,10,18,704,696,2064,828,816,2092,1704,1820,1936,1068,1472,2080,1460,1728,53,25,1816,1824,1712,61,57,1960,1852,1344,1808,13,408,1700,1956,1436],[]),
(0xc20630c18c0198007bc003c181e3cf7800,[0x3b1e64413153400,0x4a1cc01d4f304a0,0x331c72c12b04540,0x800a83354b38d80,0x20c301440f6b960,0x104692440d72de0,0x4412d531e639400,0x521cc49cd12bc00,0x480eb4398f328a0,0x296983983290c0,0x3c12d5440661500,0x2a9673260e04580,0x150b3b98a32600,0x1dc82bcc350520,0x3a60f629a641400,0x73d6a2247108800],[3,6,30,14,22,576,2060,1156,1084,1948,1428,824,1692,1812,1200,292,2088,1972,1836,65,1712,1832,53,1456,33,1960,45,1344,17,1340,308],[]),
(0x3c0198186028c1438874600e301c73b80,[0x80646b84a7a200,0x1c100129ee6c420,0xa2067a803139a0,0x214114c0ef63960,0x5200e6c42719840,0x214ce3bd7103120,0x202267acae4c180,0x68230429e611c60,0x890c1c1ae029e0,0x88117347043d40,0xbdcd0410519040,0x22de773131040a0,0x202304b1c729960,0x6a8104442611c60],[3,6,10,18,26,704,1048,2100,2096,936,1688,1208,1936,1324,1344,1852,65,1956,1952,61,53,2064,1972,1712,1472,57,13,1968,448],[0x8c1ee6b16a4a0e6290620800aa1c00f,0x8c1ee6b16a4a083398412800ac1c013]),
(0x1a001b018c021c1038070e1f00e1c73b80,[0x8010f384cd228a0,0x105c71b40953e00,0x1a6110b9a07a840,0x3150e3ae1123000,0x7b8098442519840,0x31dcc2a17124000,0x3158e3c17122000,0x502216c1271a040],[3,6,10,18,22,30,832,828,2076,824,1200,1936,1308,1808,1692,57,37,41,2104,1196,1832,2064,65,1088,2100,25,2052,13,53,1724,164,61,1596,1464],[]),
(0x19801e0198021c1038070e08e0ee073b80,[0x81cd7c0e419440,0x1c0e1735ea14400,0x3158e4417122400,0x741ea0442611460,0x315904393122c00,0x46c81c4e7a9a0,0x602297a0c7234a0,0x10cf00a9f173400,0x30228215305b980,0x5a1c90448a31ca0,0x7022a7c0e519040,0x129e8734f008c00,0x139a01c0f10bd40],[3,6,10,18,22,832,828,824,2064,944,1936,1324,1700,1808,53,41,29,1696,1972,25,1820,956,1728,2088,1464,61,928,13,1192,800,1336,1040,1216,436],[]),
(0xc2061b018c029810780f4c0181e3cf7800,[0x298ef4398b04520,0x820ca2b5713b000,0x202211b5d07a840,0x102230b9a923d40,0x402263c12a63560,0x50a0e6848819c00,0x2d302a9813b900,0x3260f4398b2c400,0x619ab016033bd00,0x4990e3bd712b000,0x154c59a093b900,0x3524629e70a040,0x8022b6a98440ce0,0x104692022d7a9c0,0x30e643d704b4a0,0x1dcc5c12a28cc0,0x88692440a735e0,0x1b5d01022f50480,0x185ae029e712080,0x4c40c73d62304a0,0x701eb1a481288c0,0x3a0095c5902a8c0,0x13d49202230b5c0,0x8dcd03d4621440,0x620cd2c1313ac00,0x32cee4440c2c120,0x1022a785ae1a480],[3,6,30,14,22,576,2060,1156,828,1308,1940,1076,1812,1692,1724,1972,1060,1180,2068,1968,1336,65,1448,41,57,25,1588,37,1804,1836,292,53,572],[]),
(0x880eac01038403a600380fc7e7efc00000,[0x615c60107012420,0x188ce2ad910bc00,0x600251406e224c0,0x3146d141f123000,0x524ec4440d72e00,0x41ee6b146494e0,0x8022e6b10649140,0x702305b10150d20,0x342a7c166414e0,0x3dc55906811c20,0xc450bd8e22cc0,0x3ae0f4c40a439a0,0x10de60b2202ac80],[3,6,10,18,22,38,30,832,2064,1412,440,1680,1796,1084,1572,1948,2076,1820,65,57,1328,45,25,33,53,1332,1708,1856,13,1836,41],[]),
(0x4ac08f0100778007c0980e0300e1c73b80,[0xc12f535801a040,0x1002a7c16d61060,0x10e0b0bd5163400,0x1b1a97a97008040,0x609510bd205c060,0x2b5cf3c0d122000,0x189f1029ab0b200,0x94f0ae0919d80,0x1c16d608317a800,0x13d305b59108c00,0x3822d718ab42480,0x10d700a9f162400,0x18831031a97ae00,0x131ab53d3008c00,0x4c4085a8c3389c0,0x28226235cf440e0],[3,6,10,18,1668,436,1840,1088,1064,1692,1944,1308,420,1344,1184,804,13,700,696,1964,1156,1936,1060],[]),
(0x1f0946126048c243a6021d0e001c73b80,[0x200ee32d8d2a120,0x22041856d73c40,0x1b5cf588110a200,0x300af2358b3a140,0x31cac23d2804540,0x782216a20719840,0x10510035c65bc60,0x4b167728b004480,0x31d51621202bc80,0x10c110c10d5bdc0,0x398b123d2052180],[3,6,10,18,26,1688,684,928,1048,2096,1444,1968,1952,1080,61,1332,2088,1216,65,1040,1460,2108,13,1424],[0x8c1ee6b16a4a0e6290620800ae0c10f]),
(0x56009b0103856020383801df00e1c73b80,[0x800a222de869c20,0x314ef4359024400,0x2156c0190d540e0,0x12de76ba0908c00,0x41c055448e32d80,0x1adf16ba0012420,0x2b211029e7220c0,0x10dae8243103d60,0x414f4348b31ca0,0x298910418d3bd00,0x10d300adf16b800,0x10c110b5cf4c160,0x41d456422033880],[3,6,10,18,22,30,820,1680,1088,2076,1200,1596,2092,1436,1956,1192,65,1460,45,25,440,1708,13],[]),
(0x53809b0103856020383841c700e1c73b80,[0x10c82ad8d540e0,0x81eb6c12511060,0x893002dee69c60,0x12de9839a304420,0x298ef4418a04480,0x5a62d7004819c20,0x315103bd5123000,0x7b6298006511020,0x35d04ac670a040,0x51c0c4448e32ca0,0x6822b7c12511060,0x1260c6b9eb08c00,0x802216bd6519840,0x218a8044f053d80,0x501053c18e32c80],[3,6,10,18,22,30,1436,820,1472,1956,1680,1068,1204,1572,1180,37,1708,1448,61,13,45,440,1596,1968,57],[0x8c1ee6b16a49cc3104a44000b004b83]),
(0x19802e01e000478079301c01e603cf7800,[0xa9cb8208918040,0x14c86b9904bce0,0x10485181cb7aa00,0x19200121f172820,0x20c417a20b045c0,0x1048c1814f5c100,0x7c0027442519880,0x21ea72c4718480,0x1103100d5043960,0x48d1ae087a840,0x6823063d2732ca0,0x2a5ec044ee341a0],[3,6,10,14,22,1216,1192,1080,1948,1344,1708,2100,53,928,45,1060,1724,17,1828,61,1072,1812,828],[]),
(0x219840cdf0000000780f3c1e0060cc6000,[0x680e54058430d60,0x79d4e4a08c1ac00,0x68cc92904809c00,0x31411835cc0ac40,0x382257b56460d00,0x58227834a932980,0x189ed205514b800,0x4920d50c510bc00,0xd8e5910a7b4e0,0x4aa236808c12c20,0x3b1cd42cd12bc00],[3,6,46,14,38,30,22,1572,276,540,1036,53,1332,33,1596,9,268,17,1556,41,1708,49,1284,1856,1044,25,820,1668,1600,1976],[]),
(0x11583861d8003c0200077800e061c33980,[0xd6263d460a1a0,0x15a7641014a960,0x2adcc3a8d004480,0x321c923cb138c00,0x5a587440d1034a0,0x49d8f599a541000,0x611a54193100d60,0x822f50e0c135c0,0x29d8e4c40822cc0,0x6822a7b2090a040,0x822c7345053c60,0x4adec3b4d004500,0x6112a38c4809800],[3,6,1540,304,1472,1460,1448,2084,416,1944,1300,1808,1708,688,824,49,1560,1696,1812,400,17,780,2092,1432,1956,37,1200,552,1700,13,33,53,696,316,45,25,960,1952,680,440,1324,408,1168,1204,672,2076],[])]

set_option maxRecDepth 9999 in
private def dg4_17_4 : Ds := [
(0x1ac02f01cc0083803a1801c30706073b80,[0x4ee43d2b13460,0x10c82c18f6b940,0x38ef4906612820,0x1890f3b9710a400,0x468129703b920,0x2a9ec734d124000,0x25613b90613060,0x518872a5b103980,0x38226425a358980,0x534872a0d064400,0x7022a7c0c3204a0,0x5018e6a4a831c80,0x8c478810f4b960,0x6022b53526414e0,0x7022683d43204a0,0x2014b2bd8e6c0c0,0x8022a7b9a228480],[3,6,10,18,1728,1708,1064,1308,1176,1964,2080,1972,828,1692,25,900,37,1316,796,41,1208,29,412,13,49,1828,824,1572],[]),
(0x27803b016c04180079300c01e1e3cf7800,[0x81eb141a523860,0x3d506b88112460,0x1903100a0a735e0,0x191b012df10a800,0x88106ade71a880,0x2dcd8284c20460,0x10c310414e5bc80,0x189b05397109000,0x1b5d10adea10080,0x3822b4b1a651500,0x3022f6260871ca0],[3,6,10,14,30,22,1212,1204,568,2096,1724,1576,49,1316,1208,45,552,1592,1192,832,2092,17,1700],[0x8c1ee6b16a4a0e6290620800b20441f]),
(0x4f00e1c000f3c03c000f03ce0e03cf7800,[0x88851820f625a0,0x20c3103da912200,0x189af6261109000,0x1048a181ec43520,0x7a4024442a22c60,0x1018f6a20e18480,0x190110892d7b100,0x298f103a0b6a980,0x189a963d1009000,0x399d00458b6a8a0,0x29dd0881aa62cc0],[3,6,10,14,50,42,34,26,22,560,1720,1824,1984,1468,1840,1960,37,17,2068,53,65],[0x8c1ee6b16a4a0e6290620800b41301f]),
(0xb00e87006383e03e000701c7070e073b80,[0x3a5ee0206b12820,0x1046e0312f434e0,0x7818b6a8a2204c0,0x10c31039e8625a0,0x3141123e0c5b540,0x70c31008ed4b100,0x41e2e4806b12820,0x600460b5ee28c80,0x139e76a59108c00,0x39e269d8519020,0x6822e7b04509860,0x5aa2f800a7224c0,0x8065139e76a180],[3,6,10,18,22,50,42,34,30,1924,1960,1192,1156,444,53,2104,832,1436,2064],[0x8c1ee5a92818827335852000b60b017]),
(0xb00e1f01e380e00e000701c7070e073b80,[0x4491a9cc434e0,0x114f595876c0c0,0x314910360f5b140,0x1da86244b1a820,0x281b06116153cc0,0x41e2e4806b12820,0x32df06a80c2c480,0x182270890f4b1c0,0x6822a7b0a1208c0,0x424e18804a72c60,0x5822d82888324a0],[3,6,10,18,22,50,42,1456,34,30,1436,432,1668,53,1704,45,1192,61,25,65,1856,1852,2104,37,13,1936,2064],[0x8c1ee6b16a4a0e6290620800b803c71,0x8c1ee5a92818827335852000ba0b017,0x8be0e4a16a61487334620800ba10d91]),
(0x8f00603d9f03003000701c01e1e3cf7800,[0x808518a0b6a980,0x31615346912080,0x189ae62e1109000,0x886a221cd03160,0x1101108dd053560,0x3958f6981144120,0x39930415b163c00],[3,6,10,14,50,560,42,34,26,22,1696,1192,1440,1668,53,1200,37,2068,17,1856,2104,1852],[]),
(0x4c70e01c1c031c31c00701c7e7efc00000,[0x700cc2904b1a820,0x46a1388c2b4c0,0x5a9ee04489320a0,0x315d10106b12820,0x13a06184ad23000,0x1883103a0669580,0x680291310e38e00,0x38124439ed53160,0x718850442b1a840,0x2b9e33104b0a800,0x5822e7a8c9220a0,0x30225239e358940,0x6b20e8806812420,0x238e32984b0a800],[3,6,10,18,22,50,42,34,30,1720,1984,37,1436,45,828,53,1832,1692,772,25,13,57],[0x8c1ee6b16a4a0e6290620800bc0407f]),
(0x7e00fc03f003f83f87f03c1e1e0000000,[0x1006b205c7815e0,0x188b0205e771800,0x2081108cef2c0c0,0x10de581dc404420,0x10c31011c779600,0x10488180ef338a0,0x189c7204d02bc00],[3,6,10,14,22,26,62,58,50,46,38,34,29,2092,2052,17,1720,65],[0x8c1ee6b16a4a0e6290620800be000ff,0x8b9b0525073158b790620800c00403f,0x89cc55250d62e0f710620800be1c01f]),
(0x83e0603de700c00c018f63c00003cf7800,[0x10489195cd43000,0x312b434c2390a0,0x1103100da883980,0x808a18a096a180,0x1103100d3073100,0x395695440c7b4c0,0x2062e1006d4b100,0x315485822d7b0e0,0x52cd02c4076bd80],[3,6,10,14,50,560,42,34,26,22,1684,928,944,1668,53,544,29,1172,17,1156,1856,2104,1852],[]),
(0x2cc071812780039cc19801ccece0003b80,[0x10e833da228540,0x138f05bd9108c00,0x1a0c79c4509060,0x188ee341710b000,0x502282b5e749880,0x1058a180d03b960,0x40ee33d8409460,0x10c31031eb819c0,0x60c31008f033960,0x4822d7a150238a0,0x731eb8006912020,0x515af8812641c80,0x31eb819c511020,0x6a88b28229320e0,0x10d067b1700b800,0x1899102e0771820,0x4a0ae2440a835e0],[3,6,10,18,34,26,664,912,444,1924,1712,1824,900,1960,1600,2064,1324,1204,21,1464,29,65,13,1696,53,57],[]),
(0x8670c01c3c01e01e3bc70000070e073b80,[0x25c76a82619440,0x201af72561288c0,0x102270c14d1b900,0x291ee0456932980,0x186271015043920,0x62e2f700d02b480,0x188110c14e3b500,0x801c869c6c12c20,0x806a1110e4b4e0,0x186298010e3b440,0x3a04f182214c140,0x3118a5822d2b9e0,0x5b0d02822f691c0],[3,6,10,18,22,54,46,38,30,436,804,1296,1796,1808,1284,57,2092,1948,41,65,61,25,13,1088,1596,1964,2076],[0x8c1eb52507339ac290620800c2086b1,0x8be07339ab52503105852000c216807]),
(0x7e0f300330198187b0f000001e3cf7800,[0x25c46a86811c20,0x86b205c9829a0,0x19031009ca83da0,0x2081108dee53520,0x104851814d7c120,0x48a19dee4b440,0x10c0e0c60a6a480,0x41d895822e334a0,0x62d1038226695c0],[3,6,10,14,54,46,38,30,22,1820,1308,1796,1284,1076,1060,33,41,1940,57,2108,1984,17],[]),
(0x1cc031e14785038c0007660cece0003b80,[0x8944180ce63ce0,0x138ef6415108c00,0x188ee33d910a800,0x301833c14509040,0x290116ae0741920,0x3980d64563208a0,0x10c110aa0671de0,0x22e0649d05045a0,0x3822d618832a960,0x34af22e0641d20,0x73e0a880690a040,0x2b6305812741880,0x594c83a58d24400,0x202272b5895c0c0,0x31e77186a12020],[3,6,10,18,34,26,448,2052,1448,2064,688,1552,1972,1688,1592,1824,900,1340,1196,21,65,13,1440,61,57,408],[]),
(0x28e0a1c1380007a07b8003c1e1e3cf7800,[0x89ee0416922060,0x3992b539b12b000,0x8970039e621460,0x524f033d9143400,0x6a56a020ef304a0,0x31e68354240520,0x600ca2c0ee48500,0x680ca2bceb48500,0x625ca020f0304a0,0x29c2c0194e4ad00,0x4282c024f033ca0,0x3962c3014e4ad00,0x398ad0450e62d40,0x5250d044b063ce0,0x4014d484d063ca0,0x4a22c500f033ca0],[3,6,10,14,22,26,34,38,1344,2080,1428,952,1952,1812,2104,57,1856,41,2096,45,1468,1708,29,1972,1592,65,61,53,49,576],[0x8c1ee6b16a3992520c414000c400363,0x8c1ee6b16a4a0e6290620800c6028e1,0x8c1ee6b16a4a0e6290620800c8037e1,0x8c1ee6b16a4a0e6290620800ca048e1,0x8c1ee6b16941cc520c415000cc048e3,0x8be0b635ca4a0e6290620800c6050e1,0x8b9706b1e731549410620800c60a701,0x8adcf6360731549410620800c611701,0x8b9706b1e731549410620800ca18701,0x8b9706b1e62912838c415000cc18703]),
(0x266083c0f0066000780f03c1e1e3cf7800,[0x260a3bd0258580,0x16065b98238500,0x62d003bcd04c540,0x315514b980434e0,0x524a033d1163560,0x2a1ab01d4e484c0,0x4818a5b4ef304a0,0x39a090156163900,0x321ab29d514b800,0x62d20540af444e0,0x2d474c0af60500,0x3adc903110304a0,0x5810c3bcb050520,0x498072c56a43580,0x2a9cb0250d384c0,0x480cb2bced50580,0x41e29600d02ad40],[3,6,10,14,46,38,22,30,1600,2092,1700,1340,1820,1964,2104,1844,2076,1812,1684,53,25,57,65,61,33,568,41,1956,49],[0x8c1ee6948c5a92838c413000ce002a3,0x8c1ee6a50c59cc520c415000d000383,0x8be0d725073316520c415000d000683,0x8c1ee6ad4941cc520c416000d200783,0x8bdb0731652250730c415000d000863,0x8b5ee83165220ea48c413000ce008a3,0x8bdb0731683948a48c413000ce00a23,0x8b9b07a0ec5a92520c413000ce00a83,0x8c1ee6b16a4a0e628c412000d400aa3,0x8c1cf69cc52250c58c415000d001823,0x8b5ee8250b5148730c416000d201863,0x8c1ee6b16a4a0e6290620800d601fe1]),
(0x261e8fc0c0f678180300000001e3cf7800,[0x3010a385cb4b0a0,0x258e5a8c3410a0,0x41cb08816932980,0x808c195ea5a440,0x10c31011ac52d20,0x20c110898a5b5e0,0x4194c4c0b13b800,0x3950b3022a62600],[3,6,10,14,46,556,38,1284,30,26,22,1060,1556,1068,33,1540,1300,17,548,49,41,1984,2108,2104,1972],[]),
(0x17803b006f84e381c10701c70000073b80,[0x80ee43c4449460,0x410e3bc6409440,0x291710190d540e0,0x1e0a7a0c2204a0,0x1890f3b9310b000,0x250f3b82c12860,0x810e3bd8249060,0x188310260c721e0,0x10d31031e871c20,0x2997102a0869c80,0x2981122de76a200,0x189270458f0b900],[3,6,10,18,22,30,796,1028,448,2052,1316,1936,828,1580,412,1040,33,25,13,1956,1840,1704,1844,49,1720],[]),
(0x6138c24c3006000a9aac14d5880b1301b0,[0x285ab039233a040,0x22011728ac199a0,0x2804309d096adc0,0x11c115b60e49420,0x1870221ee63540,0x11d0972da1044a0,0x1b1b143dca30080,0x2081198ac729a0,0x1a1e5538866b000,0x19191035e8538c0,0x6a00a74462204c0,0x12db12c1c00a4e0,0x19011321ee53580,0x400653048a731a0,0x2db07244339420,0x11d2e0adb12c000,0x328901822d7a180],[3,6,14,288,532,1948,2072,952,820,1840,1316,1204,1704,572,320,1464,1816,57,1820,652,17,1580,53,1028,9,33,21,1072],[]),
(0x22a84c313306000f820f300061e2cf5800,[0x404b0b1047a9c0,0x1395123c7008180,0x11ed80d4e13020,0x20471041ac53840,0x302b111e372a00,0x6394f1c05109000,0x131af1c1ca09000,0x4b563428f129800,0x5bd302b8d141c00,0x1029131ae54060,0x50dac0442921440,0x839e40442b62040,0x6406623d4e08800,0x20470129d103580,0x10411611ea80dc0,0x6406e53c8204420,0x58780dea71040,0x3152f0450a3b560,0x402255bd303b8c0,0x78227838c240560,0x282264b56a40ce0,0x2b57130d0a38120,0x102240b1af53860,0x3d4e0ac4681580,0x43d2e2c0f101960],[3,6,1668,308,1456,1924,316,1168,1696,1940,1088,680,1820,1304,404,1804,1080,1344,1300,2080,65,1444,1196,832,9,13,41,568,53,808,1596,1824],[]),
(0x26a04cc13c06000e623303006668cc61b0,[0x221c7825f11ac00,0x1058d039502bcc0,0x139502bcd10b000,0x7c0087456118880,0x131ae540b109800,0x2c8c1a1c77a600,0x1bdab040e220500,0x23d303b90304560,0x3e077356120860,0x41e2f4806a23560,0x104d1031b02b940,0x4008a1adb04bce0,0x19ea8144e60c20,0x7c2287006158880,0x3140e5442d12580,0x3822b6a50a21460,0x13031019e5829c0,0x3dc78216220460,0x410111adb03bd20,0x3806a2150b4bda0,0x35ca0a443310a0,0x298291022c6b940],[3,6,14,1668,564,1580,1676,316,1924,1176,1948,832,916,2080,696,1804,1064,1444,1328,17,9,53,65],[]),
(0x25604b8126c6000b629340126184c361b0,[0xa9e803583110a0,0x3dae540a408c40,0x35e78292120860,0x121ea73581044a0,0x1adb033cf149000,0x39a0d5a92404460,0x96087a9c204580,0xb94f440b160800,0x19de6835644c400,0x22db033cf11a400,0x5222c6804729820,0x802277ac6c4b880,0x395043c4661420,0x248e19de65b600,0x6160a7a0510b800,0x414460c40e6b140,0x398682022b525a0,0x621ea700b012c20,0x7ba258002b62440,0x380881a5506acc0,0x33409544653a080,0x2c6e2312a81de0,0x802235bcec4b880,0x7004b0a585835e0,0x7ba050458b0a440],[3,6,14,320,2052,788,572,1932,1052,308,1668,1456,552,1292,1828,1328,1940,17,9,65,812,1432,1080,1824],[])]

set_option maxRecDepth 9999 in
private def dg4_17_5 : Ds := [
(0x25464a4d2536000a9aac4015880b1061b0,[0x2394f440d11b000,0x1861231af43940,0x3423114c951d00,0x105b1014c752500,0x1b1ae53d11010c0,0x4180e5358118880,0x1356a4a0f1004a0,0x105ab029262a0e0,0x180d0221ed629c0,0x3952a0442b141a0,0x7022683d8b22460,0x14500b56a4a0e0,0x5340744423110a0,0x80a611d0952da0,0x3822d5a4b013c20,0x5022c6a08130860,0x300622050f6b940,0x3d1030d8a73480,0x2301119a0a7a1c0,0x29d0952da104440,0x4adaf14031014e0,0x114cb41d2d0a800,0x88b10356a4a0e0,0x114c742541045a0],[3,6,14,772,280,2068,564,1676,1456,828,672,1948,1080,936,1828,1412,576,1328,1580,53,25,1204,17,9,2060,41,33],[0x8c1ee6b16a4a0e6290620800d80254b]),
(0x901ecc0040f4783800f00cc661e3cc6000,[0x3d424b16821c60,0x31410645cf38900,0x20c0c5c42a7b440,0x31464bdc339100,0x402253b9e932980,0x3810c839e9328a0,0x31630600ef70900,0x8390d3c40549940,0x22c71035ea12420,0x20daf02d8a12420,0xd6c21c4a7a420,0x105eb6348619400,0x800ed4396651520,0x8eb60486195e0,0x1022d7848c19960,0x6ac901822250520,0x7010d38e0553120,0x502276adc349200,0x740ed4022551920,0x3a066039ea2a580,0x5920f68c4a0a400,0x2822763dc2404c0,0x41c0f745902a8c0],[3,6,38,14,30,22,1948,1292,560,1548,2092,1592,1668,832,1060,276,1468,1844,61,49,2068,33,25,548,9,1308,772,41],[]),
(0x228a45c13c0600069b2c04c045820361a0,[0x8700a1c75b5e0,0x60e097281133c80,0x10607794115b900,0x31af4b94519880,0x41dab0444a2a420,0x5a1c181df101440,0x502244b58819cc0,0x31b04bcc350480,0x3a44a28d1168400,0x3022d190ec53920,0x1a40c6c4c151c80,0x92b6c0ea410a0,0x1dc86a443098a0,0x5c02c14408795c0,0x48dac0454131c80,0x5a1c579e1110400,0x331ae4c07122800,0x231b04b94334400,0x98e215e782560,0x4b58519c8a34400,0x20e0a725e604580],[3,388,1456,444,1436,440,908,2088,164,1816,184,1308,1672,1572,2068,940,564,664,796,1960,1924,41,2080,33,65,412,1060,576,61,676,140,1168,53],[]),
(0x232845c13c0600069b2c04c065030341b0,[0x44d599102b8e0,0x2018d7987053920,0x9450adaf3c100,0x499042a9b119c00,0x219e9729911c000,0x150b6b8e312420,0x481ac4188519d40,0x102270adae43ca0,0x1814e49588234c0,0x28672412f331a0,0x610710412e33d40,0x102250adb043ce0,0x880d5c50e2c0e0,0x199ac4b95121400,0x582257b91013020,0x110c6bd2118940,0x2443099076c0a0,0x1a9ac4bcd122000,0x60e097995123800,0x5008831c706b120,0x5822883cee13020,0x20230199ea635c0],[3,6,1668,308,1580,832,1680,796,2088,1036,696,1312,404,1816,2076,1340,41,53,440,1200,33,25,13,1572,49,1084,576,37,2052],[]),
(0xc380181d8380e38e39f87e000000073b80,[0x381034c1c409440,0x200a96190d7c0e0,0x200c1794ed43120,0x1822a0ba0812560,0x31488044ed7c120,0x2989103e09621a0,0x5aa2e8006d13020,0x4a0063c48e28de0,0x424043c5e1288c0,0x138111852b428e0,0x79624300ed4b100],[3,6,10,18,22,50,42,34,30,2064,2052,1168,1156,832,65,1852,13,796,25,1704,53,1464,45,1968],[]),
(0x9980cc00433466019b0c30d8660c0c61b0,[0x3a20c03dc218480,0x254c83dc521860,0x334b10416a12420,0x19011639ea424e0,0x10570045af320a0,0x4122504c468ca0,0x238111b2074a140,0x202271b9ea64100,0x7ac4c0c40639500,0x6022f70c8a424e0,0x6006b2150a3a5e0,0x4a80c845c619480,0xd2853dc561880,0x3022b834aa12420,0x102250bda831d60,0xc8f70590424e0,0x6c0ae3440150920,0x4122504c32b9a0],[3,6,38,14,30,22,2060,2052,572,1940,1720,1932,1028,320,1820,1580,804,65,1328,9,1460,33,41,1572,61,284],[]),
(0x9186cc0043346621830c30d8660c0c61b0,[0x254c83dc521860,0x3a19103dc220460,0x3c430ad86414e0,0x60061239e93a900,0x43cf10316410c20,0x280cf6b16a12420,0x4a80c845c619480,0x3022f6942912960,0x182292320873d40,0x6022f70d0a224e0,0x12c3103da72a0c0,0x5260c04466235c0,0x680ae3320148940,0x7b163110283c400,0x7818b418e311020,0x711474a2111b000,0x5260c881c523460],[3,6,38,14,30,22,1940,1932,1328,1540,1472,2060,1820,828,804,1068,572,61,49,1572,1300,1080,41,9,1436,1844,33,17,1668],[0x8c1ee6b166290620a9283800da0918b]),
(0x20b84c3113c600099acc0cd80668c001b0,[0x304b0025ed58c40,0x119c5825f100560,0xc8c6c0e941940,0x482212b563110c0,0x1822a23585418e0,0x5804c099c5825e0,0x20c0c6c4e642540,0x9e90c0a85b8c0,0x116115b5e9080c0,0x7022783d4260500,0x1822823589514e0,0x140af4b8d10ac00,0x6022f51e0371100,0x119cd7a4b00ac00,0x29e37358138900,0x25ed8142c32c40,0x2822b6984408d20,0x402303a9e460dc0,0x7022a7c0eb40580,0x5c0aa3392f08800],[3,6,14,308,536,832,1580,1696,1084,560,2088,916,700,1948,312,2080,1216,65,2072,780,37,1952,1316,61,9,1944,1668,21,17,45,57,1832],[]),
(0x602ac10c3807000b808f03c1ee030f5000,[0xb9072144c00da0,0x7c0ac3217152400,0x7358521c7108800,0x431b00bc5120c00,0x3960d5392b044c0,0x21d0189ed60480,0xb58521c68009c0,0x6031390d61c80,0x6022383c4b42880,0x7022229c6b69820,0x580d02b12e78d40,0xb58524408189c0,0x83ce83313152c00,0x53cec3216984400,0x80147788cc4a160,0x502267c0ac5a120,0x231af1022e18500,0x59dee544092c0c0,0x221d00bc4304580,0x734871984c0a000,0x14871982f72da0,0x1390d21c700b000,0x1b58e2144f0a000,0x288b4198278e00,0x3822b6b922284c0,0x7c0a83313102d40,0x7822452d0581980,0x5e35390621580],[3,644,1592,700,1580,1696,2076,1464,1816,1064,820,576,1936,284,2056,960,900,1840,1576,57,404,1204,1688,61,53,1060,21,2064,49,1932,33,65,29,176,1308,37,1944,1808,9,936,1028,156,832,680],[]),
(0x6038c10c3807000b808f03c1ee030f1800,[0x282277b543490c0,0x3822583541488c0,0x6b0e37204909800,0x1b1af0c40e20900,0x89ac0446e21d00,0x3960d5393132c00,0x221cf6b0a218400,0x525683440779600,0x400891c1af0b040,0x121d06b0e408c00,0x139076360408c00,0x406962162505e0,0x2822973ce3590c0,0x8022b43122505e0,0x1b5850c40272080,0x23905635e218400,0x7a5860160450d60,0x231af720a218400,0x4a9ab03ce32a0c0,0x4120d60c510bc00,0x6b90621c7108800,0x31dee544092c160,0xa8866160303c40,0xe0d6244f42c20],[3,6,14,900,572,1932,320,652,2052,2072,824,1944,1076,1836,1456,1700,1592,1576,1688,29,21,1184,1064,65,61,2076,1940,1816,17,45,49,1308,33,41,936,680,832],[]),
(0xc218480d4304603061034c18066ccc61b0,[0x418d2a8c811c20,0x7822e5a50521860,0x680c32a93012c20,0x8022d628c811c20,0x19d04942f10d80,0x682304a8c410c20,0x1d2b7208c78460,0x1adcd4022f21d40,0x331af8256228400,0x701013a54f23060,0x23d495b9a819c00,0x3b96c1c40a79100,0x88ca2c4096b200,0x299300442f6b040,0x52de77406600500,0x1358a4c1c609400,0x7822362dc6414e0,0x3412b635e228400,0x201a883cec5a460,0x682255260408c40,0x1bd494022722dc0,0x15cd60c4f49c20],[3,6,30,14,22,1088,2076,1164,564,1564,1676,828,1940,1284,312,1428,1796,2096,1700,45,1964,1832,65,53,41,33,25,17],[]),
(0xc40644314304603061034c18066ccc61b0,[0x4ce2a98b7b440,0x3808f1b150425c0,0x22dcd3c1511a000,0x4822c6b8c311020,0xd0d3a56c83880,0x602297c047320a0,0x82d2869c8619400,0x299af4b0510c000,0x5022b73c8238500,0x101e90b58a2b8c0,0x280500ad2f329a0,0x1916e829113b400,0x125e3635c609400,0x325f00b59128800,0x2a0e591ed38d00,0x3a08f1b150045c0,0x502247b961408e0,0x89a703e0641580,0x2812e199f023560,0x1cce2a03062de0],[3,6,30,14,22,1428,296,1468,1164,1072,1564,2096,1284,1940,812,65,53,1668,1828,568,1088,33,9,1332,45,37,2076],[]),
(0xa026170144358025800c13c1e1ec0f6000,[0x598ea0160d40520,0xd6f3b1b012420,0x1904e0c1e704580,0x538d02b11103d20,0x116f38c500b1a0,0x102230b58523ce0,0x5a5aa440b131c00,0x4c1cb51cd143000,0x31b079dc118880,0x3156e43d2d54400,0x2816e43d2d30540,0x42dcd498ea040a0,0x301102bd2b535c0,0x1918d044307b840,0x801cb31d4341120,0x2a9ae5bd0230400,0x21e932dcd51ca0,0x5a5b029cc240400,0x10465244077b1a0],[3,6,14,644,576,2060,300,1804,1412,1472,2092,1960,1328,1572,1696,828,57,1448,21,696,820,1812,928,65,1576,41,45,1172,1180,61,568,1944,17,932,692,1052,1688,1200,1080],[]),
(0xa02a17014435802460301cc666630c41a0,[0x5396f430901a400,0x1814b7352523d00,0xd6e43d2123540,0x42dc75352381000,0x700901b10f51520,0x8254b71c9103100,0x1910e5bd3153400,0x7118850e0f4c400,0x284433440c79da0,0x5a5aa4407121c00,0x3cee1160133580,0x1180f3c4ac0c1a0,0x2396f429b01a400,0x131b00996f39400,0x331e72c03113800,0x1965131b079c20,0x1d8d32cb00a440,0x2022950e0e5bd00,0x396c428e480d20,0x11dac0c0b132c00,0x725e85407123000],[3,388,1576,172,1340,932,1936,1816,1416,1076,652,1572,1680,2072,928,29,65,1812,572,824,49,2056,1412,57,668,1960,1696,45,696,564,140,33,1324,176,576,13,404],[]),
(0x8c1025814385802038c03c1300e1c73b80,[0xa5aa0397019c40,0x8dd102e0a13d20,0xd6e1414f4b420,0x886b73551041e0,0x125ee5c14d08c00,0x13d2d50c0e0c560,0x2b58b3bcd122000,0x3e0a42dcd11420,0xae0a03d2513460,0x5bc0a6c42519040,0x3c08e2a51161800,0x19c54b58238600,0xa5ae1aa0b03c40,0x402302b58433ce0,0x89cd541f11a400,0x682277c082404a0,0x12dcf4b55108c00],[3,6,10,448,952,948,1668,436,932,1952,1176,1428,1196,1692,2052,552,65,1820,53,1080,1940,1432,912,700,13,2068,1328,25,1680],[]),
(0x52a4a0d18c4183061c35006040f0311a0,[0x10ea4ad0f6c060,0x311c958e05029e0,0x4b4e31103104100,0x102b434a950860,0x229ed3216504460,0x4254c6944408c00,0x59603329ee24400,0x3910098ea61440,0x61d310391013c20,0x160a7b88c59cc0,0x1902b419a504540,0x1c8e489e883580,0x2d8470e01794c0,0x311d100e055a9e0,0x2b86f5317130400,0x40c456903152400,0x21cd628e509840,0x3a5cd6403113c00,0x40a73358b711e0,0x425ac0444438c20,0x11d490b1b103900],[3,388,956,420,1288,1932,2100,148,688,1708,1568,2064,1560,1832,184,544,320,57,672,61,49,1212,1948,644,21,65,37,140,5,13,548,1164],[]),
(0x29a04ac11e04063c002310c260630c61b0,[0x818d124b033ce0,0x25105988d19d40,0x4ac6d21d4f04500,0x131ae33cb109c00,0x5248d1997104100,0x5810f51c851b520,0x699624440a2a4e0,0x6022773ca410c20,0x191d10258b7aa00,0x522054acc468c00,0x181252390f5c140,0x2022c53dc91ae00,0x35ea3952140960,0x4022752cc46a4a0,0x302222b5880a8e0,0x5ac43cc3110e0],[3,6,14,1216,1180,816,808,560,1548,1560,804,1832,1300,944,1464,1344,940,29,1668,21,45,544,17,1468,1956,57,308,688,1036,2072,1708],[]),
(0x6066c0ccf0078000780f3c1e01e3cc6000,[0x3dcb6c0a440ce0,0x2c4f0b06551920,0x1c8c1a12e7b600,0x526027848c1ac00,0x20d4e4b4500bc00,0x105ca6a48619400,0x88861c4096a9c0,0x3dc96c02821c60,0x5248c1c402805e0,0x3a0b03440d5b980,0x6b8480c40430ca0,0x299cc6c402404e0,0x24c32a9ac12c20,0x4a88c1822278600,0x6b8c42c40811c20,0x105ca6c40619480,0x1c851a02f741a0,0x24cf2a8e258580,0x3a1835b605019e0,0x583589e549940,0x2c480b1a92a8c0,0x5b10a3822679600,0x7344f09c8619400,0x524851ac500bc00,0x190301440d53920,0x8012851d8458de0,0x36057b963410e0,0x62cea045267a200,0x105cb6a4c428c00],[3,6,14,22,62,30,54,46,38,812,2060,1820,1284,564,1572,1084,276,65,57,17,49,25,9,292,772,2076,1324,1076,1556,572,41,33,1804],[0x8a0e62c1ee6906c5882a4800dc00a23,0x8b9ac5a0e20c1e41a9262800dc0a089])]

set_option maxRecDepth 9999 in
private def dg4_17_6 : Ds := [
(0x82e0680d9030782182cc4c118060cc61b0,[0x1814e640e143480,0x40cd2a96813820,0x220113c1ea1b1c0,0x400703b98553c80,0x2861221ae61e00,0x40c11731ea3c080,0x2822e4ace2784c0,0x3a1cc0446551880,0x229ed3c18e1a000,0x19011521ae81d80,0x3b92a7a08619400,0x21af63870228e0,0x8358b5440410c20,0x2cad3412e13c20,0x1022c5a606095a0,0x73d0b3822430ca0,0x190eb441ec72800,0x599b10142f13920,0x531cd3c0911a000],[3,6,22,14,296,2104,800,2092,1200,1088,1044,1836,2080,572,57,1568,17,29,1472,1284,932,1564,41,564,1832,33,1708],[]),
(0x954015410f078000982313118060cc61b0,[0xd50611285bdc0,0x4ee289664b600,0x159051dc64a160,0x1810e3bd6623580,0x1d4d4a02c32ca0,0x300470a12f2b540,0xd2d590ac838e0,0x3b5668212428c00,0x20d0e3bd7103580,0x81503352f120a0,0x702297c14408c40,0x40ce6a5e511c20,0x29a0a6a45109c00,0x3550795c809840,0x3ada9440c400ca0,0x20cef5b91104180,0x41857212450d60,0x115f0325b10a800,0x39097acc361140,0x8022b6b8e118880,0x221cd61df11ac00,0x31a3438ea5bc80,0x38af48d500ac40,0x525e50442c138c0,0x33cac6a50238400],[3,6,14,1200,1180,1560,1428,672,1448,816,25,1064,1312,33,932,49,1324,61,41,17,684,57,45,1852,796],[]),
(0x4c3087818003038339e07800e0e6183b80,[0x201812b9e852560,0x21ee625502b480,0xdd00bcea32c40,0x2918b6b9e952000,0x4481ba0a32ce0,0x21591039ab42920,0x302043b9a248d00,0x188ef32e110b800,0x2022a639e85a4a0,0x5bdc20446451420,0x188ea33dd10c000,0x231cd8810a4aca0,0x302233c1cd0a440,0x4b5d0044c539100],[3,6,10,18,42,34,26,696,37,2096,65,13,448,53,21,1808,29,2108,1796,49,1688],[]),
(0x8f00419cd871cc13c07801cc0c00003b80,[0x470111a83a4c0,0x220b3244419420,0x8d2d4416204580,0x8ccc3ae026c400,0xd4c0892741960,0x5a1210444a1bd80,0x29150881cf3a4c0,0x340e3045a511020,0x9701b0c86a420,0x41074986509040],[3,6,10,18,34,672,26,408,416,704,936,1156,1304,1168,1448,37,13,900,1708,29,1844,53,49,1852,1976,2064,65,45],[0x8c1ee6b16a4a0e6290620800de01b0f,0x8c1ee6b16a4a0e6290620800e0120cf]),
(0x438e781d8380e00e01f87e000000073b80,[0x8069111cc3b500,0x1d22431c419420,0x5aa2e6807013020,0x70c271022a4ad00,0x3022f2152c434e0,0x314878810c4b5e0,0x4681292c72ce0],[3,6,10,18,22,50,816,42,34,30,412,432,13,1668,1680,1156,1168,25,2088,53,57,45,1984,1976,796,2108,37],[0x8c1ee6b16a4a0e6290620800e203c0f,0x8c1ee6b16a4a0e6290620800e40438f]),
(0xe0000f00c0761c1e03c001c0e70e073b80,[0x4441c1e75a180,0x41e962c82304a0,0x3c1ab4004a0a460,0x3156963a1123c00,0x189875b6110bc00,0x3822e8354240520,0x5240e8448829cc0,0x382286c1c350520,0x63e0404563288c0],[3,6,10,18,22,46,38,30,832,2076,448,41,1852,2052,13,2064,33,25,65,2084,824,1972],[]),
(0xf80000cc00f1860783c00cc661e3cc6000,[0x1dc3441e549940,0x25b0728ac43ce0,0x2320b1bc4a0a400,0x1d706a02e2bcc0,0x15905986d0b840,0x25417c1871a080,0x2982e12171041a0,0x20d4b489f164000,0x41d4d499f174000,0xae0c8808619440,0x482237c18752080,0x3360e044a1408e0,0x12e0d044a430c20,0x41ccf2a9a08c1c0,0x2320b1c40a12420],[3,6,38,14,30,22,1972,1712,53,49,1592,45,1836,61,1468,57,320,9,41,556,33,1328],[]),
(0x304c60558430c030008f5c01ee03095000,[0xb5072144a60c00,0x35c7184c4628a0,0x1350608cea61000,0x604c4289b119c00,0x3da9138ea590c0,0x184086c54513080,0x2298e0bc6204500,0x182b63523388a0,0x35e5104c4628e0,0x8022952161791c0,0x135072182a60c00,0x1a0c5a5af2b8e0,0x59dcd4822f2c0c0,0xb1472145168c00,0x702257c0ca49160,0x41a90bcaa590e0,0x4822f29dc65b200,0x10c0a6450d09880,0x282067b522590e0,0x6a9032304b0a400,0x48227740c85bca0],[3,644,1332,704,1324,1568,2076,280,2064,780,440,904,1812,1460,1200,1704,316,1060,49,900,1552,9,1680,25,1944,5,956,29,17,21,1808,53,13,1936,576,564],[]),
(0x305460558430c030008f5c01ee03055000,[0x1a1b0628a408800,0x29c660ad91041a0,0x110e3321af04580,0x185c48315101500,0x40de170a1151000,0x5b8ea4c405819e0,0x4089515e170d60,0x23146435e310400,0x688aa6107109800,0x58109515ec73600,0x49dcc5c41033ca0,0x822a1b50c21440,0x382296b162304a0,0x5120f189d140400,0x1b1454360408800,0x412021bc3153800,0x182b628e2690a0,0x1c660a5a514180,0x282067b522590e0,0x38ea4ad06815e0,0x635072144e08c00],[3,644,1072,696,1060,192,1948,1704,784,1816,2076,900,572,652,440,1200,1460,1568,1928,1324,53,148,41,2060,776,1936,316,2068],[]),
(0x30d0615188c081b0004f6c098860075800,[0x8d00a927711e0,0x144d09869638e0,0x825457b90258400,0x82271298f1c080,0x44c520ef1c080,0x4822b63ca230500,0x6a0eb6440428cc0,0x4bd8b2390230400,0x1a0c5a5ae2bd00,0x10549045e780dc0,0x58230315e873520,0x21d8a0446d11820,0x724eb640c228400,0x7822b1292171200,0x4c18b1b90228400,0x1822d0a982240e0,0x8022a4ac25721e0,0x60225225a1408c0,0x7a48b6390230400,0x20cad41ccf04180,0x614896c40740cc0,0x1022473cf00a540,0x401b063ca649160,0x5022e21ded08c40],[3,6,1156,292,1704,1540,1200,1324,1460,652,448,1944,572,2068,784,2080,796,952,9,1040,49,1084,37,824,33,25,53,45,21,1816],[]),
(0x50a2a0b05804cc30007841cc00e1833180,[0x2d8d4bc6811420,0x1016c6a5cf0c060,0x395a873cd100540,0x2192e40cb064400,0x311a8740e304540,0x29d2e4049103d80,0x24f02ac8143d40,0x6102628cf1025c0,0x5bc6a14401825a0,0x51e0533c9143400,0x10471a1c9640c0,0x10dee5b1b00a400,0x1060c5c40d4bc60,0x4160723cd152400,0x3808f3054c438a0,0x3948130228629c0,0xceb74024119a0,0x125b10060c58de0,0x392428ce133580,0x6806713dcb64020],[3,644,1448,700,1440,676,1800,1948,408,2064,148,1544,1336,1168,1692,1072,900,2072,33,524,1568,1940,400,156,448,49,1420,820,956,1324,304,29,57,25,2100,45,948,1688,1172],[]),
(0xc2142214870489b000d34b1805030360a0,[0x146708a0c52500,0x2c8a4b443799c0,0x212a638a410c20,0x405a2838f150c00,0x395a283d1151800,0xa13010cae64400,0x4298e2b43001c40,0x24e32920263cc0,0x29d301182f04580,0x3c2b13527229c0,0x225ac5c40f33860,0x81c65418208b580,0x5b8ca2022978da0,0x502301342f438e0,0x801c650de16a160,0x15ac5190b3be00,0x7822d4a88271560,0x38d40718af43420,0x820c138cb103580],[3,388,1324,164,1472,1696,1172,1080,272,796,1796,956,560,1692,1940,53,664,29,788,676,1156,1824,41,1036,564,1948,416,9,184,1944,700,17,1804,2096,1288,1600],[]),
(0xca102214870489b000d34b1805030361a0,[0x4298e8086709400,0xcab638c820520,0x441c70b45150c00,0x41ec5184d3aca0,0x395a283d0654400,0x115c70bd0954400,0x38e450de8585a0,0x5bc6a244066a5c0,0x820c138cad04580,0x83146415a138800,0x2b04009911824e0,0x225ac5c40f33860,0xa12a638b110c00,0x7022450de15a1a0,0x404051460a3b980],[3,388,1324,164,1160,1728,312,1824,796,700,560,1928,1796,2072,832,1696,448,676,41,61,1156,1036,1552,1948,788,29,416,948,49,1172,664,9,1448,828,568,140,920,1940,21,420,2100,1828,1692],[]),
(0xe602c313c001e0780cc00c06060c319b0,[0x1d881b4814c140,0x3150a3ac914bc00,0x25ca2b0cb20460,0x4a18551c911b400,0x21a09195113b800,0x4916750cd12b000,0x41c6a234d104120,0x782305b9a609440],[3,6,38,14,30,22,1088,1444,2076,1332,1812,1692,828,1548,1940,2104,1836,2060,1948,1712,45,33,1572,49,1428,53,61,25,312,41,1700,1804,17,1984],[0x8c1ee6b16a4a0e6290620800e6007f9]),
(0xb00602b180710c2c00787800e061c33980,[0x424678349132c00,0x29d467321123c00,0x3a58e33c912b400,0x15644a90173e00,0x2418828cf132800,0x1d4923e0c704a0,0x3e02735470a560,0x725482ac9103e00,0x32189234b138c00,0x3102329a409460,0x720cb2822449e00,0x395ae33d114b000,0x34a23ad890a1e0,0x41ae32ce148d00,0x292270de40c160,0x2194828dd103200],[3,6,1472,944,1564,2088,1336,1700,1852,448,1948,1560,1696,400,1212,1940,560,1972,1444,1548,1300,672,552,33,1708,1440,688,416,1688,57,25,1976,29,1816,65,21,1344,308,408,37,17,1692,1556,1296],[0x8c1ee6b16a4a0e6290620800e8143f1]),
(0x3c0eb8e01c70fc0e01c070000000073b80,[0x8069111ea3ad00,0x1d034a9e611020,0x2140c345c85a540,0x62d4304446091a0,0x8c4a8816869d80,0x3a123045e509040],[3,6,10,18,22,46,42,808,424,34,30,796,412,49,37,1552,1540,1168,1156,25,13,1984,2108,2104,1972,65,61,57,53],[0x8c1ee6b16a4a0e6290620800ea03c0f,0x8be0d7316a4a0e3104c52000ea05c71,0x8b9b07a50762d46290620800ea0838f,0x8b5cf8250762d43104c52000ea103f1]),
(0xc884424482521624c3001e10ec01423180,[0x14690918832e00,0x28e37316d125e0,0x416d205c640ca0,0x399cc2bda44ac00,0x5218e1b5f010400,0x1049599c138de0,0xda65052262200,0x291ab4a0f074400,0x185f01195162c00,0xa18b5147013400,0x5346e621f010400,0x20e67048d588a0,0x405c36ad5111400,0x316a30a0f19c20,0x628c283c3102460,0x29701310f19c20,0x805236995101580,0x382241256c735e0,0x2022e320e35c0a0,0x8022d1954409900,0x534690c40880980,0x1d4b6bd0c72440,0x3b8c224409595e0,0x2d461146e7a020,0xa18b5440d14060,0x2022782d2830ca0,0x382257a56c219c0,0x102036bc2751180],[3,644,1564,152,904,1832,2064,1316,524,1692,400,1412,1340,544,284,948,772,1040,57,45,13,1960,61,17,9,576,41,148,33],[]),
(0xc81441148152582703001b1261848340a0,[0x2a18752e0f08800,0x5310d2a42f04600,0x95a862d5110c00,0x5218e2b5f010400,0x2b10352e0f08800,0x5a085705f111c00,0x28222305f058d00,0x285e61416a43000,0x830e56a8710a400,0x1296c434af0b800,0x80d4661cad00520,0x72d2232087045e0,0x408149d866b860,0x2022b488cd7b1c0,0x18229099a53ae00,0x602256bc2951040,0x115cc405eb04540,0x1822149d8469a00,0x19d866ad3100480,0x15cc4114b119e0,0x256d338683bc80,0x33ce57440959100],[3,900,664,928,652,1088,1552,520,428,1832,1316,2072,1412,156,788,1720,1968,1212,308,61,21,49,41,37,65,9,25,1032,288],[])]

set_option maxRecDepth 9999 in
private def dg4_17_7 : Ds := [
(0xd18050c12050853051054c18026b0360a0,[0x1e080ac65509a0,0x40e9515ed12c20,0x4ca64109195a0,0x3a0c5a5a4308a0,0x2df07292821c40,0x19f070c4c4a080,0x15f07048c49c40,0x28c14418b69060,0x41ed4a98418820,0x3e0c525a418820,0x3a074ac2629040,0x220e690aa58cc0,0x25457c0e410c20,0x2d288386530880,0x292883cc220460,0x35288308530460,0x220f58c4d51880,0x2d278382629040,0x3e084a8c220460,0x3a0f5a54621440,0x15f06086e49c20,0x32084b48530460,0x41e5524e410c20,0x256f8394521840,0x35f06292819c20,0x32074b44628c20,0x19e5424e460dc0,0x3e0e5256320440,0x3a084ac6530880,0x10af8382b49840,0x35278304628c20,0x41e65250220460,0x3e074a8a410c20,0x41eb4a9c320440,0x2d2d74182310a0,0x19f06102e4a060,0x1e0f5848d51440,0x292783ca410c20,0x25467c10220460,0x9107ac6753880],[3,65,57,45,17,9,37,21,61,5,25,29,53,49,41,33,13],[0x8c1ee6b16a4a0e6290620800ec000a7,0x8c1ee6b16a49d05308241800ec00159,0x8c1ec5a0a21b8e66a4815000ec00c85,0x8c1ec5a0a219dcd305492000ec00d11,0x8c1ee69cc31218b291490800ec01223,0x8c1ee69cc3131055a4245000ec01249,0x8c1e82b1621b8e66912a0800ec02483,0x8c1e82b16219dcd328244800ec02509,0x8c10c13cab1b8e90988d5000ec028a1,0x8c10c13cab19dc14b5462000ec02941,0x8c1ee6b16a4a0e6290620800ee02d81,0x8a54829cd07adae610430800ec0300b,0x8a50a29e067ada2091c36000ec03061,0x8b0446ac6174146424af3800ee030a3,0x8b0446ac6172a0833ce92800ee03149,0x8a1303954f3082b691c36000ec03181,0x8c1e7339a31218b2a8814800ec04225,0x8c1e7339a3131055852a2000ec04251,0x8a547320b07adae608811800ec04815,0x8a507828a67ada20b88c1800ec04861,0x8b82d20d6264146415277800ee048a5,0x8b82d20d6262a0831de54800ee04951,0x8a125540ef3082b6b88c1800ec04981,0x88d6578988838e90988d5000ec050a1,0x88d657898881dc14b5462000ec05141,0x8be0d72d89518a838c811000ee05261,0x8a4eb1b48f2a146839820800ec08207,0x8a4eb1b48f2a9103082e6000ec08219,0x8a4e8828c57ada41b84c0800ec0840b,0x8a4ea322057ada4189c16000ec08415,0x8b9a31048b64149798a83800ee08487,0x8b9a31048b62a0f4a0e62800ee08519,0x8a0b07a547308241adcd6000ec08581,0x88c4b6150f838e66912a0800ec09083,0x88c4b6150f81dcd328244800ec09109,0x8bdb072d2c518a410d013800ee0920b,0x88c4542d8f838e66a4815000ec0c085,0x88c4542d8f81dcd305492000ec0c111,0x8bdab4c1cc518a4120670800ee0c215,0x8a5ab7a9cc820e4118650800ee0d181,0x88c4541cc40b96c6a5f05000ec0d201,0x89d265410f2906b6b84c0800ec1020b,0x89d304194f2906b689c16000ec10215,0x8b5c40886c5a5f0518a83800ee10227,0x8b5c40886c5bd2a820e62800ee10259,0x89cd07a548290620adcd6000ec10261,0x895e468d674a146839820800ec10407,0x895e468d674a9103082e6000ec10419,0x8886d718ef8218b2a8814800ec10825,0x8886d718ef831055852a2000ec10851,0x8b5ee8256a610462a0670800ee10c15,0x888663b5cf8218b291490800ec12023,0x888663b5cf831055a4245000ec12049,0x8b5e95ba0a6104628d013800ee1240b,0x8b52f5b9506104838cc12800ee12861,0x888663a0a1231ae5a5f05000ec12c01])]

set_option maxRecDepth 9999 in
private def dg4_18_0 : Ds := [
(0x1ff01fe03fc0ff07f87f8ff3fdfe000000000,[0x7ba206c14c4c960,0x52590581e2705a0,0x6b1e172d514c000],[71,3,6,10,14,18,22,26,30,38,42,46,50,54,58,62,65],[0x128bdcd62d4941cc520c4180000001e03,0x128c1ee6b16a4a0e6290620800021fe01]),
(0x1800100fefe0007f03f83f87f1fcfefe0000000,[0x5c2207312d54900,0x525a16023043960,0x18831218a093ce0],[71,3,2180,6,10,14,18,22,26,2208,34,38,42,46,50,54,57],[]),
(0x1c0013f0001fc07f03f83f87f1fcfefe0000000,[0x6a9124be2e58180,0x4280d4c5e158980,0x1983229c9010220],[71,3,2208,34,38,42,46,50,58,26,22,18,14,10,6,2180],[]),
(0x1e0011f0001fc07f03f83f87f1fcfefe0000000,[0x316032441211c20,0x20e082c40711820,0x6256f521d26c400],[71,3,2208,34,38,42,46,58,54,26,22,18,14,10,6,2180],[]),
(0x10f01f00001fc07f03f83f87f1fcfefe0000000,[0x316032441211c20,0x20ce83082504600,0x20e0c2c40711820,0x398b0190520c400,0x18826040a9220e0],[71,3,58,54,50,2224,42,38,34,26,22,18,14,10,6,29,65],[0x11941ee6b16a4a0e629062080000100ff,0x128c107315cd63c831056a4800041010f]),
(0x11f01e00001fc07f03f83f87f1fcfefe0000000,[0x14004184a83a4c0,0x398b0190520c400,0x5a91203e0e4b580,0x4a9b072d0f04980],[71,3,58,54,2228,46,42,38,34,26,22,18,14,10,6,2060],[]),
(0x13f01c00001fc07f03f83f87f1fcfefe0000000,[0x14004184a83a4c0,0x398b0190520c400,0x4be12639606a140,0x6ad120258f83940],[71,3,58,2232,6,10,14,18,22,26,50,46,42,38,34,65,2052],[]),
(0x100ff8000fe0007f03f83f87f1fcfefe0000000,[0x735905a93244400,0x5241182162605c0,0x20cb078826048e0],[71,3,54,50,46,42,38,34,26,22,18,14,10,6,65,2236,2080],[]),
(0x1e001007e00fcfc07e001f83f0fc7e7efc00000,[0x190520ba2d280c0,0x18404145a72a0c0,0x62d50425f23c400],[71,3,62,54,6,10,14,18,22,2180,46,42,38,34,30,2204],[]),
(0x1f0010f801f0003f01f81f83f0fc7e7efc00000,[0x188ac2061179800,0x28c127c60130880,0x18404146072a0c0,0x5a5d169e4c40140,0x5a14e49db264400],[71,3,62,54,50,42,38,34,30,2204,22,18,14,10,6],[]),
(0x1f801003e007c01f1f01f03e007c3e3e7df0000,[0x585a36008f138a0,0x740c803d4b4b0e0,0x7ba478012d53100,0x83dc702d4c33500,0x2064018965645a0,0x51d30419f274400,0x1804c091a859ca0,0x104115c8ac1b480,0x20cf3a54170e00,0x39093994178a00],[71,3,62,58,6,10,14,18,50,46,38,34,30,26,65,53,1668],[0x128b16a4a0f0798a473462080006001cf]),
(0x40ffc00001fdf8003f83f87f1fcfefe0000000,[0x6b1f05a93244400,0x5a0114a9b078580,0x5240d441e258d80,0x310f0194520b800,0x9060398b274040],[71,3,50,46,42,38,34,26,22,18,14,10,6,2240,2052,65,1852,2080,53],[]),
(0x100ffc00001fdf8003f83f87f1fcfefe0000000,[0x14004184a83a4c0,0x39012118a11c1c0,0x4b20f6c40a5c900,0x4b1485be11049a0],[71,3,50,46,42,38,34,26,22,18,14,10,6,2232,2080,65,1852],[]),
(0x13c01c0003f8101f0f000f81f07c3e3e7df0000,[0x71d2c4197254400,0x214520b630181e0,0x1422d080a721860,0x189f22c22023420,0x834c55002b13060,0x49cd28390062960],[71,3,46,42,2200,26,30,34,18,14,10,6,1216,2052,65,1976,2072,2180,1724],[]),
(0x607fe00000fcfc07e001f83f0fc7e7efc00000,[0x1060d180c829c80,0x644124257051de0,0x2920d1b85209800,0x311b0194520b800,0x2824e8348330820],[71,3,54,46,42,38,34,30,22,18,14,10,6,832,2052,1972,65,2076,2236],[]),
(0x1007fe00000fcfc07e001f83f0fc7e7efc00000,[0x424eb041e250580,0x5a5808c1ea3c900,0x311b0194520b800,0x10dc1341b201480,0x63e12045474a160],[71,3,54,2228,6,10,14,18,22,46,42,38,34,30,2076,1852],[]),
(0x141c1b0001f81f0000f80f81f07c3e3e7df0000,[0x5a8d1049886c120,0x23e12045c1188a0,0x1040f845c928c80,0x6a9885a4f234400,0x19012746022bc20],[71,3,50,42,38,2212,30,26,18,14,10,6,2180,1472,1968,2084,2052,65,1852],[]),
(0x7f81f0001f0003f01f81f83f0fc7e7efc00000,[0x8866041e7220a0,0x3121213c6028620,0x4a16e3a9b204180,0x241e728c5109800,0x520123a5ab641c0,0x2be03310520c400],[71,3,54,50,6,10,14,18,22,42,38,34,30,1472,2076,1968,2236],[]),
(0x141c18e006381f0000f80f81f07c3e3e7df0000,[0x209d2046011bca0,0x88a620dcf84400,0x3a1524c160331a0,0x2be12045c118880,0x6a9885a4f234400,0x1060f045c32b080,0x104861be1171400,0x3a1ae6260b32800],[71,3,50,2224,6,10,14,18,42,38,30,26,2180,1728,1956,1852,2052],[]),
(0x118e18700c1c0c0f6079c038003c1e1e3cf7800,[0x29d4b4c10d33800,0x5840f8304521860,0x418e5b4c2284e0,0x3964a801cc32da0,0x2064013e035c580,0x39930439b22a800,0x2086b0be1104980,0x31ca9049ac42d40,0x439454b4f134800],[71,3,54,46,6,10,14,38,34,26,22,1340,2100,65,1952,29,49,576,1964,1856],[]),
(0x10f81f0001f0003f01f81f83f0fc7e7efc00000,[0x1060f180c829c80,0x311f214221180a0,0x4a9b2641c758100,0x311f0194520c400,0x425d06ac0c3c940],[71,3,54,50,2224,42,38,34,30,22,18,14,10,6,1852,2060],[]),
(0x66019e00838001f67000f81f07c3e3e7df0000,[0x190a26c41283c20,0x1c1e62022513420,0x3b169321d154800,0x8c8b2822d141e0,0x28c52045a123e00],[71,3,46,2220,2236,38,30,26,18,14,10,6,1956,1856,2072,2200],[]),
(0x51c1a1c09c0001f40fb8001f07c3e3e7df0000,[0x241f20b220188a0,0x1be062081109580,0x1880f0c5892c080,0x41d6c53dd233400,0x524f04024673560,0x2903283c6c10220,0x1041163c8619ca0,0x808050c58a1a480,0x10cac241f104820,0x52c08749b03a4c0],[71,3,42,38,2212,30,26,18,14,10,6,2236,1944,1856,1972,2228],[])]

set_option maxRecDepth 9999 in
private def dg4_18_1 : Ds := [
(0x4cc183c0780198000f80f81f07c3e3e7df0000,[0x104a620dd1041e0,0x28dc12441213e00,0x4a1876bd71048c0,0x141ec202250b860,0x20ca08b8527c020,0x13e082822e09060,0x628f0348085a5a0],[71,3,50,2224,6,10,14,18,42,34,26,1728,2088,1952,1852,2208],[]),
(0x7f818780f00003f01f81f83f0fc7e7efc00000,[0x2be03310520c400,0x241eb28c5109800,0x638f04480a5a5a0,0x5258f5c80e434e0,0x1802613e072a480,0x30c52094808c1e0,0x290c21c4127c020,0x88041c1ec334a0],[71,3,54,50,46,38,34,30,22,18,14,10,6,1856,2092,1948,2236,2052],[]),
(0xbc01dc00078101f0f000f81f07c3e3e7df0000,[0xc045045a721860,0x112120be2d28060,0x104aa20db0045e0,0x49d905c41233900,0x2c1f2045a220460,0x4a00b349c754180,0x71d2c4197254400,0x3022c8292238500],[71,3,46,42,34,30,26,18,14,10,6,2232,2180,1216,2072,700,1728],[]),
(0xbe01ce0003c180f07807800f03c1e1e3cf7800,[0x5a8cf2b98849c00,0x605f06808a1a440,0x3a17054412338a0,0x6824163e0a1ac80,0x48168541cc2b4e0,0x7b5c40306a12420,0x1120f08db264400,0x86f805a761480,0x682507b0491ac80],[71,3,50,42,38,30,26,22,14,10,6,1088,2068,1976,2096,33,1924,572,45,1428],[0x128c1ee62cc5234620a928380008100e7]),
(0x87818780f00003f01f81f83f0fc7e7efc00000,[0x5822a81da270580,0x30e120be2028880,0x105f0180c829c80,0x638f04480a5a5a0,0x88cb2022583c60,0x4a00e3c96a6bd80,0x3120f194520c400],[71,3,54,50,46,2220,38,34,30,22,18,14,10,6,1856,65],[]),
(0x80ffe0003e0007f03f83f87f1fcfefe0000000,[0x30df0214470c800,0x14004184a83a4c0,0x4a9120456e83580,0x4ba124356c50220],[71,3,54,46,42,38,34,26,22,18,14,10,6,2240,2080,1972,2052,65],[]),
(0xbc01e000007cfe00f000f81f07c3e3e7df0000,[0x189ca241b109400,0x28db07441211020,0x5a9904a0f233c00,0x188862822e83420,0x424cf81d7104980,0x62ced341e952000,0x4be0e520ec32c00,0x53e085a4f233000,0x4adf20410751980],[71,3,46,42,34,30,26,2200,18,14,10,6,704,2052,1976,2088,65,1212],[0x128c1ee6ad49620e62906208000a0c1c1]),
(0x100ffe0003e0007f03f83f87f1fcfefe0000000,[0x14004184a83a4c0,0x4b0124460d53960,0x30df0214470c800,0x4ad92429d068220],[71,3,54,2236,6,10,14,18,22,26,46,42,38,34,2080,1972,65],[]),
(0x14e01b00083c000f387b878f03c1e01e3cf7800,[0x7888b185524c400,0x3b60c74412320a0,0x3140d845c2404e0,0x41db0619d22c400,0x29c127460c33500,0x2284158c0f4ca00,0x4860b5008619440],[71,3,2180,6,10,14,50,42,38,30,26,22,1088,2068,1968,65,2052,2196,1468],[]),
(0x307ff00000fc03f3e03e003f0fc7e7efc00000,[0x4a9687c1d1048e0,0x41c114c1e258540,0x19412088cc83480,0x5a9f0725123c400,0x198506943203080],[71,3,58,50,6,10,14,18,22,42,38,34,30,1720,2240,2052,2076,1968],[]),
(0x7c01f0001f801e000f80f81f07c3e3e7df0000,[0x1060e880a719880,0x41cc04c19154960,0x214608ba1213c20,0x10c0f0c5c62c080,0x499916c24b400e0,0x4014f59da9640c0,0x52d90048cd43920,0x520ec4adb2040c0],[71,3,2200,26,30,34,50,6,10,14,18,42,1472,2236,1968,2088,53,2052],[0x128c1ee6b16a4a0e62906208000c0b0c1]),
(0x1007ff00000fc03f3e03e003f0fc7e7efc00000,[0x8c44041872a0c0,0x2920c1b45209800,0x4a1f27422051d60,0x28cc12320d04840,0x7440b7c8ec53520],[71,3,58,50,2224,42,38,34,30,22,18,14,10,6,2076,1720],[]),
(0x180e178003e003f01f800780f03c1e1e3cf7800,[0x1048b182306bdc0,0x189d0691f20c400,0x23e20741b210c20,0x4a9055b0d23c400,0x8a0d045e822460,0x1d0f4ae0c328a0,0x49d70329122b000,0x5b0aa044ce4b500,0x800470bd0430ca0,0x42540315923c160],[71,3,54,46,2208,34,38,26,22,14,10,6,1588,2180,2080,576],[]),
(0x383ff800007c01f1f01f03e007c3e3e7df0000,[0x4a1e7541d2044c0,0x31dd04022f4ad40,0x2919058c520b400,0x41cd1041c250520,0x1882c291b25c000,0x424f2329c08c1e0],[71,3,58,50,46,38,34,30,26,18,14,10,6,1720,1964,2052,2240],[]),
(0x7c01dc0047801e000f80f81f07c3e3e7df0000,[0xc405141e721860,0x4259059c12329a0,0x290120c5c21c1e0,0x6a4d20320b428e0,0x5a8ee335e802580,0x189ed241d109400,0x2920e1bc520c400,0x3990c6a4125c140],[71,3,2200,26,30,34,46,42,18,14,10,6,2236,1960,1728,2052,57,49],[0x128c1ee6ad4941ccc2906208000e09c41]),
(0x1003ff800007c01f1f01f03e007c3e3e7df0000,[0x89b06006b238a0,0x382307192f42d40,0x2919058c520b400,0x525f27422039900,0x2080508d90599a0,0x744087c8cd4b140,0x4990e38221509e0],[71,3,58,2220,46,50,38,34,30,26,18,14,10,6,65],[0x128c1ee4a0ed618a45a862080010101cf]),
(0x180e167003e00c7063800780f03c1e1e3cf7800,[0x6b8020c5e81a480,0x62c113491049d40,0x20c520be206c1c0,0x20df20460e13420,0x18411789a574080,0x39930431722a800,0x3158f5c80a3a600,0x744046c82912860,0x104652360e045e0,0x822f10dcb6b080,0x4aa468818e5b500],[71,3,54,46,2220,38,34,26,22,14,10,6,1332,1824,2180,41,1972,2092,1600],[]),
(0x1300fc380181c6073e03e00380e07070e073b80,[0x4691394c434e0,0xa80810d303b160,0x58d123c12a10020,0x3159169250701e0,0x1892c440eb0a800,0x58b6a84581060,0x49e428816e53d00,0x4a0023c94f0b860,0x6b24e800c228480,0x7b8892822d3b100],[71,3,58,50,6,10,42,34,30,1948,22,18,61,53,412,2192,1208,13,2064,65,1720,1472],[]),
(0x1007fc380181c6073e3be38380e07070e000000,[0x806413a07320a0,0x1282700d7049100,0x8006c104ca2ac80,0x18924440eb0a800,0x189103857252400,0x292503006f13420,0x186498014659040,0x426239016e3bd40,0x310b2041e160da0],[71,3,58,50,6,10,18,22,42,34,30,1948,25,412,13,1208,61,37,824,1728,2088,45],[0x11941ee6b16a4a0e62906208001010c0f]),
(0x80fff0001e0007f03f83f87f1fcfefe0000000,[0x5c41243a0d4b140,0x18826040a9220e0,0x310f0194520bc00,0x5a2506022e53520,0x988019c522c1e0],[71,3,54,50,2240,42,38,34,2080,1968,26,22,18,14,10,6,2052,65],[]),
(0xce01f00003c000f387b878f03c1e01e3cf7800,[0x3822943a0d330a0,0x41dd064412334a0,0x9069141f104940,0x28227641a230500,0x1120f0c80354560,0x398ac045c2441a0,0x3e025a48a1b820,0x23e0c48c4b0a800,0x5116f1a4520c000,0x53e0c1a44b09000,0x281c6641aa424e0,0x88107c54c23460,0x4be0c20c4b0a800,0x58d41209307c800],[71,3,2180,6,10,14,50,22,26,30,42,38,1088,2068,1968,2084,65,61,572,2224],[0x128c1ee6b149410620ace62800120900f,0x128c1ee6b149590620a0e628001409207,0x128c1ee6b1694106209cc550001609603])]

set_option maxRecDepth 9999 in
private def dg4_18_2 : Ds := [
(0x100fff0001e0007f03f83f87f1fcfefe0000000,[0x241e838c4609400,0x2be033105209c00,0x5a9b0648114b900,0x398a21900f84820,0x4461be0c3b8a0,0x18826040a9220e0,0x20cc139450049e0,0x7440a6c90c5bd20],[71,3,54,50,2236,42,38,34,2080,1968,26,22,18,14,10,6,29],[]),
(0x140e1b8008e0000f03f83f87f1fcfefe0000000,[0x1be113864611480,0x8a0f044a922060,0x4ba306824c42d40,0x78887184d22c400,0x4022e5c18150920,0x3984e0c1e428c00,0x18832018857c0e0,0x2c1e820c4709800,0x19cd20102583c40,0x28607300891a040,0x241e828c4709800,0x3140f8482e19c80,0x6c80a645cb43d20,0x314f07802c1b480,0x341e81944709000],[71,3,2180,6,10,14,50,46,38,34,26,22,1344,1964,2080,2208,61,956,29,2052,65,17],[0x128c1ee4a0eb534c5230620800181010f,0x128c1ee1882b5352861cc520001a10127,0x128c1ee3148a4b58838c4158001c10163]),
(0xc07ff8000f003c001f81f83f0fc7e7efc00000,[0x8c4603a0f22ca0,0x311d0194520bc00,0x3a1706022e53520,0x4a972641a041e20,0x1060e180c829c80,0x6b0115c8ee53d20,0x2986f0905074800],[71,3,58,50,46,38,34,30,22,18,14,10,6,1720,2076,832,2052],[]),
(0xe601f800003c0f0078187b0f3c1e01e3cf7800,[0x190114c82e82840,0x3a012345e564160,0x398082c5f060560,0x2ae0c044e130900,0x189b0205524b800,0x1120d08d524c400,0x185d0689404ac80,0x209315064d83860,0x105b07440c1ac80,0x4b82f1296400da0],[71,3,2180,6,10,14,54,22,26,30,46,38,1588,2220,1344,2068,1940,1836,57,2084],[0x128c1ec5b9aa490620a0e628001e06807,0x128c1e9439ac5906209cc550002006a03]),
(0x1c3ffc00007c01f00f8f01e07803e3e7df0000,[0x10590500ad22c60,0x399b07022a4bd00,0x2917050c520b000,0x41dd26c1e089920,0x4a1d06c4123bcc0,0x2888c1857254000,0x10c870050b828c0,0x4990d38221709e0],[71,3,58,54,6,10,14,18,46,42,1960,34,30,26,704,65,2052],[0x128c18b52507798a473462080022101cf]),
(0xce01be00003d8f00078078f03c1e01e3cf7800,[0x299906822f3a500,0x41df064412334a0,0x20d50489d20ac00,0x9305848a1b1c0,0x29ccf88110609a0,0x6b011795093a8c0,0x1896e5413209000,0x7088b185524c000,0x395b0622408bcc0,0x4856e5008d1b040],[71,3,2180,6,10,14,50,2224,42,38,1700,30,26,22,1456,45,53,1856],[0x128c1ee6b1494106209cc558002401e03]),
(0x1300f03f018fc63f31c31c1c07000e0e1c00000,[0x804519d6d230c0,0x12806184ac24160,0x344122150b4a8e0,0x28228219ca3ad20,0x104ca2c0835c800,0x15a4618271a040,0x7b9103c809645a0,0x894d5824481460],[71,3,58,50,6,10,42,34,30,22,18,1168,37,796,25,13,1692,1984,2088],[]),
(0x1007f1f80c71ce3871c00380701c7070e000000,[0x18924440ee0b400,0x2965605e7220c0,0x104f048da8049c0,0x49d0b8824d53980,0x804661024e2b480],[71,3,54,46,42,34,30,1192,22,18,10,6,1156,37,1564,13,412,1984,2236,57],[0x11941ee6b16a4a0e6290620800220638f]),
(0x3ff03fe07fc1ff0ff8ff9ff7fc00000000000,[0x20468100eb328a0,0x414e3310520a400,0x2912a40c4709800],[71,3,6,10,14,18,22,26,30,34,62,58,54,50,46,42,37],[0x128c1ee6b16a4a0e629062080026003ff,0x12898a4188305a9283bdcd6000280041f]),
(0x1f0010f8000fc03f01f81f83f0fc7e7efc00000,[0x184118088c334a0,0x5b9287a8ed04980,0x8c4404609320a0,0x3a56c429d27c400,0x6b1615250f3b800,0x735e14b10b3a800,0x49c0a645e240560,0x5a5cc4280f6c8e0,0x5bc124b1c7521a0,0x61dcb6814248500,0x69e0a021e1609c0,0x629a15a50f3b800,0x51d2e401a260560],[71,3,2204,30,34,38,42,58,54,50,6,10,14,18,22,61,2052,2180,45],[0x128c1ac5a9e941cc520c4170002a00783,0x128c16a4bdac41cc520c4170002c01383,0x128c1cd62d073292520c4178002e03183,0x128c1ec5a928399c520c4168003007083,0x11941ee6b16a4a0e6290620800280ff81]),
(0xa331b3009801078003b3c18761cc0c01c73b80,[0x290e8329eb6c000,0x105314418071060,0x189304441273020,0x7440c8482a1ac40,0x3acc5548116c080,0x89ee0452619d80,0x398112ca0f53560,0x4a0027c98509060,0x3901232dea2c1a0,0x51e0d598b224400,0x29cd28354f20160,0x6958a790e932000,0x5a8b121a4d38200],[71,3,42,34,6,10,26,18,2200,1464,1944,448,2052,1712,2064,1832,61,13,1460,1924,956],[]),
(0xa067a01eb0010f0180187b0f3c1e01e3cc6000,[0x29cc80360f60560,0x13dc55352408c00,0x3360163d6829c00,0x1844e7812523540,0x2b6125bd8730100,0x1a8110c9c223d20,0x20d4d4c9f113820,0x4196f614f06c800,0x1040e7c88651520,0x5ee1408651520,0x7b525198e140800,0x804a6bdc621460,0x5a20d61cd22c400,0x524510924f70060,0x6824c79502304e0],[71,3,46,38,6,30,22,14,1344,1676,1084,1836,312,2084,53,9,1948,25,1588,1956,61],[]),
(0x1803f30c0d8001e000fbc001f07c3e3e7df0000,[0x4a0f23422f50160,0x1b2120bdc0208a0,0x48828dec13a00,0xb9ea28c0483040,0x425525be30380c0,0x31d124b14f68220,0x52e206c0d24b900],[71,3,42,34,2224,26,18,14,10,6,2232,2088,1560,1952,1832,2080,1844,1944],[]),
(0x1843130c0c60066000fbc001f01c3e3e7df0000,[0x1bdc46405209400,0x4a1b0348075c540,0x28c83c1af49160,0x32d2f4480d544e0,0x189cf604b224400,0x7040c8448912060,0x144a0b9e323200,0x8024f728692a080,0x52cc93c1b203d00,0x80451bdcc81880,0x742249006912020,0x32e483822f4a9a0,0x3d015320729880,0x2418b184057b840,0x29070139f20b000,0x31e4a8810c5b520,0x4ae46402303a9a0,0x13dcb2006583020],[71,3,2180,6,10,34,26,18,2220,1216,2080,1560,956,1824,1944,2104,1968,65,1844,61,1588,1332,2092,1964,21,13,1472,696],[0x128c1ee6b16a41cc520d2208003218807,0x128c1ee6b16a314834a04138003418813]),
(0x1803f1e00cc008e020f80f8e007c3e3e7df0000,[0xbdc620c4b81400,0x20e022ac127b820,0x6212f6c80a3c4c0,0xc8c285ee14160,0x1143282c801bdc0,0x104105b88a1a4a0,0x544084c98d3b8c0,0x188802c17273c20,0x105ee0416621ca0,0x524eb439808b640],[71,3,38,2220,2232,30,26,18,14,10,6,2072,1444,1944,1828,2100,1456,45,57,2104,1468,21,61],[]),
(0x184311b00c600a6020f80fa6001c3e3e7df0000,[0x1bdc45c05209400,0x69d104c80c544c0,0x5ba45880680a440,0x31c11649af42920,0x702305902912060,0x32a30482486b0e0,0x31c11549b063d20,0xbdc62886402e00,0x2006a12e017b8a0,0x4440d4c8cb638e0,0x105ee0416621ca0,0x19012088ae7c160,0x3b411349904a900,0x39416ae092a080,0x91ee040a719840,0x51d3043db2030c0,0x139f10482519160,0x139f182e4419420],[71,3,2180,6,10,34,26,18,2200,960,1440,2072,1208,1824,1944,2104,1856,2100,65,1312,1468,1580,61,1720,21,448,2052,1928],[]),
(0xa781a98080e1b00003a63b3801c0e70e073b80,[0x11053c1a14b940,0x43dcd1a56238400,0x3154e4c41283080,0x189103c40b74820,0x10cd81d854b940,0x7440b8482611460,0x481466b98829c80,0x8022973082304a0,0x72e078806511020,0x3a1ee0482a1a440],[71,3,38,30,6,10,22,18,448,2084,824,1708,2052,1808,1968,1820,65,41,444,1924,1684,1460,57],[0x128c1ee6b168398aa20d2208003614037]),
(0x140678780c0c0f000678678cf03c1e60c0c6000,[0x139e5440e408c00,0x54448906395e0,0x10c24039e53c100,0x524cf2c41263560,0x3a0127c4491a880,0x5b1305481133ca0,0x239f23c10310020,0x43e41880693a880,0x105cf04865418e0,0x7402d10243290c0,0xdee3c10b11020],[71,3,46,38,6,30,22,14,1060,316,1964,1720,2228,1308,65,804,1820,2092,1600,1924],[]),
(0x503f91c09c010e040fb8001f07c3e3e7df0000,[0x3c4126ade9428c0,0x52cf234109881a0,0x20dee1419209400,0x1b20673c4509000,0x2920f1b0520b800,0x5a4f034408549a0,0x1040c8388a1a4a0,0x1321273ca308080,0x5a5a654412440e0],[71,3,42,38,30,26,18,14,10,6,2240,2236,1828,1560,2100,1924,2052,1972],[])]

set_option maxRecDepth 9999 in
private def dg4_18_3 : Ds := [
(0x1803f11c09c010e040fb8001f07c3e3e7df0000,[0x1bdc68304509000,0x28c321320023dc0,0x5a9103b9b24c400,0x6a14f4c8113acc0,0x1040c8388a1a4a0,0x2907013dd20b000,0x2906f141920b800,0x105ee600a721860],[71,3,42,38,2224,30,26,18,14,10,6,2232,2084,1560,1828,1944,65,61,1972,2100],[]),
(0x1ac01107087010384038e01f87e00e0e1c73b80,[0x69de9020ca2c080,0x4a0d02b9b23c400,0x34a9240ca3bd00,0x3362f4824821ca0,0x50e025b0120b9e0,0x8024f7346959d40,0x8dcf648025c540,0x1894458410639e0,0x41c116a4b0238c0],[71,3,2180,6,10,42,34,30,22,18,1216,2076,1552,828,1820,1936,65,61,2052,1456,1592,1924,2104],[]),
(0xc067c01e3c0130067800780f3c1e01e3cc6000,[0x314e803a0163d60,0x15474998280560,0x280e142dec341c0,0x2b1eb441d2018e0,0x20c510b64053d20,0x7840d7486511880,0x64246881095a8e0,0x38a430deb0b040,0x3156063e123b900,0x7b8c428c4809c00,0x82c08648ea2a4c0,0x7804708ccd710a0,0x2054e4bc0d1c840],[71,3,46,38,6,30,22,14,1324,1592,1804,1728,1972,57,1572,1836,9,25,292,61,1084,2068,2188],[]),
(0xc187a1863c013306060198333319860c0c61b0,[0x7006122dec440e0,0x32830144124b4a0,0x231f03ac68049c0,0x1d4f4a04b0b1a0,0x62c088486a72480,0x3ce5439a410c20,0x3c430b5c5418e0,0x3824c7b88118900,0x5440d848ab33120,0x4a8500c4122b4c0,0x6024882c6a72480,0x41c811b5cc7ac00],[71,3,46,38,2228,30,22,14,6,1572,1692,1856,2068,292,1324,2188,9,1068,1932,61,33,1284,828],[]),
(0x67012f00e60047003810780f1c01e1e3cf7800,[0x822a83c8511860,0x208327ba2a18200,0x31cb2045305bd80,0x8022e7b08609c40,0x20a120aa2e181e0,0xbdb0544021ac80,0x2082e7c15204460,0x10c92005cf6c140],[71,3,34,26,22,14,10,6,2180,2224,2220,1856,1468,1460,1600,1340,29],[]),
(0x180673e00bc0100f0780780f003c1e1e3cc6000,[0x5444896669580,0x5b0b1035c148940,0x62c126c44922860,0x4153053dc6048e0,0x5264d7022559980,0x83c2810243290c0,0x3c4708ccd810a0,0x4ba46880ec52d00,0x1058f5c1b219000,0x83cc428c4809c00],[71,3,46,38,6,30,22,14,1592,1332,1836,2188,2104,1700,65,2204,804,300,2060,61,1084,576,1300],[]),
(0x381fa0e03e01c0f1c003807003c1e1e3cf7800,[0x4822b7160751900,0x896f601a824060,0x4a8b03441271d00,0x1103200d6f63600,0x4a8b2340ee40220,0x34412729e82a4e0,0x189b0205925bc00,0x338e0895124bd40],[71,3,46,38,34,26,22,1568,14,10,6,2240,1684,61,2236,2104,65,49,2056,1924],[]),
(0xa331b300181d678003b3c180600c0c01c73b80,[0x10460960852560,0x301b02154f3a160,0x31d4f5c810244a0,0x1896e532120c400,0x2361253d66380a0,0x1864b7022882440,0x52d110404409460,0x540115986511020,0x52e228024609c60,0x7304f0c80344520,0x7b48c2824641d20],[71,3,42,34,6,10,26,18,424,704,1460,1704,1588,1412,53,45,2224,1156,2064,956,21,2104],[]),
(0x38e138e0b1c100f1c01c038003c1e1e3cf7800,[0x104881822d7ae00,0x14d03b90c4ad40,0x1064f2022b1b200,0x13d906c41219020,0x6816f6044521860,0x29c127194c4ad00,0x4851896f641a0,0x3810c2b9aa5a4c0,0x62dae048a438cc0,0x844047c82812860],[71,3,46,38,34,26,22,14,10,6,2232,1836,1724,49,29,1952,17,53,1856],[]),
(0x9f01e0e0003cf807c003807003c1e1e3cf7800,[0x4012d53cac32ce0,0x280eb33d2e53500,0x104881816d83980,0x4a9f2020cc3aca0,0x1918d5c41214020,0x6ba219004621c60,0x18811090ab6c1c0,0x4be07520cc2ac00,0x396493010d7b940],[71,3,54,46,2240,38,34,26,22,14,10,6,49,1540,17,57,41,1972],[]),
(0x7e017e00fc0000f0078078f03c1e01e3cf7800,[0x298e14022c7b600,0x888c1816f54120,0x844027c82722060,0x20d3100a0b7a820,0x3201229d8f741a0,0x601c56a50b328e0,0x20c32009505bd20],[71,3,6,10,14,62,54,50,42,38,30,26,22,33],[]),
(0x19981007e00fc3c71e3983b070e07070e000000,[0x58258ca831c80,0x11063946c12c20,0x344122146e13420,0x292293006e13420,0x6b8902c81161960,0x315815c4126b880,0x4a8500c8033c500,0x3a14b4824280de0],[71,3,62,54,6,10,46,38,30,22,18,1028,772,57,1340,2232,2100,404],[]),
(0x1007f998000fc3c71e3983b070e07070e000000,[0x8046d100ca2a480,0x810c92806e13420,0x4451ae0831c80,0x316120106e13420,0x11063946c12c20,0x3be418812c52d00,0x10c120c0e549940,0x3141224163689c0,0x525013c24f10060,0x72e12030cd2bc80,0x4a90091c511bc20,0x5b9a56480f34480],[71,3,54,46,6,10,18,22,38,30,1068,1564,49,33,25,41,57,13,65],[0x107ca2e6b16a4a0e6290620800381007f]),
(0x701f701ee03c7003803800f03c1e01e3cf7800,[0x8865201aa62dc0,0x1892e205ab62800,0x6b9840482819c40,0x20c320096e53120,0x29d093022d7ba00,0x1006f2052c53560,0x31d11049ee2b600,0x83e478810b2a8c0],[71,3,6,10,14,62,54,50,42,38,30,26,22,17],[]),
(0x4931453094618001bc243a6001d0ec01c73b80,[0x61c12344af4c140,0x1bd70444020c9a0,0x3b1d12bd2031140,0x12de96ba0800c20,0x7c403849a609c40,0x1220a6b9eb08c00,0xc1eb8806669c40,0x31c8f2c40954980,0x42dcd0482519040,0x2b98b3a13222800,0x13d72045016c060,0x848097c4e230d80],[71,3,26,18,2212,10,6,2216,2180,440,1816,1588,1796,1472,1340,1944,1084,1216,2072,29,688,57],[]),
(0x49994518943180019e261a3010d8660c0319b0,[0x9d6f0220e68c40,0x314126448f54120,0x280ce61d2f1c080,0x122126b9eb080e0,0x42dcd0482410ce0,0x11e61b9872a140,0xb60813d723c400,0x38e94156218480,0x3324f4aa03890a0,0x2987023d2a64800,0x38023135d043d60,0x2987102a0463920,0x20c0c74927320a0],[71,3,22,14,6,312,1812,1588,832,2068,1084,1064,560,2092,1948,1340,1940,61,2084,25,960,2076,1312,45,1796],[]),
(0x51994518a4310303863180c310d8660c0319b0,[0x81103b1ee68c40,0x1cc12a203791a0,0x3146f244125a540,0x299435c08f04520,0x11d12041cf63420,0x6be478802581840,0x11c1263dd00b500,0x314901c40a5c920,0x238c85b1521a400,0x30ce29d301b480,0x3a1cd0482361040,0x34811c10639580,0x700622050a3a580,0x41e4d7004361020,0x598901bd322a800],[71,3,22,14,6,960,820,956,1836,1684,2096,1312,1340,2084,1948,17,532,312,1084,1796,65,2212,2092],[]),
(0x55075486a50d0302a1a1828c4c118e030c61b0,[0x138cc5a93209c00,0x340ef4b5722c400,0x34430bd8551900,0x4503a4ae5b0c0,0x7002311d0b62540,0x29830144074c960,0x19111049ec6ba00,0x7c1b20450621460,0x5024d7208218580,0x638074292309040,0x5a4ae348100c440,0x83e4b68228310a0,0x702495304839020,0x804b638aa4a0e0,0x50241620e473440],[71,3,22,14,2204,6,2188,276,820,568,1836,1712,1468,1572,1960,1216,1088,1684,9,1804,772],[]),
(0x1c00f03303061b0003c043b6021c0ec01c73b80,[0x1b9a85bc520c000,0x31cb22422053980,0x292204b9483c8c0,0x530f2334a04c220,0x2de48202d10dc0,0x10c120c10d73d60,0x9100b5cf5a460,0x10c320220e7ada0],[71,3,26,18,2208,10,6,2228,2220,2072,1040,1944,1424,1712,1816,53,1808,1704,61,1956,1456,2200,1960,1472,2096,1700,2088],[])]

set_option maxRecDepth 9999 in
private def dg4_18_4 : Ds := [
(0x1c00f02b030c1b00078007bc003c0e1e1cf3800,[0x139a75bc9008c00,0x10dcd8103203d60,0x2de51844d241c0,0x49e202bcc454900,0x330a08c0eb44940,0x5260763ccd04900,0x35c9811e312c20,0x29d693118093a20,0x4298033cb24c0e0],[71,3,10,6,2228,2220,2192,2096,548,1960,1432,1824,1712,1428,2072,61,532,1700,65,57,540,2088,1456,1956,1704,1812,2080],[]),
(0x1c10902b030c1b00078007bc003c0e161cf3800,[0x40e1435ca1b1e0,0x12c900b5d21c400,0x1bd6d240520b800,0x331ca2c0eb44800,0x4a22f30245530e0,0xade66b84381000,0x2988c9022e3ad20,0x419ec3c13203940,0x3152e52cf103100,0xc462416d0bdc0,0x619a59022b54120,0x23e23901a70a440,0x13d60192120b5c0,0x896d73c101c880,0x4a88c3b4af88240,0x782502204919dc0,0x4c80c7c504534e0],[71,3,2180,6,956,952,1712,1816,1600,2088,548,1428,1948,832,1340,1456,1960,540,2072,61,1812,1956,65,696,1936,57,2100,1704,2096,532,684,1700,1212,428,1432,2052],[]),
(0x1c00f14c0306198003c0039e06600e0e1c73b80,[0x214d23c22e40120,0x3d681882e829a0,0x1adf0508120b5c0,0x72e0a0482519040,0x424b223e20340e0,0x89cd02df019140,0x3988c2a92e90220],[71,3,34,26,2216,18,10,6,2228,2220,2080,1304,1808,1696,1944,1424,1328,2064,65,1952,13],[]),
(0x1c00f03c0198186028c1438874600e301c73b80,[0x22061844e6bd40,0x135c01a20f0c940,0x214ee8824c59920,0x14104181ea73420,0x3c4053496a23580,0x2ade68241223980,0x494ee33d7223000,0x6824f5220711860,0x608135cc1bd40,0x1854f135d202200,0x60d73d4519040,0x1b9a853c520c000,0x344093c98d2a960],[71,3,26,2208,2216,18,10,6,2228,1688,1808,1304,1936,2096,1060,57,1836,65,61,1724,1080,2092,2100,2064,2088,1052],[]),
(0x1c0610318183180c2b014989358026c04c361b0,[0x13d40821ae2c820,0x3b1c3824cf5c800,0x536458804408d00,0x3a4d10496c1bc80,0x2440c1c92d5a8e0,0x3988f1b99202d20,0x31c37acd038520,0x104a76ba0a7a000,0x3ade37313234000,0x26047acee30580,0x190d20456c3b520,0x521ae0482329040,0x2480b1c4c863520,0x4b0113c9661bc80,0x61e49582261c080],[71,3,2180,6,14,2204,960,1036,2100,552,1676,1208,1824,1324,1956,1344,65,780,1952,61,1832,1292,1596,1712,57,1948,1820,2076,1472,320],[]),
(0xc10f01f0146126048c243a6021d0e001c73b80,[0x31d52622202bc80,0x531a57c4123c0c0,0x1c101734127ac40,0x22512045c7598a0,0x39a41890f0c160,0x10c320220e7ada0,0x139af5b11008c00,0x624922c0ce50220],[71,3,26,18,2220,10,6,2240,2228,1944,1424,1688,1808,2096,1048,1040,2088,1828,1968,1704,1444,13,680],[]),
(0x4bc152c0998100753024c0076600e0e6183b80,[0x822c83d4413460,0x40ef3342812c60,0x18a0c6a9f20c400,0x34ef3404b0a060,0x10cf03440c0c940,0x891100da779a00,0x21532041cf5b500,0x46712d8d540c0,0x4824d72ca741880,0x2213002de66b8a0,0x782446c123408a0,0x8354f8802419440],[71,3,26,18,6,10,436,2092,2088,1668,1596,1460,1448,1952,37,1344,1200,29,45,1088,57,696,2224,1956],[]),
(0x441f27803b014c04180079300c01e1e3cf7800,[0x8065209ca835e0,0x4822e43d872b4c0,0xbd506b86910080,0x191cb141520bc00,0x1bd501101273420,0x424ca2b592044e0,0x10067205af5c140,0x20a011b5cb049e0,0x502495b58438d00,0x4a1d161caa30240],[71,3,30,22,2220,14,10,6,2240,1972,2228,2236,1328,1600,1580,17],[]),
(0x1301f4f00e1c000f3c03c000f03ce0e03cf7800,[0x10465201886a600,0x5396c880c82a4e0,0x2081208d896be00,0x10d30435e404820,0x4bc044482b12860,0x52dd2044e92a0c0,0x86a2050d7c120],[71,3,50,42,6,10,14,34,26,22,1720,1824,1984,2236,17,37,2068,1840],[]),
(0xac319c30801d1e04038f018761c30307df0000,[0x112c4146f13420,0x70cb02441213020,0x1892e432120c400,0x820114986d11c20,0x186497022511200,0x398116ca0f42d20,0x100640bdc9620a0,0x821310482d19c40,0x5a9ee6c80729880,0x88111ca0441520,0x239e158d4504980],[71,3,42,34,2224,26,18,10,6,1212,644,1156,1728,1596,1952,2200,21,936,2104,45,400,1832],[]),
(0x3c71b00e1f01e380e00e000701c7070e073b80,[0x4a06a140313b800,0x1892c43cf10b800,0x4a0f20446e0c040,0x201b06156f504c0,0x298920360f53160,0x1c412725e712020,0x29190699525bc00,0x424e08b8500c860],[71,3,50,42,6,10,432,34,30,1436,22,18,1668,61,1936,2236,65,2240,2104],[]),
(0xac319c30061d7e04038f000701c30307df0000,[0x46c129c92a080,0x699705010f39120,0x188b0244120b1c0,0x89b100d2541200,0x11812a1cb1a840,0x3a5f05a00a349a0,0x444028482749860,0x820114986d11c20,0x186487022511200,0x5be4c68087518a0,0x1841114a0441520],[71,3,42,34,2224,26,18,10,6,1440,416,1156,1728,13,1192,45,1576,644,21,2104],[]),
(0x407f4c70e01c1c031c31c00701c7e7efc00000,[0x200ac3382b12860,0x7004a184cd2b080,0x3a221481aa83d80,0x4258f6ae11048e0,0x315d20106b12820,0x52c0e7c8a9220c0,0x41d248814d7c160,0x6c011648e140d20,0x52e477822649500],[71,3,50,42,6,10,18,22,34,30,1720,1984,37,61,828,45,1832,53],[]),
(0xff07e00fc03f003f83f87f03c1e1e0000000,[0x1008b1860571de0,0x6022e6a20a5a5e0,0x7c0117496369180,0x62e256812f44140,0x31d042806a12420,0x1101208cb03b8c0,0x6c4125b14f4b900],[71,3,6,10,14,62,58,50,46,38,34,26,22,17],[]),
(0x1801f18e0ce00c706381c038003c1e1e3cf7800,[0x4652098d7b960,0x1103200d8e7c160,0x189cf6b21209000,0x8088189cc82da0,0x20d8d141720bc00,0x398122c50b4b140,0x741a4048291a040],[71,3,2220,46,54,2228,6,10,14,38,34,26,22,2080,17,1944],[]),
(0xa0f190f0181cf987c0003860180cece0003b80,[0xc0481822d53960,0x10ad605ea3acc0,0x5a4902c41253100,0x189b104a0671c20,0x196e51c4509060,0x5aa22802490a060,0x4a14f5c9902c480,0x3980c6c9e328480,0x23e4d600c92a0e0],[71,3,42,34,2224,26,18,10,6,424,1424,1560,1728,680,21,29,2232,1212,13,1412],[]),
(0x1f12a30a461260043a43a6021d0e001c73b80,[0x102241a1cf0c160,0x189cf4440b84820,0x1051103dc65c060,0x398802c13262140,0x122201bdd05c820,0x4b1666a8b224400,0x398b04bd8d54800,0x214d23b9a848180,0x3a91203605790c0],[71,3,26,18,2212,10,6,696,1944,1856,2236,2072,1708,2224,1972,2088,2216,1424,2228,57,1444,1808,1468],[]),
(0x28e128e0a1c1380007a07b8003c1e1e3cf7800,[0x8a0b8808f72060,0x10c120c56e241e0,0x7822b834690a840,0x8970039e621460,0x139f282e2120060,0x520f033d8d4c800,0x7c4038482812880,0x29d4b4b9ac34800],[71,3,38,34,2208,26,22,14,10,6,2232,1812,1724,1344,57,1840,2224,17],[]),
(0x37e128e0a1c1380007a07b8003c1e1e3cf7800,[0x788310416922060,0x10dcf2440b84820,0x1822c5c02413dc0,0x3992b539ac048a0,0x12dcf0822519880,0x4a8d03bd8d04900,0x111d20bc6082e20,0x3169734a1308e0],[71,3,38,34,6,10,14,26,22,1344,2080,1428,952,1952,1812,2104,1964,45,1724,1836,1840,1460,2240],[])]

set_option maxRecDepth 9999 in
private def dg4_18_5 : Ds := [
(0x48e128e0a1c1380007a07b8003c1e1e3cf7800,[0x88682022e82de0,0x525ac440d12bc00,0x208327ba2b18200,0x4a8f03440d44980,0x10570045cf1b480,0x5cf12e0619480,0x822e7c06912080,0x7c4038482812880,0xbdd20456224060],[71,3,38,34,26,22,14,10,6,2228,2224,1724,1952,45,1856,2180,61,41,1600,1468],[0x128c1ee6b16a4a0e62906208003a18701]),
(0x4c712870a0e11c0103b039c07000e0e1c73b80,[0x3822c7c1a148900,0x10a733dab4a900,0x424b03440d648e0,0x81cf52e0511060,0x1d264298f2c080,0x106401c17153dc0,0x7c24a880690a040,0x314092498a3b900,0x729700482611060,0x2990e3c80d62480,0x72a505802419840],[71,3,34,30,22,18,10,6,1216,1948,1960,1460,2076,45,2104,25,1468,1964,1600,2088,1340,65,1724],[0x128c1ee6b16a314831050748003c18383]),
(0xac139808f00c1818c01380709c0e4e1d83b80,[0x102260b60e1a1e0,0x1b9f209a30101a0,0x620802b5525c4e0,0x141a41822e099e0,0x515cc49112040e0,0x291895c0ef54800,0x102260b60f1b1c0],[71,3,18,2192,10,6,2232,2228,1216,1712,1468,1832,2064,2224,1936,2208,2088,1968,1696],[]),
(0xcc1383081e0d800f01038076600e0e1c73b80,[0x1b9e08a8500c9a0,0x214c93c40e64900,0x62e204b50f2c880,0x10551039e66c060,0xb9e4182306a840,0x1b6120b9e012a20,0x4c8115c18641de0],[71,3,34,2208,26,18,10,6,2240,2072,1460,1212,1808,1968,1680,2232,1816,2192,1720,2080],[]),
(0x13c1233081e078033030c00701c0e0e1c73b80,[0x1b220835ee14820,0x89910360f72060,0x2152643952034e0,0x52d004c08f3c8c0,0x29169534f104900,0x32dc93a810248a0,0x10d8a0442d7ba00],[71,3,42,2216,6,10,34,26,18,1472,1696,2072,1212,1808,1960,2232,2192,1844,49,1680,2088,1952],[]),
(0xab1266083c0f0066000780703c0e1e1cf3800,[0x102240c1af1b1c0,0x1bdd209230101a0,0x41a0563972044e0,0x88106c48e79860,0x1c1b20448f70440,0x139e81822483420,0x521a7330122c520,0x58245611503bd20,0x3a5ca2ae40410c0],[71,3,10,6,2224,1600,1596,1684,2092,1960,1824,2200,2076,1088,564,1700,1820,2208,1212,1956,1468,2232,1704,2096,1816],[]),
(0x1fe1266083c0f0066000780f03c1e1e3cf7800,[0x8c111360e79480,0x236021b9f20c400,0x4a8a033cf25b580,0x41d60639322c0c0,0xc1ab880647b840,0x62d484c0b203ce0,0x5150d3824b4b0c0,0x1de84c14258d80],[71,3,46,38,6,10,14,30,22,1600,2092,1700,1340,1820,1964,2104,1844,2076,1684,61,1956,2232],[]),
(0x254b25464a4d2536000a9aac4015880b1061a0,[0x7ac8961dd104a00,0x4c04f2b8f15c800,0x221ea735861c800,0x12928398b20b400,0x29d0952da114800,0x5822183cae3b120,0x3424114c941d40,0x814b6a0e329840,0x5a587715f104a00,0x2394f440d21b000,0x83cae3b1325c400,0x94c74255213400,0x3006d6102f43940,0x429cd6049219800,0x49e4f2822d80560,0x7822682c87625c0,0x335812087202900,0x1910f01a0d629c0,0x238111ca0879980,0x68109518a309040,0x7c0cb1c412611c0,0x52065302440b1a0,0x496501022d584e0],[71,3,2192,2184,448,280,2068,828,672,1948,1080,936,1828,1328,1204,1580,172],[]),
(0x92999198c0c04c3586201b3030d0660c0c61b0,[0x3cc329d4160920,0x8184e0a9b22c400,0x23dc7521321b000,0x834cb2c41213820,0x135f03c4125a020,0x30440a505798e0,0x1022f6c10509960,0x682288156613820,0x8808844e5599a0,0x104126c4e559900,0x48250628c42bdc0,0x88f2045ed59500,0x8022a685c232ca0,0x2984e0a9b104a00,0x344128144e6a820],[71,3,22,14,2208,6,2216,1924,816,1216,948,1072,1556,772,1340,1420,1720,2092,1804,17],[]),
(0xaa01066608ccc3c41e0618c33319860c0001b0,[0x80c057c56762080,0x315240456118980,0x3a1e2045a474020,0x8808545a5718e0,0x708126c52851c20,0x439b2045e1808e0,0x105a50452772140,0x190085c5e5818e0,0x298026452351020,0x62cd02bc921a400,0x298692299104960,0x41c04745e118a00,0x515cb119a104520,0x10532045a6515c0,0x4022d83c2438dc0,0x1062d901c5418e0,0x89c66940752120,0x82187238727c400,0x248081c5e5818e0,0x3822d0c04470d00],[71,3,30,22,2216,14,6,2240,2232,2224,33,9],[0x128c1ee6b16a4a0e62906208003e15401]),
(0x1b0f8f00419cd871cc13c07801cc0c00003b80,[0x1a023a1a509060,0x71c113414d28480,0x338b22355038220,0x184cc3ae026c800,0x710f233e0a880a0,0x1892d4416164800,0x1550205c9320e0,0x34152234a03ba20,0x53c8b2c80e4c500,0x5b06f102414b500,0x3022d285ca810e0],[71,3,34,26,6,10,18,408,672,900,1168,936,704,2064,29,1304,1600,1968,1324,2236],[]),
(0x120cf8f00419cd871cc13c07801cc0c00003b80,[0x106e094c8824e0,0x7a8ab2022e49900,0x7a4ab2315244400,0x184cc3ae026c800,0x1a023a1a509060,0x22a4f2822749900,0x10d920056d44120,0x39a0a901c32b480,0x10c086c16609d80,0x239502c80f344e0],[71,3,34,26,6,10,18,672,416,704,936,1156,1168,13,2224,1600,37,2064,21,1304,1324,49,2232,45,1852],[]),
(0x3c0f438e781d8380e00e01f87e000000073b80,[0x4a0c12b8913bc00,0x4a0c72b8917c800,0x3152c440f123c00,0x18809504ec72d00,0x49de6402212b880,0x1880d749485a420,0x219104c4077c8a0,0x5a9ae9007013020,0x219ec882472a600,0x4a1c33c81113c20],[71,3,50,42,6,10,18,22,816,34,30,412,796,1680,37,1832,1156,13,65,2232,25,1172,2240,1852],[]),
(0x438f438e781d8380e00e01f87e000000073b80,[0x467111cc43520,0x6c412830cb2a880,0x1daf620c228480,0x185695480c135c0,0x7081208ceb4a900,0x189cd082495a140,0x4480f49cc3238a0,0x312088824c7b4a0],[71,3,50,42,6,10,18,22,816,34,30,432,796,1680,53,45,2216,25,2236,1976,1984],[]),
(0x7f90e602c313c001e0780cc00c06060c319b0,[0x13d920ae0d881c0,0x315434b8f222c00,0x822982c4f639a0,0x38da54113204140,0x524e542c8d34800,0x1d682b4c153d20,0x21d305480641460,0x20d464b9122b000],[71,3,38,30,6,22,14,1088,1444,2076,1332,1812,1692,828,1548,1940,2104,1836,2060,1712,1572,1428,2232,49,1700],[]),
(0x143f1b00602b180710c2c00787800e061c33980,[0x13c608a9b20b160,0x13166534710bc00,0x4a1f03acb2035c0,0x2194828dcc84800,0x11654292370600,0x741004a8cb248a0,0x29dc44b10f048c0,0x32189234a3048e0,0x82251bc4b63540,0x131648814f1b420,0x402456c0eb48cc0],[71,3,6,524,448,1976,2092,1552,1444,1204,1344,1696,1956,408,1036,1300,1692,820,1440,944,1948,416,1556,700,400,1700,680,1712,1836,1464,1076,1576,1472,1852,1676,1940,2224,1688],[]),
(0x3c0f3c0eb8e01c70fc0e01c070000000073b80,[0x5016261da609060,0x2990e3c40984880,0x4a0c12bc913c000,0x5a985901c3234c0,0x1064f1812d430e0,0x4a1e33c81114020,0x3162a8024871c80],[71,3,46,42,34,30,22,18,1552,1168,10,6,1156,37,796,412,25,2236,61,57,2232,1972,65,1984,1856],[0x128c1ee6b16a4a0e629062080040103f1]),
(0xa7d18050c12050853051054c18026b0360a0,[0x3212d232111b800,0x4194c235f11ac00,0x33a0c221311ac00,0x4118a33db11b800,0x1a9907b5310a000,0x1e0e5148d10560,0x1c412441ed21940,0x244121ba0f32120,0x3320e6a57128c00,0x2212a70c51019e0,0x44412329c323560,0x4441233da463860,0x50221441eb23460,0x42ded219511b800,0x23a0f5a55111800,0x3220c235311ac00,0x1c18a4b5f109800,0x419ed231511b800,0x411af329911ac00,0x1c41244184329a0,0x744122316f424c0,0x15e63a50170980,0x599458824869200,0x225028824678dc0,0x4b08133cb11b800,0x22df07293112000,0x38065404ca6bd80,0x719e522d3112000,0x510628cf69c60],[71,3,2212,2236,2232,2228,2240,2224,2220,2216,33,25,17,13,65,53,37,49,1976,2100,21,61,57,45,1344],[0x128c1ee6b16a4a0e62906208004200159,0x128c1ee6b16a4a0e62906208004403149,0x128a54d72d8f820e628c8110004404951,0x128a5ab7a9cc820e41186508004408519,0x128b52e53d70610483986508004410259])]

set_option maxRecDepth 9999 in
private def dg4_18_6 : Ds := [
(0x2d81d18050c12050853051054c18026b0360a0,[0x4c182195f109800,0x4c1e55440410c20,0x35e5405ca60ce0,0x719eb4949113000,0x78dca605113a400,0x495f07049113000,0x730482bd713a400,0x785ca609113a400,0x4c41213085705e0,0x4c1e5205d110c00,0x63ca80b9b13a400,0x4c412215f0119c0,0x4ba0f5c40621440,0x4b20f28c5109800,0x7b828131513a400,0x4c41274184308a0,0x4be0c204d118800,0x4b20f6c40619420,0x4be0c10cb109000,0x495f03c40e13020,0x4c41270c46231e0,0x4ba0f3309119400,0x810aa48c5109800,0x499f04440e23060,0x495f0608710b800,0x4c41210caf09200,0x4c412099f019580,0x4c412098432b200,0x619ed494710b800,0x48caf8305109800,0x4101329846ac60,0x4b20f3049119400,0x4ba0f2b05109800],[71,3,2180,61,57,49,552,37,25,1588,13,1568,5,65,21,17,9],[0x11941ee69cc31218b2914908004401223,0x11941ee69cc3131055a42450004401249,0x11941e7339a31218b2a88148004404225,0x11941e7339a3131055852a20004404251,0x128c1ee6b16a4a0e62906208004605261,0x11940ee1bccd121844ad4508004408207,0x11940ee1bccd131092142b50004408219,0x128c18f5b94d4a0e410cc12800460920b,0x128c18e53d6d4a0e4118650800460c215,0x119102541cc31358b741497800440d201,0x1191d246c10c1186b538af0800441020b,0x1191d30411ac1186b515c178004410215,0x128982f5890d4a8e470e0c28004610227,0x128982f5890d49d4e230a380004610259,0x1191c896c188118650b96f50004410261])]

set_option maxRecDepth 9999 in
private def dg4_19_0 : Ds := [
(0x21e0300fff00001fc07f03f83f87f1fcfefe0000000,[0x390a0940460cc60,0x20ca83860614800,0x6b2207b9734c940,0x20e0c2c80711820],[75,3,71,58,54,50,2352,42,38,34,26,22,18,14,10,6],[]),
(0x3fc0201ff01fe03fc0ff07f87f8ff3fdfe000000000,[0x644134b9eb829a0,0x6a9905a620785c0,0x414e3310530c800,0x2d2f629a1811c0],[75,3,71,6,10,14,18,22,26,30,62,58,54,50,46,42,38],[]),
(0x31c03f00101e0003c70f387b878f03c1e01e3cf7800,[0x588898441350c20,0x2990e3c9f36c580,0x6024f2c101709a0,0x721a77c80c34ca0,0x2044b8440354d20],[75,3,71,54,50,2308,6,10,14,42,38,30,26,22,2196,2352,2052],[]),
(0xfe1f81638ec71ce3871c00380701c7070e000000,[0x50186585e921ca0,0x1cc82244c1a820,0x5b1e584c1232880,0x41dc36cc1212420,0x2c4133107013c20,0x5aa48602704bce0],[75,3,71,62,54,6,10,18,22,46,42,34,30],[]),
(0x2031e9871c070401cfc07e00038070fc7e70e000000,[0x58358906810e0,0x3c0910204b1b020,0x188b03440e6cc20,0x4ae20530f344a00,0x3a1238022b12820,0x1890d3ba130c400,0x310122cde358980,0x81d099816360940],[75,3,71,46,38,6,10,18,22,30,1600,1084,400,2340,2232,2092],[]),
(0x18382ae01e000007cf0047000f81f07c3e3e7df0000,[0x2c9d06c4241cc40,0x1022d8388329820,0x51cc042e134bd80,0xc8046c0491a8a0,0x292130b62290060,0x188900966e93620,0x240ac18a400be20],[75,3,71,42,38,2340,30,26,2200,18,14,10,6,2052,704,1088,2352,45,1596],[]),
(0x161827c01f0001e001e000f80f81f07c3e3e7df0000,[0x249f0744450cc60,0x184ac20812745e0,0x4a1675441234e00,0x3992d43d5364400,0x1862e201f0120a0,0x824f2086a740a0],[75,3,71,50,2200,26,42,2344,34,18,14,10,6,2336,2208,65],[]),
(0x13c026e01ce0043808e000f80f81f07c3e3e7df0000,[0x2c9f0744241cc40,0x8c1113e0e224a0,0x190331160e88240,0x1c804145d029820,0x399504a1b362c00],[75,3,71,42,38,30,26,2328,2200,18,14,10,6,2236,2360,1728,65,1600],[]),
(0x200ff0c0fc380181c6073e3be38380e07070e000000,[0x8d48101643c120,0x2b011311a1741e0,0x18924440eb0a800,0x214c18026c1b440,0x291816ba1133c00,0x10d303854804d60,0x731e56c413248c0],[75,3,71,58,2204,30,34,50,42,22,18,10,6,37,25,1208,13],[]),
(0x121c2c701f000003c4703f83c000f03c1e1e3cf7800,[0x23a209302314da0,0x189a8241d20c400,0x82d26545132c8e0,0x189a5241920c400,0x29d6884c064c540,0x19181148116cdc0,0x2360e189920c400,0x20c530b24e881a0,0x3d064b14e2b4e0],[75,3,71,38,34,2336,26,22,2196,14,10,6,576,2052,1972,2348,2220],[]),
(0x130c2ce01f000003c0f03f81e000f03c1e1e3cf7800,[0x1b2408b853091a0,0x10dd10c1a990080,0x41d255457284cc0,0xc804145c71c1a0,0x41cb0349734c540],[75,3,71,38,2340,6,10,14,30,2204,22,576,2052,1972,2196,2332],[]),
(0x12e02cb01f000003c2703f823800f03c1e1e3cf7800,[0x691cc1c41314820,0x14811741a122c60,0x398af84d325c540,0x19181148116cdc0,0x29c5641e248d00,0x144120c1a619480,0x598e92c1f354800,0x31ca984c1144960],[75,3,71,34,26,22,2196,2324,14,10,6,576,2052,1972,2080,65,2360,956,2224],[]),
(0x2401f40718380d80080741c3e003f0fc7e7efc00000,[0x43a20935533a560,0x82307b5871a040,0x7b066148332c480,0x3142410c137c180,0x78225610471a020,0x299f06383324800,0x3144e0c1ec20c00,0x4a9c75c41244da0,0x53a20935134ace0,0x4a17173140940e0],[75,3,71,42,34,30,22,18,2320,10,6,2180,1212,1948,2088,2224,2352,1600,1472],[]),
(0x260635301800ed8000780f03039f87e00e0e1c73b80,[0x1b6408b9420cd60,0x148030c5cf59940,0x3a62c320b3249e0,0x290e03353384580,0x411c503e0248580],[75,3,71,42,34,2336,26,2200,18,10,6,444,1924,2088,2192,2328],[]),
(0x2530351818070cc0040740399c33831d8e70e073b80,[0x336408b88a4cca0,0x7896c185133c400,0x184125cdf062040,0x40281396a624e0,0x188307cd923c500,0x696067100851d20,0x215534ba2d30240,0x329ed2a41274480,0x381907b42541960,0x514934ba2d900c0],[75,3,71,38,30,2180,6,10,2308,22,18,828,1936,2084,1948,2360,448,2228,2052,1344],[]),
(0x70c29e01f80003c03f01e000780f03c1e1e3cf7800,[0x1046b239f1049a0,0x13640191d30c5e0,0x3aa20424b284cc0,0x1c40e149a724020,0x1b6408bc4474c20,0x1024d08c89741e0,0x399335156064100],[75,3,71,46,2196,22,38,2340,30,14,10,6,2332,1592,65,2204],[])]

set_option maxRecDepth 9999 in
private def dg4_19_1 : Ds := [
(0x5e029b01e30009c0e7043800780f03c1e1e3cf7800,[0x10468239f1049a0,0x10dae248117cc20,0x1360e0be2022c60,0x298eb6411204d40,0x144040c9a574060,0x23a0f189b20c400,0x3ad102994964c00],[75,3,71,34,26,22,2196,2324,14,10,6,2228,1208],[]),
(0x200fe638f1f80c71ce3871c00380701c7070e000000,[0x18924440ee0b400,0x50186585e921ca0,0x62cd22be6450220,0xa607121a304dc0,0x41e4c4826e53560,0x21973541802be20,0x14c040c0ad1b8c0],[75,3,71,54,46,42,34,30,1192,22,18,10,6,13,2240,2100],[]),
(0x3e02c701b70011c180f23803800f03c1e1e3cf7800,[0x68868204127c580,0x20d81148116cde0,0x3153041dd35a800,0x1124c1c5f36c020,0xc40d1499021860,0x4026f5b98651d20,0x81572045c1388c0],[75,3,71,38,34,26,22,2324,2196,14,10,6,2356,1696,2228,65,1856],[]),
(0x7fe03ff03fe07fc1ff0ff8ff9ff7fc00000000000,[0x741935364b881e0,0x5358f58242805c0,0x418033cc24124a0],[75,3,71,6,10,14,18,22,26,30,34,62,58,54,50,46,42],[]),
(0x3e002ff810f8000fc03f01f81f83f0fc7e7efc00000,[0x216013481114c60,0x188cc292120c400,0x41d604a9f264dc0,0x208c78825019420],[75,3,71,6,10,14,18,22,58,54,50,42,38,34,30,2332],[]),
(0x87833c0183c0807de0000f80f81f07c3e3e7df0000,[0x24220938251cc40,0x8c8684405149c0,0x3a58f3356804d40,0x2920e1c41314820,0x41ccc4bc136c540,0x8116550c520b000],[75,3,71,6,10,14,18,50,46,42,2344,34,30,26,2200,2180,1856],[]),
(0x183838e0131c0007df0000f80f81f07c3e3e7df0000,[0x1c2202903374840,0x88111c9d0224a0,0x62e2f6a8d33c900,0x1860624405149c0,0x634cb448f14cd40,0x4180b7cda74b940],[75,3,71,50,2352,6,10,14,18,42,38,30,26,2200,2224],[]),
(0x13c03780107c0c38001f00f80f81f07c3e3e7df0000,[0x190530c2202be40,0x8e092c404149e0,0x3a12e5497134da0,0x8e3090087118a0],[75,3,71,54,2356,6,10,14,18,46,2200,26,30,38,2212],[]),
(0xf8039c0143c0407c01f0f000f81f07c3e3e7df0000,[0x236408c0451cc20,0x10c8a286126c400,0x3a5c0321f164d40,0x79d2c4197354800,0x1c80414607098a0,0x628097cdd03ad00],[75,3,71,6,10,14,18,46,42,34,30,26,2328,2200,2368,1560,2364],[]),
(0x3100f84193060c300630087b6010c40de01e3cf7800,[0x2aa2092d13698e0,0x4b824148131c580,0x3a0d02cc115c940,0x4b0811c413149c0,0x29063bdb028d60,0x6040e7c46649440,0x3b56e2c80654500,0x42a2092ca63cda0,0x580ec43daa340a0,0x20c1214d2f74180,0x28c72c1a35bd00,0x7812172d8581c40],[75,3,71,30,22,2180,6,14,2316,1088,2076,1556,828,1820,1940,2340,2212,2104,1968,1720,1216],[]),
(0x3130387013018c0c060c0e1b1810310c7878f0319b0,[0x22e408a9a334ca0,0x214c08a9b21cd60,0xb8e8132134c400,0x244061c9612b1a0,0x63e489804349020,0x6998b1949154800,0x1822a6bcc75b080,0x6aa2092c73290c0,0x64c117c8e410c20,0x1383064cf244520,0x6048e189af90220,0x500851c1a95bcc0,0x3ca15b20339100],[75,3,71,22,14,2180,6,2220,1548,832,2068,572,1812,1932,2308,2344,2104,1824,1968,1720,320],[]),
(0x2803ea1e1a86088318c0081a99acc4cd98060cc6000,[0xdea29101389a0,0x53068248113cda0,0x496205983374840,0x41ccc2a9f36c800,0x20c4a0b1d104e00,0x708b03440b0cd20,0x3a0136c9ea330a0,0x80d24044ee08980],[75,3,71,30,22,6,14,824,564,1088,2220,316,2344,1336,1924,1460,2076,1812,1676,2224,2340],[]),
(0x73300007e007f00fe3c71e3983b070e07070e000000,[0x9046d100ca2a480,0x910c92806e13420,0x525123cc101bc40,0x59258c87320a0,0x63c138c1a772160,0x348a22026e0b460,0x3a12b54e23809e0],[67,3,63,54,46,6,10,18,22,38,30,1068,1564,33,69,1352,816],[]),
(0x30e0248e128e0a1c1380007a07b8003c1e1e3cf7800,[0x1041174a0b21460,0x20e0b1481174c20,0x4022c7c1a248540,0x10c905c4130c9e0,0x4a90664db12c0e0,0x6992b5026c3a0a0],[75,3,71,38,34,26,22,14,10,6,2356,2352,1708],[]),
(0x304e24c0f280ea01d0381e03e00380e00e7efc00000,[0x315ac240510bc00,0x10c32a9b00bc40,0x634a3348930c440,0xb4122316519840,0x1ad930a9ae10240,0x188ab348130b1a0,0x539f204ce95c100,0x10ced5317203820,0x42a203ae134c9e0,0x2c1b33258f20220,0x1883204d6671540],[75,3,71,30,22,18,10,6,2104,400,2096,1724,1828,1840,1344,2204,1444,13,1960,1964,2228,2088],[]),
(0x2a802aa01026608cc43c41e0618c33319860c0001b0,[0x298eb8824118880,0x12a40338b10cd20,0x8218d19c11791c0,0x499ac0941250960,0x221677c4121ce00,0x3824e7c02369100,0x3022b5246128980,0x595930494430d20,0x3a03013dd204da0,0x382027850470da0,0x21a05648135c460,0x1910c3ae13049e0,0x8022b3bc8e1a180,0x3162b9806120980],[75,3,71,30,22,2340,14,6,2364,2232,2356,1852,1448],[])]

set_option maxRecDepth 9999 in
private def dg4_19_2 : Ds := [
(0x207e23c0f3c0eb8e01c70fc0e01c070000000073b80,[0x189875bd520b400,0x21831014eb4b100,0x3150e4c40724e00,0x530331386d58240,0xc8136b1eb1a840,0x29a0b8826772480,0x425e33cc100c440],[75,3,71,46,42,34,30,22,18,1552,10,6,1156,412,57,2236,61,2360,1856,1984],[]),
(0x2b200a7d18050c12050853051054c18026b0360a0,[0x444131ad84329a0,0x1c41333e084b080,0x148132a9d0584e0,0x2c8133a5ae60820,0x82c242a93213400,0x344134256c70c80,0x1c41323146425e0,0x63ca33a5b20b800,0x6c0e32a9920ac00,0x6a2073317128c00,0x7441333d6943080,0x791821a9310a000,0x5b4512aa6091e00,0x9ae810aa58cc0,0x638263a5b22bc00,0x1c81435e61ad40,0x535eb0a243980e0,0x74de69162249d80],[75,3,71,2368,2364,2212,2360,2356,2224,2220,2216,2240,2340,2236,2344,2232,2348,2228,2352,2092],[]),
(0x629200a7d18050c12050853051054c18026b0360a0,[0x14813515eb3c020,0x4be0c204d218800,0x541ed2051218800,0x148133c1eb51420,0x148133c1c12a960,0x20dd0798484c400,0x1c1ed4a99109000,0x5be072395214400,0x4441333dae19180,0x148132a9d0584e0,0x202b7b4433b140,0x33a0c5a5b129000,0x444131ad84329a0,0x14813741eb49480,0x148137056f3a4a0,0x23d6e524f214400,0x438678826479980,0x82d3230a2520260,0x14813290f05a5c0],[75,3,71,2240,2236,2232,2228,2224,2220,2216,2212,17,33,2064,1932,1808,1816,1852,952],[]),
(0xa4c22d81d18050c12050853051054c18026b0360a0,[0x540e3135f20ac00,0x53e074c80410c20,0x50cf07b4520a000,0x5b4463c1d22a800,0x495f07049113000,0x182b640e32a5a0,0x6ac263c1922a800,0x848135456320440,0x541ed2051218800,0x7c8135450120860,0x810aa48c5109800,0xc813545a21be00,0x52df04349219c00,0x844134c8a410c20,0x844134c8c220460,0x31696ba07320a0,0x4982e8304328220,0x7c4134c98418820,0x548138204d20d60,0x4c4132304678dc0,0x33ca37052062e20,0x535f04049219c00,0x5024e1220f59c80,0x54813135eb3c020],[75,3,71,2180,2184,2236,952,820,1564],[])]

set_option maxRecDepth 9999 in
private def Lg4_18 : List ℕ := [0x1ff01fe03fc0ff07f87f8ff3fdfe000000000,0x1800100fefe0007f03f83f87f1fcfefe0000000,0x1c0013f0001fc07f03f83f87f1fcfefe0000000,0x1e0011f0001fc07f03f83f87f1fcfefe0000000,0x10f01f00001fc07f03f83f87f1fcfefe0000000,0x11f01e00001fc07f03f83f87f1fcfefe0000000,0x13f01c00001fc07f03f83f87f1fcfefe0000000,0x100ff8000fe0007f03f83f87f1fcfefe0000000,0x1e001007e00fcfc07e001f83f0fc7e7efc00000,0x1f0010f801f0003f01f81f83f0fc7e7efc00000,0x1f801003e007c01f1f01f03e007c3e3e7df0000,0x40ffc00001fdf8003f83f87f1fcfefe0000000,0x100ffc00001fdf8003f83f87f1fcfefe0000000,0x13c01c0003f8101f0f000f81f07c3e3e7df0000,0x607fe00000fcfc07e001f83f0fc7e7efc00000,0x1007fe00000fcfc07e001f83f0fc7e7efc00000,0x141c1b0001f81f0000f80f81f07c3e3e7df0000,0x7f81f0001f0003f01f81f83f0fc7e7efc00000,0x141c18e006381f0000f80f81f07c3e3e7df0000,0x118e18700c1c0c0f6079c038003c1e1e3cf7800,0x10f81f0001f0003f01f81f83f0fc7e7efc00000,0x66019e00838001f67000f81f07c3e3e7df0000,0x51c1a1c09c0001f40fb8001f07c3e3e7df0000,0x4cc183c0780198000f80f81f07c3e3e7df0000,0x7f818780f00003f01f81f83f0fc7e7efc00000,0xbc01dc00078101f0f000f81f07c3e3e7df0000,0xbe01ce0003c180f07807800f03c1e1e3cf7800,0x87818780f00003f01f81f83f0fc7e7efc00000,0x80ffe0003e0007f03f83f87f1fcfefe0000000,0xbc01e000007cfe00f000f81f07c3e3e7df0000,0x100ffe0003e0007f03f83f87f1fcfefe0000000,0x14e01b00083c000f387b878f03c1e01e3cf7800,0x307ff00000fc03f3e03e003f0fc7e7efc00000,0x7c01f0001f801e000f80f81f07c3e3e7df0000,0x1007ff00000fc03f3e03e003f0fc7e7efc00000,0x180e178003e003f01f800780f03c1e1e3cf7800,0x383ff800007c01f1f01f03e007c3e3e7df0000,0x7c01dc0047801e000f80f81f07c3e3e7df0000,0x1003ff800007c01f1f01f03e007c3e3e7df0000,0x180e167003e00c7063800780f03c1e1e3cf7800,0x1300fc380181c6073e03e00380e07070e073b80,0x1007fc380181c6073e3be38380e07070e000000,0x80fff0001e0007f03f83f87f1fcfefe0000000,0xce01f00003c000f387b878f03c1e01e3cf7800,0x100fff0001e0007f03f83f87f1fcfefe0000000,0x140e1b8008e0000f03f83f87f1fcfefe0000000,0xc07ff8000f003c001f81f83f0fc7e7efc00000,0xe601f800003c0f0078187b0f3c1e01e3cf7800,0x1c3ffc00007c01f00f8f01e07803e3e7df0000,0xce01be00003d8f00078078f03c1e01e3cf7800,0x1300f03f018fc63f31c31c1c07000e0e1c00000,0x1007f1f80c71ce3871c00380701c7070e000000,0x3ff03fe07fc1ff0ff8ff9ff7fc00000000000,0x1f0010f8000fc03f01f81f83f0fc7e7efc00000,0xa331b3009801078003b3c18761cc0c01c73b80,0xa067a01eb0010f0180187b0f3c1e01e3cc6000,0x1803f30c0d8001e000fbc001f07c3e3e7df0000,0x1843130c0c60066000fbc001f01c3e3e7df0000,0x1803f1e00cc008e020f80f8e007c3e3e7df0000,0x184311b00c600a6020f80fa6001c3e3e7df0000,0xa781a98080e1b00003a63b3801c0e70e073b80,0x140678780c0c0f000678678cf03c1e60c0c6000,0x503f91c09c010e040fb8001f07c3e3e7df0000,0x1803f11c09c010e040fb8001f07c3e3e7df0000,0x1ac01107087010384038e01f87e00e0e1c73b80,0xc067c01e3c0130067800780f3c1e01e3cc6000,0xc187a1863c013306060198333319860c0c61b0,0x67012f00e60047003810780f1c01e1e3cf7800,0x180673e00bc0100f0780780f003c1e1e3cc6000,0x381fa0e03e01c0f1c003807003c1e1e3cf7800,0xa331b300181d678003b3c180600c0c01c73b80,0x38e138e0b1c100f1c01c038003c1e1e3cf7800,0x9f01e0e0003cf807c003807003c1e1e3cf7800,0x7e017e00fc0000f0078078f03c1e01e3cf7800,0x19981007e00fc3c71e3983b070e07070e000000,0x1007f998000fc3c71e3983b070e07070e000000,0x701f701ee03c7003803800f03c1e01e3cf7800,0x4931453094618001bc243a6001d0ec01c73b80,0x49994518943180019e261a3010d8660c0319b0,0x51994518a4310303863180c310d8660c0319b0,0x55075486a50d0302a1a1828c4c118e030c61b0,0x1c00f03303061b0003c043b6021c0ec01c73b80,0x1c00f02b030c1b00078007bc003c0e1e1cf3800,0x1c10902b030c1b00078007bc003c0e161cf3800,0x1c00f14c0306198003c0039e06600e0e1c73b80,0x1c00f03c0198186028c1438874600e301c73b80,0x1c0610318183180c2b014989358026c04c361b0,0xc10f01f0146126048c243a6021d0e001c73b80,0x4bc152c0998100753024c0076600e0e6183b80,0x441f27803b014c04180079300c01e1e3cf7800,0x1301f4f00e1c000f3c03c000f03ce0e03cf7800,0xac319c30801d1e04038f018761c30307df0000,0x3c71b00e1f01e380e00e000701c7070e073b80,0xac319c30061d7e04038f000701c30307df0000,0x407f4c70e01c1c031c31c00701c7e7efc00000,0xff07e00fc03f003f83f87f03c1e1e0000000,0x1801f18e0ce00c706381c038003c1e1e3cf7800,0xa0f190f0181cf987c0003860180cece0003b80,0x1f12a30a461260043a43a6021d0e001c73b80,0x28e128e0a1c1380007a07b8003c1e1e3cf7800,0x37e128e0a1c1380007a07b8003c1e1e3cf7800,0x48e128e0a1c1380007a07b8003c1e1e3cf7800,0x4c712870a0e11c0103b039c07000e0e1c73b80,0xac139808f00c1818c01380709c0e4e1d83b80,0xcc1383081e0d800f01038076600e0e1c73b80,0x13c1233081e078033030c00701c0e0e1c73b80,0xab1266083c0f0066000780703c0e1e1cf3800,0x1fe1266083c0f0066000780f03c1e1e3cf7800,0x254b25464a4d2536000a9aac4015880b1061a0,0x92999198c0c04c3586201b3030d0660c0c61b0,0xaa01066608ccc3c41e0618c33319860c0001b0,0x1b0f8f00419cd871cc13c07801cc0c00003b80,0x120cf8f00419cd871cc13c07801cc0c00003b80,0x3c0f438e781d8380e00e01f87e000000073b80,0x438f438e781d8380e00e01f87e000000073b80,0x7f90e602c313c001e0780cc00c06060c319b0,0x143f1b00602b180710c2c00787800e061c33980,0x3c0f3c0eb8e01c70fc0e01c070000000073b80,0xa7d18050c12050853051054c18026b0360a0,0x2d81d18050c12050853051054c18026b0360a0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg4_17_0 : ∀ p ∈ mp dg4_17_0 ++ (mp dg4_17_1 ++ (mp dg4_17_2 ++ (mp dg4_17_3 ++ (mp dg4_17_4 ++ (mp dg4_17_5 ++ (mp dg4_17_6 ++ (mp dg4_17_7))))))), StV [(11, 17635291972269)] 17 Lg4_18 p :=
  stV_append (batV_ok (by decide) dg4_17_0 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_17_1 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_17_2 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_17_3 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_17_4 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_17_5 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_17_6 (by decide +kernel))
    (batV_ok (by decide) dg4_17_7 (by decide +kernel))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg4_17 : (mp dg4_17_0 ++ (mp dg4_17_1 ++ (mp dg4_17_2 ++ (mp dg4_17_3 ++ (mp dg4_17_4 ++ (mp dg4_17_5 ++ (mp dg4_17_6 ++ (mp dg4_17_7)))))))) = Z4.map Prod.snd := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg4_19 : List ℕ := [0x21e0300fff00001fc07f03f83f87f1fcfefe0000000,0x3fc0201ff01fe03fc0ff07f87f8ff3fdfe000000000,0x31c03f00101e0003c70f387b878f03c1e01e3cf7800,0xfe1f81638ec71ce3871c00380701c7070e000000,0x2031e9871c070401cfc07e00038070fc7e70e000000,0x18382ae01e000007cf0047000f81f07c3e3e7df0000,0x161827c01f0001e001e000f80f81f07c3e3e7df0000,0x13c026e01ce0043808e000f80f81f07c3e3e7df0000,0x200ff0c0fc380181c6073e3be38380e07070e000000,0x121c2c701f000003c4703f83c000f03c1e1e3cf7800,0x130c2ce01f000003c0f03f81e000f03c1e1e3cf7800,0x12e02cb01f000003c2703f823800f03c1e1e3cf7800,0x2401f40718380d80080741c3e003f0fc7e7efc00000,0x260635301800ed8000780f03039f87e00e0e1c73b80,0x2530351818070cc0040740399c33831d8e70e073b80,0x70c29e01f80003c03f01e000780f03c1e1e3cf7800,0x5e029b01e30009c0e7043800780f03c1e1e3cf7800,0x200fe638f1f80c71ce3871c00380701c7070e000000,0x3e02c701b70011c180f23803800f03c1e1e3cf7800,0x7fe03ff03fe07fc1ff0ff8ff9ff7fc00000000000,0x3e002ff810f8000fc03f01f81f83f0fc7e7efc00000,0x87833c0183c0807de0000f80f81f07c3e3e7df0000,0x183838e0131c0007df0000f80f81f07c3e3e7df0000,0x13c03780107c0c38001f00f80f81f07c3e3e7df0000,0xf8039c0143c0407c01f0f000f81f07c3e3e7df0000,0x3100f84193060c300630087b6010c40de01e3cf7800,0x3130387013018c0c060c0e1b1810310c7878f0319b0,0x2803ea1e1a86088318c0081a99acc4cd98060cc6000,0x73300007e007f00fe3c71e3983b070e07070e000000,0x30e0248e128e0a1c1380007a07b8003c1e1e3cf7800,0x304e24c0f280ea01d0381e03e00380e00e7efc00000,0x2a802aa01026608cc43c41e0618c33319860c0001b0,0x207e23c0f3c0eb8e01c70fc0e01c070000000073b80,0x2b200a7d18050c12050853051054c18026b0360a0,0x629200a7d18050c12050853051054c18026b0360a0,0xa4c22d81d18050c12050853051054c18026b0360a0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg4_18_0 : ∀ p ∈ mp dg4_18_0 ++ (mp dg4_18_1 ++ (mp dg4_18_2 ++ (mp dg4_18_3 ++ (mp dg4_18_4 ++ (mp dg4_18_5 ++ (mp dg4_18_6)))))), StV [(11, 17635291972269)] 18 Lg4_19 p :=
  stV_append (batV_ok (by decide) dg4_18_0 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_18_1 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_18_2 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_18_3 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_18_4 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_18_5 (by decide +kernel))
    (batV_ok (by decide) dg4_18_6 (by decide +kernel)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg4_18 : (mp dg4_18_0 ++ (mp dg4_18_1 ++ (mp dg4_18_2 ++ (mp dg4_18_3 ++ (mp dg4_18_4 ++ (mp dg4_18_5 ++ (mp dg4_18_6))))))) = Lg4_18 := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg4_20 : List ℕ := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem gg4_19_0 : ∀ p ∈ mp dg4_19_0 ++ (mp dg4_19_1 ++ (mp dg4_19_2)), StV [(11, 17635291972269)] 19 Lg4_20 p :=
  stV_append (batV_ok (by decide) dg4_19_0 (by decide +kernel))
    (stV_append (batV_ok (by decide) dg4_19_1 (by decide +kernel))
    (batV_ok (by decide) dg4_19_2 (by decide +kernel)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem eg4_19 : (mp dg4_19_0 ++ (mp dg4_19_1 ++ (mp dg4_19_2))) = Lg4_19 := by decide +kernel

set_option maxRecDepth 9999 in
private def Lg4_21 : List ℕ := []

section
variable (h0 : Cov 0 0 [(10, 17635291972269)] 15 TA)
include h0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_16 : Cov 0 0 [(10, 17635291972269)] 16 La_16 :=
  step (W := 1) (by decide) (by decide) h0 (ea_15 ▸ (st_append ga_15_0 ga_15_1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_17 : Cov 0 0 [(10, 17635291972269)] 17 La_17 :=
  step (W := 1) (by decide) (by decide) (ca_16 h0) (ea_16 ▸ ga_16_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_18 : Cov 0 0 [(10, 17635291972269)] 18 La_18 :=
  step (W := 1) (by decide) (by decide) (ca_17 h0) (ea_17 ▸ ga_17_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ca_19 : Cov 0 0 [(10, 17635291972269)] 19 [] :=
  step (W := 1) (by decide) (by decide) (ca_18 h0) (ea_18 ▸ ga_18_0)

private theorem ca_20 : Cov 0 0 [(10, 17635291972269)] 20 [] :=
  step (W := 1) (by decide) (by decide) (ca_19 h0) (fun _ hp => absurd hp List.not_mem_nil)

private theorem q0 : CovV 0 [(11, 17635291972269)] 21 (Z0.map Prod.snd) := startV isoT (ca_20 h0) y0

private theorem w0 : CovV 0 [(11, 17635291972269)] 21 [] := q0 h0

private theorem q1 : CovV 0 [(11, 17635291972269)] 20 (Z1.map Prod.snd) := startV isoT (ca_19 h0) y1

private theorem cg1_21 : CovV 1 [(11, 17635291972269)] 21 [] :=
  stepV (by decide) (q1 h0) (fun _ hp => absurd hp List.not_mem_nil)

private theorem w1 : CovV 1 [(11, 17635291972269)] 21 [] := (cg1_21 h0)

private theorem q2 : CovV 0 [(11, 17635291972269)] 19 (Z2.map Prod.snd) := startV isoT (ca_18 h0) y2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg2_20 : CovV 1 [(11, 17635291972269)] 20 [] :=
  stepV (by decide) (q2 h0) (eg2_19 ▸ gg2_19_0)

private theorem cg2_21 : CovV 2 [(11, 17635291972269)] 21 [] :=
  stepV (by decide) (cg2_20 h0) (fun _ hp => absurd hp List.not_mem_nil)

private theorem w2 : CovV 2 [(11, 17635291972269)] 21 [] := (cg2_21 h0)

private theorem q3 : CovV 0 [(11, 17635291972269)] 18 (Z3.map Prod.snd) := startV isoT (ca_17 h0) y3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg3_19 : CovV 1 [(11, 17635291972269)] 19 Lg3_19 :=
  stepV (by decide) (q3 h0) (eg3_18 ▸ gg3_18_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg3_20 : CovV 2 [(11, 17635291972269)] 20 [] :=
  stepV (by decide) (cg3_19 h0) (eg3_19 ▸ gg3_19_0)

private theorem cg3_21 : CovV 3 [(11, 17635291972269)] 21 [] :=
  stepV (by decide) (cg3_20 h0) (fun _ hp => absurd hp List.not_mem_nil)

private theorem w3 : CovV 3 [(11, 17635291972269)] 21 [] := (cg3_21 h0)

private theorem q4 : CovV 0 [(11, 17635291972269)] 17 (Z4.map Prod.snd) := startV isoT (ca_16 h0) y4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg4_18 : CovV 1 [(11, 17635291972269)] 18 Lg4_18 :=
  stepV (by decide) (q4 h0) (eg4_17 ▸ gg4_17_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg4_19 : CovV 2 [(11, 17635291972269)] 19 Lg4_19 :=
  stepV (by decide) (cg4_18 h0) (eg4_18 ▸ gg4_18_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cg4_20 : CovV 3 [(11, 17635291972269)] 20 [] :=
  stepV (by decide) (cg4_19 h0) (eg4_19 ▸ gg4_19_0)

private theorem cg4_21 : CovV 4 [(11, 17635291972269)] 21 [] :=
  stepV (by decide) (cg4_20 h0) (fun _ hp => absurd hp List.not_mem_nil)

private theorem w4 : CovV 4 [(11, 17635291972269)] 21 [] := (cg4_21 h0)

end

private theorem goal (hq : CovQ 17635291972269 15 TA) (C : SimpleGraph (Fin 21)) (hC : C.CliqueFree 3)
    (no : (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j : Fin 11, i ≠ j →
      (158495020111019088292975255562 : ℕ).testBit ((min i j).val * 11 + (max i j).val) = false → ¬ C.Adj (f i) (f j))) :
    ∀ v, ∃ S : Finset (Fin 21), S.card = 5 ∧ ∀ w ∈ S, C.Adj v w := by
  classical
  have h0 := covQ.mp hq
  have ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False := fun x y z h1 h2 h3 =>
    hC {x, y, z} (SimpleGraph.is3Clique_iff.mpr ⟨x, y, z, h1, h2, h3, rfl⟩)
  have cd : ∀ i j : Fin 11, i ≠ j → (158495020111019088292975255562 : ℕ).testBit ((min i j).val * 11 + (max i j).val) = false →
      edgeBit 17635291972269 i.val j.val = false := by decide +kernel
  have av : ¬ Fit (11, 17635291972269) C := fun ⟨f, hf⟩ => no ⟨f, fun i j ne h => hf i j ne (cd i j ne h)⟩
  intro v
  let S : Finset (Fin 21) := Finset.univ.filter fun x => C.Adj v x
  have hS : ∀ x, x ∈ S ↔ C.Adj v x := fun x => by simp [S]
  by_cases big : 5 ≤ S.card
  · obtain ⟨U, hU, h5⟩ := Finset.exists_subset_card_eq big
    exact ⟨U, h5, fun w hw => (hS w).mp (hU hw)⟩
  · exfalso
    have cs : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases cs with h | h | h | h | h
    · exact noDeg (w0 h0) C ht av v S h hS
    · exact noDeg (w1 h0) C ht av v S h hS
    · exact noDeg (w2 h0) C ht av v S h hS
    · exact noDeg (w3 h0) C ht av v S h hS
    · exact noDeg (w4 h0) C ht av v S h hS

theorem leaf : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1.H2 := goal

end OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1.H2 := OMA.P_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H1_R1_H2.leaf
