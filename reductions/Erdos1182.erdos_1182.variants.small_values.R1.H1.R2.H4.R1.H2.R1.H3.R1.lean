import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Cut by the independence number. The sizes ten (first template) and nine (second template) are excluded here
-- by a rooted exhaustive search with a bit-parallel certificate checker.

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1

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

/-- For every edge of the base, a pattern of `F` fits into the base without that edge. -/
private noncomputable def sub (b B : ℕ) (F : List (ℕ × ℕ)) (D : List ℕ) : Bool :=
  allB (fun i => allB (fun j => cond (edgeBit B i j)
    (fc (g0 D (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) j)) (fun t =>
      and (Nat.ble (Nat.succ (Nat.mod t 32)) F.length) (and (okF b (Nat.div t 32) (F.getD (Nat.mod t 32) (0, 0)).1)
        (allB (fun u => allB (fun v => or (edgeBit (F.getD (Nat.mod t 32) (0, 0)).2 u v)
          (or (not (edgeBit B (nib (Nat.div t 32) u) (nib (Nat.div t 32) v)))
            (or (and (Nat.beq (nib (Nat.div t 32) u) i) (Nat.beq (nib (Nat.div t 32) v) j))
              (and (Nat.beq (nib (Nat.div t 32) u) j) (Nat.beq (nib (Nat.div t 32) v) i))))) u)
          (F.getD (Nat.mod t 32) (0, 0)).1)))) true) i) (Nat.succ b)

/-- A completed rooted search excludes the base pattern. -/
private theorem elim {b B : ℕ} {F : List (ℕ × ℕ)} {D : List ℕ} (hb : b + 1 ≤ 21) (cov : Cov (b + 1) B F 21 [])
    (hs : sub b B F D = true) (C : SimpleGraph (Fin 21))
    (ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False) (av : ∀ c ∈ F, ¬ Fit c C) :
    ¬ Fit (b + 1, B) C := by
  classical
  have none : ∀ H : SimpleGraph (Fin 21), ¬ Gd (b + 1) B F H := fun H hH => by
    obtain ⟨P, _, hP⟩ := (Set.toFinite {D : SimpleGraph (Fin 21) | Gd (b + 1) B F D}).exists_le_maximal hH
    obtain ⟨p, hp, _⟩ := cov P hP
    simp at hp
  rintro ⟨f, hf⟩
  change Fin (b + 1) ↪ Fin 21 at f
  by_cases all : ∀ i j : Fin (b + 1), edgeBit B i.val j.val = true → C.Adj (f i) (f j)
  · let e1 : {x : Fin 21 // x.val < b + 1} ≃ Fin (b + 1) :=
      ⟨fun x => ⟨x.1.val, x.2⟩, fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hb⟩, i.isLt⟩, fun _ => rfl, fun _ => rfl⟩
    let e : {x : Fin 21 // x.val < b + 1} ≃ {x : Fin 21 // x ∈ Set.range f} :=
      e1.trans (Equiv.ofInjective f f.injective)
    let σ : Equiv.Perm (Fin 21) := e.extendSubtype
    have hσ : ∀ (x : Fin 21) (hx : x.val < b + 1), σ x = f ⟨x.val, hx⟩ := fun x hx =>
      e.extendSubtype_apply_of_mem x hx
    refine none (C.comap σ) ⟨fun x y z a c d => ht _ _ _ a c d, ?_, ?_⟩
    · rintro c hc ⟨g, hg⟩
      exact av c hc ⟨g.trans σ.toEmbedding, fun i j ne hb a => hg i j ne hb a⟩
    · intro x y hx hy
      rw [SimpleGraph.comap_adj, hσ x hx, hσ y hy]
      constructor
      · intro a
        by_contra hh
        rw [Bool.not_eq_true] at hh
        exact hf ⟨x.val, hx⟩ ⟨y.val, hy⟩ (fun h => a.ne (congrArg f h)) hh a
      · exact all ⟨x.val, hx⟩ ⟨y.val, hy⟩
  · push Not at all
    obtain ⟨i0, j0, hB, hC⟩ := all
    have main : ∀ i j : Fin (b + 1), j.val < i.val → edgeBit B i.val j.val = true → ¬ C.Adj (f i) (f j) → False := by
      intro i j lt hB hC
      have h1 := allB_spec (allB_spec hs i.val i.isLt) j.val lt
      rw [hB, cond_true, fc_eq] at h1
      generalize g0 D _ = t at h1
      rw [Bool.and_eq_true, Bool.and_eq_true] at h1
      obtain ⟨hx, hw, hp⟩ := h1
      have hx' : Nat.mod t 32 < F.length := Nat.le_of_ble_eq_true hx
      have mem : F.getD (Nat.mod t 32) (0, 0) ∈ F := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
        exact List.getElem_mem hx'
      generalize F.getD (Nat.mod t 32) (0, 0) = c at *
      generalize Nat.div t 32 = w at *
      obtain ⟨g, gg⟩ := okF_spec hw
      have key : ∀ u v : Fin c.1, v.val < u.val → edgeBit c.2 u.val v.val = false → ¬ C.Adj (f (g u)) (f (g v)) := by
        intro u v lt hq a
        have h2 := allB_spec (allB_spec hp u.val u.isLt) v.val lt
        rw [hq, ← gg u, ← gg v] at h2
        rcases (Bool.or_eq_true _ _).mp h2 with h2 | h2
        · exact Bool.noConfusion h2
        rcases (Bool.or_eq_true _ _).mp h2 with h2 | h2
        · rw [Bool.not_eq_true'] at h2
          refine hf (g u) (g v) (fun h => a.ne (congrArg f h)) h2 a
        rcases (Bool.or_eq_true _ _).mp h2 with h2 | h2
        · rw [Bool.and_eq_true] at h2
          rw [Fin.ext (Nat.eq_of_beq_eq_true h2.1), Fin.ext (Nat.eq_of_beq_eq_true h2.2)] at a
          exact hC a
        · rw [Bool.and_eq_true] at h2
          rw [Fin.ext (Nat.eq_of_beq_eq_true h2.1), Fin.ext (Nat.eq_of_beq_eq_true h2.2)] at a
          exact hC a.symm
      refine av c mem ⟨g.trans f, fun u v ne hq a => ?_⟩
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact key v u lt (by rw [edgeBit_symm]; exact hq) a.symm
      · exact key u v lt hq a
    rcases lt_trichotomy i0.val j0.val with lt | e | lt
    · exact main j0 i0 lt (by rw [edgeBit_symm]; exact hB) (fun a => hC a.symm)
    · rw [e, edgeBit_self] at hB
      exact Bool.noConfusion hB
    · exact main i0 j0 lt hB hC

private abbrev Ds := List (ℕ × List ℕ × List ℕ × List ℕ)

private abbrev mp (l : Ds) : List ℕ := l.map (fun d => d.1)

private def Fa : List (ℕ × ℕ) := [(11, 0x100a095042ad)]

set_option maxRecDepth 9999 in
private def da_10_0 : Ds := [
(0,[],[1,5,9,13,17,21,25,29,33,37],[0xa4a0e629062080000003ff])]

set_option maxRecDepth 9999 in
private def da_11_0 : Ds := [
(0x7fe00000000000,[0x2912a40c4709800,0x414e33104b0a400],[1,34,30,26,22,18,14,10,6,2,37],[0x16a4a0e629062080000003ff,0x16a4a0e6290620800020041f])]

set_option maxRecDepth 9999 in
private def da_12_0 : Ds := [
(0x1ffffe00000000000,[0x2912a40c4709800,0x414e33104c0a400,0x20468100eb328a0],[42,2,6,10,14,18,22,26,30,34,37],[0x316a4a0e629062080000003ff,0x316a4a0e6290620800020041f]),
(0x20ffc000000000000,[0x228c01a02229d60,0x20468100ec328a0,0x499033944c0ac00],[34,30,26,37,22,1196,1428,939,17,14,552,10,6,2,4907],[])]

set_option maxRecDepth 9999 in
private def da_13_0 : Ds := [
(0xffdffffe00000000000,[0x414e33104d0a400,0x2912a40c4709800,0x20468100eb328a0],[46,42,2,6,10,14,18,22,26,30,34,37],[0x6b16a4a0e629062080000003ff,0x6ad4c4a0e6290620800020041f]),
(0x107dfffc000000000000,[0x120e01a4a40b4c0,0x20468100ed328a0,0x499033944d0b000,0x5250730c4509000,0xa460408c43b4a0,0x3990520c4d0a400],[34,30,26,22,14,10,6,2,37,1200,1556,4907,1280,17,552,947],[0x6b16a398a44a0620800040082f,0x6b16a2906941cc208000600867,0x62d4d4a04101483398006008e3,0x62d4d48c4101cc5220004009e1])]

set_option maxRecDepth 9999 in
private def da_14_0 : Ds := [
(0xffcffdffffe00000000000,[0x220c13944903860,0x2912a40c4709800,0x20468100eb328a0],[50,46,42,2,6,10,14,18,22,26,30,34,37],[0xe6b16a4a0e629062080000003ff,0xe62d4d4a0e6290620800020041f]),
(0x407cf81ffffe00000000000,[0x41c8610cae0a400,0x20468100ee330a0,0x499033944e0b400,0x110cc3b8081a420,0x3986d215c248500,0x635464916128040],[42,2,6,10,14,34,30,26,22,1204,1684,1536,37,4919,560,8887,17,5423,951],[0xe6b16a398a44a0620800040042f,0xe6b16a2906941cc208000600467,0xd5396c4a04101483398006004e3,0xd5396c48c4101cc5220004005e1]),
(0x283d43cf85e000000000000,[0x38c823050e480a0,0x494e33104e0b000,0x48467100ce2ac80,0x635464916128040,0x40467100ce2a880,0x414e33104e0b400],[26,22,18,10,6,2,1552,29,944,4907,428,13,1680,8879,1280,33,8883,37,1408,1076,1200,951,4919],[]),
(0x2c1d31c7c67000000000000,[0x8805424cb1b8e0,0x394613104e43520,0x635464916128040,0x1d641182e42920,0x424821acae03020],[34,2,6,26,18,14,21,692,1676,4911,296,29,8883,9,1280,1200,37,300,1440,1688,936,1408,951],[])]

set_option maxRecDepth 9999 in
private def da_15_0 : Ds := [
(0x1ff8ffcffdffffe00000000000,[0x414e33104f0a400,0x2912a40c4709800,0x20468100eb328a0],[54,50,46,42,2,6,10,14,18,22,26,30,34,37],[0x1ee6b16a4a0e629062080000003ff,0x1ed62d4e4a0e6290620800020041f]),
(0x100f8f80ffdffffe00000000000,[0x41c8610caf0a400,0x20468100ef334a0,0x499033944f0b800,0x3990520c4f0a400,0x110cd3bc080a460,0xa48e281423ad00],[46,42,34,30,26,22,14,10,6,2,1208,1812,1664,4923,37,564,8891,955,5427,12859,17],[0x1ee6ad4c398a44a0620800040042f,0x1ee6ad4c2906941cc208000600467,0x1cc7ad4d4a04101483398006004e3,0x1cc7ad4d48c4101cc5220004005e1]),
(0x307c43cbc1ffbe000000000000,[0x3992f40c4509000,0x414e33104f0b800,0x40467100cf2b080,0x31ca123c0e1b440,0x3a5846942a30860,0x494e33104f0b400,0x101e8184aa3b0c0,0x31ca323c4e43520,0x48467100cf2a880,0x31c882bc0e1b440,0x31c892bc0e13460,0x8d67008cc2a880,0x1052c381e641060],[26,22,18,10,6,2,8891,952,1280,13,432,1536,4919,1680,29,1808,8883,1704,955,57,1332,1840],[0x1ee6b16a4a0c521c620800080081f,0x1ec5396d4a062080c521c008008f1,0x1ee6b16a4a0a419cc208000a00917,0x16d729ec424e520c4101800a00971,0x1ed7296c424a419cc208000a00a17,0x16e6b1ea4a0e520c4101800a00a71,0x16c539ed4a062080e629000800b07,0x16e6b1ea4a0e62906208000800b70]),
(0x383c31cce1ff9f000000000000,[0x398450806c23d00,0x215264380d1bce0,0x424241340f1a8a0,0x398812b12f03840,0x5250730c4509000,0x191004bce50b440,0x3946233c0e49020,0x88e03288c43d20,0x10e32892143cc0,0x28c490910f31c00,0x4914540c4d0ac00,0x4a0050b44b1a880,0x8c43bc612b120,0xa50303cc22a880,0x248a33d0711420,0x2900d0bd0718920,0x3918530c4e0ac00,0x4e23286b4b100,0x1202603c693a8a0],[34,26,18,14,6,2,8891,696,1280,9,304,1560,4919,1676,1536,21,1804,1696,1204,952,1312,1816,955,37],[0x1ee6b16a41cc54906208000c0081f,0x1cc5bd4d20cc51040941c00c0083b,0x1ee6b16a2912838c4608000e0085b,0x1cb6354f498624040729000e0091b,0x1af7298b3a1262906208000a00947,0x1ee6b16a4a0e6188a40800100094b,0x18f729ab3148938c4102001000959,0x1aa5bd8e3a1261040520c00a00978,0x16d729ec424a4188e101800e009c9,0x16e6b1ea29109188e101800e00b49,0x16c539ed41cc5104041a400c00bc1,0x18e7adaa41c833152208000c00bc8])]

set_option maxRecDepth 9999 in
private def da_16_0 : Ds := [
(0x7fe1ff8ffcffdffffe00000000000,[0x414e3310500a400,0x20468100eb328a0,0x2912a40c4709800],[58,54,50,46,42,2,6,10,14,18,22,26,30,34,37],[0x41ee6b16a4a0e629062080000003ff,0x41cd62d4f4a0e6290620800020041f]),
(0x803e1f00ffcffdffffe00000000000,[0x124653a0c404020,0x49903394500bc00,0x20468100f0338a0,0x2092e4020509860,0x3990520c500a400,0x5b50f1312453820],[8895,34,30,26,22,1212,12859,14,10,6,2,50,46,42,1792,1940,568,37,4927,61,959,5431,17],[0x41ee62d4d398a44a0620800040042f,0x41ee62d4d2906941cc208000600467,0x3db062d4e4a04101483398006004e3,0x3db062d4e48c4101cc5220004005e1]),
(0x241f0878bc07c1ffffe00000000000,[0x20cc91151009c00,0x3993040c4509000,0x414e3310500bc00,0x188250412d330e0,0x10c28040cc4b4e0,0x316093906e0bc40,0x494e3310500b800,0x48467100d02b080,0x290e93284f0b800,0x398892c00f1b900,0x40467100d02b480,0x10c090c0ac334e0],[8895,26,22,18,956,12851,10,6,2,42,1536,1936,436,1808,1664,29,4919,57,13,1200,61,8887,53,959,9391,4927],[0x41ee6b16a4a0c521c620800080041f,0x41ac7b96a4a062080c521c008004f1,0x41ee6b16a4a0a419cc208000a00517,0x29cf63570424e520c4101800a00571,0x41cf6356a424a419cc208000a00617,0x29ee6b1704a0e520c4101800a00671,0x29ac7b9704a062080e629000800707,0x29ee6b1704a0e62906208000800770]),
(0x260f0638ce03e1ffffe00000000000,[0x215064bc2e1c0e0,0x88e33010d4c080,0x4a025138d023060,0x290c33b84f4c100,0x2242e12207180a0,0x1a1e9338ea22ca0,0x888d2b0e882400,0x398440bd0d2c060,0x48603400e22b0c0,0x2142f138e882460,0x80f0314881a440,0x28d2f11a0038480,0x391a530c4f0a800,0x4918540c4e0a800,0x424030b8cc228a0,0x104ac2352681c00,0x248c3410509c40,0x215021c0c90b8e0,0x80e93308a13500],[8895,34,26,18,14,6,2,700,1536,42,308,1804,1688,9,4919,1932,1568,1664,1824,1208,21,956,1944,959,1456,37],[0x41ee6b16a41cc54906208000c0041f,0x41ac7b96a41cc51040920c00c0043b,0x41ee6b16a2912838c4608000e0045b,0x41cf6356a4a0a438c4608000e0051b,0x3a0f6296d3a1262906208000a00547,0x41ee6b16a4a0e6188a40800100054b,0x29ee6b170424c728c4101001000559,0x398a83d6d3a1261040520c00a00578,0x29cf63570424a4188e101800e005c9,0x29ee6b17029109188e101800e00749,0x358a83d6e20d07104062a400c007c1,0x360f6296e20d073152208000c007c8]),
(0x111e307c43cbc1b83e000000000000,[0x21e08324a118800,0x316036a0ef23920,0x38468100d02ac80,0x5b50f1312453820,0x48467100d02a880,0x40467100d02b080,0x315e181d0d23920,0x29de26a0ce4c080],[8895,22,18,828,12847,10,6,2,1408,13,432,1536,424,4919,25,1680,1808,1280,29,428,1936,8875,33,37,1080,1204,959,4927],[]),
(0x130e323c51cae13c37000000000000,[0x490e628c500b400,0x444418703b120,0x119700258752020,0x28c8641c104b840,0x5b50f1312453820,0xa15001d8612560,0x214cd4ba0879c60],[8895,18,14,700,12847,6,2,21,1804,296,4907,9,304,1676,29,1408,1536,33,12851,37,1700,1204,1944,1824,1692,1324,1956,8883,1080,1820,959,25],[]),
(0x103e2c3c19ce61f04f000000000000,[0x40805384ca1c120,0x100243147043120,0x225053b85033460,0x192055a40d0b840,0x2918730c500b800,0x29dc13212f24060,0x5b50f1312453820],[8895,30,22,14,6,2,300,1408,9,824,1308,12859,17,1076,33,4919,1556,25,1704,1280,1420,564,1536,1828,1852,1692,959,1204],[]),
(0x121e239cd0c2f17871800000000000,[0x390612880d44120,0x1a005104cb240e0,0x1183315300a900,0x3890648c0e2c020,0x5b50f1312453820,0x498e02b0900bd00,0x48024418b01b0e0],[8895,18,10,2,700,1416,440,1296,12859,5,21,692,13,4919,1408,168,33,1536,1840,37,428,25,1560,1956,1568,1692,1800,1672,29,1936,1212,1440,1948,1080,956,959,4927,1944],[]),
(0x12c6389c34ccb14e1d800000000000,[0x31c050912c44060,0x48083404f02a840,0x115e64b88d3c060,0x98a20206b4c080,0x5b50f1312453820,0x224411a8ef44000,0x2984438d104b820],[8895,10,2,444,1408,176,1672,12851,13,5,440,33,4907,25,1800,21,1440,1204,37,172,29,1064,1956,17,1684,1280,1820,1560,1296,944,1552,1948,1816,8883,1536,696,1700,1312,572,1812,816,959,1432],[])]

set_option maxRecDepth 9999 in
private def da_17_0 : Ds := [
(0x3ff07fe1ff8ffcffdffffe00000000000,[0x494e14104604460,0x20468100eb328a0,0x2912a40c4709800],[62,58,54,50,46,42,34,30,26,22,18,14,10,6,2,37],[0x8c1ee6b16a4a0e629062080000003ff,0x8bdcd62d504a0e6290620800020041f]),
(0x801f07c01ff8ffcffdffffe00000000000,[0x41c8610cb10a400,0x49903394510c000,0x20468100f133ca0,0x184af3c40912080,0x31c702162040520,0x1102e01a0d3a580],[8899,12863,34,30,26,22,1216,14,10,6,2,54,50,46,42,1920,2068,1852,37,4931,65,572,963,17],[0x8c1ed62d4e398a44a0620800040042f,0x8c1ed62d4e2906941cc208000600467,0x83a2d62d4f4a04101483398006004e3,0x83a2d62d4f48c4101cc5220004005e1]),
(0x220f821e17807c0ffdffffe00000000000,[0x19d31408c4080a0,0x48467100d12b480,0x3986f141282c480,0x494e3310510bc00,0x31ca12440f1c040,0x188070c50d2b8c0,0x290e8328500bc00,0x31ca82440f4c060,0x18626100ed4b900,0x40467100d12b880,0x414e3310510c000,0x298501a22938480],[8899,12863,26,22,18,956,12859,10,6,2,46,42,1664,436,13,1792,4927,2064,1936,29,57,1700,53,13363,963,1088,61,1724],[0x8c1ee6ad4c4a0c521c620800080041f,0x8b9b07ad4c4a062080c521c008004f1,0x8c1ee6ad4c4a0a419cc208000a00517,0x63e0d72d51424e520c4101800a00571,0x8be0d72d4c424a419cc208000a00617,0x641ee6ad514a0e520c4101800a00671,0x639b07ad514a062080e629000800707,0x641ee6ad514a0e62906208000800770]),
(0x2307818e19c03e0ffdffffe00000000000,[0x188a8204f132400,0x290c93bc511c100,0x105274387133400,0x30608388912b860,0x424a0234d10bc40,0x88ae234e802620,0x29c61345044c040,0x214c23c50304020,0x20d27444050bc40,0x321c438c4b0a800,0x48cef12220218a0,0x39828044622b920,0x1046e244c9014e0,0x491a540c4f0a800,0x424040bc4a2b460,0x8ad2392609e20,0x391c530c500a800,0x31c050c04a1b880],[8899,12863,34,26,18,14,700,1816,6,2,46,42,1664,960,9,2060,1696,1792,1932,4927,312,37,1204,2072,963,1952,5427,1856,29],[0x8c1ee6ad4c41cc54906208000c0041f,0x8b9b07ad4c41cc51040920c00c0043b,0x8c1ee6ad4c2912838c4608000e0045b,0x8be0d72d4c4a0a438c4608000e0051b,0x7c60d62d4e3a1262906208000a00547,0x8c1ee6ad4c4a0e6188a40800100054b,0x641ee6ad51424c728c4101001000559,0x7b59182d4e3a1261040520c00a00578,0x63e0d72d51424a4188e101800e005c9,0x641ee6ad5129109188e101800e00749,0x7359182d4f20d07104062a400c007c1,0x7460d62d4f20d073152208000c007c8]),
(0x48f241f0878bc07c1ffee000000000000,[0x3153140c4709000,0x40467100d12b480,0x325e081c8e444a0,0x3146e13d283c480,0x325e0720f12c080,0x18627100cc2a880,0x225e0720ab340e0,0x31e017208f2c520,0x48467100d12b080,0x21e03720ab4bcc0,0x18828044cc3b520,0x38468100d12a880,0x2a5e181d0e32c80],[8899,12863,22,18,828,12851,10,6,2,1280,424,13,436,1664,1536,4923,1808,1696,1840,25,1832,1088,61,963,956,65,49,9391,1944],[0x8c1ee6b16a4a0e520c41018012008f1,0x8b9f05316d49d0520c4101801200971,0x5ba0f62a2d3a50520cc208001200987,0x8ba0f6296d3a50520c4101801200a71,0x5b9f05322d49d0520cc208001200a87,0x5c1ee6b22a4a0e520cc208001200b07]),
(0x587248f0a38ae06e1ffcf000000000000,[0x18446290e04c500,0x1219101da652420,0x2912333c50444e0,0x11949430f10b400,0x2a5e63c11123860,0x41da450c4f0ac00,0x19456a50b0b040,0x89070446a2b4c0,0x29e017213123c60,0x49461244ee14100,0x325a460c500ac00,0x218469c4b0a8c0,0x99476a41113100,0x118040c50d3b0a0,0x28e2f49e0870880],[8899,12863,18,14,700,12851,6,2,1280,296,9,308,21,1804,4919,2060,1664,1932,1536,1728,49,1312,936,1972,1696,1832,963,1200,2084,1948,1560,2100,13359,1336,29,1840,832],[0x72e0f629b13a50629062080012008c7,0x6416e6c5ea498e829062080012008f8,0x8c1ee6b16a4a0e62906208001400978,0x5c1ee6b22a4a0e62906208001400a87,0x7c16e6c58a498e82906208001200b07,0x6ae0f629d13a5062906208001200b38]),
(0x41f230f0338e609e1fffc000000000000,[0x298291406d3c500,0x8c85008f1428c0,0x38e01410ae4c4c0,0x4a1e7338b124060,0x41e23624500b800,0x291a730c510bc00,0x495c63bd0b24060,0x41ca93381024460,0x49203338b13bd00,0x4a1e72406e344a0,0x3a0241380c1c520,0x39983414500ac00,0x316236a4500bc00,0x48e043bd0e32ca0,0x495c61c08f3ad00],[8899,12863,30,22,14,6,2,304,1536,1292,1088,9,308,1684,1820,1280,4919,2068,832,1804,1668,17,568,1564,963,1940,1212,1960,5423],[]),
(0x50f20e71a182f0e31ffde000000000000,[0x9a408d2a444c0,0x2146914031338e0,0x4a92346c34500,0x28cf1310490a000,0x325870c0112b480,0x3a5c61c0512bc80,0x425470bc111b440,0x325870402d22ca0,0x315a44b11104020,0x425461346f0ac00,0x3a5c823cb012c60,0x99470444c43460,0x1a1c6144ef228a0,0x292207184c3c060,0x29d88244d003820,0x425461b4510bc00,0x3a5c82bc911c040,0x8223620ad228c0,0x21890acca2b480,0x18a2551c0f43820,0xa1870448a334a0,0x18a24438ca3bca0,0x219c82ac703b040,0x21d882ac3033800,0x11d461ac2f43800,0x188a8228ce0ac00,0x80862b46b4b100,0x4441b0ea32ca0],[8899,12863,18,10,2,444,12851,1288,704,13,180,5,1280,4923,1808,1664,1800,2064,1928,176,1552,952,424,21,1536,963,1204,1700,832,2084,1956,1084,1948,2072,29,8895,5423,1696],[]),
(0x56326270698cb03b1ffd3800000000000,[0x10cc42c0113bd20,0x405c6480512b060,0x4e93306d44480,0x19dc42c1114bc40,0x2a0030b8ea4c440,0x1a5e83b8d12c040,0x9147434b133000,0x196064bc913b840,0x315a83a8910bc00,0x9149330b143400,0x2a1e9338eb1a840,0xa1a9330f122800,0x4a205238f11b040,0x225a83b0d00ac00,0x188e53388f44520,0x48d85408910b800,0x11dc64bd102ac60,0x9cc8245201b440,0x116064bc8e1ace0,0x8125228f1430c0,0x19874352a22c20,0x19852292b0b500,0x188c43c5250bc00,0x4a0411b0cb23800,0x10ce52383144120,0x10ca7440ce4c480,0x116081ad2f238e0,0x566228ed430a0,0x188e1244b032400,0x80c92b04a44480,0x2a0090b88b1a840],[8899,12863,10,2,444,12851,1280,168,5,180,13,4923,2056,1664,1800,1312,1536,1692,1944,1572,1940,1072,808,1568,1928,1688,1812,17,1208,2076,960,963,700,2084,8895,560,37,1080,1828,5423],[0x8c1ee6b16a4a0e6290620800160095c,0x7ba0b8a98d419272146208001600aa3])]

set_option maxRecDepth 9999 in
private def da_18_0 : Ds := [
(0x3ff03ff07fe1ff8ffcffdffffe00000000000,[0x414e3310520a400,0x20468100eb328a0,0x2912a40c4709800],[66,62,58,54,50,46,42,2,6,10,14,18,22,26,30,34,37],[0x128c1ee6b16a4a0e629062080000003ff,0x1283dcd62d514a0e6290620800020041f]),
(0x1001f03e007fe1ff8ffcffdffffe00000000000,[0x41c8610cb20a400,0x49903394520c400,0x20468100f2340a0,0x185104824511c80,0x324110c8a339100,0x2a56c145c732020],[12871,8899,1220,34,30,26,22,14,10,6,2,58,54,50,46,42,2196,2048,1984,37,4935,16835,69,576,967,17],[0x128c1cd62d4f398a44a0620800040042f,0x128c1cd62d4f2906941cc208000600467,0x117c9cd62d504a04101483398006004e3,0x117c9cd62d5048c4101cc5220004005e1]),
(0x420f810f05e00f80ffcffdffffe00000000000,[0x114e83052304880,0x48467100d22b880,0x39870145322a080,0x494e3310520c000,0x31ca1248111c040,0x188070c92f2b8c0,0x290e8328510c000,0x188090c8af3b900,0x398832c81144120,0x40467100d22bc80,0x414e3310520c400],[12871,8899,16827,1092,26,22,18,10,6,2,50,46,42,1920,960,13,1792,440,2192,4923,61,1828,29,57,9399,2064,967,8903,65,2104,1856,2236],[0x128c1ee62d4d4a0c521c620800080041f,0x127ba3062d4d4a062080c521c008004f1,0x128c1ee62d4d4a0a419cc208000a00517,0xd845cf62d52424e520c4101800a00571,0x12845cf62d4d424a419cc208000a00617,0xd8c1ee62d524a0e520c4101800a00671,0xd7ba3062d524a062080e629000800707,0xd8c1ee62d524a0e62906208000800770]),
(0x430780c7067007c0ffcffdffffe00000000000,[0x9c80488c51c900,0x290e8340524c460,0x4802712092338a0,0x31c430c53223ca0,0x495c3410520c000,0xa246124802b860,0x42423140d22b880,0x391e530c510a800,0x8c53c9014bc80,0x11c033490123ca0,0x28c301452691c80,0x2a4503a24620060,0x3812f1c8c511020,0x90f248c9094e0,0x2a4861c8283c040,0x491c540c500a800,0x52643c8e128e0,0x4e23388f4a900],[12871,8899,16827,964,26,34,18,14,6,2,50,46,42,1920,704,9,1824,2188,312,4923,1792,1944,2200,21,2080,1216,967,2064,1724,37],[0x128c1ee62d4d41cc54906208000c0041f,0x127ba3062d4d41cc51040920c00c0043b,0x128c1ee62d4d2912838c4608000e0045b,0x12845cf62d4d4a0a438c4608000e0051b,0x10945cd62d4f3a1262906208000a00547,0x128c1ee62d4d4a0e6188a40800100054b,0xd8c1ee62d52424c728c4101001000559,0x107365162d4f3a1261040520c00a00578,0xd845cf62d52424a4188e101800e005c9,0xd8c1ee62d5229109188e101800e00749,0xf7365162d5020d07104062a400c007c1,0xf945cd62d5020d073152208000c007c8]),
(0x108f220f821e17807c0dc1ffffe00000000000,[0x3153240c4709000,0x292504a1e330a20,0x321e389c924c0a0,0x48467100d22b480,0x188240490c2b8c0,0x326007a0f22c480,0x226027a0d13a8a0,0x3260089caf44880,0x40467100d22b880,0x2260289caf32900,0x10c080c8ac3b520,0x38468100d22b080,0x29e237a0ca4c080],[12871,8899,16819,1220,22,18,10,6,2,42,1664,436,2096,1536,13,1792,828,1936,4927,61,2064,65,1700,25,1088,2104,69,967,57,9391,4935,2200],[0x128c1ee6b16a4a0e520c41018012004f1,0x127c22c6b96a49d0520c4101801200571,0xa7c60d639723a50520cc208001200587,0x127c60d6396a3a50520c4101801200671,0xa7c22c6b97249d0520cc208001200687,0xa8c1ee6b1724a0e520cc208001200707]),
(0x11872247828e15c06e09e1ffffe00000000000,[0x448214e34c8c0,0xa1b201dc911980,0x2a601798723c480,0x888c2b8f201900,0x28e5049e2178880,0x11989434f20b800,0x29e321a1e921a00,0x21a73312a0b840,0x498440c5121b4a0,0x325c468c510a800,0x2a460248ef14420,0x12025048ce1b080,0x104064488c3b8a0,0x118040c8ed1b8a0,0x2a6063c50f1c880,0x2154879a091c4e0,0x88093486d2b900,0x48ca8228510bc00,0x406461012e230a0],[12871,8899,16819,1220,18,14,6,2,42,1664,704,304,2188,1536,9,700,1792,1932,2060,21,4923,1568,53,1564,2104,1968,1724,8903,1080,967,820,1688,1596,2076,2212,2232,1972,9391,29],[0xf5460d6496e3a50629062080012004c7,0xf931b08a96e49cc81040520c012004f8,0x128c1ee6b16a4a0e62906208001400578,0xa8c1ee6b1724a0e62906208001400687,0xe931b08a96f49cc81040520c01200707,0xe5460d6496f3a5062906208001200738]),
(0x101f218780ce1cc09e0f81ffffe00000000000,[0x29828144124b8e0,0x20c470bcd24b100,0x499e5440f224460,0x3148919c520a000,0x41e436a4510bc00,0x291c730c520c000,0x20d053c05233d20,0x48e242bcd0428e0,0x299033c0514c880,0x499e5244703c900,0x4a2072446f348a0,0x20e466242f14000,0x31648724500c400,0x49e082bcd11a880,0x49e081c48f2a8c0,0x88e3430b203480],[12871,8899,16819,1220,30,22,14,6,2,42,1664,308,312,9,1092,1548,1812,1948,4923,1536,2196,1932,1792,836,17,1692,576,2068,967,2236,8903,5423],[]),
(0x110f2073868605e0e30bc1ffffe00000000000,[0x29060134f233c20,0x10204184ec4c900,0x80a62387243520,0x38e224bcd0248a0,0x325a70c40e2c880,0x425870c0121b840,0x29da32481133c20,0x498a8238520c400,0x3a5e6144702a880,0x325a8238b10a800,0x392011952f44840,0x299e8248ed1c440,0x18a483b0cf0c000,0x29da82481133c20,0x425870402a1b840,0x425861b8520c000,0x3a5e82c09114860,0x99870484e43460,0x2924269cd10bc00,0x291263b4510a800,0x302214b4ea2b880,0x1a1e61488c3c0a0,0x219e82a8713b440,0x21da82a83133c00,0x11d861a83043c00,0x215463b50f0c400,0x188a8230cf0a800,0x4832b0ca13500,0x8dc50092a33100],[12871,8899,16819,1220,18,10,2,42,1680,448,708,1544,5,184,1792,4927,2084,1928,1824,2192,1536,13,2056,1664,180,2076,956,1072,21,1936,967,824,1828,2200,8903,33,5423,2108],[]),
(0x1163231381a619603b0a71ffffe00000000000,[0x38204304722b840,0x48da5408920bc00,0x188e833c124c0a0,0x5044b8723b4c0,0x196264c09213ce0,0x9189334b243800,0x2a20933cec1a840,0x9187438b233400,0x299e7441321b040,0x196283bc904c840,0x225c83b4d10a800,0x225c83b4d20c400,0x19de64c1112c840,0x116264c08a1bce0,0x11de42c5101a920,0x20ce04c9022c420,0x488e6248a30c400,0x4a334928130e0,0x188a4344303c920,0x1187438ad0a8c0,0x19a52312a0b900,0x10d453bcd144120,0x5444392d330e0,0x189054c08f328e0,0x188a44442f4c8e0,0x19de1111122c520,0x189252402a344e0,0x314270408c14860,0x224030c5123b440,0x414020bc8c1a920,0x82444392d330e0],[12871,8899,16819,1220,10,2,42,1700,448,184,1536,5,176,1792,4927,2184,13,1928,2076,1696,1560,2072,1956,1820,952,832,1664,1816,2212,17,704,967,2056,1084,1568,580,2204,2228,2232,37,5423],[0x128c1ee6b16a4a0e6290620800160055c,0xa8c1ee6b1724a0e629062080016006a3]),
(0x8f804c7248f0a38ae06e183e7000000000000,[0x11468004c43c920,0x22d2f1964681dc0,0x8949921868b400,0x240ee28de892560,0x2a56c145c732020,0x1064861a2a03520],[12871,8899,16811,18,14,704,6,2,1420,324,21,700,9,1280,696,1664,25,1536,1932,1804,2060,4919,2176,12863,45,29,936,33,53,8903,61,1092,816,967,1208,1304,65],[]),
(0x9780587248f0a38ae06e143cf000000000000,[0x10d3231c88080a0,0x2992820c123c020,0x894991a2d030e0,0x101a951a320a180,0x28dc67a2075c880,0x8b0ed4a8520b800,0x2a56c145c732020,0x20d69799c82ca00,0x9876a55209a20],[12871,8899,16811,18,14,704,6,2,1420,324,21,700,9,1280,696,33,1664,1932,4915,1820,2060,1948,1536,1804,1728,53,936,2084,25,45,2116,2072,1432,1068,820,967,37,1200,4935],[]),
(0x95c056326270698cb03b151d3800000000000,[0x206063806d14920,0x298020bd0a3c860,0x10c883b8d22c120,0x2a44140cf2238c0,0x385262b45224400,0x52a2350661e40,0x194e93389243c40,0x40c41218b23ad20,0x2a56c145c732020],[12871,8899,16811,10,448,2,1416,196,13,5,444,1280,440,33,1536,4927,1800,37,25,16823,21,17,1440,1208,1828,1304,428,2076,1552,1940,168,1664,1300,2064,828,1080,1572,1824,1692,960,1812,708,1424,2204,967,576,1568,1944,700],[])]

set_option maxRecDepth 9999 in
private def da_19_0 : Ds := [
(0x7fe03ff03ff07fe1ff8ffcffdffffe00000000000,[0x414e3310530a400,0x20468100eb328a0,0x2912a40c4709800],[70,66,62,58,54,50,46,42,34,30,26,22,18,14,10,6,2,37],[0x2728c1ee6b16a4a0e629062080000003ff,0x27183dcd62d524a0e6290620800020041f]),
(0x4003e03e003ff07fe1ff8ffcffdffffe00000000000,[0x41c8610cb30a400,0x414e3310530a400,0x20468100f3344a0,0x191114826609c40,0x4183214ca3490e0,0x891812a92838060,0x49903394530c800],[12875,16839,1224,34,30,26,22,14,10,6,2,8903,580,2324,62,58,54,50,46,42,37,4935,5443,73,971,2176,2344,17],[0x2728bdcd62d50398a44a0620800040042f,0x2728bdcd62d502906941cc208000600467,0x2509bdcd62d514a04101483398006004e3,0x2509bdcd62d5148c4101cc5220004005e1]),
(0x1041f010f02f003e01ff8ffcffdffffe00000000000,[0x314693888104d00,0x188ef341330a000,0x494e3310530c400,0x188f033d130a400,0x48467100d32bc80,0x100ef326651a020,0x188050cc8f3c0c0,0x10c2804c903bd20,0x398882cc514c860,0x40467100d32c080,0x414e3310530c800,0x290e93283244400],[12875,16839,8899,16831,1096,26,22,18,964,10,6,2,2192,54,50,46,42,29,2320,2048,1920,444,4939,13,73,61,69,65,12863,9403,2368,971,4935,1220,2236],[0x2728c1ed62d4e4a0c521c620800080041f,0x2707ca2d62d4e4a062080c521c008004f1,0x2728c1ed62d4e4a0a419cc208000a00517,0x1d193e0d62d53424e520c4101800a00571,0x27193e0d62d4e424a419cc208000a00617,0x1d28c1ed62d534a0e520c4101800a00671,0x20f74e4d62d513a4620810629000800707,0x21393dcd62d513a5062906208000800770]),
(0x1060f00c7033801f01ff8ffcffdffffe00000000000,[0x494e0204c244c60,0x5064888f3cca0,0x30a48384932c060,0x215034c8133c4c0,0x39603310530c800,0x4c33cd022c080,0x105274407333c00,0x19a274c90b2a880,0x290e134d034c840,0x38c5249a68200a0,0x28c32144e922260,0x88c93cc602c080,0x1053029a6839000,0x41cc4114730a400,0x1009029a690a0e0,0x491e540c510a800,0x5074c08f128c0,0x3920530c520a800,0x80c93bcaa14100],[12875,16839,8899,16831,968,26,34,18,14,6,2,708,54,50,46,42,2188,2072,1920,9,4939,316,2316,1952,61,2048,65,2208,21,1220,2328,971,1856,8903,37],[0x2728c1ed62d4e41cc54906208000c0041f,0x2707ca2d62d4e41cc51040920c00c0043b,0x2728c1ed62d4e2912838c4608000e0045b,0x27193e0d62d4e4a0a438c4608000e0051b,0x23393dcd62d503a1262906208000a00547,0x2728c1ed62d4e4a0e6188a40800100054b,0x1d28c1ed62d53424c728c4101001000559,0x22f74e4d62d503a1261040520c00a00578,0x22f9ba4d62d503a420290c312000e005c9,0x2337c9cd62d50080e9290c312000e00749,0x20f74e4d62d5120d07104062a400c007c1,0x21393dcd62d5120d073152208000c007c8]),
(0x411e420f810f05e00f80dc0ffdffffe00000000000,[0x3153340c4709000,0x2992124d1214060,0x31e43820b14cc80,0x292714a20230e40,0x48467100d32b880,0x10669180cf2b880,0x22622820b2328e0,0x32620820f32c880,0x31e428a4b324100,0x40467100d32bc80,0x10c090cccf434e0,0x18267104ad43cc0,0x38468100d32b480,0x29e438a4d022900,0x299438a4923c100],[12875,16839,8899,16831,22,18,832,10,6,2,46,42,436,1664,1920,13,1792,440,2064,4935,65,2192,69,25,444,2320,73,17331,12863,1224,971,61,8895,53,1096,2236,4939,2104],[0x2728c1ee6ad4c4a0e520c41018012004f1,0x2708c9ae7ad4c49d0520c4101801200571,0x190945cd7ad533a50520cc208001200587,0x270945cd7ad4c3a50520c4101801200671,0x1908c9ae7ad5349d0520cc208001200687,0x1928c1ee6ad534a0e520cc208001200707]),
(0x430e4247814705700dc09e0ffdffffe00000000000,[0x28407208c91cd00,0x1048f2b4c704d00,0x2a62881873248e0,0x121c379cd30b400,0x119a9438f30bc00,0x890404ccf1b4a0,0x21e531a2068a4a0,0x41de468c510a800,0x99a57a44e04d00,0x408090ccef2b480,0x19a9438ef0a840,0x325e470c520a800,0x2a4821cd100c800,0x118050cd2f3b880,0x8268334af138e0,0x1a6263c9102cc80,0x118040cd0e2bc60,0x49a02900ae1a880,0x8266438af4b440],[12875,16839,8899,16831,18,14,704,6,2,46,42,308,1664,312,1920,9,1828,1792,2188,4923,2060,2340,21,1692,960,2316,1224,1952,2204,61,2084,1092,971,2100,1696,2364,1728,1816,2104,9395,37],[0x20c945cd9ad4f3a50629062080012004c7,0x2136ba3262d4f49cc81040520c012004f8,0x2728c1ee6ad4c4a0e62906208001400578,0x1928c1ee6ad534a0e62906208001400687,0x1f36ba3262d5049cc81040520c01200707,0x1ec945cd9ad503a5062906208001200738]),
(0x403e41878067073013c0f80ffdffffe00000000000,[0x418493906104ca0,0x20c251440d34d20,0x4a227340b324860,0x3a029148932b8c0,0x20ce944413340a0,0x316637a4520c400,0x5063bc6a2b840,0x400ce2cce909040,0x298440c4f31bd20,0x314881c8533c520,0x315043c4524cc60,0x496063c51222860,0x49243444f034ca0,0x88a74ccc400d00,0x41e63724520c000,0x48e443c50a2c0c0,0x48e442c0d13a900,0x20e676a41014420,0x316604bc920c440],[12875,16839,8899,16831,30,1088,22,14,6,2,46,42,308,1664,312,1940,9,1820,4935,1676,2332,1792,1920,840,2188,17,580,2236,971,2084,9395],[]),
(0x421e4073834301781c60bc0ffdffffe00000000000,[0x102241852d44ce0,0x29069149133c0c0,0x95e70113333900,0x315e44b91204c20,0x28cf3310490a000,0x425a61bc530c400,0x3a6061c8532c480,0x292603b8700c8c0,0x392254c11212860,0x425a70c4131bc40,0x325c70482a2bc80,0x214233400e14ce0,0x19da614c1144020,0x1a20614c8d3c4a0,0x29dc824cd004820,0x425a613c6a04420,0x396244c1131c840,0x325c70c8132bc80,0x425a70442f1a840,0x18a6469d110c000,0x3a606148712a880,0xa1c704c8f334a0,0x21a082a8723b840,0x21dc82a83234000,0x11da61a83144000,0x188a8234d00a800,0x214230410e128e0,0x18209104aa234e0],[12875,16839,8899,16831,18,704,10,2,46,42,436,1672,1920,184,1808,5,1664,2056,4939,2320,2184,13,1224,2064,8903,21,1092,1792,960,971,1956,33,840,1952,2372,448,5427,25,2340,2208,2332],[]),
(0x42c6431380d306580760a70ffdffffe00000000000,[0x48cb32204709800,0x188e8240332c920,0x4c93b8b323d00,0x11a481953124ce0,0x91a743cb3038c0,0x196464c4933c040,0x4a443d2d34ce0,0x19e064c513148a0,0x19e042c91314520,0x99c743d3323400,0x99c52352f04d00,0x315e83b4910a800,0x4a245240f313860,0x49207448ae1a840,0x39022049131bd20,0x315e83b4930c400,0x19c52352a0bd00,0x1a4e024ca20c8c0,0x3892024cd240c20,0x2892444cc30c000,0x126283c0ca1c8a0,0x116464c48a1c0e0,0x21e9338ed0a880,0x48dc5408930c000,0x10d092c813240e0,0x5262346a2b900,0x116481a9303c480,0x11a70a8cf2b900,0x314270449313460,0x18925245123ccc0,0x48648200533b860,0x812643c733b880],[12875,16839,8899,16831,10,448,2,46,42,180,1664,184,1920,5,1828,2056,1696,1948,1792,2184,4935,2312,13,1088,1224,1944,2084,1824,2196,836,25,704,971,2332,968,2364,1864,29,584,2104,964,2228,1808,5427],[0x2728c1ee6ad4c4a0e6290620800160055c,0x1928c1ee6ad534a0e629062080016006a3])]

set_option maxRecDepth 9999 in
private def da_19_1 : Ds := [
(0x9f010c72247828e15c06e0ce1ffe0e00000000000,[0x1048e2c8d342400,0x1066114e14cd00,0x2c4f319209521e0,0x100d30c9886a5c0,0x190ab3c5e852600],[12875,16839,8899,16831,18,14,6,2,708,20787,1664,1292,328,9,2340,1536,704,1336,1792,4939,41,21,2188,1212,2060,2304,1932,1096,960,971,816,1224,8907,5423,37],[]),
(0xaf011872247828e15c06e09e1ffd0e00000000000,[0x1066288e14cd00,0x89d301da692180,0x291f31a22951e00,0x89d302586921a0,0x215531a6067a220,0x934ee4b04f0ac00,0x3128938eb0b440,0x29e267a0704cc80,0x73512330530a800,0x214cf1c2678a140,0x2bcca4c07321e20],[12875,16839,8899,16831,18,14,6,2,708,20787,1664,1292,328,1536,9,2304,2188,1792,704,2060,4939,21,2248,824,61,1956,960,1220,971,8907,2364,9391],[]),
(0xab81163231381a619603b0a71ffd4600000000000,[0x1202419cc04cca0,0x4e64b0522cd00,0x196283bc9314120,0x9a483b12e2cc00,0x42461134f303c80,0x2a02303c8c4cc40,0x30dc8388100cc80,0x92464b8b33b400,0x199e74412a2cc40,0x2a587448d303c20,0x9da52490e4cc00,0x25c83b4cb24820,0x95c9348933b000,0x3a6042c4d212c60,0x1a6083bcd12cc40,0x1a6042c4cf14ce0,0x29d893491304020,0x39a252412e1ac40,0x4c7448932b120,0x188e823c134c4a0,0x15a74488c0ad20,0x1220933ceb1a8a0,0x11034cce12b440,0x4254523ccd1ac40,0x10d67241312a8c0,0x19a50ad0e4b080,0x11d451acd044480,0x301133892409460,0x39209344b313860],[12875,16839,8899,16831,10,2,452,20787,1288,1664,200,13,448,5,184,1792,17,2184,1312,4939,2076,1536,2204,1700,2332,964,1940,1820,1084,1696,1928,2068,1816,1568,564,967,808,1212,1952,1304,1680,37,688,5423],[])]

set_option maxRecDepth 9999 in
private def da_20_0 : Ds := [
(0x1ff807fe03ff03ff07fe1ff8ffcffdffffe00000000000,[0x7422a9bd925d1a0,0x62dcf5364088660,0x49d002086535020],[74,70,66,62,58,54,50,46,42,34,30,26,22,18,14,10,6,2],[]),
(0x2000f807c003ff03ff07fe1ff8ffcffdffffe00000000000,[0x3892040c24350a0,0x6ba2a83d7464a60,0x49903394540cc00,0x5242f030f033a60],[12879,16843,1228,34,30,26,22,14,10,6,2,8907,584,2452,66,62,58,54,50,46,42,5447],[]),
(0x8107c021e02f001f007fe1ff8ffcffdffffe00000000000,[0x29d3400468110c0,0x7365163d535d200,0x48467100d42c080,0x73daa84d7195180,0x5242f030f033a60],[12879,16843,16839,1224,8899,26,22,18,972,10,6,2,452,2448,2048,58,54,50,46,42,2176,8907,2084,20815,9407,448,69,65],[]),
(0x8183c018e033800f807fe1ff8ffcffdffffe00000000000,[0x639749c24a7c5a0,0x20ca90880735100,0x104e93407444400,0x7b5745399194260,0x222622a4d41c8e0,0x74a2b7b5909d140,0x5242f030f033a60],[12879,16843,16839,1224,34,8899,26,972,18,14,6,2,58,54,50,46,42,2444,2176,20803,320,2368,2200,712,69,2316,5439],[]),
(0x20479041f010f02f003e01b80ffcffdffffe00000000000,[0x189340182821ca0,0x6c23474d6a649e0,0x3147214ce945080,0x63a6b6c6147c940,0x6be5452e1164dc0,0x3993440c4509000,0x3222399c924d0a0,0x21e639250a2c4c0],[12879,16843,16839,8899,20799,1096,22,18,10,6,2,50,46,42,448,2192,1792,2320,844,2080,69,8911,73,13,1864,1212,2048,952,1920,61,5431,16835],[]),
(0x20c39048f014702b8037013c0ffcffdffffe00000000000,[0x6cdd48c1925a9e0,0x214f4304491a000,0x104af24134020c0,0x5b5547c9908ba60,0x63e53735545c220,0x29e6888a491d080,0x214510cce64d060,0x4a0d429c4408c00,0x5be1153a6068580],[12879,16843,16839,8899,20799,1096,18,14,6,2,50,46,42,708,2188,312,1792,2316,316,57,2368,1824,1920,1220,2048,12863,69,844,16835,9399,21,61,12875,2496],[]),
(0x200f9030f0067039804f01f00ffcffdffffe00000000000,[0x6ad8e9c22f55240,0x419343904508c00,0x31424148101d120,0x3a0861cc312d120,0x886023cae450e0,0x6c22e9b174549e0,0x314470cc7045120,0x41c2514c744bcc0,0x5be1153a6068580],[12879,16843,16839,8899,20799,1224,30,22,14,6,2,50,46,42,320,1792,312,2204,2324,2188,584,1804,2048,1092,844,8907,5431,840],[]),
(0x2087900e7034300bc07181780ffcffdffffe00000000000,[0x5b2116be53551c0,0x28cf4310490a000,0x469140ae35100,0x28a6020cd14d0e0,0x6ba6b845927d140,0x80892c0ef35100,0x316044bd140cc00,0x64dc45b5527c220,0x6b1545be4e84660],[12879,16843,16839,8899,20799,1224,18,10,2,50,46,42,708,2192,1800,440,1792,2312,188,2184,2048,2448,2368,2124,1936,17335,1096,1920],[])]

set_option maxRecDepth 9999 in
private def da_20_1 : Ds := [
(0x20b19062700d3032c01d814e0ffcffdffffe00000000000,[0x6adf26423375140,0x48cb42204709800,0x6cdd47c96a8c180,0x6422b6be4e9d140,0x31c25249341c040,0x10ca934c343c880,0x5072c06e35080,0x6c60c7c9535d1c0,0x63574549ee9c220,0x490e81bc540cc00,0x5c54f94dc368980],[12879,16843,16839,8899,20799,968,10,2,50,46,42,1792,192,2184,460,2312,2076,2212,1824,57,840,2064,8911,1920,2072,1228,1952,572,2440,2328,1092,1956,2324,696,5431,1812,712],[]),
(0x87c0418e4247814705700dc0ce0c1dffffe00000000000,[0x214f4304491a000,0x5c9b4541ec8ba60,0x4d414da87a5c0,0x290743c9898a200,0x20e29648eb2aa00,0x1924681e8c2c520],[12879,16843,16839,8899,20799,18,14,704,6,2,42,1548,332,712,1920,1664,2060,1792,312,2188,2316,2432,1216,1100,2236,964,820,12875,5423,49],[]),
(0x8bc0430e4247814705700dc09e0a1dffffe00000000000,[0x88ad24d143a400,0x214f4304491a000,0x5c9b4541ec8ba60,0x28d312328682240,0x88c744c6f05120,0x89d401de66a660,0x5be13645d453640,0x5cd8083dd1549a0,0x8346a5e871e60,0x74d897c1545b640],[12879,16843,16839,8899,20799,18,14,704,6,2,42,1548,332,1920,2084,1988,1664,9,712,1792,49,1208,2060,8911,21,2340,1084,972,1728,9391,1952],[]),
(0x8ae042c6431380d306580760a70a8dffffe00000000000,[0x5c9ac9c5d4541e0,0x20cd42a44809c00,0x19e00119142c520,0x80c724c4f2d120,0x19641120f025120,0x314020c50d1d0e0,0x1a6283c0d22d040,0xa1e5234ee050c0,0x19a452452c150e0,0x53e069b1726ba20,0x5be049b1d153640,0x392664bcb404820],[12879,16843,16839,8899,20799,10,448,2,42,1544,204,456,1920,1664,184,5,13,1828,2312,1808,1936,1792,2056,1560,1688,1216,2332,1944,1088,12855,1684,968,4939,2340,836,1552,560,1824,692,8911,5423,2460],[])]

private def La_10 : List ℕ := mp da_10_0

private def La_11 : List ℕ := mp da_11_0

private def La_12 : List ℕ := mp da_12_0

private def La_13 : List ℕ := mp da_13_0

private def La_14 : List ℕ := mp da_14_0

private def La_15 : List ℕ := mp da_15_0

private def La_16 : List ℕ := mp da_16_0

private def La_17 : List ℕ := mp da_17_0

private def La_18 : List ℕ := mp da_18_0

private def La_19 : List ℕ := mp da_19_0 ++ (mp da_19_1)

private def La_20 : List ℕ := mp da_20_0 ++ (mp da_20_1)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private def La_21 : List ℕ := []

private theorem ca_10 : Cov 10 0 Fa 10 La_10 := cov_base _ _ _

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_10_0 : ∀ p ∈ mp da_10_0, St 10 1 Fa 10 La_11 p :=
  bat_ok (by decide) (by decide) da_10_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_10 : (mp da_10_0) = La_10 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_11 : Cov 10 0 Fa 11 La_11 :=
  step (by decide) (by decide) ca_10 (ea_10 ▸ ga_10_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_11_0 : ∀ p ∈ mp da_11_0, St 10 1 Fa 11 La_12 p :=
  bat_ok (by decide) (by decide) da_11_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_11 : (mp da_11_0) = La_11 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_12 : Cov 10 0 Fa 12 La_12 :=
  step (by decide) (by decide) ca_11 (ea_11 ▸ ga_11_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_12_0 : ∀ p ∈ mp da_12_0, St 10 1 Fa 12 La_13 p :=
  bat_ok (by decide) (by decide) da_12_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_12 : (mp da_12_0) = La_12 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_13 : Cov 10 0 Fa 13 La_13 :=
  step (by decide) (by decide) ca_12 (ea_12 ▸ ga_12_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_13_0 : ∀ p ∈ mp da_13_0, St 10 1 Fa 13 La_14 p :=
  bat_ok (by decide) (by decide) da_13_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_13 : (mp da_13_0) = La_13 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_14 : Cov 10 0 Fa 14 La_14 :=
  step (by decide) (by decide) ca_13 (ea_13 ▸ ga_13_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_14_0 : ∀ p ∈ mp da_14_0, St 10 1 Fa 14 La_15 p :=
  bat_ok (by decide) (by decide) da_14_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_14 : (mp da_14_0) = La_14 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_15 : Cov 10 0 Fa 15 La_15 :=
  step (by decide) (by decide) ca_14 (ea_14 ▸ ga_14_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_15_0 : ∀ p ∈ mp da_15_0, St 10 1 Fa 15 La_16 p :=
  bat_ok (by decide) (by decide) da_15_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_15 : (mp da_15_0) = La_15 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_16 : Cov 10 0 Fa 16 La_16 :=
  step (by decide) (by decide) ca_15 (ea_15 ▸ ga_15_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_16_0 : ∀ p ∈ mp da_16_0, St 10 1 Fa 16 La_17 p :=
  bat_ok (by decide) (by decide) da_16_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_16 : (mp da_16_0) = La_16 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_17 : Cov 10 0 Fa 17 La_17 :=
  step (by decide) (by decide) ca_16 (ea_16 ▸ ga_16_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_17_0 : ∀ p ∈ mp da_17_0, St 10 1 Fa 17 La_18 p :=
  bat_ok (by decide) (by decide) da_17_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_17 : (mp da_17_0) = La_17 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_18 : Cov 10 0 Fa 18 La_18 :=
  step (by decide) (by decide) ca_17 (ea_17 ▸ ga_17_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_18_0 : ∀ p ∈ mp da_18_0, St 10 1 Fa 18 La_19 p :=
  bat_ok (by decide) (by decide) da_18_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_18 : (mp da_18_0) = La_18 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_19 : Cov 10 0 Fa 19 La_19 :=
  step (by decide) (by decide) ca_18 (ea_18 ▸ ga_18_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_19_0 : ∀ p ∈ mp da_19_0 ++ (mp da_19_1), St 10 1 Fa 19 La_20 p :=
  st_append (bat_ok (by decide) (by decide) da_19_0 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_19_1 (by decide +kernel))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_19 : (mp da_19_0 ++ (mp da_19_1)) = La_19 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_20 : Cov 10 0 Fa 20 La_20 :=
  step (by decide) (by decide) ca_19 (ea_19 ▸ ga_19_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ga_20_0 : ∀ p ∈ mp da_20_0 ++ (mp da_20_1), St 10 1 Fa 20 La_21 p :=
  st_append (bat_ok (by decide) (by decide) da_20_0 (by decide +kernel))
    (bat_ok (by decide) (by decide) da_20_1 (by decide +kernel))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ea_20 : (mp da_20_0 ++ (mp da_20_1)) = La_20 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem ca_21 : Cov 10 0 Fa 21 La_21 :=
  step (by decide) (by decide) ca_20 (ea_20 ▸ ga_20_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem xa (C : SimpleGraph (Fin 21)) (ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False)
    (av : ∀ c ∈ Fa, ¬ Fit c C) : ¬ Fit (10, 0) C :=
  elim (b := 9) (B := 0) (F := Fa) (D := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide) ca_21 (by decide +kernel) C ht av



private def Fb : List (ℕ × ℕ) := [(11, 2286572151)]

set_option maxRecDepth 9999 in
private def db_9_0 : Ds := [
(0,[],[1,5,9,13,17,21,25,29,33],[0x4a0e629062080000001ff])]

set_option maxRecDepth 9999 in
private def db_10_0 : Ds := [
(0x1ff000000000,[],[1,30,26,22,18,14,10,6,2,33],[0xa4a0e629062080000001ff,0xa4a0e62906208000200200,0xa49cc520c4102000400201,0xa498a41882041c00600203,0xa494831040839800800207,0xa490620810731400a0020f,0x9520e62906208000a0021f,0x9520e6290620800080023f,0x9520e6290620800060027f,0x9520e629062080004002ff,0x9520e629062080002003ff])]

set_option maxRecDepth 9999 in
private def db_11_0 : Ds := [
(0x3ffff000000000,[0x20c2241d46480a0],[38,2,6,10,14,18,22,26,30,33,5291,41],[0x16a4a0e629062080000001ff,0x16a49cc520c4102000200201,0x16a498a41882041c00600203,0x16a494831040839800800207,0x16a490620810731400a0020f,0x12a5a0e62906208000a0021f,0x12a5a0e6290620800080023f,0x12a5a0e6290620800060027f,0x12a5a0e629062080002002ff,0x16a4a0e62906208000400600,0x16a49cc520c4102000e00601,0x16a498a41882041c00c00603,0x16a494831040839801000607,0x16a49062081073140120060f]),
(0x401ff000000000,[0x41cc12806a58880,0x52628d0722840],[299,33,30,1064,26,22,18,14,10,6,2],[0x14b4a0e629062080004005ff]),
(0x600ff000000000,[0x80e930ca452040,0x808311caa32160],[427,29,26,936,22,18,14,10,6,2,33,4395,5287],[0x14b4a0e62906208000e004ff]),
(0x7007f000000000,[0x52628d0722840,0x98850086a3a160],[555,25,22,808,18,14,10,6,2,1280,5159,30,33,1060],[0x14b4a0e62906208000c0047f]),
(0x7803f000000000,[0x2904141d6650c00,0x52628d0722840],[683,1,30,26,1060,33,1176,680,18,14,21,10,6,2],[0x14b4a0e6290620800100043f]),
(0x7c01f000000000,[0x52628d0722840,0x1002329d4659100],[30,26,22,33,1060,1172,811,17,14,552,10,6,2,4779],[0x14b4a0e6290620800120041f])]

set_option maxRecDepth 9999 in
private def db_12_0 : Ds := [
(0xffbffff000000000,[0x20c2241d46480a0],[42,38,2,6,10,14,18,22,26,30,33,45,1316],[0x316a4a0e629062080000001ff,0x314959cc520c4102000200201,0x3149598a41882041c00600203,0x3149594831040839800800207,0x3149590620810731400c0020f,0x2d49620e62906208000c0021f,0x2d49620e6290620800080023f,0x2d49620e6290620800060027f,0x2d49620e629062080002002ff,0x316a49cc520c4102000400601,0x316a498a41882041c00e00603,0x316a494831040839801000607,0x316a49062081073140120060f,0x316a4a0e62906208000a00e00,0x316a49cc520c4102001400e01,0x316a498a41882041c01600e03,0x316a494831040839801800e07,0x316a490620810731401a00e0f]),
(0x1803feff000000000,[0x31488188e162c00,0x180a11110a39960,0x38804314235b100],[431,2,6,10,14,18,22,26,940,29,1184,1448,9259,1408],[0x298b4a0e629062080004008ff]),
(0x3003ffff000000000,[0x398a41890162c00,0x48b3a062498a0],[431,38,30,26,22,18,14,10,6,2,33],[0x2d8a4a0e62906208000a009ff]),
(0x1c03fe7f000000000,[0x2906b388c162000,0xc4121568518e0,0x31488588e160c00],[559,2,6,10,14,18,22,812,25,30,1180,1060,5291],[0x298b4a0e62906208000e0087f]),
(0x1e03fe3f000000000,[0x188a431d6160100,0x290e31058b41800,0x1882041d6651480],[4655,2,6,10,14,18,21,684,30,26,1176,1060,687,5291],[0x298b4a0e6290620800100083f]),
(0x1f03fe1f000000000,[0x204433a165600c0,0x41cc51898149000,0x20c470818642ca0,0x3240509c6222d00],[30,26,22,14,10,6,2,17,556,1408,1172,4783,1060,815,8871,45],[0x316a4948341cc208001c00427,0x298b4a0e6290620800120081f]),
(0x3c00fe7f000000000,[0x184a0608eb41880,0x3240509c6222d00],[4655,30,22,18,14,10,6,2,25,38,1060,33,1308,812,687],[0x2d8a4a0e6290620800160087f]),
(0x3801feff000000000,[0x3148b188e162000,0x3240509c6222d00],[559,38,1060,1312,33,29,26,940,22,18,14,10,6,2],[0x2d8a4a0e629062080014008ff]),
(0x3e007e3f000000000,[0x2904141d8658c00,0x3240509c6222d00],[38,25,30,1060,33,1308,815,1,26,6,10,14,18,21,684,2,4783,5035],[0x2d8a4a0e6290620800180083f]),
(0x3f003e1f000000000,[0x41ca620d2250020,0x20c2241d86580a0],[38,21,30,26,1060,33,1304,14,10,6,2,17,556,943,4907],[0x2d8a4a0e62906208001a0081f])]

set_option maxRecDepth 9999 in
private def db_13_0 : Ds := [
(0x7fcffbffff000000000,[0x20c2241d46480a0],[46,42,38,2,6,10,14,18,22,26,30,33,49,5299],[0x6b16a4a0e629062080000001ff,0x6ad4961cc520c4102000200201,0x6ad49618a41882041c00600203,0x6ad49614831040839800800207,0x6ad49610620810731400a0020f,0x62d496a0e62906208000a0021f,0x62d496a0e6290620800080023f,0x62d496a0e6290620800060027f,0x62d496a0e629062080002002ff,0x6a92c59cc520c4102000400601,0x6b16a498a41882041c00e00603,0x6b16a494831040839801000607,0x6b16a49062081073140120060f,0x6b16a49cc520c4102000c00e01,0x6b16a498a41882041c01400e03,0x6b16a494831040839801600e07,0x6b16a490620810731401800e0f,0x6b16a4a0e62906208001a01e00,0x6b16a49cc520c4102001c01e01,0x6b16a498a41882041c01e01e03,0x6b16a494831040839802001e07,0x6b16a490620810731402201e0f]),
(0x24007fbffff000000000,[0x39883104a06b100,0x188012998449d00],[435,38,1328,1068,26,22,18,14,10,6,2,29],[0x6356a4a0e629062080004010ff]),
(0x1c00ff9feff000000000,[0x20cc201ca86b020,0x180223218459ca0,0x21903104ec680a0],[4531,26,22,18,14,10,6,2,38,1060,1312,29,944,563,5295],[0x5b58a4a0e62906208000c010ff]),
(0x26003fbffff000000000,[0x20c41300a86b0e0,0x310a8604e068860,0xc2c394864a040],[4531,30,1068,1436,22,18,14,10,6,2,25,816,38,563,5291],[0x5352c5a0e62906208000e0107f]),
(0x27001fbffff000000000,[0x19504008ec69820,0x2904141da660c00,0x1882041d8649480],[4659,30,26,1068,1432,18,14,10,6,2,688,21,691,38,5291],[0x5352c5a0e6290620800100103f]),
(0x3800ffbffff000000000,[0x398a4189016b000,0x3081394664a040],[4531,30,26,22,18,14,10,6,2,38,33,42,563],[0x6356a4a0e62906208001a011ff]),
(0x27800fbffff000000000,[0x184823998568100,0x41cc5189a159000,0x20c47081a6430a0,0x6110b0082931d40],[38,30,26,22,14,10,6,2,4787,560,1428,33,1536,1068,819,8879,5291,8755],[0x6b16a4948341cc208002400227,0x5352c5a0e6290620800120101f]),
(0x1e00ff8fe7f000000000,[0x3146c388816a000,0x180223a184598a0,0x31488608e168c00],[4659,30,22,18,14,10,6,2,38,1060,1308,33,816,25,691,5295],[0x5b58a4a0e6290620800140107f]),
(0x1f00ff87e3f000000000,[0x290623998168100,0x290e3105ac41800,0x1882041d8659480,0x29067105a643000],[38,30,26,18,14,10,6,2,1060,4787,1304,33,688,21,8755,819,5295],[0x5b58a4a0e6290620800160103f]),
(0x1f80ff83e1f000000000,[0x41ca620d2250020,0x10c243a185680c0,0x41cc5189a151000,0x18887005a6430a0,0x398a80812352c40,0x1040520d68330e0,0x880332185590e0,0x418e5191414b440],[38,2,6,10,14,17,30,26,22,1300,4915,560,33,1324,947],[0x5b58a4a0e6290620800180101f]),
(0x3c007f9feff000000000,[0x30c242880d620e0,0x6110b0082931d40],[4659,26,22,18,14,10,6,2,42,38,29,1060,1440,33,944,691],[0x6356a4a0e62906208001c010ff]),
(0x3e003f8fe7f000000000,[0x298433858069100,0x6110b0082931d40],[42,38,30,33,1060,1436,4787,25,22,18,14,10,6,2,816,819],[0x6356a4a0e62906208001e0107f]),
(0x3f001f87e3f000000000,[0x2906241d8668400,0x228283980560960],[42,38,25,30,1060,33,1436,18,14,10,6,2,21,4915,688,947,5039],[0x6356a4a0e6290620800200103f]),
(0x3f800f83e1f000000000,[0x41ca620d2250020,0x204403958668d00],[42,38,21,30,26,1060,33,1432,14,10,6,2,17,45,560,1075,4911],[0x6356a4a0e6290620800220101f]),
(0x141d9c1f0c7000000000,[0x39822415a458060,0x39885409a160c00,0x525073088128c00,0x194e4120cd60400],[26,18,14,6,2,4787,688,1280,9,300,21,8751,1164,33,29,940,1560,1408,815,1184,4783],[])]

set_option maxRecDepth 9999 in
private def db_14_0 : Ds := [
(0x7fc7fcffbffff000000000,[0x20c2241d46480a0],[50,46,42,38,2,6,10,14,18,22,26,30,33,53,5303],[0xe6b16a4a0e629062080000001ff,0xe62d4969cc520c4102000400201,0xe62d49698a41882041c00600203,0xe62d49694831040839800800207,0xe62d49690620810731400a0020f,0xd62d49720e62906208000a0021f,0xd62d49720e6290620800080023f,0xd62d49720e6290620800060027f,0xd62d49720e629062080004002ff,0xe5a92d61cc520c4102000200601,0xe5a92d618a41882041c00e00603,0xe5a92d614831040839801000607,0xe5a92d61062081073140120060f,0xe6b16a49cc520c4102000c00e01,0xe6b16a498a41882041c01400e03,0xe6b16a494831040839801600e07,0xe6b16a490620810731401800e0f,0xe6b16a49cc520c4102001a01e01,0xe6b16a498a41882041c01c01e03,0xe6b16a494831040839801e01e07,0xe6b16a490620810731402001e0f,0xe6b16a4a0e62906208002203e00,0xe6b16a49cc520c4102002403e01,0xe6b16a498a41882041c02603e03,0xe6b16a494831040839802803e07,0xe6b16a490620810731402a03e0f]),
(0x44003fcffbffff000000000,[0x31062384a073500,0x1006131da849480,0x290c80046773440],[4407,26,22,18,14,10,6,2,948,1568,42,38,29,439,9263],[0xd7316a4a0e629062080002020ff]),
(0x64003fc7fbffff000000000,[0x31062384a073500,0x1006131da849480,0x290c80046773440],[4535,26,22,18,14,10,6,2,46,1068,1568,948,29,38,567,5291],[0xb7292d620e62906208000c020ff]),
(0x46001fcffbffff000000000,[0x290c80046773440,0x1880131da849480,0x304430350e390a0],[4535,30,1072,1564,22,18,14,10,6,2,820,25,42,38,1700,567,5295],[0xd7316a4a0e62906208000e0207f]),
(0x47000fcffbffff000000000,[0x290676890133800,0x194c40050d71c40,0x1882041da649480,0x1140441dc668c20],[4663,2,6,10,14,18,692,1568,26,42,38,30,1560,21,1456,8631,695],[0xd7316a4a0e6290620800100203f]),
(0x478007cffbffff000000000,[0x8c82299a770100,0x41cc5189c161000,0x18820299a749100,0x20c47081c6434a0],[8759,30,26,22,1072,1556,14,10,6,2,42,38,33,564,823,1668,4791,5295],[0xe6b1495948341cc208002c00227,0xd7316a4a0e6290620800120201f]),
(0x3c007fc7f9feff000000000,[0x190e6004a873440,0x1006d41827610a0],[4663,2,6,10,14,18,22,26,1588,1068,29,1064,1060,695],[0xc7356a4a0e62906208001a020ff]),
(0x1e007fcff8fe7f000000000,[0x3146d3888172000,0x18022419a759480,0x314876850270060],[4663,2,6,10,14,18,22,30,46,38,1060,1308,820,25,695,5299],[0xb7358a4a0e6290620800140207f]),
(0x1f007fcff87e3f000000000,[0x21443321a1700e0,0x28d04088ed71800,0x1882041da659480],[8759,30,26,1176,1060,18,14,10,6,2,46,33,38,1588,823,692,1312,21,4791],[0xb7358a4a0e6290620800160203f]),
(0x1f807fcff83e1f000000000,[0x41ca620d2250020,0x10c24395a8700c0,0x41cc5189c151000,0x20c47081c6434a0,0x8c4031da559100,0x39905191404b840,0x398a80812352c40,0x1040520d68334e0],[46,2,6,10,14,38,30,26,22,1300,33,4919,564,8875,951,17],[0xb7358a4a0e6290620800180201f]),
(0x3e007fc3f8fe7f000000000,[0x194460048773500,0x10061419a7610a0,0x3146d3888172000,0x20cc7080a873440],[8759,30,22,18,14,10,6,2,42,38,1060,1436,33,823,820,25,5299],[0xc7356a4a0e62906208001c0207f]),
(0x3f007fc1f87e3f000000000,[0x21443321a1700e0,0x194e40810d71840,0x82341da5610c0,0x10406291883b460],[42,38,30,26,1060,33,1432,8887,18,14,10,6,2,4919,692,21,951,5299],[0xc7356a4a0e62906208001e0203f]),
(0x3f807fc0f83e1f000000000,[0x41ca620d2250020,0x10c24395a8700c0,0x41cc5189c149000,0x20c47081c6434a0,0x10023419a7610a0,0x398a80812353040,0x1040520d88334e0,0x399051916253820],[42,38,8879,30,26,22,1060,33,14,10,6,2,1428,45,4911,17,564,1079],[0xc7356a4a0e6290620800200201f]),
(0x78007fcffbffff000000000,[0x21905100e173460,0x10c0432027495a0],[4663,2,6,10,14,18,22,26,30,38,42,33,46,695],[0xd7316a4a0e629062080022021ff]),
(0x7c003fc7f9feff000000000,[0x190e6004a873440,0x3902b6144668120],[8759,26,22,18,14,10,6,2,46,42,38,1060,1568,823,29,948,4791,33],[0xd7316a4a0e629062080024020ff]),
(0x7e001fc3f8fe7f000000000,[0x194460048773500,0x10028690e648ca0],[46,42,38,30,33,1060,1564,8887,22,18,14,10,6,2,25,951],[0xd7316a4a0e6290620800260207f]),
(0x7f000fc1f87e3f000000000,[0x21443321a1700e0,0x104e02912d41860],[46,42,38,30,26,33,1060,1560,9015,18,14,10,6,2,21,692,1079],[0xd7316a4a0e6290620800280203f]),
(0x7f8007c0f83e1f000000000,[0x41ca620d2250020,0x20c2241dc6680a0],[46,42,38,8883,33,30,1060,26,22,1556,14,10,6,2,17,49,1207,564],[0xd7316a4a0e62906208002a0201f]),
(0xc1e4e063bfef8000000000,[0x388014158471860,0x20ce50a1a071840,0x20d05005c7588c0,0x10026291883b860,0x388c11a184700a0,0x3902b6144668120,0x39483409a133800,0x10406415843b860,0x39885409a170c00,0x28c86105a83b800,0x104e4019c82b060,0x398a3409a123800,0x11c25019c343080],[8759,26,18,14,692,6,2,1152,9,4787,304,1420,21,1536,1564,948,1440,1676,823,4791],[0xe6b16a4a0a4188e101802e004c9])]

set_option maxRecDepth 9999 in
private def db_15_0 : Ds := [
(0xff87fc7fcffbffff000000000,[0x20c2241d46480a0],[54,50,46,42,38,2,6,10,14,18,22,26,30,33,57,5307],[0x1ee6b16a4a0e629062080000001ff,0x1ed62d4971cc520c4102000200201,0x1ed62d49718a41882041c00400203,0x1ed62d49714831040839800600207,0x1ed62d4971062081073140080020f,0x1cd62d497a0e6290620800080021f,0x1cd62d497a0e6290620800060023f,0x1cd62d497a0e6290620800040027f,0x1cd62d497a0e629062080002002ff,0x1ec5a92e69cc520c4102000c00601,0x1ec5a92e698a41882041c00e00603,0x1ec5a92e694831040839801000607,0x1ec5a92e69062081073140120060f,0x1eb525cd61cc520c4102000a00e01,0x1ee6b16a498a41882041c01400e03,0x1ee6b16a494831040839801600e07,0x1ee6b16a490620810731401800e0f,0x1ee6b16a49cc520c4102001a01e01,0x1ee6b16a498a41882041c01c01e03,0x1ee6b16a494831040839801e01e07,0x1ee6b16a490620810731402001e0f,0x1ee6b16a49cc520c4102002203e01,0x1ee6b16a498a41882041c02403e03,0x1ee6b16a494831040839802603e07,0x1ee6b16a490620810731402803e0f,0x1ee6b16a4a0e62906208002a07e00,0x1ee6b16a49cc520c4102002c07e01,0x1ee6b16a498a41882041c02e07e03,0x1ee6b16a494831040839803007e07,0x1ee6b16a490620810731403207e0f]),
(0x188003fc3fcffbffff000000000,[0x3148e188e17a000,0x80432a1c449cc0,0x31488188e17b800],[4539,26,22,18,14,10,6,2,50,1072,1696,42,38,952,29,571,5295],[0x1cf6b16a4a0e62906208000a040ff]),
(0x108003fc7fcffbffff000000000,[0x19c041142f720c0,0x80432a1c449cc0,0x38ca8704c079040],[4411,2,6,10,14,18,22,26,952,1696,46,42,38,29,443,9267],[0x1cf6b16a4a0e62906208000c040ff]),
(0x10c001fc7fcffbffff000000000,[0x29868008817b8e0,0x80433a1c4494c0,0x118a400c2f41dc0],[4539,30,1076,1692,22,18,14,10,6,2,824,46,42,38,25,1828,571,5299],[0x1cf6b16a4a0e62906208000e0407f]),
(0x10e000fc7fcffbffff000000000,[0x214e31010e79820,0x21462321c778400,0x1882041dc649480],[8635,30,26,1076,1688,18,14,10,6,2,46,42,38,699,696,21,1796,5299],[0x1cf6b16a4a0e6290620800100403f]),
(0x10f0007c7fcffbffff000000000,[0x20861299c778100,0x41cc5189e169000,0x8062395c8490c0,0x20c47081e6438a0],[8763,30,26,22,1076,1684,14,10,6,2,46,42,38,1792,568,827,33,4795,5299],[0x1ee6ad496148341cc208003400227,0x1cf6b16a4a0e6290620800120401f]),
(0x78007fc7fc7f9feff000000000,[0x29c83088c07b900,0xc412a1c761880],[8635,26,22,18,14,10,6,2,50,1720,699,1068,1064,29,1060,4667],[0x18f7356a4a0e62906208001a040ff]),
(0x18c001fc1fcffbffff000000000,[0x29868008817b8e0,0x80433a1c4494c0,0x308a33a1c078480],[8635,30,1076,1692,22,18,14,10,6,2,50,42,38,699,824,1072,1828,25,4667,5295],[0x16f525cd620e6290620800140407f]),
(0x18e000fc0fcffbffff000000000,[0x28d04100ee79820,0x21462321c778400,0x1882041dc649480],[8763,30,26,1076,1688,18,14,10,6,2,50,42,38,827,696,33,1072,21,4795,5295],[0x16f525cd620e6290620800160403f]),
(0x18f0007c07cffbffff000000000,[0x20861299c778100,0x41ca620d8268020,0x41cc5189e161000,0x31d0520da163c40,0x20c47081e6438a0,0x886029dc649100,0x398a8081836a440,0x1040520d28338e0],[50,8887,30,26,22,1072,14,10,6,2,1792,42,38,1684,33,4923,568,955,17],[0x16f525cd620e6290620800180401f]),
(0x7c007fc7fc3f8fe7f000000000,[0x3146e388817a000,0x8043411c7614c0,0x31488708e178c00],[8763,30,22,18,14,10,6,2,50,42,38,1060,1436,827,824,25,4795,5303],[0x18f7356a4a0e62906208001c0407f]),
(0x7e007fc7fc1f87e3f000000000,[0x2906241dc678400,0x19504100ee79820,0x1844041dc5610c0,0x10406291883b860],[50,42,38,30,26,1060,8891,1432,33,18,14,10,6,2,696,4923,21,955,5303],[0x18f7356a4a0e62906208001e0403f]),
(0x7f007fc7fc0f83e1f000000000,[0x41ca620d2250020,0x31d05191405bc20,0x90432a1c7780c0,0x41cc5189e149000,0x20c47081e6438a0,0x398a80812353040,0x1040520d88338e0,0x1882041d8671480],[50,42,38,8879,30,26,22,1060,14,10,6,2,33,1428,45,4911,17,57,568,1083],[0x18f7356a4a0e6290620800200401f]),
(0xf8007fc3fc7f9feff000000000,[0x3148e188e17a000,0x900510dc83b4c0,0x31488188e17b800],[8763,26,22,18,14,10,6,2,46,42,38,1060,1568,827,952,29,4795,5303],[0x1af7316a4a0e629062080022040ff]),
(0xfc007fc1fc3f8fe7f000000000,[0x3146e388817a000,0x18022419c769480,0x21868704e2780a0],[46,42,38,30,1060,12859,1564,33,22,18,14,10,6,2,4923,824,25,955,5303],[0x1af7316a4a0e6290620800240407f]),
(0xfe007fc0fc1f87e3f000000000,[0x2906241dc678400,0x104e02912e41860,0x10c20399c469500,0x21503004ee79840,0x10406291a83b860],[46,42,38,30,26,1060,33,1560,12987,18,14,10,6,2,21,696,1083],[0x1af7316a4a0e6290620800260403f]),
(0xff007fc07c0f83e1f000000000,[0x41ca620d2250020,0x90432a1c7780c0,0x41ca64a88b03d80,0x20c47081e6438a0,0x8c40321c7690a0,0x41cc520d6153c40,0x398a84ac2a23580,0x1040520da8338e0],[46,42,38,8883,30,26,22,1060,33,14,10,6,2,1556,49,4915,17,568,1211],[0x1af7316a4a0e6290620800280401f]),
(0x1f0007fc7fcffbffff000000000,[0x21d06184ae78800,0xc8241c2e498a0],[8763,30,26,22,18,14,10,6,2,50,46,42,38,33,827],[0x1cf6b16a4a0e62906208002a041ff]),
(0x1f8003fc3fc7f9feff000000000,[0x3148e188e17a000,0x328e26b92122c00],[50,46,42,38,26,22,18,14,10,6,2,33,1060,1696,4923,29,952,955],[0x1cf6b16a4a0e62906208002c040ff]),
(0x1fc001fc1fc3f8fe7f000000000,[0x3146e388817a000,0x10d00098ee49480],[50,46,42,38,30,33,1060,1692,12987,22,18,14,10,6,2,25,824,5051,1083],[0x1cf6b16a4a0e62906208002e0407f]),
(0x1fe000fc0fc1f87e3f000000000,[0xa0061952251c80,0x2906241dc678400,0x104e02912e41860],[50,46,42,38,30,26,33,1060,1688,18,14,10,6,2,21,1079,696],[0x1cf6b16a4a0e6290620800300403f]),
(0x1ff0007c07c0f83e1f000000000,[0x41ca620d2250020,0x18081315c778900],[50,46,42,38,12855,33,30,1060,26,22,1684,4919,14,10,6,2,17,53,951,568],[0x1cf6b16a4a0e6290620800320401f]),
(0x483c4e031c7c3ffff000000000,[0x39885409c178c00,0x80e22a1a379880,0x290e3104cf72000,0x39483105c833c00,0x304471a1a578080,0x10026291a83bc60,0x39464409c179800,0x328e26b92122c00,0x28c86105c83bc00,0x104e8019e32b480,0x39483409c133c00,0x398412a1a403c60],[8763,8759,26,18,14,6,2,696,1408,38,308,1548,21,1816,4795,9,1688,17195,53,12731,823,952,57,4791],[0x1ee6b16a4a0a4188e1018036002c9]),
(0x2780d0e63039a1ebc000000000,[0x90051a18779840,0x38c48291617b400,0x525073088128c00,0x10503391c6780a0,0x39464419e168800],[8763,8759,18,10,2,12723,688,1416,13,440,21,1296,5,436,4787,25,29,33,176,1152,1680,1792,1440,1436,1080,1552,1536,948,827],[])]

set_option maxRecDepth 9999 in
private def db_16_0 : Ds := [
(0x3fe0ff87fc7fcffbffff000000000,[0x20c2241d46480a0,0x6b14b189e172400],[58,54,50,46,42,38,30,26,22,18,14,10,6,2,33,61,5311],[0x41ee6b16a4a0e629062080000001ff,0x41cd62d4979cc520c4102000400201,0x41cd62d49798a41882041c00800203,0x41cd62d49794831040839800a00207,0x41cd62d49790620810731400c0020f,0x3dcd62d49820e62906208000c0021f,0x3dcd62d49820e62906208000a0023f,0x3dcd62d49820e6290620800080027f,0x3dcd62d49820e629062080004002ff,0x41ac5a92f71cc520c4102000200601,0x41ac5a92f718a41882041c00600603,0x41ac5a92f714831040839800e00607,0x41ac5a92f71062081073140100060f,0x418b525ee69cc520c4102001200e01,0x418b525ee698a41882041c01400e03,0x418b525ee694831040839801600e07,0x418b525ee690620810731401800e0f,0x41ee6b16a49cc520c4102001a01e01,0x41ee6b16a498a41882041c01c01e03,0x41ee6b16a494831040839801e01e07,0x41ee6b16a490620810731402001e0f,0x41ee6b16a49cc520c4102002203e01,0x41ee6b16a498a41882041c02403e03,0x41ee6b16a494831040839802603e07,0x41ee6b16a49cc520c4102002807e01,0x41ee6b16a498a41882041c02a07e03,0x41ee6b16a494831040839802c07e07,0x41ee6b16a4a0e62906208002e0fe00,0x41ee6b16a49cc520c410200300fe01,0x41ee6b16a498a41882041c0320fe03,0x41ee6b16a49483104083980340fe07]),
(0x820007f87fc7fcffbffff000000000,[0x31c820806583d00,0x886f218074a0a0,0x310a338901801e0],[4415,2,6,10,14,18,22,26,956,1824,50,46,42,38,29,447,9271],[0x3e0e6b16a4a0e629062080002080ff]),
(0x830003f87fc7fcffbffff000000000,[0x314222201079c60,0x8803419e7490a0,0x30ca77890480020,0x1180522203784e0],[4543,50,46,42,38,30,1080,1820,1724,22,18,14,10,6,2,25,1956,828,575],[0x3e0e6b16a4a0e6290620800060807f]),
(0x838001f87fc7fcffbffff000000000,[0x290677890134000,0x194c41010f81c20,0x1882041de649480,0x48341a0779440],[8639,30,26,1080,1816,18,14,10,6,2,50,46,42,38,703,700,21,4671,5303],[0x3e0e6b16a4a0e62906208000e0803f]),
(0x83c000f87fc7fcffbffff000000000,[0x8c82299e780100,0x41cc518a0171000,0x20c470820643ca0,0x290ee6856f12000],[8767,30,26,22,1080,1812,14,10,6,2,50,46,42,38,1920,1724,831,33,1828,572,4799],[0x41ee62d496948341cc208003600227,0x3e0e6b16a4a0e6290620800100801f]),
(0xe20007f83fc3fcffbffff000000000,[0x31c820806583d00,0x886f218074a0a0,0x31488188e183c00],[8639,26,22,18,14,10,6,2,54,50,1072,1824,703,956,42,38,29,4671,5295],[0x320b525ee6a0e62906208001a080ff]),
(0xc20007f83fc7fcffbffff000000000,[0x31c820806583d00,0x886f218074a0a0,0x310a338901801e0],[4543,54,1076,1824,46,42,38,1596,26,22,18,14,10,6,2,29,575,956],[0x3e0e6b16a4a0e629062080012080ff]),
(0xc30003f81fc7fcffbffff000000000,[0x314222201079c60,0x8803419e7490a0,0x2906f388c182000,0x29904008ef80460],[8639,30,1080,1820,22,18,14,10,6,2,54,46,42,38,703,828,1076,1956,25,5299],[0x3e0e6b16a4a0e6290620800140807f]),
(0xc38001f80fc7fcffbffff000000000,[0x28c4431de180100,0x194e41010f81820,0x1882041de649480],[8767,30,26,1080,1816,18,14,10,6,2,54,1076,700,4799,12987,21,46,42,38,831,1332,33],[0x3e0e6b16a4a0e6290620800160803f]),
(0xc3c000f807c7fcffbffff000000000,[0x20c470820643ca0,0x41ca620da270020,0x8c82299e780100,0x41cc518a0169000,0x320e520dc26c020,0x398a8081a372440,0x1040520d2833ce0,0xc413a1e6490a0],[54,12859,30,26,22,1076,8895,14,10,6,2,46,42,38,1812,17,4927,572,33,1828,959],[0x3e0e6b16a4a0e6290620800180801f]),
(0x1f000ff87fc7fc3f8fe7f000000000,[0x3146f3888182000,0x31488788e180c00,0x18022395e661100],[8767,30,1068,1436,22,18,14,10,6,2,54,50,1852,1064,831,1060,42,38,33,828,25],[0x320f7356a4a0e62906208001c0807f]),
(0x1f800ff87fc7fc1f87e3f000000000,[0x190a2385e8800c0,0x20d05008ef81820,0x1804141de661480,0x10406291883bc60],[54,50,42,38,30,26,1060,12863,1432,18,14,10,6,2,4927,33,700,21,8895,959,5307],[0x320f7356a4a0e62906208001e0803f]),
(0x1fc00ff87fc7fc0f83e1f000000000,[0x41ca620d2250020,0x19022415e7800c0,0x418e5191624c020,0x20c470820643ca0,0x1844041de5610c0,0x398a80812353040,0x1040520d8833ce0],[54,50,42,38,12847,30,26,22,1060,14,10,6,2,1428,45,17,4911,8879,61,572,943,33],[0x320f7356a4a0e6290620800200801f]),
(0x3e000ff87fc3fc7f9feff000000000,[0x3148f188e182000,0x443215e869cc0,0x394680808683c40],[8767,26,22,18,14,10,6,2,54,46,42,38,1060,1568,956,831,29,4799,5307],[0x360f7316a4a0e629062080022080ff]),
(0x3f000ff87fc1fc3f8fe7f000000000,[0x3146f3888182000,0x1046021de569900,0x2146778502800c0],[54,46,42,38,30,1060,12863,1564,22,18,14,10,6,2,4927,828,25,33,959,5307],[0x360f7316a4a0e6290620800240807f]),
(0x3f800ff87fc0fc1f87e3f000000000,[0x190a2385e8800c0,0x104e02912f41860,0x823399e869480,0x21503100ef81820,0x10406291a83bc60],[54,2,6,10,14,18,46,42,38,12979,30,26,1060,33,1560,9023,21,700,1087],[0x360f7316a4a0e6290620800260803f]),
(0x3fc00ff87fc07c0f83e1f000000000,[0x41ca620d2250020,0x41cc55a88c14120,0x19022415e7800c0,0x62d4941dc66c0a0,0x6256a298ed821c0,0x398a80812353440],[54,46,42,38,12851,30,26,22,1060,33,14,10,6,2,1556,49,4915,8883,947,572,17],[]),
(0x7e000ff83fc3fc7f9feff000000000,[0x86133d0449ca0,0x3146708880821e0,0x861221e571cc0],[50,46,42,38,26,22,18,14,10,6,2,29,959,5307],[0x3a0f6b16a4a0e629062080028080ff]),
(0x7f000ff81fc1fc3f8fe7f000000000,[0x1002778d06490a0,0x3146f3888182000,0x10c20411e7718a0,0x28cc77810480820],[50,46,42,38,30,1060,22,18,14,10,6,2,1692,25,828,1087,61],[0x3a0f6b16a4a0e62906208002a0807f]),
(0x7f800ff80fc0fc1f87e3f000000000,[0x190a2385e8800c0,0x104e02912f41860,0x823399e471500,0x19105004ef81840,0x10406291c83bc60],[50,46,42,38,12983,30,26,1060,33,18,14,10,6,2,1688,21,700,1215],[0x3a0f6b16a4a0e62906208002c0803f]),
(0x7fc00ff807c07c0f83e1f000000000,[0x41ca620d2250020,0x5312b3a1a5740c0,0x10483399e580100,0x5a58a2990e81da0],[50,46,42,38,12855,30,26,22,1060,33,14,10,6,2,1684,53,951,4919,572,17],[]),
(0xfc000ff87fc7fcffbffff000000000,[0x218e810caf80020,0x180243bc454a0c0],[54,50,46,42,38,30,26,22,18,14,10,6,2,33,959],[0x3e0e6b16a4a0e62906208002e081ff]),
(0xfe0007f83fc3fc7f9feff000000000,[0x3146708880821e0,0x8613bd04498a0],[54,50,46,42,38,26,22,18,14,10,6,2,33,1060,1824,9023,29,1087],[0x3e0e6b16a4a0e629062080030080ff]),
(0xff0003f81fc1fc3f8fe7f000000000,[0x3146f3888182000,0x1002778d06490a0],[54,50,46,42,38,30,33,1060,1820,17087,22,18,14,10,6,2,25,828,1215],[0x3e0e6b16a4a0e6290620800320807f]),
(0xff8001f80fc0fc1f87e3f000000000,[0x49cca6b82b02180,0x190a2385e8800c0,0x104e02912f41860],[54,50,46,42,38,16955,33,30,1060,26,1816,18,14,10,6,2,21,1083,700],[0x3e0e6b16a4a0e6290620800340803f]),
(0xffc000f807c07c0f83e1f000000000,[0x5a98e29da9820c0,0x8044415e680ce0,0x290ee6856f12000],[54,50,46,42,38,12859,33,30,1060,26,22,1812,4923,25279,572,14,10,8891,6,2],[]),
(0x220f09c031c3e0ffbffff000000000,[0x4e228dc881880,0x39464409e181800,0x104e0290d072060,0x4148309a00688e0,0x11c26291c380100,0x39483409e134000,0x10026291c83c060,0x214c7009e180d00,0x290ee6856f12000,0x28c86105e83c000,0x388253020443860,0x29c83089e034100,0x398a3409e124000],[8767,12731,26,952,12855,18,14,6,2,42,38,1536,700,9,1676,4795,312,21,1932,1792,831,9263,61,8763,4799,1076],[0x41ee6b1495a0a4188e1018038002c9]),
(0x5e04a1c6301cc5e3ff0f000000000,[0x1025189a8818e0,0x18440219e5820e0,0x28883301c881c20,0x40c2229de604080,0x28ce2305c824000,0x38c482918183800,0x314232020743440,0x28ce4305c080900,0x304a0121a3810e0,0x90c510da780100,0x4002321de6808a0,0x290ee6856f12000,0x188a7019c881020,0x10c28291e7800c0,0x8c48315e704080,0x8065122063bc80,0x3002438da82c040,0x38864305c82c000,0x20ca2405c63c000,0x288663920143800,0x214c8082021b4e0,0x284073120343440,0x290e2405c61c000,0x304a70120343440,0x1850031de514080,0x38ca620a0143800],[8767,12731,12727,18,10,2,1168,444,696,1408,4795,180,5,21,1544,1664,29,1800,1920,57,13,8763,53,952,1440,61,25,1084,1564,831,820,4799,33],[])]

set_option maxRecDepth 9999 in
private def db_17_0 : Ds := [
(0x1ff03fe0ff87fc7fcffbffff000000000,[0x20c2241d46480a0,0x7356c50a017a400,0x6b14b189e172400],[62,58,54,50,46,42,38,30,26,22,18,14,10,6,2,33,65,5315],[0x8c1ee6b16a4a0e629062080002001ff,0x8bdcd62d4981cc520c4102000600201,0x8bdcd62d49818a41882041c00800203,0x8bdcd62d49814831040839800a00207,0x8bdcd62d49810620810731400c0020f,0x83dcd62d498a0e62906208000c0021f,0x83dcd62d498a0e62906208000a0023f,0x83dcd62d498a0e6290620800080027f,0x83dcd62d498a0e629062080006002ff,0x8b9ac5a93079cc520c4102000000601,0x8b9ac5a930798a41882041c00e00603,0x8b9ac5a930794831040839801000607,0x8b9ac5a93079062081073140120060f,0x8b58b5260f71cc520c4102000400e01,0x8b58b5260f718a41882041c01400e03,0x8b58b5260f714831040839801600e07,0x8b58b5260f710620810731401800e0f,0x8c1ee6b16a49cc520c4102001a01e01,0x8c1ee6b16a498a41882041c01c01e03,0x8c1ee6b16a494831040839801e01e07,0x8c1ee6b16a490620810731402001e0f,0x8c1ee6b16a49cc520c4102002203e01,0x8c1ee6b16a498a41882041c02403e03,0x8c1ee6b16a494831040839802603e07,0x8c1ee6b16a49cc520c4102002807e01,0x8c1ee6b16a498a41882041c02a07e03,0x8c1ee6b16a49cc520c4102002c0fe01,0x8c1ee6b16a498a41882041c02e0fe03,0x8c1ee6b16a4a0e6290620800301fe00,0x8c1ee6b16a49cc520c410200321fe01,0x8c1ee6b16a498a41882041c0341fe03]),
(0xc10001fe07f87fc7fcffbffff000000000,[0x190a6080e28c100,0x886029e0449900],[8515,2,6,10,14,18,22,26,58,1080,1952,960,579,13247,50,46,42,38,29,1336],[0x845ee6b16a4a0e629062080004100ff]),
(0x810001fe0ff87fc7fcffbffff000000000,[0x190a6080e28c100,0x886029e0449900],[4419,54,50,46,42,38,1856,1084,26,22,18,14,10,6,2,29,451],[0x845ee6b16a4a0e629062080000100ff]),
(0xc18000fe03f87fc7fcffbffff000000000,[0x28861311003c600,0x886029e0449900,0x31488808e188c00,0x29070388c18a000],[8643,30,1084,1948,22,18,14,10,6,2,58,50,46,42,38,832,707,1080,2084,25,5303],[0x845ee6b16a4a0e6290620800141007f]),
(0x818000fe0ff87fc7fcffbffff000000000,[0x214c7080628c100,0x886029e0449900,0x29070388c18a000],[8515,2,6,10,14,18,22,832,1952,1948,54,50,46,42,38,579,1852,25],[0x845ee6b16a4a0e62906208000e1007f]),
(0x81c0007e0ff87fc7fcffbffff000000000,[0x20d05080f089840,0x1882041e0649480,0x2904141e2680c00],[8643,30,26,1084,1944,18,14,10,6,2,704,16959,4675,12611,54,50,46,42,21,38,33,707,5307],[0x845ee6b16a4a0e6290620800101003f]),
(0x81e0003e0ff87fc7fcffbffff000000000,[0x1904141a05880e0,0x41cc518a2179000,0x20c4708226440a0,0x681268158219d40],[12739,12863,576,14,10,6,2,30,26,22,54,50,46,42,38,1940,2048,835,1852,4803,33,1084,8771,8895],[0x8c1ed62d497148341cc208003600227,0x845ee6b16a4a0e6290620800121001f]),
(0xc1c0007e01f87fc7fcffbffff000000000,[0x214e30051089840,0x2144331e0888020,0x1882041e0649480],[12739,30,26,1084,1944,18,14,10,6,2,58,50,46,42,38,4803,704,16959,33,21,1080,835,5303],[0x845ee6b16a4a0e6290620800161003f]),
(0xc1e0003e00f87fc7fcffbffff000000000,[0x41ca620dc278020,0x3990520de074440,0x1904141a05880e0,0x41cc518a2179000,0x20c4708226440a0,0x398a8081c37a440,0x1040520d28340e0,0x1882041d2681480],[12867,30,26,22,1084,1940,14,10,6,2,58,50,46,42,38,61,4931,33,8895,576,963,65,17],[0x845ee6b16a4a0e6290620800181001f]),
(0xe10001fe07f83fc7fcffbffff000000000,[0x190a6080e28c100,0x886029e0449900],[8643,26,22,18,14,10,6,2,58,54,1076,1952,960,707,46,42,38,29,4675,5299],[0x6456a4c1ee6a0e62906208001a100ff]),
(0xe18000fe03f81fc7fcffbffff000000000,[0x198850810289e00,0x886029e0449900,0x118833862081500],[12739,30,1084,1948,22,18,14,10,6,2,58,54,46,42,38,4803,1076,832,2084,25,33,835,5299],[0x6456a4c1ee6a0e62906208001c1007f]),
(0xe1c0007e01f80fc7fcffbffff000000000,[0x214e30051089840,0x2144331e0888020,0x88a041c8d80cc0,0x104603a20649480,0x10406291283c060],[12867,30,26,1084,1944,18,14,10,6,2,58,54,46,42,38,4931,704,21,963,65],[0x6456a4c1ee6a0e62906208001e1003f]),
(0xe1e0003e00f807c7fcffbffff000000000,[0x41ca620da270020,0x1904141a05880e0,0x41cc520dc27c420,0x20c4708226440a0,0x41cc518a2169000,0x398a8081a372440,0x1040520d28340e0,0x1882041d2681480],[12863,58,54,30,26,22,1076,14,10,6,2,46,42,38,1940,61,17,4927,8895,576,65,959,33],[0x6456a4c1ee6a0e6290620800201001f]),
(0x1f0003fe0ff87fc3fc7f9feff000000000,[0x38c86008a18a200,0x8c50419c5680e0,0x8813220369ca0,0x31488188e18c000],[12739,26,22,18,14,10,6,2,58,54,1984,1072,4803,17203,1068,1064,33,1060,29,8771,835],[0x6c60f7316a4a0e629062080022100ff]),
(0x1f8003fe0ff87fc1fc3f8fe7f000000000,[0x31470388818a000,0x880322207698a0,0x28d04104f0880c0],[12867,30,22,18,14,10,6,2,58,54,46,42,38,1060,1564,4931,832,25,33,963,5311],[0x6c60f7316a4a0e6290620800241007f]),
(0x1fc003fe0ff87fc0fc1f87e3f000000000,[0x2906241e0688400,0x104e02913041860,0xc413960669100,0x28ce40091089820,0x10406291a83c060],[58,54,46,42,38,16947,30,26,1060,18,14,10,6,2,12995,1560,21,704,33,1091],[0x6c60f7316a4a0e6290620800261003f]),
(0x1fe003fe0ff87fc07c0f83e1f000000000,[0x41ca620d2250020,0x41cc54ac8a04580,0x1902229a0788100,0x62d4941dc66c4a0,0x4acaa6b10f399c0,0x5a92c399e8734a0],[12851,46,42,38,58,54,30,26,22,1060,14,10,6,2,49,1556,17,4915,576,8883,947],[]),
(0x3f0003fe0ff83fc3fc7f9feff000000000,[0x38c86008a18a200,0x184023120771500,0x31490188e18a000],[12867,26,22,18,14,10,6,2,58,1984,4931,1076,1072,33,1068,8899,1064,29,1060,963],[0x7460f6b16a4a0e629062080028100ff]),
(0x3f8003fe0ff81fc1fc3f8fe7f000000000,[0x31470388818a000,0x10c2041a05710e0,0x198a8808e088480,0x180823860931500],[58,50,46,42,38,30,1060,16963,1692,22,18,14,10,6,2,9027,33,832,25,1091],[0x7460f6b16a4a0e62906208002a1007f]),
(0x3fc003fe0ff80fc0fc1f87e3f000000000,[0x2906241e0688400,0x104e02913041860,0x8c0241e0671480,0x21503008f089820,0x10406291c83c060,0x62d2a419f1734e0],[58,50,46,42,38,16951,30,26,1060,18,14,10,6,2,33,1688,21,704,1219],[]),
(0x7f0003fe07f83fc3fc7f9feff000000000,[0x1802881444498e0,0x38c86008a18a200,0x86131e08790a0],[54,50,46,42,38,26,22,18,14,10,6,2,29,1091,5311],[0x7c60e6b16a4a0e62906208002c100ff]),
(0x7f8003fe03f81fc1fc3f8fe7f000000000,[0x104078190448ca0,0x31470388818a000,0x1804131e08790a0,0x29068800e2884c0],[54,50,46,42,38,30,1060,22,18,14,10,6,2,1820,25,832,33,1219],[0x7c60e6b16a4a0e62906208002e1007f]),
(0x7fc003fe01f80fc0fc1f87e3f000000000,[0x2906241e0688400,0x104e02913041860,0x72d2c3a151799a0,0x10406291e83c060],[54,50,46,42,38,16955,30,26,1060,33,18,14,10,6,2,1816,704,1083,21],[]),
(0xfe0003fe0ff87fc7fcffbffff000000000,[0x214e8088d088060,0x2002232070494e0],[58,54,50,46,42,38,30,26,22,18,14,10,6,2,33,1091],[0x845ee6b16a4a0e629062080030101ff]),
(0xff0001fe07f83fc3fc7f9feff000000000,[0x1802881444498e0,0x38c86008a18a200],[58,54,50,46,42,38,26,22,18,14,10,6,2,33,1060,1952,29,1219],[0x845ee6b16a4a0e629062080032100ff]),
(0xff8000fe03f81fc1fc3f8fe7f000000000,[0x5a9077300f0a5a0,0x31470388818a000,0xc28808e4494c0],[58,54,50,46,42,38,30,33,1060,1948,22,18,14,10,6,2,25,832,1215],[0x845ee6b16a4a0e6290620800341007f]),
(0xffc0007e01f80fc0fc1f87e3f000000000,[0x49cca7ad0e03580,0x7b4ca62cf1425c0,0x290223a22680060],[58,54,50,46,42,38,16959,33,30,1060,26,1944,18,14,10,6,2,21,61,704],[])]

set_option maxRecDepth 9999 in
private def db_17_1 : Ds := [
(0x2107827006383e07fcffbffff000000000,[0x1182728de888080,0x3946440a0189800,0x190c5004f182040,0x38801415e489860,0x3948340a0134400,0x10026291e83c460,0x681268158219d40,0x28c86106083c400,0x3988540a0188c00,0x104e401a282bc60,0x388253022443c60,0x398a340a0124400],[12739,8767,16827,26,956,18,14,6,2,46,42,38,1804,704,1664,9,1944,4803,316,21,9267,831,2060,61,65,8771,4799],[0x8c1ee6ad49620a4188e1018038002c9]),
(0x8f022870c601cc2f087bffff000000000,[0x28c44301e889c20,0x304a0189c789100,0x1002339a058a080,0x394620a1e624400,0x8085409c789860,0x30408291838b8e0,0x10c203160744480,0x310a1121c788060,0x28867301e889020,0x20ce5419e188800,0x3002438dc82c440,0x40c2229e04880c0,0x4046029207888c0,0x681268158219d40,0x39464005e614500,0x38864305e82c400,0x284c7202281b840,0x1850400a272c0c0,0x314232022743840,0x40c4131604044e0,0x314801a1c70c440,0x50339604144c0,0x948041dc234460,0x40c26102253c080,0x314272022343840,0x38ca620a2143c00],[12739,8767,12731,18,10,2,448,1424,38,696,1672,4803,176,13,1536,25,2056,33,1560,700,5,824,65,57,1808,831,13227,1696,21,1088,4799,956],[])]

set_option maxRecDepth 9999 in
private def db_18_0 : Ds := [
(0x1810000ff01fe0ff87fc7fcffbffff000000000,[0x290c70806294500,0x451298674a080],[8519,2,6,10,14,18,22,26,17219,62,964,2080,1084,583,54,50,46,42,38,29,5307],[0x11941ee6b16a4a0e629062080002200ff]),
(0x1ff01ff03fe0ff87fc7fcffbffff000000000,[0x6b14b8c02f025c0,0x20c2241d46480a0],[66,62,58,54,50,46,42,38,30,26,22,18,14,10,6,2,69,33,5319],[0x128c1ee6b16a4a0e629062080004001ff,0x1283dcd62d4989cc520c4102000600201,0x1283dcd62d49898a41882041c00800203,0x1283dcd62d49894831040839800a00207,0x1283dcd62d49890620810731400c0020f,0x1183dcd62d49920e62906208000c0021f,0x1183dcd62d49920e62906208000a0023f,0x1183dcd62d49920e6290620800080027f,0x1183dcd62d49920e629062080006002ff,0x127b9ac5a93181cc520c4102000e00601,0x127b9ac5a931818a41882041c01000603,0x127b9ac5a931814831040839801200607,0x127b9ac5a93181062081073140140060f,0x127358b5263079cc520c4102000200e01,0x127358b52630798a41882041c01600e03,0x127358b52630794831040839801800e07,0x127358b52630790620810731401a00e0f,0x126b16a4c60f71cc520c4102000001e01,0x126b16a4c60f718a41882041c01c01e03,0x126b16a4c60f714831040839801e01e07,0x126b16a4c60f710620810731402001e0f,0x128c1ee6b16a49cc520c4102002203e01,0x128c1ee6b16a49cc520c4102002407e01,0x128c1ee6b16a49cc520c410200260fe01,0x128c1ee6b16a49cc520c410200281fe01,0x128c1ee6b16a4a0e62906208002a3fe00,0x128c1ee6b16a49cc520c4102002c3fe01]),
(0x1c10000ff01fe07f87fc7fcffbffff000000000,[0x290c70806294500,0x451298674a080],[8647,62,58,1080,2080,50,46,42,38,26,22,18,14,10,6,2,711,29,1732,4679],[0x11941ee6b16a4a0e629062080000200ff]),
(0x1010000ff03fe0ff87fc7fcffbffff000000000,[0x290c70806294500,0x451298674a080],[4423,58,54,50,46,42,38,1988,1088,26,22,18,14,10,6,2,29,455],[0x11941ee6b16a4a0e62906208000e200ff]),
(0x10180007f03fe0ff87fc7fcffbffff000000000,[0x3146808880944e0,0x46241a2749480,0x20c2791402444c0],[8519,30,1088,2076,22,18,14,10,6,2,836,17091,583,38,42,46,50,54,58,25,5311],[0x11941ee6b16a4a0e6290620800102007f]),
(0x101c0003f03fe0ff87fc7fcffbffff000000000,[0x20c4141ca68c800,0x290e31065141800,0x1882041e2649480,0x2904141e4688c00],[8647,16963,708,18,14,10,6,2,30,26,2072,1088,12615,4679,58,54,50,46,42,38,21,5311,33,711],[0x11941ee6b16a4a0e6290620800122003f]),
(0x101e0001f03fe0ff87fc7fcffbffff000000000,[0x204403a0658c8c0,0x41cc518a4181000,0x4432a226490e0,0x1048329e2690100,0x20c4708246444a0],[12743,16835,580,14,10,6,2,30,26,22,58,54,50,46,42,38,2068,2176,1984,839,69,17,8775,4807],[0x128c1cd62d497948341cc208002e00227,0x11941ee6b16a4a0e6290620800142001f]),
(0x18180007f00fe0ff87fc7fcffbffff000000000,[0x3146808880944e0,0x46241a2749480,0x198443962190100],[8647,62,1084,2080,54,50,46,42,38,30,22,18,14,10,6,2,836,711,17091,2212,25,4679,5187,5307],[0x11941ee6b16a4a0e6290620800162007f]),
(0x181c0003f007e0ff87fc7fcffbffff000000000,[0x194e41051191800,0x208653a22690020,0x810228cf179880,0x1882041e2649480],[12743,30,26,1088,2072,18,14,10,6,2,62,4807,708,16963,65,12995,69,21,54,50,46,42,38,839],[0x11941ee6b16a4a0e6290620800182003f]),
(0x181e0001f003e0ff87fc7fcffbffff000000000,[0x41ca620de280020,0x20c0241c32894c0,0x1048329e2690100,0x3a0c5192017c840,0x886039628490c0,0x20c4708246444a0,0x398a8081e382440,0x1040520d28344e0],[12871,16835,62,1084,30,26,22,14,10,6,2,54,50,46,42,38,2068,65,4935,33,69,580,8899,17,967],[0x11941ee6b16a4a0e62906208001a2001f]),
(0x1c180007f00fe03f87fc7fcffbffff000000000,[0x3146808880944e0,0x46241a2749480,0x1944601e2191100],[12743,30,1088,2076,22,18,14,10,6,2,62,58,50,46,42,38,4807,1080,836,2212,25,33,839,5303],[0x11941ee6b16a4a0e62906208001c2007f]),
(0x1c1c0003f007e01f87fc7fcffbffff000000000,[0x194e41051191800,0x80e219111718a0,0x208653a22690020,0x1882041e2649480,0x10406291283c460],[12871,30,26,1088,2072,18,14,10,6,2,62,58,50,46,42,38,4935,708,21,967,69],[0x11941ee6b16a4a0e62906208001e2003f]),
(0x1c1e0001f003e00f87fc7fcffbffff000000000,[0x41ca620dc278020,0x3a0c5191e174800,0x1048329e2690100,0x20c4708246444a0,0x886039628490c0,0x398a8081c37a440,0x1040520d28344e0],[12867,62,58,30,26,22,1080,20935,14,10,6,2,50,46,42,38,2068,65,4931,33,580,8899,17,69,1095],[0x11941ee6b16a4a0e6290620800202001f]),
(0x1f0001ff03fe0ff87fc3fc7f9feff000000000,[0x39483080c294500,0xc22391a8744a0,0x208e10450d29860,0x31488188e194400],[12743,26,22,18,14,10,6,2,62,58,54,17219,46,42,38,1060,1568,4807,29,33,21187,839],[0xd9460f7316a4a0e629062080022200ff]),
(0x1f8001ff03fe0ff87fc1fc3f8fe7f000000000,[0x314713888192000,0x52d8983d0d3c9c0,0x31488888e190c00,0x789067255020580],[12871,30,22,18,14,10,6,2,62,58,54,46,42,38,1060,1564,4935,836,17219,17075,967,8903,25],[]),
(0x1fc001ff03fe0ff87fc0fc1f87e3f000000000,[0x2906241e2690400,0x104e02913141860,0x4ad4c83d0d349c0,0x28d04080f191840],[62,58,54,46,42,38,16947,30,26,1060,18,14,10,6,2,9031,1560,708,1095,12999,21,2228,69],[]),
(0x1fe001ff03fe0ff87fc07c0f83e1f000000000,[0x41ca620d2250020,0x5b14983cee449a0,0x10c2441626900e0,0x31d1262c8919540,0x6254d42e05748e0],[12851,46,42,38,62,58,54,30,26,22,1060,14,10,6,2,49,1556,947,580,4915,17],[]),
(0x3f0001ff03fe0ff83fc3fc7f9feff000000000,[0x31491188e192000,0x184024122571cc0,0x298e32450090820],[12871,26,22,18,14,10,6,2,62,58,2116,50,46,42,38,1060,1696,4935,29,964,33,967],[0xe9460f6b16a4a0e629062080024200ff]),
(0x3f8001ff03fe0ff81fc1fc3f8fe7f000000000,[0x314713888192000,0x880789903490a0,0x62d2d8290e3c9e0,0x1040341227714c0,0x30ca40050291e20],[62,58,50,46,42,38,17079,30,1060,22,18,14,10,6,2,1692,9031,836,25,1095],[]),
(0x3fc001ff03fe0ff80fc0fc1f87e3f000000000,[0x5b12d728f0419e0,0x21503080f191840,0x104e02913141860,0x6a56a31dc883240,0x2906241e2690400],[62,58,50,46,42,38,16951,30,26,1060,18,14,10,6,2,33,1688,21,2116,1223],[]),
(0x7f0001ff03fe07f83fc3fc7f9feff000000000,[0xc413c506490a0,0x290e3080c292220,0x100612a226790e0],[62,54,50,46,42,38,26,22,18,14,10,6,2,29,1095,5315],[0xf9460e6b16a4a0e629062080026200ff])]

set_option maxRecDepth 9999 in
private def db_18_1 : Ds := [
(0x7f8001ff03fe03f81fc1fc3f8fe7f000000000,[0x80478990349480,0x214c30810291e20,0x6354972d0f3ca00,0x314713888192000],[62,2,6,10,14,18,22,54,50,46,42,38,30,1820,2236,836,25,1223],[]),
(0xff0001ff01fe07f83fc3fc7f9feff000000000,[0xc413c506490a0,0x290e3080c292220,0x180413222581c80],[58,54,50,46,42,38,26,22,18,14,10,6,2,29,1223,5315,69],[0x10945ee6b16a4a0e629062080028200ff]),
(0xff8001ff00fe03f81fc1fc3f8fe7f000000000,[0x314713888192000,0x880789103498a0,0x53d8d72568940e0],[58,54,50,46,42,38,21055,30,1060,33,1948,22,18,14,10,6,2,836],[]),
(0x1fe0001ff03fe0ff87fc7fcffbffff000000000,[0x398a41890194400,0xc242a0474c4c0],[62,58,54,50,46,42,38,30,26,22,18,14,10,6,2,33,1223],[0x11941ee6b16a4a0e62906208002a201ff]),
(0x1ff0000ff01fe07f83fc3fc7f9feff000000000,[0xc412450649ca0,0x290e3080c292220],[62,58,54,50,46,42,38,26,22,18,14,10,6,2,33,1060,2080,29],[0x11941ee6b16a4a0e629062080028001ff,0x11941ee6b16a4a0e62906208002c200ff]),
(0x1ff80007f00fe03f81fc1fc3f8fe7f000000000,[0x639ed49e0892960,0x314713888192000,0x789067255020580],[62,58,54,50,46,42,38,21059,33,1072,30,33223,17091,836,22,25027,18,14,10,2080,6],[]),
(0x41078138018e07c07fc7fcffbffff000000000,[0x394831062834800,0x388014160491860,0x194e4088d28a000,0x3946440a2191800,0x11cc50064344080,0x10406416043c860,0x28c86106283c800,0x3082740e04900a0,0x31c851022190d00,0x789067255020580,0x10026292083c860,0x3882801a442c060,0x3948340a2134800],[12743,8771,16831,960,26,18,14,708,6,2,1792,50,46,42,38,1932,4807,21,320,16707,9,9271,33,835,65,8775,4803,1084],[0x128c1ee62d496a0a4188e1018030002c9]),
(0x10f02143831803982f043cffbffff000000000,[0x28c873220190800,0x1040329a2792080,0x90a038de891840,0x1050321e25900c0,0x2982438de290100,0x1802839225908c0,0x38c48291c194000,0x284c419de804840,0x110a301a0891c20,0x388a341a0191000,0x4c540de2910e0,0x4a98f740d169d60,0x3946120a4604100,0x40c2500a4734480,0x188283162704880,0x3002438de82c840,0x88670224534480,0x20ca2406063c800,0x40c4131624048e0,0x2906638a4144000,0x284073124343c40,0x40c2039624148c0,0x290e2406061c800,0x40c26102453c480,0x314272024343c40,0x38ca620a4144000],[12743,8771,16703,16827,828,18,10,2,42,38,1664,704,196,1552,4807,21,1564,2056,13,1800,2176,952,33,1936,452,25,8775,65,1824,835,9263,4803,69,29],[])]

set_option maxRecDepth 9999 in
private def db_19_0 : Ds := [
(0x7820000ff00ff01fe07f87fc7fcffbffff000000000,[0x29c66080829a240,0x62d2d84553939e0,0x8c0222247514c0],[12747,66,62,58,1080,2208,50,46,42,38,26,22,18,14,10,6,2,4811,21175,8779],[]),
(0x7020000ff00ff01fe0ff87fc7fcffbffff000000000,[0x6362e4ae129bd40,0x20ca111cc094d00,0x52d2c8ba500b5e0],[8651,66,62,1084,2208,54,50,46,42,38,1864,16587,25159,26,22,18,14,10,6,2],[]),
(0x3fe01ff01ff03fe0ff87fc7fcffbffff000000000,[0x9460f6adca9b120,0x6a54e8bd6c04a00],[70,66,62,58,54,50,46,42,38,25163,29131,30,26,22,18,14,10,6,2,73],[0x2728c1ee6b16a4a0e6290620800007fe00]),
(0x4020000ff01ff03fe0ff87fc7fcffbffff000000000,[0x7422f4a9b29ad80,0x31488188e19c800,0x20ca111cc094d00,0x92c054a0c750d80],[4427,62,58,54,50,46,42,38,2120,1092,29127,25159,968,26,12363,22,18,14,10,37063,6,72],[]),
(0x40300007f01ff03fe0ff87fc7fcffbffff000000000,[0x7422f4a9b29ad80,0x31488908e198c00,0x835eb649c98cd40,0x41dca0956f940c0],[8523,62,58,54,50,46,42,38,30,1092,2204,2120,587,25031,33,16459,840,28999,22,18,14,10,6],[]),
(0x40380003f01ff03fe0ff87fc7fcffbffff000000000,[0x6bdcb4aa0c9ca20,0x290e31067241800,0x92c054a0c750d80],[8651,16967,712,18,14,10,6,2,16587,2208,26,2200,62,58,54,50,46,42,38,17219,30,1092,12619,69],[]),
(0x403c0001f01ff03fe0ff87fc7fcffbffff000000000,[0x6bdcb4aa0c9ca20,0x20c4708266448a0,0x1904099428918e0,0x92c054a0c750d80],[12747,16839,584,14,10,6,2,30,26,22,62,58,54,50,46,42,38,20683,21187,24775,65,2196,1092],[]),
(0x6020000ff00ff03fe0ff87fc7fcffbffff000000000,[0x31488188e19c800,0x635cb4a9f09ca20,0x208324196748c00],[8523,2,6,10,14,18,22,26,66,1088,2208,968,16459,17223,58,54,50,46,587,42,38,21183,12491],[]),
(0x60300007f007f03fe0ff87fc7fcffbffff000000000,[0x28c860810299e40,0x5ba2f4a9b29c180,0x8c0222247514c0,0x190c02882894ce0],[8651,66,1088,2208,58,54,50,46,42,38,30,22,18,14,10,6,2,1992,17095,12619,840,21063],[]),
(0x60380003f003f03fe0ff87fc7fcffbffff000000000,[0x29103080f299840,0x20ca231e4898400,0x7b9b192e0a9b120,0x41dca0956f940c0],[12747,16967,66,1088,30,26,18,14,10,6,2,2200,712,4811,69,5311,58,54,50,46,8779,5291,33],[]),
(0x603c0001f001f03fe0ff87fc7fcffbffff000000000,[0x7b58e52e299c240,0x2046241646980e0,0x10c2441c13914c0,0x5a5509322d2b9e0],[12875,16839,66,1088,30,26,22,14,10,6,2,58,54,50,46,42,38,2304,1992,24775,584],[]),
(0x70300007f007f00fe0ff87fc7fcffbffff000000000,[0x6360e4aa329bd60,0x28c860810299e40,0x6b98b8be4a9a600,0x92c054a0c750d80],[12747,66,62,1084,2208,54,50,46,42,38,30,1864,20683,21063,33,22,18,14,10,6,2,840,16715],[]),
(0x70380003f003f007e0ff87fc7fcffbffff000000000,[0x6360e4aa329bd60,0x6b98b8be4a9a600,0x5a54e341b193d80,0x10ce50111299820],[12875,66,62,20935,54,50,46,42,38,1084,30,26,20811,1864,24779,73,24903,18,10,6,14,2],[]),
(0x703c0001f001f003e0ff87fc7fcffbffff000000000,[0x6ad8e7c6509a540,0x20c2232013914e0,0x545706b0c92bdc0,0x635ee52e129c520],[12871,66,62,20939,1084,30,26,22,14,10,6,2,54,50,46,42,38,2196,1864,69,16839],[]),
(0x78300007f007f00fe03f87fc7fcffbffff000000000,[0x29072388c19a000,0x62d2d84553939e0,0x31488908e198c00,0x92c054a0c750d80],[12875,66,62,58,1080,2208,50,46,42,38,30,22,18,14,10,6,2,840,2204,8907,17095,5303],[]),
(0x78380003f003f007e01f87fc7fcffbffff000000000,[0x8bdd06b0cb42540,0x29103080f299840,0x52d8d7c24e9a620,0x8c1ee634cb44d40],[16971,66,62,58,20935,50,46,42,38,30,26,1080,18,14,10,6,2,33,2200,1736],[])]

set_option maxRecDepth 9999 in
private def db_19_1 : Ds := [
(0x783c0001f001f003e00f87fc7fcffbffff000000000,[0x8c1ee6b0aa42560,0x41cc518a6189000,0x531ab8be509a5c0,0x9c5d0315a763d00],[12871,66,62,58,50,46,42,38,30,26,22,1080,33,14,10,6,2,2196,2304,1736,53,8903,36939],[]),
(0x7e0001ff01ff03fe0ff83fc3fc7f9feff000000000,[0x39486088609c900,0x52d8d7c10e9a620,0x62d2d84553439e0,0x1883231dc578080],[12875,66,62,58,2248,1076,46,42,38,1060,50,26,22,18,14,10,6,2,4939,21175,968],[]),
(0xfe0001ff01ff03fe07f83fc3fc7f9feff000000000,[0x30ce4088a09a240,0x872390267a0a0,0x7362c4aa687c160],[16971,66,62,2248,54,50,46,42,38,1060,26,22,18,14,10,6,2],[]),
(0x1fe0001ff01ff01fe07f83fc3fc7f9feff000000000,[0x10c08298274c880,0x30ce4088a09a240,0x7ad2d539919a200],[66,2,6,10,14,18,22,26,58,54,50,46,42,38],[]),
(0x3fe0001ff00ff01fe07f83fc3fc7f9feff000000000,[0x4a9887c16e045a0,0x7b9ac5260b9c500,0x288c100c929a0e0],[62,58,54,50,46,42,38,26,22,18,14,10,6,2],[]),
(0x7fc0001ff01ff03fe0ff87fc7fcffbffff000000000,[0x410a708cc098a40,0x104642a00649e40],[66,62,58,54,50,46,42,38,30,26,22,18,14,10,6,2,33,73],[0x2538c1ee6b16a4a0e629062080000401ff]),
(0x7fe0000ff00ff01fe07f83fc3fc7f9feff000000000,[0x7c60d521cb9a580,0x42dae6255178200,0x198e02844494d00],[66,62,58,54,50,46,42,38,25159,33,1076,33227,26,22,18,14,10,6,2],[]),
(0x1020f013800c701f00ff87fc7fcffbffff000000000,[0x6b96c4be4a9c600,0x4082038e64794c0,0x394831064834c00,0x635d0929e99c560,0x5b9af8262c9c940,0x52571835f203980],[12747,16711,12867,964,26,18,14,6,2,712,1920,54,50,46,42,38,20683,1952,316,8775,1988,9275],[]),
(0x41e04143818c00e605e043c7fcffbffff000000000,[0x6296e8c1e99b640,0x52e517258d9c1e0,0x8043216469a0e0,0x39486189a19c400,0x62e4e8aa0d9a5e0,0x1a027102662c880,0x304a419e0298100,0x92c054a0c750d80],[12747,16711,8771,20799,16827,964,18,704,10,2,46,42,38,1692,456,20675,1680,1688,184,1096,9267,2368,824],[])]

set_option maxRecDepth 9999 in
private def db_20_0 : Ds := [
(0x3ff00003fe01ff01ff03fe0ff87fc7fcffbffff000000000,[0x93a2f4ae0ca29a0,0x7296d8c92c9c1e0,0x9a0e6208a1a0c00],[70,66,62,58,54,50,46,42,38,29259,33231,25295,30,26,22,18,14,10,6],[])]

private def Lb_9 : List ℕ := mp db_9_0

private def Lb_10 : List ℕ := mp db_10_0

private def Lb_11 : List ℕ := mp db_11_0

private def Lb_12 : List ℕ := mp db_12_0

private def Lb_13 : List ℕ := mp db_13_0

private def Lb_14 : List ℕ := mp db_14_0

private def Lb_15 : List ℕ := mp db_15_0

private def Lb_16 : List ℕ := mp db_16_0

private def Lb_17 : List ℕ := mp db_17_0 ++ (mp db_17_1)

private def Lb_18 : List ℕ := mp db_18_0 ++ (mp db_18_1)

private def Lb_19 : List ℕ := mp db_19_0 ++ (mp db_19_1)

private def Lb_20 : List ℕ := mp db_20_0

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private def Lb_21 : List ℕ := []

private theorem cb_9 : Cov 9 0 Fb 9 Lb_9 := cov_base _ _ _

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_9_0 : ∀ p ∈ mp db_9_0, St 9 1 Fb 9 Lb_10 p :=
  bat_ok (by decide) (by decide) db_9_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_9 : (mp db_9_0) = Lb_9 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_10 : Cov 9 0 Fb 10 Lb_10 :=
  step (by decide) (by decide) cb_9 (eb_9 ▸ gb_9_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_10_0 : ∀ p ∈ mp db_10_0, St 9 1 Fb 10 Lb_11 p :=
  bat_ok (by decide) (by decide) db_10_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_10 : (mp db_10_0) = Lb_10 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_11 : Cov 9 0 Fb 11 Lb_11 :=
  step (by decide) (by decide) cb_10 (eb_10 ▸ gb_10_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_11_0 : ∀ p ∈ mp db_11_0, St 9 1 Fb 11 Lb_12 p :=
  bat_ok (by decide) (by decide) db_11_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_11 : (mp db_11_0) = Lb_11 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_12 : Cov 9 0 Fb 12 Lb_12 :=
  step (by decide) (by decide) cb_11 (eb_11 ▸ gb_11_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_12_0 : ∀ p ∈ mp db_12_0, St 9 1 Fb 12 Lb_13 p :=
  bat_ok (by decide) (by decide) db_12_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_12 : (mp db_12_0) = Lb_12 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_13 : Cov 9 0 Fb 13 Lb_13 :=
  step (by decide) (by decide) cb_12 (eb_12 ▸ gb_12_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_13_0 : ∀ p ∈ mp db_13_0, St 9 1 Fb 13 Lb_14 p :=
  bat_ok (by decide) (by decide) db_13_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_13 : (mp db_13_0) = Lb_13 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_14 : Cov 9 0 Fb 14 Lb_14 :=
  step (by decide) (by decide) cb_13 (eb_13 ▸ gb_13_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_14_0 : ∀ p ∈ mp db_14_0, St 9 1 Fb 14 Lb_15 p :=
  bat_ok (by decide) (by decide) db_14_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_14 : (mp db_14_0) = Lb_14 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_15 : Cov 9 0 Fb 15 Lb_15 :=
  step (by decide) (by decide) cb_14 (eb_14 ▸ gb_14_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_15_0 : ∀ p ∈ mp db_15_0, St 9 1 Fb 15 Lb_16 p :=
  bat_ok (by decide) (by decide) db_15_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_15 : (mp db_15_0) = Lb_15 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_16 : Cov 9 0 Fb 16 Lb_16 :=
  step (by decide) (by decide) cb_15 (eb_15 ▸ gb_15_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_16_0 : ∀ p ∈ mp db_16_0, St 9 1 Fb 16 Lb_17 p :=
  bat_ok (by decide) (by decide) db_16_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_16 : (mp db_16_0) = Lb_16 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_17 : Cov 9 0 Fb 17 Lb_17 :=
  step (by decide) (by decide) cb_16 (eb_16 ▸ gb_16_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_17_0 : ∀ p ∈ mp db_17_0 ++ (mp db_17_1), St 9 1 Fb 17 Lb_18 p :=
  st_append (bat_ok (by decide) (by decide) db_17_0 (by decide +kernel))
    (bat_ok (by decide) (by decide) db_17_1 (by decide +kernel))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_17 : (mp db_17_0 ++ (mp db_17_1)) = Lb_17 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_18 : Cov 9 0 Fb 18 Lb_18 :=
  step (by decide) (by decide) cb_17 (eb_17 ▸ gb_17_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_18_0 : ∀ p ∈ mp db_18_0 ++ (mp db_18_1), St 9 1 Fb 18 Lb_19 p :=
  st_append (bat_ok (by decide) (by decide) db_18_0 (by decide +kernel))
    (bat_ok (by decide) (by decide) db_18_1 (by decide +kernel))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_18 : (mp db_18_0 ++ (mp db_18_1)) = Lb_18 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_19 : Cov 9 0 Fb 19 Lb_19 :=
  step (by decide) (by decide) cb_18 (eb_18 ▸ gb_18_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_19_0 : ∀ p ∈ mp db_19_0 ++ (mp db_19_1), St 9 1 Fb 19 Lb_20 p :=
  st_append (bat_ok (by decide) (by decide) db_19_0 (by decide +kernel))
    (bat_ok (by decide) (by decide) db_19_1 (by decide +kernel))

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_19 : (mp db_19_0 ++ (mp db_19_1)) = Lb_19 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_20 : Cov 9 0 Fb 20 Lb_20 :=
  step (by decide) (by decide) cb_19 (eb_19 ▸ gb_19_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem gb_20_0 : ∀ p ∈ mp db_20_0, St 9 1 Fb 20 Lb_21 p :=
  bat_ok (by decide) (by decide) db_20_0 (by decide +kernel)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem eb_20 : (mp db_20_0) = Lb_20 := by decide +kernel

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem cb_21 : Cov 9 0 Fb 21 Lb_21 :=
  step (by decide) (by decide) cb_20 (eb_20 ▸ gb_20_0)

set_option maxRecDepth 9999 in
set_option maxHeartbeats 0 in
private theorem xb (C : SimpleGraph (Fin 21)) (ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False)
    (av : ∀ c ∈ Fb, ¬ Fit c C) : ¬ Fit (9, 0) C :=
  elim (b := 8) (B := 0) (F := Fb) (D := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) (by decide) cb_21 (by decide +kernel) C ht av


private theorem noA (C : SimpleGraph (Fin 21)) (hC : C.CliqueFree 3)
    (no : (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j))) :
    (∀ I : Finset (Fin 21), I.card = 10 → ¬ C.IsIndepSet (I : Set (Fin 21))) := by
  have ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False := fun x y z h1 h2 h3 =>
    hC {x, y, z} (SimpleGraph.is3Clique_iff.mpr ⟨x, y, z, h1, h2, h3, rfl⟩)
  have code : ∀ i j : Fin 11, i < j → (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false →
      edgeBit 0x100a095042ad i.val j.val = false := by decide +kernel
  have t0 : ¬ Fit (11, 0x100a095042ad) C := fun ⟨f, hf⟩ =>
    no ⟨f, fun i j lt h => hf i j lt.ne (code i j lt h)⟩
  have t2 : ¬ Fit (10, 0) C := xa C ht (by
    intro c hc
    rw [Fa, List.mem_singleton] at hc
    exact hc ▸ t0)
  intro I hI hi
  refine t2 ⟨(I.equivFinOfCardEq hI).symm.toEmbedding.trans (Function.Embedding.subtype _), fun i j ne _ => ?_⟩
  exact hi ((I.equivFinOfCardEq hI).symm i).2 ((I.equivFinOfCardEq hI).symm j).2
    (fun h => ne ((I.equivFinOfCardEq hI).symm.injective (Subtype.ext h)))

private theorem noB (C : SimpleGraph (Fin 21)) (hC : C.CliqueFree 3)
    (no : (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (9444734656926049394710 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j))) :
    (∀ I : Finset (Fin 21), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 21))) := by
  have ht : ∀ x y z, C.Adj x y → C.Adj x z → C.Adj y z → False := fun x y z h1 h2 h3 =>
    hC {x, y, z} (SimpleGraph.is3Clique_iff.mpr ⟨x, y, z, h1, h2, h3, rfl⟩)
  have code : ∀ i j : Fin 11, i < j → (9444734656926049394710 : ℕ).testBit (i.val * 11 + j.val) = false →
      edgeBit 0x884a5277 i.val j.val = false := by decide +kernel
  have t0 : ¬ Fit (11, 0x884a5277) C := fun ⟨f, hf⟩ =>
    no ⟨f, fun i j lt h => hf i j lt.ne (code i j lt h)⟩
  have t2 : ¬ Fit (9, 0) C := xb C ht (by
    intro c hc
    rw [Fb, List.mem_singleton] at hc
    exact hc ▸ t0)
  intro I hI hi
  refine t2 ⟨(I.equivFinOfCardEq hI).symm.toEmbedding.trans (Function.Embedding.subtype _), fun i j ne _ => ?_⟩
  exact hi ((I.equivFinOfCardEq hI).symm i).2 ((I.equivFinOfCardEq hI).symm j).2
    (fun h => ne ((I.equivFinOfCardEq hI).symm.injective (Subtype.ext h)))

/-- First template: a triangle-free host without it has no independent set of size nine,
once this is known for size ten. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)) →
    (∀ I : Finset (Fin 21), I.card = 10 → ¬ C.IsIndepSet (I : Set (Fin 21))) →
    (∀ I : Finset (Fin 21), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 21)))

/-- First template: a host without it that has minimum degree at least six has no independent set
of size eight, once this is known for size nine. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)) →
    (∀ v, ∃ S : Finset (Fin 21), S.card = 6 ∧ ∀ w ∈ S, C.Adj v w) →
    (∀ I : Finset (Fin 21), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 21))) →
    (∀ I : Finset (Fin 21), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 21)))

/-- Second template: a host without it that has minimum degree at least six has no independent set
of size eight, once this is known for size nine. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (9444734656926049394710 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)) →
    (∀ v, ∃ S : Finset (Fin 21), S.card = 6 ∧ ∀ w ∈ S, C.Adj v w) →
    (∀ I : Finset (Fin 21), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 21))) →
    (∀ I : Finset (Fin 21), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 21)))

/-- Both templates: a host without the template that has minimum degree at least six has no
independent set of size seven, once this is known for size eight. -/
def H4 : Prop :=
  ∀ mask ∈ ([158495020111019088292975255562, 9444734656926049394710] : List ℕ),
    ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      mask.testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)) →
    (∀ v, ∃ S : Finset (Fin 21), S.card = 6 ∧ ∀ w ∈ S, C.Adj v w) →
    (∀ I : Finset (Fin 21), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 21))) →
    (∀ I : Finset (Fin 21), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 21)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 mask hm C hC no hd I hI
  have no' : ¬ ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      mask.testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j) := by
    rintro ⟨f, hf⟩
    refine no ⟨f, fun i j ne h => ?_⟩
    rcases lt_or_gt_of_ne ne with lt | lt
    · rw [min_eq_left lt.le, max_eq_right lt.le] at h
      exact hf i j lt h
    · rw [min_eq_right lt.le, max_eq_left lt.le] at h
      exact fun e => hf j i lt h e.symm
  have k8 : (∀ I : Finset (Fin 21), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 21))) := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h2 C hC no' hd (h1 C hC no' (noA C hC no'))
    · rw [List.mem_singleton] at hm
      subst hm
      exact h3 C hC no' hd (noB C hC no')
  have k7 := h4 mask hm C hC no' hd k8 I hI
  by_contra hn
  push Not at hn
  exact k7 (fun x hx y hy _ => hn x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy))

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2_H4_R1_H2_R1_H3_R1
