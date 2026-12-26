import OMAStatements.S_mo_200595
import Mathlib

/-!
# The equational theory of definable forcing iteration
Source: https://mathoverflow.net/questions/200595/what-algebraic-identities-does-the-iteration-of-forcing-operation-satisfy
Credit: @Cameron-Lyons

The reassociation comparison is proved for arbitrary truth-valued
presentations. To refute all further equations, every collapse factor
is selected by an index which the preceding forcing must decide. The
size bound on the prefix rules out any larger collapsed ground aleph.
In the completed order the disjoint cones from the last coordinate
recover the index, which determines the whole word.
-/

namespace OMA.S_mo_200595

open Set Function Cardinal

/-! ## A comparison of quotient presentations -/

theorem range_congr [PartialOrder Y] [PartialOrder Z] {f : X → Y} {g : X → Z}
    (h : ∀ x y, f x ≤ f y ↔ g x ≤ g y) : Nonempty (range f ≃o range g) := by
  choose a e using fun y : range f => y.2
  exact ⟨.ofSurjective (.ofMapLEIff (fun y => ⟨g (a y), _, rfl⟩) fun y z =>
    show g (a y) ≤ g (a z) ↔ y.1 ≤ z.1 by rw [← h, e, e]) fun ⟨_, x, rfl⟩ =>
    ⟨⟨f x, x, rfl⟩, Subtype.ext (le_antisymm ((h _ _).1 (e _).le) ((h _ _).1 (e ⟨f x, x, rfl⟩).ge))⟩⟩

/-! ## The ground posets of finite sequences -/

lemma infinite_size (n : ℕ) : ℵ₀ ≤ #(K n) := by simp [sizeAt]

lemma compare_K : #(K i) ≤ #(K j) ↔ i ≤ j := by simp [sizeAt]

lemma exists_K (n : ℕ) : Nonempty (K n) := mk_ne_zero_iff.1 (aleph0_pos.trans_le (infinite_size n)).ne'

def stem : ∀ h, Cond h
  | [] => ()
  | _ :: t => ([], stem t)

lemma refl_after {p : Cond h} : after h p p := by
  induction h with
  | nil => trivial
  | cons _ _ ih => exact ⟨List.prefix_rfl, ih⟩

lemma chain_after {p q r : Cond h} (e : after h p q) (f : after h q r) : after h p r := by
  induction h with
  | nil => trivial
  | cons _ _ ih => exact ⟨e.1.trans f.1, ih e.2 f.2⟩

lemma card_cons (b : #(Cond h) ≤ #(K n)) : #(Cond (n :: h)) ≤ #(K n) :=
  mul_le_of_le (infinite_size n) ((mk_list_le_max _).trans (max_le (infinite_size n) le_rfl)) b

/-! ## The forcing-size obstruction to collapsing a larger set -/

lemma upper_count (b : #(Cond h) ≤ #(K n)) (c : collapsed h p m) : m ≤ n := by
  obtain ⟨u, -, g⟩ := c
  choose q l i hq using (g p refl_after).2.2
  exact compare_K.1 ((mk_le_of_injective (f := fun x => (q x, i x)) fun x y e =>
    (g _ (l x)).1 _ _ _ (hq x) (let ⟨a, b⟩ := Prod.mk.inj e; a ▸ b ▸ hq y)).trans
    (mul_le_of_le (infinite_size n) b (mk_nat.trans_le (infinite_size n))))

/-! ## The generic enumeration and the forced index -/

lemma move {s t : List (K n)} (l : s <+: t) (i : ℕ) (e : s[i]? = some x) : t[i]? = some x := by
  obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact List.prefix_iff_getElem?.1 l i k

lemma extend_word (q : Cond (n :: h)) (s : List (K n)) : after (n :: h) q (q.1 ++ s, q.2) :=
  ⟨List.prefix_append _ _, refl_after⟩

lemma count_head (l : m ≤ n) (p : Cond (n :: h)) : collapsed (n :: h) p m := by
  obtain ⟨e⟩ := compare_K.2 l
  obtain ⟨x⟩ := exists_K n
  have := exists_K m
  refine ⟨fun q i z => ∃ y, q.1[i]? = some y ∧ invFun e y = z,
    fun q r k _ _ ⟨y, a, b⟩ => ⟨y, move k.1 _ a, b⟩,
    fun q _ => ⟨fun _ _ _ ⟨_, a, c⟩ ⟨_, b, d⟩ => c ▸ d ▸ congrArg _ (Option.some.inj (a.symm.trans b)),
      fun i => ⟨_, extend_word q (List.replicate (i + 1) x), _, _,
        List.getElem?_eq_getElem (by simp; omega), rfl⟩, fun z => ?_⟩⟩
  obtain ⟨y, rfl⟩ := invFun_surjective e.inj' z
  exact ⟨_, extend_word q [y], q.1.length, y, by simp, rfl⟩

lemma read_forced (m : marker h n) : readIndex h = n := by
  have e : ∃ k, marker h k := ⟨n, m⟩
  rw [readIndex, dif_pos e]
  exact le_antisymm ((m _ _).1 ((e.choose_spec (stem h) _).2 le_rfl))
    ((e.choose_spec _ _).1 ((m (stem h) _).2 le_rfl))

/-! ## Recording and reversing the letters -/

def indexCode : List ℕ → ℕ
  | [] => 0
  | i :: w => Nat.pair (indexCode w) i + 1

def history : List ℕ → List ℕ
  | [] => []
  | i :: w => indexCode (i :: w) :: history w

lemma index_injective : ∀ w v, indexCode w = indexCode v → w = v
  | [], [], _ => rfl
  | i :: w, j :: v, e => by simp [indexCode] at e; rw [e.2, index_injective w v e.1]
  | [], _ :: _, e | _ :: _, [], e => by simp [indexCode] at e

lemma valid_history :
    ∀ w, #(Cond (history w)) ≤ #(K (indexCode w)) ∧ marker (history w) (indexCode w)
  | [] => by
    obtain ⟨e⟩ := Cardinal.eq.1 (by simp [sizeAt] : #(K 0) = #ℕ)
    have b : #(Cond []) ≤ #(K 0) := by simp [Cond, sizeAt, one_lt_aleph0.le]
    exact ⟨b, fun p j => ⟨upper_count b, fun l => Nat.le_zero.1 l ▸ ⟨fun _ i x => e.symm i = x,
      fun _ _ _ _ _ => id, fun q _ => ⟨fun _ _ _ a b => a ▸ b, fun i => ⟨q, refl_after, _, rfl⟩,
      fun x => ⟨q, refl_after, e x, e.symm_apply_apply x⟩⟩⟩⟩⟩
  | i :: w => by
    have b := (valid_history w).1.trans (compare_K.2 ((Nat.left_le_pair _ i).trans (Nat.le_succ _)))
    exact ⟨card_cons b, fun p j => ⟨upper_count (card_cons b), (count_head · p)⟩⟩

lemma compute_history (w : List ℕ) : w.foldl addLetter [] = history w.reverse := by
  induction w using List.reverseRecOn <;>
    simp [*, history, addLetter, indexCode, read_forced (valid_history _).2]

lemma eval_stages (t : Term) (h : List ℕ) : stages t h = (letters t).foldl addLetter h := by
  induction t generalizing h <;> simp [stages, letters, *]

/-! ## Principal cones in the regular open completion -/

def voidRO (h : List ℕ) : RO h :=
  ⟨∅, fun p => ⟨False.elim, fun l => let ⟨_, _, e⟩ := l p refl_after; e.elim⟩⟩

def cone (h : List ℕ) (p : Cond h) : RO h :=
  ⟨{q | ∀ r, after h q r → ∃ t, after h r t ∧ after h p t}, fun _ =>
    ⟨fun m r l => ⟨r, refl_after, fun t k => m t (chain_after l k)⟩,
     fun m r l => let ⟨t, b, u⟩ := m r l; let ⟨s, d, e⟩ := u t refl_after; ⟨s, chain_after b d, e⟩⟩⟩

lemma cone_min {s : RO h} (e : p ∈ s.1) : cone h p ≤ s := fun q m =>
  (s.2 q).2 fun r l => let ⟨t, b, d⟩ := m r l; let ⟨u, c, f⟩ := (s.2 p).1 e t d; ⟨u, chain_after b c, f⟩

lemma nonempty_image (e : RO h ≃o RO g) (p : Cond h) : (e (cone h p)).1.Nonempty := by
  by_contra c
  exact (e.le_iff_le (y := voidRO h)).1 (fun q m => (c ⟨q, m⟩).elim) fun r l => ⟨r, refl_after, l⟩

/-! ## Recovering the last index from the completed order -/

lemma share_image (e : RO h ≃o RO g) (a : x ∈ (e (cone h p)).1) (b : x ∈ (e (cone h q)).1) :
    ∃ t, after h p t ∧ after h q t := by
  obtain ⟨s, c⟩ := nonempty_image e.symm x
  obtain ⟨r, d, f⟩ := e.symm_apply_le.2 (cone_min a) c s refl_after
  obtain ⟨t, k, l⟩ := e.symm_apply_le.2 (cone_min b) c r d
  exact ⟨t, chain_after f k, l⟩

lemma width_lower (e : RO (n :: h) ≃o RO g) : #(K n) ≤ #(Cond g) := by
  choose x c using fun i : K n => nonempty_image e ([i], stem h)
  exact mk_le_of_injective (f := x) fun i j d => let ⟨_, a, b⟩ := share_image e (d ▸ c i) (c j);
    Option.some.inj ((move a.1 0 rfl).symm.trans (move b.1 0 rfl))

lemma index_mono (e : RO (history w) ≃o RO (history v)) : indexCode w ≤ indexCode v := by
  cases w
  · exact Nat.zero_le _
  · exact compare_K.1 ((width_lower e).trans (valid_history v).1)

end OMA.S_mo_200595

open OMA.S_mo_200595 Set Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_200595.main := by
  refine ⟨?_, fun w => ?_, fun s t => ?_, fun m n => ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨.refl _⟩⟩, ?_⟩
  · intro B C D _ r one v h t k
    have q (c) : down r c = Set.univ ↔ r one c = ⊤ :=
      eq_univ_iff_forall.trans ⟨fun e => e one, fun e y => by simpa [down, t, e] using h.2 y one c⟩
    exact range_congr fun d e => ⟨fun l x => by simpa [inside, (q _).1 (l ((q _).2 (k.1 d)))] using k.2 x d e,
      fun l x m => (q _).2 (top_unique (((q _).1 m).ge.trans (l x)))⟩
  · rw [compute_history]
    exact ⟨_, (valid_history _).2⟩
  · rw [eval_stages, eval_stages, compute_history, compute_history]
    exact ⟨fun ⟨e⟩ => List.reverse_injective (index_injective _ _ ((index_mono e).antisymm
      (index_mono e.symm))), fun h => h ▸ ⟨.refl _⟩⟩
  · simpa [Toss] using Fintype.card_congr e.toEquiv
  · rw [mk_fintype]
    exact ⟨by simp [Toss], (nat_lt_continuum _).le⟩
