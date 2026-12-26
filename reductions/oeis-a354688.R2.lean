import OMAStatements.S_oeis_a354688

/-
A354688. A record exceeds every earlier adjacent difference by a margin
which tends to infinity along the records of ANY injective sequence.
Indeed the small endpoints are confined to a fixed initial segment. Later
jumps have both endpoints large and neither can exceed the current record.

The greedy rule is always defined. Among the first 2n+2 values of the
form 1 + k * a n (k positive), at most n+1 are old terms and at most n
repeat old jumps. This gives a quantitative bound as well as injectivity.

H1 is proved below. The only remaining condition is H2, unbounded least
prime factors among record values. A sufficiently late such record allows
the jump down to any fixed missing m. Small successors cannot recur.
-/
namespace OMA.R_oeis_a354688_R2
open OMA.S_oeis_a354688 Finset

/-- A uniform margin over past jumps at late record indices. -/
def H1 : Prop := ∀ f : ℕ → ℕ, Function.Injective f → ∀ b : ℕ,
  ∃ N : ℕ, ∀ n : ℕ, N < n → (∀ i ≤ n, f i ≤ f n) →
    ∀ i < n, Nat.dist (f (i+1)) (f i) + b < f n

/-- No finite set of primes meets the prime support of every noninitial record. -/
def H2 : Prop := ∀ t : ℕ, ∃ n : ℕ, (∀ i ≤ n, a i ≤ a n) ∧ t < (a n).minFac

lemma record_margin : H1 := by
  intro f hf b
  obtain ⟨B,hB⟩ := ((Set.finite_Iic b).preimage hf.injOn).bddAbove
  let U := (range (B+2)).sup f
  obtain ⟨N,hN⟩ := ((Set.finite_Iic (U+b)).preimage hf.injOn).bddAbove
  refine ⟨N, fun n hn recMax i hi => ?_⟩
  have big : U+b < f n := lt_of_not_ge fun h => hn.not_ge (hN h)
  unfold Nat.dist
  by_cases h : i ≤ B
  · have left : f i ≤ U := le_sup (f := f) (mem_range.mpr (by omega : i < B+2))
    have right : f (i+1) ≤ U := le_sup (f := f) (mem_range.mpr (by omega : i+1 < B+2))
    omega
  · have left : b < f i := lt_of_not_ge fun e => h (hB e)
    have right : b < f (i+1) := lt_of_not_ge fun e => h (Nat.le_of_succ_le (hB e))
    have := recMax i hi.le
    have := recMax (i+1) hi
    omega

lemma history (n : ℕ) : pre n = (List.range n).map a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pre n ++ [a n] = _
    rw [List.range_succ, List.map_append, ← ih]
    rfl

lemma used {n m : ℕ} : m ∈ pre n ↔ ∃ i < n, a i = m := by
  simp [history]

lemma step (n : ℕ) : a (n+1) = sInf {m | 0 < m ∧ m ∉ pre (n+1) ∧
    Nat.Coprime m (a n) ∧ Nat.dist m (a n) ∉ diffs (pre (n+1))} := by
  have hl : pre (n+1) = pre n ++ [a n] := rfl
  change next (pre (n+1)) = _
  simp [next,hl]

lemma jump {n d : ℕ} (hd : d ∈ diffs (pre (n+1))) :
    ∃ i < n, Nat.dist (a (i+1)) (a i) = d := by
  rw [history,OMA.S_oeis_a354688.diffs] at hd
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hd
  refine ⟨i, by simpa using hi, ?_⟩
  simpa using e

lemma choice (n : ℕ) (hx : 0 < a n) :
    (0 < a (n+1) ∧ a (n+1) ∉ pre (n+1) ∧ Nat.Coprime (a (n+1)) (a n) ∧
      Nat.dist (a (n+1)) (a n) ∉ diffs (pre (n+1))) ∧
    a (n+1) ≤ 1 + (2*n+2) * a n := by
  let x := a n
  let f := fun k : ℕ => 1 + (k+1) * x
  let bad := (pre (n+1)).toFinset ∪ (diffs (pre (n+1))).toFinset.image (x + ·)
  have h1 : (pre (n+1)).length = n+1 := by simp [history]
  have h2 : (diffs (pre (n+1))).length = n := by simp [OMA.S_oeis_a354688.diffs,h1]
  have hf : Function.Injective f := by
    intro i j h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hx (Nat.add_left_cancel h))
  have hcard : bad.card < ((range (2*n+2)).image f).card := by
    rw [card_image_of_injective _ hf,card_range]
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    have b := (List.toFinset_card_le (pre (n+1))).trans_eq h1
    have c := (List.toFinset_card_le (diffs (pre (n+1)))).trans_eq h2
    exact lt_of_le_of_lt (Nat.add_le_add b (card_image_le.trans c)) (by omega)
  obtain ⟨v,hv,fresh⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  have big : x ≤ f k := by unfold f; rw [Nat.succ_mul]; omega
  have ok : f k ∈ {m | 0 < m ∧ m ∉ pre (n+1) ∧ m.Coprime (a n) ∧
      Nat.dist m (a n) ∉ diffs (pre (n+1))} := by
    refine ⟨hx.trans_le big, fun h => fresh (mem_union_left _ (List.mem_toFinset.mpr h)),
      by simp [f,x], fun h => fresh (mem_union_right _ ?_)⟩
    refine mem_image.mpr ⟨_, List.mem_toFinset.mpr h, ?_⟩
    change x + Nat.dist (f k) x = f k
    rw [Nat.dist_eq_sub_of_le_right big, Nat.add_sub_of_le big]
  rw [step]
  exact ⟨Nat.sInf_mem ⟨_,ok⟩, (Nat.sInf_le ok).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_range.mp hk)) 1)⟩

lemma positive (n : ℕ) : 0 < a n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact (choice n ih).1.1

lemma injective : Function.Injective a :=
  .of_lt_imp_ne fun i j h e => (choice (j-1) (positive _)).1.2.1 (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact used.mpr ⟨i,h,e⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354688.main := by
  intro margin rough
  refine ⟨positive, injective, fun m hm => ?_⟩
  by_contra miss
  obtain ⟨N,hN⟩ := ((Set.finite_Iic m).preimage injective.injOn).bddAbove
  obtain ⟨B,hB⟩ := margin a injective m
  obtain ⟨n,recMax,hp⟩ := rough (m + (range (B+N+1)).sup a)
  have hm' : m < (a n).minFac := by omega
  have ha := Nat.minFac_le (positive n)
  have late : B+N < n := by
    by_contra! h
    have : a n ≤ (range (B+N+1)).sup a := le_sup (f := a) (mem_range.mpr (by omega))
    omega
  have cop : m.Coprime (a n) := by
    by_contra h
    obtain ⟨p,hp,hpm,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact hm'.not_ge ((Nat.minFac_le_of_dvd hp.two_le hpa).trans (Nat.le_of_dvd hm hpm))
  have fresh : Nat.dist m (a n) ∉ diffs (pre (n+1)) := by
    intro hd
    obtain ⟨i,hi,e⟩ := jump hd
    rw [Nat.dist_eq_sub_of_le (by omega : m ≤ a n)] at e
    have := hB n (by omega) recMax i hi
    omega
  have small : a (n+1) ≤ m := by
    rw [step]
    exact Nat.sInf_le ⟨hm,fun h => by
      obtain ⟨j,_,e⟩ := used.mp h
      exact miss ⟨j,e⟩, cop, fresh⟩
  have : n+1 ≤ N := hN small
  omega

/-- The arithmetic condition alone suffices. -/
theorem of_rough_records : H2 → type_of% @OMA.S_oeis_a354688.main := main record_margin

end OMA.R_oeis_a354688_R2
