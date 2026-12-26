import OMAReductions.R_oeis_a345453_R1

-- Reduction oeis-a345453.R1.H1.R1 of step oeis-a345453.R1.H1
-- Credit: @flash631
-- Source: https://oeis.org/A345453 by Olivier Gérard
-- Uses the formal statement by @romechenko and the record bound and rotation
-- lemmas of @jh005479-sudo in oeis-a345453.R1.

/-!
# An initial interval of monotonicity for optimist sorting

Write T(n,k) for the number sorting in exactly k moves, D(n,k) for the
same count restricted to derangements. Positions are numbered from zero.

Given an old permutation of m indices, add one fixed point at an endpoint
and another at a pivot of rank t. A left rotation by t makes a predecessor
if it leaves no index fixed. A moved entry rules out at most one common
rank in the two endpoint constructions. Outside those ranks, simultaneous
collisions would have to use the same value t-1 with two different
displacements. This proves

  2 D(m+2,k+1) ≥ ∑_{j=0}^m choose(m,j) D(j,k) (m-j+1).

Indeed t is recovered from the new first letter. The endpoint bit and t
recover the old indices. Choosing a support separates the derangements.
Binomial summation gives, among other bounds,

  (k+1)^m ≤ 2^k T(m+2k,k).

Combining this with the earlier upper bound proves the comparison from
k to k+1 for n ≥ 2a+4a²(1+ceil(log₂ a)), a=k+1. A sharper numerical test,
and 644 small permutations certified below, settle k ≤ 2 for all n ≥ 15.
At n+1 = k(k+2), the ratio of the simpler lower bound to the catalogue
upper bound stops decreasing. Only finitely many rows remain for each k.
-/

namespace OMA.R_oeis_a345453_R1_H1_R1

open OMA.S_oeis_a345453
open scoped BigOperators Classical

private theorem embed_idxOf {m n : ℕ} (e : Fin m ↪o Fin n)
    (A : List (Fin m)) (i : Fin m) : (A.map e).idxOf (e i) = A.idxOf i := by
  induction A with
  | nil => rfl
  | cons j A ih =>
    by_cases h : j = i
    · subst j
      simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun he => h (e.injective he)),
        List.idxOf_cons_ne _ h, ih]

private theorem embed_step {m n : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin m → Fin m} {g : Fin n → Fin n}
    (agree : ∀ i, g (e i) = e (f i)) (outside : ∀ j, j ∉ Set.range e → g j = j)
    (i : Fin m) : step g (e i) = e (step f i) := by
  let A := (List.finRange m).filter fun j => f j != j
  let B := (List.finRange n).filter fun j => g j != j
  have moved (j : Fin m) : g (e j) ≠ e j ↔ f j ≠ j := by
    rw [agree j]
    exact not_congr ⟨fun h => e.injective h, congrArg e⟩
  have supports : B = A.map e := by
    have hB : B.Pairwise (· < ·) := (List.sortedLT_finRange n).pairwise.filter _
    have hA : A.Pairwise (· < ·) := (List.sortedLT_finRange m).pairwise.filter _
    apply hB.eq_of_mem_iff (hA.map e (fun _ _ h => e.strictMono h))
    intro z
    have memA (j : Fin m) : j ∈ A ↔ f j ≠ j := by simp [A]
    have memB : z ∈ B ↔ g z ≠ z := by simp [B]
    constructor
    · intro hz
      have hr : z ∈ Set.range e := by
        by_contra hn
        exact (memB.mp hz) (outside z hn)
      obtain ⟨j, rfl⟩ := hr
      exact List.mem_map.mpr ⟨j, (memA j).mpr ((moved j).mp (memB.mp hz)), rfl⟩
    · intro hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      exact memB.mpr ((moved j).mpr ((memA j).mp hj))
  have head : B.head? = A.head?.map e := by rw [supports, List.head?_map]
  change (match B.head? with
    | none => g
    | some first => fun j => if g j = j then j else
        (B.map g).getD ((B.idxOf j + B.length - B.idxOf (g first)) % B.length) (g j))
    (e i) = e ((match A.head? with
    | none => f
    | some first => fun j => if f j = j then j else
        (A.map f).getD ((A.idxOf j + A.length - A.idxOf (f first)) % A.length) (f j)) i)
  rw [head]
  cases A.head? with
  | none => exact agree i
  | some first =>
    simp only [Option.map_some]
    by_cases hi : f i = i
    · have hgi : g (e i) = e i := (agree i).trans (congrArg e hi)
      simp only [if_pos hi, if_pos hgi]
    · simp only [if_neg hi, if_neg ((moved i).mpr hi)]
      simp only [agree]
      have letters : (A.map e).map g = (A.map f).map e := by
        simp only [List.map_map, Function.comp_def, agree]
      rw [supports, letters]
      simp only [List.length_map, embed_idxOf, List.getD_map]

theorem embed_orbit {m n : ℕ} (p : Equiv.Perm (Fin m)) (e : Fin m ↪o Fin n) :
    ∃ q : Equiv.Perm (Fin n),
      (∀ t i, (step^[t]) (fun x => q x) (e i) = e ((step^[t]) (fun x => p x) i)) ∧
      (∀ t j, j ∉ Set.range e → (step^[t]) (fun x => q x) j = j) := by
  classical
  let a : Fin m ≃ Set.range e := Equiv.ofInjective e e.injective
  let u : Equiv.Perm (Set.range e) := a.permCongr p
  let q : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype u
  have agree (i : Fin m) : q (e i) = e (p i) := by
    change (Equiv.Perm.ofSubtype u) (a i : Fin n) = e (p i)
    rw [Equiv.Perm.ofSubtype_apply_coe]
    change (a (p (a.symm (a i))) : Fin n) = e (p i)
    rw [a.symm_apply_apply]
    rfl
  have outside (j : Fin n) (hj : j ∉ Set.range e) : q j = j :=
    Equiv.Perm.ofSubtype_apply_of_not_mem u hj
  have fix (t : ℕ) (j : Fin n) (hj : j ∉ Set.range e) :
      (step^[t]) (fun x => q x) j = j := by
    induction t with
    | zero => exact outside j hj
    | succ t ih => rw [Function.iterate_succ_apply']; exact OptimistCodes.stays_fixed j ih
  refine ⟨q, ?_, fix⟩
  intro t
  induction t with
  | zero => exact agree
  | succ t ih =>
    intro i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact embed_step e ih (fix t) i

private theorem read_full_rotation {n : ℕ} [NeZero n] (p : Fin n → Fin n)
    (h : ∀ i, p i ≠ i) (i : Fin n) : step p (i + p 0) = p i := by
  let A := List.finRange n
  have len : A.length = n := List.length_finRange
  have getValue (j : Fin A.length) : (A.get j).val = j.val := by
    change ((List.finRange n).get j).val = j.val
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.val_cast]
  have getCast (x : Fin n) : A.get (x.cast len.symm) = x := by
    apply Fin.ext
    simpa only [Fin.val_cast] using getValue (x.cast len.symm)
  have idx (x : Fin n) : A.idxOf x = x.val := List.idxOf_finRange x
  have zero_lt_length : 0 < A.length := by
    rw [len]
    exact i.pos
  have head : A.head? = some 0 := by
    calc
      A.head? = some (A.get ⟨0, zero_lt_length⟩) := by
        simp only [List.head?_eq_getElem?, List.getElem?_eq_getElem zero_lt_length,
          List.get_eq_getElem]
      _ = some 0 := congrArg some (Fin.ext (getValue ⟨0, zero_lt_length⟩))
  let j := i.cast len.symm
  let k : Fin A.length :=
    ⟨(j.val + A.idxOf (p 0)) % A.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  have reading := OptimistCodes.read_in_list p A (by
    change (List.finRange n).filter (fun x => p x != x) = List.finRange n
    apply List.filter_eq_self.mpr
    intro x _
    simpa using h x) 0 (p 0) head rfl j
  change step p (A.get k) = p (A.get j) at reading
  have getShifted : A.get k = i + p 0 := by
    apply Fin.ext
    rw [getValue k, Fin.val_add]
    change (i.val + A.idxOf (p 0)) % A.length = (i.val + (p 0).val) % n
    rw [idx, len]
  simpa only [getShifted, j, getCast] using reading

/-- A shift by a fixed point can be undone in one sorting step when it moves every index. -/
theorem sorting_shift {n : ℕ} [NeZero n] (q : Equiv.Perm (Fin n)) (a : Fin n)
    (ha : q a = a) (h : ∀ i, q (i + a) ≠ i) :
    step (fun i => q (i + a)) = (fun i => q i) := by
  funext x
  have cancel : x - a + a = x := sub_add_cancel x a
  have reading := read_full_rotation (fun i => q (i + a)) h (x - a)
  change step (fun i => q (i + a)) ((x - a) + q (0 + a)) = q ((x - a) + a) at reading
  simpa only [Fin.zero_add, ha, cancel] using reading

private theorem endpoint_collision {m i v b t d : ℕ}
    (hv : v < m) (hb : b ≤ 1) (ht0 : 0 < t) (ht : t < m + 2)
    (hd : d = if v < i then i - v else m + 1 + i - v)
    (hban : t ≠ if d ≤ v then d else d + 1)
    (h :
      ((if v + b < t then v + b else v + b + 1) + t) % (m + 2) =
        (if i + b < t then i + b else i + b + 1)) :
    v + 1 = t ∧ d + 1 = t + b := by
  let V := if v + b < t then v + b else v + b + 1
  let X := if i + b < t then i + b else i + b + 1
  change (V + t) % (m + 2) = X at h
  have hV : V < m + 2 := by
    dsimp only [V]
    split <;> omega
  have hsum : V + t = X ∨ V + t = X + (m + 2) := by
    by_cases hlt : V + t < m + 2
    · exact Or.inl ((Nat.mod_eq_of_lt hlt).symm.trans h)
    · have hle : m + 2 ≤ V + t := by omega
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (show V + t - (m + 2) < m + 2 by omega)] at h
      exact Or.inr (by omega)
  dsimp only [V, X] at hsum
  rcases hsum with he | he <;>
    split at he <;> split at he <;> split at hd <;> split at hban <;> omega

/-- Each fixed position contributes one more available rank for the inserted pivot. -/
theorem many_ranks {m : ℕ} (q : Equiv.Perm (Fin m)) :
    ∃ s : Finset (Fin (m + 2)), (Finset.univ.filter (fun i => q i = i)).card + 1 ≤ s.card ∧
      ∀ a ∈ s, ∃ (e : Fin m ↪o Fin (m + 2)) (b : Fin 2),
        a ≠ 0 ∧ a ∉ Set.range e ∧ (∀ i, e (q i) + a ≠ e i) ∧
          ∀ i, (e i).val = if i.val + b.val < a.val then i.val + b.val else i.val + b.val + 1 := by
  classical
  let d (i : Fin m) :=
    if (q i).val < i.val then i.val - (q i).val else m + 1 + i.val - (q i).val
  let bad (i : Fin m) := if d i ≤ (q i).val then d i else d i + 1
  let barred (i : Fin m) : Fin (m + 1) :=
    ⟨min (bad i - 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let fixed := Finset.univ.filter (fun i : Fin m => q i = i)
  let moved := Finset.univ.filter (fun i : Fin m => q i ≠ i)
  let banned := moved.image barred
  have hpart : fixed.card + moved.card = m := by
    simpa only [fixed, moved, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin m => q i = i)
  have hcount : banned.card ≤ moved.card := Finset.card_image_le
  refine ⟨(bannedᶜ).map (Fin.succEmb (m + 1)), ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_compl, Fintype.card_fin]
    change fixed.card + 1 ≤ m + 1 - banned.card
    omega
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  let t := u.val + 1
  let a : Fin (m + 2) := u.succ
  have ht0 : 0 < t := Nat.succ_pos _
  have ht : t < m + 2 := Nat.succ_lt_succ u.isLt
  have hban (i : Fin m) (hi : q i ≠ i) : t ≠ bad i := by
    intro h
    apply Finset.mem_compl.mp hu
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Fin.ext ?_⟩
    change min (bad i - 1) m = u.val
    have hum : u.val ≤ m := Nat.le_of_lt_succ u.isLt
    simp [← h, t, Nat.min_eq_left hum]
  let J (x : ℕ) := if x < t then x else x + 1
  have hJ (b : ℕ) (hb : b ≤ 1) (i : Fin m) : J (i.val + b) < m + 2 := by
    have := i.isLt
    dsimp only [J]
    split <;> omega
  let e (b : ℕ) (hb : b ≤ 1) : Fin m ↪o Fin (m + 2) :=
    OrderEmbedding.ofStrictMono (fun i => ⟨J (i.val + b), hJ b hb i⟩) (by
      intro x y hxy
      change x.val < y.val at hxy
      change J (x.val + b) < J (y.val + b)
      dsimp only [J]
      split <;> split <;> omega)
  have ha : a ≠ 0 := by
    intro h
    have hz : t = 0 := congrArg Fin.val h
    omega
  have hmiss (b : ℕ) (hb : b ≤ 1) : a ∉ Set.range (e b hb) := by
    rintro ⟨i, hi⟩
    have he : J (i.val + b) = t := congrArg Fin.val hi
    dsimp only [J] at he
    split at he <;> omega
  have hit (b : ℕ) (hb : b ≤ 1) (i : Fin m)
      (h : e b hb (q i) + a = e b hb i) :
      (q i).val + 1 = t ∧ d i + 1 = t + b := by
    have hmove : q i ≠ i := by
      intro hi
      rw [hi] at h
      exact ha (add_left_cancel (h.trans (add_zero _).symm))
    have hv := congrArg Fin.val h
    rw [Fin.val_add] at hv
    change (J ((q i).val + b) + t) % (m + 2) = J (i.val + b) at hv
    exact endpoint_collision (q i).isLt hb ht0 ht rfl (hban i hmove) hv
  have h0 : (0 : ℕ) ≤ 1 := by decide
  have h1 : (1 : ℕ) ≤ 1 := by decide
  by_cases hzero : ∀ i, e 0 h0 (q i) + a ≠ e 0 h0 i
  · exact ⟨e 0 h0, 0, ha, hmiss 0 h0, hzero, fun i => rfl⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hzero
    refine ⟨e 1 h1, 1, ha, hmiss 1 h1, ?_, fun i => rfl⟩
    intro j hj
    obtain ⟨hv0, hd0⟩ := hit 0 h0 i (not_ne_iff.mp hi)
    obtain ⟨hv1, hd1⟩ := hit 1 h1 j hj
    have eq : q i = q j := by
      apply Fin.ext
      omega
    have ij : i = j := q.injective eq
    rw [← ij] at hd1
    omega

/-- Adding stationary positions does not change the first time the identity is reached. -/
private theorem pad_trajectory {m n k : ℕ} (p : Equiv.Perm (Fin m)) (e : Fin m ↪o Fin n)
    (hp : IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k) :
    ∃ q : Equiv.Perm (Fin n),
      IsLeast {t : ℕ | (step^[t]) (fun i => q i) = id} k ∧
      (∀ t i, (step^[t]) (fun x => q x) (e i) = e ((step^[t]) (fun x => p x) i)) ∧
      (∀ t j, j ∉ Set.range e → (step^[t]) (fun x => q x) j = j) := by
  obtain ⟨q, agree, outside⟩ := embed_orbit p e
  refine ⟨q, ⟨?_, ?_⟩, agree, outside⟩
  · change (step^[k]) (fun i => q i) = id
    have doneP : (step^[k]) (fun i => p i) = id := hp.1
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      rw [agree, doneP]
      rfl
    · exact outside k j h
  · intro t ht
    change (step^[t]) (fun i => q i) = id at ht
    apply hp.2
    change (step^[t]) (fun i => p i) = id
    funext i
    apply e.injective
    rw [← agree, ht]
    rfl

/-- Start a trajectory from a derangement, using a fixed position a as the pivot. -/
private theorem lift_shift {n k : ℕ} [NeZero n] (q : Equiv.Perm (Fin n)) (a : Fin n)
    (ha : q a = a) (free : ∀ i, q (i + a) ≠ i)
    (hq : IsLeast {t : ℕ | (step^[t]) (fun i => q i) = id} k) :
    ∃ r : Equiv.Perm (Fin n),
      IsLeast {t : ℕ | (step^[t]) (fun i => r i) = id} (k+1) ∧
      (∀ i, r i ≠ i) ∧ r 0 = a ∧
      (∀ t, (step^[t+1]) (fun i => r i) = (step^[t]) (fun i => q i)) := by
  let r := (Equiv.addRight a).trans q
  have orbit (t : ℕ) : (step^[t+1]) (fun i => r i) = (step^[t]) (fun i => q i) := by
    rw [Function.iterate_succ_apply]
    exact congrArg (step^[t]) (sorting_shift q a ha free)
  refine ⟨r, ⟨?_, ?_⟩, free, by change q (0 + a) = a; rw [zero_add, ha], orbit⟩
  · exact (orbit k).trans hq.1
  · intro t ht
    change (step^[t]) (fun i => r i) = id at ht
    cases t with
    | zero => exact (free 0 (congrFun ht 0)).elim
    | succ t => exact Nat.succ_le_succ (hq.2 ((orbit t).symm.trans ht))

/-- Two additional positions suffice to prepend one move. -/
private theorem prepend_aux {m k : ℕ} (p : Equiv.Perm (Fin m))
    (hp : IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k)
    (e : Fin m ↪o Fin (m+2)) (a : Fin (m+2)) (ha : a ≠ 0)
    (hout : a ∉ Set.range e) (hn : ∀ i, e (p i) + a ≠ e i) :
    ∃ r : Equiv.Perm (Fin (m+2)),
      IsLeast {t : ℕ | (step^[t]) (fun i => r i) = id} (k+1) ∧
      (∀ i, r i ≠ i) ∧ r 0 = a ∧
      (∀ t j, (step^[t+1]) (fun i => r i) (e j) = e ((step^[t]) (fun i => p i) j)) := by
  obtain ⟨q, hq, agree, outside⟩ := pad_trajectory p e hp
  have free (i : Fin (m+2)) : q (i+a) ≠ i := by
    intro h
    by_cases hmem : i+a ∈ Set.range e
    · obtain ⟨j, hj⟩ := hmem
      have eq : q (e j) = e (p j) := agree 0 j
      rw [← hj, eq] at h
      exact hn j ((congrArg (· + a) h).trans hj.symm)
    · have eq : q (i+a) = i+a := outside 0 _ hmem
      exact ha (add_left_cancel (show i+a = i+0 by rw [← eq, h, add_zero]))
  obtain ⟨r, hr, hr', atZero, hstep⟩ := lift_shift q a (outside 0 a hout) free hq
  exact ⟨r, hr, hr', atZero, fun t j => (congrFun (hstep t) (e j)).trans (agree t j)⟩

theorem fixed_moved_card {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun i => p i = i)).card +
      (Finset.univ.filter (fun i => p i ≠ i)).card = n := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => p i = i))

/-- Counting derangements on chosen supports gives a weighted lower bound on a level. -/
theorem weighted_support (n k : ℕ) (w : ℕ → ℕ) :
    (∑ j ∈ Finset.range (n + 1), n.choose j *
      (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧
          ∀ i, p i ≠ i)).card * w (n - j)) ≤
    ∑ p ∈ (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k),
        w ((Finset.univ.filter fun i => p i = i).card) := by
  let target := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun q =>
    IsLeast {t : ℕ | (step^[t]) (fun i => q i) = id} k
  let size (q : Equiv.Perm (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).filter fun i => q i ≠ i).card
  have per_size (j : ℕ) :
      n.choose j * (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧
          ∀ i, p i ≠ i)).card ≤ (target.filter fun q => size q = j).card := by
    let sets := (Finset.univ : Finset (Fin n)).powersetCard j
    let ders := (Finset.univ : Finset (Equiv.Perm (Fin j))).filter fun p =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i
    let emb (s : sets) : Fin j ↪o Fin n :=
      s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
    have lift (u : sets × ders) : ∃ q : Equiv.Perm (Fin n),
        IsLeast {t : ℕ | (step^[t]) (fun i => q i) = id} k ∧
        (∀ i, q (emb u.1 i) = emb u.1 (u.2.val i)) ∧
        (∀ z, z ∈ u.1.val ↔ q z ≠ z) := by
      have hp : IsLeast {t : ℕ | (step^[t]) (fun i => u.2.val i) = id} k ∧
          ∀ i, u.2.val i ≠ i := (Finset.mem_filter.mp u.2.property).2
      obtain ⟨q, hq, agree, outside⟩ := pad_trajectory u.2.val (emb u.1) hp.1
      refine ⟨q, hq, agree 0, ?_⟩
      intro z
      change z ∈ (u.1.val : Set (Fin n)) ↔ q z ≠ z
      have range_eq : Set.range (emb u.1) = (u.1.val : Set (Fin n)) :=
        Finset.range_orderEmbOfFin _ _
      rw [← range_eq]
      constructor
      · rintro ⟨i, rfl⟩ h
        have eq : q (emb u.1 i) = emb u.1 (u.2.val i) := agree 0 i
        exact hp.2 i ((emb u.1).injective (eq.symm.trans h))
      · intro moved
        by_contra h
        exact moved (outside 0 z h)
    let extend (u : sets × ders) : Equiv.Perm (Fin n) := Classical.choose (lift u)
    have spec (u : sets × ders) := Classical.choose_spec (lift u)
    let f (u : sets × ders) : (target.filter fun q => size q = j) := by
      refine ⟨extend u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (spec u).1⟩, ?_⟩⟩
      have h : ((Finset.univ : Finset (Fin n)).filter fun z => extend u z ≠ z) = u.1.val := by
        ext z
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ((spec u).2.2 z).symm
      change ((Finset.univ : Finset (Fin n)).filter fun z => extend u z ≠ z).card = j
      rw [h]
      exact (Finset.mem_powersetCard.mp u.1.property).2
    have inj : Function.Injective f := by
      rintro ⟨s, p⟩ ⟨t, q⟩ h
      have eq : extend (s, p) = extend (t, q) := congrArg Subtype.val h
      have hs : s = t := by
        apply Subtype.ext
        ext z
        calc
          z ∈ s.val ↔ extend (s, p) z ≠ z := (spec (s, p)).2.2 z
          _ ↔ extend (t, q) z ≠ z := by rw [eq]
          _ ↔ z ∈ t.val := ((spec (t, q)).2.2 z).symm
      subst t
      apply congrArg (fun r => (s, r))
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply (emb s).injective
      calc
        emb s (p.val i) = extend (s, p) (emb s i) := ((spec (s, p)).2.1 i).symm
        _ = extend (s, q) (emb s i) := congrArg (fun r : Equiv.Perm (Fin n) => r (emb s i)) eq
        _ = emb s (q.val i) := (spec (s, q)).2.1 i
    simpa only [Fintype.card_prod, Fintype.card_coe, sets, ders,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
      Fintype.card_le_of_injective f inj
  have fits (q : Equiv.Perm (Fin n)) (_ : q ∈ target) :
      size q ∈ Finset.range (n + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    simpa only [size, Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter fun i => q i ≠ i)
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (target.filter fun q => size q = j).card * w (n - j) :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (per_size j)
    _ = ∑ j ∈ Finset.range (n + 1), ∑ q ∈ (target.filter fun q => size q = j), w (n - j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (Finset.sum_const_nat fun _ _ => rfl).symm
    _ = ∑ q ∈ target, w (n - size q) :=
      Finset.sum_fiberwise_of_maps_to' fits (fun j => w (n - j))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      have h : (Finset.univ.filter (fun i => q i = i)).card + size q = n :=
        fixed_moved_card q
      have hfixed : n - size q = (Finset.univ.filter fun i => q i = i).card := by omega
      exact congrArg w hfixed

/-- Counting derangements on chosen supports gives a lower bound on the size of a level. -/
theorem support_bound (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), n.choose j *
      (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧
          ∀ i, p i ≠ i)).card) ≤ count n k := by
  have h := weighted_support n k (fun _ => 1)
  simp only [Nat.mul_one, Finset.sum_const, nsmul_eq_mul] at h
  exact h

/-- A permutation contributes once unmarked and once for each marked fixed position. -/
theorem marked_support (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), n.choose j *
      (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧
          ∀ i, p i ≠ i)).card * (n - j + 1)) ≤
    ∑ p ∈ (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k),
        ((Finset.univ.filter fun i => p i = i).card + 1) :=
  weighted_support n k (fun j => j + 1)

/-- The new permutation determines the pivot by its value at zero.
One extra bit determines which endpoint was inserted. -/
theorem count_marked (m k : ℕ) :
    (∑ p ∈ (Finset.univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k),
        ((Finset.univ.filter fun i => p i = i).card + 1)) ≤ 2 *
    (Finset.univ.filter (fun p : Equiv.Perm (Fin (m+2)) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i)).card := by
  classical
  let L := Finset.univ.filter fun p : Equiv.Perm (Fin m) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k
  let D := {p : Equiv.Perm (Fin (m+2)) //
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i}
  choose S hS choices using fun p : Equiv.Perm (Fin m) => many_ranks p
  let B : Finset (Σ _ : Equiv.Perm (Fin m), Fin (m+2)) := L.sigma S
  let P (x : ↥B) := x.val.1
  let a (x : ↥B) := x.val.2
  have hp (x : ↥B) : IsLeast {t : ℕ | (step^[t]) (fun i => P x i) = id} k :=
    (Finset.mem_filter.mp (Finset.mem_sigma.mp x.property).1).2
  choose e b ha hout safe rank using fun x : ↥B =>
    choices (P x) (a x) (Finset.mem_sigma.mp x.property).2
  choose r hr free pivot back using fun x : ↥B =>
    prepend_aux (P x) (hp x) (e x) (a x) (ha x) (hout x) (safe x)
  let code (x : ↥B) : Fin 2 × D := (b x, ⟨r x, hr x, free x⟩)
  have inj : Function.Injective code := by
    intro p q hc
    have hb : b p = b q := congrArg Prod.fst hc
    have h : r p = r q := congrArg (fun x : Fin 2 × D => x.2.val) hc
    have he : a p = a q := by rw [← pivot p, ← pivot q, h]
    have hemb : e p = e q := by
      apply RelEmbedding.ext
      intro i
      apply Fin.ext
      rw [rank p, rank q, hb, he]
    have same : P p = P q := by
      apply Equiv.ext
      intro i
      have hread : step (fun x => r p x) (e p i) = e p (P p i) := back p 0 i
      rw [h, hemb] at hread
      exact (e q).injective (hread.symm.trans (back q 0 i))
    exact Subtype.ext (Sigma.ext same (heq_of_eq he))
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
  unfold D at h
  rw [Fintype.card_subtype] at h
  apply le_trans _ h
  unfold B
  rw [Finset.card_sigma]
  exact Finset.sum_le_sum (fun q _ => hS q)

theorem derangement_bound (m k : ℕ) : count m k ≤ 2 *
    (Finset.univ.filter (fun p : Equiv.Perm (Fin (m+2)) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i)).card := by
  apply le_trans _ (count_marked m k)
  let L := Finset.univ.filter fun p : Equiv.Perm (Fin m) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k
  have one : count m k = ∑ _p ∈ L, 1 := by simp [L, count]
  rw [one]
  exact Finset.sum_le_sum (fun q _ => Nat.succ_le_succ (Nat.zero_le _))

theorem layer_recurrence (m k : ℕ) :
    (∑ j ∈ Finset.range (m+1), m.choose j *
      (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧
          ∀ i, p i ≠ i)).card * (m-j+1)) ≤ 2 *
    (Finset.univ.filter (fun p : Equiv.Perm (Fin (m+2)) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i)).card :=
  le_trans (marked_support m k) (count_marked m k)

/-- The one-step level is large enough to initiate the lower-bound induction. -/
theorem start_lower (n : ℕ) : 2 ^ n ≤ 2 * count n 1 + 2 := by
  cases n with
  | zero => simp
  | succ m =>
    let D (j : ℕ) := (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 1 ∧ ∀ i, p i ≠ i)).card
    have identity (j : ℕ) : 1 ≤ count j 0 := by
      unfold count
      exact Finset.card_pos.mpr ⟨Equiv.refl _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl, fun t _ => Nat.zero_le t⟩⟩
    have has_derangement (j : ℕ) : 1 ≤ D (j + 2) := by
      have h := (identity j).trans (derangement_bound j 0)
      change 1 ≤ 2 * D (j + 2) at h
      omega
    have lower : (∑ j ∈ Finset.range m, (m + 1).choose (j + 2)) ≤ count (m + 1) 1 := by
      calc
        _ ≤ ∑ j ∈ Finset.range m, (m + 1).choose (j + 2) * D (j + 2) := by
          apply Finset.sum_le_sum
          intro j _
          simpa only [Nat.mul_one] using
            Nat.mul_le_mul_left ((m + 1).choose (j + 2)) (has_derangement j)
        _ ≤ ∑ j ∈ Finset.range ((m + 1) + 1), (m + 1).choose j * D j := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
        _ ≤ _ := support_bound (m + 1) 1
    have total := Nat.sum_range_choose (m + 1)
    rw [Finset.sum_range_succ', Finset.sum_range_succ',
      Nat.choose_zero_right, Nat.choose_one_right] at total
    change (∑ j ∈ Finset.range m, (m + 1).choose (j + 2)) + (m + 1) + 1 =
      2 ^ (m + 1) at total
    have growth (a : ℕ) : 2 * (a + 1) ≤ 2 ^ (a + 1) := by
      induction a with
      | zero => decide
      | succ a ih =>
        rw [pow_succ]
        omega
    have h := growth m
    change 2 ^ (m + 1) ≤ 2 * count (m + 1) 1 + 2
    omega

/-- On m+d+2 positions, place a derangement on a chosen support of size d+2+i.
Distinct supports cannot give the same permutation. -/
theorem append_pair (m d k : ℕ) :
    (∑ i ∈ Finset.range (m+1), count (i+d) k * m.choose i) ≤
      2 * count (m+(d+2)) (k+1) := by
  let D (j : ℕ) := (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i)).card
  let A (j : ℕ) := (m+(d+2)).choose j * D j
  have row : (∑ j ∈ Finset.range (m+(d+2)+1), A j) ≤ count (m+(d+2)) (k+1) :=
    support_bound _ _
  have part : (∑ i ∈ Finset.range (m+1), A (d+2+i)) ≤ count (m+(d+2)) (k+1) := by
    rw [show m+(d+2)+1 = d+2+(m+1) by omega, Finset.sum_range_add] at row
    exact le_trans (Nat.le_add_left _ _) row
  apply le_trans _ (Nat.mul_le_mul_left 2 part)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hc : m.choose i ≤ (m+(d+2)).choose (d+2+i) := by
    rw [← Nat.choose_symm him, ← Nat.choose_symm (show d+2+i ≤ m+(d+2) by omega),
      show m+(d+2)-(d+2+i) = m-i by omega]
    exact Nat.choose_le_choose _ (by omega)
  have hd : count (i+d) k ≤ 2 * D (d+2+i) := by
    rw [show d+2+i = i+d+2 by omega]
    exact derangement_bound (i+d) k
  exact (Nat.mul_le_mul hd hc).trans_eq (by unfold A; ring)

private theorem binomial_sum (x m : ℕ) :
    (∑ i ∈ Finset.range (m+1), x^i * m.choose i) = (x+1)^m := by
  rw [add_pow]
  simp only [one_pow, mul_one, Nat.cast_id]

/-- For each positive k the count grows at least exponentially in n. -/
theorem many (k m : ℕ) : (k+1)^m ≤ 2^k * count (m+2*k) k := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, Nat.add_zero, mul_zero, one_mul, Nat.zero_add, one_pow]
    unfold count
    apply Finset.card_pos.mpr
    refine ⟨Equiv.refl _, (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩
    exact ⟨rfl, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [← binomial_sum, pow_succ, mul_assoc, Nat.mul_succ 2 k]
    apply le_trans _ (Nat.mul_le_mul_left _ (append_pair m (2*k) k))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (ih i)

/-- Start the induction with actual one-step rotations to save two positions. -/
theorem improved (k m : ℕ) :
    (k+2)^m ≤ 2^(k+1) * count (m+2*k) (k+1) + 2 * (k+1)^m := by
  induction k generalizing m with
  | zero => simpa using start_lower m
  | succ k ih =>
    have first := Nat.mul_le_mul_left (2^(k+1)) (append_pair m (2*k) (k+1))
    have rhs :
        2^(k+1) * (2 * count (m+(2*k+2)) (k+1+1)) =
        2^(k+1+1) * count (m+2*(k+1)) (k+1+1) := by
      rw [pow_succ 2 (k+1), mul_assoc, Nat.mul_succ 2 k]
    rw [rhs] at first
    change (k+2+1)^m ≤ 2^(k+1+1) * count (m+2*(k+1)) (k+1+1) + 2 * (k+1+1)^m
    apply le_trans _ (Nat.add_le_add_right first (2*(k+1+1)^m))
    rw [← binomial_sum (k+2) m, ← binomial_sum (k+1) m, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact (Nat.mul_le_mul_right (m.choose i) (ih i)).trans_eq (by ring)

/-- A purely numerical sufficient test for an adjacent comparison. -/
theorem early (n k : ℕ) (hn : 2*k ≤ n)
    (hc : 2^(k+1) * n.descFactorial k * (k+1)^(n-k) + 2 * (k+1)^(n-2*k)
        ≤ (k+2)^(n-2*k)) :
    count n k ≤ count n (k+1) := by
  have upper : count n k ≤ n.descFactorial k * (k+1)^(n-k) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (n-k))
    rw [← mul_assoc, Nat.factorial_mul_descFactorial (by omega : k ≤ n),
      mul_comm _ (count n k)]
    exact OptimistCodes.catalogue_bound n k (by omega)
  have lower := improved k (n-2*k)
  rw [Nat.sub_add_cancel hn] at lower
  have both := Nat.le_of_add_le_add_right (hc.trans lower)
  rw [mul_assoc] at both
  exact upper.trans (Nat.le_of_mul_le_mul_left both (by positivity))

/-- The exact numerical test propagates from n to n+1 once the lower-to-upper
bound ratio is nondecreasing. -/
theorem onward {k n : ℕ} (hn : 2*k ≤ n) (hc : k*(k+2) ≤ n+1)
    (h : 2^(k+1) * n.descFactorial k * (k+1)^(n-k) + 2 * (k+1)^(n-2*k)
      ≤ (k+2)^(n-2*k)) :
    2^(k+1) * (n+1).descFactorial k * (k+1)^(n+1-k) + 2 * (k+1)^(n+1-2*k)
      ≤ (k+2)^(n+1-2*k) := by
  let A := 2^(k+1) * n.descFactorial k * (k+1)^(n-k)
  let B := 2 * (k+1)^(n-2*k)
  have key : (n+1)*(k+1) ≤ (n+1-k)*(k+2) := by
    have e : (n+1-k)*(k+2) + k*(k+2) = (n+1)*(k+2) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega : k ≤ n+1)]
    nlinarith
  have key' : (n+1-k)*(k+1) ≤ (n+1-k)*(k+2) := Nat.mul_le_mul_left _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1-k by omega)
  rw [show n+1-k = n-k+1 by omega, show n+1-2*k = n-2*k+1 by omega,
    pow_succ (k+1) (n-k), pow_succ (k+1) (n-2*k), pow_succ (k+2) (n-2*k)]
  have ds : (n-k+1)*(n+1).descFactorial k = (n+1)*n.descFactorial k := by
    rw [show n-k+1 = n+1-k by omega, Nat.succ_descFactorial]
  have ge : (n-k+1) = n+1-k := by omega
  calc
    _ = (n+1)*(k+1)*A + (n+1-k)*(k+1)*B := by
      have aux := congrArg (fun x => x * 2^(k+1) * (k+1)^(n-k) * (k+1)) ds
      unfold A B
      rw [← ge]
      linarith only [aux]
    _ ≤ (n+1-k)*(k+2)*A + (n+1-k)*(k+2)*B :=
      Nat.add_le_add (Nat.mul_le_mul_right _ key) (Nat.mul_le_mul_right _ key')
    _ = (n+1-k)*(k+2)*(A+B) := (mul_add _ _ _).symm
    _ ≤ (n+1-k)*(k+2)*(k+2)^(n-2*k) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [ge]; ring

theorem comparison_from (k B : ℕ) (hb : 2*k ≤ B) (hk : k*(k+2) ≤ B+1)
    (h : 2^(k+1) * B.descFactorial k * (k+1)^(B-k) + 2 * (k+1)^(B-2*k)
      ≤ (k+2)^(B-2*k)) (n : ℕ) (hn : B ≤ n) :
    count n k ≤ count n (k+1) := by
  apply early n k (by omega)
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact onward (by omega) (by omega) ih

theorem first_two (n k : ℕ) (hn : 15 ≤ n) (hk : k ≤ 1) :
    count n k ≤ count n (k+1) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact comparison_from 0 15 (by decide) (by decide) (by decide) n hn
  · exact comparison_from 1 15 (by decide) (by decide) (by decide) n hn

theorem second_to_third (n : ℕ) (hn : 46 ≤ n) :
    count n 2 ≤ count n 3 :=
  comparison_from 2 46 (by decide) (by decide) (by decide) n hn

private theorem succ_le_two_pow (c : ℕ) : c + 1 ≤ 2^c := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [pow_succ]
    omega

private theorem pow_first_two (a j : ℕ) :
    a^(j + 1) + (j + 1)*a^j ≤ (a + 1)^(j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = (a^(j + 1) + (j + 1)*a^j)*a + a^(j + 1) := by
        rw [pow_succ a (j + 1), pow_succ a j]
        ring
      _ ≤ (a^(j + 1) + (j + 1)*a^j)*(a + 1) := by
        rw [Nat.mul_succ]
        exact Nat.add_le_add_left (Nat.le_add_right _ _) _
      _ ≤ _ := by
        rw [pow_succ (a + 1) (j + 1)]
        exact Nat.mul_le_mul_right _ ih

/-- The comparison propagates once the new dimension exceeds the falling-factorial threshold. -/
theorem propagate_bound {k n : ℕ} (hn : 2*(k + 1) ≤ n) (hk : k*(k + 2) ≤ n + 1)
    (h : 2^(k + 1) * n.descFactorial k * (k + 1)^(n - k) ≤ (k + 2)^(n - 2*(k + 1))) :
    2^(k + 1) * (n + 1).descFactorial k * (k + 1)^(n + 1 - k) ≤
      (k + 2)^(n + 1 - 2*(k + 1)) := by
  let a := k + 1
  let b := k + 2
  let p := n + 1 - k
  have hp : 0 < p := by dsimp only [p]; omega
  have hleft : n + 1 - k = (n - k) + 1 := by omega
  have hright : n + 1 - 2*a = (n - 2*a) + 1 := by dsimp only [a]; omega
  have hdesc : p * (n + 1).descFactorial k = (n + 1)*n.descFactorial k :=
    Nat.succ_descFactorial n k
  have hbalance : a*(n + 1) ≤ b*p := by
    have hpk : p + k = n + 1 := by dsimp only [p]; omega
    have hsplit : b*p + b*k = b*(n + 1) := by rw [← Nat.mul_add, hpk]
    have hcost : b*k ≤ n + 1 := by simpa only [b, Nat.mul_comm] using hk
    have hsucc : b*(n + 1) = a*(n + 1) + (n + 1) := by dsimp only [a, b]; ring
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  change p * (2^a * (n + 1).descFactorial k * a^(n + 1 - k)) ≤ p * b^(n + 1 - 2*a)
  calc
    _ = (p * (n + 1).descFactorial k) * (2^a * a^(n - k) * a) := by
      rw [hleft, pow_succ]
      ring
    _ = (a*(n + 1)) * (2^a * n.descFactorial k * a^(n - k)) := by
      rw [hdesc]
      ring
    _ ≤ (b*p) * b^(n - 2*a) := Nat.mul_le_mul hbalance h
    _ = _ := by
      rw [hright, pow_succ]
      ring

/-- A power of two bounding the level gives an explicit dimension threshold. -/
theorem explicit_bound (k c n : ℕ) (hc : k + 1 ≤ 2^c)
    (hn : 2*(k + 1) + 4*(k + 1)^2*(c + 1) ≤ n) :
    2^(k + 1) * n.descFactorial k * (k + 1)^(n - k) ≤ (k + 2)^(n - 2*(k + 1)) := by
  let a := k + 1
  let r := 4*a*(c + 1)
  let N := 2*a + 4*a^2*(c + 1)
  let b := 3*c + 3
  have ha : 1 ≤ a := by dsimp only [a]; omega
  have hN : N = 2*a + a*r := by dsimp only [N, r]; ring
  have haSq : a ≤ a^2 := by
    simpa only [pow_two, Nat.one_mul] using Nat.mul_le_mul_right a ha
  have hsmall : N ≤ 6*(c + 1)*a^2 := by
    have hmul : a ≤ (c + 1)*a^2 := by
      calc
        a ≤ a^2 := haSq
        _ ≤ (c + 1)*a^2 := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (a^2) (Nat.succ_pos c)
    calc
      N = 2*a + 4*(c + 1)*a^2 := by dsimp only [N]; ring
      _ ≤ 2*((c + 1)*a^2) + 4*(c + 1)*a^2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmul) _
      _ = _ := by ring
  have hpower : N ≤ 2^b := by
    calc
      N ≤ 6*(c + 1)*a^2 := hsmall
      _ ≤ 8 * (2^c) * (2^c)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) (succ_le_two_pow c))
          (Nat.pow_le_pow_left hc 2)
      _ = (2^c)^3 * 2^3 := by ring
      _ = 2^b := by
        dsimp only [b]
        rw [pow_add, Nat.mul_comm 3 c, pow_mul]
  have hbudget : a + b*k + c*(a + 1) ≤ r := by
    have heq : a + b*k + c*(a + 1) + (2*c + 3) = r := by
      dsimp only [a, b, r]
      ring
    omega
  have hpref : 2^a * N.descFactorial k * a^(a + 1) ≤ 2^r := by
    calc
      _ ≤ 2^a * N^k * a^(a + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow N k))
      _ ≤ 2^a * (2^b)^k * (2^c)^(a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpower k))
          (Nat.pow_le_pow_left hc (a + 1))
      _ = 2^(a + b*k + c*(a + 1)) := by
        rw [← pow_mul 2 b k, ← pow_mul 2 c (a + 1),
          ← pow_add 2 a (b*k), ← pow_add 2 (a + b*k) (c*(a + 1))]
      _ ≤ 2^r := Nat.pow_le_pow_right (by decide) hbudget
  have hdouble : 2*a^a ≤ (a + 1)^a := by
    calc
      2*a^a = a^a + a^a := two_mul _
      _ = a^a + a*a^k := congrArg (fun x => a^a + x) (pow_succ' a k)
      _ ≤ (a + 1)^a := pow_first_two a k
  have hbase : 2^a * N.descFactorial k * a^(N - k) ≤ (a + 1)^(N - 2*a) := by
    have hka : k + 1 = a := rfl
    have hleft : N - k = (a + 1) + a*r := by omega
    have hright : N - 2*a = a*r := by omega
    rw [hleft, hright, pow_add]
    calc
      _ = (2^a * N.descFactorial k * a^(a + 1)) * a^(a*r) := by ring
      _ ≤ 2^r * a^(a*r) := Nat.mul_le_mul_right _ hpref
      _ = (2*a^a)^r := by rw [mul_pow, pow_mul a a r]
      _ ≤ ((a + 1)^a)^r := Nat.pow_le_pow_left hdouble r
      _ = _ := (pow_mul (a + 1) a r).symm
  have hNdim : 2*a ≤ N := by omega
  have hNprod : k*(k + 2) ≤ N := by
    have hprod : k*(k + 2) + 1 = a^2 := by dsimp only [a]; ring
    have hscale : a^2 ≤ 4*a^2*(c + 1) := by
      calc
        a^2 = 1*a^2*1 := by simp
        _ ≤ 4*a^2*(c + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.succ_pos c)
    dsimp only [N]
    omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n from hn)
  clear hn
  induction s with
  | zero => exact hbase
  | succ s ih =>
    apply propagate_bound _ _ ih
    · change 2*a ≤ N + s
      omega
    · omega

/-- Each number stores a permutation in base n, starting at position zero.
Re-encoding proves that different codes give different permutations. -/
theorem rotations_cert (n : ℕ) [NeZero n] (l : List ℕ)
    (ord : l.IsChain (· < ·))
    (ok : ∀ x ∈ l,
      let p := fun i : Fin n => Fin.ofNat n (x / n^i.val)
      (List.ofFn p).Nodup ∧ (∀ i, p i ≠ i) ∧ (∃ i, step p i ≠ i) ∧
      (∀ i, step (step p) i = i) ∧
      (List.finRange n).foldr (fun i v => (p i).val + n*v) 0 = x) :
    l.length ≤ (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i)).card := by
  let D := Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i)
  let key (p : Equiv.Perm (Fin n)) :=
    (List.finRange n).foldr (fun i v => (p i).val + n*v) 0
  have nodup : l.Nodup := (List.isChain_iff_pairwise.mp ord).imp (fun h => ne_of_lt h)
  rw [← List.toFinset_card_of_nodup nodup]
  apply le_trans _ (Finset.card_image_le (s := D) (f := key))
  apply Finset.card_le_card
  intro x hx
  let p := fun i : Fin n => Fin.ofNat n (x / n^i.val)
  obtain ⟨hp, h0, ⟨i, hi⟩, h2, hk⟩ := ok x (List.mem_toFinset.mp hx)
  have inj : Function.Injective p := List.nodup_ofFn.mp hp
  let q := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
  refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h0⟩, hk⟩
  refine ⟨?_, ?_⟩
  · exact funext h2
  · intro t ht
    change (step^[t]) p = id at ht
    by_contra bad
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · exact h0 0 (congrFun ht 0)
    · exact hi (congrFun ht i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cert4 : 6 ≤ (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i)).card := by
  exact rotations_cert 4 [
      27, 30, 75, 114, 141, 177]
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cert5 : 34 ≤ (Finset.univ.filter (fun p : Equiv.Perm (Fin 5) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i)).card := by
  exact rotations_cert 5 ([
     238, 242, 294, 298, 346, 366, 542, 714, 722, 738,
     894, 898, 954, 1138, 1142, 1202, 1294, 1298, 1346, 1366,
     1394, 1454, 1478, 1766, 1778, 1826, 1914, 1922, 1986, 2014,
     2022, 2102] ++
    [
     2146, 2386])
    (by decide +kernel) (by
      simp only [List.forall_mem_append]
      repeat' first | apply And.intro | decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cert6 : 138 ≤ (Finset.univ.filter (fun p : Equiv.Perm (Fin 6) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i)).card := by
  exact rotations_cert 6 ([
     1935, 2355, 2535, 2540, 2950, 3010, 3015, 3595, 3655, 3805,
     3835, 4385, 4390, 4525, 4805, 4945, 5125, 6820, 6860, 6975,
     7045, 7075, 7400, 8375, 8415, 8765, 8780, 8835, 8840, 8980,
     8990, 9015] ++
    [
     10510, 10570, 10575, 11470, 11825, 11840, 11870, 12125, 12130, 12245,
     12770, 12890, 14415, 14420, 15140, 15230, 15910, 15970, 15975, 16475,
     16555, 16615, 16695, 16765, 16795, 16990, 17015, 17025, 17050, 17745,
     17825, 17895] ++
    [
     17950, 17955, 18075, 19505, 19685, 19690, 19805, 20345, 22095, 22165,
     22195, 22270, 22275, 22915, 22935, 23005, 23720, 23740, 23750, 23825,
     23830, 24385, 24470, 24565, 24800, 24820, 24830, 25085, 25090, 25205,
     25720, 25730] ++
    [
     25850, 25985, 25990, 26125, 26165, 26285, 26320, 26815, 26825, 27040,
     29965, 30040, 30265, 30280, 30685, 31520, 31595, 32240, 32305, 32525,
     32595, 32600, 32855, 32865, 32945, 33015, 33500, 33755, 33765, 33835,
     33935, 33945] ++
    [
     34025, 34095, 35045, 35185, 35225, 35240, 35455, 36110, 37705, 38125])
    (by decide +kernel) (by
      simp only [List.forall_mem_append]
      repeat' first | apply And.intro | decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cert7 : 466 ≤ (Finset.univ.filter (fun p : Equiv.Perm (Fin 7) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i)).card := by
  exact rotations_cert 7 ([
     23943, 31083, 32175, 32847, 33141, 33147, 38049, 38259, 38343, 38349,
     41493, 47181, 47307, 47853, 47895, 49575, 49659, 49911, 49953, 53841,
     55809, 55893, 55899, 56691, 56925, 57555, 63435, 64107, 64695, 65385,
     66459, 66753] ++
    [
     72567, 74271, 75207, 75213, 75447, 76215, 76749, 79995, 80109, 81453,
     83421, 83511, 105123, 105177, 106209, 106263, 107199, 107283, 107535, 107577,
     108819, 109005, 109677, 109971, 113409, 113613, 113709, 113751, 114291, 124017,
     124731, 124785] ++
    [
     125817, 125871, 126783, 126807, 126891, 127143, 127185, 130563, 131193, 131217,
     131343, 131925, 131931, 133017, 133593, 133611, 133689, 133695, 133935, 133947,
     133983, 153297, 153507, 153591, 153597, 158799, 163587, 165855, 165939, 170025,
     170109, 170343] ++
    [
     170361, 170403, 173115, 173199, 173205, 174291, 174963, 182709, 182751, 183867,
     184221, 184389, 185835, 186759, 186909, 187197, 187203, 192345, 192411, 192807,
     192813, 193017, 193839, 197721, 199551, 201021, 201147, 219453, 220125, 220419,
     220425, 224691] ++
    [
     227607, 230661, 230715, 231891, 232017, 239733, 239943, 240027, 240033, 244299,
     248751, 248865, 248991, 249441, 249537, 249579, 250269, 250323, 251259, 251343,
     251499, 251595, 251637, 253671, 253767, 253809, 254043, 254061, 254139, 254145,
     254349, 254385] ++
    [
     254397, 254433, 259587, 259641, 261225, 264429, 264435, 265527, 265635, 266199,
     266367, 266697, 266781, 266787, 267909, 268131, 268257, 268425, 286305, 286389,
     288363, 288447, 288453, 289539, 290211, 300501, 303159, 303201, 304317, 304671,
     305199, 305217] ++
    [
     305259, 306795, 307023, 307233, 309819, 310113, 310119, 310323, 311499, 336759,
     337695, 337779, 337935, 338031, 338073, 338727, 338811, 338817, 348321, 348363,
     348519, 349539, 349569, 349665, 356367, 357303, 357375, 357387, 357639, 357669,
     357681, 358335] ++
    [
     358419, 358425, 365721, 366633, 367221, 367929, 367971, 368127, 368985, 369147,
     369279, 370719, 370773, 371709, 371781, 371793, 372045, 372075, 372087, 374799,
     374883, 374889, 375975, 376647, 382071, 382647, 384393, 384423, 384435, 385905,
     386073, 387147] ++
    [
     387231, 387237, 388263, 388359, 388707, 388893, 389205, 389241, 389253, 389289,
     390381, 390723, 390879, 390975, 391053, 391059, 391269, 398661, 398889, 398955,
     399207, 399981, 399993, 401055, 401343, 401349, 402735, 420951, 423303, 423513,
     425067, 425361] ++
    [
     425367, 425571, 426747, 432921, 455421, 455715, 456453, 456915, 458679, 458865,
     458967, 458973, 459999, 466005, 466509, 466533, 467181, 475029, 475323, 475935,
     476061, 478473, 478575, 478581, 479607, 484821, 485511, 485613, 486789, 486879,
     488379, 488421] ++
    [
     489435, 489627, 489723, 489729, 492399, 492495, 492525, 492537, 494289, 494301,
     494511, 495333, 495339, 495543, 502077, 503547, 504747, 504843, 504873, 504885,
     506355, 506451, 506805, 506901, 506931, 506943, 508695, 508707, 508917, 511503,
     511797, 511803] ++
    [
     512007, 513183, 516405, 518985, 521673, 521793, 521799, 523335, 523731, 523749,
     524145, 524151, 524355, 525177, 525495, 525909, 525915, 526149, 526203, 526413,
     526461, 527589, 527931, 533331, 533751, 533763, 535785, 535803, 536163, 537189,
     573315, 576423] ++
    [
     576609, 576735, 578901, 579003, 579363, 579381, 583605, 584277, 592923, 596031,
     596217, 596889, 603213, 604095, 604185, 605961, 606063, 606591, 607323, 607329,
     610179, 611943, 612471, 612975, 613143, 619677, 622527, 623307, 623421, 623997,
     624453, 624483] ++
    [
     624579, 624585, 625785, 626349, 629145, 629157, 629439, 629451, 629607, 629703,
     630489, 639435, 640347, 641307, 641379, 641787, 641799, 641955, 642051, 643551,
     643563, 643845, 643857, 644013, 644109, 644883, 644895, 653613, 656235, 656253,
     657693, 658041] ++
    [
     658191, 658587, 658713, 660351, 660465, 660645, 660663, 660771, 662385, 662745,
     662985, 663039, 663063, 663405, 670245, 690621, 695409, 697677])
    (by decide +kernel) (by
      simp only [List.forall_mem_append]
      repeat' first | apply And.intro | decide +kernel)

/-- Numerical lower certificates for the second and third levels give their comparison. -/
theorem table_comparison (n : ℕ) (hn : 2 ≤ n) (u v : ℕ → ℕ)
    (small : ∀ j < 8, u j ≤
      (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} 2 ∧ ∀ i, p i ≠ i)).card)
    (left : v 0 = 0 ∧ v 1 = 0)
    (two : ∀ m < n, 8 ≤ m+2 → m+2 ≤ n →
      2 * u (m+2) ≤ ∑ j ∈ Finset.range (m+1),
        m.choose j * (if 2 ≤ j then 1 else 0) * (m-j+1))
    (three : ∀ m < n, m+2 ≤ n →
      2 * v (m+2) ≤ ∑ j ∈ Finset.range (m+1), m.choose j * u j * (m-j+1))
    (final : n.descFactorial 2 * 3^(n-2) ≤
      ∑ j ∈ Finset.range (n+1), n.choose j * v j) :
    count n 2 ≤ count n 3 := by
  let D (j k : ℕ) := (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i)).card
  have identity (j : ℕ) : 1 ≤ count j 0 := by
    unfold count
    exact Finset.card_pos.mpr ⟨Equiv.refl _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl, fun t _ => Nat.zero_le t⟩⟩
  have one (j : ℕ) : (if 2 ≤ j then 1 else 0) ≤ D j 1 := by
    split_ifs with hj
    · let m := j - 2
      have hm : m + 2 = j := by dsimp [m]; omega
      have h := (identity m).trans (derangement_bound m 0)
      change 1 ≤ 2 * D (m + 2) 1 at h
      rw [hm] at h
      omega
    · exact Nat.zero_le _
  have u_bound (j : ℕ) (hj : j ≤ n) : u j ≤ D j 2 := by
    by_cases hsmall : j < 8
    · exact small j hsmall
    · let m := j - 2
      have hm : m + 2 = j := by dsimp [m]; omega
      have htwo := two m (by omega) (by omega) (by omega)
      have hsum :
          (∑ a ∈ Finset.range (m+1), m.choose a * (if 2 ≤ a then 1 else 0) * (m-a+1)) ≤
            ∑ a ∈ Finset.range (m+1), m.choose a * D a 1 * (m-a+1) :=
        Finset.sum_le_sum fun a _ =>
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (one a))
      have hrec :
          (∑ a ∈ Finset.range (m+1), m.choose a * D a 1 * (m-a+1)) ≤
            2 * D (m+2) 2 := layer_recurrence m 1
      have h := htwo.trans (hsum.trans hrec)
      rw [hm] at h
      omega
  have v_bound (j : ℕ) (hj : j ≤ n) : v j ≤ D j 3 := by
    by_cases hsmall : j < 2
    · have cases_small : j = 0 ∨ j = 1 := by omega
      rcases cases_small with rfl | rfl
      · rw [left.1]; exact Nat.zero_le _
      · rw [left.2]; exact Nat.zero_le _
    · let m := j - 2
      have hm : m + 2 = j := by dsimp [m]; omega
      have hthree := three m (by omega) (by omega)
      have hsum :
          (∑ a ∈ Finset.range (m+1), m.choose a * u a * (m-a+1)) ≤
            ∑ a ∈ Finset.range (m+1), m.choose a * D a 2 * (m-a+1) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' : a ≤ n := (Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans (by omega)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (u_bound a ha'))
      have hrec :
          (∑ a ∈ Finset.range (m+1), m.choose a * D a 2 * (m-a+1)) ≤
            2 * D (m+2) 3 := layer_recurrence m 2
      have h := hthree.trans (hsum.trans hrec)
      rw [hm] at h
      omega
  have upper : count n 2 ≤ n.descFactorial 2 * 3^(n-2) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (n-2))
    rw [← mul_assoc, Nat.factorial_mul_descFactorial hn, mul_comm _ (count n 2)]
    exact OptimistCodes.catalogue_bound n 2 hn
  calc
    count n 2 ≤ n.descFactorial 2 * 3^(n-2) := upper
    _ ≤ ∑ j ∈ Finset.range (n+1), n.choose j * v j := final
    _ ≤ ∑ j ∈ Finset.range (n+1), n.choose j * D j 3 :=
      Finset.sum_le_sum fun j hj =>
        Nat.mul_le_mul_left _ (v_bound j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ ≤ count n 3 := support_bound n 3

private theorem quick_sum (n r : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range r, n.choose j * f j) =
      ((List.range r).map fun j => n.descFactorial j / j.factorial * f j).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih,
      Nat.choose_eq_descFactorial_div_factorial]
    simp

/- The table entries only witness lower bounds. Below size eight the second
column of nontrivial durations uses the explicit permutations. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_rows (n : ℕ) (hn : 15 ≤ n) (hu : n < 46) :
    count n 2 ≤ count n 3 := by
  let u (j : ℕ) := ([
     0, 0, 0, 0, 6, 34, 138, 466,
     106, 259, 603, 1362, 3016, 6589, 14257, 30628,
     65430, 139143, 294775, 622438, 1310548, 2752321, 5766957, 12058392,
     25165570, 52428523, 109051603, 226492090, 469761696, 973078149, 2013265513, 4160749132,
     8589934126, 17716739599, 36507221487, 75161927118, 154618822060, 317827579273, 652835028325, 1340029795648,
     2748779068698, 5634997091571, 11544872090827, 23639499996322, 48378511621240, 98956046498893] : List ℕ).getD j 0
  let v (j : ℕ) := ([
     0, 0, 0, 0, 0,
     0, 3, 47, 408, 2690,
     14435, 62409, 224450, 702277, 1997269,
     5383390, 14316753, 38915567, 110626189, 330695720,
     1030441327, 3299527734, 10720143007, 35036205129, 114614891058,
     374353798460, 1219456398879, 3960394941471, 12823179205164, 41399834141535,
     133299733695265, 428126658707148, 1371850813705075, 4386366131441089, 13996850555994297,
     44580024887152302, 141737844818934041, 449896564004108096, 1425811818894445563, 4512029848144642151,
     14258576925749584180, 44999350930658979198, 141837488761920049659, 446536726464579655125, 1404201316707695967958,
     4410933535528535433177] : List ℕ).getD j 0

  have two : ∀ m < 44, 8 ≤ m+2 →
      2*u (m+2) ≤ ((List.range (m+1)).map fun j =>
        m.descFactorial j / j.factorial * ((if 2 ≤ j then 1 else 0) * (m-j+1))).sum := by
    unfold u
    decide +kernel
  have three : ∀ m < 44,
      2*v (m+2) ≤ ((List.range (m+1)).map fun j =>
        m.descFactorial j / j.factorial * (u j * (m-j+1))).sum := by
    unfold u v
    decide +kernel
  have last : ∀ r < 46, 15 ≤ r → r.descFactorial 2 * 3^(r-2) ≤
      ((List.range (r+1)).map fun j => r.descFactorial j / j.factorial * v j).sum := by
    unfold v
    decide +kernel
  apply table_comparison n (by omega) u v
  · intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact cert4
    · exact cert5
    · exact cert6
    · exact cert7
  · exact ⟨rfl, rfl⟩
  · intro m _ hm hu'
    have h := two m (by omega) hm
    rw [← quick_sum m (m+1) (fun j => (if 2 ≤ j then 1 else 0) * (m-j+1))] at h
    simpa only [mul_assoc] using h
  · intro m _ hu'
    have h := three m (by omega)
    rw [← quick_sum m (m+1) (fun j => u j * (m-j+1))] at h
    simpa only [mul_assoc] using h
  · rw [quick_sum]
    exact last n hu hn

theorem first_three (n k : ℕ) (hn : 15 ≤ n) (hk : k ≤ 2) :
    count n k ≤ count n (k+1) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | lt
  · by_cases h : 46 ≤ n
    · exact second_to_third n h
    · exact low_rows n hn (by omega)
  · exact first_two n k hn (by omega)

theorem initial_interval (n k c : ℕ) (hc : k+1 ≤ 2^c)
    (hn : 2*(k+1) + 4*(k+1)^2*(c+1) ≤ n) :
    count n k ≤ count n (k+1) := by
  have h := explicit_bound k c n hc hn
  have lo := many (k+1) (n-2*(k+1))
  rw [Nat.sub_add_cancel (show 2*(k+1) ≤ n by omega)] at lo
  have between := h.trans lo
  rw [mul_assoc] at between
  apply le_trans _ (Nat.le_of_mul_le_mul_left between (by positivity))
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (n-k))
  rw [← mul_assoc, Nat.factorial_mul_descFactorial (by omega : k ≤ n), mul_comm _ (count n k)]
  exact OptimistCodes.catalogue_bound n k (by omega)

/-- The range in which the ratio of the simpler bounds decreases. -/
def H1 : Prop := ∀ n k : ℕ, 15 ≤ n → 3 ≤ k → 5*(k+1) ≤ n+1 →
  n+1 < k*(k+2) → count n k ≤ count n (k+1)

/-- The remaining rows where the sharper numerical test is inconclusive. -/
def H2 : Prop := ∀ n k : ℕ, 15 ≤ n → 3 ≤ k → 5*(k+1) ≤ n+1 →
  k*(k+2) ≤ n+1 → n < 2*(k+1) + 4*(k+1)^2*(Nat.clog 2 (k+1)+1) →
  (k+2)^(n-2*k) < 2^(k+1) * n.descFactorial k * (k+1)^(n-k) + 2 * (k+1)^(n-2*k) →
  count n k ≤ count n (k+1)

theorem main : H1 → H2 → OMA.R_oeis_a345453_R1.H1 := by
  intro h1 h2 n k hn hk
  by_cases low : k ≤ 2
  · exact first_three n k hn low
  have kd : 3 ≤ k := by omega
  have size : 5*(k+1) ≤ n+1 := by omega
  rcases lt_or_ge (n+1) (k*(k+2)) with hs | hs
  · exact h1 n k hn kd size hs
  rcases lt_or_ge n (2*(k+1) + 4*(k+1)^2*(Nat.clog 2 (k+1)+1)) with ht | ht
  · rcases lt_or_ge ((k+2)^(n-2*k))
        (2^(k+1) * n.descFactorial k * (k+1)^(n-k) + 2 * (k+1)^(n-2*k)) with h | h
    · exact h2 n k hn kd size hs ht h
    · exact early n k (by omega) h
  · exact initial_interval n k _ (Nat.le_pow_clog (by decide : 1 < 2) (k+1)) ht

end OMA.R_oeis_a345453_R1_H1_R1
