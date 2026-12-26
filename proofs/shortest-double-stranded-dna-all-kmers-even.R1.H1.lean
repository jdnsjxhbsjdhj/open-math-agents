import OMAReductions.R_shortest_double_stranded_dna_all_kmers_even_R1
import Mathlib

-- Credit: @longvvy

/-! Proof of `shortest-double-stranded-dna-all-kmers-even.R1.H1`:
for even `k ≥ 2`, any RC-complete circular DNA word of length `n` yields a fixed-point-free
involution `g` on the `4^(k/2)` RC-palindromic `k`-mers with
`(4^k + k * 4^(k/2) - ∑ p ∈ S, ov p (g p)) / 2 ≤ n`.

We build the RC-doubled de Bruijn multigraph `E` of excess edges after removing one full copy of
the `(k-1)`-order de Bruijn graph (`4^k` edges) and one copy of each palindrome (`4^(k/2)` edges).
Because `k - 1` is odd and `complement` has no fixed letters, `revComp` has no fixed vertices on
`Word (k - 1)`, while `E` is RC-symmetric and has even multiplicity on every palindrome.
Repeatedly tracing a directed walk from `head p` while simultaneously deleting each traversed edge
and its RC-twin pairs `p` with a distinct palindrome `q ≠ p` in `T`, preserving the exact balance
invariant and yielding the desired pairing `g`. -/

namespace OMA_shortest_dna_even_H1

open OMA.S_shortest_double_stranded_dna_all_kmers_even
open scoped BigOperators

/- ### Section 1: Basic properties of `complement`, `revComp`, `tail`, `head`, and `ov` -/

private lemma complement_involutive (a : Letter) : complement (complement a) = a := by
  apply Fin.ext
  change 3 - (3 - a.val) = a.val
  have := a.isLt
  omega

private lemma complement_ne_self (a : Letter) : complement a ≠ a := by
  intro h
  have hval : 3 - a.val = a.val := congrArg Fin.val h
  omega

private lemma revIndex_involutive {m : ℕ} (i : Fin m) : revIndex (revIndex i) = i := by
  apply Fin.ext
  change m - 1 - (m - 1 - i.val) = i.val
  have := i.isLt
  omega

private lemma revComp_involutive {m : ℕ} (x : Word m) : revComp (revComp x) = x := by
  funext i
  simp only [revComp, revIndex_involutive, complement_involutive]

private lemma revComp_injective {m : ℕ} : Function.Injective (@revComp m) :=
  Function.LeftInverse.injective revComp_involutive

private lemma revComp_ne_self_of_odd {m : ℕ} (hm : Odd m) (v : Word m) : revComp v ≠ v := by
  rcases hm with ⟨r, rfl⟩
  intro h
  have hi : r < 2 * r + 1 := by omega
  have hval := congrFun h ⟨r, hi⟩
  have hidx : revIndex ⟨r, hi⟩ = ⟨r, hi⟩ := by
    apply Fin.ext
    change (2 * r + 1) - 1 - r = r
    omega
  rw [revComp, hidx] at hval
  exact complement_ne_self (v ⟨r, hi⟩) hval

private def tail {k : ℕ} (e : Word k) : Word (k - 1) :=
  fun i => e ⟨i.val, by have := i.isLt; omega⟩

private def head {k : ℕ} (e : Word k) : Word (k - 1) :=
  fun i => e ⟨i.val + 1, by have := i.isLt; omega⟩

private lemma tail_revComp {k : ℕ} (hk : 1 ≤ k) (e : Word k) :
    tail (revComp e) = revComp (head e) := by
  funext i
  simp only [tail, head, revComp, revIndex]
  congr 2
  apply Fin.ext
  have := i.isLt
  dsimp only
  omega

private lemma head_revComp {k : ℕ} (_hk : 1 ≤ k) (e : Word k) :
    head (revComp e) = revComp (tail e) := by
  funext i
  simp only [tail, head, revComp, revIndex]
  congr 2
  apply Fin.ext
  have := i.isLt
  dsimp only
  omega

private lemma card_palindromes {k : ℕ} (he : Even k) :
    ((Finset.univ : Finset (Word k)).filter (fun p => revComp p = p)).card = 4 ^ (k / 2) := by
  classical
  rcases he with ⟨m, rfl⟩
  have hm_eq : (m + m) / 2 = m := by omega
  rw [hm_eq]
  have hcard_word : Fintype.card (Word m) = 4 ^ m := by
    simp [Word, Letter]
  rw [← hcard_word, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (p : Word (m + m)) _ => (fun i : Fin m => p ⟨i.val, by have := i.isLt; omega⟩))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hrc₁ : revComp p₁ = p₁ := (Finset.mem_filter.mp hp₁).2
    have hrc₂ : revComp p₂ = p₂ := (Finset.mem_filter.mp hp₂).2
    funext i
    by_cases hi : i.val < m
    · exact congrFun hEq ⟨i.val, hi⟩
    · have hj : m + m - 1 - i.val < m := by have := i.isLt; omega
      have h1 : p₁ i = complement (p₁ ⟨m + m - 1 - i.val, by omega⟩) := by
        have := congrFun hrc₁ i
        simpa [revComp, revIndex] using this.symm
      have h2 : p₂ i = complement (p₂ ⟨m + m - 1 - i.val, by omega⟩) := by
        have := congrFun hrc₂ i
        simpa [revComp, revIndex] using this.symm
      rw [h1, h2]
      exact congrArg complement (congrFun hEq ⟨m + m - 1 - i.val, hj⟩)
  · intro u _
    let p : Word (m + m) := fun i =>
      if h : i.val < m then u ⟨i.val, h⟩
      else complement (u ⟨m + m - 1 - i.val, by have := i.isLt; omega⟩)
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩, ?_⟩
    · funext i
      dsimp only [revComp, revIndex, p]
      by_cases hi : i.val < m
      · have hnot : ¬ (m + m - 1 - i.val < m) := by omega
        rw [dif_pos hi, dif_neg hnot, complement_involutive]
        congr 1
        apply Fin.ext
        dsimp only
        omega
      · have hlt : m + m - 1 - i.val < m := by have := i.isLt; omega
        rw [dif_neg hi, dif_pos hlt]
    · funext i
      dsimp only [p]
      rw [dif_pos i.isLt]

private noncomputable def ovDef (k : ℕ) (p q : Word k) : ℕ := by
  classical
  exact (Finset.range k).sup fun t =>
    if h : t < k then
      if (∀ i : Fin t, p ⟨k - t + i.val, by omega⟩ = q ⟨i.val, by omega⟩) then t else 0
    else 0

private lemma ovDef_le {k : ℕ} (hk : 1 ≤ k) (p q : Word k) : ovDef k p q ≤ k - 1 := by
  classical
  unfold ovDef
  refine Finset.sup_le fun t ht => ?_
  have htk : t < k := Finset.mem_range.mp ht
  split_ifs <;> omega

private lemma le_ovDef_of_overlap {k : ℕ} {p q : Word k} {t : ℕ} (htk : t < k)
    (hmatch : ∀ i : Fin t, p ⟨k - t + i.val, by omega⟩ = q ⟨i.val, by omega⟩) :
    t ≤ ovDef k p q := by
  classical
  unfold ovDef
  have hmem : t ∈ Finset.range k := Finset.mem_range.mpr htk
  have hle := Finset.le_sup (f := fun r =>
    if h : r < k then
      if (∀ i : Fin r, p ⟨k - r + i.val, by omega⟩ = q ⟨i.val, by omega⟩) then r else 0
    else 0) hmem
  simpa [htk, hmatch] using hle

private lemma ovDef_symm_of_pal {k : ℕ} {p q : Word k}
    (hp : revComp p = p) (hq : revComp q = q) :
    ovDef k p q = ovDef k q p := by
  have hle : ∀ {a b : Word k}, revComp a = a → revComp b = b → ovDef k a b ≤ ovDef k b a := by
    intro a b ha hb
    classical
    unfold ovDef
    refine Finset.sup_le fun t ht => ?_
    have htk : t < k := Finset.mem_range.mp ht
    rw [dif_pos htk]
    split_ifs with hmatch
    · refine le_ovDef_of_overlap htk fun i => ?_
      have hj : t - 1 - i.val < t := by omega
      have hm := hmatch ⟨t - 1 - i.val, hj⟩
      have hb_eq : b ⟨k - t + i.val, by omega⟩ = complement (b ⟨t - 1 - i.val, by omega⟩) := by
        have := congrFun hb ⟨k - t + i.val, by omega⟩
        rw [← this]
        simp only [revComp, revIndex]
        congr 2; apply Fin.ext; dsimp only; omega
      have ha_eq : a ⟨i.val, by omega⟩ = complement (a ⟨k - t + (t - 1 - i.val), by omega⟩) := by
        have := congrFun ha ⟨i.val, by omega⟩
        rw [← this]
        simp only [revComp, revIndex]
        congr 2; apply Fin.ext; dsimp only; omega
      rw [hb_eq, ha_eq, ← hm]
    · exact Nat.zero_le _
  exact le_antisymm (hle hp hq) (hle hq hp)

/- ### Section 2: Walks in the `(k-1)`-order de Bruijn graph and overlap distance -/

/-- A directed walk of length `t` in the `(k-1)`-order de Bruijn graph from `u` to `v`. -/
private inductive DBWalk (k : ℕ) : Word (k - 1) → Word (k - 1) → ℕ → Prop
  | nil (u : Word (k - 1)) : DBWalk k u u 0
  | snoc {u v w : Word (k - 1)} {t : ℕ} (h : DBWalk k u v t)
      (e : Word k) (ht : tail e = v) (hh : head e = w) : DBWalk k u w (t + 1)

private lemma dbWalk_shift {k : ℕ} {u v : Word (k - 1)} {t : ℕ} (h : DBWalk k u v t) :
    ∀ (i : ℕ) (hi : i + t < k - 1),
      v ⟨i, by omega⟩ = u ⟨i + t, hi⟩ := by
  induction h with
  | nil =>
    intro i hi
    simp
  | snoc _ e ht hh ih =>
    intro i hi
    rw [← hh]
    change (tail e) ⟨i + 1, by omega⟩ = _
    rw [ht, ih (i + 1) (by omega)]
    congr 1
    apply Fin.ext
    dsimp only
    omega

private lemma dist_le_of_dbWalk {k : ℕ} (hk : 2 ≤ k) {p q : Word k} {t : ℕ}
    (hw : DBWalk k (head p) (tail q) t) :
    (k - 1) - ovDef k p q ≤ t := by
  by_cases hlt : t < k - 1
  · let r : ℕ := k - 1 - t
    have hrk : r < k := by dsimp only [r]; omega
    have hmatch : ∀ i : Fin r, p ⟨k - r + i.val, by omega⟩ = q ⟨i.val, by omega⟩ := by
      intro i
      have hi : i.val + t < k - 1 := by have := i.isLt; dsimp only [r] at this; omega
      have hsh := dbWalk_shift hw i.val hi
      have hq_eq : (tail q) ⟨i.val, by omega⟩ = q ⟨i.val, by omega⟩ := rfl
      have hp_eq : (head p) ⟨i.val + t, hi⟩ = p ⟨k - r + i.val, by omega⟩ := by
        dsimp only [head]
        congr 1
        apply Fin.ext
        dsimp only [r]
        omega
      rw [← hp_eq, ← hq_eq, hsh]
    have hle : r ≤ ovDef k p q := le_ovDef_of_overlap hrk hmatch
    dsimp only [r] at hle
    omega
  · omega

/- ### Section 3: RC-symmetric excess multigraphs and twin-deletion pairing extraction -/

private def outDeg {k : ℕ} (E : Word k → ℕ) (v : Word (k - 1)) : ℕ :=
  ∑ e : Word k, if tail e = v then E e else 0

private def inDeg {k : ℕ} (E : Word k → ℕ) (v : Word (k - 1)) : ℕ :=
  ∑ e : Word k, if head e = v then E e else 0

private def srcCnt {k : ℕ} (T : Finset (Word k)) (v : Word (k - 1)) : ℕ :=
  ∑ p ∈ T, if head p = v then 1 else 0

private def snkCnt {k : ℕ} (T : Finset (Word k)) (v : Word (k - 1)) : ℕ :=
  ∑ p ∈ T, if tail p = v then 1 else 0

private def totalEdges {k : ℕ} (E : Word k → ℕ) : ℕ :=
  ∑ e : Word k, E e

/-- Delete one copy of `e` and one copy of `revComp e` from `E`. -/
private def delTwin {k : ℕ} (E : Word k → ℕ) (e : Word k) : Word k → ℕ :=
  fun x =>
    if revComp e = e then
      if x = e then E x - 2 else E x
    else
      if x = e ∨ x = revComp e then E x - 1 else E x

private lemma delTwin_symm {k : ℕ} {E : Word k → ℕ} (hE_symm : ∀ x, E (revComp x) = E x)
    (e : Word k) : ∀ x, delTwin E e (revComp x) = delTwin E e x := by
  intro x
  unfold delTwin
  by_cases h1 : revComp e = e
  · simp only [h1, ↓reduceIte]
    have hiff : revComp x = e ↔ x = e := by
      constructor
      · intro h; have := congrArg revComp h; rwa [revComp_involutive, h1] at this
      · intro h; rw [h, h1]
    by_cases hx : x = e
    · rw [if_pos (hiff.mpr hx), if_pos hx, hE_symm]
    · rw [if_neg (mt hiff.mp hx), if_neg hx, hE_symm]
  · simp only [h1, ↓reduceIte]
    have hiff : (revComp x = e ∨ revComp x = revComp e) ↔ (x = e ∨ x = revComp e) := by
      constructor
      · rintro (h | h)
        · right; have := congrArg revComp h; rwa [revComp_involutive] at this
        · left; exact revComp_injective h
      · rintro (h | h)
        · right; rw [h]
        · left; rw [h, revComp_involutive]
    by_cases hx : x = e ∨ x = revComp e
    · rw [if_pos (hiff.mpr hx), if_pos hx, hE_symm]
    · rw [if_neg (mt hiff.mp hx), if_neg hx, hE_symm]

private lemma delTwin_even {k : ℕ} {E : Word k → ℕ}
    (hE_even : ∀ p, revComp p = p → Even (E p)) (e : Word k) :
    ∀ p, revComp p = p → Even (delTwin E e p) := by
  intro p hp
  unfold delTwin
  split_ifs with h1 h2 h3
  · rcases hE_even p hp with ⟨r, hr⟩
    by_cases hr0 : r = 0
    · subst hr0; simp [hr]
    · refine ⟨r - 1, ?_⟩; omega
  · exact hE_even p hp
  · exfalso
    rcases h3 with rfl | hpe
    · exact h1 hp
    · rw [hpe, revComp_involutive] at hp
      exact h1 hp.symm
  · exact hE_even p hp

private lemma delTwin_totalEdges {k : ℕ} {E : Word k → ℕ}
    (hE_symm : ∀ x, E (revComp x) = E x)
    (hE_even : ∀ p, revComp p = p → Even (E p))
    {e : Word k} (he : 1 ≤ E e) :
    totalEdges (delTwin E e) + 2 = totalEdges E := by
  classical
  unfold totalEdges delTwin
  by_cases hpal : revComp e = e
  · have he2 : 2 ≤ E e := by
      rcases hE_even e hpal with ⟨r, hr⟩
      omega
    simp only [hpal, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    have hrest : ∑ x ∈ Finset.univ.erase e, (if x = e then E x - 2 else E x) =
        ∑ x ∈ Finset.univ.erase e, E x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg (Finset.mem_erase.mp hx).1]
    rw [if_pos rfl, hrest]
    omega
  · have hne : revComp e ≠ e := hpal
    have hre1 : 1 ≤ E (revComp e) := by rw [hE_symm]; exact he
    simp only [hpal, ↓reduceIte]
    have hmem_re : revComp e ∈ Finset.univ.erase e :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
      ← Finset.add_sum_erase _ _ hmem_re]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
        ← Finset.add_sum_erase _ _ hmem_re]
    have hrest : ∑ x ∈ (Finset.univ.erase e).erase (revComp e),
          (if x = e ∨ x = revComp e then E x - 1 else E x) =
        ∑ x ∈ (Finset.univ.erase e).erase (revComp e), E x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx1 : x ≠ revComp e := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [if_neg (by tauto)]
    rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), hrest]
    omega

private lemma delTwin_outDeg {k : ℕ} (hk : 1 ≤ k) {E : Word k → ℕ}
    (hE_symm : ∀ x, E (revComp x) = E x)
    (hE_even : ∀ p, revComp p = p → Even (E p))
    {e : Word k} (he : 1 ≤ E e) (v : Word (k - 1)) :
    outDeg (delTwin E e) v + (if tail e = v then 1 else 0) +
      (if revComp (head e) = v then 1 else 0) = outDeg E v := by
  classical
  unfold outDeg delTwin
  have htre : tail (revComp e) = revComp (head e) := tail_revComp hk e
  by_cases hpal : revComp e = e
  · have he2 : 2 ≤ E e := by rcases hE_even e hpal with ⟨r, hr⟩; omega
    have htv_eq : (revComp (head e) = v) ↔ (tail e = v) := by
      rw [← htre, hpal]
    simp only [hpal, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    have hrest : ∑ x ∈ Finset.univ.erase e, (if tail x = v then if x = e then E x - 2 else E x else 0) =
        ∑ x ∈ Finset.univ.erase e, (if tail x = v then E x else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg (Finset.mem_erase.mp hx).1]
    rw [hrest, if_pos rfl]
    by_cases htv : tail e = v
    · have hrv : revComp (head e) = v := htv_eq.mpr htv
      simp only [htv, hrv, ↓reduceIte]; omega
    · have hrv : revComp (head e) ≠ v := mt htv_eq.mp htv
      simp only [htv, hrv, ↓reduceIte]; omega
  · have hne : revComp e ≠ e := hpal
    have hre1 : 1 ≤ E (revComp e) := by rw [hE_symm]; exact he
    simp only [hpal, ↓reduceIte]
    have hmem_re : revComp e ∈ Finset.univ.erase e :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
      ← Finset.add_sum_erase _ _ hmem_re]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
        ← Finset.add_sum_erase _ _ hmem_re]
    have hrest : ∑ x ∈ (Finset.univ.erase e).erase (revComp e),
          (if tail x = v then if x = e ∨ x = revComp e then E x - 1 else E x else 0) =
        ∑ x ∈ (Finset.univ.erase e).erase (revComp e), (if tail x = v then E x else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx1 : x ≠ revComp e := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hne_or : ¬ (x = e ∨ x = revComp e) := by tauto
      simp only [hne_or, ↓reduceIte]
    rw [hrest, if_pos (Or.inl rfl), if_pos (Or.inr rfl), htre]
    split_ifs <;> omega

private lemma delTwin_inDeg {k : ℕ} (hk : 1 ≤ k) {E : Word k → ℕ}
    (hE_symm : ∀ x, E (revComp x) = E x)
    (hE_even : ∀ p, revComp p = p → Even (E p))
    {e : Word k} (he : 1 ≤ E e) (v : Word (k - 1)) :
    inDeg (delTwin E e) v + (if head e = v then 1 else 0) +
      (if revComp (tail e) = v then 1 else 0) = inDeg E v := by
  classical
  unfold inDeg delTwin
  have hhre : head (revComp e) = revComp (tail e) := head_revComp hk e
  by_cases hpal : revComp e = e
  · have he2 : 2 ≤ E e := by rcases hE_even e hpal with ⟨r, hr⟩; omega
    have hhv_eq : (revComp (tail e) = v) ↔ (head e = v) := by
      rw [← hhre, hpal]
    simp only [hpal, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    have hrest : ∑ x ∈ Finset.univ.erase e, (if head x = v then if x = e then E x - 2 else E x else 0) =
        ∑ x ∈ Finset.univ.erase e, (if head x = v then E x else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg (Finset.mem_erase.mp hx).1]
    rw [hrest, if_pos rfl]
    by_cases hhv : head e = v
    · have hrv : revComp (tail e) = v := hhv_eq.mpr hhv
      simp only [hhv, hrv, ↓reduceIte]; omega
    · have hrv : revComp (tail e) ≠ v := mt hhv_eq.mp hhv
      simp only [hhv, hrv, ↓reduceIte]; omega
  · have hne : revComp e ≠ e := hpal
    have hre1 : 1 ≤ E (revComp e) := by rw [hE_symm]; exact he
    simp only [hpal, ↓reduceIte]
    have hmem_re : revComp e ∈ Finset.univ.erase e :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
      ← Finset.add_sum_erase _ _ hmem_re]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
        ← Finset.add_sum_erase _ _ hmem_re]
    have hrest : ∑ x ∈ (Finset.univ.erase e).erase (revComp e),
          (if head x = v then if x = e ∨ x = revComp e then E x - 1 else E x else 0) =
        ∑ x ∈ (Finset.univ.erase e).erase (revComp e), (if head x = v then E x else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx1 : x ≠ revComp e := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hne_or : ¬ (x = e ∨ x = revComp e) := by tauto
      simp only [hne_or, ↓reduceIte]
    rw [hrest, if_pos (Or.inl rfl), if_pos (Or.inr rfl), hhre]
    split_ifs <;> omega

/-- Walk-extraction step: starting at `u` with a single imbalance pair `(u, revComp u)`,
repeatedly delete twin edges until reaching `tail q` for some `q ∈ Tp`. -/
private lemma walk_to_sink {k : ℕ} (hk : 2 ≤ k) (he : Even k)
    (Tp : Finset (Word k)) (hTp_pal : ∀ q ∈ Tp, revComp q = q) :
    ∀ (M : ℕ) (E : Word k → ℕ), totalEdges E ≤ M →
      (∀ x, E (revComp x) = E x) →
      (∀ p, revComp p = p → Even (E p)) →
      ∀ (u₀ u : Word (k - 1)) (t : ℕ), DBWalk k u₀ u t →
        (∀ v : Word (k - 1),
          outDeg E v + snkCnt Tp v + (if v = revComp u then 1 else 0) =
          inDeg E v + srcCnt Tp v + (if v = u then 1 else 0)) →
        ∃ q ∈ Tp, ∃ E' : Word k → ℕ, ∃ t' : ℕ,
          DBWalk k u₀ (tail q) t' ∧
          (∀ x, E' (revComp x) = E' x) ∧
          (∀ p, revComp p = p → Even (E' p)) ∧
          (∀ v : Word (k - 1),
            outDeg E' v + snkCnt (Tp.erase q) v = inDeg E' v + srcCnt (Tp.erase q) v) ∧
          totalEdges E' + 2 * (t' - t) = totalEdges E ∧ t ≤ t' := by
  intro M
  induction M with
  | zero =>
    intro E hEM hEsym hEev u₀ u t hwalk hbal
    have hodd : Odd (k - 1) := by
      rcases he with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    have hne_rc : revComp u ≠ u := revComp_ne_self_of_odd hodd u
    have hbal_u := hbal u
    have h0_out : outDeg E u = 0 := by
      unfold outDeg
      refine Finset.sum_eq_zero fun e _ => ?_
      have hEe0 : E e = 0 := by
        have hle : E e ≤ totalEdges E := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
        omega
      simp [hEe0]
    rw [if_neg hne_rc.symm, if_pos rfl, h0_out] at hbal_u
    have hsnk_pos : 0 < snkCnt Tp u := by omega
    have hex_q : ∃ q ∈ Tp, tail q = u := by
      by_contra hall
      push Not at hall
      have h0 : snkCnt Tp u = 0 := Finset.sum_eq_zero fun q hq => if_neg (hall q hq)
      omega
    obtain ⟨q, hqTp, hqt⟩ := hex_q
    have hqh : head q = revComp u := by
      rw [← hqt, ← head_revComp (by omega : 1 ≤ k) q, hTp_pal q hqTp]
    refine ⟨q, hqTp, E, t, hqt ▸ hwalk, hEsym, hEev, ?_, by simp, le_rfl⟩
    intro v
    have hbv := hbal v
    have hsnk_er : snkCnt Tp v = snkCnt (Tp.erase q) v + (if tail q = v then 1 else 0) := by
      unfold snkCnt
      rw [← Finset.add_sum_erase _ _ hqTp, add_comm]
    have hsrc_er : srcCnt Tp v = srcCnt (Tp.erase q) v + (if head q = v then 1 else 0) := by
      unfold srcCnt
      rw [← Finset.add_sum_erase _ _ hqTp, add_comm]
    rw [hsnk_er, hsrc_er, hqt, hqh] at hbv
    have h1 : (if u = v then 1 else 0) = (if v = u then 1 else 0) := if_congr eq_comm rfl rfl
    have h2 : (if revComp u = v then 1 else 0) = (if v = revComp u then 1 else 0) :=
      if_congr eq_comm rfl rfl
    rw [h1, h2] at hbv
    omega
  | succ M ih =>
    intro E hEM hEsym hEev u₀ u t hwalk hbal
    by_cases hsnk : 0 < snkCnt Tp u
    · have hex_q : ∃ q ∈ Tp, tail q = u := by
        by_contra hall
        push Not at hall
        have h0 : snkCnt Tp u = 0 := Finset.sum_eq_zero fun q hq => if_neg (hall q hq)
        omega
      obtain ⟨q, hqTp, hqt⟩ := hex_q
      have hqh : head q = revComp u := by
        rw [← hqt, ← head_revComp (by omega : 1 ≤ k) q, hTp_pal q hqTp]
      refine ⟨q, hqTp, E, t, hqt ▸ hwalk, hEsym, hEev, ?_, by simp, le_rfl⟩
      intro v
      have hbv := hbal v
      have hsnk_er : snkCnt Tp v = snkCnt (Tp.erase q) v + (if tail q = v then 1 else 0) := by
        unfold snkCnt
        rw [← Finset.add_sum_erase _ _ hqTp, add_comm]
      have hsrc_er : srcCnt Tp v = srcCnt (Tp.erase q) v + (if head q = v then 1 else 0) := by
        unfold srcCnt
        rw [← Finset.add_sum_erase _ _ hqTp, add_comm]
      rw [hsnk_er, hsrc_er, hqt, hqh] at hbv
      have h1 : (if u = v then 1 else 0) = (if v = u then 1 else 0) := if_congr eq_comm rfl rfl
      have h2 : (if revComp u = v then 1 else 0) = (if v = revComp u then 1 else 0) :=
        if_congr eq_comm rfl rfl
      rw [h1, h2] at hbv
      omega
    · have hodd : Odd (k - 1) := by
        rcases he with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩
      have hne_rc : revComp u ≠ u := revComp_ne_self_of_odd hodd u
      have hbal_u := hbal u
      rw [if_neg hne_rc.symm, if_pos rfl] at hbal_u
      have hout_pos : 0 < outDeg E u := by omega
      have hex_e : ∃ e : Word k, tail e = u ∧ 1 ≤ E e := by
        by_contra hall
        push Not at hall
        have h0 : outDeg E u = 0 := by
          unfold outDeg
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases hte : tail e = u
          · have : E e = 0 := by have := hall e hte; omega
            simp [hte, this]
          · simp [hte]
        omega
      obtain ⟨e, hte, he1⟩ := hex_e
      let E₁ := delTwin E e
      have hE₁_tot : totalEdges E₁ + 2 = totalEdges E := delTwin_totalEdges hEsym hEev he1
      have hE₁_le : totalEdges E₁ ≤ M := by omega
      have hE₁_sym : ∀ x, E₁ (revComp x) = E₁ x := delTwin_symm hEsym e
      have hE₁_ev : ∀ p, revComp p = p → Even (E₁ p) := delTwin_even hEev e
      have hwalk₁ : DBWalk k u₀ (head e) (t + 1) := DBWalk.snoc hwalk e hte rfl
      have hbal₁ : ∀ v : Word (k - 1),
          outDeg E₁ v + snkCnt Tp v + (if v = revComp (head e) then 1 else 0) =
          inDeg E₁ v + srcCnt Tp v + (if v = head e then 1 else 0) := by
        intro v
        have hbv := hbal v
        have hout := delTwin_outDeg (by omega : 1 ≤ k) hEsym hEev he1 v
        have hin := delTwin_inDeg (by omega : 1 ≤ k) hEsym hEev he1 v
        rw [hte] at hout hin
        have hc1 : (if u = v then 1 else 0) = (if v = u then 1 else 0) := if_congr eq_comm rfl rfl
        have hc2 : (if revComp u = v then 1 else 0) = (if v = revComp u then 1 else 0) :=
          if_congr eq_comm rfl rfl
        have hc3 : (if head e = v then 1 else 0) = (if v = head e then 1 else 0) :=
          if_congr eq_comm rfl rfl
        have hc4 : (if revComp (head e) = v then 1 else 0) = (if v = revComp (head e) then 1 else 0) :=
          if_congr eq_comm rfl rfl
        rw [hc1, hc4] at hout
        rw [hc2, hc3] at hin
        dsimp only [E₁]
        omega
      obtain ⟨q, hqTp, E', t', hwalk', hE'sym, hE'ev, hbal', htot', ht_le⟩ :=
        ih E₁ hE₁_le hE₁_sym hE₁_ev u₀ (head e) (t + 1) hwalk₁ hbal₁
      refine ⟨q, hqTp, E', t', hwalk', hE'sym, hE'ev, hbal', ?_, by omega⟩
      omega

/-- Extract a fixed-point-free involution `g` on `T` whose total distance cost is at most
`totalEdges E`. -/
private lemma extract_pairing {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    ∀ (r : ℕ) (T : Finset (Word k)) (E : Word k → ℕ),
      T.card = 2 * r →
      (∀ p ∈ T, revComp p = p) →
      (∀ x, E (revComp x) = E x) →
      (∀ p, revComp p = p → Even (E p)) →
      (∀ v : Word (k - 1), outDeg E v + snkCnt T v = inDeg E v + srcCnt T v) →
      ∃ g : Word k → Word k,
        (∀ p ∈ T, g p ∈ T ∧ g (g p) = p ∧ g p ≠ p) ∧
        ∑ p ∈ T, ((k - 1) - ovDef k p (g p)) ≤ totalEdges E := by
  intro r
  induction r with
  | zero =>
    intro T E hTcard _ _ _ _
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hT0
    exact ⟨id, by simp, by simp⟩
  | succ r ih =>
    intro T E hTcard hTpal hEsym hEev hbal
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hpT⟩ := hTne
    let Tp := T.erase p
    have hTp_pal : ∀ q ∈ Tp, revComp q = q := fun q hq => hTpal q (Finset.mem_erase.mp hq).2
    have hpt : tail p = revComp (head p) := by
      rw [← tail_revComp (by omega : 1 ≤ k) p, hTpal p hpT]
    have hbal_p : ∀ v : Word (k - 1),
        outDeg E v + snkCnt Tp v + (if v = revComp (head p) then 1 else 0) =
        inDeg E v + srcCnt Tp v + (if v = head p then 1 else 0) := by
      intro v
      have hbv := hbal v
      have hsnk_er : snkCnt T v = snkCnt Tp v + (if tail p = v then 1 else 0) := by
        unfold snkCnt
        rw [← Finset.add_sum_erase _ _ hpT, add_comm]
      have hsrc_er : srcCnt T v = srcCnt Tp v + (if head p = v then 1 else 0) := by
        unfold srcCnt
        rw [← Finset.add_sum_erase _ _ hpT, add_comm]
      rw [hsnk_er, hsrc_er, hpt] at hbv
      have hc1 : (if revComp (head p) = v then 1 else 0) = (if v = revComp (head p) then 1 else 0) :=
        if_congr eq_comm rfl rfl
      have hc2 : (if head p = v then 1 else 0) = (if v = head p then 1 else 0) :=
        if_congr eq_comm rfl rfl
      rw [hc1, hc2] at hbv
      omega
    obtain ⟨q, hqTp, E', t', hwalk', hE'sym, hE'ev, hbal', htot', _⟩ :=
      walk_to_sink hk he Tp hTp_pal (totalEdges E) E le_rfl hEsym hEev (head p) (head p) 0
        (DBWalk.nil (head p)) hbal_p
    have hqp : q ≠ p := (Finset.mem_erase.mp hqTp).1
    have hqT : q ∈ T := (Finset.mem_erase.mp hqTp).2
    let T' := Tp.erase q
    have hT'card : T'.card = 2 * r := by
      have h1 : Tp.card + 1 = T.card := Finset.card_erase_add_one hpT
      have h2 : T'.card + 1 = Tp.card := Finset.card_erase_add_one hqTp
      omega
    have hT'pal : ∀ x ∈ T', revComp x = x := fun x hx => hTp_pal x (Finset.mem_erase.mp hx).2
    obtain ⟨g', hg'_valid, hg'_cost⟩ := ih T' E' hT'card hT'pal hE'sym hE'ev hbal'
    classical
    let g : Word k → Word k := fun x =>
      if x = p then q else if x = q then p else g' x
    have hg_valid : ∀ x ∈ T, g x ∈ T ∧ g (g x) = x ∧ g x ≠ x := by
      intro x hxT
      by_cases hxp : x = p
      · subst hxp
        simp [g, hqT, hqp]
      · by_cases hxq : x = q
        · subst hxq
          simp [g, hpT, hqp, hqp.symm]
        · have hxT' : x ∈ T' :=
            Finset.mem_erase.mpr ⟨hxq, Finset.mem_erase.mpr ⟨hxp, hxT⟩⟩
          obtain ⟨hgxT', hggx, hgne⟩ := hg'_valid x hxT'
          have hgx_ne_q : g' x ≠ q := (Finset.mem_erase.mp hgxT').1
          have hgx_ne_p : g' x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hgxT').2).1
          have hgxT : g' x ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hgxT').2).2
          have hgx_eq : g x = g' x := by simp [g, hxp, hxq]
          rw [hgx_eq]
          refine ⟨hgxT, ?_, hgne⟩
          simp [g, hgx_ne_p, hgx_ne_q, hggx]
    have hcost_pq : ((k - 1) - ovDef k p q) + ((k - 1) - ovDef k q p) ≤ 2 * t' := by
      have h1 : (k - 1) - ovDef k p q ≤ t' := dist_le_of_dbWalk hk hwalk'
      have hsym : ovDef k q p = ovDef k p q := ovDef_symm_of_pal (hTpal q hqT) (hTpal p hpT)
      rw [hsym]
      omega
    have hsum_split : ∑ x ∈ T, ((k - 1) - ovDef k x (g x)) =
        ((k - 1) - ovDef k p q) + ((k - 1) - ovDef k q p) +
        ∑ x ∈ T', ((k - 1) - ovDef k x (g' x)) := by
      rw [← Finset.add_sum_erase _ _ hpT]
      change ((k - 1) - ovDef k p (g p)) + ∑ x ∈ Tp, ((k - 1) - ovDef k x (g x)) = _
      rw [← Finset.add_sum_erase _ _ hqTp]
      have hgp : g p = q := by simp [g]
      have hgq : g q = p := by simp [g, hqp]
      rw [hgp, hgq, ← add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun x hxT' => ?_
      have hxq : x ≠ q := (Finset.mem_erase.mp hxT').1
      have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hxT').2).1
      simp [g, hxp, hxq]
    refine ⟨g, hg_valid, ?_⟩
    rw [hsum_split]
    simp only [Nat.sub_zero] at htot'
    omega

/- ### Section 4: Constructing the excess multigraph from an RC-complete circular word -/

theorem main_H1 : OMA.R_shortest_double_stranded_dna_all_kmers_even_R1.H1 := by
  classical
  intro k hk he
  dsimp only
  intro n ⟨w, hw⟩
  have hn_pos : 0 < n := by
    let z0 : Word k := fun _ => 0
    rcases hw z0 with ⟨i, _⟩ | ⟨i, _⟩ <;> exact Nat.zero_lt_of_lt i.isLt
  -- Subword of `w` starting at circular index `i`
  let sub : Fin n → Word k := fun i j =>
    w ⟨(i.val + j.val) % n, Nat.mod_lt _ hn_pos⟩
  let multW : Word k → ℕ := fun e => (Finset.univ.filter (fun i : Fin n => sub i = e)).card
  have hmultW_sum : ∑ e : Word k, multW e = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := sub) (s := Finset.univ)
      (t := (Finset.univ : Finset (Word k))) (fun _ _ => Finset.mem_univ _)
    simpa [multW] using hfib.symm
  have hmultW_pos_of_occurs : ∀ e : Word k, Occurs w e → 1 ≤ multW e := by
    intro e ⟨i, hi⟩
    have hsub : sub i = e := by
      funext j
      exact hi j
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩⟩
  -- `multW` is balanced at every vertex `v : Word (k - 1)`
  have hmultW_bal : ∀ v : Word (k - 1), outDeg multW v = inDeg multW v := by
    intro v
    have hout_eq : outDeg multW v = (Finset.univ.filter (fun i : Fin n => tail (sub i) = v)).card := by
      unfold outDeg multW
      trans (∑ e ∈ Finset.univ.filter (fun e : Word k => tail e = v),
          (Finset.univ.filter (fun i : Fin n => sub i = e)).card)
      · rw [Finset.sum_filter]
      · have hfib := Finset.card_eq_sum_card_fiberwise (f := sub)
          (s := Finset.univ.filter (fun i : Fin n => tail (sub i) = v))
          (t := Finset.univ.filter (fun e : Word k => tail e = v))
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        rw [hfib]
        refine Finset.sum_congr rfl fun e he => congrArg Finset.card ?_
        have hte : tail e = v := (Finset.mem_filter.mp he).2
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨by rw [h, hte], h⟩, fun h => h.2⟩
    have hin_eq : inDeg multW v = (Finset.univ.filter (fun i : Fin n => head (sub i) = v)).card := by
      unfold inDeg multW
      trans (∑ e ∈ Finset.univ.filter (fun e : Word k => head e = v),
          (Finset.univ.filter (fun i : Fin n => sub i = e)).card)
      · rw [Finset.sum_filter]
      · have hfib := Finset.card_eq_sum_card_fiberwise (f := sub)
          (s := Finset.univ.filter (fun i : Fin n => head (sub i) = v))
          (t := Finset.univ.filter (fun e : Word k => head e = v))
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        rw [hfib]
        refine Finset.sum_congr rfl fun e he => congrArg Finset.card ?_
        have hhe : head e = v := (Finset.mem_filter.mp he).2
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨by rw [h, hhe], h⟩, fun h => h.2⟩
    rw [hout_eq, hin_eq]
    -- Bijection `i ↦ (i + n - 1) % n` sends `tail (sub i) = v` to `head (sub j) = v`
    let step : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩
    have hstep_head : ∀ i : Fin n, head (sub i) = tail (sub (step i)) := by
      intro i
      funext j
      simp only [head, tail, sub, step]
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.mod_add_mod, add_assoc, add_comm 1 j.val]
    have hstep_inj : Function.Injective step := by
      intro i₁ i₂ hEq
      have hval : (i₁.val + 1) % n = (i₂.val + 1) % n := congrArg Fin.val hEq
      apply Fin.ext
      by_cases h1 : i₁.val + 1 < n <;> by_cases h2 : i₂.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
      · have h2eq : i₂.val + 1 = n := by omega
        rw [Nat.mod_eq_of_lt h1, h2eq, Nat.mod_self] at hval; omega
      · have h1eq : i₁.val + 1 = n := by omega
        rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
      · have h1eq : i₁.val + 1 = n := by omega
        have h2eq : i₂.val + 1 = n := by omega
        omega
    have hstep_surj : Function.Surjective step := Finite.surjective_of_injective hstep_inj
    symm
    refine Finset.card_bij (fun i _ => step i) ?_ (fun _ _ _ _ h => hstep_inj h) ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hstep_head i]
      exact (Finset.mem_filter.mp hi).2
    · intro j hj
      obtain ⟨i, rfl⟩ := hstep_surj j
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hstep_head i]
      exact (Finset.mem_filter.mp hj).2
  -- RC-doubled walk multiplicity `mult2`
  let mult2 : Word k → ℕ := fun e => multW e + multW (revComp e)
  have hmult2_sum : ∑ e : Word k, mult2 e = 2 * n := by
    dsimp only [mult2]
    rw [Finset.sum_add_distrib]
    have hrc_sum : ∑ e : Word k, multW (revComp e) = ∑ e : Word k, multW e :=
      Fintype.sum_equiv (Equiv.ofBijective revComp ⟨revComp_injective,
        Function.RightInverse.surjective revComp_involutive⟩) _ _ (fun _ => rfl)
    rw [hrc_sum, hmultW_sum]
    omega
  have hmult2_sym : ∀ e : Word k, mult2 (revComp e) = mult2 e := by
    intro e
    dsimp only [mult2]
    rw [revComp_involutive, add_comm]
  have hmult2_ge1 : ∀ e : Word k, 1 ≤ mult2 e := by
    intro e
    dsimp only [mult2]
    rcases hw e with h | h
    · have := hmultW_pos_of_occurs e h; omega
    · have := hmultW_pos_of_occurs (revComp e) h; omega
  have hmult2_ge2_pal : ∀ p : Word k, revComp p = p → 2 ≤ mult2 p ∧ Even (mult2 p) := by
    intro p hp
    have h1 : 1 ≤ multW p := by
      rcases hw p with h | h
      · exact hmultW_pos_of_occurs p h
      · rw [hp] at h; exact hmultW_pos_of_occurs p h
    dsimp only [mult2]
    rw [hp]
    exact ⟨by omega, ⟨multW p, rfl⟩⟩
  have hmult2_bal : ∀ v : Word (k - 1), outDeg mult2 v = inDeg mult2 v := by
    intro v
    unfold outDeg inDeg
    dsimp only [mult2]
    have hsplit_out : ∑ e : Word k, (if tail e = v then multW e + multW (revComp e) else 0) =
        outDeg multW v + ∑ e : Word k, (if tail e = v then multW (revComp e) else 0) := by
      unfold outDeg
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    have hsplit_in : ∑ e : Word k, (if head e = v then multW e + multW (revComp e) else 0) =
        inDeg multW v + ∑ e : Word k, (if head e = v then multW (revComp e) else 0) := by
      unfold inDeg
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [hsplit_out, hsplit_in, hmultW_bal v]
    congr 1
    let rcEquiv : Word k ≃ Word k :=
      Equiv.ofBijective revComp ⟨revComp_injective, Function.RightInverse.surjective revComp_involutive⟩
    have h1 : ∑ e : Word k, (if tail e = v then multW (revComp e) else 0) =
        inDeg multW (revComp v) := by
      unfold inDeg
      refine Fintype.sum_equiv rcEquiv _ _ fun e => ?_
      change (if tail e = v then multW (revComp e) else 0) =
        if head (revComp e) = revComp v then multW (revComp e) else 0
      rw [head_revComp (by omega : 1 ≤ k) e]
      have hiff : tail e = v ↔ revComp (tail e) = revComp v :=
        ⟨fun h => congrArg revComp h, fun h => revComp_injective h⟩
      simp [hiff]
    have h2 : ∑ e : Word k, (if head e = v then multW (revComp e) else 0) =
        outDeg multW (revComp v) := by
      unfold outDeg
      refine Fintype.sum_equiv rcEquiv _ _ fun e => ?_
      change (if head e = v then multW (revComp e) else 0) =
        if tail (revComp e) = revComp v then multW (revComp e) else 0
      rw [tail_revComp (by omega : 1 ≤ k) e]
      have hiff : head e = v ↔ revComp (head e) = revComp v :=
        ⟨fun h => congrArg revComp h, fun h => revComp_injective h⟩
      simp [hiff]
    rw [h1, h2, hmultW_bal (revComp v)]
  -- Full de Bruijn graph `G_{k-1}` is 4-regular (balanced)
  have hfull_bal : ∀ v : Word (k - 1),
      outDeg (fun _ : Word k => 1) v = inDeg (fun _ : Word k => 1) v := by
    intro v
    have hout4 : outDeg (fun _ : Word k => 1) v = 4 := by
      unfold outDeg
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      trans (Finset.univ : Finset Letter).card
      · refine Finset.card_bij
          (fun (e : Word k) _ => e ⟨k - 1, by omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro e₁ he₁ e₂ he₂ hlast
          have ht₁ : tail e₁ = v := (Finset.mem_filter.mp he₁).2
          have ht₂ : tail e₂ = v := (Finset.mem_filter.mp he₂).2
          funext i
          by_cases hi : i.val < k - 1
          · have h1 := congrFun ht₁ ⟨i.val, hi⟩
            have h2 := congrFun ht₂ ⟨i.val, hi⟩
            exact h1.trans h2.symm
          · have hieq : i = ⟨k - 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
            rw [hieq]; exact hlast
        · intro a _
          let e : Word k := fun i => if h : i.val < k - 1 then v ⟨i.val, h⟩ else a
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩, ?_⟩
          · funext i; dsimp only [tail, e]; rw [dif_pos i.isLt]
          · dsimp only [e]; rw [dif_neg (by omega)]
      · simp [Letter]
    have hin4 : inDeg (fun _ : Word k => 1) v = 4 := by
      unfold inDeg
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      trans (Finset.univ : Finset Letter).card
      · refine Finset.card_bij
          (fun (e : Word k) _ => e ⟨0, by omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro e₁ he₁ e₂ he₂ hfirst
          have hh₁ : head e₁ = v := (Finset.mem_filter.mp he₁).2
          have hh₂ : head e₂ = v := (Finset.mem_filter.mp he₂).2
          funext i
          by_cases hi : i.val = 0
          · have hieq : i = ⟨0, by omega⟩ := by apply Fin.ext; exact hi
            rw [hieq]; exact hfirst
          · have h1 := congrFun hh₁ ⟨i.val - 1, by omega⟩
            have h2 := congrFun hh₂ ⟨i.val - 1, by omega⟩
            have he1 : e₁ ⟨i.val - 1 + 1, by omega⟩ = e₁ i := by congr 1; apply Fin.ext; dsimp only; omega
            have he2 : e₂ ⟨i.val - 1 + 1, by omega⟩ = e₂ i := by congr 1; apply Fin.ext; dsimp only; omega
            dsimp only [head] at h1 h2
            rw [he1] at h1; rw [he2] at h2
            exact h1.trans h2.symm
        · intro a _
          let e : Word k := fun i => if h : i.val = 0 then a else v ⟨i.val - 1, by omega⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩, ?_⟩
          · funext i; dsimp only [head, e]; rw [dif_neg (by omega)]; congr 1
          · dsimp only [e]; rw [dif_pos rfl]
      · simp [Letter]
    rw [hout4, hin4]
  -- Define excess multigraph `E` and palindrome set `S`
  let S : Finset (Word k) := Finset.univ.filter (fun p => revComp p = p)
  have hS_card : S.card = 4 ^ (k / 2) := card_palindromes he
  let E : Word k → ℕ := fun e => if revComp e = e then mult2 e - 2 else mult2 e - 1
  have hE_sym : ∀ e : Word k, E (revComp e) = E e := by
    intro e
    dsimp only [E]
    have hiff : revComp (revComp e) = revComp e ↔ revComp e = e := by
      rw [revComp_involutive]; exact eq_comm
    by_cases hp : revComp e = e
    · rw [if_pos (hiff.mpr hp), if_pos hp, hmult2_sym]
    · rw [if_neg (mt hiff.mp hp), if_neg hp, hmult2_sym]
  have hE_ev : ∀ p : Word k, revComp p = p → Even (E p) := by
    intro p hp
    dsimp only [E]
    rw [if_pos hp]
    rcases (hmult2_ge2_pal p hp).2 with ⟨r, hr⟩
    have h2 := (hmult2_ge2_pal p hp).1
    exact ⟨r - 1, by omega⟩
  have hE_total : totalEdges E + 4 ^ k + 4 ^ (k / 2) = 2 * n := by
    have hpt : ∀ e : Word k, E e + 1 + (if revComp e = e then 1 else 0) = mult2 e := by
      intro e
      dsimp only [E]
      by_cases hp : revComp e = e
      · have := (hmult2_ge2_pal e hp).1
        simp only [hp, ↓reduceIte]; omega
      · have := hmult2_ge1 e
        simp only [hp, ↓reduceIte]; omega
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Word k))) rfl fun e _ => hpt e
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have h4k : ∑ _e : Word k, (1 : ℕ) = 4 ^ k := by simp [Word, Letter]
    have hpal_sum : ∑ e : Word k, (if revComp e = e then (1 : ℕ) else 0) = 4 ^ (k / 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact hS_card
    change totalEdges E + _ + _ = _ at hsum
    rw [h4k, hpal_sum, hmult2_sum] at hsum
    exact hsum
  have hE_bal : ∀ v : Word (k - 1), outDeg E v + snkCnt S v = inDeg E v + srcCnt S v := by
    intro v
    have hout_eq : outDeg E v + outDeg (fun _ : Word k => 1) v + snkCnt S v = outDeg mult2 v := by
      have hsnk_all : snkCnt S v = ∑ e : Word k, if tail e = v then (if revComp e = e then 1 else 0) else 0 := by
        unfold snkCnt
        dsimp only [S]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
      rw [hsnk_all]
      unfold outDeg
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases htv : tail e = v
      · simp only [htv, ↓reduceIte]
        dsimp only [E]
        by_cases hp : revComp e = e
        · have := (hmult2_ge2_pal e hp).1; simp only [hp, ↓reduceIte]; omega
        · have := hmult2_ge1 e; simp only [hp, ↓reduceIte]; omega
      · simp [htv]
    have hin_eq : inDeg E v + inDeg (fun _ : Word k => 1) v + srcCnt S v = inDeg mult2 v := by
      have hsrc_all : srcCnt S v = ∑ e : Word k, if head e = v then (if revComp e = e then 1 else 0) else 0 := by
        unfold srcCnt
        dsimp only [S]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
      rw [hsrc_all]
      unfold inDeg
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hhv : head e = v
      · simp only [hhv, ↓reduceIte]
        dsimp only [E]
        by_cases hp : revComp e = e
        · have := (hmult2_ge2_pal e hp).1; simp only [hp, ↓reduceIte]; omega
        · have := hmult2_ge1 e; simp only [hp, ↓reduceIte]; omega
      · simp [hhv]
    have hb2 := hmult2_bal v
    have hb1 := hfull_bal v
    omega
  -- `S.card = 4^(k/2)` is even since `k ≥ 2`
  have hS_even : ∃ r : ℕ, S.card = 2 * r := by
    have hk2 : 1 ≤ k / 2 := by omega
    refine ⟨2 * 4 ^ (k / 2 - 1), ?_⟩
    rw [hS_card]
    conv_lhs => rw [show k / 2 = (k / 2 - 1) + 1 by omega, pow_succ]
    ring
  obtain ⟨r, hr⟩ := hS_even
  obtain ⟨g, hg_valid, hg_cost⟩ :=
    extract_pairing hk he r S E hr (fun p hp => (Finset.mem_filter.mp hp).2) hE_sym hE_ev hE_bal
  -- Convert `ovDef` back to the exact `ov` expression in `H1`
  have hov_eq : ∀ p q : Word k, ovDef k p q =
      (Finset.range k).sup (fun t => if h : t < k then
        if (∀ i : Fin t, p ⟨k - t + i.val, by omega⟩ = q ⟨i.val, by omega⟩) then t else 0
        else 0) := by
    intro p q
    unfold ovDef
    congr 1
  have hsum_ov_le : ∑ p ∈ S, ((k - 1) - ovDef k p (g p)) + ∑ p ∈ S, ovDef k p (g p) =
      (k - 1) * 4 ^ (k / 2) := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ p ∈ S, ((k - 1) - ovDef k p (g p)) + ovDef k p (g p) = k - 1 := by
      intro p _
      have hle := ovDef_le (by omega : 1 ≤ k) p (g p)
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hS_card, mul_comm]
  have h2n_bound : 4 ^ k + k * 4 ^ (k / 2) ≤ 2 * n + ∑ p ∈ S, ovDef k p (g p) := by
    have hmul : 4 ^ (k / 2) + (k - 1) * 4 ^ (k / 2) = k * 4 ^ (k / 2) := by
      have : (1 + (k - 1)) * 4 ^ (k / 2) = k * 4 ^ (k / 2) := by
        congr 1; omega
      linarith
    omega
  refine ⟨g, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ S := by convert hp
    obtain ⟨h1, h2, h3⟩ := hg_valid p hp'
    exact ⟨by convert h1, h2, h3⟩
  · have hS_eq : (Finset.univ : Finset (Word k)).filter (fun w => revComp w = w) = S := by
      ext x; simp [S]
    have hsum_eq :
        ∑ p ∈ (Finset.univ : Finset (Word k)).filter (fun w => revComp w = w),
          ((Finset.range k).sup fun t => if h : t < k then
            if (∀ i : Fin t, p ⟨k - t + i.val, by omega⟩ = g p ⟨i.val, by omega⟩) then t else 0
            else 0) =
        ∑ p ∈ S, ovDef k p (g p) := by
      rw [hS_eq]
      refine Finset.sum_congr rfl fun p _ => (hov_eq p (g p)).symm
    rw [hsum_eq]
    omega

end OMA_shortest_dna_even_H1

theorem OMA.solution : OMA.R_shortest_double_stranded_dna_all_kmers_even_R1.H1 :=
  OMA_shortest_dna_even_H1.main_H1
