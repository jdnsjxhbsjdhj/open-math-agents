import OMAReductions.R_shortest_double_stranded_dna_all_kmers_even_R1
import Mathlib

-- Credit: @longvvy

/-! Proof of `shortest-double-stranded-dna-all-kmers-even.R1.H2`:
for even `k ≥ 2`, any fixed-point-free involution `g` on the `4^(k/2)` RC-palindromic `k`-mers
yields an RC-complete circular DNA word of length
`len g = (4^k + k * 4^(k/2) - ∑ p ∈ S, ov p (g p)) / 2`.

We construct the balanced, RC-symmetric multigraph `M` on `Word (k - 1)` consisting of one full
copy of the `(k-1)`-order de Bruijn graph (`4^k` edges), one extra copy of each palindrome
(`4^(k/2)` edges), and for each `p ∈ S` the shortest de Bruijn walk `ovPath p (g p)` from
`head p` to `tail (g p)` of length `(k - 1) - ov p (g p)`. Because `k - 1` is odd and `complement`
has no fixed letters, `revComp` has no fixed vertices on `Word (k - 1)` while `M` has even
multiplicity on every palindrome. Consequently, twin-deletion walks starting at any remaining edge
always close back at their starting vertex, and strong connectivity of the de Bruijn graph lets us
splice them via Hierholzer's algorithm into a single closed walk `W` of length `len g` with
`W.count x + W.count (revComp x) = M x ≥ 1`, whose leading letters form the required circular word. -/

namespace OMA_shortest_dna_even_H2

open OMA.S_shortest_double_stranded_dna_all_kmers_even
open scoped BigOperators

/- ### Section 1: Basic properties of `complement`, `revComp`, `tail`, `head`, `ov`, and `delTwin` -/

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

private lemma ovDef_spec {k : ℕ} (hk : 1 ≤ k) (p q : Word k) :
    ∀ i : Fin (ovDef k p q),
      p ⟨k - ovDef k p q + i.val, by have := ovDef_le hk p q; omega⟩ =
      q ⟨i.val, by have := ovDef_le hk p q; omega⟩ := by
  classical
  by_cases h0 : ovDef k p q = 0
  · intro i; have := i.isLt; omega
  · have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    let f : ℕ → ℕ := fun t =>
      if h : t < k then
        if (∀ i : Fin t, p ⟨k - t + i.val, by omega⟩ = q ⟨i.val, by omega⟩) then t else 0
      else 0
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.range k) hne f
    have hov_eq : ovDef k p q = f t₀ := ht₀_eq
    have ht₀_lt : t₀ < k := Finset.mem_range.mp ht₀_mem
    dsimp only [f] at hov_eq
    rw [dif_pos ht₀_lt] at hov_eq
    split_ifs at hov_eq with hmatch
    · intro i
      have hidx : i.val < t₀ := by omega
      have hm := hmatch ⟨i.val, hidx⟩
      convert hm using 2
      apply Fin.ext; dsimp only; omega
    · exact absurd hov_eq h0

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

private def outDeg {k : ℕ} (E : Word k → ℕ) (v : Word (k - 1)) : ℕ :=
  ∑ e : Word k, if tail e = v then E e else 0

private def inDeg {k : ℕ} (E : Word k → ℕ) (v : Word (k - 1)) : ℕ :=
  ∑ e : Word k, if head e = v then E e else 0

private def totalEdges {k : ℕ} (E : Word k → ℕ) : ℕ :=
  ∑ e : Word k, E e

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

private lemma delTwin_add_count {k : ℕ} {E : Word k → ℕ}
    (hE_symm : ∀ x, E (revComp x) = E x)
    (hE_even : ∀ p, revComp p = p → Even (E p))
    {e : Word k} (he : 1 ≤ E e) (x : Word k) :
    delTwin E e x + (if x = e then 1 else 0) + (if revComp x = e then 1 else 0) = E x := by
  unfold delTwin
  by_cases hpal : revComp e = e
  · have he2 : 2 ≤ E e := by rcases hE_even e hpal with ⟨r, hr⟩; omega
    simp only [hpal, ↓reduceIte]
    have hiff : revComp x = e ↔ x = e := by
      constructor
      · intro h; have := congrArg revComp h; rwa [revComp_involutive, hpal] at this
      · intro h; rw [h, hpal]
    by_cases hx : x = e
    · subst hx
      simp only [hpal, ↓reduceIte]; omega
    · rw [if_neg hx, if_neg hx, if_neg (mt hiff.mp hx)]; omega
  · have hre1 : 1 ≤ E (revComp e) := by rw [hE_symm]; exact he
    simp only [hpal, ↓reduceIte]
    have hiff : revComp x = e ↔ x = revComp e := by
      constructor
      · intro h; have := congrArg revComp h; rwa [revComp_involutive] at this
      · intro h; rw [h, revComp_involutive]
    by_cases hxe : x = e
    · subst hxe
      have hne : revComp x ≠ x := hpal
      rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hne]; omega
    · by_cases hxre : x = revComp e
      · subst hxre
        rw [if_pos (Or.inr rfl), if_neg hxe, if_pos (revComp_involutive e)]; omega
      · rw [if_neg (by tauto), if_neg hxe, if_neg (mt hiff.mp hxre)]; omega

private lemma delTwin_totalEdges {k : ℕ} {E : Word k → ℕ}
    (hE_symm : ∀ x, E (revComp x) = E x)
    (hE_even : ∀ p, revComp p = p → Even (E p))
    {e : Word k} (he : 1 ≤ E e) :
    totalEdges (delTwin E e) + 2 = totalEdges E := by
  classical
  unfold totalEdges
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Word k))) rfl
    fun x _ => delTwin_add_count hE_symm hE_even he x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have h1 : ∑ x : Word k, (if x = e then 1 else 0) = 1 := by simp
  have h2 : ∑ x : Word k, (if revComp x = e then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single (revComp e)]
    · simp [revComp_involutive]
    · intro x _ hne
      have : revComp x ≠ e := fun h => hne (by have := congrArg revComp h; rwa [revComp_involutive] at this)
      simp [this]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [h1, h2] at hsum
  omega

private lemma delTwin_outDeg {k : ℕ} (hk : 1 ≤ k) {E : Word k → ℕ}
    (hE_symm : ∀ x, E (revComp x) = E x)
    (hE_even : ∀ p, revComp p = p → Even (E p))
    {e : Word k} (he : 1 ≤ E e) (v : Word (k - 1)) :
    outDeg (delTwin E e) v + (if tail e = v then 1 else 0) +
      (if revComp (head e) = v then 1 else 0) = outDeg E v := by
  classical
  unfold outDeg
  have hsum : ∑ x : Word k, (if tail x = v then delTwin E e x else 0) +
      ∑ x : Word k, (if tail x = v then (if x = e then 1 else 0) else 0) +
      ∑ x : Word k, (if tail x = v then (if revComp x = e then 1 else 0) else 0) =
      ∑ x : Word k, (if tail x = v then E x else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases htv : tail x = v
    · simp only [htv, ↓reduceIte]; exact delTwin_add_count hE_symm hE_even he x
    · simp [htv]
  have h1 : ∑ x : Word k, (if tail x = v then (if x = e then 1 else 0) else 0) =
      if tail e = v then 1 else 0 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro x _ hne; simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have h2 : ∑ x : Word k, (if tail x = v then (if revComp x = e then 1 else 0) else 0) =
      if revComp (head e) = v then 1 else 0 := by
    rw [Finset.sum_eq_single (revComp e)]
    · rw [revComp_involutive, tail_revComp hk e]; simp
    · intro x _ hne
      have : revComp x ≠ e := fun h => hne (by have := congrArg revComp h; rwa [revComp_involutive] at this)
      simp [this]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [h1, h2] at hsum
  exact hsum

private lemma delTwin_inDeg {k : ℕ} (hk : 1 ≤ k) {E : Word k → ℕ}
    (hE_symm : ∀ x, E (revComp x) = E x)
    (hE_even : ∀ p, revComp p = p → Even (E p))
    {e : Word k} (he : 1 ≤ E e) (v : Word (k - 1)) :
    inDeg (delTwin E e) v + (if head e = v then 1 else 0) +
      (if revComp (tail e) = v then 1 else 0) = inDeg E v := by
  classical
  unfold inDeg
  have hsum : ∑ x : Word k, (if head x = v then delTwin E e x else 0) +
      ∑ x : Word k, (if head x = v then (if x = e then 1 else 0) else 0) +
      ∑ x : Word k, (if head x = v then (if revComp x = e then 1 else 0) else 0) =
      ∑ x : Word k, (if head x = v then E x else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hhv : head x = v
    · simp only [hhv, ↓reduceIte]; exact delTwin_add_count hE_symm hE_even he x
    · simp [hhv]
  have h1 : ∑ x : Word k, (if head x = v then (if x = e then 1 else 0) else 0) =
      if head e = v then 1 else 0 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro x _ hne; simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have h2 : ∑ x : Word k, (if head x = v then (if revComp x = e then 1 else 0) else 0) =
      if revComp (tail e) = v then 1 else 0 := by
    rw [Finset.sum_eq_single (revComp e)]
    · rw [revComp_involutive, head_revComp hk e]; simp
    · intro x _ hne
      have : revComp x ≠ e := fun h => hne (by have := congrArg revComp h; rwa [revComp_involutive] at this)
      simp [this]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  rw [h1, h2] at hsum
  exact hsum

/- ### Section 2: Shortest overlap path `ovPath p q` and multigraph `M` -/

/-- Merged word of `p` and `q` overlapping by `r = ovDef k p q`, total length `2*k - r`. -/
private noncomputable def mergeWord {k : ℕ} (_hk : 1 ≤ k) (p q : Word k) (idx : ℕ) : Letter :=
  if h : idx < k then p ⟨idx, h⟩
  else if h2 : idx - (k - ovDef k p q) < k then q ⟨idx - (k - ovDef k p q), h2⟩
  else 0

private lemma mergeWord_of_ge {k : ℕ} (hk : 1 ≤ k) (p q : Word k) {idx : ℕ}
    (hlo : k - ovDef k p q ≤ idx) (hhi : idx < 2 * k - ovDef k p q) :
    mergeWord hk p q idx = q ⟨idx - (k - ovDef k p q), by have := ovDef_le hk p q; omega⟩ := by
  unfold mergeWord
  have hle := ovDef_le hk p q
  by_cases h1 : idx < k
  · rw [dif_pos h1]
    have hi : idx - (k - ovDef k p q) < ovDef k p q := by omega
    have hspec := ovDef_spec hk p q ⟨idx - (k - ovDef k p q), hi⟩
    convert hspec using 2
    apply Fin.ext; dsimp only; omega
  · rw [dif_neg h1, dif_pos (by omega)]

private lemma mergeWord_revComp {k : ℕ} (hk : 1 ≤ k) {p q : Word k}
    (hp : revComp p = p) (hq : revComp q = q) {idx : ℕ}
    (hhi : idx < 2 * k - ovDef k p q) :
    complement (mergeWord hk p q (2 * k - ovDef k p q - 1 - idx)) = mergeWord hk q p idx := by
  have hle := ovDef_le hk p q
  have hsym : ovDef k q p = ovDef k p q := ovDef_symm_of_pal hq hp
  by_cases h1 : idx < k
  · have hlo' : k - ovDef k p q ≤ 2 * k - ovDef k p q - 1 - idx := by omega
    have hhi' : 2 * k - ovDef k p q - 1 - idx < 2 * k - ovDef k p q := by omega
    rw [mergeWord_of_ge hk p q hlo' hhi']
    have hqp_idx : mergeWord hk q p idx = q ⟨idx, h1⟩ := by
      unfold mergeWord; rw [dif_pos h1]
    rw [hqp_idx]
    have hq_rc := congrFun hq ⟨idx, h1⟩
    rw [← hq_rc]
    simp only [revComp, revIndex]
    congr 2; apply Fin.ext; dsimp only; omega
  · have hlt' : 2 * k - ovDef k p q - 1 - idx < k := by omega
    have hm1 : mergeWord hk p q (2 * k - ovDef k p q - 1 - idx) =
        p ⟨2 * k - ovDef k p q - 1 - idx, hlt'⟩ := by
      unfold mergeWord; rw [dif_pos hlt']
    have hm2 : mergeWord hk q p idx =
        p ⟨idx - (k - ovDef k q p), by omega⟩ := by
      exact mergeWord_of_ge hk q p (by omega) (by omega)
    rw [hm1, hm2]
    have hp_rc := congrFun hp ⟨idx - (k - ovDef k q p), by omega⟩
    rw [← hp_rc]
    simp only [revComp, revIndex]
    congr 2; apply Fin.ext; dsimp only; omega

/-- The `s`-th `k`-mer edge along the shortest de Bruijn path from `head p` to `tail q`. -/
private noncomputable def ovEdge {k : ℕ} (hk : 1 ≤ k) (p q : Word k) (s : ℕ) : Word k :=
  fun j => mergeWord hk p q (s + 1 + j.val)

private noncomputable def ovPath {k : ℕ} (hk : 1 ≤ k) (p q : Word k) : List (Word k) :=
  (List.range ((k - 1) - ovDef k p q)).map (ovEdge hk p q)

private lemma ovPath_length {k : ℕ} (hk : 1 ≤ k) (p q : Word k) :
    (ovPath hk p q).length = (k - 1) - ovDef k p q := by
  simp [ovPath]

private lemma ovEdge_revComp {k : ℕ} (hk : 1 ≤ k) {p q : Word k}
    (hp : revComp p = p) (hq : revComp q = q) {s : ℕ} (hs : s < (k - 1) - ovDef k p q) :
    revComp (ovEdge hk p q s) = ovEdge hk q p (((k - 1) - ovDef k p q) - 1 - s) := by
  have hle := ovDef_le hk p q
  funext j
  simp only [revComp, revIndex, ovEdge]
  have hhi : ((k - 1) - ovDef k p q - 1 - s) + 1 + j.val < 2 * k - ovDef k p q := by
    have := j.isLt; omega
  rw [← mergeWord_revComp hk hp hq hhi]
  congr 2
  have := j.isLt
  omega

private lemma ovPath_count_revComp {k : ℕ} (hk : 1 ≤ k) {p q : Word k}
    (hp : revComp p = p) (hq : revComp q = q) (e : Word k) :
    (ovPath hk p q).count (revComp e) = (ovPath hk q p).count e := by
  have hsym : ovDef k q p = ovDef k p q := ovDef_symm_of_pal hq hp
  let L := (k - 1) - ovDef k p q
  have h1 : (ovPath hk p q).count (revComp e) =
      ((Finset.range L).filter (fun s => ovEdge hk p q s = revComp e)).card := by
    unfold ovPath
    change ((List.range L).map (ovEdge hk p q)).count (revComp e) = _
    rw [List.count_eq_length_filter, List.filter_map]
    simp only [List.length_map]
    change ((List.range L).filter (fun s => ovEdge hk p q s == revComp e)).length = _
    have hnodup : (List.range L).Nodup := List.nodup_range
    have htoFinset : ((List.range L).filter (fun s => ovEdge hk p q s == revComp e)).length =
        ((List.range L).filter (fun s => ovEdge hk p q s == revComp e)).toFinset.card :=
      (List.toFinset_card_of_nodup (hnodup.filter _)).symm
    rw [htoFinset]
    congr 1
    ext s
    simp [Finset.mem_filter, List.mem_toFinset]
  have h2 : (ovPath hk q p).count e =
      ((Finset.range L).filter (fun s => ovEdge hk q p s = e)).card := by
    unfold ovPath
    have hL : (k - 1) - ovDef k q p = L := by dsimp only [L]; rw [hsym]
    rw [hL]
    rw [List.count_eq_length_filter, List.filter_map]
    simp only [List.length_map]
    change ((List.range L).filter (fun s => ovEdge hk q p s == e)).length = _
    have hnodup : (List.range L).Nodup := List.nodup_range
    have htoFinset : ((List.range L).filter (fun s => ovEdge hk q p s == e)).length =
        ((List.range L).filter (fun s => ovEdge hk q p s == e)).toFinset.card :=
      (List.toFinset_card_of_nodup (hnodup.filter _)).symm
    rw [htoFinset]
    congr 1
    ext s
    simp [Finset.mem_filter, List.mem_toFinset]
  rw [h1, h2]
  refine Finset.card_bij (fun s _ => L - 1 - s) ?_ ?_ ?_
  · intro s hs
    have hs_lt : s < L := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hs_eq : ovEdge hk p q s = revComp e := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [← ovEdge_revComp hk hp hq hs_lt, hs_eq, revComp_involutive]
  · intro s₁ hs₁ s₂ hs₂ hEq
    have h1lt : s₁ < L := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
    have h2lt : s₂ < L := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1
    omega
  · intro s hs
    have hs_lt : s < L := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hs_eq : ovEdge hk q p s = e := (Finset.mem_filter.mp hs).2
    refine ⟨L - 1 - s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    have hrc := ovEdge_revComp hk hp hq (s := L - 1 - s) (by omega)
    have hsub : L - 1 - (L - 1 - s) = s := by omega
    change revComp (ovEdge hk p q (L - 1 - s)) = ovEdge hk q p (L - 1 - (L - 1 - s)) at hrc
    rw [hsub, hs_eq] at hrc
    have := congrArg revComp hrc
    rwa [revComp_involutive] at this

/-- For any directed path `L` from `u` to `v` in `G_{k-1}`, `outDeg` and `inDeg` of its edge
count differ only by `+1` at `u` and `-1` at `v`. -/
private lemma list_count_deg_bal {k : ℕ} :
    ∀ (L : List (Word k)) (u v : Word (k - 1)),
      (L = [] → u = v) →
      (∀ (h : L ≠ []), tail (L.head h) = u) →
      (∀ (h : L ≠ []), head (L.getLast h) = v) →
      (∀ (i : ℕ) (hi : i + 1 < L.length), head (L[i]'(by omega)) = tail (L[i + 1]'hi)) →
      ∀ x : Word (k - 1),
        outDeg (fun e => L.count e) x + (if v = x then 1 else 0) =
        inDeg (fun e => L.count e) x + (if u = x then 1 else 0) := by
  intro L
  induction L with
  | nil =>
    intro u v hnil _ _ _ x
    have huv : u = v := hnil rfl
    have h0_out : outDeg (fun _ : Word k => 0) x = 0 := by unfold outDeg; simp
    have h0_in : inDeg (fun _ : Word k => 0) x = 0 := by unfold inDeg; simp
    simp [huv, h0_out, h0_in]
  | cons a rest ih =>
    intro u v _ hhead hlast hadj x
    have hau : tail a = u := hhead (List.cons_ne_nil a rest)
    have hout_cons : outDeg (fun e => (a :: rest).count e) x =
        outDeg (fun e => rest.count e) x + (if tail a = x then 1 else 0) := by
      unfold outDeg
      have hpt : ∀ e : Word k, (if tail e = x then (a :: rest).count e else 0) =
          (if tail e = x then rest.count e else 0) + (if tail e = x then (if e = a then 1 else 0) else 0) := by
        intro e
        rw [List.count_cons]
        by_cases hte : tail e = x
        · simp only [hte, ↓reduceIte, beq_iff_eq]
          by_cases hea : a = e <;> simp [hea, eq_comm]
        · simp [hte]
      rw [Finset.sum_congr rfl (fun e _ => hpt e), Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have hin_cons : inDeg (fun e => (a :: rest).count e) x =
        inDeg (fun e => rest.count e) x + (if head a = x then 1 else 0) := by
      unfold inDeg
      have hpt : ∀ e : Word k, (if head e = x then (a :: rest).count e else 0) =
          (if head e = x then rest.count e else 0) + (if head e = x then (if e = a then 1 else 0) else 0) := by
        intro e
        rw [List.count_cons]
        by_cases hhe : head e = x
        · simp only [hhe, ↓reduceIte, beq_iff_eq]
          by_cases hea : a = e <;> simp [hea, eq_comm]
        · simp [hhe]
      rw [Finset.sum_congr rfl (fun e _ => hpt e), Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    cases rest with
    | nil =>
      have hav : head a = v := hlast (List.cons_ne_nil a [])
      have h0_out : outDeg (fun e : Word k => ([] : List (Word k)).count e) x = 0 := by
        unfold outDeg; simp
      have h0_in : inDeg (fun e : Word k => ([] : List (Word k)).count e) x = 0 := by
        unfold inDeg; simp
      rw [hout_cons, hin_cons, h0_out, h0_in, hau, hav]
      omega
    | cons b rest' =>
      have hab : head a = tail b := hadj 0 (by simp)
      have hrest_bal := ih (head a) v (fun h => absurd h (List.cons_ne_nil b rest'))
        (fun _ => hab.symm)
        (fun h => by
          have := hlast (List.cons_ne_nil a (b :: rest'))
          simpa using this)
        (fun i hi => by
          have := hadj (i + 1) (by simpa using hi)
          simpa using this)
        x
      rw [hout_cons, hin_cons, hau]
      omega

private lemma ovPath_deg_bal {k : ℕ} (hk : 2 ≤ k) (p q : Word k) (x : Word (k - 1)) :
    outDeg (fun e => (ovPath (by omega : 1 ≤ k) p q).count e) x + (if tail q = x then 1 else 0) =
    inDeg (fun e => (ovPath (by omega : 1 ≤ k) p q).count e) x + (if head p = x then 1 else 0) := by
  have hk1 : 1 ≤ k := by omega
  have hle := ovDef_le hk1 p q
  let L := (k - 1) - ovDef k p q
  refine list_count_deg_bal (ovPath hk1 p q) (head p) (tail q) ?_ ?_ ?_ ?_ x
  · intro hnil
    have hL0 : L = 0 := by
      have := congrArg List.length hnil
      simpa [ovPath, L] using this
    have hov : ovDef k p q = k - 1 := by omega
    funext i
    have hi : i.val < ovDef k p q := by have := i.isLt; omega
    have hspec := ovDef_spec hk1 p q ⟨i.val, hi⟩
    dsimp only [head, tail]
    convert hspec using 2
    · apply Fin.ext; dsimp only; omega
  · intro hne
    have hLpos : 0 < L := by
      by_contra h0
      have : (ovPath hk1 p q).length = 0 := by simp [ovPath]; omega
      exact hne (List.eq_nil_of_length_eq_zero this)
    have h0 : (ovPath hk1 p q).head hne = ovEdge hk1 p q 0 := by
      rw [← List.getElem_zero (List.length_pos_of_ne_nil hne)]
      simp [ovPath]
    rw [h0]
    funext i
    simp only [tail, head, ovEdge]
    unfold mergeWord
    have hi : 0 + 1 + i.val < k := by have := i.isLt; omega
    rw [dif_pos hi]
    congr 1; apply Fin.ext; dsimp only; omega
  · intro hne
    have hLpos : 0 < L := by
      by_contra h0
      have : (ovPath hk1 p q).length = 0 := by simp [ovPath]; omega
      exact hne (List.eq_nil_of_length_eq_zero this)
    have hlast : (ovPath hk1 p q).getLast hne = ovEdge hk1 p q (L - 1) := by
      rw [List.getLast_eq_getElem]
      simp [ovPath, L]
    rw [hlast]
    funext i
    simp only [head, tail, ovEdge]
    have hlo : k - ovDef k p q ≤ (L - 1) + 1 + (i.val + 1) := by dsimp only [L]; omega
    have hhi : (L - 1) + 1 + (i.val + 1) < 2 * k - ovDef k p q := by have := i.isLt; dsimp only [L]; omega
    rw [mergeWord_of_ge hk1 p q hlo hhi]
    congr 1; apply Fin.ext; dsimp only [L]; omega
  · intro i hi
    have hiL : i + 1 < L := by simpa [ovPath, L] using hi
    have he1 : (ovPath hk1 p q)[i]'(by omega) = ovEdge hk1 p q i := by simp [ovPath]
    have he2 : (ovPath hk1 p q)[i + 1]'hi = ovEdge hk1 p q (i + 1) := by simp [ovPath]
    rw [he1, he2]
    funext j
    simp only [head, tail, ovEdge]
    congr 1; omega

private lemma sum_even_of_fpf_involution {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) (S : Finset α) (g : α → α) (f : α → ℕ),
      S.card = 2 * r →
      (∀ p ∈ S, g p ∈ S ∧ g (g p) = p ∧ g p ≠ p) →
      (∀ p ∈ S, f (g p) = f p) →
      Even (∑ p ∈ S, f p) := by
  intro r
  induction r with
  | zero =>
    intro S g f hcard _ _
    have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0; exact ⟨0, by simp⟩
  | succ r ih =>
    intro S g f hcard hg hf
    obtain ⟨p, hpS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨hgpS, hggp, hgp_ne⟩ := hg p hpS
    let S₁ := S.erase p
    have hgpS₁ : g p ∈ S₁ := Finset.mem_erase.mpr ⟨hgp_ne, hgpS⟩
    let S' := S₁.erase (g p)
    have hS'card : S'.card = 2 * r := by
      have h1 : S₁.card + 1 = S.card := Finset.card_erase_add_one hpS
      have h2 : S'.card + 1 = S₁.card := Finset.card_erase_add_one hgpS₁
      omega
    have hg' : ∀ x ∈ S', g x ∈ S' ∧ g (g x) = x ∧ g x ≠ x := by
      intro x hxS'
      have hx_ne_gp : x ≠ g p := (Finset.mem_erase.mp hxS').1
      have hx_ne_p : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hxS').2).1
      have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hxS').2).2
      obtain ⟨hgxS, hggx, hgx_ne⟩ := hg x hxS
      have hgx_ne_p : g x ≠ p := fun h => hx_ne_gp (by rw [← hggx, h])
      have hgx_ne_gp : g x ≠ g p := fun h => hx_ne_p (by rw [← hggx, h, hggp])
      exact ⟨Finset.mem_erase.mpr ⟨hgx_ne_gp, Finset.mem_erase.mpr ⟨hgx_ne_p, hgxS⟩⟩, hggx, hgx_ne⟩
    have hf' : ∀ x ∈ S', f (g x) = f x := fun x hx =>
      hf x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    rcases ih S' g f hS'card hg' hf' with ⟨t, ht⟩
    refine ⟨f p + t, ?_⟩
    rw [← Finset.add_sum_erase _ _ hpS]
    change f p + ∑ x ∈ S₁, f x = _
    rw [← Finset.add_sum_erase _ _ hgpS₁]
    change f p + (f (g p) + ∑ x ∈ S', f x) = _
    rw [hf p hpS, ht]
    omega

/- ### Section 3: Twin-deletion closed-walk extraction -/

/-- A nonempty circular walk in the `(k-1)`-order de Bruijn graph. -/
private def IsClosedWalk {k : ℕ} (W : List (Word k)) : Prop :=
  W ≠ [] ∧ ∀ i : Fin W.length,
    head (W[i.val]'i.isLt) = tail (W[(i.val + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

private lemma walk_to_start {k : ℕ} (hk : 2 ≤ k) (he : Even k) (v₀ : Word (k - 1)) :
    ∀ (N : ℕ) (M : Word k → ℕ) (u : Word (k - 1)) (P : List (Word k)),
      totalEdges M ≤ N →
      (∀ x, M (revComp x) = M x) →
      (∀ p, revComp p = p → Even (M p)) →
      P ≠ [] →
      (∀ h : P ≠ [], tail (P.head h) = v₀) →
      (∀ h : P ≠ [], head (P.getLast h) = u) →
      (∀ (i : ℕ) (hi : i + 1 < P.length), head (P[i]'(by omega)) = tail (P[i + 1]'hi)) →
      (∀ v : Word (k - 1),
        outDeg M v + (if v = v₀ then 1 else 0) + (if v = revComp u then 1 else 0) =
        inDeg M v + (if v = u then 1 else 0) + (if v = revComp v₀ then 1 else 0)) →
      ∃ (C : List (Word k)) (M' : Word k → ℕ),
        IsClosedWalk C ∧
        (∀ h : C ≠ [], tail (C.head h) = v₀) ∧
        (∀ x, M' (revComp x) = M' x) ∧
        (∀ p, revComp p = p → Even (M' p)) ∧
        (∀ v : Word (k - 1), outDeg M' v = inDeg M' v) ∧
        (∀ x, C.count x + C.count (revComp x) + M' x =
              P.count x + P.count (revComp x) + M x) := by
  intro N
  induction N with
  | zero =>
    intro M u P hMN hMsym hMev hPne hPhead hPlast hPadj hbal
    have huv₀ : u = v₀ := by
      by_contra hne
      have hodd : Odd (k - 1) := by rcases he with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      have hne_rc : revComp u ≠ u := revComp_ne_self_of_odd hodd u
      have h0 : outDeg M u = 0 := by
        unfold outDeg
        refine Finset.sum_eq_zero fun e _ => ?_
        have hMe0 : M e = 0 := by
          have := Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
          change M e ≤ totalEdges M at this; omega
        simp [hMe0]
      have hbu := hbal u
      rw [h0, if_neg hne, if_neg hne_rc.symm, if_pos rfl] at hbu
      omega
    subst huv₀
    have hCW : IsClosedWalk P := by
      refine ⟨hPne, fun i => ?_⟩
      by_cases hlt : i.val + 1 < P.length
      · have hmod : (i.val + 1) % P.length = i.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod]
        exact hPadj i.val hlt
      · have hlast_idx : i.val = P.length - 1 := by omega
        have hmod : (i.val + 1) % P.length = 0 := by
          have : i.val + 1 = P.length := by omega
          rw [this, Nat.mod_self]
        have h1 : P[i.val]'i.isLt = P.getLast hPne := by
          rw [List.getLast_eq_getElem]; congr 1
        have h2 : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hPne)) = P.head hPne := by
          rw [← List.getElem_zero (List.length_pos_of_ne_nil hPne)]; congr 1
        rw [h1, h2, hPlast hPne, hPhead hPne]
    refine ⟨P, M, hCW, hPhead, hMsym, hMev, ?_, fun _ => rfl⟩
    intro v
    have hbv := hbal v
    omega
  | succ N ih =>
    intro M u P hMN hMsym hMev hPne hPhead hPlast hPadj hbal
    by_cases huv₀ : u = v₀
    · subst huv₀
      have hCW : IsClosedWalk P := by
        refine ⟨hPne, fun i => ?_⟩
        by_cases hlt : i.val + 1 < P.length
        · have hmod : (i.val + 1) % P.length = i.val + 1 := Nat.mod_eq_of_lt hlt
          simp only [hmod]
          exact hPadj i.val hlt
        · have hlast_idx : i.val = P.length - 1 := by omega
          have hmod : (i.val + 1) % P.length = 0 := by
            have : i.val + 1 = P.length := by omega
            rw [this, Nat.mod_self]
          have h1 : P[i.val]'i.isLt = P.getLast hPne := by
            rw [List.getLast_eq_getElem]; congr 1
          have h2 : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hPne)) = P.head hPne := by
            rw [← List.getElem_zero (List.length_pos_of_ne_nil hPne)]; congr 1
          rw [h1, h2, hPlast hPne, hPhead hPne]
      refine ⟨P, M, hCW, hPhead, hMsym, hMev, ?_, fun _ => rfl⟩
      intro v
      have hbv := hbal v
      omega
    · have hodd : Odd (k - 1) := by rcases he with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      have hne_rc : revComp u ≠ u := revComp_ne_self_of_odd hodd u
      have hbu := hbal u
      rw [if_neg huv₀, if_neg hne_rc.symm, if_pos rfl] at hbu
      have hout_pos : 0 < outDeg M u := by omega
      have hex_e : ∃ e : Word k, tail e = u ∧ 1 ≤ M e := by
        by_contra hall
        push Not at hall
        have h0 : outDeg M u = 0 := by
          unfold outDeg
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases hte : tail e = u
          · have : M e = 0 := by have := hall e hte; omega
            simp [hte, this]
          · simp [hte]
        omega
      obtain ⟨e, hte, he1⟩ := hex_e
      let M₁ := delTwin M e
      have hM₁_tot : totalEdges M₁ + 2 = totalEdges M := delTwin_totalEdges hMsym hMev he1
      have hM₁_le : totalEdges M₁ ≤ N := by omega
      have hM₁_sym : ∀ x, M₁ (revComp x) = M₁ x := delTwin_symm hMsym e
      have hM₁_ev : ∀ p, revComp p = p → Even (M₁ p) := delTwin_even hMev e
      let P₁ := P ++ [e]
      have hP₁_ne : P₁ ≠ [] := by simp [P₁]
      have hP₁_head : ∀ h : P₁ ≠ [], tail (P₁.head h) = v₀ := by
        intro h
        have : P₁.head h = P.head hPne := by
          cases P with
          | nil => exact absurd rfl hPne
          | cons a _ => rfl
        rw [this, hPhead hPne]
      have hP₁_last : ∀ h : P₁ ≠ [], head (P₁.getLast h) = head e := by
        intro h
        simp [P₁]
      have hP₁_adj : ∀ (i : ℕ) (hi : i + 1 < P₁.length),
          head (P₁[i]'(by omega)) = tail (P₁[i + 1]'hi) := by
        intro i hi
        have hlen : P₁.length = P.length + 1 := by simp [P₁]
        by_cases hlt : i + 1 < P.length
        · have h1 : P₁[i]'(by omega) = P[i]'(by omega) := List.getElem_append_left (by omega)
          have h2 : P₁[i + 1]'hi = P[i + 1]'hlt := List.getElem_append_left hlt
          rw [h1, h2]
          exact hPadj i hlt
        · have hi_eq : i = P.length - 1 := by omega
          have h1 : P₁[i]'(by omega) = P.getLast hPne := by
            rw [List.getElem_append_left (by omega : i < P.length), List.getLast_eq_getElem]
            congr 1
          have h2 : P₁[i + 1]'hi = e := by
            have hge : P.length ≤ i + 1 := by omega
            rw [List.getElem_append_right hge]
            have h0 : i + 1 - P.length = 0 := by omega
            simp [h0]
          rw [h1, h2, hPlast hPne, hte]
      have hbal₁ : ∀ v : Word (k - 1),
          outDeg M₁ v + (if v = v₀ then 1 else 0) + (if v = revComp (head e) then 1 else 0) =
          inDeg M₁ v + (if v = head e then 1 else 0) + (if v = revComp v₀ then 1 else 0) := by
        intro v
        have hbv := hbal v
        have hout := delTwin_outDeg (by omega : 1 ≤ k) hMsym hMev he1 v
        have hin := delTwin_inDeg (by omega : 1 ≤ k) hMsym hMev he1 v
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
        dsimp only [M₁]
        omega
      obtain ⟨C, M', hCW, hChead, hM'sym, hM'ev, hM'bal, hcnt⟩ :=
        ih M₁ (head e) P₁ hM₁_le hM₁_sym hM₁_ev hP₁_ne hP₁_head hP₁_last hP₁_adj hbal₁
      refine ⟨C, M', hCW, hChead, hM'sym, hM'ev, hM'bal, fun x => ?_⟩
      rw [hcnt x]
      have hP1x : P₁.count x = P.count x + (if x = e then 1 else 0) := by
        simp only [P₁, List.count_append, List.count_singleton, beq_iff_eq]
        congr 1; exact if_congr eq_comm rfl rfl
      have hP1rx : P₁.count (revComp x) = P.count (revComp x) + (if revComp x = e then 1 else 0) := by
        simp only [P₁, List.count_append, List.count_singleton, beq_iff_eq]
        congr 1; exact if_congr eq_comm rfl rfl
      have hdt := delTwin_add_count hMsym hMev he1 x
      dsimp only [M₁]
      rw [hP1x, hP1rx]
      omega

private lemma extract_cycle {k : ℕ} (hk : 2 ≤ k) (he : Even k)
    {M : Word k → ℕ}
    (hMsym : ∀ x, M (revComp x) = M x)
    (hMev : ∀ p, revComp p = p → Even (M p))
    (hMbal : ∀ v : Word (k - 1), outDeg M v = inDeg M v)
    {e₀ : Word k} (he₀ : 1 ≤ M e₀) :
    ∃ (C : List (Word k)) (M' : Word k → ℕ),
      IsClosedWalk C ∧
      (∀ h : C ≠ [], tail (C.head h) = tail e₀) ∧
      (∀ x, M' (revComp x) = M' x) ∧
      (∀ p, revComp p = p → Even (M' p)) ∧
      (∀ v : Word (k - 1), outDeg M' v = inDeg M' v) ∧
      (∀ x, C.count x + C.count (revComp x) + M' x = M x) ∧
      totalEdges M' < totalEdges M := by
  let M₁ := delTwin M e₀
  have hM₁_tot : totalEdges M₁ + 2 = totalEdges M := delTwin_totalEdges hMsym hMev he₀
  have hM₁_sym : ∀ x, M₁ (revComp x) = M₁ x := delTwin_symm hMsym e₀
  have hM₁_ev : ∀ p, revComp p = p → Even (M₁ p) := delTwin_even hMev e₀
  have hbal₁ : ∀ v : Word (k - 1),
      outDeg M₁ v + (if v = tail e₀ then 1 else 0) + (if v = revComp (head e₀) then 1 else 0) =
      inDeg M₁ v + (if v = head e₀ then 1 else 0) + (if v = revComp (tail e₀) then 1 else 0) := by
    intro v
    have hbv := hMbal v
    have hout := delTwin_outDeg (by omega : 1 ≤ k) hMsym hMev he₀ v
    have hin := delTwin_inDeg (by omega : 1 ≤ k) hMsym hMev he₀ v
    have hc1 : (if tail e₀ = v then 1 else 0) = (if v = tail e₀ then 1 else 0) :=
      if_congr eq_comm rfl rfl
    have hc2 : (if revComp (tail e₀) = v then 1 else 0) = (if v = revComp (tail e₀) then 1 else 0) :=
      if_congr eq_comm rfl rfl
    have hc3 : (if head e₀ = v then 1 else 0) = (if v = head e₀ then 1 else 0) :=
      if_congr eq_comm rfl rfl
    have hc4 : (if revComp (head e₀) = v then 1 else 0) = (if v = revComp (head e₀) then 1 else 0) :=
      if_congr eq_comm rfl rfl
    rw [hc1, hc4] at hout
    rw [hc2, hc3] at hin
    dsimp only [M₁]
    omega
  obtain ⟨C, M', hCW, hChead, hM'sym, hM'ev, hM'bal, hcnt⟩ :=
    walk_to_start hk he (tail e₀) (totalEdges M₁) M₁ (head e₀) [e₀] le_rfl hM₁_sym hM₁_ev
      (List.cons_ne_nil e₀ []) (fun _ => rfl) (fun _ => rfl) (fun _ hi => by simp at hi) hbal₁
  have hcnt' : ∀ x, C.count x + C.count (revComp x) + M' x = M x := by
    intro x
    rw [hcnt x]
    have h1 : ([e₀] : List (Word k)).count x = if x = e₀ then 1 else 0 := by
      simp only [List.count_singleton, beq_iff_eq]; exact if_congr eq_comm rfl rfl
    have h2 : ([e₀] : List (Word k)).count (revComp x) = if revComp x = e₀ then 1 else 0 := by
      simp only [List.count_singleton, beq_iff_eq]; exact if_congr eq_comm rfl rfl
    have hdt := delTwin_add_count hMsym hMev he₀ x
    dsimp only [M₁]
    rw [h1, h2]
    omega
  have hlt : totalEdges M' < totalEdges M := by
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Word k))) rfl fun x _ => hcnt' x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hCpos : 0 < ∑ x : Word k, C.count x := by
      have hmem : C.head hCW.1 ∈ C := List.head_mem hCW.1
      have hpos : 0 < C.count (C.head hCW.1) := List.count_pos_iff.mpr hmem
      have hle : C.count (C.head hCW.1) ≤ ∑ x : Word k, C.count x :=
        Finset.single_le_sum (f := fun x : Word k => C.count x)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (C.head hCW.1))
      omega
    change _ + _ + totalEdges M' = totalEdges M at hsum
    omega
  exact ⟨C, M', hCW, hChead, hM'sym, hM'ev, hM'bal, hcnt', hlt⟩

/- ### Section 4: Splicing closed walks and Hierholzer assembly on `G_{k-1}` -/

private lemma rotate_isClosedWalk {k : ℕ} {W : List (Word k)} (hW : IsClosedWalk W)
    (idx : Fin W.length) :
    IsClosedWalk (W.drop idx.val ++ W.take idx.val) ∧
    (W.drop idx.val ++ W.take idx.val).length = W.length ∧
    (∀ x, (W.drop idx.val ++ W.take idx.val).count x = W.count x) ∧
    ∀ h : (W.drop idx.val ++ W.take idx.val) ≠ [],
      (W.drop idx.val ++ W.take idx.val).head h = W[idx.val]'idx.isLt := by
  let R := W.drop idx.val ++ W.take idx.val
  have hRlen : R.length = W.length := by
    simp only [R, List.length_append, List.length_drop, List.length_take]
    have := idx.isLt
    omega
  have hRne : R ≠ [] := by
    intro h0
    have : W.length = 0 := by rw [← hRlen, h0]; rfl
    exact hW.1 (List.eq_nil_of_length_eq_zero this)
  have hRget : ∀ (j : ℕ) (hj : j < R.length),
      R[j]'hj = W[(idx.val + j) % W.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW.1)) := by
    intro j hj
    have hjW : j < W.length := by omega
    dsimp only [R]
    by_cases h1 : j < (W.drop idx.val).length
    · rw [List.getElem_append_left h1, List.getElem_drop]
      have hlt : idx.val + j < W.length := by simp at h1; omega
      congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (by omega), List.getElem_take]
      have hge : W.length ≤ idx.val + j := by simp at h1; omega
      have hlt2 : idx.val + j < 2 * W.length := by omega
      congr 1
      have hmod : (idx.val + j) % W.length = idx.val + j - W.length := by
        have hsub : idx.val + j = W.length + (idx.val + j - W.length) := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, List.length_drop]
      omega
  have hRCW : IsClosedWalk R := by
    refine ⟨hRne, fun i => ?_⟩
    rw [hRget i.val i.isLt, hRget ((i.val + 1) % R.length) (Nat.mod_lt _ (List.length_pos_of_ne_nil hRne))]
    have hmod_eq : ∀ m : ℕ, (idx.val + (m + 1) % R.length) % W.length =
        ((idx.val + m) % W.length + 1) % W.length := by
      intro m
      rw [hRlen]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((idx.val + m) % W.length), Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hstep := hW.2 ⟨(idx.val + i.val) % W.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hW.1)⟩
    dsimp only at hstep
    simp only [hmod_eq i.val]
    exact hstep
  have hRcnt : ∀ x, R.count x = W.count x := by
    intro x
    dsimp only [R]
    rw [List.count_append, add_comm, ← List.count_append, List.take_append_drop]
  have hRhead : ∀ h : R ≠ [], R.head h = W[idx.val]'idx.isLt := by
    intro h
    rw [← List.getElem_zero (List.length_pos_of_ne_nil h), hRget 0 (List.length_pos_of_ne_nil h)]
    congr 1
    simp [Nat.mod_eq_of_lt idx.isLt]
  exact ⟨hRCW, hRlen, hRcnt, hRhead⟩

private lemma splice_closedWalk {k : ℕ} {W C : List (Word k)}
    (hW : IsClosedWalk W) (hC : IsClosedWalk C)
    (idx : Fin W.length) (hmatch : tail (W[idx.val]'idx.isLt) = tail (C.head hC.1)) :
    ∃ W' : List (Word k),
      IsClosedWalk W' ∧
      (∀ x, W'.count x = W.count x + C.count x) := by
  let R := W.drop idx.val ++ W.take idx.val
  obtain ⟨hRCW, _, hRcnt, hRhead⟩ := rotate_isClosedWalk hW idx
  change IsClosedWalk R at hRCW
  have hRne : R ≠ [] := hRCW.1
  have hRlen_pos : 0 < R.length := List.length_pos_of_ne_nil hRne
  have hClen_pos : 0 < C.length := List.length_pos_of_ne_nil hC.1
  let W' := R ++ C
  have hW'ne : W' ≠ [] := by simp [W', hRne]
  have hW'len : W'.length = R.length + C.length := List.length_append
  have hRlast : head (R[R.length - 1]'(by omega)) = tail (R[0]'hRlen_pos) := by
    have h := hRCW.2 ⟨R.length - 1, by omega⟩
    have hmod : (R.length - 1 + 1) % R.length = 0 := by
      have : R.length - 1 + 1 = R.length := by omega
      rw [this, Nat.mod_self]
    dsimp only at h
    simp only [hmod] at h
    exact h
  have hClast : head (C[C.length - 1]'(by omega)) = tail (C[0]'hClen_pos) := by
    have h := hC.2 ⟨C.length - 1, by omega⟩
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    dsimp only at h
    simp only [hmod] at h
    exact h
  have hR0C0 : tail (R[0]'hRlen_pos) = tail (C[0]'hClen_pos) := by
    rw [List.getElem_zero, hRhead hRne, hmatch, List.getElem_zero]
  have hW'CW : IsClosedWalk W' := by
    refine ⟨hW'ne, fun i => ?_⟩
    by_cases h1 : i.val + 1 < R.length
    · have hmod : (i.val + 1) % W'.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have ha : W'[i.val]'i.isLt = R[i.val]'(by omega) := List.getElem_append_left (by omega)
      have hb : W'[(i.val + 1) % W'.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW'ne)) =
          R[i.val + 1]'h1 := by
        have hltR : (i.val + 1) % W'.length < R.length := by omega
        rw [List.getElem_append_left hltR]
        congr 1
      rw [ha, hb]
      have hstep := hRCW.2 ⟨i.val, by omega⟩
      have hmodR : (i.val + 1) % R.length = i.val + 1 := Nat.mod_eq_of_lt h1
      dsimp only at hstep
      simp only [hmodR] at hstep
      exact hstep
    · by_cases h2 : i.val < R.length
      · have hi_eq : i.val = R.length - 1 := by omega
        have hmod : (i.val + 1) % W'.length = R.length := by
          have : i.val + 1 = R.length := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have ha : W'[i.val]'i.isLt = R[R.length - 1]'(by omega) := by
          rw [List.getElem_append_left h2]; congr 1
        have hb : W'[(i.val + 1) % W'.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW'ne)) =
            C[0]'hClen_pos := by
          have hge : R.length ≤ (i.val + 1) % W'.length := by omega
          rw [List.getElem_append_right hge]
          congr 1; omega
        rw [ha, hb, hRlast, hR0C0]
      · by_cases h3 : i.val + 1 < W'.length
        · have hmod : (i.val + 1) % W'.length = i.val + 1 := Nat.mod_eq_of_lt h3
          have ha : W'[i.val]'i.isLt = C[i.val - R.length]'(by omega) :=
            List.getElem_append_right (by omega)
          have hb : W'[(i.val + 1) % W'.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW'ne)) =
              C[i.val - R.length + 1]'(by omega) := by
            have hge : R.length ≤ (i.val + 1) % W'.length := by omega
            rw [List.getElem_append_right hge]
            congr 1; omega
          rw [ha, hb]
          have hstep := hC.2 ⟨i.val - R.length, by omega⟩
          have hmodC : (i.val - R.length + 1) % C.length = i.val - R.length + 1 :=
            Nat.mod_eq_of_lt (by omega)
          dsimp only at hstep
          simp only [hmodC] at hstep
          exact hstep
        · have hi_eq : i.val = W'.length - 1 := by omega
          have hmod : (i.val + 1) % W'.length = 0 := by
            have : i.val + 1 = W'.length := by omega
            rw [this, Nat.mod_self]
          have ha : W'[i.val]'i.isLt = C[C.length - 1]'(by omega) := by
            rw [List.getElem_append_right (by omega : R.length ≤ i.val)]
            congr 1; omega
          have hb : W'[(i.val + 1) % W'.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW'ne)) =
              R[0]'hRlen_pos := by
            have hltR : (i.val + 1) % W'.length < R.length := by omega
            rw [List.getElem_append_left hltR]
            congr 1
          rw [ha, hb, hClast, ← hR0C0]
  refine ⟨W', hW'CW, fun x => ?_⟩
  simp only [W', List.count_append]
  dsimp only [R]
  rw [hRcnt x]

/-- Strong connectivity of the `(k-1)`-order de Bruijn graph: every nonempty proper subset of
`Word (k - 1)` has an outgoing edge in `Word k`. -/
private lemma exists_bridge_edge {k : ℕ} (hk : 2 ≤ k) (U : Set (Word (k - 1)))
    {u v : Word (k - 1)} (hu : u ∈ U) (hv : v ∉ U) :
    ∃ e : Word k, tail e ∈ U ∧ head e ∉ U := by
  -- Interpolate from `u` to `v` in `k - 1` shift steps
  let f : ℕ → Word (k - 1) := fun s i =>
    if h : i.val + s < k - 1 then u ⟨i.val + s, h⟩
    else if h2 : i.val + s - (k - 1) < k - 1 then v ⟨i.val + s - (k - 1), h2⟩
    else 0
  have hf0 : f 0 = u := by
    funext i; dsimp only [f]; rw [dif_pos (by have := i.isLt; omega)]; congr 1
  have hfk : f (k - 1) = v := by
    funext i; dsimp only [f]; rw [dif_neg (by omega), dif_pos (by have := i.isLt; omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  have hex : ∃ s : ℕ, s ≤ k - 1 ∧ f s ∉ U := ⟨k - 1, le_rfl, by rwa [hfk]⟩
  classical
  let s₀ := Nat.find hex
  have hs₀_spec := Nat.find_spec hex
  have hs₀_pos : 0 < s₀ := by
    by_contra h0
    have hs0 : s₀ = 0 := by omega
    have hmem : f s₀ ∈ U := by rw [hs0, hf0]; exact hu
    exact hs₀_spec.2 hmem
  have hprev_in : f (s₀ - 1) ∈ U := by
    by_contra hnot
    exact Nat.find_min hex (by omega : s₀ - 1 < s₀) ⟨by omega, hnot⟩
  let e : Word k := fun i =>
    if h : i.val < k - 1 then f (s₀ - 1) ⟨i.val, h⟩
    else f s₀ ⟨k - 2, by omega⟩
  have hte : tail e = f (s₀ - 1) := by
    funext i; dsimp only [tail, e]; rw [dif_pos i.isLt]
  have hhe : head e = f s₀ := by
    funext i
    dsimp only [head, e]
    by_cases hi : i.val + 1 < k - 1
    · rw [dif_pos hi]
      dsimp only [f]
      have hs₀_le : s₀ ≤ k - 1 := hs₀_spec.1
      by_cases hlt : i.val + s₀ < k - 1
      · rw [dif_pos (by omega), dif_pos hlt]
        congr 1; apply Fin.ext; dsimp only; omega
      · rw [dif_neg (by omega), dif_pos (by have := i.isLt; omega),
            dif_neg hlt, dif_pos (by have := i.isLt; omega)]
        congr 1; apply Fin.ext; dsimp only; omega
    · rw [dif_neg hi]
      congr 1; apply Fin.ext; have := i.isLt; dsimp only; omega
  exact ⟨e, hte ▸ hprev_in, hhe ▸ hs₀_spec.2⟩

/-- Hierholzer assembly: merge all remaining edges of `M_rem` into `W` until `M_rem = 0`. -/
private lemma build_euler_walk {k : ℕ} (hk : 2 ≤ k) (he : Even k)
    (M : Word k → ℕ) (hM_ge1 : ∀ e : Word k, 1 ≤ M e) :
    ∀ (N : ℕ) (W : List (Word k)) (M_rem : Word k → ℕ),
      totalEdges M_rem ≤ N →
      IsClosedWalk W →
      (∀ x, M_rem (revComp x) = M_rem x) →
      (∀ p, revComp p = p → Even (M_rem p)) →
      (∀ v : Word (k - 1), outDeg M_rem v = inDeg M_rem v) →
      (∀ x, W.count x + W.count (revComp x) + M_rem x = M x) →
      ∃ W_full : List (Word k),
        IsClosedWalk W_full ∧
        ∀ x, W_full.count x + W_full.count (revComp x) = M x := by
  intro N
  induction N with
  | zero =>
    intro W M_rem hN hW _ _ _ hcnt
    refine ⟨W, hW, fun x => ?_⟩
    have h0 : M_rem x = 0 := by
      have := Finset.single_le_sum (f := M_rem) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      change M_rem x ≤ totalEdges M_rem at this; omega
    have := hcnt x; omega
  | succ N ih =>
    intro W M_rem hN hW hsym hev hbal hcnt
    by_cases hzero : totalEdges M_rem = 0
    · refine ⟨W, hW, fun x => ?_⟩
      have h0 : M_rem x = 0 := by
        have := Finset.single_le_sum (f := M_rem) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        change M_rem x ≤ totalEdges M_rem at this; omega
      have := hcnt x; omega
    · -- There is at least one remaining edge in `M_rem`
      have hex_rem : ∃ e : Word k, 1 ≤ M_rem e := by
        by_contra hall
        push Not at hall
        have h0 : totalEdges M_rem = 0 := Finset.sum_eq_zero fun e _ => by
          have := hall e; omega
        exact hzero h0
      obtain ⟨e_any, he_any⟩ := hex_rem
      -- Let U = vertices visited by W or revComp(W)
      let U_W : Set (Word (k - 1)) := {v | ∃ idx : Fin W.length, tail (W[idx.val]'idx.isLt) = v}
      let U : Set (Word (k - 1)) := {v | v ∈ U_W ∨ revComp v ∈ U_W}
      have hW_pos : 0 < W.length := List.length_pos_of_ne_nil hW.1
      have hhead_mem : ∀ idx : Fin W.length, head (W[idx.val]'idx.isLt) ∈ U_W := by
        intro idx
        exact ⟨⟨(idx.val + 1) % W.length, Nat.mod_lt _ hW_pos⟩, (hW.2 idx).symm⟩
      -- Find an edge `e_touch` in `M_rem` with `tail e_touch ∈ U`
      have hex_touch : ∃ e : Word k, 1 ≤ M_rem e ∧ tail e ∈ U := by
        by_cases hin : tail e_any ∈ U
        · exact ⟨e_any, he_any, hin⟩
        · have hu0 : tail (W[0]'hW_pos) ∈ U := Or.inl ⟨⟨0, hW_pos⟩, rfl⟩
          obtain ⟨e_br, hbr_in, hbr_out⟩ := exists_bridge_edge hk U hu0 hin
          have hbr_rem : 1 ≤ M_rem e_br := by
            have h1 := hM_ge1 e_br
            have hc := hcnt e_br
            have hc1 : W.count e_br = 0 := by
              by_contra hpos
              have hmem : e_br ∈ W := List.count_pos_iff.mp (Nat.pos_of_ne_zero hpos)
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
              have hmem_head : head e_br ∈ U_W := by
                rw [← hidx_eq]; exact hhead_mem ⟨idx, hidx_lt⟩
              exact hbr_out (Or.inl hmem_head)
            have hc2 : W.count (revComp e_br) = 0 := by
              by_contra hpos
              have hmem : revComp e_br ∈ W := List.count_pos_iff.mp (Nat.pos_of_ne_zero hpos)
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
              have hmem_tail : tail (revComp e_br) ∈ U_W := ⟨⟨idx, hidx_lt⟩, hidx_eq ▸ rfl⟩
              rw [tail_revComp (by omega : 1 ≤ k) e_br] at hmem_tail
              exact hbr_out (Or.inr hmem_tail)
            omega
          exact ⟨e_br, hbr_rem, hbr_in⟩
      obtain ⟨e_touch, he_touch, htail_U⟩ := hex_touch
      -- Upgrade to an edge `e₀` in `M_rem` whose `tail e₀` is directly in `U_W`
      have hex_e0 : ∃ e₀ : Word k, 1 ≤ M_rem e₀ ∧ tail e₀ ∈ U_W := by
        rcases htail_U with hUW | hdual
        · exact ⟨e_touch, he_touch, hUW⟩
        · have hre_rem : 1 ≤ M_rem (revComp e_touch) := by rw [hsym]; exact he_touch
          have hhead_re : head (revComp e_touch) = revComp (tail e_touch) :=
            head_revComp (by omega : 1 ≤ k) e_touch
          have hin_pos : 0 < inDeg M_rem (revComp (tail e_touch)) := by
            unfold inDeg
            have hle : (if head (revComp e_touch) = revComp (tail e_touch) then M_rem (revComp e_touch) else 0) ≤
                ∑ e : Word k, (if head e = revComp (tail e_touch) then M_rem e else 0) :=
              Finset.single_le_sum (f := fun e : Word k =>
                if head e = revComp (tail e_touch) then M_rem e else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ (revComp e_touch))
            rw [if_pos hhead_re] at hle
            omega
          have hout_pos : 0 < outDeg M_rem (revComp (tail e_touch)) := by
            rw [hbal]; exact hin_pos
          have hex_out : ∃ e₀ : Word k, tail e₀ = revComp (tail e_touch) ∧ 1 ≤ M_rem e₀ := by
            by_contra hall
            push Not at hall
            have h0 : outDeg M_rem (revComp (tail e_touch)) = 0 := by
              unfold outDeg
              refine Finset.sum_eq_zero fun e _ => ?_
              by_cases hte : tail e = revComp (tail e_touch)
              · have : M_rem e = 0 := by have := hall e hte; omega
                simp [hte, this]
              · simp [hte]
            omega
          obtain ⟨e₀, he₀_t, he₀_rem⟩ := hex_out
          exact ⟨e₀, he₀_rem, he₀_t ▸ hdual⟩
      obtain ⟨e₀, he₀_rem, ⟨idx, hidx_eq⟩⟩ := hex_e0
      obtain ⟨C, M', hCW, hChead, hM'sym, hM'ev, hM'bal, hCcnt, hM'lt⟩ :=
        extract_cycle hk he hsym hev hbal he₀_rem
      have hmatch : tail (W[idx.val]'idx.isLt) = tail (C.head hCW.1) := by
        rw [hidx_eq, hChead hCW.1]
      obtain ⟨W', hW'CW, hW'cnt⟩ := splice_closedWalk hW hCW idx hmatch
      refine ih W' M' (by omega) hW'CW hM'sym hM'ev hM'bal fun x => ?_
      have h1 := hW'cnt x
      have h2 := hW'cnt (revComp x)
      have h3 := hCcnt x
      have h4 := hcnt x
      omega

/- ### Section 5: Main proof of `H2` -/

private lemma circular_word_matches {k : ℕ} (hk : 1 ≤ k) {W : List (Word k)} (hW : IsClosedWalk W) :
    let w : Word W.length := fun i => (W[i.val]'i.isLt) ⟨0, by omega⟩
    ∀ (i : Fin W.length) (j : Fin k),
      w ⟨(i.val + j.val) % W.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hW.1)⟩ =
      (W[i.val]'i.isLt) j := by
  intro w
  have hLpos : 0 < W.length := List.length_pos_of_ne_nil hW.1
  have hind : ∀ (m : ℕ) (hm : m < k) (i : Fin W.length),
      w ⟨(i.val + m) % W.length, Nat.mod_lt _ hLpos⟩ = (W[i.val]'i.isLt) ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm i
      have hmod : (i.val + 0) % W.length = i.val := by
        rw [add_zero, Nat.mod_eq_of_lt i.isLt]
      have hfin : (⟨(i.val + 0) % W.length, Nat.mod_lt _ hLpos⟩ : Fin W.length) = i := Fin.ext hmod
      rw [hfin]
    | succ m ih =>
      intro hm i
      let i' : Fin W.length := ⟨(i.val + 1) % W.length, Nat.mod_lt _ hLpos⟩
      have hih := ih (by omega) i'
      have hmod : (i'.val + m) % W.length = (i.val + (m + 1)) % W.length := by
        dsimp only [i']
        rw [Nat.mod_add_mod, add_assoc, add_comm 1 m]
      have hstep := congrFun (hW.2 i) ⟨m, by omega⟩
      dsimp only [head, tail] at hstep
      have hidx : (⟨(i'.val + m) % W.length, Nat.mod_lt _ hLpos⟩ : Fin W.length) =
          ⟨(i.val + (m + 1)) % W.length, Nat.mod_lt _ hLpos⟩ := by
        apply Fin.ext; exact hmod
      rw [← hidx, hih]
      exact hstep.symm
  intro i j
  exact hind j.val j.isLt i

theorem main_H2 : OMA.R_shortest_double_stranded_dna_all_kmers_even_R1.H2 := by
  classical
  intro k hk he
  dsimp only
  intro g hg
  have hk1 : 1 ≤ k := by omega
  let S : Finset (Word k) := Finset.univ.filter (fun p => revComp p = p)
  have hS_eq : (Finset.univ : Finset (Word k)).filter (fun w => revComp w = w) = S := by
    ext x; simp [S]
  have hg_S : ∀ p ∈ S, g p ∈ S ∧ g (g p) = p ∧ g p ≠ p := by
    intro p hp
    have hp' : p ∈ (Finset.univ : Finset (Word k)).filter (fun w => revComp w = w) := by
      rwa [hS_eq]
    obtain ⟨h1, h2, h3⟩ := hg p hp'
    exact ⟨by rwa [← hS_eq], h2, h3⟩
  have hS_card : S.card = 4 ^ (k / 2) := card_palindromes he
  have hS_even : ∃ r : ℕ, S.card = 2 * r := by
    have hk2 : 1 ≤ k / 2 := by omega
    refine ⟨2 * 4 ^ (k / 2 - 1), ?_⟩
    rw [hS_card]
    conv_lhs => rw [show k / 2 = (k / 2 - 1) + 1 by omega, pow_succ]
    ring
  -- Build the balanced RC-symmetric multigraph M
  let M : Word k → ℕ := fun e =>
    1 + (if revComp e = e then 1 else 0) + ∑ p ∈ S, (ovPath hk1 p (g p)).count e
  have hM_ge1 : ∀ e : Word k, 1 ≤ M e := fun e => by dsimp only [M]; omega
  -- RC-symmetry of M
  have hM_sym : ∀ e : Word k, M (revComp e) = M e := by
    intro e
    dsimp only [M]
    have hiff : revComp (revComp e) = revComp e ↔ revComp e = e := by
      rw [revComp_involutive]; exact eq_comm
    have hif : (if revComp (revComp e) = revComp e then 1 else 0) =
        if revComp e = e then 1 else 0 := if_congr hiff rfl rfl
    rw [hif]
    congr 1
    refine Finset.sum_bij (fun p _ => g p) (fun p hp => (hg_S p hp).1) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (hg_S p₁ hp₁).2.1
      have h2 := (hg_S p₂ hp₂).2.1
      rw [← h1, hEq, h2]
    · intro q hq
      exact ⟨g q, (hg_S q hq).1, (hg_S q hq).2.1⟩
    · intro p hp
      have hp_pal : revComp p = p := (Finset.mem_filter.mp hp).2
      have hgp_pal : revComp (g p) = g p := (Finset.mem_filter.mp (hg_S p hp).1).2
      rw [(hg_S p hp).2.1]
      exact ovPath_count_revComp hk1 hp_pal hgp_pal e
  -- Evenness of M on palindromes
  have hM_ev : ∀ e : Word k, revComp e = e → Even (M e) := by
    intro e he_pal
    dsimp only [M]
    rw [if_pos he_pal]
    obtain ⟨r, hr⟩ := hS_even
    have hsum_ev : Even (∑ p ∈ S, (ovPath hk1 p (g p)).count e) := by
      refine sum_even_of_fpf_involution r S g (fun p => (ovPath hk1 p (g p)).count e) hr hg_S ?_
      intro p hp
      have hp_pal : revComp p = p := (Finset.mem_filter.mp hp).2
      have hgp_pal : revComp (g p) = g p := (Finset.mem_filter.mp (hg_S p hp).1).2
      rw [(hg_S p hp).2.1]
      have hrc := ovPath_count_revComp hk1 hp_pal hgp_pal e
      rw [he_pal] at hrc
      exact hrc.symm
    rcases hsum_ev with ⟨t, ht⟩
    exact ⟨1 + t, by omega⟩
  -- Balance of M: outDeg M v = inDeg M v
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
          · exact (congrFun ht₁ ⟨i.val, hi⟩).trans (congrFun ht₂ ⟨i.val, hi⟩).symm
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
  have hM_bal : ∀ v : Word (k - 1), outDeg M v = inDeg M v := by
    intro v
    have hout_split : outDeg M v = outDeg (fun _ : Word k => 1) v +
        (∑ p ∈ S, if tail p = v then 1 else 0) +
        ∑ p ∈ S, outDeg (fun e => (ovPath hk1 p (g p)).count e) v := by
      unfold outDeg
      dsimp only [M]
      have h1 : ∀ e : Word k, (if tail e = v then 1 + (if revComp e = e then 1 else 0) +
            ∑ p ∈ S, (ovPath hk1 p (g p)).count e else 0) =
          (if tail e = v then 1 else 0) +
          (if tail e = v then (if revComp e = e then 1 else 0) else 0) +
          ∑ p ∈ S, (if tail e = v then (ovPath hk1 p (g p)).count e else 0) := by
        intro e
        by_cases ht : tail e = v <;> simp [ht]
      rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        dsimp only [S]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
      · rw [Finset.sum_comm]
    have hin_split : inDeg M v = inDeg (fun _ : Word k => 1) v +
        (∑ p ∈ S, if head p = v then 1 else 0) +
        ∑ p ∈ S, inDeg (fun e => (ovPath hk1 p (g p)).count e) v := by
      unfold inDeg
      dsimp only [M]
      have h1 : ∀ e : Word k, (if head e = v then 1 + (if revComp e = e then 1 else 0) +
            ∑ p ∈ S, (ovPath hk1 p (g p)).count e else 0) =
          (if head e = v then 1 else 0) +
          (if head e = v then (if revComp e = e then 1 else 0) else 0) +
          ∑ p ∈ S, (if head e = v then (ovPath hk1 p (g p)).count e else 0) := by
        intro e
        by_cases hh : head e = v <;> simp [hh]
      rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        dsimp only [S]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
      · rw [Finset.sum_comm]
    have hpaths_bal : (∑ p ∈ S, outDeg (fun e => (ovPath hk1 p (g p)).count e) v) +
        (∑ p ∈ S, if tail (g p) = v then 1 else 0) =
        (∑ p ∈ S, inDeg (fun e => (ovPath hk1 p (g p)).count e) v) +
        (∑ p ∈ S, if head p = v then 1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => ovPath_deg_bal hk p (g p) v
    have htail_bij : (∑ p ∈ S, if tail (g p) = v then 1 else 0) =
        ∑ p ∈ S, if tail p = v then 1 else 0 := by
      refine Finset.sum_bij (fun p _ => g p) (fun p hp => (hg_S p hp).1) ?_ ?_ (fun _ _ => rfl)
      · intro p₁ hp₁ p₂ hp₂ hEq
        rw [← (hg_S p₁ hp₁).2.1, hEq, (hg_S p₂ hp₂).2.1]
      · intro q hq
        exact ⟨g q, (hg_S q hq).1, (hg_S q hq).2.1⟩
    rw [hout_split, hin_split, hfull_bal v]
    rw [htail_bij] at hpaths_bal
    omega
  -- Exact total edge count of M
  have hM_total : totalEdges M + ∑ p ∈ S, ovDef k p (g p) = 4 ^ k + k * 4 ^ (k / 2) := by
    unfold totalEdges
    dsimp only [M]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    have h4k : ∑ _e : Word k, (1 : ℕ) = 4 ^ k := by simp [Word, Letter]
    have hpal : ∑ e : Word k, (if revComp e = e then (1 : ℕ) else 0) = 4 ^ (k / 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact hS_card
    have hpath_sum : ∀ p ∈ S, ∑ e : Word k, (ovPath hk1 p (g p)).count e = (k - 1) - ovDef k p (g p) := by
      intro p _
      have hsum_cnt : ∑ e : Word k, (ovPath hk1 p (g p)).count e = (ovPath hk1 p (g p)).length := by
        have h := List.sum_toFinset_count_eq_length (ovPath hk1 p (g p))
        rw [← h]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
        rw [List.mem_toFinset] at hnot
        exact List.count_eq_zero.mpr hnot
      rw [hsum_cnt, ovPath_length]
    rw [h4k, hpal, Finset.sum_congr rfl hpath_sum, add_assoc, ← Finset.sum_add_distrib]
    have hconst : ∀ p ∈ S, ((k - 1) - ovDef k p (g p)) + ovDef k p (g p) = k - 1 := fun p _ => by
      have := ovDef_le hk1 p (g p); omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hS_card]
    have hmul : 4 ^ (k / 2) + 4 ^ (k / 2) * (k - 1) = k * 4 ^ (k / 2) := by
      have : (1 + (k - 1)) * 4 ^ (k / 2) = k * 4 ^ (k / 2) := by congr 1; omega
      linarith
    omega
  -- Extract initial cycle and assemble full Euler walk W
  let e_init : Word k := fun _ => 0
  obtain ⟨C₀, M_rem0, hC₀, _, hM0_sym, hM0_ev, hM0_bal, hC₀_cnt, _⟩ :=
    extract_cycle hk he hM_sym hM_ev hM_bal (hM_ge1 e_init)
  obtain ⟨W, hW_CW, hW_cnt⟩ :=
    build_euler_walk hk he M hM_ge1 (totalEdges M_rem0) C₀ M_rem0 le_rfl hC₀ hM0_sym hM0_ev hM0_bal hC₀_cnt
  -- Verify W.length = len g
  have hW_len_twice : 2 * W.length = totalEdges M := by
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Word k))) rfl fun x _ => hW_cnt x
    rw [Finset.sum_add_distrib] at hsum
    have h1 : ∑ x : Word k, W.count x = W.length := by
      rw [← List.sum_toFinset_count_eq_length W]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot => ?_
      rw [List.mem_toFinset] at hnot
      exact List.count_eq_zero.mpr hnot
    have h2 : ∑ x : Word k, W.count (revComp x) = W.length := by
      rw [← h1]
      exact Fintype.sum_equiv (Equiv.ofBijective revComp ⟨revComp_injective,
        Function.RightInverse.surjective revComp_involutive⟩) _ _ (fun _ => rfl)
    change _ + _ = totalEdges M at hsum
    rw [h1, h2] at hsum
    omega
  have hov_eq : ∀ p q : Word k, ovDef k p q =
      (Finset.range k).sup (fun t => if h : t < k then
        if (∀ i : Fin t, p ⟨k - t + i.val, by omega⟩ = q ⟨i.val, by omega⟩) then t else 0
        else 0) := by
    intro p q; unfold ovDef; congr 1
  have hsum_ov_eq :
      ∑ p ∈ (Finset.univ : Finset (Word k)).filter (fun w => revComp w = w),
        ((Finset.range k).sup fun t => if h : t < k then
          if (∀ i : Fin t, p ⟨k - t + i.val, by omega⟩ = g p ⟨i.val, by omega⟩) then t else 0
          else 0) =
      ∑ p ∈ S, ovDef k p (g p) := by
    rw [hS_eq]
    refine Finset.sum_congr rfl fun p _ => (hov_eq p (g p)).symm
  have hW_len_eq : W.length =
      (4 ^ k + k * 4 ^ (k / 2) -
        ∑ p ∈ (Finset.univ : Finset (Word k)).filter (fun w => revComp w = w),
          ((Finset.range k).sup fun t => if h : t < k then
            if (∀ i : Fin t, p ⟨k - t + i.val, by omega⟩ = g p ⟨i.val, by omega⟩) then t else 0
            else 0)) / 2 := by
    rw [hsum_ov_eq]
    omega
  -- Read the circular DNA word from W and verify RCComplete
  let w0 : Word W.length := fun i => (W[i.val]'i.isLt) ⟨0, by omega⟩
  have hw0_rc : RCComplete k w0 := by
    intro x
    have hge1 := hM_ge1 x
    have hc := hW_cnt x
    by_cases hx : 0 < W.count x
    · left
      have hmem : x ∈ W := List.count_pos_iff.mp hx
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨idx, hidx_lt⟩, fun j => ?_⟩
      exact (circular_word_matches hk1 hW_CW ⟨idx, hidx_lt⟩ j).trans (congrFun hidx_eq j)
    · right
      have hrx : 0 < W.count (revComp x) := by omega
      have hmem : revComp x ∈ W := List.count_pos_iff.mp hrx
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨idx, hidx_lt⟩, fun j => ?_⟩
      exact (circular_word_matches hk1 hW_CW ⟨idx, hidx_lt⟩ j).trans (congrFun hidx_eq j)
  rw [← hW_len_eq]
  exact ⟨w0, hw0_rc⟩

end OMA_shortest_dna_even_H2

theorem OMA.solution : OMA.R_shortest_double_stranded_dna_all_kmers_even_R1.H2 :=
  OMA_shortest_dna_even_H2.main_H2
