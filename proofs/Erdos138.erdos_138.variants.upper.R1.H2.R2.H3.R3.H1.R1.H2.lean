import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3_H1_R1

-- Step Erdos138.erdos_138.variants.upper.R1.H2.R2.H3.R3.H1.R1.H2: hypothesis H2 of reduction Erdos138.erdos_138.variants.upper.R1.H2.R2.H3.R3.H1.R1
-- Credit: @orangekj
-- H2 := ∀ (P : ℕ) [NeZero P], P.Prime → ∀ (u v : ZMod P) (L : ℕ), let S := (range L).image (fun i => (u + (i : ZMod P)*v).val) ∃ (k : ℕ) (a d l : Fin k → ℕ), let A := fun j => (range (l j)).image (fun r => a j + r*d j) (∀ j, 0 < d j) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint A ∧ univ.biUnion A = S ∧ (k : ℝ)^2 ≤ 16 * S.card
-- Proof: Dirichlet gives q ≤ √L with q·v mod P small (or its negative small, handled by reversing
-- the progression); splitting indices by residue mod q and by wrap count gives at most 3√L+2 pieces.

section
open Finset

lemma e138_pack {α : Type*} (S : Finset ℕ) (T : Finset α) (piece : α → Finset ℕ) (a : α → ℕ)
    (d : ℕ) (l : α → ℕ) (hd : 0 < d)
    (hpiece : ∀ p ∈ T, piece p = (range (l p)).image (fun s => a p + s * d))
    (hdis : (T : Set α).PairwiseDisjoint piece) (hcov : T.biUnion piece = S)
    (hcard : T.card ^ 2 ≤ 16 * S.card) :
    ∃ (k : ℕ) (a d l : Fin k → ℕ),
      let A := fun j => (range (l j)).image (fun r => a j + r*d j)
      (∀ j, 0 < d j) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint A ∧
      univ.biUnion A = S ∧ (k : ℝ)^2 ≤ 16 * S.card := by
  let e := T.equivFin.symm
  have hA : ∀ j, (range (l (e j))).image (fun r => a (e j) + r * d) = piece (e j) :=
    fun j => (hpiece _ (e j).2).symm
  refine ⟨T.card, fun j => a (e j), fun _ => d, fun j => l (e j), fun _ => hd, ?_, ?_,
    by exact_mod_cast hcard⟩ <;> simp only [hA]
  · exact fun i _ j _ hij => hdis (e i).2 (e j).2 fun h => hij (e.injective (Subtype.ext h))
  · rw [← hcov]
    ext x
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨_, (e j).2, hj⟩, fun ⟨p, hp, hx⟩ => ⟨e.symm ⟨p, hp⟩, by simpa⟩⟩

lemma e138_core (P q t m L : ℕ) (g : ℕ → ℕ) (hP : 0 < P) (hq : 0 < q) (ht : 0 < t)
    (hg : ∀ i, g i < P) (hrec : ∀ r j, g (r + q * j) = (g r + j * t) % P)
    (hinj : Set.InjOn g (range L)) (htm : t * m < P) (hqm : q ≤ m) (hm : 2 ≤ m)
    (hmL : m * m ≤ L) (hLm : L < (m + 1) * (m + 1)) :
    ∃ (k : ℕ) (a d l : Fin k → ℕ),
      let A := fun j => (range (l j)).image (fun r => a j + r*d j)
      (∀ j, 0 < d j) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint A ∧
      univ.biUnion A = (range L).image g ∧ (k : ℝ)^2 ≤ 16 * ((range L).image g).card := by
  let lam : ℕ → ℕ × ℕ := fun i => (i % q, (g (i % q) + i / q * t) / P)
  let j0 : ℕ × ℕ → ℕ := fun p => (p.2 * P - g p.1) ⌈/⌉ t
  let j1 : ℕ × ℕ → ℕ := fun p => min ((L - p.1) ⌈/⌉ q) ((p.2 * P + P - g p.1) ⌈/⌉ t)
  have key : ∀ r w j, (r + q * j < L ∧ (g r + j * t) / P = w) ↔ j0 (r, w) ≤ j ∧ j < j1 (r, w) := by
    intro r w j
    simp only [j0, j1, min_le_iff, ← not_le, ceilDiv_le_iff_le_mul ht,
      ceilDiv_le_iff_le_mul hq, Nat.div_eq_iff hP, mul_comm t]
    omega
  refine e138_pack _ ((range L).image lam) (fun p => ((range L).filter (lam · = p)).image g)
    (fun p => g p.1 + j0 p * t - p.2 * P) t (fun p => j1 p - j0 p) ht ?_ ?_ ?_ ?_
  · rintro ⟨r, w⟩ hp
    have hrq : r < q := by
      obtain ⟨i, -, h⟩ := mem_image.1 hp
      exact (Prod.mk.inj h).1 ▸ Nat.mod_lt i hq
    have hA : w * P - g r ≤ t * j0 (r, w) := (ceilDiv_le_iff_le_mul ht).1 le_rfl
    rw [mul_comm t] at hA
    ext x
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hiL, hli⟩, rfl⟩
      obtain ⟨rfl, hw⟩ := Prod.mk.inj hli
      have hk := (key _ w (i / q)).1 ⟨by rwa [Nat.mod_add_div], hw⟩
      refine ⟨i / q - j0 (i % q, w), by omega, ?_⟩
      have := hrec (i % q) (i / q)
      rw [Nat.mod_add_div] at this
      have := Nat.div_add_mod' (g (i % q) + i / q * t) P
      rw [hw] at this
      have := Nat.mul_le_mul_right t hk.1
      rw [Nat.sub_mul]
      omega
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hiL, hw⟩ := (key r w (j0 (r, w) + s)).2 ⟨by omega, by omega⟩
      refine ⟨_, ⟨hiL, ?_⟩, ?_⟩
      · simp [lam, Nat.mod_eq_of_lt hrq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hrq, hw]
      · have := Nat.div_add_mod' (g r + (j0 (r, w) + s) * t) P
        rw [hw, add_mul] at this
        rw [hrec, add_mul]
        omega
  · intro p _ p' _ hne
    simp only [Function.onFun, disjoint_left, mem_image, mem_filter, mem_range]
    rintro _ ⟨i, ⟨hi, rfl⟩, rfl⟩ ⟨i', ⟨hi', rfl⟩, he⟩
    exact hne (congrArg lam (hinj (mem_range.2 hi) (mem_range.2 hi') he.symm))
  · ext x
    simp only [mem_biUnion, mem_image, mem_filter, mem_range]
    exact ⟨fun ⟨_, _, i, ⟨hi, _⟩, h⟩ => ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ => ⟨_, ⟨i, hi, rfl⟩, i, ⟨hi, rfl⟩, h⟩⟩
  · rw [card_image_of_injOn hinj, card_range]
    have hsub : (range L).image lam ⊆ range q ×ˢ range ((P + L / q * t) / P + 1) := by
      simp only [subset_iff, mem_image, mem_product, mem_range]
      rintro _ ⟨i, hi, rfl⟩
      have := hg (i % q)
      have := Nat.mul_le_mul_right t (Nat.div_le_div_right (c := q) hi.le)
      exact ⟨Nat.mod_lt _ hq, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
    have h1 := card_le_card hsub
    rw [card_product, card_range, card_range] at h1
    have : m * (q * ((P + L / q * t) / P)) ≤ m * q + L := Nat.le_of_mul_le_mul_left (c := P)
      (by linarith [Nat.mul_le_mul_left (m * q) (Nat.div_mul_le_self (P + L / q * t) P),
        Nat.mul_le_mul_left (m * t) (Nat.mul_div_le L q), Nat.mul_le_mul_left L htm.le]) hP
    have hk : ((range L).image lam).card ≤ 3 * m + 2 := Nat.le_of_mul_le_mul_left (c := m)
      (by linarith [Nat.mul_le_mul_left m h1, Nat.mul_le_mul_left m hqm]) (by omega)
    linarith [Nat.mul_le_mul hk hk, Nat.mul_le_mul_left m hm]

lemma e138_dir {P m : ℕ} [NeZero P] (a b : ZMod P) (h : a.val * m / P = b.val * m / P)
    (hab : b.val ≤ a.val) : (a - b).val * m < P := by
  have := h ▸ Nat.lt_div_mul_add (a := a.val * m) (NeZero.pos P)
  have := Nat.div_mul_le_self (b.val * m) P
  have := NeZero.pos P
  rw [ZMod.val_sub hab, Nat.sub_mul]
  omega

lemma e138_dirichlet (P m : ℕ) [NeZero P] (hm : 0 < m) (v : ZMod P) :
    ∃ q, 0 < q ∧ q ≤ m ∧ (((q : ZMod P) * v).val * m < P ∨ ((q : ZMod P) * -v).val * m < P) := by
  obtain ⟨i, hi, j, hj, hne, hij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range (m + 1))
    (t := range m) (by simp) (f := fun i : ℕ => ((i : ZMod P) * v).val * m / P) fun i _ => by
      simpa using Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt ((i : ZMod P) * v)) hm)
  simp only [mem_range] at hi hj
  wlog h : i < j generalizing i j
  · exact this j i hne.symm hij.symm hj hi (by omega)
  refine ⟨j - i, by omega, by omega, ?_⟩
  rw [mul_neg, show ((j - i : ℕ) : ZMod P) * v = j * v - i * v by rw [Nat.cast_sub h.le, sub_mul],
    neg_sub]
  rcases le_total ((i : ZMod P) * v).val ((j : ZMod P) * v).val with h' | h'
  exacts [Or.inl (e138_dir _ _ hij.symm h'), Or.inr (e138_dir _ _ hij h')]

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3_H1_R1.H2 := by
  intro P _ hp u v L S
  have := Fact.mk hp
  by_cases h16 : S.card ≤ 16
  · exact e138_pack S S (fun x => {x}) id 1 1 one_pos (fun _ _ => by simp)
      (fun _ _ _ _ h => disjoint_singleton.2 h) biUnion_singleton_eq_self (by nlinarith)
  have hv : v ≠ 0 := by
    rintro rfl
    have : S.card ≤ 1 := card_le_one.2 (by simp [S])
    omega
  set n := min L P with hn
  have hS : S = (range n).image (fun i : ℕ => (u + (i : ZMod P) * v).val) := by
    have : S = (range L).image (fun i : ℕ => (u + (i : ZMod P) * v).val) := by ext; simp [S]
    rw [this]
    ext x
    simp only [hn, mem_image, mem_range, lt_min_iff]
    constructor <;> rintro ⟨i, hi, rfl⟩
    · exact ⟨i % P, ⟨(Nat.mod_le _ _).trans_lt hi, Nat.mod_lt _ hp.pos⟩, by simp⟩
    · exact ⟨i, hi.1, rfl⟩
  have : S.card ≤ n := hS ▸ card_image_le.trans (card_range n).le
  obtain ⟨q, hq0, hqm, h⟩ := e138_dirichlet P (Nat.sqrt n) (Nat.sqrt_pos.2 (by omega)) v
  have hqP : q < P := by have := Nat.sqrt_lt_self (show 1 < n by omega); omega
  obtain ⟨u, v, hS, hv, h⟩ : ∃ u v : ZMod P, S = (range n).image (fun i : ℕ => (u + i * v).val) ∧
      v ≠ 0 ∧ ((q : ZMod P) * v).val * Nat.sqrt n < P := by
    rcases h with h | h
    · exact ⟨u, v, hS, hv, h⟩
    refine ⟨u + ((n - 1 : ℕ) : ZMod P) * v, -v, hS.trans ?_, neg_ne_zero.2 hv, h⟩
    ext x
    simp only [mem_image, mem_range]
    constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨n - 1 - i, by omega, ?_⟩ <;> congr 1 <;>
      rw [Nat.cast_sub (by omega : i ≤ n - 1)] <;> ring
  rw [hS]
  exact e138_core P q _ _ n _ hp.pos hq0
    (ZMod.val_pos.2 (mul_ne_zero ((ZMod.natCast_eq_zero_iff q P).not.2
      (Nat.not_dvd_of_pos_of_lt hq0 hqP)) hv)) (fun _ => ZMod.val_lt _)
    (fun r j => by
      rw [← ZMod.val_natCast]
      congr 1
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      ring)
    (fun i hi i' hi' h => by
      rw [← ZMod.val_cast_of_lt (by simp at hi; omega : i < P),
        ← ZMod.val_cast_of_lt (by simp at hi'; omega : i' < P),
        mul_right_cancel₀ hv (add_left_cancel (ZMod.val_injective P h))])
    h hqm (Nat.le_sqrt.2 (by omega)) (Nat.sqrt_le _) (Nat.lt_succ_sqrt _)

end
