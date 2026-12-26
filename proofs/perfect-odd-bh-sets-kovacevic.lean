import OMAStatements.S_perfect_odd_bh_sets_kovacevic
-- Credit: @mjkang-estrella
-- Source: M. Kovačević, arXiv:1409.5276v5, Conjecture 3.9 (odd lattice case).
-- Perfect sets as in Kovačević and Tan, SIAM J. Discrete Math. 31 (2017).
-- Proposal by @jswiergo and Lean statement by @cenyejinxi.
-- Kovačević's conjecture for odd strength. The block construction is inspired by
-- Austin Latour, arXiv:2612.20231, Lemmas 2.1, 3.1 and 3.2.
-- The argument below uses local incidences for the small alphabet range
-- and a weighted count of ranks of multiset intervals for the large range.

namespace OddDesign
open Finset
open OMA.S_perfect_odd_bh_sets_kovacevic
noncomputable section

variable {G : Type} [DecidableEq G] {A Y : Finset G} {x y : G} {i j n m r : ℕ}
  {B C N P Q R : Multiset G}

def OnA (A : Finset G) (P : Multiset G) : Prop := ∀ a ∈ P, a ∈ A

lemma OnA.mono (h : OnA A Q) (hp : P ≤ Q) : OnA A P := by
  exact fun a ha => h a (Multiset.mem_of_le hp ha)

lemma OnA.add (h : OnA A P) (g : OnA A Q) : OnA A (P + Q) := by
  exact fun a ha => (Multiset.mem_add.mp ha).elim (h a) (g a)

lemma on_one (hx : x ∈ A) : OnA A {x} := by
  simpa [OnA]

lemma on_rep (hx : x ∈ A) (i : ℕ) : OnA A (Multiset.replicate i x) := by
  exact fun a ha => (Multiset.mem_replicate.mp ha).2.symm ▸ hx

lemma rep_le : Multiset.replicate i x ≤ P ↔ i ≤ P.count x := by
  rw [Multiset.le_iff_count]
  refine ⟨fun h => by simpa using h x, fun h a => ?_⟩
  rw [Multiset.count_replicate]
  split <;> subst_vars <;> omega

lemma disj_le (h : Disjoint P Q) (hle : P ≤ Q + R) : P ≤ R := by
  rw [Multiset.le_iff_count] at hle ⊢
  intro a
  by_cases ha : a ∈ P
  · have hz := Multiset.count_eq_zero.mpr (Multiset.disjoint_left.mp h ha)
    simpa [hz] using hle a
  · simp [Multiset.count_eq_zero.mpr ha]

lemma ms_sub_sub (h : P ≤ Q) : Q - (Q - P) = P := by
  apply add_right_cancel (b := Q - P)
  rw [Multiset.sub_add_cancel (Multiset.sub_le_self _ _), add_comm P, Multiset.sub_add_cancel h]

lemma add_le_iff (h : P ≤ Q) : P + R ≤ Q ↔ R ≤ Q - P := by
  constructor
  · intro hl
    apply Multiset.le_of_add_le_add_left (s := P)
    rwa [add_comm P (Q - P), Multiset.sub_add_cancel h]
  · intro hl
    exact (add_le_add_right hl P).trans_eq (by rw [add_comm, Multiset.sub_add_cancel h])

def words (A : Finset G) (n : ℕ) : Finset (Multiset G) :=
  univ.image (fun s : Sym A n => (s : Multiset A).map Subtype.val)

lemma mem_words : P ∈ words A n ↔ P.card = n ∧ OnA A P := by
  unfold words
  rw [mem_image]
  constructor
  · rintro ⟨s, -, rfl⟩
    refine ⟨by rw [Multiset.card_map]; exact s.property, ?_⟩
    intro a ha
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp ha
    exact b.property
  · rintro ⟨hp, ha⟩
    refine ⟨Sym.mk (P.attach.map fun a => (⟨a.1, ha _ a.2⟩ : A))
      (by simpa using hp), mem_univ _, ?_⟩
    rw [Sym.coe_mk, Multiset.map_map]
    exact Multiset.attach_map_val _

lemma card_words (A : Finset G) (n : ℕ) :
    (words A n).card = (A.card + n - 1).choose n := by
  unfold words
  rw [card_image_of_injective _ (fun _ _ h => Sym.coe_injective
    (Multiset.map_injective Subtype.val_injective h)), card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]

def lev (P : Multiset G) (n : ℕ) : Finset (Multiset G) :=
  (P.powersetCard n).toFinset

lemma mem_lev : Q ∈ lev P n ↔ Q ≤ P ∧ Q.card = n := by
  simp [lev, Multiset.mem_powersetCard]

lemma card_lev_compl (h : P.card = i + j) : (lev P i).card = (lev P j).card := by
  apply card_bij' (fun Q _ => P - Q) (fun R _ => P - R)
  · intro Q hq
    obtain ⟨hl, he⟩ := mem_lev.mp hq
    exact mem_lev.mpr ⟨Multiset.sub_le_self .., by rw [Multiset.card_sub hl, h, he]; omega⟩
  · intro Q hq
    obtain ⟨hl, he⟩ := mem_lev.mp hq
    exact mem_lev.mpr ⟨Multiset.sub_le_self .., by rw [Multiset.card_sub hl, h, he]; omega⟩
  · exact fun _ hq => ms_sub_sub (mem_lev.mp hq).1
  · exact fun _ hq => ms_sub_sub (mem_lev.mp hq).1

lemma words_mark (hp : OnA A P) (hi : P.card + j = i) :
    ((words A i).filter (P ≤ ·)).card = (words A j).card := by
  apply card_bij' (fun Q _ => Q - P) (fun R _ => P + R)
  · intro Q hq
    obtain ⟨h, hl⟩ := mem_filter.mp hq
    obtain ⟨he, ha⟩ := mem_words.mp h
    exact mem_words.mpr ⟨by rw [Multiset.card_sub hl]; omega, ha.mono (Multiset.sub_le_self ..)⟩
  · intro R hr
    obtain ⟨he, ha⟩ := mem_words.mp hr
    exact mem_filter.mpr ⟨mem_words.mpr ⟨by rw [Multiset.card_add, he, hi], hp.add ha⟩,
      Multiset.le_add_right ..⟩
  · intro Q hq
    rw [add_comm, Multiset.sub_add_cancel (mem_filter.mp hq).2]
  · intro R hr
    simp

lemma lev_mark (hp : P ≤ C) (hi : P.card + j = i) :
    ((lev C i).filter (P ≤ ·)).card = (lev (C - P) j).card := by
  apply card_bij' (fun Q _ => Q - P) (fun R _ => P + R)
  · intro Q hq
    obtain ⟨h, hl⟩ := mem_filter.mp hq
    obtain ⟨hle, he⟩ := mem_lev.mp h
    exact mem_lev.mpr ⟨tsub_le_tsub_right hle P, by rw [Multiset.card_sub hl]; omega⟩
  · intro R hr
    obtain ⟨hl, he⟩ := mem_lev.mp hr
    exact mem_filter.mpr ⟨mem_lev.mpr ⟨(add_le_iff hp).mpr hl, by rw [Multiset.card_add, he, hi]⟩,
      Multiset.le_add_right ..⟩
  · intro Q hq
    rw [add_comm, Multiset.sub_add_cancel (mem_filter.mp hq).2]
  · intro R hr
    simp

lemma sum_by_cover {α β M : Type} [DecidableEq β] [AddCommMonoid M]
    (L : Finset α) (U : Finset β) (S : α → Finset β)
    (hs : ∀ l ∈ L, S l ⊆ U)
    (hu : ∀ x ∈ U, ∃! l, l ∈ L ∧ x ∈ S l) (f : β → M) :
    ∑ l ∈ L, ∑ x ∈ S l, f x = ∑ x ∈ U, f x := by
  classical
  calc
    _ = ∑ l ∈ L, ∑ x ∈ U, if x ∈ S l then f x else 0 := by
      refine sum_congr rfl fun l hl => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs l hl)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨l, ⟨hl, hxl⟩, huniq⟩ := hu x hx
      rw [sum_eq_single_of_mem l hl, if_pos hxl]
      exact fun a ha hne => if_neg fun hxa => hne (huniq a ⟨ha, hxa⟩)


variable [AddCommGroup G]

abbrev Edge (G : Type) := Multiset G × Multiset G

structure IsBlock (A : Finset G) (r : ℕ) (b : Edge G) : Prop where
  lenB : b.1.card = 2 * r
  lenN : b.2.card = 2 * r
  onB : OnA A b.1
  onN : OnA A b.2
  sep : Disjoint b.1 b.2
  eq : b.1.sum = b.2.sum

def blocks (A : Finset G) (r : ℕ) : Finset (Edge G) := by
  classical
  exact ((words A (2 * r)) ×ˢ (words A (2 * r))).filter (IsBlock A r)

lemma mem_blocks {b : Edge G} : b ∈ blocks A r ↔ IsBlock A r b := by
  classical
  unfold blocks
  rw [mem_filter]
  refine and_iff_right_of_imp fun hb => ?_
  exact mem_product.mpr ⟨mem_words.mpr ⟨hb.lenB, hb.onB⟩, mem_words.mpr ⟨hb.lenN, hb.onN⟩⟩

lemma sum_diff_ms (h : P ≤ Q) : (Q - P).sum = Q.sum - P.sum := by
  apply eq_sub_of_add_eq
  rw [← Multiset.sum_add, Multiset.sub_add_cancel h]

lemma block_unique (h : IsPerfectOddBhSet r A) {b c : Edge G}
    (hb : IsBlock A r b) (hc : IsBlock A r c)
    (hlen : P.card + Q.card = 2 * r + 1)
    (hp : P ≤ b.1) (hq : Q ≤ b.2) (hp' : P ≤ c.1) (hq' : Q ≤ c.2) : b = c := by
  have he : (b.1 - P) + (c.2 - Q) = (c.1 - P) + (b.2 - Q) := by
    apply h.1
    · rw [Multiset.card_add, Multiset.card_sub hp, Multiset.card_sub hq', hb.lenB, hc.lenN]
      have := Multiset.card_le_card hp
      have := Multiset.card_le_card hq'
      have := hb.lenB
      have := hc.lenN
      omega
    · rw [Multiset.card_add, Multiset.card_sub hp', Multiset.card_sub hq, hc.lenB, hb.lenN]
      have := Multiset.card_le_card hp'
      have := Multiset.card_le_card hq
      have := hc.lenB
      have := hb.lenN
      omega
    · exact (hb.onB.mono (Multiset.sub_le_self ..)).add (hc.onN.mono (Multiset.sub_le_self ..))
    · exact (hc.onB.mono (Multiset.sub_le_self ..)).add (hb.onN.mono (Multiset.sub_le_self ..))
    · rw [Multiset.sum_add, Multiset.sum_add, sum_diff_ms hp, sum_diff_ms hq',
        sum_diff_ms hp', sum_diff_ms hq, hb.eq, hc.eq]
      abel
  have hd : Disjoint (b.1 - P) (b.2 - Q) :=
    hb.sep.mono (Multiset.sub_le_self ..) (Multiset.sub_le_self ..)
  have h1 : b.1 - P ≤ c.1 - P := by
    apply disj_le hd
    rw [add_comm, ← he]
    exact Multiset.le_add_right ..
  have he1 := Multiset.eq_of_le_of_card_le h1 (by
    rw [Multiset.card_sub hp, Multiset.card_sub hp', hb.lenB, hc.lenB])
  rw [he1] at he
  have he2 := add_left_cancel he
  exact Prod.ext (by rw [← Multiset.sub_add_cancel hp, he1, Multiset.sub_add_cancel hp'])
    (by rw [← Multiset.sub_add_cancel hq, ← he2, Multiset.sub_add_cancel hq'])

lemma perfect_diff (h : IsPerfectOddBhSet r A) (g : G) :
    ∃ D ∈ words A r, ∃ C ∈ words A (r-1), g = D.sum - C.sum := by
  have hg : g ∈ sumDiff r A := h.2.symm ▸ Set.mem_univ _
  obtain ⟨u, v, hu, hv, he⟩ := hg
  refine ⟨(univ : Finset (Fin r)).val.map u, mem_words.mpr ⟨by simp, ?_⟩,
    (univ : Finset (Fin (r-1))).val.map v, mem_words.mpr ⟨by simp, ?_⟩, he⟩
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
    exact hu _
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
    exact hv _

lemma block_exists_aux (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A (r+1)) (hq : Q ∈ words A r) (hd : Disjoint P Q) :
    ∃ b : Edge G, IsBlock A r b ∧ P ≤ b.1 ∧ Q ≤ b.2 := by
  obtain ⟨D, hD, C, hC, he⟩ := perfect_diff h (P.sum - Q.sum)
  obtain ⟨hP, haP⟩ := mem_words.mp hp
  obtain ⟨hQ, haQ⟩ := mem_words.mp hq
  obtain ⟨hD, haD⟩ := mem_words.mp hD
  obtain ⟨hC, haC⟩ := mem_words.mp hC
  have hB : (P + C).card = 2*r := by rw [Multiset.card_add]; omega
  have hN : (Q + D).card = 2*r := by rw [Multiset.card_add]; omega
  have heq : (P + C).sum = (Q + D).sum := by
    rw [Multiset.sum_add, Multiset.sum_add]
    rw [add_comm Q.sum]
    exact sub_eq_sub_iff_add_eq_add.mp he
  refine ⟨(P+C,Q+D), ⟨hB,hN,haP.add haC,haQ.add haD,?_,heq⟩,
    Multiset.le_add_right .., Multiset.le_add_right ..⟩
  apply Multiset.disjoint_left.mpr
  intro a ha hb
  have h1 : ({a} : Multiset G) ≤ P + C := Multiset.singleton_le.mpr ha
  have h2 : ({a} : Multiset G) ≤ Q + D := Multiset.singleton_le.mpr hb
  have hf : P + C - {a} = Q + D - {a} := by
    apply h.1
    · rw [Multiset.card_sub h1, hB, Multiset.card_singleton]
    · rw [Multiset.card_sub h2, hN, Multiset.card_singleton]
    · exact (haP.add haC).mono (Multiset.sub_le_self ..)
    · exact (haQ.add haD).mono (Multiset.sub_le_self ..)
    · rw [sum_diff_ms h1, sum_diff_ms h2, heq]
  have hf' : P + C = Q + D := by
    rw [← Multiset.sub_add_cancel h1, hf, Multiset.sub_add_cancel h2]
  have hh := Multiset.card_le_card (disj_le hd
    ((Multiset.le_add_right P C).trans_eq hf'))
  omega

lemma block_cover (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (ha : OnA A P) (hb : OnA A Q) (hd : Disjoint P Q)
    (hs : (P.card = r+1 ∧ Q.card = r) ∨ (P.card = r ∧ Q.card = r+1)) :
    ∃! b : Edge G, b ∈ blocks A r ∧ P ≤ b.1 ∧ Q ≤ b.2 := by
  suffices ∃ b : Edge G, IsBlock A r b ∧ P ≤ b.1 ∧ Q ≤ b.2 by
    obtain ⟨b, h1, h2, h3⟩ := this
    refine ⟨b, ⟨mem_blocks.mpr h1, h2, h3⟩, ?_⟩
    rintro c ⟨hc, hc1, hc2⟩
    exact block_unique h (mem_blocks.mp hc) h1 (by omega) hc1 hc2 h2 h3
  rcases hs with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact block_exists_aux hr h (mem_words.mpr ⟨hp,ha⟩) (mem_words.mpr ⟨hq,hb⟩) hd
  · obtain ⟨b, h1, h2, h3⟩ := block_exists_aux hr h (mem_words.mpr ⟨hq,hb⟩)
      (mem_words.mpr ⟨hp,ha⟩) hd.symm
    exact ⟨(b.2,b.1), ⟨h1.lenN,h1.lenB,h1.onN,h1.onB,h1.sep.symm,h1.eq.symm⟩, h3, h2⟩

def through (A : Finset G) (r : ℕ) (P Q : Multiset G) :=
  (blocks A r).filter fun b => P ≤ b.1 ∧ Q ≤ b.2

lemma mem_through {b : Edge G} :
    b ∈ through A r P Q ↔ IsBlock A r b ∧ P ≤ b.1 ∧ Q ≤ b.2 := by
  simp only [through, mem_filter, mem_blocks]

def rest (A : Finset G) (P : Multiset G) := A \ P.toFinset

lemma mem_rest : x ∈ rest A P ↔ x ∈ A ∧ x ∉ P := by
  simp [rest]

lemma on_rest : OnA (rest A P) Q ↔ OnA A Q ∧ Disjoint P Q := by
  constructor
  · intro h
    exact ⟨fun a ha => (mem_rest.mp (h a ha)).1, Multiset.disjoint_left.mpr
      fun {a} ha hq => (mem_rest.mp (h a hq)).2 ha⟩
  · rintro ⟨h,hd⟩ a ha
    exact mem_rest.mpr ⟨h a ha, Multiset.disjoint_left.mp hd.symm ha⟩

lemma card_rest (ha : OnA A P) : (rest A P).card = A.card - P.toFinset.card := by
  exact card_sdiff_of_subset fun a h => ha a (Multiset.mem_toFinset.mp h)


lemma words_choose_step {v t : ℕ} (hv : 0 < v) (ht : 0 < t) :
    (v+t-1).choose t * t = (v+t-1) * (v+t-2).choose (t-1) := by
  have h := (Nat.add_one_mul_choose_eq (v+t-2) (t-1)).symm
  rwa [show v+t-2+1 = v+t-1 by omega, show t-1+1 = t by omega] at h

lemma lev_one_mark (hr : 1 ≤ r) (he : N.card = 2*r) (x : G) :
    ((lev N r).filter (fun Q => x ∈ Q)).card =
      ((lev N (r+1)).filter (fun Q => x ∈ Q)).card := by
  by_cases hx : x ∈ N
  · have hl : ({x} : Multiset G) ≤ N := Multiset.singleton_le.mpr hx
    have h1 := lev_mark (i := r) (j := r-1) hl (by rw [Multiset.card_singleton]; omega)
    have h2 := lev_mark (i := r+1) (j := r) hl (by rw [Multiset.card_singleton]; omega)
    simp only [Multiset.singleton_le] at h1 h2
    rw [h1, h2]
    apply card_lev_compl
    rw [Multiset.card_sub hl, Multiset.card_singleton, he]
    omega
  · have hh (j : ℕ) : (lev N j).filter (fun Q => x ∈ Q) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun Q hq h => hx (Multiset.mem_of_le (mem_lev.mp hq).1 h)
    rw [hh, hh]

lemma marked_card (hx : x ∈ A) (hr : 1 ≤ r) :
    ((words A r).filter (fun Q => x ∈ Q)).card = (A.card+r-2).choose (r-1) := by
  have h := words_mark (i := r) (j := r-1) (on_one hx) (by rw [Multiset.card_singleton]; omega)
  simp only [Multiset.singleton_le, card_words] at h
  rw [h, show A.card+(r-1)-1 = A.card+r-2 by omega]

lemma through_sub {b : Edge G} (hb : b ∈ through A r P Q) :
    OnA (rest A P) b.2 := by
  obtain ⟨he, hp, -⟩ := mem_through.mp hb
  exact on_rest.mpr ⟨he.onN, he.sep.mono_left hp⟩

lemma second_cover (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hq : Q ∈ words (rest A P) (r+1)) :
    ∃! b, b ∈ through A r P 0 ∧ Q ∈ lev b.2 (r+1) := by
  obtain ⟨hp', hap⟩ := mem_words.mp hp
  obtain ⟨hq', haq⟩ := mem_words.mp hq
  obtain ⟨haq,hd⟩ := on_rest.mp haq
  simpa only [mem_through, mem_lev, hq', and_true, zero_le, mem_blocks, and_assoc] using
    block_cover hr h hap haq hd (.inr ⟨hp', hq'⟩)

lemma degree_sum (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hx : x ∈ rest A P) :
    ∑ Q ∈ (words (rest A P) r).filter (fun Q => x ∈ Q), (through A r P Q).card =
      ((rest A P).card + r - 1).choose r := by
  let Y := rest A P
  let L := through A r P 0
  let U := (words Y r).filter (fun Q => x ∈ Q)
  have ht (Q : Multiset G) : through A r P Q = L.filter (fun b => Q ≤ b.2) := by
    ext b
    simp [L, mem_through, and_assoc]
  calc
    _ = ∑ b ∈ L, ((lev b.2 r).filter (fun Q => x ∈ Q)).card := by
      simp_rw [ht, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b hb => ?_
      have hs := through_sub hb
      rw [← card_filter, ← card_filter]
      congr 1
      ext Q
      simp only [mem_filter, mem_words, mem_lev]
      exact ⟨fun h => ⟨⟨h.2,h.1.1.1⟩,h.1.2⟩,
        fun h => ⟨⟨⟨h.1.2, hs.mono h.1.1⟩, h.2⟩, h.1.1⟩⟩
    _ = ∑ b ∈ L, ((lev b.2 (r+1)).filter (fun Q => x ∈ Q)).card := by
      exact sum_congr rfl fun b hb => lev_one_mark hr (mem_through.mp hb).1.lenN _
    _ = ((words Y (r+1)).filter (fun Q => x ∈ Q)).card := by
      have hs : ∀ b ∈ L, lev b.2 (r+1) ⊆ words Y (r+1) := by
        intro b hb q hq
        exact mem_words.mpr ⟨(mem_lev.mp hq).2, (through_sub hb).mono (mem_lev.mp hq).1⟩
      simpa only [sum_boole, Nat.cast_id] using
        sum_by_cover L _ _ hs (fun _ hq => second_cover hr h hp hq)
          (fun Q => if x ∈ Q then (1 : ℕ) else 0)
    _ = _ := by
      rw [marked_card hx (by omega), Nat.add_sub_cancel, show (rest A P).card + (r+1) - 2 =
        (rest A P).card + r - 1 by omega]

-- A point lies in the line obtained by deleting Z exactly when it extends Z.
def pts (Z : Multiset G) (b : Edge G) : Finset G := (b.2 - Z).toFinset

lemma mem_pts {b : Edge G} (hl : Q ≤ b.2) : x ∈ pts Q b ↔ Q + {x} ≤ b.2 := by
  rw [add_le_iff hl, Multiset.singleton_le, pts, Multiset.mem_toFinset]

lemma pts_sub {b : Edge G} (hb : b ∈ through A r P Q) : pts Q b ⊆ rest A P := by
  intro a ha
  exact through_sub hb _ (Multiset.mem_of_le (Multiset.sub_le_self b.2 Q)
    (Multiset.mem_toFinset.mp ha))

lemma degree_cover (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hq : Q ∈ words (rest A P) r) (hx : x ∈ rest A P) :
    ∃ b ∈ through A r P Q, x ∈ pts Q b := by
  have hqx : Q + {x} ∈ words (rest A P) (r+1) := by
    exact mem_words.mpr ⟨by rw [Multiset.card_add, (mem_words.mp hq).1,
      Multiset.card_singleton], (mem_words.mp hq).2.add (on_one hx)⟩
  obtain ⟨b, ⟨hb, h1⟩, -⟩ := second_cover hr h hp hqx
  have h2 := (mem_lev.mp h1).1
  have h3 := (Multiset.le_add_right Q _).trans h2
  exact ⟨b, mem_through.mpr ⟨(mem_through.mp hb).1, (mem_through.mp hb).2.1, h3⟩,
    (mem_pts h3).mpr h2⟩

lemma degree_lower (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hq : Q ∈ words (rest A P) r) :
    (rest A P).card ≤ (through A r P Q).card * r := by
  have hs : rest A P ⊆ (through A r P Q).biUnion (pts Q) := by
    exact fun a ha => mem_biUnion.mpr (degree_cover hr h hp hq ha)
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply sum_le_card_nsmul
  intro b hb
  have he := mem_through.mp hb
  exact (Multiset.toFinset_card_le _).trans (by
    rw [Multiset.card_sub he.2.2, he.1.lenN, (mem_words.mp hq).1]; omega)

lemma degree_identity (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hx : x ∈ rest A P) :
    (∑ Q ∈ (words (rest A P) r).filter (fun Q => x ∈ Q), (through A r P Q).card) * r =
      ((rest A P).card + r - 1) * ((words (rest A P) r).filter (fun Q => x ∈ Q)).card := by
  rw [degree_sum hr h hp hx, marked_card hx hr, words_choose_step
    (card_pos.mpr ⟨x,hx⟩) hr]

lemma degree_exact (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hv : (rest A P).card = m * r + 1)
    (hq : Q ∈ words (rest A P) r) : (through A r P Q).card = m+1 := by
  have lo (R : Multiset G) (hR : R ∈ words (rest A P) r) : m+1 ≤ (through A r P R).card := by
    have hh := degree_lower hr h hp hR
    by_contra! hlt
    have := Nat.mul_le_mul_right r (show (through A r P R).card ≤ m by omega)
    omega
  apply Nat.le_antisymm _ (lo Q hq)
  by_contra! hlt
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Q.card by
    rw [(mem_words.mp hq).1]; omega)
  have hxY := (mem_words.mp hq).2 x hx
  let U := (words (rest A P) r).filter (fun R => x ∈ R)
  have ht : ∑ _ ∈ U, (m+1) < ∑ R ∈ U, (through A r P R).card := by
    exact sum_lt_sum (fun R hR => lo R (mem_filter.mp hR).1)
      ⟨Q,mem_filter.mpr ⟨hq, hx⟩,hlt⟩
  have hh := Nat.mul_lt_mul_of_pos_right ht (show 0 < r by omega)
  rw [sum_const, smul_eq_mul, degree_identity hr h hp hxY, hv,
    show m*r+1+r-1 = m*r+r by omega] at hh
  exact (ne_of_lt hh) (by ring)


lemma exists_word_rest (A : Finset G) {p : ℕ} (hp : 0 < p) (hp' : p ≤ r)
    (hpa : p ≤ A.card) : ∃ P ∈ words A r, (rest A P).card = A.card - p := by
  obtain ⟨X, hX, hcard⟩ := exists_subset_card_eq hpa
  obtain ⟨x,hx⟩ := card_pos.mp (hcard.symm ▸ hp : 0 < X.card)
  let P := X.val + Multiset.replicate (r-p) x
  have hs : OnA A X.val := fun y hy => hX (mem_val.mp hy)
  have ha : OnA A P := hs.add (on_rep (hX hx) _)
  have he : P.toFinset = X := by
    ext y
    simp only [P, Multiset.mem_toFinset, Multiset.mem_add, mem_val, Multiset.mem_replicate]
    exact or_iff_left_of_imp fun h => h.2.symm ▸ hx
  refine ⟨P, mem_words.mpr ⟨?_,ha⟩, by rw [card_rest ha, he, hcard]⟩
  unfold P
  rw [Multiset.card_add, Multiset.card_replicate, card_val, hcard]
  omega

lemma degree_miss (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hq : Q ∈ words (rest A P) r)
    (hl : (through A r P Q).card ≤ 1) : (rest A P).val ≤ Q := by
  refine (Multiset.le_iff_subset (rest A P).nodup).mpr ?_
  intro x hx
  have hxY := mem_val.mp hx
  by_contra hxq
  obtain ⟨b, hb, hx'⟩ := degree_cover hr h hp hq hxY
  obtain ⟨hp', hap⟩ := mem_words.mp hp
  obtain ⟨hq', haq⟩ := mem_words.mp hq
  obtain ⟨haq, hd⟩ := on_rest.mp haq
  have hd' : Disjoint (P + {x}) Q := by
    rw [Multiset.disjoint_add_left]
    exact ⟨hd, Multiset.disjoint_left.mpr fun {a} ha => by
      rwa [Multiset.mem_singleton.mp ha]⟩
  obtain ⟨c, ⟨hc,hc1,hc2⟩, -⟩ := block_cover hr h (hap.add (on_one (mem_rest.mp hxY).1))
    haq hd' (.inl ⟨by rw [Multiset.card_add, Multiset.card_singleton, hp'],hq'⟩)
  have hcc : c ∈ through A r P Q :=
    mem_through.mpr ⟨mem_blocks.mp hc, (Multiset.le_add_right ..).trans hc1, hc2⟩
  have e := card_le_one_iff.mp hl hcc hb
  subst c
  have hxB := Multiset.mem_of_le hc1 (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self x)))
  have hxN := Multiset.mem_of_le (Multiset.sub_le_self b.2 Q) (Multiset.mem_toFinset.mp hx')
  exact Multiset.disjoint_left.mp (mem_blocks.mp hc).sep hxB hxN

lemma small_choose {v : ℕ} (hv : 3 ≤ v) (hvr : v ≤ r) :
    (r-1).choose (r-v) * r < (v+r-2).choose (r-1) * (r+1-v) := by
  rw [Nat.choose_symm_of_eq_add (show r-1 = r-v+(v-1) by omega),
    Nat.choose_symm_of_eq_add (show v+r-2 = r-1+(v-1) by omega)]
  apply (Nat.mul_lt_mul_right (show 0 < v-1 by omega)).mp
  have h1 := Nat.choose_succ_right_eq (r-1) (v-2)
  have h2 := Nat.add_one_mul_choose_eq (v+r-3) (v-2)
  rw [show v-2+1 = v-1 by omega, show r-1-(v-2) = r+1-v by omega] at h1
  rw [show v-2+1 = v-1 by omega, show v+r-3+1 = v+r-2 by omega] at h2
  rw [mul_right_comm _ r, h1, mul_right_comm _ (r+1-v) (v-1), ← h2, mul_right_comm _ (r+1-v),
    mul_comm _ r]
  apply Nat.mul_lt_mul_of_pos_right _ (by omega)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show r < v+r-2 by omega)
    (Nat.choose_pos (show v-2 ≤ r-1 by omega))) (Nat.mul_le_mul_left _
      (Nat.choose_le_choose _ (show r-1 ≤ v+r-3 by omega)))

lemma small_absurd (hr : 3 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hv : 3 ≤ (rest A P).card) (hv' : (rest A P).card ≤ r) : False := by
  let Y := rest A P
  have hr' : 1 ≤ r := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (rest A P).card by omega)
  let U := (words Y r).filter fun Q => x ∈ Q
  have hl : (∑ _ ∈ U, 2) ≤ ∑ Q ∈ U,
      ((through A r P Q).card + if Y.val ≤ Q then 1 else 0) := by
    apply sum_le_sum
    intro Q hQ
    have hq := (mem_filter.mp hQ).1
    have hpos := degree_lower hr' h hp hq
    by_cases hh : (through A r P Q).card ≤ 1
    · rw [if_pos (degree_miss hr' h hp hq hh)]
      have hn : (through A r P Q).card ≠ 0 := by
        intro hz
        rw [hz,zero_mul] at hpos
        omega
      omega
    · split <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at hl
  have hc : (U.filter (Y.val ≤ ·)).card ≤ (r-1).choose (r-Y.card) := by
    have hs : U.filter (Y.val ≤ ·) ⊆ (words Y r).filter (Y.val ≤ ·) :=
      fun Q hQ => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hQ).1).1, (mem_filter.mp hQ).2⟩
    apply (card_le_card hs).trans
    have he : Y.val.card + (r - Y.card) = r := by
      rw [card_val]; exact Nat.add_sub_of_le hv'
    rw [words_mark (A := Y) (fun _ hh => mem_val.mp hh) he, card_words, Nat.add_sub_of_le hv']
  have hi := degree_identity hr' h hp hx
  have ht := Nat.mul_le_mul_right r (hl.trans (Nat.add_le_add_left hc _))
  change (U.card * 2) * r ≤ ((∑ Q ∈ U, (through A r P Q).card) +
    (r-1).choose (r-Y.card)) * r at ht
  rw [add_mul, hi] at ht
  have hf := small_choose hv hv'
  rw [← marked_card hx hr'] at hf
  change (r-1).choose (r-Y.card) * r < U.card * (r+1-Y.card) at hf
  have eq : Y.card+r-1+(r+1-Y.card) = 2*r := by unfold Y; omega
  have hm := Nat.add_lt_add_left hf ((Y.card+r-1)*U.card)
  rw [mul_comm _ U.card, ← mul_add, eq, ← mul_assoc, mul_comm U.card (Y.card+r-1)] at hm
  exact (not_lt_of_ge ht) hm


variable {Z : Multiset G} {b c : Edge G}

lemma add_letter (hz : Z ∈ words Y i) (hx : x ∈ Y) :
    Z + {x} ∈ words Y (i+1) := by
  exact mem_words.mpr ⟨by rw [Multiset.card_add, (mem_words.mp hz).1, Multiset.card_singleton],
    (mem_words.mp hz).2.add (on_one hx)⟩

lemma through_line (hb : b ∈ through A r P (Z+{x})) :
    b ∈ through A r P Z ∧ x ∈ pts Z b := by
  obtain ⟨he,hp,hl⟩ := mem_through.mp hb
  have hh := (Multiset.le_add_right Z _).trans hl
  exact ⟨mem_through.mpr ⟨he,hp,hh⟩,(mem_pts hh).mpr hl⟩

lemma line_join (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hz : Z ∈ words (rest A P) (r-1)) (hx : x ∈ rest A P)
    (hy : y ∈ rest A P) : ∃ b ∈ through A r P (Z+{x}), y ∈ pts Z b := by
  have hz' := add_letter hz hx
  rw [Nat.sub_add_cancel hr] at hz'
  obtain ⟨b,hb,hyb⟩ := degree_cover hr h hp hz' hy
  refine ⟨b,hb,?_⟩
  have hle : b.2 - (Z+{x}) ≤ b.2 - Z := tsub_le_tsub_left (Multiset.le_add_right ..) _
  exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hyb))

lemma line_pair (hb : b ∈ through A r P Z) (hx : x ∈ pts Z b)
    (hy : y ∈ pts Z b) (hne : x ≠ y) : Z + ({x}+{y} : Multiset G) ≤ b.2 := by
  rw [add_le_iff (mem_through.mp hb).2.2]
  have h1 : ({x} : Multiset G) ≤ b.2 - Z :=
    Multiset.singleton_le.mpr (Multiset.mem_toFinset.mp hx)
  rw [add_le_iff h1, Multiset.singleton_le]
  have h2 : y ∈ b.2 - Z := Multiset.mem_toFinset.mp hy
  rw [← Multiset.sub_add_cancel h1, Multiset.mem_add, Multiset.mem_singleton] at h2
  exact h2.resolve_right (Ne.symm hne)

lemma lines_inter (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hz : Z ∈ words (rest A P) (r-1))
    (hb : b ∈ through A r P Z) (hc : c ∈ through A r P Z) (hne : b ≠ c) :
    (pts Z b ∩ pts Z c).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y hx hy
  by_contra hxy
  obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
  obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
  apply hne
  exact block_unique h (mem_through.mp hb).1 (mem_through.mp hc).1
    (by rw [(mem_words.mp hp).1, Multiset.card_add, Multiset.card_add, (mem_words.mp hz).1,
      Multiset.card_singleton,Multiset.card_singleton]; omega)
    (mem_through.mp hb).2.1 (line_pair hb hx1 hy1 hxy)
    (mem_through.mp hc).2.1 (line_pair hc hx2 hy2 hxy)

lemma proper_size (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hv : (rest A P).card = m*r+1)
    (hz : Z ∈ words (rest A P) (r-1)) (hb : b ∈ through A r P Z)
    (hne : pts Z b ≠ rest A P) : (pts Z b).card ≤ m+1 := by
  obtain ⟨x,hx,hxb⟩ := not_subset.mp (show ¬rest A P ⊆ pts Z b from
    fun hh => hne (Subset.antisymm (pts_sub hb) hh))
  let L := through A r P (Z+{x})
  have hs : pts Z b ⊆ L.biUnion (fun c => pts Z b ∩ pts Z c) := by
    intro y hy
    obtain ⟨c,hc,hyc⟩ := line_join hr h hp hz hx (pts_sub hb hy)
    exact mem_biUnion.mpr ⟨c,hc,mem_inter.mpr ⟨hy,hyc⟩⟩
  have hz' := add_letter hz hx
  rw [Nat.sub_add_cancel hr] at hz'
  have he : L.card = m+1 := degree_exact hr h hp hv hz'
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  have hle : ∀ c ∈ L, (pts Z b ∩ pts Z c).card ≤ 1 := by
    intro c hc
    exact lines_inter hr h hp hz hb (through_line hc).1
      (fun hh => hxb (hh.symm ▸ (through_line hc).2))
  simpa only [smul_eq_mul, mul_one, he] using sum_le_card_nsmul L _ 1 hle

lemma line_counts (hr : 1 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hv : (rest A P).card = m*r+1)
    (hz : Z ∈ words (rest A P) (r-1)) (hx : x ∈ rest A P)
    (hprop : ∀ b ∈ through A r P Z, pts Z b ≠ rest A P) :
    m*r ≤ ∑ b ∈ through A r P (Z+{x}), ((pts Z b).erase x).card ∧
      ∀ b ∈ through A r P (Z+{x}), ((pts Z b).erase x).card ≤ m := by
  constructor
  · have hs : (rest A P).erase x ⊆ (through A r P (Z+{x})).biUnion
        (fun b => (pts Z b).erase x) := by
      intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      obtain ⟨b,hb,hyb⟩ := line_join hr h hp hz hx hy
      exact mem_biUnion.mpr ⟨b,hb,mem_erase.mpr ⟨hne,hyb⟩⟩
    have ha := (card_le_card hs).trans card_biUnion_le
    rwa [card_erase_of_mem hx, hv, Nat.add_sub_cancel] at ha
  · intro b hb
    have ht := through_line hb
    have hh := proper_size hr h hp hv hz ht.1 (hprop b ht.1)
    rw [card_erase_of_mem ht.2]
    omega

lemma full_line (hr : 3 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hv : (rest A P).card = 1*r+1)
    (hz : Z ∈ words (rest A P) (r-1)) :
    ∃ b ∈ through A r P Z, b.2 = Z + (rest A P).val := by
  have hr' : 1 ≤ r := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (rest A P).card by omega)
  by_cases hh : ∃ b ∈ through A r P Z, pts Z b = rest A P
  · obtain ⟨b,hb,he⟩ := hh
    have ht := mem_through.mp hb
    have hl : (rest A P).val ≤ b.2 - Z := by
      rw [← he]
      exact Multiset.dedup_le _
    refine ⟨b,hb,(Multiset.eq_of_le_of_card_le ((add_le_iff ht.2.2).mpr hl) ?_).symm⟩
    rw [ht.1.lenN, Multiset.card_add, (mem_words.mp hz).1, card_val, hv]
    omega
  · push Not at hh
    obtain ⟨hle,hb⟩ := line_counts hr' h hp hv hz hx hh
    have hz' := add_letter hz hx
    rw [Nat.sub_add_cancel hr'] at hz'
    have hc := degree_exact hr' h hp hv hz'
    have hf := hle.trans (sum_le_card_nsmul _ _ _ hb)
    rw [smul_eq_mul,hc] at hf
    omega

lemma one_absurd (hr : 3 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hv : (rest A P).card = 1*r+1) : False := by
  have hh (x : G) (hx : x ∈ rest A P) := full_line hr h hp hv
    (mem_words.mpr ⟨Multiset.card_replicate (r-1) x, on_rep hx _⟩)
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < (rest A P).card by omega)
  obtain ⟨u,hu,he⟩ := hh a ha
  obtain ⟨v,hv',he'⟩ := hh b hb
  have eq : u = v := by
    exact block_unique (P := P) (Q := (rest A P).val) h (mem_through.mp hu).1
      (mem_through.mp hv').1 (by rw [card_val, (mem_words.mp hp).1]; omega)
      (mem_through.mp hu).2.1 (by rw [he]; exact Multiset.le_add_left ..)
      (mem_through.mp hv').2.1 (by rw [he']; exact Multiset.le_add_left ..)
  rw [eq,he'] at he
  have heq := add_right_cancel he
  have hm : b ∈ Multiset.replicate (r-1) b := Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  rw [heq] at hm
  exact hne (Multiset.mem_replicate.mp hm).2.symm


lemma many_absurd (hr : 3 ≤ r) (h : IsPerfectOddBhSet r A)
    (hp : P ∈ words A r) (hv : (rest A P).card = m*r+1)
    (hm : 2 ≤ m) (hmr : m < r) : False := by
  have hr' : 1 ≤ r := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (rest A P).card by omega)
  let T := Multiset.replicate (r+1) x
  have ht : T ∈ words (rest A P) (r+1) := mem_words.mpr ⟨Multiset.card_replicate .., on_rep hx _⟩
  obtain ⟨b, ⟨hb,hbt⟩, -⟩ := second_cover hr' h hp ht
  have hT := mem_lev.mp hbt
  let Z := b.2 - T
  have hz : Z ∈ words (rest A P) (r-1) := by
    refine mem_words.mpr ⟨?_, (through_sub hb).mono (Multiset.sub_le_self ..)⟩
    unfold Z
    rw [Multiset.card_sub hT.1, hT.2, (mem_through.mp hb).1.lenN]
    omega
  have hprop : ∀ c ∈ through A r P Z, pts Z c ≠ rest A P := by
    intro c hc he
    have hh := mem_through.mp hc
    have hi := Multiset.toFinset_card_le (c.2 - Z)
    rw [Multiset.card_sub hh.2.2, hh.1.lenN, (mem_words.mp hz).1] at hi
    change (pts Z c).card ≤ _ at hi
    rw [he, hv] at hi
    have := Nat.mul_le_mul_right r hm
    omega
  let L := through A r P (Z+{x})
  have hz' := add_letter hz hx
  rw [Nat.sub_add_cancel hr'] at hz'
  have hL : L.card = m+1 := degree_exact hr' h hp hv hz'
  have he : b.2 - Z = T := ms_sub_sub hT.1
  have hB : b ∈ L := by
    have hh := mem_through.mp hb
    refine mem_through.mpr ⟨hh.1, hh.2.1, ?_⟩
    rw [add_le_iff (show Z ≤ b.2 from Multiset.sub_le_self ..), he, Multiset.singleton_le]
    exact Multiset.mem_replicate.mpr ⟨by omega,rfl⟩
  have hb0 : ((pts Z b).erase x).card = 0 := by
    rw [pts, he, card_eq_zero]
    ext y
    simp [T,Multiset.mem_replicate,show r ≠ 0 by omega]
  obtain ⟨hl,hh⟩ := line_counts hr' h hp hv hz hx hprop
  have hf := sum_le_card_nsmul (L.erase b) (fun c => ((pts Z c).erase x).card) m
    (fun c hc => hh c (mem_erase.mp hc).2)
  have hsum := sum_erase_add _ (fun c => ((pts Z c).erase x).card) hB
  rw [hb0,add_zero] at hsum
  rw [hsum,card_erase_of_mem hB,hL, Nat.add_sub_cancel, smul_eq_mul] at hf
  exact (Nat.not_lt_of_ge (hl.trans hf)) (Nat.mul_lt_mul_of_pos_left hmr (by omega))

lemma large_card (hr : 3 ≤ r) (h : IsPerfectOddBhSet r A) (hk : 4 ≤ A.card) :
    r^2 + 2 ≤ A.card := by
  by_contra! hh
  have hr' : 0 < r := by omega
  by_cases hsmall : A.card ≤ r+1
  · obtain ⟨P,hp,he⟩ := exists_word_rest (r := r) A (p := 1) (by decide) (by omega) (by omega)
    exact small_absurd hr h hp (by omega) (by omega)
  let m := (A.card-2)/r
  let p := (A.card-2)%r + 1
  have hp : 0 < p := Nat.succ_pos _
  have hpr : p ≤ r := Nat.mod_lt _ hr'
  have eq : m*r + p + 1 = A.card := by
    have := Nat.mod_add_div (A.card-2) r
    unfold m p
    rw [mul_comm]
    omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hr').mpr (by omega)
  have hmr : m < r := by
    by_contra! hge
    have := Nat.mul_le_mul_right r hge
    rw [sq] at hh
    omega
  obtain ⟨P,hP,he⟩ := exists_word_rest A hp hpr (by omega)
  have hv : (rest A P).card = m*r+1 := by omega
  by_cases h1 : m = 1
  · rw [h1] at hv
    exact one_absurd hr h hP hv
  · exact many_absurd hr h hP hv (by omega) hmr


-- Ranks of a finite multiset interval.
def marked (C : Multiset G) (j : ℕ) (P : Multiset G) :=
  ((lev C j).filter (P ≤ ·)).card

lemma marked_eq (hp : P ≤ C) (hi : P.card ≤ i) :
    marked C i P = (lev (C - P) (i - P.card)).card :=
  lev_mark hp (Nat.add_sub_of_le hi)

lemma marked_zero (hp : ¬ P ≤ C ∨ i < P.card) : marked C i P = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro Q hQ hl
  obtain ⟨hu,he⟩ := mem_lev.mp hQ
  exact hp.elim (fun h => h (hl.trans hu))
    (fun hh => (not_lt.mpr ((Multiset.card_le_card hl).trans_eq he)) hh)

lemma lev_without (C : Multiset G) (x : G) (j : ℕ) :
    (lev C j).filter (fun Q => ¬({x} : Multiset G) ≤ Q) =
      lev (C - Multiset.replicate (C.count x) x) j := by
  ext Q
  simp only [mem_filter, mem_lev, Multiset.singleton_le]
  constructor
  · rintro ⟨⟨hl,he⟩,hn⟩
    refine ⟨Multiset.le_iff_count.mpr fun a => ?_,he⟩
    rw [Multiset.count_sub, Multiset.count_replicate]
    by_cases ha : x = a
    · subst a
      rw [Multiset.count_eq_zero.mpr hn]
      exact Nat.zero_le _
    · rw [if_neg ha, Nat.sub_zero]
      exact Multiset.le_iff_count.mp hl _
  · rintro ⟨hl,he⟩
    refine ⟨⟨hl.trans (Multiset.sub_le_self ..), he⟩, Multiset.count_eq_zero.mp ?_⟩
    have hh := Multiset.le_iff_count.mp hl x
    rw [Multiset.count_sub, Multiset.count_replicate_self] at hh
    omega

lemma lev_not_full (C : Multiset G) (x : G) (j : ℕ) (hx : x ∈ C) :
    (lev C j).filter (fun Q => ¬Multiset.replicate (C.count x) x ≤ Q) = lev (C - {x}) j := by
  ext Q
  simp only [mem_filter, mem_lev, rep_le, not_le]
  constructor
  · rintro ⟨⟨hl,he⟩,hn⟩
    refine ⟨Multiset.le_iff_count.mpr fun a => ?_,he⟩
    rw [Multiset.count_sub, Multiset.count_singleton]
    by_cases ha : a = x
    · subst a
      rw [if_pos rfl]
      omega
    · rw [if_neg ha, Nat.sub_zero]
      exact Multiset.le_iff_count.mp hl _
  · rintro ⟨hl,he⟩
    refine ⟨⟨hl.trans (Multiset.sub_le_self ..), he⟩,?_⟩
    have hh := Multiset.le_iff_count.mp hl x
    rw [Multiset.count_sub, Multiset.count_singleton_self] at hh
    have := Multiset.count_pos.mpr hx
    omega

lemma compare_of_step (C : Multiset G)
    (step : ∀ k, k+(k+1) ≤ C.card → (lev C k).card ≤ (lev C (k+1)).card)
    (hij : i ≤ j) (h : i+j ≤ C.card) : (lev C i).card ≤ (lev C j).card := by
  have rise (k : ℕ) (hik : i ≤ k) (hk : k+k ≤ C.card) : (lev C i).card ≤ (lev C k).card := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ n hle ih => exact (ih (by omega)).trans (step _ (by omega))
  by_cases hj : j+j ≤ C.card
  · exact rise _ hij hj
  · rw [card_lev_compl (show C.card = j+(C.card-j) by omega)]
    exact rise _ (by omega) (by omega)

lemma lev_unimodal (C : Multiset G) (hij : i ≤ j) (h : i+j ≤ C.card) :
    (lev C i).card ≤ (lev C j).card := by
  induction C using WellFounded.induction (measure (fun C : Multiset G => C.card)).wf
      generalizing i j with
  | h C ih =>
    refine compare_of_step C ?_ hij h
    intro k hk
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < C.card by omega)
    let F := Multiset.replicate (C.count x) x
    have hf : F ≤ C := rep_le.mpr le_rfl
    have hf' : 0 < F.card := by
      rw [show F = Multiset.replicate (C.count x) x from rfl, Multiset.card_replicate]
      exact Multiset.count_pos.mpr hx
    have hprev := card_filter_add_card_filter_not (s := lev C k) (F ≤ ·)
    have hnext := card_filter_add_card_filter_not (s := lev C (k+1)) (({x} : Multiset G) ≤ ·)
    rw [lev_not_full C x k hx] at hprev
    rw [lev_without, lev_mark (Multiset.singleton_le.mpr hx)
      (show ({x} : Multiset G).card + k = k+1 by rw [Multiset.card_singleton]; omega)] at hnext
    rw [← hprev, ← hnext, add_comm]
    apply Nat.add_le_add_left
    change marked C k F ≤ (lev (C-F) (k+1)).card
    by_cases hfk : F.card ≤ k
    · rw [marked_eq hf hfk]
      have he := Multiset.card_sub hf
      exact ih (C-F) (show (C-F).card < C.card by omega) (by omega) (by omega)
    · rw [marked_zero (.inr (by omega))]
      exact Nat.zero_le _


lemma sum_marks (ha : OnA A C) (hi : i ≤ n) :
    ∑ x ∈ A, ∑ l ∈ Icc 1 n, marked C i (Multiset.replicate l x) =
    i * (lev C i).card := by
  unfold marked
  simp_rw [card_filter]
  calc
    _ = ∑ x ∈ A, ∑ Q ∈ lev C i, Q.count x := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm]
      refine sum_congr rfl fun Q hQ => ?_
      have hle := (Multiset.count_le_card x Q).trans ((mem_lev.mp hQ).2.le.trans hi)
      simp only [rep_le]
      rw [← card_filter]
      have he : (Icc 1 n).filter (· ≤ Q.count x) = Icc 1 (Q.count x) := by
        ext u
        simp only [mem_filter,mem_Icc]
        omega
      rw [he,Nat.card_Icc,Nat.add_sub_cancel]
    _ = _ := by
      rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun Q hQ => ?_
      rw [Multiset.sum_count_eq_card (ha.mono (mem_lev.mp hQ).1), (mem_lev.mp hQ).2]

lemma marked_compare (C : Multiset G) (hij : i ≤ j)
    (P : Multiset G) (hp : 0 < P.card) (he : i+j ≤ C.card+1) :
    marked C i P ≤ marked C j P := by
  by_cases hl : P ≤ C ∧ P.card ≤ i
  · obtain ⟨hl,hi⟩ := hl
    rw [marked_eq hl hi, marked_eq hl (hi.trans hij)]
    apply lev_unimodal
    · omega
    · rw [Multiset.card_sub hl]
      omega
  · rw [marked_zero (by push Not at hl; by_cases hpc : P ≤ C; exact .inr (hl hpc); exact .inl hpc)]
    exact Nat.zero_le _

lemma lev_ratio (C : Multiset G) (hj : j+(j+1) ≤ C.card) :
    (j+1)*(lev C (j+1)).card ≤ (C.card-j)*(lev C j).card := by
  have ha : OnA C.toFinset C := fun x hx => Multiset.mem_toFinset.mpr hx
  have h1 := sum_marks ha (show j+1 ≤ C.card-j by omega)
  have h2 := sum_marks ha (le_refl (C.card-j))
  rw [card_lev_compl (show C.card = C.card-j+j by omega)] at h2
  rw [← h1, ← h2]
  refine sum_le_sum fun x hx => sum_le_sum fun l hl => marked_compare C (by omega)
    _ ?_ (by omega)
  rw [Multiset.card_replicate]
  exact (mem_Icc.mp hl).1


variable {l t : ℕ}

-- A letter occurring l times marks the word once, irrespective of its
-- multiplicity beyond l.
def multMarks (A : Finset G) (l : ℕ) (Q : Multiset G) : ℚ :=
  ∑ x ∈ A, if Multiset.replicate l x ≤ Q then 1 else 0

def slope (t l : ℕ) : ℚ := ((l : ℚ)-1) / ((t : ℚ)+1-l)

def cost (A : Finset G) (t : ℕ) (Q : Multiset G) : ℚ :=
  ∑ l ∈ Icc 2 t, slope t l * multMarks A l Q

def totalMarks (A : Finset G) (C : Multiset G) (i l : ℕ) : ℚ :=
  ∑ x ∈ A, (marked C i (Multiset.replicate l x) : ℚ)

lemma totalMarks_eq (A : Finset G) (C : Multiset G) (i l : ℕ) :
    totalMarks A C i l = ∑ Q ∈ lev C i, multMarks A l Q := by
  unfold multMarks
  rw [sum_comm]
  simp only [totalMarks, sum_boole, marked]

lemma totalMarks_sum (ha : OnA A C) (hi : i ≤ n) :
    ∑ l ∈ Icc 1 n, totalMarks A C i l = (i : ℚ) * (lev C i).card := by
  unfold totalMarks
  rw [sum_comm]
  exact_mod_cast sum_marks ha hi

lemma marked_bound (hc : C.card = 2*t) (hl : 1 ≤ l) (hlt : l ≤ t) (x : G) :
    (marked C (t+1) (Multiset.replicate l x) : ℚ) - marked C t (Multiset.replicate l x) ≤
    slope t l * marked C t (Multiset.replicate l x) := by
  let P := Multiset.replicate l x
  have he : P.card = l := Multiset.card_replicate ..
  change (marked C (t+1) P : ℚ) - marked C t P ≤ slope t l * marked C t P
  by_cases hp : P ≤ C
  · have hd := Multiset.card_sub hp
    have hj := lev_ratio (j := t-l) (C-P) (by omega)
    rw [show (C-P).card-(t-l) = t by omega,
      show t-l+1 = t+1-l by omega] at hj
    rw [marked_eq hp (by omega), marked_eq hp (by omega), he, slope]
    have hh : (t : ℚ)+1-l > 0 := by exact sub_pos.mpr (by exact_mod_cast Nat.lt_succ_of_le hlt)
    have hf : ((t : ℚ)+1-l) * (lev (C-P) (t+1-l)).card ≤
        t * (lev (C-P) (t-l)).card := by
      rw [← Nat.cast_add_one, ← Nat.cast_sub (show l ≤ t+1 by omega)]
      exact_mod_cast hj
    rw [div_mul_eq_mul_div, le_div_iff₀ hh]
    linarith only [hf]
  · rw [marked_zero (.inl hp),marked_zero (.inl hp)]
    simp

lemma Icc_split_last {M : Type} [AddCommMonoid M] (f : ℕ → M) (t : ℕ) :
    ∑ l ∈ Icc 1 (t+1), f l = ∑ l ∈ Icc 1 t, f l + f (t+1) := by
  rw [show Icc 1 (t+1) = insert (t+1) (Icc 1 t) by
    ext i; simp only [mem_insert, mem_Icc]; omega]
  rw [sum_insert (by simp),add_comm]

lemma Icc_split_first {M : Type} [AddCommMonoid M] (f : ℕ → M) (ht : 1 ≤ t) :
    ∑ l ∈ Icc 1 t, f l = f 1 + ∑ l ∈ Icc 2 t, f l := by
  rw [show Icc 1 t = insert 1 (Icc 2 t) by
    ext i; simp only [mem_insert, mem_Icc]; omega]
  rw [sum_insert (by simp)]

lemma rank_bound (ha : OnA A C) (hc : C.card = 2*t) (ht : 1 ≤ t) :
    ((t : ℚ)+1) * (lev C (t-1)).card - t * (lev C t).card ≤
      (∑ Q ∈ lev C t, cost A t Q) + totalMarks A C (t+1) (t+1) := by
  have h1 := totalMarks_sum ha (le_refl (t+1))
  have h2 := totalMarks_sum ha (le_refl t)
  rw [card_lev_compl (show C.card = t+1+(t-1) by omega), Nat.cast_add_one,
    Icc_split_last] at h1
  rw [← h1, ← h2, add_sub_right_comm, ← sum_sub_distrib]
  apply add_le_add_left
  unfold cost
  rw [sum_comm (s := lev C t), Icc_split_first _ ht]
  have hl (l : ℕ) (hl : 1 ≤ l) (hlt : l ≤ t) :
      totalMarks A C (t+1) l - totalMarks A C t l ≤
        slope t l * ∑ Q ∈ lev C t, multMarks A l Q := by
    rw [← totalMarks_eq]
    unfold totalMarks
    rw [← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun x _ => marked_bound hc hl hlt x
  have h0 := hl 1 le_rfl ht
  simp only [slope, Nat.cast_one, sub_self, zero_div, zero_mul] at h0
  apply (add_le_add h0 _).trans (zero_add _).le
  refine sum_le_sum fun l hl' => ?_
  rw [← mul_sum]
  exact hl l (by have := (mem_Icc.mp hl').1; omega) (mem_Icc.mp hl').2


-- A pure t-subword bounds the possible unobserved marker at t+1.
lemma totalMarks_tail (A : Finset G) (C : Multiset G) (t : ℕ) :
    totalMarks A C (t+1) (t+1) ≤ ∑ Q ∈ lev C t, multMarks A t Q := by
  rw [← totalMarks_eq]
  refine sum_le_sum fun x _ => Nat.cast_le.mpr ?_
  by_cases h : Multiset.replicate (t+1) x ≤ C
  · have h' := rep_le.mpr (Nat.le_of_succ_le (rep_le.mp h))
    have hz (D : Multiset G) : (lev D 0).card = 1 := by
      rw [show lev D 0 = {0} by ext Q; simp [mem_lev]; rintro rfl; exact zero_le]
      exact card_singleton _
    rw [marked_eq h (by simp), marked_eq h' (by simp), Multiset.card_replicate,
      Multiset.card_replicate, Nat.sub_self, Nat.sub_self, hz, hz]
  · rw [marked_zero (.inl h)]
    exact Nat.zero_le _

lemma sum_multMarks (ha : Y ⊆ A) (hl : 1 ≤ l) (hlt : l ≤ t) :
    ∑ Q ∈ words Y t, multMarks A l Q =
      (Y.card : ℚ) * ((Y.card+(t-l)-1).choose (t-l) : ℚ) := by
  unfold multMarks
  rw [sum_comm]
  have ht : ∀ x ∈ A, (∑ Q ∈ words Y t, if Multiset.replicate l x ≤ Q then (1:ℚ) else 0) =
      if x ∈ Y then ((Y.card+(t-l)-1).choose (t-l) : ℚ) else 0 := by
    intro x hx
    rw [sum_boole]
    by_cases h : x ∈ Y
    · rw [if_pos h, words_mark (j := t-l) (on_rep h l)
        (by rw [Multiset.card_replicate, Nat.add_sub_of_le hlt]), card_words]
    · rw [if_neg h, card_eq_zero.mpr, Nat.cast_zero]
      refine filter_eq_empty_iff.mpr fun Q hQ hp => ?_
      exact h ((mem_words.mp hQ).2 x (Multiset.mem_of_le hp
        (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩)))
  rw [sum_congr rfl ht, ← sum_filter, filter_mem_eq_inter,inter_eq_right.mpr ha,
    sum_const, nsmul_eq_mul]

lemma hockey (m t : ℕ) :
    (∑ u ∈ range (t+1), (t-u) * (u+m).choose m) = (t+m+1).choose (m+2) := by
  induction t with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  | succ t ih =>
    rw [sum_range_succ, Nat.sub_self, zero_mul, add_zero]
    have hh : ∀ u ∈ range (t+1), (t+1-u) * (u+m).choose m =
        (t-u)*(u+m).choose m + (u+m).choose m := by
      intro u hu
      rw [show t+1-u = t-u+1 by have := mem_range.mp hu; omega, add_mul, one_mul]
    rw [sum_congr rfl hh, sum_add_distrib, ih, Nat.sum_range_add_choose,
      show t.succ + m + 1 = t+m+1+1 by omega, Nat.choose_succ_succ' (t+m+1) (m+1), add_comm]

lemma hockey_le (hm : 2 ≤ m) (ht : 1 ≤ t) :
    (∑ l ∈ Icc 2 t, (l-1)*((m+(t+1-l)-2).choose (t+1-l))) ≤
      (m+t-1).choose (t-1) := by
  let f := fun u => (t-u)*(u+(m-2)).choose (m-2)
  have he : (∑ l ∈ Icc 2 t, (l-1)*((m+(t+1-l)-2).choose (t+1-l))) =
      ∑ u ∈ Icc 1 (t-1), f u := by
    apply sum_bij' (fun l _ => t+1-l) (fun u _ => t+1-u)
    · intro l hl; rw [mem_Icc] at *; omega
    · intro u hu; rw [mem_Icc] at *; omega
    · intro l hl; rw [mem_Icc] at hl; omega
    · intro u hu; rw [mem_Icc] at hu; omega
    · intro l hl
      rw [mem_Icc] at hl
      unfold f
      rw [show t-(t+1-l) = l-1 by omega, show m+(t+1-l)-2 = t+1-l+(m-2) by omega,
        Nat.choose_symm_of_eq_add (show t+1-l+(m-2) = t+1-l+(m-2) by rfl)]
  rw [he]
  calc
    _ ≤ ∑ u ∈ range (t+1), f u := by
      apply sum_le_sum_of_subset
      intro u hu
      rw [mem_Icc] at hu
      rw [mem_range]
      omega
    _ = _ := by
      unfold f
      rw [hockey,show t+(m-2)+1=m+t-1 by omega, show m-2+2=m by omega]
      exact Nat.choose_symm_of_eq_add (by omega)

lemma slope_cancel (hm : 2 ≤ m) (hl : 2 ≤ l) (hlt : l ≤ t) :
    slope t l * ((m : ℚ) * ((m+(t-l)-1).choose (t-l) : ℚ)) =
    (m : ℚ)/(m-1) * (((l-1)*((m+(t+1-l)-2).choose (t+1-l)) : ℕ) : ℚ) := by
  have h1 := Nat.choose_succ_right_eq (m+(t-l)-1) (t-l)
  rw [show m+(t-l)-1-(t-l) = m-1 by omega, show t-l+1 = t+1-l by omega] at h1
  have he : ((m+(t-l)-1).choose (t+1-l) : ℚ) * (t+1-(l:ℚ)) =
      ((m+(t-l)-1).choose (t-l) : ℚ) * (m-1) := by
    rw [← Nat.cast_add_one, ← Nat.cast_sub (show l ≤ t+1 by omega), ← Nat.cast_one (R := ℚ),
      ← Nat.cast_sub (show 1 ≤ m by omega)]
    exact_mod_cast h1
  have ht' : (0:ℚ) < t+1-(l:ℚ) := by exact sub_pos.mpr (by exact_mod_cast Nat.lt_succ_of_le hlt)
  have hm' : (0:ℚ) < (m:ℚ)-1 := by exact sub_pos.mpr (by exact_mod_cast hm)
  rw [slope, Nat.cast_mul, Nat.cast_sub (show 1 ≤ l by omega), Nat.cast_one,
    show m+(t+1-l)-2 = m+(t-l)-1 by omega]
  field_simp
  linear_combination - ((l:ℚ)-1) * he

lemma sum_cost_le (ha : Y ⊆ A) (hm : 2 ≤ Y.card) (ht : 1 ≤ t) :
    ∑ Q ∈ words Y t, cost A t Q ≤
      (t : ℚ)/(Y.card-1) * (words Y t).card := by
  let m := Y.card
  have hm' : (0:ℚ) < (m:ℚ)-1 := by exact sub_pos.mpr (by exact_mod_cast hm)
  unfold cost
  rw [sum_comm]
  calc
    _ = (m : ℚ)/(m-1) * ↑(∑ l ∈ Icc 2 t, (l-1)*((m+(t+1-l)-2).choose (t+1-l))) := by
      rw [Nat.cast_sum, mul_sum]
      apply sum_congr rfl
      intro l hl
      obtain ⟨h1,h2⟩ := mem_Icc.mp hl
      rw [← mul_sum, sum_multMarks ha (by omega) h2]
      exact slope_cancel hm h1 h2
    _ ≤ (m : ℚ)/(m-1) * ↑((m+t-1).choose (t-1)) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hockey_le hm ht)) (by positivity)
    _ = _ := by
      rw [card_words]
      change _ = (t:ℚ)/(m-1) * ↑((m+t-1).choose t)
      have h1 := Nat.choose_succ_right_eq (m+t-1) (t-1)
      rw [Nat.sub_add_cancel ht, show m+t-1-(t-1)=m by have : 2 ≤ m := hm; omega] at h1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      congr 1
      exact_mod_cast (by rw [mul_comm m, mul_comm t, h1] :
        m * (m+t-1).choose (t-1) = t * (m+t-1).choose t)


def rate (n t : ℕ) : ℚ :=
  (t : ℚ)*(2*n-t)/(n*(n+(t:ℚ)))

def costPlus (A : Finset G) (t : ℕ) (Q : Multiset G) :=
  cost A t Q + multMarks A t Q

lemma word2 (Y : Finset G) : ((words Y 2).card : ℚ) = Y.card*((Y.card:ℚ)+1)/2 := by
  have h := Nat.add_one_mul_choose_eq Y.card 1
  rw [Nat.choose_one_right] at h
  rw [card_words, show Y.card+2-1=Y.card+1 by omega,eq_div_iff (by norm_num : (2:ℚ)≠0),
    mul_comm (Y.card:ℚ)]
  exact_mod_cast h.symm

lemma word3_le (Y : Finset G) (hy : 1 ≤ Y.card) (ht : 3 ≤ t) :
    (Y.card : ℚ) * (Y.card+1:ℚ) * (Y.card+2:ℚ) ≤ (words Y t).card * (6:ℚ) := by
  have hl : (words Y 3).card ≤ (words Y t).card := by
    rw [card_words, card_words, Nat.choose_symm_of_eq_add
      (show Y.card+3-1=3+(Y.card-1) by omega),
      Nat.choose_symm_of_eq_add (show Y.card+t-1=t+(Y.card-1) by omega)]
    exact Nat.choose_le_choose _ (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by norm_num))
  have h := Nat.add_one_mul_choose_eq (Y.card+1) 2
  have ha : ((Y.card:ℚ)+2)*(words Y 2).card = (words Y 3).card * (3:ℚ) := by
    rw [card_words, card_words, show Y.card+2-1=Y.card+1 by omega,
      show Y.card+3-1=Y.card+2 by omega]
    exact_mod_cast h
  rw [word2] at ha
  linarith only [ha]

lemma sum_cost_two (ha : Y ⊆ A) (hn : 0 < n) (hy : n ≤ Y.card+1) :
    ∑ Q ∈ words Y 2, cost A 2 Q ≤ (2:ℚ)/n * (words Y 2).card := by
  have he (Q : Multiset G) : cost A 2 Q = multMarks A 2 Q := by
    simp [cost,slope]
    norm_num
  simp_rw [he]
  rw [sum_multMarks ha (show 1 ≤ 2 by decide) le_rfl, word2]
  simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one]
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have hy' : (n:ℚ) ≤ (Y.card:ℚ)+1 := by exact_mod_cast hy
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α := ℚ) Y.card),hy']

lemma rate_ge (ht : 3 ≤ t) (hn : 5*t ≤ n) (hm : n+1 ≤ m+t) :
    (t:ℚ)/(m-1) + 6/(((m:ℚ)+1)*(m+2)) ≤ rate n t := by
  have ht' : (3:ℚ) ≤ t := by exact_mod_cast ht
  have hn' : 5*(t:ℚ) ≤ n := by exact_mod_cast hn
  have hm' : (n:ℚ)+1 ≤ m+(t:ℚ) := by exact_mod_cast hm
  have hn0 : 0 < (n:ℚ) := by linarith
  have hm0 : 0 < (m:ℚ)-1 := by linarith
  have ha : (t:ℚ)/(m-1) ≤ 5*t/(4*(n:ℚ)) := by
    rw [div_le_div_iff₀ hm0 (by positivity)]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) t)
      (show 0 ≤ 5*((m:ℚ)-1)-4*n by linarith)]
  have hb : (6:ℚ)/(((m:ℚ)+1)*(m+2)) ≤ t/(4*(n:ℚ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hz : (30:ℚ) ≤ t*((m:ℚ)+1) := by
      have hm1 : (10:ℚ) ≤ m+1 := by linarith
      nlinarith only [mul_le_mul ht' hm1 (by norm_num) (Nat.cast_nonneg _)]
    nlinarith only [mul_le_mul_of_nonneg_right hz (show (0:ℚ) ≤ m+2 by positivity),
      (show 4*(n:ℚ) ≤ 5*(m+2) by linarith)]
  apply (add_le_add ha hb).trans
  rw [← add_div,rate,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (show 0 ≤ (n:ℚ)*t by positivity)
    (show 0 ≤ (n:ℚ)-5*t by linarith)]

lemma sum_costPlus (ha : Y ⊆ A) (ht : 3 ≤ t) (hn : 5*t ≤ n) (hm : n+1 ≤ Y.card+t) :
    ∑ Q ∈ words Y t, costPlus A t Q ≤ rate n t * (words Y t).card := by
  have hy : 2 ≤ Y.card := by omega
  have hc := sum_cost_le ha hy (show 1 ≤ t by omega)
  have hd : ∑ Q ∈ words Y t, multMarks A t Q ≤
      (6:ℚ)/(((Y.card:ℚ)+1)*(Y.card+2)) * (words Y t).card := by
    rw [sum_multMarks ha (by omega) le_rfl, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    linarith only [word3_le Y (by omega) ht]
  unfold costPlus
  rw [sum_add_distrib]
  apply (add_le_add hc hd).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (rate_ge ht hn hm) (by positivity)


-- Pairs of disjoint words. When the two alphabets have one private letter
-- apiece, count by the support in their common part.
variable {X S : Finset G}

def pairs (X Y : Finset G) (i j : ℕ) : Finset (Edge G) := by
  classical
  exact ((words X i) ×ˢ (words Y j)).filter fun p => Disjoint p.1 p.2

lemma mem_pairs {p : Edge G} :
    p ∈ pairs X Y i j ↔ p.1 ∈ words X i ∧ p.2 ∈ words Y j ∧ Disjoint p.1 p.2 := by
  classical
  simp only [pairs,mem_filter,mem_product,and_assoc]

lemma sum_pairs (X Y : Finset G) (i j : ℕ) (f : Edge G → ℚ) :
    ∑ p ∈ pairs X Y i j, f p =
      ∑ Q ∈ words X i, ∑ R ∈ words (rest Y Q) j, f (Q,R) := by
  classical
  rw [pairs,sum_filter,sum_product]
  refine sum_congr rfl fun Q hQ => ?_
  rw [← sum_filter]
  congr 1
  ext R
  simp only [mem_filter,mem_words,on_rest,and_assoc]

lemma sum_pairs_rev (X Y : Finset G) (i j : ℕ) (f : Multiset G → ℚ) :
    ∑ p ∈ pairs X Y i j, f p.1 =
      ∑ R ∈ words Y j, ∑ Q ∈ words (rest X R) i, f Q := by
  classical
  rw [pairs,sum_filter,sum_product,sum_comm]
  refine sum_congr rfl fun R hR => ?_
  rw [← sum_filter]
  congr 1
  ext Q
  simp only [mem_filter,mem_words,on_rest,and_assoc,disjoint_comm]

lemma support_on {x : G} {U : Finset G} :
    Q.toFinset.erase x = U ↔ (x ∉ U ∧ U.val ≤ Q ∧ OnA (insert x U) Q) := by
  constructor
  · rintro rfl
    refine ⟨notMem_erase _ _, (Multiset.le_iff_subset (nodup _)).mpr ?_, ?_⟩
    · intro a ha
      exact Multiset.mem_toFinset.mp (mem_erase.mp (mem_val.mp ha)).2
    · intro a ha
      by_cases hx : a = x
      · simp [hx]
      · exact mem_insert_of_mem (mem_erase.mpr ⟨hx,Multiset.mem_toFinset.mpr ha⟩)
  · rintro ⟨hx,hl,ha⟩
    ext a
    simp only [mem_erase, Multiset.mem_toFinset]
    exact ⟨fun h => (mem_insert.mp (ha a h.2)).resolve_left h.1,
      fun h => ⟨by rintro rfl; contradiction, Multiset.mem_of_le hl (mem_val.mpr h)⟩⟩

lemma support_count (hx : x ∈ X) (hu : S ⊆ X.erase x) (i : ℕ) :
    ((words X i).filter (fun Q => Q.toFinset.erase x = S)).card = i.choose S.card := by
  have hnx : x ∉ S := fun h => notMem_erase _ _ (hu h)
  have hsub : insert x S ⊆ X := insert_subset hx (hu.trans (erase_subset ..))
  have he : (words X i).filter (fun Q => Q.toFinset.erase x = S) =
      (words (insert x S) i).filter (S.val ≤ ·) := by
    ext Q
    simp only [mem_filter, mem_words, support_on]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.2.2⟩,h.2.2.1⟩, fun h =>
      ⟨⟨h.1.1,fun a ha => hsub (h.1.2 a ha)⟩,hnx,h.2,h.1.2⟩⟩
  rw [he]
  by_cases h : S.card ≤ i
  · have ha : OnA (insert x S) S.val := fun _ ha => mem_insert_of_mem (mem_val.mp ha)
    rw [words_mark (j := i-S.card) ha (by rw [card_val]; omega), card_words,
      card_insert_of_notMem hnx, show S.card+1+(i-S.card)-1 = i by omega, Nat.choose_symm h]
  · rw [Nat.choose_eq_zero_of_lt (by omega),card_eq_zero]
    refine filter_eq_empty_iff.mpr fun Q hQ hl => h ?_
    simpa only [card_val, (mem_words.mp hQ).1] using Multiset.card_le_card hl

lemma rest_card_of_erase (ha : OnA X Q) (hxy : X.erase x ⊆ Y) (hx : x ∉ Y) :
    (rest Y Q).card = Y.card - (Q.toFinset.erase x).card := by
  have hs : Q.toFinset.erase x ⊆ Y := by
    intro a h
    obtain ⟨h1,h2⟩ := mem_erase.mp h
    exact hxy (mem_erase.mpr ⟨h1,ha _ (Multiset.mem_toFinset.mp h2)⟩)
  have he : rest Y Q = Y \ (Q.toFinset.erase x) := by
    ext a
    simp only [mem_rest,mem_sdiff,mem_erase,Multiset.mem_toFinset]
    by_cases h : a = x
    · simp [h,hx]
    · simp [h]
  rw [he,card_sdiff_of_subset hs]


def pairTerm (n a b i : ℕ) : ℚ :=
  (n.choose i : ℚ) * (a.choose i : ℚ) * ((n-i+b).choose b : ℚ)

lemma sum_support_sets (S : Finset G) (f : ℕ → ℚ) :
    ∑ U ∈ S.powerset, f U.card = ∑ i ∈ range (S.card+1), (S.card.choose i : ℚ)*f i := by
  have hg : ∀ U ∈ S.powerset, U.card ∈ range (S.card+1) :=
    fun _ hu => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hu)))
  rw [← sum_fiberwise_of_maps_to hg]
  apply sum_congr rfl
  intro i hi
  have he : ∑ U ∈ S.powerset.filter (fun U => U.card=i), f U.card =
      ∑ _ ∈ S.powersetCard i, f i := by
    refine sum_congr ?_ fun U hU => congrArg f (mem_powersetCard.mp hU).2
    ext U
    simp only [mem_filter,mem_powersetCard,mem_powerset]
  rw [he, sum_const,nsmul_eq_mul,card_powersetCard]

lemma pair_count (hx : x ∈ X) (hxy : X.erase x ⊆ Y) (hx' : x ∉ Y)
    (hxN : (X.erase x).card = n) (hyN : Y.card = n+1) (hit : i ≤ t) (htn : t ≤ n) (j : ℕ) :
    ((pairs X Y i j).card : ℚ) = ∑ d ∈ range (t+1), pairTerm n i j d := by
  let f (d : ℕ) : ℚ := (i.choose d : ℚ)*((n-d+j).choose j : ℚ)
  have hg : ∀ Q ∈ words X i, Q.toFinset.erase x ∈ (X.erase x).powerset := by
    intro Q hQ
    refine mem_powerset.mpr (erase_subset_erase _ ?_)
    exact fun a ha => (mem_words.mp hQ).2 a (Multiset.mem_toFinset.mp ha)
  calc
    _ = ∑ Q ∈ words X i, ((words (rest Y Q) j).card : ℚ) := by
      simpa using sum_pairs X Y i j (fun _ => (1:ℚ))
    _ = ∑ U ∈ (X.erase x).powerset, f U.card := by
      rw [← sum_fiberwise_of_maps_to hg]
      refine sum_congr rfl fun U hU => ?_
      have hle := card_le_card (mem_powerset.mp hU)
      rw [hxN] at hle
      calc
        _ = ∑ _ ∈ (words X i).filter (fun Q => Q.toFinset.erase x = U),
            ((n-U.card+j).choose j : ℚ) := by
          apply sum_congr rfl
          intro Q hQ
          obtain ⟨hQ,he⟩ := mem_filter.mp hQ
          rw [card_words,rest_card_of_erase (mem_words.mp hQ).2 hxy hx',he,hyN,
            show n+1-U.card+j-1 = n-U.card+j by omega]
        _ = _ := by rw [sum_const,nsmul_eq_mul,support_count hx (mem_powerset.mp hU)]
    _ = ∑ d ∈ range (n+1), pairTerm n i j d := by
      rw [sum_support_sets,hxN]
      exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    _ = _ := by
      symm
      apply sum_subset (range_mono (by omega))
      intro d hd hdt
      rw [mem_range] at hdt
      rw [pairTerm, Nat.choose_eq_zero_of_lt (show i < d by omega)]
      simp

lemma term_nonneg (n a b i : ℕ) : 0 ≤ pairTerm n a b i := by
  unfold pairTerm
  positivity

lemma choose_up {i a : ℕ} (hi : i ≤ a) :
    (a.choose (i+1) : ℚ) * ((i:ℚ)+1) = (a.choose i : ℚ) * (a-(i:ℚ)) := by
  rw [← Nat.cast_sub hi]
  exact_mod_cast Nat.choose_succ_right_eq a i

lemma term_step (hi : i < t) (ht : t ≤ n) :
    pairTerm n t t (i+1) * ((i:ℚ)+1)^2 * (n+t-(i:ℚ)) =
      pairTerm n t t i * ((n:ℚ)-i)^2 * (t-(i:ℚ)) := by
  have hu : (((n-(i+1)+t).choose t : ℚ)) * (n+t-(i:ℚ)) =
      ((n-i+t).choose t : ℚ) * (n-(i:ℚ)) := by
    have h := Nat.choose_mul_succ_eq (n-(i+1)+t) t
    rw [show n-(i+1)+t+1 = n-i+t by omega, Nat.add_sub_cancel] at h
    rw [show (n:ℚ)+t-i = (n:ℚ)-i+t by ring, ← Nat.cast_sub (show i ≤ n by omega)]
    exact_mod_cast h
  unfold pairTerm
  calc
    _ = ((n.choose (i+1):ℚ)*(i+1)) * ((t.choose (i+1):ℚ)*(i+1)) *
          (((n-(i+1)+t).choose t : ℚ) * (n+t-(i:ℚ))) := by ring
    _ = _ := by rw [choose_up (show i ≤ n by omega),choose_up hi.le,hu]; ring

lemma term_transfer (ht : 0 < t) (hi : i ≤ t) (htn : t ≤ n) :
    (t:ℚ)*(t+1)*pairTerm n (t-1) (t+1) i =
      (t-(i:ℚ)) * (n-(i:ℚ)+t+1) * pairTerm n t t i := by
  have ha : ((t-1).choose i:ℚ) * t = (t.choose i:ℚ) * (t-(i:ℚ)) := by
    have h := Nat.choose_mul_succ_eq (t-1) i
    rw [Nat.sub_add_cancel ht] at h
    rw [← Nat.cast_sub hi]
    exact_mod_cast h
  have hb : ((n-i+(t+1)).choose (t+1):ℚ) * (t+1) =
      (n-(i:ℚ)+t+1) * ((n-i+t).choose t:ℚ) := by
    rw [← Nat.cast_sub (hi.trans htn), ← Nat.add_assoc]
    exact_mod_cast (Nat.add_one_mul_choose_eq (n-i+t) t).symm
  unfold pairTerm
  calc
    _ = (n.choose i:ℚ) * (((t-1).choose i:ℚ)*t) *
          (((n-i+(t+1)).choose (t+1):ℚ) * (t+1)) := by ring
    _ = _ := by rw [ha,hb]; ring


-- A telescoping certificate for the strict lower bound. The correction
-- flux vanishes at both ends of the support range.
def flux (n t i : ℕ) : ℚ :=
  pairTerm n t t i * (i:ℚ)^2 * (n+(t:ℚ)+1-i)

def remainder (n t i : ℚ) : ℚ :=
  n*(n+t)*(t-i)^2+(n-2*t)*((n-1)*i*(t-i)+t*i)

lemma flux_next (hi : i ≤ t) (ht : t ≤ n) :
    flux n t (i+1) = pairTerm n t t i * ((n:ℚ)-i)^2 * (t-(i:ℚ)) := by
  rcases eq_or_lt_of_le hi with rfl|hh
  · simp [flux,pairTerm]
  · rw [flux,Nat.cast_add_one,show (n:ℚ)+t+1-(i+1)=n+t-i by ring]
    exact term_step hh ht

lemma flux_zero (n t : ℕ) : ∑ i ∈ range (t+1), (flux n t i - flux n t (i+1)) = 0 := by
  simp_rw [← neg_sub (flux n t (_+1)) (flux n t _)]
  rw [sum_neg_distrib,sum_range_sub]
  simp [flux,pairTerm]

lemma remainder_nonneg (hn : 2*t < n) (hi : i ≤ t) : 0 ≤ remainder n t i := by
  have hn' : 2*(t:ℚ) < n := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℚ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hh : (i:ℚ) ≤ t := by exact_mod_cast hi
  unfold remainder
  have := sub_nonneg.mpr h1
  have := sub_nonneg.mpr hh
  have := sub_pos.mpr hn'
  positivity

lemma remainder_positive (ht : 0 < t) (hn : 2*t < n) :
    0 < ∑ i ∈ range (t+1), pairTerm n t t i * remainder n t i := by
  apply sum_pos'
  · intro i hi
    exact mul_nonneg (term_nonneg ..) (remainder_nonneg hn (Nat.le_of_lt_succ (mem_range.mp hi)))
  · refine ⟨0, mem_range.mpr (by omega), ?_⟩
    have h0 : 0 < n := by omega
    have hp : 0 < (n+t).choose t := Nat.choose_pos (by omega)
    simp only [pairTerm, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul,
      remainder,Nat.cast_zero,sub_zero,mul_zero,zero_mul,add_zero]
    positivity

lemma flux_identity_field (a b c u v : ℚ) (ha : 0 < a) (hb : 0 < b)
    (h : b*(b+1)*v=(b-c)*(a-c+b+1)*u) :
    a^2*(a+b)*b*((b+1)*v - (b+b*(2*a-b)/(a*(a+b)))*u) +
      (a-2*b+a*(a+b))*(u*c^2*(a+b+1-c)-u*(a-c)^2*(b-c)) =
      u * remainder a b c := by
  rw [remainder]
  field_simp
  linear_combination a^2 * (a+b) * h

lemma flux_identity (ht : 0 < t) (hn : 2*t < n) (hi : i ≤ t) :
    (n:ℚ)^2*(n+(t:ℚ))*t*(((t:ℚ)+1)*pairTerm n (t-1) (t+1) i -
      (t+rate n t)*pairTerm n t t i) +
      ((n:ℚ)-2*t+n*(n+(t:ℚ)))*(flux n t i - flux n t (i+1)) =
      pairTerm n t t i * remainder n t i := by
  rw [flux_next hi (by omega),flux]
  exact flux_identity_field _ _ _ _ _ (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast ht) (term_transfer ht hi (by omega))

lemma strict_pairs (hx : x ∈ X) (hxy : X.erase x ⊆ Y) (hx' : x ∉ Y)
    (hxN : (X.erase x).card = n) (hyN : Y.card = n+1)
    (ht : 0 < t) (hn : 2*t < n) :
    rate n t * (pairs X Y t t).card <
      ((t:ℚ)+1)*(pairs X Y (t-1) (t+1)).card - t*(pairs X Y t t).card := by
  have hh := remainder_positive ht hn
  have he := sum_congr (s₁ := range (t+1)) rfl
    (fun i hi => flux_identity ht hn (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,flux_zero, mul_zero,add_zero,
    sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← pair_count hx hxy hx' hxN hyN (Nat.sub_le t 1) (by omega),
    ← pair_count hx hxy hx' hxN hyN (le_refl t) (by omega)] at he
  rw [← he] at hh
  have hp := pos_of_mul_pos_right hh (by positivity)
  linarith only [hp]


-- Insert two copies of x on the first side and one copy of y on the
-- second. The two block coverings use the same weights by complementation.
def twice (x : G) := Multiset.replicate 2 x

def slice (A : Finset G) (t : ℕ) (x y : G) :=
  through A (t+1) (twice x) {y}

def leftPart (x : G) (b : Edge G) := b.1 - twice x

def rightPart (y : G) (b : Edge G) := b.2 - {y}

def weight (y : G) (t : ℕ) (b : Edge G) : ℚ :=
  (lev (rightPart y b) t).card

lemma slice_left (hb : b ∈ slice A t x y) :
    (leftPart x b).card = 2*t ∧ OnA (A.erase y) (leftPart x b) := by
  obtain ⟨he,h1,h2⟩ := mem_through.mp hb
  unfold leftPart
  constructor
  · rw [Multiset.card_sub h1, he.lenB, twice, Multiset.card_replicate]
    omega
  · intro a ha
    have hh := Multiset.mem_of_le (Multiset.sub_le_self ..) ha
    exact mem_erase.mpr ⟨fun h => Multiset.disjoint_left.mp he.sep hh
      (h.symm ▸ Multiset.singleton_le.mp h2), he.onB a hh⟩

lemma slice_right (hb : b ∈ slice A t x y) :
    (rightPart y b).card = 2*t+1 ∧ OnA (A.erase x) (rightPart y b) := by
  obtain ⟨he,h1,h2⟩ := mem_through.mp hb
  unfold rightPart
  constructor
  · rw [Multiset.card_sub h2, he.lenN, Multiset.card_singleton]
    omega
  · intro a ha
    have hh := Multiset.mem_of_le (Multiset.sub_le_self ..) ha
    have hx : x ∈ b.1 := Multiset.mem_of_le h1 (Multiset.mem_replicate.mpr ⟨by decide,rfl⟩)
    exact mem_erase.mpr ⟨fun h => Multiset.disjoint_left.mp he.sep (h.symm ▸ hx) hh,he.onN a hh⟩

lemma slice_sub (hb : b ∈ slice A t x y) (i j : ℕ) :
    lev (leftPart x b) i ×ˢ lev (rightPart y b) j ⊆ pairs (A.erase y) (A.erase x) i j := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_product.mp hp
  obtain ⟨h1,e1⟩ := mem_lev.mp h1
  obtain ⟨h2,e2⟩ := mem_lev.mp h2
  exact mem_pairs.mpr ⟨mem_words.mpr ⟨e1,(slice_left hb).2.mono h1⟩,
    mem_words.mpr ⟨e2,(slice_right hb).2.mono h2⟩,
    (mem_through.mp hb).1.sep.mono (h1.trans (Multiset.sub_le_self ..))
      (h2.trans (Multiset.sub_le_self ..))⟩

lemma slice_cover (ht : 1 ≤ t) (h : IsPerfectOddBhSet (t+1) A)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hij : (i=t ∧ j=t) ∨ (i=t-1 ∧ j=t+1)) {p : Edge G}
    (hp : p ∈ pairs (A.erase y) (A.erase x) i j) :
    ∃! b ∈ slice A t x y, p ∈ lev (leftPart x b) i ×ˢ lev (rightPart y b) j := by
  obtain ⟨h1,h2,hd⟩ := mem_pairs.mp hp
  obtain ⟨h1,ha1⟩ := mem_words.mp h1
  obtain ⟨h2,ha2⟩ := mem_words.mp h2
  have hp1 : OnA A (twice x + p.1) :=
    (on_rep hx 2).add (fun a ha => (mem_erase.mp (ha1 a ha)).2)
  have hp2 : OnA A ({y} + p.2) :=
    (on_one hy).add (fun a ha => (mem_erase.mp (ha2 a ha)).2)
  have hd' : Disjoint (twice x + p.1) ({y} + p.2) := by
    apply Multiset.disjoint_left.mpr
    intro a hA hB
    rcases Multiset.mem_add.mp hA with hA|hA
    · have he := (Multiset.mem_replicate.mp hA).2
      rcases Multiset.mem_add.mp hB with hB|hB
      · exact hne (he.symm.trans (Multiset.mem_singleton.mp hB))
      · exact (mem_erase.mp (ha2 a hB)).1 he
    · rcases Multiset.mem_add.mp hB with hB|hB
      · exact (mem_erase.mp (ha1 a hA)).1 (Multiset.mem_singleton.mp hB)
      · exact Multiset.disjoint_left.mp hd hA hB
  have hlen : ((twice x + p.1).card = t+1+1 ∧ ({y}+p.2).card = t+1) ∨
      ((twice x + p.1).card = t+1 ∧ ({y}+p.2).card = t+1+1) := by
    simp only [Multiset.card_add,twice, Multiset.card_replicate, Multiset.card_singleton]
    omega
  obtain ⟨b,⟨hb,hb1,hb2⟩,hu⟩ := block_cover (by omega) h hp1 hp2 hd' hlen
  have h3 := (Multiset.le_add_right ..).trans hb1
  have h4 := (Multiset.le_add_right ..).trans hb2
  refine ⟨b,⟨mem_through.mpr ⟨mem_blocks.mp hb,h3,h4⟩,
    mem_product.mpr ⟨mem_lev.mpr ⟨(add_le_iff h3).mp hb1,h1⟩,
      mem_lev.mpr ⟨(add_le_iff h4).mp hb2,h2⟩⟩⟩,?_⟩
  rintro c ⟨hc,hcp⟩
  obtain ⟨h5,h6,h7⟩ := mem_through.mp hc
  obtain ⟨h8,h9⟩ := mem_product.mp hcp
  exact hu c ⟨mem_blocks.mpr h5, (add_le_iff h6).mpr (mem_lev.mp h8).1,
    (add_le_iff h7).mpr (mem_lev.mp h9).1⟩

lemma slice_sum (ht : 1 ≤ t) (h : IsPerfectOddBhSet (t+1) A)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hij : (i=t ∧ j=t) ∨ (i=t-1 ∧ j=t+1)) (f : Multiset G → ℚ) :
    (∑ b ∈ slice A t x y, weight y t b * ∑ Q ∈ lev (leftPart x b) i, f Q) =
      ∑ p ∈ pairs (A.erase y) (A.erase x) i j, f p.1 := by
  have hh := sum_by_cover (slice A t x y) (pairs (A.erase y) (A.erase x) i j)
    (fun b => lev (leftPart x b) i ×ˢ lev (rightPart y b) j)
    (fun _ hb => slice_sub hb i j) (fun _ hp => slice_cover ht h hx hy hne hij hp)
    (fun p => f p.1)
  rw [← hh]
  apply sum_congr rfl
  intro b hb
  have he : weight y t b = ((lev (rightPart y b) j).card : ℚ) := by
    unfold weight
    rcases hij with ⟨_,rfl⟩|⟨_,rfl⟩
    · rfl
    · rw [card_lev_compl (show (rightPart y b).card = t+(t+1) by
        rw [(slice_right hb).1]; omega)]
  rw [he,sum_product,mul_sum]
  exact sum_congr rfl fun Q _ => by simp

lemma slice_card (ht : 1 ≤ t) (h : IsPerfectOddBhSet (t+1) A)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hij : (i=t ∧ j=t) ∨ (i=t-1 ∧ j=t+1)) :
    (∑ b ∈ slice A t x y, weight y t b * (lev (leftPart x b) i).card) =
      ((pairs (A.erase y) (A.erase x) i j).card : ℚ) := by
  simpa using slice_sum ht h hx hy hne hij (fun _ => (1:ℚ))


-- For t = 2 we need a sharper estimate on the last (pure) marker.
-- Fixing 2x+3z on one side, the single letters remaining after y on
-- the other side cannot appear in two different blocks.
lemma marked_same (P C : Multiset G) :
    marked C P.card P = if P ≤ C then 1 else 0 := by
  by_cases hp : P ≤ C
  · rw [if_pos hp, marked_eq hp le_rfl, Nat.sub_self,
      show lev (C-P) 0 = {0} by ext Q; simp [mem_lev]; rintro rfl; exact zero_le]
    exact card_singleton _
  · rw [if_neg hp,marked_zero (.inl hp)]

lemma pack_letter (h : IsPerfectOddBhSet (2+1) A) (x y z : G) :
    ∑ b ∈ (slice A 2 x y).filter (fun b => Multiset.replicate 3 z ≤ leftPart x b),
      (lev (rightPart y b) 1).card ≤ (A.erase x).card := by
  let L := (slice A 2 x y).filter (fun b => Multiset.replicate 3 z ≤ leftPart x b)
  let S := fun b : Edge G => lev (rightPart y b) 1
  have hd : (L : Set (Edge G)).PairwiseDisjoint S := by
    intro b hb c hc hne
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    obtain ⟨hB,hB1,hB2⟩ := mem_through.mp hb
    obtain ⟨hC,hC1,hC2⟩ := mem_through.mp hc
    refine Finset.disjoint_left.mpr fun {Q} hQ hQ' => hne ?_
    exact block_unique (P := twice x + Multiset.replicate 3 z) (Q := {y}+Q)
      h hB hC (by rw [Multiset.card_add,Multiset.card_add,twice,Multiset.card_replicate,
        Multiset.card_replicate,Multiset.card_singleton,(mem_lev.mp hQ).2])
      ((add_le_iff hB1).mpr hb') ((add_le_iff hB2).mpr (mem_lev.mp hQ).1)
      ((add_le_iff hC1).mpr hc') ((add_le_iff hC2).mpr (mem_lev.mp hQ').1)
  have hs : L.biUnion S ⊆ words (A.erase x) 1 := by
    intro Q hQ
    obtain ⟨b,hb,hq⟩ := mem_biUnion.mp hQ
    exact mem_words.mpr ⟨(mem_lev.mp hq).2, (slice_right (mem_filter.mp hb).1).2.mono
      (mem_lev.mp hq).1⟩
  have hc := card_le_card hs
  rwa [card_biUnion hd,card_words,Nat.add_sub_cancel,Nat.choose_one_right] at hc

lemma weighted_letter (h : IsPerfectOddBhSet (2+1) A) (x y z : G) :
    ∑ b ∈ slice A 2 x y,
      weight y 2 b * (marked (leftPart x b) 3 (Multiset.replicate 3 z) : ℚ)
    ≤ 2*((A.erase x).card:ℚ) := by
  have he (b : Edge G) : marked (leftPart x b) 3 (Multiset.replicate 3 z) =
      if Multiset.replicate 3 z ≤ leftPart x b then 1 else 0 := by
    simpa using marked_same (Multiset.replicate 3 z) (leftPart x b)
  simp_rw [he, Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pack_letter h x y z)) (by norm_num))
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro b hb
  have hl := (slice_right (mem_filter.mp hb).1).1
  have hh := lev_ratio (j := 1) (rightPart y b) (by omega)
  rw [hl,show 1+1 = (2:ℕ) by rfl] at hh
  have he' : (lev (rightPart y b) 2).card ≤ 2 * (lev (rightPart y b) 1).card := by omega
  unfold weight
  exact_mod_cast he'

lemma tail_two (h : IsPerfectOddBhSet (2+1) A) (x y : G) :
    ∑ b ∈ slice A 2 x y, weight y 2 b * totalMarks (A.erase y) (leftPart x b) 3 3 ≤
      ((A.erase y).card:ℚ)*(2*((A.erase x).card:ℚ)) := by
  unfold totalMarks
  simp_rw [mul_sum]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun z _ => weighted_letter h x y z


lemma rest_size (hX : X.card = n+1) (hR : R ∈ words Y t) :
    n+1 ≤ (rest X R).card + t := by
  rw [← hX]
  exact card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left ((Multiset.toFinset_card_le R).trans_eq (mem_words.mp hR).1) _)

lemma card_pairs_rev (X Y : Finset G) (i j : ℕ) :
    ((pairs X Y i j).card : ℚ) =
      ∑ R ∈ words Y j, ((words (rest X R) i).card:ℚ) := by
  simpa using sum_pairs_rev X Y i j (fun _ => (1:ℚ))

lemma pair_costPlus (hX : X.card = n+1) (Y : Finset G) (ht : 3 ≤ t) (hn : 5*t ≤ n) :
    ∑ p ∈ pairs X Y t t, costPlus X t p.1 ≤ rate n t * (pairs X Y t t).card := by
  rw [sum_pairs_rev,card_pairs_rev,mul_sum]
  refine sum_le_sum fun R hR => sum_costPlus ?_ ht hn (rest_size hX hR)
  exact sdiff_subset

lemma cardinal_two (hX : X.card = n+1) (hY : Y.card = n+1) (hn : 9 ≤ n) :
    ((n:ℚ)+1)*(n+2)*n*(n-1) ≤ 4*((pairs X Y 2 2).card : ℚ) := by
  have hle : ∑ _ ∈ words Y 2, ((n:ℚ)*(n-1)/2) ≤ ((pairs X Y 2 2).card : ℚ) := by
    rw [card_pairs_rev]
    apply sum_le_sum
    intro R hR
    have hs := rest_size hX hR
    have h' : (n:ℚ) ≤ (rest X R).card + (1:ℚ) := by
      exact_mod_cast (show n ≤ (rest X R).card + 1 by omega)
    rw [word2,mul_comm ((rest X R).card:ℚ)]
    have : (1:ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h0 : (0:ℚ) ≤ (n:ℚ)-1 := sub_nonneg.mpr this
    have h1 : (n:ℚ)-1 ≤ (rest X R).card := by linarith
    gcongr
  rw [sum_const,nsmul_eq_mul,word2,hY,Nat.cast_add_one] at hle
  linarith only [hle]

lemma two_scalar (n H : ℚ) (hn : 9 ≤ n) (hh : (n+1)*(n+2)*n*(n-1) ≤ 4*H) :
    2/n*H + (n+1)*(2*(n+1)) ≤ (2*(2*n-2)/(n*(n+2)))*H := by
  have hn0 : 0 < n := by linarith
  have hk : 2*(2*n-2)/(n*(n+2)) - 2/n = 2*(n-4)/(n*(n+2)) := by
    field_simp
    ring
  rw [add_comm, ← le_sub_iff_add_le, ← sub_mul, hk, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ n-4 by linarith)
  have h2 := mul_nonneg (show 0 ≤ n^2*(n+1)*(n+2) by positivity) (sub_nonneg.mpr hn)
  linarith only [h1,h2]

lemma pair_cost_two (hX : X.card = n+1) (hY : Y.card = n+1) (hn : 9 ≤ n) :
    (∑ p ∈ pairs X Y 2 2, cost X 2 p.1) + (X.card:ℚ)*(2*(Y.card:ℚ))
      ≤ rate n 2 * (pairs X Y 2 2).card := by
  have hu : ∑ p ∈ pairs X Y 2 2, cost X 2 p.1 ≤ 2/(n:ℚ) * (pairs X Y 2 2).card := by
    rw [sum_pairs_rev,card_pairs_rev,mul_sum]
    apply sum_le_sum
    intro R hR
    have hs := rest_size hX hR
    exact sum_cost_two sdiff_subset (by omega) (by omega)
  apply (add_le_add_left hu _).trans
  rw [hX,hY,Nat.cast_add_one,rate,Nat.cast_ofNat]
  exact two_scalar _ _ (by exact_mod_cast hn) (cardinal_two hX hY hn)


lemma slice_difference (ht : 1 ≤ t) (h : IsPerfectOddBhSet (t+1) A)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    ((t:ℚ)+1)*(pairs (A.erase y) (A.erase x) (t-1) (t+1)).card -
      t*(pairs (A.erase y) (A.erase x) t t).card ≤
    (∑ p ∈ pairs (A.erase y) (A.erase x) t t, cost (A.erase y) t p.1) +
      ∑ b ∈ slice A t x y, weight y t b * totalMarks (A.erase y) (leftPart x b) (t+1) (t+1) := by
  have h1 := slice_card (i := t-1) (j := t+1) ht h hx hy hne (.inr ⟨rfl,rfl⟩)
  have h2 := slice_card (i := t) (j := t) ht h hx hy hne (.inl ⟨rfl,rfl⟩)
  have h3 := slice_sum (i := t) (j := t) ht h hx hy hne (.inl ⟨rfl,rfl⟩)
    (cost (A.erase y) t)
  rw [← h1, ← h2, ← h3, mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  obtain ⟨hc,ha⟩ := slice_left hb
  rw [mul_left_comm _ (weight y t b), mul_left_comm (t:ℚ) (weight y t b),
    ← mul_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (rank_bound ha hc ht) (by unfold weight; positivity)

lemma slice_bound (ht : 2 ≤ t) (h : IsPerfectOddBhSet (t+1) A)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hX : (A.erase y).card = n+1) (hY : (A.erase x).card = n+1) (hn : (t+1)^2 ≤ n) :
    ((t:ℚ)+1)*(pairs (A.erase y) (A.erase x) (t-1) (t+1)).card -
      t*(pairs (A.erase y) (A.erase x) t t).card ≤
    rate n t * (pairs (A.erase y) (A.erase x) t t).card := by
  apply (slice_difference (by omega) h hx hy hne).trans
  rcases eq_or_lt_of_le ht with he|ht'
  · subst t
    apply (add_le_add (le_refl _) (tail_two h x y)).trans
    exact pair_cost_two hX hY (by norm_num at hn; exact hn)
  · have ht3 : 3 ≤ t := ht'
    have h5 : 5*t ≤ n := by nlinarith
    apply le_trans _ (pair_costPlus hX (A.erase x) ht3 h5)
    unfold costPlus
    rw [sum_add_distrib]
    apply add_le_add (le_refl _)
    rw [← slice_sum (i := t) (j := t) (by omega) h hx hy hne (.inl ⟨rfl,rfl⟩)
      (multMarks (A.erase y) t)]
    refine sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_left (totalMarks_tail ..) (by unfold weight; positivity)

lemma impossible (ht : 2 ≤ t) (h : IsPerfectOddBhSet (t+1) A) (hk : 4 ≤ A.card) : False := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  let n := A.card - 2
  have hn : (t+1)^2 ≤ n := by
    have hh := large_card (by omega) h hk
    unfold n
    omega
  have hxN : (A.erase y).card = n+1 := by rw [card_erase_of_mem hy]; unfold n; omega
  have hyN : (A.erase x).card = n+1 := by rw [card_erase_of_mem hx]; unfold n; omega
  have hx' : x ∈ A.erase y := mem_erase.mpr ⟨hne,hx⟩
  have hsub : (A.erase y).erase x ⊆ A.erase x := erase_subset_erase _ (erase_subset ..)
  have he : ((A.erase y).erase x).card = n := by rw [card_erase_of_mem hx', hxN]; omega
  have hlt := strict_pairs hx' hsub (notMem_erase _ _) he hyN (show 0 < t by omega)
    (by nlinarith)
  exact (not_lt_of_ge (slice_bound ht h hx hy hne hxN hyN hn)) hlt


end
end OddDesign

theorem OMA.solution : type_of% @OMA.S_perfect_odd_bh_sets_kovacevic.main := by
  classical
  intro r hr G _ _ A h
  by_contra! hk
  cases r with
  | zero => omega
  | succ t => exact OddDesign.impossible (by omega) h hk

