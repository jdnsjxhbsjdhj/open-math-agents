import OMAReductions.R_Erdos13_erdos_13_variants_general_R1_H1_R2

/-!
The intersection–union proof of Kneser's theorem follows Matt DeVos,
https://arxiv.org/abs/1303.3539. We induct on the sumset size and then
the first summand size. Enlarging the second summand by the stabilizer
costs nothing in this induction, so we can avoid a quotient argument.
-/

open Finset
open scoped Pointwise

namespace CyclicSum

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def pts (H : AddSubgroup G) : Finset G := by
  classical
  exact univ.filter (· ∈ H)

omit [DecidableEq G] in
@[simp] lemma mem_pts {H : AddSubgroup G} {x : G} : x ∈ pts H ↔ x ∈ H := by
  classical
  simp [pts]

omit [DecidableEq G] in
lemma size_pts (H : AddSubgroup G) : (pts H).card = Nat.card H := by
  have e : (pts H : Set G) = (H : Set G) := by ext; simp
  rw [← Set.ncard_coe_finset, e, ← Nat.card_coe_set_eq]
  rfl

omit [DecidableEq G] in
lemma mono_pts {J H : AddSubgroup G} (h : J ≤ H) : pts J ⊆ pts H :=
  fun _ hx => mem_pts.mpr (h (mem_pts.mp hx))

lemma expand (A : Finset G) (H : AddSubgroup G) : A ⊆ A + pts H := by
  intro x hx
  simpa using add_mem_add hx (mem_pts.mpr H.zero_mem)

abbrev stab (S : Finset G) := AddAction.stabilizer G S

omit [Fintype G] in
lemma period {S : Finset G} {t : G} :
    t ∈ stab S ↔ ∀ x ∈ S, x + t ∈ S := by
  change t +ᵥ S = S ↔ _
  constructor
  · intro h x hx
    rw [add_comm]
    exact h ▸ (add_mem_vadd_finset_iff t).mpr hx
  · intro h
    refine eq_of_subset_of_card_le ?_ (card_vadd_finset t S).ge
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_vadd_finset.mp hy
    change t + x ∈ S
    rw [add_comm]
    exact h x hx

lemma saturated (S : Finset G) : S + pts (stab S) = S :=
  Subset.antisymm (add_subset_iff.mpr fun x hx _ ht =>
    period.mp (mem_pts.mp ht) x hx) (expand _ _)

noncomputable def cos (H : AddSubgroup G) (a : G) := a +ᵥ pts H

lemma in_cos {H : AddSubgroup G} {a x : G} : x ∈ cos H a ↔ x - a ∈ H := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.mp h
    change a + y - a ∈ H
    simpa using mem_pts.mp hy
  · intro h
    exact mem_vadd_finset.mpr ⟨x - a, mem_pts.mpr h, show a + (x - a) = x by abel⟩

lemma center (H : AddSubgroup G) (a : G) : a ∈ cos H a := by
  simp [in_cos]

lemma cos_card (H : AddSubgroup G) (a : G) : (cos H a).card = (pts H).card :=
  card_vadd_finset _ _

lemma cos_sub {a : G} {A : Finset G} (ha : a ∈ A) (H : AddSubgroup G) :
    cos H a ⊆ A + pts H := vadd_finset_subset_add ha

lemma same_cos {H : AddSubgroup G} {a b x : G} (ha : x ∈ cos H a) (hb : x ∈ cos H b) :
    cos H a = cos H b := by
  ext y
  rw [in_cos, in_cos]
  rw [in_cos] at ha hb
  constructor
  · intro h
    convert H.add_mem (H.sub_mem h ha) hb using 1
    abel
  · intro h
    convert H.add_mem (H.sub_mem h hb) ha using 1
    abel

lemma dvd_expand (A : Finset G) (H : AddSubgroup G) :
    (pts H).card ∣ (A + pts H).card := by
  apply card_dvd_card_add_right
  rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hne
  exact disjoint_left.mpr fun _ ha hb => hne (same_cos ha hb)

lemma dvd_pts {J H : AddSubgroup G} (h : J ≤ H) : (pts J).card ∣ (pts H).card := by
  have he : pts H + pts J = pts H := Subset.antisymm
    (add_subset_iff.mpr fun _ hx _ hy =>
      mem_pts.mpr (H.add_mem (mem_pts.mp hx) (h (mem_pts.mp hy)))) (expand _ _)
  exact he ▸ dvd_expand (pts H) J

/-- The weak inequality at every pair with smaller sumset. -/
def Smaller (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G] (n : ℕ) : Prop :=
  ∀ P Q : Finset G, P.Nonempty → Q.Nonempty → (P + Q).card < n →
    P.card + Q.card ≤ (P + Q).card + (pts (stab (P + Q))).card

lemma enlarge {n : ℕ} (ih : Smaller G n) {P Q : Finset G}
    (hp : P.Nonempty) (hq : Q.Nonempty) (lt : (P + Q).card < n) :
    let J := stab (P + Q)
    (P + pts J).card + (Q + pts J).card ≤ (P + Q).card + (pts J).card := by
  let J := stab (P + Q)
  have e : (P + pts J) + (Q + pts J) = P + Q := by
    rw [add_add_add_comm, ← add_assoc, show P + Q + pts J = P + Q from saturated _,
      show P + Q + pts J = P + Q from saturated _]
  have h := ih _ _ (hp.mono (expand P J)) (hq.mono (expand Q J)) (by rw [e]; exact lt :
    ((P + pts J) + (Q + pts J)).card < n)
  rw [e] at h
  exact h

/-- A partial coset sum is disjoint from any periodic subset. Its own
stabilizer is a proper subgroup of the period group. -/
lemma partial_sum {H : AddSubgroup G} {C S T : Finset G} {c : G}
    (cs : C ⊆ S) (hc : H ≤ stab C) (miss : ¬ cos H c ⊆ S)
    (ts : T ⊆ S) (nt : T.Nonempty) (tc : T ⊆ cos H c) :
    Disjoint C T ∧ stab T ≤ H ∧ (pts (stab T)).card < (pts H).card := by
  have absent (x : G) (hx : x ∈ cos H c) {D : Finset G} (ds : D ⊆ S)
      (hd : H ≤ stab D) (xd : x ∈ D) : False := by
    apply miss
    rw [← same_cos (center H x) hx]
    intro y hy
    have h := period.mp (hd (in_cos.mp hy)) x xd
    exact ds (by simpa using h)
  obtain ⟨x, hx⟩ := nt
  have sub : stab T ≤ H := by
    intro j hj
    have m := H.sub_mem (in_cos.mp (tc (period.mp hj x hx))) (in_cos.mp (tc hx))
    simpa using m
  refine ⟨disjoint_left.mpr fun y hy hyt => absent y (tc hyt) cs hc hy, sub, ?_⟩
  exact card_lt_card ⟨mono_pts sub, fun h =>
      absent x (tc hx) ts (fun _ hz => mem_pts.mp (h (mem_pts.mpr hz))) hx⟩

/-- Count how much of a single coset can be covered by the expanded union. -/
lemma slice_bound {A B : Finset G} {H J : AddSubgroup G} (jh : J ≤ H)
    {a : G} (ha : a ∈ A ∪ B) :
    (pts H).card + ((A ∪ B) + pts J).card ≤
      ((A ∪ B) + pts H).card + ((A ∩ cos H a) + pts J).card +
      ((B ∩ cos H a) + pts J).card := by
  let U := A ∪ B
  have sub : (U + pts J) ∩ cos H a ⊆
      ((A ∩ cos H a) + pts J) ∪ ((B ∩ cos H a) + pts J) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    obtain ⟨y, hy, j, hj, rfl⟩ := mem_add.mp h1
    have hyc : y ∈ cos H a := by
      rw [in_cos]
      have he := H.sub_mem (in_cos.mp h2) (jh (mem_pts.mp hj))
      convert he using 1
      abel
    rcases mem_union.mp hy with h | h
    · exact mem_union_left _ (add_mem_add (mem_inter.mpr ⟨h, hyc⟩) hj)
    · exact mem_union_right _ (add_mem_add (mem_inter.mpr ⟨h, hyc⟩) hj)
  have i := (card_le_card sub).trans (card_union_le _ _)
  have u := card_le_card (union_subset (add_subset_add_left (s := U) (mono_pts jh))
    (cos_sub ha H))
  have e := card_union_add_card_inter (U + pts J) (cos H a)
  rw [cos_card] at e
  dsimp only [U] at i u e
  omega

/-- A convergent records a periodic part of the sumset with enough points
to compensate for expanding the union by its period group. -/
structure Good (S U : Finset G) (i : ℕ) (C : Finset G) (H : AddSubgroup G) : Prop where
  ne : C.Nonempty
  sub : C ⊆ S
  per : H ≤ stab C
  bound : i + (U + pts H).card ≤ C.card + (pts H).card

def Minimal (S U : Finset G) (i : ℕ) (H : AddSubgroup G) : Prop :=
  ∀ D J, Good S U i D J → (pts H).card ≤ (pts J).card

/-- Adding the sum of two slices to a minimal convergent cannot give
another convergent with a smaller group. This bounds the slice sizes. -/
lemma local_bound {S U C P Q : Finset G} {i : ℕ} {H : AddSubgroup G} {c : G}
    (ih : Smaller G S.card) (bad : S.card < i + U.card)
    (g : Good S U i C H) (m : Minimal S U i H)
    (miss : ¬ cos H c ⊆ S) (hp : P.Nonempty) (hq : Q.Nonempty)
    (ts : P + Q ⊆ S) (tc : P + Q ⊆ cos H c) :
    2 * (P.card + Q.card) + (U + pts H).card < 2 * (pts H).card + U.card ∧
    ∃ J : AddSubgroup G, J ≤ H ∧
      (U + pts H).card + (P + pts J).card + (Q + pts J).card <
        (pts H).card + (U + pts J).card := by
  obtain ⟨dis, jh, small⟩ := partial_sum g.sub g.per miss ts (hp.add hq) tc
  have ds := union_subset g.sub ts
  have count := card_le_card ds
  rw [card_union_of_disjoint dis] at count
  have pos := card_pos.mpr g.ne
  have e := enlarge ih hp hq (by omega)
  dsimp only at e
  have pr : stab (P + Q) ≤ stab (C ∪ (P + Q)) := by
    intro j hj
    apply period.mpr
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ (period.mp (g.per (jh hj)) x h)
    · exact mem_union_right _ (period.mp hj x h)
  have fail : (C ∪ (P + Q)).card + (pts (stab (P + Q))).card <
      i + (U + pts (stab (P + Q))).card := by
    by_contra! h
    exact small.not_ge (m _ _ ⟨g.ne.mono subset_union_left, ds, pr, h⟩)
  rw [card_union_of_disjoint dis] at fail
  have gb := g.bound
  have key : (U + pts H).card + (P + pts (stab (P + Q))).card +
      (Q + pts (stab (P + Q))).card <
      (pts H).card + (U + pts (stab (P + Q))).card := by omega
  refine ⟨?_, _, jh, key⟩
  have u := card_le_card (add_subset_add_left (s := U) (mono_pts jh))
  have dv := Nat.dvd_sub (dvd_pts jh)
    (dvd_add (dvd_expand P (stab (P + Q))) (dvd_expand Q (stab (P + Q))))
  have gap := Nat.le_of_dvd (by omega) dv
  have p := card_le_card (expand P (stab (P + Q)))
  have q := card_le_card (expand Q (stab (P + Q)))
  omega

lemma sum_cos {A B : Finset G} {H : AddSubgroup G} {a b : G} :
    (A ∩ cos H a) + (B ∩ cos H b) ⊆ cos H (a + b) := by
  apply add_subset_iff.mpr
  intro x hx y hy
  rw [in_cos, add_sub_add_comm]
  exact H.add_mem (in_cos.mp (mem_inter.mp hx).2) (in_cos.mp (mem_inter.mp hy).2)

/-- The two distinct cosets together account for at least this much
of the expansion of the union. -/
lemma two_cosets {A B : Finset G} {H : AddSubgroup G} {a b : G}
    (ha : a ∈ A ∪ B) (hb : b ∈ A ∪ B) (ne : cos H a ≠ cos H b) :
    2 * (pts H).card + (A ∪ B).card ≤ ((A ∪ B) + pts H).card +
      (A ∩ cos H a).card + (B ∩ cos H a).card +
      (A ∩ cos H b).card + (B ∩ cos H b).card := by
  have dis : Disjoint (cos H a) (cos H b) :=
    disjoint_left.mpr fun _ x y => ne (same_cos x y)
  have cover := card_le_card (union_subset (expand (A ∪ B) H)
    (union_subset (cos_sub ha H) (cos_sub hb H)))
  have e := card_union_add_card_inter (A ∪ B) (cos H a ∪ cos H b)
  rw [card_union_of_disjoint dis, cos_card, cos_card, inter_union_distrib_left,
    union_inter_distrib_right, union_inter_distrib_right] at e
  have i := card_union_le ((A ∩ cos H a) ∪ (B ∩ cos H a))
    ((A ∩ cos H b) ∪ (B ∩ cos H b))
  have j := card_union_le (A ∩ cos H a) (B ∩ cos H a)
  have k := card_union_le (A ∩ cos H b) (B ∩ cos H b)
  omega

lemma minimal_exists {S U : Finset G} {i : ℕ} {C : Finset G} {H : AddSubgroup G}
    (g : Good S U i C H) :
    ∃ D J, Good S U i D J ∧ Minimal S U i J := by
  classical
  have ex : ∃ n : ℕ, ∃ D J, Good S U i D J ∧ (pts J).card = n :=
    ⟨_, C, H, g, rfl⟩
  obtain ⟨D, J, h, e⟩ := Nat.find_spec ex
  refine ⟨D, J, h, ?_⟩
  intro E K k
  rw [e]
  exact Nat.find_min' ex ⟨E, K, k, rfl⟩

lemma from_good {A B C : Finset G} {H : AddSubgroup G}
    (ih : Smaller G (A + B).card)
    (initial : Good (A + B) (A ∪ B) (A ∩ B).card C H) :
    A.card + B.card ≤ (A + B).card + (pts (stab (A + B))).card := by
  obtain ⟨D, K, g, m⟩ := minimal_exists initial
  have ui := card_union_add_card_inter A B
  by_contra! fail
  have bad : (A + B).card < (A ∩ B).card + (A ∪ B).card := by omega
  have missing : ∃ a ∈ A, ∃ b ∈ B, ¬ cos K (a + b) ⊆ A + B := by
    by_contra! full
    have sub : K ≤ stab (A + B) := by
      intro k hk
      apply period.mpr
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      apply full a ha b hb
      simpa [in_cos] using hk
    have h1 := card_le_card (mono_pts sub)
    have h2 := card_le_card (expand (A ∪ B) K)
    have h3 := card_le_card g.sub
    have h4 := g.bound
    omega
  obtain ⟨a, ha, b, hb, miss⟩ := missing
  have au : a ∈ A ∪ B := mem_union_left _ ha
  have bu : b ∈ A ∪ B := mem_union_right _ hb
  have pa : (A ∩ cos K a).Nonempty := ⟨a, mem_inter.mpr ⟨ha, center _ _⟩⟩
  have qb : (B ∩ cos K b).Nonempty := ⟨b, mem_inter.mpr ⟨hb, center _ _⟩⟩
  obtain ⟨first, J, jk, strict⟩ := local_bound ih bad g m miss pa qb
    (add_subset_add inter_subset_left inter_subset_left) sum_cos
  have la := slice_bound jk au
  have lb := slice_bound jk bu
  have ne : cos K a ≠ cos K b := by
    intro e
    rw [e] at la strict
    omega
  have pb : (A ∩ cos K b).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, empty_add, card_empty] at lb
    omega
  have qa : (B ∩ cos K a).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, empty_add, card_empty] at la
    omega
  rw [add_comm a b] at miss
  have second := (local_bound ih bad g m miss pb qa
    (add_subset_add inter_subset_left inter_subset_left) sum_cos).1
  have cover := two_cosets au bu ne
  omega

/-- The intersection–union step when the sets already overlap properly. -/
lemma overlap {A B : Finset G}
    (ih : Smaller G (A + B).card)
    (inner : ∀ P Q : Finset G, P.Nonempty → Q.Nonempty →
      (P + Q).card ≤ (A + B).card → P.card < A.card →
      P.card + Q.card ≤ (P + Q).card + (pts (stab (P + Q))).card)
    (hi : (A ∩ B).Nonempty) (lt : (A ∩ B).card < A.card) :
    A.card + B.card ≤ (A + B).card + (pts (stab (A + B))).card := by
  let I := A ∩ B
  let U := A ∪ B
  have hu : U.Nonempty := hi.mono inter_subset_union
  have sub : I + U ⊆ A + B := by
    apply add_subset_iff.mpr
    intro x hx y hy
    rcases mem_union.mp hy with ha | hb
    · rw [add_comm x y]
      exact add_mem_add ha (mem_inter.mp hx).2
    · exact add_mem_add (mem_inter.mp hx).1 hb
  refine from_good ih (C := I + U) (H := stab (I + U)) ⟨hi.add hu, sub, le_rfl, ?_⟩
  have e : I + (U + pts (stab (I + U))) = I + U := by rw [← add_assoc, saturated]
  have h := inner _ _ hi (hu.mono (expand U (stab (I + U))))
    (by rw [e]; exact card_le_card sub) lt
  rw [e] at h
  exact h

/-- Unless the first summand fits inside one stabilizer coset, we can
translate the second to have a nonempty proper intersection with it. -/
lemma translate_pair {A B : Finset G} (ha : A.Nonempty)
    (fail : (A + B).card + (pts (stab (A + B))).card < A.card + B.card) :
    ∃ e : G, (A ∩ (e +ᵥ B)).Nonempty ∧ (A ∩ (e +ᵥ B)).card < A.card := by
  obtain ⟨a, h⟩ := ha
  have ex : ∃ x ∈ A, ∃ b ∈ B, b + (x - a) ∉ B := by
    by_contra! all
    have sub : A ⊆ cos (stab (A + B)) a := by
      intro x hx
      apply in_cos.mpr
      apply period.mpr
      intro y hy
      obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.mp hy
      rw [add_assoc]
      exact add_mem_add hu (all x hx b hb)
    have h1 := card_le_card sub
    rw [cos_card] at h1
    have h2 : B.card ≤ (A + B).card := card_le_card_add_left (t := B) ⟨a, h⟩
    omega
  obtain ⟨x, hx, b, hb, miss⟩ := ex
  refine ⟨a - b, ⟨a, mem_inter.mpr ⟨h, mem_vadd_finset.mpr
    ⟨b, hb, sub_add_cancel a b⟩⟩⟩, card_lt_card ⟨inter_subset_left, ?_⟩⟩
  intro sub
  obtain ⟨y, hy, ey⟩ := mem_vadd_finset.mp (mem_inter.mp (sub hx)).2
  change a - b + y = x at ey
  apply miss
  rw [← ey, show b + (a - b + y - a) = y by abel]
  exact hy

lemma kneser (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + (pts (stab (A + B))).card := by
  generalize hn : (A + B).card = n
  induction n using Nat.strong_induction_on generalizing A B with
  | h n outer =>
    have ih : Smaller G n := by
      intro P Q hp hq lt
      exact outer _ lt P Q hp hq rfl
    generalize hm : A.card = m
    induction m using Nat.strong_induction_on generalizing A B with
    | h m inner =>
      subst m n
      by_contra! fail
      obtain ⟨e, hi, lt⟩ := translate_pair ha fail
      have eq : A + (e +ᵥ B) = e +ᵥ (A + B) := add_vadd_comm _ _ _
      have ec : (A + (e +ᵥ B)).card = (A + B).card := by rw [eq, card_vadd_finset]
      have bound := overlap (A := A) (B := e +ᵥ B) (by rw [ec]; exact ih)
        (by
          intro P Q hp hq le sm
          rw [ec] at le
          rcases le.eq_or_lt with h | h
          · rw [h]
            exact inner _ sm P Q hp hq h rfl
          · exact ih P Q hp hq h) hi lt
      rw [ec, eq, card_vadd_finset] at bound
      have es : stab (e +ᵥ (A + B)) = stab (A + B) := AddAction.stabilizer_vadd_eq_right _ _
      rw [es] at bound
      exact fail.not_ge bound

end CyclicSum

open CyclicSum in
theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R2.H1 := by
  intro a q ha X Y hx hy deficit
  let _ : NeZero a := ⟨ha.ne'⟩
  let H := stab (X + Y)
  have big : q < Nat.card H := by
    have bound := kneser X Y hx hy
    rw [size_pts] at bound
    exact Nat.lt_of_add_lt_add_left (deficit.trans_le bound)
  have eq : H.index * Nat.card H = a := by
    rw [H.index_mul_card, Nat.card_eq_fintype_card, ZMod.card]
  have pos : 0 < H.index := Nat.pos_of_mul_pos_right (eq.symm ▸ ha)
  refine ⟨H.index, pos, ⟨_, eq.symm⟩, (Nat.mul_lt_mul_of_pos_left big pos).trans_eq eq, ?_⟩
  intro z hz k
  rw [sub_eq_add_neg, Nat.cast_mul, ← nsmul_eq_mul]
  exact period.mp (H.neg_mem (H.nsmul_index_mem (k : ZMod a))) z hz
