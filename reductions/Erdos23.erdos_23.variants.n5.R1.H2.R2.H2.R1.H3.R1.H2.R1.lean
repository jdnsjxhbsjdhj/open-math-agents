import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-!
Let B be an independent set of maximum size b, let R be its complement,
and write p for the sum of degrees on B, q = m - p for the internal edge
count on R. Two different averages over R are useful. Write t for degree
within R, d for total degree, and w for maximum independent-set weight.

* Summing neighborhood weights gives sum(t*d) + sum_B(d^2) at most |R|*w.
* Move the profitable vertices of each independent neighborhood in R to
  B. If all cuts fail, sum(t*(2*t-d)_+) is at most |R|*(q-26).

The second average compensates for possible negative correlation of t
and d. Combining both by an integer supporting inequality excludes b=13.
For b=12 a near-equality argument modulo 60 excludes q=28, leaving only
q=26,27 with w=m-26. The two remaining cut problems use B alone.
-/

/-- Exactly 26 edges remain on the thirteen outside vertices. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (B : Finset (Fin 25)),
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    B.card = 12 → (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 12 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∑ x ∈ B, G.degree x) + 26 = G.edgeFinset.card →
    (∀ x ∈ B, G.degree x ≤ 8) → (∃ x ∈ Bᶜ, 10 ≤ G.degree x) →
    (∀ I : Finset (Fin 25), I ⊆ Bᶜ → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) ≤ 0) →
    ∃ S : Finset (Fin 25), G.edgeFinset.card ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card

/-- Exactly 27 edges remain on the thirteen outside vertices. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (B : Finset (Fin 25)),
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    B.card = 12 → (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 12 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∑ x ∈ B, G.degree x) + 27 = G.edgeFinset.card →
    (∀ x ∈ B, G.degree x ≤ 8) → (∃ x ∈ Bᶜ, 11 ≤ G.degree x) →
    (∀ I : Finset (Fin 25), I ⊆ Bᶜ → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) ≤ 1) →
    ∃ S : Finset (Fin 25), G.edgeFinset.card ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card

lemma sum_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, card_filter,
    mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp [adj_comm]

lemma weighted_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) (f : Fin 25 → ℕ) :
    (∑ x ∈ X, ∑ y ∈ G.neighborFinset x ∩ Y, f y) =
      ∑ y ∈ Y, (G.neighborFinset y ∩ X).card * f y := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    card_filter, mem_neighborFinset, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [adj_comm, ite_mul]

lemma independent_neighbors (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v) : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y := by
  intro x hx y hy xy
  rw [mem_neighborFinset] at hx hy
  exact tf {v,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,xy⟩)

lemma all_outside (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) (x) (hx : x ∈ B) :
    G.neighborFinset x ⊆ Bᶜ := by
  intro y hy
  rw [mem_neighborFinset] at hy
  exact mem_compl.mpr fun h => bi x hx y h hy

lemma weighted_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (w : ℕ) (bound : ∀ v, (∑ x ∈ G.neighborFinset v, G.degree x) ≤ w) :
    (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card * G.degree x) +
      11 * (∑ x ∈ B, G.degree x) ≤ Bᶜ.card * w + 30 * B.card := by
  have up : (∑ x ∈ Bᶜ, ∑ y ∈ G.neighborFinset x ∩ univ, G.degree y) ≤ ∑ _x ∈ Bᶜ, w := by
    simp only [inter_univ]
    exact sum_le_sum fun x _ => bound x
  rw [weighted_flip, ← sum_add_sum_compl B, sum_const, smul_eq_mul] at up
  have low : (∑ x ∈ B, 11 * G.degree x) ≤
      ∑ x ∈ B, ((G.neighborFinset x ∩ Bᶜ).card * G.degree x + 30) := by
    refine sum_le_sum fun x hx => ?_
    rw [inter_eq_left.mpr (all_outside G B bi x hx), card_neighborFinset_eq_degree]
    rcases Nat.lt_or_ge (G.degree x) 6 with h|h
    · have h' : G.degree x ≤ 5 := by omega
      nlinarith
    · nlinarith
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm B.card] at low
  omega

lemma transfer_cut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A S : Finset (Fin 25)) (ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (good : G.edgeFinset.card ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) :
    ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) := by
  obtain ⟨P, small, win⟩ : ∃ P : Finset (Fin 25), 2 * (P \ A).card ≤ 25 - A.card ∧
      G.edgeFinset.card ≤ 25 + ∑ x ∈ P, (G.neighborFinset x ∩ Pᶜ).card := by
    by_cases h : 2 * (S \ A).card ≤ 25 - A.card
    · exact ⟨S, h, good⟩
    refine ⟨Sᶜ, ?_, ?_⟩
    · have h₁ : Aᶜ ∩ S = S \ A := by ext x; simp [and_comm]
      have h₂ : Aᶜ \ S = Sᶜ \ A := by ext x; simp [and_comm]
      have hs := card_sdiff_add_card_inter Aᶜ S
      rw [h₁, h₂, Finset.card_compl, Fintype.card_fin] at hs
      omega
    · rw [compl_compl, sum_flip G Sᶜ S]
      exact good
  let T := P \ A
  have dis : Disjoint A T := disjoint_left.mpr fun _ h hT => (mem_sdiff.mp hT).2 h
  refine ⟨T, dis, small, ?_⟩
  apply (OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1.cut_score G A T dis).mp
  have parts (U V : Finset (Fin 25)) (f : Fin 25 → ℕ) :
      (∑ x ∈ U \ V, f x) + (∑ x ∈ U ∩ V, f x) = ∑ x ∈ U, f x := by
    rw [← sum_union (disjoint_sdiff_inter U V), sdiff_union_inter]
  have outside : (∑ x ∈ T, (G.neighborFinset x ∩ Pᶜ).card) =
      (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card) +
      (∑ a ∈ A \ P, (G.neighborFinset a ∩ T).card) := by
    rw [← sum_flip G T (A \ P), ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h₁ : (G.neighborFinset x ∩ Pᶜ) \ A = G.neighborFinset x \ (A ∪ T) := by
      ext y
      simp only [T, mem_sdiff, mem_inter, mem_compl, mem_union]
      tauto
    have h₂ : (G.neighborFinset x ∩ Pᶜ) ∩ A = G.neighborFinset x ∩ (A \ P) := by
      ext y
      simp only [mem_sdiff, mem_inter, mem_compl]
      tauto
    rw [← h₁, ← h₂, card_sdiff_add_card_inter]
  let loss := fun a => min (G.neighborFinset a ∩ T).card (G.neighborFinset a \ T).card
  have left : (∑ a ∈ A \ P, (G.neighborFinset a ∩ T).card) +
      (∑ a ∈ A \ P, loss a) ≤ ∑ a ∈ A \ P, G.degree a := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    dsimp [loss]
    omega
  have right : (∑ a ∈ A ∩ P, (G.neighborFinset a ∩ Pᶜ).card) +
      (∑ a ∈ A ∩ P, loss a) ≤ ∑ a ∈ A ∩ P, G.degree a := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have eq : G.neighborFinset a ∩ Pᶜ = G.neighborFinset a \ T := by
      ext y
      by_cases hy : y ∈ G.neighborFinset a
      · have hn := fun hA : y ∈ A => ind a (mem_inter.mp ha).1 y hA (by simpa only [mem_neighborFinset] using hy)
        simp only [T, mem_inter, mem_compl, mem_sdiff]
        tauto
      · simp only [mem_inter, mem_sdiff]
        tauto
    rw [eq]
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    dsimp [loss]
    omega
  rw [← parts P A (fun x => (G.neighborFinset x ∩ Pᶜ).card), inter_comm P A, outside] at win
  change G.edgeFinset.card + (∑ a ∈ A, loss a) ≤
    25 + (∑ a ∈ A, G.degree a) + (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card)
  rw [← parts A P loss, ← parts A P (fun x => G.degree x)]
  omega

lemma moves (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (I : Finset (Fin 25)) (sub : I ⊆ Bᶜ) (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    (∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) +
      (∑ x ∈ B, G.degree x) + 26 ≤ G.edgeFinset.card := by
  let T := I.filter fun x => G.degree x < 2 * (G.neighborFinset x ∩ Bᶜ).card
  have ti : T ⊆ I := filter_subset _ _
  have dis : Disjoint B T := disjoint_left.mpr fun x hx ht => mem_compl.mp (sub (ti ht)) hx
  have old : (∑ x ∈ B, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ B).card) = ∑ x ∈ B, G.degree x := by
    rw [sum_flip G T B, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ T := by
      ext y
      have h : y ∈ G.neighborFinset x → y ∉ B := fun hy => mem_compl.mp (all_outside G B bi x hx hy)
      simp only [mem_inter, mem_compl, mem_union, mem_sdiff]
      tauto
    rw [eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have gain : (∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) +
      (∑ x ∈ T, (G.neighborFinset x ∩ B).card) =
      (∑ x ∈ T, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) := by
    have same : (∑ x ∈ T, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) =
        ∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x) := by
      refine sum_subset ti fun x hx hn => Nat.sub_eq_zero_of_le (le_of_not_gt ?_)
      exact fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    rw [← same, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x ∩ Bᶜ := by
      ext y
      have h : y ∈ G.neighborFinset x → y ∉ T :=
        fun hy ht => ind x (ti hx) y (ti ht) (by simpa only [mem_neighborFinset] using hy)
      simp only [mem_inter, mem_compl, mem_union]
      tauto
    have split := card_sdiff_add_card_inter (G.neighborFinset x) B
    have e : G.neighborFinset x \ B = G.neighborFinset x ∩ Bᶜ := by ext; simp
    rw [e, card_neighborFinset_eq_degree] at split
    rw [eq]
    have := (mem_filter.mp hx).2
    omega
  have h := bad (B ∪ T)
  rw [sum_union dis] at h
  omega

lemma balance (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) :
    (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card *
        (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) ≤
      Bᶜ.card * (G.edgeFinset.card - (∑ x ∈ B, G.degree x) - 26) := by
  rw [← weighted_flip G Bᶜ Bᶜ (fun x => 2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x),
    ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun v _ => ?_
  have h := moves G B bi bad (G.neighborFinset v ∩ Bᶜ) inter_subset_right
    (fun x hx y hy => independent_neighbors G tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
  omega

/- The arithmetic of the two neighborhood averages. Each pointwise
check is over degrees at most 13, independent of the graph. -/
set_option maxHeartbeats 1600000 in
lemma profile (R : Finset (Fin 25)) (t d : Fin 25 → ℕ) (b m p w : ℕ)
    (size : b = 12 ∨ b = 13) (order : R.card + b = 25)
    (lo : 97 ≤ m) (hi : m ≤ 99) (pw : p ≤ w) (up : w + 26 ≤ m)
    (lt : ∀ x ∈ R, t x < d x) (cap : ∀ x ∈ R, d x ≤ b)
    (ts : (∑ x ∈ R, t x) + 2 * p = 2 * m)
    (ds : (∑ x ∈ R, d x) + p = 2 * m)
    (wt : (∑ x ∈ R, t x * d x) + 11 * p ≤ R.card * w + 30 * b)
    (gain : (∑ x ∈ R, t x * (2 * t x - d x)) ≤ R.card * (m - p - 26)) :
    b = 12 ∧ w + 26 = m ∧
    ((p + 26 = m ∧ ∃ x ∈ R, 10 ≤ d x) ∨ (p + 27 = m ∧ ∃ x ∈ R, 11 ≤ d x)) := by
  let g (x) := t x * (2 * t x - d x)
  change (∑ x ∈ R, g x) ≤ _ at gain
  have line (D : ℕ) (hD : D ≤ 13) (bound : ∀ x ∈ R, d x ≤ D)
      (a z c k : ℕ) (check : ∀ i j : Fin 14, i.val < j.val → j.val ≤ D →
        a * i.val + z * j.val ≤ c + k * (i.val * j.val) + i.val * (2 * i.val - j.val)) :
      a * (∑ x ∈ R, t x) + z * (∑ x ∈ R, d x) ≤
        R.card * c + k * (∑ x ∈ R, t x * d x) + (∑ x ∈ R, g x) := by
    have h : (∑ x ∈ R, (a * t x + z * d x)) ≤
        ∑ x ∈ R, (c + k * (t x * d x) + g x) := by
      refine sum_le_sum fun x hx => ?_
      have ht := lt x hx
      have hd := bound x hx
      exact check ⟨t x, by omega⟩ ⟨d x, by omega⟩ ht hd
    simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] using h
  have twelve : b = 12 := by
    rcases size with h | h
    · exact h
    have u := line 13 le_rfl (fun x hx => (cap x hx).trans h.le) 34 10 130 3 (by decide)
    have hr : R.card = 12 := by omega
    rw [hr] at wt gain u
    omega
  have hr : R.card = 13 := by omega
  have bound : ∀ x ∈ R, d x ≤ 12 := fun x hx => (cap x hx).trans twelve.le
  rw [hr] at wt gain
  let f (x) := 120 + 3 * (t x * d x) + g x - (34 * t x + 10 * d x)
  let k (x) : ℕ := if d x = 12 then 1 else 0
  have local_bound (x) (hx : x ∈ R) :
      34 * t x + 10 * d x + f x = 120 + 3 * (t x * d x) + g x ∧
      2 * (g x + 5 * d x) ≤ 20 * t x + 120 * k x + 11 * f x ∧
      20 * t x + 120 * k x ≤ 2 * (g x + 5 * d x) + 11 * f x := by
    have ht := lt x hx
    have hd := bound x hx
    have check : ∀ i j : Fin 13, i.val < j.val →
        let u := i.val
        let v := j.val
        let G := u * (2 * u - v)
        let F := 120 + 3 * (u * v) + G - (34 * u + 10 * v)
        let K : ℕ := if v = 12 then 1 else 0
        34 * u + 10 * v + F = 120 + 3 * (u * v) + G ∧
        2 * (G + 5 * v) ≤ 20 * u + 120 * K + 11 * F ∧
        20 * u + 120 * K ≤ 2 * (G + 5 * v) + 11 * F := by decide
    exact check ⟨t x, by omega⟩ ⟨d x, by omega⟩ ht
  have eq := sum_congr (show R = R from rfl) (fun x hx => (local_bound x hx).1)
  have plus := sum_le_sum (s := R) (fun x hx => (local_bound x hx).2.1)
  have minus := sum_le_sum (s := R) (fun x hx => (local_bound x hx).2.2)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hr] at eq plus minus
  -- For q = 28 the summed slack is at most four. The last two
  -- inequalities would force a multiple of 60 strictly between 60 and 120.
  have tight : p + 26 = m ∨ p + 27 = m := by
    have slack : (∑ x ∈ R, f x) + 32 * (m - p) + 43 * m ≤ 2302 + 39 * w := by omega
    by_contra hn
    have q : p + 28 = m := by omega
    have tiny : (∑ x ∈ R, f x) ≤ 4 := by omega
    have many : 22 ≤ (∑ x ∈ R, g x) := by omega
    by_cases count : (∑ x ∈ R, k x) ≤ 1 <;> omega
  refine ⟨twelve, by omega, ?_⟩
  rcases tight with h|h
  · left
    refine ⟨h, ?_⟩
    by_contra hsmall
    push Not at hsmall
    have low : (∑ x ∈ R, d x) ≤ ∑ _x ∈ R, 9 :=
      sum_le_sum fun x hx => Nat.le_of_lt_succ (hsmall x hx)
    rw [sum_const, smul_eq_mul, hr] at low
    omega
  · right
    refine ⟨h, ?_⟩
    by_contra hsmall
    push Not at hsmall
    have u := line 10 (by decide) (fun x hx => Nat.le_of_lt_succ (hsmall x hx))
      50 20 200 5 (by decide)
    rw [hr] at u
    omega

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro one two G _ A tf cn lo hi sparse ind best _ up _ _ B bi big _ _ choices _
  let m := G.edgeFinset.card
  let w := ∑ x ∈ A, G.degree x
  let p := ∑ x ∈ B, G.degree x
  let t (x) := (G.neighborFinset x ∩ Bᶜ).card
  change w + 26 ≤ m at up
  suffices exists_cut : ∃ S : Finset (Fin 25), m ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card by
    obtain ⟨S, h⟩ := exists_cut
    exact transfer_cut G A S ind h
  by_contra fail
  have bad (S : Finset (Fin 25)) : (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ m := by
    exact Nat.le_of_not_gt fun h => fail ⟨S, by omega⟩
  have cap (v) : G.degree v ≤ B.card := by
    simpa only [card_neighborFinset_eq_degree] using big _ (independent_neighbors G tf v)
  have weight (v) : (∑ x ∈ G.neighborFinset v, G.degree x) ≤ w :=
    best _ (independent_neighbors G tf v)
  have lt (x) (hx : x ∈ Bᶜ) : t x < G.degree x := by
    have nx := mem_compl.mp hx
    have h : ∃ y ∈ B, G.Adj x y := by
      by_contra hn
      have mx : (insert x B).card ≤ B.card := by
        apply big
        intro a ha b hb ab
        rcases mem_insert.mp ha with haX | haB <;> rcases mem_insert.mp hb with hbX | hbB
        · exact ab.ne (haX.trans hbX.symm)
        · exact hn ⟨b, hbB, haX ▸ ab⟩
        · exact hn ⟨a, haB, hbX ▸ ab.symm⟩
        · exact bi a haB b hbB ab
      rw [card_insert_of_notMem nx] at mx
      omega
    obtain ⟨y,hy,xy⟩ := h
    rw [← card_neighborFinset_eq_degree]
    apply card_lt_card
    refine ⟨inter_subset_left, fun hsub => ?_⟩
    exact mem_compl.mp (mem_inter.mp (hsub (show y ∈ G.neighborFinset x by
      rw [mem_neighborFinset]
      exact xy))).2 hy
  have ts : (∑ x ∈ Bᶜ, t x) + 2 * p = 2 * m := by
    have cross : (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ B).card) = p := by
      rw [sum_flip G Bᶜ B]
      exact sum_congr rfl fun x hx => by
        rw [inter_eq_left.mpr (all_outside G B bi x hx), card_neighborFinset_eq_degree]
    have s : (∑ x ∈ Bᶜ, t x) + (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ B).card) =
        ∑ x ∈ Bᶜ, G.degree x := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have e : G.neighborFinset x ∩ Bᶜ = G.neighborFinset x \ B := by ext; simp
      unfold t
      rw [e, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
    rw [cross] at s
    have total := sum_add_sum_compl B (fun v => G.degree v)
    rw [sum_degrees_eq_twice_card_edges] at total
    change p + _ = 2 * m at total
    omega
  have ds : (∑ x ∈ Bᶜ, G.degree x) + p = 2 * m := by
    rw [add_comm, show p = ∑ x ∈ B, G.degree x from rfl, sum_add_sum_compl,
      sum_degrees_eq_twice_card_edges]
  have ord : Bᶜ.card + B.card = 25 := by
    rw [card_compl, Fintype.card_fin]
    have h := card_le_univ B
    rw [Fintype.card_fin] at h
    omega
  have sz : B.card = 12 ∨ B.card = 13 := by rcases choices with h|h <;> omega
  obtain ⟨b, tight, rem⟩ := profile Bᶜ t (fun v => G.degree v) B.card m p w sz ord lo hi
    (best B bi) up lt (fun x _ => cap x) ts ds (weighted_bound G B bi w weight)
    (balance G B bi tf bad)
  have allI (I : Finset (Fin 25)) (h : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
      I.card ≤ 12 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ m :=
    ⟨(big I h).trans b.le, (Nat.add_le_add_right (best I h) 26).trans up⟩
  have small (v) (hv : v ∈ B) : G.degree v ≤ 8 := by
    let U := B ∪ G.neighborFinset v
    have dis : Disjoint B (G.neighborFinset v) :=
      disjoint_left.mpr fun x hx h => mem_compl.mp (all_outside G B bi v hv h) hx
    have ucard : U.card = 12 + G.degree v := by
      unfold U
      rw [card_union_of_disjoint dis, b, card_neighborFinset_eq_degree]
    have cm : Uᶜ.card + U.card = 25 := by
      rw [card_compl, Fintype.card_fin]
      have h := card_le_univ U
      rw [Fintype.card_fin] at h
      omega
    have outside : (∑ x ∈ Uᶜ, G.degree x) ≤ ∑ _x ∈ Uᶜ, 12 :=
      sum_le_sum fun x _ => (cap x).trans b.le
    rw [sum_const, smul_eq_mul] at outside
    have total := sum_add_sum_compl U (fun x => G.degree x)
    rw [sum_degrees_eq_twice_card_edges] at total
    have split : (∑ x ∈ U, G.degree x) = p + ∑ x ∈ G.neighborFinset v, G.degree x :=
      sum_union dis
    rw [split] at total
    have pw : p ≤ w := best B bi
    have wt := weight v
    change _ = 2 * m at total
    omega
  apply fail
  rcases rem with ⟨eq,h⟩ | ⟨eq,h⟩
  · apply one G B tf cn lo hi sparse b bi allI eq small h
    intro I sub indep
    have u := moves G B bi bad I sub indep
    change _ + p + 26 ≤ m at u
    omega
  · apply two G B tf cn lo hi sparse b bi allI eq small h
    intro I sub indep
    have u := moves G B bi bad I sub indep
    change _ + p + 26 ≤ m at u
    omega

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1
