import OMAReductions.R_opg_switching_reconstruction_conjecture_R2_H2_R3

-- Reduction opg-switching-reconstruction-conjecture.R2.H2.R3.H2.R1 of step opg-switching-reconstruction-conjecture.R2.H2.R3.H2
-- Credit: @Falcury

namespace OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R3_H2_R1

/-
Take the parity of the degree into the common odd set. Switching changes
one parity and possibly reverses all parities. The signed sum has absolute
value one on each side of the cut. Orient the colors separately on the
two sides. After switching by the minority subset, every card map becomes
an ordinary isomorphism of fixed background graphs. Deleting any one
minority mark from this subset has become an ordinary subset deck.
-/
open OMA.S_opg_switching_reconstruction_conjecture Finset
open OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R3 (reindexZ)
open scoped Classical

variable {V : Type} [DecidableEq V]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8501cb147ce4a937ed8fcdfad3ae555c26768eda/reductions/opg-switching-reconstruction-conjecture.R2.lean#L42-L52 (via LTS Wiki)
-- Credit: @Air-crypto (switchAdj)
private theorem switchAdj {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v a b : V) :
    (switch G v).Adj a b ↔ a ≠ b ∧ (if a = v ∨ b = v then ¬ G.Adj a b else G.Adj a b) := by
  unfold switch
  rw [SimpleGraph.fromRel_adj]
  by_cases h : a = v ∨ b = v
  · have hr : b = v ∨ a = v := h.symm
    simp [h, hr, G.adj_comm]
  · have hr : ¬ (b = v ∨ a = v) := fun hh => h hh.symm
    simp [h, hr, G.adj_comm]

/-- The projective one-flip equations for the parity coloring. -/
lemma parity_switch (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (hs : ¬ Even s.card) (i x : V) :
    (1 - 2 * ((∑ y ∈ s, if (switch G i).Adj x y then (1:ℤ) else 0) % 2)) =
      (if i ∈ s then (-1:ℤ) else 1) * (if x = i then (-1:ℤ) else 1) *
        (1 - 2 * ((∑ y ∈ s, if G.Adj x y then (1:ℤ) else 0) % 2)) := by
  let f := fun y => (if (switch G i).Adj x y then (1:ℤ) else 0) -
    (if G.Adj x y then 1 else 0) - (if i = y then 1 else 0) - (if i = x then 1 else 0)
  have point (y : V) : f y % 2 = 0 := by
    by_cases h : x = y
    · subst y
      by_cases a : i = x <;> simp [f,a]
    by_cases a : x = i <;> by_cases b : y = i <;> by_cases c : G.Adj x y <;>
      simp [f,switchAdj,h,c,a,b,eq_comm (a := i)] <;> first | omega | grind
  have sm (u : Finset V) : (∑ y ∈ u, f y) % 2 = 0 := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih => rw [sum_insert ha]; have := point a; omega
  have z := sm s
  simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq] at z
  rw [Nat.even_iff] at hs
  by_cases a : i = x
  · subst i
    by_cases b : x ∈ s <;> simp [b] at z ⊢ <;> omega
  by_cases b : i ∈ s <;> simp [a,Ne.symm a,b] at z ⊢ <;> omega

variable [Fintype V]

omit [Fintype V] in
lemma both_cross (s t : Finset V) (σ : V ≃ V) (hc : s.card = t.card)
    (miss : ∃ a, ¬ (a ∈ s ↔ σ a ∈ t)) :
    ∃ a ∈ s, σ a ∉ t := by
  by_contra! h
  have ss : s.image σ ⊆ t := image_subset_iff.mpr h
  have eq := eq_of_subset_of_card_le ss (by rw [card_image_of_injective _ σ.injective,hc])
  obtain ⟨a,ha⟩ := miss
  apply ha
  rw [← eq]; simp

/-- Summing the one-flip equations inside an odd cell recovers its total,
except at the apparent singular size 2|s| = n+2. -/
lemma color_sum (s t : Finset V) (σ : V ≃ V) (e : V → V ≃ V)
    (hc : ∀ i j, j ∈ s ↔ e i j ∈ t) (r q : V → ℤ)
    (flipEq : ∀ i j, (if i ∈ s then (-1:ℤ) else 1) *
        (if j = i then (-1:ℤ) else 1) * r j =
      (if σ i ∈ t then (-1:ℤ) else 1) *
        (if e i j = σ i then (-1:ℤ) else 1) * q (e i j)) :
    (∀ i, (if i ∈ s then 2 * r i - ∑ j ∈ s, r j else ∑ j ∈ s, r j) =
      (if σ i ∈ t then 2 * q (σ i) - ∑ j ∈ t, q j else ∑ j ∈ t, q j)) ∧
    ((∑ j ∈ s, r j) = ∑ j ∈ t, q j ∨ Fintype.card V + 2 = 2 * s.card) := by
  have expand (s : Finset V) (r : V → ℤ) (i : V) :
      (∑ j ∈ s, (if i ∈ s then (-1:ℤ) else 1) *
        (if j = i then (-1:ℤ) else 1) * r j) =
        if i ∈ s then 2 * r i - ∑ j ∈ s, r j else ∑ j ∈ s, r j := by
    have term (j : V) : (if j = i then (-1:ℤ) else 1) * r j =
        r j - (if j = i then 2 * r j else 0) := by split <;> ring
    simp_rw [mul_assoc,term,← mul_sum,sum_sub_distrib,sum_ite_eq']
    split <;> ring
  have eq (i : V) : (if i ∈ s then 2 * r i - ∑ j ∈ s, r j else ∑ j ∈ s, r j) =
      (if σ i ∈ t then 2 * q (σ i) - ∑ j ∈ t, q j else ∑ j ∈ t, q j) := by
    rw [← expand,← expand]
    exact reindexZ (e i) s t (hc i) _ _ (flipEq i)
  refine ⟨eq, ?_⟩
  rcases isEmpty_or_nonempty V with h | hn
  · left; simp [Finset.eq_empty_of_isEmpty]
  obtain ⟨a⟩ := hn
  have size := card_equiv (e a) (hc a)
  have total (s : Finset V) (r : V → ℤ) :
      (∑ i, if i ∈ s then 2 * r i - ∑ j ∈ s, r j else ∑ j ∈ s, r j) =
        ((Fintype.card V:ℤ) + 2 - 2 * s.card) * ∑ j ∈ s, r j := by
    have point (i : V) : (if i ∈ s then 2 * r i - ∑ j ∈ s, r j else ∑ j ∈ s, r j) =
        (∑ j ∈ s, r j) + if i ∈ s then 2 * r i - 2 * ∑ j ∈ s, r j else 0 := by
      split <;> ring
    simp_rw [point,sum_add_distrib,← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_sub_distrib,← mul_sum,
      sum_const,card_univ,nsmul_eq_mul]
    ring
  have h := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [σ.sum_comp (fun i => if i ∈ t then 2 * q i - ∑ j ∈ t, q j else ∑ j ∈ t, q j),
    total,total,← size] at h
  by_cases z : (Fintype.card V:ℤ) + 2 - 2 * s.card = 0
  · right; omega
  exact Or.inl (mul_left_cancel₀ z h)

lemma recover_color (s t : Finset V) (σ : V ≃ V)
    (hn : 5 ≤ Fintype.card V) (r q : V → ℤ)
    (hr : ∀ i, r i = 1 ∨ r i = -1)
    (eq : ∀ i, (if i ∈ s then 2 * r i - ∑ j ∈ s, r j else ∑ j ∈ s, r j) =
      (if σ i ∈ t then 2 * q (σ i) - ∑ j ∈ t, q j else ∑ j ∈ t, q j))
    (alt : (∑ j ∈ s, r j) = ∑ j ∈ t, q j ∨ Fintype.card V + 2 = 2 * s.card)
    (eqc : ∀ i, (if i ∈ sᶜ then 2 * r i - ∑ j ∈ sᶜ, r j else ∑ j ∈ sᶜ, r j) =
      (if σ i ∈ tᶜ then 2 * q (σ i) - ∑ j ∈ tᶜ, q j else ∑ j ∈ tᶜ, q j))
    (altc : (∑ j ∈ sᶜ, r j) = ∑ j ∈ tᶜ, q j ∨ Fintype.card V + 2 = 2 * sᶜ.card)
    (miss : ∃ a ∈ s, σ a ∉ t) :
    (∑ j ∈ s, r j) = ∑ j ∈ t, q j ∧
    ((∑ j ∈ s, r j) = 1 ∨ (∑ j ∈ s, r j) = -1) := by
  have sm : (∑ j ∈ s, r j) = ∑ j ∈ t, q j := by
    by_contra bad
    have size := alt.resolve_left bad
    have count := card_add_card_compl s
    have same := altc.resolve_right (by omega)
    have all (i : V) (hi : i ∈ sᶜ) : r i = ∑ j ∈ sᶜ, r j := by
      have ha := eq i
      have hb := eqc i
      have out := mem_compl.mp hi
      by_cases c : σ i ∈ t
      · rw [if_pos hi,if_neg (by simpa using c : σ i ∉ tᶜ)] at hb
        omega
      rw [if_neg out,if_neg c] at ha
      contradiction
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < sᶜ.card by omega)
    have nz : (∑ j ∈ sᶜ, r j) ≠ 0 := by rw [← all i hi]; rcases hr i with h|h <;> omega
    have mul := sum_congr (s₁ := sᶜ) rfl all
    rw [sum_const,nsmul_eq_mul] at mul
    have : (sᶜ.card:ℤ) = 1 := mul_right_cancel₀ nz (mul.symm.trans (one_mul _).symm)
    omega
  obtain ⟨a,ha,ho⟩ := miss
  have z := eq a
  rw [if_pos ha,if_neg ho] at z
  exact ⟨sm,by rcases hr a with h|h <;> omega⟩

/-- The deletion equations are recovered by looking just at minority pivots.
A card at a minority pivot has sum three on its side. -/
lemma minority (s t : Finset V) (σ : V ≃ V) (p : V → V ≃ V)
    (hc : ∀ i j, j ∈ s ↔ p i j ∈ t) (f g : V → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hg : ∀ i, g i = 1 ∨ g i = -1)
    (fs : ∑ j ∈ s, f j = 1) (gt : ∑ j ∈ t, g j = 1)
    (fsc : ∑ j ∈ sᶜ, f j = 1) (gtc : ∑ j ∈ tᶜ, g j = 1)
    (flipEq : ∀ i j, (if i ∈ s then (-1:ℤ) else 1) *
        (if j = i then (-1:ℤ) else 1) * f j =
      (if σ i ∈ t then (-1:ℤ) else 1) *
        (if p i j = σ i then (-1:ℤ) else 1) * g (p i j)) :
    (∀ i, f i = -1 ↔ g (σ i) = -1) ∧
    ∀ i, f i = -1 → ∀ j, (j ≠ i ∧ f j = -1) ↔
      (p i j ≠ σ i ∧ g (p i j) = -1) := by
  have eq := (color_sum s t σ p hc f g flipEq).1
  have ec := (color_sum sᶜ tᶜ σ p (fun i j => by simpa using not_congr (hc i j)) f g
    (by
      intro i j
      have z := flipEq i j
      have cc (s : Finset V) (x : V) :
          (if x ∈ sᶜ then (-1:ℤ) else 1) = -(if x ∈ s then (-1:ℤ) else 1) := by
        by_cases h : x ∈ s <;> simp [h]
      rw [cc,cc,neg_mul,neg_mul,neg_mul,neg_mul,z])).1
  have align (i : V) : f i = g (σ i) ∧ (f i = -1 → (i ∈ s ↔ σ i ∈ t)) := by
    have x := hf i
    have y := hg (σ i)
    have a := eq i
    have b := ec i
    rw [fs,gt] at a
    rw [fsc,gtc] at b
    by_cases c : i ∈ s <;> by_cases d : σ i ∈ t <;> simp [c,d] at a b ⊢ <;> omega
  refine ⟨fun i => by rw [(align i).1], ?_⟩
  intro i hi j
  have z := flipEq i j
  have z' : (if j = i then (-1:ℤ) else 1) * f j =
      (if p i j = σ i then (-1:ℤ) else 1) * g (p i j) := by
    simp only [mul_assoc, (align i).2 hi] at z
    exact mul_left_cancel₀ (by split <;> decide) z
  have h := (align i).1
  by_cases a : j = i
  · subst j; simp at z' ⊢; split at z' <;> grind
  by_cases b : p i j = σ i <;> simp [a,b] at z' ⊢ <;> omega

lemma minority_size (s : Finset V) (f : V → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hs : ∑ j ∈ s, f j = 1) :
    s.card = 2 * (s ∩ (univ.filter fun i => f i = -1)).card + 1 := by
  have point (i : V) : f i = 1 - (if f i = -1 then (2:ℤ) else 0) := by
    rcases hf i with h|h <;> simp [h]
  have z : (∑ j ∈ s, f j) = ∑ j ∈ s, (1 - if f j = -1 then (2:ℤ) else 0) :=
    sum_congr rfl fun j _ => point j
  rw [sum_sub_distrib,← sum_filter] at z
  have eq : s ∩ (univ.filter fun i => f i = -1) = s.filter (fun i => f i = -1) := by
    ext; simp
  rw [eq]
  simp only [sum_const,nsmul_eq_mul] at z
  omega

omit [Fintype V] [DecidableEq V] in
lemma decode (G : SimpleGraph V) (f : V → ℤ) {x y : V} (h : x ≠ y) :
    (SimpleGraph.fromRel (fun a b => (G.Adj a b ↔ f a = f b))).Adj x y ↔
      (G.Adj x y ↔ f x = f y) := by
  rw [SimpleGraph.fromRel_adj, G.adj_comm y x, eq_comm (a := f y) (b := f x)]
  tauto

omit [Fintype V] in
lemma normalized (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) (f : V → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (a : ℤ) (ha : a ≠ 0) {x y : V} (h : x ≠ y) :
    (SimpleGraph.fromRel (fun u v => (G.Adj u v ↔ f u = f v))).Adj x y ↔
      ((switch G i).Adj x y ↔ a * (if x = i then (-1:ℤ) else 1) * f x =
        a * (if y = i then (-1:ℤ) else 1) * f y) := by
  rw [decode G f h,switchAdj,mul_assoc,mul_assoc,mul_right_inj' ha]
  have hx := hf x
  have hy := hf y
  by_cases b : x = i <;> by_cases c : y = i <;> simp [h,b,c] <;> grind

/-- A counting question for permutations between two finite sets with
two named parts. P is a coset of a permutation group. The two colorings
have one extra positive sign on each part. If they differ up to P, the
two minority sizes must have opposite parity.

Suggested proof: subtract the two orbit distributions of the minority
pairs, using a fixed element of P to identify the two copies. Deletions
on either side agree, so summing over supersets of any proper subset on
one side with the other fixed gives zero. Inclusion-exclusion shows that
the disjointness operator on k-subsets of a (2k+1)-set acts on this
difference by (-1)^k. Majority cards give the sum of the two operators,
so their signs cancel or the orbit distributions agree. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s t : Finset V)
    (P : (V ≃ V) → Prop),
    (∀ a b c, P a → P b → P c → P (a.trans (b.symm.trans c))) →
    (∀ a, P a → ∀ j, j ∈ s ↔ a j ∈ t) →
    ∀ (f g : V → ℤ), (∀ i, f i = 1 ∨ f i = -1) → (∀ i, g i = 1 ∨ g i = -1) →
    (∑ j ∈ s, f j = 1) → (∑ j ∈ t, g j = 1) →
    (∑ j ∈ sᶜ, f j = 1) → (∑ j ∈ tᶜ, g j = 1) →
    ∀ (σ : V ≃ V) (p : V → V ≃ V), (∀ i, P (p i)) →
    (∀ i j, (if i ∈ s then (-1:ℤ) else 1) *
        (if j = i then (-1:ℤ) else 1) * f j =
      (if σ i ∈ t then (-1:ℤ) else 1) *
        (if p i j = σ i then (-1:ℤ) else 1) * g (p i j)) →
    4 ∣ Fintype.card V ∨ ∃ a, P a ∧ ∀ j, f j = g (a j)

/-- Ordinary subset reconstruction under graph isomorphisms respecting
a named bipartition. Each part has one more unmarked than marked vertex.
The input for each marked point is just the same background graph with
that mark erased. The conclusion only asks for isomorphism after toggling
the pairs with exactly one endpoint marked. No preservation of the
bipartition or the marks is required in this conclusion. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K L : SimpleGraph V)
    (s t A B : Finset V), 5 ≤ Fintype.card V → 4 ∣ Fintype.card V →
    s.card = 2 * (s ∩ A).card + 1 → t.card = 2 * (t ∩ B).card + 1 →
    sᶜ.card = 2 * (sᶜ ∩ A).card + 1 → tᶜ.card = 2 * (tᶜ ∩ B).card + 1 →
    ∀ (σ : V ≃ V), (∀ i, i ∈ A ↔ σ i ∈ B) →
    (∀ i ∈ A, ∃ p : K ≃g L, (∀ j, j ∈ s ↔ p j ∈ t) ∧
      ∀ j, j ∈ A.erase i ↔ p j ∈ B.erase (σ i)) →
    ∃ a : V ≃ V, ∀ x y, x ≠ y →
      ((K.Adj x y ↔ (x ∈ A ↔ y ∈ A)) ↔ (L.Adj (a x) (a y) ↔ (a x ∈ B ↔ a y ∈ B)))

lemma cancel_two {A B C D : Prop} (h : ((A ↔ C) ↔ C) ↔ ((B ↔ D) ↔ D)) :
    B ↔ A := by tauto

lemma cancel_one {A B C : Prop} (h : (A ↔ C) ↔ (B ↔ C)) : B ↔ A := by tauto

lemma reconstruct (h₁ : H1) (h₂ : H2) (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hn : 5 ≤ Fintype.card V)
    (σ : V ≃ V) (e : ∀ i, switch G i ≃g switch H (σ i))
    (s t : Finset V) (hc : ∀ i j, j ∈ s ↔ e i j ∈ t) (f g : V → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hg : ∀ i, g i = 1 ∨ g i = -1)
    (fs : ∑ j ∈ s, f j = 1) (gt : ∑ j ∈ t, g j = 1)
    (fsc : ∑ j ∈ sᶜ, f j = 1) (gtc : ∑ j ∈ tᶜ, g j = 1)
    (flipEq : ∀ i j, (if i ∈ s then (-1:ℤ) else 1) *
        (if j = i then (-1:ℤ) else 1) * f j =
      (if σ i ∈ t then (-1:ℤ) else 1) *
        (if e i j = σ i then (-1:ℤ) else 1) * g (e i j)) :
    Nonempty (G ≃g H) := by
  let K := SimpleGraph.fromRel (fun x y => (G.Adj x y ↔ f x = f y))
  let L := SimpleGraph.fromRel (fun x y => (H.Adj x y ↔ g x = g y))
  let p := fun i => (e i).toEquiv
  let P := fun a : V ≃ V => (∀ j, j ∈ s ↔ a j ∈ t) ∧
    ∀ x y, K.Adj x y ↔ L.Adj (a x) (a y)
  have iso (i : V) : P (p i) := by
    refine ⟨hc i, ?_⟩
    intro x y
    by_cases h : x = y
    · subst y; simp
    change K.Adj x y ↔ L.Adj (e i x) (e i y)
    unfold K L
    rw [normalized G i f hf (if i ∈ s then -1 else 1) (by split <;> decide) h,
        normalized H (σ i) g hg (if σ i ∈ t then -1 else 1)
          (by split <;> decide) ((e i).injective.ne h),
        (e i).map_rel_iff, flipEq i x, flipEq i y]
  have closed (a b c : V ≃ V) (ha : P a) (hb : P b) (h : P c) :
      P (a.trans (b.symm.trans c)) := by
    constructor
    · intro j
      simp only [Equiv.trans_apply,← h.1, hb.1 (b.symm _), Equiv.apply_symm_apply,ha.1]
    · intro x y
      simp only [Equiv.trans_apply,← h.2, hb.2 (b.symm _) (b.symm _),
        Equiv.apply_symm_apply,ha.2]
  rcases h₁ V s t P closed (fun _ ha => ha.1) f g hf hg fs gt fsc gtc σ p iso flipEq with
    four | ⟨a,ha,ac⟩
  · let A := univ.filter (fun i => f i = -1)
    let B := univ.filter (fun i => g i = -1)
    obtain ⟨bij,del⟩ := minority s t σ p hc f g hf hg fs gt fsc gtc flipEq
    have deck (i : V) (hi : i ∈ A) : ∃ a : K ≃g L, (∀ j, j ∈ s ↔ a j ∈ t) ∧
        ∀ j, j ∈ A.erase i ↔ a j ∈ B.erase (σ i) := by
      refine ⟨⟨p i,fun {x y} => ((iso i).2 x y).symm⟩,hc i,?_⟩
      intro j
      change j ∈ A.erase i ↔ p i j ∈ B.erase (σ i)
      simpa [A,B] using del i (mem_filter.mp hi).2 j
    obtain ⟨a,ha⟩ := h₂ V K L s t A B hn four (minority_size s f hf fs)
      (minority_size t g hg gt) (minority_size sᶜ f hf fsc) (minority_size tᶜ g hg gtc)
      σ (by simpa [A,B] using bij) deck
    refine ⟨⟨a,?_⟩⟩
    intro x y
    by_cases h : x = y
    · subst y; simp
    have z := ha x y h
    have af : (x ∈ A ↔ y ∈ A) ↔ f x = f y := by
      simp [A]; have := hf x; have := hf y; omega
    have bg : (a x ∈ B ↔ a y ∈ B) ↔ g (a x) = g (a y) := by
      simp [B]; have := hg (a x); have := hg (a y); omega
    unfold K L at z
    rw [decode G f h,decode H g (a.injective.ne h),af,bg] at z
    exact cancel_two z
  · refine ⟨⟨a,?_⟩⟩
    intro x y
    by_cases h : x = y
    · subst y; simp
    have z := ha.2 x y
    unfold K L at z
    rw [decode G f h,decode H g (a.injective.ne h),ac,ac] at z
    exact cancel_one z

/-- The order and odd-cut assumptions alone suffice for the reduction. -/
lemma reduce_odd (h₁ : H1) (h₂ : H2) (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hn : 5 ≤ Fintype.card V)
    (σ : V ≃ V) (e : ∀ i, switch G i ≃g switch H (σ i))
    (s t : Finset V) (hc : ∀ i j, j ∈ s ↔ e i j ∈ t)
    (hs : ¬ Even s.card) (a : V) (miss : ¬ (a ∈ s ↔ σ a ∈ t)) :
    Nonempty (G ≃g H) := by
  let r := fun j => 1 - 2 * ((∑ y ∈ s, if G.Adj j y then (1:ℤ) else 0) % 2)
  let q := fun j => 1 - 2 * ((∑ y ∈ t, if H.Adj j y then (1:ℤ) else 0) % 2)
  let p := fun i => (e i).toEquiv
  have hr (j : V) : r j = 1 ∨ r j = -1 := by unfold r; omega
  have hq (j : V) : q j = 1 ∨ q j = -1 := by unfold q; omega
  have size := card_equiv (p a) (hc a)
  have sizec : sᶜ.card = tᶜ.card := by rw [card_compl,card_compl,size]
  have ht : ¬ Even t.card := by rwa [← size]
  have flipEq (i j : V) : (if i ∈ s then (-1:ℤ) else 1) *
        (if j = i then (-1:ℤ) else 1) * r j =
      (if σ i ∈ t then (-1:ℤ) else 1) *
        (if p i j = σ i then (-1:ℤ) else 1) * q (p i j) := by
    have deg : (∑ y ∈ s, if (switch G i).Adj j y then (1:ℤ) else 0) =
        ∑ y ∈ t, if (switch H (σ i)).Adj (e i j) y then (1:ℤ) else 0 := by
      refine reindexZ (e i).toEquiv s t (hc i) _ _ fun y => ?_
      simp [(e i).map_rel_iff]
    unfold r q
    rw [← parity_switch G s hs i j,← parity_switch H t ht (σ i) (p i j),deg]
    rfl
  have z₁ := color_sum s t σ p hc r q flipEq
  have z₂ := color_sum sᶜ tᶜ σ p (fun i j => by simpa [p] using not_congr (hc i j)) r q
    (by
      intro i j
      have z := flipEq i j
      have cc (s : Finset V) (x : V) :
          (if x ∈ sᶜ then (-1:ℤ) else 1) = -(if x ∈ s then (-1:ℤ) else 1) := by
        by_cases h : x ∈ s <;> simp [h]
      rw [cc,cc,neg_mul,neg_mul,neg_mul,neg_mul,z])
  obtain ⟨eq₁,pm⟩ := recover_color s t σ hn r q hr z₁.1 z₁.2 z₂.1 z₂.2
    (both_cross s t σ size ⟨a,miss⟩)
  have z₃ := z₁
  obtain ⟨eq₂,pc⟩ := recover_color sᶜ tᶜ σ hn r q hr z₂.1 z₂.2
    (by simpa only [compl_compl] using z₃.1) (by simpa only [compl_compl] using z₃.2)
    (both_cross sᶜ tᶜ σ sizec ⟨a,by simp only [mem_compl]; exact fun h => miss (not_iff_not.mp h)⟩)
  let d := ∑ j ∈ s, r j
  let b := ∑ j ∈ sᶜ, r j
  let f := fun j => (if j ∈ s then d else b) * r j
  let g := fun j => (if j ∈ t then d else b) * q j
  have dd : d * d = 1 := by change d = 1 ∨ d = -1 at pm; rcases pm with h|h <;> simp [h]
  have bb : b * b = 1 := by change b = 1 ∨ b = -1 at pc; rcases pc with h|h <;> simp [h]
  change d = 1 ∨ d = -1 at pm
  change b = 1 ∨ b = -1 at pc
  refine reconstruct h₁ h₂ G H hn σ e s t hc f g ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j
    unfold f
    split <;> rcases hr j with h|h <;> simp [h] <;> omega
  · intro j
    unfold g
    split <;> rcases hq j with h|h <;> simp [h] <;> omega
  · have z : (∑ j ∈ s, f j) = ∑ j ∈ s, d * r j :=
      sum_congr rfl fun j hj => by simp [f,hj]
    rw [z,← mul_sum]; exact dd
  · have z : (∑ j ∈ t, g j) = ∑ j ∈ t, d * q j :=
      sum_congr rfl fun j hj => by simp [g,hj]
    rw [z,← mul_sum,← eq₁]; exact dd
  · have z : (∑ j ∈ sᶜ, f j) = ∑ j ∈ sᶜ, b * r j :=
      sum_congr rfl fun j hj => by simp [f,mem_compl.mp hj]
    rw [z,← mul_sum]; exact bb
  · have z : (∑ j ∈ tᶜ, g j) = ∑ j ∈ tᶜ, b * q j :=
      sum_congr rfl fun j hj => by simp [g,mem_compl.mp hj]
    rw [z,← mul_sum,← eq₂]; exact bb
  · intro i j
    have z := congrArg (fun x : ℤ => (if j ∈ s then d else b) * x) (flipEq i j)
    change (if j ∈ s then d else b) * _ = (if j ∈ s then d else b) * _ at z
    unfold f g
    simp only [← hc i j]
    rw [mul_left_comm _ (if j ∈ s then d else b),
      mul_left_comm _ (if j ∈ s then d else b) (q (e i j))]
    exact z

theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R3.H2 := by
  intro h₁ h₂ V _ _ G H _ _ hn σ e _ _ _ _ _ hex
  obtain ⟨a,s,t,hc,miss,cut⟩ := hex
  exact reduce_odd h₁ h₂ G H hn σ e s t hc (mt (cut s t hc).mp miss) a miss

end OMA.R_opg_switching_reconstruction_conjecture_R2_H2_R3_H2_R1
