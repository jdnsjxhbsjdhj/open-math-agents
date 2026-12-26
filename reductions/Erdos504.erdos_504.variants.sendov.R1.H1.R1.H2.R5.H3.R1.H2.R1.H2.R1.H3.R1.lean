import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1
import Mathlib

/-
Take a smallest family of opposite pairs with fewer neighboring empty classes than pairs.
A class neighbors a pair if at least two class cells belong to the pair's two cells
or their successors. A minimal family has one more pair than its neighboring empty
classes. The first three steps address families with one or two pairs.

For larger families, retain one point per occupied neighboring class and both points
of every opposite pair. After any pair is removed, Hall's theorem matches the other
pairs to distinct neighboring empty classes. Each neighboring empty class has at
least two pair neighbors. The last step uses the retained points and these matchings.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1

private abbrev Class := Bool × Finset ℕ
private abbrev Kn (n : ℕ) := 2 * n - 1

private abbrev Near (q : Finset ℕ) (c : Class) : Prop :=
  1 < (c.2 ∩ (q ∪ q.image (· + 1))).card

private abbrev LegalClass (n : ℕ) (c : Class) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < n - 1 ∧ c.2 = {i, j, k}

private abbrev Quiet (n : ℕ) (E : Finset Class) (P : Finset (Finset ℕ)) :=
  {c : Class // LegalClass n c ∧ c ∉ E ∧ ∃ q ∈ P, Near q c}

private abbrev Vertex (n : ℕ) (E : Finset Class) (P : Finset (Finset ℕ)) :=
  Quiet n E P ⊕ (Bool × ↥P)

private abbrev Sig (s : Bool) (C : Finset ℕ) (m : ℕ) : Bool :=
  s ^^ decide (Odd (C.filter (fun i => i < m)).card)

private abbrev Word (n : ℕ) (f : ℕ → Bool) (s : Bool) (i j k : ℕ) : Prop :=
  f 0 = s ∧ ∀ m ≤ n - 1,
    f (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))

private abbrev Opp (n : ℕ) (f g : ℕ → Bool) (i j : ℕ) : Prop :=
  f 0 = true ∧ f 1 = false ∧ g 0 = false ∧ g 1 = true ∧
    ∀ m ≤ n - 2, f (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
      g (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))

private abbrev Good {V : Type*} (K : ℕ) (d : V → V → ℕ) (b : V → ℕ → Bool) : Prop :=
  (∀ x y, x ≠ y → d x y < 2 * K) ∧
  (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) ∧
  (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
    let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
    let u := turn (d x y) (d y z)
    let v := turn (d y z) (d z x)
    let w := turn (d z x) (d x y)
    (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
    (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) ∧
  (∀ x t, b x (t + K) = !(b x t)) ∧
  (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
  (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
  (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3)

private abbrev QuietSig {n E P} (b : Vertex n E P → ℕ → Bool) : Prop :=
  ∀ c : Quiet n E P, b (.inl c) 0 = c.1.1 ∧
    ∀ m ≤ n - 1, b (.inl c) (2 * m + 1) = Sig c.1.1 c.1.2 m

private abbrev MovingSig {n E P} (b : Vertex n E P → ℕ → Bool) : Prop :=
  ∀ c : Bool × ↥P, b (.inr c) 0 = c.1 ∧ b (.inr c) 1 = !c.1 ∧
    ∀ m ≤ n - 2, b (.inr c) (2 * m + 2) = Sig (!c.1) c.2.1 m

def H1 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    ∀ i, i + 1 < n - 2 →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      i ≤ u → v ≤ i + 2 → ∃ x, W x s u v k) →
    ∀ x y, ¬ (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (i + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (i + 1 < m)))

def H2 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    ∀ i j, i + 1 < j → j < n - 2 →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ∃ x, W x s u v k) →
    ∀ x y, ¬ (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))

def H3 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) := Word n (b p) s u v k
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    ∀ i j i' j', i < j → j < n - 2 → i' < j' → j' < n - 2 → (i, j) ≠ (i', j') →
    let near (i j u v : ℕ) : Prop := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ (s₀ : Bool) (u₀ v₀ w₀ : ℕ), u₀ < v₀ → v₀ < w₀ → w₀ < n - 1 → (∀ x, ¬ W x s₀ u₀ v₀ w₀) →
    (near i j u₀ v₀ ∨ near i j u₀ w₀ ∨ near i j v₀ w₀) → (near i' j' u₀ v₀ ∨ near i' j' u₀ w₀ ∨ near i' j' v₀ w₀) →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → (near i j u v ∨ near i' j' u v) →
      ¬ (s = s₀ ∧ ({u, v, k} : Finset ℕ) = {u₀, v₀, w₀}) → ∃ x, W x s u v k) →
    ∀ x y x' y', Opp n (b x) (b y) i j → ¬ Opp n (b x') (b y') i' j'

def H4 : Prop :=
  ∀ {n : ℕ}, 10 ≤ n →
    (∀ m M, 9 ≤ m → m < n → 2 * (m - 1).choose 3 + (m - 2).choose 2 < M →
      ∀ (d : Fin M → Fin M → ℕ) b, ¬ Good (Kn m) d b) →
    ∀ (E : Finset Class) (P : Finset (Finset ℕ)), 2 < P.card → P.card = E.card + 1 →
    Kn n * P.card ≤ (n - 2) * (n - 3) + 3 → P ⊆ (Finset.range (n - 2)).powersetCard 2 →
    (∀ c ∈ E, LegalClass n c ∧ ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ Near q c ∧ Near r c) →
    (∀ q ∈ P, ∃ f : ↥(P.erase q) → Class, Function.Injective f ∧
      ∀ p, f p ∈ E ∧ Near p.1 (f p)) →
    ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
      Good (Kn n) d b → QuietSig b → MovingSig b → False

section

private noncomputable def neighbors {α β : Type*} (E : Finset β) (rel : α → β → Prop)
    (P : Finset α) : Finset β := by
  classical
  exact E.filter (fun e => ∃ q ∈ P, rel q e)

private lemma mem_neighbors {α β : Type*} {E : Finset β} {rel : α → β → Prop}
    {P : Finset α} {e : β} :
    e ∈ neighbors E rel P ↔ e ∈ E ∧ ∃ q ∈ P, rel q e := by
  classical
  unfold neighbors
  exact Finset.mem_filter

private lemma neighbors_mono {α β : Type*} {E : Finset β} {rel : α → β → Prop}
    {A B : Finset α} (h : A ⊆ B) : neighbors E rel A ⊆ neighbors E rel B := by
  intro e he
  obtain ⟨hE, q, hq, hr⟩ := mem_neighbors.mp he
  exact mem_neighbors.mpr ⟨hE, q, h hq, hr⟩

private theorem hall_core {α β : Type*} (Q : Finset α) (E : Finset β)
    (rel : α → β → Prop) (hlt : E.card < Q.card) :
    ∃ P ⊆ Q, P.card = (neighbors E rel P).card + 1 ∧
      ∀ A ⊂ P, A.card ≤ (neighbors E rel A).card := by
  classical
  have hq : (neighbors E rel Q).card < Q.card := by
    exact lt_of_le_of_lt (Finset.card_le_card fun _ h => (mem_neighbors.mp h).1) hlt
  let S := Q.powerset.filter fun P => (neighbors E rel P).card < P.card
  obtain ⟨P, hp, hm⟩ := Finset.exists_min_image S Finset.card
    ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self Q, hq⟩⟩
  obtain ⟨hpq, hpc⟩ := Finset.mem_filter.mp hp
  have hsub := Finset.mem_powerset.mp hpq
  have hs : ∀ A ⊂ P, A.card ≤ (neighbors E rel A).card := by
    intro A hap
    by_contra hn
    have hsmall := hm A (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hap.subset.trans hsub), by omega⟩)
    have hcard := Finset.card_lt_card hap
    omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hbound := hs (P.erase q) (Finset.erase_ssubset hq)
  have hmono := Finset.card_le_card (neighbors_mono (E := E) (rel := rel) (Finset.erase_subset q P))
  rw [Finset.card_erase_of_mem hq] at hbound
  exact ⟨P, hsub, by omega, hs⟩

private lemma erase_neighbors {α β : Type*} [DecidableEq α]
    {P : Finset α} {E : Finset β} {rel : α → β → Prop}
    (hcard : P.card = (neighbors E rel P).card + 1)
    (hall : ∀ A ⊂ P, A.card ≤ (neighbors E rel A).card) {q : α} (hq : q ∈ P) :
    neighbors E rel (P.erase q) = neighbors E rel P := by
  apply Finset.eq_of_subset_of_card_le (neighbors_mono (Finset.erase_subset q P))
  have h := hall (P.erase q) (Finset.erase_ssubset hq)
  rw [Finset.card_erase_of_mem hq, hcard, Nat.add_sub_cancel] at h
  exact h

private lemma matching_after_erase {α β : Type*} [DecidableEq α] [DecidableEq β]
    {P : Finset α} {E : Finset β} {rel : α → β → Prop}
    (hall : ∀ A ⊂ P, A.card ≤ (neighbors E rel A).card) {q : α} (hq : q ∈ P) :
    ∃ f : (↥(P.erase q)) → β, Function.Injective f ∧ ∀ p, f p ∈ E ∧ rel p.1 (f p) := by
  classical
  let t : (↥(P.erase q)) → Finset β := fun p => E.filter (rel p.1)
  have hh : ∀ S : Finset (↥(P.erase q)), S.card ≤ (S.biUnion t).card := by
    intro S
    let U : Finset α := S.image Subtype.val
    have hu : U ⊂ P := by
      refine (Finset.ssubset_iff_subset_ne).mpr ⟨?_, ?_⟩
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.erase_subset q P p.property
      · intro h
        obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (show q ∈ U from h ▸ hq)
        exact (Finset.mem_erase.mp p.property).1 he
    have himage : U.card = S.card :=
      Finset.card_image_of_injOn Subtype.val_injective.injOn
    have hset : S.biUnion t = neighbors E rel U := by
      ext e
      simp only [Finset.mem_biUnion, t, Finset.mem_filter, mem_neighbors, U]
      constructor
      · rintro ⟨p, hp, he, hrel⟩
        exact ⟨he, p.1, Finset.mem_image_of_mem _ hp, hrel⟩
      · rintro ⟨he, x, hx, hrel⟩
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨p, hp, he, hrel⟩
    rw [hset, ← himage]
    exact hall U hu
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hh
  exact ⟨f, hinj, fun p => Finset.mem_filter.mp (hf p)⟩


private lemma sig_step (s : Bool) (C : Finset ℕ) (m : ℕ) :
    (s ^^ decide (Odd (C.filter (fun i => i < m)).card)) ≠
      (s ^^ decide (Odd (C.filter (fun i => i < m + 1)).card)) ↔ m ∈ C := by
  by_cases hm : m ∈ C
  · have he : C.filter (fun i => i < m + 1) = insert m (C.filter (fun i => i < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro hi
        by_cases h : i = m
        · exact Or.inl h
        · exact Or.inr ⟨hi.1, by omega⟩
      · rintro (rfl | ⟨hi, hlt⟩)
        · exact ⟨hm, by omega⟩
        · exact ⟨hi, by omega⟩
    rw [he, Finset.card_insert_of_notMem (by simp)]
    simp only [Nat.odd_add_one, decide_not]
    cases s <;> cases decide (Odd (C.filter (fun i => i < m)).card) <;> simp [hm]
  · have he : C.filter (fun i => i < m + 1) = C.filter (fun i => i < m) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro hi
        have h : i ≠ m := fun h => hm (h ▸ hi.1)
        exact ⟨hi.1, by omega⟩
      · exact fun hi => ⟨hi.1, by omega⟩
    rw [he]
    simp [hm]

private lemma decode {L : ℕ} {C D : Finset ℕ} {s r : Bool}
    (hc : C ⊆ Finset.range L) (hd : D ⊆ Finset.range L)
    (h : ∀ m ≤ L, (s ^^ decide (Odd (C.filter (fun i => i < m)).card)) =
      (r ^^ decide (Odd (D.filter (fun i => i < m)).card))) : C = D := by
  ext m
  by_cases hm : m < L
  · rw [← sig_step s C m, ← sig_step r D m, h m hm.le, h (m + 1) (by omega)]
  · exact iff_of_false (fun hx => hm (Finset.mem_range.mp (hc hx)))
      (fun hx => hm (Finset.mem_range.mp (hd hx)))

private lemma sig_insert {C : Finset ℕ} {i : ℕ} (hi : i ∉ C) (m : ℕ) :
    decide (Odd ((insert i C).filter (fun k => k < m)).card) =
      (decide (i < m) ^^ decide (Odd (C.filter (fun k => k < m)).card)) := by
  by_cases h : i < m
  · have he : i ∉ C.filter (fun k => k < m) := fun hh => hi (Finset.mem_filter.mp hh).1
    rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem he]
    simp only [Nat.odd_add_one, decide_not]
    simp [h]
  · rw [Finset.filter_insert, if_neg h]
    simp [h]

private lemma sig_pair {i j : ℕ} (h : i < j) (m : ℕ) :
    decide (Odd (({i, j} : Finset ℕ).filter (fun k => k < m)).card) =
      (decide (i < m) ^^ decide (j < m)) := by
  rw [sig_insert (by simpa using h.ne)]
  by_cases hj : j < m <;> simp [Finset.filter_singleton, hj]

private lemma sig_triple {i j k : ℕ} (hij : i < j) (hjk : j < k) (m : ℕ) :
    decide (Odd (({i, j, k} : Finset ℕ).filter (fun t => t < m)).card) =
      (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))) := by
  rw [sig_insert (by simp [hij.ne, (hij.trans hjk).ne]), sig_pair hjk]


private lemma good_restrict {V W : Type*} {K : ℕ} {d : V → V → ℕ} {b : V → ℕ → Bool}
    (h : Good K d b) (f : W ↪ V) : Good K (fun x y => d (f x) (f y)) (fun x => b (f x)) := by
  obtain ⟨bd, rev, tri, anti, isl, fit, gr⟩ := h
  exact ⟨fun _ _ h => bd _ _ (f.injective.ne h), fun _ _ h => rev _ _ (f.injective.ne h),
    fun _ _ _ h₁ h₂ h₃ => tri _ _ _ (f.injective.ne h₁) (f.injective.ne h₂) (f.injective.ne h₃),
    fun _ t => anti _ t, fun _ t => isl _ t, fun _ _ h => fit _ _ (f.injective.ne h),
    fun _ => gr _⟩

private lemma two_cells {n : ℕ} {q : Finset ℕ} (h : q ∈ (Finset.range (n - 2)).powersetCard 2) :
    ∃ i j, i < j ∧ j < n - 2 ∧ q = {i, j} := by
  rw [Finset.mem_powersetCard] at h
  obtain ⟨a, c, hne, rfl⟩ := Finset.card_eq_two.mp h.2
  have ha := Finset.mem_range.mp (h.1 (Finset.mem_insert_self a _))
  have hc := Finset.mem_range.mp (h.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
  rcases Nat.lt_or_gt_of_ne hne with g | g
  · exact ⟨a, c, g, hc, rfl⟩
  · exact ⟨c, a, g, ha, Finset.pair_comm a c⟩

private lemma select {n N : ℕ} {b : Fin N → ℕ → Bool}
    {E : Finset Class} {P : Finset (Finset ℕ)} (hP : P ⊆ (Finset.range (n - 2)).powersetCard 2)
    (full : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → (s, ({i, j, k} : Finset ℕ)) ∉ E →
      (∃ q ∈ P, Near q (s, {i, j, k})) → ∃ x, Word n (b x) s i j k)
    (pair : ∀ i j, i < j → ({i, j} : Finset ℕ) ∈ P → ∃ x y, Opp n (b x) (b y) i j) :
    ∃ f : Vertex n E P ↪ Fin N, QuietSig (fun x => b (f x)) ∧ MovingSig (fun x => b (f x)) := by
  classical
  have hquiet (c : Quiet n E P) :
      ∃ x, b x 0 = c.1.1 ∧ ∀ m ≤ n - 1, b x (2 * m + 1) = Sig c.1.1 c.1.2 m := by
    obtain ⟨⟨i, j, k, hij, hjk, hk, hc⟩, he, hnear⟩ := c.2
    obtain ⟨x, xs, hx⟩ := full c.1.1 i j k hij hjk hk (by
      rw [← hc]
      exact he) (by rw [← hc]; exact hnear)
    exact ⟨x, xs, fun m hm => by rw [hc, Sig, sig_triple hij hjk]; exact hx m hm⟩
  have hmove (c : Bool × ↥P) : ∃ x, b x 0 = c.1 ∧ b x 1 = !c.1 ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = Sig (!c.1) c.2.1 m := by
    obtain ⟨i, j, hij, hj, hc⟩ := two_cells (hP c.2.2)
    have hp : ({i, j} : Finset ℕ) ∈ P := hc ▸ c.2.2
    obtain ⟨x, y, x0, x1, y0, y1, hxy⟩ := pair i j hij hp
    rcases c with ⟨s, c⟩
    have hc' : c.1 = ({i, j} : Finset ℕ) := hc
    cases s
    · exact ⟨y, y0, y1, fun m hm => by
        simpa [Sig, hc', sig_pair hij] using (hxy m hm).2⟩
    · exact ⟨x, x0, x1, fun m hm => by
        simpa [Sig, hc', sig_pair hij] using (hxy m hm).1⟩
  choose f hf using hquiet
  choose g hg using hmove
  have qsub (c : Quiet n E P) : c.1.2 ⊆ Finset.range (n - 1) := by
    obtain ⟨i, j, k, hij, hjk, hk, hc⟩ := c.2.1
    rw [hc]
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at ht ⊢
    omega
  have b01 (c : Quiet n E P) : b (f c) 0 = b (f c) 1 := by
    rw [(hf c).1]
    simpa [Sig] using ((hf c).2 0 (Nat.zero_le _)).symm
  have disj (c : Quiet n E P) (p : Bool × ↥P) : f c ≠ g p := by
    intro he
    have h := b01 c
    rw [he, (hg p).1, (hg p).2.1] at h
    exact Bool.self_ne_not _ h
  let e : Vertex n E P → Fin N := Sum.elim f g
  have injective : Function.Injective e := by
    intro c q he
    rcases c with c | c <;> rcases q with q | q
    · change f c = f q at he
      have hs : c.1.1 = q.1.1 := by rw [← (hf c).1, he, (hf q).1]
      have ht : c.1.2 = q.1.2 := decode (s := c.1.1) (r := q.1.1) (qsub c) (qsub q) (fun m hm => by
        exact ((hf c).2 m hm).symm.trans ((congrArg (fun x => b x (2 * m + 1)) he).trans ((hf q).2 m hm)))
      exact congrArg Sum.inl (Subtype.ext (Prod.ext hs ht))
    · exact False.elim (disj c q he)
    · exact False.elim (disj q c he.symm)
    · change g c = g q at he
      have hs : c.1 = q.1 := by rw [← (hg c).1, he, (hg q).1]
      have ht : c.2.1 = q.2.1 :=
        decode (s := !c.1) (r := !q.1) (Finset.mem_powersetCard.mp (hP c.2.2)).1
          (Finset.mem_powersetCard.mp (hP q.2.2)).1 (fun m hm => by
            exact ((hg c).2.2 m hm).symm.trans
              ((congrArg (fun x => b x (2 * m + 2)) he).trans ((hg q).2.2 m hm)))
      exact congrArg Sum.inr (Prod.ext hs (Subtype.ext ht))
  exact ⟨⟨e, injective⟩, hf, hg⟩

/-- The three cells of a class may come in any order. -/
lemma sup {n N : ℕ} {b : Fin N → ℕ → Bool} {E : Finset (Bool × Finset ℕ)}
    (full : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → (s, ({i, j, k} : Finset ℕ)) ∉ E →
      ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
        b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))))
    (s : Bool) {u v k : ℕ} (huv : u < v) (hv : v < n - 1) (hk : k < n - 1) (h1 : k ≠ u) (h2 : k ≠ v)
    (hE : (s, ({u, v, k} : Finset ℕ)) ∉ E) :
    ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))) := by
  rcases Nat.lt_or_gt_of_ne h1 with c | c
  · have e : ({k, u, v} : Finset ℕ) = {u, v, k} := by ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨x, hx, h⟩ := full s k u v c huv hv (by rw [e]; exact hE)
    refine ⟨x, hx, fun m hm => ?_⟩
    rw [h m hm]
    cases decide (u < m) <;> cases decide (v < m) <;> cases decide (k < m) <;> cases s <;> rfl
  · rcases Nat.lt_or_gt_of_ne h2 with c' | c'
    · have e : ({u, k, v} : Finset ℕ) = {u, v, k} := by ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨x, hx, h⟩ := full s u k v c c' hv (by rw [e]; exact hE)
      refine ⟨x, hx, fun m hm => ?_⟩
      rw [h m hm]
      cases decide (u < m) <;> cases decide (v < m) <;> cases decide (k < m) <;> cases s <;> rfl
    · exact full s u v k huv c' hk hE

/-- Two cells of a class in the window of a pair. -/
lemma near_of {i j u v k : ℕ} (huv : u < v) (h : ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}) :
    1 < (({u, v, k} : Finset ℕ) ∩ (({i, j} : Finset ℕ) ∪ ({i, j} : Finset ℕ).image (· + 1))).card := by
  have h2 : ({u, v} : Finset ℕ) ⊆ ({u, v, k} : Finset ℕ) ∩ (({i, j} : Finset ℕ) ∪ ({i, j} : Finset ℕ).image (· + 1)) := by
    intro a ha
    have h3 := h ha
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
      exists_eq_or_imp, exists_eq_left] at ha h3 ⊢
    constructor <;> omega
  have := Finset.card_le_card h2
  rw [Finset.card_pair huv.ne] at this
  omega

/-- The converse, for a class with cells in increasing order. -/
lemma of_near {i j u v k : ℕ}
    (h : 1 < (({u, v, k} : Finset ℕ) ∩ (({i, j} : Finset ℕ) ∪ ({i, j} : Finset ℕ).image (· + 1))).card) :
    ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} ∨ ({u, k} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} ∨
      ({v, k} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} := by
  obtain ⟨a, ha, c, hc, hne⟩ := Finset.one_lt_card.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
    exists_eq_or_imp, exists_eq_left, Finset.insert_subset_iff, Finset.singleton_subset_iff] at ha hc ⊢
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 h4 n N hn IH d b hcfg E₀ Q _ hEQ hB full₀ hQ hpair
  let emp : Bool × Finset ℕ → Prop := fun c => ∃ i j k, i < j ∧ j < k ∧ k < n - 1 ∧ c.2 = {i, j, k} ∧
    ∀ x, ¬ (b x 0 = c.1 ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (c.1 ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))))
  have sub : ∀ c, emp c → c ∈ E₀ := by
    rintro ⟨s, C⟩ ⟨i, j, k, a1, a2, a3, a4, a5⟩
    by_contra hc
    simp only at a4 a5
    subst a4
    obtain ⟨x, hx⟩ := full₀ s i j k a1 a2 a3 hc
    exact a5 x hx
  obtain ⟨E, hE⟩ : ∃ E : Finset (Bool × Finset ℕ), ∀ c, c ∈ E ↔ emp c :=
    ⟨E₀.filter emp, fun c => by rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨sub c h, h⟩⟩⟩
  have hle : E.card ≤ E₀.card := Finset.card_le_card (fun c hc => sub c ((hE c).mp hc))
  have hEQ' : E.card < Q.card := lt_of_le_of_lt hle hEQ
  have hB' : (2 * n - 1) * (E.card + 1) ≤ (n - 2) * (n - 3) + 3 :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hB
  have full : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → (s, ({i, j, k} : Finset ℕ)) ∉ E →
      ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
        b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))) := by
    intro s i j k a1 a2 a3 hc
    by_contra hx
    exact hc ((hE _).mpr ⟨i, j, k, a1, a2, a3, rfl, fun x hx' => hx ⟨x, hx'⟩⟩)
  let near := neighbors E Near
  have near_mem : ∀ P c, c ∈ near P ↔ c ∈ E ∧ ∃ q ∈ P, Near q c := by
    intro P c
    exact mem_neighbors
  have near_mono : ∀ R P, R ⊆ P → near R ⊆ near P :=
    fun _ _ h => neighbors_mono h
  obtain ⟨P, hPQ, hcard, hall⟩ := hall_core Q E Near hEQ'
  change P.card = (near P).card + 1 at hcard
  have good : Good (Kn n) d b := hcfg
  obtain ⟨bd, rev, tri, anti, isl, fit, gr⟩ := hcfg
  rcases (show P.card = 1 ∨ P.card = 2 ∨ 2 < P.card by omega) with c | c | c
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp c
    have hq : q ∈ Q := hPQ (Finset.mem_singleton_self q)
    obtain ⟨i, j, hij, hj, rfl⟩ := two_cells (hQ hq)
    have h0 : near {({i, j} : Finset ℕ)} = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨x, y, hxy⟩ := hpair i j hij hq
    have loc : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
        ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} → ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
          b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))) := by
      intro s u v k g1 g2 g3 g4 g5 g6
      refine sup full s g1 g2 g3 g4 g5 (fun hc => ?_)
      have : (s, ({u, v, k} : Finset ℕ)) ∈ near {({i, j} : Finset ℕ)} :=
        (near_mem _ _).mpr ⟨hc, _, Finset.mem_singleton_self _, near_of g1 g6⟩
      rw [h0] at this
      exact absurd this (Finset.notMem_empty _)
    rcases Nat.lt_or_ge (i + 1) j with g | g
    · refine h2 hn d b bd rev tri anti isl fit gr i j g hj ?_ x y hxy
      intro s u v k g1 g2 g3 g4 g5 g6 g7
      refine loc s u v k g1 g2 g3 g4 g5 ?_
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨g6, g7⟩
    · obtain rfl : j = i + 1 := by omega
      refine h1 hn d b bd rev tri anti isl fit gr i hj ?_ x y hxy
      intro s u v k g1 g2 g3 g4 g5 g6 g7
      refine loc s u v k g1 g2 g3 g4 g5 ?_
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton]
      omega
  · obtain ⟨q, r, hqr, rfl⟩ := Finset.card_eq_two.mp c
    have hq : q ∈ Q := hPQ (Finset.mem_insert_self q _)
    have hr : r ∈ Q := hPQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
    obtain ⟨M, hM⟩ : ∃ M, near {q, r} = {M} := Finset.card_eq_one.mp (by omega)
    have one : ∀ p, p ∈ ({q, r} : Finset (Finset ℕ)) → M ∈ near {p} := by
      intro p hp
      have hss : ({p} : Finset (Finset ℕ)) ⊂ {q, r} :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hp, fun h => by
          have := congrArg Finset.card h
          rw [Finset.card_singleton, c] at this
          omega⟩
      have a1 := hall {p} hss
      rw [Finset.card_singleton] at a1
      change 1 ≤ (near {p}).card at a1
      obtain ⟨M', hM'⟩ := Finset.card_pos.mp (show 0 < (near {p}).card by omega)
      have := near_mono _ _ hss.subset hM'
      rw [hM, Finset.mem_singleton] at this
      exact this ▸ hM'
    have m1 := (near_mem _ _).mp (one q (Finset.mem_insert_self q _))
    have m2 := (near_mem _ _).mp (one r (Finset.mem_insert_of_mem (Finset.mem_singleton_self r)))
    obtain ⟨i, j, hij, hj, rfl⟩ := two_cells (hQ hq)
    obtain ⟨i', j', hij', hj', rfl⟩ := two_cells (hQ hr)
    obtain ⟨x, y, hxy⟩ := hpair i j hij hq
    obtain ⟨x', y', hxy'⟩ := hpair i' j' hij' hr
    obtain ⟨u₀, v₀, w₀, e1, e2, e3, e4, e5⟩ := (hE M).mp m1.1
    obtain ⟨-, q1, hq1, n1⟩ := m1
    obtain ⟨-, q2, hq2, n2⟩ := m2
    rw [Finset.mem_singleton] at hq1 hq2
    subst hq1 hq2
    change 1 < (M.2 ∩ (({i, j} : Finset ℕ) ∪ ({i, j} : Finset ℕ).image (· + 1))).card at n1
    change 1 < (M.2 ∩ (({i', j'} : Finset ℕ) ∪ ({i', j'} : Finset ℕ).image (· + 1))).card at n2
    rw [e4] at n1 n2
    refine h3 hn d b bd rev tri anti isl fit gr i j i' j' hij hj hij' hj' ?_ M.1 u₀ v₀ w₀ e1 e2 e3 e5
      (of_near n1) (of_near n2) ?_ x y x' y' hxy hxy'
    · intro h
      rw [Prod.mk.injEq] at h
      exact hqr (by rw [h.1, h.2])
    · intro s u v k g1 g2 g3 g4 g5 g6 g7
      refine sup full s g1 g2 g3 g4 g5 (fun hc => g7 ?_)
      have : (s, ({u, v, k} : Finset ℕ)) ∈ near {({i, j} : Finset ℕ), {i', j'}} := by
        refine (near_mem _ _).mpr ⟨hc, ?_⟩
        rcases g6 with g | g
        · exact ⟨_, Finset.mem_insert_self _ _, near_of g1 g⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), near_of g1 g⟩
      rw [hM, Finset.mem_singleton] at this
      rw [← this] at e4 ⊢
      exact ⟨rfl, e4⟩
  · have hPP := hPQ.trans hQ
    have hEsub : (near P).card ≤ E.card :=
      Finset.card_le_card (fun c hc => ((near_mem P c).mp hc).1)
    have hcap : Kn n * P.card ≤ (n - 2) * (n - 3) + 3 :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) hB'
    have m : ∀ q ∈ P, ∃ f : ↥(P.erase q) → Class, Function.Injective f ∧
        ∀ p, f p ∈ near P ∧ Near p.1 (f p) := by
      intro q hq
      obtain ⟨f, inj, hf⟩ := matching_after_erase hall hq
      refine ⟨f, inj, fun p => ⟨?_, (hf p).2⟩⟩
      exact (near_mem P _).mpr ⟨(hf p).1, p.1, Finset.erase_subset q P p.2, (hf p).2⟩
    have fill : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 →
        (s, ({i, j, k} : Finset ℕ)) ∉ near P →
        (∃ q ∈ P, Near q (s, {i, j, k})) → ∃ x, Word n (b x) s i j k := by
      intro s i j k hij hjk hk he hn
      exact full s i j k hij hjk hk (fun hh => he ((near_mem P _).mpr ⟨hh, hn⟩))
    obtain ⟨f, hquiet, hmove⟩ := select hPP fill (fun _ _ hij hp => hpair _ _ hij (hPQ hp))
    have holes : ∀ c ∈ near P, LegalClass n c ∧
        ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ Near q c ∧ Near r c := by
      intro u hu
      obtain ⟨huE, q, hq, huq⟩ := (near_mem P u).mp hu
      obtain ⟨i, j, k, hij, hjk, hk, he, -⟩ := (hE u).mp huE
      have hsame : near (P.erase q) = near P := erase_neighbors hcard hall hq
      obtain ⟨-, r, hr, hur⟩ := (near_mem (P.erase q) u).mp (hsame.symm ▸ hu)
      obtain ⟨hrq, hrP⟩ := Finset.mem_erase.mp hr
      exact ⟨⟨i, j, k, hij, hjk, hk, he⟩, q, hq, r, hrP, hrq.symm, huq, hur⟩
    exact h4 hn IH (near P) P c hcard hcap hPP holes m _ _ (good_restrict good f) hquiet hmove

end

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1
