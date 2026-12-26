import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Grade three, n at least 10, some empty classes: a Hall argument around the opposite pairs

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.
At slot 0 there are e >= 1 empty classes (a sign and three cells) and more than e opposite pairs (two cells i < j).
A class is near the pair (i, j) if at least two of its cells are in {i, i+1, j, j+1}.

If each set P of opposite pairs had at least |P| empty classes near one of its members, then e opposite pairs
would be the maximum.  So there is a set P with fewer near empty classes, and a smallest such P has exactly |P| - 1.

* H1: |P| = 1, cells i, i+1.  The classes near the pair have points, so the pair does not exist.
* H2: |P| = 1, cells i, j with i + 1 < j.  The same.
* H3: |P| = 2.  Two opposite pairs share one empty class, and all other classes near one of the two pairs have
  points.  This statement is about the points near the two pairs only.
* H4: |P| >= 3.  All smaller sets of opposite pairs satisfy the Hall condition.  In particular e >= 2.

H1 and H2 are local forms of the accepted sibling steps R1.H1 and R1.H2, whose proofs use near classes only.
Evidence for H3: a SAT solver refutes all cases up to symmetry for n = 5, 6, 7 (6, 56 and 205 cases).
H4 has weaker content than the parent step (it has more hypotheses).  It is open.
Proved here for every n: the choice of P, the counts, and the translation to the local statements.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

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
    ∀ i j i' j', i < j → j < n - 2 → i' < j' → j' < n - 2 → (i, j) ≠ (i', j') →
    let near (i j u v : ℕ) : Prop := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ (s₀ : Bool) (u₀ v₀ w₀ : ℕ), u₀ < v₀ → v₀ < w₀ → w₀ < n - 1 → (∀ x, ¬ W x s₀ u₀ v₀ w₀) →
    (near i j u₀ v₀ ∨ near i j u₀ w₀ ∨ near i j v₀ w₀) → (near i' j' u₀ v₀ ∨ near i' j' u₀ w₀ ∨ near i' j' v₀ w₀) →
    (∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → (near i j u v ∨ near i' j' u v) →
      ¬ (s = s₀ ∧ ({u, v, k} : Finset ℕ) = {u₀, v₀, w₀}) → ∃ x, W x s u v k) →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (i' < m) ^^ decide (j' < m)) ∧
        b y' (2 * m + 2) = !(decide (i' < m) ^^ decide (j' < m)))

def H4 : Prop :=
  let cfg (m N : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) : Prop :=
    let K := 2 * m - 1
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
  ∀ {n N : ℕ}, 10 ≤ n →
    (∀ m M, 9 ≤ m → m < n → 2 * (m - 1).choose 3 + (m - 2).choose 2 < M → ∀ d b, ¬ cfg m M d b) →
    ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool), cfg n N d b →
    ∀ (E : Finset (Bool × Finset ℕ)) (Q : Finset (Finset ℕ)), E.card < Q.card →
    (2 * n - 1) * (E.card + 1) ≤ (n - 2) * (n - 3) + 3 →
    (∀ c, c ∈ E ↔ ∃ i j k, i < j ∧ j < k ∧ k < n - 1 ∧ c.2 = {i, j, k} ∧ ∀ x, ¬ (b x 0 = c.1 ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (c.1 ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))))) →
    Q ⊆ (Finset.range (n - 2)).powersetCard 2 →
    (∀ i j, i < j → {i, j} ∈ Q → ∃ x y, b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    let near (P : Finset (Finset ℕ)) := E.filter (fun c => ∃ q ∈ P, 1 < (c.2 ∩ (q ∪ q.image (· + 1))).card)
    ∀ P ⊆ Q, 2 < P.card → P.card = (near P).card + 1 → (∀ R ⊂ P, R.card ≤ (near R).card) → False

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

lemma two_cells {n : ℕ} {q : Finset ℕ} (h : q ∈ (Finset.range (n - 2)).powersetCard 2) :
    ∃ i j, i < j ∧ j < n - 2 ∧ q = {i, j} := by
  rw [Finset.mem_powersetCard] at h
  obtain ⟨a, c, hne, rfl⟩ := Finset.card_eq_two.mp h.2
  have ha := Finset.mem_range.mp (h.1 (Finset.mem_insert_self a _))
  have hc := Finset.mem_range.mp (h.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
  rcases Nat.lt_or_gt_of_ne hne with g | g
  · exact ⟨a, c, g, hc, rfl⟩
  · exact ⟨c, a, g, ha, Finset.pair_comm a c⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  let near : Finset (Finset ℕ) → Finset (Bool × Finset ℕ) := fun P =>
    E.filter (fun c => ∃ q ∈ P, 1 < (c.2 ∩ (q ∪ q.image (· + 1))).card)
  have near_mem : ∀ P c, c ∈ near P ↔ c ∈ E ∧ ∃ q ∈ P, 1 < (c.2 ∩ (q ∪ q.image (· + 1))).card := by
    intro P c; exact Finset.mem_filter
  have near_mono : ∀ R P, R ⊆ P → near R ⊆ near P := by
    intro R P h c hc
    rw [near_mem] at hc ⊢
    obtain ⟨g, q, hq, hh⟩ := hc
    exact ⟨g, q, h hq, hh⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image (Q.powerset.filter (fun P => (near P).card < P.card))
    Finset.card ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self Q,
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hEQ'⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hP
  obtain ⟨hPQ, hPn⟩ := hP
  have hall : ∀ R ⊂ P, R.card ≤ (near R).card := by
    intro R hR
    by_contra hc
    have a1 := hmin R (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hR.subset.trans hPQ), by omega⟩)
    have a2 := Finset.card_lt_card hR
    omega
  have hcard : P.card = (near P).card + 1 := by
    obtain ⟨q, hq⟩ : P.Nonempty := Finset.card_pos.mp (by omega)
    have a1 := hall (P.erase q) (Finset.erase_ssubset hq)
    have a2 := Finset.card_le_card (near_mono (P.erase q) P (Finset.erase_subset q P))
    rw [Finset.card_erase_of_mem hq] at a1
    omega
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
  · exact h4 hn IH d b ⟨bd, rev, tri, anti, isl, fit, gr⟩ E Q hEQ' hB' hE hQ hpair P hPQ c hcard hall

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
