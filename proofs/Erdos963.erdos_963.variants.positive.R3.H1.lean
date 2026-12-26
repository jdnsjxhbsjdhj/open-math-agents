import OMAReductions.R_Erdos963_erdos_963_variants_positive_R3
import Mathlib

-- Credit: @mjkang-estrella
-- Erdős 963, positive variant, R3.H1 by @lee-pedri.
-- https://www.erdosproblems.com/963 (Erdős, 1965)
/-!
We prove |A| + k + 2 ≤ 2^(k+1) for 0 ≤ k ≤ 6. This is a small-dimension
formalization, with no claim to a new extremal bound. The problem for all
dimensions is not resolved here.

The proof uses the following earlier work in lefttosolve2/open-math-agents.
* @Yass89, reductions/Erdos963.erdos_963.variants.positive.R1.lean, for
  the parity split and odd-integer approach. See also @jleguina's splits
  and @chenran818's stronger dimension-six integer case in
  proofs/Erdos963.erdos_963.parts.ii.R1.H4.R1.H1.lean.
* @7fff-zip, proofs/Erdos963.erdos_963.variants.positive.R1.H1.lean.
  The balanced-relation and congruence lemmas through noRel_singleton
  below are from that proof. They give the needed bounds for elements
  prime to six. The descent generalizes its three-adic argument.
* @MrSeizy, reductions/Erdos963.erdos_963.parts.ii.R1.lean. The denominator
  clearing and dissociation pullback in positive_model adapt exists_int_model.
  See also @sntntHb's R2 and @RGerhardt-Pressmind's R2.H1 for a different
  route to the small sizes.

Here we project to positive integers by approximating the real embedding
on a rational basis in a finite intersection of open half spaces. A single
layer lemma applies to p = 3 on odd numbers and then p = 2 on all numbers.
The first step costs 2^(k-1), the second costs 2^k − 1. Keeping the minus
ones in the second descent yields the stated margin.
-/
open Finset



namespace OMA.E963H1

/-- `ε` takes values in `{0, 1, -1}` on `B`. -/
def Sgn (ε : ℤ → ℤ) (B : Finset ℤ) : Prop := ∀ b ∈ B, ε b = 0 ∨ ε b = 1 ∨ ε b = -1

/-- No nontrivial signed relation. -/
def NoRel (B : Finset ℤ) : Prop :=
  ∀ ε : ℤ → ℤ, Sgn ε B → ∑ b ∈ B, ε b * b = 0 → ∀ b ∈ B, ε b = 0

/-- No nontrivial balanced signed relation. -/
def BalFree (B : Finset ℤ) : Prop :=
  ∀ ε : ℤ → ℤ, Sgn ε B → ∑ b ∈ B, ε b = 0 → ∑ b ∈ B, ε b * b = 0 → ∀ b ∈ B, ε b = 0

theorem diss_of_noRel {B : Finset ℤ} (h : NoRel B) : AddDissociated (B : Set ℤ) := by
  classical
  intro s hs t ht hst
  have hs' : s ⊆ B := by exact_mod_cast hs
  have ht' : t ⊆ B := by exact_mod_cast ht
  have hst' : ∑ x ∈ s, x = ∑ x ∈ t, x := hst
  have hsgn : Sgn (fun b => (if b ∈ s then (1:ℤ) else 0) - (if b ∈ t then (1:ℤ) else 0)) B := by
    intro b _
    by_cases h1 : b ∈ s <;> by_cases h2 : b ∈ t <;> simp [h1, h2]
  have hsum : ∑ b ∈ B, ((if b ∈ s then (1:ℤ) else 0) - (if b ∈ t then (1:ℤ) else 0)) * b = 0 := by
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 hs',
      Finset.inter_eq_right.2 ht', hst', sub_self]
  have h0 := h _ hsgn hsum
  ext b
  constructor
  · intro hb
    have h1 := h0 b (hs' hb)
    by_contra hbt
    simp [hb, hbt] at h1
  · intro hb
    have h1 := h0 b (ht' hb)
    by_contra hbs
    simp [hb, hbs] at h1

theorem balFree_two {x y : ℤ} (hxy : x ≠ y) : BalFree ({x, y} : Finset ℤ) := by
  intro ε hs h1 h2
  have hx := hs x (by simp)
  have hy := hs y (by simp)
  rw [Finset.sum_pair hxy] at h1 h2
  have h3 : ε x = 0 ∧ ε y = 0 := by
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      rw [hx, hy] at h1 h2 <;> refine ⟨?_, ?_⟩ <;> omega
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact h3.1
  · exact h3.2

theorem balFree_three {x y z : ℤ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    BalFree ({x, y, z} : Finset ℤ) := by
  intro ε hs h1 h2
  have hx := hs x (by simp)
  have hy := hs y (by simp)
  have hz := hs z (by simp)
  have hx' : x ∉ ({y, z} : Finset ℤ) := by simp [hxy, hxz]
  rw [Finset.sum_insert hx', Finset.sum_pair hyz] at h1 h2
  have h3 : ε x = 0 ∧ ε y = 0 ∧ ε z = 0 := by
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
      rw [hx, hy, hz] at h1 h2 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact h3.1
  · exact h3.2.1
  · exact h3.2.2

/-- The two classes of a split with modulus `M`. -/
def IsSplit (M : ℤ) (Z1 Z2 : Finset ℤ) : Prop :=
  (∀ a ∈ Z1, ∀ b ∈ Z1, 2 * M ∣ a - b) ∧ (∀ a ∈ Z2, ∀ b ∈ Z2, 2 * M ∣ a - b) ∧
    (∀ a ∈ Z1, ∀ b ∈ Z2, 2 * M ∣ a - b - M)

theorem IsSplit.symm {M : ℤ} {Z1 Z2 : Finset ℤ} (h : IsSplit M Z1 Z2) : IsSplit M Z2 Z1 := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro a ha b hb
  obtain ⟨k, hk⟩ := h.2.2 b hb a ha
  exact ⟨-k - 1, by linarith⟩

theorem exists_split (Z : Finset ℤ) (hZ : 2 ≤ Z.card) :
    ∃ (M : ℤ) (Z1 Z2 : Finset ℤ), 0 < M ∧ Z1 ⊆ Z ∧ Z2 ⊆ Z ∧ Z1.card + Z2.card = Z.card ∧
      Z1.Nonempty ∧ Z2.Nonempty ∧ IsSplit M Z1 Z2 := by
  classical
  obtain ⟨a0, ha0, a1, ha1, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < Z.card)
  set g : ℤ := Z.gcd (fun a => a - a0) with hg
  have hgdvd : ∀ a ∈ Z, g ∣ a - a0 := fun a ha => Finset.gcd_dvd ha
  have hg0 : g ≠ 0 := by
    intro h0
    have := hgdvd a1 ha1
    rw [h0, zero_dvd_iff] at this
    exact hne (by linarith)
  have hgnn : 0 ≤ g := by
    have := Finset.normalize_gcd (s := Z) (f := fun a => a - a0)
    rw [← hg] at this
    exact Int.nonneg_of_normalize_eq_self this
  have hgpos : 0 < g := lt_of_le_of_ne hgnn (Ne.symm hg0)
  refine ⟨g, Z.filter (fun a => 2 * g ∣ a - a0), Z.filter (fun a => ¬ 2 * g ∣ a - a0), hgpos,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.card_filter_add_card_filter_not _, ⟨a0, by simp [ha0]⟩, ?_, ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hall : ∀ a ∈ Z, 2 * g ∣ a - a0 := fun a ha => by
      have := hemp ha
      simpa using this
    have h2 : 2 * g ∣ g := Finset.dvd_gcd hall
    have := Int.le_of_dvd hgpos h2
    omega
  · have hodd : ∀ a ∈ Z, ¬ 2 * g ∣ a - a0 → 2 * g ∣ a - a0 - g := by
      intro a ha hn
      obtain ⟨k, hk⟩ := hgdvd a ha
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact absurd ⟨m, by rw [hk, hm]; ring⟩ hn
      · exact ⟨m, by rw [hk, hm]; ring⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have := dvd_sub ha.2 hb.2
      rwa [show a - a0 - (b - a0) = a - b by ring] at this
    · intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have := dvd_sub (hodd a ha.1 ha.2) (hodd b hb.1 hb.2)
      rwa [show a - a0 - g - (b - a0 - g) = a - b by ring] at this
    · intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have := dvd_sub (dvd_sub ha.2 (hodd b hb.1 hb.2)) (dvd_refl (2 * g))
      rwa [show a - a0 - (b - a0 - g) - 2 * g = a - b - g by ring] at this

theorem split_notMem {M : ℤ} {Z1 Z2 : Finset ℤ} (hM : 0 < M) (h : IsSplit M Z1 Z2)
    {C : Finset ℤ} (hC : C ⊆ Z1) {z : ℤ} (hz : z ∈ Z2) : z ∉ C := by
  intro hzC
  have := h.2.2 z (hC hzC) z hz
  rw [show z - z - M = -M by ring, dvd_neg] at this
  have := Int.le_of_dvd hM this
  omega

theorem balFree_insert {M : ℤ} {Z1 Z2 : Finset ℤ} (hM : 0 < M) (h : IsSplit M Z1 Z2)
    {C : Finset ℤ} (hC : C ⊆ Z1) (hbal : BalFree C) {z : ℤ} (hz : z ∈ Z2) :
    BalFree (insert z C) := by
  have hzC : z ∉ C := split_notMem hM h hC hz
  intro ε hs h1 h2
  rw [Finset.sum_insert hzC] at h1 h2
  have hsC : Sgn ε C := fun b hb => hs b (Finset.mem_insert_of_mem hb)
  have hdvd : 2 * M ∣ ∑ c ∈ C, ε c * (c - z - M) :=
    Finset.dvd_sum fun c hc => Dvd.dvd.mul_left (h.2.2 c (hC hc) z hz) _
  have heq : ∑ c ∈ C, ε c * (c - z - M) = ε z * M := by
    have : ∑ c ∈ C, ε c * (c - z - M) = ∑ c ∈ C, ε c * c - (z + M) * ∑ c ∈ C, ε c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [this]
    have e1 : ∑ c ∈ C, ε c = - ε z := by linarith
    have e2 : ∑ c ∈ C, ε c * c = - (ε z * z) := by linarith
    rw [e1, e2]; ring
  rw [heq] at hdvd
  have h2dvd : (2 : ℤ) ∣ ε z := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have : M * ε z = M * (2 * k) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hM) this
  have hz0 : ε z = 0 := by
    rcases hs z (Finset.mem_insert_self z C) with h0 | h0 | h0
    · exact h0
    · rw [h0] at h2dvd; omega
    · rw [h0] at h2dvd; omega
  rw [hz0] at h1 h2
  have hC0 := hbal ε hsC (by linarith) (by linarith)
  intro b hb
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact hz0
  · exact hC0 b hb


/-- `Z` has a `j`-subset without balanced relation whose sum avoids `Λ`. -/
def Has (Z : Finset ℤ) (j : ℕ) (Λ : Finset ℤ) : Prop :=
  ∃ B ⊆ Z, B.card = j ∧ BalFree B ∧ ∑ b ∈ B, b ∉ Λ

/-- As `Has`, and moreover the sum shifted by `κ` is not an element of the subset. -/
def HasK (Z : Finset ℤ) (j : ℕ) (Λ : Finset ℤ) (κ : ℤ) : Prop :=
  ∃ B ⊆ Z, B.card = j ∧ BalFree B ∧ ∑ b ∈ B, b ∉ Λ ∧ (∑ b ∈ B, b) + κ ∉ B

theorem has3 (Z Λ : Finset ℤ) (h : Λ.card + 3 ≤ Z.card) : Has Z 3 Λ := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < Z.card)
  have hcard : (insert x (insert y (Λ.image (fun l => l - x - y)))).card < Z.card := by
    have h1 := Finset.card_insert_le x (insert y (Λ.image (fun l => l - x - y)))
    have h2 := Finset.card_insert_le y (Λ.image (fun l => l - x - y))
    have h3 := Finset.card_image_le (s := Λ) (f := fun l => l - x - y)
    omega
  obtain ⟨r, hr, hrn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hrn
  obtain ⟨hrx, hry, hrΛ⟩ := hrn
  have hx' : x ∉ ({y, r} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxy, fun h => hrx h.symm⟩
  refine ⟨{x, y, r}, ?_, ?_, balFree_three hxy (fun h => hrx h.symm) (fun h => hry h.symm), ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_eq_three]
    exact ⟨x, y, r, hxy, fun h => hrx h.symm, fun h => hry h.symm, rfl⟩
  · rw [Finset.sum_insert hx', Finset.sum_pair (fun h => hry h.symm)]
    intro hmem
    exact hrΛ _ hmem (by ring)

theorem hasK3 (Z Λ : Finset ℤ) (κ : ℤ) (h : Λ.card + 5 ≤ Z.card) : HasK Z 3 Λ κ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
  have hc1 : (insert x ({-κ - x} : Finset ℤ)).card < Z.card := by
    have h1 := Finset.card_insert_le x ({-κ - x} : Finset ℤ)
    have h2 : ({-κ - x} : Finset ℤ).card = 1 := Finset.card_singleton _
    omega
  obtain ⟨y, hy, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyn
  obtain ⟨hyx, hyk⟩ := hyn
  have hcard : (insert x (insert y (insert (-κ - x) (insert (-κ - y)
      (Λ.image (fun l => l - x - y)))))).card < Z.card := by
    have h1 := Finset.card_insert_le x (insert y (insert (-κ - x) (insert (-κ - y)
      (Λ.image (fun l => l - x - y)))))
    have h2 := Finset.card_insert_le y (insert (-κ - x) (insert (-κ - y)
      (Λ.image (fun l => l - x - y))))
    have h3 := Finset.card_insert_le (-κ - x) (insert (-κ - y) (Λ.image (fun l => l - x - y)))
    have h4 := Finset.card_insert_le (-κ - y) (Λ.image (fun l => l - x - y))
    have h5 := Finset.card_image_le (s := Λ) (f := fun l => l - x - y)
    omega
  obtain ⟨r, hr, hrn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hrn
  obtain ⟨hrx, hry, hrkx, hrky, hrΛ⟩ := hrn
  have hx' : x ∉ ({y, r} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hyx h.symm, fun h => hrx h.symm⟩
  have hsum : ∑ b ∈ ({x, y, r} : Finset ℤ), b = x + (y + r) := by
    rw [Finset.sum_insert hx', Finset.sum_pair (fun h => hry h.symm)]
  refine ⟨{x, y, r}, ?_, ?_,
    balFree_three (fun h => hyx h.symm) (fun h => hrx h.symm) (fun h => hry h.symm), ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_eq_three]
    exact ⟨x, y, r, fun h => hyx h.symm, fun h => hrx h.symm, fun h => hry h.symm, rfl⟩
  · rw [hsum]
    intro hmem
    exact hrΛ _ hmem (by ring)
  · rw [hsum]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem insert_facts {M : ℤ} {Z1 Z2 : Finset ℤ} (hM : 0 < M) (h : IsSplit M Z1 Z2)
    {C : Finset ℤ} (hC : C ⊆ Z1) {z : ℤ} (hz : z ∈ Z2) :
    (insert z C).card = C.card + 1 ∧ ∑ b ∈ insert z C, b = z + ∑ b ∈ C, b :=
  ⟨Finset.card_insert_of_notMem (split_notMem hM h hC hz),
    Finset.sum_insert (split_notMem hM h hC hz)⟩

theorem liftK_core {M : ℤ} {Z1 Z2 Z : Finset ℤ} (hM : 0 < M) (hs : IsSplit M Z1 Z2)
    (h1 : Z1 ⊆ Z) (h2 : Z2 ⊆ Z) (hne2 : Z2.Nonempty) {j lam N1 NA : ℕ}
    (hB : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ lam + 1 → N1 ≤ Z.card → HasK Z j Λ κ)
    (hA : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → NA ≤ Z.card → Has Z j Λ)
    (Λ : Finset ℤ) (κ : ℤ) (hΛ : Λ.card ≤ lam)
    (hcase : N1 ≤ Z1.card ∨ (NA ≤ Z1.card ∧ lam + j < Z2.card)) : HasK Z (j + 1) Λ κ := by
  classical
  rcases hcase with hc | ⟨hc1, hc2⟩
  · obtain ⟨z, hz⟩ := hne2
    obtain ⟨C, hCs, hCc, hCb, hCΛ, hCκ⟩ :=
      hB Z1 (insert (-κ) (Λ.image (fun l => l - z))) (κ + z)
        (by
          have h1 := Finset.card_insert_le (-κ) (Λ.image (fun l => l - z))
          have h2 := Finset.card_image_le (s := Λ) (f := fun l => l - z)
          omega) hc
    obtain ⟨hcard, hsum⟩ := insert_facts hM hs hCs hz
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hCΛ
    refine ⟨insert z C, Finset.insert_subset (h2 hz) (hCs.trans h1), by omega,
      balFree_insert hM hs hCs hCb hz, ?_, ?_⟩
    · rw [hsum]
      intro hmem
      exact hCΛ.2 _ hmem (by ring)
    · rw [hsum, Finset.mem_insert, not_or]
      refine ⟨?_, ?_⟩
      · intro heq
        exact hCΛ.1 (by linarith)
      · have e : z + ∑ b ∈ C, b + κ = ∑ b ∈ C, b + (κ + z) := by ring
        rw [e]
        exact hCκ
  · obtain ⟨C, hCs, hCc, hCb, hCΛ⟩ := hA Z1 {-κ} (by simp) hc1
    have hcard' : ((Λ.image (fun l => l - ∑ b ∈ C, b)) ∪
        (C.image (fun c => c - ∑ b ∈ C, b - κ))).card < Z2.card := by
      have h1 := Finset.card_union_le (Λ.image (fun l => l - ∑ b ∈ C, b))
        (C.image (fun c => c - ∑ b ∈ C, b - κ))
      have h2 := Finset.card_image_le (s := Λ) (f := fun l => l - ∑ b ∈ C, b)
      have h3 := Finset.card_image_le (s := C) (f := fun c => c - ∑ b ∈ C, b - κ)
      omega
    obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hzn
    obtain ⟨hcard, hsum⟩ := insert_facts hM hs hCs hz
    refine ⟨insert z C, Finset.insert_subset (h2 hz) (hCs.trans h1), by omega,
      balFree_insert hM hs hCs hCb hz, ?_, ?_⟩
    · rw [hsum]
      intro hmem
      exact hzn.1 _ hmem (by ring)
    · rw [hsum, Finset.mem_insert, not_or]
      refine ⟨?_, ?_⟩
      · intro heq
        apply hCΛ
        rw [Finset.mem_singleton]
        linarith
      · intro hmem
        exact hzn.2 _ hmem (by ring)

theorem liftK {j lam N1 NA N : ℕ} (hN1 : N1 + lam + j ≤ N) (hNA : 2 * NA ≤ N + 1) (hN2 : 2 ≤ N)
    (hB : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ lam + 1 → N1 ≤ Z.card → HasK Z j Λ κ)
    (hA : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → NA ≤ Z.card → Has Z j Λ) :
    ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ lam → N ≤ Z.card → HasK Z (j + 1) Λ κ := by
  intro Z Λ κ hΛ hZ
  obtain ⟨M, Z1, Z2, hM, h1, h2, hcard, hne1, hne2, hs⟩ := exists_split Z (by omega)
  by_cases c1 : N1 ≤ Z1.card
  · exact liftK_core hM hs h1 h2 hne2 hB hA Λ κ hΛ (Or.inl c1)
  by_cases c2 : N1 ≤ Z2.card
  · exact liftK_core hM hs.symm h2 h1 hne1 hB hA Λ κ hΛ (Or.inl c2)
  by_cases c3 : Z2.card ≤ Z1.card
  · exact liftK_core hM hs h1 h2 hne2 hB hA Λ κ hΛ (Or.inr ⟨by omega, by omega⟩)
  · exact liftK_core hM hs.symm h2 h1 hne1 hB hA Λ κ hΛ (Or.inr ⟨by omega, by omega⟩)

theorem liftH_core {M : ℤ} {Z1 Z2 Z : Finset ℤ} (hM : 0 < M) (hs : IsSplit M Z1 Z2)
    (h1 : Z1 ⊆ Z) (h2 : Z2 ⊆ Z) (hne2 : Z2.Nonempty) {j N1 NA : ℕ}
    (hB : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → N1 ≤ Z.card → Has Z j Λ)
    (hA : ∀ (Z : Finset ℤ), NA ≤ Z.card → Has Z j ∅)
    (Λ : Finset ℤ) (hΛ : Λ.card ≤ 1)
    (hcase : N1 ≤ Z1.card ∨ (NA ≤ Z1.card ∧ 1 < Z2.card)) : Has Z (j + 1) Λ := by
  classical
  rcases hcase with hc | ⟨hc1, hc2⟩
  · obtain ⟨z, hz⟩ := hne2
    obtain ⟨C, hCs, hCc, hCb, hCΛ⟩ := hB Z1 (Λ.image (fun l => l - z))
      (by
        have h2 := Finset.card_image_le (s := Λ) (f := fun l => l - z)
        omega) hc
    obtain ⟨hcard, hsum⟩ := insert_facts hM hs hCs hz
    simp only [Finset.mem_image, not_exists, not_and] at hCΛ
    refine ⟨insert z C, Finset.insert_subset (h2 hz) (hCs.trans h1), by omega,
      balFree_insert hM hs hCs hCb hz, ?_⟩
    rw [hsum]
    intro hmem
    exact hCΛ _ hmem (by ring)
  · obtain ⟨C, hCs, hCc, hCb, -⟩ := hA Z1 hc1
    have hcard' : (Λ.image (fun l => l - ∑ b ∈ C, b)).card < Z2.card := by
      have h2 := Finset.card_image_le (s := Λ) (f := fun l => l - ∑ b ∈ C, b)
      omega
    obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
    simp only [Finset.mem_image, not_exists, not_and] at hzn
    obtain ⟨hcard, hsum⟩ := insert_facts hM hs hCs hz
    refine ⟨insert z C, Finset.insert_subset (h2 hz) (hCs.trans h1), by omega,
      balFree_insert hM hs hCs hCb hz, ?_⟩
    rw [hsum]
    intro hmem
    exact hzn _ hmem (by ring)

theorem liftH {j N1 NA N : ℕ} (hN1 : N1 + 1 ≤ N) (hNA : 2 * NA ≤ N + 1) (hN2 : 2 ≤ N)
    (hB : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → N1 ≤ Z.card → Has Z j Λ)
    (hA : ∀ (Z : Finset ℤ), NA ≤ Z.card → Has Z j ∅) :
    ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → N ≤ Z.card → Has Z (j + 1) Λ := by
  intro Z Λ hΛ hZ
  obtain ⟨M, Z1, Z2, hM, h1, h2, hcard, hne1, hne2, hs⟩ := exists_split Z (by omega)
  by_cases c1 : N1 ≤ Z1.card
  · exact liftH_core hM hs h1 h2 hne2 hB hA Λ hΛ (Or.inl c1)
  by_cases c2 : N1 ≤ Z2.card
  · exact liftH_core hM hs.symm h2 h1 hne1 hB hA Λ hΛ (Or.inl c2)
  by_cases c3 : Z2.card ≤ Z1.card
  · exact liftH_core hM hs h1 h2 hne2 hB hA Λ hΛ (Or.inr ⟨by omega, by omega⟩)
  · exact liftH_core hM hs.symm h2 h1 hne1 hB hA Λ hΛ (Or.inr ⟨by omega, by omega⟩)

theorem H3 : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → 4 ≤ Z.card → Has Z 3 Λ :=
  fun Z Λ h1 h2 => has3 Z Λ (by omega)

theorem H3' : ∀ (Z : Finset ℤ), 3 ≤ Z.card → Has Z 3 ∅ :=
  fun Z h => has3 Z ∅ (by simpa using h)

theorem H4 : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → 5 ≤ Z.card → Has Z 4 Λ :=
  liftH (j := 3) (N1 := 4) (NA := 3) (N := 5) (by norm_num) (by norm_num) (by norm_num) H3 H3'

theorem H5 : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → 9 ≤ Z.card → Has Z 5 Λ :=
  liftH (j := 4) (N1 := 5) (NA := 5) (N := 9) (by norm_num) (by norm_num) (by norm_num) H4
    (fun Z h => H4 Z ∅ (by simp) h)

theorem H6 : ∀ (Z Λ : Finset ℤ), Λ.card ≤ 1 → 17 ≤ Z.card → Has Z 6 Λ :=
  liftH (j := 5) (N1 := 9) (NA := 9) (N := 17) (by norm_num) (by norm_num) (by norm_num) H5
    (fun Z h => H5 Z ∅ (by simp) h)

theorem K3 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 3 + 1 → 9 ≤ Z.card → HasK Z 3 Λ κ :=
  fun Z Λ κ h1 h2 => hasK3 Z Λ κ (by omega)

theorem K4 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 3 → 15 ≤ Z.card → HasK Z 4 Λ κ :=
  liftK (j := 3) (lam := 3) (N1 := 9) (NA := 4) (N := 15) (by norm_num) (by norm_num)
    (by norm_num) K3 H3

theorem K5 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 2 → 21 ≤ Z.card → HasK Z 5 Λ κ :=
  liftK (j := 4) (lam := 2) (N1 := 15) (NA := 5) (N := 21) (by norm_num) (by norm_num)
    (by norm_num) (fun Z Λ κ h1 h2 => K4 Z Λ κ (by omega) h2) H4

theorem K6 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 1 → 27 ≤ Z.card → HasK Z 6 Λ κ :=
  liftK (j := 5) (lam := 1) (N1 := 21) (NA := 9) (N := 27) (by norm_num) (by norm_num)
    (by norm_num) (fun Z Λ κ h1 h2 => K5 Z Λ κ (by omega) h2) H5

theorem K7 : ∀ (Z Λ : Finset ℤ) (κ : ℤ), Λ.card ≤ 0 → 33 ≤ Z.card → HasK Z 7 Λ κ :=
  liftK (j := 6) (lam := 0) (N1 := 27) (NA := 17) (N := 33) (by norm_num) (by norm_num)
    (by norm_num) (fun Z Λ κ h1 h2 => K6 Z Λ κ (by omega) h2) H6


theorem six_contra {B : Finset ℤ} (hcard : B.card ≤ 7)
    (h6 : B.card = 6 → ∑ b ∈ B, b ≠ 0) (h7 : B.card = 7 → ∑ b ∈ B, b ∉ B)
    (ε : ℤ → ℤ) (hs : Sgn ε B) (hrel : ∑ b ∈ B, ε b * b = 0) (hsum : ∑ b ∈ B, ε b = 6) :
    False := by
  classical
  have hδnn : ∀ b ∈ B, 0 ≤ 1 - ε b := by
    intro b hb
    rcases hs b hb with h | h | h <;> rw [h] <;> norm_num
  have hδsum : ∑ b ∈ B, (1 - ε b) = (B.card : ℤ) - 6 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hge : (6 : ℤ) ≤ B.card := by
    have := Finset.sum_nonneg hδnn
    linarith
  have hc : B.card = 6 ∨ B.card = 7 := by omega
  rcases hc with hc | hc
  · have h0 : ∑ b ∈ B, (1 - ε b) = 0 := by
      rw [hδsum, hc]
      norm_num
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hδnn).1 h0
    apply h6 hc
    rw [← hrel]
    apply Finset.sum_congr rfl
    intro b hb
    have hb0 := hall b hb
    have e : ε b = 1 := by linarith
    rw [e, one_mul]
  · have h1 : ∑ b ∈ B, (1 - ε b) = 1 := by
      rw [hδsum, hc]
      norm_num
    have hex : ∃ b0 ∈ B, 1 - ε b0 ≠ 0 := by
      by_contra hne
      have hne' : ∀ b ∈ B, 1 - ε b = 0 := fun b hb => by
        by_contra hb0
        exact hne ⟨b, hb, hb0⟩
      have h0 := Finset.sum_eq_zero hne'
      linarith
    obtain ⟨b0, hb0, hne⟩ := hex
    obtain ⟨R, hR⟩ : ∃ R : ℤ, R = ∑ b ∈ B.erase b0, (1 - ε b) := ⟨_, rfl⟩
    have hsplit : (1 - ε b0) + R = 1 := by
      rw [hR, Finset.add_sum_erase B (fun b => 1 - ε b) hb0]
      exact h1
    have hRnn : 0 ≤ R := by
      rw [hR]
      exact Finset.sum_nonneg fun b hb => hδnn b (Finset.mem_of_mem_erase hb)
    have hb0nn := hδnn b0 hb0
    have e0 : ε b0 = 0 := by omega
    have hrest : ∑ b ∈ B.erase b0, (1 - ε b) = 0 := by
      rw [← hR]
      omega
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b hb => hδnn b (Finset.mem_of_mem_erase hb))).1 hrest
    apply h7 hc
    have hrel' : ∑ b ∈ B, ε b * b = ∑ b ∈ B.erase b0, b := by
      rw [← Finset.add_sum_erase B (fun b => ε b * b) hb0, e0, zero_mul, zero_add]
      apply Finset.sum_congr rfl
      intro b hb
      have hb1 := hall b hb
      have e : ε b = 1 := by linarith
      rw [e, one_mul]
    have htot : b0 + ∑ b ∈ B.erase b0, b = ∑ b ∈ B, b := Finset.add_sum_erase B (fun b => b) hb0
    have hfin : ∑ b ∈ B, b = b0 := by linarith
    rw [hfin]
    exact hb0

theorem noRel_of_good {B : Finset ℤ} (hmod : ∀ b ∈ B, b % 6 = 1) (hcard : B.card ≤ 7)
    (hbal : BalFree B) (h6 : B.card = 6 → ∑ b ∈ B, b ≠ 0)
    (h7 : B.card = 7 → ∑ b ∈ B, b ∉ B) : NoRel B := by
  intro ε hs hrel
  have hdvd : (6 : ℤ) ∣ ∑ b ∈ B, ε b := by
    have h1 : (6 : ℤ) ∣ ∑ b ∈ B, ε b * (b - 1) :=
      Finset.dvd_sum fun b hb => Dvd.dvd.mul_left (by have := hmod b hb; omega) _
    have h2 : ∑ b ∈ B, ε b * (b - 1) = ∑ b ∈ B, ε b * b - ∑ b ∈ B, ε b := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h2, hrel, zero_sub, dvd_neg] at h1
    exact h1
  have hub : ∑ b ∈ B, ε b ≤ (B.card : ℤ) := by
    have h := Finset.sum_le_card_nsmul B ε 1
      (fun b hb => by rcases hs b hb with h | h | h <;> rw [h] <;> norm_num)
    simpa using h
  have hlb : -(B.card : ℤ) ≤ ∑ b ∈ B, ε b := by
    have h := Finset.card_nsmul_le_sum B ε (-1)
      (fun b hb => by rcases hs b hb with h | h | h <;> rw [h] <;> norm_num)
    simpa using h
  have hcases : ∑ b ∈ B, ε b = 0 ∨ ∑ b ∈ B, ε b = 6 ∨ ∑ b ∈ B, ε b = -6 := by
    obtain ⟨k, hk⟩ := hdvd
    have hc : (B.card : ℤ) ≤ 7 := by exact_mod_cast hcard
    omega
  rcases hcases with h0 | h0 | h0
  · exact hbal ε hs h0 hrel
  · exact (six_contra hcard h6 h7 ε hs hrel h0).elim
  · have hs' : Sgn (fun b => - ε b) B := fun b hb => by
      rcases hs b hb with h | h | h <;> simp [h]
    have hrel' : ∑ b ∈ B, (- ε b) * b = 0 := by
      have e : ∑ b ∈ B, (- ε b) * b = - ∑ b ∈ B, ε b * b := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [e, hrel, neg_zero]
    have hsum' : ∑ b ∈ B, (- ε b) = 6 := by
      rw [Finset.sum_neg_distrib, h0]
      norm_num
    exact (six_contra hcard h6 h7 _ hs' hrel' hsum').elim

/-- Sign normalisation: the representative congruent to `1` modulo `6`. -/
def hat (y : ℤ) : ℤ := if y % 6 = 1 then y else -y

theorem mod6_cases {y : ℤ} (h1 : Odd y) (h3 : ¬ (3 : ℤ) ∣ y) : y % 6 = 1 ∨ y % 6 = 5 := by
  obtain ⟨k, hk⟩ := h1
  have e2 : y % 6 % 2 = y % 2 := Int.emod_emod_of_dvd y (by norm_num)
  have e3 : y % 6 % 3 = y % 3 := Int.emod_emod_of_dvd y (by norm_num)
  have o2 : y % 2 = 1 := by omega
  have o3 : y % 3 ≠ 0 := fun h0 => h3 (Int.dvd_of_emod_eq_zero h0)
  have hr := Int.emod_nonneg y (by norm_num : (6 : ℤ) ≠ 0)
  have hr2 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 6)
  rw [← e2] at o2
  rw [← e3] at o3
  generalize y % 6 = r at o2 o3 hr hr2 ⊢
  omega

theorem hat_mod {y : ℤ} (h1 : Odd y) (h3 : ¬ (3 : ℤ) ∣ y) : hat y % 6 = 1 := by
  unfold hat
  rcases mod6_cases h1 h3 with h | h
  · rw [if_pos h]
    exact h
  · rw [if_neg (by omega)]
    omega

theorem abs_hat {y : ℤ} (hy : 0 < y) : |hat y| = y := by
  unfold hat
  split_ifs
  · exact abs_of_pos hy
  · rw [abs_neg]
    exact abs_of_pos hy

/-- `X` has no `k`-subset without relation. -/
def NoBig (X : Finset ℤ) (k : ℕ) : Prop := ∀ D ⊆ X, D.card = k → ¬ NoRel D

theorem C_of_good {m n : ℕ}
    (hgood : ∀ Z : Finset ℤ, (∀ z ∈ Z, z % 6 = 1) → n < Z.card →
      ∃ B ⊆ Z, B.card = m ∧ NoRel B)
    (Y : Finset ℤ) (hY : ∀ y ∈ Y, 0 < y ∧ Odd y ∧ ¬ (3 : ℤ) ∣ y) (hno : NoBig Y m) :
    Y.card ≤ n := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hinj : Set.InjOn hat (Y : Set ℤ) := by
    intro a ha b hb hab
    have h1 := abs_hat (hY a (Finset.mem_coe.1 ha)).1
    have h2 := abs_hat (hY b (Finset.mem_coe.1 hb)).1
    rw [← h1, ← h2, hab]
  have hcard : (Y.image hat).card = Y.card := Finset.card_image_of_injOn hinj
  obtain ⟨B, hBs, hBc, hBn⟩ := hgood (Y.image hat)
    (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact hat_mod (hY y hy).2.1 (hY y hy).2.2)
    (by omega)
  have habs : ∀ w ∈ B, |w| ∈ Y ∧ w ≠ 0 ∧ hat |w| = w := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hBs hw)
    have h := abs_hat (hY y hy).1
    refine ⟨by rw [h]; exact hy, ?_, by rw [h]⟩
    intro h0
    rw [h0, abs_zero] at h
    have hp := (hY y hy).1
    omega
  have hinj2 : ∀ a ∈ B, ∀ b ∈ B, |a| = |b| → a = b := by
    intro a ha b hb hab
    have h1 := (habs a ha).2.2
    have h2 := (habs b hb).2.2
    rw [← h1, ← h2, hab]
  refine hno (B.image (fun w => |w|)) ?_ ?_ ?_
  · intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hd
    exact (habs w hw).1
  · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj2 a (Finset.mem_coe.1 ha) b
      (Finset.mem_coe.1 hb) h), hBc]
  · intro ε hs hrel
    rw [Finset.sum_image hinj2] at hrel
    have hs' : Sgn (fun w => if 0 < w then ε w else - ε (-w)) B := by
      intro w hw
      have hmem : |w| ∈ B.image (fun w => |w|) := Finset.mem_image_of_mem _ hw
      have h := hs _ hmem
      by_cases hpos : 0 < w
      · simp only [hpos, if_true]
        rwa [abs_of_pos hpos] at h
      · simp only [hpos, if_false]
        have hneg : w < 0 := lt_of_le_of_ne (not_lt.1 hpos) (habs w hw).2.1
        rw [abs_of_neg hneg] at h
        rcases h with h | h | h <;> simp [h]
    have hrel' : ∑ w ∈ B, (if 0 < w then ε w else - ε (-w)) * w = 0 := by
      refine Eq.trans ?_ hrel
      apply Finset.sum_congr rfl
      intro w hw
      by_cases hpos : 0 < w
      · rw [if_pos hpos, abs_of_pos hpos]
      · have hneg : w < 0 := lt_of_le_of_ne (not_lt.1 hpos) (habs w hw).2.1
        rw [if_neg hpos, abs_of_neg hneg]
        ring
    have h0 := hBn _ hs' hrel'
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hd
    have h := h0 w hw
    by_cases hpos : 0 < w
    · simp only [hpos, if_true] at h
      rwa [abs_of_pos hpos]
    · have hneg : w < 0 := lt_of_le_of_ne (not_lt.1 hpos) (habs w hw).2.1
      simp only [hpos, if_false] at h
      rw [abs_of_neg hneg]
      linarith

theorem good2 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 0 < Z.card) :
    ∃ B ⊆ Z, B.card = 0 + 2 ∧ NoRel B := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by simpa using h)
  have hc : ({x, y} : Finset ℤ).card = 2 := Finset.card_pair hxy
  refine ⟨{x, y}, ?_, hc, ?_⟩
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> assumption
  · apply noRel_of_good _ (by omega) (balFree_two hxy) (by omega) (by omega)
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hZ _ hx
    · exact hZ _ hy

theorem good_of_has {Z : Finset ℤ} (hZ : ∀ z ∈ Z, z % 6 = 1) {j : ℕ} (hj : j ≤ 5)
    (h : Has Z j ∅) : ∃ B ⊆ Z, B.card = j ∧ NoRel B := by
  obtain ⟨B, hBs, hBc, hBb, -⟩ := h
  exact ⟨B, hBs, hBc, noRel_of_good (fun b hb => hZ b (hBs hb)) (by omega) hBb (by omega)
    (by omega)⟩

theorem good3 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 1 < Z.card) :
    ∃ B ⊆ Z, B.card = 1 + 2 ∧ NoRel B :=
  good_of_has hZ (by norm_num) (H3' Z (by norm_num at h; omega))

theorem good4 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 2 < Z.card) :
    ∃ B ⊆ Z, B.card = 2 + 2 ∧ NoRel B :=
  good_of_has hZ (by norm_num) (H4 Z ∅ (by simp) (by norm_num at h; omega))

theorem good5 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 3 < Z.card) :
    ∃ B ⊆ Z, B.card = 3 + 2 ∧ NoRel B :=
  good_of_has hZ (by norm_num) (H5 Z ∅ (by simp) (by norm_num at h; omega))

theorem good6 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 4 < Z.card) :
    ∃ B ⊆ Z, B.card = 4 + 2 ∧ NoRel B := by
  obtain ⟨B, hBs, hBc, hBb, hB0⟩ := H6 Z {0} (by simp) (by norm_num at h; omega)
  refine ⟨B, hBs, hBc, noRel_of_good (fun b hb => hZ b (hBs hb)) (by omega) hBb ?_ (by omega)⟩
  intro _ h0
  exact hB0 (by rw [h0]; simp)

theorem good7 (Z : Finset ℤ) (hZ : ∀ z ∈ Z, z % 6 = 1) (h : 2 ^ 5 < Z.card) :
    ∃ B ⊆ Z, B.card = 5 + 2 ∧ NoRel B := by
  obtain ⟨B, hBs, hBc, hBb, -, hBk⟩ := K7 Z ∅ 0 (by simp) (by norm_num at h; omega)
  refine ⟨B, hBs, hBc, noRel_of_good (fun b hb => hZ b (hBs hb)) (by omega) hBb (by omega) ?_⟩
  intro _
  rwa [add_zero] at hBk

theorem noRel_singleton {x : ℤ} (hx : x ≠ 0) : NoRel {x} := by
  intro ε _ hrel b hb
  rw [Finset.sum_singleton] at hrel
  rw [Finset.mem_singleton.1 hb]
  rcases mul_eq_zero.1 hrel with h | h
  · exact h
  · exact absurd h hx

/-- One extra element outside the multiples of p extends any independent
subset of the multiples. No primality assumption is needed. -/
private lemma extend_level {p x : ℤ} {D : Finset ℤ} (hd : ∀ d ∈ D, p ∣ d)
    (hx : ¬ p ∣ x) (h : NoRel D) : NoRel (insert x D) := by
  have hn : x ∉ D := fun hh => hx (hd x hh)
  intro ε hs hr
  rw [sum_insert hn] at hr
  have hp : p ∣ ∑ d ∈ D, ε d * d := dvd_sum fun d hd' => dvd_mul_of_dvd_right (hd _ hd') _
  have he : p ∣ ε x * x := by rw [eq_neg_of_add_eq_zero_left hr]; exact dvd_neg.mpr hp
  have hz : ε x = 0 := by
    rcases hs x (mem_insert_self _ _) with h0 | h1 | hm
    · exact h0
    · exact False.elim (hx (by simpa [h1] using he))
    · exact False.elim (hx (by simpa [hm] using he))
  rw [hz, zero_mul, zero_add] at hr
  intro d hd'
  rcases mem_insert.mp hd' with rfl | hh
  · exact hz
  · exact h _ (fun y hy => hs y (mem_insert_of_mem hy)) hr d hh

private lemma scaled {p : ℤ} (hp : 1 < p) {D : Finset ℤ} (h : NoRel D) :
    NoRel (D.image (p * ·)) := by
  have hn : p ≠ 0 := by omega
  intro ε hs hr
  rw [sum_image (fun _ _ _ _ => mul_left_cancel₀ hn)] at hr
  have eq : p * (∑ i ∈ D, ε (p * i) * i) = 0 := by
    rw [mul_sum, ← hr]
    exact sum_congr rfl fun i _ => by ring
  have hh := h (fun i => ε (p*i)) (fun i hi => hs _ (mem_image_of_mem _ hi))
    ((mul_eq_zero.mp eq).resolve_left hn)
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact hh i hi

/-- Generic layer estimate. First divide out any common powers of p. At
the first occupied level the remaining multiples lose one dimension.
The same argument works inside the positive odds with p = 3 and among
all positive integers with p = 2. -/
private theorem layer (p : ℤ) (hp : 1 < p) (P : ℤ → Prop)
    (hP : ∀ x, P x → 0 < x) (halve : ∀ x, P x → p ∣ x → P (x / p))
    (k a b : ℕ)
    (units : ∀ O : Finset ℤ, (∀ x ∈ O, P x ∧ ¬ p ∣ x) → NoBig O (k+2) → O.card ≤ a)
    (prev : ∀ E : Finset ℤ, (∀ x ∈ E, P x) → NoBig E (k+1) → E.card ≤ b)
    (X : Finset ℤ) (hX : ∀ x ∈ X, P x) (hbad : NoBig X (k+2)) :
    X.card ≤ a+b := by
  classical
  suffices result : ∀ n : ℕ, ∀ Y : Finset ℤ, (∀ y ∈ Y, P y) → NoBig Y (k+2) →
      (∀ y ∈ Y, y ≤ n) → Y.card ≤ a+b by
    apply result (∑ x ∈ X, x.toNat) X hX hbad
    intro x hx
    have h := single_le_sum (f := fun x : ℤ => x.toNat) (fun i _ => Nat.zero_le _) hx
    omega
  intro n
  induction n with
  | zero =>
    intro Y hy _ hle
    have : Y = ∅ := eq_empty_iff_forall_notMem.mpr fun y h => by
      have := hP y (hy y h)
      have := hle y h
      omega
    simp [this]
  | succ n ih =>
    intro Y hy hn hle
    by_cases h : ∃ x ∈ Y, ¬ p ∣ x
    · obtain ⟨x,hx,hu⟩ := h
      let E := Y.filter (fun y => p ∣ y)
      have he : E.card ≤ b := by
        apply prev E (fun y h => hy y (mem_filter.mp h).1)
        intro D hD hc hr
        have hd (d) (hd : d ∈ D) := (mem_filter.mp (hD hd)).2
        have hxd : x ∉ D := fun h => hu (hd x h)
        exact hn (insert x D) (insert_subset hx (hD.trans (filter_subset _ _)))
          (by rw [card_insert_of_notMem hxd, hc]) (extend_level hd hu hr)
      have ho := units (Y.filter (fun y => ¬ p ∣ y))
        (fun y h => ⟨hy y (mem_filter.mp h).1, (mem_filter.mp h).2⟩)
        (fun D hD => hn D (hD.trans (filter_subset _ _)))
      rw [← card_filter_add_card_filter_not (s := Y) (fun y => p ∣ y), add_comm]
      exact Nat.add_le_add ho he
    push Not at h
    let Z := Y.image (· / p)
    have hmul (y) (h' : y ∈ Y) : p * (y / p) = y := Int.mul_ediv_cancel' (h _ h')
    have hi : Set.InjOn (fun y => y / p) Y := by
      intro u hu v hv eq
      exact (hmul u hu).symm.trans ((congrArg (p * ·) eq).trans (hmul v hv))
    rw [← card_image_of_injOn hi]
    apply ih Z
    · intro z hz
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hz
      exact halve _ (hy _ hy') (h _ hy')
    · intro D hD hc hr
      have hsub : D.image (p * ·) ⊆ Y := by
        intro d hd
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
        obtain ⟨y,hy',rfl⟩ := mem_image.mp (hD hz)
        rwa [hmul _ hy']
      exact hn _ hsub ((card_image_of_injective _ (fun _ _ =>
        mul_left_cancel₀ (show p ≠ 0 by omega))).trans hc) (scaled hp hr)
    · intro z hz
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hz
      have hpos := hP _ (halve _ (hy _ hy') (h _ hy'))
      have hlt : y / p < y := by
        calc
          y / p < p * (y / p) := by nlinarith
          _ = y := hmul y hy'
      have := hle y hy'
      omega

private lemma dimension_zero (X : Finset ℤ) (hX : ∀ x ∈ X, 0 < x)
    (h : NoBig X 1) : X.card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun x hx =>
    h {x} (singleton_subset_iff.mpr hx) (card_singleton _) (noRel_singleton (hX x hx).ne')

private theorem odd_bound (k : ℕ) (hk : k ≤ 6) (X : Finset ℤ)
    (hx : ∀ x ∈ X, 0 < x ∧ Odd x) (hn : NoBig X (k+1)) :
    X.card + 1 ≤ 2^k := by
  induction k generalizing X with
  | zero => simp [dimension_zero X (fun x h => (hx x h).1) hn]
  | succ k ih =>
    have c : ∀ O : Finset ℤ, (∀ y ∈ O, (0 < y ∧ Odd y) ∧ ¬ (3 : ℤ) ∣ y) →
        NoBig O (k+2) → O.card ≤ 2^k := by
      intro O ho hb
      have ht : ∀ y ∈ O, 0 < y ∧ Odd y ∧ ¬ (3 : ℤ) ∣ y :=
        fun y hy => ⟨(ho y hy).1.1,(ho y hy).1.2,(ho y hy).2⟩
      have h5 : k ≤ 5 := by omega
      interval_cases k
      · exact C_of_good good2 O ht hb
      · exact C_of_good good3 O ht hb
      · exact C_of_good good4 O ht hb
      · exact C_of_good good5 O ht hb
      · exact C_of_good good6 O ht hb
      · exact C_of_good good7 O ht hb
    have h := layer 3 (by decide) (fun y => 0 < y ∧ Odd y) (fun _ h => h.1)
      (by simp only [Int.odd_iff]; omega) k _ (2^k-1) c
      (fun Y hy hb => by have := ih (by omega) Y hy hb; omega) X hx hn
    rw [pow_succ]
    have : 0 < (2 : ℕ)^k := by positivity
    omega

private theorem total_bound (k : ℕ) (hk : k ≤ 6) (X : Finset ℤ)
    (hx : ∀ x ∈ X, 0 < x) (hn : NoBig X (k+1)) :
    X.card + k + 2 ≤ 2^(k+1) := by
  induction k generalizing X with
  | zero => simp [dimension_zero X hx hn]
  | succ k ih =>
    have c : ∀ O : Finset ℤ, (∀ y ∈ O, 0 < y ∧ ¬ (2 : ℤ) ∣ y) →
        NoBig O (k+2) → O.card ≤ 2^(k+1)-1 := by
      intro O ho hb
      have := odd_bound (k+1) hk O (fun y hy => by
        have := ho y hy
        rw [Int.odd_iff]
        omega) hb
      omega
    have h := layer 2 (by decide) (fun y => 0 < y) (fun _ h => h) (by omega)
      k _ (2^(k+1)-(k+2)) c
      (fun Y hy hb => by have := ih (by omega) Y hy hb; omega) X hx hn
    rw [pow_succ _ (k+1)]
    have hpow : k+2 ≤ 2^(k+1) := Nat.lt_two_pow_self
    omega
/-- Strict positivity on a finite list is an open condition on the values of a
rational linear functional on a Hamel basis. Approximate the inclusion map. -/
private lemma project (V : Finset ℝ) (hv : ∀ x ∈ V, 0 < x) :
    ∃ g : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ V, 0 < g x := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  let b := Module.Free.chooseBasis ℚ ℝ
  let L (x : ℝ) (v : ι → ℝ) :=
    ∑ i ∈ (b.repr x).support, (b.repr x i : ℝ) * v i
  let U := ⋂ x ∈ V, {v : ι → ℝ | 0 < L x v}
  have ho : IsOpen U := by
    refine isOpen_biInter_finset fun x _ => isOpen_lt continuous_const ?_
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hne : U.Nonempty := by
    refine ⟨fun i => b i, Set.mem_iInter₂.mpr fun x hx => ?_⟩
    change 0 < ∑ i ∈ (b.repr x).support, (b.repr x i : ℝ) * b i
    have h := b.linearCombination_repr x
    rw [Finsupp.linearCombination_apply] at h
    simp only [Finsupp.sum, Rat.smul_def] at h
    rw [h]
    exact hv x hx
  have hd : DenseRange (Pi.map fun _ : ι => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨v, h⟩ := hd.exists_mem_open ho hne
  let g := b.constr ℚ v
  refine ⟨g, fun x hx => ?_⟩
  have ht := Set.mem_iInter₂.mp h x hx
  change 0 < ∑ i ∈ (b.repr x).support, (b.repr x i : ℝ) * (v i : ℝ) at ht
  have he := congrArg g (b.linearCombination_repr x)
  rw [Finsupp.linearCombination_apply] at he
  simp only [Finsupp.sum, map_sum, map_smul, g, Module.Basis.constr_basis, smul_eq_mul] at he
  change 0 < (b.constr ℚ v) x
  rw [← he]
  exact_mod_cast ht

/-- Preserve the order of a finite positive set and pull back dissociated
subsets. Denominator clearing and pullback follow @MrSeizy's exists_int_model. -/
private theorem positive_model (A : Finset ℝ) (hpos : ∀ x ∈ A, 0 < x) :
    ∃ φ : ℝ → ℤ, Set.InjOn φ A ∧ (∀ x ∈ A, 0 < φ x) ∧
      ∀ B ⊆ A, AddDissociated ((B.image φ : Finset ℤ) : Set ℤ) →
        AddDissociated (B : Set ℝ) := by
  classical
  let V := A ∪ (((A ×ˢ A).image fun p ↦ p.2 - p.1).filter (0 < ·))
  obtain ⟨g, hg⟩ := project V (fun x hx =>
    (mem_union.mp hx).elim (hpos x) (fun h => (mem_filter.mp h).2))
  have hginj : Set.InjOn g A := by
    have lt {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (h : x < y) : g x < g y := by
      have hh := hg (y-x) (mem_union_right _ (mem_filter.mpr
        ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,sub_pos.mpr h⟩))
      rwa [map_sub,sub_pos] at hh
    intro x hx y hy he
    exact le_antisymm (le_of_not_gt (fun h => (lt hy hx h).ne he.symm))
      (le_of_not_gt (fun h => (lt hx hy h).ne he))
  set N : ℕ := ∏ a ∈ A, (g a).den with hN
  have hint : ∀ a ∈ A, ∃ z : ℤ, (z : ℚ) = N * g a := by
    intro a ha
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun a ↦ (g a).den) ha
    refine ⟨c * (g a).num, ?_⟩
    rw [hN, hc]
    push_cast
    have := Rat.mul_den_eq_num (g a)
    rw [← this]; ring
  set φ : ℝ → ℤ := fun x ↦ ⌊(N : ℚ) * g x⌋ with hφ
  have hφ' : ∀ a ∈ A, (φ a : ℚ) = N * g a := by
    intro a ha
    obtain ⟨z, hz⟩ := hint a ha
    simp only [hφ]
    rw [← hz, Int.floor_intCast]
  have hNpos : (0 : ℚ) < N := by
    have : 0 < N := Finset.prod_pos fun a _ ↦ (g a).den_pos
    exact_mod_cast this
  have hφinj : Set.InjOn φ A := by
    intro x hx y hy hxy
    apply hginj hx hy
    have : (N : ℚ) * g x = N * g y := by rw [← hφ' x hx, ← hφ' y hy, hxy]
    exact mul_left_cancel₀ hNpos.ne' this
  refine ⟨φ, hφinj, ?_, ?_⟩
  · intro x hx
    have hp := mul_pos hNpos (hg x (mem_union_left _ hx))
    rw [← hφ' x hx] at hp
    exact_mod_cast hp
  intro B hB hdiss t ht u hu hsum
  have ht' : t ⊆ B := coe_subset.1 ht
  have hu' : u ⊆ B := coe_subset.1 hu
  have hsumφ : ∀ s : Finset ℝ, s ⊆ B →
      ((∑ y ∈ s.image φ, y : ℤ) : ℚ) = N * g (∑ x ∈ s, x) := by
    intro s hs
    rw [sum_image (fun x hx y hy h ↦ hφinj (hB (hs hx)) (hB (hs hy)) h), Int.cast_sum,
      map_sum, mul_sum]
    exact sum_congr rfl fun x hx ↦ hφ' x (hB (hs hx))
  have heq : ∑ y ∈ t.image φ, y = ∑ y ∈ u.image φ, y := by
    have h1 : ((∑ y ∈ t.image φ, y : ℤ) : ℚ) = ((∑ y ∈ u.image φ, y : ℤ) : ℚ) := by
      rw [hsumφ t ht', hsumφ u hu']
      have : ∑ x ∈ t, x = ∑ x ∈ u, x := hsum
      rw [this]
    exact_mod_cast h1
  have himg : t.image φ = u.image φ :=
    hdiss (coe_subset.2 (image_subset_image ht')) (coe_subset.2 (image_subset_image hu')) heq
  ext x
  constructor
  · intro hx
    have h1 : φ x ∈ u.image φ := himg ▸ mem_image_of_mem φ hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 h1
    have h2 := hφinj (hB (hu' hy)) (hB (ht' hx)) hyx
    rwa [← h2]
  · intro hx
    have h1 : φ x ∈ t.image φ := himg ▸ mem_image_of_mem φ hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 h1
    have h2 := hφinj (hB (ht' hy)) (hB (hu' hx)) hyx
    rwa [← h2]


private theorem real_bound (k : ℕ) (hk : k ≤ 6) (A : Finset ℝ)
    (hp : ∀ a ∈ A, 0 < a)
    (hd : ∀ B ⊆ A, AddDissociated (B : Set ℝ) → B.card ≤ k) :
    A.card + k + 2 ≤ 2^(k+1) := by
  classical
  obtain ⟨φ,hi,hpos,hback⟩ := positive_model A hp
  rw [← card_image_of_injOn hi]
  refine total_bound k hk _ ?_ ?_
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hpos a ha
  · intro D hD hc hn
    let B := A.filter fun a => φ a ∈ D
    have sub : B ⊆ A := filter_subset _ _
    have eq : B.image φ = D := by
      ext d
      constructor
      · intro h
        obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp ha).2
      · intro h
        obtain ⟨a,ha,rfl⟩ := mem_image.mp (hD h)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,h⟩)
    have hh := hd B sub (hback B sub (by rw [eq]; exact diss_of_noRel hn))
    rw [← eq, card_image_of_injOn (hi.mono (coe_subset.mpr sub))] at hc
    omega

end OMA.E963H1

theorem OMA.solution : OMA.R_Erdos963_erdos_963_variants_positive_R3.H1 := by
  intro k _ hk A hp hd
  have := OMA.E963H1.real_bound k hk A hp hd
  omega
