import OMAReductions.R_opg_strong_colorability_R2
import Mathlib

/-!
# Strong 2D-colorability for `1 ≤ D ≤ 2` (`opg-strong-colorability.R2.H1`)

Proves `OMA.R_opg_strong_colorability_R2.H1`: every finite simple graph `G` with `G.maxDegree ≤ D`
(`1 ≤ D ≤ 2`) and every vertex partition of `S ⊆ V` into blocks of size at most `2 * D` admits
a proper `(2 * D)`-coloring that is injective on every block.

- **`D = 1`:** The union of `G` and the block-pair matching is a union of two matchings, hence
  has no odd closed walks and is 2-colorable by BFS distance parity.
- **`D = 2`:** Uses the `C₅`-orthogonality / mod-5 Swap Lemma over `𝔽₅`:
  1. For any multigraph `Γ` of maximum degree `≤ 3` on `4m` vertices and any `K₄`-partition `H`,
     define the mod-5 sum
     `invC Γ H = ∑ x : V → ZMod 5, (∏ v, x v) * polyGamma Γ x * ∏ b, vand4 (x (H b))`.
     Any nonzero value of `invC Γ H` immediately yields a coloring `x : V → {1, 2, 3, 4}` proper
     for both `Γ` and `H` (since `∏ v, x v ≠ 0` forbids `0`).
  2. By `C₅`-invariance (`x ↦ x + 1`) of `polyGamma Γ` and `vand4`, swapping one vertex between
     two `K₄`-blocks negates `invC Γ H` mod 5 (verified via an explicit 41-entry coboundary
     witness in `(𝔽₅⁴)⊗⁴`). Hence `invC Γ H ≠ 0` is independent of the partition `H`.
  3. Adjacent and disjoint two-digon contractions each multiply `invC` by `4 ≡ -1 (mod 5)`.
  4. Padding `G` with dummy isolated vertices (and at most one extra dummy `K₄`-block) embeds `G`
     into a disjoint union of cycles of total length `4m'`, which embeds into a cubic multigraph
     built from the five nonzero base graphs `N₄` (`invC = 3`), `Θ₂ ⊔ Θ₂` (`1`), `P₈` (`2`),
     `P₆ ⊔ Θ₂` (`1`), and `P₆ ⊔ P₆` (`1`) via two-digon subdivisions.
-/

namespace OMA.P_opg_strong_colorability_R2_H1

open Finset SimpleGraph
open scoped BigOperators Matrix

/-! ## Section 1: The `D = 1` case (union of two matchings is 2-colorable) -/

private lemma exists_walk_dist {V : Type} (H : SimpleGraph V) {r v : V} (hr : H.Reachable r v) :
    ∃ p : H.Walk r v, p.length = H.dist r v := by
  classical
  obtain ⟨p⟩ := hr
  have hne : (Set.range (Walk.length : H.Walk r v → ℕ)).Nonempty := ⟨p.length, p, rfl⟩
  have hmem := Nat.sInf_mem hne
  rw [← H.dist_eq_sInf] at hmem
  exact hmem

private lemma walk_cons_snoc {V : Type} {H : SimpleGraph V} :
    ∀ {a b : V} (w : H.Walk a b), 2 ≤ w.length →
      ∃ (c d : V) (h₁ : H.Adj a c) (mid : H.Walk c d) (h₂ : H.Adj d b),
        w = Walk.cons h₁ (mid.append (Walk.cons h₂ Walk.nil))
  | _, _, .nil, hlen => by simp at hlen
  | _, _, .cons _ .nil, hlen => by simp at hlen
  | _, _, .cons h₁ (.cons h₂ .nil), _ => ⟨_, _, h₁, Walk.nil, h₂, rfl⟩
  | _, _, .cons h₁ (.cons h₂ (.cons h₃ rest)), _ => by
      have hlen' : 2 ≤ (Walk.cons h₂ (Walk.cons h₃ rest)).length := by simp
      obtain ⟨c', d', hc, mid, hd, heq⟩ := walk_cons_snoc (Walk.cons h₂ (Walk.cons h₃ rest)) hlen'
      rw [heq]
      exact ⟨_, d', h₁, Walk.cons hc mid, hd, rfl⟩

private lemma walk_append_cons_nil {V : Type} {H : SimpleGraph V} {a b c d : V}
    (p : H.Walk a b) (h : H.Adj b c) (q : H.Walk c d) :
    p.append (Walk.cons h q) = (p.append (Walk.cons h Walk.nil)).append q := by
  induction p with
  | nil => rfl
  | cons hp p' ih => exact congrArg (Walk.cons hp) (ih h)

private lemma no_odd_closed_walk_of_two_matchings {V : Type}
    (M₁ M₂ : SimpleGraph V)
    (hM₁ : ∀ x y z, M₁.Adj x y → M₁.Adj x z → y = z)
    (hM₂ : ∀ x y z, M₂.Adj x y → M₂.Adj x z → y = z) :
    ¬ ∃ (x : V) (w : (M₁ ⊔ M₂).Walk x x), w.length % 2 = 1 := by
  classical
  let H := M₁ ⊔ M₂
  intro hex
  have hexL : ∃ L : ℕ, L % 2 = 1 ∧ ∃ (x : V) (w : H.Walk x x), w.length = L := by
    rcases hex with ⟨x, w, hw⟩
    exact ⟨w.length, hw, x, w, rfl⟩
  let L₀ := Nat.find hexL
  have hL₀ := Nat.find_spec hexL
  rcases hL₀ with ⟨hL₀_odd, x₀, w₀, hw₀⟩
  have hmin : ∀ {y : V} (w : H.Walk y y), w.length % 2 = 1 → L₀ ≤ w.length := fun w hw =>
    Nat.find_min' hexL ⟨hw, _, w, rfl⟩
  have h_no_bt_mid : ∀ {a : V} (pre : H.Walk x₀ a) {b c : V}
      (h₁ : H.Adj a b) (h₂ : H.Adj b c) (post : H.Walk c x₀),
      w₀ = pre.append (Walk.cons h₁ (Walk.cons h₂ post)) → a ≠ c := by
    intro a pre b c h₁ h₂ post heq hac
    subst hac
    let w' : H.Walk x₀ x₀ := pre.append post
    have hlen : w'.length + 2 = w₀.length := by
      rw [heq]; simp [Walk.length_append, w']; omega
    have hle := hmin w' (by omega)
    omega
  have hw₀_ge2 : 2 ≤ w₀.length := by
    cases w₀ with
    | nil => simp at hw₀; omega
    | @cons _ b _ h₁ rest =>
      cases rest with
      | nil => exact absurd h₁ (H.loopless.irrefl x₀)
      | @cons _ c _ h₂ rest2 => simp [Walk.length_cons]
  obtain ⟨b₀, d₀, h_first, mid₀, h_last, hw₀_eq⟩ := walk_cons_snoc w₀ hw₀_ge2
  have h_first_last : b₀ ≠ d₀ := by
    intro hbd; subst hbd
    have hlen : mid₀.length + 2 = w₀.length := by rw [hw₀_eq]; simp [Walk.length_append]
    have hle := hmin mid₀ (by omega)
    omega
  have h_alt : ∀ {c d : V} (mid : H.Walk c d) {a : V} (pre : H.Walk x₀ a)
      (h₁ : H.Adj a c) (h₂ : H.Adj d x₀),
      w₀ = pre.append (Walk.cons h₁ (mid.append (Walk.cons h₂ Walk.nil))) →
      ∀ (t₁ : Bool), (if t₁ then M₁.Adj a c else M₂.Adj a c) →
        let t₂ := xor t₁ (mid.length % 2 == 0)
        (if t₂ then M₁.Adj d x₀ else M₂.Adj d x₀) := by
    intro c d mid
    induction mid with
    | nil =>
      intro a pre h₁ h₂ heq t₁ ht₁
      have hne : a ≠ x₀ := h_no_bt_mid pre h₁ h₂ Walk.nil heq
      cases t₁
      · simp only [Bool.false_eq_true, ↓reduceIte, Walk.length_nil, Nat.zero_mod,
          beq_self_eq_true, Bool.false_xor] at ht₁ ⊢
        rcases h₂ with hm1 | hm2
        · exact hm1
        · exact absurd (hM₂ _ a x₀ ht₁.symm hm2) hne
      · simp only [↓reduceIte, Walk.length_nil, Nat.zero_mod, beq_self_eq_true,
          Bool.true_xor] at ht₁ ⊢
        rcases h₂ with hm1 | hm2
        · exact absurd (hM₁ _ a x₀ ht₁.symm hm1) hne
        · exact hm2
    | @cons c c' d hm rest ih =>
      intro a pre h₁ h₂ heq t₁ ht₁
      have hne : a ≠ c' := h_no_bt_mid pre h₁ hm (rest.append (Walk.cons h₂ Walk.nil)) heq
      have htm : if !t₁ then M₁.Adj c c' else M₂.Adj c c' := by
        cases t₁
        · simp only [Bool.not_false, ↓reduceIte] at ht₁ ⊢
          rcases hm with hm1 | hm2
          · exact hm1
          · exact absurd (hM₂ c a c' ht₁.symm hm2) hne
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht₁ ⊢
          rcases hm with hm1 | hm2
          · exact absurd (hM₁ c a c' ht₁.symm hm1) hne
          · exact hm2
      have heq' : w₀ = (pre.append (Walk.cons h₁ Walk.nil)).append
          (Walk.cons hm (rest.append (Walk.cons h₂ Walk.nil))) := by
        rw [heq]
        exact walk_append_cons_nil pre h₁ (Walk.cons hm (rest.append (Walk.cons h₂ Walk.nil)))
      have h_ih := ih (pre.append (Walk.cons h₁ Walk.nil)) hm h₂ heq' (!t₁) htm
      have h_xor : xor (!t₁) (rest.length % 2 == 0) =
          xor t₁ ((Walk.cons hm rest).length % 2 == 0) := by
        simp only [Walk.length_cons]
        rcases Nat.mod_two_eq_zero_or_one rest.length with hmod | hmod <;>
          cases t₁ <;> simp [Nat.add_mod, hmod]
      rwa [← h_xor]
  have hmid_odd : mid₀.length % 2 = 1 := by
    have hlen : w₀.length = mid₀.length + 2 := by rw [hw₀_eq]; simp [Walk.length_append]
    omega
  have h_even_false : (mid₀.length % 2 == 0) = false := by rw [hmid_odd]; rfl
  rcases h_first with hm1 | hm2
  · have h_last_m1 := h_alt mid₀ Walk.nil (Or.inl hm1) h_last hw₀_eq true hm1
    simp only [h_even_false, Bool.true_xor] at h_last_m1
    exact h_first_last (hM₁ x₀ b₀ d₀ hm1 h_last_m1.symm)
  · have h_last_m2 := h_alt mid₀ Walk.nil (Or.inr hm2) h_last hw₀_eq false hm2
    simp only [h_even_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte] at h_last_m2
    exact h_first_last (hM₂ x₀ b₀ d₀ hm2 h_last_m2.symm)

private lemma strong_two_color_on {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 1)
    (part : V → V) (S : Finset V) (hpart : ∀ x, (S.filter fun v => part v = x).card ≤ 2) :
    ∃ c : V → Fin 2, ∀ u ∈ S, ∀ v ∈ S,
      (G.Adj u v ∨ (part u = part v ∧ u ≠ v)) → c u ≠ c v := by
  classical
  let M₁ : SimpleGraph ↥S := G.induce (S : Set V)
  let M₂ : SimpleGraph ↥S :=
    { Adj := fun u v => part u.1 = part v.1 ∧ u.1 ≠ v.1
      symm := ⟨fun _ _ ⟨hp, hne⟩ => ⟨hp.symm, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, hne⟩ => hne rfl⟩ }
  have hM₁ : ∀ x y z : ↥S, M₁.Adj x y → M₁.Adj x z → y = z := by
    intro x y z hxy hxz
    apply Subtype.ext
    have hle : (G.neighborFinset x.1).card ≤ 1 := by
      rw [G.card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree x.1).trans hmax
    exact Finset.card_le_one.mp hle y.1 ((G.mem_neighborFinset _ _).mpr hxy)
      z.1 ((G.mem_neighborFinset _ _).mpr hxz)
  have hM₂ : ∀ x y z : ↥S, M₂.Adj x y → M₂.Adj x z → y = z := by
    intro x y z ⟨hpxy, hxy⟩ ⟨hpxz, hxz⟩
    by_contra hyz
    have hyz' : y.1 ≠ z.1 := fun h => hyz (Subtype.ext h)
    let B := S.filter (fun v => part v = part x.1)
    have hsub : ({x.1, y.1, z.1} : Finset V) ⊆ B := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨x.2, rfl⟩
      · exact Finset.mem_filter.mpr ⟨y.2, hpxy.symm⟩
      · exact Finset.mem_filter.mpr ⟨z.2, hpxz.symm⟩
    have hcard3 : ({x.1, y.1, z.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz']
      simp [hxy, hxz]
    have := (Finset.card_le_card hsub).trans (hpart (part x.1))
    omega
  let H := M₁ ⊔ M₂
  have h_no_odd := no_odd_closed_walk_of_two_matchings M₁ M₂ hM₁ hM₂
  let r : ↥S → ↥S := fun v => Classical.choose (H.connectedComponentMk v).exists_rep
  let cS : ↥S → Fin 2 := fun v => ⟨H.dist (r v) v % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨fun v => if hv : v ∈ S then cS ⟨v, hv⟩ else 0, ?_⟩
  intro u hu v hv hR heq
  simp only [dif_pos hu, dif_pos hv] at heq
  have huv : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hR
  have hr_eq : r ⟨u, hu⟩ = r ⟨v, hv⟩ := by
    have hcc : H.connectedComponentMk ⟨u, hu⟩ = H.connectedComponentMk ⟨v, hv⟩ :=
      ConnectedComponent.eq.mpr (Adj.reachable huv)
    simp only [r, hcc]
  have hru : H.Reachable (r ⟨u, hu⟩) ⟨u, hu⟩ :=
    ConnectedComponent.eq.mp (Classical.choose_spec (H.connectedComponentMk ⟨u, hu⟩).exists_rep)
  have hrv : H.Reachable (r ⟨u, hu⟩) ⟨v, hv⟩ := hru.trans (Adj.reachable huv)
  obtain ⟨p, hp⟩ := exists_walk_dist H hru
  obtain ⟨q, hq⟩ := exists_walk_dist H hrv
  let w : H.Walk (r ⟨u, hu⟩) (r ⟨u, hu⟩) := p.append (Walk.cons huv q.reverse)
  have hmod : H.dist (r ⟨u, hu⟩) ⟨u, hu⟩ % 2 = H.dist (r ⟨v, hv⟩) ⟨v, hv⟩ % 2 := by
    simpa [cS] using congrArg Fin.val heq
  rw [← hr_eq] at hmod
  have hlen : w.length = H.dist (r ⟨u, hu⟩) ⟨u, hu⟩ + 1 + H.dist (r ⟨u, hu⟩) ⟨v, hv⟩ := by
    simp [w, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp, hq]; omega
  exact h_no_odd ⟨r ⟨u, hu⟩, w, by omega⟩

/-! ## Section 2: `ZMod 5` Algebraic Engine & Mod-5 Swap Lemma -/

private def vand4 (a b c d : ZMod 5) : ZMod 5 :=
  (a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d)

private def eps (a b c d : Fin 4) : ZMod 5 :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else
    let inv :=
      (if b < a then 1 else 0) + (if c < a then 1 else 0) + (if d < a then 1 else 0) +
      (if c < b then 1 else 0) + (if d < b then 1 else 0) + (if d < c then 1 else 0)
    if inv % 2 = 0 then 1 else 4

private def UmatN (i j : Fin 4) : ℕ := Nat.choose j.val i.val % 5

private def UinvTN (i j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => 4 | 1, 1 => 1
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 1
  | 3, 0 => 4 | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 1
  | _, _ => 0

private def uWitnessN (a x b y : Fin 4) : ℕ :=
  (match a.val, x.val, b.val, y.val with
  | 0, 0, 0, 3 => 2 | 0, 0, 1, 0 => 4 | 0, 0, 2, 1 => 1 | 0, 0, 3, 2 => 1
  | 0, 1, 0, 2 => 1 | 0, 1, 1, 3 => 3 | 0, 1, 2, 0 => 4 | 0, 1, 3, 1 => 3
  | 0, 2, 0, 1 => 4 | 0, 2, 1, 2 => 2 | 0, 2, 2, 3 => 2 | 0, 2, 3, 0 => 4
  | 1, 0, 0, 0 => 4 | 1, 0, 1, 1 => 1 | 1, 0, 2, 2 => 3 | 1, 0, 3, 3 => 2
  | 1, 1, 0, 3 => 3 | 1, 1, 2, 1 => 1 | 1, 1, 3, 2 => 2
  | 1, 2, 0, 2 => 2 | 1, 3, 3, 0 => 1
  | 2, 0, 0, 1 => 1 | 2, 0, 1, 2 => 3 | 2, 0, 2, 3 => 4
  | 2, 1, 0, 0 => 4 | 2, 1, 1, 1 => 1 | 2, 1, 2, 2 => 4 | 2, 1, 3, 3 => 1
  | 2, 2, 0, 3 => 2 | 2, 2, 2, 1 => 3 | 2, 2, 3, 2 => 2
  | 2, 3, 2, 0 => 1
  | 3, 0, 0, 2 => 1 | 3, 0, 1, 3 => 2
  | 3, 1, 0, 1 => 3 | 3, 1, 1, 2 => 2 | 3, 1, 2, 3 => 1
  | 3, 2, 0, 0 => 4 | 3, 2, 2, 2 => 2 | 3, 2, 3, 3 => 4
  | 3, 3, 1, 0 => 1
  | _, _, _, _ => 0) % 5

private def uStep1N (a x b y : Fin 4) : ℕ :=
  (UmatN 0 y * uWitnessN a x b 0 + UmatN 1 y * uWitnessN a x b 1 +
   UmatN 2 y * uWitnessN a x b 2 + UmatN 3 y * uWitnessN a x b 3) % 5

private def uStep2N (a x b y : Fin 4) : ℕ :=
  (UinvTN 0 b * uStep1N a x 0 y + UinvTN 1 b * uStep1N a x 1 y +
   UinvTN 2 b * uStep1N a x 2 y + UinvTN 3 b * uStep1N a x 3 y) % 5

private def uStep3N (a x b y : Fin 4) : ℕ :=
  (UmatN 0 x * uStep2N a 0 b y + UmatN 1 x * uStep2N a 1 b y +
   UmatN 2 x * uStep2N a 2 b y + UmatN 3 x * uStep2N a 3 b y) % 5

private def uStep4N (a x b y : Fin 4) : ℕ :=
  (UinvTN 0 a * uStep3N 0 x b y + UinvTN 1 a * uStep3N 1 x b y +
   UinvTN 2 a * uStep3N 2 x b y + UinvTN 3 a * uStep3N 3 x b y) % 5

private lemma swap_witness_nat_0 :
    ∀ x b y : Fin 4,
      (uStep4N 0 x b y + 5 - uWitnessN 0 x b y) % 5 =
        ((if (0 : Fin 4) = x ∧ b = y then 1 else 0) + (if (0 : Fin 4) = y ∧ b = x then 1 else 0)) % 5 := by
  decide

private lemma swap_witness_nat_1 :
    ∀ x b y : Fin 4,
      (uStep4N 1 x b y + 5 - uWitnessN 1 x b y) % 5 =
        ((if (1 : Fin 4) = x ∧ b = y then 1 else 0) + (if (1 : Fin 4) = y ∧ b = x then 1 else 0)) % 5 := by
  decide

private lemma swap_witness_nat_2 :
    ∀ x b y : Fin 4,
      (uStep4N 2 x b y + 5 - uWitnessN 2 x b y) % 5 =
        ((if (2 : Fin 4) = x ∧ b = y then 1 else 0) + (if (2 : Fin 4) = y ∧ b = x then 1 else 0)) % 5 := by
  decide

private lemma swap_witness_nat_3 :
    ∀ x b y : Fin 4,
      (uStep4N 3 x b y + 5 - uWitnessN 3 x b y) % 5 =
        ((if (3 : Fin 4) = x ∧ b = y then 1 else 0) + (if (3 : Fin 4) = y ∧ b = x then 1 else 0)) % 5 := by
  decide

private lemma swap_witness_nat (a x b y : Fin 4) :
    (uStep4N a x b y + 5 - uWitnessN a x b y) % 5 =
      ((if a = x ∧ b = y then 1 else 0) + (if a = y ∧ b = x then 1 else 0)) % 5 := by
  fin_cases a
  · exact swap_witness_nat_0 x b y
  · exact swap_witness_nat_1 x b y
  · exact swap_witness_nat_2 x b y
  · exact swap_witness_nat_3 x b y

private def Umat (i j : Fin 4) : ZMod 5 := (UmatN i j : ZMod 5)

private def UinvT (i j : Fin 4) : ZMod 5 := (UinvTN i j : ZMod 5)

private def uWitness (a x b y : Fin 4) : ZMod 5 := (uWitnessN a x b y : ZMod 5)

private lemma uStep1_cast (a x b y : Fin 4) :
    (uStep1N a x b y : ZMod 5) =
      Umat 0 y * uWitness a x b 0 + Umat 1 y * uWitness a x b 1 +
      Umat 2 y * uWitness a x b 2 + Umat 3 y * uWitness a x b 3 := by
  simp only [uStep1N, Umat, uWitness, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

private lemma uStep2_cast (a x b y : Fin 4) :
    (uStep2N a x b y : ZMod 5) =
      UinvT 0 b * (uStep1N a x 0 y : ZMod 5) + UinvT 1 b * (uStep1N a x 1 y : ZMod 5) +
      UinvT 2 b * (uStep1N a x 2 y : ZMod 5) + UinvT 3 b * (uStep1N a x 3 y : ZMod 5) := by
  simp only [uStep2N, UinvT, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

private lemma uStep3_cast (a x b y : Fin 4) :
    (uStep3N a x b y : ZMod 5) =
      Umat 0 x * (uStep2N a 0 b y : ZMod 5) + Umat 1 x * (uStep2N a 1 b y : ZMod 5) +
      Umat 2 x * (uStep2N a 2 b y : ZMod 5) + Umat 3 x * (uStep2N a 3 b y : ZMod 5) := by
  simp only [uStep3N, Umat, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

private lemma uStep4_cast (a x b y : Fin 4) :
    (uStep4N a x b y : ZMod 5) =
      UinvT 0 a * (uStep3N 0 x b y : ZMod 5) + UinvT 1 a * (uStep3N 1 x b y : ZMod 5) +
      UinvT 2 a * (uStep3N 2 x b y : ZMod 5) + UinvT 3 a * (uStep3N 3 x b y : ZMod 5) := by
  simp only [uStep4N, UinvT, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

private lemma swap_witness_expanded (a x b y : Fin 4) :
    (∑ a' : Fin 4, ∑ x' : Fin 4, ∑ b' : Fin 4, ∑ y' : Fin 4,
      UinvT a' a * Umat x' x * UinvT b' b * Umat y' y * uWitness a' x' b' y') -
      uWitness a x b y =
      (if a = x ∧ b = y then 1 else 0) + (if a = y ∧ b = x then 1 else 0) := by
  have hle : uWitnessN a x b y ≤ uStep4N a x b y + 5 := by
    have hlt : uWitnessN a x b y < 5 := Nat.mod_lt _ (by decide)
    omega
  have hnat := congrArg (fun n : ℕ => (n : ZMod 5)) (swap_witness_nat a x b y)
  simp only [ZMod.natCast_mod] at hnat
  rw [Nat.cast_sub hle, Nat.cast_add] at hnat
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := rfl
  rw [h5, add_zero] at hnat
  have hrhs : ((((if a = x ∧ b = y then 1 else 0) + (if a = y ∧ b = x then 1 else 0) : ℕ) : ZMod 5)) =
      (if a = x ∧ b = y then (1 : ZMod 5) else 0) + (if a = y ∧ b = x then (1 : ZMod 5) else 0) := by
    push_cast; split_ifs <;> simp
  rw [hrhs] at hnat
  rw [← hnat]
  change _ - (uWitnessN a x b y : ZMod 5) = (uStep4N a x b y : ZMod 5) - (uWitnessN a x b y : ZMod 5)
  refine congrArg (· - (uWitnessN a x b y : ZMod 5)) ?_
  have hf1 : ∀ a' x' b' : Fin 4,
      (∑ y' : Fin 4, UinvT a' a * Umat x' x * UinvT b' b * Umat y' y * uWitness a' x' b' y') =
      UinvT a' a * Umat x' x * UinvT b' b * (uStep1N a' x' b' y : ZMod 5) := by
    intro a' x' b'
    rw [uStep1_cast, Fin.sum_univ_four]; ring
  have hf2 : ∀ a' x' : Fin 4,
      (∑ b' : Fin 4, UinvT a' a * Umat x' x * UinvT b' b * (uStep1N a' x' b' y : ZMod 5)) =
      UinvT a' a * Umat x' x * (uStep2N a' x' b y : ZMod 5) := by
    intro a' x'
    rw [uStep2_cast, Fin.sum_univ_four]; ring
  have hf3 : ∀ a' : Fin 4,
      (∑ x' : Fin 4, UinvT a' a * Umat x' x * (uStep2N a' x' b y : ZMod 5)) =
      UinvT a' a * (uStep3N a' x b y : ZMod 5) := by
    intro a'
    rw [uStep3_cast, Fin.sum_univ_four]; ring
  simp_rw [hf1, hf2, hf3]
  rw [uStep4_cast, Fin.sum_univ_four]

private lemma shift_pow_eq (j : Fin 4) (t : ZMod 5) :
    (t + 1) ^ j.val = ∑ k : Fin 4, Umat k j * t ^ k.val := by
  revert j t; decide

private def dualBasis (k : Fin 4) (t : ZMod 5) : ZMod 5 :=
  match k.val with
  | 0 => 1 - t ^ 4
  | 1 => 4 * t ^ 3
  | 2 => 4 * t ^ 2
  | _ => 4 * t

private lemma dualBasis_ortho (k j : Fin 4) :
    ∑ t : ZMod 5, dualBasis k t * t ^ j.val = if k = j then 1 else 0 := by
  revert k j; decide

private lemma sum_pow_zmod5 (k : Fin 8) :
    ∑ t : ZMod 5, t ^ k.val = if k.val = 4 then 4 else 0 := by
  revert k; decide

private lemma Umat_mul_UinvT_T (i k : Fin 4) :
    ∑ j : Fin 4, Umat i j * UinvT k j = if i = k then 1 else 0 := by
  revert i k; decide

private lemma eps_eq_det (a b c d : Fin 4) :
    eps a b c d =
      Matrix.det (Matrix.of fun i j : Fin 4 =>
        if (match i with | 0 => a | 1 => b | 2 => c | 3 => d) = j then (1 : ZMod 5) else 0) := by
  revert a b c d; decide

private lemma det_Umat :
    Matrix.det (Matrix.of Umat) = (1 : ZMod 5) := by
  decide

private lemma eps_perm_eq_sign (σ : Equiv.Perm (Fin 4)) :
    eps (σ 0) (σ 1) (σ 2) (σ 3) = (Equiv.Perm.sign σ : ZMod 5) := by
  rw [eps_eq_det, Matrix.det_apply]
  have hmatch : ∀ i : Fin 4, (match i with | 0 => σ 0 | 1 => σ 1 | 2 => σ 2 | 3 => σ 3) = σ i := by
    intro i; fin_cases i <;> rfl
  simp_rw [hmatch]
  rw [Finset.sum_eq_single σ.symm]
  · simp [Units.smul_def, zsmul_eq_mul]
  · intro τ _ hτ
    have hex : ∃ i : Fin 4, σ (τ i) ≠ i := by
      by_contra hall; push Not at hall
      apply hτ; apply Equiv.ext; intro i
      exact σ.injective (by simpa using hall i)
    obtain ⟨i, hi⟩ := hex
    have hz : (∏ j : Fin 4, (Matrix.of fun r c : Fin 4 => if σ r = c then (1 : ZMod 5) else 0) (τ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hz, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma eps_U_inv4 (d0 d1 d2 d3 : Fin 4) :
    ∑ d0' : Fin 4, ∑ d1' : Fin 4, ∑ d2' : Fin 4, ∑ d3' : Fin 4,
      eps d0' d1' d2' d3' * Umat d0' d0 * Umat d1' d1 * Umat d2' d2 * Umat d3' d3 =
      eps d0 d1 d2 d3 := by
  let dvec : Fin 4 → Fin 4 := fun i => match i with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3
  let A : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
    Matrix.of fun i j => if dvec i = j then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) (ZMod 5) := (Matrix.of Umat)ᵀ
  have hdet : (A * B).det = eps d0 d1 d2 d3 := by
    rw [Matrix.det_mul, Matrix.det_transpose, det_Umat, mul_one, eps_eq_det]
  have hAB : ∀ i j : Fin 4, (A * B) i j = Umat j (dvec i) := by
    intro i j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single (dvec i)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hdet, ← Matrix.det_transpose, Matrix.det_apply]
  let e : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun f => (f 0, f 1, f 2, f 3)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hsum :
      ∑ d0' : Fin 4, ∑ d1' : Fin 4, ∑ d2' : Fin 4, ∑ d3' : Fin 4,
        eps d0' d1' d2' d3' * Umat d0' d0 * Umat d1' d1 * Umat d2' d2 * Umat d3' d3 =
      ∑ f : Fin 4 → Fin 4,
        eps (f 0) (f 1) (f 2) (f 3) * ∏ i : Fin 4, Umat (f i) (dvec i) := by
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_four, e, Equiv.coe_fn_symm_mk, dvec]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  symm
  classical
  have hfilt :
      ∑ f : Fin 4 → Fin 4, eps (f 0) (f 1) (f 2) (f 3) * ∏ i : Fin 4, Umat (f i) (dvec i) =
      ∑ f ∈ Finset.univ.filter Function.Bijective,
        eps (f 0) (f 1) (f 2) (f 3) * ∏ i : Fin 4, Umat (f i) (dvec i) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f _ hf
    have hnotbij : ¬ Function.Bijective f := fun hb =>
      hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    have hnotinj : ¬ Function.Injective f := fun hi =>
      hnotbij ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, rfl⟩)
    have hdup : f 0 = f 1 ∨ f 0 = f 2 ∨ f 0 = f 3 ∨ f 1 = f 2 ∨ f 1 = f 3 ∨ f 2 = f 3 := by
      by_contra h
      have h01 : f 0 ≠ f 1 := fun e => h (Or.inl e)
      have h02 : f 0 ≠ f 2 := fun e => h (Or.inr (Or.inl e))
      have h03 : f 0 ≠ f 3 := fun e => h (Or.inr (Or.inr (Or.inl e)))
      have h12 : f 1 ≠ f 2 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e))))
      have h13 : f 1 ≠ f 3 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      have h23 : f 2 ≠ f 3 := fun e => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
      apply hnotinj
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (h01 hij).elim | exact (h02 hij).elim | exact (h03 hij).elim |
          exact (h12 hij).elim | exact (h13 hij).elim | exact (h23 hij).elim |
          exact (h01 hij.symm).elim | exact (h02 hij.symm).elim | exact (h03 hij.symm).elim |
          exact (h12 hij.symm).elim | exact (h13 hij.symm).elim | exact (h23 hij.symm).elim
    simp [eps, hdup]
  rw [hfilt]
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin 4)) _ => (σ : Fin 4 → Fin 4)) ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ _ τ _ h; exact Equiv.coe_fn_injective h
  · intro f hf
    exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
  · intro σ _
    rw [eps_perm_eq_sign σ, Units.smul_def, zsmul_eq_mul]
    exact congrArg ((Equiv.Perm.sign σ : ZMod 5) * ·)
      (Finset.prod_congr rfl fun i _ => hAB i (σ i))

private lemma eps_U_inv3_right (d0 d1 d2 a' : Fin 4) :
    ∑ d0' : Fin 4, ∑ d1' : Fin 4, ∑ d2' : Fin 4,
      eps d0' d1' d2' a' * Umat d0' d0 * Umat d1' d1 * Umat d2' d2 =
      ∑ a : Fin 4, UinvT a' a * eps d0 d1 d2 a := by
  have h : ∀ a : Fin 4,
      ∑ d3' : Fin 4, (∑ d0' : Fin 4, ∑ d1' : Fin 4, ∑ d2' : Fin 4,
        eps d0' d1' d2' d3' * Umat d0' d0 * Umat d1' d1 * Umat d2' d2) * Umat d3' a =
      eps d0 d1 d2 a := by
    intro a
    rw [← eps_U_inv4 d0 d1 d2 a]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d0' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1' _ => ?_
    rw [Finset.sum_comm]
  calc ∑ d0' : Fin 4, ∑ d1' : Fin 4, ∑ d2' : Fin 4,
        eps d0' d1' d2' a' * Umat d0' d0 * Umat d1' d1 * Umat d2' d2
      = ∑ d3' : Fin 4, (if d3' = a' then (1 : ZMod 5) else 0) *
          (∑ d0' : Fin 4, ∑ d1' : Fin 4, ∑ d2' : Fin 4,
            eps d0' d1' d2' d3' * Umat d0' d0 * Umat d1' d1 * Umat d2' d2) := by
        symm
        rw [Finset.sum_eq_single a']
        · simp
        · intro d3' _ hd3; simp [hd3]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    _ = ∑ d3' : Fin 4, (∑ a : Fin 4, Umat d3' a * UinvT a' a) *
          (∑ d0' : Fin 4, ∑ d1' : Fin 4, ∑ d2' : Fin 4,
            eps d0' d1' d2' d3' * Umat d0' d0 * Umat d1' d1 * Umat d2' d2) := by
        refine Finset.sum_congr rfl fun d3' _ => ?_
        rw [Umat_mul_UinvT_T]
    _ = ∑ a : Fin 4, UinvT a' a *
          (∑ d3' : Fin 4, (∑ d0' : Fin 4, ∑ d1' : Fin 4, ∑ d2' : Fin 4,
            eps d0' d1' d2' d3' * Umat d0' d0 * Umat d1' d1 * Umat d2' d2) * Umat d3' a) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d3' _ => ?_
        ring
    _ = ∑ a : Fin 4, UinvT a' a * eps d0 d1 d2 a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [h a]

private lemma eps_cycle (a b c d : Fin 4) : eps a b c d = - eps b c d a := by
  revert a b c d; decide

private lemma eps_U_inv3_left (b' d1 d2 d3 : Fin 4) :
    ∑ d1' : Fin 4, ∑ d2' : Fin 4, ∑ d3' : Fin 4,
      eps b' d1' d2' d3' * Umat d1' d1 * Umat d2' d2 * Umat d3' d3 =
      ∑ b : Fin 4, UinvT b' b * eps b d1 d2 d3 := by
  have h := eps_U_inv3_right d1 d2 d3 b'
  have hlhs :
      ∑ d1' : Fin 4, ∑ d2' : Fin 4, ∑ d3' : Fin 4,
        eps b' d1' d2' d3' * Umat d1' d1 * Umat d2' d2 * Umat d3' d3 =
      -(∑ d1' : Fin 4, ∑ d2' : Fin 4, ∑ d3' : Fin 4,
        eps d1' d2' d3' b' * Umat d1' d1 * Umat d2' d2 * Umat d3' d3) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d1' _ => Finset.sum_congr rfl fun d2' _ =>
      Finset.sum_congr rfl fun d3' _ => ?_
    rw [eps_cycle b' d1' d2' d3']; ring
  rw [hlhs, h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eps_cycle b d1 d2 d3]; ring

private lemma vand4_expand (y : Fin 4 → ZMod 5) :
    vand4 (y 0) (y 1) (y 2) (y 3) =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ZMod 5) *
        ∏ i : Fin 4, (y i) ^ (3 - (σ i).val) := by
  have h : ∀ y0 y1 y2 y3 : ZMod 5,
      vand4 y0 y1 y2 y3 =
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ZMod 5) *
          (y0 ^ (3 - (σ 0).val) * y1 ^ (3 - (σ 1).val) *
           y2 ^ (3 - (σ 2).val) * y3 ^ (3 - (σ 3).val)) := by
    intro y0 y1 y2 y3
    let M : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
      Matrix.of fun i j => (match j with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3) ^ (3 - i.val)
    have hdet : M.det = vand4 y0 y1 y2 y3 := by
      have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, M, Matrix.of_apply,
        Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, hs2, Fin.val_zero, Fin.val_one, Fin.val_two,
        Fin.isValue, vand4]
      change (-1 : ZMod 5) ^ 0 * y0 ^ (3 - 0) *
          (y1 ^ (3 - 1) * y2 ^ (3 - 2) * y3 ^ (3 - 3) - y1 ^ (3 - 1) * y3 ^ (3 - 2) * y2 ^ (3 - 3) -
           y2 ^ (3 - 1) * y1 ^ (3 - 2) * y3 ^ (3 - 3) + y2 ^ (3 - 1) * y3 ^ (3 - 2) * y1 ^ (3 - 3) +
           y3 ^ (3 - 1) * y1 ^ (3 - 2) * y2 ^ (3 - 3) - y3 ^ (3 - 1) * y2 ^ (3 - 2) * y1 ^ (3 - 3)) +
        (-1 : ZMod 5) ^ 1 * y1 ^ (3 - 0) *
          (y0 ^ (3 - 1) * y2 ^ (3 - 2) * y3 ^ (3 - 3) - y0 ^ (3 - 1) * y3 ^ (3 - 2) * y2 ^ (3 - 3) -
           y2 ^ (3 - 1) * y0 ^ (3 - 2) * y3 ^ (3 - 3) + y2 ^ (3 - 1) * y3 ^ (3 - 2) * y0 ^ (3 - 3) +
           y3 ^ (3 - 1) * y0 ^ (3 - 2) * y2 ^ (3 - 3) - y3 ^ (3 - 1) * y2 ^ (3 - 2) * y0 ^ (3 - 3)) +
        (-1 : ZMod 5) ^ 2 * y2 ^ (3 - 0) *
          (y0 ^ (3 - 1) * y1 ^ (3 - 2) * y3 ^ (3 - 3) - y0 ^ (3 - 1) * y3 ^ (3 - 2) * y1 ^ (3 - 3) -
           y1 ^ (3 - 1) * y0 ^ (3 - 2) * y3 ^ (3 - 3) + y1 ^ (3 - 1) * y3 ^ (3 - 2) * y0 ^ (3 - 3) +
           y3 ^ (3 - 1) * y0 ^ (3 - 2) * y1 ^ (3 - 3) - y3 ^ (3 - 1) * y1 ^ (3 - 2) * y0 ^ (3 - 3)) +
        (-1 : ZMod 5) ^ 3 * y3 ^ (3 - 0) *
          (y0 ^ (3 - 1) * y1 ^ (3 - 2) * y2 ^ (3 - 3) - y0 ^ (3 - 1) * y2 ^ (3 - 2) * y1 ^ (3 - 3) -
           y1 ^ (3 - 1) * y0 ^ (3 - 2) * y2 ^ (3 - 3) + y1 ^ (3 - 1) * y2 ^ (3 - 2) * y0 ^ (3 - 3) +
           y2 ^ (3 - 1) * y0 ^ (3 - 2) * y1 ^ (3 - 3) - y2 ^ (3 - 1) * y1 ^ (3 - 2) * y0 ^ (3 - 3)) =
        (y0 - y1) * (y0 - y2) * (y0 - y3) * (y1 - y2) * (y1 - y3) * (y2 - y3)
      ring
    rw [← hdet, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
    simp only [M, Matrix.of_apply]
  simpa [Fin.prod_univ_four, mul_assoc] using h (y 0) (y 1) (y 2) (y 3)

private lemma sum_vand4_monomial (d : Fin 4 → Fin 4) :
    ∑ y : Fin 4 → ZMod 5,
      (∏ i : Fin 4, y i) * vand4 (y 0) (y 1) (y 2) (y 3) *
        (∏ i : Fin 4, (y i) ^ (d i).val) =
      eps (d 0) (d 1) (d 2) (d 3) := by
  simp_rw [vand4_expand, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      ∑ y : Fin 4 → ZMod 5,
        (∏ i : Fin 4, y i) *
          ((Equiv.Perm.sign σ : ZMod 5) * ∏ i : Fin 4, (y i) ^ (3 - (σ i).val)) *
          (∏ i : Fin 4, (y i) ^ (d i).val) =
      (Equiv.Perm.sign σ : ZMod 5) * (if ∀ i : Fin 4, d i = σ i then 1 else 0) := by
    intro σ
    have hpull :
        ∑ y : Fin 4 → ZMod 5,
          (∏ i : Fin 4, y i) *
            ((Equiv.Perm.sign σ : ZMod 5) * ∏ i : Fin 4, (y i) ^ (3 - (σ i).val)) *
            (∏ i : Fin 4, (y i) ^ (d i).val) =
        (Equiv.Perm.sign σ : ZMod 5) *
          ∑ y : Fin 4 → ZMod 5, ∏ i : Fin 4, (y i) ^ (1 + (3 - (σ i).val) + (d i).val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hp : (∏ i : Fin 4, y i) * (∏ i : Fin 4, (y i) ^ (3 - (σ i).val)) *
          (∏ i : Fin 4, (y i) ^ (d i).val) =
          ∏ i : Fin 4, (y i) ^ (1 + (3 - (σ i).val) + (d i).val) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [pow_add, pow_add, pow_one]
      linear_combination (Equiv.Perm.sign σ : ZMod 5) * hp
    rw [hpull]
    refine congrArg ((Equiv.Perm.sign σ : ZMod 5) * ·) ?_
    have hprod_sum :
        (∑ y : Fin 4 → ZMod 5, ∏ i : Fin 4, (y i) ^ (1 + (3 - (σ i).val) + (d i).val)) =
        ∏ i : Fin 4, ∑ t : ZMod 5, t ^ (1 + (3 - (σ i).val) + (d i).val) := by
      let f0 : ZMod 5 → ZMod 5 := fun t => t ^ (1 + (3 - (σ 0).val) + (d 0).val)
      let f1 : ZMod 5 → ZMod 5 := fun t => t ^ (1 + (3 - (σ 1).val) + (d 1).val)
      let f2 : ZMod 5 → ZMod 5 := fun t => t ^ (1 + (3 - (σ 2).val) + (d 2).val)
      let f3 : ZMod 5 → ZMod 5 := fun t => t ^ (1 + (3 - (σ 3).val) + (d 3).val)
      let e4 : (Fin 4 → ZMod 5) ≃ ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 :=
        { toFun := fun y => (y 0, y 1, y 2, y 3)
          invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
          left_inv := fun y => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [← e4.symm.sum_comp]
      simp only [Fintype.sum_prod_type, Fin.prod_univ_four, e4, Equiv.coe_fn_symm_mk]
      change (∑ a : ZMod 5, ∑ b : ZMod 5, ∑ c : ZMod 5, ∑ t : ZMod 5,
          f0 a * f1 b * f2 c * f3 t) =
        (∑ a, f0 a) * (∑ b, f1 b) * (∑ c, f2 c) * (∑ t, f3 t)
      calc ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ c : ZMod 5, ∑ t : ZMod 5,
            f0 a * f1 b * f2 c * f3 t
          = ∑ a, ∑ b, ∑ c, (f0 a * f1 b * f2 c) * ∑ t, f3 t := by
            simp_rw [← Finset.mul_sum]
        _ = (∑ a, ∑ b, ∑ c, f0 a * f1 b * f2 c) * ∑ t, f3 t := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ a, ∑ b, (f0 a * f1 b) * ∑ c, f2 c) * ∑ t, f3 t :=
            congrArg (· * ∑ t, f3 t) (by simp_rw [← Finset.mul_sum])
        _ = (∑ a, ∑ b, f0 a * f1 b) * (∑ c, f2 c) * ∑ t, f3 t :=
            congrArg (· * ∑ t, f3 t) (by simp_rw [← Finset.sum_mul])
        _ = (∑ a, f0 a * ∑ b, f1 b) * (∑ c, f2 c) * ∑ t, f3 t :=
            congrArg (· * ∑ t, f3 t) (congrArg (· * ∑ c, f2 c) (by simp_rw [← Finset.mul_sum]))
        _ = (∑ a, f0 a) * (∑ b, f1 b) * (∑ c, f2 c) * ∑ t, f3 t :=
            congrArg (· * ∑ t, f3 t) (congrArg (· * ∑ c, f2 c) (by rw [← Finset.sum_mul]))
    rw [hprod_sum]
    have h1d : ∀ i : Fin 4,
        (∑ t : ZMod 5, t ^ (1 + (3 - (σ i).val) + (d i).val)) =
          if d i = σ i then (4 : ZMod 5) else 0 := by
      intro i
      have hlt : 1 + (3 - (σ i).val) + (d i).val < 8 := by omega
      have hs := sum_pow_zmod5 ⟨1 + (3 - (σ i).val) + (d i).val, hlt⟩
      dsimp only at hs
      rw [hs]
      have hiff : 1 + (3 - (σ i).val) + (d i).val = 4 ↔ d i = σ i := by
        constructor
        · intro h; exact Fin.ext (by omega)
        · intro h; rw [h]; omega
      simp [hiff]
    simp_rw [h1d]
    by_cases hall : ∀ i : Fin 4, d i = σ i
    · rw [if_pos hall]
      have h4 : ∀ i : Fin 4, (if d i = σ i then (4 : ZMod 5) else 0) = 4 := fun i => if_pos (hall i)
      simp_rw [h4]
      rw [Fin.prod_univ_four]
      rfl
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [hterm]
  by_cases hbij : Function.Bijective d
  · let σ₀ : Equiv.Perm (Fin 4) := Equiv.ofBijective d hbij
    rw [Finset.sum_eq_single σ₀]
    · have hall : ∀ i : Fin 4, d i = σ₀ i := fun _ => rfl
      rw [if_pos hall, mul_one]
      exact (eps_perm_eq_sign σ₀).symm
    · intro τ _ hτ
      have hne : ¬ ∀ i, d i = τ i := fun h => hτ (Equiv.ext fun i => (h i).symm)
      rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnotinj : ¬ Function.Injective d := fun hi =>
      hbij ((Fintype.bijective_iff_injective_and_card d).mpr ⟨hi, rfl⟩)
    have hdup : d 0 = d 1 ∨ d 0 = d 2 ∨ d 0 = d 3 ∨ d 1 = d 2 ∨ d 1 = d 3 ∨ d 2 = d 3 := by
      by_contra h; push Not at h
      apply hnotinj; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    rw [Finset.sum_eq_zero]
    · simp [eps, hdup]
    · intro σ _
      have hne : ¬ ∀ i, d i = σ i := by
        intro h; apply hnotinj; intro i j hij; exact σ.injective ((h i).symm.trans (hij.trans (h j)))
      rw [if_neg hne, mul_zero]

private lemma poly_fin4_unique {V : Type*} [Fintype V] [DecidableEq V]
    (c₁ c₂ : (V → Fin 4) → ZMod 5)
    (heq : ∀ x : V → ZMod 5,
      ∑ d : V → Fin 4, c₁ d * ∏ v : V, (x v) ^ (d v).val =
      ∑ d : V → Fin 4, c₂ d * ∏ v : V, (x v) ^ (d v).val) :
    c₁ = c₂ := by
  funext d₀
  have hrec : ∀ c : (V → Fin 4) → ZMod 5,
      ∑ x : V → ZMod 5, (∏ v : V, dualBasis (d₀ v) (x v)) *
        (∑ d : V → Fin 4, c d * ∏ v : V, (x v) ^ (d v).val) = c d₀ := by
    intro c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ d : V → Fin 4,
        ∑ x : V → ZMod 5, (∏ v : V, dualBasis (d₀ v) (x v)) *
          (c d * ∏ v : V, (x v) ^ (d v).val) =
        c d * (if d₀ = d then 1 else 0) := by
      intro d
      have h1 : ∀ x : V → ZMod 5,
          (∏ v : V, dualBasis (d₀ v) (x v)) * (c d * ∏ v : V, (x v) ^ (d v).val) =
          c d * ∏ v : V, (dualBasis (d₀ v) (x v) * (x v) ^ (d v).val) := by
        intro x
        rw [Finset.prod_mul_distrib]; ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (v : V) (t : ZMod 5) => dualBasis (d₀ v) t * t ^ (d v).val)]
      simp_rw [dualBasis_ortho]
      congr 1
      by_cases hdd : d₀ = d
      · subst hdd; simp
      · have hex : ∃ v, d₀ v ≠ d v := by
          by_contra h; push Not at h; exact hdd (funext h)
        obtain ⟨v, hv⟩ := hex
        rw [if_neg hdd]
        exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    simp_rw [hinner]
    rw [Finset.sum_eq_single d₀]
    · simp
    · intro d _ hd; simp [Ne.symm hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hrec c₁, ← hrec c₂]
  exact Finset.sum_congr rfl fun x _ => by rw [heq x]

/-! ### Multigraph polynomial, coefficient tensor, and `invC` -/

private def polyGamma {V : Type*} (Γ : List (V × V)) (x : V → ZMod 5) : ZMod 5 :=
  (Γ.map fun e => x e.1 - x e.2).prod

private def mdeg {V : Type*} [DecidableEq V] (Γ : List (V × V)) (v : V) : ℕ :=
  (Γ.filter fun e => e.1 = v).length + (Γ.filter fun e => e.2 = v).length

private noncomputable def edgeCoeff {V : Type*} [DecidableEq V] : List (V × V) → (V → ℕ) → ZMod 5
  | [], d => by classical exact if d = 0 then 1 else 0
  | (u, v) :: rest, d =>
      (if 0 < d u then edgeCoeff rest (Function.update d u (d u - 1)) else 0) -
      (if 0 < d v then edgeCoeff rest (Function.update d v (d v - 1)) else 0)

private lemma mdeg_cons {V : Type*} [DecidableEq V] (u v w : V) (rest : List (V × V)) :
    mdeg ((u, v) :: rest) w =
      mdeg rest w + (if u = w then 1 else 0) + (if v = w then 1 else 0) := by
  by_cases hu : u = w <;> by_cases hv : v = w <;>
    simp [mdeg, hu, hv] <;> omega

private lemma edgeCoeff_support {V : Type*} [DecidableEq V] :
    ∀ (Γ : List (V × V)) (d : V → ℕ), edgeCoeff Γ d ≠ 0 → ∀ w, d w ≤ mdeg Γ w
  | [], d, h, w => by
      classical
      simp only [edgeCoeff] at h
      split_ifs at h with hd
      · rw [hd]; exact Nat.zero_le _
      · exact absurd rfl h
  | (u, v) :: rest, d, h, w => by
      simp only [edgeCoeff] at h
      have hor : (if 0 < d u then edgeCoeff rest (Function.update d u (d u - 1)) else 0) ≠ 0 ∨
          (if 0 < d v then edgeCoeff rest (Function.update d v (d v - 1)) else 0) ≠ 0 := by
        by_contra hboth; push Not at hboth
        rw [hboth.1, hboth.2, sub_self] at h; exact h rfl
      rw [mdeg_cons]
      rcases hor with hu | hv
      · split_ifs at hu with hdu
        · have ih := edgeCoeff_support rest (Function.update d u (d u - 1)) hu w
          by_cases huw : u = w
          · subst huw; simp only [Function.update_self, ↓reduceIte] at ih ⊢; omega
          · simp only [Function.update_of_ne (Ne.symm huw)] at ih; omega
        · exact absurd rfl hu
      · split_ifs at hv with hdv
        · have ih := edgeCoeff_support rest (Function.update d v (d v - 1)) hv w
          by_cases hvw : v = w
          · subst hvw; simp only [Function.update_self, ↓reduceIte] at ih ⊢; omega
          · simp only [Function.update_of_ne (Ne.symm hvw)] at ih; omega
        · exact absurd rfl hv

private lemma mul_x_sum_fin4 {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (c : (V → ℕ) → ZMod 5) (hsupp : ∀ d, c d ≠ 0 → d u ≤ 2) (x : V → ZMod 5) :
    x u * (∑ d : V → Fin 4, c (fun w => (d w).val) * ∏ w : V, (x w) ^ (d w).val) =
      ∑ d : V → Fin 4,
        (if 0 < (d u).val then c (Function.update (fun w => (d w).val) u ((d u).val - 1)) else 0) *
          ∏ w : V, (x w) ^ (d w).val := by
  rw [Finset.mul_sum]
  let S1 : Finset (V → Fin 4) := Finset.univ.filter fun d => (d u).val ≤ 2
  let S2 : Finset (V → Fin 4) := Finset.univ.filter fun d => 0 < (d u).val
  have h1 : ∑ d : V → Fin 4, x u * (c (fun w => (d w).val) * ∏ w : V, (x w) ^ (d w).val) =
      ∑ d ∈ S1, x u * (c (fun w => (d w).val) * ∏ w : V, (x w) ^ (d w).val) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S1)
    intro d _ hd
    have hgt : ¬ (d u).val ≤ 2 := by simpa [S1] using hd
    have hc0 : c (fun w => (d w).val) = 0 := by
      by_contra hne; exact hgt (hsupp _ hne)
    simp [hc0]
  have h2 : ∑ d : V → Fin 4,
      (if 0 < (d u).val then c (Function.update (fun w => (d w).val) u ((d u).val - 1)) else 0) *
        ∏ w : V, (x w) ^ (d w).val =
      ∑ d ∈ S2,
        c (Function.update (fun w => (d w).val) u ((d u).val - 1)) *
          ∏ w : V, (x w) ^ (d w).val := by
    simp_rw [ite_mul, zero_mul]
    exact (Finset.sum_filter (s := Finset.univ) (p := fun d : V → Fin 4 => 0 < (d u).val) _).symm
  rw [h1, h2]
  refine Finset.sum_bij (fun d hd => Function.update d u ⟨(d u).val + 1, by
      have := (Finset.mem_filter.mp hd).2; omega⟩) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
    omega
  · intro d₁ hd₁ d₂ hd₂ heq
    funext w
    by_cases hwu : w = u
    · subst hwu
      have := congrFun heq w
      simp only [Function.update_self] at this
      exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
    · have := congrFun heq w
      simpa [Function.update_of_ne hwu] using this
  · intro d' hd'
    have hpos : 0 < (d' u).val := (Finset.mem_filter.mp hd').2
    refine ⟨Function.update d' u ⟨(d' u).val - 1, by omega⟩, ?_, ?_⟩
    · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
      omega
    · funext w
      by_cases hwu : w = u
      · subst hwu
        simp only [Function.update_self]
        exact Fin.ext (by dsimp; omega)
      · simp [Function.update_of_ne hwu]
  · intro d hd
    have hdu : (d u).val ≤ 2 := (Finset.mem_filter.mp hd).2
    have hupd : Function.update
        (fun w => (Function.update d u ⟨(d u).val + 1, by omega⟩ w).val) u
        ((Function.update d u ⟨(d u).val + 1, by omega⟩ u).val - 1) =
        fun w => (d w).val := by
      funext w
      by_cases hwu : w = u
      · subst hwu; simp
      · simp [Function.update_of_ne hwu]
    rw [hupd]
    have hprod : x u * ∏ w : V, (x w) ^ (d w).val =
        ∏ w : V, (x w) ^ (Function.update d u ⟨(d u).val + 1, by omega⟩ w).val := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.mul_prod_erase Finset.univ (fun w => (x w) ^ (Function.update d u _ w).val)
            (Finset.mem_univ u)]
      simp only [Function.update_self]
      rw [← mul_assoc, pow_succ']
      congr 1
      refine Finset.prod_congr rfl fun w hw => ?_
      have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
      simp [Function.update_of_ne hwu]
    linear_combination c (fun w => (d w).val) * hprod

private lemma polyGamma_eq_sum_edgeCoeff {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (Γ : List (V × V)), (∀ w, mdeg Γ w ≤ 3) → ∀ x : V → ZMod 5,
      polyGamma Γ x =
        ∑ d : V → Fin 4, edgeCoeff Γ (fun w => (d w).val) * ∏ w : V, (x w) ^ (d w).val
  | [], _, x => by
      classical
      simp only [polyGamma, List.map_nil, List.prod_nil, edgeCoeff]
      rw [Finset.sum_eq_single (0 : V → Fin 4)]
      · have h0 : (fun w : V => ((0 : V → Fin 4) w).val) = 0 := rfl
        rw [if_pos h0]; simp
      · intro d _ hd
        have hne : (fun w : V => (d w).val) ≠ 0 := by
          intro h; apply hd; funext w
          exact Fin.ext (congrFun h w)
        rw [if_neg hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  | (u, v) :: rest, hdeg, x => by
      have hdeg_rest : ∀ w, mdeg rest w ≤ 3 := fun w => by
        have := hdeg w; rw [mdeg_cons] at this; omega
      have hu2 : ∀ d, edgeCoeff rest d ≠ 0 → d u ≤ 2 := fun d hd => by
        have h1 := edgeCoeff_support rest d hd u
        have h2 := hdeg u; rw [mdeg_cons] at h2; simp at h2; omega
      have hv2 : ∀ d, edgeCoeff rest d ≠ 0 → d v ≤ 2 := fun d hd => by
        have h1 := edgeCoeff_support rest d hd v
        have h2 := hdeg v; rw [mdeg_cons] at h2; simp at h2; omega
      have ih := polyGamma_eq_sum_edgeCoeff rest hdeg_rest x
      simp only [polyGamma, List.map_cons, List.prod_cons]
      change (x u - x v) * polyGamma rest x = _
      rw [ih, sub_mul, mul_x_sum_fin4 u _ hu2 x, mul_x_sum_fin4 v _ hv2 x,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [edgeCoeff, sub_mul]

private lemma edgeCoeff_shift {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : List (V × V)) (hdeg : ∀ w, mdeg Γ w ≤ 3) (d' : V → Fin 4) :
    ∑ d : V → Fin 4, (∏ v : V, Umat (d' v) (d v)) * edgeCoeff Γ (fun v => (d v).val) =
      edgeCoeff Γ (fun v => (d' v).val) := by
  let c₁ : (V → Fin 4) → ZMod 5 := fun d' =>
    ∑ d : V → Fin 4, (∏ v : V, Umat (d' v) (d v)) * edgeCoeff Γ (fun v => (d v).val)
  let c₂ : (V → Fin 4) → ZMod 5 := fun d' => edgeCoeff Γ (fun v => (d' v).val)
  suffices h : c₁ = c₂ from congrFun h d'
  apply poly_fin4_unique
  intro x
  have hshift : polyGamma Γ (fun v => x v + 1) = polyGamma Γ x := by
    simp only [polyGamma]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    ring
  rw [← polyGamma_eq_sum_edgeCoeff Γ hdeg x, ← hshift,
      polyGamma_eq_sum_edgeCoeff Γ hdeg (fun v => x v + 1)]
  simp only [c₁, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hrhs : (∏ v : V, (x v + 1) ^ (d v).val) =
      ∑ d' : V → Fin 4, (∏ v : V, Umat (d' v) (d v)) * (∏ v : V, (x v) ^ (d' v).val) := by
    simp_rw [shift_pow_eq]
    rw [Fintype.prod_sum (fun v (k : Fin 4) => Umat k (d v) * (x v) ^ k.val)]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  ring

private def invC {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (Γ : List (V × V)) (H : Fin m → Fin 4 → V) : ZMod 5 :=
  ∑ x : V → ZMod 5, (∏ v : V, x v) * polyGamma Γ x *
    ∏ b : Fin m, vand4 (x (H b 0)) (x (H b 1)) (x (H b 2)) (x (H b 3))

private lemma invC_eq_sum_eps {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (Γ : List (V × V)) (hdeg : ∀ w, mdeg Γ w ≤ 3) (e : Fin m × Fin 4 ≃ V) :
    invC Γ (fun b i => e (b, i)) =
      ∑ d : V → Fin 4, edgeCoeff Γ (fun v => (d v).val) *
        ∏ b : Fin m, eps (d (e (b, 0))) (d (e (b, 1))) (d (e (b, 2))) (d (e (b, 3))) := by
  unfold invC
  simp_rw [polyGamma_eq_sum_edgeCoeff Γ hdeg, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let eqv : (V → ZMod 5) ≃ (Fin m → Fin 4 → ZMod 5) :=
    { toFun := fun x b i => x (e (b, i))
      invFun := fun y v => y (e.symm v).1 (e.symm v).2
      left_inv := fun x => by funext v; simp
      right_inv := fun y => by funext b i; simp }
  rw [← eqv.symm.sum_comp]
  have hbody : ∀ y : Fin m → Fin 4 → ZMod 5,
      (∏ v : V, eqv.symm y v) *
        (edgeCoeff Γ (fun v => (d v).val) * ∏ v : V, (eqv.symm y v) ^ (d v).val) *
        (∏ b : Fin m, vand4 (eqv.symm y (e (b, 0))) (eqv.symm y (e (b, 1)))
          (eqv.symm y (e (b, 2))) (eqv.symm y (e (b, 3)))) =
      edgeCoeff Γ (fun v => (d v).val) *
        ∏ b : Fin m,
          ((∏ i : Fin 4, y b i) * vand4 (y b 0) (y b 1) (y b 2) (y b 3) *
            (∏ i : Fin 4, (y b i) ^ (d (e (b, i))).val)) := by
    intro y
    have h1 : ∏ v : V, eqv.symm y v = ∏ b : Fin m, ∏ i : Fin 4, y b i := by
      rw [← e.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun i _ => ?_
      simp [eqv]
    have h2 : ∏ v : V, (eqv.symm y v) ^ (d v).val =
        ∏ b : Fin m, ∏ i : Fin 4, (y b i) ^ (d (e (b, i))).val := by
      rw [← e.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun i _ => ?_
      simp [eqv]
    have h3 : (∏ b : Fin m, vand4 (eqv.symm y (e (b, 0))) (eqv.symm y (e (b, 1)))
          (eqv.symm y (e (b, 2))) (eqv.symm y (e (b, 3)))) =
        ∏ b : Fin m, vand4 (y b 0) (y b 1) (y b 2) (y b 3) := by
      refine Finset.prod_congr rfl fun b _ => ?_
      simp [eqv]
    rw [h1, h2, h3]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  simp_rw [hbody, ← Finset.mul_sum]
  have hps :
      (∑ y : Fin m → Fin 4 → ZMod 5, ∏ b : Fin m,
        ((∏ i : Fin 4, y b i) * vand4 (y b 0) (y b 1) (y b 2) (y b 3) *
          ∏ i : Fin 4, y b i ^ (d (e (b, i))).val)) =
      ∏ b : Fin m, ∑ y : Fin 4 → ZMod 5,
        ((∏ i : Fin 4, y i) * vand4 (y 0) (y 1) (y 2) (y 3) *
          ∏ i : Fin 4, y i ^ (d (e (b, i))).val) :=
    (Fintype.prod_sum (fun (b : Fin m) (y : Fin 4 → ZMod 5) =>
      (∏ i : Fin 4, y i) * vand4 (y 0) (y 1) (y 2) (y 3) *
        ∏ i : Fin 4, y i ^ (d (e (b, i))).val)).symm
  rw [hps]
  exact congrArg (edgeCoeff Γ (fun v => (d v).val) * ·)
    (Finset.prod_congr rfl fun b _ => sum_vand4_monomial (fun i => d (e (b, i))))

private lemma invC_swap_cross {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (Γ : List (V × V)) (hdeg : ∀ w, mdeg Γ w ≤ 3) (e : Fin m × Fin 4 ≃ V)
    {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂) :
    let σ := Equiv.swap (b₁, (3 : Fin 4)) (b₂, (0 : Fin 4))
    invC Γ (fun b i => e (b, i)) + invC Γ (fun b i => e (σ (b, i))) = 0 := by
  intro σ
  have h1 := invC_eq_sum_eps Γ hdeg e
  have h2 := invC_eq_sum_eps Γ hdeg (σ.trans e)
  change invC Γ (fun b i => e (b, i)) + invC Γ (fun b i => (σ.trans e) (b, i)) = 0
  rw [h1, h2]
  -- Define the 4-tensor T a x b y
  let otherBlocks : Finset (Fin m) := (Finset.univ.erase b₁).erase b₂
  let u3 : V := e (b₁, 3)
  let v0 : V := e (b₂, 0)
  let T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ZMod 5 := fun a x b y =>
    ∑ d : V → Fin 4,
      if d u3 = x ∧ d v0 = y then
        edgeCoeff Γ (fun v => (d v).val) *
          eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a *
          eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
          ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1))) (d (e (c, 2))) (d (e (c, 3)))
      else 0
  have hb₂_mem : b₂ ∈ Finset.univ.erase b₁ := Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ _⟩
  have hprod_split : ∀ (f : Fin m → ZMod 5),
      ∏ c : Fin m, f c = f b₁ * f b₂ * ∏ c ∈ otherBlocks, f c := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ b₁),
        ← Finset.mul_prod_erase (Finset.univ.erase b₁) f hb₂_mem, mul_assoc]
  have hsum_orig :
      ∑ d : V → Fin 4, edgeCoeff Γ (fun v => (d v).val) *
        ∏ c : Fin m, eps (d (e (c, 0))) (d (e (c, 1))) (d (e (c, 2))) (d (e (c, 3))) =
      ∑ a : Fin 4, ∑ b : Fin 4, T a a b b := by
    symm
    have hstep1 : (∑ a : Fin 4, ∑ b : Fin 4, T a a b b) =
        ∑ d : V → Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          if d u3 = a ∧ d v0 = b then
            edgeCoeff Γ (fun v => (d v).val) *
              eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a *
              eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
              ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1))) (d (e (c, 2))) (d (e (c, 3)))
          else 0 := by
      simp only [T]
      trans (∑ a : Fin 4, ∑ d : V → Fin 4, ∑ b : Fin 4,
        if d u3 = a ∧ d v0 = b then
          edgeCoeff Γ (fun v => (d v).val) *
            eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a *
            eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
            ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1))) (d (e (c, 2))) (d (e (c, 3)))
        else 0)
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hstep1]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single (d u3)]
    · rw [Finset.sum_eq_single (d v0)]
      · simp only [true_and, ↓reduceIte, u3, v0]
        rw [hprod_split]; ring
      · intro b _ hbd; exact if_neg (fun h => hbd h.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ had; exact Finset.sum_eq_zero fun b _ => if_neg (fun h => had h.1.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_swap :
      ∑ d : V → Fin 4, edgeCoeff Γ (fun v => (d v).val) *
        ∏ c : Fin m, eps (d ((σ.trans e) (c, 0))) (d ((σ.trans e) (c, 1)))
                         (d ((σ.trans e) (c, 2))) (d ((σ.trans e) (c, 3))) =
      ∑ a : Fin 4, ∑ b : Fin 4, T a b b a := by
    symm
    have hstep1 : (∑ a : Fin 4, ∑ b : Fin 4, T a b b a) =
        ∑ d : V → Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          if d u3 = b ∧ d v0 = a then
            edgeCoeff Γ (fun v => (d v).val) *
              eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a *
              eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
              ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1))) (d (e (c, 2))) (d (e (c, 3)))
          else 0 := by
      simp only [T]
      trans (∑ a : Fin 4, ∑ d : V → Fin 4, ∑ b : Fin 4,
        if d u3 = b ∧ d v0 = a then
          edgeCoeff Γ (fun v => (d v).val) *
            eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a *
            eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
            ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1))) (d (e (c, 2))) (d (e (c, 3)))
        else 0)
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hstep1]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single (d v0)]
    · rw [Finset.sum_eq_single (d u3)]
      · simp only [true_and, ↓reduceIte, u3, v0]
        rw [hprod_split]
        have hσ_b1_0 : (σ.trans e) (b₁, 0) = e (b₁, 0) := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne, hb]
        have hσ_b1_1 : (σ.trans e) (b₁, 1) = e (b₁, 1) := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne, hb]
        have hσ_b1_2 : (σ.trans e) (b₁, 2) = e (b₁, 2) := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne, hb]
        have hσ_b1_3 : (σ.trans e) (b₁, 3) = e (b₂, 0) := by
          simp [σ, Equiv.swap_apply_left]
        have hσ_b2_0 : (σ.trans e) (b₂, 0) = e (b₁, 3) := by
          simp [σ, Equiv.swap_apply_right]
        have hσ_b2_1 : (σ.trans e) (b₂, 1) = e (b₂, 1) := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne, hb.symm]
        have hσ_b2_2 : (σ.trans e) (b₂, 2) = e (b₂, 2) := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne, hb.symm]
        have hσ_b2_3 : (σ.trans e) (b₂, 3) = e (b₂, 3) := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne, hb.symm]
        have hσ_other : ∀ c ∈ otherBlocks, ∀ i : Fin 4, (σ.trans e) (c, i) = e (c, i) := by
          intro c hc i
          have hc2 : c ≠ b₂ := (Finset.mem_erase.mp hc).1
          have hc1 : c ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [σ, Equiv.swap_apply_of_ne_of_ne, hc1, hc2]
        rw [hσ_b1_0, hσ_b1_1, hσ_b1_2, hσ_b1_3, hσ_b2_0, hσ_b2_1, hσ_b2_2, hσ_b2_3]
        have hpo : (∏ c ∈ otherBlocks, eps (d ((σ.trans e) (c, 0))) (d ((σ.trans e) (c, 1)))
              (d ((σ.trans e) (c, 2))) (d ((σ.trans e) (c, 3)))) =
            ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1)))
              (d (e (c, 2))) (d (e (c, 3))) :=
          Finset.prod_congr rfl fun c hc => by
            rw [hσ_other c hc 0, hσ_other c hc 1, hσ_other c hc 2, hσ_other c hc 3]
        rw [hpo]; ring
      · intro b _ hbu; exact if_neg (fun h => hbu h.1.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ hav; exact Finset.sum_eq_zero fun b _ => if_neg (fun h => hav h.2.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Prove T is M-invariant: ∑ a x b y, UinvT a' a * Umat x' x * UinvT b' b * Umat y' y * T a x b y = T a' x' b' y'
  have hT_inv : ∀ a' x' b' y' : Fin 4,
      ∑ a : Fin 4, ∑ x : Fin 4, ∑ b : Fin 4, ∑ y : Fin 4,
        UinvT a' a * Umat x' x * UinvT b' b * Umat y' y * T a x b y = T a' x' b' y' := by
    intro a' x' b' y'
    -- Compute T a' x' b' y' by substituting edgeCoeff_shift!
    have hlhs : T a' x' b' y' =
        ∑ d : V → Fin 4, edgeCoeff Γ (fun v => (d v).val) *
          (∑ d' : V → Fin 4,
            if d' u3 = x' ∧ d' v0 = y' then
              (∏ v : V, Umat (d' v) (d v)) *
                eps (d' (e (b₁, 0))) (d' (e (b₁, 1))) (d' (e (b₁, 2))) a' *
                eps b' (d' (e (b₂, 1))) (d' (e (b₂, 2))) (d' (e (b₂, 3))) *
                ∏ c ∈ otherBlocks, eps (d' (e (c, 0))) (d' (e (c, 1)))
                  (d' (e (c, 2))) (d' (e (c, 3)))
            else 0) := by
      simp only [T]
      have hstep : ∀ d' : V → Fin 4,
          (if d' u3 = x' ∧ d' v0 = y' then
            edgeCoeff Γ (fun v => (d' v).val) *
              eps (d' (e (b₁, 0))) (d' (e (b₁, 1))) (d' (e (b₁, 2))) a' *
              eps b' (d' (e (b₂, 1))) (d' (e (b₂, 2))) (d' (e (b₂, 3))) *
              ∏ c ∈ otherBlocks, eps (d' (e (c, 0))) (d' (e (c, 1)))
                (d' (e (c, 2))) (d' (e (c, 3)))
          else 0) =
          ∑ d : V → Fin 4, edgeCoeff Γ (fun v => (d v).val) *
            (if d' u3 = x' ∧ d' v0 = y' then
              (∏ v : V, Umat (d' v) (d v)) *
                eps (d' (e (b₁, 0))) (d' (e (b₁, 1))) (d' (e (b₁, 2))) a' *
                eps b' (d' (e (b₂, 1))) (d' (e (b₂, 2))) (d' (e (b₂, 3))) *
                ∏ c ∈ otherBlocks, eps (d' (e (c, 0))) (d' (e (c, 1)))
                  (d' (e (c, 2))) (d' (e (c, 3)))
            else 0) := by
        intro d'
        by_cases hcond : d' u3 = x' ∧ d' v0 = y'
        · rw [if_pos hcond, ← edgeCoeff_shift Γ hdeg d']
          simp_rw [if_pos hcond, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
        · rw [if_neg hcond]
          symm
          exact Finset.sum_eq_zero fun d _ => by rw [if_neg hcond, mul_zero]
      trans (∑ d' : V → Fin 4, ∑ d : V → Fin 4, edgeCoeff Γ (fun v => (d v).val) *
        (if d' u3 = x' ∧ d' v0 = y' then
          (∏ v : V, Umat (d' v) (d v)) *
            eps (d' (e (b₁, 0))) (d' (e (b₁, 1))) (d' (e (b₁, 2))) a' *
            eps b' (d' (e (b₂, 1))) (d' (e (b₂, 2))) (d' (e (b₂, 3))) *
            ∏ c ∈ otherBlocks, eps (d' (e (c, 0))) (d' (e (c, 1)))
              (d' (e (c, 2))) (d' (e (c, 3)))
        else 0))
      · exact Finset.sum_congr rfl fun d' _ => hstep d'
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    -- Factor the inner sum over d' : V → Fin 4 by blocks using e!
    have hinner : ∀ d : V → Fin 4,
        (∑ d' : V → Fin 4,
          if d' u3 = x' ∧ d' v0 = y' then
            (∏ v : V, Umat (d' v) (d v)) *
              eps (d' (e (b₁, 0))) (d' (e (b₁, 1))) (d' (e (b₁, 2))) a' *
              eps b' (d' (e (b₂, 1))) (d' (e (b₂, 2))) (d' (e (b₂, 3))) *
              ∏ c ∈ otherBlocks, eps (d' (e (c, 0))) (d' (e (c, 1)))
                (d' (e (c, 2))) (d' (e (c, 3)))
          else 0) =
        (∑ a : Fin 4, UinvT a' a * eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a) *
        Umat x' (d u3) *
        (∑ b : Fin 4, UinvT b' b * eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3)))) *
        Umat y' (d v0) *
        ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1))) (d (e (c, 2))) (d (e (c, 3))) := by
      intro d
      let eqv : (V → Fin 4) ≃ (Fin m → Fin 4 → Fin 4) :=
        { toFun := fun f b i => f (e (b, i))
          invFun := fun g v => g (e.symm v).1 (e.symm v).2
          left_inv := fun f => by funext v; simp
          right_inv := fun g => by funext b i; simp }
      rw [← eqv.symm.sum_comp]
      -- Each block c contributes independently!
      let blkVal : Fin m → (Fin 4 → Fin 4) → ZMod 5 := fun c g =>
        if c = b₁ then
          (if g 3 = x' then
            eps (g 0) (g 1) (g 2) a' *
              Umat (g 0) (d (e (b₁, 0))) * Umat (g 1) (d (e (b₁, 1))) *
              Umat (g 2) (d (e (b₁, 2))) * Umat (g 3) (d (e (b₁, 3)))
          else 0)
        else if c = b₂ then
          (if g 0 = y' then
            eps b' (g 1) (g 2) (g 3) *
              Umat (g 0) (d (e (b₂, 0))) * Umat (g 1) (d (e (b₂, 1))) *
              Umat (g 2) (d (e (b₂, 2))) * Umat (g 3) (d (e (b₂, 3)))
          else 0)
        else
          eps (g 0) (g 1) (g 2) (g 3) *
            Umat (g 0) (d (e (c, 0))) * Umat (g 1) (d (e (c, 1))) *
            Umat (g 2) (d (e (c, 2))) * Umat (g 3) (d (e (c, 3)))
      have hterm_eq : ∀ g : Fin m → Fin 4 → Fin 4,
          (if eqv.symm g u3 = x' ∧ eqv.symm g v0 = y' then
            (∏ v : V, Umat (eqv.symm g v) (d v)) *
              eps (eqv.symm g (e (b₁, 0))) (eqv.symm g (e (b₁, 1))) (eqv.symm g (e (b₁, 2))) a' *
              eps b' (eqv.symm g (e (b₂, 1))) (eqv.symm g (e (b₂, 2))) (eqv.symm g (e (b₂, 3))) *
              ∏ c ∈ otherBlocks, eps (eqv.symm g (e (c, 0))) (eqv.symm g (e (c, 1)))
                (eqv.symm g (e (c, 2))) (eqv.symm g (e (c, 3)))
          else 0) =
          ∏ c : Fin m, blkVal c (g c) := by
        intro g
        have hUprod : ∏ v : V, Umat (eqv.symm g v) (d v) =
            ∏ c : Fin m, (Umat (g c 0) (d (e (c, 0))) * Umat (g c 1) (d (e (c, 1))) *
              Umat (g c 2) (d (e (c, 2))) * Umat (g c 3) (d (e (c, 3)))) := by
          rw [← e.prod_comp, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun c _ => ?_
          rw [Fin.prod_univ_four]
          simp only [eqv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
        rw [hprod_split (fun c => blkVal c (g c))]
        have hb1v : blkVal b₁ (g b₁) =
            if g b₁ 3 = x' then
              eps (g b₁ 0) (g b₁ 1) (g b₁ 2) a' *
                Umat (g b₁ 0) (d (e (b₁, 0))) * Umat (g b₁ 1) (d (e (b₁, 1))) *
                Umat (g b₁ 2) (d (e (b₁, 2))) * Umat (g b₁ 3) (d (e (b₁, 3)))
            else 0 := by simp [blkVal]
        have hb2v : blkVal b₂ (g b₂) =
            if g b₂ 0 = y' then
              eps b' (g b₂ 1) (g b₂ 2) (g b₂ 3) *
                Umat (g b₂ 0) (d (e (b₂, 0))) * Umat (g b₂ 1) (d (e (b₂, 1))) *
                Umat (g b₂ 2) (d (e (b₂, 2))) * Umat (g b₂ 3) (d (e (b₂, 3)))
            else 0 := by simp [blkVal, hb.symm]
        have hothv : ∏ c ∈ otherBlocks, blkVal c (g c) =
            ∏ c ∈ otherBlocks, (eps (g c 0) (g c 1) (g c 2) (g c 3) *
              Umat (g c 0) (d (e (c, 0))) * Umat (g c 1) (d (e (c, 1))) *
              Umat (g c 2) (d (e (c, 2))) * Umat (g c 3) (d (e (c, 3)))) :=
          Finset.prod_congr rfl fun c hc => by
            have hc2 : c ≠ b₂ := (Finset.mem_erase.mp hc).1
            have hc1 : c ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            simp [blkVal, hc1, hc2]
        rw [hb1v, hb2v, hothv]
        simp only [u3, v0, eqv, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply] at hUprod ⊢
        by_cases hx : g b₁ 3 = x' <;> by_cases hy : g b₂ 0 = y'
        · rw [if_pos ⟨hx, hy⟩, if_pos hx, if_pos hy]
          rw [hUprod, hprod_split (fun c =>
            Umat (g c 0) (d (e (c, 0))) * Umat (g c 1) (d (e (c, 1))) *
            Umat (g c 2) (d (e (c, 2))) * Umat (g c 3) (d (e (c, 3))))]
          have hpm : (∏ c ∈ otherBlocks, (eps (g c 0) (g c 1) (g c 2) (g c 3) *
                Umat (g c 0) (d (e (c, 0))) * Umat (g c 1) (d (e (c, 1))) *
                Umat (g c 2) (d (e (c, 2))) * Umat (g c 3) (d (e (c, 3))))) =
              (∏ c ∈ otherBlocks, eps (g c 0) (g c 1) (g c 2) (g c 3)) *
              (∏ c ∈ otherBlocks, (Umat (g c 0) (d (e (c, 0))) * Umat (g c 1) (d (e (c, 1))) *
                Umat (g c 2) (d (e (c, 2))) * Umat (g c 3) (d (e (c, 3))))) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun c _ => by ring
          rw [hpm]; ring
        · rw [if_neg (by tauto), if_neg hy]; ring
        · rw [if_neg (by tauto), if_neg hx]; ring
        · rw [if_neg (by tauto), if_neg hx]; ring
      simp_rw [hterm_eq, ← Fintype.prod_sum, hprod_split]
      -- Evaluate each factor sum over Fin 4 → Fin 4!
      let e4 : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
        { toFun := fun g => (g 0, g 1, g 2, g 3)
          invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
          left_inv := fun g => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      have hfac1 : (∑ g : Fin 4 → Fin 4, blkVal b₁ g) =
          (∑ a : Fin 4, UinvT a' a * eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a) *
            Umat x' (d u3) := by
        rw [← e4.symm.sum_comp]
        simp only [Fintype.sum_prod_type, blkVal, ↓reduceIte, e4, Equiv.coe_fn_symm_mk]
        have hstep : ∀ g0 g1 g2 : Fin 4,
            (∑ g3 : Fin 4, if g3 = x' then
              eps g0 g1 g2 a' * Umat g0 (d (e (b₁, 0))) * Umat g1 (d (e (b₁, 1))) *
                Umat g2 (d (e (b₁, 2))) * Umat g3 (d (e (b₁, 3))) else 0) =
            (eps g0 g1 g2 a' * Umat g0 (d (e (b₁, 0))) * Umat g1 (d (e (b₁, 1))) *
              Umat g2 (d (e (b₁, 2)))) * Umat x' (d u3) := by
          intro g0 g1 g2
          rw [Finset.sum_eq_single x']
          · dsimp only [u3]; rw [if_pos rfl]
          · intro g3 _ hg3; exact if_neg hg3
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hstep, ← Finset.sum_mul]
        rw [eps_U_inv3_right]
      have hfac2 : (∑ g : Fin 4 → Fin 4, blkVal b₂ g) =
          (∑ b : Fin 4, UinvT b' b * eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3)))) *
            Umat y' (d v0) := by
        rw [← e4.symm.sum_comp]
        simp only [Fintype.sum_prod_type, blkVal, hb.symm, ↓reduceIte, e4, Equiv.coe_fn_symm_mk]
        rw [Finset.sum_eq_single y']
        · simp only [↓reduceIte]
          have hstep : ∀ g1 g2 g3 : Fin 4,
              eps b' g1 g2 g3 * Umat y' (d (e (b₂, 0))) * Umat g1 (d (e (b₂, 1))) *
                Umat g2 (d (e (b₂, 2))) * Umat g3 (d (e (b₂, 3))) =
              (eps b' g1 g2 g3 * Umat g1 (d (e (b₂, 1))) * Umat g2 (d (e (b₂, 2))) *
                Umat g3 (d (e (b₂, 3)))) * Umat y' (d v0) := by
            intro g1 g2 g3; dsimp only [v0]; ring
          simp_rw [hstep, ← Finset.sum_mul]
          rw [eps_U_inv3_left]
        · intro g0 _ hg0
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => if_neg hg0
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfacO : ∀ c ∈ otherBlocks, (∑ g : Fin 4 → Fin 4, blkVal c g) =
          eps (d (e (c, 0))) (d (e (c, 1))) (d (e (c, 2))) (d (e (c, 3))) := by
        intro c hc
        have hc2 : c ≠ b₂ := (Finset.mem_erase.mp hc).1
        have hc1 : c ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        rw [← e4.symm.sum_comp]
        simp only [Fintype.sum_prod_type, blkVal, hc1, hc2, ↓reduceIte, e4, Equiv.coe_fn_symm_mk]
        exact eps_U_inv4 _ _ _ _
      rw [hfac1, hfac2, Finset.prod_congr rfl hfacO]
      ring
    rw [hlhs]
    simp_rw [hinner]
    let Q := Fin 4 × Fin 4 × Fin 4 × Fin 4
    calc ∑ a : Fin 4, ∑ x : Fin 4, ∑ b : Fin 4, ∑ y : Fin 4,
          UinvT a' a * Umat x' x * UinvT b' b * Umat y' y * T a x b y
        = ∑ q : Q, ∑ d : V → Fin 4,
            if d u3 = q.2.1 ∧ d v0 = q.2.2.2 then
              UinvT a' q.1 * Umat x' q.2.1 * UinvT b' q.2.2.1 * Umat y' q.2.2.2 *
                (edgeCoeff Γ (fun v => (d v).val) *
                  eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) q.1 *
                  eps q.2.2.1 (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
                  ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1)))
                    (d (e (c, 2))) (d (e (c, 3))))
            else 0 := by
          simp only [Q, Fintype.sum_prod_type, T, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      _ = ∑ d : V → Fin 4, ∑ q : Q,
            if d u3 = q.2.1 ∧ d v0 = q.2.2.2 then
              UinvT a' q.1 * Umat x' q.2.1 * UinvT b' q.2.2.1 * Umat y' q.2.2.2 *
                (edgeCoeff Γ (fun v => (d v).val) *
                  eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) q.1 *
                  eps q.2.2.1 (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
                  ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1)))
                    (d (e (c, 2))) (d (e (c, 3))))
            else 0 := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Q, Fintype.sum_prod_type]
        have hxy : ∀ a b : Fin 4,
            ∑ x : Fin 4, ∑ y : Fin 4,
              (if d u3 = x ∧ d v0 = y then
                UinvT a' a * Umat x' x * UinvT b' b * Umat y' y *
                  (edgeCoeff Γ (fun v => (d v).val) *
                    eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a *
                    eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
                    ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1)))
                      (d (e (c, 2))) (d (e (c, 3))))
              else 0) =
            UinvT a' a * Umat x' (d u3) * UinvT b' b * Umat y' (d v0) *
              (edgeCoeff Γ (fun v => (d v).val) *
                eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a *
                eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
                ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1)))
                  (d (e (c, 2))) (d (e (c, 3)))) := by
          intro a b
          rw [Finset.sum_eq_single (d u3)]
          · rw [Finset.sum_eq_single (d v0)]
            · simp
            · intro y _ hy; exact if_neg (fun h => hy h.2.symm)
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => if_neg (fun h => hx h.1.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        have hswap2 : ∀ a : Fin 4,
            (∑ x : Fin 4, ∑ b : Fin 4, ∑ y : Fin 4,
              if d u3 = x ∧ d v0 = y then
                UinvT a' a * Umat x' x * UinvT b' b * Umat y' y *
                  (edgeCoeff Γ (fun v => (d v).val) *
                    eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a *
                    eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
                    ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1)))
                      (d (e (c, 2))) (d (e (c, 3))))
              else 0) =
            ∑ b : Fin 4,
              UinvT a' a * Umat x' (d u3) * UinvT b' b * Umat y' (d v0) *
                (edgeCoeff Γ (fun v => (d v).val) *
                  eps (d (e (b₁, 0))) (d (e (b₁, 1))) (d (e (b₁, 2))) a *
                  eps b (d (e (b₂, 1))) (d (e (b₂, 2))) (d (e (b₂, 3))) *
                  ∏ c ∈ otherBlocks, eps (d (e (c, 0))) (d (e (c, 1)))
                    (d (e (c, 2))) (d (e (c, 3)))) := by
          intro a
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => hxy a b
        simp_rw [hswap2, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- Final 5-line contraction using swap_witness_expanded!
  rw [hsum_orig, hsum_swap]
  have hcomb :
      (∑ a : Fin 4, ∑ b : Fin 4, T a a b b) + (∑ a : Fin 4, ∑ b : Fin 4, T a b b a) =
      ∑ a : Fin 4, ∑ x : Fin 4, ∑ b : Fin 4, ∑ y : Fin 4,
        ((if a = x ∧ b = y then (1 : ZMod 5) else 0) +
         (if a = y ∧ b = x then (1 : ZMod 5) else 0)) * T a x b y := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun a _ => ?_
      symm
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro y _ hy; rw [if_neg (fun h => hy h.2.symm), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y _ => by
          rw [if_neg (fun h => hx h.1.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun a _ => ?_
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro y _ hy; rw [if_neg (fun h => hy h.1.symm), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        exact Finset.sum_eq_zero fun y _ => by rw [if_neg (fun h => hx h.2.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcomb]
  simp_rw [← swap_witness_expanded, sub_mul, Finset.sum_sub_distrib]
  have hre :
      ∑ a : Fin 4, ∑ x : Fin 4, ∑ b : Fin 4, ∑ y : Fin 4,
        (∑ a' : Fin 4, ∑ x' : Fin 4, ∑ b' : Fin 4, ∑ y' : Fin 4,
          UinvT a' a * Umat x' x * UinvT b' b * Umat y' y * uWitness a' x' b' y') * T a x b y =
      ∑ a' : Fin 4, ∑ x' : Fin 4, ∑ b' : Fin 4, ∑ y' : Fin 4,
        uWitness a' x' b' y' * T a' x' b' y' := by
    let Q := Fin 4 × Fin 4 × Fin 4 × Fin 4
    let f : Q → Q → ZMod 5 := fun p q =>
      UinvT q.1 p.1 * Umat q.2.1 p.2.1 * UinvT q.2.2.1 p.2.2.1 * Umat q.2.2.2 p.2.2.2 *
        uWitness q.1 q.2.1 q.2.2.1 q.2.2.2 * T p.1 p.2.1 p.2.2.1 p.2.2.2
    have hL :
        (∑ a : Fin 4, ∑ x : Fin 4, ∑ b : Fin 4, ∑ y : Fin 4,
          (∑ a' : Fin 4, ∑ x' : Fin 4, ∑ b' : Fin 4, ∑ y' : Fin 4,
            UinvT a' a * Umat x' x * UinvT b' b * Umat y' y * uWitness a' x' b' y') * T a x b y) =
        ∑ p : Q, ∑ q : Q, f p q := by
      simp only [Q, Fintype.sum_prod_type, f, Finset.sum_mul]
    have hR :
        (∑ a' : Fin 4, ∑ x' : Fin 4, ∑ b' : Fin 4, ∑ y' : Fin 4,
          uWitness a' x' b' y' * T a' x' b' y') =
        ∑ q : Q, ∑ p : Q, f p q := by
      simp only [Q, Fintype.sum_prod_type, f]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun x' _ =>
        Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun y' _ => ?_
      rw [← hT_inv a' x' b' y', Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [hL, hR, Finset.sum_comm]
  rw [hre, sub_self]

private lemma vand4_swap_within (f : Fin 4 → ZMod 5) {i j : Fin 4} (hij : i ≠ j) :
    vand4 (f (Equiv.swap i j 0)) (f (Equiv.swap i j 1))
          (f (Equiv.swap i j 2)) (f (Equiv.swap i j 3)) =
      - vand4 (f 0) (f 1) (f 2) (f 3) := by
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | (simp [Equiv.swap_apply_def, vand4]; ring)

private lemma invC_swap_within {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (Γ : List (V × V)) (e : Fin m × Fin 4 ≃ V) (b₀ : Fin m) {i j : Fin 4} (hij : i ≠ j) :
    let σ := Equiv.swap (b₀, i) (b₀, j)
    invC Γ (fun b k => e (σ (b, k))) = - invC Γ (fun b k => e (b, k)) := by
  intro σ
  unfold invC
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hprod :
      (∏ b : Fin m, vand4 (x (e (σ (b, 0)))) (x (e (σ (b, 1))))
                          (x (e (σ (b, 2)))) (x (e (σ (b, 3))))) =
      - (∏ b : Fin m, vand4 (x (e (b, 0))) (x (e (b, 1))) (x (e (b, 2))) (x (e (b, 3)))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun b => vand4 (x (e (b, 0))) (x (e (b, 1))) (x (e (b, 2))) (x (e (b, 3))))
          (Finset.mem_univ b₀)]
    have hrest :
        (∏ b ∈ Finset.univ.erase b₀,
          vand4 (x (e (σ (b, 0)))) (x (e (σ (b, 1)))) (x (e (σ (b, 2)))) (x (e (σ (b, 3))))) =
        ∏ b ∈ Finset.univ.erase b₀,
          vand4 (x (e (b, 0))) (x (e (b, 1))) (x (e (b, 2))) (x (e (b, 3))) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
      have hσ : ∀ k : Fin 4, σ (b, k) = (b, k) := fun k => by
        simp [σ, Equiv.swap_apply_of_ne_of_ne, hne]
      rw [hσ 0, hσ 1, hσ 2, hσ 3]
    have h0 :
        vand4 (x (e (σ (b₀, 0)))) (x (e (σ (b₀, 1))))
              (x (e (σ (b₀, 2)))) (x (e (σ (b₀, 3)))) =
        - vand4 (x (e (b₀, 0))) (x (e (b₀, 1))) (x (e (b₀, 2))) (x (e (b₀, 3))) := by
      have hσ : ∀ k : Fin 4, σ (b₀, k) = (b₀, Equiv.swap i j k) := fun k => by
        by_cases hki : k = i
        · subst hki; simp [σ]
        · by_cases hkj : k = j
          · subst hkj; simp [σ]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne, hki, hkj]
      rw [hσ 0, hσ 1, hσ 2, hσ 3]
      exact vand4_swap_within (fun k => x (e (b₀, k))) hij
    rw [hrest, h0]; ring
  rw [hprod]; ring

private lemma invC_swap_any {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (Γ : List (V × V)) (hdeg : ∀ w, mdeg Γ w ≤ 3) (e : Fin m × Fin 4 ≃ V)
    {p q : Fin m × Fin 4} (hpq : p ≠ q) :
    invC Γ (fun b i => e (Equiv.swap p q (b, i))) = - invC Γ (fun b i => e (b, i)) := by
  rcases p with ⟨b₁, i₁⟩; rcases q with ⟨b₂, i₂⟩
  by_cases hb : b₁ = b₂
  · subst hb
    have hi : i₁ ≠ i₂ := fun h => hpq (by rw [h])
    exact invC_swap_within Γ e b₁ hi
  · -- Conjugate (b₁, i₁) ↔ (b₂, i₂) to (b₁, 3) ↔ (b₂, 0) via within-block swaps!
    let τ₁ : Equiv.Perm (Fin m × Fin 4) := Equiv.swap (b₁, i₁) (b₁, 3)
    let τ₂ : Equiv.Perm (Fin m × Fin 4) := Equiv.swap (b₂, i₂) (b₂, 0)
    let τ : Equiv.Perm (Fin m × Fin 4) := τ₁ * τ₂
    have hτ_apply : ∀ e' : Fin m × Fin 4 ≃ V,
        invC Γ (fun b i => e' (τ (b, i))) =
          (if i₁ = 3 then 1 else -1) * (if i₂ = 0 then 1 else -1) *
            invC Γ (fun b i => e' (b, i)) := by
      intro e'
      have h1 : ∀ e'' : Fin m × Fin 4 ≃ V,
          invC Γ (fun b i => e'' (τ₁ (b, i))) =
            (if i₁ = 3 then 1 else -1) * invC Γ (fun b i => e'' (b, i)) := by
        intro e''
        by_cases h : i₁ = 3
        · subst h; simp [τ₁]
        · rw [if_neg h, neg_one_mul]
          exact invC_swap_within Γ e'' b₁ h
      have h2 : ∀ e'' : Fin m × Fin 4 ≃ V,
          invC Γ (fun b i => e'' (τ₂ (b, i))) =
            (if i₂ = 0 then 1 else -1) * invC Γ (fun b i => e'' (b, i)) := by
        intro e''
        by_cases h : i₂ = 0
        · subst h; simp [τ₂]
        · rw [if_neg h, neg_one_mul]
          exact invC_swap_within Γ e'' b₂ h
      change invC Γ (fun b i => (τ₁.trans e') (τ₂ (b, i))) = _
      rw [h2 (τ₁.trans e')]
      change _ * invC Γ (fun b i => e' (τ₁ (b, i))) = _
      rw [h1 e']; ring
    have hτ_inv : τ * τ = 1 := by
      have hne_12 : b₁ ≠ b₂ := hb
      have hne_21 : b₂ ≠ b₁ := Ne.symm hb
      have h2_fix : ∀ k : Fin 4, Equiv.swap (b₂, i₂) (b₂, 0) (b₁, k) = (b₁, k) := fun k =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hne_12 (congrArg Prod.fst h)) (fun h => hne_12 (congrArg Prod.fst h))
      have h1_fix : ∀ k : Fin 4, Equiv.swap (b₁, i₁) (b₁, 3) (b₂, k) = (b₂, k) := fun k =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hne_21 (congrArg Prod.fst h)) (fun h => hne_21 (congrArg Prod.fst h))
      apply Equiv.ext; rintro ⟨b, i⟩
      by_cases h1 : b = b₁
      · subst b
        simp only [τ, τ₁, τ₂, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, h2_fix]
        by_cases ha : (b₁, i) = (b₁, i₁)
        · rw [ha, Equiv.swap_apply_left, h2_fix, Equiv.swap_apply_right]
        · by_cases hc : (b₁, i) = (b₁, 3)
          · rw [hc, Equiv.swap_apply_right, h2_fix, Equiv.swap_apply_left]
          · rw [Equiv.swap_apply_of_ne_of_ne ha hc, h2_fix, Equiv.swap_apply_of_ne_of_ne ha hc]
      · by_cases h2 : b = b₂
        · subst b
          simp only [τ, τ₁, τ₂, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
          by_cases ha : (b₂, i) = (b₂, i₂)
          · rw [ha, Equiv.swap_apply_left, h1_fix, Equiv.swap_apply_right, h1_fix]
          · by_cases hc : (b₂, i) = (b₂, 0)
            · rw [hc, Equiv.swap_apply_right, h1_fix, Equiv.swap_apply_left, h1_fix]
            · rw [Equiv.swap_apply_of_ne_of_ne ha hc, h1_fix, Equiv.swap_apply_of_ne_of_ne ha hc, h1_fix]
        · simp only [τ, τ₁, τ₂, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
          have ha : (b, i) ≠ (b₂, i₂) := fun h => h2 (congrArg Prod.fst h)
          have hc : (b, i) ≠ (b₂, 0) := fun h => h2 (congrArg Prod.fst h)
          have hd : (b, i) ≠ (b₁, i₁) := fun h => h1 (congrArg Prod.fst h)
          have he : (b, i) ≠ (b₁, 3) := fun h => h1 (congrArg Prod.fst h)
          rw [Equiv.swap_apply_of_ne_of_ne ha hc, Equiv.swap_apply_of_ne_of_ne hd he,
              Equiv.swap_apply_of_ne_of_ne ha hc, Equiv.swap_apply_of_ne_of_ne hd he]
    have hconj : Equiv.swap (b₁, i₁) (b₂, i₂) =
        τ * Equiv.swap (b₁, (3 : Fin 4)) (b₂, (0 : Fin 4)) * τ := by
      have hne_12 : b₁ ≠ b₂ := hb
      have hne_21 : b₂ ≠ b₁ := Ne.symm hb
      apply Equiv.ext; rintro ⟨b, i⟩
      simp only [Equiv.Perm.mul_apply]
      have h2_fix : ∀ k : Fin 4, Equiv.swap (b₂, i₂) (b₂, 0) (b₁, k) = (b₁, k) := fun k =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hne_12 (congrArg Prod.fst h)) (fun h => hne_12 (congrArg Prod.fst h))
      have h1_fix : ∀ k : Fin 4, Equiv.swap (b₁, i₁) (b₁, 3) (b₂, k) = (b₂, k) := fun k =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hne_21 (congrArg Prod.fst h)) (fun h => hne_21 (congrArg Prod.fst h))
      have hτ_b1_3 : τ (b₁, 3) = (b₁, i₁) := by
        simp only [τ, τ₁, τ₂, Equiv.Perm.mul_apply, h2_fix, Equiv.swap_apply_right]
      have hτ_b1_i1 : τ (b₁, i₁) = (b₁, 3) := by
        simp only [τ, τ₁, τ₂, Equiv.Perm.mul_apply, h2_fix, Equiv.swap_apply_left]
      have hτ_b2_0 : τ (b₂, 0) = (b₂, i₂) := by
        simp only [τ, τ₁, τ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_right, h1_fix]
      have hτ_b2_i2 : τ (b₂, i₂) = (b₂, 0) := by
        simp only [τ, τ₁, τ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left, h1_fix]
      have hτ_self : ∀ p, τ (τ p) = p := fun p => by
        change (τ * τ) p = p; rw [hτ_inv]; rfl
      by_cases hp1 : (b, i) = (b₁, i₁)
      · rw [hp1, Equiv.swap_apply_left, hτ_b1_i1, Equiv.swap_apply_left, hτ_b2_0]
      · by_cases hp2 : (b, i) = (b₂, i₂)
        · rw [hp2, Equiv.swap_apply_right, hτ_b2_i2, Equiv.swap_apply_right, hτ_b1_3]
        · rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2]
          have hne1 : τ (b, i) ≠ (b₁, 3) := fun h => hp1 (by rw [← hτ_self (b, i), h, hτ_b1_3])
          have hne2 : τ (b, i) ≠ (b₂, 0) := fun h => hp2 (by rw [← hτ_self (b, i), h, hτ_b2_0])
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hτ_self]
    have hcross := invC_swap_cross Γ hdeg (τ.trans e) hb
    have hcross' : invC Γ (fun b i => (τ.trans e) (Equiv.swap (b₁, 3) (b₂, 0) (b, i))) =
        - invC Γ (fun b i => (τ.trans e) (b, i)) := eq_neg_of_add_eq_zero_right hcross
    have hsq : ∀ s : ZMod 5, (s = 1 ∨ s = -1) → s * s = 1 := by
      rintro s (rfl | rfl) <;> ring
    have hsc1 : (if i₁ = 3 then (1 : ZMod 5) else -1) * (if i₁ = 3 then 1 else -1) = 1 :=
      hsq _ (by split_ifs <;> simp)
    have hsc2 : (if i₂ = 0 then (1 : ZMod 5) else -1) * (if i₂ = 0 then 1 else -1) = 1 :=
      hsq _ (by split_ifs <;> simp)
    set s₁ : ZMod 5 := if i₁ = 3 then 1 else -1
    set s₂ : ZMod 5 := if i₂ = 0 then 1 else -1
    calc invC Γ (fun b i => e (Equiv.swap (b₁, i₁) (b₂, i₂) (b, i)))
        = invC Γ (fun b i => ((Equiv.swap (b₁, (3 : Fin 4)) (b₂, (0 : Fin 4))).trans (τ.trans e)) (τ (b, i))) := by
          congr 1; funext b i; simp [hconj]
      _ = s₁ * s₂ * invC Γ (fun b i => (τ.trans e) (Equiv.swap (b₁, 3) (b₂, 0) (b, i))) := hτ_apply _
      _ = s₁ * s₂ * (- invC Γ (fun b i => e (τ (b, i)))) := by rw [hcross']; rfl
      _ = s₁ * s₂ * (- (s₁ * s₂ * invC Γ (fun b i => e (b, i)))) := by rw [hτ_apply e]
      _ = - ((s₁ * s₁) * (s₂ * s₂) * invC Γ (fun b i => e (b, i))) := by ring
      _ = - invC Γ (fun b i => e (b, i)) := by rw [hsc1, hsc2, one_mul, one_mul]

private lemma invC_ne_zero_of_equiv {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (Γ : List (V × V)) (hdeg : ∀ w, mdeg Γ w ≤ 3) (e₁ e₂ : Fin m × Fin 4 ≃ V)
    (h : invC Γ (fun b i => e₁ (b, i)) ≠ 0) :
    invC Γ (fun b i => e₂ (b, i)) ≠ 0 := by
  let σ : Equiv.Perm (Fin m × Fin 4) := e₂.trans e₁.symm
  have hcomp : ∀ p, e₁ (σ p) = e₂ p := fun p => by simp [σ]
  suffices hperm : ∀ τ : Equiv.Perm (Fin m × Fin 4),
      invC Γ (fun b i => e₁ (τ (b, i))) ≠ 0 by
    simpa only [hcomp] using hperm σ
  intro τ
  induction τ using Equiv.Perm.swap_induction_on' with
  | one => simpa using h
  | mul_swap f p q hpq ih =>
    have hsw := invC_swap_any Γ hdeg (f.trans e₁) hpq
    have hne : - invC Γ (fun b i => (f.trans e₁) (b, i)) ≠ 0 := neg_ne_zero.mpr ih
    rw [← hsw] at hne
    exact hne

/-! ## Section 3: Coloring Extraction, Contractions, Base Graphs, and Cycle Embedding -/

private lemma coloring_of_invC_ne_zero {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (Γ : List (V × V)) (e : Fin m × Fin 4 ≃ V)
    (hne : invC Γ (fun b i => e (b, i)) ≠ 0) :
    ∃ c : V → Fin 4,
      (∀ p ∈ Γ, c p.1 ≠ c p.2) ∧
      (∀ b : Fin m, ∀ i j : Fin 4, i ≠ j → c (e (b, i)) ≠ c (e (b, j))) := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 : (∏ v : V, x v) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have h2 : polyGamma Γ x ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have h3 : (∏ b : Fin m, vand4 (x (e (b, 0))) (x (e (b, 1))) (x (e (b, 2))) (x (e (b, 3)))) ≠ 0 :=
    right_ne_zero_of_mul hx
  have hx0 : ∀ v : V, x v ≠ 0 := fun v hv => h1 (Finset.prod_eq_zero (Finset.mem_univ v) hv)
  have hval_pos : ∀ v : V, 0 < (x v).val := fun v => by
    by_contra h
    have hz : (x v).val = 0 := by omega
    exact hx0 v ((ZMod.val_eq_zero (x v)).mp hz)
  have hval_lt : ∀ v : V, (x v).val < 5 := fun v => ZMod.val_lt (x v)
  let c : V → Fin 4 := fun v => ⟨(x v).val - 1, by have := hval_pos v; have := hval_lt v; omega⟩
  have hc_ne : ∀ u v : V, x u ≠ x v → c u ≠ c v := by
    intro u v huv heq
    apply huv
    have hveq : (x u).val = (x v).val := by
      have := congrArg Fin.val heq
      dsimp only [c] at this
      have := hval_pos u; have := hval_pos v; omega
    exact ZMod.val_injective 5 hveq
  refine ⟨c, ?_, ?_⟩
  · intro p hp
    apply hc_ne
    intro hpeq
    apply h2
    unfold polyGamma
    exact List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, sub_eq_zero.mpr hpeq⟩)
  · intro b i j hij
    apply hc_ne
    intro hbeq
    apply h3
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    unfold vand4
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hbeq <;>
      first | exact (hij rfl).elim | (rw [hbeq]; ring)

/-- A multigraph on `V` of max degree `≤ 3` whose mod-5 invariant is nonzero for some `K₄`-partition. -/
private def HasNonzeroInv (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ)
    (Γ : List (V × V)) : Prop :=
  (∀ w, mdeg Γ w ≤ 3) ∧ ∃ e : Fin m × Fin 4 ≃ V, invC Γ (fun b i => e (b, i)) ≠ 0

private lemma mdeg_map_equiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ≃ W) (Γ : List (V × V)) (w : W) :
    mdeg (Γ.map (Prod.map f f)) w = mdeg Γ (f.symm w) := by
  induction Γ with
  | nil => simp [mdeg]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [List.map_cons, Prod.map_apply, mdeg_cons, ih]
    have h1 : (f u = w) ↔ (u = f.symm w) := ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
      fun h => by rw [h, Equiv.apply_symm_apply]⟩
    have h2 : (f v = w) ↔ (v = f.symm w) := ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
      fun h => by rw [h, Equiv.apply_symm_apply]⟩
    simp [h1, h2]

private lemma invC_map_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {m : ℕ} (f : V ≃ W) (Γ : List (V × V)) (e : Fin m × Fin 4 ≃ V) :
    invC (Γ.map (Prod.map f f)) (fun b i => f (e (b, i))) = invC Γ (fun b i => e (b, i)) := by
  unfold invC
  let eqv : (W → ZMod 5) ≃ (V → ZMod 5) := Equiv.arrowCongr f.symm (Equiv.refl _)
  rw [← eqv.symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : (∏ w : W, eqv.symm x w) = ∏ v : V, x v := by
    rw [← f.prod_comp]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp [eqv]
  have h2 : polyGamma (Γ.map (Prod.map f f)) (eqv.symm x) = polyGamma Γ x := by
    simp only [polyGamma, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp [eqv]
  have h3 : (∏ b : Fin m, vand4 (eqv.symm x (f (e (b, 0)))) (eqv.symm x (f (e (b, 1))))
        (eqv.symm x (f (e (b, 2)))) (eqv.symm x (f (e (b, 3))))) =
      ∏ b : Fin m, vand4 (x (e (b, 0))) (x (e (b, 1))) (x (e (b, 2))) (x (e (b, 3))) := by
    refine Finset.prod_congr rfl fun b _ => ?_
    simp [eqv]
  rw [h1, h2, h3]

private lemma hasNonzeroInv_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {m : ℕ} {Γ : List (V × V)} (h : HasNonzeroInv V m Γ) (f : V ≃ W) :
    HasNonzeroInv W m (Γ.map (Prod.map f f)) := by
  rcases h with ⟨hdeg, e, hne⟩
  refine ⟨fun w => by rw [mdeg_map_equiv]; exact hdeg _, e.trans f, ?_⟩
  change invC (Γ.map (Prod.map f f)) (fun b i => f (e (b, i))) ≠ 0
  rw [invC_map_equiv]
  exact hne

private lemma mdeg_append {V : Type*} [DecidableEq V] (Γ₁ Γ₂ : List (V × V)) (w : V) :
    mdeg (Γ₁ ++ Γ₂) w = mdeg Γ₁ w + mdeg Γ₂ w := by
  simp only [mdeg, List.filter_append, List.length_append]; omega

private lemma mdeg_map_inl {V W : Type*} [DecidableEq V] [DecidableEq W]
    (Γ : List (V × V)) (z : V ⊕ W) :
    mdeg (Γ.map (Prod.map Sum.inl Sum.inl)) z = match z with | Sum.inl v => mdeg Γ v | Sum.inr _ => 0 := by
  induction Γ with
  | nil => cases z <;> simp [mdeg]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [List.map_cons, Prod.map_apply, mdeg_cons, ih]
    cases z <;> simp

private lemma mdeg_map_inr {V W : Type*} [DecidableEq V] [DecidableEq W]
    (Γ : List (W × W)) (z : V ⊕ W) :
    mdeg (Γ.map (Prod.map Sum.inr Sum.inr)) z = match z with | Sum.inl _ => 0 | Sum.inr w => mdeg Γ w := by
  induction Γ with
  | nil => cases z <;> simp [mdeg]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [List.map_cons, Prod.map_apply, mdeg_cons, ih]
    cases z <;> simp

private lemma polyGamma_append {V : Type*} (Γ₁ Γ₂ : List (V × V)) (x : V → ZMod 5) :
    polyGamma (Γ₁ ++ Γ₂) x = polyGamma Γ₁ x * polyGamma Γ₂ x := by
  simp [polyGamma]

private lemma hasNonzeroInv_disjointUnion {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {m₁ m₂ : ℕ} {Γ₁ : List (V₁ × V₁)} {Γ₂ : List (V₂ × V₂)}
    (h₁ : HasNonzeroInv V₁ m₁ Γ₁) (h₂ : HasNonzeroInv V₂ m₂ Γ₂) :
    HasNonzeroInv (V₁ ⊕ V₂) (m₁ + m₂)
      (Γ₁.map (Prod.map Sum.inl Sum.inl) ++ Γ₂.map (Prod.map Sum.inr Sum.inr)) := by
  rcases h₁ with ⟨hdeg₁, e₁, hne₁⟩
  rcases h₂ with ⟨hdeg₂, e₂, hne₂⟩
  refine ⟨fun z => ?_, ?_⟩
  · rw [mdeg_append, mdeg_map_inl, mdeg_map_inr]
    cases z with
    | inl v => simp [hdeg₁ v]
    | inr w => simp [hdeg₂ w]
  · let eSum : Fin (m₁ + m₂) × Fin 4 ≃ V₁ ⊕ V₂ :=
      ((finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin 4))).trans
        (Equiv.sumProdDistrib (Fin m₁) (Fin m₂) (Fin 4))).trans (Equiv.sumCongr e₁ e₂)
    refine ⟨eSum, ?_⟩
    have hmul :
        invC (Γ₁.map (Prod.map Sum.inl Sum.inl) ++ Γ₂.map (Prod.map Sum.inr Sum.inr))
          (fun b i => eSum (b, i)) =
        invC Γ₁ (fun b i => e₁ (b, i)) * invC Γ₂ (fun b i => e₂ (b, i)) := by
      unfold invC
      let eqv : (V₁ ⊕ V₂ → ZMod 5) ≃ (V₁ → ZMod 5) × (V₂ → ZMod 5) :=
        Equiv.sumArrowEquivProdArrow V₁ V₂ (ZMod 5)
      rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (x₁ : V₁ → ZMod 5) (x₂ : V₂ → ZMod 5),
          (∏ z : V₁ ⊕ V₂, eqv.symm (x₁, x₂) z) *
            polyGamma (Γ₁.map (Prod.map Sum.inl Sum.inl) ++ Γ₂.map (Prod.map Sum.inr Sum.inr))
              (eqv.symm (x₁, x₂)) *
            (∏ b : Fin (m₁ + m₂),
              vand4 (eqv.symm (x₁, x₂) (eSum (b, 0))) (eqv.symm (x₁, x₂) (eSum (b, 1)))
                    (eqv.symm (x₁, x₂) (eSum (b, 2))) (eqv.symm (x₁, x₂) (eSum (b, 3)))) =
          ((∏ v : V₁, x₁ v) * polyGamma Γ₁ x₁ *
            ∏ b : Fin m₁, vand4 (x₁ (e₁ (b, 0))) (x₁ (e₁ (b, 1))) (x₁ (e₁ (b, 2))) (x₁ (e₁ (b, 3)))) *
          ((∏ w : V₂, x₂ w) * polyGamma Γ₂ x₂ *
            ∏ b : Fin m₂, vand4 (x₂ (e₂ (b, 0))) (x₂ (e₂ (b, 1))) (x₂ (e₂ (b, 2))) (x₂ (e₂ (b, 3)))) := by
        intro x₁ x₂
        have hp1 : (∏ z : V₁ ⊕ V₂, eqv.symm (x₁, x₂) z) = (∏ v : V₁, x₁ v) * (∏ w : V₂, x₂ w) := by
          rw [Fintype.prod_sum_type]; rfl
        have hp2 : polyGamma (Γ₁.map (Prod.map Sum.inl Sum.inl) ++ Γ₂.map (Prod.map Sum.inr Sum.inr))
              (eqv.symm (x₁, x₂)) = polyGamma Γ₁ x₁ * polyGamma Γ₂ x₂ := by
          rw [polyGamma_append]
          refine congrArg₂ (· * ·) ?_ ?_
          · simp only [polyGamma, List.map_map]; rfl
          · simp only [polyGamma, List.map_map]; rfl
        have hp3 :
            (∏ b : Fin (m₁ + m₂),
              vand4 (eqv.symm (x₁, x₂) (eSum (b, 0))) (eqv.symm (x₁, x₂) (eSum (b, 1)))
                    (eqv.symm (x₁, x₂) (eSum (b, 2))) (eqv.symm (x₁, x₂) (eSum (b, 3)))) =
            (∏ b : Fin m₁, vand4 (x₁ (e₁ (b, 0))) (x₁ (e₁ (b, 1))) (x₁ (e₁ (b, 2))) (x₁ (e₁ (b, 3)))) *
            (∏ b : Fin m₂, vand4 (x₂ (e₂ (b, 0))) (x₂ (e₂ (b, 1))) (x₂ (e₂ (b, 2))) (x₂ (e₂ (b, 3)))) := by
          rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
          refine congrArg₂ (· * ·) ?_ ?_
          · refine Finset.prod_congr rfl fun b _ => ?_
            simp [eSum, eqv]
          · refine Finset.prod_congr rfl fun b _ => ?_
            simp [eSum, eqv]
        rw [hp1, hp2, hp3]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hmul]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact mul_ne_zero hne₁ hne₂

/-! ### Fast 24-permutation evaluation over `ZMod 5` -/

private def perms4N : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,2,3,4),(1,2,4,3),(1,3,2,4),(1,3,4,2),(1,4,2,3),(1,4,3,2),
   (2,1,3,4),(2,1,4,3),(2,3,1,4),(2,3,4,1),(2,4,1,3),(2,4,3,1),
   (3,1,2,4),(3,1,4,2),(3,2,1,4),(3,2,4,1),(3,4,1,2),(3,4,2,1),
   (4,1,2,3),(4,1,3,2),(4,2,1,3),(4,2,3,1),(4,3,1,2),(4,3,2,1)]

private def perms4Z : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  perms4N.map fun p => ((p.1 : ZMod 5), (p.2.1 : ZMod 5), (p.2.2.1 : ZMod 5), (p.2.2.2 : ZMod 5))

private lemma perms4Z_nodup : perms4Z.Nodup := by decide

private lemma mem_perms4Z_iff (a b c d : ZMod 5) :
    (a, b, c, d) ∈ perms4Z ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  revert a b c d; decide

private lemma sum_fin4_vand4 (F : ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5) :
    (∑ x : Fin 4 → ZMod 5,
      (∏ i : Fin 4, x i) * vand4 (x 0) (x 1) (x 2) (x 3) * F (x 0) (x 1) (x 2) (x 3)) =
    (perms4Z.map fun p =>
      4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 * F p.1 p.2.1 p.2.2.1 p.2.2.2).sum := by
  let e4 : (Fin 4 → ZMod 5) ≃ ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 :=
    { toFun := fun y => (y 0, y 1, y 2, y 3)
      invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [← e4.symm.sum_comp]
  have hsub : perms4Z.toFinset ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [← List.sum_toFinset (f := fun p : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 =>
        4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 * F p.1 p.2.1 p.2.2.1 p.2.2.2) perms4Z_nodup]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem : p ∈ perms4Z := List.mem_toFinset.mp hp
    have hprod : p.1 * p.2.1 * p.2.2.1 * p.2.2.2 = (4 : ZMod 5) := by
      rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
      have hq4 : ∀ r ∈ perms4N, (r.1 * r.2.1 * r.2.2.1 * r.2.2.2) % 5 = 4 := by decide
      have hqm := hq4 q hq
      have hcast : (((q.1 * q.2.1 * q.2.2.1 * q.2.2.2) % 5 : ℕ) : ZMod 5) = ((4 : ℕ) : ZMod 5) :=
        congrArg Nat.cast hqm
      simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat] using hcast
    simp only [Fin.prod_univ_four, e4, Equiv.coe_fn_symm_mk]
    rw [hprod]
  · intro p _ hp
    have hnot : p ∉ perms4Z := fun h => hp (List.mem_toFinset.mpr h)
    rcases p with ⟨a, b, c, d⟩
    rw [mem_perms4Z_iff] at hnot
    simp only [Fin.prod_univ_four, e4, Equiv.coe_fn_symm_mk]
    by_cases h0 : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0
    · rcases h0 with rfl | rfl | rfl | rfl <;> simp
    · push Not at h0
      have hdup : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
        by_contra h; push Not at h
        exact hnot ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
      have hv0 : vand4 a b c d = 0 := by
        unfold vand4
        rcases hdup with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [hv0, mul_zero, zero_mul]

private def sub5 (a b : ℕ) : ℕ := (a + 5 - b % 5) % 5

private lemma sub5_cast (a b : ℕ) : ((sub5 a b : ℕ) : ZMod 5) = (a : ZMod 5) - (b : ZMod 5) := by
  have hle : b % 5 ≤ a + 5 := by have := Nat.mod_lt b (by decide : 0 < 5); omega
  simp only [sub5, ZMod.natCast_mod]
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod]
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := rfl
  rw [h5, add_zero]

private def vand4N (a b c d : ℕ) : ℕ :=
  (sub5 a b * sub5 a c * sub5 a d * sub5 b c * sub5 b d * sub5 c d) % 5

private lemma vand4N_cast (a b c d : ℕ) :
    ((vand4N a b c d : ℕ) : ZMod 5) = vand4 (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) := by
  simp only [vand4N, vand4, ZMod.natCast_mod, Nat.cast_mul, sub5_cast]

private def sumPerms4N (f : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (perms4N.map fun p => (4 * vand4N p.1 p.2.1 p.2.2.1 p.2.2.2 * f p.1 p.2.1 p.2.2.1 p.2.2.2) % 5).sum % 5

private lemma sumPerms4N_cast (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5)
    (h : ∀ a b c d : ℕ, ((f a b c d : ℕ) : ZMod 5) = F a b c d) :
    ((sumPerms4N f : ℕ) : ZMod 5) =
      (perms4Z.map fun p => 4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 * F p.1 p.2.1 p.2.2.1 p.2.2.2).sum := by
  simp only [sumPerms4N, perms4Z, List.map_map, ZMod.natCast_mod, Nat.cast_list_sum]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, ZMod.natCast_mod, Nat.cast_mul, vand4N_cast, h]
  rfl

/-- Exact adjacent two-digon contraction identity mod 5. -/
private lemma adj_digon_sum (xa xd : ZMod 5) :
    ∑ x : Fin 4 → ZMod 5,
      (∏ i : Fin 4, x i) * vand4 (x 0) (x 1) (x 2) (x 3) *
        ((xa - x 0) * (x 0 - x 1) * (x 0 - x 1) * (x 1 - x 2) *
         (x 2 - x 3) * (x 2 - x 3) * (x 3 - xd)) =
      4 * (xa - xd) := by
  rw [sum_fin4_vand4 (fun x0 x1 x2 x3 =>
    (xa - x0) * (x0 - x1) * (x0 - x1) * (x1 - x2) * (x2 - x3) * (x2 - x3) * (x3 - xd))]
  let core (x0 x1 x2 x3 : ZMod 5) : ZMod 5 :=
    (x0 - x1) * (x0 - x1) * (x1 - x2) * (x2 - x3) * (x2 - x3)
  let coreN (x0 x1 x2 x3 : ℕ) : ℕ :=
    (sub5 x0 x1 * sub5 x0 x1 * sub5 x1 x2 * sub5 x2 x3 * sub5 x2 x3) % 5
  have hcore : ∀ a b c d : ℕ, ((coreN a b c d : ℕ) : ZMod 5) = core a b c d := fun a b c d => by
    simp only [coreN, core, ZMod.natCast_mod, Nat.cast_mul, sub5_cast]
  have hlin : ∀ p : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5,
      4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 *
        ((xa - p.1) * (p.1 - p.2.1) * (p.1 - p.2.1) * (p.2.1 - p.2.2.1) *
         (p.2.2.1 - p.2.2.2) * (p.2.2.1 - p.2.2.2) * (p.2.2.2 - xd)) =
      (4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 * (core p.1 p.2.1 p.2.2.1 p.2.2.2 * p.2.2.2)) * xa +
      (4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 * (core p.1 p.2.1 p.2.2.1 p.2.2.2 * p.1)) * xd +
      (4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 * core p.1 p.2.1 p.2.2.1 p.2.2.2) * (- (xa * xd)) +
      (4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 * (core p.1 p.2.1 p.2.2.1 p.2.2.2 * (p.1 * p.2.2.2))) * (-1) := by
    intro p; dsimp only [core]; ring
  have hc1 : sumPerms4N (fun a b c d => (coreN a b c d * d) % 5) = 4 := by decide
  have hc2 : sumPerms4N (fun a b c d => (coreN a b c d * a) % 5) = 1 := by decide
  have hc3 : sumPerms4N (fun a b c d => coreN a b c d) = 0 := by decide
  have hc4 : sumPerms4N (fun a b c d => (coreN a b c d * (a * d)) % 5) = 0 := by decide
  have h1 := (sumPerms4N_cast (fun a b c d => (coreN a b c d * d) % 5)
    (fun a b c d => core a b c d * d)
    (fun a b c d => by simp [ZMod.natCast_mod, hcore])).symm.trans (by rw [hc1])
  have h2 := (sumPerms4N_cast (fun a b c d => (coreN a b c d * a) % 5)
    (fun a b c d => core a b c d * a)
    (fun a b c d => by simp [ZMod.natCast_mod, hcore])).symm.trans (by rw [hc2])
  have h3 := (sumPerms4N_cast coreN core hcore).symm.trans (by rw [hc3])
  have h4 := (sumPerms4N_cast (fun a b c d => (coreN a b c d * (a * d)) % 5)
    (fun a b c d => core a b c d * (a * d))
    (fun a b c d => by simp [ZMod.natCast_mod, hcore])).symm.trans (by rw [hc4])
  have hsplit : ∀ (L : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5))
      (f1 f2 f3 f4 : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 → ZMod 5) (k1 k2 k3 k4 : ZMod 5),
      (L.map fun p => f1 p * k1 + f2 p * k2 + f3 p * k3 + f4 p * k4).sum =
      (L.map f1).sum * k1 + (L.map f2).sum * k2 + (L.map f3).sum * k3 + (L.map f4).sum * k4 := by
    intro L f1 f2 f3 f4 k1 k2 k3 k4
    induction L with
    | nil => simp
    | cons p rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [List.map_congr_left (fun p _ => hlin p), hsplit, h1, h2, h3, h4]
  change (4 : ZMod 5) * xa + (1 : ZMod 5) * xd + 0 * -(xa * xd) + 0 * -1 = 4 * (xa - xd)
  have h41 : (1 : ZMod 5) = - (4 : ZMod 5) := by decide
  rw [h41]; ring

/-- Exact disjoint two-digon contraction identity mod 5. -/
private lemma disj_digon_sum (xa xd xap xdp : ZMod 5) :
    ∑ x : Fin 4 → ZMod 5,
      (∏ i : Fin 4, x i) * vand4 (x 0) (x 1) (x 2) (x 3) *
        ((xa - x 0) * (x 0 - x 1) * (x 0 - x 1) * (x 1 - xd) *
         (xap - x 2) * (x 2 - x 3) * (x 2 - x 3) * (x 3 - xdp)) =
      4 * (xa - xd) * (xap - xdp) := by
  -- Evaluate for all 5^4 = 625 tuples by expanding multilinearly in (xa, xd, xap, xdp) via 16 Nat sums!
  rw [sum_fin4_vand4 (fun x0 x1 x2 x3 =>
    (xa - x0) * (x0 - x1) * (x0 - x1) * (x1 - xd) *
    (xap - x2) * (x2 - x3) * (x2 - x3) * (x3 - xdp))]
  let core (x0 x1 x2 x3 : ZMod 5) : ZMod 5 :=
    (x0 - x1) * (x0 - x1) * (x2 - x3) * (x2 - x3)
  let coreN (x0 x1 x2 x3 : ℕ) : ℕ :=
    (sub5 x0 x1 * sub5 x0 x1 * sub5 x2 x3 * sub5 x2 x3) % 5
  have hcore : ∀ a b c d : ℕ, ((coreN a b c d : ℕ) : ZMod 5) = core a b c d := fun a b c d => by
    simp only [coreN, core, ZMod.natCast_mod, Nat.cast_mul, sub5_cast]
  -- Each of (xa - x0)(x1 - xd) = xa*x1 - xa*xd - x0*x1 + x0*xd has 4 terms; product has 16 terms
  let monVal (i j : Fin 4) (u v : ZMod 5) : ZMod 5 :=
    (match i with | 0 => xa * u | 1 => -(xa * xd) | 2 => -(u * v) | 3 => v * xd) *
    (match j with | 0 => xap | 1 => -(xap * xdp) | 2 => 1 | 3 => xdp)
  -- Cleaner: expand ∑_{i : Fin 4} ∑_{j : Fin 4} A_i(xa, xd) * B_j(xap, xdp) * g_{i,j}(x0,x1,x2,x3)
  let cA : Fin 4 → ZMod 5 := fun i => match i with | 0 => xa | 1 => -(xa * xd) | 2 => 1 | 3 => xd
  let cB : Fin 4 → ZMod 5 := fun j => match j with | 0 => xap | 1 => -(xap * xdp) | 2 => 1 | 3 => xdp
  let fA : Fin 4 → ZMod 5 → ZMod 5 → ZMod 5 := fun i x0 x1 =>
    match i with | 0 => x1 | 1 => 1 | 2 => -(x0 * x1) | 3 => x0
  let fB : Fin 4 → ZMod 5 → ZMod 5 → ZMod 5 := fun j x2 x3 =>
    match j with | 0 => x3 | 1 => 1 | 2 => -(x2 * x3) | 3 => x2
  let fAN : Fin 4 → ℕ → ℕ → ℕ := fun i x0 x1 =>
    match i with | 0 => x1 % 5 | 1 => 1 | 2 => (4 * x0 * x1) % 5 | 3 => x0 % 5
  let fBN : Fin 4 → ℕ → ℕ → ℕ := fun j x2 x3 =>
    match j with | 0 => x3 % 5 | 1 => 1 | 2 => (4 * x2 * x3) % 5 | 3 => x2 % 5
  have hfA : ∀ (i : Fin 4) (a b : ℕ), ((fAN i a b : ℕ) : ZMod 5) = fA i a b := by
    intro i a b; fin_cases i
    · simp [fAN, fA]
    · simp [fAN, fA]
    · simp only [fAN, fA, ZMod.natCast_mod, Nat.cast_mul]
      have h4 : ((4 : ℕ) : ZMod 5) = -1 := by decide
      rw [h4]; ring
    · simp [fAN, fA]
  have hfB : ∀ (j : Fin 4) (c d : ℕ), ((fBN j c d : ℕ) : ZMod 5) = fB j c d := by
    intro j c d; fin_cases j
    · simp [fBN, fB]
    · simp [fBN, fB]
    · simp only [fBN, fB, ZMod.natCast_mod, Nat.cast_mul]
      have h4 : ((4 : ℕ) : ZMod 5) = -1 := by decide
      rw [h4]; ring
    · simp [fBN, fB]
  have hfac : ∀ p : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5,
      4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 *
        ((xa - p.1) * (p.1 - p.2.1) * (p.1 - p.2.1) * (p.2.1 - xd) *
         (xap - p.2.2.1) * (p.2.2.1 - p.2.2.2) * (p.2.2.1 - p.2.2.2) * (p.2.2.2 - xdp)) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (cA i * cB j) *
          (4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 *
            (core p.1 p.2.1 p.2.2.1 p.2.2.2 * fA i p.1 p.2.1 * fB j p.2.2.1 p.2.2.2)) := by
    intro p
    simp only [Fin.sum_univ_four, cA, cB, fA, fB, core]
    ring
  have hsum_swap : ∀ (L : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5))
      (g : Fin 4 → Fin 4 → ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 → ZMod 5),
      (L.map fun p => ∑ i : Fin 4, ∑ j : Fin 4, g i j p).sum =
      ∑ i : Fin 4, ∑ j : Fin 4, (L.map fun p => g i j p).sum := by
    intro L g
    induction L with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
  rw [List.map_congr_left (fun p _ => hfac p), hsum_swap]
  have hconst : ∀ i j : Fin 4,
      sumPerms4N (fun a b c d => (coreN a b c d * fAN i a b * fBN j c d) % 5) =
        match i.val, j.val with
        | 0, 0 => 4 | 0, 3 => 1 | 3, 0 => 1 | 3, 3 => 4 | _, _ => 0 := by
    decide
  have hterm : ∀ i j : Fin 4,
      (perms4Z.map fun p =>
        (cA i * cB j) * (4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 *
          (core p.1 p.2.1 p.2.2.1 p.2.2.2 * fA i p.1 p.2.1 * fB j p.2.2.1 p.2.2.2))).sum =
      (cA i * cB j) *
        ((match i.val, j.val with
          | 0, 0 => 4 | 0, 3 => 1 | 3, 0 => 1 | 3, 3 => 4 | _, _ => 0 : ℕ) : ZMod 5) := by
    intro i j
    have hpull : ∀ (L : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5)) (k : ZMod 5)
        (g : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 → ZMod 5),
        (L.map fun p => k * g p).sum = k * (L.map g).sum := by
      intro L k g; induction L with | nil => simp | cons p r ih => simp [ih, mul_add]
    rw [hpull]
    refine congrArg ((cA i * cB j) * ·) ?_
    exact (sumPerms4N_cast (fun a b c d => (coreN a b c d * fAN i a b * fBN j c d) % 5)
      (fun a b c d => core a b c d * fA i a b * fB j c d)
      (fun a b c d => by simp [ZMod.natCast_mod, hcore, hfA, hfB])).symm.trans
      (congrArg Nat.cast (hconst i j))
  simp_rw [hterm, Fin.sum_univ_four]
  simp only [cA, cB, Fin.val_zero]
  change (xa * xap) * (4 : ZMod 5) + (xa * -(xap * xdp)) * 0 + (xa * 1) * 0 + (xa * xdp) * 1 +
    ((-(xa * xd) * xap) * 0 + (-(xa * xd) * -(xap * xdp)) * 0 + (-(xa * xd) * 1) * 0 + (-(xa * xd) * xdp) * 0) +
    ((1 * xap) * 0 + (1 * -(xap * xdp)) * 0 + (1 * 1) * 0 + (1 * xdp) * 0) +
    ((xd * xap) * 1 + (xd * -(xap * xdp)) * 0 + (xd * 1) * 0 + (xd * xdp) * (4 : ZMod 5)) =
    4 * (xa - xd) * (xap - xdp)
  have h14 : (1 : ZMod 5) = - (4 : ZMod 5) := by decide
  rw [h14]; ring

/-- Exact `P₆` half-gadget contraction identity mod 5. -/
private lemma p6_half_sum (a b : ZMod 5) :
    ∑ x : Fin 4 → ZMod 5,
      (∏ i : Fin 4, x i) * vand4 (x 0) (x 1) (x 2) (x 3) *
        ((x 0 - x 1) * (x 1 - x 2) * (x 2 - x 0) * (x 0 - x 3) *
         (x 1 - a) * (x 2 - b) * (x 3 - a) * (b - x 3)) =
      (a - b) * (a - b) := by
  rw [sum_fin4_vand4 (fun x0 x1 x2 x3 =>
    (x0 - x1) * (x1 - x2) * (x2 - x0) * (x0 - x3) *
    (x1 - a) * (x2 - b) * (x3 - a) * (b - x3))]
  -- Factor (x1 - a)(x3 - a) = x1*x3 - a*(x1+x3) + a^2 and (x2 - b)(b - x3) = -x2*x3 + b*(x2+x3) - b^2
  let core (x0 x1 x2 x3 : ZMod 5) : ZMod 5 :=
    (x0 - x1) * (x1 - x2) * (x2 - x0) * (x0 - x3)
  let coreN (x0 x1 x2 x3 : ℕ) : ℕ :=
    (sub5 x0 x1 * sub5 x1 x2 * sub5 x2 x0 * sub5 x0 x3) % 5
  have hcore : ∀ x0 x1 x2 x3 : ℕ, ((coreN x0 x1 x2 x3 : ℕ) : ZMod 5) = core x0 x1 x2 x3 := by
    intro x0 x1 x2 x3; simp only [coreN, core, ZMod.natCast_mod, Nat.cast_mul, sub5_cast]
  let cA : Fin 3 → ZMod 5 := fun i => match i with | 0 => 1 | 1 => a | 2 => a * a
  let cB : Fin 3 → ZMod 5 := fun j => match j with | 0 => 1 | 1 => b | 2 => b * b
  let fA : Fin 3 → ZMod 5 → ZMod 5 → ZMod 5 := fun i x1 x3 =>
    match i with | 0 => x1 * x3 | 1 => -(x1 + x3) | 2 => 1
  let fB : Fin 3 → ZMod 5 → ZMod 5 → ZMod 5 := fun j x2 x3 =>
    match j with | 0 => -(x2 * x3) | 1 => x2 + x3 | 2 => -1
  let fAN : Fin 3 → ℕ → ℕ → ℕ := fun i x1 x3 =>
    match i with | 0 => (x1 * x3) % 5 | 1 => (4 * (x1 + x3)) % 5 | 2 => 1
  let fBN : Fin 3 → ℕ → ℕ → ℕ := fun j x2 x3 =>
    match j with | 0 => (4 * x2 * x3) % 5 | 1 => (x2 + x3) % 5 | 2 => 4
  have hfA : ∀ (i : Fin 3) (x1 x3 : ℕ), ((fAN i x1 x3 : ℕ) : ZMod 5) = fA i x1 x3 := by
    intro i x1 x3; fin_cases i
    · simp [fAN, fA]
    · simp only [fAN, fA, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add]
      have h4 : ((4 : ℕ) : ZMod 5) = -1 := by decide
      rw [h4]; ring
    · simp [fAN, fA]
  have hfB : ∀ (j : Fin 3) (x2 x3 : ℕ), ((fBN j x2 x3 : ℕ) : ZMod 5) = fB j x2 x3 := by
    intro j x2 x3; fin_cases j
    · simp only [fBN, fB, ZMod.natCast_mod, Nat.cast_mul]
      have h4 : ((4 : ℕ) : ZMod 5) = -1 := by decide
      rw [h4]; ring
    · simp [fBN, fB]
    · change ((4 : ℕ) : ZMod 5) = -1; decide
  have hfac : ∀ p : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5,
      4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 *
        ((p.1 - p.2.1) * (p.2.1 - p.2.2.1) * (p.2.2.1 - p.1) * (p.1 - p.2.2.2) *
         (p.2.1 - a) * (p.2.2.1 - b) * (p.2.2.2 - a) * (b - p.2.2.2)) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (cA i * cB j) *
          (4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 *
            (core p.1 p.2.1 p.2.2.1 p.2.2.2 * fA i p.2.1 p.2.2.2 * fB j p.2.2.1 p.2.2.2)) := by
    intro p
    simp only [Fin.sum_univ_three, cA, cB, fA, fB, core]
    ring
  have hsum_swap : ∀ (L : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5))
      (g : Fin 3 → Fin 3 → ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 → ZMod 5),
      (L.map fun p => ∑ i : Fin 3, ∑ j : Fin 3, g i j p).sum =
      ∑ i : Fin 3, ∑ j : Fin 3, (L.map fun p => g i j p).sum := by
    intro L g
    induction L with
    | nil => simp
    | cons p rest ih => simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
  rw [List.map_congr_left (fun p _ => hfac p), hsum_swap]
  have hconst : ∀ i j : Fin 3,
      sumPerms4N (fun x0 x1 x2 x3 => (coreN x0 x1 x2 x3 * fAN i x1 x3 * fBN j x2 x3) % 5) =
        match i.val, j.val with
        | 2, 0 => 1 | 1, 1 => 3 | 0, 2 => 1 | _, _ => 0 := by
    decide
  have hterm : ∀ i j : Fin 3,
      (perms4Z.map fun p =>
        (cA i * cB j) * (4 * vand4 p.1 p.2.1 p.2.2.1 p.2.2.2 *
          (core p.1 p.2.1 p.2.2.1 p.2.2.2 * fA i p.2.1 p.2.2.2 * fB j p.2.2.1 p.2.2.2))).sum =
      (cA i * cB j) *
        ((match i.val, j.val with
          | 2, 0 => 1 | 1, 1 => 3 | 0, 2 => 1 | _, _ => 0 : ℕ) : ZMod 5) := by
    intro i j
    have hpull : ∀ (L : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5)) (k : ZMod 5)
        (g : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 → ZMod 5),
        (L.map fun p => k * g p).sum = k * (L.map g).sum := by
      intro L k g; induction L with | nil => simp | cons p r ih => simp [ih, mul_add]
    rw [hpull]
    refine congrArg ((cA i * cB j) * ·) ?_
    exact (sumPerms4N_cast (fun x0 x1 x2 x3 => (coreN x0 x1 x2 x3 * fAN i x1 x3 * fBN j x2 x3) % 5)
      (fun x0 x1 x2 x3 => core x0 x1 x2 x3 * fA i x1 x3 * fB j x2 x3)
      (fun x0 x1 x2 x3 => by simp [ZMod.natCast_mod, hcore, hfA, hfB])).symm.trans
      (congrArg Nat.cast (hconst i j))
  simp_rw [hterm, Fin.sum_univ_three]
  simp only [cA, cB, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (1 * 1) * 0 + (1 * b) * 0 + (1 * (b * b)) * 1 +
    ((a * 1) * 0 + (a * b) * (3 : ZMod 5) + (a * (b * b)) * 0) +
    ((a * a * 1) * 1 + (a * a * b) * 0 + (a * a * (b * b)) * 0) = (a - b) * (a - b)
  have h32 : (3 : ZMod 5) = - (2 : ZMod 5) := by decide
  rw [h32]; ring

/-! ### The two 4-vertex base graphs (`N₄` and `Θ₂ ⊔ Θ₂`) -/

private def edgesN4 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,1),(1,2),(2,3),(2,3),(3,0)]

private def edgesT2T2 : List (Fin 4 × Fin 4) :=
  [(0,1),(0,1),(0,1),(2,3),(2,3),(2,3)]

private lemma hasNonzeroInv_N4 : HasNonzeroInv (Fin 4) 1 edgesN4 := by
  refine ⟨by decide, (Equiv.uniqueProd (Fin 4) (Fin 1)), ?_⟩
  unfold invC
  simp only [Fintype.prod_unique, Equiv.uniqueProd_apply]
  have hp : ∀ x : Fin 4 → ZMod 5,
      polyGamma edgesN4 x =
        (x 0 - x 1) * (x 0 - x 1) * (x 1 - x 2) * (x 2 - x 3) * (x 2 - x 3) * (x 3 - x 0) := by
    intro x; simp [polyGamma, edgesN4]; ring
  have hrew :
      (∑ x : Fin 4 → ZMod 5, (∏ v : Fin 4, x v) * polyGamma edgesN4 x *
        vand4 (x 0) (x 1) (x 2) (x 3)) =
      ∑ x : Fin 4 → ZMod 5, (∏ v : Fin 4, x v) * vand4 (x 0) (x 1) (x 2) (x 3) *
        ((x 0 - x 1) * (x 0 - x 1) * (x 1 - x 2) * (x 2 - x 3) * (x 2 - x 3) * (x 3 - x 0)) := by
    refine Finset.sum_congr rfl fun x _ => by rw [hp x]; ring
  rw [hrew, sum_fin4_vand4 (fun a b c d =>
    (a - b) * (a - b) * (b - c) * (c - d) * (c - d) * (d - a))]
  have hval : sumPerms4N (fun a b c d =>
      (sub5 a b * sub5 a b * sub5 b c * sub5 c d * sub5 c d * sub5 d a) % 5) = 3 := by decide
  rw [← sumPerms4N_cast
      (fun a b c d => (sub5 a b * sub5 a b * sub5 b c * sub5 c d * sub5 c d * sub5 d a) % 5)
      (fun a b c d => (a - b) * (a - b) * (b - c) * (c - d) * (c - d) * (d - a))
      (fun a b c d => by simp only [ZMod.natCast_mod, Nat.cast_mul, sub5_cast]), hval]
  decide

private lemma hasNonzeroInv_T2T2 : HasNonzeroInv (Fin 4) 1 edgesT2T2 := by
  refine ⟨by decide, (Equiv.uniqueProd (Fin 4) (Fin 1)), ?_⟩
  unfold invC
  simp only [Fintype.prod_unique, Equiv.uniqueProd_apply]
  have hp : ∀ x : Fin 4 → ZMod 5,
      polyGamma edgesT2T2 x =
        (x 0 - x 1) * (x 0 - x 1) * (x 0 - x 1) * (x 2 - x 3) * (x 2 - x 3) * (x 2 - x 3) := by
    intro x; simp [polyGamma, edgesT2T2]; ring
  have hrew :
      (∑ x : Fin 4 → ZMod 5, (∏ v : Fin 4, x v) * polyGamma edgesT2T2 x *
        vand4 (x 0) (x 1) (x 2) (x 3)) =
      ∑ x : Fin 4 → ZMod 5, (∏ v : Fin 4, x v) * vand4 (x 0) (x 1) (x 2) (x 3) *
        ((x 0 - x 1) * (x 0 - x 1) * (x 0 - x 1) * (x 2 - x 3) * (x 2 - x 3) * (x 2 - x 3)) := by
    refine Finset.sum_congr rfl fun x _ => by rw [hp x]; ring
  rw [hrew, sum_fin4_vand4 (fun a b c d =>
    (a - b) * (a - b) * (a - b) * (c - d) * (c - d) * (c - d))]
  have hval : sumPerms4N (fun a b c d =>
      (sub5 a b * sub5 a b * sub5 a b * sub5 c d * sub5 c d * sub5 c d) % 5) = 1 := by decide
  rw [← sumPerms4N_cast
      (fun a b c d => (sub5 a b * sub5 a b * sub5 a b * sub5 c d * sub5 c d * sub5 c d) % 5)
      (fun a b c d => (a - b) * (a - b) * (a - b) * (c - d) * (c - d) * (c - d))
      (fun a b c d => by simp only [ZMod.natCast_mod, Nat.cast_mul, sub5_cast]), hval]
  decide

/-! ### The three `V ⊕ Fin 4` gadget operations preserving `HasNonzeroInv` -/

private def subdivAdjEdges {V : Type*} (a d : V) (rest : List (V × V)) :
    List ((V ⊕ Fin 4) × (V ⊕ Fin 4)) :=
  [(Sum.inl a, Sum.inr 0), (Sum.inr 0, Sum.inr 1), (Sum.inr 0, Sum.inr 1),
   (Sum.inr 1, Sum.inr 2), (Sum.inr 2, Sum.inr 3), (Sum.inr 2, Sum.inr 3),
   (Sum.inr 3, Sum.inl d)] ++ rest.map (Prod.map Sum.inl Sum.inl)

private def subdivDisjEdges {V : Type*} (a d a' d' : V) (rest : List (V × V)) :
    List ((V ⊕ Fin 4) × (V ⊕ Fin 4)) :=
  [(Sum.inl a, Sum.inr 0), (Sum.inr 0, Sum.inr 1), (Sum.inr 0, Sum.inr 1), (Sum.inr 1, Sum.inl d),
   (Sum.inl a', Sum.inr 2), (Sum.inr 2, Sum.inr 3), (Sum.inr 2, Sum.inr 3), (Sum.inr 3, Sum.inl d')] ++
    rest.map (Prod.map Sum.inl Sum.inl)

private def p6GadgetEdges {V : Type*} (a b : V) (rest : List (V × V)) :
    List ((V ⊕ Fin 4) × (V ⊕ Fin 4)) :=
  [(Sum.inr 0, Sum.inr 1), (Sum.inr 1, Sum.inr 2), (Sum.inr 2, Sum.inr 0), (Sum.inr 0, Sum.inr 3),
   (Sum.inr 1, Sum.inl a), (Sum.inr 2, Sum.inl b), (Sum.inr 3, Sum.inl a), (Sum.inl b, Sum.inr 3)] ++
    rest.map (Prod.map Sum.inl Sum.inl)

private def addBlockEquiv {V : Type*} {m : ℕ} (e : Fin m × Fin 4 ≃ V) :
    Fin (m + 1) × Fin 4 ≃ V ⊕ Fin 4 :=
  ((finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin 4))).trans
    (Equiv.sumProdDistrib (Fin m) (Fin 1) (Fin 4))).trans
    (Equiv.sumCongr e (Equiv.uniqueProd (Fin 4) (Fin 1)))

/-- Common helper: adding a `Fin 4` block to `V` and summing out `Fin 4` first. -/
private lemma invC_add_block {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (Γnew : List ((V ⊕ Fin 4) × (V ⊕ Fin 4))) (Γrest : List (V × V))
    (e : Fin m × Fin 4 ≃ V)
    (F : (V → ZMod 5) → (Fin 4 → ZMod 5) → ZMod 5)
    (G : (V → ZMod 5) → ZMod 5)
    (hpoly : ∀ (xV : V → ZMod 5) (x4 : Fin 4 → ZMod 5),
      polyGamma Γnew (Sum.elim xV x4) = polyGamma Γrest xV * F xV x4)
    (hsum4 : ∀ xV : V → ZMod 5,
      (∑ x4 : Fin 4 → ZMod 5, (∏ i : Fin 4, x4 i) * vand4 (x4 0) (x4 1) (x4 2) (x4 3) * F xV x4) =
      G xV) :
    invC Γnew (fun b i => addBlockEquiv e (b, i)) =
      ∑ xV : V → ZMod 5, (∏ v : V, xV v) * (polyGamma Γrest xV * G xV) *
        ∏ b : Fin m, vand4 (xV (e (b, 0))) (xV (e (b, 1))) (xV (e (b, 2))) (xV (e (b, 3))) := by
  let eNew := addBlockEquiv e
  change invC Γnew (fun b i => eNew (b, i)) = _
  unfold invC
  let eqv : (V ⊕ Fin 4 → ZMod 5) ≃ (V → ZMod 5) × (Fin 4 → ZMod 5) :=
    Equiv.sumArrowEquivProdArrow V (Fin 4) (ZMod 5)
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xV _ => ?_
  have hterm : ∀ x4 : Fin 4 → ZMod 5,
      (∏ z : V ⊕ Fin 4, eqv.symm (xV, x4) z) * polyGamma Γnew (eqv.symm (xV, x4)) *
        (∏ b : Fin (m + 1), vand4 (eqv.symm (xV, x4) (eNew (b, 0))) (eqv.symm (xV, x4) (eNew (b, 1)))
          (eqv.symm (xV, x4) (eNew (b, 2))) (eqv.symm (xV, x4) (eNew (b, 3)))) =
      ((∏ v : V, xV v) * polyGamma Γrest xV *
        ∏ b : Fin m, vand4 (xV (e (b, 0))) (xV (e (b, 1))) (xV (e (b, 2))) (xV (e (b, 3)))) *
      ((∏ i : Fin 4, x4 i) * vand4 (x4 0) (x4 1) (x4 2) (x4 3) * F xV x4) := by
    intro x4
    have hp1 : (∏ z : V ⊕ Fin 4, eqv.symm (xV, x4) z) = (∏ v : V, xV v) * (∏ i : Fin 4, x4 i) := by
      rw [Fintype.prod_sum_type]; rfl
    have hp2 : polyGamma Γnew (eqv.symm (xV, x4)) = polyGamma Γrest xV * F xV x4 := hpoly xV x4
    have hp3 :
        (∏ b : Fin (m + 1), vand4 (eqv.symm (xV, x4) (eNew (b, 0))) (eqv.symm (xV, x4) (eNew (b, 1)))
          (eqv.symm (xV, x4) (eNew (b, 2))) (eqv.symm (xV, x4) (eNew (b, 3)))) =
        (∏ b : Fin m, vand4 (xV (e (b, 0))) (xV (e (b, 1))) (xV (e (b, 2))) (xV (e (b, 3)))) *
        vand4 (x4 0) (x4 1) (x4 2) (x4 3) := by
      rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun b _ => ?_
        simp [eNew, addBlockEquiv, eqv, Equiv.sumProdDistrib]
      · rw [Fintype.prod_unique]
        simp [eNew, addBlockEquiv, eqv, Equiv.sumProdDistrib]
    rw [hp1, hp2, hp3]; ring
  simp_rw [hterm, ← Finset.mul_sum, hsum4 xV]
  ring

private lemma hasNonzeroInv_subdivAdj {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (a d : V) (rest : List (V × V)) (h : HasNonzeroInv V m ((a, d) :: rest)) :
    HasNonzeroInv (V ⊕ Fin 4) (m + 1) (subdivAdjEdges a d rest) := by
  rcases h with ⟨hdeg, e, hne⟩
  refine ⟨fun z => ?_, ?_⟩
  · simp only [subdivAdjEdges, mdeg_append, mdeg_map_inl]
    cases z with
    | inl v =>
      have hv := hdeg v
      simp only [mdeg_cons, Sum.inl.injEq, reduceCtorEq, ↓reduceIte] at hv ⊢
      simp only [mdeg, List.filter_nil, List.length_nil] at hv ⊢
      omega
    | inr i =>
      fin_cases i <;> simp [mdeg]
  · refine ⟨addBlockEquiv e, ?_⟩
    rw [invC_add_block (subdivAdjEdges a d rest) rest e
      (fun xV x4 => (xV a - x4 0) * (x4 0 - x4 1) * (x4 0 - x4 1) * (x4 1 - x4 2) *
        (x4 2 - x4 3) * (x4 2 - x4 3) * (x4 3 - xV d))
      (fun xV => 4 * (xV a - xV d))
      (fun xV x4 => by
        simp only [subdivAdjEdges, polyGamma_append]
        have h1 : polyGamma (rest.map (Prod.map Sum.inl Sum.inl)) (Sum.elim xV x4) = polyGamma rest xV := by
          simp only [polyGamma, List.map_map]; rfl
        rw [h1]; simp [polyGamma]; ring)
      (fun xV => adj_digon_sum (xV a) (xV d))]
    have h4 :
        (∑ xV : V → ZMod 5, (∏ v : V, xV v) * (polyGamma rest xV * (4 * (xV a - xV d))) *
          ∏ b : Fin m, vand4 (xV (e (b, 0))) (xV (e (b, 1))) (xV (e (b, 2))) (xV (e (b, 3)))) =
        4 * invC ((a, d) :: rest) (fun b i => e (b, i)) := by
      unfold invC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xV _ => ?_
      simp only [polyGamma, List.map_cons, List.prod_cons]; ring
    rw [h4]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact mul_ne_zero (by decide) hne

private lemma hasNonzeroInv_subdivDisj {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (a d a' d' : V) (rest : List (V × V)) (h : HasNonzeroInv V m ((a, d) :: (a', d') :: rest)) :
    HasNonzeroInv (V ⊕ Fin 4) (m + 1) (subdivDisjEdges a d a' d' rest) := by
  rcases h with ⟨hdeg, e, hne⟩
  refine ⟨fun z => ?_, ?_⟩
  · simp only [subdivDisjEdges, mdeg_append, mdeg_map_inl]
    cases z with
    | inl v =>
      have hv := hdeg v
      simp only [mdeg_cons, Sum.inl.injEq, reduceCtorEq, ↓reduceIte] at hv ⊢
      simp only [mdeg, List.filter_nil, List.length_nil] at hv ⊢
      omega
    | inr i =>
      fin_cases i <;> simp [mdeg]
  · refine ⟨addBlockEquiv e, ?_⟩
    rw [invC_add_block (subdivDisjEdges a d a' d' rest) rest e
      (fun xV x4 => (xV a - x4 0) * (x4 0 - x4 1) * (x4 0 - x4 1) * (x4 1 - xV d) *
        (xV a' - x4 2) * (x4 2 - x4 3) * (x4 2 - x4 3) * (x4 3 - xV d'))
      (fun xV => 4 * (xV a - xV d) * (xV a' - xV d'))
      (fun xV x4 => by
        simp only [subdivDisjEdges, polyGamma_append]
        have h1 : polyGamma (rest.map (Prod.map Sum.inl Sum.inl)) (Sum.elim xV x4) = polyGamma rest xV := by
          simp only [polyGamma, List.map_map]; rfl
        rw [h1]; simp [polyGamma]; ring)
      (fun xV => disj_digon_sum (xV a) (xV d) (xV a') (xV d'))]
    have h4 :
        (∑ xV : V → ZMod 5, (∏ v : V, xV v) * (polyGamma rest xV * (4 * (xV a - xV d) * (xV a' - xV d'))) *
          ∏ b : Fin m, vand4 (xV (e (b, 0))) (xV (e (b, 1))) (xV (e (b, 2))) (xV (e (b, 3)))) =
        4 * invC ((a, d) :: (a', d') :: rest) (fun b i => e (b, i)) := by
      unfold invC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xV _ => ?_
      simp only [polyGamma, List.map_cons, List.prod_cons]; ring
    rw [h4]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact mul_ne_zero (by decide) hne

private lemma hasNonzeroInv_p6Gadget {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (a b : V) (rest : List (V × V)) (h : HasNonzeroInv V m ((a, b) :: (a, b) :: rest)) :
    HasNonzeroInv (V ⊕ Fin 4) (m + 1) (p6GadgetEdges a b rest) := by
  rcases h with ⟨hdeg, e, hne⟩
  refine ⟨fun z => ?_, ?_⟩
  · simp only [p6GadgetEdges, mdeg_append, mdeg_map_inl]
    cases z with
    | inl v =>
      have hv := hdeg v
      simp only [mdeg_cons, Sum.inl.injEq, reduceCtorEq, ↓reduceIte] at hv ⊢
      simp only [mdeg, List.filter_nil, List.length_nil] at hv ⊢
      omega
    | inr i =>
      fin_cases i <;> simp [mdeg]
  · refine ⟨addBlockEquiv e, ?_⟩
    rw [invC_add_block (p6GadgetEdges a b rest) rest e
      (fun xV x4 => (x4 0 - x4 1) * (x4 1 - x4 2) * (x4 2 - x4 0) * (x4 0 - x4 3) *
        (x4 1 - xV a) * (x4 2 - xV b) * (x4 3 - xV a) * (xV b - x4 3))
      (fun xV => (xV a - xV b) * (xV a - xV b))
      (fun xV x4 => by
        simp only [p6GadgetEdges, polyGamma_append]
        have h1 : polyGamma (rest.map (Prod.map Sum.inl Sum.inl)) (Sum.elim xV x4) = polyGamma rest xV := by
          simp only [polyGamma, List.map_map]; rfl
        rw [h1]; simp [polyGamma]; ring)
      (fun xV => p6_half_sum (xV a) (xV b))]
    have heq :
        (∑ xV : V → ZMod 5, (∏ v : V, xV v) * (polyGamma rest xV * ((xV a - xV b) * (xV a - xV b))) *
          ∏ blk : Fin m, vand4 (xV (e (blk, 0))) (xV (e (blk, 1))) (xV (e (blk, 2))) (xV (e (blk, 3)))) =
        invC ((a, b) :: (a, b) :: rest) (fun blk i => e (blk, i)) := by
      unfold invC
      refine Finset.sum_congr rfl fun xV _ => ?_
      simp only [polyGamma, List.map_cons, List.prod_cons]; ring
    rw [heq]
    exact hne

private lemma hasNonzeroInv_perm_edges {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {Γ₁ Γ₂ : List (V × V)} (hp : Γ₁.Perm Γ₂) (h : HasNonzeroInv V m Γ₁) :
    HasNonzeroInv V m Γ₂ := by
  rcases h with ⟨hdeg, e, hne⟩
  refine ⟨fun w => ?_, e, ?_⟩
  · have hm : mdeg Γ₁ w = mdeg Γ₂ w := by
      simp only [mdeg]
      rw [(hp.filter _).length_eq, (hp.filter _).length_eq]
    rw [← hm]; exact hdeg w
  · have heq : invC Γ₁ (fun b i => e (b, i)) = invC Γ₂ (fun b i => e (b, i)) := by
      unfold invC
      refine Finset.sum_congr rfl fun x _ => ?_
      have hpg : polyGamma Γ₁ x = polyGamma Γ₂ x :=
        (hp.map (fun p : V × V => x p.1 - x p.2)).prod_eq
      rw [hpg]
    rw [← heq]; exact hne

/-! ### Section 4A: Universal cycle-union construction with `HasNonzeroInv` -/

private lemma hasNonzeroInv_flip_head {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (a b : V) (rest : List (V × V)) (h : HasNonzeroInv V m ((a, b) :: rest)) :
    HasNonzeroInv V m ((b, a) :: rest) := by
  rcases h with ⟨hdeg, e, hne⟩
  refine ⟨fun w => ?_, e, ?_⟩
  · have hw := hdeg w
    simp only [mdeg_cons] at hw ⊢
    omega
  · have hneg : invC ((b, a) :: rest) (fun blk i => e (blk, i)) =
        - invC ((a, b) :: rest) (fun blk i => e (blk, i)) := by
      unfold invC
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [polyGamma, List.map_cons, List.prod_cons]; ring
    rw [hneg]
    exact neg_ne_zero.mpr hne

private lemma hasNonzeroInv_empty : HasNonzeroInv (Fin 0) 0 [] := by
  refine ⟨fun w => w.elim0, ⟨fun p => p.1.elim0, fun w => w.elim0, fun p => p.1.elim0, fun w => w.elim0⟩, ?_⟩
  unfold invC
  have hun : Fintype.card (Fin 0 → ZMod 5) = 1 := by simp
  have : (∑ x : Fin 0 → ZMod 5, (∏ v : Fin 0, x v) * polyGamma [] x *
      ∏ b : Fin 0, vand4 (x (b.elim0)) (x (b.elim0)) (x (b.elim0)) (x (b.elim0))) = 1 := by
    simp [polyGamma]
  change (∑ x : Fin 0 → ZMod 5, (∏ v : Fin 0, x v) * polyGamma [] x *
      ∏ b : Fin 0, vand4 (x (b.elim0)) (x (b.elim0)) (x (b.elim0)) (x (b.elim0))) ≠ 0
  rw [this]; decide

private def pathEdges {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: pathEdges (b :: rest)

private def cycListEdges {V : Type*} : List V → List (V × V)
  | [] => []
  | [a] => [(a, a)]
  | a :: b :: rest => pathEdges (a :: b :: rest) ++ [((a :: b :: rest).getLast (by simp), a)]

private def InEdge {V : Type*} (Γ : List (V × V)) (p : V × V) : Prop :=
  p ∈ Γ ∨ (p.2, p.1) ∈ Γ

private instance {V : Type*} [DecidableEq V] (Γ : List (V × V)) (p : V × V) :
    Decidable (InEdge Γ p) := by
  unfold InEdge; infer_instance

private lemma pathEdges_map {V W : Type*} (f : V → W) (L : List V) :
    pathEdges (L.map f) = (pathEdges L).map (Prod.map f f) := by
  match L with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [List.map_cons, pathEdges, Prod.map_apply]
    exact congrArg ((f a, f b) :: ·) (pathEdges_map f (b :: rest))

private lemma flatten_map_map {α β : Type*} (f : α → β) (Ls : List (List α)) :
    (Ls.map (List.map f)).flatten = Ls.flatten.map f := by
  induction Ls with
  | nil => rfl
  | cons L r ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

private lemma map_length_map {α β : Type*} (f : α → β) (Ls : List (List α)) :
    (Ls.map (List.map f)).map List.length = Ls.map List.length := by
  induction Ls with
  | nil => rfl
  | cons L r ih => simp only [List.map_cons, List.length_map, ih]

private lemma cycListEdges_map {V W : Type*} (f : V → W) (L : List V) :
    cycListEdges (L.map f) = (cycListEdges L).map (Prod.map f f) := by
  match L with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    have h1 : pathEdges (f a :: f b :: rest.map f) = (pathEdges (a :: b :: rest)).map (Prod.map f f) :=
      pathEdges_map f (a :: b :: rest)
    have h2 : (f a :: f b :: rest.map f).getLast (by simp) = f ((a :: b :: rest).getLast (by simp)) := by
      simpa only [List.map_cons] using List.getLast_map (f := f) (l := a :: b :: rest) (by simp)
    simp only [List.map_cons, cycListEdges, List.map_append, List.map_nil, Prod.map_apply]
    rw [h1, h2]

private lemma pathEdges_mem_left {V : Type*} {L : List V} {p : V × V}
    (hp : p ∈ pathEdges L) : p.1 ∈ L ∧ p.2 ∈ L := by
  match L with
  | [] => simp [pathEdges] at hp
  | [_] => simp [pathEdges] at hp
  | a :: b :: rest =>
    simp only [pathEdges, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact ⟨by simp, by simp⟩
    · rcases pathEdges_mem_left hrest with ⟨h1, h2⟩
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

private lemma cycListEdges_mem_verts {V : Type*} {L : List V} {p : V × V}
    (hp : p ∈ cycListEdges L) : p.1 ∈ L ∧ p.2 ∈ L := by
  match L with
  | [] => simp [cycListEdges] at hp
  | [a] => simp [cycListEdges] at hp; subst hp; exact ⟨by simp, by simp⟩
  | a :: b :: rest =>
    simp only [cycListEdges, List.mem_append, List.mem_singleton] at hp
    rcases hp with h | rfl
    · exact pathEdges_mem_left h
    · exact ⟨List.getLast_mem (by simp), by simp⟩

private lemma mem_pathEdges_append_left {V : Type*} (L₁ L₂ : List V) {p : V × V}
    (hp : p ∈ pathEdges L₁) : p ∈ pathEdges (L₁ ++ L₂) := by
  match L₁ with
  | [] => simp [pathEdges] at hp
  | [_] => simp [pathEdges] at hp
  | a :: b :: rest =>
    simp only [pathEdges, List.mem_cons] at hp
    simp only [List.cons_append, pathEdges, List.mem_cons]
    rcases hp with rfl | hrest
    · exact Or.inl rfl
    · exact Or.inr (mem_pathEdges_append_left (b :: rest) L₂ hrest)

private lemma mem_pathEdges_append_right {V : Type*} (L₁ L₂ : List V) {p : V × V}
    (hp : p ∈ pathEdges L₂) : p ∈ pathEdges (L₁ ++ L₂) := by
  induction L₁ with
  | nil => simpa using hp
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases L₂ with
      | nil => simp [pathEdges] at hp
      | cons b t => simp [pathEdges, hp]
    | cons b t =>
      simp only [List.cons_append, pathEdges, List.mem_cons]
      exact Or.inr ih

private lemma mem_pathEdges_append_iff {V : Type*} (L₁ L₂ : List V) (p : V × V) :
    p ∈ pathEdges (L₁ ++ L₂) ↔
      p ∈ pathEdges L₁ ∨ p ∈ pathEdges L₂ ∨
      (L₁.getLast? = some p.1 ∧ L₂.head? = some p.2) := by
  induction L₁ with
  | nil => simp [pathEdges]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases L₂ with
      | nil => simp [pathEdges]
      | cons b t =>
        simp only [List.cons_append, List.nil_append, pathEdges, List.mem_cons, List.not_mem_nil,
          false_or, List.getLast?_singleton, Option.some.injEq, List.head?_cons]
        constructor
        · rintro (rfl | h)
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl h
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inr h
          · exact Or.inl (Prod.ext h1.symm h2.symm)
    | cons b t =>
      simp only [List.cons_append, pathEdges, List.mem_cons, List.getLast?_cons_cons]
      rw [← List.cons_append, ih]
      tauto

private lemma mem_pathEdges_of_adj_nodup_not_closing {V : Type*} {a b : V} {rest : List V}
    (hnodup : (a :: b :: rest).Nodup) (hlen : 3 ≤ (a :: b :: rest).length) :
    let last := (a :: b :: rest).getLast (by simp)
    (last, a) ∉ pathEdges (a :: b :: rest) ∧ (a, last) ∉ pathEdges (a :: b :: rest) := by
  intro last
  have h1 : ∀ (L : List V) (x : V), (L ++ [x]).Nodup → ∀ y, (x, y) ∉ pathEdges (L ++ [x]) := by
    intro L x hnd y
    induction L with
    | nil => simp [pathEdges]
    | cons u t ih =>
      cases t with
      | nil =>
        simp only [List.cons_append, List.nil_append, pathEdges, List.mem_singleton, Prod.mk.injEq]
        rintro ⟨rfl, _⟩
        simp at hnd
      | cons v s =>
        simp only [List.cons_append, pathEdges, List.mem_cons, Prod.mk.injEq]
        rintro (⟨rfl, _⟩ | h)
        · simp at hnd
        · exact ih (List.nodup_cons.mp hnd).2 h
  have h2 : ∀ (u : V) (mid : List V) (x : V), mid ≠ [] → (u :: mid ++ [x]).Nodup →
      (u, x) ∉ pathEdges (u :: mid ++ [x]) := by
    intro u mid x hmid hnd
    cases mid with
    | nil => exact (hmid rfl).elim
    | cons v s =>
      simp only [List.cons_append, pathEdges, List.mem_cons, Prod.mk.injEq]
      rintro (⟨_, rfl⟩ | h)
      · have hnd' := (List.nodup_cons.mp hnd).2
        simp at hnd'
      · have hu := (pathEdges_mem_left h).1
        have hnd1 := (List.nodup_cons.mp hnd).1
        exact hnd1 hu
  have hdecomp : ∃ mid : List V, mid ≠ [] ∧ a :: b :: rest = a :: mid ++ [last] := by
    cases rest with
    | nil => simp at hlen
    | cons c s =>
      have hne : (b :: c :: s) ≠ [] := by simp
      refine ⟨(b :: c :: s).dropLast, ?_, ?_⟩
      · intro hem
        have := congrArg List.length hem
        simp at this
      · have hgl : (a :: b :: c :: s).getLast (by simp) = (b :: c :: s).getLast hne := by simp
        dsimp only [last]
        rw [hgl, List.cons_append, List.dropLast_append_getLast hne]
  rcases hdecomp with ⟨mid, hmid, heq⟩
  constructor
  · rw [heq]
    have hnd : ((a :: mid) ++ [last]).Nodup := by simpa [heq] using hnodup
    exact h1 (a :: mid) last hnd a
  · rw [heq]
    have hnd : (a :: mid ++ [last]).Nodup := by simpa [heq] using hnodup
    exact h2 a mid last hmid hnd

private lemma mem_cycListEdges_of_mem_pathEdges {V : Type*} {L : List V} {p : V × V}
    (hp : p ∈ pathEdges L) : p ∈ cycListEdges L := by
  match L with
  | [] => simp [pathEdges] at hp
  | [_] => simp [pathEdges] at hp
  | a :: b :: rest => simp [cycListEdges, hp]

private def RealizesCycles (ns : List ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Γ : List (V × V)) (Cs : List (List V)),
    HasNonzeroInv V (ns.sum / 4) Γ ∧
    Cs.map List.length = ns ∧
    Cs.flatten.Nodup ∧
    Cs.flatten.length = Fintype.card V ∧
    ∀ C ∈ Cs, ∀ p ∈ cycListEdges C, InEdge Γ p

private lemma realizesCycles_empty : RealizesCycles [] := by
  refine ⟨Fin 0, inferInstance, inferInstance, [], [], hasNonzeroInv_empty, rfl,
    List.nodup_nil, by simp, fun C hC => by simp at hC⟩

private lemma realizesCycles_perm {ns₁ ns₂ : List ℕ} (hp : ns₁.Perm ns₂)
    (h : RealizesCycles ns₁) : RealizesCycles ns₂ := by
  rcases h with ⟨V, _, _, Γ, Cs, hinv, hmap, hnd, hlen, hedg⟩
  have hsum : ns₁.sum = ns₂.sum := hp.sum_eq
  -- Reorder Cs to match ns₂ via induction on hp
  have hex : ∀ {ms₁ ms₂ : List ℕ} (hp' : ms₁.Perm ms₂) (Ks : List (List V)),
      Ks.map List.length = ms₁ → ∃ Ks' : List (List V), Ks.Perm Ks' ∧ Ks'.map List.length = ms₂ := by
    intro ms₁ ms₂ hp'
    induction hp' with
    | nil => intro Ks hK; exact ⟨Ks, List.Perm.refl _, hK⟩
    | cons x _ ih =>
      intro Ks hK
      cases Ks with
      | nil => simp at hK
      | cons K rest =>
        simp only [List.map_cons, List.cons.injEq] at hK
        rcases ih rest hK.2 with ⟨rest', hperm, hmap'⟩
        exact ⟨K :: rest', hperm.cons K, by simp [hK.1, hmap']⟩
    | swap x y l =>
      intro Ks hK
      cases Ks with
      | nil => simp at hK
      | cons K₁ r1 =>
        cases r1 with
        | nil => simp at hK
        | cons K₂ r2 =>
          simp only [List.map_cons, List.cons.injEq] at hK
          exact ⟨K₂ :: K₁ :: r2, List.Perm.swap K₂ K₁ r2, by simp [hK.1, hK.2.1, hK.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro Ks hK
      rcases ih1 Ks hK with ⟨Ks1, hp1, hm1⟩
      rcases ih2 Ks1 hm1 with ⟨Ks2, hp2, hm2⟩
      exact ⟨Ks2, hp1.trans hp2, hm2⟩
  rcases hex hp Cs hmap with ⟨Cs', hCp, hmap'⟩
  have hflat : Cs.flatten.Perm Cs'.flatten := List.Perm.flatten hCp
  refine ⟨V, inferInstance, inferInstance, Γ, Cs', hsum ▸ hinv, hmap',
    hflat.nodup_iff.mp hnd, by rw [← hflat.length_eq, hlen], fun C hC => hedg C (hCp.mem_iff.mpr hC)⟩

private lemma realizesCycles_append {ns₁ ns₂ : List ℕ}
    (h4₁ : 4 ∣ ns₁.sum) (h4₂ : 4 ∣ ns₂.sum)
    (h₁ : RealizesCycles ns₁) (h₂ : RealizesCycles ns₂) :
    RealizesCycles (ns₁ ++ ns₂) := by
  rcases h₁ with ⟨V₁, _, _, Γ₁, Cs₁, hinv₁, hmap₁, hnd₁, hlen₁, hedg₁⟩
  rcases h₂ with ⟨V₂, _, _, Γ₂, Cs₂, hinv₂, hmap₂, hnd₂, hlen₂, hedg₂⟩
  have hdiv : (ns₁ ++ ns₂).sum / 4 = ns₁.sum / 4 + ns₂.sum / 4 := by
    rw [List.sum_append]; omega
  refine ⟨V₁ ⊕ V₂, inferInstance, inferInstance,
    Γ₁.map (Prod.map Sum.inl Sum.inl) ++ Γ₂.map (Prod.map Sum.inr Sum.inr),
    Cs₁.map (List.map Sum.inl) ++ Cs₂.map (List.map Sum.inr),
    hdiv ▸ hasNonzeroInv_disjointUnion hinv₁ hinv₂, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, map_length_map, map_length_map, hmap₁, hmap₂]
  · rw [List.flatten_append, flatten_map_map, flatten_map_map, List.nodup_append]
    refine ⟨hnd₁.map Sum.inl_injective, hnd₂.map Sum.inr_injective, fun x hx y hy => ?_⟩
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    simp
  · rw [List.flatten_append, List.length_append, flatten_map_map, flatten_map_map,
      List.length_map, List.length_map, hlen₁, hlen₂, Fintype.card_sum]
  · intro C hC p hp
    rcases List.mem_append.mp hC with hC1 | hC2
    · rcases List.mem_map.mp hC1 with ⟨C₀, hC₀, rfl⟩
      rw [cycListEdges_map] at hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases hedg₁ C₀ hC₀ q hq with hmem | hrev
      · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨q, hmem, rfl⟩))
      · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨(q.2, q.1), hrev, rfl⟩))
    · rcases List.mem_map.mp hC2 with ⟨C₀, hC₀, rfl⟩
      rw [cycListEdges_map] at hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases hedg₂ C₀ hC₀ q hq with hmem | hrev
      · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨q, hmem, rfl⟩))
      · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨(q.2, q.1), hrev, rfl⟩))

private lemma hasNonzeroInv_bring_to_front {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    {Γ : List (V × V)} {a d : V} (h : HasNonzeroInv V m Γ) (hin : InEdge Γ (a, d)) :
    ∃ rest : List (V × V), HasNonzeroInv V m ((a, d) :: rest) ∧
      ∀ p : V × V, p ≠ (a, d) → p ≠ (d, a) → InEdge Γ p → InEdge rest p := by
  rcases hin with hmem | hrev
  · refine ⟨Γ.erase (a, d), hasNonzeroInv_perm_edges (List.perm_cons_erase hmem) h, ?_⟩
    intro p h1 h2 hp
    rcases hp with hp1 | hp2
    · exact Or.inl ((List.mem_erase_of_ne h1).mpr hp1)
    · exact Or.inr ((List.mem_erase_of_ne (fun heq => h2 (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)))).mpr hp2)
  · have hperm : Γ.Perm ((d, a) :: Γ.erase (d, a)) := List.perm_cons_erase hrev
    refine ⟨Γ.erase (d, a), hasNonzeroInv_flip_head d a _ (hasNonzeroInv_perm_edges hperm h), ?_⟩
    intro p h1 h2 hp
    rcases hp with hp1 | hp2
    · exact Or.inl ((List.mem_erase_of_ne h2).mpr hp1)
    · exact Or.inr ((List.mem_erase_of_ne (fun heq => h1 (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)))).mpr hp2)

private lemma realizesCycles_add4 {n : ℕ} {ns : List ℕ} (hn : 3 ≤ n)
    (h : RealizesCycles (n :: ns)) : RealizesCycles ((n + 4) :: ns) := by
  rcases h with ⟨V, _, _, Γ, Cs, hinv, hmap, hnd, hlen, hedg⟩
  cases Cs with
  | nil => simp at hmap
  | cons C restCs =>
    simp only [List.map_cons, List.cons.injEq] at hmap
    rcases hmap with ⟨hClen, hrmap⟩
    rcases C with _ | ⟨d, _ | ⟨b, tail⟩⟩
    · simp at hClen; omega
    · simp at hClen; omega
    · let a := (d :: b :: tail).getLast (by simp)
      have had : InEdge Γ (a, d) := hedg (d :: b :: tail) (by simp) (a, d) (by simp [cycListEdges, a])
      rcases hasNonzeroInv_bring_to_front hinv had with ⟨rest, hinv', hrest⟩
      have hnd_app : ((d :: b :: tail) ++ restCs.flatten).Nodup := hnd
      have hCnd : (d :: b :: tail).Nodup := (List.nodup_append.mp hnd_app).1
      have hndR : restCs.flatten.Nodup := (List.nodup_append.mp hnd_app).2.1
      have hdisj : ∀ x ∈ (d :: b :: tail), ∀ y ∈ restCs.flatten, x ≠ y :=
        (List.nodup_append.mp hnd_app).2.2
      have hnc := mem_pathEdges_of_adj_nodup_not_closing hCnd (by omega)
      have hdiv : ((n + 4) :: ns).sum / 4 = (n :: ns).sum / 4 + 1 := by
        simp only [List.sum_cons]; omega
      let C' : List (V ⊕ Fin 4) := (d :: b :: tail).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]
      let restCs' : List (List (V ⊕ Fin 4)) := restCs.map (List.map Sum.inl)
      have hflatR : restCs'.flatten = restCs.flatten.map Sum.inl := flatten_map_map Sum.inl restCs
      have hinr4_nd : ([Sum.inr (0 : Fin 4), Sum.inr 1, Sum.inr 2, Sum.inr 3] : List (V ⊕ Fin 4)).Nodup := by
        have h4 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
        have := h4.map (@Sum.inr_injective V (Fin 4))
        exact this
      refine ⟨V ⊕ Fin 4, inferInstance, inferInstance, subdivAdjEdges a d rest, C' :: restCs',
        hdiv ▸ hasNonzeroInv_subdivAdj a d rest hinv', ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, map_length_map, hrmap]
        have hlenC' : C'.length = n + 4 := by
          dsimp only [C']; rw [List.length_append, List.length_map, hClen]; rfl
        rw [hlenC']
      · simp only [List.flatten_cons, C', hflatR, List.append_assoc, List.nodup_append]
        refine ⟨hCnd.map Sum.inl_injective, ?_, ?_⟩
        · refine ⟨hinr4_nd, hndR.map Sum.inl_injective, fun x hx y hy => ?_⟩
          rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp
        · intro x hx y hy
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          rcases List.mem_append.mp hy with hy1 | hy2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1
            rcases hy1 with rfl | rfl | rfl | rfl <;> simp
          · rcases List.mem_map.mp hy2 with ⟨v, hv, rfl⟩
            exact fun heq => hdisj u hu v hv (Sum.inl.inj heq)
      · have hlen' : (d :: b :: tail).length + restCs.flatten.length = Fintype.card V := by
          rw [← List.length_append]; exact hlen
        rw [List.flatten_cons, List.length_append, hflatR, List.length_map,
          Fintype.card_sum, Fintype.card_fin]
        dsimp only [C']
        rw [List.length_append, List.length_map]
        change (d :: b :: tail).length + 4 + restCs.flatten.length = Fintype.card V + 4
        omega
      · intro K hK p hp
        rcases List.mem_cons.mp hK with rfl | hKrest
        · have hcyc : cycListEdges C' = pathEdges C' ++ [(Sum.inr 3, Sum.inl d)] := by
            dsimp only [C']
            simp only [List.map_cons, List.cons_append, cycListEdges]
            congr 2
            simp
          rw [hcyc, List.mem_append, List.mem_singleton] at hp
          rcases hp with hpath | rfl
          · rw [mem_pathEdges_append_iff] at hpath
            rcases hpath with hL | hR | ⟨hgl, hhd⟩
            · rw [pathEdges_map] at hL
              rcases List.mem_map.mp hL with ⟨q, hq, rfl⟩
              have hq1 : q ≠ (a, d) := fun heq => hnc.1 (heq ▸ hq)
              have hq2 : q ≠ (d, a) := fun heq => hnc.2 (heq ▸ hq)
              have hqΓ : InEdge Γ q := hedg (d :: b :: tail) (by simp) q (mem_cycListEdges_of_mem_pathEdges hq)
              rcases hrest q hq1 hq2 hqΓ with hm | hr
              · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨q, hm, rfl⟩))
              · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨(q.2, q.1), hr, rfl⟩))
            · simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at hR
              rcases hR with rfl | rfl | rfl <;> exact Or.inl (by simp [subdivAdjEdges])
            · have hp1 : p.1 = Sum.inl a := by
                have hgl' : ((d :: b :: tail).map (@Sum.inl V (Fin 4))).getLast? = some (Sum.inl a) := by
                  rw [List.getLast?_eq_some_getLast (by simp)]
                  congr 1; exact List.getLast_map (by simp)
                rw [hgl'] at hgl; exact (Option.some.inj hgl).symm
              have hp2 : p.2 = Sum.inr 0 := by
                simp at hhd; exact hhd.symm
              have hpeq : p = (Sum.inl a, Sum.inr 0) := Prod.ext hp1 hp2
              rw [hpeq]
              exact Or.inl (by simp [subdivAdjEdges])
          · exact Or.inl (by simp [subdivAdjEdges])
        · rcases List.mem_map.mp hKrest with ⟨K₀, hK₀, rfl⟩
          rw [cycListEdges_map] at hp
          rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
          have hqverts := cycListEdges_mem_verts hq
          have ha_mem : a ∈ d :: b :: tail := List.getLast_mem (by simp)
          have hq1 : q ≠ (a, d) := fun heq =>
            hdisj a ha_mem q.1 (List.mem_flatten.mpr ⟨K₀, hK₀, hqverts.1⟩) (congrArg Prod.fst heq).symm
          have hq2 : q ≠ (d, a) := fun heq =>
            hdisj a ha_mem q.2 (List.mem_flatten.mpr ⟨K₀, hK₀, hqverts.2⟩) (congrArg Prod.snd heq).symm
          have hqΓ : InEdge Γ q := hedg K₀ (List.mem_cons_of_mem _ hK₀) q hq
          rcases hrest q hq1 hq2 hqΓ with hm | hr
          · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨q, hm, rfl⟩))
          · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨(q.2, q.1), hr, rfl⟩))

private lemma realizesCycles_add4k {n : ℕ} {ns : List ℕ} (hn : 3 ≤ n) (k : ℕ)
    (h : RealizesCycles (n :: ns)) : RealizesCycles ((n + 4 * k) :: ns) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have heq : n + 4 * (k + 1) = (n + 4 * k) + 4 := by omega
    rw [heq]
    exact realizesCycles_add4 (by omega) ih

private lemma realizesCycles_subdivDisj {n₁ n₂ : ℕ} {ns : List ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (h : RealizesCycles (n₁ :: n₂ :: ns)) :
    RealizesCycles ((n₁ + 2) :: (n₂ + 2) :: ns) := by
  rcases h with ⟨V, _, _, Γ, Cs, hinv, hmap, hnd, hlen, hedg⟩
  cases Cs with
  | nil => simp at hmap
  | cons C₁ r1 =>
    cases r1 with
    | nil => simp at hmap
    | cons C₂ restCs =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨hC1len, hC2len, hrmap⟩
      rcases C₁ with _ | ⟨d₁, _ | ⟨b₁, t₁⟩⟩
      · simp at hC1len; omega
      · simp at hC1len; omega
      · rcases C₂ with _ | ⟨d₂, _ | ⟨b₂, t₂⟩⟩
        · simp at hC2len; omega
        · simp at hC2len; omega
        · let a₁ := (d₁ :: b₁ :: t₁).getLast (by simp)
          let a₂ := (d₂ :: b₂ :: t₂).getLast (by simp)
          have hnd12 : ((d₁ :: b₁ :: t₁) ++ (d₂ :: b₂ :: t₂) ++ restCs.flatten).Nodup := by
            rw [List.append_assoc]; exact hnd
          have hnd1 : (d₁ :: b₁ :: t₁).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd12).1).1
          have hnd2 : (d₂ :: b₂ :: t₂).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd12).1).2.1
          have hdisj12 : ∀ x ∈ (d₁ :: b₁ :: t₁), ∀ y ∈ (d₂ :: b₂ :: t₂), x ≠ y :=
            (List.nodup_append.mp (List.nodup_append.mp hnd12).1).2.2
          have hdisj1R : ∀ x ∈ (d₁ :: b₁ :: t₁), ∀ y ∈ restCs.flatten, x ≠ y := fun x hx y hy =>
            (List.nodup_append.mp hnd12).2.2 x (List.mem_append_left _ hx) y hy
          have hdisj2R : ∀ x ∈ (d₂ :: b₂ :: t₂), ∀ y ∈ restCs.flatten, x ≠ y := fun x hx y hy =>
            (List.nodup_append.mp hnd12).2.2 x (List.mem_append_right _ hx) y hy
          have had1 : InEdge Γ (a₁, d₁) := hedg (d₁ :: b₁ :: t₁) (by simp) (a₁, d₁) (by simp [cycListEdges, a₁])
          rcases hasNonzeroInv_bring_to_front hinv had1 with ⟨rest1, hinv1, hrest1⟩
          have ha1_mem : a₁ ∈ d₁ :: b₁ :: t₁ := List.getLast_mem (by simp)
          have ha2_mem : a₂ ∈ d₂ :: b₂ :: t₂ := List.getLast_mem (by simp)
          have hd2_mem : d₂ ∈ d₂ :: b₂ :: t₂ := by simp
          have had2_Γ : InEdge Γ (a₂, d₂) := hedg (d₂ :: b₂ :: t₂) (by simp) (a₂, d₂) (by simp [cycListEdges, a₂])
          have had2_ne1 : (a₂, d₂) ≠ (a₁, d₁) := fun heq => hdisj12 a₁ ha1_mem a₂ ha2_mem (congrArg Prod.fst heq).symm
          have had2_ne2 : (a₂, d₂) ≠ (d₁, a₁) := fun heq => hdisj12 a₁ ha1_mem d₂ hd2_mem (congrArg Prod.snd heq).symm
          have had2 : InEdge rest1 (a₂, d₂) := hrest1 (a₂, d₂) had2_ne1 had2_ne2 had2_Γ
          have hinv1_swap : ∃ rest : List (V × V), HasNonzeroInv V ((n₁ :: n₂ :: ns).sum / 4) ((a₁, d₁) :: (a₂, d₂) :: rest) ∧
              ∀ p : V × V, p ≠ (a₁, d₁) → p ≠ (d₁, a₁) → p ≠ (a₂, d₂) → p ≠ (d₂, a₂) → InEdge Γ p → InEdge rest p := by
            rcases had2 with hm | hr
            · refine ⟨rest1.erase (a₂, d₂), ?_, ?_⟩
              · exact hasNonzeroInv_perm_edges ((List.perm_cons_erase hm).cons (a₁, d₁)) hinv1
              · intro p h1 h2 h3 h4 hp
                rcases hrest1 p h1 h2 hp with hp1 | hp2
                · exact Or.inl ((List.mem_erase_of_ne h3).mpr hp1)
                · exact Or.inr ((List.mem_erase_of_ne (fun heq => h4 (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)))).mpr hp2)
            · refine ⟨rest1.erase (d₂, a₂), ?_, ?_⟩
              · have h1 := hasNonzeroInv_perm_edges ((List.perm_cons_erase hr).cons (a₁, d₁)) hinv1
                have h2 := hasNonzeroInv_perm_edges (List.Perm.swap (d₂, a₂) (a₁, d₁) _) h1
                have h3 := hasNonzeroInv_flip_head d₂ a₂ _ h2
                exact hasNonzeroInv_perm_edges (List.Perm.swap (a₁, d₁) (a₂, d₂) _) h3
              · intro p h1 h2 h3 h4 hp
                rcases hrest1 p h1 h2 hp with hp1 | hp2
                · exact Or.inl ((List.mem_erase_of_ne h4).mpr hp1)
                · exact Or.inr ((List.mem_erase_of_ne (fun heq => h3 (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)))).mpr hp2)
          rcases hinv1_swap with ⟨rest, hinv2, hrest⟩
          have hnc1 := mem_pathEdges_of_adj_nodup_not_closing hnd1 (by omega)
          have hnc2 := mem_pathEdges_of_adj_nodup_not_closing hnd2 (by omega)
          have hdiv : ((n₁ + 2) :: (n₂ + 2) :: ns).sum / 4 = (n₁ :: n₂ :: ns).sum / 4 + 1 := by
            simp only [List.sum_cons]; omega
          let C₁' : List (V ⊕ Fin 4) := (d₁ :: b₁ :: t₁).map Sum.inl ++ [Sum.inr 0, Sum.inr 1]
          let C₂' : List (V ⊕ Fin 4) := (d₂ :: b₂ :: t₂).map Sum.inl ++ [Sum.inr 2, Sum.inr 3]
          let restCs' : List (List (V ⊕ Fin 4)) := restCs.map (List.map Sum.inl)
          have hflatR : restCs'.flatten = restCs.flatten.map Sum.inl := flatten_map_map Sum.inl restCs
          have hinr4_nd : ([Sum.inr (0 : Fin 4), Sum.inr 1, Sum.inr 2, Sum.inr 3] : List (V ⊕ Fin 4)).Nodup := by
            have h4 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
            exact h4.map (@Sum.inr_injective V (Fin 4))
          refine ⟨V ⊕ Fin 4, inferInstance, inferInstance, subdivDisjEdges a₁ d₁ a₂ d₂ rest, C₁' :: C₂' :: restCs',
            hdiv ▸ hasNonzeroInv_subdivDisj a₁ d₁ a₂ d₂ rest hinv2, ?_, ?_, ?_, ?_⟩
          · rw [List.map_cons, List.map_cons, map_length_map, hrmap]
            have hlen1 : C₁'.length = n₁ + 2 := by
              dsimp only [C₁']; rw [List.length_append, List.length_map, hC1len]; rfl
            have hlen2 : C₂'.length = n₂ + 2 := by
              dsimp only [C₂']; rw [List.length_append, List.length_map, hC2len]; rfl
            rw [hlen1, hlen2]
          · simp only [List.flatten_cons, C₁', C₂', hflatR]
            have hndA : ((d₁ :: b₁ :: t₁).map (@Sum.inl V (Fin 4)) ++ [Sum.inr 0, Sum.inr 1] ++
                ((d₂ :: b₂ :: t₂).map Sum.inl ++ [Sum.inr 2, Sum.inr 3] ++ restCs.flatten.map Sum.inl)).Nodup := by
              have hperm : ((d₁ :: b₁ :: t₁).map (@Sum.inl V (Fin 4)) ++ [Sum.inr 0, Sum.inr 1] ++
                  ((d₂ :: b₂ :: t₂).map Sum.inl ++ [Sum.inr 2, Sum.inr 3] ++ restCs.flatten.map Sum.inl)).Perm
                  (((d₁ :: b₁ :: t₁) ++ (d₂ :: b₂ :: t₂) ++ restCs.flatten).map Sum.inl ++
                    [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
                simp only [List.map_append]
                have hp1 : ([Sum.inr 0, Sum.inr 1] ++ ((d₂ :: b₂ :: t₂).map (@Sum.inl V (Fin 4)) ++
                    ([Sum.inr 2, Sum.inr 3] ++ restCs.flatten.map Sum.inl))).Perm
                    ((d₂ :: b₂ :: t₂).map Sum.inl ++ (restCs.flatten.map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3])) := by
                  have ha : ([Sum.inr 2, Sum.inr 3] ++ restCs.flatten.map (@Sum.inl V (Fin 4))).Perm
                      (restCs.flatten.map Sum.inl ++ [Sum.inr 2, Sum.inr 3]) := List.perm_append_comm
                  have hb := List.Perm.append_left ((d₂ :: b₂ :: t₂).map (@Sum.inl V (Fin 4))) ha
                  have hc := List.Perm.append_left [Sum.inr (0 : Fin 4), Sum.inr 1] hb
                  refine hc.trans ?_
                  have hd : ([Sum.inr (0 : Fin 4), Sum.inr 1] ++
                      ((d₂ :: b₂ :: t₂).map (@Sum.inl V (Fin 4)) ++ (restCs.flatten.map Sum.inl ++ [Sum.inr 2, Sum.inr 3]))).Perm
                      (((d₂ :: b₂ :: t₂).map Sum.inl ++ (restCs.flatten.map Sum.inl ++ [Sum.inr 2, Sum.inr 3])) ++ [Sum.inr 0, Sum.inr 1]) :=
                    List.perm_append_comm
                  refine hd.trans ?_
                  simp only [List.append_assoc]
                  refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
                  exact List.perm_append_comm
                simp only [List.append_assoc]
                exact List.Perm.append_left _ hp1
              rw [hperm.nodup_iff, List.nodup_append]
              refine ⟨hnd12.map Sum.inl_injective, hinr4_nd, fun x hx y hy => ?_⟩
              rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl <;> simp
            simpa only [List.append_assoc] using hndA
          · have hlen' : (d₁ :: b₁ :: t₁).length + ((d₂ :: b₂ :: t₂).length + restCs.flatten.length) = Fintype.card V := by
              rw [← List.length_append, ← List.length_append]; exact hlen
            rw [List.flatten_cons, List.flatten_cons, List.length_append, List.length_append,
              hflatR, List.length_map, Fintype.card_sum, Fintype.card_fin]
            dsimp only [C₁', C₂']
            rw [List.length_append, List.length_map, List.length_append, List.length_map]
            change (d₁ :: b₁ :: t₁).length + 2 + ((d₂ :: b₂ :: t₂).length + 2 + restCs.flatten.length) = Fintype.card V + 4
            omega
          · intro K hK p hp
            rcases List.mem_cons.mp hK with rfl | hK2
            · have hcyc : cycListEdges C₁' = pathEdges C₁' ++ [(Sum.inr 1, Sum.inl d₁)] := by
                dsimp only [C₁']
                simp only [List.map_cons, List.cons_append, cycListEdges]
                congr 2; simp
              rw [hcyc, List.mem_append, List.mem_singleton] at hp
              rcases hp with hpath | rfl
              · rw [mem_pathEdges_append_iff] at hpath
                rcases hpath with hL | hR | ⟨hgl, hhd⟩
                · rw [pathEdges_map] at hL
                  rcases List.mem_map.mp hL with ⟨q, hq, rfl⟩
                  have hqv := pathEdges_mem_left hq
                  have hq1 : q ≠ (a₁, d₁) := fun heq => hnc1.1 (heq ▸ hq)
                  have hq2 : q ≠ (d₁, a₁) := fun heq => hnc1.2 (heq ▸ hq)
                  have hq3 : q ≠ (a₂, d₂) := fun heq => hdisj12 q.1 hqv.1 a₂ ha2_mem (congrArg Prod.fst heq)
                  have hq4 : q ≠ (d₂, a₂) := fun heq => hdisj12 q.2 hqv.2 a₂ ha2_mem (congrArg Prod.snd heq)
                  have hqΓ : InEdge Γ q := hedg (d₁ :: b₁ :: t₁) (by simp) q (mem_cycListEdges_of_mem_pathEdges hq)
                  rcases hrest q hq1 hq2 hq3 hq4 hqΓ with hm | hr
                  · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨q, hm, rfl⟩))
                  · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨(q.2, q.1), hr, rfl⟩))
                · simp only [pathEdges, List.mem_singleton] at hR
                  subst hR; exact Or.inl (by simp [subdivDisjEdges])
                · have hp1 : p.1 = Sum.inl a₁ := by
                    have hgl' : ((d₁ :: b₁ :: t₁).map (@Sum.inl V (Fin 4))).getLast? = some (Sum.inl a₁) := by
                      rw [List.getLast?_eq_some_getLast (by simp)]; congr 1; exact List.getLast_map (by simp)
                    rw [hgl'] at hgl; exact (Option.some.inj hgl).symm
                  have hp2 : p.2 = Sum.inr 0 := by simp at hhd; exact hhd.symm
                  have hpeq : p = (Sum.inl a₁, Sum.inr 0) := Prod.ext hp1 hp2
                  rw [hpeq]; exact Or.inl (by simp [subdivDisjEdges])
              · exact Or.inl (by simp [subdivDisjEdges])
            · rcases List.mem_cons.mp hK2 with rfl | hKrest
              · have hcyc : cycListEdges C₂' = pathEdges C₂' ++ [(Sum.inr 3, Sum.inl d₂)] := by
                  dsimp only [C₂']
                  simp only [List.map_cons, List.cons_append, cycListEdges]
                  congr 2; simp
                rw [hcyc, List.mem_append, List.mem_singleton] at hp
                rcases hp with hpath | rfl
                · rw [mem_pathEdges_append_iff] at hpath
                  rcases hpath with hL | hR | ⟨hgl, hhd⟩
                  · rw [pathEdges_map] at hL
                    rcases List.mem_map.mp hL with ⟨q, hq, rfl⟩
                    have hqv := pathEdges_mem_left hq
                    have hq1 : q ≠ (a₁, d₁) := fun heq => hdisj12 a₁ ha1_mem q.1 hqv.1 (congrArg Prod.fst heq).symm
                    have hq2 : q ≠ (d₁, a₁) := fun heq => hdisj12 a₁ ha1_mem q.2 hqv.2 (congrArg Prod.snd heq).symm
                    have hq3 : q ≠ (a₂, d₂) := fun heq => hnc2.1 (heq ▸ hq)
                    have hq4 : q ≠ (d₂, a₂) := fun heq => hnc2.2 (heq ▸ hq)
                    have hqΓ : InEdge Γ q := hedg (d₂ :: b₂ :: t₂) (by simp) q (mem_cycListEdges_of_mem_pathEdges hq)
                    rcases hrest q hq1 hq2 hq3 hq4 hqΓ with hm | hr
                    · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨q, hm, rfl⟩))
                    · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨(q.2, q.1), hr, rfl⟩))
                  · simp only [pathEdges, List.mem_singleton] at hR
                    subst hR; exact Or.inl (by simp [subdivDisjEdges])
                  · have hp1 : p.1 = Sum.inl a₂ := by
                      have hgl' : ((d₂ :: b₂ :: t₂).map (@Sum.inl V (Fin 4))).getLast? = some (Sum.inl a₂) := by
                        rw [List.getLast?_eq_some_getLast (by simp)]; congr 1; exact List.getLast_map (by simp)
                      rw [hgl'] at hgl; exact (Option.some.inj hgl).symm
                    have hp2 : p.2 = Sum.inr 2 := by simp at hhd; exact hhd.symm
                    have hpeq : p = (Sum.inl a₂, Sum.inr 2) := Prod.ext hp1 hp2
                    rw [hpeq]; exact Or.inl (by simp [subdivDisjEdges])
                · exact Or.inl (by simp [subdivDisjEdges])
              · rcases List.mem_map.mp hKrest with ⟨K₀, hK₀, rfl⟩
                rw [cycListEdges_map] at hp
                rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
                have hqv := cycListEdges_mem_verts hq
                have hq1 : q ≠ (a₁, d₁) := fun heq =>
                  hdisj1R a₁ ha1_mem q.1 (List.mem_flatten.mpr ⟨K₀, hK₀, hqv.1⟩) (congrArg Prod.fst heq).symm
                have hq2 : q ≠ (d₁, a₁) := fun heq =>
                  hdisj1R a₁ ha1_mem q.2 (List.mem_flatten.mpr ⟨K₀, hK₀, hqv.2⟩) (congrArg Prod.snd heq).symm
                have hq3 : q ≠ (a₂, d₂) := fun heq =>
                  hdisj2R a₂ ha2_mem q.1 (List.mem_flatten.mpr ⟨K₀, hK₀, hqv.1⟩) (congrArg Prod.fst heq).symm
                have hq4 : q ≠ (d₂, a₂) := fun heq =>
                  hdisj2R a₂ ha2_mem q.2 (List.mem_flatten.mpr ⟨K₀, hK₀, hqv.2⟩) (congrArg Prod.snd heq).symm
                have hqΓ : InEdge Γ q := hedg K₀ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hK₀)) q hq
                rcases hrest q hq1 hq2 hq3 hq4 hqΓ with hm | hr
                · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨q, hm, rfl⟩))
                · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨(q.2, q.1), hr, rfl⟩))

/-! ### The 5 finite base cycle realizations (verified by `decide`) -/

private lemma realizesCycles_4 : RealizesCycles [4] :=
  ⟨Fin 4, inferInstance, inferInstance, edgesN4, [[0, 1, 2, 3]],
    hasNonzeroInv_N4, by decide, by decide, by decide, by decide⟩

private lemma realizesCycles_5_3 : RealizesCycles [5, 3] :=
  ⟨Fin 4 ⊕ Fin 4, inferInstance, inferInstance,
    p6GadgetEdges (0 : Fin 4) 1 [(1,2),(2,3),(2,3),(3,0)],
    [[Sum.inl 0, Sum.inr 3, Sum.inl 1, Sum.inl 2, Sum.inl 3], [Sum.inr 0, Sum.inr 1, Sum.inr 2]],
    hasNonzeroInv_p6Gadget (0 : Fin 4) 1 [(1,2),(2,3),(2,3),(3,0)] hasNonzeroInv_N4,
    by decide, by decide, by decide, by decide⟩

private def edgesT2Subdiv1 : List ((Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)) :=
  subdivAdjEdges (0 : Fin 4) 1 [(0,1),(0,1),(2,3),(2,3),(2,3)]

private def edgesT2Subdiv1Rot : List ((Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)) :=
  [(Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 3)] ++
  ([(Sum.inl 0, Sum.inr 0), (Sum.inr 0, Sum.inr 1), (Sum.inr 0, Sum.inr 1),
    (Sum.inr 1, Sum.inr 2), (Sum.inr 2, Sum.inr 3), (Sum.inr 2, Sum.inr 3),
    (Sum.inr 3, Sum.inl 1), (Sum.inl 0, Sum.inl 1), (Sum.inl 0, Sum.inl 1)])

private lemma hasNonzeroInv_T2Subdiv1Rot :
    HasNonzeroInv (Fin 4 ⊕ Fin 4) 2 edgesT2Subdiv1Rot := by
  have h1 : HasNonzeroInv (Fin 4 ⊕ Fin 4) 2 edgesT2Subdiv1 :=
    hasNonzeroInv_subdivAdj (0 : Fin 4) 1 [(0,1),(0,1),(2,3),(2,3),(2,3)] hasNonzeroInv_T2T2
  have hp : edgesT2Subdiv1.Perm edgesT2Subdiv1Rot := by
    have hdef : edgesT2Subdiv1 =
        ([(Sum.inl (0 : Fin 4), Sum.inr (0 : Fin 4)), (Sum.inr 0, Sum.inr 1), (Sum.inr 0, Sum.inr 1),
          (Sum.inr 1, Sum.inr 2), (Sum.inr 2, Sum.inr 3), (Sum.inr 2, Sum.inr 3),
          (Sum.inr 3, Sum.inl 1), (Sum.inl 0, Sum.inl 1), (Sum.inl 0, Sum.inl 1)] ++
         [(Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 3)]) := rfl
    rw [hdef]
    exact List.perm_append_comm
  exact hasNonzeroInv_perm_edges hp h1

private lemma realizesCycles_6_6 : RealizesCycles [6, 6] := by
  let rest : List ((Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)) :=
    [(Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 3)] ++
    [(Sum.inl 0, Sum.inr 0), (Sum.inr 0, Sum.inr 1), (Sum.inr 0, Sum.inr 1),
     (Sum.inr 1, Sum.inr 2), (Sum.inr 2, Sum.inr 3), (Sum.inr 2, Sum.inr 3),
     (Sum.inr 3, Sum.inl 1), (Sum.inl 0, Sum.inl 1), (Sum.inl 0, Sum.inl 1)]
  refine ⟨(Fin 4 ⊕ Fin 4) ⊕ Fin 4, inferInstance, inferInstance,
    subdivAdjEdges (Sum.inl 2) (Sum.inl 3) rest,
    [[Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1),
      Sum.inl (Sum.inr 2), Sum.inl (Sum.inr 3)],
     [Sum.inl (Sum.inl 3), Sum.inl (Sum.inl 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]],
    hasNonzeroInv_subdivAdj (Sum.inl 2) (Sum.inl 3) rest hasNonzeroInv_T2Subdiv1Rot,
    by decide, by decide, by decide, by decide⟩

private lemma realizesCycles_6_3_3 : RealizesCycles [6, 3, 3] := by
  let rest : List ((Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)) :=
    [(Sum.inl 2, Sum.inl 3)] ++
    [(Sum.inl 0, Sum.inr 0), (Sum.inr 0, Sum.inr 1), (Sum.inr 0, Sum.inr 1),
     (Sum.inr 1, Sum.inr 2), (Sum.inr 2, Sum.inr 3), (Sum.inr 2, Sum.inr 3),
     (Sum.inr 3, Sum.inl 1), (Sum.inl 0, Sum.inl 1), (Sum.inl 0, Sum.inl 1)]
  refine ⟨(Fin 4 ⊕ Fin 4) ⊕ Fin 4, inferInstance, inferInstance,
    p6GadgetEdges (Sum.inl 2) (Sum.inl 3) rest,
    [[Sum.inl (Sum.inl 1), Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1),
      Sum.inl (Sum.inr 2), Sum.inl (Sum.inr 3)],
     [Sum.inl (Sum.inl 2), Sum.inl (Sum.inl 3), Sum.inr 3],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2]],
    hasNonzeroInv_p6Gadget (Sum.inl 2) (Sum.inl 3) rest hasNonzeroInv_T2Subdiv1Rot,
    by decide, by decide, by decide, by decide⟩

private def edgesT2P6Rot : List ((Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)) :=
  [(Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 3)] ++
  [(Sum.inr 0, Sum.inr 1), (Sum.inr 1, Sum.inr 2), (Sum.inr 2, Sum.inr 0), (Sum.inr 0, Sum.inr 3),
   (Sum.inr 1, Sum.inl 0), (Sum.inr 2, Sum.inl 1), (Sum.inr 3, Sum.inl 0), (Sum.inl 1, Sum.inr 3),
   (Sum.inl 0, Sum.inl 1)]

private lemma hasNonzeroInv_T2P6Rot :
    HasNonzeroInv (Fin 4 ⊕ Fin 4) 2 edgesT2P6Rot := by
  have h1 : HasNonzeroInv (Fin 4 ⊕ Fin 4) 2 (p6GadgetEdges (0 : Fin 4) 1 [(0,1),(2,3),(2,3),(2,3)]) :=
    hasNonzeroInv_p6Gadget (0 : Fin 4) 1 [(0,1),(2,3),(2,3),(2,3)] hasNonzeroInv_T2T2
  have hp : (p6GadgetEdges (0 : Fin 4) 1 [(0,1),(2,3),(2,3),(2,3)]).Perm edgesT2P6Rot := by
    have hdef : p6GadgetEdges (0 : Fin 4) 1 [(0,1),(2,3),(2,3),(2,3)] =
        ([(Sum.inr (0 : Fin 4), Sum.inr (1 : Fin 4)), (Sum.inr 1, Sum.inr 2), (Sum.inr 2, Sum.inr 0),
          (Sum.inr 0, Sum.inr 3), (Sum.inr 1, Sum.inl 0), (Sum.inr 2, Sum.inl 1),
          (Sum.inr 3, Sum.inl 0), (Sum.inl 1, Sum.inr 3), (Sum.inl 0, Sum.inl 1)] ++
         [(Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inl 3)]) := rfl
    rw [hdef]
    exact List.perm_append_comm
  exact hasNonzeroInv_perm_edges hp h1

private lemma realizesCycles_3_3_3_3 : RealizesCycles [3, 3, 3, 3] := by
  let rest : List ((Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)) :=
    [(Sum.inl 2, Sum.inl 3)] ++
    [(Sum.inr 0, Sum.inr 1), (Sum.inr 1, Sum.inr 2), (Sum.inr 2, Sum.inr 0), (Sum.inr 0, Sum.inr 3),
     (Sum.inr 1, Sum.inl 0), (Sum.inr 2, Sum.inl 1), (Sum.inr 3, Sum.inl 0), (Sum.inl 1, Sum.inr 3),
     (Sum.inl 0, Sum.inl 1)]
  refine ⟨(Fin 4 ⊕ Fin 4) ⊕ Fin 4, inferInstance, inferInstance,
    p6GadgetEdges (Sum.inl 2) (Sum.inl 3) rest,
    [[Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 3)],
     [Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1), Sum.inl (Sum.inr 2)],
     [Sum.inl (Sum.inl 2), Sum.inl (Sum.inl 3), Sum.inr 3],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2]],
    hasNonzeroInv_p6Gadget (Sum.inl 2) (Sum.inl 3) rest hasNonzeroInv_T2P6Rot,
    by decide, by decide, by decide, by decide⟩

private lemma realizesCycles_6_5_5 : RealizesCycles [6, 5, 5] := by
  have h1 : RealizesCycles [3, 3, 6] :=
    realizesCycles_perm (by decide : ([6, 3, 3] : List ℕ).Perm [3, 3, 6]) realizesCycles_6_3_3
  have h2 : RealizesCycles [5, 5, 6] := realizesCycles_subdivDisj (by omega) (by omega) h1
  exact realizesCycles_perm (by decide : ([5, 5, 6] : List ℕ).Perm [6, 5, 5]) h2

private lemma realizesCycles_5_5_3_3 : RealizesCycles [5, 5, 3, 3] :=
  realizesCycles_subdivDisj (by omega) (by omega) realizesCycles_3_3_3_3

private lemma realizesCycles_5_5_5_5 : RealizesCycles [5, 5, 5, 5] := by
  have h1 : RealizesCycles [3, 3, 5, 5] :=
    realizesCycles_perm (by decide : ([5, 5, 3, 3] : List ℕ).Perm [3, 3, 5, 5]) realizesCycles_5_5_3_3
  exact realizesCycles_subdivDisj (by omega) (by omega) h1

private lemma realizesCycles_add4_2 {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (ka kb : ℕ)
    (h : RealizesCycles [a, b]) : RealizesCycles [a + 4 * ka, b + 4 * kb] := by
  have h1 := realizesCycles_add4k ha ka h
  have h2 := realizesCycles_perm (List.Perm.swap _ _ []) h1
  have h3 := realizesCycles_add4k hb kb h2
  exact realizesCycles_perm (List.Perm.swap _ _ []) h3

private lemma realizesCycles_add4_3 {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (ka kb kc : ℕ) (h : RealizesCycles [a, b, c]) :
    RealizesCycles [a + 4 * ka, b + 4 * kb, c + 4 * kc] := by
  have h1 := realizesCycles_add4k ha ka h
  have h2 := realizesCycles_perm (List.Perm.swap _ _ _) h1
  have h3 := realizesCycles_add4k hb kb h2
  have h4 := realizesCycles_perm (List.Perm.swap _ _ _) h3
  have h5 : ([a + 4 * ka, b + 4 * kb, c]).Perm [c, a + 4 * ka, b + 4 * kb] :=
    (List.Perm.swap _ _ _).cons _ |>.trans (List.Perm.swap _ _ _)
  have h6 := realizesCycles_add4k hc kc (realizesCycles_perm h5 h4)
  have h7 : ([c + 4 * kc, a + 4 * ka, b + 4 * kb]).Perm [a + 4 * ka, b + 4 * kb, c + 4 * kc] :=
    (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  exact realizesCycles_perm h7 h6

private lemma realizesCycles_add4_4 {a b c d : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d) (ka kb kc kd : ℕ)
    (h : RealizesCycles [a, b, c, d]) :
    RealizesCycles [a + 4 * ka, b + 4 * kb, c + 4 * kc, d + 4 * kd] := by
  have h1 := realizesCycles_add4k ha ka h
  have h2 := realizesCycles_add4k hb kb (realizesCycles_perm (List.Perm.swap _ _ _) h1)
  have h3 := realizesCycles_perm (List.Perm.swap _ _ _) h2
  have p3 : ([a + 4 * ka, b + 4 * kb, c, d]).Perm [c, a + 4 * ka, b + 4 * kb, d] :=
    ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
  have h4 := realizesCycles_add4k hc kc (realizesCycles_perm p3 h3)
  have p3' : ([c + 4 * kc, a + 4 * ka, b + 4 * kb, d]).Perm [a + 4 * ka, b + 4 * kb, c + 4 * kc, d] :=
    (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  have h5 := realizesCycles_perm p3' h4
  have p4 : ([a + 4 * ka, b + 4 * kb, c + 4 * kc, d]).Perm [d, a + 4 * ka, b + 4 * kb, c + 4 * kc] :=
    (((List.Perm.swap _ _ _).cons _).cons _).trans (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _))
  have h6 := realizesCycles_add4k hd kd (realizesCycles_perm p4 h5)
  have p4' : ([d + 4 * kd, a + 4 * ka, b + 4 * kb, c + 4 * kc]).Perm
      [a + 4 * ka, b + 4 * kb, c + 4 * kc, d + 4 * kd] :=
    (List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).trans (((List.Perm.swap _ _ _).cons _).cons _))
  exact realizesCycles_perm p4' h6

private inductive HalfSpec where
  | e2 (q : ℕ) : HalfSpec
  | o33 (p q : ℕ) : HalfSpec
  | o11 (p q : ℕ) : HalfSpec

private def HalfSpec.lens : HalfSpec → List ℕ
  | .e2 q => [6 + 4 * q]
  | .o33 p q => [3 + 4 * p, 3 + 4 * q]
  | .o11 p q => [5 + 4 * p, 5 + 4 * q]

private lemma HalfSpec.sum_mod4 (h : HalfSpec) : h.lens.sum % 4 = 2 := by
  cases h <;> simp [HalfSpec.lens] <;> omega

private lemma realizesCycles_twoHalves (h₁ h₂ : HalfSpec) :
    RealizesCycles (h₁.lens ++ h₂.lens) := by
  cases h₁ with
  | e2 q1 =>
    cases h₂ with
    | e2 q2 =>
      simpa [HalfSpec.lens] using realizesCycles_add4_2 (by omega) (by omega) q1 q2 realizesCycles_6_6
    | o33 p2 q2 =>
      simpa [HalfSpec.lens] using realizesCycles_add4_3 (by omega) (by omega) (by omega) q1 p2 q2 realizesCycles_6_3_3
    | o11 p2 q2 =>
      simpa [HalfSpec.lens] using realizesCycles_add4_3 (by omega) (by omega) (by omega) q1 p2 q2 realizesCycles_6_5_5
  | o33 p1 q1 =>
    cases h₂ with
    | e2 q2 =>
      have h := realizesCycles_add4_3 (by omega) (by omega) (by omega) q2 p1 q1 realizesCycles_6_3_3
      exact realizesCycles_perm (by
        have : ([6 + 4 * q2, 3 + 4 * p1, 3 + 4 * q1]).Perm [3 + 4 * p1, 3 + 4 * q1, 6 + 4 * q2] :=
          (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
        simpa [HalfSpec.lens] using this) h
    | o33 p2 q2 =>
      simpa [HalfSpec.lens] using realizesCycles_add4_4 (by omega) (by omega) (by omega) (by omega) p1 q1 p2 q2 realizesCycles_3_3_3_3
    | o11 p2 q2 =>
      have h := realizesCycles_add4_4 (by omega) (by omega) (by omega) (by omega) p2 q2 p1 q1 realizesCycles_5_5_3_3
      exact realizesCycles_perm (by
        simpa [HalfSpec.lens] using (List.perm_append_comm (l₁ := [5 + 4 * p2, 5 + 4 * q2]) (l₂ := [3 + 4 * p1, 3 + 4 * q1]))) h
  | o11 p1 q1 =>
    cases h₂ with
    | e2 q2 =>
      have h := realizesCycles_add4_3 (by omega) (by omega) (by omega) q2 p1 q1 realizesCycles_6_5_5
      exact realizesCycles_perm (by
        have : ([6 + 4 * q2, 5 + 4 * p1, 5 + 4 * q1]).Perm [5 + 4 * p1, 5 + 4 * q1, 6 + 4 * q2] :=
          (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
        simpa [HalfSpec.lens] using this) h
    | o33 p2 q2 =>
      simpa [HalfSpec.lens] using realizesCycles_add4_4 (by omega) (by omega) (by omega) (by omega) p1 q1 p2 q2 realizesCycles_5_5_3_3
    | o11 p2 q2 =>
      simpa [HalfSpec.lens] using realizesCycles_add4_4 (by omega) (by omega) (by omega) (by omega) p1 q1 p2 q2 realizesCycles_5_5_5_5

private lemma realizesCycles_halves (hs : List HalfSpec) (heven : Even hs.length) :
    RealizesCycles (hs.map HalfSpec.lens).flatten := by
  match hs with
  | [] => exact realizesCycles_empty
  | [h1] => simp at heven
  | h1 :: h2 :: rest =>
    have hev' : Even rest.length := by
      rcases heven with ⟨k, hk⟩
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    have ih := realizesCycles_halves rest hev'
    have h4a : 4 ∣ (h1.lens ++ h2.lens).sum := by
      rw [List.sum_append]
      have s1 := h1.sum_mod4; have s2 := h2.sum_mod4; omega
    have h4b : 4 ∣ (rest.map HalfSpec.lens).flatten.sum := by
      have hsum_mod : ∀ (L : List HalfSpec), (L.map HalfSpec.lens).flatten.sum % 4 = (2 * L.length) % 4 := by
        intro L
        induction L with
        | nil => simp
        | cons x r ihr =>
          simp only [List.map_cons, List.flatten_cons, List.sum_append, List.length_cons]
          have hx := x.sum_mod4; omega
      rw [Nat.dvd_iff_mod_eq_zero, hsum_mod]
      rcases hev' with ⟨k, hk⟩; omega
    simpa [List.append_assoc] using realizesCycles_append h4a h4b (realizesCycles_twoHalves h1 h2) ih

private lemma pair_mod1_specs : ∀ (L : List ℕ), Even L.length → (∀ n ∈ L, 3 ≤ n ∧ n % 4 = 1) →
    ∃ hs : List HalfSpec, (hs.map HalfSpec.lens).flatten = L
  | [], _, _ => ⟨[], rfl⟩
  | [_], hev, _ => by simp at hev
  | x :: y :: r, hev, hxy => by
    rcases hxy x (by simp) with ⟨hx3, hx1⟩
    rcases hxy y (by simp) with ⟨hy3, hy1⟩
    have hev' : Even r.length := by rcases hev with ⟨k, hk⟩; simp at hk; exact ⟨k - 1, by omega⟩
    rcases pair_mod1_specs r hev' (fun n hn => hxy n (by simp [hn])) with ⟨hs, hhs⟩
    refine ⟨HalfSpec.o11 ((x - 5) / 4) ((y - 5) / 4) :: hs, ?_⟩
    simp only [List.map_cons, List.flatten_cons, HalfSpec.lens, List.cons_append,
      List.nil_append, hhs]
    exact congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)

private lemma pair_mod3_specs : ∀ (L : List ℕ), Even L.length → (∀ n ∈ L, 3 ≤ n ∧ n % 4 = 3) →
    ∃ hs : List HalfSpec, (hs.map HalfSpec.lens).flatten = L
  | [], _, _ => ⟨[], rfl⟩
  | [_], hev, _ => by simp at hev
  | x :: y :: r, hev, hxy => by
    rcases hxy x (by simp) with ⟨hx3, hx3'⟩
    rcases hxy y (by simp) with ⟨hy3, hy3'⟩
    have hev' : Even r.length := by rcases hev with ⟨k, hk⟩; simp at hk; exact ⟨k - 1, by omega⟩
    rcases pair_mod3_specs r hev' (fun n hn => hxy n (by simp [hn])) with ⟨hs, hhs⟩
    refine ⟨HalfSpec.o33 ((x - 3) / 4) ((y - 3) / 4) :: hs, ?_⟩
    simp only [List.map_cons, List.flatten_cons, HalfSpec.lens, List.cons_append,
      List.nil_append, hhs]
    exact congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)

/-- Main cycle-union realization theorem: EVERY multiset of cycle lengths `≥ 3` summing to a
    multiple of 4 is realized by a multigraph of max degree `≤ 3` with nonzero mod-5 invariant. -/
private theorem cycleUnion_hasNonzeroInv (ns : List ℕ)
    (hge3 : ∀ n ∈ ns, 3 ≤ n) (hdvd : 4 ∣ ns.sum) : RealizesCycles ns := by
  let l0 := ns.filter (fun n => n % 4 == 0)
  let l1 := ns.filter (fun n => n % 4 == 1)
  let l2 := ns.filter (fun n => n % 4 == 2)
  let l3 := ns.filter (fun n => n % 4 == 3)
  have hperm_split : ns.Perm (l0 ++ l1 ++ l2 ++ l3) := by
    have hsplit : ∀ (L : List ℕ), L.Perm
        (L.filter (fun n => n % 4 == 0) ++ L.filter (fun n => n % 4 == 1) ++
         L.filter (fun n => n % 4 == 2) ++ L.filter (fun n => n % 4 == 3)) := by
      intro L
      induction L with
      | nil => simp
      | cons x r ih =>
        have hm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases hm with h0 | h1 | h2 | h3
        · simp only [List.filter_cons, h0, beq_self_eq_true, ↓reduceIte,
            show (0 == 1) = false from rfl, show (0 == 2) = false from rfl,
            show (0 == 3) = false from rfl, List.cons_append]
          exact ih.cons x
        · simp only [List.filter_cons, h1, beq_self_eq_true, ↓reduceIte,
            show (1 == 0) = false from rfl, show (1 == 2) = false from rfl,
            show (1 == 3) = false from rfl]
          refine (ih.cons x).trans ?_
          simp only [List.append_assoc]
          exact List.perm_middle.symm
        · simp only [List.filter_cons, h2, beq_self_eq_true, ↓reduceIte,
            show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
            show (2 == 3) = false from rfl, Bool.false_eq_true]
          refine (ih.cons x).trans ?_
          rw [List.append_assoc (r.filter (fun n => n % 4 == 0) ++ r.filter (fun n => n % 4 == 1)),
            List.append_assoc (r.filter (fun n => n % 4 == 0) ++ r.filter (fun n => n % 4 == 1)),
            List.cons_append]
          exact List.perm_middle.symm
        · simp only [List.filter_cons, h3, beq_self_eq_true, ↓reduceIte,
            show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
            show (3 == 2) = false from rfl]
          refine (ih.cons x).trans ?_
          exact List.perm_middle.symm
    exact hsplit ns
  -- Realize l0 (all ≡ 0 mod 4, ≥ 3 ⇒ ≥ 4)
  have hreal0 : ∀ L : List ℕ, (∀ n ∈ L, 3 ≤ n ∧ n % 4 = 0) → RealizesCycles L ∧ 4 ∣ L.sum := by
    intro L hL
    induction L with
    | nil => exact ⟨realizesCycles_empty, by simp⟩
    | cons x r ih =>
      rcases hL x (by simp) with ⟨hx3, hx0⟩
      rcases ih (fun n hn => hL n (List.mem_cons_of_mem x hn)) with ⟨hr, hr4⟩
      have hx : x = 4 + 4 * ((x - 4) / 4) := by omega
      have h1 : RealizesCycles [x] := hx ▸ realizesCycles_add4k (by omega) ((x - 4) / 4) realizesCycles_4
      exact ⟨by simpa using realizesCycles_append (by simp; omega) hr4 h1 hr, by simp; omega⟩
  -- Pair l1 and l3 into [4p+5, 4q+3] pairs plus a leftover of either l1 or l3
  have hpair13 : ∀ (A B : List ℕ),
      (∀ n ∈ A, 3 ≤ n ∧ n % 4 = 1) → (∀ n ∈ B, 3 ≤ n ∧ n % 4 = 3) →
      ∃ (P : List ℕ) (rem : List ℕ),
        (A ++ B).Perm (P ++ rem) ∧ RealizesCycles P ∧ 4 ∣ P.sum ∧
        ((∀ n ∈ rem, 3 ≤ n ∧ n % 4 = 1) ∨ (∀ n ∈ rem, 3 ≤ n ∧ n % 4 = 3)) := by
    intro A
    induction A with
    | nil =>
      intro B _ hB
      exact ⟨[], B, by simp, realizesCycles_empty, by simp, Or.inr hB⟩
    | cons a ra ih =>
      intro B hA hB
      cases B with
      | nil =>
        exact ⟨[], a :: ra, by simp, realizesCycles_empty, by simp, Or.inl hA⟩
      | cons b rb =>
        rcases hA a (by simp) with ⟨ha3, ha1⟩
        rcases hB b (by simp) with ⟨hb3, hb3'⟩
        rcases ih rb (fun n hn => hA n (List.mem_cons_of_mem a hn))
            (fun n hn => hB n (List.mem_cons_of_mem b hn)) with ⟨P, rem, hperm, hrealP, hP4, hrem⟩
        have ha : a = 5 + 4 * ((a - 5) / 4) := by omega
        have hb : b = 3 + 4 * ((b - 3) / 4) := by omega
        have hab : RealizesCycles [a, b] :=
          ha ▸ hb ▸ realizesCycles_add4_2 (by omega) (by omega) ((a - 5) / 4) ((b - 3) / 4) realizesCycles_5_3
        refine ⟨a :: b :: P, rem, ?_, ?_, by simp; omega, hrem⟩
        · have hp1 : (a :: ra ++ b :: rb).Perm (a :: b :: (ra ++ rb)) :=
            (List.perm_middle).cons a
          exact hp1.trans ((hperm.cons b).cons a)
        · simpa using realizesCycles_append (by simp; omega) hP4 hab hrealP
  rcases hreal0 l0 (fun n hn => by
    have := List.mem_filter.mp hn
    exact ⟨hge3 n this.1, beq_iff_eq.mp this.2⟩) with ⟨hr0, hd0⟩
  rcases hpair13 l1 l3
    (fun n hn => by have := List.mem_filter.mp hn; exact ⟨hge3 n this.1, beq_iff_eq.mp this.2⟩)
    (fun n hn => by have := List.mem_filter.mp hn; exact ⟨hge3 n this.1, beq_iff_eq.mp this.2⟩)
    with ⟨P, rem, hperm13, hrP, hdP, hrem_case⟩
  -- Note (l2 ++ rem).sum is divisible by 4!
  have hperm_all : ns.Perm (l0 ++ P ++ (l2 ++ rem)) := by
    have h1 : (l0 ++ l1 ++ l2 ++ l3).Perm (l0 ++ l2 ++ (l1 ++ l3)) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left l0 ?_
      have := List.perm_append_comm (l₁ := l1) (l₂ := l2)
      have h2 := List.Perm.append_right l3 this
      simpa only [List.append_assoc] using h2
    have h2 : (l0 ++ l2 ++ (l1 ++ l3)).Perm (l0 ++ l2 ++ (P ++ rem)) :=
      List.Perm.append_left _ hperm13
    have h3 : (l0 ++ l2 ++ (P ++ rem)).Perm (l0 ++ P ++ (l2 ++ rem)) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left l0 ?_
      have := List.perm_append_comm (l₁ := l2) (l₂ := P)
      have h4 := List.Perm.append_right rem this
      simpa only [List.append_assoc] using h4
    exact hperm_split.trans (h1.trans (h2.trans h3))
  have hd_l2rem : 4 ∣ (l2 ++ rem).sum := by
    have hsum := hperm_all.sum_eq
    rw [List.sum_append, List.sum_append] at hsum
    omega
  -- Convert l2 into e2 HalfSpecs and rem into o11 or o33 HalfSpecs
  have hl2_specs : ∃ hs2 : List HalfSpec, (hs2.map HalfSpec.lens).flatten = l2 := by
    have haux : ∀ L : List ℕ, (∀ n ∈ L, 3 ≤ n ∧ n % 4 = 2) →
        ∃ hs : List HalfSpec, (hs.map HalfSpec.lens).flatten = L := by
      intro L hL
      induction L with
      | nil => exact ⟨[], rfl⟩
      | cons x r ih =>
        rcases hL x (by simp) with ⟨hx3, hx2⟩
        rcases ih (fun n hn => hL n (List.mem_cons_of_mem x hn)) with ⟨hs, hhs⟩
        refine ⟨HalfSpec.e2 ((x - 6) / 4) :: hs, ?_⟩
        simp only [List.map_cons, List.flatten_cons, HalfSpec.lens, List.singleton_append, hhs]
        congr 1; omega
    exact haux l2 (fun n hn => by have := List.mem_filter.mp hn; exact ⟨hge3 n this.1, beq_iff_eq.mp this.2⟩)
  have hrem_even : Even rem.length := by
    have hsum_l2_even : Even l2.sum := by
      have haux : ∀ L : List ℕ, (∀ n ∈ L, n % 4 = 2) → Even L.sum := by
        intro L hL; induction L with
        | nil => exact ⟨0, rfl⟩
        | cons x r ih =>
          have hx := hL x (by simp)
          rcases ih (fun n hn => hL n (List.mem_cons_of_mem x hn)) with ⟨k, hk⟩
          exact ⟨x / 2 + k, by simp; omega⟩
      exact haux l2 (fun n hn => beq_iff_eq.mp (List.mem_filter.mp hn).2)
    have hsum_rem_mod2 : rem.sum % 2 = rem.length % 2 := by
      have hodd : ∀ n ∈ rem, n % 2 = 1 := by
        intro n hn; rcases hrem_case with h1 | h3
        · have := (h1 n hn).2; omega
        · have := (h3 n hn).2; omega
      clear * - hodd
      induction rem with
      | nil => simp
      | cons x r ih =>
        have hx := hodd x (by simp)
        have hr := ih (fun n hn => hodd n (List.mem_cons_of_mem x hn))
        simp; omega
    rw [List.sum_append] at hd_l2rem
    rcases hsum_l2_even with ⟨k, hk⟩
    have : rem.length % 2 = 0 := by omega
    exact ⟨rem.length / 2, by omega⟩
  have hrem_specs : ∃ hsR : List HalfSpec, (hsR.map HalfSpec.lens).flatten = rem := by
    rcases hrem_case with hrem1 | hrem3
    · exact pair_mod1_specs rem hrem_even hrem1
    · exact pair_mod3_specs rem hrem_even hrem3
  rcases hl2_specs with ⟨hs2, hhs2⟩
  rcases hrem_specs with ⟨hsR, hhsR⟩
  let hsAll := hs2 ++ hsR
  have hflatAll : (hsAll.map HalfSpec.lens).flatten = l2 ++ rem := by
    simp [hsAll, List.map_append, List.flatten_append, hhs2, hhsR]
  have hhsAll_even : Even hsAll.length := by
    have hsum_mod : ∀ (L : List HalfSpec), (L.map HalfSpec.lens).flatten.sum % 4 = (2 * L.length) % 4 := by
      intro L
      induction L with
      | nil => simp
      | cons x r ihr =>
        simp only [List.map_cons, List.flatten_cons, List.sum_append, List.length_cons]
        have hx := x.sum_mod4; omega
    have hm := hsum_mod hsAll
    rw [hflatAll] at hm
    have h0 : (l2 ++ rem).sum % 4 = 0 := Nat.mod_eq_zero_of_dvd hd_l2rem
    exact ⟨hsAll.length / 2, by omega⟩
  have hr_l2rem : RealizesCycles (l2 ++ rem) :=
    hflatAll ▸ realizesCycles_halves hsAll hhsAll_even
  have hr_all : RealizesCycles (l0 ++ P ++ (l2 ++ rem)) :=
    realizesCycles_append (by rw [List.sum_append]; omega) hd_l2rem
      (realizesCycles_append hd0 hdP hr0 hrP) hr_l2rem
  exact realizesCycles_perm hperm_all.symm hr_all

/-! ### Section 4B: Path-and-cycle decomposition for graphs of max degree `≤ 2` -/

private lemma card_filter_le_two_of_two_mem {W : Type*} [DecidableEq W]
    {A : Finset W} {P : W → Prop} [DecidablePred P]
    (hcard : (A.filter P).card ≤ 2) {x y z : W}
    (hx : x ∈ A) (hPx : P x) (hy : y ∈ A) (hPy : P y) (hxy : x ≠ y)
    (hz : z ∈ A) (hPz : P z) : z = x ∨ z = y := by
  by_contra h
  push Not at h
  have hsub : ({x, y, z} : Finset W) ⊆ A.filter P := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hx, hPx⟩
    · exact Finset.mem_filter.mpr ⟨hy, hPy⟩
    · exact Finset.mem_filter.mpr ⟨hz, hPz⟩
  have h3 : ({x, y, z} : Finset W).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm h.2]
    · simp [hxy, Ne.symm h.1]
  have := Finset.card_le_card hsub
  omega

private lemma head?_reverse_eq_getLast? {W : Type*} (L : List W) :
    L.reverse.head? = L.getLast? := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b t =>
      rw [List.reverse_cons]
      cases hrev : (b :: t).reverse with
      | nil => simp at hrev
      | cons c s =>
        rw [List.cons_append, List.head?_cons]
        have : (c :: s).head? = some c := rfl
        rw [← this, ← hrev, ih]
        rfl

/-- Greedily extend a nodup walk `[..., cur]` inside `A` until `cur` has no unvisited neighbor in `A`. -/
private lemma greedy_walk {W : Type*} [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A : Finset W) :
    ∀ (k : ℕ) (revWalk : List W) (cur : W),
      revWalk.Nodup →
      (∀ w ∈ cur :: revWalk, w ∈ A) →
      cur ∉ revWalk →
      (∀ p ∈ pathEdges (cur :: revWalk), G.Adj p.1 p.2) →
      A.card - (cur :: revWalk).length ≤ k →
      ∃ (L : List W) (hLne : L ≠ []),
        L.Nodup ∧ (∀ w ∈ L, w ∈ A) ∧
        L.head? = (cur :: revWalk).getLast? ∧
        (∀ p ∈ pathEdges L, G.Adj p.1 p.2) ∧
        (∀ y ∈ A, G.Adj (L.getLast hLne) y → y ∈ L) := by
  intro k
  induction k with
  | zero =>
    intro revWalk cur hnd hsub hcur hadj hk
    refine ⟨(cur :: revWalk).reverse, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨hcur, hnd⟩)
    · intro w hw; exact hsub w (List.mem_reverse.mp hw)
    · exact head?_reverse_eq_getLast? (cur :: revWalk)
    · intro p hp
      have hrev_pe : ∀ (M : List W) (q : W × W), q ∈ pathEdges M.reverse → (q.2, q.1) ∈ pathEdges M := by
        intro M
        induction M with
        | nil => intro q hq; simp [pathEdges] at hq
        | cons a r ihr =>
          intro q hq
          simp only [List.reverse_cons] at hq
          rw [mem_pathEdges_append_iff] at hq
          rcases hq with hL | hR | ⟨hgl, hhd⟩
          · cases r with
            | nil => simp [pathEdges] at hL
            | cons b t => exact List.mem_cons_of_mem _ (ihr q hL)
          · simp [pathEdges] at hR
          · cases r with
            | nil => simp at hgl
            | cons b t =>
              simp only [List.reverse_cons, List.getLast?_append_of_ne_nil _ (by simp : [b] ≠ []),
                List.getLast?_singleton, Option.some.injEq, List.head?_singleton] at hgl hhd
              rw [← hgl, ← hhd]; simp [pathEdges]
      exact (hadj (p.2, p.1) (hrev_pe (cur :: revWalk) p hp)).symm
    · intro y hy _
      have hnd' : (cur :: revWalk).Nodup := List.nodup_cons.mpr ⟨hcur, hnd⟩
      have hcard : (cur :: revWalk).toFinset.card = (cur :: revWalk).length :=
        List.toFinset_card_of_nodup hnd'
      have hss : (cur :: revWalk).toFinset ⊆ A := fun w hw => hsub w (List.mem_toFinset.mp hw)
      have heq : (cur :: revWalk).toFinset = A :=
        Finset.eq_of_subset_of_card_le hss (by omega)
      have : y ∈ (cur :: revWalk).toFinset := heq ▸ hy
      exact List.mem_reverse.mpr (List.mem_toFinset.mp this)
  | succ k ih =>
    intro revWalk cur hnd hsub hcur hadj hk
    by_cases hex : ∃ y ∈ A, G.Adj cur y ∧ y ∉ cur :: revWalk
    · rcases hex with ⟨y, hyA, hyAdj, hyNot⟩
      have hnd' : (cur :: revWalk).Nodup := List.nodup_cons.mpr ⟨hcur, hnd⟩
      have hsub' : ∀ w ∈ y :: cur :: revWalk, w ∈ A := by
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · exact hyA
        · exact hsub w hw'
      have hadj' : ∀ p ∈ pathEdges (y :: cur :: revWalk), G.Adj p.1 p.2 := by
        intro p hp
        simp only [pathEdges, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hyAdj.symm
        · exact hadj p hp'
      have hk' : A.card - (y :: cur :: revWalk).length ≤ k := by simp at hk ⊢; omega
      rcases ih (cur :: revWalk) y hnd' hsub' hyNot hadj' hk' with ⟨L, hLne, hLnd, hLsub, hLhd, hLadj, hLend⟩
      refine ⟨L, hLne, hLnd, hLsub, ?_, hLadj, hLend⟩
      simpa [List.getLast?_cons_cons] using hLhd
    · push Not at hex
      refine ⟨(cur :: revWalk).reverse, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · exact List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨hcur, hnd⟩)
      · intro w hw; exact hsub w (List.mem_reverse.mp hw)
      · exact head?_reverse_eq_getLast? (cur :: revWalk)
      · intro p hp
        have hrev_pe : ∀ (M : List W) (q : W × W), q ∈ pathEdges M.reverse → (q.2, q.1) ∈ pathEdges M := by
          intro M
          induction M with
          | nil => intro q hq; simp [pathEdges] at hq
          | cons a r ihr =>
            intro q hq
            simp only [List.reverse_cons] at hq
            rw [mem_pathEdges_append_iff] at hq
            rcases hq with hL | hR | ⟨hgl, hhd⟩
            · cases r with
              | nil => simp [pathEdges] at hL
              | cons b t => exact List.mem_cons_of_mem _ (ihr q hL)
            · simp [pathEdges] at hR
            · cases r with
              | nil => simp at hgl
              | cons b t =>
                simp only [List.reverse_cons, List.getLast?_append_of_ne_nil _ (by simp : [b] ≠ []),
                  List.getLast?_singleton, Option.some.injEq, List.head?_singleton] at hgl hhd
                rw [← hgl, ← hhd]; simp [pathEdges]
        exact (hadj (p.2, p.1) (hrev_pe (cur :: revWalk) p hp)).symm
      · intro y hy hadjy
        have hlast : (cur :: revWalk).reverse.getLast (by simp) = cur := by simp
        rw [hlast] at hadjy
        exact List.mem_reverse.mpr (hex y hy hadjy)

private lemma internal_has_two_neighbors_in_walk {W : Type*} [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {L : List W}
    (hnd : L.Nodup) (hadj : ∀ p ∈ pathEdges L, G.Adj p.1 p.2)
    {v : W} (hv : v ∈ L) (hnotHead : L.head? ≠ some v) (hnotLast : L.getLast? ≠ some v) :
    ∃ x y : W, x ∈ L ∧ y ∈ L ∧ x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧
      (x, v) ∈ pathEdges L ∧ (v, y) ∈ pathEdges L := by
  induction L with
  | nil => simp at hv
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hv
      subst hv; simp at hnotHead
    | cons b tail =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp at hnotHead
      · rcases List.mem_cons.mp hv' with rfl | hv''
        · cases tail with
          | nil => simp at hnotLast
          | cons c s =>
            refine ⟨a, c, by simp, by simp, ?_, ?_, ?_, by simp [pathEdges], by simp [pathEdges]⟩
            · intro hac; subst hac; simp at hnd
            · exact (hadj (a, v) (by simp [pathEdges])).symm
            · exact hadj (v, c) (by simp [pathEdges])
        · have hnotHead' : (b :: tail).head? ≠ some v := by
            intro h; simp at h; subst h
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hv''
          have hnotLast' : (b :: tail).getLast? ≠ some v := by
            simpa [List.getLast?_cons_cons] using hnotLast
          rcases ih (List.nodup_cons.mp hnd).2 (fun p hp => hadj p (List.mem_cons_of_mem _ hp))
              hv' hnotHead' hnotLast' with ⟨x, y, hx, hy, hxy, hax, hay, hpx, hpy⟩
          exact ⟨x, y, List.mem_cons_of_mem a hx, List.mem_cons_of_mem a hy, hxy, hax, hay,
            List.mem_cons_of_mem _ hpx, List.mem_cons_of_mem _ hpy⟩

private lemma decompose_maxDegree_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hdeg : ∀ v : W, (Finset.univ.filter (G.Adj v)).card ≤ 2) :
    ∃ (Ps Cs : List (List W)),
      (Ps ++ Cs).flatten.Nodup ∧
      (∀ w : W, w ∈ (Ps ++ Cs).flatten) ∧
      (∀ C ∈ Cs, 3 ≤ C.length) ∧
      (∀ u v : W, G.Adj u v →
        (∃ P ∈ Ps, InEdge (pathEdges P) (u, v)) ∨
        (∃ C ∈ Cs, InEdge (cycListEdges C) (u, v))) := by
  suffices hgen : ∀ (n : ℕ) (A : Finset W), A.card = n →
      ∃ (Ps Cs : List (List W)),
        (Ps ++ Cs).flatten.Nodup ∧
        (∀ w : W, w ∈ (Ps ++ Cs).flatten ↔ w ∈ A) ∧
        (∀ C ∈ Cs, 3 ≤ C.length) ∧
        (∀ u ∈ A, ∀ v ∈ A, G.Adj u v →
          (∃ P ∈ Ps, InEdge (pathEdges P) (u, v)) ∨
          (∃ C ∈ Cs, InEdge (cycListEdges C) (u, v))) by
    rcases hgen (Fintype.card W) Finset.univ rfl with ⟨Ps, Cs, hnd, hmem, h3, hedg⟩
    exact ⟨Ps, Cs, hnd, fun w => (hmem w).mpr (Finset.mem_univ w), h3,
      fun u v huv => hedg u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hAcard
    have hdegA : ∀ v : W, (A.filter (G.Adj v)).card ≤ 2 := fun v =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))).trans (hdeg v)
    by_cases hAemp : A = ∅
    · subst hAemp
      exact ⟨[], [], List.nodup_nil, fun _ => by simp, fun _ h => by simp at h, fun _ h => by simp at h⟩
    · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
      -- Either some u ∈ A has deg_A(u) ≤ 1 (path component), or all u ∈ A have deg_A(u) = 2 (cycle component)
      by_cases hlow : ∃ u ∈ A, (A.filter (G.Adj u)).card ≤ 1
      · rcases hlow with ⟨u, huA, hudeg⟩
        rcases greedy_walk G A A.card [] u List.nodup_nil (fun w hw => by simp at hw; subst hw; exact huA)
            (by simp) (by simp [pathEdges]) (by omega) with ⟨P, hPne, hPnd, hPsub, hPhd, hPadj, hPend⟩
        have huP : u ∈ P := by
          cases P with
          | nil => exact (hPne rfl).elim
          | cons a r => simp at hPhd; subst hPhd; simp
        -- Every edge incident to P inside A lies in pathEdges P!
        have hPclosed : ∀ x ∈ P, ∀ y ∈ A, G.Adj x y → InEdge (pathEdges P) (x, y) := by
          intro x hxP y hyA hxy
          by_cases hxhd : P.head? = some x
          · have hxu : x = u := by rw [hPhd] at hxhd; exact (Option.some.inj hxhd).symm
            subst hxu
            rcases P with _ | ⟨a, r⟩
            · exact (hPne rfl).elim
            · have hax : a = x := Option.some.inj (by simpa using hPhd)
              subst hax
              cases r with
              | nil =>
                have := hPend y hyA (by simpa using hxy)
                simp at this; subst this; exact (G.loopless.irrefl _ hxy).elim
              | cons b t =>
                have hab : G.Adj a b := hPadj (a, b) (by simp [pathEdges])
                have hbA : b ∈ A := hPsub b (by simp)
                have hyeqb : y = b := by
                  have hsub2 : ({b, y} : Finset W) ⊆ A.filter (G.Adj a) := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨hbA, hab⟩
                    · exact Finset.mem_filter.mpr ⟨hyA, hxy⟩
                  by_contra hne
                  have := Finset.card_le_card hsub2
                  rw [Finset.card_pair (Ne.symm hne)] at this; omega
                subst hyeqb
                exact Or.inl (by simp [pathEdges])
          · by_cases hxlst : P.getLast? = some x
            · have hxe : x = P.getLast hPne := by
                rw [List.getLast?_eq_some_getLast hPne] at hxlst; exact (Option.some.inj hxlst).symm
              have hyP : y ∈ P := hPend y hyA (hxe ▸ hxy)
              by_cases hyhd : P.head? = some y
              · have hyu : y = u := by rw [hPhd] at hyhd; exact (Option.some.inj hyhd).symm
                subst hyu
                rcases P with _ | ⟨a, r⟩
                · exact (hPne rfl).elim
                · have hay : a = y := Option.some.inj (by simpa using hPhd)
                  subst hay
                  cases r with
                  | nil => simp at hxP; subst hxP; exact (G.loopless.irrefl _ hxy).elim
                  | cons b t =>
                    have hab : G.Adj a b := hPadj (a, b) (by simp [pathEdges])
                    have hbA : b ∈ A := hPsub b (by simp)
                    have hxA : x ∈ A := hPsub x hxP
                    have hxeqb : x = b := by
                      have hsub2 : ({b, x} : Finset W) ⊆ A.filter (G.Adj a) := by
                        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with rfl | rfl
                        · exact Finset.mem_filter.mpr ⟨hbA, hab⟩
                        · exact Finset.mem_filter.mpr ⟨hxA, hxy.symm⟩
                      by_contra hne
                      have := Finset.card_le_card hsub2
                      rw [Finset.card_pair (Ne.symm hne)] at this; omega
                    subst hxeqb
                    exact Or.inr (by simp [pathEdges])
              · by_cases hylst : P.getLast? = some y
                · have hye : y = P.getLast hPne := by
                    rw [List.getLast?_eq_some_getLast hPne] at hylst; exact (Option.some.inj hylst).symm
                  rw [hxe, hye] at hxy; exact (G.loopless.irrefl _ hxy).elim
                · rcases internal_has_two_neighbors_in_walk G hPnd hPadj hyP hyhd hylst
                      with ⟨w1, w2, hw1, hw2, hwne, haw1, haw2, hpw1, hpw2⟩
                  rcases card_filter_le_two_of_two_mem (hdegA y) (hPsub w1 hw1) haw1 (hPsub w2 hw2) haw2
                      hwne (hPsub x hxP) hxy.symm with rfl | rfl
                  · exact Or.inl hpw1
                  · exact Or.inr hpw2
            · rcases internal_has_two_neighbors_in_walk G hPnd hPadj hxP hxhd hxlst
                  with ⟨w1, w2, hw1, hw2, hwne, haw1, haw2, hpw1, hpw2⟩
              rcases card_filter_le_two_of_two_mem (hdegA x) (hPsub w1 hw1) haw1 (hPsub w2 hw2) haw2
                  hwne hyA hxy with rfl | rfl
              · exact Or.inr hpw1
              · exact Or.inl hpw2
        let A' := A \ P.toFinset
        have hlt : A'.card < n := by
          rw [← hAcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset (fun w hw => hPsub w (List.mem_toFinset.mp hw))
            ⟨u, List.mem_toFinset.mpr huP⟩)
        rcases ih A'.card hlt A' rfl with ⟨Ps', Cs', hnd', hmem', h3', hedg'⟩
        refine ⟨P :: Ps', Cs', ?_, ?_, h3', ?_⟩
        · simp only [List.cons_append, List.flatten_cons, List.nodup_append]
          refine ⟨hPnd, hnd', fun x hx y hy => ?_⟩
          have hyA' := (hmem' y).mp hy
          intro heq; subst heq
          exact (Finset.mem_sdiff.mp hyA').2 (List.mem_toFinset.mpr hx)
        · intro w
          simp only [List.cons_append, List.flatten_cons, List.mem_append, hmem', A',
            Finset.mem_sdiff, List.mem_toFinset]
          constructor
          · rintro (hw | ⟨hw, _⟩); exact hPsub w hw; exact hw
          · intro hw; by_cases h : w ∈ P; exact Or.inl h; exact Or.inr ⟨hw, h⟩
        · intro x hxA y hyA hxy
          by_cases hxP : x ∈ P
          · exact Or.inl ⟨P, by simp, hPclosed x hxP y hyA hxy⟩
          · by_cases hyP : y ∈ P
            · have := hPclosed y hyP x hxA hxy.symm
              exact Or.inl ⟨P, by simp, this.symm⟩
            · rcases hedg' x (Finset.mem_sdiff.mpr ⟨hxA, by simp [hxP]⟩)
                  y (Finset.mem_sdiff.mpr ⟨hyA, by simp [hyP]⟩) hxy with ⟨Q, hQ, hQpe⟩ | ⟨K, hK, hKce⟩
              · exact Or.inl ⟨Q, List.mem_cons_of_mem P hQ, hQpe⟩
              · exact Or.inr ⟨K, hK, hKce⟩
      · -- Every vertex in A has deg_A = 2!
        push Not at hlow
        have hall2 : ∀ v ∈ A, (A.filter (G.Adj v)).card = 2 := fun v hv => by
          have := hdegA v; have := hlow v hv; omega
        rcases hAne with ⟨u, huA⟩
        rcases greedy_walk G A A.card [] u List.nodup_nil (fun w hw => by simp at hw; subst hw; exact huA)
            (by simp) (by simp [pathEdges]) (by omega) with ⟨C, hCne, hCnd, hCsub, hChd, hCadj, hCend⟩
        let last := C.getLast hCne
        -- Show C.length ≥ 3 and G.Adj last u!
        have hC3_and_close : 3 ≤ C.length ∧ G.Adj last u := by
          -- last has 2 neighbors in A, both must lie in C!
          have hlastA : last ∈ A := hCsub last (List.getLast_mem hCne)
          have hcard2 : (A.filter (G.Adj last)).card = 2 := hall2 last hlastA
          rcases Finset.one_lt_card.mp (by omega : 1 < (A.filter (G.Adj last)).card) with ⟨y1, hy1, y2, hy2, hyne⟩
          have hy1A := (Finset.mem_filter.mp hy1).1; have hadj1 := (Finset.mem_filter.mp hy1).2
          have hy2A := (Finset.mem_filter.mp hy2).1; have hadj2 := (Finset.mem_filter.mp hy2).2
          have hy1C : y1 ∈ C := hCend y1 hy1A hadj1
          have hy2C : y2 ∈ C := hCend y2 hy2A hadj2
          -- Since last is distinct from y1, y2, C has length ≥ 3!
          have hne1 : y1 ≠ last := (G.ne_of_adj hadj1).symm
          have hne2 : y2 ≠ last := (G.ne_of_adj hadj2).symm
          have hlen3 : 3 ≤ C.length := by
            have hsub3 : ({last, y1, y2} : Finset W) ⊆ C.toFinset := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (by first | exact List.getLast_mem hCne | assumption)
            have h3 : ({last, y1, y2} : Finset W).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hyne]
              · simp [Ne.symm hne1, Ne.symm hne2]
            have := Finset.card_le_card hsub3
            rw [List.toFinset_card_of_nodup hCnd] at this; omega
          -- Moreover, any neighbor y ∈ C of last is either u (head) or the predecessor of last!
          have hpred_or_head : ∀ y ∈ C, G.Adj last y → y = u ∨ (y, last) ∈ pathEdges C := by
            intro y hyC hly
            by_cases hyhd : C.head? = some y
            · left; rw [hChd] at hyhd; exact (Option.some.inj hyhd).symm
            · have hylst : C.getLast? ≠ some y := by
                intro h; rw [List.getLast?_eq_some_getLast hCne] at h
                have hyeq : y = last := (Option.some.inj h).symm
                subst hyeq
                exact G.loopless.irrefl _ hly
              rcases internal_has_two_neighbors_in_walk G hCnd hCadj hyC hyhd hylst
                  with ⟨w1, w2, hw1, hw2, hwne, haw1, haw2, hpw1, hpw2⟩
              rcases card_filter_le_two_of_two_mem (hdegA y) (hCsub w1 hw1) haw1 (hCsub w2 hw2) haw2
                  hwne hlastA hly.symm with rfl | rfl
              · -- w1 = last, impossible since (last, y) ∈ pathEdges C contradicts Nodup!
                exfalso
                have hdecomp : C = C.dropLast ++ [last] := (List.dropLast_append_getLast hCne).symm
                have hno : ∀ (M : List W) (x : W), (M ++ [x]).Nodup → ∀ z, (x, z) ∉ pathEdges (M ++ [x]) := by
                  intro M x hndM z
                  induction M with
                  | nil => simp [pathEdges]
                  | cons a t ihM =>
                    cases t with
                    | nil =>
                      simp only [List.cons_append, List.nil_append, pathEdges, List.mem_singleton, Prod.mk.injEq]
                      rintro ⟨rfl, _⟩; simp at hndM
                    | cons b s =>
                      simp only [List.cons_append, pathEdges, List.mem_cons, Prod.mk.injEq]
                      rintro (⟨rfl, _⟩ | h)
                      · simp at hndM
                      · exact ihM (List.nodup_cons.mp hndM).2 h
                rw [hdecomp] at hCnd hpw1
                exact hno C.dropLast last hCnd y hpw1
              · exact Or.inr hpw2
          -- At most ONE y satisfies (y, last) ∈ pathEdges C!
          have huniq_pred : ∀ y z : W, (y, last) ∈ pathEdges C → (z, last) ∈ pathEdges C → y = z := by
            have haux : ∀ (M : List W), M.Nodup → ∀ x y z : W,
                (y, x) ∈ pathEdges M → (z, x) ∈ pathEdges M → y = z := by
              intro M hMnd x y z hy hz
              induction M with
              | nil => simp [pathEdges] at hy
              | cons a r ihM =>
                cases r with
                | nil => simp [pathEdges] at hy
                | cons b t =>
                  simp only [pathEdges, List.mem_cons, Prod.mk.injEq] at hy hz
                  rcases hy with ⟨rfl, rfl⟩ | hy'
                  · rcases hz with ⟨rfl, _⟩ | hz'
                    · rfl
                    · exfalso
                      have hno_head : ∀ (N : List W) (h0 : W), (h0 :: N).Nodup → ∀ w, (w, h0) ∉ pathEdges (h0 :: N) := by
                        intro N h0 hNnd w
                        cases N with
                        | nil => simp [pathEdges]
                        | cons c s =>
                          simp only [pathEdges, List.mem_cons, Prod.mk.injEq]
                          rintro (⟨_, rfl⟩ | h)
                          · simp at hNnd
                          · exact (List.nodup_cons.mp hNnd).1 (pathEdges_mem_left h).2
                      exact hno_head t x (List.nodup_cons.mp hMnd).2 z hz'
                  · rcases hz with ⟨rfl, rfl⟩ | hz'
                    · exfalso
                      have hno_head : ∀ (N : List W) (h0 : W), (h0 :: N).Nodup → ∀ w, (w, h0) ∉ pathEdges (h0 :: N) := by
                        intro N h0 hNnd w
                        cases N with
                        | nil => simp [pathEdges]
                        | cons c s =>
                          simp only [pathEdges, List.mem_cons, Prod.mk.injEq]
                          rintro (⟨_, rfl⟩ | h)
                          · simp at hNnd
                          · exact (List.nodup_cons.mp hNnd).1 (pathEdges_mem_left h).2
                      exact hno_head t x (List.nodup_cons.mp hMnd).2 y hy'
                    · exact ihM (List.nodup_cons.mp hMnd).2 hy' hz'
            exact haux C hCnd last
          rcases hpred_or_head y1 hy1C hadj1 with rfl | hp1
          · exact ⟨hlen3, hadj1⟩
          · rcases hpred_or_head y2 hy2C hadj2 with rfl | hp2
            · exact ⟨hlen3, hadj2⟩
            · exact (hyne (huniq_pred y1 y2 hp1 hp2)).elim
        rcases hC3_and_close with ⟨hC3, hclose⟩
        -- Now EVERY vertex x ∈ C has 2 distinct neighbors in C (from cycListEdges C)!
        have hCclosed : ∀ x ∈ C, ∀ y ∈ A, G.Adj x y → InEdge (cycListEdges C) (x, y) := by
          intro x hxC y hyA hxy
          by_cases hxhd : C.head? = some x
          · have hxu : x = u := by rw [hChd] at hxhd; exact (Option.some.inj hxhd).symm
            subst hxu
            rcases C with _ | ⟨a, _ | ⟨b, tail⟩⟩
            · exact (hCne rfl).elim
            · simp at hC3
            · have hax : a = x := Option.some.inj (by simpa using hChd)
              subst hax
              have hab : G.Adj a b := hCadj (a, b) (by simp [pathEdges])
              have hal : G.Adj a last := hclose.symm
              have hlast_mem : last ∈ a :: b :: tail := List.getLast_mem (by simp)
              have hbl : b ≠ last := by
                cases tail with
                | nil => simp at hC3
                | cons c s =>
                  have hlast_eq : last = (b :: c :: s).getLast (by simp) := rfl
                  intro heq
                  have hnd' : (b :: c :: s).Nodup := (List.nodup_cons.mp hCnd).2
                  have hmem : (b :: c :: s).getLast (by simp) ∈ c :: s := by
                    exact List.getLast_mem (by simp : c :: s ≠ [])
                  exact (List.nodup_cons.mp hnd').1 (heq ▸ hlast_eq ▸ hmem)
              rcases card_filter_le_two_of_two_mem (hdegA a) (hCsub b (by simp)) hab
                  (hCsub last hlast_mem) hal hbl hyA hxy with rfl | rfl
              · exact Or.inl (by simp [cycListEdges, pathEdges])
              · exact Or.inr (by simp [cycListEdges, last])
          · by_cases hxlst : C.getLast? = some x
            · have hxe : x = last := by
                rw [List.getLast?_eq_some_getLast hCne] at hxlst; exact (Option.some.inj hxlst).symm
              subst hxe
              have hdecomp : ∃ pre p0, C = pre ++ [p0, last] := by
                have h1 : C = C.dropLast ++ [last] := (List.dropLast_append_getLast hCne).symm
                have hdl_ne : C.dropLast ≠ [] := by
                  intro h; rw [h] at h1; simp [h1] at hC3
                refine ⟨C.dropLast.dropLast, C.dropLast.getLast hdl_ne, ?_⟩
                conv_lhs => rw [h1, ← List.dropLast_append_getLast hdl_ne]
                simp [List.append_assoc]
              rcases hdecomp with ⟨pre, p0, hCeq⟩
              have hp0_pe : (p0, last) ∈ pathEdges C := by
                rw [hCeq]
                exact mem_pathEdges_append_right pre [p0, last] (by simp [pathEdges])
              have hp0_adj : G.Adj last p0 := (hCadj (p0, last) hp0_pe).symm
              have hp0_C : p0 ∈ C := by rw [hCeq]; simp
              have hu_C : u ∈ C := by
                cases C with
                | nil => exact (hCne rfl).elim
                | cons a r => simp at hChd; subst hChd; simp
              have hp0_ne_u : p0 ≠ u := by
                intro heq; subst heq
                cases pre with
                | nil => simp [hCeq] at hC3
                | cons a r =>
                  have ha : a = p0 := by
                    have := hChd; rw [hCeq] at this; exact Option.some.inj this
                  subst ha
                  rw [hCeq] at hCnd
                  have := (List.nodup_cons.mp hCnd).1
                  simp at this
              rcases card_filter_le_two_of_two_mem (hdegA last) (hCsub p0 hp0_C) hp0_adj
                  (hCsub u hu_C) hclose hp0_ne_u hyA hxy with rfl | rfl
              · exact Or.inr (mem_cycListEdges_of_mem_pathEdges hp0_pe)
              · rcases C with _ | ⟨a, _ | ⟨b, tail⟩⟩
                · exact (hCne rfl).elim
                · simp at hC3
                · have hay : y = a := (Option.some.inj (by simpa using hChd)).symm
                  subst hay
                  exact Or.inl (by simp [cycListEdges, last])
            · rcases internal_has_two_neighbors_in_walk G hCnd hCadj hxC hxhd hxlst
                  with ⟨w1, w2, hw1, hw2, hwne, haw1, haw2, hpw1, hpw2⟩
              rcases card_filter_le_two_of_two_mem (hdegA x) (hCsub w1 hw1) haw1 (hCsub w2 hw2) haw2
                  hwne hyA hxy with rfl | rfl
              · exact Or.inr (mem_cycListEdges_of_mem_pathEdges hpw1)
              · exact Or.inl (mem_cycListEdges_of_mem_pathEdges hpw2)
        let A' := A \ C.toFinset
        have hlt : A'.card < n := by
          rw [← hAcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset (fun w hw => hCsub w (List.mem_toFinset.mp hw))
            ⟨last, List.mem_toFinset.mpr (List.getLast_mem hCne)⟩)
        rcases ih A'.card hlt A' rfl with ⟨Ps', Cs', hnd', hmem', h3', hedg'⟩
        refine ⟨Ps', C :: Cs', ?_, ?_, ?_, ?_⟩
        · have hperm : (Ps' ++ C :: Cs').flatten.Perm (C ++ (Ps' ++ Cs').flatten) := by
            simp only [List.flatten_append, List.flatten_cons]
            exact (List.perm_append_comm.trans (by simp [List.append_assoc])).trans
              (List.Perm.append_left C List.perm_append_comm)
          rw [hperm.nodup_iff, List.nodup_append]
          refine ⟨hCnd, hnd', fun x hx y hy => ?_⟩
          have hyA' := (hmem' y).mp hy
          intro heq; subst heq
          exact (Finset.mem_sdiff.mp hyA').2 (List.mem_toFinset.mpr hx)
        · intro w
          have hperm : (Ps' ++ C :: Cs').flatten.Perm (C ++ (Ps' ++ Cs').flatten) := by
            simp only [List.flatten_append, List.flatten_cons]
            exact (List.perm_append_comm.trans (by simp [List.append_assoc])).trans
              (List.Perm.append_left C List.perm_append_comm)
          rw [hperm.mem_iff, List.mem_append, hmem']
          simp only [A', Finset.mem_sdiff, List.mem_toFinset]
          constructor
          · rintro (hw | ⟨hw, _⟩); exact hCsub w hw; exact hw
          · intro hw; by_cases h : w ∈ C; exact Or.inl h; exact Or.inr ⟨hw, h⟩
        · intro K hK
          rcases List.mem_cons.mp hK with rfl | hK'
          · exact hC3
          · exact h3' K hK'
        · intro x hxA y hyA hxy
          by_cases hxC : x ∈ C
          · exact Or.inr ⟨C, by simp, hCclosed x hxC y hyA hxy⟩
          · by_cases hyC : y ∈ C
            · have := hCclosed y hyC x hxA hxy.symm
              exact Or.inr ⟨C, by simp, this.symm⟩
            · rcases hedg' x (Finset.mem_sdiff.mpr ⟨hxA, by simp [hxC]⟩)
                  y (Finset.mem_sdiff.mpr ⟨hyA, by simp [hyC]⟩) hxy with ⟨Q, hQ, hQpe⟩ | ⟨K, hK, hKce⟩
              · exact Or.inl ⟨Q, hQ, hQpe⟩
              · exact Or.inr ⟨K, List.mem_cons_of_mem C hK, hKce⟩

/-! ### Section 4C: Padding, `strong_four_color_on`, and `OMA.solution` -/

/-- Build an explicit bijection between two finite types from nodup covering lists of equal length. -/
private noncomputable def equivOfNodupCovering {A B : Type*} [Fintype A] [Fintype B]
    (LA : List A) (LB : List B)
    (hndA : LA.Nodup) (hndB : LB.Nodup)
    (hcovA : LA.length = Fintype.card A) (hcovB : LB.length = Fintype.card B)
    (hlen : LA.length = LB.length) : A ≃ B :=
  let eA : Fin LA.length ≃ A :=
    Equiv.ofBijective (fun i => LA[i.val])
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hndA).mp hij), by simp [hcovA]⟩)
  let eB : Fin LB.length ≃ B :=
    Equiv.ofBijective (fun i => LB[i.val])
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hndB).mp hij), by simp [hcovB]⟩)
  eA.symm.trans ((finCongr hlen).trans eB)

private lemma equivOfNodupCovering_getElem {A B : Type*} [Fintype A] [Fintype B]
    (LA : List A) (LB : List B)
    (hndA : LA.Nodup) (hndB : LB.Nodup)
    (hcovA : LA.length = Fintype.card A) (hcovB : LB.length = Fintype.card B)
    (hlen : LA.length = LB.length) (i : ℕ) (hiA : i < LA.length) :
    equivOfNodupCovering LA LB hndA hndB hcovA hcovB hlen (LA[i]'hiA) = LB[i]'(hlen ▸ hiA) := by
  dsimp only [equivOfNodupCovering]
  set eA : Fin LA.length ≃ A :=
    Equiv.ofBijective (fun j => LA[j.val])
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hndA).mp hij), by simp [hcovA]⟩)
  have heA : eA.symm (LA[i]'hiA) = ⟨i, hiA⟩ := by
    apply eA.symm_apply_eq.mpr; rfl
  simp only [Equiv.trans_apply, heA, finCongr_apply, Fin.cast_mk]
  rfl

private lemma equivOfNodupCovering_map_lists {A B : Type*} [Fintype A] [Fintype B]
    (CsA : List (List A)) (CsB : List (List B))
    (hndA : CsA.flatten.Nodup) (hndB : CsB.flatten.Nodup)
    (hcovA : CsA.flatten.length = Fintype.card A) (hcovB : CsB.flatten.length = Fintype.card B)
    (hmap : CsA.map List.length = CsB.map List.length) :
    let hlen : CsA.flatten.length = CsB.flatten.length := by
      simp only [List.length_flatten, hmap]
    let φ := equivOfNodupCovering CsA.flatten CsB.flatten hndA hndB hcovA hcovB hlen
    CsA.map (List.map φ) = CsB := by
  intro hlen φ
  have hflat_eq : CsA.flatten.map φ = CsB.flatten := by
    apply List.ext_getElem (by rw [List.length_map, hlen])
    intro i h1 h2
    simp only [List.getElem_map]
    rw [List.length_map] at h1
    exact equivOfNodupCovering_getElem CsA.flatten CsB.flatten hndA hndB hcovA hcovB hlen i h1
  have haux : ∀ (L₁ L₂ : List (List B)),
      L₁.flatten = L₂.flatten → L₁.map List.length = L₂.map List.length → L₁ = L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ _ hm; cases L₂ with | nil => rfl | cons _ _ => simp at hm
    | cons x r1 ih =>
      intro L₂ hf hm
      cases L₂ with
      | nil => simp at hm
      | cons y r2 =>
        simp only [List.map_cons, List.cons.injEq] at hm
        simp only [List.flatten_cons] at hf
        have hxy : x = y := by
          have := congrArg (List.take x.length) hf
          rw [List.take_left, hm.1, List.take_left] at this; exact this
        subst hxy
        exact congrArg (x :: ·) (ih r2 (List.append_cancel_left hf) hm.2)
  apply haux (CsA.map (List.map φ)) CsB
  · rw [flatten_map_map, hflat_eq]
  · rw [map_length_map]; exact hmap

private lemma strong_four_color_on
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.maxDegree ≤ 2)
    (part : V → V) (S : Finset V)
    (hpart : ∀ x, (S.filter (fun v => part v = x)).card ≤ 4) :
    ∃ c : V → Fin 4,
      ∀ u ∈ S, ∀ v ∈ S, (G.Adj u v ∨ (part u = part v ∧ u ≠ v)) → c u ≠ c v := by
  classical
  -- Step 1: Decompose G induced on S into disjoint paths Ps and cycles Cs (length ≥ 3)
  let G₀ : SimpleGraph ↥S := G.induce S
  have hdeg₀ : ∀ w : ↥S, (Finset.univ.filter (G₀.Adj w)).card ≤ 2 := by
    intro w
    have hmap : ((Finset.univ.filter (G₀.Adj w)).image Subtype.val) ⊆ G.neighborFinset w.val := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact (G.mem_neighborFinset w.val u.val).mpr (Finset.mem_filter.mp hu).2
    have h1 := Finset.card_le_card hmap
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h1
    exact h1.trans ((G.degree_le_maxDegree w.val).trans hG)
  rcases decompose_maxDegree_le_two G₀ hdeg₀ with ⟨Ps, Cs, hndPC, hcovPC, hC3, hedgPC⟩
  -- Step 2: Embed S into Fin m₀ × Fin 4 preserving part-blocks
  let img := S.image part
  let m₀ := img.card
  let eImg : Fin m₀ ≃ ↥img := (Fintype.equivFinOfCardEq (Fintype.card_coe img)).symm
  -- For each block b : Fin m₀, map its members injectively into Fin 4
  have hblk_emb : ∀ b : Fin m₀,
      ∃ f : ↥(S.filter (fun v => part v = (eImg b).val)) ↪ Fin 4, True := by
    intro b
    have hcard : Fintype.card ↥(S.filter (fun v => part v = (eImg b).val)) ≤ 4 := by
      rw [Fintype.card_coe]; exact hpart (eImg b).val
    exact ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard), trivial⟩
  choose fBlk _ using hblk_emb
  let embS : ↥S → Fin m₀ × Fin 4 := fun w =>
    let b := eImg.symm ⟨part w.val, Finset.mem_image.mpr ⟨w.val, w.property, rfl⟩⟩
    let hb : part w.val = (eImg b).val := by
      change part w.val = (eImg (eImg.symm ⟨part w.val, _⟩)).val
      simp
    (b, fBlk b ⟨w.val, Finset.mem_filter.mpr ⟨w.property, hb⟩⟩)
  have hembS_inj : Function.Injective embS := by
    intro w₁ w₂ h
    have hb : eImg.symm ⟨part w₁.val, Finset.mem_image.mpr ⟨w₁.val, w₁.property, rfl⟩⟩ =
        eImg.symm ⟨part w₂.val, Finset.mem_image.mpr ⟨w₂.val, w₂.property, rfl⟩⟩ :=
      congrArg Prod.fst h
    have hf := congrArg Prod.snd h
    dsimp only [embS] at hf
    have hval : w₁.val = w₂.val := by
      have : ∀ (b₁ b₂ : Fin m₀) (h1 : part w₁.val = (eImg b₁).val) (h2 : part w₂.val = (eImg b₂).val),
          b₁ = b₂ → fBlk b₁ ⟨w₁.val, Finset.mem_filter.mpr ⟨w₁.property, h1⟩⟩ =
            fBlk b₂ ⟨w₂.val, Finset.mem_filter.mpr ⟨w₂.property, h2⟩⟩ → w₁.val = w₂.val := by
        rintro b₁ _ h1 h2 rfl hfeq
        exact congrArg (fun x : ↥(S.filter (fun v => part v = (eImg b₁).val)) => x.val)
          ((fBlk b₁).injective hfeq)
      exact this _ _ (by simp) (by simp) hb hf
    exact Subtype.ext hval
  have hembS_block : ∀ w₁ w₂ : ↥S, part w₁.val = part w₂.val → (embS w₁).1 = (embS w₂).1 := by
    intro w₁ w₂ hp
    dsimp only [embS]
    congr 1; exact Subtype.ext hp
  -- Step 3: Collect dummy vertices in Fin m₀ × Fin 4 not in range of embS
  let D₀ : List (Fin m₀ × Fin 4) := (Finset.univ \ Finset.univ.image embS).toList
  have hD0_nd : D₀.Nodup := Finset.nodup_toList _
  let Q₀ : List (Fin m₀ × Fin 4) := Ps.flatten.map embS ++ D₀
  let Cs₀ : List (List (Fin m₀ × Fin 4)) := Cs.map (List.map embS)
  have hflatC0 : Cs₀.flatten = Cs.flatten.map embS := flatten_map_map embS Cs
  have hQ0C0_nd : (Q₀ ++ Cs₀.flatten).Nodup := by
    have hPC_nd : (Ps.flatten.map embS ++ Cs.flatten.map embS).Nodup := by
      rw [← List.map_append, ← List.flatten_append]
      exact hndPC.map hembS_inj
    have hperm : (Q₀ ++ Cs₀.flatten).Perm ((Ps.flatten.map embS ++ Cs.flatten.map embS) ++ D₀) := by
      simp only [Q₀, hflatC0, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hPC_nd, hD0_nd, fun x hx y hy => ?_⟩
    have hy' := Finset.mem_toList.mp hy
    have hyNot : y ∉ Finset.univ.image embS := (Finset.mem_sdiff.mp hy').2
    rw [← List.map_append] at hx
    rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
    intro heq; subst heq
    exact hyNot (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
  have hQ0C0_cov : ∀ z : Fin m₀ × Fin 4, z ∈ Q₀ ++ Cs₀.flatten := by
    intro z
    by_cases hz : z ∈ Finset.univ.image embS
    · rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
      have hw := hcovPC w
      rw [List.flatten_append, List.mem_append] at hw
      rcases hw with hP | hC
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, hP, rfl⟩))
      · exact List.mem_append_right _ (hflatC0 ▸ List.mem_map.mpr ⟨w, hC, rfl⟩)
    · exact List.mem_append_left _ (List.mem_append_right _
        (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩)))
  have hQ0C0_len : (Q₀ ++ Cs₀.flatten).length = 4 * m₀ := by
    have hcard := List.toFinset_card_of_nodup hQ0C0_nd
    have huniv : (Q₀ ++ Cs₀.flatten).toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun z => List.mem_toFinset.mpr (hQ0C0_cov z)
    rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    omega
  -- Step 4: Build padded type (Fin m × Fin 4) and full cycle cover CsFinal with all lengths ≥ 3
  have hex_cover : ∃ (m : ℕ) (ι : Fin m₀ × Fin 4 → Fin m × Fin 4) (CsFinal : List (List (Fin m × Fin 4))),
      Function.Injective ι ∧
      (∀ z₁ z₂, z₁.1 = z₂.1 → (ι z₁).1 = (ι z₂).1) ∧
      CsFinal.flatten.Nodup ∧
      CsFinal.flatten.length = 4 * m ∧
      (∀ C ∈ CsFinal, 3 ≤ C.length) ∧
      (∀ P ∈ Ps, ∀ p ∈ pathEdges P, ∃ C ∈ CsFinal, InEdge (cycListEdges C) (ι (embS p.1), ι (embS p.2))) ∧
      (∀ K ∈ Cs, ∀ p ∈ cycListEdges K, ∃ C ∈ CsFinal, InEdge (cycListEdges C) (ι (embS p.1), ι (embS p.2))) := by
    have hPs_in_Q0 : ∀ P ∈ Ps, ∀ p ∈ pathEdges P, (embS p.1, embS p.2) ∈ pathEdges Q₀ := by
      intro P hP p hp
      have hP_flat : ∀ (Ls : List (List ↥S)) (Q : List ↥S), Q ∈ Ls →
          ∀ q ∈ pathEdges Q, q ∈ pathEdges Ls.flatten := by
        intro Ls Q hQ q hq
        induction Ls with
        | nil => simp at hQ
        | cons K t ihL =>
          simp only [List.flatten_cons]
          rcases List.mem_cons.mp hQ with rfl | hQt
          · exact mem_pathEdges_append_left Q t.flatten hq
          · exact mem_pathEdges_append_right K t.flatten (ihL hQt)
      have h1 : p ∈ pathEdges Ps.flatten := hP_flat Ps P hP p hp
      have h2 : (embS p.1, embS p.2) ∈ pathEdges (Ps.flatten.map embS) := by
        rw [pathEdges_map]; exact List.mem_map.mpr ⟨p, h1, rfl⟩
      exact mem_pathEdges_append_left _ D₀ h2
    by_cases hQ0 : Q₀ = []
    · refine ⟨m₀, id, Cs₀, Function.injective_id, fun _ _ h => h, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hQ0] using hQ0C0_nd
      · simpa [hQ0] using hQ0C0_len
      · intro C hC; rcases List.mem_map.mp hC with ⟨K, hK, rfl⟩
        simpa using hC3 K hK
      · intro P hP p hp
        have := hPs_in_Q0 P hP p hp
        simp [hQ0, pathEdges] at this
      · intro K hK p hp
        refine ⟨K.map embS, List.mem_map.mpr ⟨K, hK, rfl⟩, Or.inl ?_⟩
        rw [cycListEdges_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · by_cases hQ3 : 3 ≤ Q₀.length
      · refine ⟨m₀, id, Q₀ :: Cs₀, Function.injective_id, fun _ _ h => h,
            hQ0C0_nd, hQ0C0_len, ?_, ?_, ?_⟩
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hC'
          · exact hQ3
          · rcases List.mem_map.mp hC' with ⟨K, hK, rfl⟩; simpa using hC3 K hK
        · intro P hP p hp
          exact ⟨Q₀, by simp, Or.inl (mem_cycListEdges_of_mem_pathEdges (hPs_in_Q0 P hP p hp))⟩
        · intro K hK p hp
          refine ⟨K.map embS, List.mem_cons_of_mem Q₀ (List.mem_map.mpr ⟨K, hK, rfl⟩), Or.inl ?_⟩
          rw [cycListEdges_map]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      · -- Add 1 extra dummy K₄ block (m = m₀ + 1) and append its 4 vertices to Q₀!
        let ι : Fin m₀ × Fin 4 → Fin (m₀ + 1) × Fin 4 := fun z => (Fin.castSucc z.1, z.2)
        have hι_inj : Function.Injective ι := fun z₁ z₂ h => by
          dsimp only [ι] at h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (Fin.castSucc_injective m₀ h1) h2
        let extra : List (Fin (m₀ + 1) × Fin 4) :=
          [(Fin.last m₀, 0), (Fin.last m₀, 1), (Fin.last m₀, 2), (Fin.last m₀, 3)]
        let Q₁ := Q₀.map ι ++ extra
        let Cs₁ := Cs₀.map (List.map ι)
        have hflat1 : Cs₁.flatten = Cs₀.flatten.map ι := flatten_map_map ι Cs₀
        have hextra_nd : extra.Nodup := by
          have hinj : Function.Injective (fun i : Fin 4 => (Fin.last m₀, i)) := fun _ _ h => (Prod.mk.inj h).2
          have h4 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
          exact h4.map hinj
        refine ⟨m₀ + 1, ι, Q₁ :: Cs₁, hι_inj, fun _ _ h => congrArg Fin.castSucc h, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.flatten_cons, Q₁, hflat1]
          have hperm : (Q₀.map ι ++ extra ++ Cs₀.flatten.map ι).Perm
              ((Q₀ ++ Cs₀.flatten).map ι ++ extra) := by
            simp only [List.map_append, List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          rw [hperm.nodup_iff, List.nodup_append]
          refine ⟨hQ0C0_nd.map hι_inj, hextra_nd, fun x hx y hy => ?_⟩
          rcases List.mem_map.mp hx with ⟨z, _, rfl⟩
          simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl <;>
            exact fun heq => Fin.castSucc_ne_last z.1 (congrArg Prod.fst heq)
        · simp only [List.flatten_cons, List.length_append, Q₁, hflat1, List.length_map,
            extra, List.length_cons, List.length_nil]
          have : Q₀.length + Cs₀.flatten.length = 4 * m₀ := by simpa using hQ0C0_len
          omega
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hC'
          · simp [Q₁, extra]
          · rcases List.mem_map.mp hC' with ⟨K, hK, rfl⟩
            rcases List.mem_map.mp hK with ⟨K₀, hK₀, rfl⟩
            simpa using hC3 K₀ hK₀
        · intro P hP p hp
          have h1 : (ι (embS p.1), ι (embS p.2)) ∈ pathEdges (Q₀.map ι) := by
            rw [pathEdges_map]; exact List.mem_map.mpr ⟨(embS p.1, embS p.2), hPs_in_Q0 P hP p hp, rfl⟩
          exact ⟨Q₁, by simp, Or.inl (mem_cycListEdges_of_mem_pathEdges (mem_pathEdges_append_left _ extra h1))⟩
        · intro K hK p hp
          refine ⟨(K.map embS).map ι, List.mem_cons_of_mem Q₁
              (List.mem_map.mpr ⟨K.map embS, List.mem_map.mpr ⟨K, hK, rfl⟩, rfl⟩), Or.inl ?_⟩
          rw [cycListEdges_map, cycListEdges_map]
          exact List.mem_map.mpr ⟨(embS p.1, embS p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
  -- Step 5: Realize CsFinal.map List.length via cycleUnion_hasNonzeroInv and transport along φ!
  rcases hex_cover with ⟨m, ι, CsFinal, hι_inj, hι_blk, hFnd, hFlen, hF3, hFPs, hFCs⟩
  let ns := CsFinal.map List.length
  have hns_sum : ns.sum = 4 * m := by
    dsimp only [ns]; rw [← List.length_flatten]; exact hFlen
  have hns_ge3 : ∀ n ∈ ns, 3 ≤ n := by
    intro n hn; rcases List.mem_map.mp hn with ⟨C, hC, rfl⟩; exact hF3 C hC
  have hns_dvd : 4 ∣ ns.sum := ⟨m, hns_sum⟩
  rcases cycleUnion_hasNonzeroInv ns hns_ge3 hns_dvd with
    ⟨Vcyc, _, _, Γcyc, CsCyc, hinvCyc, hmapCyc, hndCyc, hlenCyc, hedgCyc⟩
  have hm_eq : ns.sum / 4 = m := by rw [hns_sum]; omega
  rw [hm_eq] at hinvCyc
  have hflat_len : CsCyc.flatten.length = CsFinal.flatten.length := by
    simp only [List.length_flatten, hmapCyc]; rfl
  have hcard_pad : CsFinal.flatten.length = Fintype.card (Fin m × Fin 4) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  let φ : Vcyc ≃ Fin m × Fin 4 :=
    equivOfNodupCovering CsCyc.flatten CsFinal.flatten hndCyc hFnd hlenCyc hcard_pad hflat_len
  have hφ_Cs : CsCyc.map (List.map φ) = CsFinal :=
    equivOfNodupCovering_map_lists CsCyc CsFinal hndCyc hFnd hlenCyc hcard_pad hmapCyc
  let Γpad : List ((Fin m × Fin 4) × (Fin m × Fin 4)) := Γcyc.map (Prod.map φ φ)
  have hinvPad : HasNonzeroInv (Fin m × Fin 4) m Γpad := hasNonzeroInv_equiv hinvCyc φ
  rcases hinvPad with ⟨hdegPad, ePad0, hnePad0⟩
  -- Switch from ePad0 to Equiv.refl (Fin m × Fin 4) using the mod-5 Swap Lemma!
  have hnePad : invC Γpad (fun b i => (b, i)) ≠ 0 := by
    have := invC_ne_zero_of_equiv Γpad hdegPad ePad0 (Equiv.refl (Fin m × Fin 4)) hnePad0
    simpa using this
  -- Extract proper 4-coloring cPad : Fin m × Fin 4 → Fin 4
  rcases coloring_of_invC_ne_zero Γpad (Equiv.refl (Fin m × Fin 4)) hnePad with ⟨cPad, hcEdge, hcBlk⟩
  -- Restrict cPad back to V
  refine ⟨fun v => if hv : v ∈ S then cPad (ι (embS ⟨v, hv⟩)) else 0, ?_⟩
  intro u hu v hv huv
  simp only [dif_pos hu, dif_pos hv]
  rcases huv with hadj | ⟨hp, hne⟩
  · -- G.Adj u v → (u, v) is in some cycle of CsFinal → in Γpad → cPad differs!
    have hadj0 : G₀.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    have hInFinal : ∃ C ∈ CsFinal, InEdge (cycListEdges C) (ι (embS ⟨u, hu⟩), ι (embS ⟨v, hv⟩)) := by
      rcases hedgPC ⟨u, hu⟩ ⟨v, hv⟩ hadj0 with ⟨P, hP, hpe⟩ | ⟨K, hK, hce⟩
      · rcases hpe with hm | hr
        · exact hFPs P hP (_, _) hm
        · rcases hFPs P hP (_, _) hr with ⟨C, hC, hCin⟩; exact ⟨C, hC, hCin.symm⟩
      · rcases hce with hm | hr
        · exact hFCs K hK (_, _) hm
        · rcases hFCs K hK (_, _) hr with ⟨C, hC, hCin⟩; exact ⟨C, hC, hCin.symm⟩
    rcases hInFinal with ⟨C, hC, hCin⟩
    rw [← hφ_Cs] at hC
    rcases List.mem_map.mp hC with ⟨C₀, hC₀, rfl⟩
    rw [cycListEdges_map] at hCin
    have hInΓpad : InEdge Γpad (ι (embS ⟨u, hu⟩), ι (embS ⟨v, hv⟩)) := by
      rcases hCin with hm | hr
      · rcases List.mem_map.mp hm with ⟨q, hq, hqeq⟩
        rcases hedgCyc C₀ hC₀ q hq with h1 | h2
        · left; exact hqeq ▸ List.mem_map.mpr ⟨q, h1, rfl⟩
        · right
          have : (φ q.2, φ q.1) = ((ι (embS ⟨v, hv⟩)), (ι (embS ⟨u, hu⟩))) :=
            Prod.ext (congrArg Prod.snd hqeq) (congrArg Prod.fst hqeq)
          exact this ▸ List.mem_map.mpr ⟨(q.2, q.1), h2, rfl⟩
      · rcases List.mem_map.mp hr with ⟨q, hq, hqeq⟩
        rcases hedgCyc C₀ hC₀ q hq with h1 | h2
        · right; exact hqeq ▸ List.mem_map.mpr ⟨q, h1, rfl⟩
        · left
          have : (φ q.2, φ q.1) = ((ι (embS ⟨u, hu⟩)), (ι (embS ⟨v, hv⟩))) :=
            Prod.ext (congrArg Prod.snd hqeq) (congrArg Prod.fst hqeq)
          exact this ▸ List.mem_map.mpr ⟨(q.2, q.1), h2, rfl⟩
    rcases hInΓpad with hm | hr
    · exact hcEdge _ hm
    · exact (hcEdge _ hr).symm
  · -- part u = part v ∧ u ≠ v → same block in Fin m × Fin 4, different slots!
    have hblk_eq : (ι (embS ⟨u, hu⟩)).1 = (ι (embS ⟨v, hv⟩)).1 :=
      hι_blk _ _ (hembS_block ⟨u, hu⟩ ⟨v, hv⟩ hp)
    have hslot_ne : (ι (embS ⟨u, hu⟩)).2 ≠ (ι (embS ⟨v, hv⟩)).2 := by
      intro heq
      have hpair : ι (embS ⟨u, hu⟩) = ι (embS ⟨v, hv⟩) := Prod.ext hblk_eq heq
      exact hne (congrArg Subtype.val (hembS_inj (hι_inj hpair)))
    have h := hcBlk (ι (embS ⟨u, hu⟩)).1 (ι (embS ⟨u, hu⟩)).2 (ι (embS ⟨v, hv⟩)).2 hslot_ne
    have h1 : ((ι (embS ⟨u, hu⟩)).1, (ι (embS ⟨u, hu⟩)).2) = ι (embS ⟨u, hu⟩) := Prod.eta _
    have h2 : ((ι (embS ⟨u, hu⟩)).1, (ι (embS ⟨v, hv⟩)).2) = ι (embS ⟨v, hv⟩) := by
      rw [hblk_eq]
    change cPad ((ι (embS ⟨u, hu⟩)).1, (ι (embS ⟨u, hu⟩)).2) ≠
        cPad ((ι (embS ⟨u, hu⟩)).1, (ι (embS ⟨v, hv⟩)).2) at h
    rw [h1, h2] at h
    exact h

end OMA.P_opg_strong_colorability_R2_H1

/-- Solution to `OMA.R_opg_strong_colorability_R2.H1` (strong chromatic number `≤ 2Δ` for `Δ ∈ {1, 2}`). -/
theorem OMA.solution : OMA.R_opg_strong_colorability_R2.H1 := by
  intro V _ _ G _ D hD1 hD2 hG part S _ hpart _ _
  have hD : D = 1 ∨ D = 2 := by omega
  rcases hD with rfl | rfl
  · exact OMA.P_opg_strong_colorability_R2_H1.strong_two_color_on G hG part S hpart
  · exact OMA.P_opg_strong_colorability_R2_H1.strong_four_color_on G hG part S hpart
