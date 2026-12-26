import FormalConjectures.ErdosProblems.«642»

/-!
# Disproof of Erdos Problem 642

We refute the linear edge-bound conjecture of Hamburger and Szegedy by constructing finite
simple bipartite graphs whose cycles have strictly fewer chords than vertices and whose
average degree is arbitrarily large.
-/

open Filter

namespace Erdos642Proof

private def etaR (r : ℕ) : ℚ :=
  1 / (2 * (4 : ℚ) ^ (r - 3))

private def capC (r : ℕ) : ℕ :=
  9 * 6 ^ (r - 3)

private def IsSumBipartite {A B : Type*} (G : SimpleGraph (A ⊕ B)) : Prop :=
  (∀ a₁ a₂ : A, ¬ G.Adj (Sum.inl a₁) (Sum.inl a₂)) ∧
    (∀ b₁ b₂ : B, ¬ G.Adj (Sum.inr b₁) (Sum.inr b₂))

private def sumFinset {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S₀ : Finset A) (B₀ : Finset B) : Finset (A ⊕ B) :=
  S₀.map Function.Embedding.inl ∪ B₀.map Function.Embedding.inr

open scoped Classical in
private noncomputable def bipEdgeCount {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (S₀ : Finset A) (B₀ : Finset B) : ℕ :=
  ((S₀ ×ˢ B₀).filter fun ab => G.Adj (Sum.inl ab.1) (Sum.inr ab.2)).card

open scoped Classical in
private noncomputable def inducedEdgeCount {V : Type*} (G : SimpleGraph V) (W : Finset V) : ℕ :=
  (G.induce (W : Set V)).edgeFinset.card

open scoped Classical in
private def IsTreeSparse {V : Type*} (G : SimpleGraph V) (τ ε : ℚ) : Prop :=
  ∀ W : Finset V, W.Nonempty → (W.card : ℚ) ≤ τ →
    (G.induce (W : Set V)).Connected →
    inducedEdgeCount G W ≤ W.card - 1 + Nat.floor (ε * (W.card : ℚ))

open scoped Classical in
private def HasSpanningSystem {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) (p : ℕ) (S₀ : Finset A) (B₀ : Finset B) : Prop :=
  ∃ F : SimpleGraph (A ⊕ B),
    F ≤ G ∧
    (∀ u v : A ⊕ B, F.Adj u v → u ∈ sumFinset S₀ B₀ ∧ v ∈ sumFinset S₀ B₀) ∧
    (∀ a ∈ S₀, F.degree (Sum.inl a) = 2) ∧
    (∀ b ∈ B₀, F.degree (Sum.inr b) ≤ 2) ∧
    (∑ b ∈ B₀, (2 - F.degree (Sum.inr b)) = 2 * p) ∧
    (p = 0 → S₀.Nonempty ∧ (F.induce (sumFinset S₀ B₀ : Set (A ⊕ B))).Connected) ∧
    (1 ≤ p → F.IsAcyclic)

private def HasPathBound {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) (r : ℕ) : Prop :=
  ∀ (p : ℕ) (S₀ : Finset A) (B₀ : Finset B),
    HasSpanningSystem G p S₀ B₀ →
    (bipEdgeCount G S₀ B₀ : ℚ) ≤ (4 - etaR r) * (S₀.card : ℚ) + (capC r * p : ℚ)

open scoped Classical in
private def IH (r : ℕ) : Prop :=
  ∀ (R : ℕ) (ε : ℚ), 2 ≤ R → 0 < ε → ε ≤ 1 / 32 →
    ∃ (Δ M₀ : ℕ) (γ : ℚ),
      2 ≤ Δ ∧ 1 ≤ M₀ ∧ 0 < γ ∧ γ ≤ 1 / 2 ∧
      ∀ M : ℕ, M₀ ≤ M →
        ∃ (nA : ℕ) (G : SimpleGraph (Fin nA ⊕ Fin M)),
          IsSumBipartite G ∧
          1 ≤ nA ∧ (nA : ℚ) ≤ (M : ℚ) / (R : ℚ) ∧
          (∀ b : Fin M, G.degree (Sum.inr b) = r) ∧
          (∀ v : Fin nA ⊕ Fin M, G.degree v ≤ Δ) ∧
          HasPathBound G r ∧
          IsTreeSparse G (γ * (M : ℚ)) ε

private structure RawTowerData (r Q : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] where
  A : Fin Q → Type
  B : Fin Q → Type
  instFA : ∀ α, Fintype (A α)
  instFB : ∀ α, Fintype (B α)
  instDA : ∀ α, DecidableEq (A α)
  instDB : ∀ α, DecidableEq (B α)
  gadget : ∀ α, SimpleGraph (A α ⊕ B α)
  slice : Fin Q → Finset Z
  attach : ∀ α, B α → Z
  attach_mem : ∀ α (b : B α), attach α b ∈ slice α
  attach_inj : ∀ α, Function.Injective (attach α)
  bip : ∀ α, IsSumBipartite (gadget α)
  degB : ∀ α (b : B α),
    @SimpleGraph.degree (A α ⊕ B α) (gadget α) (Sum.inr b)
      (@Subtype.fintype _ _ (fun x => Classical.decRel (gadget α).Adj (Sum.inr b) x)
        (@instFintypeSum (A α) (B α) (instFA α) (instFB α))) = r
  posA : ∀ α, 1 ≤ @Fintype.card (A α) (instFA α)
  pathBound : ∀ α, @HasPathBound (A α) (B α) (instFA α) (instFB α) (instDA α) (instDB α)
    (gadget α) r
  M_orig : Fin Q → ℕ
  posM : ∀ α, 1 ≤ M_orig α
  gamma : Fin Q → ℚ
  gamma_pos : ∀ α, 0 < gamma α
  gamma_le : ∀ α, gamma α ≤ 1 / 2
  eps : Fin Q → ℚ
  eps_pos : ∀ α, 0 < eps α
  eps_le : ∀ α, eps α ≤ 1 / 32
  sparse : ∀ α, IsTreeSparse (gadget α) (gamma α * (M_orig α : ℚ)) (eps α)
  sep_A : ∀ α β : Fin Q, α < β →
    (400 * capC r * @Fintype.card (A α) (instFA α) : ℚ) ≤ (@Fintype.card (A β) (instFA β) : ℚ)
  sep_Lam : ∀ α β : Fin Q, α < β →
    (400 * capC r * @Fintype.card (A α) (instFA α) : ℚ) ≤
      etaR r * gamma β / (8 * (capC r : ℚ)) * (M_orig β : ℚ)

private instance {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) (α : Fin Q) : Fintype (T.A α) := T.instFA α

private instance {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) (α : Fin Q) : Fintype (T.B α) := T.instFB α

private instance {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) (α : Fin Q) : DecidableEq (T.A α) := T.instDA α

private instance {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) (α : Fin Q) : DecidableEq (T.B α) := T.instDB α

private def RawTowerData.rawGraph {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B) where
  Adj u v :=
    match u, v with
    | Sum.inl (Sum.inl z), Sum.inr ⟨α, b⟩ => T.attach α b = z
    | Sum.inr ⟨α, b⟩, Sum.inl (Sum.inl z) => T.attach α b = z
    | Sum.inl (Sum.inr ⟨α₁, a⟩), Sum.inr ⟨α₂, b⟩ =>
        ∃ h : α₁ = α₂, (T.gadget α₂).Adj (Sum.inl (h ▸ a)) (Sum.inr b)
    | Sum.inr ⟨α₂, b⟩, Sum.inl (Sum.inr ⟨α₁, a⟩) =>
        ∃ h : α₁ = α₂, (T.gadget α₂).Adj (Sum.inl (h ▸ a)) (Sum.inr b)
    | _, _ => False
  symm := ⟨fun u v h => by
    cases u with
    | inl x => cases x <;> cases v <;> simp_all
    | inr _ =>
      cases v with
      | inl x => cases x <;> simp_all
      | inr _ => simp_all⟩
  loopless := ⟨fun u h => by cases u <;> simp_all⟩

private def RawTowerData.HasExcursionDichotomy {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) : Prop :=
  ∀ (α₀ : Fin Q), α₀.1 + 1 < Q →
    ∀ (q : ℕ), 1 ≤ q →
      ∀ (z : Fin (q + 1) → Z) (β : Fin q → Fin Q) (len : Fin q → ℕ),
        z 0 ∈ T.slice α₀ → z (Fin.last q) ∈ T.slice α₀ → z 0 ≠ z (Fin.last q) →
        (∀ i : Fin q, α₀ < β i ∧
          ∃ (b₁ b₂ : T.B (β i)) (w : (T.gadget (β i)).Walk (Sum.inr b₁) (Sum.inr b₂)),
            T.attach (β i) b₁ = z i.castSucc ∧
            T.attach (β i) b₂ = z i.succ ∧
            w.length = len i) →
        16 * capC r ≤ q ∨ 128 * 4 ^ (r - 3) * capC r < ∑ i : Fin q, (len i + 2)

private theorem one_sub_mul_le_pow {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ L : ℕ, 1 - (L : ℚ) * x ≤ (1 - x) ^ L
  | 0 => by simp
  | L + 1 => by
      have h2 := mul_le_mul_of_nonneg_right (one_sub_mul_le_pow hx0 hx1 L) (sub_nonneg.mpr hx1)
      have h3 : 0 ≤ (L : ℚ) * (x * x) := mul_nonneg (Nat.cast_nonneg L) (mul_self_nonneg x)
      have _ := hx0; rw [pow_succ]; push_cast; linarith

section

open Finset SimpleGraph

private lemma p642_fac2 : ∀ j : ℕ, 2 ^ (j - 1) ≤ j.factorial
  | 0 | 1 => by simp
  | j + 2 => by
      change 2 ^ (j + 1) ≤ (j + 2) * (j + 1).factorial; rw [pow_succ']
      exact Nat.mul_le_mul (by omega) (p642_fac2 (j + 1))

private lemma p642_half : ∀ m : ℕ, ∑ k ∈ range m, ((1 / 2 : ℚ)) ^ k ≤ 2
  | 0 => by simp
  | m + 1 => by
      have ih := p642_half m
      have h : ∑ k ∈ range (m + 1), ((1 / 2 : ℚ)) ^ k =
          1 + (1 / 2) * ∑ k ∈ range m, ((1 / 2 : ℚ)) ^ k := by
        rw [sum_range_succ', pow_zero, mul_sum, add_comm]
        exact congrArg (1 + ·) (sum_congr rfl fun _ _ => pow_succ' _ _)
      linarith

private lemma p642_gtail {a b n : ℕ} (han : n ≤ a) (hn : ((1 / 2 : ℚ)) ^ n * 2 < 1 / 8) :
    ∑ v ∈ Icc a b, ((1 / 2 : ℚ)) ^ v < 1 / 8 := by
  rcases lt_or_ge b a with _ | _
  · rw [Icc_eq_empty (by omega)]; norm_num
  · refine lt_of_le_of_lt ?_ hn
    have hbj : ∑ v ∈ Icc a b, ((1 / 2 : ℚ)) ^ v =
        ((1 / 2 : ℚ)) ^ a * ∑ k ∈ range (b - a + 1), ((1 / 2 : ℚ)) ^ k := by
      rw [mul_sum]; refine sum_bij (fun v _ => v - a)
        (fun v hv => mem_range.mpr (by have := mem_Icc.mp hv; omega))
        (fun _ hu _ hw _ => by have := mem_Icc.mp hu; have := mem_Icc.mp hw; omega)
        (fun k hk => ⟨a + k, mem_Icc.mpr (by have := mem_range.mp hk; omega), by omega⟩)
        (fun v hv => by rw [← pow_add, Nat.add_sub_of_le (mem_Icc.mp hv).1])
    rw [hbj]; exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) han)
      (p642_half _) (sum_nonneg fun _ _ => by positivity) (by positivity)

private lemma p642_spow {s : ℕ} (hs : 1 ≤ s) : (s + 1) ^ s ≤ 3 * s ^ s := by
  have _ := hs
  suffices hq : ((s : ℚ) + 1) ^ s ≤ 3 * (s : ℚ) ^ s by exact_mod_cast hq
  have hbn : ((s : ℚ) + 1) ^ s = ∑ j ∈ range (s + 1), (s.choose j : ℚ) * (s : ℚ) ^ (s - j) := by
    rw [add_comm, add_pow]; exact sum_congr rfl fun _ _ => by simp [mul_comm]
  rw [hbn, sum_range_succ']; simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have hsm' : ∑ k ∈ range s, (s.choose (k + 1) : ℚ) * (s : ℚ) ^ (s - (k + 1)) ≤
      (s : ℚ) ^ s * 2 := by
    refine (sum_le_sum fun k hk => ?_).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (p642_half s) (by positivity))
    have hks : k + 1 ≤ s := Nat.succ_le_of_lt (mem_range.mp hk)
    have h1 : s.choose (k + 1) * 2 ^ k ≤ s ^ (k + 1) :=
      (Nat.mul_le_mul_left _ (p642_fac2 (k + 1))).trans
        (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow s (k + 1))
    have h2 : s.choose (k + 1) * s ^ (s - (k + 1)) * 2 ^ k ≤ s ^ s :=
      calc s.choose (k + 1) * s ^ (s - (k + 1)) * 2 ^ k
          = s.choose (k + 1) * 2 ^ k * s ^ (s - (k + 1)) := by ring
        _ ≤ s ^ (k + 1) * s ^ (s - (k + 1)) := Nat.mul_le_mul_right _ h1
        _ = s ^ s := by rw [← pow_add, Nat.add_sub_of_le hks]
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact_mod_cast h2
  linarith

private lemma p642_pfac : ∀ s : ℕ, 1 ≤ s → s ^ s ≤ 3 ^ s * s.factorial
  | 0, h => absurd h (by omega)
  | 1, _ => by norm_num
  | s + 2, _ => calc (s + 2) ^ (s + 2) = (s + 2) * (s + 2) ^ (s + 1) := pow_succ' _ _
      _ ≤ (s + 2) * (3 * (3 ^ (s + 1) * (s + 1).factorial)) := Nat.mul_le_mul_left _ <|
          (p642_spow (by omega)).trans <| Nat.mul_le_mul_left _
            (p642_pfac (s + 1) (by omega))
      _ = 3 ^ (s + 2) * (s + 2).factorial := by
          rw [pow_succ' 3 (s + 1), Nat.factorial_succ (s + 1)]; ring

private lemma p642_chdiv (n s : ℕ) (hs : 1 ≤ s) :
    (n.choose s : ℚ) ≤ (3 * (n : ℚ) / (s : ℚ)) ^ s := by
  have hnt : n.choose s * s ^ s ≤ (3 * n) ^ s :=
    calc n.choose s * s ^ s ≤ n.choose s * (3 ^ s * s.factorial) :=
          Nat.mul_le_mul_left _ (p642_pfac s hs)
      _ = 3 ^ s * n.descFactorial s := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (3 * n) ^ s := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n s)
  rw [div_pow, le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) s)]; exact_mod_cast hnt

private lemma p642_div4 {c v : ℕ} (hc : 1 ≤ c) (hcv : c ≤ v) :
    ((v : ℚ) / (c : ℚ)) ^ c ≤ (4 : ℚ) ^ v := by
  have hds : ∏ j ∈ range c, (v + j) = c.factorial * (v + c - 1).choose c := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    exact prod_bij (fun j _ => c - 1 - j)
      (fun _ hj => mem_range.mpr (by have := mem_range.mp hj; omega))
      (fun _ ha _ hb _ => by have := mem_range.mp ha; have := mem_range.mp hb; omega)
      (fun k hk => by
        have := mem_range.mp hk; exact ⟨c - 1 - k, mem_range.mpr (by omega), by omega⟩)
      (fun _ hj => by have := mem_range.mp hj; omega)
  have hpd : v ^ c * c.factorial ≤ (v + c - 1).choose c * c ^ c * c.factorial := by
    rw [show v ^ c * c.factorial = ∏ j ∈ range c, (v * (j + 1)) by
        rw [prod_mul_distrib, prod_const, card_range, prod_range_add_one_eq_factorial],
      show (v + c - 1).choose c * c ^ c * c.factorial = ∏ j ∈ range c, (c * (v + j)) by
        rw [prod_mul_distrib, prod_const, card_range, hds]; ring]
    exact prod_le_prod' fun _ hj => by have := mem_range.mp hj; nlinarith
  have hch : (v + c - 1).choose c ≤ 4 ^ v := (Nat.choose_le_two_pow _ _).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega : v + c - 1 ≤ 2 * v)).trans
      (by rw [pow_mul]; norm_num)
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) c)]
  exact_mod_cast (Nat.le_of_mul_le_mul_right hpd c.factorial_pos).trans
    (Nat.mul_le_mul_right _ hch)

private lemma rat_pow_le {x z : ℚ} {m d v : ℕ} (hx0 : 0 < x) (hxz : x ≤ z ^ m)
    (hz0 : 0 < z) (hz1 : z < 1) (hm : 1 ≤ m) (hmd : v ≤ m * d) : x ^ d ≤ z ^ v := by
  have hpm : (x ^ d) ^ m ≤ (z ^ v) ^ m :=
    calc (x ^ d) ^ m = x ^ (m * d) := by rw [← pow_mul, mul_comm]
      _ ≤ x ^ v := pow_le_pow_of_le_one hx0.le (hxz.trans (pow_le_one₀ hz0.le hz1.le)) hmd
      _ ≤ (z ^ v) ^ m := by
          rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ hx0.le hxz v
  by_contra hlt
  exact not_lt_of_ge hpm (pow_lt_pow_left₀ (lt_of_not_ge hlt) (pow_nonneg hz0.le v) (by omega))

private lemma p642_chmul : ∀ n₁ n₂ c₁ c₂ : ℕ,
    n₁.choose c₁ * n₂.choose c₂ ≤ (n₁ + n₂).choose (c₁ + c₂)
  | 0, _, 0, _ | 0, _, _ + 1, _ => by simp
  | n₁ + 1, n₂, 0, c₂ => by
      have h := p642_chmul n₁ n₂ 0 c₂; rw [Nat.choose_zero_right, one_mul, zero_add] at h ⊢
      exact h.trans (by rw [add_right_comm n₁ 1 n₂]; exact Nat.choose_le_succ (n₁ + n₂) c₂)
  | n₁ + 1, n₂, c₁ + 1, c₂ => by
      have h1 := p642_chmul n₁ n₂ c₁ c₂; have h2 := p642_chmul n₁ n₂ (c₁ + 1) c₂
      rw [show c₁ + 1 + c₂ = c₁ + c₂ + 1 by omega] at h2 ⊢
      rw [Nat.choose_succ_succ, add_mul, add_right_comm n₁ 1 n₂, Nat.choose_succ_succ]
      exact Nat.add_le_add h1 h2

private lemma p642_sch (c : ℕ) :
    ∀ m : ℕ, ∑ j ∈ range m, j.choose c = m.choose (c + 1)
  | 0 => by simp
  | m + 1 => by rw [sum_range_succ, p642_sch c m, Nat.choose_succ_succ, add_comm]

private lemma p642_fsub {N t : ℕ} (ht : 2 * t ≤ N) :
    (N - t).factorial * N ^ t ≤ 2 ^ t * N.factorial := by
  induction t with
  | zero => simp
  | succ k ih =>
      have hf : (N - k).factorial = (N - (k + 1) + 1) * (N - (k + 1)).factorial := by
        rw [show N - k = N - (k + 1) + 1 by omega, Nat.factorial_succ]
      calc (N - (k + 1)).factorial * N ^ (k + 1)
          ≤ (N - (k + 1)).factorial * (2 * (N - (k + 1) + 1)) * N ^ k := by
            rw [pow_succ', ← mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * ((N - k).factorial * N ^ k) := by rw [hf]; ring
        _ ≤ 2 ^ (k + 1) * N.factorial := by
            rw [pow_succ', mul_assoc]; exact Nat.mul_le_mul_left _ (ih (by omega))

private lemma p642_efac {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} (hα : Fintype.card α = n) (hβ : Fintype.card β = n) :
    Fintype.card (α ≃ β) = n.factorial := by
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hα)
    (Fintype.equivFinOfCardEq hβ)), Fintype.card_perm, Fintype.card_fin]

private lemma p642_eext {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N t : ℕ} (hα : Fintype.card α = N) (hβ : Fintype.card β = N)
    (S : Finset α) (T : Finset β) (hS : S.card = t) (hT : T.card = t) (τ : S ≃ T) :
    (univ.filter fun π : α ≃ β => ∀ x : S, π x.1 = (τ x).1).card = (N - t).factorial := by
  let e : {π : α ≃ β // ∀ x : S, π x.1 = (τ x).1} ≃ ({x : α // x ∉ S} ≃ {y : β // y ∉ T}) :=
    { toFun := fun ⟨π, hπ⟩ =>
        { toFun := fun ⟨x, hx⟩ => ⟨π x, fun hy => hx <| by
            let x' := τ.symm ⟨π x, hy⟩
            exact π.injective ((hπ x').trans (congrArg Subtype.val (τ.apply_symm_apply _))) ▸ x'.2⟩
          invFun := fun ⟨y, hy⟩ => ⟨π.symm y, fun hx => hy <|
            (show y = (τ ⟨π.symm y, hx⟩).1 by simpa using hπ ⟨π.symm y, hx⟩) ▸ (τ _).2⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
      invFun := fun ρ =>
        ⟨{ toFun := fun x => if hx : x ∈ S then (τ ⟨x, hx⟩).1 else (ρ ⟨x, hx⟩).1
           invFun := fun y => if hy : y ∈ T then (τ.symm ⟨y, hy⟩).1 else (ρ.symm ⟨y, hy⟩).1
           left_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx, fun h => (ρ ⟨x, h⟩).2]
           right_inv := fun y => by by_cases hy : y ∈ T <;> simp [hy, fun h => (ρ.symm ⟨y, h⟩).2] },
         fun ⟨x, hx⟩ => by simp [hx]⟩
      left_inv := fun ⟨π, hπ⟩ => Subtype.ext <| Equiv.ext fun x => by
        by_cases hx : x ∈ S
        · change (if h : x ∈ S then (τ ⟨x, h⟩).1 else _) = π x
          rw [dif_pos hx]; exact (hπ ⟨x, hx⟩).symm
        · simp [hx]
      right_inv := fun _ => Equiv.ext fun ⟨x, hx⟩ => Subtype.ext <| by simp [hx] }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  exact p642_efac (by simp [Fintype.card_subtype_compl, hα, Fintype.card_coe, hS])
    (by simp [Fintype.card_subtype_compl, hβ, Fintype.card_coe, hT])

private lemma p642_ehit {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {N t : ℕ} (hα : Fintype.card α = N) (hβ : Fintype.card β = N)
    (ht : 2 * t ≤ N) (U : Finset α) (W : Finset β) :
    (univ.filter fun π : α ≃ β => t ≤ (U.filter fun x => π x ∈ W).card).card * N ^ t ≤
      U.card.choose t * (W.card.choose t * t.factorial) * (2 ^ t * N.factorial) := by
  let _ : ∀ (S : Finset α) (T : Finset β), DecidableEq (S ≃ T) := fun _ _ a b =>
    decidable_of_iff (∀ x, a x = b x) Equiv.ext_iff.symm
  let _ : DecidableEq (α ≃ β) := fun a b => decidable_of_iff (∀ x, a x = b x) Equiv.ext_iff.symm
  have hsb : (univ.filter fun π : α ≃ β => t ≤ (U.filter fun x => π x ∈ W).card) ⊆
      (U.powersetCard t).biUnion fun S => (W.powersetCard t).biUnion fun T =>
        (univ : Finset (S ≃ T)).biUnion fun τ => univ.filter fun π => ∀ x : S, π x.1 = (τ x).1 := by
    intro π hπ
    obtain ⟨S, hSU, hSc⟩ := exists_subset_card_eq (mem_filter.mp hπ).2
    let T := S.image π
    let τ : S ≃ T :=
      { toFun := fun x => ⟨π x.1, mem_image_of_mem π x.2⟩
        invFun := fun y => ⟨π.symm y.1, by obtain ⟨_, hx, he⟩ := mem_image.mp y.2; simpa [← he]⟩
        left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨fun _ h => (mem_filter.mp (hSU h)).1, hSc⟩,
      mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨fun _ hy => by
          obtain ⟨_, hx, rfl⟩ := mem_image.mp hy; exact (mem_filter.mp (hSU hx)).2,
        (card_image_of_injective S π.injective).trans hSc⟩,
      mem_biUnion.mpr ⟨τ, mem_univ τ, mem_filter.mpr ⟨mem_univ π, fun _ => rfl⟩⟩⟩⟩
  have hcd : (univ.filter fun π : α ≃ β => t ≤ (U.filter fun x => π x ∈ W).card).card ≤
      U.card.choose t * (W.card.choose t * (t.factorial * (N - t).factorial)) := by
    refine (card_le_card hsb).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (g := fun _ => W.card.choose t * (t.factorial * (N - t).factorial))
      fun S hS => card_biUnion_le.trans ?_).trans
      (by rw [sum_const, card_powersetCard, smul_eq_mul])
    refine (sum_le_sum (g := fun _ => t.factorial * (N - t).factorial)
      fun T hT => card_biUnion_le.trans ?_).trans
      (by rw [sum_const, card_powersetCard, smul_eq_mul])
    have hSc := (mem_powersetCard.mp hS).2; have hTc := (mem_powersetCard.mp hT).2
    rw [sum_congr rfl fun τ _ => p642_eext hα hβ S T hSc hTc τ, sum_const, card_univ,
      p642_efac (n := t) (by simp [hSc]) (by simp [hTc]), smul_eq_mul]
  calc _ ≤ U.card.choose t * (W.card.choose t * (t.factorial * (N - t).factorial)) * N ^ t :=
        Nat.mul_le_mul_right _ hcd
    _ = U.card.choose t * (W.card.choose t * t.factorial) * ((N - t).factorial * N ^ t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (p642_fsub ht)

private lemma p642_samp {Ω : Type*} [Fintype Ω] [Nonempty Ω] (cnt : Ω → ℕ)
    (E₁ E₂ : Ω → Prop) [DecidablePred E₁] [DecidablePred E₂] (μ : ℕ) (hμ : 1 ≤ μ)
    (h0 : (∑ ω : Ω, cnt ω : ℚ) ≤ μ * Fintype.card Ω)
    (h1 : ((univ.filter E₁).card : ℚ) < (1 / 8) * Fintype.card Ω)
    (h2 : ((univ.filter E₂).card : ℚ) < (1 / 8) * Fintype.card Ω) :
    ∃ ω : Ω, cnt ω ≤ 4 * μ ∧ ¬ E₁ ω ∧ ¬ E₂ ω := by
  classical
  let B₀ := (univ : Finset Ω).filter fun ω => 4 * μ < cnt ω
  have hm : B₀.card * (4 * μ) ≤ ∑ ω : Ω, cnt ω :=
    (by simp : B₀.card * (4 * μ) = ∑ _ ∈ B₀, 4 * μ).trans_le <|
      (sum_le_sum fun _ h => (mem_filter.mp h).2.le).trans
        (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have hmq : (B₀.card : ℚ) * (4 * μ) ≤ μ * Fintype.card Ω := le_trans (by exact_mod_cast hm) h0
  have hμp : (0 : ℚ) < μ := Nat.cast_pos.mpr hμ
  have hB₀ : (B₀.card : ℚ) ≤ (1 / 4) * Fintype.card Ω := by nlinarith
  have hF : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let bad := B₀ ∪ univ.filter E₁ ∪ univ.filter E₂
  have hcu : (bad.card : ℚ) ≤ B₀.card + (univ.filter E₁).card + (univ.filter E₂).card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  obtain ⟨ω, -, hω⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < Fintype.card Ω by
      exact_mod_cast (by linarith : (bad.card : ℚ) < Fintype.card Ω))
  exact ⟨ω, by by_contra hc; exact hω (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_univ ω, by omega⟩))),
    fun he => hω (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ ω, he⟩))),
    fun he => hω (mem_union_right _ (mem_filter.mpr ⟨mem_univ ω, he⟩))⟩

private lemma p642_rtail {k K V N v d : ℕ} {γ : ℚ} (hK : 1 ≤ K) (hV : 1 ≤ V) (hN : 1 ≤ N)
    (hv : 1 ≤ v) (hγp : γ ≤ ((2 * (2 ^ k : ℚ) * K) ^ V)⁻¹) (hvγ : (v : ℚ) ≤ γ * N)
    (hmd : v ≤ V * d) : (v : ℚ) ^ k * K ^ v * ((v : ℚ) / N) ^ d ≤ ((1 / 2 : ℚ)) ^ v := by
  have hNp : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  have hxz : (v : ℚ) / N ≤ ((2 * (2 ^ k : ℚ) * K)⁻¹) ^ V := by
    rw [inv_pow, div_le_iff₀ hNp]; exact hvγ.trans (mul_le_mul_of_nonneg_right hγp hNp.le)
  have hz1 : (2 * (2 ^ k : ℚ) * K)⁻¹ < 1 := inv_lt_one_of_one_lt₀ <| by
    have : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : (1 : ℚ) ≤ K := by exact_mod_cast hK
    nlinarith
  have hpow := rat_pow_le (div_pos (Nat.cast_pos.mpr hv) hNp) hxz (by positivity) hz1 hV hmd
  have hvk : (v : ℚ) ^ k ≤ ((2 ^ k : ℚ)) ^ v := by
    have : v ^ k ≤ (2 ^ k) ^ v := (Nat.pow_le_pow_left v.lt_two_pow_self.le k).trans_eq
      (by rw [← pow_mul, mul_comm, pow_mul])
    exact_mod_cast this
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hvk (by positivity)) hpow
    (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← mul_pow]; congr 1
  have hne : (2 : ℚ) * (2 ^ k : ℚ) * K ≠ 0 := by positivity
  rw [mul_inv_eq_iff_eq_mul₀ hne]; ring

private lemma p642_rmk {Ω α : Type*} [Fintype Ω] (f : ℕ → Ω → Finset α) (S : Finset ℕ)
    (dE : DecidablePred fun ω : Ω => ∃ v ∈ S, ∃ p, p ∈ f v ω) :
    ((@filter Ω _ dE univ).card : ℚ) ≤ ∑ v ∈ S, (∑ ω : Ω, (f v ω).card : ℚ) := by
  suffices (@filter Ω _ dE univ).card ≤ ∑ v ∈ S, ∑ ω : Ω, (f v ω).card by
    exact (Nat.cast_le.mpr this).trans_eq (by simp only [Nat.cast_sum])
  rw [sum_comm, card_filter]; refine sum_le_sum fun ω _ => ?_
  split_ifs with he
  · obtain ⟨v, hv, p, hp⟩ := he
    exact (Nat.succ_le_of_lt (card_pos.mpr ⟨p, hp⟩)).trans
      (single_le_sum (f := fun v => (f v ω).card) (fun _ _ => Nat.zero_le _) hv)
  · exact Nat.zero_le _

private lemma p642_r01 {Ω α : Type*} [Fintype Ω] (row : ℕ → ℕ → Ω → Finset α)
    {k K V N : ℕ} {γ : ℚ} (hN : 1 ≤ N) (hΩ : 0 < Fintype.card Ω)
    (hbg : 8 * ∑ v ∈ Ico 2 V, (v : ℚ) ^ (k + 1) * K ^ v < N)
    (hrw : ∀ v d : ℕ, 2 ≤ v → (v : ℚ) ≤ γ * N → d ≤ v →
      (∑ ω : Ω, (row v d ω).card : ℚ) ≤ (v : ℚ) ^ k * K ^ v * ((v : ℚ) / N) ^ d * Fintype.card Ω) :
    (∑ ω : Ω, ∑ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), (row v 0 ω).card : ℚ) ≤
        (∑ v ∈ Ico 2 V, v ^ k * K ^ v : ℕ) * Fintype.card Ω ∧
      ∑ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), (∑ ω : Ω, (row v 1 ω).card : ℚ) <
        (1 / 8) * Fintype.card Ω := by
  have hNp : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  have hΩp : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr hΩ
  have hsub := filter_subset (fun v : ℕ => (v : ℚ) ≤ γ * N) (Ico 2 V)
  refine ⟨?_, ?_⟩
  · rw [sum_comm]; simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, sum_mul]
    refine (sum_le_sum fun v hv => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have hf := mem_filter.mp hv
    have h0 := hrw v 0 (mem_Ico.mp hf.1).1 hf.2 (Nat.zero_le _)
    rwa [pow_zero, mul_one] at h0
  · refine lt_of_le_of_lt ((sum_le_sum (g := fun v : ℕ =>
        (v : ℚ) ^ (k + 1) * K ^ v / N * Fintype.card Ω) fun v hv => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)) ?_
    · have hf := mem_filter.mp hv; have hv2 := (mem_Ico.mp hf.1).1
      exact (hrw v 1 hv2 hf.2 (by omega)).trans_eq (by rw [pow_one, pow_succ]; ring)
    · simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_lt_mul_of_pos_right
        (by rw [← div_eq_mul_inv, div_lt_iff₀ hNp]; linarith) hΩp

private lemma p642_rpick {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (row : ℕ → ℕ → Ω → Finset α) (dof : ℕ → ℕ) {k K V N : ℕ} {γ : ℚ}
    (hK : 1 ≤ K) (hV : 5 ≤ V) (hN : 1 ≤ N) (hγ0 : 0 < γ)
    (hγp : γ ≤ ((2 * (2 ^ k : ℚ) * K) ^ V)⁻¹)
    (hbg : 8 * ∑ v ∈ Ico 2 V, (v : ℚ) ^ (k + 1) * K ^ v < N)
    (hrw : ∀ v d : ℕ, 2 ≤ v → (v : ℚ) ≤ γ * N → d ≤ v →
      (∑ ω : Ω, (row v d ω).card : ℚ) ≤ (v : ℚ) ^ k * K ^ v * ((v : ℚ) / N) ^ d * Fintype.card Ω)
    (hdf : ∀ v, V ≤ v → v ≤ V * dof v ∧ dof v ≤ v) :
    ∃ ω : Ω, (∑ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), (row v 0 ω).card) ≤
        4 * ∑ v ∈ Ico 2 V, v ^ k * K ^ v ∧
      (∀ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), ∀ p, p ∉ row v 1 ω) ∧
      (∀ v ∈ Icc V (Nat.floor (γ * N)), ∀ p, p ∉ row v (dof v) ω) := by
  have h01 := p642_r01 row hN Fintype.card_pos hbg hrw
  have hμ : 1 ≤ ∑ v ∈ Ico 2 V, v ^ k * K ^ v :=
    le_trans (show 1 ≤ 2 ^ k * K ^ 2 from Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hK))
      (single_le_sum (f := fun v => v ^ k * K ^ v) (fun _ _ => Nat.zero_le _)
        (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have hNp : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  have hΩp : (0 : ℚ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : ∑ v ∈ Icc V (Nat.floor (γ * N)), (∑ ω : Ω, (row v (dof v) ω).card : ℚ) <
      (1 / 8) * Fintype.card Ω := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun v => ((1 / 2 : ℚ)) ^ v * Fintype.card Ω)
      fun v hv => ?_) ?_
    · have hvI := mem_Icc.mp hv
      have hvγ := (Nat.le_floor_iff (mul_nonneg hγ0.le hNp.le)).mp hvI.2
      obtain ⟨hmd, hdv⟩ := hdf v hvI.1
      exact (hrw v (dof v) (by omega) hvγ hdv).trans (mul_le_mul_of_nonneg_right
        (p642_rtail hK (by omega) hN (by omega) hγp hvγ hmd) hΩp.le)
    · rw [← sum_mul]; exact mul_lt_mul_of_pos_right (p642_gtail hV (by norm_num)) hΩp
  obtain ⟨ω, h0, h1, h2'⟩ := @p642_samp Ω _ _
    (fun ω => ∑ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), (row v 0 ω).card)
    (fun ω => ∃ v ∈ (Ico 2 V).filter (fun v : ℕ => (v : ℚ) ≤ γ * N), ∃ p, p ∈ row v 1 ω)
    (fun ω => ∃ v ∈ Icc V (Nat.floor (γ * N)), ∃ p, p ∈ row v (dof v) ω)
    (Classical.decPred _) (Classical.decPred _) _ hμ (by simpa only [Nat.cast_sum] using h01.1)
    (lt_of_le_of_lt (p642_rmk (fun v => row v 1) _ (Classical.decPred _)) h01.2)
    (lt_of_le_of_lt (p642_rmk (fun v => row v (dof v)) _ (Classical.decPred _)) h2)
  exact ⟨ω, h0, fun v hv p hp => h1 ⟨v, hv, p, hp⟩, fun v hv p hp => h2' ⟨v, hv, p, hp⟩⟩

private def dfsDec {V : Type*} [DecidableEq V] {Δ : ℕ} (nbr : V → Fin Δ → V) :
    List Bool → List (Fin Δ) → List V → Finset V → Finset V
  | [], _, _, acc => acc
  | true :: bs, i :: is, cur :: stk, acc =>
      dfsDec nbr bs is (nbr cur i :: cur :: stk) (insert (nbr cur i) acc)
  | false :: bs, is, _ :: stk, acc => dfsDec nbr bs is stk acc
  | _, _, _, acc => acc

open scoped Classical in
private noncomputable def cSet {V : Type*} (F : SimpleGraph V) (U : Finset V) :
    Finset (F.induce (U : Set V)).ConnectedComponent :=
  U.attach.image (F.induce (U : Set V)).connectedComponentMk

open scoped Classical in
private lemma mem_cS {V : Type*} (F : SimpleGraph V) (U : Finset V)
    (C : (F.induce (U : Set V)).ConnectedComponent) : C ∈ cSet F U := by
  obtain ⟨x, rfl⟩ := C.exists_rep; exact mem_image_of_mem _ (mem_attach U x)

open scoped Classical in
private noncomputable def cCnt {V : Type*} (F : SimpleGraph V) (U : Finset V) : ℕ := (cSet F U).card

open scoped Classical in
private lemma cCnt_pos {V : Type*} (F : SimpleGraph V) {U : Finset V} (h : U.Nonempty) :
    1 ≤ cCnt F U := by
  obtain ⟨x, hx⟩ := h
  exact card_pos.mpr ⟨_, mem_cS F U ((F.induce (U : Set V)).connectedComponentMk ⟨x, hx⟩)⟩

open scoped Classical in
private lemma cCnt_le {V : Type*} (F : SimpleGraph V) (U : Finset V) :
    cCnt F U ≤ U.card := card_image_le.trans card_attach.le

open scoped Classical in
private noncomputable def cV {V : Type*} (F : SimpleGraph V) (U : Finset V)
    (C : (F.induce (U : Set V)).ConnectedComponent) : Finset V :=
  (U.attach.filter fun x => (F.induce (U : Set V)).connectedComponentMk x = C).map
    ⟨Subtype.val, Subtype.val_injective⟩

open scoped Classical in
private lemma mem_cV {V : Type*} (F : SimpleGraph V) (U : Finset V)
    (C : (F.induce (U : Set V)).ConnectedComponent) (x : V) :
    x ∈ cV F U C ↔
      ∃ hx : x ∈ U, (F.induce (U : Set V)).connectedComponentMk ⟨x, hx⟩ = C := by
  simp [cV]

open scoped Classical in
private lemma cV_dj {V : Type*} (F : SimpleGraph V) (U : Finset V)
    {C₁ C₂ : (F.induce (U : Set V)).ConnectedComponent} (h : C₁ ≠ C₂) :
    Disjoint (cV F U C₁) (cV F U C₂) :=
  disjoint_left.mpr fun x h1 h2 =>
    h (((mem_cV F U C₁ x).mp h1).2.symm.trans ((mem_cV F U C₂ x).mp h2).2)

open scoped Classical in
private lemma biU_cV {V : Type*} (F : SimpleGraph V) (U : Finset V) :
    (cSet F U).biUnion (cV F U) = U := by
  ext x; simp only [mem_biUnion, mem_cV]
  exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨_, mem_cS F U _, hx, rfl⟩⟩

private lemma p642_reach {V : Type*} (F : SimpleGraph V) {U W : Finset V}
    (P : U → Prop) (hPW : ∀ z : U, P z → z.1 ∈ W)
    (hst : ∀ {a b : U}, (F.induce (U : Set V)).Adj a b → P a → P b) :
    ∀ {p q : U}, (F.induce (U : Set V)).Walk p q → P p →
      ∀ (hp : p.1 ∈ W) (hq : q.1 ∈ W), (F.induce (W : Set V)).Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩
  | _, _, .nil, _, hp, _ => Reachable.refl (⟨_, hp⟩ : W)
  | _, _, .cons hadj rest, hP, hp, hq =>
      have hPs := hst hadj hP
      ((show (F.induce (W : Set V)).Adj ⟨_, hp⟩ ⟨_, hPW _ hPs⟩ from hadj).reachable).trans
        (p642_reach F P hPW hst rest hPs (hPW _ hPs) hq)

open scoped Classical in
private lemma cV_cn {V : Type*} (F : SimpleGraph V) (U : Finset V)
    (C : (F.induce (U : Set V)).ConnectedComponent) :
    (cV F U C).Nonempty ∧ (F.induce (cV F U C : Set V)).Connected := by
  obtain ⟨⟨x₀, hx₀⟩, rfl⟩ := C.exists_rep
  let C₀ := (F.induce (U : Set V)).connectedComponentMk ⟨x₀, hx₀⟩
  have hm : x₀ ∈ cV F U C₀ := (mem_cV F U C₀ x₀).mpr ⟨hx₀, rfl⟩
  refine ⟨⟨x₀, hm⟩, { nonempty := ⟨⟨x₀, hm⟩⟩, preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_ }⟩
  obtain ⟨haU, haC⟩ := (mem_cV F U C₀ a).mp ha
  obtain ⟨hbU, hbC⟩ := (mem_cV F U C₀ b).mp hb
  obtain ⟨w⟩ := ConnectedComponent.exact (haC.trans hbC.symm)
  exact p642_reach F (fun z => (F.induce (U : Set V)).connectedComponentMk z = C₀)
    (fun z hz => (mem_cV F U C₀ z.1).mpr ⟨z.2, hz⟩)
    (fun hadj h => (ConnectedComponent.sound ⟨.cons hadj .nil⟩).symm.trans h)
    w haC ha hb

open scoped Classical in
private lemma p642_cconn {V : Type*} [Fintype V] (F : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdg : ∀ x : V, F.degree x ≤ Δ) (v₀ : V) (u : ℕ) (hu : 1 ≤ u) :
    (univ.filter fun U : Finset V =>
      U.card = u ∧ v₀ ∈ U ∧ (F.induce (U : Set V)).Connected).card ≤ (4 * Δ) ^ u := by
  have hnbr : ∀ x : V, ∃ f : Fin Δ → V, ∀ y : V, F.Adj x y → ∃ i : Fin Δ, f i = y := fun x => by
    have hc : (F.neighborFinset x).card ≤ Δ := by
      simpa [card_neighborFinset_eq_degree] using hdg x
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe (F.neighborFinset x))
    refine ⟨fun i => if h : i.1 < (F.neighborFinset x).card then (e.symm ⟨i.1, h⟩).1 else x,
      fun y hy => ?_⟩
    let ys : F.neighborFinset x := ⟨y, (F.mem_neighborFinset x y).mpr hy⟩
    exact ⟨⟨(e ys).1, (e ys).2.trans_le hc⟩, by
      simp only [(e ys).2, ↓reduceDIte]; exact congrArg Subtype.val (e.symm_apply_apply ys)⟩
  choose nbr hnS using hnbr
  have enc : ∀ (n : ℕ) (U : Finset V) (r : V), U.card = n → r ∈ U →
      (F.induce (U : Set V)).Connected → ∃ (bs : List Bool) (is : List (Fin Δ)),
        bs.length = 2 * (n - 1) ∧ is.length = n - 1 ∧ ∀ bs' is' stk acc, r ∈ acc →
          dfsDec nbr (bs ++ bs') (is ++ is') (r :: stk) acc =
            dfsDec nbr bs' is' (r :: stk) (acc ∪ U) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro U r hUc hrU hcn
        rcases le_or_gt n 1 with hn1 | _
        · have hU : U = {r} := eq_singleton_iff_unique_mem.mpr
            ⟨hrU, fun _ hx => card_le_one_iff.mp (hUc ▸ hn1) hx hrU⟩
          exact ⟨[], [], by simp; omega, by simp; omega, fun _ _ _ acc hr => by
            rw [hU, union_eq_left.mpr (singleton_subset_iff.mpr hr)]; rfl⟩
        · let U' := U.erase r
          have hst : ∀ C : (F.induce (U' : Set V)).ConnectedComponent,
              ∃ (bs : List Bool) (is : List (Fin Δ)),
                bs.length = 2 * (cV F U' C).card ∧ is.length = (cV F U' C).card ∧
                ∀ bs' is' stk acc, dfsDec nbr (bs ++ bs') (is ++ is') (r :: stk) acc =
                  dfsDec nbr bs' is' (r :: stk) (acc ∪ cV F U' C) := fun C => by
            obtain ⟨⟨y, hyC⟩, hCc⟩ := cV_cn F U' C
            obtain ⟨w⟩ := hcn.preconnected ⟨r, hrU⟩
              ⟨y, mem_of_mem_erase ((mem_cV F U' C y).mp hyC).1⟩
            have wAdj : ∀ {p q : U}, (F.induce (U : Set V)).Walk p q →
                p.1 ∉ cV F U' C → q.1 ∈ cV F U' C →
                ∃ z ∈ cV F U' C, F.Adj r z := by
              intro p q rw; induction rw with
              | nil => exact fun hn hq => absurd hq hn
              | @cons p s _ ha _ ihw =>
                  intro hn hq; by_cases hs : s.1 ∈ cV F U' C
                  · by_cases hpr : p.1 = r
                    · exact ⟨s.1, hs, hpr ▸ ha⟩
                    · obtain ⟨hsU, hsE⟩ := (mem_cV F U' C s.1).mp hs
                      have ha' : (F.induce (U' : Set V)).Adj
                        ⟨p.1, mem_erase.mpr ⟨hpr, p.2⟩⟩ ⟨s.1, hsU⟩ := ha
                      exact absurd ((mem_cV F U' C p.1).mpr ⟨_,
                        (ConnectedComponent.sound ⟨.cons ha' .nil⟩).trans hsE⟩) hn
                  · exact ihw hs hq
            obtain ⟨z, hzC, hrz⟩ := wAdj w
              (fun h => notMem_erase r U ((mem_cV F U' C r).mp h).1) hyC
            obtain ⟨idx, hidx⟩ := hnS r z hrz
            have hlt : (cV F U' C).card < n := (card_le_card fun _ h =>
              ((mem_cV F U' C _).mp h).1).trans_lt
                (by rw [card_erase_of_mem hrU, hUc]; omega)
            have hpos := card_pos.mpr ⟨z, hzC⟩
            obtain ⟨b₀, i₀, hb₀, hi₀, hd₀⟩ := ih _ hlt _ z rfl hzC hCc
            refine ⟨true :: (b₀ ++ [false]), idx :: i₀, by simp [hb₀]; omega,
              by simp [hi₀]; omega, fun bs' is' stk acc => ?_⟩
            rw [show (true :: (b₀ ++ [false])) ++ bs' = true :: (b₀ ++ (false :: bs')) by simp,
              List.cons_append, dfsDec, hidx,
              hd₀ (false :: bs') is' (r :: stk) (insert z acc) (mem_insert_self z acc), dfsDec,
              insert_eq, union_assoc, union_left_comm {z},
              union_eq_right.mpr (singleton_subset_iff.mpr hzC)]
          choose cbs cis hcbs hcis hcdec using hst
          have fC : ∀ L : List (F.induce (U' : Set V)).ConnectedComponent,
              ∃ bs is, bs.length = 2 * (L.map fun C => (cV F U' C).card).sum ∧
                is.length = (L.map fun C => (cV F U' C).card).sum ∧ ∀ bs' is' stk acc,
                  dfsDec nbr (bs ++ bs') (is ++ is') (r :: stk) acc =
                    dfsDec nbr bs' is' (r :: stk) (acc ∪ L.toFinset.biUnion (cV F U')) := by
            intro L; induction L with
            | nil => exact ⟨[], [], by simp, by simp, fun _ _ _ _ => by simp⟩
            | cons C L ihL =>
                obtain ⟨bL, iL, hbL, hiL, hdL⟩ := ihL
                refine ⟨cbs C ++ bL, cis C ++ iL, by simp [hcbs C, hbL, Nat.mul_add],
                  by simp [hcis C, hiL], fun bs' is' stk acc => ?_⟩
                simp only [List.append_assoc, hcdec C, hdL, List.toFinset_cons, biUnion_insert,
                  union_assoc]
          let cs := (cSet F U').toList
          obtain ⟨bs, is, hbs, his, hdec⟩ := fC cs
          have hsm' : (cs.map fun C => (cV F U' C).card).sum = n - 1 := by
            have hm : (cs.map fun C => (cV F U' C).card).sum =
                ∑ C ∈ cSet F U', (cV F U' C).card := by
              rw [← Multiset.sum_coe, ← Multiset.map_coe, coe_toList]; rfl
            rw [hm, ← card_biUnion fun _ _ _ _ h => cV_dj F U' h,
              biU_cV, card_erase_of_mem hrU, hUc]
          refine ⟨bs, is, hbs.trans (by rw [hsm']), his.trans (by rw [hsm']),
            fun bs' is' stk acc hr => ?_⟩
          rw [hdec, show cs.toFinset = cSet F U' by ext; simp [cs], biU_cV]
          exact congrArg (dfsDec nbr bs' is' (r :: stk))
            (by ext x; by_cases hx : x = r <;> simp [U', hx, hr])
  let Cd := (Fin (2 * (u - 1)) → Bool) × (Fin (u - 1) → Fin Δ)
  have hsb : (univ.filter fun U : Finset V =>
      U.card = u ∧ v₀ ∈ U ∧ (F.induce (U : Set V)).Connected) ⊆
      (univ : Finset Cd).image fun p => dfsDec nbr (.ofFn p.1) (.ofFn p.2) [v₀] {v₀} := by
    intro U hU; obtain ⟨hUc, hv₀, hcn⟩ := (mem_filter.mp hU).2
    obtain ⟨bs, is, hbs, his, hdec⟩ := enc u U v₀ hUc hv₀ hcn
    let p : Cd := (fun i => bs.get (i.cast hbs.symm), fun i => is.get (i.cast his.symm))
    have hp1 : List.ofFn p.1 = bs := List.ext_getElem (by simp [hbs]) fun _ _ _ => by simp [p]
    have hp2 : List.ofFn p.2 = is := List.ext_getElem (by simp [his]) fun _ _ _ => by simp [p]
    have h0 := hdec [] [] [] {v₀} (mem_singleton_self v₀)
    simp only [List.append_nil, dfsDec] at h0
    exact mem_image.mpr ⟨p, mem_univ p, by
      simp [hp1, hp2, h0, union_eq_right.mpr (singleton_subset_iff.mpr hv₀)]⟩
  have _ := hΔ; have _ := hu
  refine (card_le_card hsb).trans (card_image_le.trans ?_)
  calc (univ : Finset Cd).card = 2 ^ (2 * (u - 1)) * Δ ^ (u - 1) := by simp [Cd]
    _ = (4 * Δ) ^ (u - 1) := by rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ (4 * Δ) ^ u := Nat.pow_le_pow_right (by omega) (by omega)

open scoped Classical in
private lemma cC_sd {V : Type*} (F : SimpleGraph V) (W : Finset V)
    (C₀ : (F.induce (W : Set V)).ConnectedComponent) :
    cCnt F (W \ cV F W C₀) + 1 = cCnt F W := by
  let W' := W \ cV F W C₀
  let inc : F.induce (W' : Set V) →g F.induce (W : Set V) :=
    ⟨fun z => ⟨z.1, (mem_sdiff.mp z.2).1⟩, id⟩
  have hbj : (cSet F W').card = ((cSet F W).erase C₀).card :=
    card_bij (fun c _ => c.lift (fun x => (F.induce (W : Set V)).connectedComponentMk (inc x))
        fun _ _ w _ => ConnectedComponent.sound ⟨w.map inc⟩)
      (fun c _ => by
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp x.2).2
          ((mem_cV F W C₀ x.1).mpr ⟨(inc x).2, h⟩), mem_cS F W _⟩)
      (fun c₁ _ c₂ _ he => by
        obtain ⟨x, rfl⟩ := c₁.exists_rep; obtain ⟨y, rfl⟩ := c₂.exists_rep
        obtain ⟨w⟩ := ConnectedComponent.exact he
        exact ConnectedComponent.sound <| p642_reach F
          (fun z => (F.induce (W : Set V)).connectedComponentMk z ≠ C₀)
          (fun z hz => mem_sdiff.mpr ⟨z.2, fun h => hz ((mem_cV F W C₀ z.1).mp h).2⟩)
          (fun ha hp hs => hp ((ConnectedComponent.sound ⟨.cons ha .nil⟩).trans hs))
          w (fun h => (mem_sdiff.mp x.2).2 ((mem_cV F W C₀ x.1).mpr ⟨(inc x).2, h⟩)) x.2 y.2)
      (fun C hC => by
        obtain ⟨⟨x, hxW⟩, rfl⟩ := C.exists_rep
        exact ⟨(F.induce (W' : Set V)).connectedComponentMk ⟨x, mem_sdiff.mpr ⟨hxW, fun h =>
          (mem_erase.mp hC).1 ((mem_cV F W C₀ x).mp h).2⟩⟩, mem_cS F W' _, rfl⟩)
  change (cSet F W').card + 1 = (cSet F W).card
  rw [hbj, card_erase_add_one (mem_cS F W C₀)]

open scoped Classical in
private lemma p642_ccomp {V : Type*} [Fintype V] (F : SimpleGraph V) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdg : ∀ x : V, F.degree x ≤ Δ) {c v : ℕ} (hc : 1 ≤ c) (hcv : c ≤ v) :
    (univ.filter fun W : Finset V => W.card = v ∧ cCnt F W = c).card ≤
      (Fintype.card V).choose c * (8 * Δ) ^ v := by
  let N := Fintype.card V; let idx := Fintype.equivFin V
  have h2s : ∀ m : ℕ, ∑ j ∈ range m, 2 ^ j ≤ 2 ^ m := fun m => by
    induction m with | zero => simp | succ m ih => rw [sum_range_succ, pow_succ]; omega
  have hmn : ∀ c', 1 ≤ c' → ∀ v' k, c' ≤ v' → k ≤ N →
      (univ.filter fun W : Finset V =>
        W.card = v' ∧ cCnt F W = c' ∧ ∀ x ∈ W, k ≤ (idx x).1).card ≤
        (N - k).choose c' * (2 ^ (v' - 1) * (4 * Δ) ^ v') := by
    intro c' hc'; induction c' with
    | zero => exact absurd hc' (by omega)
    | succ c₀ ih =>
        intro v' k hcv' hkN
        rcases eq_or_ne c₀ 0 with rfl | hc₀
        · refine (card_le_card (t := (Ico k N).biUnion fun r => univ.filter fun W : Finset V =>
              ∃ hr : r < N, W.card = v' ∧ idx.symm ⟨r, hr⟩ ∈ W ∧ (F.induce (W : Set V)).Connected)
            fun W hW => ?_).trans (card_biUnion_le.trans ?_)
          · obtain ⟨hWc, hWcc, hWk⟩ := (mem_filter.mp hW).2
            obtain ⟨x, hxW⟩ := card_pos.mp (by omega : 0 < W.card)
            exact mem_biUnion.mpr ⟨(idx x).1, mem_Ico.mpr ⟨hWk x hxW, (idx x).2⟩,
              mem_filter.mpr ⟨mem_univ W, (idx x).2, hWc, by simpa using hxW,
                { nonempty := ⟨⟨x, hxW⟩⟩, preconnected := fun _ _ =>
                    ConnectedComponent.exact (card_le_one_iff.mp hWcc.le
                      (mem_cS F W _) (mem_cS F W _)) }⟩⟩
          · refine (sum_le_sum (g := fun _ => (4 * Δ) ^ v') fun r hr => ?_).trans ?_
            · have hrN := (mem_Ico.mp hr).2
              simpa [hrN] using p642_cconn F hΔ hdg (idx.symm ⟨r, hrN⟩) v'
                (by omega)
            · rw [sum_const, Nat.card_Ico, smul_eq_mul,
                show (N - k).choose (0 + 1) = N - k from Nat.choose_one_right _]
              exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
        · refine (card_le_card (t := (Ico k N).biUnion fun r => (Icc 1 (v' - c₀)).biUnion fun u =>
              ((univ.filter fun U : Finset V =>
                  ∃ hr : r < N, U.card = u ∧ idx.symm ⟨r, hr⟩ ∈ U ∧
                    (F.induce (U : Set V)).Connected) ×ˢ
                (univ.filter fun W' : Finset V => W'.card = v' - u ∧ cCnt F W' = c₀ ∧
                  ∀ x ∈ W', r + 1 ≤ (idx x).1)).image fun p => p.1 ∪ p.2) fun W hW => ?_).trans
            (card_biUnion_le.trans ?_)
          · obtain ⟨hWc, hWcc, hWk⟩ := (mem_filter.mp hW).2
            have hne := (card_pos.mp (by omega : 0 < W.card)).image idx
            let rf := (W.image idx).min' hne
            have hrW : idx.symm rf ∈ W := by
              obtain ⟨x, hx, he⟩ := mem_image.mp (min'_mem _ hne)
              change idx.symm ((W.image idx).min' hne) ∈ W; rwa [← he, idx.symm_apply_apply]
            let C₀ := (F.induce (W : Set V)).connectedComponentMk ⟨idx.symm rf, hrW⟩
            let U := cV F W C₀; let W' := W \ U
            have hUW : U ⊆ W := fun _ h => ((mem_cV F W C₀ _).mp h).1
            have hrU : idx.symm rf ∈ U := (mem_cV F W C₀ _).mpr ⟨hrW, rfl⟩
            have hW'cc : cCnt F W' = c₀ := by
              have := cC_sd F W C₀; dsimp only [W', U]; omega
            have hW'c : W'.card = v' - U.card := by rw [card_sdiff_of_subset hUW, hWc]
            have := hW'cc ▸ cCnt_le F W'
            exact mem_biUnion.mpr ⟨rf.1, mem_Ico.mpr ⟨by simpa using hWk _ hrW, rf.2⟩,
              mem_biUnion.mpr ⟨U.card, mem_Icc.mpr ⟨card_pos.mpr ⟨_, hrU⟩, by omega⟩,
                mem_image.mpr ⟨(U, W'), mem_product.mpr
                  ⟨mem_filter.mpr ⟨mem_univ U, rf.2, rfl, hrU, (cV_cn F W C₀).2⟩,
                   mem_filter.mpr ⟨mem_univ W', hW'c, hW'cc, fun x hx => Nat.succ_le_of_lt <|
                     lt_of_le_of_ne (min'_le _ _ (mem_image_of_mem idx (mem_sdiff.mp hx).1))
                       (Fin.val_ne_of_ne fun he => (mem_sdiff.mp hx).2 <|
                         (show x = idx.symm rf by rw [he]; simp) ▸ hrU)⟩⟩,
                  union_sdiff_of_subset hUW⟩⟩⟩
          · have htp : ∑ u ∈ Icc 1 (v' - c₀), 2 ^ (v' - u - 1) ≤ 2 ^ (v' - 1) := by
              have hi : Set.InjOn (fun u => v' - u - 1) (Icc 1 (v' - c₀)) := fun _ ha _ hb h => by
                dsimp only at h; have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega
              rw [← sum_image hi]
              exact (sum_le_sum_of_subset fun _ hj => by
                obtain ⟨_, hu, rfl⟩ := mem_image.mp hj; have := mem_Icc.mp hu
                exact mem_range.mpr (by omega)).trans (h2s _)
            have hcs : ∑ r ∈ Ico k N, (N - (r + 1)).choose c₀ = (N - k).choose (c₀ + 1) := by
              rw [← p642_sch c₀ (N - k)]
              exact sum_bij (fun r _ => N - (r + 1))
                (fun _ hr => mem_range.mpr (by have := mem_Ico.mp hr; omega))
                (fun _ ha _ hb _ => by have := mem_Ico.mp ha; have := mem_Ico.mp hb; omega)
                (fun j hj => by
                  have := mem_range.mp hj; exact ⟨N - 1 - j, mem_Ico.mpr (by omega), by omega⟩)
                (fun _ _ => rfl)
            refine (sum_le_sum (g := fun r => (N - (r + 1)).choose c₀ *
                (2 ^ (v' - 1) * (4 * Δ) ^ v')) fun r hr => card_biUnion_le.trans ?_).trans
              (by rw [← sum_mul, hcs])
            have hrN := (mem_Ico.mp hr).2
            calc _ ≤ ∑ u ∈ Icc 1 (v' - c₀), (4 * Δ) ^ u *
                  ((N - (r + 1)).choose c₀ * (2 ^ (v' - u - 1) * (4 * Δ) ^ (v' - u))) :=
                  sum_le_sum fun u hu => card_image_le.trans <| by
                    rw [card_product]; refine Nat.mul_le_mul ?_
                      (ih (by omega) (v' - u) (r + 1) (by have := mem_Icc.mp hu; omega) (by omega))
                    simpa [hrN] using p642_cconn F hΔ hdg (idx.symm ⟨r, hrN⟩) u
                      (mem_Icc.mp hu).1
              _ = (N - (r + 1)).choose c₀ * (4 * Δ) ^ v' *
                    ∑ u ∈ Icc 1 (v' - c₀), 2 ^ (v' - u - 1) := by
                  rw [mul_sum]; refine sum_congr rfl fun u hu => ?_
                  have hp : (4 * Δ) ^ u * (4 * Δ) ^ (v' - u) = (4 * Δ) ^ v' := by
                    rw [← pow_add, Nat.add_sub_of_le (by have := mem_Icc.mp hu; omega)]
                  rw [← hp]; ring
              _ ≤ (N - (r + 1)).choose c₀ * (4 * Δ) ^ v' * 2 ^ (v' - 1) := Nat.mul_le_mul_left _ htp
              _ = _ := by ring
  have h0 := hmn c hc v 0 hcv (Nat.zero_le N)
  simp only [Nat.zero_le, implies_true, and_true, Nat.sub_zero] at h0
  exact h0.trans <| Nat.mul_le_mul_left _ <|
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le v 1))).trans
      (by rw [← mul_pow, show 2 * (4 * Δ) = 8 * Δ by ring])

open scoped Classical in
private lemma p642_esp {V : Type*} {F : SimpleGraph V} {τ ε : ℚ}
    (hsp : IsTreeSparse F τ ε) (hε : 0 ≤ ε) (W : Finset V) (hW : (W.card : ℚ) ≤ τ) :
    inducedEdgeCount F W ≤ W.card - cCnt F W + Nat.floor (ε * W.card) := by
  have hcd : ∑ C ∈ cSet F W, (cV F W C).card = W.card := by
    rw [← card_biUnion fun _ _ _ _ h => cV_dj F W h, biU_cV]
  have hsb : (F.induce (W : Set V)).edgeFinset ⊆ (cSet F W).biUnion fun C =>
      (F.induce (cV F W C : Set V)).edgeFinset.image
        (Sym2.map fun x => ⟨x.1, ((mem_cV F W C x.1).mp x.2).1⟩) := fun e he => by
    induction e using Sym2.ind with
    | _ a b =>
        have ha : (F.induce (W : Set V)).Adj a b := mem_edgeFinset.mp he
        let C := (F.induce (W : Set V)).connectedComponentMk a
        exact mem_biUnion.mpr ⟨C, mem_cS F W C, mem_image.mpr
          ⟨s(⟨a.1, (mem_cV F W C a.1).mpr ⟨a.2, rfl⟩⟩, ⟨b.1, (mem_cV F W C b.1).mpr
            ⟨b.2, (ConnectedComponent.sound ⟨.cons ha .nil⟩).symm⟩⟩), mem_edgeFinset.mpr ha, rfl⟩⟩
  have h1 : ∑ C ∈ cSet F W, ((cV F W C).card - 1) + cCnt F W = W.card := by
    rw [show cCnt F W = ∑ _ ∈ cSet F W, 1 by simp [cCnt], ← sum_add_distrib,
      sum_congr rfl fun C _ => Nat.sub_add_cancel (card_pos.mpr (cV_cn F W C).1), hcd]
  have hfl : ∑ C ∈ cSet F W, Nat.floor (ε * (cV F W C).card) ≤ Nat.floor (ε * W.card) :=
    Nat.le_floor <| by
      rw [Nat.cast_sum, ← hcd, Nat.cast_sum, mul_sum]
      exact sum_le_sum fun _ _ => Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg _))
  have hle := (card_le_card hsb).trans <| card_biUnion_le.trans <|
    sum_le_sum (g := fun C => (cV F W C).card - 1 + Nat.floor (ε * (cV F W C).card))
      fun C _ => card_image_le.trans <| by
        obtain ⟨hne, hcn⟩ := cV_cn F W C
        exact hsp _ hne (le_trans (by exact_mod_cast card_le_card fun _ h =>
          ((mem_cV F W C _).mp h).1) hW) hcn
  rw [sum_add_distrib] at hle; change (F.induce (W : Set V)).edgeFinset.card ≤ _; omega

end

private def attachGraph {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (Z₀ : Finset V₁) {B₀ : Finset V₂} (π : Z₀ ≃ B₀) : SimpleGraph (V₁ ⊕ V₂) where
  Adj u v :=
    match u, v with
    | Sum.inl x₁, Sum.inl x₂ => H₁.Adj x₁ x₂
    | Sum.inr y₁, Sum.inr y₂ => H₂.Adj y₁ y₂
    | Sum.inl x, Sum.inr y => ∃ hx : x ∈ Z₀, (π ⟨x, hx⟩ : V₂) = y
    | Sum.inr y, Sum.inl x => ∃ hx : x ∈ Z₀, (π ⟨x, hx⟩ : V₂) = y
  symm := ⟨fun u v h =>
    match u, v with
    | Sum.inl _, Sum.inl _ => (H₁.adj_comm _ _).mp h
    | Sum.inr _, Sum.inr _ => (H₂.adj_comm _ _).mp h
    | Sum.inl _, Sum.inr _ => h
    | Sum.inr _, Sum.inl _ => h⟩
  loopless := ⟨fun u h =>
    match u with
    | Sum.inl _ => H₁.loopless.irrefl _ h
    | Sum.inr _ => H₂.loopless.irrefl _ h⟩

section

open Finset SimpleGraph

open scoped Classical in
private lemma p642_eemp {V : Type*} (F : SimpleGraph V) :
    inducedEdgeCount F ∅ = 0 := by
  rw [inducedEdgeCount, card_eq_zero, eq_empty_iff_forall_notMem]
  exact fun e _ => Sym2.ind (fun x _ => notMem_empty x.1 x.2) e

open scoped Classical in
private lemma p642_eatt {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (Z₀ : Finset V₁) {B₀ : Finset V₂} (π : Z₀ ≃ B₀)
    (W₁ : Finset V₁) (W₂ : Finset V₂) :
    inducedEdgeCount (attachGraph H₁ H₂ Z₀ π) (sumFinset W₁ W₂) ≤
      inducedEdgeCount H₁ W₁ + inducedEdgeCount H₂ W₂ +
        ((Z₀.attach.filter fun z => z.1 ∈ W₁).filter fun z => (π z).1 ∈ W₂).card := by
  let W := sumFinset W₁ W₂
  have inL : ∀ {x}, x ∈ W₁ → Sum.inl x ∈ W := fun h => mem_union_left _ (mem_map.mpr ⟨_, h, rfl⟩)
  have inR : ∀ {y}, y ∈ W₂ → Sum.inr y ∈ W := fun h => mem_union_right _ (mem_map.mpr ⟨_, h, rfl⟩)
  let E₁ := (H₁.induce (W₁ : Set V₁)).edgeFinset.image (Sym2.map fun x : W₁ => (⟨_, inL x.2⟩ : W))
  let E₂ := (H₂.induce (W₂ : Set V₂)).edgeFinset.image (Sym2.map fun y : W₂ => (⟨_, inR y.2⟩ : W))
  let Mf := (Z₀.attach.filter fun z => z.1 ∈ W₁).filter fun z => (π z).1 ∈ W₂
  let E₃ := Mf.attach.image fun ⟨z, hz⟩ =>
    s((⟨_, inL (mem_filter.mp (mem_filter.mp hz).1).2⟩ : W), ⟨_, inR (mem_filter.mp hz).2⟩)
  have hsb : ((attachGraph H₁ H₂ Z₀ π).induce (W : Set _)).edgeFinset ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro e he; induction e using Sym2.ind with
    | _ u v =>
        have ha : (attachGraph H₁ H₂ Z₀ π).Adj u.1 v.1 := mem_edgeFinset.mp he
        obtain ⟨u, hu⟩ := u; obtain ⟨v, hv⟩ := v
        cases u <;> cases v
        · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
            ⟨s(⟨_, by simpa [W, sumFinset] using hu⟩, ⟨_, by simpa [W, sumFinset] using hv⟩),
             mem_edgeFinset.mpr ha, rfl⟩))
        · obtain ⟨hz, hπ⟩ := ha
          exact mem_union_right _ (mem_image.mpr ⟨⟨⟨_, hz⟩, by
            simp [Mf, hπ, show _ ∈ W₁ by simpa [W, sumFinset] using hu,
              show _ ∈ W₂ by simpa [W, sumFinset] using hv]⟩, mem_attach _ _, by simp [hπ]⟩)
        · obtain ⟨hz, hπ⟩ := ha
          exact mem_union_right _ (mem_image.mpr ⟨⟨⟨_, hz⟩, by
            simp [Mf, hπ, show _ ∈ W₁ by simpa [W, sumFinset] using hv,
              show _ ∈ W₂ by simpa [W, sumFinset] using hu]⟩, mem_attach _ _,
            by rw [Sym2.eq_swap]; simp [hπ]⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
            ⟨s(⟨_, by simpa [W, sumFinset] using hu⟩, ⟨_, by simpa [W, sumFinset] using hv⟩),
             mem_edgeFinset.mpr ha, rfl⟩))
  exact ((card_le_card hsb).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))).trans
    (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le)
      (card_image_le.trans card_attach.le))

private lemma p642_ceil {k : ℕ} {q : ℚ} (h : (k : ℚ) ≤ q) : k ≤ Nat.ceil q := by
  exact_mod_cast h.trans (Nat.le_ceil q)

open scoped Classical in
private lemma p642_mrow {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {Δ A M₀ v d : ℕ} (hΔ : 2 ≤ Δ) (hA : 1 ≤ A)
    (hM₀ : 1 ≤ M₀) (hv2 : 2 ≤ v) (hvM : 2 * v ≤ M₀) (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (Z₀ : Finset V₁) (B₀ : Finset V₂) (hZ₀ : Z₀.card = M₀) (hB₀ : B₀.card = M₀)
    (hV : Fintype.card V₁ + Fintype.card V₂ ≤ A * M₀)
    (hd₁ : ∀ x, H₁.degree x ≤ Δ) (hd₂ : ∀ y, H₂.degree y ≤ Δ) :
    (∑ π : Z₀ ≃ B₀, ((univ : Finset (Finset V₁ × Finset V₂)).filter fun p =>
      p.1.card + p.2.card = v ∧ 1 ≤ p.1.card ∧ 1 ≤ p.2.card ∧
      cCnt H₁ p.1 + cCnt H₂ p.2 + d ≤
        ((Z₀.attach.filter fun z => z.1 ∈ p.1).filter fun z => (π z).1 ∈ p.2).card ∧
      ((Z₀.attach.filter fun z => z.1 ∈ p.1).filter fun z => (π z).1 ∈ p.2).card ≤
        min p.1.card p.2.card).card : ℚ) ≤
    (v : ℚ) ^ 4 * ((384 * A * Δ : ℕ) : ℚ) ^ v * (v / M₀) ^ d * Fintype.card (Z₀ ≃ B₀) := by
  rw [p642_efac (n := M₀) (by simp [hZ₀]) (by simp [hB₀])]
  let cr (π : Z₀ ≃ B₀) (W₁ : Finset V₁) (W₂ : Finset V₂) :=
    ((Z₀.attach.filter fun z => z.1 ∈ W₁).filter fun z => (π z).1 ∈ W₂).card
  let Ps (tr : ℕ × ℕ × ℕ) :=
    (univ.filter fun W₁ : Finset V₁ => W₁.card = tr.1 ∧ cCnt H₁ W₁ = tr.2.1) ×ˢ
    (univ.filter fun W₂ : Finset V₂ => W₂.card = v - tr.1 ∧ cCnt H₂ W₂ = tr.2.2)
  let Ts := (Ico 1 v ×ˢ (Ico 1 v ×ˢ Ico 1 v)).filter fun tr =>
    tr.2.1 ≤ tr.1 ∧ tr.2.2 ≤ v - tr.1 ∧ tr.2.1 + tr.2.2 + d ≤ min tr.1 (v - tr.1)
  have hfx : ∀ tr ∈ Ts, (∑ p ∈ Ps tr, (univ.filter fun π : Z₀ ≃ B₀ =>
      tr.2.1 + tr.2.2 + d ≤ cr π p.1 p.2).card : ℚ) ≤
      ((384 * A * Δ : ℕ) : ℚ) ^ v * (v / M₀) ^ d * M₀.factorial := by
    intro ⟨v₁, c₁, c₂⟩ htr
    simp only [Ts, Ps, mem_filter, mem_product, mem_Ico] at htr ⊢
    obtain ⟨⟨⟨_, hv₁v⟩, ⟨hc₁1, _⟩, ⟨hc₂1, _⟩⟩, hc₁v, hc₂v, htmin⟩ := htr
    let c := c₁ + c₂; let t := c + d
    have hpr : ∀ p : Finset V₁ × Finset V₂, p.1.card = v₁ → p.2.card = v - v₁ →
        ((univ.filter fun π : Z₀ ≃ B₀ => t ≤ cr π p.1 p.2).card : ℚ) ≤
          4 ^ v * (v / M₀) ^ t * M₀.factorial := fun ⟨W₁, W₂⟩ hW₁ hW₂ => by
      let U := Z₀.attach.filter fun z => z.1 ∈ W₁; let W := B₀.attach.filter fun b => b.1 ∈ W₂
      have hUc : U.card ≤ v₁ := hW₁ ▸ card_le_card_of_injOn Subtype.val
        (fun _ h => (mem_filter.mp h).2) fun _ _ _ _ => Subtype.ext
      have hWc : W.card ≤ v - v₁ := hW₂ ▸ card_le_card_of_injOn Subtype.val
        (fun _ h => (mem_filter.mp h).2) fun _ _ _ _ => Subtype.ext
      have hh := p642_ehit (N := M₀) (t := t) (by simp [hZ₀]) (by simp [hB₀])
        (by omega) U W
      have hce : ∀ π : Z₀ ≃ B₀, cr π W₁ W₂ = (U.filter fun z => π z ∈ W).card :=
        fun _ => congrArg card (by ext; simp [U, W])
      simp only [← hce] at hh
      have hp2 : U.card.choose t * W.card.choose t * 2 ^ t ≤ 4 ^ v :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
          (Nat.choose_le_two_pow _ _))).trans <| by
            rw [← pow_add, ← pow_add, show (4 : ℕ) ^ v = 2 ^ (2 * v) by rw [pow_mul]; norm_num]
            exact Nat.pow_le_pow_right (by omega) (by omega)
      have hnt : (univ.filter fun π : Z₀ ≃ B₀ => t ≤ cr π W₁ W₂).card * M₀ ^ t ≤
          4 ^ v * v ^ t * M₀.factorial :=
        calc _ ≤ U.card.choose t * (W.card.choose t * t.factorial) * (2 ^ t * M₀.factorial) := hh
          _ = U.card.choose t * W.card.choose t * 2 ^ t * t.factorial * M₀.factorial := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hp2
              (t.factorial_le_pow.trans (Nat.pow_le_pow_left (by omega) t)))
      rw [show (4 : ℚ) ^ v * (v / M₀) ^ t * M₀.factorial =
          (4 ^ v * (v : ℚ) ^ t * M₀.factorial) / M₀ ^ t by rw [div_pow]; ring,
        le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hM₀) t)]
      exact_mod_cast hnt
    have hcnt := Nat.mul_le_mul (p642_ccomp H₁ (by omega) hd₁ hc₁1 hc₁v)
      (p642_ccomp H₂ (by omega) hd₂ hc₂1 hc₂v)
    have hA1 : (1 : ℚ) ≤ A := by exact_mod_cast hA
    have hpq : (((Fintype.card V₁).choose c₁ * (Fintype.card V₂).choose c₂ : ℕ) : ℚ) ≤
        (3 * (A : ℚ)) ^ v * (M₀ / c) ^ c :=
      (show _ ≤ ((A * M₀).choose c : ℚ) by
          exact_mod_cast (p642_chmul ..).trans (Nat.choose_le_choose c hV)).trans <|
        (p642_chdiv (A * M₀) c (by omega)).trans <| by
          rw [Nat.cast_mul, ← mul_assoc, mul_div_assoc, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega))
            (by positivity)
    have hMne : (M₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsp : ((M₀ : ℚ) / c) ^ c * (v / M₀) ^ t = ((v : ℚ) / c) ^ c * (v / M₀) ^ d := by
      rw [show ((v : ℚ) / M₀) ^ t = (v / M₀) ^ c * (v / M₀) ^ d from pow_add _ c d,
        ← mul_assoc, ← mul_pow, show (M₀ : ℚ) / c * (v / M₀) = v / c by field_simp [hMne, hcne]]
    refine (sum_le_sum fun p hp => hpr p (mem_filter.mp (mem_product.mp hp).1).2.1
      (mem_filter.mp (mem_product.mp hp).2).2.1).trans ?_
    simp only [sum_const, card_product, nsmul_eq_mul]
    have hpr : (((Fintype.card V₁).choose c₁ * (8 * Δ) ^ v₁ *
        ((Fintype.card V₂).choose c₂ * (8 * Δ) ^ (v - v₁)) : ℕ) : ℚ) ≤
        (3 * (A : ℚ)) ^ v * (M₀ / c) ^ c * (8 * (Δ : ℚ)) ^ v := by
      rw [show (((Fintype.card V₁).choose c₁ * (8 * Δ) ^ v₁ *
          ((Fintype.card V₂).choose c₂ * (8 * Δ) ^ (v - v₁)) : ℕ) : ℚ) =
          (((Fintype.card V₁).choose c₁ * (Fintype.card V₂).choose c₂ : ℕ) : ℚ) *
            (8 * (Δ : ℚ)) ^ v by
        push_cast; rw [← (by rw [← pow_add, Nat.add_sub_of_le hv₁v.le] :
          (8 * (Δ : ℚ)) ^ v₁ * (8 * Δ) ^ (v - v₁) = (8 * Δ) ^ v)]; ring]
      exact mul_le_mul_of_nonneg_right hpq (by positivity)
    calc _ ≤ (3 * (A : ℚ)) ^ v * (M₀ / c) ^ c * (8 * (Δ : ℚ)) ^ v *
            (4 ^ v * (v / M₀) ^ t * M₀.factorial) := mul_le_mul_of_nonneg_right
            (le_trans (by exact_mod_cast hcnt) hpr) (by positivity)
      _ = (3 * (A : ℚ)) ^ v * (8 * (Δ : ℚ)) ^ v * 4 ^ v * ((v : ℚ) / c) ^ c *
            (v / M₀) ^ d * M₀.factorial :=
          (by ring : _ = (3 * (A : ℚ)) ^ v * (8 * Δ) ^ v * 4 ^ v *
            (((M₀ : ℚ) / c) ^ c * (v / M₀) ^ t) * M₀.factorial).trans (by rw [hsp]; ring)
      _ ≤ (3 * (A : ℚ)) ^ v * (8 * (Δ : ℚ)) ^ v * 4 ^ v * 4 ^ v *
            (v / M₀) ^ d * M₀.factorial := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (p642_div4 (by omega) (by omega))
              (by positivity)) (by positivity)) (by positivity)
      _ = _ := by
          rw [show ((384 * A * Δ : ℕ) : ℚ) = 3 * A * (8 * Δ) * 4 * 4 by push_cast; ring]
          simp only [mul_pow]
  have hdj : (Ts : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint Ps := fun _ _ _ _ hne =>
    disjoint_left.mpr fun _ ha hb => hne <| by
      simp only [Ps, mem_product, mem_filter, mem_univ, true_and] at ha hb
      exact Prod.ext (ha.1.1.symm.trans hb.1.1)
        (Prod.ext (ha.1.2.symm.trans hb.1.2) (ha.2.2.symm.trans hb.2.2))
  have hsw : ∑ π : Z₀ ≃ B₀, ((univ : Finset (Finset V₁ × Finset V₂)).filter fun p =>
      p.1.card + p.2.card = v ∧ 1 ≤ p.1.card ∧ 1 ≤ p.2.card ∧
      cCnt H₁ p.1 + cCnt H₂ p.2 + d ≤ cr π p.1 p.2 ∧
      cr π p.1 p.2 ≤ min p.1.card p.2.card).card ≤
      ∑ tr ∈ Ts, ∑ p ∈ Ps tr,
        (univ.filter fun π : Z₀ ≃ B₀ => tr.2.1 + tr.2.2 + d ≤ cr π p.1 p.2).card := by
    simp_rw [card_filter]; rw [sum_comm]; simp_rw [← card_filter]
    rw [← sum_subset (subset_univ (Ts.biUnion Ps)) fun p _ hp => by
      rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ ⟨hv, h1, h2, hlo, hhi⟩
      have hc1 := cCnt_pos H₁ (card_pos.mp h1); have hc2 := cCnt_pos H₂ (card_pos.mp h2)
      have hl1 := cCnt_le H₁ p.1; have hl2 := cCnt_le H₂ p.2; have := hlo.trans hhi
      exact hp (mem_biUnion.mpr ⟨(p.1.card, cCnt H₁ p.1, cCnt H₂ p.2),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨h1, by omega⟩, mem_product.mpr
          ⟨mem_Ico.mpr ⟨hc1, show cCnt H₁ p.1 < v by omega⟩,
           mem_Ico.mpr ⟨hc2, show cCnt H₂ p.2 < v by omega⟩⟩⟩,
          hl1, show cCnt H₂ p.2 ≤ v - p.1.card by omega,
          show cCnt H₁ p.1 + cCnt H₂ p.2 + d ≤ min p.1.card (v - p.1.card) by omega⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩,
          mem_filter.mpr ⟨mem_univ _, show p.2.card = v - p.1.card by omega, rfl⟩⟩⟩),
      sum_biUnion hdj]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ hp => card_le_card fun π hπ => by
      have := (mem_filter.mp (mem_product.mp hp).1).2.2
      have := (mem_filter.mp (mem_product.mp hp).2).2.2
      have := (mem_filter.mp hπ).2.2.2.2.1
      exact mem_filter.mpr ⟨mem_univ π, by omega⟩
  have htc : Ts.card ≤ v ^ 4 := (card_filter_le _ _).trans <| by
    simp only [card_product, Nat.card_Ico]
    refine (Nat.mul_le_mul (Nat.sub_le v 1)
      (Nat.mul_le_mul (Nat.sub_le v 1) (Nat.sub_le v 1))).trans ?_
    rw [show v ^ 4 = v * (v * (v * v)) by ring]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [← Nat.cast_sum]
  refine ((Nat.cast_le.mpr hsw).trans (by
    push_cast; exact sum_le_sum hfx)).trans ?_
  simp only [sum_const, nsmul_eq_mul]
  rw [mul_assoc ((v : ℚ) ^ 4), mul_assoc ((v : ℚ) ^ 4)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast htc) (by positivity)

open scoped Classical in
private theorem random_matching_params {Δ₁ Δ₂ A₁ A₂ : ℕ} {γ₁ γ₂ ε₁ ε₂ ε : ℚ}
    (hΔ₁ : 2 ≤ Δ₁) (hΔ₂ : 2 ≤ Δ₂) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1 / 2) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1 / 2)
    (hε₁0 : 0 ≤ ε₁) (hε₁ : ε₁ < ε) (hε₂0 : 0 ≤ ε₂) (hε₂ : ε₂ < ε) (hε : ε ≤ 1 / 32) :
    ∃ (D_cap M_star : ℕ) (γ_out : ℚ),
      1 ≤ M_star ∧ 0 < γ_out ∧ γ_out ≤ 1 / 2 ∧ γ_out ≤ γ₁ ∧ γ_out ≤ γ₂ ∧
      ∀ M₀ ≥ M_star,
        ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
          (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (Z₀ : Finset V₁) (B₀ : Finset V₂),
          Z₀.card = M₀ → B₀.card = M₀ →
          Fintype.card V₁ ≤ A₁ * M₀ → Fintype.card V₂ ≤ A₂ * M₀ →
          (∀ v, H₁.degree v ≤ Δ₁) → (∀ v, H₂.degree v ≤ Δ₂) →
          IsTreeSparse H₁ (γ₁ * (M₀ : ℚ)) ε₁ → IsTreeSparse H₂ (γ₂ * (M₀ : ℚ)) ε₂ →
          ∃ (π : Z₀ ≃ B₀) (D₀ : Finset V₂),
            D₀ ⊆ B₀ ∧ D₀.card ≤ D_cap ∧
            IsTreeSparse
              ((attachGraph H₁ H₂ Z₀ π).induce {u : V₁ ⊕ V₂ | ∀ y, u = Sum.inr y → y ∉ D₀})
              (γ_out * (M₀ : ℚ)) ε := by
  have _ := hΔ₂; have _ := hγ₁1; have _ := hγ₂1; have _ := hA₂
  let εb := max ε₁ ε₂; have hεb0 : 0 ≤ εb := le_max_of_le_left hε₁0
  let δ := ε - εb; have hδ0 : 0 < δ := sub_pos.mpr (max_lt hε₁ hε₂)
  let Δ := max Δ₁ Δ₂; let A := A₁ + A₂; let K₀ := 384 * A * Δ
  have hK₀ : 1 ≤ K₀ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  let Vs := Nat.ceil (4 / δ)
  have hVs : 5 ≤ Vs := p642_ceil (by rw [le_div_iff₀ hδ0]; linarith : (5 : ℚ) ≤ 4 / δ)
  let γo : ℚ := min (min γ₁ γ₂) (min (1 / 2) (((32 * (K₀ : ℚ)) ^ Vs)⁻¹))
  have hK₀p : (0 : ℚ) < K₀ := Nat.cast_pos.mpr hK₀
  have hγp : 0 < γo := lt_min (lt_min hγ₁0 hγ₂0) (lt_min (by norm_num) (by positivity))
  let Ms := max (2 * Vs) (8 * ∑ v ∈ Ico 2 Vs, v ^ 5 * K₀ ^ v + 1)
  refine ⟨4 * ∑ v ∈ Ico 2 Vs, v ^ 4 * K₀ ^ v, Ms, γo, by omega, hγp,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    fun M₀ hM₀ V₁ V₂ _ _ _ _ H₁ H₂ Z₀ B₀ hZ₀ hB₀ hV₁ hV₂ hd₁ hd₂ hsp₁ hsp₂ => ?_⟩
  have : Nonempty (Z₀ ≃ B₀) := ⟨Fintype.equivOfCardEq (by simp [hZ₀, hB₀])⟩
  let cr (π : Z₀ ≃ B₀) (W₁ : Finset V₁) (W₂ : Finset V₂) :=
    ((Z₀.attach.filter fun z => z.1 ∈ W₁).filter fun z => (π z).1 ∈ W₂).card
  let dof (v : ℕ) := Nat.floor (ε * v) - Nat.floor (εb * v)
  let row (v d : ℕ) (π : Z₀ ≃ B₀) := (univ : Finset (Finset V₁ × Finset V₂)).filter fun p =>
    p.1.card + p.2.card = v ∧ 1 ≤ p.1.card ∧ 1 ≤ p.2.card ∧
    cCnt H₁ p.1 + cCnt H₂ p.2 + d ≤ cr π p.1 p.2 ∧ cr π p.1 p.2 ≤ min p.1.card p.2.card
  have hbg : 8 * ∑ v ∈ Ico 2 Vs, (v : ℚ) ^ 5 * K₀ ^ v < M₀ := by
    have hq : ((8 * ∑ v ∈ Ico 2 Vs, v ^ 5 * K₀ ^ v + 1 : ℕ) : ℚ) ≤ M₀ := by
      exact_mod_cast (le_max_right _ _).trans hM₀
    push_cast at hq; linarith
  have hγ32 : γo ≤ ((2 * (2 ^ 4 : ℚ) * K₀) ^ Vs)⁻¹ := by
    rw [show (2 : ℚ) * 2 ^ 4 * K₀ = 32 * K₀ by ring]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := p642_rpick row dof (k := 4) (N := M₀) hK₀ hVs (by omega)
    hγp hγ32 hbg
    (fun v d hv2 hvγ _ => by
      have : (v : ℚ) ≤ (1 / 2) * M₀ := hvγ.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg M₀))
      exact p642_mrow (le_max_of_le_left hΔ₁) (by omega) (by omega) hv2
        (show 2 * v ≤ M₀ by exact_mod_cast (by linarith : 2 * (v : ℚ) ≤ M₀)) H₁ H₂ Z₀ B₀ hZ₀ hB₀
        ((Nat.add_le_add hV₁ hV₂).trans_eq (add_mul A₁ A₂ M₀).symm)
        (fun x => (hd₁ x).trans (le_max_left _ _)) (fun y => (hd₂ y).trans (le_max_right _ _)))
    (fun v hv => by
      have hδV : (4 : ℚ) ≤ δ * Vs := by
        have := Nat.le_ceil (4 / δ); rwa [div_le_iff₀ hδ0, mul_comm] at this
      have hδv : (4 : ℚ) ≤ δ * v :=
        hδV.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hδ0.le)
      have h1 := Nat.sub_one_lt_floor (ε * v)
      have h2 := Nat.floor_le (mul_nonneg hεb0 (Nat.cast_nonneg v))
      have hsb : (dof v : ℚ) = Nat.floor (ε * v) - Nat.floor (εb * v) := Nat.cast_sub
        (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg v)))
      have hdq : (3 / 4 : ℚ) * δ * v < dof v := by
        have : ε * v - εb * v = δ * v := by ring
        linarith
      have ha : (3 : ℚ) * v ≤ (3 / 4) * (δ * Vs) * v :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg v)
      have hb := mul_lt_mul_of_pos_left hdq (Nat.cast_pos.mpr (by omega) : (0 : ℚ) < Vs)
      have hvp : (0 : ℚ) < v := Nat.cast_pos.mpr (by omega)
      exact ⟨by exact_mod_cast (by linarith : (v : ℚ) < Vs * dof v).le,
        (Nat.sub_le _ _).trans (Nat.floor_le_of_le (by nlinarith))⟩)
  let Vl := (Ico 2 Vs).filter fun v : ℕ => (v : ℚ) ≤ γo * M₀
  let S₀ := Vl.biUnion fun v => row v 0 π
  have hpk : ∀ p ∈ S₀, ∃ b ∈ B₀, b ∈ p.2 := fun p hp => by
    obtain ⟨_, -, hp'⟩ := mem_biUnion.mp hp
    obtain ⟨_, h1, _, hlo, _⟩ := (mem_filter.mp hp').2
    have := cCnt_pos H₁ (card_pos.mp h1)
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < cr π p.1 p.2)
    exact ⟨(π z).1, (π z).2, (mem_filter.mp hz).2⟩
  choose pk hpkB hpkW using hpk
  let D₀ := S₀.attach.image fun x => pk x.1 x.2
  refine ⟨π, D₀, fun b hb => by obtain ⟨x, -, rfl⟩ := mem_image.mp hb; exact hpkB x.1 x.2,
    card_image_le.trans (card_attach.le.trans (card_biUnion_le.trans hπ0)),
    fun W hWne hWle _ => ?_⟩
  let Sk : Set (V₁ ⊕ V₂) := {u | ∀ y, u = Sum.inr y → y ∉ D₀}
  let Wf : Finset (V₁ ⊕ V₂) := W.map ⟨Subtype.val, Subtype.val_injective⟩
  let W₁ : Finset V₁ := univ.filter fun x => Sum.inl x ∈ Wf
  let W₂ : Finset V₂ := univ.filter fun y => Sum.inr y ∈ Wf
  have hWeq : sumFinset W₁ W₂ = Wf := by ext u; cases u <;> simp [sumFinset, W₁, W₂]
  have hcW : W₁.card + W₂.card = W.card := by
    have : (sumFinset W₁ W₂).card = W₁.card + W₂.card := by
      rw [sumFinset, card_union_of_disjoint (disjoint_left.mpr (by simp)), card_map, card_map]
    rw [← this, hWeq, card_map]
  have hdj : ∀ y ∈ W₂, y ∉ D₀ := fun y hy => by
    obtain ⟨⟨u, hu⟩, -, he⟩ := mem_map.mp (mem_filter.mp hy).2
    exact hu y (he : u = Sum.inr y)
  have heqE : inducedEdgeCount ((attachGraph H₁ H₂ Z₀ π).induce Sk) W =
      inducedEdgeCount (attachGraph H₁ H₂ Z₀ π) (sumFinset W₁ W₂) := by
    rw [hWeq]
    let iso : (((attachGraph H₁ H₂ Z₀ π).induce Sk).induce (W : Set Sk)) ≃g
        ((attachGraph H₁ H₂ Z₀ π).induce (Wf : Set (V₁ ⊕ V₂))) :=
      { toFun := fun x => ⟨x.1.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          let ys : Sk := ⟨y.1, fun z hz => hdj z (mem_filter.mpr ⟨by simp, hz ▸ y.2⟩)⟩
          ⟨ys, by obtain ⟨a, ha, he⟩ := mem_map.mp y.2
                  exact (Subtype.ext (he : a.1 = ys.1) : a = ys) ▸ ha⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    unfold inducedEdgeCount
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card]; exact Fintype.card_congr iso.mapEdgeSet
  rw [heqE]
  have hle₁ : (W₁.card : ℚ) ≤ γ₁ * M₀ := (by exact_mod_cast (by omega : W₁.card ≤ W.card) :
    (W₁.card : ℚ) ≤ W.card).trans <| hWle.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (Nat.cast_nonneg M₀))
  have hle₂ : (W₂.card : ℚ) ≤ γ₂ * M₀ := (by exact_mod_cast (by omega : W₂.card ≤ W.card) :
    (W₂.card : ℚ) ≤ W.card).trans <| hWle.trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) (Nat.cast_nonneg M₀))
  have he₁ := p642_esp hsp₁ hε₁0 W₁ hle₁
  have he₂ := p642_esp hsp₂ hε₂0 W₂ hle₂
  have hat := p642_eatt H₁ H₂ Z₀ π W₁ W₂
  by_cases h1 : W₁.Nonempty
  · by_cases h2 : W₂.Nonempty
    · by_contra hbad
      have := cCnt_le H₁ W₁; have := cCnt_le H₂ W₂
      have hfs : Nat.floor (ε₁ * W₁.card) + Nat.floor (ε₂ * W₂.card) ≤ Nat.floor (εb * W.card) :=
        (Nat.add_le_add
          (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
          (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Nat.cast_nonneg _)))).trans <| Nat.le_floor <| by
          have := Nat.floor_le (mul_nonneg hεb0 (Nat.cast_nonneg W₁.card))
          have := Nat.floor_le (mul_nonneg hεb0 (Nat.cast_nonneg W₂.card))
          rw [← hcW]; push_cast; linarith
      have := Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith : εb ≤ ε)
        (Nat.cast_nonneg W.card))
      have hlo : cCnt H₁ W₁ + cCnt H₂ W₂ + dof W.card ≤ cr π W₁ W₂ := by
        dsimp only [dof, cr] at *; omega
      have hhi : cr π W₁ W₂ ≤ min W₁.card W₂.card := le_min
        ((card_filter_le _ _).trans <| card_le_card_of_injOn Subtype.val
          (fun _ h => (mem_filter.mp h).2) fun _ _ _ _ => Subtype.ext)
        (card_le_card_of_injOn (fun z => (π z).1)
          (fun _ h => (mem_filter.mp h).2) fun _ _ _ _ h => π.injective (Subtype.ext h))
      have hc1 := card_pos.mpr h1; have hc2 := card_pos.mpr h2
      rcases lt_or_ge W.card Vs with hlt | hge
      · have hvL : W.card ∈ Vl := mem_filter.mpr
          ⟨mem_Ico.mpr ⟨by omega, hlt⟩, hWle⟩
        rcases eq_or_lt_of_le ((Nat.le_add_right _ _).trans hlo) with heq | hgt
        · have hm : (W₁, W₂) ∈ S₀ := mem_biUnion.mpr ⟨W.card, hvL,
            mem_filter.mpr ⟨by simp, hcW, hc1, hc2, by dsimp only at *; omega, hhi⟩⟩
          exact hdj (pk _ hm) (hpkW _ hm)
            (mem_image.mpr ⟨⟨_, hm⟩, mem_attach _ _, rfl⟩)
        · exact hπ1 W.card hvL (W₁, W₂) (mem_filter.mpr ⟨by simp, hcW, hc1, hc2, hgt, hhi⟩)
      · exact hπ2 W.card (mem_Icc.mpr ⟨hge, Nat.le_floor hWle⟩) (W₁, W₂)
          (mem_filter.mpr ⟨by simp, hcW, hc1, hc2, hlo, hhi⟩)
    · have h2e := not_nonempty_iff_eq_empty.mp h2
      have hWc : W₁.card = W.card := by simpa [h2e] using hcW
      have := cCnt_pos H₁ h1
      have := Nat.floor_mono (mul_le_mul_of_nonneg_right hε₁.le (Nat.cast_nonneg W.card))
      have ha' : inducedEdgeCount (attachGraph H₁ H₂ Z₀ π) (sumFinset W₁ W₂) ≤
          inducedEdgeCount H₁ W₁ := hat.trans (by simp [h2e, p642_eemp])
      rw [hWc] at he₁; omega
  · have h1e := not_nonempty_iff_eq_empty.mp h1
    have hWc : W₂.card = W.card := by simpa [h1e] using hcW
    have := cCnt_pos H₂ (card_pos.mp (hWc.symm ▸ card_pos.mpr hWne))
    have := Nat.floor_mono (mul_le_mul_of_nonneg_right hε₂.le (Nat.cast_nonneg W.card))
    have ha' : inducedEdgeCount (attachGraph H₁ H₂ Z₀ π) (sumFinset W₁ W₂) ≤
        inducedEdgeCount H₂ W₂ := hat.trans (by simp [h1e, p642_eemp])
    rw [hWc] at he₂; omega

private lemma bdegL {A B : Type*} [Fintype A] [Fintype B]
    {F : SimpleGraph (A ⊕ B)} [DecidableRel F.Adj] (hL : ∀ a₁ a₂, ¬ F.Adj (.inl a₁) (.inl a₂))
    (B₀ : Finset B) (a : A) (hB : ∀ b, F.Adj (.inl a) (.inr b) → b ∈ B₀) :
    F.degree (.inl a) = (B₀.filter fun b => F.Adj (.inl a) (.inr b)).card := by
  rw [← card_neighborFinset_eq_degree,
    show F.neighborFinset (.inl a) = (B₀.filter fun b => F.Adj (.inl a) (.inr b)).map .inr by
      ext u; cases u with | inl a' => simpa using hL a a' | inr b => simpa using hB b, card_map]

private lemma bdegR {A B : Type*} [Fintype A] [Fintype B]
    {F : SimpleGraph (A ⊕ B)} [DecidableRel F.Adj] (hR : ∀ b₁ b₂, ¬ F.Adj (.inr b₁) (.inr b₂))
    (S₀ : Finset A) (b : B) (hS : ∀ a, F.Adj (.inl a) (.inr b) → a ∈ S₀) :
    F.degree (.inr b) = (S₀.filter fun a => F.Adj (.inl a) (.inr b)).card := by
  rw [← card_neighborFinset_eq_degree,
    show F.neighborFinset (.inr b) = (S₀.filter fun a => F.Adj (.inl a) (.inr b)).map .inl by
      ext u; cases u with
      | inl a => simpa [adj_comm] using hS a
      | inr b' => simpa using hR b b', card_map]

private lemma p642_rsys {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {G : SimpleGraph (A ⊕ B)} (hbp : IsSumBipartite G)
    {p : ℕ} {S₀ : Finset A} {B₀ : Finset B} (hsys : HasSpanningSystem G p S₀ B₀) :
    B₀.card = S₀.card + p := by
  classical
  obtain ⟨F, hFG, hsupp, hdegA, hdB, hdef, -, -⟩ := hsys
  have hdbl : ∑ a ∈ S₀, F.degree (.inl a) = ∑ b ∈ B₀, F.degree (.inr b) := by
    rw [sum_congr rfl fun a _ => bdegL (fun x y h => hbp.1 x y (hFG h)) B₀ a
        fun _ h => by simpa [sumFinset] using (hsupp _ _ h).2,
      sum_congr rfl fun b _ => bdegR (fun x y h => hbp.2 x y (hFG h)) S₀ b
        fun _ h => by simpa [sumFinset] using (hsupp _ _ h).1]
    simp_rw [card_filter]; exact sum_comm
  have hL : ∑ a ∈ S₀, F.degree (.inl a) = 2 * S₀.card := by
    rw [sum_congr rfl hdegA]; simp [mul_comm]
  have hR : ∑ b ∈ B₀, F.degree (.inr b) + 2 * p = 2 * B₀.card := by
    rw [← hdef, ← sum_add_distrib, sum_congr rfl fun b hb => Nat.add_sub_of_le (hdB b hb)]
    simp [mul_comm]
  omega

open scoped Classical in
private noncomputable def cfgEdges {R N : ℕ}
    (σ : Fin (2 * R * N) × Fin 3 ≃ Fin N × Fin (6 * R))
    (S₀ : Finset (Fin N)) (B₀ : Finset (Fin (2 * R * N))) : ℕ :=
  ((B₀ ×ˢ (univ : Finset (Fin 3))).filter fun x => (σ x).1 ∈ S₀).card

open scoped Classical in
private lemma p642_ih3f {R N M : ℕ} {τ τ₀ ε : ℚ} (hR : 1 ≤ R)
    (σ : Fin (2 * R * N) × Fin 3 ≃ Fin N × Fin (6 * R)) (D₀ : Finset (Fin (2 * R * N)))
    (hrm : M ≤ 2 * R * N - D₀.card) (h2τ : (2 : ℚ) ≤ τ₀) (hτ : τ ≤ τ₀)
    (hcl : ∀ (S₀ : Finset (Fin N)) (B₀ : Finset (Fin (2 * R * N))),
      1 ≤ S₀.card → 1 ≤ B₀.card → (∀ b ∈ B₀, b ∉ D₀) → ((S₀.card + B₀.card : ℕ) : ℚ) ≤ τ₀ →
      cfgEdges σ S₀ B₀ ≤ S₀.card + B₀.card - 1 + Nat.floor (ε * (S₀.card + B₀.card : ℕ)))
    (hε1 : ε < 1 / 2) :
    ∃ G : SimpleGraph (Fin N ⊕ Fin M), IsSumBipartite G ∧ (∀ b, G.degree (.inr b) = 3) ∧
      (∀ v, G.degree v ≤ 6 * R) ∧ HasPathBound G 3 ∧ IsTreeSparse G τ ε := by
  classical
  obtain ⟨Bs, hBs, hBc⟩ := exists_subset_card_eq
    (show M ≤ (univ \ D₀).card by rwa [card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin])
  let eB : Fin M ≃ Bs := (Fintype.equivFinOfCardEq (by simp [hBc])).symm
  let emb (b : Fin M) : Fin (2 * R * N) := (eB b).1
  have hinj : Function.Injective emb := fun _ _ h => eB.injective (Subtype.ext h)
  have hnot : ∀ b, emb b ∉ D₀ := fun b => (mem_sdiff.mp (hBs (eB b).2)).2
  let G : SimpleGraph (Fin N ⊕ Fin M) :=
    { Adj := fun u v => match u, v with
        | .inl a, .inr b => ∃ i : Fin 3, (σ (emb b, i)).1 = a
        | .inr b, .inl a => ∃ i : Fin 3, (σ (emb b, i)).1 = a
        | _, _ => False
      symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
      loopless := ⟨fun u h => by cases u <;> exact h⟩ }
  have hbp : IsSumBipartite G := ⟨fun _ _ h => h, fun _ _ h => h⟩
  have hsm : ∀ b (i j : Fin 3), (σ (emb b, i)).1 = (σ (emb b, j)).1 → i = j := by
    intro b i j he; by_contra hne
    have h2 : 2 ≤ cfgEdges σ {(σ (emb b, i)).1} {emb b} :=
      (card_pair fun h => hne (Prod.mk.inj h).2).symm.le.trans <| card_le_card
        (s := {(emb b, i), (emb b, j)}) fun x hx => by
          rcases mem_insert.mp hx with rfl | hx
          · simp
          · rw [mem_singleton.mp hx]; simp [he]
    have h1 := hcl {(σ (emb b, i)).1} {emb b} (by simp) (by simp)
      (fun _ hx => (mem_singleton.mp hx) ▸ hnot b) (by simpa using h2τ)
    rw [Nat.floor_eq_zero.mpr (by simp; linarith)] at h1; simp at h1; omega
  have hdef (S₀ : Finset (Fin N)) (B₀ : Finset (Fin M)) :
      bipEdgeCount G S₀ B₀ = ((S₀ ×ˢ B₀).filter fun ab => G.Adj (.inl ab.1) (.inr ab.2)).card := by
    unfold bipEdgeCount; exact congrArg card (by convert rfl)
  let ix (x : Fin N × Fin M) : Fin 3 :=
    if h : ∃ i, (σ (emb x.2, i)).1 = x.1 then Classical.choose h else 0
  have hix (x : Fin N × Fin M) (h : G.Adj (.inl x.1) (.inr x.2)) :
      (σ (emb x.2, ix x)).1 = x.1 := by
    have hx : ∃ i, (σ (emb x.2, i)).1 = x.1 := h
    dsimp only [ix]; rw [dif_pos hx]; exact Classical.choose_spec hx
  have hbeq (S₀ : Finset (Fin N)) (B₀ : Finset (Fin M)) :
      bipEdgeCount G S₀ B₀ = cfgEdges σ S₀ (B₀.image emb) := by
    rw [hdef]; unfold cfgEdges
    exact card_bij (fun x _ => (emb x.2, ix x))
      (fun x hx => by
        obtain ⟨hp, ha⟩ := mem_filter.mp hx; obtain ⟨h1, h2⟩ := mem_product.mp hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem emb h2, mem_univ _⟩,
          (hix x ha).symm ▸ h1⟩)
      (fun x₁ h₁ x₂ h₂ he => by
        have hb := hinj (Prod.mk.inj he).1
        exact Prod.ext (by rw [← hix x₁ (mem_filter.mp h₁).2, ← hix x₂ (mem_filter.mp h₂).2, hb,
          (Prod.mk.inj he).2]) hb)
      (fun y hy => by
        obtain ⟨hp, ha⟩ := mem_filter.mp hy
        obtain ⟨b, hbB, hbe⟩ := mem_image.mp (mem_product.mp hp).1
        have hadj : G.Adj (.inl (σ (emb b, y.2)).1) (.inr b) := ⟨y.2, rfl⟩
        exact ⟨(_, b), mem_filter.mpr ⟨mem_product.mpr ⟨by rwa [hbe], hbB⟩, hadj⟩,
          Prod.ext hbe (hsm b _ y.2 (hix (_, b) hadj))⟩)
  have hdB : ∀ b, G.degree (.inr b) = 3 := fun b => by
    rw [bdegR hbp.2 univ b fun _ _ => mem_univ _]
    refine (congrArg card (Finset.ext fun a => ?_)).trans
      ((card_image_of_injective (univ : Finset (Fin 3))
        (f := fun i => (σ (emb b, i)).1) (hsm b)).trans (by simp))
    simp [G]
  have hdA : ∀ v, G.degree v ≤ 6 * R := by
    rintro (a | b)
    · rw [bdegL hbp.1 univ a fun _ _ => mem_univ _]
      refine (card_le_card_of_injOn (fun b => (σ (emb b, ix (a, b))).2)
        (fun _ _ => mem_univ _) fun b₁ h₁ b₂ h₂ he => ?_).trans (by simp)
      simp only [mem_coe, mem_filter, mem_univ, true_and] at h₁ h₂
      exact hinj (Prod.mk.inj (σ.injective
        (Prod.ext ((hix (a, b₁) h₁).trans (hix (a, b₂) h₂).symm) he))).1
    · rw [hdB b]; omega
  refine ⟨G, hbp, hdB, hdA, fun p S₀ B₀ hsys => ?_, fun W hWne hWle hWconn => ?_⟩
  · have hle : bipEdgeCount G S₀ B₀ ≤ 3 * (S₀.card + p) := by
      rw [← p642_rsys hbp hsys, hbeq]
      exact (card_filter_le _ _).trans
        (by rw [card_product, card_image_of_injective B₀ hinj]; simp [mul_comm])
    have : (bipEdgeCount G S₀ B₀ : ℚ) ≤ 3 * (S₀.card + p) := by exact_mod_cast hle
    norm_num [etaR, capC]; linarith
  · rcases le_or_gt W.card 1 with h1 | hv2
    · rw [show inducedEdgeCount G W = 0 by
        rw [inducedEdgeCount, card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he; induction e using Sym2.ind with
        | _ x y =>
            have ha : G.Adj x.1 y.1 := mem_edgeFinset.mp he
            rw [card_le_one_iff.mp h1 x.2 y.2] at ha; exact G.loopless.irrefl y.1 ha]
      exact Nat.zero_le _
    · let S₀ : Finset (Fin N) := univ.filter fun a => .inl a ∈ W
      let B₀ : Finset (Fin M) := univ.filter fun b => .inr b ∈ W
      have hWc : S₀.card + B₀.card = W.card := by
        rw [← (by ext u; cases u <;> simp [sumFinset, S₀, B₀] : sumFinset S₀ B₀ = W), sumFinset,
          card_union_of_disjoint (disjoint_left.mpr (by simp)), card_map, card_map]
      obtain ⟨u₀, hu₀⟩ := hWne; obtain ⟨v₀, hv₀, hne⟩ := exists_mem_ne hv2 u₀
      obtain ⟨w₀⟩ := hWconn.preconnected ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩
      have hSB : S₀.Nonempty ∧ B₀.Nonempty := by
        cases w₀ with
        | nil => exact absurd rfl hne
        | @cons _ z _ ha _ =>
            obtain ⟨z, hz⟩ := z; have hzW : z ∈ W := hz; have huW : u₀ ∈ W := hu₀
            have ha' : G.Adj u₀ z := ha; cases u₀ <;> cases z
            · exact absurd ha' (hbp.1 _ _)
            · exact ⟨⟨_, mem_filter.mpr ⟨mem_univ _, huW⟩⟩, ⟨_, mem_filter.mpr ⟨mem_univ _, hzW⟩⟩⟩
            · exact ⟨⟨_, mem_filter.mpr ⟨mem_univ _, hzW⟩⟩, ⟨_, mem_filter.mpr ⟨mem_univ _, huW⟩⟩⟩
            · exact absurd ha' (hbp.2 _ _)
      have hnd : inducedEdgeCount G W ≤ cfgEdges σ S₀ (B₀.image emb) := by
        rw [← hbeq, hdef]
        refine (card_le_card (t := ((S₀ ×ˢ B₀).filter fun ab =>
            G.Adj (.inl ab.1) (.inr ab.2)).attach.image fun ⟨ab, h⟩ =>
              s((⟨.inl ab.1, (mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).2⟩ : W),
                ⟨.inr ab.2, (mem_filter.mp (mem_product.mp (mem_filter.mp h).1).2).2⟩))
          fun e he => ?_).trans (card_image_le.trans card_attach.le)
        induction e using Sym2.ind with
        | _ x y =>
            obtain ⟨u, hu⟩ := x; obtain ⟨v, hv⟩ := y
            have ha : G.Adj u v := mem_edgeFinset.mp he
            have huW : u ∈ W := hu; have hvW : v ∈ W := hv
            cases u <;> cases v
            · exact absurd ha (hbp.1 _ _)
            · exact mem_image.mpr ⟨⟨(_, _), mem_filter.mpr ⟨mem_product.mpr
                ⟨by simp [S₀, huW], by simp [B₀, hvW]⟩, ha⟩⟩, mem_attach _ _, rfl⟩
            · exact mem_image.mpr ⟨⟨(_, _), mem_filter.mpr ⟨mem_product.mpr
                ⟨by simp [S₀, hvW], by simp [B₀, huW]⟩, (G.adj_comm _ _).mp ha⟩⟩,
                mem_attach _ _, Sym2.eq_swap⟩
            · exact absurd ha (hbp.2 _ _)
      have hBc := card_image_of_injective B₀ hinj
      have hsc : S₀.card + (B₀.image emb).card = W.card := by rw [hBc, hWc]
      have hcl := hcl S₀ (B₀.image emb) (card_pos.mpr hSB.1) (hBc.symm ▸ card_pos.mpr hSB.2)
        (fun _ h => by obtain ⟨b, -, rfl⟩ := mem_image.mp h; exact hnot b)
        (hsc.symm ▸ hWle.trans hτ)
      exact hnd.trans (by simpa [hsc] using hcl)

open scoped Classical in
private noncomputable def cfgRow (R N v e : ℕ)
    (σ : Fin (2 * R * N) × Fin 3 ≃ Fin N × Fin (6 * R)) :
    Finset (Finset (Fin N) × Finset (Fin (2 * R * N))) :=
  univ.filter fun p => p.1.card + p.2.card = v ∧ 1 ≤ p.1.card ∧ 1 ≤ p.2.card ∧
    e ≤ cfgEdges σ p.1 p.2

open scoped Classical in
private lemma cfgRow_le {R N v e : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hv2 : 2 ≤ v) (hv2N : 2 * v ≤ N) (hve1 : v ≤ e) (hve2 : e ≤ 2 * v) :
    (∑ σ : Fin (2 * R * N) × Fin 3 ≃ Fin N × Fin (6 * R), (cfgRow R N v e σ).card : ℚ) ≤
      v * ((96 * (2 * R + 1) : ℕ) : ℚ) ^ v * (v / N) ^ (e - v) * (6 * R * N).factorial := by
  let SB := Fin (2 * R * N) × Fin 3; let SA := Fin N × Fin (6 * R)
  have hNp : (0 : ℚ) < N := Nat.cast_pos.mpr hN
  have hcSB : Fintype.card SB = 6 * R * N := by simp [SB]; ring
  have hcSA : Fintype.card SA = 6 * R * N := by simp [SA]; ring
  have hpr : ∀ (S₀ : Finset (Fin N)) (B₀ : Finset (Fin (2 * R * N))), S₀.card + B₀.card = v →
      ((univ.filter fun σ : SB ≃ SA => e ≤ cfgEdges σ S₀ B₀).card : ℚ) ≤
        32 ^ v * (v / N) ^ e * (6 * R * N).factorial := fun S₀ B₀ _ => by
    let U : Finset SB := B₀ ×ˢ univ; let W : Finset SA := S₀ ×ˢ univ
    have hh := p642_ehit hcSB hcSA (by nlinarith : 2 * e ≤ 6 * R * N) U W
    simp only [← show ∀ σ : SB ≃ SA, cfgEdges σ S₀ B₀ = (U.filter fun x => σ x ∈ W).card from
      fun _ => congrArg card (filter_congr fun _ _ =>
        ⟨fun h => mem_product.mpr ⟨h, mem_univ _⟩, fun h => (mem_product.mp h).1⟩)] at hh
    have hU : U.card.choose e ≤ 8 ^ v := (Nat.choose_le_two_pow _ _).trans <| by
      dsimp only [U]; rw [card_product, card_univ, Fintype.card_fin, mul_comm,
        show (8 : ℕ) ^ v = 2 ^ (3 * v) by rw [pow_mul]; norm_num]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hW : W.card.choose e * e.factorial ≤ (6 * R * v) ^ e := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact (Nat.descFactorial_le_pow _ e).trans
        (Nat.pow_le_pow_left (by dsimp only [W]; rw [card_product]; simp; nlinarith) e)
    have h2e : 2 ^ e ≤ 4 ^ v := (Nat.pow_le_pow_right (by omega) hve2).trans
      (by rw [pow_mul]; norm_num)
    have hbg : (univ.filter fun σ : SB ≃ SA => e ≤ cfgEdges σ S₀ B₀).card *
        N ^ e * (6 * R) ^ e ≤ 32 ^ v * v ^ e * (6 * R * N).factorial * (6 * R) ^ e :=
      calc _ = _ * (6 * R * N) ^ e := by rw [mul_pow]; ring
        _ ≤ 8 ^ v * (6 * R * v) ^ e * (4 ^ v * (6 * R * N).factorial) := hh.trans <|
            Nat.mul_le_mul (Nat.mul_le_mul hU hW) (Nat.mul_le_mul_right _ h2e)
        _ = _ := by
            rw [mul_pow (6 * R) v, show (32 : ℕ) ^ v = 8 ^ v * 4 ^ v by rw [← mul_pow]; norm_num]
            ring
    rw [show (32 : ℚ) ^ v * (v / N) ^ e * (6 * R * N).factorial =
        (32 ^ v * (v : ℚ) ^ e * (6 * R * N).factorial) / N ^ e by rw [div_pow]; ring,
      le_div_iff₀ (pow_pos hNp e)]
    exact_mod_cast Nat.le_of_mul_le_mul_right hbg (Nat.pow_pos (by omega))
  let Ps (s : ℕ) := (univ : Finset (Fin N)).powersetCard s ×ˢ
    (univ : Finset (Fin (2 * R * N))).powersetCard (v - s)
  have hsw : ∑ σ : SB ≃ SA, (cfgRow R N v e σ).card ≤ ∑ s ∈ Ico 1 v, ∑ p ∈ Ps s,
      (univ.filter fun σ : SB ≃ SA => e ≤ cfgEdges σ p.1 p.2).card := by
    simp_rw [cfgRow, card_filter]; rw [sum_comm]; simp_rw [← card_filter]
    rw [← sum_subset (subset_univ ((Ico 1 v).biUnion Ps)) fun p _ hp => by
        rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ ⟨_, h1, _, _⟩
        exact hp (mem_biUnion.mpr ⟨p.1.card, mem_Ico.mpr ⟨h1, by omega⟩, mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
           mem_powersetCard.mpr ⟨subset_univ _, by omega⟩⟩⟩),
      sum_biUnion fun _ _ _ _ h => disjoint_left.mpr fun _ ha hb => h <|
        (mem_powersetCard.mp (mem_product.mp ha).1).2.symm.trans
          (mem_powersetCard.mp (mem_product.mp hb).1).2]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2.2.2⟩
  have hsq : (∑ σ : SB ≃ SA, (cfgRow R N v e σ).card : ℚ) ≤
      ∑ s ∈ Ico 1 v, (∑ p ∈ Ps s,
        (univ.filter fun σ : SB ≃ SA => e ≤ cfgEdges σ p.1 p.2).card : ℚ) := by
    exact_mod_cast hsw
  refine (hsq.trans <| sum_le_sum (g := fun _ =>
      ((96 * (2 * R + 1) : ℕ) : ℚ) ^ v * (v / N) ^ (e - v) * (6 * R * N).factorial)
    fun s hs => ?_).trans (by
      simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [mul_assoc (v : ℚ), mul_assoc (v : ℚ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le v 1) (by positivity))
  have hsI := mem_Ico.mp hs
  refine (sum_le_sum fun p hp => hpr p.1 p.2 <| by
    rw [(mem_powersetCard.mp (mem_product.mp hp).1).2,
      (mem_powersetCard.mp (mem_product.mp hp).2).2, Nat.add_sub_of_le hsI.2.le]).trans ?_
  rw [sum_const, nsmul_eq_mul, card_product, card_powersetCard, card_powersetCard,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  have hch : (((N.choose s * (2 * R * N).choose (v - s) : ℕ) : ℚ)) ≤
      (3 * (2 * (R : ℚ) + 1)) ^ v * (N / v) ^ v :=
    (show _ ≤ (((2 * R + 1) * N).choose v : ℚ) by
        have h := p642_chmul N (2 * R * N) s (v - s)
        rw [show N + 2 * R * N = (2 * R + 1) * N by ring, Nat.add_sub_of_le hsI.2.le] at h
        exact_mod_cast h).trans <| (p642_chdiv _ v (by omega)).trans <| by
      push_cast; rw [← mul_assoc, mul_div_assoc, mul_pow]
  have hvne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsp : ((N : ℚ) / v) ^ v * (v / N) ^ e = (v / N) ^ (e - v) := by
    nth_rw 1 [(Nat.add_sub_of_le hve1).symm]
    rw [pow_add, ← mul_assoc, ← mul_pow,
      show (N : ℚ) / v * (v / N) = 1 by field_simp [hNp.ne', hvne], one_pow, one_mul]
  calc _ ≤ (3 * (2 * (R : ℚ) + 1)) ^ v * (N / v) ^ v *
          (32 ^ v * (v / N) ^ e * (6 * R * N).factorial) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (3 * (2 * (R : ℚ) + 1) * 32) ^ v * (((N : ℚ) / v) ^ v * (v / N) ^ e) *
          (6 * R * N).factorial := by rw [mul_pow (3 * (2 * (R : ℚ) + 1)) 32]; ring
    _ = _ := by rw [hsp]; congr 2; push_cast; ring

open scoped Classical in
private theorem ih_three : IH 3 := fun R ε hR hε0 hε1 => by
  let K₁ := 96 * (2 * R + 1)
  let V₀ := Nat.ceil (2 / ε)
  have hV₀ : 5 ≤ V₀ := p642_ceil (by rw [le_div_iff₀ hε0]; linarith : (5 : ℚ) ≤ 2 / ε)
  let μ₀ := ∑ v ∈ Ico 2 V₀, v * K₁ ^ v
  let γ₀ : ℚ := min (1 / 2) (((4 * (K₁ : ℚ)) ^ V₀)⁻¹)
  have hK₁p : (0 : ℚ) < K₁ := Nat.cast_pos.mpr (by omega)
  have hγ₀p : 0 < γ₀ := lt_min (by norm_num) (by positivity)
  have hRp : (0 : ℚ) < R := Nat.cast_pos.mpr (by omega)
  let γ := γ₀ / (2 * R)
  let N₀ := max (max (2 * V₀) (4 * μ₀ + 2))
    (max (8 * ∑ v ∈ Ico 2 V₀, v ^ 2 * K₁ ^ v + 1) (2 * (4 * K₁) ^ V₀))
  refine ⟨6 * R, R * N₀, γ, by omega, Nat.mul_pos (by omega) (by omega), by positivity,
    (div_le_iff₀ (by positivity)).mpr <| (min_le_left _ _).trans <| by
      have : (2 : ℚ) ≤ R := by exact_mod_cast hR
      linarith,
    fun M hM => ?_⟩
  let N := M / R
  have hNge : N₀ ≤ N := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have h2V : 2 * V₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNge
  have hNp : (0 : ℚ) < N := Nat.cast_pos.mpr (by omega)
  have hMlt : M < R * (N + 1) := by
    have := Nat.div_add_mod M R; have := Nat.mod_lt M (by omega : 0 < R); dsimp only [N]; nlinarith
  have hγM : γ * M < γ₀ * N := by
    have : (M : ℚ) < 2 * R * N := by exact_mod_cast (by nlinarith : M < 2 * R * N)
    rw [show γ * (M : ℚ) = γ₀ * (M / (2 * R)) by dsimp only [γ]; ring]
    exact mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mpr (by linarith)) hγ₀p
  have hcSB : Fintype.card (Fin (2 * R * N) × Fin 3) = 6 * R * N := by simp; ring
  have hcSA : Fintype.card (Fin N × Fin (6 * R)) = 6 * R * N := by simp; ring
  have : Nonempty (Fin (2 * R * N) × Fin 3 ≃ Fin N × Fin (6 * R)) :=
    ⟨Fintype.equivOfCardEq (hcSB.trans hcSA.symm)⟩
  have hbg : 8 * ∑ v ∈ Ico 2 V₀, (v : ℚ) ^ 2 * K₁ ^ v < N := by
    have hq : ((8 * ∑ v ∈ Ico 2 V₀, v ^ 2 * K₁ ^ v + 1 : ℕ) : ℚ) ≤ N := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hNge
    push_cast at hq; linarith
  have hγ4 : γ₀ ≤ ((2 * (2 ^ 1 : ℚ) * K₁) ^ V₀)⁻¹ := by
    rw [show (2 : ℚ) * 2 ^ 1 * K₁ = 4 * K₁ by ring]; exact min_le_right _ _
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := p642_rpick
    (fun v d σ => cfgRow R N v (v + d) σ) (fun v => Nat.floor (ε * v)) (k := 1) (K := K₁)
    (by omega) hV₀ (by omega) hγ₀p hγ4 hbg
    (fun v d hv2 hvγ hdv => by
      have : (v : ℚ) ≤ (1 / 2) * N :=
        hvγ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hNp.le)
      have hrm : (v : ℚ) ^ 1 * K₁ ^ v * ((v : ℚ) / N) ^ d =
          v * ((96 * (2 * R + 1) : ℕ) : ℚ) ^ v * ((v : ℚ) / N) ^ (v + d - v) := by
        rw [pow_one, Nat.add_sub_cancel_left]
      rw [p642_efac (n := 6 * R * N) hcSB hcSA, hrm]
      exact cfgRow_le (by omega) (by omega) hv2
        (show 2 * v ≤ N by exact_mod_cast (by linarith : 2 * (v : ℚ) ≤ N))
        (Nat.le_add_right _ _) (by omega))
    (fun v hv => by
      have hεV : (2 : ℚ) ≤ ε * V₀ := by
        have := Nat.le_ceil (2 / ε); rwa [div_le_iff₀ hε0, mul_comm] at this
      have : (2 : ℚ) ≤ ε * v := hεV.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) hε0.le)
      have := Nat.sub_one_lt_floor (ε * v)
      have h1 : (v : ℚ) ≤ (1 / 2) * (ε * V₀) * v := by
        simpa using mul_le_mul_of_nonneg_right
          (by linarith : (1 : ℚ) ≤ (1 / 2) * (ε * V₀)) (Nat.cast_nonneg v)
      have h2 := mul_lt_mul_of_pos_left (by linarith : (1 / 2 : ℚ) * ε * v < Nat.floor (ε * v))
        (Nat.cast_pos.mpr (by omega) : (0 : ℚ) < V₀)
      exact ⟨by exact_mod_cast (by linarith : (v : ℚ) < V₀ * Nat.floor (ε * v)).le,
        Nat.floor_le_of_le (by nlinarith)⟩)
  let Vl := (Ico 2 V₀).filter fun v : ℕ => (v : ℚ) ≤ γ₀ * N
  let Ss := Vl.biUnion fun v => cfgRow R N v (v + 0) σ
  have hneS : ∀ p ∈ Ss, p.2.Nonempty := fun p hp => by
    obtain ⟨_, -, hp'⟩ := mem_biUnion.mp hp; exact card_pos.mp (mem_filter.mp hp').2.2.2.1
  choose pk hpk using hneS
  let D₀ := Ss.attach.image fun x => pk x.1 x.2
  have hD₀ : D₀.card ≤ 4 * μ₀ := card_image_le.trans <| card_attach.le.trans <|
    card_biUnion_le.trans (by simpa only [pow_one] using hσ0)
  have h4μ : 4 * μ₀ + 2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNge
  have h2γ : (2 : ℚ) ≤ γ₀ * N := by
    have h4 : (4 : ℚ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
    have hpw : ((2 * (4 * K₁) ^ V₀ : ℕ) : ℚ) ≤ N := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hNge
    rw [min_mul_of_nonneg _ _ hNp.le]; refine le_min (by linarith) ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; push_cast at hpw; exact hpw
  obtain ⟨G, hb, hdB, hdA, hp, hsp⟩ := p642_ih3f (ε := ε) (by omega) σ D₀
    (Nat.le_sub_of_add_le (by nlinarith : M + D₀.card ≤ 2 * R * N))
    h2γ hγM.le
    (fun S₀ B' hS1 hB1 hdj hvγ => by
      by_contra hbad; let v := S₀.card + B'.card
      have hge : v + Nat.floor (ε * v) ≤ cfgEdges σ S₀ B' := by dsimp only [v]; omega
      rcases lt_or_ge v V₀ with hlt | hgeV
      · have hvL : v ∈ Vl := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hlt⟩, hvγ⟩
        rcases eq_or_lt_of_le ((Nat.le_add_right _ _).trans hge) with heq | hgt
        · have hm : (S₀, B') ∈ Ss := mem_biUnion.mpr ⟨v, hvL,
            mem_filter.mpr ⟨by simp, rfl, hS1, hB1, by rw [add_zero]; exact heq.le⟩⟩
          exact hdj (pk _ hm) (hpk _ hm)
            (mem_image.mpr ⟨⟨_, hm⟩, mem_attach _ _, rfl⟩)
        · exact hσ1 v hvL (S₀, B') (mem_filter.mpr ⟨by simp, rfl, hS1, hB1, hgt⟩)
      · exact hσ2 v (mem_Icc.mpr ⟨hgeV, Nat.le_floor hvγ⟩) (S₀, B')
          (mem_filter.mpr ⟨by simp, rfl, hS1, hB1, hge⟩))
    (by linarith)
  exact ⟨N, G, hb, by omega, (le_div_iff₀ hRp).mpr (by exact_mod_cast Nat.div_mul_le_self M R),
    hdB, hdA, hp, hsp⟩

end

private theorem twMF {α : Type*} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} :
    a ∈ s.filter p ↔ a ∈ s ∧ p a := Finset.mem_filter

private theorem twGeom {Δ g : ℕ} (hΔ : 2 ≤ Δ) : ∑ t ∈ Finset.Icc 1 g, Δ ^ t < Δ ^ (g + 1) := by
  have h : ∀ k, (Δ - 1) * ∑ t ∈ Finset.Icc 1 k, Δ ^ t + Δ = Δ ^ (k + 1) := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
      have hs : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), mul_add, add_assoc, ih, ← Nat.add_one_mul,
        Nat.sub_add_cancel (by omega), ← pow_succ']
  have := Nat.le_mul_of_pos_left (∑ t ∈ Finset.Icc 1 g, Δ ^ t) (show 0 < Δ - 1 by omega)
  linarith [h g]

open scoped Classical in
private theorem twWCard {V : Type*} [Fintype V] (F : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (z : V) :
    ∀ t, (Finset.univ.filter fun w : V => ∃ p : F.Walk z w, p.length = t).card ≤ Δ ^ t
  | 0 => (Finset.card_le_card fun w hw => by
      rcases (twMF.1 hw).2 with ⟨_ | _, hp⟩
      · exact Finset.mem_singleton_self z
      · simp at hp).trans (by simp)
  | t + 1 => by
    let prev := Finset.univ.filter fun u : V => ∃ q : F.Walk z u, q.length = t
    calc (Finset.univ.filter fun w : V => ∃ p : F.Walk z w, p.length = t + 1).card
        ≤ (prev.biUnion fun u => F.neighborFinset u).card := Finset.card_le_card fun w hw => by
          rcases (twMF.1 hw).2 with ⟨p, hp⟩
          have hr' : p.reverse.length = t + 1 := by simpa using hp
          cases hr : p.reverse with
          | nil => simp [hr] at hr'
          | cons ha q =>
            simp only [hr, SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hr'
            exact Finset.mem_biUnion.2 ⟨_, twMF.2
              ⟨by simp, q.reverse, by simpa using hr'⟩, (F.mem_neighborFinset _ _).2 ha.symm⟩
      _ ≤ ∑ u ∈ prev, (F.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ prev, Δ := Finset.sum_le_sum fun u _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
      _ = prev.card * Δ := by simp
      _ ≤ Δ ^ t * Δ := Nat.mul_le_mul_right Δ (twWCard F Δ hdeg z t)
      _ = Δ ^ (t + 1) := pow_succ Δ t

open scoped Classical in
private theorem exists_dist_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (Δ g : ℕ) (hΔ : 2 ≤ Δ) (hg : 1 ≤ g) (hdeg : ∀ v, F.degree v ≤ Δ)
    (S : Finset V) :
    ∃ col : Fin (Δ ^ (g + 1)) → Finset V,
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (col c₁) (col c₂)) ∧
      Finset.univ.biUnion col = S ∧
      ∀ c, ∀ x ∈ col c, ∀ y ∈ col c, x ≠ y → ∀ w : F.Walk x y, g < w.length := by
  let _ := hg
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _,
      Finset.eq_empty_iff_forall_notMem.2 (by simp), fun _ _ h => nomatch h⟩
  | @insert z S hz ih =>
    rcases ih with ⟨col, hdisj, hunion, hdist⟩
    let ball := Finset.univ.filter fun w : V => w ≠ z ∧ ∃ p : F.Walk z w, p.length ≤ g
    have hblt : ball.card < Δ ^ (g + 1) :=
      calc ball.card ≤ ((Finset.Icc 1 g).biUnion fun t =>
              Finset.univ.filter fun w : V => ∃ p : F.Walk z w, p.length = t).card :=
            Finset.card_le_card fun w hw => by
              rcases (twMF.1 hw).2 with ⟨hne, p, hp⟩
              refine Finset.mem_biUnion.2 ⟨p.length, Finset.mem_Icc.2 ⟨?_, hp⟩,
                twMF.2 ⟨Finset.mem_univ _, p, rfl⟩⟩
              cases p with | nil => exact (hne rfl).elim | cons _ _ => simp
        _ ≤ ∑ t ∈ Finset.Icc 1 g, _ := Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.Icc 1 g, Δ ^ t := Finset.sum_le_sum fun t _ => twWCard F Δ hdeg z t
        _ < Δ ^ (g + 1) := twGeom hΔ
    let forb : Finset (Fin (Δ ^ (g + 1))) := Finset.univ.filter fun c => (col c ∩ ball).Nonempty
    have hflt : forb.card < (Finset.univ : Finset (Fin (Δ ^ (g + 1)))).card := by
      have hpw : (forb : Set _).PairwiseDisjoint (fun c => col c ∩ ball) := fun _ _ _ _ h =>
        (hdisj _ _ h).mono Finset.inter_subset_left Finset.inter_subset_left
      calc forb.card ≤ ∑ c ∈ forb, (col c ∩ ball).card := by
            simpa using Finset.sum_le_sum fun c hc =>
              show 1 ≤ (col c ∩ ball).card from (twMF.1 hc).2.card_pos
        _ = (forb.biUnion fun c => col c ∩ ball).card := (Finset.card_biUnion hpw).symm
        _ ≤ ball.card := Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ =>
            Finset.inter_subset_right)
        _ < _ := by simpa using hblt
    obtain ⟨c₀, -, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hflt
    have hno : ∀ y ∈ col c₀, y ≠ z → ∀ w : F.Walk z y, g < w.length := fun y hy hne w => by
      by_contra hle; exact hc₀ (twMF.2 ⟨Finset.mem_univ _, y, Finset.mem_inter.2
        ⟨hy, twMF.2 ⟨Finset.mem_univ _, hne, w, Nat.le_of_not_lt hle⟩⟩⟩)
    have hzn : ∀ c, z ∉ col c := fun c h => hz (hunion ▸ Finset.mem_biUnion.2 ⟨c, by simp, h⟩)
    refine ⟨Function.update col c₀ (insert z (col c₀)), fun c₁ c₂ hne => ?_, ?_,
      fun c x hx y hy hne w => ?_⟩
    · by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
      · exact (hne (h1.trans h2.symm)).elim
      · subst h1; simp [Function.update, h2, hzn c₂, hdisj c₁ c₂ hne]
      · subst h2; simp [Function.update, h1, hzn c₁, hdisj c₁ c₂ hne]
      · simp [Function.update, h1, h2, hdisj c₁ c₂ hne]
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun ⟨c, hx⟩ => ?_, ?_⟩
      · by_cases hc : c = c₀
        · subst hc; exact (Finset.mem_insert.1 (by simpa using hx)).imp_right fun h =>
            hunion ▸ Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, h⟩
        · rw [Function.update_of_ne hc] at hx
          exact .inr (hunion ▸ Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hx⟩)
      · rintro (rfl | hx)
        · exact ⟨c₀, by simp⟩
        · obtain ⟨c, -, hxc⟩ := Finset.mem_biUnion.1 (hunion ▸ hx)
          by_cases hc : c = c₀
          · subst hc; exact ⟨c, by simp [hxc]⟩
          · exact ⟨c, by simp [Function.update_of_ne hc, hxc]⟩
    · by_cases hc : c = c₀
      · subst hc; simp only [Function.update_self, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hne rfl).elim
        · exact hno y hy hne.symm w
        · simpa using hno x hx hne w.reverse
        · exact hdist c x hx y hy hne w
      · rw [Function.update_of_ne hc] at hx hy; exact hdist c x hx y hy hne w

private def addrPrefixLt {m L : ℕ} (a : Fin m → ℕ) (β : Fin L → ℕ) : Prop :=
  ∃ (k : ℕ) (hkm : k < m) (hkL : k < L),
    (∀ (j : ℕ) (hjm : j < m) (hjL : j < L), j < k → a ⟨j, hjm⟩ = β ⟨j, hjL⟩) ∧
    a ⟨k, hkm⟩ < β ⟨k, hkL⟩

private theorem twNsSub {V : Type*} {L : ℕ} (ns : (m : ℕ) → (Fin m → ℕ) → Set V)
    (hsub : ∀ m < L, ∀ a : Fin (m + 1) → ℕ, ns (m + 1) a ⊆ ns m (a ∘ Fin.castSucc))
    (β : Fin L → ℕ) : ∀ d m (_ : m + d = L) (a : Fin m → ℕ),
      (∀ j : Fin m, a j = β ⟨j.1, by omega⟩) → ns L β ⊆ ns m a
  | 0, m, hm, a, hg => by
    obtain rfl : m = L := by omega
    obtain rfl : a = β := funext hg; exact Set.Subset.rfl
  | d + 1, m, hm, a, hg => by
    let a' : Fin (m + 1) → ℕ := Fin.snoc a (β ⟨m, by omega⟩)
    refine (twNsSub ns hsub β d (m + 1) (by omega) a' fun j => ?_).trans ?_
    · exact Fin.lastCases (by simp [a']) (fun j₀ => by simp [a', Fin.snoc_castSucc, hg j₀]) j
    · simpa [show a' ∘ Fin.castSucc = a from funext fun _ => by simp [a', Fin.snoc_castSucc]]
        using hsub m (by omega) a'

private theorem twSubw {V : Type*} (F : SimpleGraph V) {q : ℕ} (z : Fin (q + 1) → V)
    (len : Fin q → ℕ) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ q)
    (hseg : ∀ i (hi : i < q), s ≤ i → i < t →
      ∃ w : F.Walk (z ⟨i, by omega⟩) (z ⟨i + 1, by omega⟩), w.length = len ⟨i, hi⟩) :
    ∃ w : F.Walk (z ⟨s, by omega⟩) (z ⟨t, by omega⟩),
      w.length = ∑ i ∈ Finset.univ.filter (fun i : Fin q => s ≤ i.1 ∧ i.1 < t), len i := by
  induction t with
  | zero => cases Nat.eq_zero_of_le_zero hst; exact ⟨.nil, by simp⟩
  | succ k ih =>
    by_cases hsk : s = k + 1
    · subst hsk; exact ⟨.nil, (Finset.sum_eq_zero fun i hi => by
        have := (twMF.1 hi).2; omega).symm⟩
    · obtain ⟨w₁, hw₁⟩ := ih (by omega) (by omega) fun i hi h1 h2 => hseg i hi h1 (by omega)
      obtain ⟨w₂, hw₂⟩ := hseg k (by omega) (by omega) (by omega)
      have hs : (Finset.univ.filter fun i : Fin q => s ≤ i.1 ∧ i.1 < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter fun i : Fin q => s ≤ i.1 ∧ i.1 < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      exact ⟨w₁.append w₂, by rw [SimpleGraph.Walk.length_append, hw₁, hw₂, hs,
        Finset.sum_insert (by simp), add_comm]⟩

private theorem coloring_tower_dichotomy {V : Type*} {L g : ℕ} (hL : 1 ≤ L) (_ : 1 ≤ g)
    (Z : Set V) (H₀ : SimpleGraph V) (leaves : Finset (Fin L → ℕ))
    (nodeSet : (m : ℕ) → (Fin m → ℕ) → Set V)
    (_ : ∀ a : Fin 0 → ℕ, nodeSet 0 a = Z)
    (hsub : ∀ m, m < L → ∀ a : Fin (m + 1) → ℕ,
      nodeSet (m + 1) a ⊆ nodeSet m (a ∘ Fin.castSucc))
    (hdisj : ∀ m, m < L → ∀ (p : Fin m → ℕ) (c₁ c₂ : ℕ), c₁ ≠ c₂ →
      Disjoint (nodeSet (m + 1) (Fin.snoc p c₁)) (nodeSet (m + 1) (Fin.snoc p c₂)))
    (Ghat : (Fin L → ℕ) → SimpleGraph V)
    (hGhat : ∀ α ∈ leaves, ∀ u v : V, (Ghat α).Adj u v →
      (u ∈ Z → u ∈ nodeSet L α) ∧ (v ∈ Z → v ∈ nodeSet L α))
    (hdist : ∀ m, m < L → ∀ a : Fin (m + 1) → ℕ,
      ∀ x ∈ nodeSet (m + 1) a, ∀ y ∈ nodeSet (m + 1) a, x ≠ y →
        ∀ w : (H₀ ⊔ ⨆ (β : Fin L → ℕ) (_ : β ∈ leaves)
          (_ : addrPrefixLt (a ∘ Fin.castSucc) β), Ghat β).Walk x y,
          g < w.length)
    {α₀ : Fin L → ℕ} (_ : α₀ ∈ leaves) {q : ℕ} (hq : 1 ≤ q)
    (z : Fin (q + 1) → V) (hz : ∀ i, z i ∈ Z)
    (hz0 : z 0 ∈ nodeSet L α₀) (hzq : z (Fin.last q) ∈ nodeSet L α₀)
    (hzne : z 0 ≠ z (Fin.last q)) (len : Fin q → ℕ)
    (hstep : ∀ i : Fin q,
      (∃ w : H₀.Walk (z i.castSucc) (z i.succ), w.length = len i) ∨
      (∃ β ∈ leaves, addrPrefixLt α₀ β ∧ 1 ≤ len i ∧
        ∃ w : (Ghat β).Walk (z i.castSucc) (z i.succ), w.length = len i)) :
    g < ∑ i : Fin q, len i ∨ 2 ^ (L + 1) - 1 ≤ q := by
  classical
  refine or_iff_not_imp_left.2 fun hgt => ?_
  let pref : ∀ m, m ≤ L → Fin m → ℕ := fun m hm j => α₀ ⟨j.1, j.2.trans_le hm⟩
  let okS : ∀ m, m ≤ L → Fin q → Prop := fun m hm i =>
    (∃ w : H₀.Walk (z i.castSucc) (z i.succ), w.length = len i) ∨
    ∃ β ∈ leaves, addrPrefixLt (pref m hm) β ∧ 1 ≤ len i ∧
      ∃ w : (Ghat β).Walk (z i.castSucc) (z i.succ), w.length = len i
  have hnAl : ∀ m (hm : m < L) {s t} (_ : s < t) (ht : t ≤ q),
      z ⟨s, by omega⟩ ∈ nodeSet (m + 1) (pref (m + 1) hm) →
      z ⟨t, by omega⟩ ∈ nodeSet (m + 1) (pref (m + 1) hm) → z ⟨s, by omega⟩ ≠ z ⟨t, by omega⟩ →
      ∃ i ∈ Finset.Ico s t, ∃ hi : i < q, ¬ okS m hm.le ⟨i, hi⟩ := by
    intro m hm s t hst ht hzs hzt hne; by_contra hall; push Not at hall
    let Hm : SimpleGraph V :=
      H₀ ⊔ ⨆ β ∈ leaves, ⨆ (_ : addrPrefixLt (pref (m + 1) hm ∘ Fin.castSucc) β), Ghat β
    obtain ⟨w, hw⟩ := twSubw Hm z len hst.le ht fun i hi h1 h2 => by
      rcases hall i (Finset.mem_Ico.2 ⟨h1, h2⟩) hi with ⟨w₀, hw₀⟩ | ⟨β, hβ, hlt, -, wβ, hwβ⟩
      · exact ⟨w₀.mapLe le_sup_left, by simpa using hw₀⟩
      · have hlt' : addrPrefixLt (pref (m + 1) hm ∘ Fin.castSucc) β := hlt
        have hs' : Ghat β ≤ ⨆ (_ : addrPrefixLt (pref (m + 1) hm ∘ Fin.castSucc) β), Ghat β :=
          le_iSup (fun _ => Ghat β) hlt'
        exact ⟨wβ.mapLe (le_sup_of_le_right (le_iSup₂_of_le β hβ hs')), by simpa using hwβ⟩
    exact (hdist m hm _ _ hzs _ hzt hne w).not_ge
      ((hw ▸ Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (le_of_not_gt hgt))
  have hspl : ∀ m (hm : m < L) (i : Fin q), okS (m + 1) hm i → ¬ okS m hm.le i →
      z i.castSucc ∉ nodeSet (m + 1) (pref (m + 1) hm) ∧
      z i.succ ∉ nodeSet (m + 1) (pref (m + 1) hm) ∧
      z i.castSucc ∈ nodeSet m (pref m hm.le) ∧ z i.succ ∈ nodeSet m (pref m hm.le) := by
    intro m hm i h1 h0
    rcases h1 with hw | ⟨β, hβ, ⟨k, hkm, hkL, heq, hlt⟩, hlen, wβ, hwβ⟩
    · exact (h0 (.inl hw)).elim
    by_cases hk : k < m
    · exact (h0 (.inr ⟨β, hβ, ⟨k, hk, hkL, fun j _ hjL h => heq j (by omega) hjL h, hlt⟩,
        hlen, wβ, hwβ⟩)).elim
    obtain rfl : k = m := by omega
    have hpos : 1 ≤ wβ.length := hwβ ▸ hlen
    have hend : ∀ {u v} (pw : (Ghat β).Walk u v), u ∈ Z → 1 ≤ pw.length → u ∈ nodeSet L β := by
      rintro u v (_ | ⟨ha, _⟩) huS hp; · simp at hp
      exact (hGhat β hβ _ _ ha).1 huS
    have hu : z i.castSucc ∈ nodeSet L β := hend wβ (hz _) hpos
    have hv : z i.succ ∈ nodeSet L β := hend wβ.reverse (hz _) (by simpa using hpos)
    let p := pref k hm.le; let aβ : Fin (k + 1) → ℕ := Fin.snoc p (β ⟨k, hkL⟩)
    have hsβ : nodeSet L β ⊆ nodeSet (k + 1) aβ :=
      twNsSub nodeSet hsub β (L - (k + 1)) (k + 1) (by omega) aβ fun j =>
        Fin.lastCases (by simp [aβ]) (fun j₀ => by
          simpa [aβ, Fin.snoc_castSucc, p, pref] using
            heq j₀.1 (Nat.lt_succ_of_lt j₀.2) (j₀.2.trans hm) j₀.2) j
    have hd := hdisj k hm p (α₀ ⟨k, hkL⟩) (β ⟨k, hkL⟩) hlt.ne
    rw [show Fin.snoc p (α₀ ⟨k, hkL⟩) = pref (k + 1) hm from funext fun j =>
      Fin.lastCases (by simp [pref]) (fun _ => by simp [Fin.snoc_castSucc, p, pref]) j] at hd
    have hsp : nodeSet (k + 1) aβ ⊆ nodeSet k p := by
      simpa [show aβ ∘ Fin.castSucc = p from funext fun _ => by simp [aβ, Fin.snoc_castSucc]]
        using hsub k hm aβ
    exact ⟨fun h => Set.disjoint_left.1 hd h (hsβ hu), fun h => Set.disjoint_left.1 hd h (hsβ hv),
      hsp (hsβ hu), hsp (hsβ hv)⟩
  have hind : ∀ m, 1 ≤ m → ∀ (hm : m ≤ L) {s t} (_ : s < t) (ht : t ≤ q),
      z ⟨s, by omega⟩ ∈ nodeSet m (pref m hm) → z ⟨t, by omega⟩ ∈ nodeSet m (pref m hm) →
      z ⟨s, by omega⟩ ≠ z ⟨t, by omega⟩ →
      (∀ i (hi : i < q), s ≤ i → i < t → okS m hm ⟨i, hi⟩) → 2 ^ (m + 1) - 1 ≤ t - s := by
    intro m hm1; induction m with
    | zero => omega
    | succ k ih =>
      intro hk s t hst ht hzs hzt hne hok; rcases k with _ | k
      · obtain ⟨i, him, hiq, hn⟩ := hnAl 0 hk hst ht hzs hzt hne
        obtain ⟨h1, h2, -, -⟩ := hspl 0 hk ⟨i, hiq⟩
          (hok i hiq (Finset.mem_Ico.1 him).1 (Finset.mem_Ico.1 him).2) hn
        have : i ≠ s := fun e => h1 (e ▸ hzs)
        have : i + 1 ≠ t := fun e => h2 (by convert hzt using 2; ext; exact e)
        have := Finset.mem_Ico.1 him; change 3 ≤ t - s; omega
      · let bad := (Finset.Ico s t).filter fun i => ∃ hi : i < q, ¬ okS (k + 1) (by omega) ⟨i, hi⟩
        have hnb : bad.Nonempty := by
          obtain ⟨i, him, hiq, hn⟩ := hnAl (k + 1) hk hst ht hzs hzt hne
          exact ⟨i, twMF.2 ⟨him, hiq, hn⟩⟩
        have hm1' := twMF.1 (bad.min'_mem hnb)
        have hm2' := twMF.1 (bad.max'_mem hnb)
        have hc1 := Finset.mem_Ico.1 hm1'.1; have hc2 := Finset.mem_Ico.1 hm2'.1
        have h12 : bad.min' hnb ≤ bad.max' hnb := bad.min'_le _ (bad.max'_mem hnb)
        rcases hm1'.2 with ⟨hq1, hn1⟩; rcases hm2'.2 with ⟨hq2, hn2⟩
        obtain ⟨h1n, -, h1i, -⟩ := hspl (k + 1) hk ⟨_, hq1⟩ (hok _ hq1 hc1.1 hc1.2) hn1
        obtain ⟨-, h2n, -, h2i⟩ := hspl (k + 1) hk ⟨_, hq2⟩ (hok _ hq2 hc2.1 hc2.2) hn2
        have hnl : z ⟨s, by omega⟩ ≠ z ⟨bad.min' hnb, by omega⟩ := fun e => h1n (e ▸ hzs)
        have hnr : z ⟨bad.max' hnb + 1, by omega⟩ ≠ z ⟨t, by omega⟩ := fun e => h2n (e.symm ▸ hzt)
        have hll : s < bad.min' hnb :=
          Nat.lt_of_le_of_ne hc1.1 fun e => hnl (congrArg z (Fin.ext e))
        have hlr : bad.max' hnb + 1 < t :=
          Nat.lt_of_le_of_ne hc2.2 fun e => hnr (congrArg z (Fin.ext e))
        have hl := ih (by omega) (by omega) hll (by omega) (hsub _ hk _ hzs) h1i hnl
          fun i hi a b => by
            by_contra hn; exact (bad.min'_le i (twMF.2
              ⟨Finset.mem_Ico.2 ⟨a, by omega⟩, hi, hn⟩)).not_gt b
        have hr := ih (by omega) (by omega) hlr ht h2i (hsub _ hk _ hzt) hnr
          fun i hi a b => by
            by_contra hn; have := bad.le_max' i (twMF.2
              ⟨Finset.mem_Ico.2 ⟨by omega, b⟩, hi, hn⟩); omega
        have : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
        have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
        omega
  simpa using hind L hL le_rfl hq le_rfl hz0 hzq hzne fun i hi _ _ => hstep ⟨i, hi⟩

private theorem twInl {A B : Type*} [DecidableEq A] [DecidableEq B] {S₀ : Finset A} {B₀ : Finset B}
    {a : A} : Sum.inl a ∈ sumFinset S₀ B₀ ↔ a ∈ S₀ := by simp [sumFinset]

private theorem twInr {A B : Type*} [DecidableEq A] [DecidableEq B] {S₀ : Finset A} {B₀ : Finset B}
    {b : B} : Sum.inr b ∈ sumFinset S₀ B₀ ↔ b ∈ B₀ := by simp [sumFinset]

private theorem twSumCard {A B : Type*} [DecidableEq A] [DecidableEq B] (S₀ : Finset A)
    (B₀ : Finset B) : (sumFinset S₀ B₀).card = S₀.card + B₀.card := by
  rw [sumFinset, Finset.card_union_of_disjoint (by simp [Finset.disjoint_left])]; simp

open scoped Classical in
private noncomputable def twCc {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset G.ConnectedComponent := Finset.univ.image G.connectedComponentMk

open scoped Classical in
private theorem twMCc {V : Type*} [Fintype V] (G : SimpleGraph V) (K : G.ConnectedComponent) :
    K ∈ twCc G := by obtain ⟨v, rfl⟩ := K.exists_rep; exact Finset.mem_image_of_mem _ (by simp)

open scoped Classical in
private theorem twBecL {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {F : SimpleGraph (A ⊕ B)} (hbip : IsSumBipartite F) {S₀ : Finset A} {B₀ : Finset B}
    (hsupp : ∀ u v, F.Adj u v → u ∈ sumFinset S₀ B₀ ∧ v ∈ sumFinset S₀ B₀) :
    bipEdgeCount F S₀ B₀ = ∑ a ∈ S₀, F.degree (.inl a) := by
  unfold bipEdgeCount; rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.card_filter, ← F.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun b _ => .inr b)
    (fun b hb => (F.mem_neighborFinset _ _).2 (twMF.1 hb).2)
    (fun _ _ _ _ => Sum.inr.inj) fun v hv => ?_
  have ha := (F.mem_neighborFinset _ _).1 hv
  rcases v with a' | b
  · exact (hbip.1 a a' ha).elim
  · exact ⟨b, twMF.2 ⟨twInr.1 (hsupp _ _ ha).2, ha⟩, rfl⟩

open scoped Classical in
private theorem twBecR {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {F : SimpleGraph (A ⊕ B)} (hbip : IsSumBipartite F) {S₀ : Finset A} {B₀ : Finset B}
    (hsupp : ∀ u v, F.Adj u v → u ∈ sumFinset S₀ B₀ ∧ v ∈ sumFinset S₀ B₀) :
    bipEdgeCount F S₀ B₀ = ∑ b ∈ B₀, F.degree (.inr b) := by
  unfold bipEdgeCount; rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.card_filter, ← F.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ => .inl a)
    (fun a ha => (F.mem_neighborFinset _ _).2 (twMF.1 ha).2.symm)
    (fun _ _ _ _ => Sum.inl.inj) fun v hv => ?_
  have ha := (F.mem_neighborFinset _ _).1 hv
  rcases v with a | b'
  · exact ⟨a, twMF.2 ⟨twInl.1 (hsupp _ _ ha).2, ha.symm⟩, rfl⟩
  · exact (hbip.2 b b' ha).elim

open scoped Classical in
private theorem twCyc2 {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    (SimpleGraph.fromEdgeSet {e : Sym2 V | e ∈ c.edges}).degree x = 2 := by
  let c' := c.rotate x hx; have hc' : c'.IsCycle := hc.rotate hx
  have hlen := hc'.three_le_length
  cases h1 : c' with
  | nil => simp [h1] at hlen
  | cons ha₁ p =>
    rename_i u₁
    have hpr : 2 ≤ p.reverse.length := by simp [h1] at hlen; simpa using by omega
    cases h2 : p.reverse with
    | nil => simp [h2] at hpr
    | cons ha₂ q =>
      rename_i u₂
      have hp : p = q.reverse.concat ha₂.symm := by
        simpa [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.concat_eq_append] using
          congrArg SimpleGraph.Walk.reverse h2
      have heE : c'.edges = s(x, u₁) :: (q.reverse.edges ++ [s(u₂, x)]) := by
        simp [h1, hp, SimpleGraph.Walk.edges_concat]
      have hnd := hc'.edges_nodup; rw [heE] at hnd
      have hne : u₁ ≠ u₂ := fun e => (List.nodup_cons.1 hnd).1 (by simp [e, Sym2.eq_swap])
      have hnq : x ∉ q.reverse.support := fun hxq => by
        have hs := hc'.support_nodup
        rw [show c'.support.tail = q.reverse.support ++ [x] by
          simp [h1, hp, SimpleGraph.Walk.support_concat], List.nodup_append] at hs
        exact hs.2.2 x hxq x (List.mem_singleton_self x) rfl
      rw [← SimpleGraph.card_neighborFinset_eq_degree, show (SimpleGraph.fromEdgeSet
          {e | e ∈ c.edges}).neighborFinset x = {u₁, u₂} from ?_, Finset.card_pair hne]
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.fromEdgeSet_adj]
      change (s(x, w) ∈ c.edges ∧ x ≠ w) ↔ w = u₁ ∨ w = u₂
      rw [← (c.rotate_edges x hx).perm.mem_iff, heE]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      refine ⟨?_, ?_⟩
      · rintro ⟨h | h | h, hw⟩
        · exact (Sym2.eq_iff.1 h).elim (fun h => .inl h.2) fun h => (hw h.2.symm).elim
        · exact (hnq (q.reverse.fst_mem_support_of_mem_edges h)).elim
        · exact (Sym2.eq_iff.1 h).elim (fun h => (hw h.2.symm).elim) fun h => .inr h.2
      · rintro (rfl | rfl)
        · exact ⟨.inl rfl, ha₁.ne⟩
        · exact ⟨.inr (.inr Sym2.eq_swap), ha₂.ne⟩

private theorem chordLight_of_hasPathBound {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {G : SimpleGraph (A ⊕ B)} {r : ℕ}
    (_ : 3 ≤ r) (hbip : IsSumBipartite G) (hpb : HasPathBound G r) :
    Erdos642.CyclesHaveMoreVerticesThanChords G := by
  classical
  intro v c hc
  let Vc := c.support.toFinset
  let S₀ := Finset.univ.filter fun a : A => Sum.inl a ∈ Vc
  let B₀ := Finset.univ.filter fun b : B => Sum.inr b ∈ Vc
  have hsum : sumFinset S₀ B₀ = Vc := by ext (_ | _) <;> simp [sumFinset, S₀, B₀]
  obtain ⟨F, hFd⟩ : ∃ F : SimpleGraph (A ⊕ B), F = .fromEdgeSet {e | e ∈ c.edges} := ⟨_, rfl⟩
  have hFG : F ≤ G := fun _ _ h =>
    G.mem_edgeSet.1 (c.edges_subset_edgeSet ((SimpleGraph.fromEdgeSet_adj _).1 (hFd ▸ h)).1)
  have hFb : IsSumBipartite F := ⟨fun _ _ h => hbip.1 _ _ (hFG h), fun _ _ h => hbip.2 _ _ (hFG h)⟩
  have hsp : ∀ u w, F.Adj u w → u ∈ sumFinset S₀ B₀ ∧ w ∈ sumFinset S₀ B₀ := fun u w h => by
    have he := ((SimpleGraph.fromEdgeSet_adj _).1 (hFd ▸ h)).1; rw [hsum]
    exact ⟨List.mem_toFinset.2 (c.fst_mem_support_of_mem_edges he),
      List.mem_toFinset.2 (c.snd_mem_support_of_mem_edges he)⟩
  have hdA : ∀ a ∈ S₀, F.degree (.inl a) = 2 := fun a ha => by
    subst hFd; convert twCyc2 hc (List.mem_toFinset.1 (twMF.1 ha).2)
  have hdB : ∀ b ∈ B₀, F.degree (.inr b) = 2 := fun b hb => by
    subst hFd; convert twCyc2 hc (List.mem_toFinset.1 (twMF.1 hb).2)
  have hSne : S₀.Nonempty := by
    have hl := hc.three_le_length
    cases h1 : c with
    | nil => simp [h1] at hl
    | cons ha p =>
      rename_i w; rcases v with a | b
      · exact ⟨a, twMF.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 c.start_mem_support⟩⟩
      · rcases w with a | b'
        · exact ⟨a, twMF.2 ⟨Finset.mem_univ _,
            List.mem_toFinset.2 (by simp [h1, p.start_mem_support])⟩⟩
        · exact (hbip.2 b b' ha).elim
  have hpe : ∀ {x y} (q : G.Walk x y), (∀ e ∈ q.edges, e ∈ c.edges) →
      ∀ (hx : x ∈ sumFinset S₀ B₀) (hy : y ∈ sumFinset S₀ B₀),
      (F.induce (sumFinset S₀ B₀ : Set _)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y q; induction q with
    | nil => intro _ _ _; exact .refl _
    | cons ha _ ih =>
      intro hq hx hy
      have hf : F.Adj _ _ := hFd.symm ▸ (SimpleGraph.fromEdgeSet_adj _).2 ⟨hq _ (by simp), ha.ne⟩
      have hf' : (F.induce (sumFinset S₀ B₀ : Set _)).Adj ⟨_, hx⟩ ⟨_, (hsp _ _ hf).2⟩ := hf
      exact hf'.reachable.trans (ih (fun e he => hq e (by simp [he])) (hsp _ _ hf).2 hy)
  have hvm : v ∈ sumFinset S₀ B₀ := hsum.symm ▸ List.mem_toFinset.2 c.start_mem_support
  have hsys : HasSpanningSystem G 0 S₀ B₀ :=
    ⟨F, hFG, hsp, hdA, fun b hb => (hdB b hb).le,
      Finset.sum_eq_zero fun b hb => by simp [hdB b hb], fun _ => ⟨hSne,
        { preconnected := fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ =>
            let c₁ := List.mem_toFinset.1 (show u₁ ∈ Vc by rwa [← hsum])
            let c₂ := List.mem_toFinset.1 (show u₂ ∈ Vc by rwa [← hsum])
            (hpe (c.takeUntil u₁ c₁) (c.edges_takeUntil_subset_edges c₁) hvm h₁).symm.trans
              (hpe (c.takeUntil u₂ c₂) (c.edges_takeUntil_subset_edges c₂) hvm h₂)
          nonempty := ⟨⟨v, hvm⟩⟩ }⟩, by omega⟩
  have hceq : S₀.card = B₀.card := by
    have h1 := twBecL hFb hsp; have h2 := twBecR hFb hsp
    rw [Finset.sum_congr rfl hdA] at h1; rw [Finset.sum_congr rfl hdB] at h2
    simp only [Finset.sum_const, smul_eq_mul] at h1 h2; omega
  have hcl : c.length = 2 * S₀.card := by
    have hvc : Vc.card = S₀.card + B₀.card := hsum ▸ twSumCard S₀ B₀
    have hse : c.support.tail.toFinset = Vc := by
      ext u; cases h1 : c with
      | nil => exact (hc.ne_nil h1).elim
      | cons _ p =>
        simp only [Vc, h1, List.mem_toFinset, SimpleGraph.Walk.support_cons, List.tail_cons,
          List.mem_cons]
        exact ⟨.inr, fun h => h.elim (fun e => e ▸ p.end_mem_support) id⟩
    have htl : c.support.tail.length = c.length := by
      have := c.length_support; cases hs : c.support <;> simp_all
    rw [← hse, List.toFinset_card_of_nodup hc.support_nodup, htl] at hvc; omega
  have hbd : bipEdgeCount G S₀ B₀ < 4 * S₀.card := by
    have h := hpb 0 S₀ B₀ hsys; simp only [Nat.cast_zero, mul_zero, add_zero] at h
    have : (0 : ℚ) < etaR r := by unfold etaR; positivity
    have : (0 : ℚ) < S₀.card := Nat.cast_pos.2 hSne.card_pos
    exact_mod_cast (show (bipEdgeCount G S₀ B₀ : ℚ) < 4 * S₀.card by nlinarith)
  let indE := G.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ Vc
  have hiC : bipEdgeCount G S₀ B₀ = indE.card := by
    refine Finset.card_bij (fun ab _ => s(.inl ab.1, .inr ab.2)) (fun ab h => ?_)
      (fun _ _ _ _ h => ?_) fun e he => ?_
    · obtain ⟨hp, ha⟩ := twMF.1 h; obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      refine twMF.2 ⟨G.mem_edgeFinset.2 ha, fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact (twMF.1 h1).2
      · exact (twMF.1 h2).2
    · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
    · rcases e with ⟨u, w⟩; obtain ⟨hg, hm⟩ := twMF.1 he
      have ha : G.Adj u w := G.mem_edgeFinset.1 hg
      rcases u with a | b <;> rcases w with a' | b'
      · exact (hbip.1 a a' ha).elim
      · exact ⟨(a, b'), twMF.2 ⟨Finset.mem_product.2
          ⟨twMF.2 ⟨by simp, hm _ (Sym2.mem_mk_left _ _)⟩,
           twMF.2 ⟨by simp, hm _ (Sym2.mem_mk_right _ _)⟩⟩, ha⟩, rfl⟩
      · exact ⟨(a', b), twMF.2 ⟨Finset.mem_product.2
          ⟨twMF.2 ⟨by simp, hm _ (Sym2.mem_mk_right _ _)⟩,
           twMF.2 ⟨by simp, hm _ (Sym2.mem_mk_left _ _)⟩⟩, ha.symm⟩, Sym2.eq_swap⟩
      · exact (hbip.2 b b' ha).elim
  let chF := indE.filter fun e => e ∉ c.edges
  have hle : chF.card + c.length ≤ bipEdgeCount G S₀ B₀ := by
    rw [hiC, show c.length = c.edges.toFinset.card by
        rw [List.toFinset_card_of_nodup hc.edges_nodup, c.length_edges],
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun e h1 h2 =>
        (show e ∉ c.edges from (twMF.1 h1).2) (List.mem_toFinset.1 h2))]
    refine Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) fun e he => ?_)
    have hc' := List.mem_toFinset.1 he; rcases e with ⟨u, w⟩
    refine twMF.2 ⟨G.mem_edgeFinset.2 (c.edges_subset_edgeSet hc'), fun x hx => ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact List.mem_toFinset.2 (c.fst_mem_support_of_mem_edges hc')
    · exact List.mem_toFinset.2 (c.snd_mem_support_of_mem_edges hc')
  have hch : {e : Sym2 (A ⊕ B) | c.IsChord e} = (chF : Set _) := by
    ext ⟨u, w⟩; change c.IsChord s(u, w) ↔ s(u, w) ∈ chF
    simp only [SimpleGraph.Walk.IsChord, chF, indE, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Vc, List.mem_toFinset, Sym2.lift_mk, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨a, b, d, e⟩ => ⟨⟨a, d, e⟩, b⟩, fun ⟨⟨a, d, e⟩, b⟩ => ⟨a, b, d, e⟩⟩
  rw [hch, Set.ncard_coe_finset]; omega

private theorem twESuc {r : ℕ} (hr : 3 ≤ r) : etaR (r + 1) = etaR r / 4 := by
  unfold etaR; rw [show r + 1 - 3 = r - 3 + 1 by omega, pow_succ]; ring

private theorem twEPos (r : ℕ) : (0 : ℚ) < etaR r := by unfold etaR; positivity

private theorem twEHalf (r : ℕ) : etaR r ≤ 1 / 2 := by
  unfold etaR; have : (1 : ℚ) ≤ 4 ^ (r - 3) := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private theorem twCSuc {r : ℕ} (hr : 3 ≤ r) : capC (r + 1) = 6 * capC r := by
  unfold capC; rw [show r + 1 - 3 = r - 3 + 1 by omega, pow_succ]; ring

private theorem twC9 (r : ℕ) : 9 ≤ capC r :=
  Nat.le_mul_of_pos_right 9 (Nat.one_le_pow _ _ (by omega))

private theorem twCLin {r : ℕ} (hr : 3 ≤ r) : 2 * (r + 1) < capC r ∧ 2 * r + 6 < 4 * capC r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  have : 2 * k + 8 < 9 * 6 ^ k := by
    induction k with | zero => norm_num | succ _ _ => rw [pow_succ]; omega
  simp only [capC, Nat.add_sub_cancel]; omega

open scoped Classical in
private theorem twTrDDeg {V : Type*} [Fintype V] (H : SimpleGraph V)
    (c : H.ConnectedComponent) (x : c.supp) : (H.induce c.supp).degree x = H.degree x.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1)
    (fun _ hy => (H.mem_neighborFinset _ _).2 (((H.induce c.supp).mem_neighborFinset _ _).1 hy))
    (fun _ _ _ _ => Subtype.ext) fun w hw => ?_
  have ha := (H.mem_neighborFinset _ _).1 hw
  exact ⟨⟨w, (SimpleGraph.ConnectedComponent.eq.2 ha.reachable.symm).trans x.2⟩,
    ((H.induce c.supp).mem_neighborFinset _ _).2 ha, rfl⟩

open scoped Classical in
private theorem twTrD {V : Type*} [Fintype V] {H : SimpleGraph V} (hac : H.IsAcyclic)
    (K : H.ConnectedComponent) :
    ∑ v ∈ Finset.univ.filter (H.connectedComponentMk · = K), H.degree v + 2 =
      2 * (Finset.univ.filter (H.connectedComponentMk · = K)).card := by
  have hce : (H.induce K.supp).edgeFinset.card + 1 = Fintype.card K.supp :=
    SimpleGraph.IsTree.card_edgeFinset (hac.isTree_connectedComponent K)
  have hhs : ∑ x : K.supp, (H.induce K.supp).degree x = 2 * (H.induce K.supp).edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges (H.induce K.supp)
  have hcu : Fintype.card K.supp = (Finset.univ.filter (H.connectedComponentMk · = K)).card := by
    convert Fintype.card_of_subtype (Finset.univ.filter (H.connectedComponentMk · = K))
      fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)) using 2; rfl
  have hde : ∑ x : K.supp, (H.induce K.supp).degree x =
      ∑ v ∈ Finset.univ.filter (H.connectedComponentMk · = K), H.degree v :=
    Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ => Subtype.ext) (fun _ hv => ⟨⟨_, (Finset.mem_filter.1 hv).2⟩,
        Finset.mem_univ _, rfl⟩) fun x _ => twTrDDeg H K x
  omega

open scoped Classical in
private theorem twWEnd {A B : Type*} [DecidableEq A] [DecidableEq B] {H : SimpleGraph (A ⊕ B)}
    {S₀ : Finset A} {B₀ : Finset B}
    (hsp : ∀ u v, H.Adj u v → u ∈ sumFinset S₀ B₀ ∧ v ∈ sumFinset S₀ B₀) {u v : A ⊕ B}
    (hu : u ∈ sumFinset S₀ B₀) (hr : H.Reachable u v) : v ∈ sumFinset S₀ B₀ := by
  obtain ⟨w⟩ := hr; induction w with | nil => exact hu | cons ha _ ih => exact ih (hsp _ _ ha).2

open scoped Classical in
private theorem twDegBal {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {F : SimpleGraph (A ⊕ B)} (hFb : IsSumBipartite F) {S₀ : Finset A} {B₀ : Finset B}
    (hsp : ∀ u v, F.Adj u v → u ∈ sumFinset S₀ B₀ ∧ v ∈ sumFinset S₀ B₀)
    (hdA : ∀ a ∈ S₀, F.degree (.inl a) = 2) (hdB : ∀ b ∈ B₀, F.degree (.inr b) ≤ 2) :
    ∑ b ∈ B₀, F.degree (.inr b) = 2 * S₀.card ∧
      ∑ b ∈ B₀, (2 - F.degree (.inr b)) = 2 * (B₀.card - S₀.card) ∧ S₀.card ≤ B₀.card := by
  have hl : ∑ b ∈ B₀, F.degree (.inr b) = 2 * S₀.card := by
    rw [← twBecR hFb hsp, twBecL hFb hsp, Finset.sum_congr rfl hdA]; simp [mul_comm]
  have ht : ∑ b ∈ B₀, (2 - F.degree (.inr b)) + ∑ b ∈ B₀, F.degree (.inr b) = 2 * B₀.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun b hb => Nat.sub_add_cancel (hdB b hb)]
    simp [mul_comm]
  exact ⟨hl, by omega, by omega⟩

private theorem twSpC {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {G : SimpleGraph (A ⊕ B)} (hbip : IsSumBipartite G) {p : ℕ} {S₀ : Finset A} {B₀ : Finset B}
    (hsys : HasSpanningSystem G p S₀ B₀) : B₀.card = S₀.card + p := by
  classical
  rcases hsys with ⟨F, hFG, hsp, hdA, hdB, hsB, -, -⟩
  obtain ⟨-, h2, h3⟩ := twDegBal ⟨fun _ _ h => hbip.1 _ _ (hFG h), fun _ _ h => hbip.2 _ _ (hFG h)⟩
    hsp hdA hdB
  omega

open scoped Classical in
private theorem twAcSp {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {G F : SimpleGraph (A ⊕ B)} (hbip : IsSumBipartite G) (hFG : F ≤ G) {S₀ : Finset A}
    {B₀ : Finset B} (hsp : ∀ u v, F.Adj u v → u ∈ sumFinset S₀ B₀ ∧ v ∈ sumFinset S₀ B₀)
    (hdA : ∀ a ∈ S₀, F.degree (.inl a) = 2) (hdB : ∀ b ∈ B₀, F.degree (.inr b) ≤ 2)
    (hac : F.IsAcyclic) (hne : B₀.Nonempty) :
    S₀.card < B₀.card ∧ HasSpanningSystem G (B₀.card - S₀.card) S₀ B₀ ∧
      ((∀ b ∈ B₀, 1 ≤ F.degree (.inr b)) → B₀.card - S₀.card ≤ S₀.card) := by
  obtain ⟨h1, h2, _⟩ := twDegBal ⟨fun _ _ h => hbip.1 _ _ (hFG h), fun _ _ h => hbip.2 _ _ (hFG h)⟩
    hsp hdA hdB
  have hpos : 0 < ∑ b ∈ B₀, (2 - F.degree (.inr b)) := by
    obtain ⟨b₀, hb₀⟩ := hne
    have hU := twTrD hac (F.connectedComponentMk (.inr b₀))
    let Ub := Finset.univ.filter (F.connectedComponentMk · = F.connectedComponentMk (.inr b₀))
    obtain ⟨v, hvU, hvlt⟩ : ∃ v ∈ Ub, F.degree v < 2 := by
      by_contra hall; push Not at hall
      have : 2 * Ub.card ≤ ∑ v ∈ Ub, F.degree v := by
        simpa [mul_comm] using Finset.sum_le_sum hall
      have ht := twTrD hac (F.connectedComponentMk (.inr b₀))
      change ∑ v ∈ Ub, _ + 2 = 2 * Ub.card at ht
      omega
    have hvm := twWEnd hsp (twInr.2 hb₀)
      (SimpleGraph.ConnectedComponent.eq.1 (twMF.1 hvU).2.symm)
    rcases v with a | b
    · rw [hdA a (twInl.1 hvm)] at hvlt; omega
    · exact Nat.lt_of_lt_of_le (by omega)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (twInr.1 hvm))
  refine ⟨by omega, ⟨F, hFG, hsp, hdA, hdB, h2, by omega, fun _ => hac⟩, fun hg1 => ?_⟩
  have : B₀.card ≤ ∑ b ∈ B₀, F.degree (.inr b) := by simpa using Finset.sum_le_sum hg1
  omega

open scoped Classical in
private theorem twCycC {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {F : SimpleGraph (A ⊕ B)} {p : ℕ} {S₀ : Finset A} {B₀ : Finset B}
    (hdA : ∀ a ∈ S₀, F.degree (.inl a) = 2) (hdB : ∀ b ∈ B₀, F.degree (.inr b) ≤ 2)
    (hp0 : p = 0 → S₀.Nonempty ∧ (F.induce (sumFinset S₀ B₀ : Set _)).Connected)
    (hp1 : 1 ≤ p → F.IsAcyclic) {y v : A ⊕ B} (hy : y ∈ sumFinset S₀ B₀)
    (hv : v ∈ sumFinset S₀ B₀) {c : F.Walk v v} (hc : c.IsCycle) : y ∈ c.support := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · by_contra hyn; obtain ⟨w⟩ := (hp0 rfl).2.preconnected ⟨y, hy⟩ ⟨v, hv⟩
    have go : ∀ {q₁ q₂} (_ : (F.induce (sumFinset S₀ B₀ : Set _)).Walk q₁ q₂),
        q₁.1 ∉ c.support → q₂.1 ∈ c.support → False := by
      intro q₁ q₂ pw; induction pw with
      | nil => exact fun h1 h2 => h1 h2
      | @cons a₁ a₂ _ ha _ ih =>
        intro h1 h2; by_cases hm : a₂.1 ∈ c.support
        · obtain ⟨Fc, hFc⟩ : ∃ Fc : SimpleGraph (A ⊕ B), Fc = .fromEdgeSet {e | e ∈ c.edges} :=
            ⟨_, rfl⟩
          have hins : insert a₁.1 (Fc.neighborFinset a₂.1) ⊆ F.neighborFinset a₂.1 :=
            Finset.insert_subset ((F.mem_neighborFinset _ _).2 ha.symm) fun z hz =>
              (F.mem_neighborFinset _ _).2 (F.mem_edgeSet.1 (c.edges_subset_edgeSet
                ((SimpleGraph.fromEdgeSet_adj _).1 (hFc ▸ (Fc.mem_neighborFinset _ _).1 hz)).1))
          have hnn : a₁.1 ∉ Fc.neighborFinset a₂.1 := fun hz => h1 (c.snd_mem_support_of_mem_edges
            ((SimpleGraph.fromEdgeSet_adj _).1 (hFc ▸ (Fc.mem_neighborFinset _ _).1 hz)).1)
          have h3 := Finset.card_le_card hins
          rw [Finset.card_insert_of_notMem hnn, Fc.card_neighborFinset_eq_degree,
            F.card_neighborFinset_eq_degree, show Fc.degree a₂.1 = 2 by
              subst hFc; convert twCyc2 hc hm] at h3
          have : F.degree a₂.1 ≤ 2 := by
            rcases a₂ with ⟨a | b, hu⟩
            · exact (hdA a (twInl.1 hu)).le
            · exact hdB b (twInr.1 hu)
          omega
        · exact ih hm h2
    exact go w hyn c.start_mem_support
  · exact (hp1 hp c hc).elim

private theorem twDamp {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {G : SimpleGraph (A ⊕ B)} {r M N p c₀ : ℕ} {γ ε₀ : ℚ} (hr : 3 ≤ r) (hbip : IsSumBipartite G)
    (hpb : HasPathBound G r) (hsp : IsTreeSparse G (γ * M) ε₀) (hγ0 : 0 < γ) (hε0 : 0 < ε₀)
    (hε1 : ε₀ ≤ 1 / 32) (hNL : (N : ℚ) ≤ etaR r * γ / (8 * capC r) * M) (hp1 : 1 ≤ p)
    (hpN : p ≤ N) {S₀ : Finset A} {B₀ : Finset B} (hsle : p ≤ S₀.card)
    (hsys : HasSpanningSystem G p S₀ B₀) (hc1 : c₀ ≤ S₀.card + p) (hc2 : c₀ ≤ N) :
    (bipEdgeCount G S₀ B₀ : ℚ) + c₀ - (4 - etaR (r + 1)) * S₀.card ≤
      3 / 2 * p - etaR r / 4 * (S₀.card - p) := by
  classical
  let W := sumFinset S₀ B₀
  have hWc : W.card = 2 * S₀.card + p := by
    change (sumFinset S₀ B₀).card = _; rw [twSumCard, twSpC hbip hsys]; omega
  have hes := twESuc hr; have hep := twEPos r; have heh := twEHalf r
  have hC9 : (9 : ℚ) ≤ capC r := by exact_mod_cast twC9 r
  by_cases hcs : (W.card : ℚ) ≤ γ * M
  · let GW := G.induce (W : Set (A ⊕ B))
    let cS : GW.ConnectedComponent → Finset (A ⊕ B) := fun K =>
      W.filter fun u => ∃ hu : u ∈ W, GW.connectedComponentMk ⟨u, hu⟩ = K
    have hcB : ∀ K, (inducedEdgeCount G (cS K) : ℚ) ≤ (1 + ε₀) * (cS K).card := fun K => by
      obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := K.exists_rep
      set SK := cS (GW.connectedComponentMk ⟨u₀, hu₀⟩)
      have huS : u₀ ∈ SK := twMF.2 ⟨hu₀, hu₀, rfl⟩
      have hcn : (G.induce (SK : Set _)).Connected :=
        { preconnected := fun ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => by
            obtain ⟨_, k₁⟩ := (twMF.1 h₁).2
            obtain ⟨_, k₂⟩ := (twMF.1 h₂).2
            obtain ⟨pw⟩ := SimpleGraph.ConnectedComponent.eq.1 (k₁.trans k₂.symm)
            have lf : ∀ {q₁ q₂} (_ : GW.Walk q₁ q₂) (a : q₁.1 ∈ SK) (b : q₂.1 ∈ SK),
                (G.induce (SK : Set _)).Reachable ⟨q₁.1, a⟩ ⟨q₂.1, b⟩ := by
              intro q₁ q₂ qw; induction qw with
              | nil => intro _ _; exact .refl _
              | @cons y₁ y₂ _ ha _ ih =>
                intro a b; obtain ⟨_, yk⟩ := (twMF.1 a).2
                have a₂ : y₂.1 ∈ SK := twMF.2 ⟨y₂.2, y₂.2,
                  (SimpleGraph.ConnectedComponent.eq.2 ha.reachable.symm).trans yk⟩
                exact (show (G.induce (SK : Set _)).Adj ⟨_, _⟩ ⟨_, a₂⟩ from ha).reachable.trans
                  (ih a₂ b)
            exact lf pw h₁ h₂
          nonempty := ⟨⟨u₀, huS⟩⟩ }
      have hts := hsp SK ⟨u₀, huS⟩
        ((Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))).trans hcs) hcn
      have : 1 ≤ SK.card := Finset.card_pos.2 ⟨u₀, huS⟩
      have hq : (inducedEdgeCount G SK : ℚ) + 1 ≤ SK.card + Nat.floor (ε₀ * SK.card) := by
        exact_mod_cast (show inducedEdgeCount G SK + 1 ≤ SK.card + ⌊ε₀ * SK.card⌋₊ by omega)
      have hf := Nat.floor_le (show (0 : ℚ) ≤ ε₀ * SK.card by positivity)
      change (inducedEdgeCount G SK : ℚ) ≤ (1 + ε₀) * SK.card; linarith
    have hcS : ∑ K ∈ twCc GW, (cS K).card = W.card := by
      rw [← Finset.card_biUnion fun _ _ _ _ hne => Finset.disjoint_left.2 fun _ h1 h2 =>
        hne ((twMF.1 h1).2.2.symm.trans (twMF.1 h2).2.2)]
      congr 1; ext u; simp only [Finset.mem_biUnion, cS, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, twMCc GW _, h, h, rfl⟩⟩
    have heL : bipEdgeCount G S₀ B₀ ≤ ∑ K ∈ twCc GW, inducedEdgeCount G (cS K) := by
      unfold bipEdgeCount inducedEdgeCount; rw [← Finset.card_sigma]
      let E₀ := (S₀ ×ˢ B₀).filter fun ab => G.Adj (.inl ab.1) (.inr ab.2)
      let T₀ := (twCc GW).sigma fun K => (G.induce (cS K : Set _)).edgeFinset
      let f : E₀ → T₀ := fun ab =>
        let hp := Finset.mem_product.1 (twMF.1 ab.2).1
        let ha := (twMF.1 ab.2).2
        let w1 : Sum.inl ab.1.1 ∈ W := twInl.2 hp.1
        let w2 : Sum.inr ab.1.2 ∈ W := twInr.2 hp.2
        ⟨⟨GW.connectedComponentMk ⟨_, w1⟩, s(⟨_, twMF.2 ⟨w1, w1, rfl⟩⟩,
          ⟨_, twMF.2 ⟨w2, w2, SimpleGraph.ConnectedComponent.eq.2
            (SimpleGraph.Adj.reachable (G := GW) ha.symm)⟩⟩)⟩,
          Finset.mem_sigma.2 ⟨twMCc GW _, SimpleGraph.mem_edgeFinset.2 ha⟩⟩
      have hi : Function.Injective f :=
        Function.Injective.of_comp (f := fun t : T₀ => Sym2.map Subtype.val t.1.2) fun x y h => by
          rcases Sym2.eq_iff.1 (h : s(Sum.inl x.1.1, Sum.inr x.1.2) = s(_, _)) with
            ⟨a, b⟩ | ⟨a, -⟩
          · exact Subtype.ext (Prod.ext (Sum.inl.inj a) (Sum.inr.inj b))
          · cases a
      have hfc := Fintype.card_le_of_injective f hi
      simp only [Fintype.card_coe] at hfc; exact hfc
    have heQ : (bipEdgeCount G S₀ B₀ : ℚ) ≤ (1 + ε₀) * (2 * S₀.card + p) :=
      calc (bipEdgeCount G S₀ B₀ : ℚ) ≤ ∑ K ∈ twCc GW, (inducedEdgeCount G (cS K) : ℚ) := by
            exact_mod_cast heL
        _ ≤ ∑ K ∈ twCc GW, (1 + ε₀) * (cS K).card := Finset.sum_le_sum fun K _ => hcB K
        _ = (1 + ε₀) * (2 * S₀.card + p) := by
            rw [← Finset.mul_sum, show (∑ K ∈ twCc GW, ((cS K).card : ℚ)) = 2 * S₀.card + p by
              exact_mod_cast hcS.trans hWc]
    have : (c₀ : ℚ) ≤ S₀.card + p := by exact_mod_cast hc1
    have : (p : ℚ) ≤ S₀.card := by exact_mod_cast hsle
    have : (0 : ℚ) ≤ p := Nat.cast_nonneg p
    rw [hes]; nlinarith
  · push Not at hcs
    have h8C : (0 : ℚ) < 8 * capC r := by positivity
    have h8N : 8 * (capC r : ℚ) * N ≤ etaR r * (γ * M) := by
      have := mul_le_mul_of_nonneg_left hNL h8C.le
      have : 8 * (capC r : ℚ) * (etaR r * γ / (8 * capC r) * M) = etaR r * (γ * M) := by field_simp
      linarith
    have hgm : (0 : ℚ) ≤ γ * M := by positivity
    have : (N : ℚ) ≤ 1 / 144 * (γ * M) := by nlinarith
    have : (p : ℚ) ≤ N := by exact_mod_cast hpN
    have : (c₀ : ℚ) ≤ N := by exact_mod_cast hc2
    have : (W.card : ℚ) = 2 * S₀.card + p := by exact_mod_cast hWc
    have : 1 / 3 * (γ * M) < S₀.card := by linarith
    have : (capC r : ℚ) * N < 3 / 8 * (etaR r * S₀.card) := by nlinarith
    have : (N : ℚ) < 1 / 24 * (etaR r * S₀.card) := by nlinarith
    have := hpb p S₀ B₀ hsys
    have : (1 : ℚ) ≤ p := by exact_mod_cast hp1
    have : (p : ℚ) ≤ S₀.card := by exact_mod_cast hsle
    rw [hes]; nlinarith

private theorem twRBip {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) : IsSumBipartite T.rawGraph :=
  ⟨fun _ _ h => by simp [RawTowerData.rawGraph] at h,
   fun _ _ h => by simp [RawTowerData.rawGraph] at h⟩

private def twE {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    (α : Fin Q) : T.A α ⊕ T.B α ↪ (Z ⊕ Sigma T.A) ⊕ Sigma T.B where
  toFun | .inl a => .inl (.inr ⟨α, a⟩) | .inr b => .inr ⟨α, b⟩
  inj' u v h := by cases u <;> cases v <;> simp_all

private theorem twCgLe {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    {F : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)} (hFG : F ≤ T.rawGraph) (α : Fin Q) :
    F.comap (twE T α) ≤ T.gadget α := fun u v h => by
  have hr := hFG h
  rcases u with _ | _ <;> rcases v with _ | _
  · simp [twE, RawTowerData.rawGraph] at hr
  · rcases hr with ⟨he, ha⟩; cases he; exact ha
  · rcases hr with ⟨he, ha⟩; cases he; exact ha.symm
  · simp [twE, RawTowerData.rawGraph] at hr

private theorem twFBip {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    {F : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)} (hFG : F ≤ T.rawGraph) (α : Fin Q) :
    IsSumBipartite (F.comap (twE T α)) :=
  ⟨fun _ _ h => (T.bip α).1 _ _ (twCgLe T hFG α h), fun _ _ h => (T.bip α).2 _ _ (twCgLe T hFG α h)⟩

open scoped Classical in
private theorem twCgDA {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    {F : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)} (hFG : F ≤ T.rawGraph) (α : Fin Q)
    (a : T.A α) : (F.comap (twE T α)).degree (.inl a) = F.degree (.inl (.inr ⟨α, a⟩)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => twE T α u)
    (fun _ hu => (F.mem_neighborFinset _ _).2 (((F.comap (twE T α)).mem_neighborFinset _ _).1 hu))
    (fun _ _ _ _ h => (twE T α).injective h) fun v hv => ?_
  have ha := (F.mem_neighborFinset _ _).1 hv; have hr := hFG ha
  rcases v with (_ | _) | ⟨α₂, b⟩
  · simp [RawTowerData.rawGraph] at hr
  · simp [RawTowerData.rawGraph] at hr
  · rcases hr with ⟨he, -⟩; cases he.symm
    exact ⟨.inr b, ((F.comap (twE T α)).mem_neighborFinset _ _).2 ha, rfl⟩

open scoped Classical in
private theorem twCgDB {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    {F : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)} (hFG : F ≤ T.rawGraph) (α : Fin Q)
    (b : T.B α) : F.degree (.inr ⟨α, b⟩) = (F.comap (twE T α)).degree (.inr b) +
      if F.Adj (.inl (.inl (T.attach α b))) (.inr ⟨α, b⟩) then 1 else 0 := by
  let z₀ : (Z ⊕ Sigma T.A) ⊕ Sigma T.B := .inl (.inl (T.attach α b))
  let nb := ((F.comap (twE T α)).neighborFinset (.inr b)).map (twE T α)
  have hzn : z₀ ∉ nb := fun hm => by
    rcases Finset.mem_map.1 hm with ⟨u, -, hu⟩
    cases u with
    | inl a =>
      change (Sum.inl (.inr ⟨α, a⟩) : (Z ⊕ Sigma T.A) ⊕ Sigma T.B) = .inl (.inl _) at hu; cases hu
    | inr b' =>
      change (Sum.inr ⟨α, b'⟩ : (Z ⊕ Sigma T.A) ⊕ Sigma T.B) = .inl (.inl _) at hu; cases hu
  have hsb : ∀ v ∈ F.neighborFinset (.inr ⟨α, b⟩), v = z₀ ∨ v ∈ nb := fun v hv => by
    have ha := (F.mem_neighborFinset _ _).1 hv; have hr := hFG ha
    rcases v with (z | ⟨α₁, a⟩) | _
    · exact .inl (congrArg (Sum.inl ∘ Sum.inl) (show T.attach α b = z from hr).symm)
    · rcases hr with ⟨he, -⟩; cases he
      exact .inr (Finset.mem_map.2
        ⟨.inl a, ((F.comap (twE T α)).mem_neighborFinset _ _).2 ha, rfl⟩)
    · simp [RawTowerData.rawGraph] at hr
  have hsp : nb ⊆ F.neighborFinset (.inr ⟨α, b⟩) := fun _ hv => by
    rcases Finset.mem_map.1 hv with ⟨_, hu, rfl⟩
    exact (F.mem_neighborFinset _ _).2 (((F.comap (twE T α)).mem_neighborFinset _ _).1 hu)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hz : F.Adj z₀ (.inr ⟨α, b⟩)
  · rw [show F.neighborFinset (.inr ⟨α, b⟩) = insert z₀ nb by
        ext v; exact ⟨fun h => Finset.mem_insert.2 (hsb v h), fun h => (Finset.mem_insert.1 h).elim
          (fun e => e ▸ (F.mem_neighborFinset _ _).2 hz.symm) fun h => hsp h⟩,
      Finset.card_insert_of_notMem hzn, if_pos hz, Finset.card_map, add_comm]
  · rw [show F.neighborFinset (.inr ⟨α, b⟩) = nb by
        ext v; exact ⟨fun h => (hsb v h).resolve_left fun e =>
          hz (e ▸ (F.mem_neighborFinset _ _).1 h).symm, fun h => hsp h⟩,
      if_neg hz, add_zero, Finset.card_map]

open scoped Classical in
private theorem twRgDB {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    (α : Fin Q) (b : T.B α) : T.rawGraph.degree (.inr ⟨α, b⟩) = r + 1 := by
  rw [twCgDB T le_rfl α b, if_pos (show T.rawGraph.Adj (.inl (.inl (T.attach α b)))
    (.inr ⟨α, b⟩) from rfl)]
  have hc : T.rawGraph.comap (twE T α) = T.gadget α := by
    ext u v; refine ⟨fun h => twCgLe T le_rfl α h, fun h => ?_⟩
    rcases u with a | b₁ <;> rcases v with a' | b₂
    · exact ((T.bip α).1 a a' h).elim
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h.symm⟩
    · exact ((T.bip α).2 b₁ b₂ h).elim
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show (T.rawGraph.comap (twE T α)).neighborFinset
      (.inr b) = (T.gadget α).neighborFinset (.inr b) by
      ext; simp only [SimpleGraph.mem_neighborFinset, hc],
    SimpleGraph.card_neighborFinset_eq_degree]; exact congrArg (· + 1) (by convert T.degB α b)

open scoped Classical in
private noncomputable def twAC {A B : Type*} (H : SimpleGraph (A ⊕ B)) (B₀ : Finset B) :
    Finset H.ConnectedComponent := B₀.image fun b => H.connectedComponentMk (.inr b)

open scoped Classical in
private noncomputable def twCA {A B : Type*} (H : SimpleGraph (A ⊕ B)) (S₀ : Finset A)
    (K : H.ConnectedComponent) : ℕ :=
  (S₀.filter fun a => H.connectedComponentMk (.inl a) = K).card

open scoped Classical in
private theorem twGCF {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {H : SimpleGraph (A ⊕ B)} (hbip : IsSumBipartite H) {S₀ : Finset A} {B₀ : Finset B}
    (hsp : ∀ u v, H.Adj u v → u ∈ sumFinset S₀ B₀ ∧ v ∈ sumFinset S₀ B₀)
    (hdA : ∀ a ∈ S₀, H.degree (.inl a) = 2) (hd1 : ∀ b ∈ B₀, 1 ≤ H.degree (.inr b))
    (hd2 : ∀ b ∈ B₀, H.degree (.inr b) ≤ 2) (hac : H.IsAcyclic) :
    (twAC H B₀).card = B₀.card - S₀.card ∧ (∀ K ∈ twAC H B₀, 1 ≤ twCA H S₀ K) ∧
    ∑ K ∈ twAC H B₀, (twCA H S₀ K - 1) = S₀.card - (B₀.card - S₀.card) ∧
    ∀ {b₁ b₂}, b₁ ∈ B₀ → b₂ ∈ B₀ → b₁ ≠ b₂ → H.degree (.inr b₁) = 1 → H.degree (.inr b₂) = 1 →
      ∀ w : H.Walk (.inr b₁) (.inr b₂), w.IsPath →
        H.connectedComponentMk (.inr b₁) ∈ twAC H B₀ ∧
        (∀ x, H.connectedComponentMk x = H.connectedComponentMk (.inr b₁) → x ∈ w.support) ∧
        w.length = 2 * twCA H S₀ (H.connectedComponentMk (.inr b₁)) := by
  let ac := twAC H B₀
  let sK : H.ConnectedComponent → Finset A := fun K =>
    S₀.filter fun a => H.connectedComponentMk (.inl a) = K
  let bK : H.ConnectedComponent → Finset B := fun K =>
    B₀.filter fun b => H.connectedComponentMk (.inr b) = K
  have hca : ∀ K, twCA H S₀ K = (sK K).card := fun _ => rfl
  have hUK : ∀ K ∈ ac,
      Finset.univ.filter (H.connectedComponentMk · = K) = sumFinset (sK K) (bK K) :=
    fun K hK => by
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hK; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sK, bK]
      refine ⟨fun hv => ?_, fun h => ?_⟩
      · have hm := twWEnd hsp (twInr.2 hb₀) (SimpleGraph.ConnectedComponent.eq.1 hv.symm)
        rcases v with a | b
        · exact twInl.2 (twMF.2 ⟨twInl.1 hm, hv⟩)
        · exact twInr.2 (twMF.2 ⟨twInr.1 hm, hv⟩)
      · rcases v with a | b
        · exact (twMF.1 (twInl.1 h)).2
        · exact (twMF.1 (twInr.1 h)).2
  have hKB : ∀ K ∈ ac, (bK K).card = (sK K).card + 1 ∧ 1 ≤ (sK K).card := fun K hK => by
    have ht := twTrD hac K; rw [hUK K hK] at ht
    have hdj : Disjoint ((sK K).map .inl) ((bK K).map .inr) := by simp [Finset.disjoint_left]
    rw [twSumCard, sumFinset, Finset.sum_union hdj, Finset.sum_map, Finset.sum_map] at ht
    let HK : SimpleGraph (A ⊕ B) :=
      { Adj := fun u v => H.Adj u v ∧ H.connectedComponentMk u = K
        symm := ⟨fun _ _ h => ⟨h.1.symm, (SimpleGraph.ConnectedComponent.eq.2
          h.1.reachable.symm).trans h.2⟩⟩
        loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩ }
    have hKs : ∀ u v, HK.Adj u v → u ∈ sumFinset (sK K) (bK K) ∧ v ∈ sumFinset (sK K) (bK K) := by
      have one : ∀ u v, HK.Adj u v → u ∈ sumFinset (sK K) (bK K) := fun u _ h => by
        rw [← hUK K hK]; exact twMF.2 ⟨by simp, h.2⟩
      exact fun u v h => ⟨one u v h, one v u h.symm⟩
    have hdK : ∀ u, H.connectedComponentMk u = K → HK.degree u = H.degree u := fun u hu => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext; simp [HK, SimpleGraph.mem_neighborFinset, hu]
    have hKb : IsSumBipartite HK := ⟨fun _ _ h => hbip.1 _ _ h.1, fun _ _ h => hbip.2 _ _ h.1⟩
    have hsA : ∑ a ∈ sK K, H.degree (.inl a) = 2 * (sK K).card := by
      rw [Finset.sum_congr rfl fun a ha => hdA a (twMF.1 ha).1,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hsB : ∑ b ∈ bK K, H.degree (.inr b) = 2 * (sK K).card := by
      rw [← hsA, ← Finset.sum_congr rfl fun b hb => hdK _ (twMF.1 hb).2,
        ← Finset.sum_congr rfl fun a ha => hdK _ (twMF.1 ha).2]
      convert (twBecR hKb hKs).symm.trans (twBecL hKb hKs)
    change (∑ a ∈ sK K, H.degree (.inl a) + ∑ b ∈ bK K, H.degree (.inr b)) + 2 = _ at ht
    obtain ⟨b₀, hb₀, hKb₀⟩ := Finset.mem_image.1 hK
    obtain ⟨v, hv⟩ := Finset.card_pos.1 ((H.card_neighborFinset_eq_degree _).symm ▸ hd1 b₀ hb₀)
    have ha := (H.mem_neighborFinset _ _).1 hv
    rcases v with a | b'
    · exact ⟨by omega, Finset.card_pos.2 ⟨a, twMF.2 ⟨twInl.1 (hsp _ _ ha).2,
        (SimpleGraph.ConnectedComponent.eq.2 ha.reachable.symm).trans hKb₀⟩⟩⟩
    · exact (hbip.2 b₀ b' ha).elim
  have hsS : ∑ K ∈ ac, (sK K).card = S₀.card := by
    simpa only [sK, Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_fiberwise_of_maps_to (g := fun a => H.connectedComponentMk (.inl a))
        (fun a ha => by
          obtain ⟨v, hv⟩ := Finset.card_pos.1
            (by rw [H.card_neighborFinset_eq_degree, hdA a ha]; omega)
          have hj := (H.mem_neighborFinset _ _).1 hv
          rcases v with a' | b
          · exact (hbip.1 a a' hj).elim
          · exact Finset.mem_image.2 ⟨b, twInr.1 (hsp _ _ hj).2,
              SimpleGraph.ConnectedComponent.eq.2 hj.reachable.symm⟩) fun _ => (1 : ℕ))
  have hsB : ∑ K ∈ ac, (bK K).card = B₀.card := by
    simpa only [bK, Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_fiberwise_of_maps_to (t := ac) (g := fun b => H.connectedComponentMk (.inr b))
        (fun b hb => Finset.mem_image.2 ⟨b, hb, rfl⟩) fun _ => (1 : ℕ))
  have hBS : B₀.card = S₀.card + ac.card := by
    rw [← hsB, ← hsS, Finset.sum_congr rfl fun K hK => (hKB K hK).1, Finset.sum_add_distrib]; simp
  have hex : ∑ K ∈ ac, ((sK K).card - 1) + ac.card = S₀.card := by
    simpa [hsS] using (Finset.sum_add_distrib (s := ac)).symm.trans
      (Finset.sum_congr rfl fun K hK => Nat.sub_add_cancel (hKB K hK).2)
  refine ⟨by change ac.card = _; omega, fun K hK => (hKB K hK).2,
    by change ∑ K ∈ ac, _ = _; simp only [hca]; omega, ?_⟩
  intro b₁ b₂ hb₁ _ hne hd₁ hd₂ w hw
  have hKm : H.connectedComponentMk (.inr b₁) ∈ ac := Finset.mem_image_of_mem _ hb₁
  have hcl : ∀ u ∈ w.support, ∀ v, H.Adj u v → v ∈ w.support := fun u hu v ha => by
    have hd1e : ∀ {x y₁ y₂}, H.degree x = 1 → H.Adj x y₁ → H.Adj x y₂ → y₁ = y₂ := by
      intro x y₁ y₂ hd h1 h2
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 ((H.card_neighborFinset_eq_degree x).trans hd)
      exact (Finset.mem_singleton.1 (hz ▸ (H.mem_neighborFinset _ _).2 h1)).trans
        (Finset.mem_singleton.1 (hz ▸ (H.mem_neighborFinset _ _).2 h2)).symm
    by_cases h1 : u = .inr b₁
    · subst h1; cases w with
      | nil => exact (hne rfl).elim
      | cons h0 r => rw [hd1e hd₁ ha h0]; exact .tail _ r.start_mem_support
    · by_cases h2 : u = .inr b₂
      · subst h2; cases hr : w.reverse with
        | nil =>
          cases (by simpa using congrArg SimpleGraph.Walk.reverse hr : w = .nil)
          exact (hne rfl).elim
        | cons h0 r =>
          rw [hd1e hd₂ ha h0]; exact List.mem_reverse.1
            (by rw [← SimpleGraph.Walk.support_reverse, hr]; exact .tail _ r.start_mem_support)
      · cases r1 : (w.takeUntil u hu).reverse with
        | nil => exact (h1 rfl).elim
        | cons a1 q1 =>
          rename_i x₁; cases r2 : w.dropUntil u hu with
          | nil => exact (h2 rfl).elim
          | cons a2 q2 =>
            rename_i x₂
            have hx1 : x₁ ∈ (w.takeUntil u hu).support := List.mem_reverse.1
              (by rw [← SimpleGraph.Walk.support_reverse, r1]; exact .tail _ q1.start_mem_support)
            have h1w := w.support_takeUntil_subset_support hu hx1
            have h2w := w.support_dropUntil_subset_support hu
              (by rw [r2]; exact .tail _ q2.start_mem_support)
            have h12 : x₁ ≠ x₂ := fun e => by
              subst e; have hnd := hw.support_nodup
              rw [← w.take_spec hu, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
              exact hnd.2.2 x₁ hx1 x₁ (by simp [r2, q2.start_mem_support]) rfl
            by_contra hvn
            have h3 : ({v, x₁, x₂} : Finset _).card ≤ (H.neighborFinset u).card :=
              Finset.card_le_card fun y hy => by
                rcases by simpa using hy with rfl | rfl | rfl
                · exact (H.mem_neighborFinset _ _).2 ha
                · exact (H.mem_neighborFinset _ _).2 a1
                · exact (H.mem_neighborFinset _ _).2 a2
            rw [Finset.card_insert_of_notMem (by simp [show v ≠ x₁ from fun e => hvn (e ▸ h1w),
              show v ≠ x₂ from fun e => hvn (e ▸ h2w)]), Finset.card_pair h12,
              H.card_neighborFinset_eq_degree] at h3
            have hle : H.degree u ≤ 2 := by
              have hm := twWEnd hsp (twInr.2 hb₁) (w.takeUntil u hu).reachable
              rcases u with a | b
              · exact (hdA a (twInl.1 hm)).le
              · exact hd2 b (twInr.1 hm)
            omega
  have hall : ∀ x, H.connectedComponentMk x = H.connectedComponentMk (.inr b₁) → x ∈ w.support :=
    fun x hx => by
      obtain ⟨pw⟩ := SimpleGraph.ConnectedComponent.eq.1 hx.symm
      have go : ∀ {y₁ y₂} (_ : H.Walk y₁ y₂), y₁ ∈ w.support → y₂ ∈ w.support := by
        intro _ _ q; induction q with
        | nil => exact id | cons ha _ ih => exact fun h => ih (hcl _ h _ ha)
      exact go pw w.start_mem_support
  have hUe : Finset.univ.filter (H.connectedComponentMk · = H.connectedComponentMk (.inr b₁)) =
      w.support.toFinset := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨hall x, fun hx => SimpleGraph.ConnectedComponent.eq.2 (w.takeUntil x hx).reachable.symm⟩
  have hc := congrArg Finset.card hUe
  rw [hUK _ hKm, twSumCard, (hKB _ hKm).1, List.toFinset_card_of_nodup hw.support_nodup,
    w.length_support] at hc
  exact ⟨hKm, hall, by rw [hca]; omega⟩

open scoped Classical in
private theorem twLift {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    {F : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)} (hFG : F ≤ T.rawGraph) {α : Fin Q}
    {u₁ u₂ : (Z ⊕ Sigma T.A) ⊕ Sigma T.B} (P : F.Walk u₁ u₂)
    (hnoZ : ∀ z, Sum.inl (.inl z) ∉ P.support) (x₁ : T.A α ⊕ T.B α) (hx₁ : twE T α x₁ = u₁) :
    ∃ (x₂ : T.A α ⊕ T.B α) (w : (F.comap (twE T α)).Walk x₁ x₂),
      twE T α x₂ = u₂ ∧ w.length = P.length ∧ (P.IsPath → w.IsPath) ∧
      ∀ y ∈ w.support, twE T α y ∈ P.support := by
  induction P generalizing x₁ with
  | nil => exact ⟨x₁, .nil, hx₁, rfl, fun _ => .nil, fun y hy => by
      obtain rfl : y = x₁ := by simpa using hy
      simp [hx₁]⟩
  | @cons _ v₂ _ ha rest ih =>
    subst hx₁; have hr := hFG ha
    obtain ⟨y₂, rfl⟩ : ∃ y₂, twE T α y₂ = v₂ := by
      rcases x₁ with a | b
      · rcases v₂ with _ | ⟨_, b⟩
        · simp [twE, RawTowerData.rawGraph] at hr
        · rcases hr with ⟨he, -⟩; cases he.symm; exact ⟨.inr b, rfl⟩
      · rcases v₂ with (z | ⟨_, a⟩) | _
        · exact (hnoZ z (.tail _ rest.start_mem_support)).elim
        · rcases hr with ⟨he, -⟩; cases he; exact ⟨.inl a, rfl⟩
        · simp [twE, RawTowerData.rawGraph] at hr
    obtain ⟨x₃, w', hx₃, hl, hp, hs⟩ := ih (fun z h => hnoZ z (.tail _ h)) y₂ rfl
    have ha' : (F.comap (twE T α)).Adj x₁ y₂ := ha
    exact ⟨x₃, .cons ha' w', hx₃, by simp [hl], fun h => by
        rw [SimpleGraph.Walk.cons_isPath_iff] at h ⊢; exact ⟨hp h.1, fun m => h.2 (hs _ m)⟩,
      fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ .head _) fun m => .tail _ (hs y m)⟩

private def twSZ {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    (S : Finset (Z ⊕ Sigma T.A)) : Finset Z := Finset.univ.filter (Sum.inl · ∈ S)

private def twSA {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    (S : Finset (Z ⊕ Sigma T.A)) (α : Fin Q) : Finset (T.A α) :=
  Finset.univ.filter fun a => Sum.inr ⟨α, a⟩ ∈ S

private def twBP {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    (Bp : Finset (Sigma T.B)) (α : Fin Q) : Finset (T.B α) :=
  Finset.univ.filter fun b => (⟨α, b⟩ : Sigma T.B) ∈ Bp

open scoped Classical in
private noncomputable def twB2 {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) (F : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B))
    (Bp : Finset (Sigma T.B)) (α : Fin Q) : Finset (T.B α) :=
  (twBP T Bp α).filter fun b => 1 ≤ (F.comap (twE T α)).degree (.inr b)

private theorem twSumBp {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] {M : Type*}
    [AddCommMonoid M] (T : RawTowerData r Q Z) (Bp : Finset (Sigma T.B)) (f : Sigma T.B → M) :
    ∑ sb ∈ Bp, f sb = ∑ α : Fin Q, ∑ b ∈ twBP T Bp α, f ⟨α, b⟩ := by
  rw [Finset.sum_sigma']
  exact Finset.sum_bij (fun x _ => x)
    (fun _ h => Finset.mem_sigma.2 ⟨by simp, twMF.2 ⟨by simp, h⟩⟩)
    (fun _ _ _ _ h => h) (fun _ h => ⟨_, (twMF.1 (Finset.mem_sigma.1 h).2).2, rfl⟩)
    fun _ _ => rfl

open scoped Classical in
private structure TwSys {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) where
  pE : ℕ
  S : Finset (Z ⊕ Sigma T.A)
  Bp : Finset (Sigma T.B)
  F : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)
  hFG : F ≤ T.rawGraph
  hsp : ∀ u v, F.Adj u v → u ∈ sumFinset S Bp ∧ v ∈ sumFinset S Bp
  hdA : ∀ a ∈ S, F.degree (.inl a) = 2
  hdB : ∀ b ∈ Bp, F.degree (.inr b) ≤ 2
  hsB : ∑ b ∈ Bp, (2 - F.degree (.inr b)) = 2 * pE
  hp0 : pE = 0 → S.Nonempty ∧ (F.induce (sumFinset S Bp : Set _)).Connected
  hp1 : 1 ≤ pE → F.IsAcyclic
  hFs : ∀ α u v, (F.comap (twE T α)).Adj u v →
    u ∈ sumFinset (twSA T S α) (twB2 T F Bp α) ∧ v ∈ sumFinset (twSA T S α) (twB2 T F Bp α)
  hFdA : ∀ α, ∀ a ∈ twSA T S α, (F.comap (twE T α)).degree (.inl a) = 2
  hFd1 : ∀ α, ∀ b ∈ twB2 T F Bp α, 1 ≤ (F.comap (twE T α)).degree (.inr b)
  hFd2 : ∀ α, ∀ b ∈ twB2 T F Bp α, (F.comap (twE T α)).degree (.inr b) ≤ 2
  hFac : ∀ α, (F.comap (twE T α)).IsAcyclic
  hp1l : ∀ α, (twB2 T F Bp α).card - (twSA T S α).card ≤ (twSA T S α).card

private structure TwExc {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    (F : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)) (sA : ∀ α, Finset (T.A α))
    (b2 : ∀ α, Finset (T.B α)) (Y : Finset ((Z ⊕ Sigma T.A) ⊕ Sigma T.B))
    (H : SimpleGraph (Y : Set ((Z ⊕ Sigma T.A) ⊕ Sigma T.B))) (α₀ : Fin Q)
    (R : H.ConnectedComponent) where
  q : ℕ
  hq : 1 ≤ q
  z : Fin (q + 1) → Z
  β : Fin q → Fin Q
  K : ∀ i, (F.comap (twE T (β i))).ConnectedComponent
  len : Fin q → ℕ
  hz0 : z 0 ∈ T.slice α₀
  hzl : z (Fin.last q) ∈ T.slice α₀
  hzne : z 0 ≠ z (Fin.last q)
  hβne : ∀ i, β i ≠ α₀
  hKm : ∀ i, K i ∈ twAC (F.comap (twE T (β i))) (b2 (β i))
  hlen : ∀ i, len i = 2 * twCA (F.comap (twE T (β i))) (sA (β i)) (K i)
  hwk : ∀ i, ∃ (bL bR : T.B (β i)) (w : (T.gadget (β i)).Walk (.inr bL) (.inr bR)),
    T.attach (β i) bL = z i.castSucc ∧ T.attach (β i) bR = z i.succ ∧ w.length = len i
  hwit : ∀ i, ∃ (b : T.B (β i)) (hy : Sum.inr ⟨β i, b⟩ ∈ Y),
    H.connectedComponentMk ⟨_, hy⟩ = R ∧ (F.comap (twE T (β i))).connectedComponentMk (.inr b) = K i
  hinj : ∀ i j, (⟨β i, K i⟩ : Sigma fun α => (F.comap (twE T α)).ConnectedComponent) =
    ⟨β j, K j⟩ → i = j

open scoped Classical in
private theorem twSpl {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] {T : RawTowerData r Q Z}
    (D : TwSys T) (α₀ : Fin Q) :
    ∀ L {β₁ β₂} {b₁ : T.B β₁} {b₂ : T.B β₂} (P : D.F.Walk (.inr ⟨β₁, b₁⟩) (.inr ⟨β₂, b₂⟩)),
      P.length ≤ L → P.IsPath → b₁ ∈ twB2 T D.F D.Bp β₁ → b₂ ∈ twB2 T D.F D.Bp β₂ →
      (∀ u ∈ P.support, D.F.degree u = 2) →
      (∀ a ∈ twSA T D.S α₀, Sum.inl (.inr ⟨α₀, a⟩) ∉ P.support) →
      (∀ α b, Sum.inr ⟨α, b⟩ ∈ P.support → b ∈ twB2 T D.F D.Bp α) →
      ∀ z₁ z₂, z₁ ≠ z₂ → D.F.Adj (.inl (.inl z₁)) (.inr ⟨β₁, b₁⟩) →
        D.F.Adj (.inl (.inl z₂)) (.inr ⟨β₂, b₂⟩) →
        Sum.inl (.inl z₁) ∉ P.support → Sum.inl (.inl z₂) ∉ P.support →
        ∃ (q : ℕ) (_ : 1 ≤ q) (z : Fin (q + 1) → Z) (β : Fin q → Fin Q)
          (K : ∀ i, (D.F.comap (twE T (β i))).ConnectedComponent) (len : Fin q → ℕ),
          z 0 = z₁ ∧ z (Fin.last q) = z₂ ∧
          (∀ i, β i ≠ α₀ ∧ K i ∈ twAC (D.F.comap (twE T (β i))) (twB2 T D.F D.Bp (β i)) ∧
            len i = 2 * twCA (D.F.comap (twE T (β i))) (twSA T D.S (β i)) (K i) ∧
            (∃ (bL bR : T.B (β i)) (w : (T.gadget (β i)).Walk (.inr bL) (.inr bR)),
              T.attach (β i) bL = z i.castSucc ∧ T.attach (β i) bR = z i.succ ∧
              w.length = len i) ∧
            ∃ b ∈ twB2 T D.F D.Bp (β i), Sum.inr ⟨β i, b⟩ ∈ P.support ∧
              (D.F.comap (twE T (β i))).connectedComponentMk (.inr b) = K i) ∧
          ∀ i j, (⟨β i, K i⟩ : Sigma fun α => (D.F.comap (twE T α)).ConnectedComponent) =
            ⟨β j, K j⟩ → i = j := by
  let sA := twSA T D.S; let b2 := twB2 T D.F D.Bp
  have hone : ∀ {β₁ β₂} {b₁ : T.B β₁} {b₂ : T.B β₂} (P : D.F.Walk (.inr ⟨β₁, b₁⟩) (.inr ⟨β₂, b₂⟩)),
      P.IsPath → b₁ ∈ b2 β₁ → b₂ ∈ b2 β₂ → (∀ z, Sum.inl (.inl z) ∉ P.support) →
      (∀ u ∈ P.support, D.F.degree u = 2) → (∀ a ∈ sA α₀, Sum.inl (.inr ⟨α₀, a⟩) ∉ P.support) →
      ∀ z₁ z₂, z₁ ≠ z₂ → D.F.Adj (.inl (.inl z₁)) (.inr ⟨β₁, b₁⟩) →
        D.F.Adj (.inl (.inl z₂)) (.inr ⟨β₂, b₂⟩) →
        β₁ ≠ α₀ ∧ ∃ K ∈ twAC (D.F.comap (twE T β₁)) (b2 β₁),
          P.length = 2 * twCA (D.F.comap (twE T β₁)) (sA β₁) K ∧
          (∃ (bL bR : T.B β₁) (w : (T.gadget β₁).Walk (.inr bL) (.inr bR)),
            T.attach β₁ bL = z₁ ∧ T.attach β₁ bR = z₂ ∧ w.length = P.length) ∧
          (D.F.comap (twE T β₁)).connectedComponentMk (.inr b₁) = K ∧
          ∀ x, (D.F.comap (twE T β₁)).connectedComponentMk x = K → twE T β₁ x ∈ P.support := by
    intro β₁ β₂ b₁ b₂ P hP hb₁ hb₂ hnoZ hd2 hnoA z₁ z₂ hzn ha1 ha2
    have at1 : T.attach β₁ b₁ = z₁ := D.hFG ha1; have at2 : T.attach β₂ b₂ = z₂ := D.hFG ha2
    obtain ⟨a | b₂', w, hx₂, hwl, hwp, hws⟩ := twLift T D.hFG P hnoZ (.inr b₁) rfl
    · simp [twE] at hx₂
    obtain ⟨rfl, hb'⟩ := Sigma.ext_iff.1 (Sum.inr.inj hx₂); cases eq_of_heq hb'
    have hbn : b₁ ≠ b₂' := fun e => hzn (at1.symm.trans (e ▸ at2))
    have hd1_of : ∀ b ∈ b2 β₁, Sum.inr ⟨β₁, b⟩ ∈ P.support →
        D.F.Adj (.inl (.inl (T.attach β₁ b))) (.inr ⟨β₁, b⟩) →
        (D.F.comap (twE T β₁)).degree (.inr b) = 1 := fun b hb hm ha => by
      have hc := twCgDB T D.hFG β₁ b; rw [if_pos ha, hd2 _ hm] at hc
      have := D.hFd1 β₁ b hb; omega
    obtain ⟨hKm, hall, hl⟩ := (twGCF (twFBip T D.hFG β₁) (D.hFs β₁) (D.hFdA β₁) (D.hFd1 β₁)
      (D.hFd2 β₁) (D.hFac β₁)).2.2.2 hb₁ hb₂ hbn
      (hd1_of b₁ hb₁ P.start_mem_support (at1.symm ▸ ha1))
      (hd1_of b₂' hb₂ P.end_mem_support (at2.symm ▸ ha2)) w (hwp hP)
    refine ⟨fun e => ?_, _, hKm, hwl.symm.trans hl,
      ⟨b₁, b₂', w.mapLe (twCgLe T D.hFG β₁), at1, at2, by simpa using hwl⟩,
      rfl, fun x hx => hws x (hall x hx)⟩
    subst e; cases hw : w with
    | nil => exact hbn rfl
    | @cons _ mid _ h0 r =>
      rcases mid with a | c
      · exact hnoA a (twInl.1 (D.hFs β₁ _ _ h0).2)
          (hws _ (by rw [hw]; exact .tail _ r.start_mem_support))
      · exact (twFBip T D.hFG β₁).2 b₁ c h0
  have hfst : ∀ {v₁ v₂} (W : D.F.Walk v₁ v₂), (∃ z, Sum.inl (.inl z) ∈ W.support) →
      ∃ (z : Z) (h : Sum.inl (.inl z) ∈ W.support),
        ∀ z', Sum.inl (.inl z') ∈ (W.takeUntil (.inl (.inl z)) h).support → z' = z := by
    intro v₁ v₂ W; induction W with
    | nil => rintro ⟨z, hz⟩; cases List.mem_singleton.1 hz; exact ⟨z, by simp, by simp⟩
    | @cons w₁ _ _ ha r ihr =>
      intro hex; by_cases h1 : ∃ z, w₁ = .inl (.inl z)
      · rcases h1 with ⟨z, rfl⟩; exact ⟨z, by simp, by simp⟩
      · obtain ⟨z, hm, hmn⟩ := ihr (by
          rcases hex with ⟨z, hz⟩
          exact ⟨z, (List.mem_cons.1 hz).resolve_left fun e => h1 ⟨z, e.symm⟩⟩)
        refine ⟨z, .tail _ hm, fun z' hz' => ?_⟩
        have ht : (SimpleGraph.Walk.cons ha r).takeUntil (.inl (.inl z)) (.tail _ hm) =
            .cons ha (r.takeUntil _ hm) := dif_neg fun e => h1 ⟨z, e⟩
        rw [ht, SimpleGraph.Walk.support_cons, List.mem_cons] at hz'
        exact hmn z' (hz'.resolve_left fun e => h1 ⟨z', e.symm⟩)
  intro L; induction L with
  | zero =>
    intro _ _ _ _ P hL _ _ _ _ _ _ _ _ hzn ha1 ha2 _ _
    cases P with
    | nil => exact (hzn ((show T.attach _ _ = _ from D.hFG ha1).symm.trans
        (show T.attach _ _ = _ from D.hFG ha2))).elim
    | cons _ _ => simp at hL
  | succ L ih =>
    intro β₁ β₂ b₁ b₂ P hL hP hb₁ hb₂ hd2 hnoA hb2m z₁ z₂ hzn ha1 ha2 h1n h2n
    by_cases hex : ∃ z, Sum.inl (.inl z) ∈ P.support
    · obtain ⟨zm, hzm, hmn⟩ := hfst P hex
      let Q₁ := P.takeUntil (.inl (.inl zm)) hzm; let Q₂ := P.dropUntil (.inl (.inl zm)) hzm
      have hQ1 : Q₁.IsPath := hP.takeUntil hzm; have hQ2 : Q₂.IsPath := hP.dropUntil hzm
      cases r1 : Q₁.reverse with
      | @cons _ u1 _ aM1 R₁ =>
        rcases u1 with _ | ⟨βM1, bM1⟩
        · have := D.hFG aM1; simp [RawTowerData.rawGraph] at this
        cases r2 : Q₂ with
        | @cons _ u2 _ aM2 P₂ =>
          rcases u2 with _ | ⟨βM2, bM2⟩
          · have := D.hFG aM2; simp [RawTowerData.rawGraph] at this
          let P₁ := R₁.reverse
          have hQe : Q₁ = P₁.concat aM1.symm := by
            simpa [P₁, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.concat_eq_append] using
              congrArg SimpleGraph.Walk.reverse r1
          have hP1 : P₁.IsPath := by
            have : Q₁.reverse.IsPath := by simpa using hQ1
            rw [r1, SimpleGraph.Walk.cons_isPath_iff] at this; simpa [P₁] using this.1
          rw [r2, SimpleGraph.Walk.cons_isPath_iff] at hQ2
          have q1m : ∀ u ∈ P₁.support, u ∈ Q₁.support := fun u hu => by
            rw [hQe, SimpleGraph.Walk.support_concat]; exact List.mem_append_left _ hu
          have q2m : ∀ u ∈ P₂.support, u ∈ Q₂.support := fun u hu => by rw [r2]; exact .tail _ hu
          have s1 : ∀ u ∈ P₁.support, u ∈ P.support := fun u hu =>
            P.support_takeUntil_subset_support hzm (q1m u hu)
          have s2 : ∀ u ∈ P₂.support, u ∈ P.support := fun u hu =>
            P.support_dropUntil_subset_support hzm (q2m u hu)
          have hdj : ∀ u, u ∈ P₁.support → u ∈ P₂.support → False := fun u u1 u2 => by
            have hnd := hP.support_nodup
            have hts : Q₁.append Q₂ = P := P.take_spec hzm
            rw [← hts, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
            have m2 : u ∈ Q₂.support.tail := by rw [r2]; exact u2
            exact hnd.2.2 u (q1m u u1) u m2 rfl
          have hnZ1 : ∀ z', Sum.inl (.inl z') ∉ P₁.support := fun z' hz' => by
            obtain rfl := hmn z' (q1m _ hz')
            have hnd := hQ1.support_nodup
            rw [hQe, SimpleGraph.Walk.support_concat, List.nodup_append] at hnd
            exact hnd.2.2 _ hz' _ (List.mem_singleton_self _) rfl
          obtain ⟨hβ0, K₀, hK0, hl0, hw0, hK0e, hK0a⟩ :=
            hone P₁ hP1 hb₁ (hb2m _ _ (s1 _ P₁.end_mem_support)) hnZ1 (fun u h => hd2 u (s1 u h))
              (fun a ha h => hnoA a ha (s1 _ h)) z₁ zm (fun e => h1n (e ▸ hzm)) ha1 aM1
          have hPl : P₂.length ≤ L := by
            have hts : (Q₁.append Q₂).length = P.length :=
              congrArg SimpleGraph.Walk.length (P.take_spec hzm)
            rw [SimpleGraph.Walk.length_append, hQe, r2] at hts; simp at hts; omega
          obtain ⟨q', _, z', β', K', ln', hz'0, hz'l, hsg', hij'⟩ :=
            ih P₂ hPl hQ2.1 (hb2m _ _ (s2 _ P₂.start_mem_support)) hb₂ (fun u h => hd2 u (s2 u h))
              (fun a ha h => hnoA a ha (s2 _ h)) (fun α b h => hb2m α b (s2 _ h))
              zm z₂ (fun e => h2n (e.symm ▸ hzm)) aM2 ha2 hQ2.2 fun h => h2n (s2 _ h)
          let βc : Fin (q' + 1) → Fin Q := Fin.cons β₁ β'
          let Kc : ∀ i, (D.F.comap (twE T (βc i))).ConnectedComponent :=
            Fin.cases (motive := fun j => (D.F.comap (twE T (βc j))).ConnectedComponent) K₀ K'
          refine ⟨q' + 1, by omega, Fin.cons z₁ z', βc, Kc,
            Fin.cons P₁.length ln', rfl, by simpa using hz'l, fun i => ?_, fun i j hij => ?_⟩
          · refine Fin.cases ?_ (fun i' => ?_) i
            · rcases hw0 with ⟨bL, bR, w, e1, e2, e3⟩
              exact ⟨hβ0, hK0, hl0, ⟨bL, bR, w, e1, e2.trans hz'0.symm, e3⟩,
                b₁, hb₁, s1 _ P₁.start_mem_support, hK0e⟩
            · obtain ⟨a, b, c, d, x, hx, xp, xk⟩ := hsg' i'
              exact ⟨a, b, c, d, x, hx, s2 _ xp, xk⟩
          · have h0n : ∀ j', (⟨β₁, K₀⟩ : Sigma fun α =>
                (D.F.comap (twE T α)).ConnectedComponent) ≠ ⟨β' j', K' j'⟩ := fun j' he => by
              have aux : ∀ γ (Kg : (D.F.comap (twE T γ)).ConnectedComponent) b,
                  Sum.inr ⟨γ, b⟩ ∈ P₂.support →
                  (D.F.comap (twE T γ)).connectedComponentMk (.inr b) = Kg →
                  γ = β₁ → HEq Kg K₀ → False := by
                rintro γ _ b bp bk rfl hK; cases eq_of_heq hK
                exact hdj (.inr ⟨γ, b⟩) (hK0a (.inr b) bk) bp
              obtain ⟨-, -, -, -, b, -, bp, bk⟩ := hsg' j'
              exact aux _ _ b bp bk (congrArg Sigma.fst he).symm (Sigma.ext_iff.1 he).2.symm
            revert hij; refine Fin.cases ?_ (fun i' => ?_) i
            · exact Fin.cases (fun _ => rfl) (fun j' h => (h0n j' h).elim) j
            · exact Fin.cases (fun h => (h0n i' h.symm).elim)
                (fun j' h => congrArg Fin.succ (hij' i' j' h)) j
    · push Not at hex
      obtain ⟨hβ0, K₀, hK0, hl0, hw0, hK0e, -⟩ := hone P hP hb₁ hb₂ hex hd2 hnoA z₁ z₂ hzn ha1 ha2
      exact ⟨1, le_rfl, ![z₁, z₂], fun _ => β₁, fun _ => K₀, fun _ => P.length, rfl, rfl,
        fun i => by obtain rfl : i = 0 := Fin.ext (by omega); exact
          ⟨hβ0, hK0, hl0, hw0, b₁, hb₁, P.start_mem_support, hK0e⟩,
        fun _ _ _ => Fin.ext (by omega)⟩

private def twU {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < Q then Fintype.card (T.A ⟨k, h⟩) else 0

private theorem twSumA {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z) :
    ∀ m ≤ Q, ∑ α ∈ Finset.univ.filter (fun α : Fin Q => α.1 < m), Fintype.card (T.A α) ≤
      2 * twU T m
  | 0, _ => by simp [twU]
  | k + 1, hm => by
    have hk : k < Q := by omega
    have hu : twU T (k + 1) = Fintype.card (T.A ⟨k, hk⟩) := dif_pos hk
    have hs : Finset.univ.filter (fun α : Fin Q => α.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun α : Fin Q => α.1 < k) := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hs, Finset.sum_insert (by simp), hu]
    have ih := twSumA T k hk.le
    rcases k with _ | j
    · rw [twU, mul_zero] at ih; omega
    · have hj : j < Q := by omega
      have h2 := T.sep_A ⟨j, hj⟩ ⟨j + 1, hk⟩ (Fin.mk_lt_mk.2 (by omega))
      have h2n : 2 * Fintype.card (T.A ⟨j, hj⟩) ≤ Fintype.card (T.A ⟨j + 1, hk⟩) := by
        exact_mod_cast (show (2 : ℚ) * Fintype.card (T.A ⟨j, hj⟩) ≤
            Fintype.card (T.A ⟨j + 1, hk⟩) by
          have : (9 : ℚ) ≤ capC r := by exact_mod_cast twC9 r
          have : (0 : ℚ) ≤ Fintype.card (T.A ⟨j, hj⟩) := Nat.cast_nonneg _; nlinarith)
      rw [show twU T (j + 1) = Fintype.card (T.A ⟨j, hj⟩) from dif_pos hj] at ih; omega

open scoped Classical in
private theorem twCut {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] {T : RawTowerData r Q Z}
    (D : TwSys T) (eA : Fin Q → ℕ)
    (hde : ∀ α, eA α = ((twB2 T D.F D.Bp α).filter fun b =>
      D.F.Adj (.inl (.inl (T.attach α b))) (.inr ⟨α, b⟩)).card)
    (α₀ : Fin Q) (hp0p : 1 ≤ (twB2 T D.F D.Bp α₀).card - (twSA T D.S α₀).card)
    (h2p : 2 * ((twB2 T D.F D.Bp α₀).card - (twSA T D.S α₀).card) ≤ eA α₀ + 2 * D.pE)
    (he0 : eA α₀ ≤ (twSZ T D.S ∩ T.slice α₀).card) :
    ∃ (Y : Finset ((Z ⊕ Sigma T.A) ⊕ Sigma T.B))
      (H : SimpleGraph (Y : Set ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)))
      (Ms : Finset H.ConnectedComponent),
      H = D.F.induce (Y : Set ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)) ∧
      (∀ β, β ≠ α₀ → ∀ u ∈ sumFinset (twSA T D.S β) (twB2 T D.F D.Bp β), twE T β u ∈ Y) ∧
      (twSZ T D.S ∩ T.slice α₀).card ≤ 2 * Ms.card + 2 * D.pE ∧
      (twB2 T D.F D.Bp α₀).card - (twSA T D.S α₀).card ≤ Ms.card + 2 * D.pE ∧
      ∀ R ∈ Ms, Nonempty (TwExc T D.F (twSA T D.S) (twB2 T D.F D.Bp) Y H α₀ R) := by
  let SZ := twSZ T D.S; let sA := twSA T D.S; let bP := twBP T D.Bp; let b2 := twB2 T D.F D.Bp
  let VF := sumFinset D.S D.Bp; let Z₀ := SZ ∩ T.slice α₀
  have he0' : eA α₀ ≤ Z₀.card := he0
  let eZ : Z ↪ (Z ⊕ Sigma T.A) ⊕ Sigma T.B :=
    ⟨.inl ∘ .inl, fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  let eA0 : T.A α₀ ↪ (Z ⊕ Sigma T.A) ⊕ Sigma T.B :=
    ⟨fun a => .inl (.inr ⟨α₀, a⟩),
      fun _ _ h => eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj (Sum.inl.inj h))).2⟩
  let eB0 : T.B α₀ ↪ (Z ⊕ Sigma T.A) ⊕ Sigma T.B :=
    ⟨fun b => .inr ⟨α₀, b⟩, fun _ _ h => eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj h)).2⟩
  let X := Z₀.map eZ ∪ (sA α₀).map eA0 ∪ (b2 α₀).map eB0
  have hiZ : ∀ {z}, z ∈ Z₀ → Sum.inl (.inl z) ∈ X := fun h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.2 ⟨_, h, rfl⟩))
  have hiA : ∀ {a}, a ∈ sA α₀ → Sum.inl (.inr ⟨α₀, a⟩) ∈ X := fun h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.2 ⟨_, h, rfl⟩))
  have hiB : ∀ {b}, b ∈ b2 α₀ → Sum.inr ⟨α₀, b⟩ ∈ X := fun h =>
    Finset.mem_union_right _ (Finset.mem_map.2 ⟨_, h, rfl⟩)
  have hmX : ∀ {u}, u ∈ X → (∃ z ∈ Z₀, eZ z = u) ∨ (∃ a ∈ sA α₀, eA0 a = u) ∨
      ∃ b ∈ b2 α₀, eB0 b = u := fun h => by
    simp only [X, Finset.mem_union, Finset.mem_map] at h
    exact h.elim (fun h => h.elim .inl (.inr ∘ .inl)) (.inr ∘ .inr)
  have hXs : X ⊆ VF := fun u hu => by
    rcases hmX hu with ⟨z, hz, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact twInl.2 (twMF.1 (Finset.mem_inter.1 hz).1).2
    · exact twInl.2 (twMF.1 ha).2
    · exact twInr.2 (twMF.1 (twMF.1 hb).1).2
  obtain ⟨aSt, haSt⟩ := Finset.card_pos.1 (hp0p.trans (D.hp1l α₀))
  have hXZ : ∀ x ∈ X, ∀ y ∉ X, D.F.Adj x y → ∃ z ∈ Z₀, x = .inl (.inl z) := fun x hx y hy ha => by
    rcases hmX hx with ⟨z, hz, rfl⟩ | ⟨a, -, rfl⟩ | ⟨b, -, rfl⟩
    · exact ⟨z, hz, rfl⟩
    · have hr := D.hFG ha; rcases y with _ | ⟨_, b⟩
      · simp [RawTowerData.rawGraph] at hr
      · rcases hr with ⟨he, -⟩; cases he.symm
        exact (hy (hiB (twInr.1 (D.hFs α₀ (.inl a) (.inr b) ha).2))).elim
    · have hr := D.hFG ha; rcases y with (z | ⟨_, a⟩) | _
      · obtain rfl : T.attach α₀ b = z := hr
        exact (hy (hiZ (Finset.mem_inter.2 ⟨twMF.2
          ⟨by simp, twInl.1 (D.hsp _ _ ha).2⟩, T.attach_mem α₀ b⟩))).elim
      · rcases hr with ⟨he, -⟩; cases he
        exact (hy (hiA (twInl.1 (D.hFs α₀ (.inr b) (.inl a) ha).2))).elim
      · simp [RawTowerData.rawGraph] at hr
  let Y := VF \ X
  have hnoX : ∀ β, β ≠ α₀ → ∀ u ∈ sumFinset (sA β) (b2 β), twE T β u ∈ Y := fun β hβ u hu => by
    refine Finset.mem_sdiff.2 ⟨?_, fun hx => ?_⟩
    · rcases u with a | b
      · exact twInl.2 (twMF.1 (twInl.1 hu)).2
      · exact twInr.2 (twMF.1 (twMF.1 (twInr.1 hu)).1).2
    · rcases hmX hx with ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩
      · cases u <;> cases h
      · cases u with
        | inl _ => exact hβ (congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj h))).symm
        | inr _ => cases h
      · cases u with
        | inl _ => cases h
        | inr _ => exact hβ (congrArg Sigma.fst (Sum.inr.inj h)).symm
  have hcT : ∑ u ∈ Y, (X.filter (D.F.Adj u ·)).card = 2 * Z₀.card - eA α₀ := by
    have hsw : ∑ u ∈ Y, (X.filter (D.F.Adj u ·)).card = ∑ x ∈ X, (Y.filter (D.F.Adj x ·)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [D.F.adj_comm]
    have hrd : ∑ x ∈ X, (Y.filter (D.F.Adj x ·)).card =
        ∑ z ∈ Z₀, (Y.filter (D.F.Adj (.inl (.inl z)) ·)).card := by
      rw [← Finset.sum_subset (s₁ := Z₀.map eZ)
        (Finset.subset_union_left.trans Finset.subset_union_left), Finset.sum_map]
      · rfl
      · intro x hx hn
        refine Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u h => ?_)
        obtain ⟨uY, ha⟩ := twMF.1 h
        obtain ⟨z, hz, rfl⟩ := hXZ x hx u (Finset.mem_sdiff.1 uY).2 ha
        exact hn (Finset.mem_map.2 ⟨z, hz, rfl⟩)
    have hzp : ∀ z ∈ Z₀, (Y.filter (D.F.Adj (.inl (.inl z)) ·)).card +
        (X.filter (D.F.Adj (.inl (.inl z)) ·)).card = 2 := fun z hz => by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ h1 h2 =>
          (Finset.mem_sdiff.1 (twMF.1 h1).1).2 (twMF.1 h2).1),
        show Y.filter (D.F.Adj (.inl (.inl z)) ·) ∪ X.filter (D.F.Adj (.inl (.inl z)) ·) =
          D.F.neighborFinset (.inl (.inl z)) by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Y, Finset.mem_sdiff,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => h.elim And.right And.right, fun h =>
            if hx : u ∈ X then .inr ⟨hx, h⟩ else .inl ⟨⟨(D.hsp _ _ h).2, hx⟩, h⟩⟩,
        D.F.card_neighborFinset_eq_degree]
      exact D.hdA _ (twMF.1 (Finset.mem_inter.1 hz).1).2
    have hsX : ∑ z ∈ Z₀, (X.filter (D.F.Adj (.inl (.inl z)) ·)).card = eA α₀ := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm, ← Finset.sum_subset (s₁ := (b2 α₀).map eB0)
        Finset.subset_union_right, Finset.sum_map]
      · rw [hde α₀, Finset.card_filter]; refine Finset.sum_congr rfl fun b _ => ?_
        change (∑ z ∈ Z₀, if D.F.Adj (.inl (.inl z)) (.inr ⟨α₀, b⟩) then 1 else 0) = _
        by_cases ha : D.F.Adj (.inl (.inl (T.attach α₀ b))) (.inr ⟨α₀, b⟩)
        · have hm' : T.attach α₀ b ∈ Z₀ := Finset.mem_inter.2
            ⟨twMF.2 ⟨Finset.mem_univ _, twInl.1 (D.hsp _ _ ha).1⟩, T.attach_mem α₀ b⟩
          rw [Finset.sum_eq_single (T.attach α₀ b) (fun z _ hne => if_neg
            fun h : D.F.Adj (.inl (.inl z)) (.inr ⟨α₀, b⟩) =>
              hne (show T.attach α₀ b = z from D.hFG h).symm) (fun h => (h hm').elim), if_pos ha]
        · rw [if_neg ha]; exact Finset.sum_eq_zero fun z _ => if_neg fun h => by
            rw [← show T.attach α₀ b = z from D.hFG h] at h; exact ha h
      · exact fun u hu hn => Finset.sum_eq_zero fun z _ => if_neg fun h => by
          rcases hmX hu with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨b, hb, rfl⟩
          · exact (twRBip T).1 _ _ (D.hFG h)
          · exact (twRBip T).1 _ _ (D.hFG h)
          · exact hn (Finset.mem_map.2 ⟨b, hb, rfl⟩)
    have ht2 : ∑ z ∈ Z₀, (Y.filter (D.F.Adj (.inl (.inl z)) ·)).card +
        ∑ z ∈ Z₀, (X.filter (D.F.Adj (.inl (.inl z)) ·)).card = 2 * Z₀.card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hzp]; simp [mul_comm]
    omega
  let Ys : Set ((Z ⊕ Sigma T.A) ⊕ Sigma T.B) := (Y : Set _)
  obtain ⟨H, hHd⟩ : ∃ H : SimpleGraph Ys, H = D.F.induce Ys := ⟨_, rfl⟩
  let homY : H →g D.F := ⟨Subtype.val, fun h => by rw [hHd] at h; exact h⟩
  have hHa : H.IsAcyclic := fun u c hc => by
    have hm := twCycC D.hdA D.hdB D.hp0 D.hp1 (hXs (hiA haSt)) (Finset.mem_sdiff.1 u.2).1
      (hc.map Subtype.val_injective : (c.map homY).IsCycle)
    rcases List.mem_map.1 (c.support_map homY ▸ hm) with ⟨w, -, hw⟩
    exact (Finset.mem_sdiff.1 w.2).2 (by change w.1 = _ at hw; rw [hw]; exact hiA haSt)
  have hdS : ∀ y : Ys, D.F.degree y.1 = H.degree y + (X.filter (D.F.Adj y.1 ·)).card := fun y => by
    rw [← D.F.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
      ← Finset.card_map (Function.Embedding.subtype _), ← Finset.card_union_of_disjoint
        (Finset.disjoint_left.2 fun _ h1 h2 => by
          rcases Finset.mem_map.1 h1 with ⟨w, -, rfl⟩
          exact (Finset.mem_sdiff.1 w.2).2 (twMF.1 h2).1)]
    congr 1; ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coe_subtype, Finset.mem_filter]
    exact ⟨fun h => if hx : u ∈ X then .inr ⟨hx, h⟩ else
        .inl ⟨⟨u, Finset.mem_sdiff.2 ⟨(D.hsp _ _ h).2, hx⟩⟩, by rw [hHd]; exact h, rfl⟩,
      fun h => h.elim (fun ⟨_, hw, e⟩ => by rw [← e]; rw [hHd] at hw; exact hw) And.right⟩
  have hF2 : ∀ u ∈ VF, D.F.degree u ≤ 2 := fun u hu => by
    rcases u with x | b
    · exact (D.hdA x (twInl.1 hu)).le
    · exact D.hdB b (twInr.1 hu)
  let gCp : H.ConnectedComponent → ℕ := fun R =>
    ∑ y ∈ (Finset.univ : Finset Ys).filter (H.connectedComponentMk · = R), (2 - D.F.degree y.1)
  let hCp : H.ConnectedComponent → ℕ := fun R =>
    ∑ y ∈ (Finset.univ : Finset Ys).filter (H.connectedComponentMk · = R),
      (X.filter (D.F.Adj y.1 ·)).card
  have hgh : ∀ R, gCp R + hCp R = 2 := fun R => by
    let UR : Finset Ys := Finset.univ.filter (H.connectedComponentMk · = R)
    have ht : ∑ y ∈ UR, H.degree y + 2 = 2 * UR.card := twTrD hHa R
    have hs : gCp R + hCp R + ∑ y ∈ UR, H.degree y = 2 * UR.card := by
      simp only [gCp, hCp]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun y _ => show 2 - D.F.degree y.1 + _ + H.degree y = 2 by
          have := hdS y; have := hF2 y.1 (Finset.mem_sdiff.1 y.2).1; omega]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  let Ms := (twCc H).filter (hCp · = 2); let M1 := (twCc H).filter (hCp · = 1)
  have hfb : ∀ f : Ys → ℕ, ∑ R ∈ twCc H,
      ∑ y ∈ (Finset.univ : Finset Ys).filter (H.connectedComponentMk · = R), f y =
      ∑ y : Ys, f y := fun f => Finset.sum_fiberwise_of_maps_to (fun _ _ => twMCc H _) f
  have h2m : 2 * Ms.card + M1.card = 2 * Z₀.card - eA α₀ := by
    have hth : ∑ R ∈ twCc H, hCp R = ∑ u ∈ Y, (X.filter (D.F.Adj u ·)).card :=
      (hfb _).trans (Finset.sum_bij (fun y _ => y.1) (fun y _ => y.2) (fun _ _ _ _ => Subtype.ext)
        (fun u hu => ⟨⟨u, hu⟩, by simp, rfl⟩) fun _ _ => rfl)
    rw [← hcT, ← hth, ← Finset.sum_subset (s₁ := Ms ∪ M1) (fun R _ => twMCc H R),
      Finset.sum_union (Finset.disjoint_left.2 fun _ a b => by
        have := (twMF.1 a).2; have := (twMF.1 b).2; omega)]
    · rw [Finset.sum_congr rfl fun _ h => (twMF.1 h).2,
        Finset.sum_congr rfl fun _ h => (twMF.1 h).2,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]; ring
    · intro R _ hn; have := hgh R
      simp only [Finset.mem_union, Ms, M1, Finset.mem_filter, twMCc H R, true_and] at hn; omega
  have hm1 : M1.card ≤ 2 * D.pE :=
    calc M1.card = ∑ R ∈ M1, gCp R := by
          rw [Finset.sum_congr rfl fun R h => show gCp R = 1 by
            have := hgh R; have := (twMF.1 h).2; omega]; simp
      _ ≤ ∑ R ∈ twCc H, gCp R := Finset.sum_le_sum_of_subset fun R _ => twMCc H R
      _ = ∑ u ∈ Y, (2 - D.F.degree u) := (hfb _).trans (Finset.sum_bij (fun y _ => y.1)
          (fun y _ => y.2) (fun _ _ _ _ => Subtype.ext) (fun u hu => ⟨⟨u, hu⟩, by simp, rfl⟩)
          fun _ _ => rfl)
      _ ≤ ∑ u ∈ VF, (2 - D.F.degree u) := Finset.sum_le_sum_of_subset Finset.sdiff_subset
      _ = 2 * D.pE := by
          rw [show VF = sumFinset D.S D.Bp from rfl, sumFinset,
            Finset.sum_union (by simp [Finset.disjoint_left]), Finset.sum_map, Finset.sum_map]
          change (∑ a ∈ D.S, (2 - D.F.degree (.inl a))) + ∑ b ∈ D.Bp, _ = _
          rw [Finset.sum_eq_zero fun a ha => by simp [D.hdA a ha], zero_add]; exact D.hsB
  have h2p' : 2 * ((b2 α₀).card - (sA α₀).card) ≤ eA α₀ + 2 * D.pE := h2p
  have he0' : eA α₀ ≤ Z₀.card := he0
  refine ⟨Y, H, Ms, hHd, hnoX, by change Z₀.card ≤ _; omega,
    by change (b2 α₀).card - (sA α₀).card ≤ _; omega, fun R hR => ?_⟩
  have hh2 : hCp R = 2 := (twMF.1 hR).2
  have hg0 : gCp R = 0 := by have := hgh R; omega
  let UR : Finset Ys := Finset.univ.filter (H.connectedComponentMk · = R)
  have hd2R : ∀ y ∈ UR, D.F.degree y.1 = 2 := fun y hy => by
    have := Finset.sum_eq_zero_iff.1 hg0 y hy; have := hF2 y.1 (Finset.mem_sdiff.1 y.2).1; omega
  have hc1 : ∀ y ∈ UR, (X.filter (D.F.Adj y.1 ·)).card ≤ 1 := fun y _ => by
    by_contra hgt
    obtain ⟨x₁, h1, x₂, h2, hne⟩ := Finset.one_lt_card.1 (Nat.lt_of_not_le hgt)
    obtain ⟨z₁, -, rfl⟩ := hXZ x₁ (twMF.1 h1).1 y.1 (Finset.mem_sdiff.1 y.2).2
      (twMF.1 h1).2.symm
    obtain ⟨z₂, -, rfl⟩ := hXZ x₂ (twMF.1 h2).1 y.1 (Finset.mem_sdiff.1 y.2).2
      (twMF.1 h2).2.symm
    have a1 := D.hFG (twMF.1 h1).2.symm
    have a2 := D.hFG (twMF.1 h2).2.symm
    rcases y with ⟨(_ | _) | ⟨α, b⟩, _⟩
    · simp [RawTowerData.rawGraph] at a1
    · simp [RawTowerData.rawGraph] at a1
    · exact hne (congrArg (Sum.inl ∘ Sum.inl)
        ((show T.attach α b = z₁ from a1).symm.trans (show T.attach α b = z₂ from a2)))
  have he2 : (UR.filter fun y => (X.filter (D.F.Adj y.1 ·)).card = 1).card = 2 := by
    rw [Finset.card_filter, ← hh2]; refine Finset.sum_congr rfl fun y hy => ?_
    have := hc1 y hy; split_ifs <;> omega
  obtain ⟨y₁, y₂, hne, hpr⟩ := Finset.card_eq_two.1 he2
  have m1 : y₁ ∈ UR.filter fun y => (X.filter (D.F.Adj y.1 ·)).card = 1 := by simp [hpr]
  have m2 : y₂ ∈ UR.filter fun y => (X.filter (D.F.Adj y.1 ·)).card = 1 := by simp [hpr]
  obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.1 (twMF.1 m1).2
  obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.1 (twMF.1 m2).2
  have f1 := twMF.1 (hx₁ ▸ Finset.mem_singleton_self x₁)
  have f2 := twMF.1 (hx₂ ▸ Finset.mem_singleton_self x₂)
  obtain ⟨z₁, hz₁, rfl⟩ := hXZ x₁ f1.1 y₁.1 (Finset.mem_sdiff.1 y₁.2).2 f1.2.symm
  obtain ⟨z₂, hz₂, rfl⟩ := hXZ x₂ f2.1 y₂.1 (Finset.mem_sdiff.1 y₂.2).2 f2.2.symm
  obtain ⟨PH, hPH⟩ := (SimpleGraph.ConnectedComponent.eq.1
    ((twMF.1 (twMF.1 m1).1).2.trans
      (twMF.1 (twMF.1 m2).1).2.symm)).exists_isPath
  let PF := PH.map homY; have hPF : PF.IsPath := hPH.map Subtype.val_injective
  have hPU : ∀ u ∈ PF.support, ∃ hy : u ∈ Y, (⟨u, hy⟩ : Ys) ∈ UR := fun u hu => by
    rcases List.mem_map.1 (PH.support_map homY ▸ hu) with ⟨w, hw, rfl⟩
    exact ⟨w.2, twMF.2 ⟨by simp, (SimpleGraph.ConnectedComponent.eq.2
      (PH.takeUntil w hw).reachable.symm).trans (twMF.1 (twMF.1 m1).1).2⟩⟩
  have hzn : z₁ ≠ z₂ := fun he => by
    subst he
    let cyc : D.F.Walk (.inl (.inl z₁)) (.inl (.inl z₁)) := .cons f1.2.symm (PF.concat f2.2)
    have hzn' : Sum.inl (.inl z₁) ∉ PF.support := fun h =>
      (Finset.mem_sdiff.1 (hPU _ h).1).2 (hiZ hz₁)
    have hcy : cyc.IsCycle :=
      { edges_nodup := by
          simp only [cyc, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
            List.concat_eq_append, List.nodup_cons, List.mem_append, List.mem_singleton]
          refine ⟨fun h => h.elim (fun h => hzn' (PF.fst_mem_support_of_mem_edges h)) fun h => ?_,
            List.nodup_append.2 ⟨hPF.edges_nodup, List.nodup_singleton _, fun _ h1 _ h2 e => by
              subst e; cases List.mem_singleton.1 h2
              exact hzn' (PF.snd_mem_support_of_mem_edges h1)⟩⟩
          rw [Sym2.eq_swap] at h
          exact (Sym2.eq_iff.1 h).elim (fun h => hne (Subtype.ext h.1)) fun h => f1.2.ne h.1
        ne_nil := by simp [cyc]
        support_nodup := by
          simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons,
            SimpleGraph.Walk.support_concat]
          exact List.nodup_append.2 ⟨hPF.support_nodup, List.nodup_singleton _,
            fun _ h1 _ h2 e => hzn' ((List.mem_singleton.1 h2 ▸ e) ▸ h1)⟩ }
    have hcv := twCycC D.hdA D.hdB D.hp0 D.hp1 (hXs (hiA haSt)) (hXs (hiZ hz₁)) hcy
    simp only [cyc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat, List.mem_cons,
      List.mem_append] at hcv
    rcases hcv with e | hcv | e | e
    · cases e
    · exact (Finset.mem_sdiff.1 (hPU _ hcv).1).2 (hiA haSt)
    · cases e
    · cases e
  have hb2R : ∀ α b, Sum.inr ⟨α, b⟩ ∈ PF.support → b ∈ b2 α := fun α b hm => by
    obtain ⟨hy, yU⟩ := hPU _ hm
    have hc := twCgDB T D.hFG α b; have : D.F.degree (.inr ⟨α, b⟩) = 2 := hd2R ⟨_, hy⟩ yU
    exact twMF.2 ⟨twMF.2 ⟨by simp, twInr.1 (Finset.mem_sdiff.1 hy).1⟩,
      by split_ifs at hc <;> omega⟩
  rcases y₁ with ⟨sx | ⟨β₁, b₁⟩, _⟩
  · have := D.hFG f1.2.symm; cases sx <;> simp [RawTowerData.rawGraph] at this
  rcases y₂ with ⟨sx | ⟨β₂, b₂⟩, _⟩
  · have := D.hFG f2.2.symm; cases sx <;> simp [RawTowerData.rawGraph] at this
  obtain ⟨q, hq, z, β, K, len, z0e, zle, hsg, hij⟩ :=
    twSpl D α₀ PF.length PF le_rfl hPF (hb2R _ _ PF.start_mem_support) (hb2R _ _ PF.end_mem_support)
      (fun u h => let ⟨hy, yU⟩ := hPU u h; hd2R ⟨u, hy⟩ yU)
      (fun _ ha h => (Finset.mem_sdiff.1 (hPU _ h).1).2 (hiA ha)) hb2R z₁ z₂ hzn f1.2.symm f2.2.symm
      (fun h => (Finset.mem_sdiff.1 (hPU _ h).1).2 (hiZ hz₁))
      (fun h => (Finset.mem_sdiff.1 (hPU _ h).1).2 (hiZ hz₂))
  refine ⟨⟨q, hq, z, β, K, len, z0e ▸ (Finset.mem_inter.1 hz₁).2, zle ▸ (Finset.mem_inter.1 hz₂).2,
    by rwa [z0e, zle], fun i => (hsg i).1, fun i => (hsg i).2.1, fun i => (hsg i).2.2.1,
    fun i => (hsg i).2.2.2.1, fun i => ?_, hij⟩⟩
  obtain ⟨b, -, bp, bk⟩ := (hsg i).2.2.2.2; obtain ⟨hy, yU⟩ := hPU _ bp
  exact ⟨b, hy, (twMF.1 yU).2, bk⟩

open scoped Classical in
private theorem twCrit {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] {T : RawTowerData r Q Z}
    (hdich : T.HasExcursionDichotomy) (D : TwSys T) (eA : Fin Q → ℕ)
    (hde : ∀ α, eA α = ((twB2 T D.F D.Bp α).filter fun b =>
      D.F.Adj (.inl (.inl (T.attach α b))) (.inr ⟨α, b⟩)).card)
    (α₀ : Fin Q) (hk₀ : α₀.1 + 1 < Q)
    (hp0p : 1 ≤ (twB2 T D.F D.Bp α₀).card - (twSA T D.S α₀).card)
    (h2p : 2 * ((twB2 T D.F D.Bp α₀).card - (twSA T D.S α₀).card) ≤ eA α₀ + 2 * D.pE)
    (he0 : eA α₀ ≤ (twSZ T D.S ∩ T.slice α₀).card) (N : ℕ)
    (hplt : (∑ α ∈ Finset.univ.filter (fun α : Fin Q => α.1 < α₀.1),
        (((twB2 T D.F D.Bp α).card - (twSA T D.S α).card : ℕ) : ℚ)) < N / (100 * capC r))
    (hsp1 : ∑ β ∈ Finset.univ.filter (α₀ < ·),
        ((twB2 T D.F D.Bp β).card - (twSA T D.S β).card) ≤ N) :
    (capC r : ℚ) * (((twB2 T D.F D.Bp α₀).card - (twSA T D.S α₀).card : ℕ) : ℚ) +
      (twSZ T D.S ∩ T.slice α₀).card -
      etaR r / 4 * ∑ β ∈ Finset.univ.filter (α₀ < ·),
        (((twSA T D.S β).card - ((twB2 T D.F D.Bp β).card - (twSA T D.S β).card) : ℕ) : ℚ) ≤
      29 / 200 * N + (2 * capC r + 2) * D.pE := by
  obtain ⟨Y, H, Ms, hHd, hnoX, hz0, hp0, hRex⟩ := twCut D eA hde α₀ hp0p h2p he0
  let sA := twSA T D.S; let b2 := twB2 T D.F D.Bp
  let p1 : Fin Q → ℕ := fun α => (b2 α).card - (sA α).card
  let Fg := fun α => D.F.comap (twE T α)
  let sbF := Finset.univ.filter fun α : Fin Q => α.1 < α₀.1
  let spF := Finset.univ.filter (α₀ < ·)
  let Z₀ := twSZ T D.S ∩ T.slice α₀
  have hC9 : (9 : ℚ) ≤ capC r := by exact_mod_cast twC9 r
  obtain ⟨aSt, -⟩ := Finset.card_pos.1 (hp0p.trans (D.hp1l α₀))
  have hsCr : (capC r : ℚ) * p1 α₀ + Z₀.card ≤ 2 * capC r * Ms.card + (2 * capC r + 2) * D.pE := by
    have : (Z₀.card : ℚ) ≤ 2 * Ms.card + 2 * D.pE := by exact_mod_cast hz0
    have hpq : (p1 α₀ : ℚ) ≤ Ms.card + 2 * D.pE := by exact_mod_cast hp0
    have : (0 : ℚ) ≤ Ms.card := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ D.pE := Nat.cast_nonneg _; nlinarith
  let pk : ∀ R : Ms, TwExc T D.F sA b2 Y H α₀ R.1 := fun R => Classical.choice (hRex R.1 R.2)
  have hgI : Function.Injective (fun ri : Sigma fun R : Ms => Fin (pk R).q =>
      (⟨(pk ri.1).β ri.2, (pk ri.1).K ri.2⟩ : Sigma fun α => (Fg α).ConnectedComponent)) := by
    rintro ⟨R₁, i₁⟩ ⟨R₂, i₂⟩ heq
    have sm : ∀ {γ₁ γ₂} {K₁ : (Fg γ₁).ConnectedComponent} {K₂ : (Fg γ₂).ConnectedComponent}
        {c₁ c₂}, γ₁ ≠ α₀ → γ₁ = γ₂ → HEq K₁ K₂ → ∀ (b₁ : T.B γ₁) (y₁ : Sum.inr ⟨γ₁, b₁⟩ ∈ Y),
        H.connectedComponentMk ⟨_, y₁⟩ = c₁ → (Fg γ₁).connectedComponentMk (.inr b₁) = K₁ →
        ∀ (b₂ : T.B γ₂) (y₂ : Sum.inr ⟨γ₂, b₂⟩ ∈ Y),
        H.connectedComponentMk ⟨_, y₂⟩ = c₂ → (Fg γ₂).connectedComponentMk (.inr b₂) = K₂ →
        c₁ = c₂ := by
      rintro γ _ K₁ _ _ _ hne rfl hK b₁ y₁ r1 k1 b₂ y₂ r2 k2; cases eq_of_heq hK
      obtain ⟨wg⟩ := SimpleGraph.ConnectedComponent.eq.1 (k1.trans k2.symm)
      have go : ∀ {u₁ u₂} (_ : (Fg γ).Walk u₁ u₂) (a : twE T γ u₁ ∈ Y) (b : twE T γ u₂ ∈ Y),
          H.Reachable ⟨twE T γ u₁, a⟩ ⟨twE T γ u₂, b⟩ := by
        intro _ _ qw; induction qw with
        | nil => intro _ _; exact .refl _
        | cons ha _ ih =>
          intro a b; have m := hnoX γ hne _ (D.hFs γ _ _ ha).2
          exact (SimpleGraph.Adj.reachable (G := H) (by rw [hHd]; exact ha : H.Adj _ ⟨_, m⟩)).trans
            (ih m b)
      exact r1.symm.trans ((SimpleGraph.ConnectedComponent.eq.2 (go wg y₁ y₂)).trans r2)
    obtain ⟨b₁, y₁, r1, k1⟩ := (pk R₁).hwit i₁; obtain ⟨b₂, y₂, r2, k2⟩ := (pk R₂).hwit i₂
    obtain rfl : R₁ = R₂ := Subtype.ext (sm ((pk R₁).hβne i₁) (congrArg Sigma.fst heq)
      (Sigma.ext_iff.1 heq).2 b₁ y₁ r1 k1 b₂ y₂ r2 k2)
    exact Sigma.ext rfl (heq_of_eq ((pk R₁).hinj i₁ i₂ heq))
  let gdM : Finset Ms := Finset.univ.filter fun R => ∀ i, α₀ < (pk R).β i
  let bdM : Finset Ms := Finset.univ.filter fun R => ¬ ∀ i, α₀ < (pk R).β i
  let lgM := gdM.filter fun R => 16 * capC r ≤ (pk R).q
  let shM := gdM.filter fun R => ¬ 16 * capC r ≤ (pk R).q
  have hMc : Ms.card = bdM.card + lgM.card + shM.card := by
    have h1 : gdM.card + bdM.card = (Finset.univ : Finset Ms).card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : lgM.card + shM.card = gdM.card := Finset.card_filter_add_card_filter_not _
    have : (Finset.univ : Finset Ms).card = Ms.card := by simp
    omega
  have hsAc : ∀ α, (twAC (Fg α) (b2 α)).card = p1 α ∧ (∀ K ∈ twAC (Fg α) (b2 α),
      1 ≤ twCA (Fg α) (sA α) K) ∧ ∑ K ∈ twAC (Fg α) (b2 α), (twCA (Fg α) (sA α) K - 1) =
      (sA α).card - p1 α := fun α => by
    obtain ⟨a, b, c, -⟩ := twGCF (twFBip T D.hFG α) (D.hFs α) (D.hFdA α) (D.hFd1 α)
      (D.hFd2 α) (D.hFac α)
    exact ⟨a, b, c⟩
  have hbad : bdM.card ≤ ∑ α ∈ sbF, p1 α := by
    have hpk : ∀ R ∈ bdM, ∃ i, (pk R).β i ∈ sbF := fun R hR => by
      have hn := (twMF.1 hR).2; push Not at hn; rcases hn with ⟨i, hle⟩
      exact ⟨i, twMF.2 ⟨by simp,
        Nat.lt_of_le_of_ne (Fin.le_def.1 hle) (Fin.val_ne_of_ne ((pk R).hβne i))⟩⟩
    let fb : Ms → Sigma fun α => (Fg α).ConnectedComponent := fun R =>
      if h : R ∈ bdM then ⟨(pk R).β (hpk R h).choose, (pk R).K (hpk R h).choose⟩
      else ⟨α₀, (Fg α₀).connectedComponentMk (.inl aSt)⟩
    rw [show ∑ α ∈ sbF, p1 α = (sbF.sigma fun α => twAC (Fg α) (b2 α)).card by
      rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun α _ => (hsAc α).1.symm]
    refine Finset.card_le_card_of_injOn fb (fun R hR => ?_) fun R₁ h₁ R₂ h₂ he => ?_
    · rw [show fb R = _ from dif_pos hR]
      exact Finset.mem_sigma.2 ⟨(hpk R hR).choose_spec, (pk R).hKm _⟩
    · rw [show fb R₁ = _ from dif_pos h₁, show fb R₂ = _ from dif_pos h₂] at he
      exact congrArg Sigma.fst (@hgI ⟨R₁, _⟩ ⟨R₂, _⟩ he)
  have hlng : 16 * capC r * lgM.card ≤ N :=
    (calc 16 * capC r * lgM.card = ∑ _R ∈ lgM, 16 * capC r := by simp [mul_comm]
      _ ≤ ∑ R ∈ lgM, (pk R).q := Finset.sum_le_sum fun _ h => (twMF.1 h).2
      _ ≤ ∑ R ∈ gdM, (pk R).q := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (gdM.sigma fun R => (Finset.univ : Finset (Fin (pk R).q))).card := by
          simp [Finset.card_sigma]
      _ ≤ (spF.sigma fun β => twAC (Fg β) (b2 β)).card :=
          Finset.card_le_card_of_injOn (fun ri => ⟨(pk ri.1).β ri.2, (pk ri.1).K ri.2⟩)
            (fun ri h => Finset.mem_sigma.2 ⟨twMF.2 ⟨by simp,
              (twMF.1 (Finset.mem_sigma.1 h).1).2 ri.2⟩, (pk ri.1).hKm ri.2⟩)
            fun _ _ _ _ h => hgI h
      _ = ∑ β ∈ spF, p1 β := by
          rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun β _ => (hsAc β).1).trans hsp1
  have hshE : ∀ R ∈ shM, 2 * (capC r : ℚ) ≤ etaR r / 4 *
      ∑ i, ((twCA (Fg ((pk R).β i)) (sA ((pk R).β i)) ((pk R).K i) - 1 : ℕ) : ℚ) := fun R hR => by
    obtain ⟨hgd, hnl⟩ := twMF.1 hR
    have hgt := (hdich α₀ hk₀ _ (pk R).hq (pk R).z (pk R).β (pk R).len (pk R).hz0 (pk R).hzl
      (pk R).hzne fun i => ⟨(twMF.1 hgd).2 i, (pk R).hwk i⟩).resolve_left hnl
    have hid : ∑ i, ((pk R).len i + 2) ≤
        2 * ∑ i, (twCA (Fg ((pk R).β i)) (sA ((pk R).β i)) ((pk R).K i) - 1) + 4 * (pk R).q :=
      (Finset.sum_le_sum fun i _ => show (pk R).len i + 2 ≤
        2 * (twCA (Fg ((pk R).β i)) (sA ((pk R).β i)) ((pk R).K i) - 1) + 4 by
        have hli := (pk R).hlen i
        change (pk R).len i = 2 * twCA (Fg ((pk R).β i)) (sA ((pk R).β i)) ((pk R).K i) at hli
        omega).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_comm _ 4])
    have : 4 * (pk R).q ≤ 64 * 4 ^ (r - 3) * capC r :=
      calc 4 * (pk R).q ≤ 4 * (16 * capC r) := Nat.mul_le_mul_left 4 (le_of_not_ge hnl)
        _ = 64 * 1 * capC r := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 (Nat.one_le_pow _ _ (by omega)))
    have hxq : (32 : ℚ) * 4 ^ (r - 3) * capC r ≤
        ∑ i, ((twCA (Fg ((pk R).β i)) (sA ((pk R).β i)) ((pk R).K i) - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 32 * 4 ^ (r - 3) * capC r ≤ ∑ i, _ by linarith)
    have := mul_le_mul_of_nonneg_left hxq (show (0 : ℚ) ≤ etaR r / 4 by linarith [twEPos r])
    have : etaR r / 4 * ((32 : ℚ) * 4 ^ (r - 3) * capC r) = 4 * capC r := by
      unfold etaR; field_simp; ring
    linarith
  have hshS : 2 * (capC r : ℚ) * shM.card ≤
      etaR r / 4 * ∑ β ∈ spF, (((sA β).card - p1 β : ℕ) : ℚ) := by
    let g : (Sigma fun α => (Fg α).ConnectedComponent) → ℕ :=
      fun x => twCA (Fg x.1) (sA x.1) x.2 - 1
    let fn : (Sigma fun R : Ms => Fin (pk R).q) →
        Sigma fun β : Fin Q => (Fg β).ConnectedComponent :=
      fun ri => ⟨(pk ri.1).β ri.2, (pk ri.1).K ri.2⟩
    have hn : ∑ R ∈ shM, ∑ i, g (fn ⟨R, i⟩) ≤ ∑ β ∈ spF, ((sA β).card - p1 β) :=
      calc ∑ R ∈ shM, ∑ i, g (fn ⟨R, i⟩)
          = ∑ ri ∈ shM.sigma fun _ => Finset.univ, g (fn ri) :=
            (Finset.sum_sigma shM (fun _ => Finset.univ) fun ri => g (fn ri)).symm
        _ = ∑ x ∈ (shM.sigma fun _ => Finset.univ).image fn, g x :=
            (Finset.sum_image fun _ _ _ _ h => hgI h).symm
        _ ≤ ∑ x ∈ spF.sigma fun β => twAC (Fg β) (b2 β), g x :=
            Finset.sum_le_sum_of_subset fun _ hx => by
              rcases Finset.mem_image.1 hx with ⟨ri, h, rfl⟩
              exact Finset.mem_sigma.2 ⟨twMF.2 ⟨by simp, (twMF.1
                (twMF.1 (Finset.mem_sigma.1 h).1).1).2 ri.2⟩, (pk ri.1).hKm ri.2⟩
        _ = _ := by
            rw [Finset.sum_sigma spF _ g]; exact Finset.sum_congr rfl fun β _ => (hsAc β).2.2
    calc 2 * (capC r : ℚ) * shM.card = ∑ _R ∈ shM, 2 * (capC r : ℚ) := by simp [mul_comm]
      _ ≤ ∑ R ∈ shM, _ := Finset.sum_le_sum hshE
      _ = etaR r / 4 * _ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by linarith [twEPos r])
  have : (bdM.card : ℚ) * (100 * capC r) < N :=
    (lt_div_iff₀ (show (0 : ℚ) < 100 * capC r by linarith)).1
      ((show (bdM.card : ℚ) ≤ ∑ α ∈ sbF, (p1 α : ℚ) by exact_mod_cast hbad).trans_lt hplt)
  have : (16 : ℚ) * capC r * lgM.card ≤ N := by exact_mod_cast hlng
  have hMd : 2 * (capC r : ℚ) * Ms.card =
      2 * capC r * bdM.card + 2 * capC r * lgM.card + 2 * capC r * shM.card := by
    rw [show (Ms.card : ℚ) = bdM.card + lgM.card + shM.card by exact_mod_cast hMc]; ring
  change (capC r : ℚ) * p1 α₀ + Z₀.card -
    etaR r / 4 * ∑ β ∈ spF, (((sA β).card - p1 β : ℕ) : ℚ) ≤ _
  linarith

private theorem twCsA {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (hr : 3 ≤ r)
    (T : RawTowerData r Q Z) {pE : ℕ} {S : Finset (Z ⊕ Sigma T.A)} {Bp : Finset (Sigma T.B)}
    (hsys : HasSpanningSystem T.rawGraph pE S Bp) (hnZ : ∀ z, Sum.inl z ∉ S) :
    (bipEdgeCount T.rawGraph S Bp : ℚ) ≤ (4 - etaR (r + 1)) * S.card + (capC (r + 1) * pE : ℚ) := by
  classical
  have hBp := twSpC (twRBip T) hsys
  rcases hsys with ⟨F, hFG, hsp, hdA, hdB, hsB, hp0, hp1⟩
  let sA := twSA T S; let bP := twBP T Bp; let Fg := fun α => F.comap (twE T α)
  have hSS : S.card = ∑ α, (sA α).card := by
    have : S = ((Finset.univ : Finset (Fin Q)).sigma sA).map Function.Embedding.inr := by
      ext (z | ⟨α, a⟩) <;> simp [sA, twSA, hnZ]
    rw [this, Finset.card_map, Finset.card_sigma]
  have hBS : Bp.card = ∑ α, (bP α).card := by simpa [bP, twBP] using twSumBp T Bp fun _ => (1 : ℕ)
  have hmE : ∀ α u, twE T α u ∈ sumFinset S Bp ↔ u ∈ sumFinset (sA α) (bP α) := fun α u => by
    cases u with
    | inl a =>
      change (Sum.inl (.inr ⟨α, a⟩) : (Z ⊕ Sigma T.A) ⊕ Sigma T.B) ∈ _ ↔
        (Sum.inl a : T.A α ⊕ T.B α) ∈ _
      simp [twInl, sA, twSA]
    | inr b =>
      change (Sum.inr ⟨α, b⟩ : (Z ⊕ Sigma T.A) ⊕ Sigma T.B) ∈ _ ↔
        (Sum.inr b : T.A α ⊕ T.B α) ∈ _
      simp [twInr, bP, twBP]
  have hFs : ∀ α u v, (Fg α).Adj u v → u ∈ sumFinset (sA α) (bP α) ∧ v ∈ sumFinset (sA α) (bP α) :=
    fun α u v h => ⟨(hmE α u).1 (hsp _ _ h).1, (hmE α v).1 (hsp _ _ h).2⟩
  have hFA : ∀ α, ∀ a ∈ sA α, (Fg α).degree (.inl a) = 2 := fun α a h =>
    (twCgDA T hFG α a).trans (hdA _ (twMF.1 h).2)
  have hFB : ∀ α, ∀ b ∈ bP α, (Fg α).degree (.inr b) ≤ 2 := fun α b h => by
    have hb' := hdB _ (twMF.1 h).2; rw [twCgDB T hFG α b] at hb'
    change (F.comap (twE T α)).degree (.inr b) ≤ 2; omega
  have heS : bipEdgeCount T.rawGraph S Bp = ∑ α, bipEdgeCount (T.gadget α) (sA α) (bP α) := by
    have hl : bipEdgeCount T.rawGraph S Bp =
        ∑ α, ∑ b ∈ bP α, (S.filter fun x => T.rawGraph.Adj (.inl x) (.inr ⟨α, b⟩)).card := by
      unfold bipEdgeCount; rw [Finset.card_filter, Finset.sum_product_right]
      exact (Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm).trans (twSumBp T Bp _)
    rw [hl]; refine Finset.sum_congr rfl fun α _ => ?_
    unfold bipEdgeCount; rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.card_filter]
    refine (Finset.card_bij (fun a _ => (Sum.inr ⟨α, a⟩ : Z ⊕ Sigma T.A))
      (fun a ha => twMF.2 ⟨(twMF.1 (twMF.1 ha).1).2,
        rfl, (twMF.1 ha).2⟩)
      (fun _ _ _ _ h => eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj h)).2) fun x hx => ?_).symm
    obtain ⟨hxS, hr⟩ := twMF.1 hx
    rcases x with z | ⟨_, a⟩
    · exact (hnZ z hxS).elim
    · rcases hr with ⟨he, ha⟩; cases he
      exact ⟨a, twMF.2 ⟨twMF.2 ⟨by simp, hxS⟩, ha⟩, rfl⟩
  have hes := twESuc hr; have hep := twEPos r
  rcases Nat.eq_zero_or_pos pE with rfl | hpp
  · obtain ⟨⟨z | ⟨α₀, a₀⟩, hx₀⟩, hcn⟩ := hp0 rfl
    · exact (hnZ z hx₀).elim
    have hsm : ∀ u ∈ sumFinset S Bp, ∃ w ∈ sumFinset (sA α₀) (bP α₀), twE T α₀ w = u :=
      fun u hu => by
      obtain ⟨pw⟩ := hcn.preconnected ⟨_, twInl.2 hx₀⟩ ⟨u, hu⟩
      have go : ∀ {q₁ q₂} (_ : (F.induce (sumFinset S Bp : Set _)).Walk q₁ q₂),
          (∃ w, twE T α₀ w = q₁.1) → ∃ w, twE T α₀ w = q₂.1 := by
        intro _ _ qw; induction qw with
        | nil => exact id
        | @cons y₁ y₂ _ ha _ ih =>
          rintro ⟨a | b, hw⟩ <;>
            (have hr : T.rawGraph.Adj y₁.1 y₂.1 := hFG ha; rw [← hw] at hr; apply ih)
          · rcases y₂ with ⟨x | ⟨_, b⟩, _⟩
            · cases x <;> simp [twE, RawTowerData.rawGraph] at hr
            · rcases hr with ⟨he, -⟩; cases he.symm; exact ⟨.inr b, rfl⟩
          · rcases y₂ with ⟨(z | ⟨_, a⟩) | _, ym⟩
            · exact (hnZ z (twInl.1 ym)).elim
            · rcases hr with ⟨he, -⟩; cases he; exact ⟨.inl a, rfl⟩
            · simp [twE, RawTowerData.rawGraph] at hr
      obtain ⟨w, rfl⟩ := go pw ⟨.inl a₀, rfl⟩; exact ⟨w, (hmE α₀ w).1 hu, rfl⟩
    have hot : ∀ α, α ≠ α₀ → sA α = ∅ := fun α hne =>
      Finset.eq_empty_iff_forall_notMem.2 fun a ha => by
        obtain ⟨_ | _, -, hw⟩ := hsm _ (twInl.2 (twMF.1 ha).2)
        · exact hne (congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj hw))).symm
        · cases hw
    have ha0 : a₀ ∈ sA α₀ := twMF.2 ⟨by simp, hx₀⟩
    have hsy0 : HasSpanningSystem (T.gadget α₀) 0 (sA α₀) (bP α₀) :=
      ⟨Fg α₀, twCgLe T hFG α₀, hFs α₀, hFA α₀, hFB α₀, by
          rw [mul_zero]; refine Finset.sum_eq_zero fun b hb => ?_
          have hc := twCgDB T hFG α₀ b
          rw [if_neg fun h => hnZ _ (twInl.1 (hsp _ _ h).1), add_zero] at hc
          have h0 : ∑ x ∈ Bp, (2 - F.degree (.inr x)) = 0 := by simpa using hsB
          have := Finset.sum_eq_zero_iff.1 h0 _ (twMF.1 hb).2
          change 2 - (F.comap (twE T α₀)).degree (.inr b) = 0; omega,
        fun _ => ⟨⟨a₀, ha0⟩,
          { preconnected := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => by
              obtain ⟨pw⟩ := hcn.preconnected ⟨_, (hmE α₀ w₁).2 h₁⟩ ⟨_, (hmE α₀ w₂).2 h₂⟩
              have bk : ∀ {q₁ q₂} (_ : (F.induce (sumFinset S Bp : Set _)).Walk q₁ q₂)
                  (u₁ u₂ : (sumFinset (sA α₀) (bP α₀) : Set _)),
                  twE T α₀ u₁.1 = q₁.1 → twE T α₀ u₂.1 = q₂.1 →
                  ((Fg α₀).induce (sumFinset (sA α₀) (bP α₀) : Set _)).Reachable u₁ u₂ := by
                intro _ _ qw; induction qw with
                | nil =>
                  intro u₁ u₂ e1 e2
                  cases Subtype.ext ((twE T α₀).injective (e1.trans e2.symm)); exact .refl _
                | @cons y₁ y₂ _ ha _ ih =>
                  intro u₁ u₂ e1 e2; obtain ⟨wm, wm', we⟩ := hsm y₂.1 y₂.2
                  have ha' : ((Fg α₀).induce _).Adj u₁ ⟨wm, wm'⟩ := by
                    change F.Adj (twE T α₀ u₁.1) (twE T α₀ wm); rw [e1, we]; exact ha
                  exact ha'.reachable.trans (ih ⟨wm, wm'⟩ u₂ we e2)
              exact bk pw ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ rfl rfl
            nonempty := ⟨⟨.inl a₀, twInl.2 ha0⟩⟩ }⟩, by omega⟩
    have hpb0 := T.pathBound α₀ 0 (sA α₀) (bP α₀) hsy0
    rw [heS, Finset.sum_eq_single α₀ (fun α _ h => by simp [hot α h, bipEdgeCount]) (by simp),
      hSS, Finset.sum_eq_single α₀ (fun α _ h => by simp [hot α h]) (by simp), hes]
    simp only [Nat.cast_zero, mul_zero, add_zero] at hpb0 ⊢
    have : (0 : ℚ) ≤ (sA α₀).card := Nat.cast_nonneg _; nlinarith
  · let pα : Fin Q → ℕ := fun α => (bP α).card - (sA α).card
    have hle : ∀ α, (sA α).card ≤ (bP α).card ∧ (bipEdgeCount (T.gadget α) (sA α) (bP α) : ℚ) ≤
        (4 - etaR r) * (sA α).card + capC r * pα α := fun α => by
      by_cases hbe : (bP α).Nonempty
      · obtain ⟨lt, sy, -⟩ := twAcSp (T.bip α) (twCgLe T hFG α) (hFs α) (hFA α) (hFB α)
          ((hp1 hpp).of_comap _) hbe
        exact ⟨lt.le, by simpa [pα, mul_assoc] using T.pathBound α (pα α) (sA α) (bP α) sy⟩
      · have be := Finset.not_nonempty_iff_eq_empty.1 hbe
        have se : sA α = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun a ha => by
          obtain ⟨a' | b, hv⟩ := Finset.card_pos.1
            (by rw [(Fg α).card_neighborFinset_eq_degree, hFA α a ha]; omega)
          · exact (T.bip α).1 a a' (twCgLe T hFG α (((Fg α).mem_neighborFinset _ _).1 hv))
          · exact Finset.notMem_empty b (be ▸ twInr.1 (hFs α _ _
              (((Fg α).mem_neighborFinset _ _).1 hv)).2)
        simp [be, se, pα, bipEdgeCount]
    have hps : ∑ α, pα α = pE := by
      have : ∑ α, pα α + ∑ α, (sA α).card = ∑ α, (bP α).card :=
        (Finset.sum_add_distrib.symm).trans (Finset.sum_congr rfl fun α _ =>
          Nat.sub_add_cancel (hle α).1)
      omega
    have hsq : (bipEdgeCount T.rawGraph S Bp : ℚ) ≤ (4 - etaR r) * S.card + capC r * pE := by
      rw [heS, Nat.cast_sum]
      refine (Finset.sum_le_sum fun α _ => (hle α).2).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        show (∑ α, ((sA α).card : ℚ)) = S.card by exact_mod_cast hSS.symm,
        show (∑ α, (pα α : ℚ)) = pE by exact_mod_cast hps]
    have : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ (capC r : ℚ) * pE := by positivity
    rw [hes, show (capC (r + 1) : ℚ) = 6 * capC r by exact_mod_cast twCSuc hr]; nlinarith

open scoped Classical in
private theorem twEAB {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (T : RawTowerData r Q Z)
    {pE : ℕ} {S : Finset (Z ⊕ Sigma T.A)} {Bp : Finset (Sigma T.B)}
    {F : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Sigma T.B)} (hFG : F ≤ T.rawGraph)
    (hsp : ∀ u v, F.Adj u v → u ∈ sumFinset S Bp ∧ v ∈ sumFinset S Bp)
    (hdB : ∀ b ∈ Bp, F.degree (.inr b) ≤ 2) (hsB : ∑ b ∈ Bp, (2 - F.degree (.inr b)) = 2 * pE)
    (α : Fin Q) (p1 : ℕ) (hb2c : (twB2 T F Bp α).card = (twSA T S α).card + p1)
    (hFs : ∀ u v, (F.comap (twE T α)).Adj u v →
      u ∈ sumFinset (twSA T S α) (twB2 T F Bp α) ∧ v ∈ sumFinset (twSA T S α) (twB2 T F Bp α))
    (hFA : ∀ a ∈ twSA T S α, (F.comap (twE T α)).degree (.inl a) = 2)
    (hF2 : ∀ b ∈ twB2 T F Bp α, (F.comap (twE T α)).degree (.inr b) ≤ 2) :
    let eA := ((twB2 T F Bp α).filter
      fun b => F.Adj (.inl (.inl (T.attach α b))) (.inr ⟨α, b⟩)).card
    2 * p1 ≤ eA + 2 * pE ∧ eA ≤ (twSZ T S ∩ T.slice α).card := by
  intro eA; let b2 := twB2 T F Bp α
  let en := b2.filter fun b => (F.comap (twE T α)).degree (.inr b) = 1
  have hec : en.card = 2 * p1 := by
    obtain ⟨-, h2, -⟩ := twDegBal (twFBip T hFG α) hFs hFA hF2
    rw [Finset.card_filter, ← show ∑ b ∈ b2, (2 - (F.comap (twE T α)).degree (.inr b)) = 2 * p1 by
      exact h2.trans (by rw [hb2c]; omega)]
    exact Finset.sum_congr rfl fun b hb => by
      have := (twMF.1 hb).2; have := hF2 b hb; split_ifs <;> omega
  have hsb : (b2.filter fun b => F.Adj (.inl (.inl (T.attach α b))) (.inr ⟨α, b⟩)) ⊆ en :=
    fun b hb => by
      obtain ⟨bm, ha⟩ := twMF.1 hb; have hc := twCgDB T hFG α b; rw [if_pos ha] at hc
      have := (twMF.1 bm).2
      have := hdB _ (twMF.1 (twMF.1 bm).1).2
      exact twMF.2 ⟨bm, by omega⟩
  let fr := en.filter fun b => ¬ F.Adj (.inl (.inl (T.attach α b))) (.inr ⟨α, b⟩)
  have hdl : fr.card ≤ 2 * pE := by
    let eB : T.B α ↪ Sigma T.B := ⟨fun b => ⟨α, b⟩, fun _ _ h => eq_of_heq (Sigma.ext_iff.1 h).2⟩
    rw [← hsB]
    calc fr.card ≤ ∑ b ∈ fr, (2 - F.degree (.inr ⟨α, b⟩)) := by
          simpa using Finset.sum_le_sum fun b hb => show 1 ≤ 2 - F.degree (.inr ⟨α, b⟩) by
            obtain ⟨he, hn⟩ := twMF.1 hb; have hc := twCgDB T hFG α b
            rw [if_neg hn, add_zero] at hc; have := (twMF.1 he).2; omega
      _ = ∑ sb ∈ fr.map eB, (2 - F.degree (.inr sb)) :=
          (Finset.sum_map fr eB fun sb => 2 - F.degree (.inr sb)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset fun _ h => by
          rcases Finset.mem_map.1 h with ⟨_, hb, rfl⟩
          exact (twMF.1 (twMF.1
            (twMF.1 (twMF.1 hb).1).1).1).2
  have hse : eA + fr.card = en.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := en)
      fun b => F.Adj (.inl (.inl (T.attach α b))) (.inr ⟨α, b⟩)
    rwa [show (en.filter fun b => F.Adj (.inl (.inl (T.attach α b))) (.inr ⟨α, b⟩)) =
      b2.filter _ by ext b; exact ⟨fun h => twMF.2
        ⟨(twMF.1 (twMF.1 h).1).1, (twMF.1 h).2⟩,
        fun h => twMF.2 ⟨hsb h, (twMF.1 h).2⟩⟩] at h1
  exact ⟨by omega, Finset.card_le_card_of_injOn (T.attach α)
    (fun b hb => Finset.mem_inter.2 ⟨twMF.2
      ⟨by simp, twInl.1 (hsp _ _ (twMF.1 hb).2).1⟩, T.attach_mem α b⟩)
    fun _ _ _ _ h => T.attach_inj α h⟩

private theorem rawTower_hasPathBound {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (hr : 3 ≤ r) (hQ : 1 ≤ Q) (T : RawTowerData r Q Z)
    (hdich : T.HasExcursionDichotomy) :
    HasPathBound T.rawGraph (r + 1) := by
  classical
  intro pE S Bp hsys; let SZ := twSZ T S
  by_cases hSZ : SZ.card = 0
  · exact twCsA hr T hsys fun z hz =>
      Finset.notMem_empty z (Finset.card_eq_zero.1 hSZ ▸ twMF.2 ⟨by simp, hz⟩)
  have hBp := twSpC (twRBip T) hsys
  rcases hsys with ⟨F, hFG, hsp, hdA, hdB, hsB, hp0, hp1⟩
  let sA := twSA T S; let bP := twBP T Bp; let b2 := twB2 T F Bp
  let Fg := fun α => F.comap (twE T α)
  let bI := fun α => (bP α).filter fun b => (Fg α).degree (.inr b) = 0
  let p0 : Fin Q → ℕ := fun α => (bI α).card
  let p1 : Fin Q → ℕ := fun α => (b2 α).card - (sA α).card
  let c2 : Fin Q → ℕ := fun α => ((b2 α).filter fun b => T.attach α b ∈ SZ).card
  let N := SZ.card + pE
  have hSS : S.card = SZ.card + ∑ α, (sA α).card := by
    rw [show S = SZ.map .inl ∪ ((Finset.univ : Finset (Fin Q)).sigma sA).map .inr by
        ext (_ | ⟨_, _⟩) <;> simp [SZ, twSZ, sA, twSA],
      Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]), Finset.card_map,
      Finset.card_map, Finset.card_sigma]
  have hBS : Bp.card = ∑ α, (bP α).card := by simpa [bP, twBP] using twSumBp T Bp fun _ => (1 : ℕ)
  have hFA : ∀ α, ∀ a ∈ sA α, (Fg α).degree (.inl a) = 2 := fun α a h =>
    (twCgDA T hFG α a).trans (hdA _ (twMF.1 h).2)
  have hFB : ∀ α, ∀ b ∈ bP α, (Fg α).degree (.inr b) ≤ 2 := fun α b h => by
    have hb' := hdB _ (twMF.1 h).2; rw [twCgDB T hFG α b] at hb'
    change (F.comap (twE T α)).degree (.inr b) ≤ 2; omega
  have hFs : ∀ α u v, (Fg α).Adj u v →
      u ∈ sumFinset (sA α) (b2 α) ∧ v ∈ sumFinset (sA α) (b2 α) := by
    have one : ∀ α u v, (Fg α).Adj u v → u ∈ sumFinset (sA α) (b2 α) := fun α u v h => by
      have hu := (hsp _ _ h).1; rcases u with a | b
      · exact twInl.2 (twMF.2 ⟨by simp, twInl.1 hu⟩)
      · exact twInr.2 (twMF.2 ⟨twMF.2 ⟨by simp, twInr.1 hu⟩,
          by rw [← SimpleGraph.card_neighborFinset_eq_degree]
             exact Finset.card_pos.2 ⟨v, ((Fg α).mem_neighborFinset _ _).2 h⟩⟩)
    exact fun α u v h => ⟨one α u v h, one α v u h.symm⟩
  have hF1 : ∀ α, ∀ b ∈ b2 α, 1 ≤ (Fg α).degree (.inr b) := fun _ _ h => (twMF.1 h).2
  have hF2 : ∀ α, ∀ b ∈ b2 α, (Fg α).degree (.inr b) ≤ 2 := fun α _ h =>
    hFB α _ (twMF.1 h).1
  obtain ⟨zSt, hzSt⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hSZ)
  have hFc : ∀ α, (Fg α).IsAcyclic := fun α u c hc => by
    let hom : Fg α →g F := ⟨twE T α, id⟩
    have hu : twE T α u ∈ sumFinset S Bp := by
      cases e : c with | nil => exact (hc.ne_nil e).elim | cons ha _ => exact (hsp _ _ ha).1
    have hm := twCycC hdA hdB hp0 hp1 (twInl.2 (twMF.1 hzSt).2) hu
      (hc.map (twE T α).injective : (c.map hom).IsCycle)
    rcases List.mem_map.1 (c.support_map hom ▸ hm) with ⟨_ | _, -, hw⟩ <;> cases hw
  have hbU : ∀ α, bP α = b2 α ∪ bI α ∧ Disjoint (b2 α) (bI α) := fun α =>
    ⟨by ext b; simp only [b2, twB2, bP, bI, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => if h0 : (Fg α).degree (.inr b) = 0 then .inr ⟨h, h0⟩
          else .inl ⟨h, Nat.pos_of_ne_zero h0⟩, fun h => h.elim And.left And.left⟩,
      Finset.disjoint_left.2 fun _ a b => by
        have h1 : 1 ≤ (Fg α).degree (.inr _) := (twMF.1 a).2
        have h2 : (Fg α).degree (.inr _) = 0 := (twMF.1 b).2; omega⟩
  have hpP : ∀ α, (b2 α).card = (sA α).card + p1 α ∧ p1 α ≤ (sA α).card ∧
      (1 ≤ p1 α → HasSpanningSystem (T.gadget α) (p1 α) (sA α) (b2 α)) ∧
      (p1 α = 0 → sA α = ∅ ∧ b2 α = ∅) := fun α => by
    by_cases hne : (b2 α).Nonempty
    · obtain ⟨lt, sy, pl⟩ := twAcSp (T.bip α) (twCgLe T hFG α) (hFs α) (hFA α) (hF2 α) (hFc α) hne
      exact ⟨by dsimp only [p1]; omega, pl (hF1 α), fun _ => sy, fun h => by
        dsimp only [p1] at h; omega⟩
    · have be := Finset.not_nonempty_iff_eq_empty.1 hne
      have se : sA α = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun a ha => by
        obtain ⟨a' | b, hv⟩ := Finset.card_pos.1
          (by rw [(Fg α).card_neighborFinset_eq_degree, hFA α a ha]; omega)
        · exact (T.bip α).1 a a' (twCgLe T hFG α (((Fg α).mem_neighborFinset _ _).1 hv))
        · exact Finset.notMem_empty b (be ▸ twInr.1 (hFs α _ _
            (((Fg α).mem_neighborFinset _ _).1 hv)).2)
      simp [be, se, p1]
  have hp01 : ∑ α, (p0 α + p1 α) = N := by
    have : ∑ α, (bP α).card = ∑ α, (sA α).card + ∑ α, (p0 α + p1 α) :=
      (Finset.sum_congr rfl fun α _ => by
        rw [(hbU α).1, Finset.card_union_of_disjoint (hbU α).2, (hpP α).1]
        change (sA α).card + p1 α + p0 α = (sA α).card + (p0 α + p1 α); ring).trans
        Finset.sum_add_distrib
    omega
  have hp0l : ∑ α, p0 α ≤ 2 * pE := by
    rw [← hsB, twSumBp T Bp fun x => 2 - F.degree (.inr x)]
    refine Finset.sum_le_sum fun α _ => le_trans ?_
      (Finset.sum_le_sum_of_subset (show bI α ⊆ twBP T Bp α from Finset.filter_subset _ _))
    simpa [p0] using Finset.sum_le_sum (s := bI α) fun b hb =>
      show 1 ≤ 2 - F.degree (.inr ⟨α, b⟩) by
      have hc := twCgDB T hFG α b; rw [(twMF.1 hb).2, zero_add] at hc
      split_ifs at hc <;> omega
  have hcB : ∀ α, c2 α ≤ (sA α).card + p1 α ∧ c2 α ≤ (SZ ∩ T.slice α).card ∧ c2 α ≤ SZ.card :=
    fun α => by
      have h2 : c2 α ≤ (SZ ∩ T.slice α).card := Finset.card_le_card_of_injOn (T.attach α)
        (fun b h => Finset.mem_inter.2 ⟨(twMF.1 h).2, T.attach_mem α b⟩)
        fun _ _ _ _ h => T.attach_inj α h
      exact ⟨(hpP α).1 ▸ Finset.card_le_card (Finset.filter_subset _ _), h2,
        h2.trans (Finset.card_le_card Finset.inter_subset_left)⟩
  have hes := twESuc hr; have hep := twEPos r; have heh := twEHalf r
  obtain ⟨hl1, hl2⟩ := twCLin hr
  let sg : Fin Q → ℚ := fun α =>
    bipEdgeCount (T.gadget α) (sA α) (b2 α) + c2 α - (4 - etaR (r + 1)) * (sA α).card
  have hs0 : ∀ α, p1 α = 0 → sg α = 0 := fun α h => by
    obtain ⟨a, b⟩ := (hpP α).2.2.2 h; simp [sg, c2, a, b, bipEdgeCount]
  have hsTr : ∀ α, sg α ≤ 2 * (r + 1) * (sA α).card := fun α => by
    have he : bipEdgeCount (T.gadget α) (sA α) (b2 α) ≤ r * (b2 α).card := by
      unfold bipEdgeCount; rw [Finset.card_filter, Finset.sum_product_right]
      refine (Finset.sum_le_sum fun b _ => ?_).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
      rw [show (∑ a ∈ sA α, if (T.gadget α).Adj (.inl a) (.inr b) then 1 else 0) =
          ((sA α).filter fun a => (T.gadget α).Adj (.inl a) (.inr b)).card from
          (Finset.card_filter _ _).symm]
      exact (Finset.card_le_card_of_injOn Sum.inl
        (fun _ h => ((T.gadget α).mem_neighborFinset _ _).2 (twMF.1 h).2.symm)
        fun _ _ _ _ => Sum.inl.inj).trans_eq
        (((T.gadget α).card_neighborFinset_eq_degree _).trans (T.degB α b))
    have hc : c2 α ≤ (b2 α).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h1 : (bipEdgeCount (T.gadget α) (sA α) (b2 α) : ℚ) + c2 α ≤ (r + 1) * (b2 α).card := by
      exact_mod_cast (show _ + c2 α ≤ (r + 1) * (b2 α).card by linarith)
    have : ((b2 α).card : ℚ) ≤ 2 * (sA α).card := by
      exact_mod_cast (show (b2 α).card ≤ 2 * (sA α).card by
        have := (hpP α).1; have := (hpP α).2.1; omega)
    have : (0 : ℚ) ≤ (r : ℚ) + 1 := by positivity
    have : (0 : ℚ) ≤ (sA α).card := Nat.cast_nonneg _
    simp only [sg]; rw [hes]; nlinarith
  have hsPb : ∀ α, sg α ≤ capC r * p1 α + c2 α := fun α => by
    rcases Nat.eq_zero_or_pos (p1 α) with h | h
    · rw [hs0 α h, h, Nat.cast_zero, mul_zero, zero_add]; exact Nat.cast_nonneg _
    · have := T.pathBound α (p1 α) (sA α) (b2 α) ((hpP α).2.2.1 h)
      have : (0 : ℚ) ≤ (sA α).card := Nat.cast_nonneg _; simp only [sg]; rw [hes]; nlinarith
  have hmst : (bipEdgeCount T.rawGraph S Bp : ℚ) - (4 - etaR (r + 1)) * S.card ≤
      ∑ α, sg α + 2 * (r + 1) * pE - (4 - etaR (r + 1)) * SZ.card := by
    have hn : bipEdgeCount T.rawGraph S Bp ≤
        ∑ α, (bipEdgeCount (T.gadget α) (sA α) (b2 α) + c2 α + (r + 1) * p0 α) := by
      have hb : bipEdgeCount T.rawGraph S Bp =
          ∑ α, ∑ b ∈ bP α, (S.filter fun x => T.rawGraph.Adj (.inl x) (.inr ⟨α, b⟩)).card := by
        unfold bipEdgeCount; rw [Finset.card_filter, Finset.sum_product_right]
        exact (Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm).trans (twSumBp T Bp _)
      rw [hb]; refine Finset.sum_le_sum fun α _ => ?_
      rw [(hbU α).1, Finset.sum_union (hbU α).2]; refine Nat.add_le_add ?_ ?_
      · have hg : bipEdgeCount (T.gadget α) (sA α) (b2 α) =
            ∑ b ∈ b2 α, ((sA α).filter fun a => (T.gadget α).Adj (.inl a) (.inr b)).card := by
          unfold bipEdgeCount; rw [Finset.card_filter, Finset.sum_product_right]
          exact Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
        rw [hg, show c2 α = ∑ b ∈ b2 α, if T.attach α b ∈ SZ then 1 else 0 from
          Finset.card_filter _ _, ← Finset.sum_add_distrib]
        refine (Finset.sum_congr rfl fun b _ => ?_).le
        let gS : Finset (Z ⊕ Sigma T.A) :=
          ((sA α).filter fun a => (T.gadget α).Adj (.inl a) (.inr b)).map
            ⟨fun a => .inr ⟨α, a⟩, fun _ _ h => eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj h)).2⟩
        have hif : ∀ x, x ∈ S.filter (fun x => T.rawGraph.Adj (.inl x) (.inr ⟨α, b⟩)) ↔
            (T.attach α b ∈ SZ ∧ x = .inl (T.attach α b)) ∨ x ∈ gS := fun x => by
          simp only [Finset.mem_filter, gS, Finset.mem_map]
          rcases x with z | ⟨_, a⟩
          · refine ⟨fun ⟨hx, hr⟩ => ?_, fun h => ?_⟩
            · obtain rfl : T.attach α b = z := hr
              exact .inl ⟨twMF.2 ⟨by simp, hx⟩, rfl⟩
            · rcases h with ⟨hz, e⟩ | ⟨_, _, e⟩
              · cases Sum.inl.inj e; exact ⟨(twMF.1 hz).2, rfl⟩
              · cases e
          · refine ⟨fun ⟨hx, e, ha⟩ => ?_, fun h => ?_⟩
            · cases e; exact .inr ⟨a, ⟨twMF.2 ⟨by simp, hx⟩, ha⟩, rfl⟩
            · rcases h with ⟨_, e⟩ | ⟨_, ⟨ha', hj⟩, e⟩
              · cases e
              · obtain ⟨e1, e2⟩ := Sigma.ext_iff.1 (Sum.inr.inj e); cases e1; cases eq_of_heq e2
                exact ⟨(twMF.1 ha').2, rfl, hj⟩
        have hzn : Sum.inl (T.attach α b) ∉ gS := by simp [gS]
        by_cases hz : T.attach α b ∈ SZ
        · rw [show S.filter (fun x => T.rawGraph.Adj (.inl x) (.inr ⟨α, b⟩)) =
              insert (.inl (T.attach α b)) gS by
              ext x; simp [hif x, hz], Finset.card_insert_of_notMem hzn, if_pos hz,
            Finset.card_map, add_comm]
        · rw [show S.filter (fun x => T.rawGraph.Adj (.inl x) (.inr ⟨α, b⟩)) = gS by
              ext x; simp [hif x, hz], if_neg hz, add_zero, Finset.card_map]
      · refine (Finset.sum_le_sum fun b _ => ?_).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
        rw [← twRgDB T α b, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card_of_injOn Sum.inl
          (fun _ h => (T.rawGraph.mem_neighborFinset _ _).2 (twMF.1 h).2.symm)
          fun _ _ _ _ => Sum.inl.inj
    have hq : (bipEdgeCount T.rawGraph S Bp : ℚ) ≤
        ∑ α, ((bipEdgeCount (T.gadget α) (sA α) (b2 α) : ℚ) + c2 α) +
          (r + 1) * ∑ α, (p0 α : ℚ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left (show ∑ α, (p0 α : ℚ) ≤ 2 * pE by exact_mod_cast hp0l)
      (show (0 : ℚ) ≤ (r : ℚ) + 1 by positivity)
    have : ∑ α, sg α = ∑ α, ((bipEdgeCount (T.gadget α) (sA α) (b2 α) : ℚ) + c2 α) -
        (4 - etaR (r + 1)) * ∑ α, ((sA α).card : ℚ) := by
      simp only [sg, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show (S.card : ℚ) = SZ.card + ∑ α, ((sA α).card : ℚ) by exact_mod_cast hSS, mul_add]
    linarith
  let eA : Fin Q → ℕ := fun α =>
    ((b2 α).filter fun b => F.Adj (.inl (.inl (T.attach α b))) (.inr ⟨α, b⟩)).card
  have heB : ∀ α, 2 * p1 α ≤ eA α + 2 * pE ∧ eA α ≤ (SZ ∩ T.slice α).card := fun α =>
    twEAB T hFG hsp hdB hsB α (p1 α) (hpP α).1 (hFs α) (hFA α) (hF2 α)
  have hC9 : (9 : ℚ) ≤ capC r := by exact_mod_cast twC9 r
  have hsB' : ∀ m ≤ Q, 200 * capC r * twU T m < N →
      (∑ α ∈ Finset.univ.filter (fun α : Fin Q => α.1 < m), (p1 α : ℚ)) < N / (100 * capC r) ∧
      (∑ α ∈ Finset.univ.filter (fun α : Fin Q => α.1 < m), sg α) < N / 100 := fun m hm hlt => by
    let fM := Finset.univ.filter fun α : Fin Q => α.1 < m
    have hsl : ∑ α ∈ fM, (sA α).card ≤ 2 * twU T m :=
      (Finset.sum_le_sum fun α _ => Finset.card_le_univ (sA α)).trans (twSumA T m hm)
    have h1q : 100 * (capC r : ℚ) * ∑ α ∈ fM, ((sA α).card : ℚ) < N := by
      exact_mod_cast (show 100 * capC r * ∑ α ∈ fM, (sA α).card < N by
        have := Nat.mul_le_mul_left (100 * capC r) hsl; linarith)
    have hpl : ∑ α ∈ fM, (p1 α : ℚ) ≤ ∑ α ∈ fM, ((sA α).card : ℚ) :=
      Finset.sum_le_sum fun α _ => Nat.cast_le.2 (hpP α).2.1
    have hgl : ∑ α ∈ fM, sg α ≤ 2 * (r + 1) * ∑ α ∈ fM, ((sA α).card : ℚ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun α _ => hsTr α
    have hcl := mul_le_mul_of_nonneg_right
      (show 2 * ((r : ℚ) + 1) ≤ capC r by exact_mod_cast hl1.le)
      (Finset.sum_nonneg fun α (_ : α ∈ fM) => Nat.cast_nonneg (sA α).card)
    exact ⟨hpl.trans_lt ((lt_div_iff₀ (by linarith)).2 (by linarith)),
      (lt_div_iff₀ (by norm_num)).2 (by linarith)⟩
  suffices (bipEdgeCount T.rawGraph S Bp : ℚ) - (4 - etaR (r + 1)) * S.card ≤ 6 * capC r * pE by
    rw [show (capC (r + 1) : ℚ) = 6 * capC r by exact_mod_cast twCSuc hr]; linarith
  have : (31 / 8 : ℚ) * SZ.card ≤ (4 - etaR (r + 1)) * SZ.card :=
    mul_le_mul_of_nonneg_right (by rw [hes]; linarith) (Nat.cast_nonneg _)
  have : (2 * (r : ℚ) + 6) * pE ≤ 4 * capC r * pE :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hl2.le) (Nat.cast_nonneg _)
  have : (0 : ℚ) ≤ (capC r : ℚ) * pE := by positivity
  have : (1 : ℚ) ≤ SZ.card := by exact_mod_cast Nat.pos_of_ne_zero hSZ
  have : (0 : ℚ) ≤ pE := Nat.cast_nonneg _
  have hNq : (N : ℚ) = SZ.card + pE := by exact_mod_cast rfl
  by_cases hB1 : 200 * capC r * twU T Q < N
  · have h := (hsB' Q le_rfl hB1).2
    rw [show Finset.univ.filter (fun α : Fin Q => α.1 < Q) = Finset.univ by ext; simp] at h
    linarith
  by_cases hB2 : 200 * capC r * twU T (Q - 1) < N
  · let qT : Fin Q := ⟨Q - 1, by omega⟩
    obtain ⟨hps, hgs⟩ := hsB' (Q - 1) (by omega) hB2
    have htp : (Finset.univ : Finset (Fin Q)) =
        insert qT (Finset.univ.filter fun α : Fin Q => α.1 < Q - 1) := by
      ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, qT, true_iff]; omega
    have hnt : qT ∉ Finset.univ.filter (fun α : Fin Q => α.1 < Q - 1) := by simp [qT]
    have : (∑ α ∈ Finset.univ.filter (fun α : Fin Q => α.1 < Q - 1), (p1 α : ℚ)) < N / 900 :=
      hps.trans_le (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num) (by linarith))
    have : 2 * (p1 qT : ℚ) ≤ SZ.card + 2 * pE := by
      obtain ⟨a, b⟩ := heB qT; have := Finset.card_le_card (Finset.inter_subset_left (s₁ := SZ)
        (s₂ := T.slice qT)); exact_mod_cast (show 2 * p1 qT ≤ SZ.card + 2 * pE by omega)
    have hNd : (N : ℚ) = p1 qT +
        (∑ α ∈ Finset.univ.filter (fun α : Fin Q => α.1 < Q - 1), (p1 α : ℚ)) +
        ∑ α, (p0 α : ℚ) := by
      have h1 : (N : ℚ) = ∑ α, (p1 α : ℚ) + ∑ α, (p0 α : ℚ) := by
        exact_mod_cast (show N = ∑ α, p1 α + ∑ α, p0 α by
          rw [← hp01, Finset.sum_add_distrib, add_comm])
      rw [h1, show ∑ α, (p1 α : ℚ) = p1 qT + ∑ α ∈ _, (p1 α : ℚ) by
        conv_lhs => rw [htp]; exact Finset.sum_insert hnt]
    have : ∑ α, (p0 α : ℚ) ≤ 2 * pE := by exact_mod_cast hp0l
    have := mul_le_mul_of_nonneg_left (show (p1 qT : ℚ) ≤ 31 / 10 * pE by linarith)
      (show (0 : ℚ) ≤ capC r by linarith)
    have := hsPb qT; have : (c2 qT : ℚ) ≤ SZ.card := Nat.cast_le.2 (hcB qT).2.2
    have : ∑ α, sg α = sg qT + ∑ α ∈ Finset.univ.filter (fun α : Fin Q => α.1 < Q - 1), sg α := by
      conv_lhs => rw [htp]; rw [Finset.sum_insert hnt]
    have := mul_le_mul_of_nonneg_right (show 2 * ((r : ℚ) + 1) ≤ capC r by exact_mod_cast hl1.le)
      (Nat.cast_nonneg pE)
    linarith
  obtain ⟨k₀, hk₀, hgt, hle⟩ : ∃ k, k + 1 < Q ∧ 200 * capC r * twU T k < N ∧
      N ≤ 200 * capC r * twU T (k + 1) := by
    have fd : ∀ m < Q, N ≤ 200 * capC r * twU T m → ∃ k, k + 1 ≤ m ∧
        200 * capC r * twU T k < N ∧ N ≤ 200 * capC r * twU T (k + 1) := fun m => by
      induction m with
      | zero => intro _ h; simp [twU] at h; omega
      | succ k ih =>
        intro _ h; by_cases g : 200 * capC r * twU T k < N
        · exact ⟨k, le_rfl, g, h⟩
        · obtain ⟨j, a, b, c⟩ := ih (by omega) (le_of_not_gt g); exact ⟨j, by omega, b, c⟩
    obtain ⟨k, a, b, c⟩ := fd (Q - 1) (by omega) (le_of_not_gt hB2); exact ⟨k, by omega, b, c⟩
  let α₀ : Fin Q := ⟨k₀, by omega⟩
  have hNA : N ≤ 200 * capC r * Fintype.card (T.A α₀) := by
    rwa [show twU T (k₀ + 1) = Fintype.card (T.A α₀) from dif_pos α₀.2] at hle
  obtain ⟨hplt, hglt⟩ := hsB' k₀ (by omega) hgt
  let sbF := Finset.univ.filter fun α : Fin Q => α.1 < k₀
  let spF := Finset.univ.filter (α₀ < ·)
  have hp3 : ∑ α, sg α = ∑ α ∈ sbF, sg α + sg α₀ + ∑ β ∈ spF, sg β := by
    rw [show (Finset.univ : Finset (Fin Q)) = insert α₀ (sbF ∪ spF) by
        ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, sbF, spF,
          Finset.mem_filter, true_and, Fin.ext_iff, Fin.lt_def, α₀, true_iff]; omega,
      Finset.sum_insert (by simp [sbF, spF, α₀]),
      Finset.sum_union (Finset.disjoint_left.2 fun _ a b => by
        simp only [sbF, spF, Finset.mem_filter, Fin.lt_def, α₀] at a b; omega)]; ring
  have hsp1 : ∑ β ∈ spF, p1 β ≤ N := hp01 ▸ (Finset.sum_le_sum_of_subset
    (Finset.subset_univ _)).trans (Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _)
  have hspS : ∑ β ∈ spF, sg β ≤
      3 / 2 * N - etaR r / 4 * ∑ β ∈ spF, (((sA β).card - p1 β : ℕ) : ℚ) := by
    have he : ∀ β ∈ spF, sg β ≤ 3 / 2 * p1 β - etaR r / 4 * ((sA β).card - p1 β) := fun β hβ => by
      rcases Nat.eq_zero_or_pos (p1 β) with h | h
      · obtain ⟨se, -⟩ := (hpP β).2.2.2 h; simp [hs0 β h, h, se]
      · have hpN : p1 β ≤ N := (Nat.le_add_left _ _).trans
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β)).trans hp01.le)
        have hNL : (N : ℚ) ≤ etaR r * T.gamma β / (8 * capC r) * T.M_orig β := by
          have : (N : ℚ) ≤ 200 * capC r * Fintype.card (T.A α₀) := by exact_mod_cast hNA
          have : (0 : ℚ) ≤ (capC r : ℚ) * Fintype.card (T.A α₀) := by positivity
          exact (show (N : ℚ) ≤ 400 * capC r * Fintype.card (T.A α₀) by linarith).trans
            (T.sep_Lam α₀ β (twMF.1 hβ).2)
        exact twDamp hr (T.bip β) (T.pathBound β) (T.sparse β) (T.gamma_pos β) (T.eps_pos β)
          (T.eps_le β) hNL h hpN (hpP β).2.1 ((hpP β).2.2.1 h) (hcB β).1
          ((hcB β).2.2.trans (Nat.le_add_right _ _))
    have h1 : ∑ β ∈ spF, sg β ≤ 3 / 2 * (∑ β ∈ spF, (p1 β : ℚ)) -
        etaR r / 4 * ∑ β ∈ spF, (((sA β).card - p1 β : ℕ) : ℚ) :=
      (Finset.sum_le_sum he).trans_eq (by rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_congr rfl fun β _ => (Nat.cast_sub (hpP β).2.1).symm])
    have : (∑ β ∈ spF, (p1 β : ℚ)) ≤ N := by exact_mod_cast hsp1
    linarith
  rcases Nat.eq_zero_or_pos (p1 α₀) with h0 | hpos
  · have := hs0 α₀ h0
    have : (0 : ℚ) ≤ etaR r / 4 * ∑ β ∈ spF, (((sA β).card - p1 β : ℕ) : ℚ) :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    linarith
  have := (hsPb α₀).trans (add_le_add_right (Nat.cast_le.2 (hcB α₀).2.1) _)
  have := twCrit hdich ⟨pE, S, Bp, F, hFG, hsp, hdA, hdB, hsB, hp0, hp1, hFs, hFA, hF1, hF2, hFc,
    fun α => (hpP α).2.1⟩ eA (fun _ => rfl) α₀ hk₀ hpos (heB α₀).1 (heB α₀).2 N hplt hsp1
  linarith

private def stepAttachGraph {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (Z₀ : Finset V₁) (B₀ : Finset V₂) (π : Z₀ ≃ B₀) : SimpleGraph (V₁ ⊕ V₂) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | Sum.inl x, Sum.inl y => H₁.Adj x y
    | Sum.inr x, Sum.inr y => H₂.Adj x y
    | Sum.inl x, Sum.inr y => ∃ hx : x ∈ Z₀, (π ⟨x, hx⟩ : V₂) = y
    | Sum.inr _, Sum.inl _ => False

private def DistColoringProp : Prop :=
  open scoped Classical in
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (Δ g : ℕ),
    2 ≤ Δ → 1 ≤ g → (∀ v : V, F.degree v ≤ Δ) → ∀ S : Finset V,
      ∃ col : Fin (Δ ^ (g + 1)) → Finset V,
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (col c₁) (col c₂)) ∧
        Finset.univ.biUnion col = S ∧
        ∀ c, ∀ x ∈ col c, ∀ y ∈ col c, x ≠ y → ∀ w : F.Walk x y, g < w.length

private def parentLexLt {m L : ℕ} (hm : m < L) (a : Fin (m + 1) → ℕ) (β : Fin L → ℕ) : Prop :=
  ∃ j : Fin m,
    (∀ i : Fin m, i < j → a i.castSucc = β ⟨i.1, Nat.lt_trans i.2 hm⟩) ∧
    a j.castSucc < β ⟨j.1, Nat.lt_trans j.2 hm⟩

private def fullLexLt {L : ℕ} (α β : Fin L → ℕ) : Prop :=
  ∃ j : Fin L, (∀ k : Fin L, k < j → α k = β k) ∧ α j < β j

private def TowerDichotomyProp : Prop :=
  ∀ {V : Type} (L g : ℕ), 1 ≤ L → 1 ≤ g →
    ∀ (Z : Set V) (H₀ : SimpleGraph V) (leaves : Finset (Fin L → ℕ))
      (nodeSet : (m : ℕ) → (Fin m → ℕ) → Set V),
      (∀ p : Fin 0 → ℕ, nodeSet 0 p = Z) →
      (∀ (m : ℕ), m < L → ∀ a : Fin (m + 1) → ℕ,
        nodeSet (m + 1) a ⊆ nodeSet m (fun i => a i.castSucc)) →
      (∀ (m : ℕ), m < L → ∀ (p : Fin m → ℕ) (c₁ c₂ : ℕ), c₁ ≠ c₂ →
        Disjoint (nodeSet (m + 1) (Fin.snoc p c₁)) (nodeSet (m + 1) (Fin.snoc p c₂))) →
      ∀ (Ghat : (Fin L → ℕ) → SimpleGraph V),
        (∀ α ∈ leaves, ∀ u v : V, (Ghat α).Adj u v →
          (u ∈ Z → u ∈ nodeSet L α) ∧ (v ∈ Z → v ∈ nodeSet L α)) →
        (∀ (m : ℕ) (hm : m < L) (a : Fin (m + 1) → ℕ),
          ∀ x ∈ nodeSet (m + 1) a, ∀ y ∈ nodeSet (m + 1) a, x ≠ y →
            ∀ (H : SimpleGraph V),
              (∀ u v : V, H.Adj u v →
                H₀.Adj u v ∨ ∃ β ∈ leaves, parentLexLt hm a β ∧ (Ghat β).Adj u v) →
              ∀ w : H.Walk x y, g < w.length) →
        ∀ α₀ ∈ leaves, ∀ (q : ℕ), 1 ≤ q →
          ∀ (z : Fin (q + 1) → V),
            (∀ i, z i ∈ Z) →
            z 0 ∈ nodeSet L α₀ → z (Fin.last q) ∈ nodeSet L α₀ → z 0 ≠ z (Fin.last q) →
            ∀ (len : Fin q → ℕ),
              (∀ i : Fin q,
                (∃ w : H₀.Walk (z i.castSucc) (z i.succ), w.length = len i) ∨
                (∃ β ∈ leaves, fullLexLt α₀ β ∧
                  ∃ w : (Ghat β).Walk (z i.castSucc) (z i.succ),
                    1 ≤ w.length ∧ w.length = len i)) →
              g < ∑ i : Fin q, len i ∨ 2 ^ (L + 1) - 1 ≤ q

private def RandomMatchingProp : Prop :=
  open scoped Classical in
  ∀ (Δ₁ Δ₂ A₁ A₂ : ℕ) (γ₁ γ₂ ε₁ ε₂ ε : ℚ),
    2 ≤ Δ₁ → 2 ≤ Δ₂ → 1 ≤ A₁ → 1 ≤ A₂ →
    0 < γ₁ → γ₁ ≤ 1 / 2 → 0 < γ₂ → γ₂ ≤ 1 / 2 →
    0 ≤ ε₁ → ε₁ < ε → 0 ≤ ε₂ → ε₂ < ε → ε ≤ 1 / 32 →
    ∃ (D_cap M_star : ℕ) (γ_out : ℚ),
      1 ≤ M_star ∧ 0 < γ_out ∧ γ_out ≤ 1 / 2 ∧ γ_out ≤ γ₁ ∧ γ_out ≤ γ₂ ∧
      ∀ M₀ : ℕ, M_star ≤ M₀ →
        ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
          (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
          (Z₀ : Finset V₁) (B₀ : Finset V₂),
          Z₀.card = M₀ → B₀.card = M₀ →
          Fintype.card V₁ ≤ A₁ * M₀ → Fintype.card V₂ ≤ A₂ * M₀ →
          (∀ v : V₁, H₁.degree v ≤ Δ₁) → (∀ v : V₂, H₂.degree v ≤ Δ₂) →
          IsTreeSparse H₁ (γ₁ * (M₀ : ℚ)) ε₁ →
          IsTreeSparse H₂ (γ₂ * (M₀ : ℚ)) ε₂ →
          ∃ (π : Z₀ ≃ B₀) (D₀ : Finset V₂),
            D₀ ⊆ B₀ ∧ D₀.card ≤ D_cap ∧
            IsTreeSparse
              ((stepAttachGraph H₁ H₂ Z₀ B₀ π).induce
                {u : V₁ ⊕ V₂ | ∀ y : V₂, u = Sum.inr y → y ∉ D₀})
              (γ_out * (M₀ : ℚ)) ε

private def RawPathBoundProp : Prop :=
  ∀ {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z],
    3 ≤ r → 1 ≤ Q → ∀ T : RawTowerData r Q Z,
      T.HasExcursionDichotomy → HasPathBound T.rawGraph (r + 1)

private theorem etaR_pos (r : ℕ) : 0 < etaR r := by
  unfold etaR; positivity

private theorem etaR_le_half (r : ℕ) : etaR r ≤ 1 / 2 := by
  unfold etaR
  have h1 : (1 : ℚ) ≤ (4 : ℚ) ^ (r - 3) := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℚ) ≤ 2 * (4 : ℚ) ^ (r - 3) := by linarith
  exact one_div_le_one_div_of_le (by norm_num) h2

private theorem capC_ge_nine (r : ℕ) : 9 ≤ capC r := by
  unfold capC
  have h1 : 1 ≤ 6 ^ (r - 3) := Nat.one_le_pow _ _ (by omega)
  omega

private theorem capC_pos (r : ℕ) : 0 < capC r := by
  have := capC_ge_nine r; omega

private theorem inducedEdgeCount_iso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G ≃g H) (S : Finset V) :
    open scoped Classical in
    inducedEdgeCount G S = inducedEdgeCount H (S.map e.toEquiv.toEmbedding) := by
  classical
  unfold inducedEdgeCount
  let eSub : G.induce (S : Set V) ≃g H.induce ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) :=
    { toEquiv :=
        { toFun := fun x => ⟨e x.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ x.2)⟩
          invFun := fun y =>
            ⟨e.symm y.1, by
              rcases Finset.mem_map.1 y.2 with ⟨x, hx, hxe⟩
              have : e.symm y.1 = x := by
                rw [← hxe]; exact e.symm_apply_apply x
              simpa [this] using hx⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      map_rel_iff' := e.map_rel_iff }
  rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
  exact Fintype.card_congr eSub.mapEdgeSet

private theorem isTreeSparse_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {τ ε : ℚ} (hG : IsTreeSparse G τ ε) : IsTreeSparse H τ ε := by
  classical
  intro S hSne hScard hSconn
  let T : Finset V := S.map e.symm.toEquiv.toEmbedding
  have hmap : T.map e.toEquiv.toEmbedding = S := by
    ext y; simp only [T, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨by rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩; simpa using hy',
      fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  have hcard : T.card = S.card := by simp [T]
  have hTne : T.Nonempty := by rwa [← Finset.card_pos, hcard, Finset.card_pos]
  let eSub : H.induce (S : Set W) ≃g G.induce (T : Set V) :=
    { toEquiv :=
        { toFun := fun y => ⟨e.symm y.1, Finset.mem_coe.2 (Finset.mem_map_of_mem _ y.2)⟩
          invFun := fun x =>
            ⟨e x.1, by
              rw [← hmap]; exact Finset.mem_coe.2 (Finset.mem_map_of_mem _ x.2)⟩
          left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
          right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1) }
      map_rel_iff' := e.symm.map_rel_iff }
  have hTconn : (G.induce (T : Set V)).Connected := eSub.connected_iff.1 hSconn
  have hres := hG T hTne (by simpa [hcard] using hScard) hTconn
  have hedge : inducedEdgeCount G T = inducedEdgeCount H S := by
    rw [inducedEdgeCount_iso G H e T, hmap]
  simpa only [hedge, hcard] using hres

private theorem isTreeSparse_mono {V : Type*} {G : SimpleGraph V} {τ₁ τ₂ ε₁ ε₂ : ℚ}
    (hG : IsTreeSparse G τ₁ ε₁) (hτ : τ₂ ≤ τ₁) (hε : ε₁ ≤ ε₂) : IsTreeSparse G τ₂ ε₂ := by
  intro W hWne hWcard hWconn
  refine (hG W hWne (hWcard.trans hτ) hWconn).trans ?_
  exact Nat.add_le_add_left (Nat.floor_mono (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))) _

private theorem isTreeSparse_induce {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {τ ε : ℚ} (hG : IsTreeSparse G τ ε) : IsTreeSparse (G.induce {v | P v}) τ ε := by
  classical
  intro W hWne hWcard hWconn
  let S : Set V := {v | P v}
  let emb : S ↪ V := Function.Embedding.subtype _
  let W' : Finset V := W.map emb
  have hcard : W'.card = W.card := Finset.card_map emb
  have hW'ne : W'.Nonempty := by rwa [← Finset.card_pos, hcard, Finset.card_pos]
  let iso : (G.induce S).induce (W : Set S) ≃g G.induce (W' : Set V) :=
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_coe.2 (Finset.mem_map_of_mem emb x.2)⟩
          invFun := fun y =>
            ⟨⟨y.1, by
                rcases Finset.mem_map.1 y.2 with ⟨z, _, hzy⟩
                change z.1 = y.1 at hzy; rw [← hzy]; exact z.2⟩,
             by
              rcases Finset.mem_map.1 y.2 with ⟨z, hz, hzy⟩
              have hzeq : (⟨y.1, by
                  rcases Finset.mem_map.1 y.2 with ⟨z', _, hz'⟩
                  change z'.1 = y.1 at hz'; rw [← hz']; exact z'.2⟩ : S) = z :=
                Subtype.ext hzy.symm
              exact Finset.mem_coe.2 (hzeq.symm ▸ hz)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  have hconn' : (G.induce (W' : Set V)).Connected := iso.connected_iff.1 hWconn
  have hedge : inducedEdgeCount (G.induce {v | P v}) W = inducedEdgeCount G W' := by
    unfold inducedEdgeCount
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    exact Fintype.card_congr iso.mapEdgeSet
  rw [hedge, ← hcard]
  exact hG W' hW'ne (by simpa only [hcard] using hWcard) hconn'

private theorem hasPathBound_induce_B {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {G : SimpleGraph (A ⊕ B)} {r : ℕ}
    (hG : HasPathBound G r) (P : B → Prop) [DecidablePred P] :
    HasPathBound (G.comap (Function.Embedding.sumMap (Function.Embedding.refl A)
      (Function.Embedding.subtype P))) r := by
  classical
  let embB : {b // P b} ↪ B := Function.Embedding.subtype P
  let emb : A ⊕ {b // P b} ↪ A ⊕ B := Function.Embedding.sumMap (Function.Embedding.refl A) embB
  intro p S₀ B₀ ⟨F, hFG, hsupp, hdegA, hdegB, hsum, hp0, hp1⟩
  let F' : SimpleGraph (A ⊕ B) := SimpleGraph.fromRel fun u v =>
    ∃ x y : A ⊕ {b // P b}, emb x = u ∧ emb y = v ∧ F.Adj x y
  have hF'adj : ∀ u v, F'.Adj u v ↔ ∃ x y, emb x = u ∧ emb y = v ∧ F.Adj x y := by
    intro u v
    simp only [F', SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rcases h with ⟨x, y, rfl, rfl, hxy⟩; exact ⟨y, x, rfl, rfl, F.adj_symm hxy⟩
    · rintro ⟨x, y, rfl, rfl, hxy⟩
      exact ⟨fun h => F.ne_of_adj hxy (emb.injective h), Or.inl ⟨x, y, rfl, rfl, hxy⟩⟩
  have hF'emb : ∀ x y, F'.Adj (emb x) (emb y) ↔ F.Adj x y := by
    intro x y; rw [hF'adj]
    constructor
    · rintro ⟨x', y', hx, hy, h⟩
      rcases emb.injective hx; rcases emb.injective hy; exact h
    · intro h; exact ⟨x, y, rfl, rfl, h⟩
  have hdeg_eq : ∀ x : A ⊕ {b // P b}, F'.degree (emb x) = F.degree x := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : F'.neighborFinset (emb x) = (F.neighborFinset x).map emb := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map]
      constructor
      · intro hv; rw [hF'adj] at hv
        rcases hv with ⟨x', y', hx, rfl, h⟩
        rcases emb.injective hx; exact ⟨y', h, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact (hF'emb x y).2 hy
    rw [hset, Finset.card_map]
  have hmem_map : ∀ x, emb x ∈ sumFinset S₀ (B₀.map embB) ↔ x ∈ sumFinset S₀ B₀ := by
    intro x
    cases x with
    | inl a => simp [sumFinset, emb]
    | inr b =>
      constructor
      · intro h
        have he : emb (Sum.inr b) = Sum.inr b.1 := rfl
        rw [he] at h
        rcases Finset.mem_union.1 h with h1 | h2
        · rcases Finset.mem_map.1 h1 with ⟨_, _, hf⟩; cases hf
        · rcases Finset.mem_map.1 h2 with ⟨_, hmb, hbb⟩
          cases Sum.inr.inj hbb
          rcases Finset.mem_map.1 hmb with ⟨b', hb', hbb'⟩
          have : b' = b := Subtype.ext hbb'
          subst this
          exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hb')
      · intro h
        rcases Finset.mem_union.1 h with h1 | h2
        · rcases Finset.mem_map.1 h1 with ⟨_, _, hf⟩; cases hf
        · rcases Finset.mem_map.1 h2 with ⟨b', hb', hbb⟩
          cases Sum.inr.inj hbb
          exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_map_of_mem embB hb'))
  have hsys : HasSpanningSystem G p S₀ (B₀.map embB) := by
    refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v huv; rw [hF'adj] at huv
      rcases huv with ⟨x, y, rfl, rfl, hxy⟩; exact hFG hxy
    · intro u v huv; rw [hF'adj] at huv
      rcases huv with ⟨x, y, rfl, rfl, hxy⟩
      exact ⟨(hmem_map x).2 (hsupp x y hxy).1, (hmem_map y).2 (hsupp x y hxy).2⟩
    · intro a ha
      have he : emb (Sum.inl a) = Sum.inl a := rfl
      rw [← he]; exact (hdeg_eq (Sum.inl a)).trans (hdegA a ha)
    · intro b hb
      rcases Finset.mem_map.1 hb with ⟨b', hb', rfl⟩
      exact (hdeg_eq (Sum.inr b')).le.trans (hdegB b' hb')
    · rw [Finset.sum_map]
      refine (Finset.sum_congr rfl fun b' _ => ?_).trans hsum
      exact congrArg (2 - ·) (hdeg_eq (Sum.inr b'))
    · intro hp
      rcases hp0 hp with ⟨hne, hconn⟩
      refine ⟨hne, ?_⟩
      let iso : F.induce (sumFinset S₀ B₀ : Set (A ⊕ {b // P b})) ≃g
          F'.induce (sumFinset S₀ (B₀.map embB) : Set (A ⊕ B)) :=
        { toEquiv :=
            { toFun := fun x => ⟨emb x.1, Finset.mem_coe.2 ((hmem_map x.1).2 x.2)⟩
              invFun := fun y =>
                match y with
                | ⟨Sum.inl a, hy⟩ =>
                    ⟨Sum.inl a, by
                      have ha : a ∈ S₀ := by simpa [sumFinset] using hy
                      simp [sumFinset, ha]⟩
                | ⟨Sum.inr b, hy⟩ =>
                    have hP : P b := by
                      have hb : b ∈ B₀.map embB := by simpa [sumFinset] using hy
                      rcases Finset.mem_map.1 hb with ⟨b', _, hbb⟩
                      change b'.1 = b at hbb; rw [← hbb]; exact b'.2
                    ⟨Sum.inr ⟨b, hP⟩, by
                      have hb : b ∈ B₀.map embB := by simpa [sumFinset] using hy
                      rcases Finset.mem_map.1 hb with ⟨b', hb', hbb⟩
                      have : (⟨b, hP⟩ : {b // P b}) = b' := Subtype.ext hbb.symm
                      simp [sumFinset, this, hb']⟩
              left_inv := fun x => by rcases x with ⟨a | b, _⟩ <;> rfl
              right_inv := fun y => by rcases y with ⟨a | b, _⟩ <;> rfl }
          map_rel_iff' := fun {x y} => hF'emb x.1 y.1 }
      exact iso.connected_iff.1 hconn
    · intro hp u c hc
      have hfirst : ∀ {w₁ w₂ : A ⊕ B} (p : F'.Walk w₁ w₂), ¬ p.Nil → ∃ x, emb x = w₁ := by
        intro w₁ w₂ p hnn
        cases p with
        | nil => exact absurd SimpleGraph.Walk.Nil.nil hnn
        | cons hadj _ => rcases (hF'adj _ _).1 hadj with ⟨x, _, rfl, _, _⟩; exact ⟨x, rfl⟩
      have hpull : ∀ {w₁ w₂ : A ⊕ B} (p : F'.Walk w₁ w₂) (x₁ x₂ : A ⊕ {b // P b}),
          emb x₁ = w₁ → emb x₂ = w₂ →
          ∃ q : F.Walk x₁ x₂, p.support = q.support.map emb := by
        intro w₁ w₂ p
        induction p with
        | nil =>
          intro x₁ x₂ h1 h2
          cases emb.injective (h1.trans h2.symm)
          exact ⟨SimpleGraph.Walk.nil, by simp [h1]⟩
        | cons hadj rest ih =>
          intro x₁ x₂ h1 h2
          rcases (hF'adj _ _).1 hadj with ⟨x₁', xmid, hx1, hxmid, hfx⟩
          cases emb.injective (h1.trans hx1.symm)
          rcases ih xmid x₂ hxmid h2 with ⟨q', hq'⟩
          exact ⟨SimpleGraph.Walk.cons hfx q', by simp [h1, hq']⟩
      rcases hfirst c hc.not_nil with ⟨x₀, hx₀⟩
      rcases hpull c x₀ x₀ hx₀ hx₀ with ⟨q, hq⟩
      let fhom : F →g F' := ⟨emb, fun h => (hF'emb _ _).2 h⟩
      have hmap_eq : ∀ {y₁ y₂} (r₁ : F.Walk y₁ y₂) {w₁ w₂} (r₂ : F'.Walk w₁ w₂)
          (h1 : w₁ = emb y₁) (h2 : w₂ = emb y₂),
          r₂.support = r₁.support.map emb → r₂ = (r₁.map fhom).copy h1.symm h2.symm := by
        intro y₁ y₂ r₁
        induction r₁ with
        | nil =>
          intro w₁ w₂ r₂ h1 h2 hr
          cases r₂ with
          | nil => subst h1; rfl
          | cons _ _ => simp at hr
        | @cons y₁ ym y₂ hxy r₁' ih =>
          intro w₁ w₂ r₂ h1 h2 hr
          cases r₂ with
          | nil => simp at hr
          | @cons _ wm _ hxy' r₂' =>
            subst h1; subst h2
            simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.cons.injEq] at hr
            have hmid : r₂'.support = r₁'.support.map emb := hr.2
            have hwm : wm = emb ym := by
              rw [← SimpleGraph.Walk.cons_tail_support r₂',
                ← SimpleGraph.Walk.cons_tail_support r₁', List.map_cons] at hmid
              exact (List.cons.inj hmid).1
            subst hwm
            simp only [SimpleGraph.Walk.copy_rfl_rfl, SimpleGraph.Walk.map_cons]
            exact congrArg (SimpleGraph.Walk.cons hxy') (by simpa using ih r₂' rfl rfl hmid)
      subst hx₀
      have hceq : c = q.map fhom := by simpa using hmap_eq q c rfl rfl hq
      rw [hceq] at hc
      have hqcyc : q.IsCycle :=
        (SimpleGraph.Walk.isCycle_map_iff_of_injective emb.injective).1 hc
      exact hp1 hp q hqcyc
  have hres := hG p S₀ (B₀.map embB) hsys
  have hbe : bipEdgeCount (G.comap emb) S₀ B₀ = bipEdgeCount G S₀ (B₀.map embB) := by
    unfold bipEdgeCount
    refine Finset.card_bij (fun ab _ => (ab.1, ab.2.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, SimpleGraph.comap_adj] at h ⊢
      exact ⟨⟨h.1.1, Finset.mem_map_of_mem embB h.1.2⟩, h.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2)
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at h
      rcases h with ⟨⟨ha, ⟨b', hb', rfl⟩⟩, hadj⟩
      exact ⟨(a, b'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb'⟩, hadj⟩, rfl⟩
  rwa [hbe]

private def epsSched (ε_new : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => (3 / 4 - 1 / (2 : ℚ) ^ (k + 2)) * ε_new

private def epsGadget (ε_new : ℚ) : ℕ → ℚ
  | 0 => (1 / 4) * ε_new
  | k + 1 => epsSched ε_new (k + 1)

private theorem epsSched_nonneg {ε_new : ℚ} (hε : 0 < ε_new) : ∀ k, 0 ≤ epsSched ε_new k
  | 0 => le_rfl
  | k + 1 => by
    unfold epsSched
    have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ (k + 2) := by
      calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hle : 1 / (2 : ℚ) ^ (k + 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow
    exact mul_nonneg (by linarith) hε.le

private theorem epsSched_lt_succ {ε_new : ℚ} (hε : 0 < ε_new) :
    ∀ k, epsSched ε_new k < epsSched ε_new (k + 1)
  | 0 => by unfold epsSched; norm_num; exact hε
  | k + 1 => by
    unfold epsSched
    refine mul_lt_mul_of_pos_right ?_ hε
    have hlt : 1 / (2 : ℚ) ^ (k + 3) < 1 / (2 : ℚ) ^ (k + 2) :=
      one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_right₀ (by norm_num) (by omega))
    linarith

private theorem epsSched_lt_new {ε_new : ℚ} (hε : 0 < ε_new) : ∀ k, epsSched ε_new k < ε_new
  | 0 => hε
  | k + 1 => by
    unfold epsSched
    have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (k + 2) := by positivity
    nlinarith

private theorem epsGadget_pos {ε_new : ℚ} (hε : 0 < ε_new) : ∀ k, 0 < epsGadget ε_new k
  | 0 => by unfold epsGadget; linarith
  | k + 1 => lt_of_le_of_lt (epsSched_nonneg hε k) (epsSched_lt_succ hε k)

private theorem epsGadget_lt_succ {ε_new : ℚ} (hε : 0 < ε_new) :
    ∀ k, epsGadget ε_new k < epsSched ε_new (k + 1)
  | 0 => by unfold epsGadget epsSched; norm_num; linarith
  | k + 1 => epsSched_lt_succ hε (k + 1)

private structure SchedState where
  Δ : ℕ
  ρ : ℚ
  γH : ℚ
  k : ℕ
  μSum : ℕ
  Msharp : ℕ
  hΔ : 2 ≤ Δ
  hρ0 : 0 < ρ
  hρ1 : ρ ≤ 1
  hγ0 : 0 < γH
  hγ1 : γH ≤ 1 / 2
  hM : 1 ≤ Msharp

private def initState : SchedState where
  Δ := 2
  ρ := 1
  γH := 1 / 2
  k := 0
  μSum := 0
  Msharp := 1
  hΔ := le_rfl
  hρ0 := by norm_num
  hρ1 := le_rfl
  hγ0 := by norm_num
  hγ1 := le_rfl
  hM := le_rfl

private structure GadgetItem (r D L M : ℕ) where
  layer : ℕ
  addr : Fin L → ℕ
  nA : ℕ
  Mα : ℕ
  G0 : SimpleGraph (Fin nA ⊕ Fin Mα)
  D0 : Finset (Fin Mα)
  slice : Finset (Fin M)
  π : {z : Fin M // z ∈ slice} ≃ Fin Mα
  γα : ℚ
  εα : ℚ
  hnA : 1 ≤ nA
  hMα : 1 ≤ Mα
  hcard : slice.card = Mα
  hnA_le : (nA : ℚ) ≤ (Mα : ℚ) / (2 * (D : ℚ) ^ 2)
  hbip : IsSumBipartite G0
  hdegB : open scoped Classical in ∀ b : Fin Mα, G0.degree (Sum.inr b) = r
  hpb : HasPathBound G0 r
  hγ0 : 0 < γα
  hγ1 : γα ≤ 1 / 2
  hε0 : 0 < εα
  hε1 : εα ≤ 1 / 32
  hsp : IsTreeSparse G0 (γα * (Mα : ℚ)) εα

private abbrev GadgetItem.Bsurv {r D L M : ℕ} (it : GadgetItem r D L M) : Type :=
  {b : Fin it.Mα // b ∉ it.D0}

private instance {r D L M : ℕ} (it : GadgetItem r D L M) : Fintype it.Bsurv :=
  Subtype.fintype _

private instance {r D L M : ℕ} (it : GadgetItem r D L M) : DecidableEq it.Bsurv :=
  inferInstanceAs (DecidableEq {b : Fin it.Mα // b ∉ it.D0})

private def GadgetItem.attachZ {r D L M : ℕ} (it : GadgetItem r D L M) (b : it.Bsurv) : Fin M :=
  (it.π.symm b.1).1

private def GadgetItem.lam {r D L M : ℕ} (it : GadgetItem r D L M) : ℚ :=
  etaR r * it.γα / (8 * (capC r : ℚ)) * (it.Mα : ℚ)

private abbrev PartialVert {r D L M : ℕ} (items : List (GadgetItem r D L M)) : Type :=
  (Fin M ⊕ Sigma (fun i : Fin items.length => Fin (items.get i).nA)) ⊕
    Sigma (fun i : Fin items.length => (items.get i).Bsurv)

private def partialGraph {r D L M : ℕ} (items : List (GadgetItem r D L M)) :
    SimpleGraph (PartialVert items) where
  Adj u v :=
    match u, v with
    | Sum.inl (Sum.inl z), Sum.inr ⟨i, b⟩ => (items.get i).attachZ b = z
    | Sum.inr ⟨i, b⟩, Sum.inl (Sum.inl z) => (items.get i).attachZ b = z
    | Sum.inl (Sum.inr ⟨i₁, a⟩), Sum.inr ⟨i₂, b⟩ =>
        ∃ h : i₁ = i₂, (items.get i₂).G0.Adj (Sum.inl (h ▸ a)) (Sum.inr b.1)
    | Sum.inr ⟨i₂, b⟩, Sum.inl (Sum.inr ⟨i₁, a⟩) =>
        ∃ h : i₁ = i₂, (items.get i₂).G0.Adj (Sum.inl (h ▸ a)) (Sum.inr b.1)
    | _, _ => False
  symm := ⟨fun u v h => by
    cases u with
    | inl x => cases x <;> cases v <;> simp_all
    | inr y => cases v with
      | inl x => cases x <;> simp_all
      | inr _ => simp_all⟩
  loopless := ⟨fun u h => by cases u <;> simp_all⟩

private def mUsed {r D L M : ℕ} (items : List (GadgetItem r D L M)) : ℕ :=
  (items.map GadgetItem.Mα).sum

private def dUsed {r D L M : ℕ} (items : List (GadgetItem r D L M)) : ℕ :=
  (items.map fun it => it.D0.card).sum

private def Realizes (r D L M : ℕ) (ε_new : ℚ) (items : List (GadgetItem r D L M))
    (σ : SchedState) : Prop :=
  open scoped Classical in
  mUsed items ≤ D * M ∧
  (∀ v : PartialVert items, (partialGraph items).degree v ≤ σ.Δ) ∧
  IsTreeSparse (partialGraph items) (σ.γH * (M : ℚ)) (epsSched ε_new σ.k) ∧
  (∀ i : Fin items.length,
    σ.ρ * (M : ℚ) ≤ ((items.get i).nA : ℚ) ∧ σ.ρ * (M : ℚ) ≤ (items.get i).lam) ∧
  (∀ i j : Fin items.length, i < j →
    (400 * capC r * (items.get j).nA : ℚ) ≤ ((items.get i).nA : ℚ) ∧
    (400 * capC r * (items.get j).nA : ℚ) ≤ (items.get i).lam) ∧
  dUsed items ≤ σ.μSum

private theorem partialVert_card_le {r D L M : ℕ} (hD : 1 ≤ D)
    (items : List (GadgetItem r D L M)) :
    Fintype.card (PartialVert items) ≤ M + 2 * mUsed items := by
  have hsumA : ∀ l : List (GadgetItem r D L M),
      ∑ i : Fin l.length, (l.get i).nA ≤ mUsed l := by
    intro l; unfold mUsed
    induction l with
    | nil => simp
    | cons it rest ih =>
      rw [List.map_cons, List.sum_cons]
      change ∑ i : Fin (rest.length + 1), ((it :: rest).get i).nA ≤ _
      rw [Fin.sum_univ_succ]
      have h1 : it.nA ≤ it.Mα := by
        have hden : (1 : ℚ) ≤ 2 * (D : ℚ) ^ 2 := by
          have : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
          nlinarith
        exact_mod_cast it.hnA_le.trans (div_le_self (Nat.cast_nonneg _) hden)
      exact Nat.add_le_add h1 ih
  have hsumB : ∀ l : List (GadgetItem r D L M),
      ∑ i : Fin l.length, Fintype.card (l.get i).Bsurv ≤ mUsed l := by
    intro l; unfold mUsed
    induction l with
    | nil => simp
    | cons it rest ih =>
      rw [List.map_cons, List.sum_cons]
      change ∑ i : Fin (rest.length + 1), Fintype.card ((it :: rest).get i).Bsurv ≤ _
      rw [Fin.sum_univ_succ]
      have h1 : Fintype.card it.Bsurv ≤ it.Mα :=
        (Fintype.card_subtype_le _).trans (by simp)
      exact Nat.add_le_add h1 ih
  have hA := hsumA items
  have hB := hsumB items
  simp only [PartialVert, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  omega

private theorem realizes_init (r D L M : ℕ) (ε_new : ℚ) :
    Realizes r D L M ε_new [] initState := by
  classical
  have hno_adj : ∀ u v : PartialVert ([] : List (GadgetItem r D L M)),
      ¬ (partialGraph ([] : List (GadgetItem r D L M))).Adj u v := by
    intro u v h
    rcases u with (_ | ⟨i, _⟩) | ⟨i, _⟩
    · rcases v with (_ | ⟨j, _⟩) | ⟨j, _⟩
      · exact h
      · exact Fin.elim0 j
      · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  refine ⟨by simp [mUsed], ?_, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [dUsed]⟩
  · intro v
    have h0 : (partialGraph ([] : List (GadgetItem r D L M))).neighborFinset v = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun w hw =>
        hno_adj v w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h0]; simp [initState]
  · intro W hWne _ hWconn
    have hcard1 : W.card = 1 := by
      rcases hWne with ⟨u, hu⟩
      refine Finset.card_eq_one.2 ⟨u, Finset.eq_singleton_iff_unique_mem.2 ⟨hu, fun v hv => ?_⟩⟩
      rcases hWconn ⟨v, hv⟩ ⟨u, hu⟩ with ⟨w⟩
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim (hno_adj _ _ hadj)
    have he0 : inducedEdgeCount (partialGraph ([] : List (GadgetItem r D L M))) W = 0 := by
      unfold inducedEdgeCount
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        exact hno_adj a.1 b.1 he
    simp [he0, hcard1]

private def partialGraphSnocIso {r D L M : ℕ}
    (items : List (GadgetItem r D L M)) (it : GadgetItem r D L M)
    (Z0 : Finset (PartialVert items)) (B0 : Finset (Fin it.nA ⊕ Fin it.Mα))
    (πraw : {x // x ∈ Z0} ≃ {y // y ∈ B0})
    (D0raw : Finset (Fin it.nA ⊕ Fin it.Mα))
    (hZ0 : ∀ x : PartialVert items, x ∈ Z0 ↔ ∃ z ∈ it.slice, Sum.inl (Sum.inl z) = x)
    (hB0 : ∀ y : Fin it.nA ⊕ Fin it.Mα, y ∈ B0 ↔ ∃ b : Fin it.Mα, Sum.inr b = y)
    (hinl_not : ∀ a : Fin it.nA, Sum.inl a ∉ D0raw)
    (hinr_iff : ∀ b : Fin it.Mα, Sum.inr b ∈ D0raw ↔ b ∈ it.D0)
    (hπ_iff : ∀ (z : Fin M) (b : it.Bsurv),
      (∃ hz : (Sum.inl (Sum.inl z) : PartialVert items) ∈ Z0,
        (πraw ⟨Sum.inl (Sum.inl z), hz⟩).1 = Sum.inr b.1) ↔ it.attachZ b = z) :
    ((stepAttachGraph (partialGraph items) it.G0 Z0 B0 πraw).induce
      {u : PartialVert items ⊕ (Fin it.nA ⊕ Fin it.Mα) |
        ∀ y, u = Sum.inr y → y ∉ D0raw}) ≃g
    partialGraph (items ++ [it]) := by
  let items' := items ++ [it]
  let Surv : Set (PartialVert items ⊕ (Fin it.nA ⊕ Fin it.Mα)) :=
    {u | ∀ y, u = Sum.inr y → y ∉ D0raw}
  let k0 := items.length
  have hlen' : items'.length = k0 + 1 := by simp [items', k0]
  let castOld : Fin k0 → Fin items'.length := fun i => ⟨i.1, by omega⟩
  let lastIdx : Fin items'.length := ⟨k0, by omega⟩
  have hget_old : ∀ i : Fin k0, items'.get (castOld i) = items.get i := fun i =>
    List.getElem_append_left i.2
  have hget_last : items'.get lastIdx = it := by
    simp [items', lastIdx, k0, List.get_eq_getElem]
  have hcv : ∀ {t₁ t₂ : GadgetItem r D L M} (h : t₁ = t₂) (b : t₁.Bsurv),
      (cast (congrArg GadgetItem.Bsurv h) b).1 =
        cast (congrArg (fun x => Fin x.Mα) h) b.1 := by intro _ _ h _; subst h; rfl
  have hcatt : ∀ {t₁ t₂ : GadgetItem r D L M} (h : t₁ = t₂) (b : t₂.Bsurv),
      t₁.attachZ (cast (congrArg GadgetItem.Bsurv h.symm) b) = t₂.attachZ b := by
    intro _ _ h _; subst h; rfl
  have hcadj : ∀ {t₁ t₂ : GadgetItem r D L M} (h : t₁ = t₂) (a : Fin t₂.nA) (b : t₂.Bsurv),
      t₁.G0.Adj (Sum.inl (cast (congrArg (fun x => Fin x.nA) h.symm) a))
        (Sum.inr (cast (congrArg GadgetItem.Bsurv h.symm) b).1) ↔
      t₂.G0.Adj (Sum.inl a) (Sum.inr b.1) := by intro _ _ h _ _; subst h; rfl
  let toPV : Surv → PartialVert items' := fun u =>
    match u.1, u.2 with
    | Sum.inl (Sum.inl (Sum.inl z)), _ => Sum.inl (Sum.inl z)
    | Sum.inl (Sum.inl (Sum.inr ⟨i, a⟩)), _ =>
        Sum.inl (Sum.inr ⟨castOld i, cast (congrArg (fun x => Fin x.nA) (hget_old i).symm) a⟩)
    | Sum.inl (Sum.inr ⟨i, b⟩), _ =>
        Sum.inr ⟨castOld i, cast (congrArg GadgetItem.Bsurv (hget_old i).symm) b⟩
    | Sum.inr (Sum.inl a), _ =>
        Sum.inl (Sum.inr ⟨lastIdx, cast (congrArg (fun x => Fin x.nA) hget_last.symm) a⟩)
    | Sum.inr (Sum.inr b), hu =>
        have hb : b ∉ it.D0 := fun h => hu (Sum.inr b) rfl ((hinr_iff b).2 h)
        Sum.inr ⟨lastIdx, cast (congrArg GadgetItem.Bsurv hget_last.symm) (⟨b, hb⟩ : it.Bsurv)⟩
  let fromPV : PartialVert items' → Surv := fun v =>
    match v with
    | Sum.inl (Sum.inl z) => ⟨Sum.inl (Sum.inl (Sum.inl z)), fun _ h => nomatch h⟩
    | Sum.inl (Sum.inr ⟨⟨jv, hjv⟩, a⟩) =>
        if hj : jv < k0 then
          ⟨Sum.inl (Sum.inl (Sum.inr ⟨⟨jv, hj⟩,
            cast (congrArg (fun x => Fin x.nA) (hget_old ⟨jv, hj⟩)) a⟩)),
            fun _ h => nomatch h⟩
        else
          have hjeq : (⟨jv, hjv⟩ : Fin items'.length) = lastIdx :=
            Fin.ext (by have := Nat.lt_of_lt_of_eq hjv hlen'; change jv = k0; omega)
          ⟨Sum.inr (Sum.inl (cast (congrArg (fun x => Fin x.nA)
            ((congrArg items'.get hjeq).trans hget_last)) a)),
            fun y hy => by cases hy; exact hinl_not _⟩
    | Sum.inr ⟨⟨jv, hjv⟩, b⟩ =>
        if hj : jv < k0 then
          ⟨Sum.inl (Sum.inr ⟨⟨jv, hj⟩,
            cast (congrArg GadgetItem.Bsurv (hget_old ⟨jv, hj⟩)) b⟩),
            fun _ h => nomatch h⟩
        else
          have hjeq : (⟨jv, hjv⟩ : Fin items'.length) = lastIdx :=
            Fin.ext (by have := Nat.lt_of_lt_of_eq hjv hlen'; change jv = k0; omega)
          let b' : it.Bsurv := cast (congrArg GadgetItem.Bsurv
            ((congrArg items'.get hjeq).trans hget_last)) b
          ⟨Sum.inr (Sum.inr b'.1),
            fun y hy => by cases hy; exact fun h => b'.2 ((hinr_iff b'.1).1 h)⟩
  refine
    { toEquiv :=
        { toFun := toPV
          invFun := fromPV
          left_inv := fun u => by
            rcases u with ⟨((z | ⟨i, a⟩) | ⟨i, b⟩) | (a | b), hu⟩
            · rfl
            · apply Subtype.ext; simp [toPV, fromPV, castOld]
            · apply Subtype.ext; simp [toPV, fromPV, castOld]
            · apply Subtype.ext; simp [toPV, fromPV, lastIdx]
            · apply Subtype.ext
              have hb : b ∉ it.D0 := fun h => hu (Sum.inr b) rfl ((hinr_iff b).2 h)
              have hc : (cast (congrArg GadgetItem.Bsurv hget_last)
                  (cast (congrArg GadgetItem.Bsurv hget_last.symm)
                    (⟨b, hb⟩ : it.Bsurv))).1 = b := by
                rw [cast_cast, cast_eq]
              simp only [toPV, fromPV, lastIdx, lt_irrefl, dite_false]
              exact congrArg Sum.inr (congrArg Sum.inr hc)
          right_inv := fun v => by
            rcases v with (z | ⟨⟨jv, hjv⟩, a⟩) | ⟨⟨jv, hjv⟩, b⟩
            · rfl
            · by_cases hlt : jv < k0
              · simp [fromPV, toPV, hlt, castOld]
              · have hje : jv = k0 := by have := Nat.lt_of_lt_of_eq hjv hlen'; omega
                subst hje; simp [fromPV, toPV, lastIdx]
            · by_cases hlt : jv < k0
              · simp [fromPV, toPV, hlt, castOld]
              · have hje : jv = k0 := by have := Nat.lt_of_lt_of_eq hjv hlen'; omega
                subst hje
                simp only [fromPV, lt_irrefl, dite_false, toPV]
                refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ?_))
                have hbeq : ∀ b1 b2 : (items'.get lastIdx).Bsurv,
                    (cast (congrArg GadgetItem.Bsurv hget_last) b1).1 =
                    (cast (congrArg GadgetItem.Bsurv hget_last) b2).1 → b1 = b2 := by
                  intro b1 b2 he
                  have : cast (congrArg GadgetItem.Bsurv hget_last) b1 =
                      cast (congrArg GadgetItem.Bsurv hget_last) b2 := Subtype.ext he
                  simpa using congrArg (cast (congrArg GadgetItem.Bsurv hget_last.symm)) this
                apply hbeq
                let b0 : it.Bsurv := cast (congrArg GadgetItem.Bsurv hget_last) b
                change (cast (congrArg GadgetItem.Bsurv hget_last)
                  (cast (congrArg GadgetItem.Bsurv hget_last.symm) (⟨b0.1, _⟩ : it.Bsurv))).1 = b0.1
                rw [cast_cast, cast_eq] }
      map_rel_iff' := ?_ }
  have hnotZ_a : ∀ (i : Fin k0) (a : Fin (items.get i).nA),
      (Sum.inl (Sum.inr ⟨i, a⟩) : PartialVert items) ∉ Z0 := fun i a h => by
    rcases (hZ0 _).1 h with ⟨_, _, he⟩; cases he
  have hnotZ_b : ∀ (i : Fin k0) (b : (items.get i).Bsurv),
      (Sum.inr ⟨i, b⟩ : PartialVert items) ∉ Z0 := fun i b h => by
    rcases (hZ0 _).1 h with ⟨_, _, he⟩; cases he
  have hnotB_a : ∀ (x : {u // u ∈ Z0}) (a : Fin it.nA), (πraw x).1 ≠ Sum.inl a := fun x a h => by
    rcases (hB0 _).1 (πraw x).2 with ⟨_, he⟩; rw [h] at he; cases he
  intro u v
  rcases u with ⟨((z₁ | ⟨i₁, a₁⟩) | ⟨i₁, b₁⟩) | (a₁ | b₁), hu⟩ <;>
  rcases v with ⟨((z₂ | ⟨i₂, a₂⟩) | ⟨i₂, b₂⟩) | (a₂ | b₂), hv⟩
  all_goals
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj]
    rw [stepAttachGraph, SimpleGraph.fromRel_adj]
    dsimp only [toPV, partialGraph]
  · simp
  · simp
  · rw [hcatt (hget_old i₂) b₂]; simp
  · simp [hnotB_a]
  · have hb₂ : b₂ ∉ it.D0 := fun h => hv (Sum.inr b₂) rfl ((hinr_iff b₂).2 h)
    rw [hcatt hget_last ⟨b₂, hb₂⟩, ← hπ_iff z₁ ⟨b₂, hb₂⟩]; simp
  · simp
  · simp
  · constructor
    · rintro ⟨h, hrel⟩
      have hi : i₁ = i₂ := Fin.ext (by simpa [castOld] using congrArg Fin.val h); subst hi
      exact ⟨by simp, Or.inl ⟨rfl, (hcadj (hget_old i₁) a₁ b₂).1 hrel⟩⟩
    · rintro ⟨_, ⟨h, hrel⟩ | ⟨h, hrel⟩⟩ <;>
      · subst h; exact ⟨rfl, (hcadj (hget_old i₁) a₁ b₂).2 hrel⟩
  · simp [hnotZ_a]
  · have hne : castOld i₁ ≠ lastIdx := fun h => (Nat.ne_of_lt i₁.2) (congrArg Fin.val h)
    simp [hne, hnotZ_a]
  · rw [hcatt (hget_old i₁) b₁]; simp
  · constructor
    · rintro ⟨h, hrel⟩
      have hi : i₂ = i₁ := Fin.ext (by simpa [castOld] using congrArg Fin.val h); subst hi
      exact ⟨by simp, Or.inl ⟨rfl, (hcadj (hget_old i₂) a₂ b₁).1 hrel⟩⟩
    · rintro ⟨_, ⟨h, hrel⟩ | ⟨h, hrel⟩⟩ <;>
      · subst h; exact ⟨rfl, (hcadj (hget_old i₂) a₂ b₁).2 hrel⟩
  · simp
  · have hne : lastIdx ≠ castOld i₁ := fun h => (Nat.ne_of_lt i₁.2) (congrArg Fin.val h.symm)
    simp [hne, hnotZ_b]
  · simp [hnotZ_b]
  · simp [hnotB_a]
  · simp [hnotZ_a]
  · have hne : lastIdx ≠ castOld i₂ := fun h => (Nat.ne_of_lt i₂.2) (congrArg Fin.val h.symm)
    simp [hne, hnotZ_b]
  · simp [it.hbip.1]
  · have hb₂ : b₂ ∉ it.D0 := fun h => hv (Sum.inr b₂) rfl ((hinr_iff b₂).2 h)
    constructor
    · rintro ⟨_, hrel⟩
      exact ⟨by simp, Or.inl ((hcadj hget_last a₁ ⟨b₂, hb₂⟩).1 hrel)⟩
    · rintro ⟨_, hrel | hrel⟩
      · exact ⟨rfl, (hcadj hget_last a₁ ⟨b₂, hb₂⟩).2 hrel⟩
      · exact ⟨rfl, (hcadj hget_last a₁ ⟨b₂, hb₂⟩).2 (it.G0.adj_symm hrel)⟩
  · have hb₁ : b₁ ∉ it.D0 := fun h => hu (Sum.inr b₁) rfl ((hinr_iff b₁).2 h)
    rw [hcatt hget_last ⟨b₁, hb₁⟩, ← hπ_iff z₂ ⟨b₁, hb₁⟩]; simp
  · have hne : castOld i₂ ≠ lastIdx := fun h => (Nat.ne_of_lt i₂.2) (congrArg Fin.val h)
    simp [hne, hnotZ_a]
  · simp [hnotZ_b]
  · have hb₁ : b₁ ∉ it.D0 := fun h => hu (Sum.inr b₁) rfl ((hinr_iff b₁).2 h)
    constructor
    · rintro ⟨_, hrel⟩
      exact ⟨by simp, Or.inl (it.G0.adj_symm ((hcadj hget_last a₂ ⟨b₁, hb₁⟩).1 hrel))⟩
    · rintro ⟨_, hrel | hrel⟩
      · exact ⟨rfl, (hcadj hget_last a₂ ⟨b₁, hb₁⟩).2 (it.G0.adj_symm hrel)⟩
      · exact ⟨rfl, (hcadj hget_last a₂ ⟨b₁, hb₁⟩).2 hrel⟩
  · simp [it.hbip.2]

open scoped Classical in
private theorem stepAttachGraph_induce_deg_le {V₁ : Type*} [Fintype V₁] {nA Mα Δ Δg r : ℕ}
    (H₁ : SimpleGraph V₁) (G0 : SimpleGraph (Fin nA ⊕ Fin Mα))
    (Z0 : Finset V₁) (B0 : Finset (Fin nA ⊕ Fin Mα))
    (πraw : {x // x ∈ Z0} ≃ {y // y ∈ B0}) (S : Set (V₁ ⊕ (Fin nA ⊕ Fin Mα)))
    (hB0 : ∀ y, y ∈ B0 ↔ ∃ b : Fin Mα, Sum.inr b = y)
    (hdeg1 : ∀ x : V₁, H₁.degree x ≤ Δ)
    (hdeg2 : ∀ a : Fin nA, G0.degree (Sum.inl a) ≤ Δg)
    (hdegB : ∀ b : Fin Mα, G0.degree (Sum.inr b) = r)
    (u : S) :
    ((stepAttachGraph H₁ G0 Z0 B0 πraw).induce S).degree u ≤ max (max (Δ + 1) (r + 1)) Δg := by
  classical
  let Hatt := stepAttachGraph H₁ G0 Z0 B0 πraw
  have h1 : (Hatt.induce S).degree u ≤ Hatt.degree u.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_map (Function.Embedding.subtype S)).symm.le.trans
      (Finset.card_le_card fun w hw => ?_)
    rcases Finset.mem_map.1 hw with ⟨w', hw', rfl⟩
    exact (SimpleGraph.mem_neighborFinset Hatt u.1 w'.1).2
      ((SimpleGraph.mem_neighborFinset (Hatt.induce S) u w').1 hw')
  refine h1.trans ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases u with ⟨u1 | (a | b), _⟩
  · have hsub : Hatt.neighborFinset (Sum.inl u1) ⊆
        (H₁.neighborFinset u1).map Function.Embedding.inl ∪
          (if hu1 : u1 ∈ Z0 then {Sum.inr (πraw ⟨u1, hu1⟩).1} else ∅) := fun w hw => by
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
      dsimp only [Hatt, stepAttachGraph] at hadj
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases w with w1 | w2
      · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
          ((SimpleGraph.mem_neighborFinset _ _ _).2 (hadj.2.elim id fun h => H₁.adj_symm h)))
      · rcases hadj.2 with ⟨hu1, rfl⟩ | hf
        · exact Finset.mem_union_right _ (by simp [hu1])
        · exact False.elim hf
    have hc : (Hatt.neighborFinset (Sum.inl u1)).card ≤ H₁.degree u1 + 1 := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
      by_cases hu1 : u1 ∈ Z0 <;> simp [hu1]
    exact hc.trans ((Nat.add_le_add_right (hdeg1 u1) 1).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · have hsub : Hatt.neighborFinset (Sum.inr (Sum.inl a)) ⊆
        (G0.neighborFinset (Sum.inl a)).map Function.Embedding.inr := fun w hw => by
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
      dsimp only [Hatt, stepAttachGraph] at hadj
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases w with w1 | w2
      · rcases hadj.2 with hf | ⟨hw1, heq⟩
        · exact False.elim hf
        · rcases (hB0 _).1 (πraw ⟨w1, hw1⟩).2 with ⟨_, hb⟩; rw [heq] at hb; cases hb
      · exact Finset.mem_map_of_mem _ ((SimpleGraph.mem_neighborFinset _ _ _).2
          (hadj.2.elim id fun h => G0.adj_symm h))
    refine ((Finset.card_le_card hsub).trans ?_).trans (le_max_right _ _)
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 a
  · have hbm : (Sum.inr b : Fin nA ⊕ Fin Mα) ∈ B0 := (hB0 _).2 ⟨b, rfl⟩
    let zpre := (πraw.symm ⟨Sum.inr b, hbm⟩).1
    have hsub : Hatt.neighborFinset (Sum.inr (Sum.inr b)) ⊆
        (G0.neighborFinset (Sum.inr b)).map Function.Embedding.inr ∪ {Sum.inl zpre} :=
      fun w hw => by
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
        dsimp only [Hatt, stepAttachGraph] at hadj
        rw [SimpleGraph.fromRel_adj] at hadj
        rcases w with w1 | w2
        · rcases hadj.2 with hf | ⟨hw1, heq⟩
          · exact False.elim hf
          · refine Finset.mem_union_right _ (Finset.mem_singleton.2 ?_)
            have : (⟨w1, hw1⟩ : {x // x ∈ Z0}) = πraw.symm ⟨Sum.inr b, hbm⟩ :=
              πraw.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext heq)
            exact congrArg Sum.inl (congrArg Subtype.val this)
        · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
            ((SimpleGraph.mem_neighborFinset _ _ _).2 (hadj.2.elim id fun h => G0.adj_symm h)))
    have hc : (Hatt.neighborFinset (Sum.inr (Sum.inr b))).card ≤ r + 1 := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, hdegB b,
        Finset.card_singleton]
    exact hc.trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem bip_deg_double_count {nA Mα r Δg : ℕ} (G0 : SimpleGraph (Fin nA ⊕ Fin Mα))
    (hbip : IsSumBipartite G0)
    (hdegB : open scoped Classical in ∀ b : Fin Mα, G0.degree (Sum.inr b) = r)
    (hdegA : open scoped Classical in ∀ a : Fin nA, G0.degree (Sum.inl a) ≤ Δg) :
    r * Mα ≤ Δg * nA := by
  classical
  have h1 : ∑ b : Fin Mα, G0.degree (Sum.inr b) = r * Mα := by simp [hdegB, Nat.mul_comm]
  have h2 : ∑ a : Fin nA, G0.degree (Sum.inl a) ≤ Δg * nA :=
    (Finset.sum_le_sum fun a _ => hdegA a).trans (by simp [Nat.mul_comm])
  have hB : ∀ b : Fin Mα, G0.degree (Sum.inr b) =
      (Finset.univ.filter fun a : Fin nA => G0.Adj (Sum.inl a) (Sum.inr b)).card := fun b => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun (a : Fin nA) _ => (Sum.inl a : Fin nA ⊕ Fin Mα))
      (fun a ha => (SimpleGraph.mem_neighborFinset G0 (Sum.inr b) (Sum.inl a)).2
        (G0.adj_symm (Finset.mem_filter.1 ha).2))
      (fun _ _ _ _ h => Sum.inl.inj h) fun v hv => ?_
    rcases v with a | b'
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a,
        G0.adj_symm ((SimpleGraph.mem_neighborFinset _ _ _).1 hv)⟩, rfl⟩
    · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).1 hv) (hbip.2 b b')
  have hA : ∀ a : Fin nA, G0.degree (Sum.inl a) =
      (Finset.univ.filter fun b : Fin Mα => G0.Adj (Sum.inl a) (Sum.inr b)).card := fun a => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun (b : Fin Mα) _ => (Sum.inr b : Fin nA ⊕ Fin Mα))
      (fun b hb => (SimpleGraph.mem_neighborFinset G0 (Sum.inl a) (Sum.inr b)).2
        (Finset.mem_filter.1 hb).2)
      (fun _ _ _ _ h => Sum.inr.inj h) fun v hv => ?_
    rcases v with a' | b
    · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).1 hv) (hbip.1 a a')
    · exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b,
        (SimpleGraph.mem_neighborFinset _ _ _).1 hv⟩, rfl⟩
  have heq : ∑ b : Fin Mα, G0.degree (Sum.inr b) = ∑ a : Fin nA, G0.degree (Sum.inl a) := by
    simp_rw [hB, hA, Finset.card_filter]; exact Finset.sum_comm
  omega

private theorem leafStep_exists {r D L : ℕ} {ε_new : ℚ} (hr : 3 ≤ r) (hD : 6 ≤ D)
    (hε0 : 0 < ε_new) (hε1 : ε_new ≤ 1 / 32) (hIH : IH r) (hmatch : RandomMatchingProp)
    (σ : SchedState) (θ : ℚ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ σ' : SchedState,
      σ.Msharp ≤ σ'.Msharp ∧
      (∀ (M : ℕ) (items : List (GadgetItem r D L M)),
        Realizes r D L M ε_new items σ → Realizes r D L M ε_new items σ') ∧
      (∀ (M : ℕ), σ'.Msharp ≤ M →
        ∀ (items : List (GadgetItem r D L M)),
          Realizes r D L M ε_new items σ →
          ∀ (layer : ℕ) (addr : Fin L → ℕ) (Zα : Finset (Fin M)),
            θ * (M : ℚ) ≤ (Zα.card : ℚ) →
            mUsed items + Zα.card ≤ D * M →
            ∃ it : GadgetItem r D L M,
              it.layer = layer ∧ it.addr = addr ∧ it.slice = Zα ∧ it.Mα = Zα.card ∧
              Realizes r D L M ε_new (items ++ [it]) σ') := by
  classical
  let R' : ℕ := max (2 * D ^ 2) (Nat.ceil ((400 * capC r : ℚ) / σ.ρ))
  have hR' : 2 ≤ R' := le_trans (by nlinarith) (le_max_left _ _)
  let ε' : ℚ := epsGadget ε_new σ.k
  let εH : ℚ := epsSched ε_new σ.k
  let εH' : ℚ := epsSched ε_new (σ.k + 1)
  have hε'0 : 0 < ε' := epsGadget_pos hε0 σ.k
  have hε'lt : ε' < εH' := epsGadget_lt_succ hε0 σ.k
  have hεH'le : εH' ≤ 1 / 32 := (epsSched_lt_new hε0 (σ.k + 1)).le.trans hε1
  rcases hIH R' ε' hR' hε'0 (hε'lt.le.trans hεH'le) with
    ⟨Δg, M0g, γg, hΔg, hM0g, hγg0, hγg1, hbuild⟩
  let A₁ : ℕ := Nat.ceil (((2 * D + 1 : ℕ) : ℚ) / θ)
  have hA₁ : 1 ≤ A₁ := by
    have hpos : (0 : ℚ) < ((2 * D + 1 : ℕ) : ℚ) / θ := by positivity
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
  rcases hmatch σ.Δ Δg A₁ 2 σ.γH γg εH ε' εH' σ.hΔ hΔg hA₁ (by omega)
      σ.hγ0 σ.hγ1 hγg0 hγg1 (epsSched_nonneg hε0 σ.k) (epsSched_lt_succ hε0 σ.k)
      hε'0.le hε'lt hεH'le with
    ⟨Dcap, Mstar, γout, hMstar, hγout0, hγout1, hγout_le1, _, hattach⟩
  let Δ' : ℕ := max (max (σ.Δ + 1) (r + 1)) Δg
  let ρ' : ℚ := min σ.ρ (min (θ * (etaR r * γg / (8 * (capC r : ℚ))))
    (θ * ((r : ℚ) / (Δg : ℚ))))
  let γH' : ℚ := θ * γout
  let μSum' : ℕ := σ.μSum + Dcap
  let Msharp' : ℕ := max σ.Msharp (max (Nat.ceil ((M0g : ℚ) / θ)) (Nat.ceil ((Mstar : ℚ) / θ)))
  have hρ'0 : 0 < ρ' := by
    refine lt_min σ.hρ0 (lt_min ?_ ?_)
    · have := etaR_pos r; have := capC_pos r; positivity
    · positivity
  let σ' : SchedState :=
    { Δ := Δ'
      ρ := ρ'
      γH := γH'
      k := σ.k + 1
      μSum := μSum'
      Msharp := Msharp'
      hΔ := le_trans (by have := σ.hΔ; omega) (le_trans (le_max_left _ _) (le_max_left _ _))
      hρ0 := hρ'0
      hρ1 := (min_le_left _ _).trans σ.hρ1
      hγ0 := mul_pos hθ0 hγout0
      hγ1 := (mul_le_of_le_one_left hγout0.le hθ1).trans hγout1
      hM := le_trans σ.hM (le_max_left _ _) }
  refine ⟨σ', le_max_left _ _, ?_, ?_⟩
  · -- Skipped leaf
    intro M items ⟨hm, hdeg, hsp, hmin, hsep, hd⟩
    refine ⟨hm, ?_, ?_, ?_, hsep, hd.trans (Nat.le_add_right _ _)⟩
    · intro v
      exact (hdeg v).trans (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · refine isTreeSparse_mono hsp ?_ (epsSched_lt_succ hε0 σ.k).le
      have h1 : γH' ≤ σ.γH := (mul_le_of_le_one_left hγout0.le hθ1).trans hγout_le1
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    · intro i
      have hρle : ρ' * (M : ℚ) ≤ σ.ρ * (M : ℚ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      exact ⟨hρle.trans (hmin i).1, hρle.trans (hmin i).2⟩
  · -- Active leaf
    intro M hM items ⟨hm, hdeg, hsp, hmin, hsep, hd⟩ layer addr Zα hZα hm'
    let Mα : ℕ := Zα.card
    have hMpos : 1 ≤ M := le_trans σ'.hM hM
    have hM0g_le : M0g ≤ Mα := by
      have h1 : (Nat.ceil ((M0g : ℚ) / θ) : ℚ) ≤ (M : ℚ) := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
      have h2 : (M0g : ℚ) / θ ≤ (M : ℚ) := (Nat.le_ceil _).trans h1
      have h3 : (M0g : ℚ) ≤ θ * (M : ℚ) := by
        have := (div_le_iff₀ hθ0).1 h2; linarith
      exact_mod_cast h3.trans hZα
    have hMstar_le : Mstar ≤ Mα := by
      have h1 : (Nat.ceil ((Mstar : ℚ) / θ) : ℚ) ≤ (M : ℚ) := by
        exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
      have h2 : (Mstar : ℚ) / θ ≤ (M : ℚ) := (Nat.le_ceil _).trans h1
      have h3 : (Mstar : ℚ) ≤ θ * (M : ℚ) := by
        have := (div_le_iff₀ hθ0).1 h2; linarith
      exact_mod_cast h3.trans hZα
    have hMα_pos : 1 ≤ Mα := le_trans hM0g hM0g_le
    have hMα_le_M : Mα ≤ M := by
      simpa using Finset.card_le_univ Zα
    rcases hbuild Mα hM0g_le with ⟨nA, G0, hbip, hnA, hnA_R', hdegB, hdegG0, hpbG0, hspG0⟩
    have hnA_2D2 : (nA : ℚ) ≤ (Mα : ℚ) / (2 * (D : ℚ) ^ 2) := by
      refine hnA_R'.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_)
      have : 2 * D ^ 2 ≤ R' := le_max_left _ _
      exact_mod_cast this
    let embZ : Fin M ↪ PartialVert items :=
      ⟨fun z => Sum.inl (Sum.inl z), fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
    let Z0 : Finset (PartialVert items) := Zα.map embZ
    let embB0 : Fin Mα ↪ Fin nA ⊕ Fin Mα := Function.Embedding.inr
    let B0 : Finset (Fin nA ⊕ Fin Mα) := Finset.univ.map embB0
    have hV1 : Fintype.card (PartialVert items) ≤ A₁ * Mα := by
      have hc1 : Fintype.card (PartialVert items) ≤ (2 * D + 1) * M := by
        have := partialVert_card_le (by omega) items; nlinarith
      have hq : (((2 * D + 1) * M : ℕ) : ℚ) ≤ (A₁ * Mα : ℕ) := by
        have hA1q : (((2 * D + 1 : ℕ) : ℚ) / θ) ≤ (A₁ : ℚ) := Nat.le_ceil _
        have hA1θ : ((2 * D + 1 : ℕ) : ℚ) ≤ (A₁ : ℚ) * θ := by
          have := (div_le_iff₀ hθ0).1 hA1q; linarith
        calc (((2 * D + 1) * M : ℕ) : ℚ)
            = ((2 * D + 1 : ℕ) : ℚ) * (M : ℚ) := by push_cast; ring
          _ ≤ (A₁ : ℚ) * θ * (M : ℚ) :=
              mul_le_mul_of_nonneg_right hA1θ (Nat.cast_nonneg _)
          _ = (A₁ : ℚ) * (θ * (M : ℚ)) := by ring
          _ ≤ (A₁ : ℚ) * (Mα : ℚ) := mul_le_mul_of_nonneg_left hZα (Nat.cast_nonneg _)
          _ = ((A₁ * Mα : ℕ) : ℚ) := by push_cast; ring
      exact hc1.trans (by exact_mod_cast hq)
    have hV2 : Fintype.card (Fin nA ⊕ Fin Mα) ≤ 2 * Mα := by
      have hnA_Mα : nA ≤ Mα := by
        have hden : (1 : ℚ) ≤ 2 * (D : ℚ) ^ 2 := by
          have : (6 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
          nlinarith
        exact_mod_cast hnA_2D2.trans (div_le_self (Nat.cast_nonneg _) hden)
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have hsp1 : IsTreeSparse (partialGraph items) (σ.γH * (Mα : ℚ)) εH :=
      isTreeSparse_mono hsp
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hMα_le_M) σ.hγ0.le) le_rfl
    rcases hattach Mα hMstar_le (PartialVert items) (Fin nA ⊕ Fin Mα)
        (partialGraph items) G0 Z0 B0 (by simp [Z0, Mα]) (by simp [B0])
        hV1 hV2 hdeg hdegG0 hsp1 hspG0 with
      ⟨πraw, D0raw, hD0sub, hD0card, hspNew⟩
    let eZ : {z : Fin M // z ∈ Zα} ≃ {u : PartialVert items // u ∈ Z0} :=
      { toFun := fun z => ⟨embZ z.1, Finset.mem_map_of_mem embZ z.2⟩
        invFun := fun u =>
          ⟨match u.1, u.2 with
            | Sum.inl (Sum.inl z), _ => z
            | Sum.inl (Sum.inr _), hu =>
                False.elim (by rcases Finset.mem_map.1 hu with ⟨_, _, h⟩; cases h)
            | Sum.inr _, hu =>
                False.elim (by rcases Finset.mem_map.1 hu with ⟨_, _, h⟩; cases h),
           by
            rcases u with ⟨u, hu⟩
            rcases Finset.mem_map.1 hu with ⟨z, hz, rfl⟩
            exact hz⟩
        left_inv := fun z => rfl
        right_inv := fun u => by
          rcases u with ⟨u, hu⟩
          rcases Finset.mem_map.1 hu with ⟨z, hz, rfl⟩
          rfl }
    let eB : {v : Fin nA ⊕ Fin Mα // v ∈ B0} ≃ Fin Mα :=
      { toFun := fun v =>
          match v.1, v.2 with
          | Sum.inr b, _ => b
          | Sum.inl _, hv => by simp [B0, embB0] at hv
        invFun := fun b => ⟨Sum.inr b, Finset.mem_map_of_mem embB0 (Finset.mem_univ b)⟩
        left_inv := fun v => by
          rcases v with ⟨v, hv⟩
          rcases Finset.mem_map.1 hv with ⟨b, _, rfl⟩
          rfl
        right_inv := fun _ => rfl }
    let π : {z : Fin M // z ∈ Zα} ≃ Fin Mα := (eZ.trans πraw).trans eB
    let D0 : Finset (Fin Mα) := Finset.univ.filter fun b => (Sum.inr b : Fin nA ⊕ Fin Mα) ∈ D0raw
    have hD0_le : D0.card ≤ Dcap := by
      have hmap : D0.map embB0 = D0raw := by
        ext v; simp only [D0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embB0,
          Function.Embedding.inr_apply]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hv
          rcases Finset.mem_map.1 (hD0sub hv) with ⟨b, _, rfl⟩
          exact ⟨b, hv, rfl⟩
      rw [← Finset.card_map embB0, hmap]; exact hD0card
    let it : GadgetItem r D L M :=
      { layer := layer
        addr := addr
        nA := nA
        Mα := Mα
        G0 := G0
        D0 := D0
        slice := Zα
        π := π
        γα := γg
        εα := ε'
        hnA := hnA
        hMα := hMα_pos
        hcard := rfl
        hnA_le := hnA_2D2
        hbip := hbip
        hdegB := hdegB
        hpb := hpbG0
        hγ0 := hγg0
        hγ1 := hγg1
        hε0 := hε'0
        hε1 := hε'lt.le.trans hεH'le
        hsp := hspG0 }
    refine ⟨it, rfl, rfl, rfl, rfl, ?_⟩
    let items' := items ++ [it]
    let Surv := {u : PartialVert items ⊕ (Fin nA ⊕ Fin Mα) |
      ∀ y : Fin nA ⊕ Fin Mα, u = Sum.inr y → y ∉ D0raw}
    have hinl_not_D0 : ∀ a : Fin nA, (Sum.inl a : Fin nA ⊕ Fin Mα) ∉ D0raw := by
      intro a ha; have := hD0sub ha; simp [B0, embB0] at this
    have hinr_D0 : ∀ b : Fin Mα, (Sum.inr b : Fin nA ⊕ Fin Mα) ∈ D0raw ↔ b ∈ D0 := by
      intro b; simp [D0]
    let k0 := items.length
    have hlen' : items'.length = k0 + 1 := by simp [items', k0]
    let castOld : Fin k0 → Fin items'.length := fun i => ⟨i.1, by omega⟩
    let lastIdx : Fin items'.length := ⟨k0, by omega⟩
    have hget_old : ∀ i : Fin k0, items'.get (castOld i) = items.get i := by
      intro i; simp [items', castOld, List.get_eq_getElem, List.getElem_append_left i.2]
    have hget_last : items'.get lastIdx = it := by
      simp [items', lastIdx, k0, List.get_eq_getElem]
    have hπ_iff : ∀ (z : Fin M) (b : it.Bsurv),
        (∃ hz : embZ z ∈ Z0, (πraw ⟨embZ z, hz⟩).1 = Sum.inr b.1) ↔ it.attachZ b = z := by
      intro z b
      constructor
      · rintro ⟨hz, hval⟩
        rcases Finset.mem_map.1 hz with ⟨z', hz', hzz⟩
        have hzeq : z' = z := embZ.injective hzz
        subst hzeq
        have hπz : π ⟨z', hz'⟩ = b.1 := by
          change eB (πraw ⟨embZ z', hz⟩) = b.1
          apply eB.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Subtype.ext hval
        change (π.symm b.1).1 = z'
        rw [← hπz, Equiv.symm_apply_apply]
      · intro hval
        have hz : z ∈ Zα := by rw [← hval]; exact (π.symm b.1).2
        refine ⟨Finset.mem_map_of_mem embZ hz, ?_⟩
        have hπz : π ⟨z, hz⟩ = b.1 := by
          apply π.symm.injective
          rw [Equiv.symm_apply_apply]
          exact Subtype.ext hval.symm
        have : eB.symm (π ⟨z, hz⟩) = πraw (eZ ⟨z, hz⟩) := by
          simp [π]
        have := congrArg Subtype.val this
        rw [hπz] at this
        exact this.symm
    let Hsurv := (stepAttachGraph (partialGraph items) G0 Z0 B0 πraw).induce Surv
    let iso : Hsurv ≃g partialGraph items' :=
      partialGraphSnocIso items it Z0 B0 πraw D0raw
        (fun x => by
          simp only [Z0, Finset.mem_map]; rfl)
        (fun y => by
          simp only [B0, Finset.mem_map, Finset.mem_univ, true_and]; rfl)
        hinl_not_D0 hinr_D0 hπ_iff
    have hm'_eq : mUsed items' = mUsed items + Mα := by simp [items', mUsed, it]
    have hd'_eq : dUsed items' = dUsed items + D0.card := by simp [items', dUsed, it]
    refine ⟨by rw [hm'_eq]; exact hm', ?_, ?_, ?_, ?_,
      by rw [hd'_eq]; exact Nat.add_le_add hd hD0_le⟩
    · -- Degree bound Δ'
      intro v
      set u := iso.symm v
      have hdeg_iso : (partialGraph items').degree v = Hsurv.degree u := by
        have := iso.degree_eq u
        rwa [iso.apply_symm_apply] at this
      change (partialGraph items').degree v ≤ Δ'
      rw [hdeg_iso]
      have hB0_iff : ∀ y : Fin nA ⊕ Fin Mα, y ∈ B0 ↔ ∃ b : Fin Mα, Sum.inr b = y :=
        fun y => by simp only [B0, Finset.mem_map, Finset.mem_univ, true_and]; rfl
      have hst := stepAttachGraph_induce_deg_le (Δ := σ.Δ) (Δg := Δg) (r := r)
        (partialGraph items) G0 Z0 B0 πraw Surv hB0_iff
        (fun x => by convert hdeg x) (fun a => by convert hdegG0 (Sum.inl a))
        (fun b => by convert hdegB b) u
      exact (by convert hst : Hsurv.degree u ≤ Δ')
    · -- IsTreeSparse transfer via iso
      have hsp' : IsTreeSparse (partialGraph items') (γout * (Mα : ℚ)) εH' :=
        isTreeSparse_of_iso iso hspNew
      refine isTreeSparse_mono hsp' ?_ le_rfl
      calc γH' * (M : ℚ) = γout * (θ * (M : ℚ)) := by ring
        _ ≤ γout * (Mα : ℚ) := mul_le_mul_of_nonneg_left hZα hγout0.le
    · -- Lower bounds ρ' * M ≤ nA and ρ' * M ≤ lam
      intro j
      by_cases hj : j.1 < k0
      · have hjeq : items'.get j = items.get ⟨j.1, hj⟩ := by
          simp [items', List.get_eq_getElem, List.getElem_append_left hj]
        rw [hjeq]
        have hρle : ρ' * (M : ℚ) ≤ σ.ρ * (M : ℚ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
        exact ⟨hρle.trans (hmin ⟨j.1, hj⟩).1, hρle.trans (hmin ⟨j.1, hj⟩).2⟩
      · have hjeq : items'.get j = it := by
          have : j = lastIdx :=
            Fin.ext (by have := Nat.lt_of_lt_of_eq j.2 hlen'; change j.1 = k0; omega)
          rw [this]; exact hget_last
        rw [hjeq]
        have hdbl : r * Mα ≤ Δg * nA :=
          bip_deg_double_count G0 hbip hdegB (fun a => hdegG0 (Sum.inl a))
        refine ⟨?_, ?_⟩
        · have hρ1 : ρ' ≤ θ * ((r : ℚ) / (Δg : ℚ)) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hq : (r : ℚ) / (Δg : ℚ) * (Mα : ℚ) ≤ (nA : ℚ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            have : ((r * Mα : ℕ) : ℚ) ≤ ((Δg * nA : ℕ) : ℚ) := by exact_mod_cast hdbl
            push_cast at this; linarith
          calc ρ' * (M : ℚ) ≤ θ * ((r : ℚ) / (Δg : ℚ)) * (M : ℚ) :=
                mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg _)
            _ = (r : ℚ) / (Δg : ℚ) * (θ * (M : ℚ)) := by ring
            _ ≤ (r : ℚ) / (Δg : ℚ) * (Mα : ℚ) :=
                mul_le_mul_of_nonneg_left hZα (by positivity)
            _ ≤ (nA : ℚ) := hq
        · have hρ2 : ρ' ≤ θ * (etaR r * γg / (8 * (capC r : ℚ))) :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hcpos : (0 : ℚ) < etaR r * γg / (8 * (capC r : ℚ)) := by
            have := etaR_pos r; have := capC_pos r; positivity
          calc ρ' * (M : ℚ)
              ≤ θ * (etaR r * γg / (8 * (capC r : ℚ))) * (M : ℚ) :=
                mul_le_mul_of_nonneg_right hρ2 (Nat.cast_nonneg _)
            _ = etaR r * γg / (8 * (capC r : ℚ)) * (θ * (M : ℚ)) := by ring
            _ ≤ etaR r * γg / (8 * (capC r : ℚ)) * (Mα : ℚ) :=
                mul_le_mul_of_nonneg_left hZα hcpos.le
            _ = it.lam := rfl
    · -- Scale separation for i < j
      intro i j hij
      have hi : i.1 < k0 := by
        have h1 : i.1 < j.1 := hij
        have h2 := Nat.lt_of_lt_of_eq j.2 hlen'
        omega
      have hieq : items'.get i = items.get ⟨i.1, hi⟩ := by
        simp [items', List.get_eq_getElem, List.getElem_append_left hi]
      by_cases hj : j.1 < k0
      · have hjeq : items'.get j = items.get ⟨j.1, hj⟩ := by
          simp [items', List.get_eq_getElem, List.getElem_append_left hj]
        rw [hieq, hjeq]
        exact hsep ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
      · have hjeq : items'.get j = it := by
          have : j = lastIdx :=
            Fin.ext (by have := Nat.lt_of_lt_of_eq j.2 hlen'; change j.1 = k0; omega)
          rw [this]; exact hget_last
        rw [hieq, hjeq]
        have h400 : (400 * capC r * nA : ℚ) ≤ σ.ρ * (M : ℚ) := by
          have hR'ge : (400 * capC r : ℚ) / σ.ρ ≤ (R' : ℚ) := by
            have hle_nat : Nat.ceil ((400 * capC r : ℚ) / σ.ρ) ≤ R' := le_max_right _ _
            exact (Nat.le_ceil _).trans (by exact_mod_cast hle_nat)
          have hR'pos : (0 : ℚ) < (R' : ℚ) := by positivity
          have hnA_le_MR' : (nA : ℚ) ≤ (M : ℚ) / (R' : ℚ) :=
            hnA_R'.trans (div_le_div_of_nonneg_right (by exact_mod_cast hMα_le_M) hR'pos.le)
          have hmul1 : (nA : ℚ) * (R' : ℚ) ≤ (M : ℚ) := (le_div_iff₀ hR'pos).1 hnA_le_MR'
          have hmul2 : (400 * capC r : ℚ) ≤ (R' : ℚ) * σ.ρ := (div_le_iff₀ σ.hρ0).1 hR'ge
          calc (400 * capC r * nA : ℚ) = (400 * capC r : ℚ) * (nA : ℚ) := by ring
            _ ≤ (R' : ℚ) * σ.ρ * (nA : ℚ) :=
                mul_le_mul_of_nonneg_right hmul2 (Nat.cast_nonneg _)
            _ = σ.ρ * ((nA : ℚ) * (R' : ℚ)) := by ring
            _ ≤ σ.ρ * (M : ℚ) := mul_le_mul_of_nonneg_left hmul1 σ.hρ0.le
        exact ⟨h400.trans (hmin ⟨i.1, hi⟩).1, h400.trans (hmin ⟨i.1, hi⟩).2⟩

private theorem item_attach_cast {r D L M : ℕ} {it₁ it₂ : GadgetItem r D L M} (h : it₁ = it₂)
    (b : it₂.Bsurv) : it₁.attachZ (congrArg GadgetItem.Bsurv h.symm ▸ b) = it₂.attachZ b := by
  subst h; rfl

private theorem item_attach_cast' {r D L M : ℕ} {it₁ it₂ : GadgetItem r D L M} (h : it₁ = it₂)
    (b : it₁.Bsurv) : it₂.attachZ (congrArg GadgetItem.Bsurv h ▸ b) = it₁.attachZ b := by
  subst h; rfl

private theorem item_adj_cast' {r D L M : ℕ} {it₁ it₂ : GadgetItem r D L M} (h : it₁ = it₂)
    (a : Fin it₁.nA) (b : it₁.Bsurv) :
    it₂.G0.Adj (Sum.inl (congrArg (fun x => Fin x.nA) h ▸ a))
      (Sum.inr (congrArg GadgetItem.Bsurv h ▸ b).1) ↔
    it₁.G0.Adj (Sum.inl a) (Sum.inr b.1) := by
  subst h; rfl

private def prefixGraph {r D L M : ℕ} (items : List (GadgetItem r D L M)) (cut : ℕ) :
    SimpleGraph (PartialVert items) where
  Adj u v :=
    match u, v with
    | Sum.inl (Sum.inl z), Sum.inr ⟨i, b⟩ => i.1 < cut ∧ (items.get i).attachZ b = z
    | Sum.inr ⟨i, b⟩, Sum.inl (Sum.inl z) => i.1 < cut ∧ (items.get i).attachZ b = z
    | Sum.inl (Sum.inr ⟨i₁, a⟩), Sum.inr ⟨i₂, b⟩ =>
        i₂.1 < cut ∧ ∃ h : i₁ = i₂, (items.get i₂).G0.Adj (Sum.inl (h ▸ a)) (Sum.inr b.1)
    | Sum.inr ⟨i₂, b⟩, Sum.inl (Sum.inr ⟨i₁, a⟩) =>
        i₂.1 < cut ∧ ∃ h : i₁ = i₂, (items.get i₂).G0.Adj (Sum.inl (h ▸ a)) (Sum.inr b.1)
    | _, _ => False
  symm := ⟨fun u v h => by
    cases u with
    | inl x => cases x <;> cases v <;> simp_all
    | inr _ => cases v with
      | inl x => cases x <;> simp_all
      | inr _ => simp_all⟩
  loopless := ⟨fun u h => by cases u <;> simp_all⟩

private theorem prefixGraph_walk_congr {r D L M : ℕ}
    {l₁ l₂ : List (GadgetItem r D L M)} {c₁ c₂ g : ℕ} {x y : Fin M}
    (hl : l₁ = l₂) (hc : c₁ = c₂)
    (h : ∀ w : (prefixGraph l₂ c₂).Walk (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)), g < w.length)
    (w : (prefixGraph l₁ c₁).Walk (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y))) :
    g < w.length := by
  subst hl; subst hc; exact h w

private def singleItemGraph {r D L M : ℕ} (items : List (GadgetItem r D L M))
    (i₀ : Fin items.length) : SimpleGraph (PartialVert items) where
  Adj u v :=
    match u, v with
    | Sum.inl (Sum.inl z), Sum.inr ⟨i, b⟩ => i = i₀ ∧ (items.get i).attachZ b = z
    | Sum.inr ⟨i, b⟩, Sum.inl (Sum.inl z) => i = i₀ ∧ (items.get i).attachZ b = z
    | Sum.inl (Sum.inr ⟨i₁, a⟩), Sum.inr ⟨i₂, b⟩ =>
        i₂ = i₀ ∧ ∃ h : i₁ = i₂, (items.get i₂).G0.Adj (Sum.inl (h ▸ a)) (Sum.inr b.1)
    | Sum.inr ⟨i₂, b⟩, Sum.inl (Sum.inr ⟨i₁, a⟩) =>
        i₂ = i₀ ∧ ∃ h : i₁ = i₂, (items.get i₂).G0.Adj (Sum.inl (h ▸ a)) (Sum.inr b.1)
    | _, _ => False
  symm := ⟨fun u v h => by
    rcases u with (z₁ | ⟨i₁, a₁⟩) | ⟨i₁, b₁⟩ <;>
    rcases v with (z₂ | ⟨i₂, a₂⟩) | ⟨i₂, b₂⟩
    all_goals exact h⟩
  loopless := ⟨fun u h => by cases u <;> simp_all⟩

private theorem prefixGraph_walk_gt {r D L M : ℕ} (xs ys : List (GadgetItem r D L M))
    {g : ℕ} {x y : Fin M}
    (hsep : ∀ w : (partialGraph xs).Walk (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)),
      g < w.length)
    (w : (prefixGraph (xs ++ ys) xs.length).Walk (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y))) :
    g < w.length := by
  let items := xs ++ ys
  have hget : ∀ (i : Fin items.length) (hi : i.1 < xs.length),
      items.get i = xs.get ⟨i.1, hi⟩ := fun i hi => by
    simp [items, List.get_eq_getElem, List.getElem_append_left hi]
  let proj : PartialVert items → PartialVert xs := fun u =>
    match u with
    | Sum.inl (Sum.inl z) => Sum.inl (Sum.inl z)
    | Sum.inl (Sum.inr ⟨i, a⟩) =>
        if hi : i.1 < xs.length then
          Sum.inl (Sum.inr ⟨⟨i.1, hi⟩, congrArg (fun t => Fin t.nA) (hget i hi) ▸ a⟩)
        else Sum.inl (Sum.inl x)
    | Sum.inr ⟨i, b⟩ =>
        if hi : i.1 < xs.length then
          Sum.inr ⟨⟨i.1, hi⟩, congrArg GadgetItem.Bsurv (hget i hi) ▸ b⟩
        else Sum.inl (Sum.inl x)
  let hom : prefixGraph items xs.length →g partialGraph xs :=
    { toFun := proj
      map_rel' := by
        intro u v huv
        rcases u with (z₁ | ⟨i₁, a₁⟩) | ⟨i₁, b₁⟩ <;>
        rcases v with (z₂ | ⟨i₂, a₂⟩) | ⟨i₂, b₂⟩
        all_goals try exact False.elim huv
        · rcases huv with ⟨hi₂, hrel⟩
          simp only [proj, dif_pos hi₂, partialGraph]
          exact (item_attach_cast' (hget i₂ hi₂) b₂).trans hrel
        · rcases huv with ⟨hi₂, h, hrel⟩; cases h
          simp only [proj, dif_pos hi₂]
          exact ⟨rfl, (item_adj_cast' (hget i₁ hi₂) a₁ b₂).2 hrel⟩
        · rcases huv with ⟨hi₁, hrel⟩
          simp only [proj, dif_pos hi₁, partialGraph]
          exact (item_attach_cast' (hget i₁ hi₁) b₁).trans hrel
        · rcases huv with ⟨hi₁, h, hrel⟩; cases h
          simp only [proj, dif_pos hi₁]
          exact ⟨rfl, (item_adj_cast' (hget i₁ hi₁) a₂ b₁).2 hrel⟩ }
  have hlen : (w.map hom).length = w.length := SimpleGraph.Walk.length_map _ _
  rw [← hlen]
  exact hsep (w.map hom)

private theorem treeStep_exists {r D L : ℕ} {ε_new : ℚ} (hr : 3 ≤ r) (hD : 6 ≤ D)
    (hL : 1 ≤ L) (hg_pos : 1 ≤ 128 * 4 ^ (r - 3) * capC r)
    (hε0 : 0 < ε_new) (hε1 : ε_new ≤ 1 / 32)
    (hIH : IH r) (hmatch : RandomMatchingProp) (hcol : DistColoringProp) :
    let g := 128 * 4 ^ (r - 3) * capC r
    ∀ (h : ℕ) (hh : h ≤ L) (σ : SchedState) (θ : ℚ), 0 < θ → θ ≤ 1 →
      ∃ σ' : SchedState,
        σ.Msharp ≤ σ'.Msharp ∧
        (∀ (M : ℕ) (items : List (GadgetItem r D L M)),
          Realizes r D L M ε_new items σ → Realizes r D L M ε_new items σ') ∧
        (∀ (M : ℕ), σ'.Msharp ≤ M →
          ∀ (items : List (GadgetItem r D L M)),
            Realizes r D L M ε_new items σ →
            ∀ (layer : ℕ) (pref : Fin (L - h) → ℕ) (Zu : Finset (Fin M)),
              θ * (M : ℚ) ≤ (Zu.card : ℚ) →
              mUsed items + Zu.card ≤ D * M →
              ∃ (added : List (GadgetItem r D L M))
                (subSet : (t : ℕ) → t ≤ h → (Fin t → ℕ) → Finset (Fin M))
                (enterCut : (t : ℕ) → (ht : t < h) → (Fin (t + 1) → ℕ) → ℕ),
                Realizes r D L M ε_new (items ++ added) σ' ∧
                (∀ p0 : Fin 0 → ℕ, subSet 0 (Nat.zero_le h) p0 = Zu) ∧
                (∀ (t : ℕ) (ht : t < h) (a : Fin (t + 1) → ℕ),
                  subSet (t + 1) ht a ⊆ subSet t ht.le (fun i => a i.castSucc)) ∧
                (∀ (t : ℕ) (ht : t < h) (p : Fin t → ℕ) (c₁ c₂ : ℕ), c₁ ≠ c₂ →
                  Disjoint (subSet (t + 1) ht (Fin.snoc p c₁))
                    (subSet (t + 1) ht (Fin.snoc p c₂))) ∧
                mUsed added ≤ Zu.card ∧
                (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ h * (Zu.card : ℚ) ≤ (mUsed added : ℚ) ∧
                (∀ k : Fin added.length,
                  (added.get k).layer = layer ∧
                  (∀ i : Fin (L - h), (added.get k).addr ⟨i.1, by omega⟩ = pref i) ∧
                  (added.get k).slice =
                    subSet h le_rfl (fun i : Fin h => (added.get k).addr ⟨L - h + i.1, by omega⟩)) ∧
                (∀ k₁ k₂ : Fin added.length, k₁ < k₂ →
                  fullLexLt
                    (fun i : Fin h => (added.get k₂).addr ⟨L - h + i.1, by omega⟩)
                    (fun i : Fin h => (added.get k₁).addr ⟨L - h + i.1, by omega⟩)) ∧
                (∀ (t : ℕ) (ht : t < h) (a : Fin (t + 1) → ℕ),
                  (∀ k : Fin added.length,
                    parentLexLt ht a
                      (fun i : Fin h => (added.get k).addr ⟨L - h + i.1, by omega⟩) →
                    k.1 < enterCut t ht a) ∧
                  (∀ tail : List (GadgetItem r D L M),
                    ∀ x ∈ subSet (t + 1) ht a, ∀ y ∈ subSet (t + 1) ht a, x ≠ y →
                      ∀ w : (prefixGraph ((items ++ added) ++ tail)
                        (items.length + enterCut t ht a)).Walk
                          (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)),
                        g < w.length))) := by
  classical
  intro g h
  induction h with
  | zero =>
    intro _ σ θ hθ0 hθ1
    rcases leafStep_exists hr hD hε0 hε1 hIH hmatch σ θ hθ0 hθ1 with
      ⟨σ', hMle, hskip, hact⟩
    refine ⟨σ', hMle, hskip, ?_⟩
    intro M hM items hreal layer pref Zu hZu hm
    let addr0 : Fin L → ℕ := fun i => pref ⟨i.1, by omega⟩
    rcases hact M hM items hreal layer addr0 Zu hZu hm with
      ⟨it, hlay, haddr, hslice, hMα, hreal'⟩
    refine ⟨[it], fun _ _ _ => Zu, fun _ ht => absurd ht (Nat.not_lt_zero _),
      hreal', fun _ => rfl, fun _ ht => absurd ht (Nat.not_lt_zero _),
      fun _ ht => absurd ht (Nat.not_lt_zero _),
      by simp [mUsed, hMα], by simp [mUsed, hMα], ?_, ?_,
      fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    · intro k
      have hklt : k.1 < 1 := k.2
      have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 hklt)
      subst hk0
      exact ⟨hlay, fun i => by simp [haddr, addr0], hslice⟩
    · intro k₁ k₂ hlt; exfalso
      have h1 : k₁.1 < 1 := k₁.2; have h2 : k₂.1 < 1 := k₂.2
      have h12 : k₁.1 < k₂.1 := hlt; omega
  | succ h' ih =>
    intro hh σ θ hθ0 hθ1
    let K : ℕ := σ.Δ ^ (g + 1)
    have hKpos : 1 ≤ K := Nat.one_le_pow _ _ (by have := σ.hΔ; omega)
    let θch : ℚ := θ / (2 * (D : ℚ) * (L : ℚ) * (K : ℚ))
    have hdenom_ge : (2 : ℚ) ≤ 2 * (D : ℚ) * (L : ℚ) * (K : ℚ) := by
      have h1 : 1 ≤ D * L * K := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h1q : (1 : ℚ) ≤ (D : ℚ) * (L : ℚ) * (K : ℚ) := by exact_mod_cast h1
      linarith
    have hθch0 : 0 < θch := div_pos hθ0 (by linarith)
    have hθch1 : θch ≤ 1 := (div_le_self hθ0.le (by linarith)).trans hθ1
    have hchildren : ∀ n : ℕ, n ≤ K →
        ∃ τ : SchedState,
          σ.Msharp ≤ τ.Msharp ∧
          (∀ (M : ℕ) (items : List (GadgetItem r D L M)),
            Realizes r D L M ε_new items σ → Realizes r D L M ε_new items τ) ∧
          (∀ (M : ℕ), τ.Msharp ≤ M →
            ∀ (items : List (GadgetItem r D L M)),
              Realizes r D L M ε_new items σ →
              ∀ (layer : ℕ) (pref : Fin (L - (h' + 1)) → ℕ) (col : Fin K → Finset (Fin M)),
                (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (col c₁) (col c₂)) →
                mUsed items + (∑ c : Fin K, if K - n ≤ c.1 then (col c).card else 0) ≤ D * M →
                ∃ (acc : List (GadgetItem r D L M))
                  (cSub : (c : ℕ) → (t : ℕ) → t ≤ h' → (Fin t → ℕ) → Finset (Fin M))
                  (cCut : (c : ℕ) → (t : ℕ) → t < h' → (Fin (t + 1) → ℕ) → ℕ)
                  (cStart : ℕ → ℕ),
                  Realizes r D L M ε_new (items ++ acc) τ ∧
                  (∀ (c : ℕ) (hc : c < K), K - n ≤ c →
                    (∀ p0 : Fin 0 → ℕ,
                      cSub c 0 (Nat.zero_le h') p0 =
                        if θch * (M : ℚ) ≤ ((col ⟨c, hc⟩).card : ℚ)
                        then col ⟨c, hc⟩ else ∅)) ∧
                  (∀ c : ℕ, ∀ (t : ℕ) (ht : t < h') (a : Fin (t + 1) → ℕ),
                    cSub c (t + 1) ht a ⊆ cSub c t ht.le (fun i => a i.castSucc)) ∧
                  (∀ c : ℕ, ∀ (t : ℕ) (ht : t < h') (p : Fin t → ℕ) (d₁ d₂ : ℕ), d₁ ≠ d₂ →
                    Disjoint (cSub c (t + 1) ht (Fin.snoc p d₁))
                      (cSub c (t + 1) ht (Fin.snoc p d₂))) ∧
                  (∀ c : ℕ, c ≥ K ∨ c < K - n → ∀ t ht a, cSub c t ht a = ∅) ∧
                  mUsed acc ≤ ∑ c : Fin K, (if K - n ≤ c.1 then (col c).card else 0) ∧
                  (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ h' *
                    (∑ c : Fin K,
                      if K - n ≤ c.1 ∧ θch * (M : ℚ) ≤ ((col c).card : ℚ)
                      then ((col c).card : ℚ) else 0) ≤ (mUsed acc : ℚ) ∧
                  (∀ k : Fin acc.length,
                    let c0 := (acc.get k).addr ⟨L - (h' + 1), by omega⟩
                    (acc.get k).layer = layer ∧
                    K - n ≤ c0 ∧ c0 < K ∧
                    (∀ i : Fin (L - (h' + 1)), (acc.get k).addr ⟨i.1, by omega⟩ = pref i) ∧
                    (acc.get k).slice = cSub c0 h' le_rfl
                      (fun i : Fin h' => (acc.get k).addr ⟨L - h' + i.1, by omega⟩)) ∧
                  (∀ k₁ k₂ : Fin acc.length, k₁ < k₂ →
                    fullLexLt
                      (fun i : Fin (h' + 1) =>
                        (acc.get k₂).addr ⟨L - (h' + 1) + i.1, by omega⟩)
                      (fun i : Fin (h' + 1) =>
                        (acc.get k₁).addr ⟨L - (h' + 1) + i.1, by omega⟩)) ∧
                  (∀ c : ℕ, K - n ≤ c → c < K →
                    (∀ (t : ℕ) (ht : t < h') (a : Fin (t + 1) → ℕ),
                      (∀ k : Fin acc.length,
                        (c < (acc.get k).addr ⟨L - (h' + 1), by omega⟩ ∨
                          (c = (acc.get k).addr ⟨L - (h' + 1), by omega⟩ ∧
                            parentLexLt ht a (fun i : Fin h' =>
                              (acc.get k).addr ⟨L - h' + i.1, by omega⟩))) →
                        k.1 < cCut c t ht a) ∧
                      (∀ tail : List (GadgetItem r D L M),
                        ∀ x ∈ cSub c (t + 1) ht a, ∀ y ∈ cSub c (t + 1) ht a, x ≠ y →
                          ∀ w : (prefixGraph ((items ++ acc) ++ tail)
                            (items.length + cCut c t ht a)).Walk
                              (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)),
                            g < w.length)))) := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨σ, le_rfl, fun _ _ h => h, ?_⟩
        intro M _ items hreal layer pref col _ _
        refine ⟨[], fun _ _ _ _ => ∅, fun _ _ _ _ => 0, fun _ => 0,
          by simpa using hreal,
          fun c hc hge => absurd (lt_of_lt_of_le hc hge) (lt_irrefl _),
          fun _ _ _ _ => Set.Subset.refl _,
          fun _ _ _ _ _ _ _ => Finset.disjoint_empty_left _,
          fun _ _ _ _ _ => rfl,
          by simp [mUsed],
          by
            have h0 : (∑ c : Fin K,
                if K - 0 ≤ c.1 ∧ θch * (M : ℚ) ≤ ((col c).card : ℚ)
                then ((col c).card : ℚ) else 0) = 0 :=
              Finset.sum_eq_zero fun c _ => if_neg fun h => by have := c.2; omega
            rw [h0]; simp [mUsed],
          fun k => Fin.elim0 k, fun k => Fin.elim0 k,
          fun c hge hc => absurd (lt_of_lt_of_le hc hge) (lt_irrefl _)⟩
      | succ n' ihn =>
        intro hn
        rcases ihn (by omega) with ⟨τ₀, hM0, hskip0, hrun0⟩
        rcases ih (by omega) τ₀ θch hθch0 hθch1 with ⟨τ₁, hM1, hskip1, hrun1⟩
        refine ⟨τ₁, hM0.trans hM1, fun M it h => hskip1 M it (hskip0 M it h), ?_⟩
        intro M hM items hreal layer pref col hdisj hm_budget
        let cCur : ℕ := K - (n' + 1)
        have hcCur_lt : cCur < K := by omega
        have hsplit_nat : (∑ c : Fin K, if K - (n' + 1) ≤ c.1 then (col c).card else 0) =
            (∑ c : Fin K, if K - n' ≤ c.1 then (col c).card else 0) +
              (col ⟨cCur, hcCur_lt⟩).card := by
          have hterm : ∀ c : Fin K,
              (if K - (n' + 1) ≤ c.1 then (col c).card else 0) =
                (if K - n' ≤ c.1 then (col c).card else 0) +
                  (if c = ⟨cCur, hcCur_lt⟩ then (col c).card else 0) := by
            intro c; simp only [Fin.ext_iff]
            by_cases h1 : K - n' ≤ c.1
            · have h2 : K - (n' + 1) ≤ c.1 := by omega
              have h3 : c.1 ≠ cCur := by omega
              simp [h1, h2, h3]
            · by_cases h3 : c.1 = cCur
              · have h2 : K - (n' + 1) ≤ c.1 := by omega
                rw [if_pos h2, if_neg h1, if_pos h3, zero_add]
              · have h2 : ¬ (K - (n' + 1) ≤ c.1) := by omega
                rw [if_neg h2, if_neg h1, if_neg h3]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have hm0 : mUsed items + (∑ c : Fin K, if K - n' ≤ c.1 then (col c).card else 0) ≤
            D * M := by omega
        rcases hrun0 M (hM1.trans hM) items hreal layer pref col hdisj hm0 with
          ⟨acc₀, cSub₀, cCut₀, cStart₀, hreal₀, hsub0_root, hsub0_mono, hsub0_disj,
           hsub0_out, hm_acc0, hret0, hitems0, hlex0, hsep0⟩
        have hsplit_rat :
            (∑ c : Fin K, if K - (n' + 1) ≤ c.1 ∧ θch * (M : ℚ) ≤ ((col c).card : ℚ)
              then ((col c).card : ℚ) else 0) =
            (∑ c : Fin K, if K - n' ≤ c.1 ∧ θch * (M : ℚ) ≤ ((col c).card : ℚ)
              then ((col c).card : ℚ) else 0) +
              (if θch * (M : ℚ) ≤ ((col ⟨cCur, hcCur_lt⟩).card : ℚ)
                then ((col ⟨cCur, hcCur_lt⟩).card : ℚ) else 0) := by
          have hterm : ∀ c : Fin K,
              (if K - (n' + 1) ≤ c.1 ∧ θch * (M : ℚ) ≤ ((col c).card : ℚ)
                then ((col c).card : ℚ) else 0) =
              (if K - n' ≤ c.1 ∧ θch * (M : ℚ) ≤ ((col c).card : ℚ)
                then ((col c).card : ℚ) else 0) +
              (if c = ⟨cCur, hcCur_lt⟩ then
                (if θch * (M : ℚ) ≤ ((col c).card : ℚ) then ((col c).card : ℚ) else 0)
               else 0) := by
            intro c; simp only [Fin.ext_iff]
            by_cases hact : θch * (M : ℚ) ≤ ((col c).card : ℚ)
            · by_cases h1 : K - n' ≤ c.1
              · have h2 : K - (n' + 1) ≤ c.1 := by omega
                have h3 : c.1 ≠ cCur := by omega
                simp [hact, h1, h2, h3]
              · by_cases h3 : c.1 = cCur
                · have h2 : K - (n' + 1) ≤ c.1 := by omega
                  rw [if_pos ⟨h2, hact⟩, if_neg fun h => h1 h.1, if_pos h3, if_pos hact, zero_add]
                · have h2 : ¬ (K - (n' + 1) ≤ c.1) := by omega
                  rw [if_neg fun h => h2 h.1, if_neg fun h => h1 h.1, if_neg h3, add_zero]
            · simp [hact]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        by_cases hact : θch * (M : ℚ) ≤ ((col ⟨cCur, hcCur_lt⟩).card : ℚ)
        · -- Active child cCur
          let pref' : Fin (L - h') → ℕ := fun i =>
            if hi : i.1 < L - (h' + 1) then pref ⟨i.1, hi⟩ else cCur
          have hm1 : mUsed (items ++ acc₀) + (col ⟨cCur, hcCur_lt⟩).card ≤ D * M := by
            simp only [mUsed, List.map_append, List.sum_append] at *; omega
          rcases hrun1 M hM (items ++ acc₀) hreal₀ layer pref' (col ⟨cCur, hcCur_lt⟩) hact hm1
            with ⟨add₁, sub₁, cut₁, hreal₁, h1_root, h1_mono, h1_disj, hm_add1, hret1,
                  hitems1, hlex1, hsep1⟩
          let acc := acc₀ ++ add₁
          let cSub : (c : ℕ) → (t : ℕ) → t ≤ h' → (Fin t → ℕ) → Finset (Fin M) :=
            fun c t ht a => if c = cCur then sub₁ t ht a else cSub₀ c t ht a
          let cCut : (c : ℕ) → (t : ℕ) → t < h' → (Fin (t + 1) → ℕ) → ℕ :=
            fun c t ht a => if c = cCur then acc₀.length + cut₁ t ht a else cCut₀ c t ht a
          let cStart : ℕ → ℕ := fun c => if c = cCur then acc₀.length else cStart₀ c
          have hlen_acc : acc.length = acc₀.length + add₁.length := List.length_append
          have hget_left : ∀ (k : Fin acc.length) (hk : k.1 < acc₀.length),
              acc.get k = acc₀.get ⟨k.1, hk⟩ := fun k hk => by
            simp [acc, List.get_eq_getElem, List.getElem_append_left hk]
          have hget_right : ∀ (k : Fin acc.length) (hk : ¬ k.1 < acc₀.length),
              acc.get k = add₁.get ⟨k.1 - acc₀.length, by have := k.2; omega⟩ :=
            fun k hk => by
              simp [acc, List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt hk)]
          have hright_c : ∀ k : Fin add₁.length,
              (add₁.get k).addr ⟨L - (h' + 1), by omega⟩ = cCur := by
            intro k
            have := (hitems1 k).2.1 ⟨L - (h' + 1), by omega⟩
            simpa [pref'] using this
          have hleft_c : ∀ k : Fin acc₀.length,
              cCur < (acc₀.get k).addr ⟨L - (h' + 1), by omega⟩ := by
            intro k; have := (hitems0 k).2.1; omega
          refine ⟨acc, cSub, cCut, cStart, by simpa [acc, List.append_assoc] using hreal₁,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c hc hge p0
            by_cases heq : c = cCur
            · subst heq; simp [cSub, h1_root, hact]
            · simp [cSub, heq, hsub0_root c hc (by omega)]
          · intro c t ht a
            by_cases heq : c = cCur <;> simp [cSub, heq, h1_mono, hsub0_mono]
          · intro c t ht p d₁ d₂ hne
            by_cases heq : c = cCur <;> simp [cSub, heq, h1_disj, hsub0_disj, hne]
          · intro c hout t ht a
            have hne : c ≠ cCur := by omega
            simp [cSub, hne, hsub0_out c (by omega)]
          · have : mUsed acc = mUsed acc₀ + mUsed add₁ := by
              simp [acc, mUsed]
            omega
          · have hm_eq : (mUsed acc : ℚ) = (mUsed acc₀ : ℚ) + (mUsed add₁ : ℚ) := by
              simp [acc, mUsed]
            rw [hsplit_rat, if_pos hact, mul_add, hm_eq]
            linarith
          · intro k
            by_cases hk : k.1 < acc₀.length
            · rw [hget_left k hk]
              rcases hitems0 ⟨k.1, hk⟩ with ⟨hl, hge, hlt, hp, hsl⟩
              have hne : (acc₀.get ⟨k.1, hk⟩).addr ⟨L - (h' + 1), by omega⟩ ≠ cCur := by omega
              refine ⟨hl, by omega, hlt, hp, ?_⟩
              dsimp only [cSub]; rw [if_neg hne]; exact hsl
            · rw [hget_right k hk]
              set k' : Fin add₁.length := ⟨k.1 - acc₀.length, by have := k.2; omega⟩
              rcases hitems1 k' with ⟨hl, hp, hsl⟩
              have hc0 : (add₁.get k').addr ⟨L - (h' + 1), by omega⟩ = cCur := hright_c k'
              refine ⟨hl, by omega, by omega, fun i => ?_, ?_⟩
              · have := hp ⟨i.1, by omega⟩
                simpa [pref', i.2] using this
              · dsimp only [cSub]; rw [if_pos hc0]; exact hsl
          · intro k₁ k₂ hlt
            by_cases hk₁ : k₁.1 < acc₀.length
            · by_cases hk₂ : k₂.1 < acc₀.length
              · rw [hget_left k₁ hk₁, hget_left k₂ hk₂]
                exact hlex0 ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩ hlt
              · rw [hget_left k₁ hk₁, hget_right k₂ hk₂]
                refine ⟨⟨0, by omega⟩, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
                simp only [Nat.add_zero]
                rw [hright_c]
                exact hleft_c ⟨k₁.1, hk₁⟩
            · have hk₂ : ¬ k₂.1 < acc₀.length := by omega
              rw [hget_right k₁ hk₁, hget_right k₂ hk₂]
              set k₁' : Fin add₁.length := ⟨k₁.1 - acc₀.length, by have := k₁.2; omega⟩
              set k₂' : Fin add₁.length := ⟨k₂.1 - acc₀.length, by have := k₂.2; omega⟩
              rcases hlex1 k₁' k₂' (Fin.mk_lt_mk.2 (by have : k₁.1 < k₂.1 := hlt; omega)) with
                ⟨j, hprev, hjlt⟩
              refine ⟨⟨j.1 + 1, by omega⟩, fun i hi => ?_, ?_⟩
              · by_cases hi0 : i.1 = 0
                · have hiz : i = ⟨0, by omega⟩ := Fin.ext hi0
                  rw [hiz]; dsimp only; simp only [Nat.add_zero]; rw [hright_c, hright_c]
                · have hilt : (⟨i.1 - 1, by omega⟩ : Fin h') < j :=
                    Fin.mk_lt_mk.2 (by have : i.1 < j.1 + 1 := hi; omega)
                  have hprev' := hprev ⟨i.1 - 1, by omega⟩ hilt
                  have he1 : L - (h' + 1) + i.1 = L - h' + (i.1 - 1) := by omega
                  simpa only [he1] using hprev'
              · have he1 : L - (h' + 1) + (j.1 + 1) = L - h' + j.1 := by omega
                simpa only [he1] using hjlt
          · intro c hge hc
            by_cases heq : c = cCur
            · subst heq
              intro t ht a
              rcases hsep1 t ht a with ⟨hcut1, hwalk1⟩
              refine ⟨?_, ?_⟩
              · intro k hcond; simp only [cCut, if_true]
                by_cases hk : k.1 < acc₀.length
                · omega
                · rw [hget_right k hk] at hcond
                  set k' : Fin add₁.length := ⟨k.1 - acc₀.length, by have := k.2; omega⟩
                  have hc0 := hright_c k'
                  rcases hcond with hlt | ⟨_, hpl⟩
                  · omega
                  · have hkc : k.1 - acc₀.length < cut₁ t ht a := hcut1 k' hpl
                    omega
              · intro tail x hx y hy hne w
                simp only [cSub, if_true] at hx hy
                have hassoc : (items ++ acc) ++ tail = ((items ++ acc₀) ++ add₁) ++ tail := by
                  simp [acc, List.append_assoc]
                have hadd : items.length + cCut cCur t ht a =
                    (items ++ acc₀).length + cut₁ t ht a := by
                  simp [cCut, Nat.add_assoc]
                exact prefixGraph_walk_congr hassoc hadd (hwalk1 tail x hx y hy hne) w
            · intro t ht a
              rcases hsep0 c (by omega) hc t ht a with ⟨hcut0, hwalk0⟩
              refine ⟨?_, ?_⟩
              · intro k hcond; simp only [cCut, if_neg heq]
                by_cases hk : k.1 < acc₀.length
                · rw [hget_left k hk] at hcond; exact hcut0 ⟨k.1, hk⟩ hcond
                · rw [hget_right k hk, hright_c] at hcond
                  rcases hcond with h | ⟨h, _⟩ <;> omega
              · intro tail x hx y hy hne w
                simp only [cSub, if_neg heq] at hx hy
                have hassoc : (items ++ acc) ++ tail = (items ++ acc₀) ++ (add₁ ++ tail) := by
                  simp [acc, List.append_assoc]
                have hadd : items.length + cCut c t ht a = items.length + cCut₀ c t ht a := by
                  simp [cCut, heq]
                exact prefixGraph_walk_congr hassoc hadd (hwalk0 (add₁ ++ tail) x hx y hy hne) w
        · -- Skipped child cCur
          have hreal₁ : Realizes r D L M ε_new (items ++ acc₀) τ₁ :=
            hskip1 M (items ++ acc₀) hreal₀
          let cCut : (c : ℕ) → (t : ℕ) → t < h' → (Fin (t + 1) → ℕ) → ℕ :=
            fun c t ht a => if c = cCur then acc₀.length else cCut₀ c t ht a
          let cStart : ℕ → ℕ := cStart₀
          refine ⟨acc₀, cSub₀, cCut, cStart, hreal₁, ?_, hsub0_mono, hsub0_disj, ?_,
            by omega, ?_, ?_, hlex0, ?_⟩
          · intro c hc hge p0
            by_cases heq : c = cCur
            · subst heq; simp [hact, hsub0_out cCur (by omega)]
            · exact hsub0_root c hc (by omega) p0
          · intro c hout t ht a
            exact hsub0_out c (by omega) t ht a
          · rw [hsplit_rat, if_neg hact, add_zero]; exact hret0
          · intro k
            rcases hitems0 k with ⟨hl, hge, hlt, hp, hsl⟩
            exact ⟨hl, by omega, hlt, hp, hsl⟩
          · intro c hge hc t ht a
            by_cases heq : c = cCur
            · subst heq
              have hemp : cSub₀ cCur (t + 1) ht a = ∅ := hsub0_out cCur (by omega) _ _ _
              exact ⟨fun k _ => by simp [cCut, k.2], fun _ x hx => by simp [hemp] at hx⟩
            · rcases hsep0 c (by omega) hc t ht a with ⟨hc0, hw0⟩
              exact ⟨fun k hk => by simpa [cCut, if_neg heq] using hc0 k hk,
                fun tail x hx y hy hne w =>
                  prefixGraph_walk_congr rfl (by simp [cCut, heq]) (hw0 tail x hx y hy hne) w⟩
    rcases hchildren K le_rfl with ⟨σ', hMle, hskip, hrunK⟩
    refine ⟨σ', hMle, hskip, ?_⟩
    intro M hM items hreal layer pref Zu hZu hm
    let embZ : Fin M ↪ PartialVert items :=
      ⟨fun z => Sum.inl (Sum.inl z), fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
    rcases hcol (partialGraph items) σ.Δ g σ.hΔ hg_pos hreal.2.1 (Zu.map embZ) with
      ⟨colRaw, hcolDisj, hcolUnion, hcolDist⟩
    let col : Fin K → Finset (Fin M) := fun c => Zu.filter fun z => embZ z ∈ colRaw c
    have hdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (col c₁) (col c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [col, Finset.mem_filter] at hz1 hz2
      exact Finset.disjoint_left.1 (hcolDisj c₁ c₂ hne) hz1.2 hz2.2
    have hpart : Finset.univ.biUnion col = Zu := by
      ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, col, Finset.mem_filter]
      constructor
      · rintro ⟨_, hz, _⟩; exact hz
      · intro hz
        have : embZ z ∈ Finset.univ.biUnion colRaw := by
          rw [hcolUnion]; exact Finset.mem_map_of_mem embZ hz
        rcases Finset.mem_biUnion.1 this with ⟨c, _, hzc⟩
        exact ⟨c, hz, hzc⟩
    have hsum_col : (∑ c : Fin K, (col c).card) = Zu.card := by
      rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne => hdisj c₁ c₂ hne), hpart]
    have hm_budget : mUsed items + (∑ c : Fin K, if K - K ≤ c.1 then (col c).card else 0) ≤
        D * M := by
      simp only [Nat.sub_self, Nat.zero_le, if_true, hsum_col]; exact hm
    rcases hrunK M hM items hreal layer pref col hdisj hm_budget with
      ⟨acc, cSub, cCut, cStart, hreal', hsub_root, hsub_mono, hsub_disj, hsub_out,
       hm_acc, hret, hitems, hlex, hsep⟩
    let subSet : (t : ℕ) → t ≤ h' + 1 → (Fin t → ℕ) → Finset (Fin M)
      | 0, _, _ => Zu
      | t + 1, ht, a =>
          cSub (a 0) t (Nat.le_of_succ_le_succ ht) (fun i => a i.succ)
    let enterCut : (t : ℕ) → (ht : t < h' + 1) → (Fin (t + 1) → ℕ) → ℕ
      | 0, _, _ => 0
      | t + 1, ht, a =>
          if a 0 < K then cCut (a 0) t (Nat.lt_of_succ_lt_succ ht) (fun i => a i.succ) else 0
    refine ⟨acc, subSet, enterCut, hreal', fun _ => rfl, ?_, ?_, ?_, ?_, ?_, hlex, ?_⟩
    · -- Monotonicity
      intro t ht a
      cases t with
      | zero =>
        simp only [subSet]
        by_cases ha : a 0 < K
        · rw [hsub_root (a 0) ha (by omega)]
          split_ifs
          · exact Finset.filter_subset _ _
          · exact Finset.empty_subset _
        · rw [hsub_out (a 0) (Or.inl (by omega))]; exact Finset.empty_subset _
      | succ t' =>
        exact hsub_mono (a 0) t' (Nat.lt_of_succ_lt_succ ht) (fun i => a i.succ)
    · -- Sibling disjointness
      intro t ht p d₁ d₂ hne
      cases t with
      | zero =>
        simp only [subSet]
        have hsub_col : ∀ d : ℕ, cSub d 0 (Nat.zero_le h') (fun i => Fin.elim0 i) ⊆
            if hd : d < K then col ⟨d, hd⟩ else ∅ := by
          intro d
          by_cases hd : d < K
          · rw [dif_pos hd, hsub_root d hd (by omega)]
            split_ifs <;> simp
          · rw [dif_neg hd, hsub_out d (Or.inl (by omega))]
        have h0eq : ∀ d, (Fin.snoc p d : Fin 1 → ℕ) 0 = d := fun _ => by simp [Fin.snoc]
        rw [h0eq d₁, h0eq d₂]
        have heq_f : ∀ d, (fun i : Fin 0 => (Fin.snoc p d : Fin 1 → ℕ) i.succ) =
            (fun i => Fin.elim0 i) := fun _ => funext fun i => Fin.elim0 i
        rw [heq_f d₁, heq_f d₂]
        refine Finset.disjoint_of_subset_left (hsub_col d₁)
          (Finset.disjoint_of_subset_right (hsub_col d₂) ?_)
        by_cases h1 : d₁ < K <;> by_cases h2 : d₂ < K
        · rw [dif_pos h1, dif_pos h2]
          exact hdisj ⟨d₁, h1⟩ ⟨d₂, h2⟩ (fun h => hne (congrArg Fin.val h))
        · simp [h2]
        · simp [h1]
        · simp [h1]
      | succ t' =>
        simp only [subSet]
        have h0 : ∀ d, (Fin.snoc p d : Fin (t' + 2) → ℕ) 0 = p 0 := fun _ => by
          simp [Fin.snoc]
        have htail : ∀ d : ℕ, (fun i : Fin (t' + 1) => (Fin.snoc p d : Fin (t' + 2) → ℕ) i.succ) =
            (Fin.snoc (fun i : Fin t' => p i.succ) d : Fin (t' + 1) → ℕ) := fun d => by
          funext i
          by_cases hi : i.1 < t'
          · have hi1 : i.1 + 1 < t' + 1 := by omega
            have hL1 : (Fin.snoc p d : Fin (t' + 2) → ℕ) i.succ = p ⟨i.1 + 1, hi1⟩ := by
              simp [Fin.snoc, hi1]; rfl
            have hR1 : (Fin.snoc (fun j : Fin t' => p j.succ) d : Fin (t' + 1) → ℕ) i =
                p (⟨i.1, hi⟩ : Fin t').succ := by
              simp [Fin.snoc, hi]; rfl
            exact hL1.trans hR1.symm
          · have hieq : i = Fin.last t' := Fin.ext (by dsimp [Fin.last]; omega)
            subst hieq
            have his : (Fin.last t').succ = Fin.last (t' + 1) := Fin.ext rfl
            rw [his, Fin.snoc_last, Fin.snoc_last]
        rw [h0 d₁, h0 d₂, htail d₁, htail d₂]
        exact hsub_disj (p 0) t' (Nat.lt_of_succ_lt_succ ht) _ d₁ d₂ hne
    · -- mUsed acc ≤ Zu.card
      simpa only [Nat.sub_self, Nat.zero_le, if_true, hsum_col] using hm_acc
    · -- Retention ≥ (1 - 1/(2DL))^(h'+1) * Zu.card
      have hdisc : (∑ c : Fin K, if ¬ (θch * (M : ℚ) ≤ ((col c).card : ℚ))
          then ((col c).card : ℚ) else 0) ≤ (Zu.card : ℚ) / (2 * (D : ℚ) * (L : ℚ)) := by
        calc (∑ c : Fin K, if ¬ (θch * (M : ℚ) ≤ ((col c).card : ℚ))
              then ((col c).card : ℚ) else 0)
            ≤ ∑ _ : Fin K, θch * (M : ℚ) := by
              refine Finset.sum_le_sum fun c _ => ?_
              by_cases hc : θch * (M : ℚ) ≤ ((col c).card : ℚ)
              · rw [if_neg (not_not.2 hc)]; exact mul_nonneg hθch0.le (Nat.cast_nonneg _)
              · rw [if_pos hc]; linarith
          _ = (K : ℚ) * (θch * (M : ℚ)) := by simp
          _ = θ * (M : ℚ) / (2 * (D : ℚ) * (L : ℚ)) := by
              have hKne : (K : ℚ) ≠ 0 := by positivity
              simp only [θch]; field_simp
          _ ≤ (Zu.card : ℚ) / (2 * (D : ℚ) * (L : ℚ)) :=
              div_le_div_of_nonneg_right hZu (by positivity)
      have hkept : (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) * (Zu.card : ℚ) ≤
          ∑ c : Fin K, if K - K ≤ c.1 ∧ θch * (M : ℚ) ≤ ((col c).card : ℚ)
            then ((col c).card : ℚ) else 0 := by
        have htot : (Zu.card : ℚ) =
            (∑ c : Fin K, if θch * (M : ℚ) ≤ ((col c).card : ℚ)
              then ((col c).card : ℚ) else 0) +
            (∑ c : Fin K, if ¬ (θch * (M : ℚ) ≤ ((col c).card : ℚ))
              then ((col c).card : ℚ) else 0) := by
          rw [← Finset.sum_add_distrib]
          have : (Zu.card : ℚ) = ∑ c : Fin K, ((col c).card : ℚ) := by
            exact_mod_cast hsum_col.symm
          rw [this]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases h : θch * (M : ℚ) ≤ ((col c).card : ℚ) <;> simp [h]
        simp only [Nat.sub_self, Nat.zero_le, true_and]
        have : (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) * (Zu.card : ℚ) =
            (Zu.card : ℚ) - (Zu.card : ℚ) / (2 * (D : ℚ) * (L : ℚ)) := by ring
        linarith
      have hfac_nn : 0 ≤ (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ h' := by
        refine pow_nonneg ?_ _
        have h1 : (1 : ℚ) ≤ 2 * (D : ℚ) * (L : ℚ) := by
          have h1n : 1 ≤ 2 * D * L := Nat.one_le_iff_ne_zero.2 (by positivity)
          exact_mod_cast h1n
        have h2 : 1 / (2 * (D : ℚ) * (L : ℚ)) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      calc (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ (h' + 1) * (Zu.card : ℚ)
          = (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ h' *
              ((1 - 1 / (2 * (D : ℚ) * (L : ℚ))) * (Zu.card : ℚ)) := by rw [pow_succ]; ring
        _ ≤ (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ h' *
              (∑ c : Fin K, if K - K ≤ c.1 ∧ θch * (M : ℚ) ≤ ((col c).card : ℚ)
                then ((col c).card : ℚ) else 0) :=
            mul_le_mul_of_nonneg_left hkept hfac_nn
        _ ≤ (mUsed acc : ℚ) := hret
    · -- Item metadata
      intro k
      rcases hitems k with ⟨hl, _, _, hp, hsl⟩
      refine ⟨hl, hp, ?_⟩
      dsimp only [subSet]
      have harg : (fun i : Fin h' => (acc.get k).addr ⟨L - (h' + 1) + i.succ.1, by omega⟩) =
          (fun i : Fin h' => (acc.get k).addr ⟨L - h' + i.1, by omega⟩) := by
        funext i; congr 1; exact Fin.ext (by simp; omega)
      have hc0 : (acc.get k).addr ⟨L - (h' + 1) + (0 : Fin (h' + 1)).1, by omega⟩ =
          (acc.get k).addr ⟨L - (h' + 1), by omega⟩ := by
        congr 1
      rw [hc0, harg]; exact hsl
    · -- Parent-entry cuts and walk separation
      intro t ht a
      cases t with
      | zero =>
        refine ⟨fun _ ⟨j, _⟩ => Fin.elim0 j, ?_⟩
        intro tail x hx y hy hne w
        simp only [subSet] at hx hy
        by_cases ha : a 0 < K
        · rw [hsub_root (a 0) ha (by omega)] at hx hy
          split_ifs at hx hy with hact
          · simp only [col, Finset.mem_filter] at hx hy
            have hcol_xy : ∀ w0 : (partialGraph items).Walk
                (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)), g < w0.length :=
              hcolDist ⟨a 0, ha⟩ (embZ x) hx.2 (embZ y) hy.2
                (fun h => hne (embZ.injective h))
            exact prefixGraph_walk_congr (by simp [List.append_assoc])
              (by simp [enterCut]) (prefixGraph_walk_gt items (acc ++ tail) hcol_xy) w
          · simp at hx
        · rw [hsub_out (a 0) (Or.inl (by omega))] at hx; simp at hx
      | succ t' =>
        by_cases ha : a 0 < K
        · rcases hsep (a 0) (by omega) ha t' (Nat.lt_of_succ_lt_succ ht)
            (fun i => a i.succ) with ⟨hcut, hwalk⟩
          refine ⟨?_, ?_⟩
          · intro k ⟨j, hprev, hjlt⟩
            simp only [enterCut, if_pos ha]
            refine hcut k ?_
            by_cases hj0 : j.1 = 0
            · have hjez : j = 0 := Fin.ext hj0; subst hjez
              exact Or.inl (by simpa using hjlt)
            · refine Or.inr ⟨?_, ⟨⟨j.1 - 1, by omega⟩, fun i hi => ?_, ?_⟩⟩
              · have := hprev 0 (Fin.pos_iff_ne_zero.2 (fun h => hj0 (congrArg Fin.val h)))
                simpa using this
              · have hilt : i.succ < j := Fin.mk_lt_mk.2 (by
                  have : i.1 < j.1 - 1 := hi; omega)
                have hpi := hprev i.succ hilt
                change a i.succ.castSucc =
                  (acc.get k).addr ⟨L - (h' + 1) + (i.1 + 1), by omega⟩ at hpi
                have h1 : a i.castSucc.succ = a i.succ.castSucc :=
                  congrArg a (Fin.ext (by simp))
                have h2 : (acc.get k).addr ⟨L - (h' + 1) + (i.1 + 1), by omega⟩ =
                    (acc.get k).addr ⟨L - h' + i.1, by omega⟩ :=
                  congrArg (acc.get k).addr (Fin.ext (by dsimp; omega))
                exact h1.trans (hpi.trans h2)
              · change a j.castSucc < (acc.get k).addr ⟨L - (h' + 1) + j.1, by omega⟩ at hjlt
                have h1 : a (⟨j.1 - 1, by omega⟩ : Fin t').castSucc.succ = a j.castSucc :=
                  congrArg a (Fin.ext (by simp; omega))
                have h2 : (acc.get k).addr ⟨L - (h' + 1) + j.1, by omega⟩ =
                    (acc.get k).addr ⟨L - h' + (j.1 - 1), by omega⟩ :=
                  congrArg (acc.get k).addr (Fin.ext (by dsimp; omega))
                change a (⟨j.1 - 1, by omega⟩ : Fin t').castSucc.succ <
                  (acc.get k).addr ⟨L - h' + (j.1 - 1), by omega⟩
                rw [h1, ← h2]; exact hjlt
          · intro tail x hx y hy hne w
            exact prefixGraph_walk_congr rfl (by simp [enterCut, ha])
              (hwalk tail x hx y hy hne) w
        · refine ⟨?_, ?_⟩
          · intro k ⟨j, hprev, hjlt⟩
            exfalso
            have hkK : (acc.get k).addr ⟨L - (h' + 1), by omega⟩ < K := (hitems k).2.2.1
            by_cases hj0 : j.1 = 0
            · have hjez : j = 0 := Fin.ext hj0; subst hjez
              have : a 0 < (acc.get k).addr ⟨L - (h' + 1), by omega⟩ := by simpa using hjlt
              omega
            · have h0 := hprev 0 (Fin.pos_iff_ne_zero.2 (fun h => hj0 (congrArg Fin.val h)))
              have : a 0 = (acc.get k).addr ⟨L - (h' + 1), by omega⟩ := by simpa using h0
              omega
          · intro _ x hx
            simp only [subSet] at hx
            rw [hsub_out (a 0) (Or.inl (by omega))] at hx
            simp at hx

private theorem fullLexLt_irrefl {L : ℕ} (α : Fin L → ℕ) : ¬ fullLexLt α α := by
  rintro ⟨j, _, hj⟩; exact lt_irrefl _ hj

private theorem fullLexLt_asymm {L : ℕ} {α β : Fin L → ℕ}
    (h1 : fullLexLt α β) (h2 : fullLexLt β α) : False := by
  rcases h1 with ⟨j₁, hp₁, hl₁⟩
  rcases h2 with ⟨j₂, hp₂, hl₂⟩
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · have := hp₂ j₁ h; omega
  · omega
  · have := hp₁ j₂ h; omega

private def LayerWitness {r D L M : ℕ} (g : ℕ) (items : List (GadgetItem r D L M))
    (k : Fin items.length) : Prop :=
  ∃ (cut0 : ℕ) (subSet : (m : ℕ) → m ≤ L → (Fin m → ℕ) → Finset (Fin M))
    (layerSet : Finset (Fin items.length)),
    k ∈ layerSet ∧
    (∀ idx : Fin items.length, idx < k →
      idx.1 < cut0 ∨ (idx ∈ layerSet ∧ fullLexLt (items.get k).addr (items.get idx).addr)) ∧
    (∀ p0 : Fin 0 → ℕ, subSet 0 (Nat.zero_le L) p0 = Finset.univ) ∧
    (∀ (m : ℕ) (hm : m < L) (a : Fin (m + 1) → ℕ),
      subSet (m + 1) hm a ⊆ subSet m hm.le (fun i => a i.castSucc)) ∧
    (∀ (m : ℕ) (hm : m < L) (p : Fin m → ℕ) (c₁ c₂ : ℕ), c₁ ≠ c₂ →
      Disjoint (subSet (m + 1) hm (Fin.snoc p c₁)) (subSet (m + 1) hm (Fin.snoc p c₂))) ∧
    (∀ idx ∈ layerSet, (items.get idx).slice = subSet L le_rfl (items.get idx).addr) ∧
    (∀ idx₁ ∈ layerSet, ∀ idx₂ ∈ layerSet,
      (items.get idx₁).addr = (items.get idx₂).addr → idx₁ = idx₂) ∧
    (∀ (m : ℕ) (hm : m < L) (a : Fin (m + 1) → ℕ),
      ∃ ecut : ℕ, cut0 ≤ ecut ∧
        (∀ idx ∈ layerSet, parentLexLt hm a (items.get idx).addr → idx.1 < ecut) ∧
        (∀ tail : List (GadgetItem r D L M),
          ∀ x ∈ subSet (m + 1) hm a, ∀ y ∈ subSet (m + 1) hm a, x ≠ y →
            ∀ w : (prefixGraph (items ++ tail) ecut).Walk
              (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)),
              g < w.length))

private theorem layerWitness_append_left {r D L M g : ℕ}
    (items added : List (GadgetItem r D L M)) (k : Fin items.length)
    (hw : LayerWitness g items k) :
    LayerWitness g (items ++ added)
      ⟨k.1, by rw [List.length_append]; exact Nat.lt_of_lt_of_le k.2 (Nat.le_add_right _ _)⟩ := by
  classical
  rcases hw with ⟨cut0, subSet, layerSet, hk, hpred, hroot, hmono, hdisj, hslice, hinj, hcut⟩
  let emb : Fin items.length ↪ Fin (items ++ added).length :=
    ⟨fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩,
     fun i₁ i₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hget : ∀ i : Fin items.length, (items ++ added).get (emb i) = items.get i := fun i => by
    change (items ++ added)[i.1] = items[i.1]; exact List.getElem_append_left i.2
  refine ⟨cut0, subSet, layerSet.map emb, Finset.mem_map_of_mem emb hk, ?_, hroot, hmono,
    hdisj, ?_, ?_, ?_⟩
  · intro idx hlt
    have hidx_lt : idx.1 < items.length := Nat.lt_trans hlt k.2
    let idx0 : Fin items.length := ⟨idx.1, hidx_lt⟩
    have hidx_eq : emb idx0 = idx := Fin.ext rfl
    rcases hpred idx0 hlt with hc | ⟨hmem, hlex⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hidx_eq ▸ Finset.mem_map_of_mem emb hmem, ?_⟩
      change fullLexLt ((items ++ added).get (emb k)).addr ((items ++ added).get (emb idx0)).addr
      rw [hget k, hget idx0]; exact hlex
  · intro idx hmem
    rcases Finset.mem_map.1 hmem with ⟨i, hi, rfl⟩
    rw [hget i]; exact hslice i hi
  · intro idx₁ hm₁ idx₂ hm₂ heq
    rcases Finset.mem_map.1 hm₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.1 hm₂ with ⟨i₂, hi₂, rfl⟩
    rw [hget i₁, hget i₂] at heq
    exact congrArg emb (hinj i₁ hi₁ i₂ hi₂ heq)
  · intro m hm a
    rcases hcut m hm a with ⟨ecut, hle, hec, hwalk⟩
    refine ⟨ecut, hle, ?_, ?_⟩
    · intro idx hmem hpl
      rcases Finset.mem_map.1 hmem with ⟨i, hi, rfl⟩
      rw [hget i] at hpl
      exact hec i hi hpl
    · intro tail x hx y hy hne w
      exact prefixGraph_walk_congr (by simp [List.append_assoc]) rfl
        (hwalk (added ++ tail) x hx y hy hne) w

private theorem hasPathBound_equiv {A₁ B₁ A₂ B₂ : Type}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]
    (G : SimpleGraph (A₁ ⊕ B₁)) (eA : A₂ ≃ A₁) (eB : B₂ ≃ B₁) {r : ℕ}
    (hG : HasPathBound G r) :
    HasPathBound (G.comap (eA.toEmbedding.sumMap eB.toEmbedding)) r := by
  classical
  let e : A₂ ⊕ B₂ ≃ A₁ ⊕ B₁ := eA.sumCongr eB
  have he_eq : (eA.toEmbedding.sumMap eB.toEmbedding : A₂ ⊕ B₂ → A₁ ⊕ B₁) = e := by
    funext u; cases u <;> rfl
  intro p S₀ B₀ ⟨F, hFG, hsupp, hdegA, hdegB, hsum, hp0, hp1⟩
  let F' : SimpleGraph (A₁ ⊕ B₁) := F.comap e.symm.toEmbedding
  let isoF : F ≃g F' :=
    { toEquiv := e
      map_rel_iff' := by intro x y; simp [F'] }
  have hmem : ∀ u : A₂ ⊕ B₂,
      e u ∈ sumFinset (S₀.map eA.toEmbedding) (B₀.map eB.toEmbedding) ↔
      u ∈ sumFinset S₀ B₀ := by
    intro u; cases u <;> simp [e, sumFinset]
  have hsys : HasSpanningSystem G p (S₀.map eA.toEmbedding) (B₀.map eB.toEmbedding) := by
    refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      have h := hFG huv
      change G.Adj (e (e.symm u)) (e (e.symm v)) at h
      simpa only [Equiv.apply_symm_apply] using h
    · intro u v huv
      rcases hsupp _ _ huv with ⟨h1, h2⟩
      exact ⟨by simpa [e] using (hmem (e.symm u)).2 h1,
             by simpa [e] using (hmem (e.symm v)).2 h2⟩
    · intro a ha
      rcases Finset.mem_map.1 ha with ⟨a₀, ha₀, rfl⟩
      exact (isoF.degree_eq (Sum.inl a₀)).trans (hdegA a₀ ha₀)
    · intro b hb
      rcases Finset.mem_map.1 hb with ⟨b₀, hb₀, rfl⟩
      exact (isoF.degree_eq (Sum.inr b₀)).trans_le (hdegB b₀ hb₀)
    · rw [Finset.sum_map, ← hsum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have := isoF.degree_eq (Sum.inr b)
      change 2 - F'.degree (isoF (Sum.inr b)) = 2 - F.degree (Sum.inr b)
      rw [this]
    · intro hp
      rcases hp0 hp with ⟨hne, hconn⟩
      refine ⟨hne.map, ?_⟩
      let isoInd : F.induce (sumFinset S₀ B₀ : Set (A₂ ⊕ B₂)) ≃g
          F'.induce (sumFinset (S₀.map eA.toEmbedding) (B₀.map eB.toEmbedding) : Set (A₁ ⊕ B₁)) :=
        { toEquiv :=
            { toFun := fun x => ⟨e x.1, Finset.mem_coe.2 ((hmem x.1).2 x.2)⟩
              invFun := fun y => ⟨e.symm y.1,
                Finset.mem_coe.2 ((hmem (e.symm y.1)).1 (by simp))⟩
              left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
          map_rel_iff' := by intro x y; simp [F'] }
      exact isoInd.connected_iff.1 hconn
    · intro hp u c hc
      let c0 : F.Walk (isoF.symm u) (isoF.symm u) := c.map isoF.symm.toHom
      have hc0 : c0.IsCycle :=
        (SimpleGraph.Walk.isCycle_map_iff_of_injective isoF.symm.injective).2 hc
      exact hp1 hp c0 hc0
  have hres := hG p (S₀.map eA.toEmbedding) (B₀.map eB.toEmbedding) hsys
  have hbe : bipEdgeCount (G.comap (eA.toEmbedding.sumMap eB.toEmbedding)) S₀ B₀ =
      bipEdgeCount G (S₀.map eA.toEmbedding) (B₀.map eB.toEmbedding) := by
    unfold bipEdgeCount
    refine Finset.card_bij (fun ab _ => (eA ab.1, eB ab.2)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, SimpleGraph.comap_adj] at h ⊢
      exact ⟨⟨Finset.mem_map_of_mem _ h.1.1, Finset.mem_map_of_mem _ h.1.2⟩, h.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (eA.injective h.1) (eB.injective h.2)
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at h
      rcases h with ⟨⟨⟨a₀, ha₀, rfl⟩, ⟨b₀, hb₀, rfl⟩⟩, hadj⟩
      exact ⟨(a₀, b₀), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha₀, hb₀⟩, hadj⟩, rfl⟩
  rw [Finset.card_map] at hres
  rwa [hbe]

private theorem layers_exists {r D L : ℕ} {ε_new : ℚ} (hr : 3 ≤ r) (hD6 : 6 ≤ D)
    (hL1 : 1 ≤ L) (hg1 : 1 ≤ 128 * 4 ^ (r - 3) * capC r)
    (hε0 : 0 < ε_new) (hε1 : ε_new ≤ 1 / 32)
    (hIH : IH r) (hcol : DistColoringProp) (hmatch : RandomMatchingProp) :
    ∀ s : ℕ, s ≤ D - 1 →
      ∃ σ : SchedState, ∀ M : ℕ, σ.Msharp ≤ M →
        ∃ items : List (GadgetItem r D L M),
          Realizes r D L M ε_new items σ ∧
          1 ≤ items.length ∧
          mUsed items ≤ (s + 1) * M ∧
          (1 + (s : ℚ) * (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ L) * (M : ℚ) ≤ (mUsed items : ℚ) ∧
          (∀ k : Fin items.length, 1 ≤ k.1 →
            LayerWitness (128 * 4 ^ (r - 3) * capC r) items k) := by
  classical
  let g : ℕ := 128 * 4 ^ (r - 3) * capC r
  let ret : ℚ := (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ L
  intro s
  induction s with
  | zero =>
    intro _
    rcases leafStep_exists (L := L) hr hD6 hε0 hε1 hIH hmatch initState 1
        (by norm_num) le_rfl with ⟨σ₀, _, _, hact⟩
    refine ⟨σ₀, fun M hM => ?_⟩
    rcases hact M hM [] (realizes_init r D L M ε_new) (D - 1) (fun _ => 0) Finset.univ
        (by simp) (by simp [mUsed]; nlinarith) with
      ⟨it, _, _, _, hMα, hreal⟩
    refine ⟨[it], hreal, by simp, by simp [mUsed, hMα], by simp [mUsed, hMα], ?_⟩
    intro k hk; exfalso; have hk2 : k.1 < 1 := k.2; omega
  | succ s' ih =>
    intro hs
    rcases ih (by omega) with ⟨σ₀, hrun0⟩
    rcases treeStep_exists hr hD6 hL1 hg1 hε0 hε1 hIH hmatch hcol L le_rfl σ₀ 1
        (by norm_num) le_rfl with ⟨σ₁, hMle, _, htree⟩
    refine ⟨σ₁, fun M hM => ?_⟩
    rcases hrun0 M (hMle.trans hM) with ⟨items, hreal0, hlen0, hm0, hret0, hwit0⟩
    have hcardU : (Finset.univ : Finset (Fin M)).card = M := by simp
    have hbud : mUsed items + (Finset.univ : Finset (Fin M)).card ≤ D * M := by
      rw [hcardU]
      have : s' + 2 ≤ D := by omega
      calc mUsed items + M ≤ (s' + 1) * M + M := Nat.add_le_add_right hm0 M
        _ = (s' + 2) * M := by ring
        _ ≤ D * M := Nat.mul_le_mul_right M this
    rcases htree M hM items hreal0 (D - 1 - (s' + 1))
        (fun i => absurd i.2 (by omega)) Finset.univ
        (by rw [hcardU, one_mul]) hbud with
      ⟨added, subSet, enterCut, hreal1, hroot, hmono, hdisj, hm_add, hret_add,
       hmeta, hlex, hsep⟩
    have hm_tot : mUsed (items ++ added) = mUsed items + mUsed added := by
      simp [mUsed]
    refine ⟨items ++ added, hreal1, by simp; omega, ?_, ?_, ?_⟩
    · rw [hm_tot]; rw [hcardU] at hm_add
      calc mUsed items + mUsed added ≤ (s' + 1) * M + M := Nat.add_le_add hm0 hm_add
        _ = (s' + 1 + 1) * M := by ring
    · rw [hm_tot]
      rw [hcardU] at hret_add
      have hret0' : (1 + (s' : ℚ) * ret) * (M : ℚ) ≤ (mUsed items : ℚ) := hret0
      have hret_add' : ret * (M : ℚ) ≤ (mUsed added : ℚ) := by simpa [ret] using hret_add
      have hstep : (1 + ((s' + 1 : ℕ) : ℚ) * ret) * (M : ℚ) =
          (1 + (s' : ℚ) * ret) * (M : ℚ) + ret * (M : ℚ) := by push_cast; ring
      have htot := hstep.le.trans (add_le_add hret0' hret_add')
      rw [← Nat.cast_add] at htot
      exact htot
    · intro k hk
      by_cases hlt : k.1 < items.length
      · exact layerWitness_append_left items added ⟨k.1, hlt⟩ (hwit0 ⟨k.1, hlt⟩ hk)
      · let embR : Fin added.length ↪ Fin (items ++ added).length :=
          ⟨fun j => ⟨items.length + j.1, by simp⟩,
           fun j₁ j₂ h => Fin.ext (by
             have : items.length + j₁.1 = items.length + j₂.1 := congrArg Fin.val h; omega)⟩
        have hgetR : ∀ j : Fin added.length, (items ++ added).get (embR j) = added.get j :=
          fun j => by
            change (items ++ added)[items.length + j.1] = added[j.1]; simp
        have haddr_cast : ∀ j : Fin added.length,
            (fun i : Fin L => (added.get j).addr ⟨L - L + i.1, by omega⟩) =
            (added.get j).addr := fun j => by
          funext i; congr 1; exact Fin.ext (by simp)
        let j0 : Fin added.length := ⟨k.1 - items.length, by
          have hk2 : k.1 < items.length + added.length := by simpa using k.2
          omega⟩
        have hkj0 : embR j0 = k := Fin.ext (by
          change items.length + (k.1 - items.length) = k.1; omega)
        refine ⟨items.length, subSet, Finset.univ.map embR,
          hkj0 ▸ Finset.mem_map_of_mem embR (Finset.mem_univ j0), ?_,
          hroot, hmono, hdisj, ?_, ?_, ?_⟩
        · intro idx hidx
          by_cases hi : idx.1 < items.length
          · exact Or.inl hi
          · let j1 : Fin added.length := ⟨idx.1 - items.length, by
              have hk2 : k.1 < items.length + added.length := by simpa using k.2
              have : idx.1 < k.1 := hidx; omega⟩
            have hij1 : embR j1 = idx := Fin.ext (by
              change items.length + (idx.1 - items.length) = idx.1; omega)
            have hjlt : j1 < j0 := Fin.mk_lt_mk.2 (by
              have : idx.1 < k.1 := hidx
              change idx.1 - items.length < k.1 - items.length; omega)
            refine Or.inr ⟨hij1 ▸ Finset.mem_map_of_mem embR (Finset.mem_univ j1), ?_⟩
            rw [← hkj0, ← hij1, hgetR j0, hgetR j1]
            have hl := hlex j1 j0 hjlt
            rwa [haddr_cast j0, haddr_cast j1] at hl
        · intro idx hmem
          rcases Finset.mem_map.1 hmem with ⟨j, _, rfl⟩
          rw [hgetR j]
          have hsj := (hmeta j).2.2
          rwa [haddr_cast j] at hsj
        · intro idx₁ hm₁ idx₂ hm₂ heq
          rcases Finset.mem_map.1 hm₁ with ⟨j₁, _, rfl⟩
          rcases Finset.mem_map.1 hm₂ with ⟨j₂, _, rfl⟩
          rw [hgetR j₁, hgetR j₂] at heq
          rcases lt_trichotomy j₁ j₂ with h | rfl | h
          · have hl := hlex j₁ j₂ h
            rw [haddr_cast j₁, haddr_cast j₂, heq] at hl
            exact absurd hl (fullLexLt_irrefl _)
          · rfl
          · have hl := hlex j₂ j₁ h
            rw [haddr_cast j₁, haddr_cast j₂, heq] at hl
            exact absurd hl (fullLexLt_irrefl _)
        · intro m hm a
          rcases hsep m hm a with ⟨hec, hwalk⟩
          refine ⟨items.length + enterCut m hm a, Nat.le_add_right _ _, ?_, ?_⟩
          · intro idx hmem hpl
            rcases Finset.mem_map.1 hmem with ⟨j, _, rfl⟩
            rw [hgetR j] at hpl
            have hpl' : parentLexLt hm a
                (fun i : Fin L => (added.get j).addr ⟨L - L + i.1, by omega⟩) := by
              rwa [haddr_cast j]
            exact Nat.add_lt_add_left (hec j hpl') items.length
          · exact hwalk

private theorem item_comap_degB {r D L M : ℕ} (it : GadgetItem r D L M) (b : it.Bsurv) :
    open scoped Classical in
    (it.G0.comap ((Function.Embedding.refl (Fin it.nA)).sumMap
      (Function.Embedding.subtype fun x : Fin it.Mα => x ∉ it.D0))).degree (Sum.inr b) = r := by
  classical
  let emb := (Function.Embedding.refl (Fin it.nA)).sumMap
    (Function.Embedding.subtype fun x : Fin it.Mα => x ∉ it.D0)
  let gad := it.G0.comap emb
  have hcard : (gad.neighborFinset (Sum.inr b)).card =
      (it.G0.neighborFinset (Sum.inr b.1)).card := by
    refine Finset.card_bij (fun u _ => emb u)
      (fun u hu => (SimpleGraph.mem_neighborFinset it.G0 (Sum.inr b.1) (emb u)).2
        ((SimpleGraph.mem_neighborFinset gad (Sum.inr b) u).1 hu))
      (fun _ _ _ _ h => emb.injective h) ?_
    intro v hv
    have hadj : it.G0.Adj (Sum.inr b.1) v := (SimpleGraph.mem_neighborFinset _ _ _).1 hv
    rcases v with a | b'
    · exact ⟨Sum.inl a, (SimpleGraph.mem_neighborFinset _ _ _).2 hadj, rfl⟩
    · exact absurd hadj (it.hbip.2 b.1 b')
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard,
    SimpleGraph.card_neighborFinset_eq_degree]
  convert it.hdegB b.1

private theorem item_comap_sparse {r D L M : ℕ} (it : GadgetItem r D L M) :
    IsTreeSparse (it.G0.comap ((Function.Embedding.refl (Fin it.nA)).sumMap
      (Function.Embedding.subtype fun x : Fin it.Mα => x ∉ it.D0)))
      (it.γα * (it.Mα : ℚ)) it.εα := by
  let S : Set (Fin it.nA ⊕ Fin it.Mα) := {u | ∀ b : Fin it.Mα, u = Sum.inr b → b ∉ it.D0}
  have hspS : IsTreeSparse (it.G0.induce S) (it.γα * (it.Mα : ℚ)) it.εα :=
    isTreeSparse_induce it.hsp
  let toS : Fin it.nA ⊕ it.Bsurv → S := fun u =>
    match u with
    | Sum.inl a => ⟨Sum.inl a, fun _ h => nomatch h⟩
    | Sum.inr b => ⟨Sum.inr b.1, fun _ h => by cases h; exact b.2⟩
  let fromS : S → Fin it.nA ⊕ it.Bsurv := fun v =>
    match v with
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb b rfl⟩
  let isoG : it.G0.comap ((Function.Embedding.refl (Fin it.nA)).sumMap
      (Function.Embedding.subtype fun x : Fin it.Mα => x ∉ it.D0)) ≃g it.G0.induce S :=
    { toEquiv :=
        { toFun := toS
          invFun := fromS
          left_inv := fun u => by rcases u with a | b <;> rfl
          right_inv := fun v => by rcases v with ⟨a | b, _⟩ <;> rfl }
      map_rel_iff' := fun {x y} => by rcases x with a | b <;> rcases y with c | d <;> rfl }
  exact isTreeSparse_of_iso isoG.symm hspS

private noncomputable def buildRawTower {r D L M : ℕ} (items : List (GadgetItem r D L M))
    (hsep : ∀ i j : Fin items.length, i < j →
      (400 * capC r * (items.get j).nA : ℚ) ≤ ((items.get i).nA : ℚ) ∧
      (400 * capC r * (items.get j).nA : ℚ) ≤ (items.get i).lam) :
    RawTowerData r items.length (Fin M) :=
  let Q := items.length
  let rev : Fin Q → Fin Q := fun α => ⟨Q - 1 - α.1, by omega⟩
  have hrev_lt : ∀ α β : Fin Q, α < β → rev β < rev α := fun α β h =>
    Fin.mk_lt_mk.2 (by have : α.1 < β.1 := h; have := β.2; change Q - 1 - β.1 < Q - 1 - α.1; omega)
  { A := fun α => Fin (items.get (rev α)).nA
    B := fun α => (items.get (rev α)).Bsurv
    instFA := fun _ => inferInstance
    instFB := fun _ => inferInstance
    instDA := fun _ => inferInstance
    instDB := fun _ => inferInstance
    gadget := fun α => (items.get (rev α)).G0.comap
      ((Function.Embedding.refl _).sumMap (Function.Embedding.subtype _))
    slice := fun α => (items.get (rev α)).slice
    attach := fun α => (items.get (rev α)).attachZ
    attach_mem := fun α b => ((items.get (rev α)).π.symm b.1).2
    attach_inj := fun α b₁ b₂ h =>
      Subtype.ext ((items.get (rev α)).π.symm.injective (Subtype.ext h))
    bip := fun α =>
      ⟨(items.get (rev α)).hbip.1, fun b₁ b₂ => (items.get (rev α)).hbip.2 b₁.1 b₂.1⟩
    degB := fun α b => by convert item_comap_degB (items.get (rev α)) b
    posA := fun α => by simpa using (items.get (rev α)).hnA
    pathBound := fun α =>
      hasPathBound_induce_B (items.get (rev α)).hpb (fun b => b ∉ (items.get (rev α)).D0)
    M_orig := fun α => (items.get (rev α)).Mα
    posM := fun α => (items.get (rev α)).hMα
    gamma := fun α => (items.get (rev α)).γα
    gamma_pos := fun α => (items.get (rev α)).hγ0
    gamma_le := fun α => (items.get (rev α)).hγ1
    eps := fun α => (items.get (rev α)).εα
    eps_pos := fun α => (items.get (rev α)).hε0
    eps_le := fun α => (items.get (rev α)).hε1
    sparse := fun α => item_comap_sparse (items.get (rev α))
    sep_A := fun α β hlt => by simpa using (hsep (rev β) (rev α) (hrev_lt α β hlt)).1
    sep_Lam := fun α β hlt => by
      simpa [GadgetItem.lam] using (hsep (rev β) (rev α) (hrev_lt α β hlt)).2 }

private theorem buildRawTower_dichotomy {r D L M : ℕ} (hL1 : 1 ≤ L)
    (hL_pow : 16 * capC r ≤ 2 ^ (L + 1) - 1) (hg1 : 1 ≤ 128 * 4 ^ (r - 3) * capC r)
    (htow : TowerDichotomyProp) (items : List (GadgetItem r D L M))
    (hsep : ∀ i j : Fin items.length, i < j →
      (400 * capC r * (items.get j).nA : ℚ) ≤ ((items.get i).nA : ℚ) ∧
      (400 * capC r * (items.get j).nA : ℚ) ≤ (items.get i).lam)
    (hwit : ∀ k : Fin items.length, 1 ≤ k.1 →
      LayerWitness (128 * 4 ^ (r - 3) * capC r) items k) :
    (buildRawTower items hsep).HasExcursionDichotomy := by
  classical
  let Q := items.length
  let g := 128 * 4 ^ (r - 3) * capC r
  let rev : Fin Q → Fin Q := fun α => ⟨Q - 1 - α.1, by omega⟩
  have hrev_lt : ∀ α β : Fin Q, α < β → rev β < rev α := fun α β h =>
    Fin.mk_lt_mk.2 (by have : α.1 < β.1 := h; have := β.2; change Q - 1 - β.1 < Q - 1 - α.1; omega)
  let T := buildRawTower items hsep
  intro α₀ hα₀ q hq z β len hz0 hzq hzne hseg
  have hk0_ge : 1 ≤ (rev α₀).1 := by change 1 ≤ Q - 1 - α₀.1; omega
  rcases hwit (rev α₀) hk0_ge with
    ⟨cut0, subSet, layerSet, hk0_mem, hpred, hroot, hmono, hdisj, hslice, hinj, hcut⟩
  let inZ : Fin M → PartialVert items := fun x => Sum.inl (Sum.inl x)
  have hinZ_inj : Function.Injective inZ := fun _ _ h => by cases h; rfl
  let Zset : Set (PartialVert items) := Set.range inZ
  let H₀ : SimpleGraph (PartialVert items) := prefixGraph items cut0
  let leaves : Finset (Fin L → ℕ) := layerSet.image (fun idx => (items.get idx).addr)
  let nodeSet : (m : ℕ) → (Fin m → ℕ) → Set (PartialVert items) := fun m a =>
    if hm : m ≤ L then inZ '' (subSet m hm a : Set (Fin M)) else ∅
  let Ghat : (Fin L → ℕ) → SimpleGraph (PartialVert items) := fun ad =>
    if h : ∃ idx ∈ layerSet, (items.get idx).addr = ad
    then singleItemGraph items h.choose else ⊥
  have hGhat_eq : ∀ idx ∈ layerSet, Ghat (items.get idx).addr = singleItemGraph items idx := by
    intro idx hidx
    have hex : ∃ i ∈ layerSet, (items.get i).addr = (items.get idx).addr := ⟨idx, hidx, rfl⟩
    simp only [Ghat, dif_pos hex]
    rw [hinj hex.choose hex.choose_spec.1 idx hidx hex.choose_spec.2]
  have hnode0 : ∀ p : Fin 0 → ℕ, nodeSet 0 p = Zset := fun p => by
    simp [nodeSet, hroot p, Zset]
  have hnode_mono : ∀ m, m < L → ∀ a : Fin (m + 1) → ℕ,
      nodeSet (m + 1) a ⊆ nodeSet m (fun i => a i.castSucc) := by
    intro m hm a
    simp only [nodeSet, dif_pos (show m + 1 ≤ L from hm), dif_pos hm.le]
    exact Set.image_mono (Finset.coe_subset.2 (hmono m hm a))
  have hnode_disj : ∀ m, m < L → ∀ (p : Fin m → ℕ) (c₁ c₂ : ℕ), c₁ ≠ c₂ →
      Disjoint (nodeSet (m + 1) (Fin.snoc p c₁)) (nodeSet (m + 1) (Fin.snoc p c₂)) := by
    intro m hm p c₁ c₂ hne
    simp only [nodeSet, dif_pos (show m + 1 ≤ L from hm), Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    cases hinZ_inj heq
    exact Finset.disjoint_left.1 (hdisj m hm p c₁ c₂ hne) hx₁ hx₂
  have hGhat_bd : ∀ ad ∈ leaves, ∀ u v : PartialVert items, (Ghat ad).Adj u v →
      (u ∈ Zset → u ∈ nodeSet L ad) ∧ (v ∈ Zset → v ∈ nodeSet L ad) := by
    intro ad had u v huv
    rcases Finset.mem_image.1 had with ⟨idx, hidx, rfl⟩
    rw [hGhat_eq idx hidx] at huv
    have hside : ∀ w₁ w₂ : PartialVert items, (singleItemGraph items idx).Adj w₁ w₂ →
        w₁ ∈ Zset → w₁ ∈ nodeSet L (items.get idx).addr := by
      intro w₁ w₂ hw ⟨x, hx⟩; subst hx
      rcases w₂ with (_ | _) | ⟨i, b⟩
      · exact False.elim hw
      · exact False.elim hw
      · rcases hw with ⟨rfl, hrel⟩
        simp only [nodeSet, dif_pos (le_refl L)]
        exact ⟨x, by rw [← hslice i hidx, ← hrel]; exact ((items.get i).π.symm b.1).2, rfl⟩
    exact ⟨hside u v huv, hside v u ((singleItemGraph items idx).adj_symm huv)⟩
  have hdist : ∀ (m : ℕ) (hm : m < L) (a : Fin (m + 1) → ℕ),
      ∀ x ∈ nodeSet (m + 1) a, ∀ y ∈ nodeSet (m + 1) a, x ≠ y →
        ∀ (H : SimpleGraph (PartialVert items)),
          (∀ u v, H.Adj u v →
            H₀.Adj u v ∨ ∃ ad ∈ leaves, parentLexLt hm a ad ∧ (Ghat ad).Adj u v) →
          ∀ w : H.Walk x y, g < w.length := by
    intro m hm a _ hx _ hy hne H hH w
    simp only [nodeSet, dif_pos (show m + 1 ≤ L from hm)] at hx hy
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    rcases hcut m hm a with ⟨ecut, hcut_le, hec, hwalk⟩
    have hHle : H ≤ prefixGraph items ecut := by
      intro u v huv
      rcases hH u v huv with h0 | ⟨ad, had, hpl, hgadj⟩
      · rcases u with (z₁ | ⟨i₁, a₁⟩) | ⟨i₁, b₁⟩ <;>
        rcases v with (z₂ | ⟨i₂, a₂⟩) | ⟨i₂, b₂⟩
        all_goals try exact False.elim h0
        all_goals exact ⟨lt_of_lt_of_le h0.1 hcut_le, h0.2⟩
      · rcases Finset.mem_image.1 had with ⟨idx, hidx, rfl⟩
        rw [hGhat_eq idx hidx] at hgadj
        have hlt_ec : idx.1 < ecut := hec idx hidx hpl
        rcases u with (z₁ | ⟨i₁, a₁⟩) | ⟨i₁, b₁⟩ <;>
        rcases v with (z₂ | ⟨i₂, a₂⟩) | ⟨i₂, b₂⟩
        all_goals try exact False.elim hgadj
        all_goals exact ⟨hgadj.1.symm ▸ hlt_ec, hgadj.2⟩
    let w' := w.map (SimpleGraph.Hom.ofLE hHle)
    rw [← SimpleGraph.Walk.length_map (SimpleGraph.Hom.ofLE hHle) w]
    exact prefixGraph_walk_congr (by simp) rfl
      (hwalk [] x₀ hx₀ y₀ hy₀ (fun h => hne (congrArg inZ h))) w'
  let α₀_ad : Fin L → ℕ := (items.get (rev α₀)).addr
  have hα₀_leaf : α₀_ad ∈ leaves := Finset.mem_image_of_mem _ hk0_mem
  have hz0_mem : inZ (z 0) ∈ nodeSet L α₀_ad := by
    simp only [nodeSet, dif_pos (le_refl L)]
    exact ⟨z 0, by rwa [← hslice (rev α₀) hk0_mem], rfl⟩
  have hzq_mem : inZ (z (Fin.last q)) ∈ nodeSet L α₀_ad := by
    simp only [nodeSet, dif_pos (le_refl L)]
    exact ⟨z (Fin.last q), by rwa [← hslice (rev α₀) hk0_mem], rfl⟩
  have hseg' : ∀ i : Fin q,
      (∃ w : H₀.Walk (inZ (z i.castSucc)) (inZ (z i.succ)), w.length = len i + 2) ∨
      (∃ ad ∈ leaves, fullLexLt α₀_ad ad ∧
        ∃ w : (Ghat ad).Walk (inZ (z i.castSucc)) (inZ (z i.succ)),
          1 ≤ w.length ∧ w.length = len i + 2) := by
    intro i
    rcases hseg i with ⟨hβgt, b₁, b₂, wi, hatt1, hatt2, hwlen⟩
    let idx : Fin Q := rev (β i)
    let embedG : T.gadget (β i) →g singleItemGraph items idx :=
      { toFun := fun u => Sum.casesOn u
          (fun a => Sum.inl (Sum.inr ⟨idx, a⟩))
          (fun b => Sum.inr ⟨idx, b⟩)
        map_rel' := by
          intro u v huv
          cases u with
          | inl a =>
            cases v with
            | inl a' => exact absurd huv ((items.get idx).hbip.1 a a')
            | inr b => exact ⟨rfl, rfl, huv⟩
          | inr b =>
            cases v with
            | inl a => exact ⟨rfl, rfl, (items.get idx).G0.adj_symm huv⟩
            | inr b' => exact absurd huv ((items.get idx).hbip.2 b.1 b'.1) }
    have he1 : (singleItemGraph items idx).Adj (inZ (z i.castSucc)) (Sum.inr ⟨idx, b₁⟩) :=
      ⟨rfl, hatt1⟩
    have he2 : (singleItemGraph items idx).Adj (Sum.inr ⟨idx, b₂⟩) (inZ (z i.succ)) :=
      ⟨rfl, hatt2⟩
    let wmid : (singleItemGraph items idx).Walk (Sum.inr ⟨idx, b₁⟩) (Sum.inr ⟨idx, b₂⟩) :=
      wi.map embedG
    let wfull : (singleItemGraph items idx).Walk (inZ (z i.castSucc)) (inZ (z i.succ)) :=
      SimpleGraph.Walk.cons he1 (wmid.append (SimpleGraph.Walk.cons he2 SimpleGraph.Walk.nil))
    have hwfull_len : wfull.length = len i + 2 := by
      have hml : wmid.length = len i := (SimpleGraph.Walk.length_map _ _).trans hwlen
      simp only [wfull, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_nil, hml]
    rcases hpred idx (hrev_lt α₀ (β i) hβgt) with hlt_cut | ⟨hidx_mem, hlex⟩
    · left
      have hle0 : singleItemGraph items idx ≤ H₀ := by
        intro u v huv
        rcases u with (z₁ | ⟨i₁, a₁⟩) | ⟨i₁, b₁⟩ <;>
        rcases v with (z₂ | ⟨i₂, a₂⟩) | ⟨i₂, b₂⟩
        all_goals try exact False.elim huv
        all_goals exact ⟨huv.1.symm ▸ hlt_cut, huv.2⟩
      exact ⟨wfull.map (SimpleGraph.Hom.ofLE hle0), by simp [hwfull_len]⟩
    · right
      refine ⟨(items.get idx).addr, Finset.mem_image_of_mem _ hidx_mem, hlex, ?_⟩
      rw [hGhat_eq idx hidx_mem]
      exact ⟨wfull, by omega, hwfull_len⟩
  rcases htow L g hL1 hg1 Zset H₀ leaves nodeSet hnode0 hnode_mono hnode_disj
    Ghat hGhat_bd hdist α₀_ad hα₀_leaf q hq (fun i => inZ (z i)) (fun i => ⟨z i, rfl⟩)
    hz0_mem hzq_mem (fun h => hzne (hinZ_inj h)) (fun i => len i + 2) hseg'
    with hlen_gt | hq_ge
  · exact Or.inr hlen_gt
  · exact Or.inl (hL_pow.trans hq_ge)

private theorem rawTower_deg_inr {r Q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : RawTowerData r Q Z) (y : Sigma T.B) :
    open scoped Classical in T.rawGraph.degree (Sum.inr y) = r + 1 := by
  classical
  rcases y with ⟨α, b₀⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let z₀ : Z := T.attach α b₀
  let S_gad : Finset (T.A α ⊕ T.B α) := (T.gadget α).neighborFinset (Sum.inr b₀)
  have hSc : S_gad.card = r := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; convert T.degB α b₀
  let mapA : T.A α ⊕ T.B α → (Z ⊕ Sigma T.A) ⊕ Sigma T.B := fun u =>
    Sum.casesOn u (fun a => Sum.inl (Sum.inr ⟨α, a⟩)) (fun _ => Sum.inl (Sum.inl z₀))
  have hN : T.rawGraph.neighborFinset (Sum.inr ⟨α, b₀⟩) =
      insert (Sum.inl (Sum.inl z₀)) (S_gad.image mapA) := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hv
      rcases v with (z | ⟨α', a'⟩) | ⟨_, _⟩
      · change z₀ = z at hv; exact Or.inl (congrArg (fun x => Sum.inl (Sum.inl x)) hv.symm)
      · rcases hv with ⟨h, hrel⟩; cases h
        exact Or.inr ⟨Sum.inl a', (SimpleGraph.mem_neighborFinset _ _ _).2
          ((T.gadget α).adj_symm hrel), rfl⟩
      · exact False.elim hv
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact rfl
      · have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
        rcases u with a | b'
        · exact ⟨rfl, (T.gadget α).adj_symm hadj⟩
        · exact absurd hadj ((T.bip α).2 b₀ b')
  have hnm : (Sum.inl (Sum.inl z₀) : (Z ⊕ Sigma T.A) ⊕ Sigma T.B) ∉ S_gad.image mapA := by
    rw [Finset.mem_image]
    rintro ⟨u, hu, heq⟩
    rcases u with a | b'
    · cases heq
    · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).1 hu) ((T.bip α).2 b₀ b')
  have hic : (S_gad.image mapA).card = S_gad.card :=
    Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq => by
      rcases u₁ with a₁ | b₁
      · rcases u₂ with a₂ | b₂
        · simp only [mapA, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq,
            true_and] at heq
          exact congrArg Sum.inl heq
        · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).1 hu₂) ((T.bip α).2 b₀ b₂)
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).1 hu₁) ((T.bip α).2 b₀ b₁)
  rw [hN, Finset.card_insert_of_notMem hnm, hic, hSc]

private noncomputable def buildRawTowerIso {r D L M : ℕ} (items : List (GadgetItem r D L M))
    (hsep : ∀ i j : Fin items.length, i < j →
      (400 * capC r * (items.get j).nA : ℚ) ≤ ((items.get i).nA : ℚ) ∧
      (400 * capC r * (items.get j).nA : ℚ) ≤ (items.get i).lam) :
    (buildRawTower items hsep).rawGraph ≃g partialGraph items :=
  let Q := items.length
  let rev : Fin Q → Fin Q := fun α => ⟨Q - 1 - α.1, by omega⟩
  have hri : ∀ α : Fin Q, rev (rev α) = α := fun α =>
    Fin.ext (by change Q - 1 - (Q - 1 - α.1) = α.1; omega)
  let T := buildRawTower items hsep
  { toEquiv :=
      { toFun := fun u =>
          match u with
          | Sum.inl (Sum.inl z) => Sum.inl (Sum.inl z)
          | Sum.inl (Sum.inr ⟨α, a⟩) => Sum.inl (Sum.inr ⟨rev α, a⟩)
          | Sum.inr ⟨α, b⟩ => Sum.inr ⟨rev α, b⟩
        invFun := fun v =>
          match v with
          | Sum.inl (Sum.inl z) => Sum.inl (Sum.inl z)
          | Sum.inl (Sum.inr ⟨i, a⟩) =>
              Sum.inl (Sum.inr ⟨rev i,
                cast (congrArg (fun j => Fin (items.get j).nA) (hri i).symm) a⟩)
          | Sum.inr ⟨i, b⟩ =>
              Sum.inr ⟨rev i, cast (congrArg (fun j => (items.get j).Bsurv) (hri i).symm) b⟩
        left_inv := fun u => by
          rcases u with (z | ⟨α, a⟩) | ⟨α, b⟩
          · rfl
          · exact congrArg (fun x => Sum.inl (Sum.inr x)) (Sigma.ext (hri α) (cast_heq _ _))
          · exact congrArg Sum.inr (Sigma.ext (hri α) (cast_heq _ _))
        right_inv := fun v => by
          rcases v with (z | ⟨i, a⟩) | ⟨i, b⟩
          · rfl
          · exact congrArg (fun x => Sum.inl (Sum.inr x)) (Sigma.ext (hri i) (cast_heq _ _))
          · exact congrArg Sum.inr (Sigma.ext (hri i) (cast_heq _ _)) }
    map_rel_iff' := fun {u v} => by
      rcases u with (z₁ | ⟨α₁, a₁⟩) | ⟨α₁, b₁⟩ <;>
      rcases v with (z₂ | ⟨α₂, a₂⟩) | ⟨α₂, b₂⟩
      all_goals try exact Iff.rfl
      · constructor
        · rintro ⟨h, hrel⟩
          have hα : α₁ = α₂ := by rw [← hri α₁, ← hri α₂]; exact congrArg rev h
          subst hα; exact ⟨rfl, hrel⟩
        · rintro ⟨rfl, hrel⟩; exact ⟨rfl, hrel⟩
      · constructor
        · rintro ⟨h, hrel⟩
          have hα : α₂ = α₁ := by rw [← hri α₂, ← hri α₁]; exact congrArg rev h
          subst hα; exact ⟨rfl, hrel⟩
        · rintro ⟨rfl, hrel⟩; exact ⟨rfl, hrel⟩ }

private theorem rawTower_cardB_ge {r D L M : ℕ} (hD6 : 6 ≤ D)
    (hret_ge : 1 - 1 / (2 * (D : ℚ)) ≤ (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ L)
    (items : List (GadgetItem r D L M))
    (hret_tot : (1 + ((D - 1 : ℕ) : ℚ) * (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ L) * (M : ℚ) ≤
      (mUsed items : ℚ))
    (hmu : 2 * dUsed items + 2 ≤ M) :
    (D - 1) * M ≤ ∑ i : Fin items.length, Fintype.card (items.get i).Bsurv := by
  have hmd : mUsed items ≤
      (∑ i : Fin items.length, Fintype.card (items.get i).Bsurv) + dUsed items := by
    clear hret_tot hmu
    induction items with
    | nil => simp [mUsed, dUsed]
    | cons it rest ih =>
      have hcB : it.Mα ≤ Fintype.card it.Bsurv + it.D0.card := by
        have h1 : Fintype.card it.Bsurv =
            (Finset.univ.filter fun b : Fin it.Mα => b ∉ it.D0).card := Fintype.card_subtype _
        have h2 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin it.Mα))) (fun b : Fin it.Mα => b ∉ it.D0)
        have h3 : (Finset.univ.filter fun b : Fin it.Mα => ¬ b ∉ it.D0) = it.D0 := by ext b; simp
        rw [h3, Finset.card_fin, ← h1] at h2; omega
      change it.Mα + mUsed rest ≤
        (∑ i : Fin (rest.length + 1), Fintype.card ((it :: rest).get i).Bsurv) +
          (it.D0.card + dUsed rest)
      rw [Fin.sum_univ_succ]
      have hh : Fintype.card ((it :: rest).get 0).Bsurv = Fintype.card it.Bsurv := rfl
      have ht : (∑ i : Fin rest.length, Fintype.card ((it :: rest).get i.succ).Bsurv) =
          ∑ i : Fin rest.length, Fintype.card (rest.get i).Bsurv := rfl
      rw [hh, ht]; omega
  have hD1 : 1 ≤ D := by omega
  have hDm1 : ((D - 1 : ℕ) : ℚ) = (D : ℚ) - 1 := by rw [Nat.cast_sub hD1, Nat.cast_one]
  rw [hDm1] at hret_tot
  have hDpos : (0 : ℚ) < (D : ℚ) := by positivity
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
  have h1 : (1 + ((D : ℚ) - 1) * (1 - 1 / (2 * (D : ℚ)))) * (M : ℚ) ≤ (mUsed items : ℚ) := by
    have : ((D : ℚ) - 1) * (1 - 1 / (2 * (D : ℚ))) ≤
        ((D : ℚ) - 1) * (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ L :=
      mul_le_mul_of_nonneg_left hret_ge (by linarith)
    nlinarith
  have h2 : ((D : ℚ) - 1 / 2) * (M : ℚ) <
      (1 + ((D : ℚ) - 1) * (1 - 1 / (2 * (D : ℚ)))) * (M : ℚ) := by
    refine mul_lt_mul_of_pos_right ?_ hMpos
    have : 1 + ((D : ℚ) - 1) * (1 - 1 / (2 * (D : ℚ))) - ((D : ℚ) - 1 / 2) =
        1 / (2 * (D : ℚ)) := by field_simp; ring
    have hpos : (0 : ℚ) < 1 / (2 * (D : ℚ)) := by positivity
    linarith
  have hm_gt : ((D : ℚ) - 1 / 2) * (M : ℚ) < (mUsed items : ℚ) := h2.trans_le h1
  have hmu_q : (dUsed items : ℚ) ≤ (M : ℚ) / 2 := by
    have hq : (2 : ℚ) * (dUsed items : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast (show 2 * dUsed items ≤ M by omega)
    linarith
  have hmd_q : (mUsed items : ℚ) ≤
      ((∑ i : Fin items.length, Fintype.card (items.get i).Bsurv : ℕ) : ℚ) +
        (dUsed items : ℚ) := by
    exact_mod_cast hmd
  have hB_q : (((D - 1) * M : ℕ) : ℚ) <
      ((∑ i : Fin items.length, Fintype.card (items.get i).Bsurv : ℕ) : ℚ) := by
    rw [Nat.cast_mul, hDm1]
    have hexp : ((D : ℚ) - 1) * (M : ℚ) = ((D : ℚ) - 1 / 2) * (M : ℚ) - (M : ℚ) / 2 := by ring
    rw [hexp]; linarith
  exact (Nat.cast_lt.1 hB_q).le

private theorem rawTower_cardA_ratio {r D L M M_new R_new : ℕ}
    (hR_new : 2 ≤ R_new) (hD6 : 6 ≤ D) (hDR : 2 * R_new + 2 ≤ D)
    (hM_2D : 2 * D ≤ M) (hM_lt : (D - 1) * (M - 1) < M_new)
    (items : List (GadgetItem r D L M)) (hm_DM : mUsed items ≤ D * M) :
    ((M + ∑ i : Fin items.length, (items.get i).nA : ℕ) : ℚ) ≤ (M_new : ℚ) / (R_new : ℚ) := by
  have hm_sum : (mUsed items : ℚ) = ∑ i : Fin items.length, ((items.get i).Mα : ℚ) := by
    have : ∀ l : List (GadgetItem r D L M), mUsed l = ∑ i : Fin l.length, (l.get i).Mα := by
      intro l; induction l with
      | nil => simp [mUsed]
      | cons it rest ih =>
        change it.Mα + mUsed rest = ∑ i : Fin (rest.length + 1), ((it :: rest).get i).Mα
        rw [ih, Fin.sum_univ_succ]; rfl
    exact_mod_cast this items
  have hsA : (∑ i : Fin items.length, ((items.get i).nA : ℚ)) ≤
      (mUsed items : ℚ) / (2 * (D : ℚ) ^ 2) := by
    rw [hm_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by simpa only [div_eq_mul_inv] using (items.get i).hnA_le
  have hDpos : (0 : ℚ) < (D : ℚ) := by positivity
  have hsb : (∑ i : Fin items.length, ((items.get i).nA : ℚ)) ≤ (M : ℚ) / (2 * (D : ℚ)) := by
    have hm_q : (mUsed items : ℚ) ≤ (D : ℚ) * (M : ℚ) := by exact_mod_cast hm_DM
    refine hsA.trans ((div_le_div_of_nonneg_right hm_q (by positivity)).trans_eq ?_)
    field_simp
  have hRpos : (0 : ℚ) < (R_new : ℚ) := by positivity
  rw [le_div_iff₀ hRpos, Nat.cast_add, Nat.cast_sum]
  have hM2Dq : 2 * (D : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_2D
  have hDRq : 2 * (R_new : ℚ) + 2 ≤ (D : ℚ) := by exact_mod_cast hDR
  have hMn_ge : ((D : ℚ) - 1) * ((M : ℚ) - 1) ≤ (M_new : ℚ) := by
    have hq : (((D - 1) * (M - 1) : ℕ) : ℚ) ≤ (M_new : ℚ) := by exact_mod_cast hM_lt.le
    simpa [Nat.cast_sub (show 1 ≤ D by omega), Nat.cast_sub (show 1 ≤ M by omega)] using hq
  have : (M : ℚ) / (2 * (D : ℚ)) ≤ (M : ℚ) := div_le_self (by positivity) (by linarith)
  nlinarith

open scoped Classical in
private theorem trimRawTower {r Q Δ_new M_new R_new : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    {τ_new τ_raw ε_raw ε_new : ℚ} (T : RawTowerData r Q Z)
    (hpb_raw : HasPathBound T.rawGraph (r + 1))
    (hdeg_raw : ∀ v, T.rawGraph.degree v ≤ Δ_new)
    (hsp_raw : IsTreeSparse T.rawGraph τ_raw ε_raw)
    (hτ : τ_new ≤ τ_raw) (hε : ε_raw ≤ ε_new)
    (hnA_pos : 1 ≤ Fintype.card (Z ⊕ Sigma T.A))
    (hnA_ratio : (Fintype.card (Z ⊕ Sigma T.A) : ℚ) ≤ (M_new : ℚ) / (R_new : ℚ))
    (hBraw : M_new ≤ Fintype.card (Sigma T.B)) :
    ∃ (nA : ℕ) (G : SimpleGraph (Fin nA ⊕ Fin M_new)),
      IsSumBipartite G ∧ 1 ≤ nA ∧ (nA : ℚ) ≤ (M_new : ℚ) / (R_new : ℚ) ∧
      (∀ b : Fin M_new, G.degree (Sum.inr b) = r + 1) ∧
      (∀ u : Fin nA ⊕ Fin M_new, G.degree u ≤ Δ_new) ∧
      HasPathBound G (r + 1) ∧ IsTreeSparse G τ_new ε_new := by
  let nA_raw : ℕ := Fintype.card (Z ⊕ Sigma T.A)
  rcases Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Sigma T.B)))
      (by simpa using hBraw) with ⟨B_new, _, hBc⟩
  let Bsub := {y : Sigma T.B // y ∈ B_new}
  let eA : Fin nA_raw ≃ Z ⊕ Sigma T.A := (Fintype.equivFin _).symm
  let eB : Fin M_new ≃ Bsub :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe B_new).trans hBc)).symm
  let Gsub : SimpleGraph ((Z ⊕ Sigma T.A) ⊕ Bsub) :=
    T.rawGraph.comap ((Function.Embedding.refl _).sumMap (Function.Embedding.subtype _))
  let G_new : SimpleGraph (Fin nA_raw ⊕ Fin M_new) :=
    Gsub.comap (eA.toEmbedding.sumMap eB.toEmbedding)
  have hbr : IsSumBipartite T.rawGraph :=
    ⟨fun x₁ x₂ h => by cases x₁ <;> cases x₂ <;> exact False.elim h,
     fun y₁ y₂ h => by cases y₁; cases y₂; exact False.elim h⟩
  have hbn : IsSumBipartite G_new :=
    ⟨fun a₁ a₂ h => hbr.1 (eA a₁) (eA a₂) h, fun b₁ b₂ h => hbr.2 (eB b₁).1 (eB b₂).1 h⟩
  have hdegB : ∀ b : Fin M_new, G_new.degree (Sum.inr b) = r + 1 := fun b => by
    rw [← rawTower_deg_inr T (eB b).1, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun u _ => Sum.casesOn u (fun a => Sum.inl (eA a)) (fun b' => Sum.inr (eB b').1))
      (fun u hu => by
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
        rcases u with a | b'
        · exact (SimpleGraph.mem_neighborFinset _ _ _).2 hadj
        · exact absurd hadj (hbn.2 b b'))
      (fun u₁ _ u₂ _ h => by
        rcases u₁ with a₁ | b₁ <;> rcases u₂ with a₂ | b₂ <;>
          simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
        · exact congrArg Sum.inl (eA.injective h)
        · exact congrArg Sum.inr (eB.injective (Subtype.ext h)))
      fun v hv => by
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hv
        rcases v with x | y
        · refine ⟨Sum.inl (eA.symm x), (SimpleGraph.mem_neighborFinset _ _ _).2 ?_, by simp⟩
          change T.rawGraph.Adj (Sum.inr (eB b).1) (Sum.inl (eA (eA.symm x)))
          rwa [eA.apply_symm_apply]
        · exact absurd hadj (hbr.2 (eB b).1 y)
  let Sraw : Set ((Z ⊕ Sigma T.A) ⊕ Sigma T.B) := {u | ∀ y, u = Sum.inr y → y ∈ B_new}
  let isoN : G_new ≃g T.rawGraph.induce Sraw :=
    { toEquiv :=
        { toFun := fun u => match u with
            | Sum.inl a => ⟨Sum.inl (eA a), fun _ h => nomatch h⟩
            | Sum.inr b => ⟨Sum.inr (eB b).1, fun _ h => by cases h; exact (eB b).2⟩
          invFun := fun v => match v with
            | ⟨Sum.inl x, _⟩ => Sum.inl (eA.symm x)
            | ⟨Sum.inr y, hy⟩ => Sum.inr (eB.symm ⟨y, hy y rfl⟩)
          left_inv := fun u => by rcases u with a | b <;> simp
          right_inv := fun v => by rcases v with ⟨x | y, _⟩ <;> (apply Subtype.ext; simp) }
      map_rel_iff' := fun {u v} => by rcases u with _ | _ <;> rcases v with _ | _ <;> rfl }
  have hdeg : ∀ u : Fin nA_raw ⊕ Fin M_new, G_new.degree u ≤ Δ_new := fun u => by
    rw [← isoN.degree_eq u]
    refine (?_ : (T.rawGraph.induce Sraw).degree (isoN u) ≤ T.rawGraph.degree (isoN u).1).trans
      (hdeg_raw _)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_map (Function.Embedding.subtype Sraw)).symm.le.trans
      (Finset.card_le_card fun w hw => ?_)
    rcases Finset.mem_map.1 hw with ⟨w', hw', rfl⟩
    exact (SimpleGraph.mem_neighborFinset T.rawGraph (isoN u).1 w'.1).2
      ((SimpleGraph.mem_neighborFinset (T.rawGraph.induce Sraw) (isoN u) w').1 hw')
  have hsp : IsTreeSparse G_new τ_new ε_new :=
    isTreeSparse_mono
      (isTreeSparse_of_iso isoN.symm (isTreeSparse_induce (P := fun u => u ∈ Sraw) hsp_raw))
      hτ hε
  exact ⟨nA_raw, G_new, hbn, hnA_pos, hnA_ratio, hdegB, hdeg,
    hasPathBound_equiv Gsub eA eB
      (by convert hasPathBound_induce_B hpb_raw fun y => y ∈ B_new), hsp⟩

private theorem ih_succ_core {r : ℕ} (hr : 3 ≤ r) (hIH : IH r)
    (hcol : DistColoringProp) (htow : TowerDichotomyProp)
    (hmatch : RandomMatchingProp) (hraw : RawPathBoundProp) :
    IH (r + 1) := by
  classical
  intro R_new ε_new hR_new hε0 hε1
  let D : ℕ := max (2 * R_new + 2) 6
  have hD6 : 6 ≤ D := le_max_right _ _
  have hDR : 2 * R_new + 2 ≤ D := le_max_left _ _
  let L : ℕ := 16 * capC r
  have hCr : 9 ≤ capC r := capC_ge_nine r
  have hL1 : 1 ≤ L := by omega
  have hL_pow : 16 * capC r ≤ 2 ^ (L + 1) - 1 := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    change L ≤ 2 ^ (L + 1) - 1; omega
  let g : ℕ := 128 * 4 ^ (r - 3) * capC r
  have hg1 : 1 ≤ g := by
    have : 1 ≤ 4 ^ (r - 3) := Nat.one_le_pow _ _ (by omega)
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  let ret : ℚ := (1 - 1 / (2 * (D : ℚ) * (L : ℚ))) ^ L
  have hret_ge : 1 - 1 / (2 * (D : ℚ)) ≤ ret := by
    have hDL1 : (1 : ℚ) ≤ 2 * (D : ℚ) * (L : ℚ) := by
      exact_mod_cast (show 1 ≤ 2 * D * L from Nat.one_le_iff_ne_zero.2 (by positivity))
    have hx0 : (0 : ℚ) ≤ 1 / (2 * (D : ℚ) * (L : ℚ)) := by positivity
    have hx1 : 1 / (2 * (D : ℚ) * (L : ℚ)) ≤ 1 := div_le_one_of_le₀ hDL1 (by positivity)
    have hb := one_sub_mul_le_pow hx0 hx1 L
    have hsimp : (L : ℚ) * (1 / (2 * (D : ℚ) * (L : ℚ))) = 1 / (2 * (D : ℚ)) := by
      have hLne : (L : ℚ) ≠ 0 := by positivity
      have hDne : (D : ℚ) ≠ 0 := by positivity
      field_simp
    rwa [hsimp] at hb
  rcases layers_exists (L := L) hr hD6 hL1 hg1 hε0 hε1 hIH hcol hmatch (D - 1) le_rfl
    with ⟨σ_fin, hrun_fin⟩
  let Δ_new : ℕ := σ_fin.Δ
  let γ_new : ℚ := σ_fin.γH / (D : ℚ)
  let M_base : ℕ := max σ_fin.Msharp (max (2 * σ_fin.μSum + 2) (2 * D))
  let M0_new : ℕ := (D - 1) * M_base
  have hγ_new0 : 0 < γ_new := div_pos σ_fin.hγ0 (by positivity)
  have hγ_new1 : γ_new ≤ 1 / 2 :=
    (div_le_self σ_fin.hγ0.le (by exact_mod_cast (show 1 ≤ D by omega))).trans σ_fin.hγ1
  have hM0_new1 : 1 ≤ M0_new :=
    Nat.mul_pos (by omega)
      (lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨Δ_new, M0_new, γ_new, σ_fin.hΔ, hM0_new1, hγ_new0, hγ_new1, ?_⟩
  intro M_new hM_new
  let M : ℕ := (M_new + (D - 2)) / (D - 1)
  have hM_ge_base : M_base ≤ M := by
    have : (D - 1) * M_base ≤ M_new + (D - 2) := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [Nat.mul_comm])
  have hM_mul_ge : M_new ≤ (D - 1) * M := by
    have hdiv := Nat.div_add_mod (M_new + (D - 2)) (D - 1)
    have hmod : (M_new + (D - 2)) % (D - 1) < D - 1 := Nat.mod_lt _ (by omega)
    change (D - 1) * M + (M_new + (D - 2)) % (D - 1) = M_new + (D - 2) at hdiv
    omega
  have hM_mul_lt : (D - 1) * (M - 1) < M_new := by
    have hM1 : 1 ≤ M := le_trans (le_trans σ_fin.hM (le_max_left _ _)) hM_ge_base
    have hle : M * (D - 1) ≤ M_new + (D - 2) := Nat.div_mul_le_self _ _
    have hexp : (D - 1) * (M - 1) + (D - 1) = M * (D - 1) := by
      have : M - 1 + 1 = M := Nat.sub_add_cancel hM1
      calc (D - 1) * (M - 1) + (D - 1) = (M - 1 + 1) * (D - 1) := by ring
        _ = M * (D - 1) := by rw [this]
    omega
  have hM_sharp : σ_fin.Msharp ≤ M := le_trans (le_max_left _ _) hM_ge_base
  have hM_mu : 2 * σ_fin.μSum + 2 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_ge_base
  have hM_2D : 2 * D ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM_ge_base
  rcases hrun_fin M hM_sharp with ⟨items, hreal, hQpos, hm_le, hret_tot, hwit⟩
  rcases hreal with ⟨hm_DM, hdeg_items, hsp_items, _, hsep_items, hd_le⟩
  let Q : ℕ := items.length
  let rev : Fin Q → Fin Q := fun α => ⟨Q - 1 - α.1, by omega⟩
  have hrev_inv : ∀ α : Fin Q, rev (rev α) = α := fun α => Fin.ext (by dsimp [rev]; omega)
  have hrev_lt : ∀ α β : Fin Q, α < β → rev β < rev α := fun α β h =>
    Fin.mk_lt_mk.2 (by
      have : α.1 < β.1 := h; have := β.2; change Q - 1 - β.1 < Q - 1 - α.1; omega)
  let T : RawTowerData r Q (Fin M) := buildRawTower items hsep_items
  have hDich : T.HasExcursionDichotomy :=
    buildRawTower_dichotomy hL1 hL_pow hg1 htow items hsep_items hwit
  have hpb_raw : HasPathBound T.rawGraph (r + 1) := hraw hr hQpos T hDich
  let isoRaw : T.rawGraph ≃g partialGraph items := buildRawTowerIso items hsep_items
  let nA_raw : ℕ := Fintype.card (Fin M ⊕ Sigma T.A)
  have hsumA_eq : ∑ α : Fin Q, Fintype.card (T.A α) = ∑ i : Fin Q, (items.get i).nA := by
    refine Fintype.sum_equiv
      { toFun := rev, invFun := rev, left_inv := hrev_inv, right_inv := hrev_inv } _ _
      (fun α => Fintype.card_fin _)
  have hnA_pos : 1 ≤ nA_raw := by
    simp only [nA_raw, Fintype.card_sum, Fintype.card_fin]; omega
  have hnA_ratio : (nA_raw : ℚ) ≤ (M_new : ℚ) / (R_new : ℚ) := by
    have hnA_eq : nA_raw = M + ∑ i : Fin Q, (items.get i).nA := by
      simp only [nA_raw, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, hsumA_eq]
    rw [hnA_eq]
    exact rawTower_cardA_ratio hR_new hD6 hDR hM_2D hM_mul_lt items hm_DM
  have hBraw_ge : M_new ≤ Fintype.card (Sigma T.B) := by
    have hsumB : Fintype.card (Sigma T.B) = ∑ i : Fin Q, Fintype.card (items.get i).Bsurv := by
      rw [Fintype.card_sigma]
      exact Fintype.sum_equiv
        { toFun := rev, invFun := rev, left_inv := hrev_inv, right_inv := hrev_inv } _ _
        (fun _ => rfl)
    rw [hsumB]
    exact hM_mul_ge.trans
      (rawTower_cardB_ge hD6 hret_ge items hret_tot (by omega))
  have hτ : γ_new * (M_new : ℚ) ≤ σ_fin.γH * (M : ℚ) := by
    have hMn_DM : (M_new : ℚ) ≤ (D : ℚ) * (M : ℚ) := by
      exact_mod_cast (hM_mul_ge.trans (Nat.mul_le_mul_right M (by omega)))
    have hDne : (D : ℚ) ≠ 0 := by positivity
    refine (mul_le_mul_of_nonneg_left hMn_DM (show 0 ≤ γ_new by positivity)).trans_eq ?_
    change σ_fin.γH / (D : ℚ) * ((D : ℚ) * (M : ℚ)) = σ_fin.γH * (M : ℚ); field_simp
  exact trimRawTower T hpb_raw
    (fun v => (isoRaw.degree_eq v).symm.trans_le (by convert hdeg_items (isoRaw v)))
    (isTreeSparse_of_iso isoRaw.symm hsp_items) hτ (epsSched_lt_new hε0 σ_fin.k).le
    hnA_pos hnA_ratio hBraw_ge

private theorem ih_all_core (h3 : IH 3) (hcol : DistColoringProp) (htow : TowerDichotomyProp)
    (hmatch : RandomMatchingProp) (hraw : RawPathBoundProp) :
    ∀ r : ℕ, 3 ≤ r → IH r := by
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction k with
  | zero => exact h3
  | succ k' ih => exact ih_succ_core (Nat.le_add_right 3 k') ih hcol htow hmatch hraw

private def ChordLightProp : Prop :=
  open scoped Classical in
  ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) (r : ℕ),
    3 ≤ r → IsSumBipartite G → HasPathBound G r →
    (∀ b : B, G.degree (Sum.inr b) = r) →
    Erdos642.CyclesHaveMoreVerticesThanChords G

private theorem tendsto_maxEdges_div_atTop_core
    (hIH : ∀ r, 3 ≤ r → IH r) (hcl : ChordLightProp) :
    Tendsto (fun n : ℕ => (Erdos642.maxEdges n : ℝ) / (n : ℝ)) atTop atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let k : ℕ := max 3 (Nat.ceil B + 1)
  have hkB : B ≤ (k : ℝ) := by
    by_cases hB : 0 ≤ B
    · exact (Nat.le_ceil B).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right _ _)))
    · linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  rcases hIH (2 * k) (by omega) 2 (1 / 32) le_rfl (by norm_num) le_rfl with
    ⟨_, M₀, _, _, _, _, _, hbuild⟩
  let N₀ : ℕ := 2 * M₀ + 6
  refine ⟨N₀, fun n hn => ?_⟩
  let M : ℕ := 2 * n / 3
  have hM_ge : M₀ ≤ M := by omega
  rcases hbuild M hM_ge with ⟨nA, G, hbip, _, hratio, hdegB, _, hpb, _⟩
  have hnA_le : 2 * nA ≤ M := by
    have hq : (2 : ℚ) * (nA : ℚ) ≤ (M : ℚ) := by
      have := (le_div_iff₀ (by norm_num : (0 : ℚ) < 2)).1 hratio; linarith
    exact_mod_cast hq
  have htot_le : nA + M ≤ n := by omega
  have hchordG : Erdos642.CyclesHaveMoreVerticesThanChords G :=
    hcl G (2 * k) (by omega) hbip hpb hdegB
  let embFn : Fin nA ⊕ Fin M → Fin n := fun u =>
    match u with
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr b => ⟨nA + b.1, by omega⟩
  let emb : Fin nA ⊕ Fin M ↪ Fin n :=
    ⟨embFn, fun u₁ u₂ h => by
      rcases u₁ with a₁ | b₁ <;> rcases u₂ with a₂ | b₂ <;>
        (have hv := congrArg Fin.val h; dsimp only [embFn] at hv)
      · exact congrArg Sum.inl (Fin.ext hv)
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))⟩
  let H : SimpleGraph (Fin n) := SimpleGraph.fromRel fun x y =>
    ∃ u v : Fin nA ⊕ Fin M, emb u = x ∧ emb v = y ∧ G.Adj u v
  have hH_chord : Erdos642.CyclesHaveMoreVerticesThanChords H := by
    intro v c hc
    have hfirst : ∀ {x y : Fin n} (p : H.Walk x y), ¬ p.Nil → ∃ u, emb u = x := by
      intro x y p hnn
      cases p with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hnn
      | cons hadj _ =>
        rcases hadj.2 with ⟨u, _, rfl, _, _⟩ | ⟨_, u, _, rfl, _⟩ <;> exact ⟨u, rfl⟩
    have hH_emb : ∀ u₁ u₂, H.Adj (emb u₁) (emb u₂) ↔ G.Adj u₁ u₂ := by
      intro u₁ u₂; constructor
      · rintro ⟨_, ⟨x, y, hx, hy, hxy⟩ | ⟨x, y, hx, hy, hxy⟩⟩
        · cases emb.injective hx; cases emb.injective hy; exact hxy
        · cases emb.injective hx; cases emb.injective hy; exact G.adj_symm hxy
      · intro h; exact ⟨fun he => G.ne_of_adj h (emb.injective he), Or.inl ⟨u₁, u₂, rfl, rfl, h⟩⟩
    let hom : G →g H := ⟨emb, fun h => (hH_emb _ _).2 h⟩
    have hpull : ∀ {x y : Fin n} (p : H.Walk x y) (u₁ u₂ : Fin nA ⊕ Fin M)
        (h1 : emb u₁ = x) (h2 : emb u₂ = y),
        ∃ q : G.Walk u₁ u₂, p = (q.map hom).copy h1 h2 := by
      intro x y p
      induction p with
      | nil =>
        intro u₁ u₂ h1 h2
        cases emb.injective (h1.trans h2.symm)
        subst h1; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons x0 m0 y0 hadj rest ih =>
        intro u₁ u₂ h1 h2
        have hex : ∃ um, emb um = m0 ∧ G.Adj u₁ um := by
          rcases hadj.2 with ⟨x', y', hx, hy, hxy⟩ | ⟨x', y', hx, hy, hxy⟩
          · cases emb.injective (h1.trans hx.symm); exact ⟨y', hy, hxy⟩
          · cases emb.injective (h1.trans hy.symm); exact ⟨x', hx, G.adj_symm hxy⟩
        rcases hex with ⟨um, hum, hgum⟩
        rcases ih um u₂ hum h2 with ⟨q', hq'⟩
        subst h1; subst hum; subst h2
        refine ⟨SimpleGraph.Walk.cons hgum q', ?_⟩
        simp only [SimpleGraph.Walk.copy_rfl_rfl] at hq' ⊢
        rw [hq']; rfl
    rcases hfirst c hc.not_nil with ⟨u₀, hu₀⟩
    rcases hpull c u₀ u₀ hu₀ hu₀ with ⟨q, hq⟩
    subst hu₀
    simp only [SimpleGraph.Walk.copy_rfl_rfl] at hq
    subst hq
    have hqc : q.IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective emb.injective).1 hc
    have hlt := hchordG u₀ q hqc
    rw [SimpleGraph.Walk.length_map]
    refine lt_of_le_of_lt ?_ hlt
    have hfin : {e : Sym2 (Fin nA ⊕ Fin M) | q.IsChord e}.Finite := Set.toFinite _
    have hsub : {e : Sym2 (Fin n) | (q.map hom).IsChord e} ⊆
        Sym2.map emb '' {e : Sym2 (Fin nA ⊕ Fin M) | q.IsChord e} := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rcases he with ⟨hadj, hnot, hx, hy⟩
        change x ∈ (q.map hom).support at hx
        change y ∈ (q.map hom).support at hy
        rw [SimpleGraph.Walk.support_map] at hx hy
        rcases List.mem_map.1 hx with ⟨ux, hux, rfl⟩
        rcases List.mem_map.1 hy with ⟨uy, huy, rfl⟩
        refine ⟨s(ux, uy), ⟨(hH_emb ux uy).1 hadj, fun hmem => hnot ?_, hux, huy⟩, rfl⟩
        rw [SimpleGraph.Walk.edges_map]
        exact List.mem_map_of_mem hmem
    refine (Set.ncard_le_ncard hsub (hfin.image _)).trans ?_
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective emb.injective)]
  have hH_le : H.edgeSet.ncard ≤ Erdos642.maxEdges n := by
    unfold Erdos642.maxEdges
    exact Finset.le_sup (f := fun G' : SimpleGraph (Fin n) => G'.edgeSet.ncard)
      (Finset.mem_filter.2 ⟨Finset.mem_univ H, hH_chord⟩)
  have hkn_le : k * n ≤ H.edgeSet.ncard := by
    let pairToEdge : (Fin M) × (Fin nA ⊕ Fin M) → Sym2 (Fin n) :=
      fun p => s(emb (Sum.inr p.1), emb p.2)
    let pairs : Finset ((Fin M) × (Fin nA ⊕ Fin M)) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p => G.Adj (Sum.inr p.1) p.2
    have hpairs_card : pairs.card = 2 * k * M := by
      rw [Finset.card_filter, Finset.sum_product]
      have : ∀ b : Fin M, (∑ u : Fin nA ⊕ Fin M, if G.Adj (Sum.inr b) u then 1 else 0) = 2 * k := by
        intro b
        rw [← Finset.card_filter]
        have : (Finset.univ.filter fun u => G.Adj (Sum.inr b) u) =
            G.neighborFinset (Sum.inr b) := by
          ext u; simp [SimpleGraph.mem_neighborFinset]
        rw [this, SimpleGraph.card_neighborFinset_eq_degree, hdegB b]
      simp [this, Nat.mul_comm]
    have hpairs_le : pairs.card ≤ H.edgeFinset.card := by
      refine Finset.card_le_card_of_injOn pairToEdge ?_ ?_
      · intro ⟨b, u⟩ hp
        have hadj : G.Adj (Sum.inr b) u := (Finset.mem_filter.1 hp).2
        exact SimpleGraph.mem_edgeFinset.2
          ⟨fun h => G.ne_of_adj hadj (emb.injective h), Or.inl ⟨Sum.inr b, u, rfl, rfl, hadj⟩⟩
      · intro ⟨b₁, u₁⟩ hp₁ ⟨b₂, u₂⟩ hp₂ heq
        have h1 : G.Adj (Sum.inr b₁) u₁ := (Finset.mem_filter.1 hp₁).2
        have h2 : G.Adj (Sum.inr b₂) u₂ := (Finset.mem_filter.1 hp₂).2
        have hsym : s(Sum.inr b₁, u₁) = s(Sum.inr b₂, u₂) :=
          Sym2.map.injective emb.injective heq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
        rcases hsym with ⟨hb, hu⟩ | ⟨hbu, hub⟩
        · exact Prod.ext (Sum.inr.inj hb) hu
        · subst hbu; exact absurd h2 (hbip.2 b₂ b₁)
    have h2M : n ≤ 2 * M := by omega
    have hkn : k * n ≤ 2 * k * M := by nlinarith
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hge : (k : ℝ) * (n : ℝ) ≤ (Erdos642.maxEdges n : ℝ) := by exact_mod_cast hkn_le.trans hH_le
  exact hkB.trans ((le_div_iff₀ hn_pos).2 hge)

private theorem not_erdos_642_core
    (hIH : ∀ r, 3 ≤ r → IH r) (hcl : ChordLightProp) :
    ¬ ((fun n : ℕ => (Erdos642.maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N₁, hN₁⟩
  rcases (Filter.tendsto_atTop_atTop.1 (tendsto_maxEdges_div_atTop_core hIH hcl)) (max C 0 + 1)
    with ⟨N₂, hN₂⟩
  let n : ℕ := max (max N₁ N₂) 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1))
  have h1 : (Erdos642.maxEdges n : ℝ) ≤ C * (n : ℝ) := by
    have h := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
    simpa only [Real.norm_natCast] using h
  have h2 : max C 0 + 1 ≤ (Erdos642.maxEdges n : ℝ) / (n : ℝ) :=
    hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
  have h3 : (Erdos642.maxEdges n : ℝ) / (n : ℝ) ≤ C := (div_le_iff₀ hn_pos).2 h1
  linarith [le_max_left C 0]

private theorem stepAttachGraph_eq_attachGraph {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (Z₀ : Finset V₁) (B₀ : Finset V₂)
    (π : Z₀ ≃ B₀) : stepAttachGraph H₁ H₂ Z₀ B₀ π = attachGraph H₁ H₂ Z₀ π := by
  ext u v; rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂ <;>
    simp only [stepAttachGraph, attachGraph, SimpleGraph.fromRel_adj]
  · exact ⟨fun ⟨_, h⟩ => h.elim id H₁.adj_symm,
      fun h => ⟨fun e => H₁.ne_of_adj h (Sum.inl.inj e), Or.inl h⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h.elim id False.elim, fun h => ⟨by simp, Or.inl h⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h.elim False.elim id, fun h => ⟨by simp, Or.inr h⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h.elim id H₂.adj_symm,
      fun h => ⟨fun e => H₂.ne_of_adj h (Sum.inr.inj e), Or.inl h⟩⟩

private theorem towerDichotomy_holds : TowerDichotomyProp := by
  intro V L g hL hg Z H₀ leaves nodeSet h0 hsub hdisj Ghat hGhat hdist α₀ hα₀ q hq z hz
    hz0 hzq hzne len hstep
  refine coloring_tower_dichotomy hL hg Z H₀ leaves nodeSet h0 hsub hdisj Ghat hGhat
    (fun m hm a x hx y hy hne w => hdist m hm a x hx y hy hne _ (fun u v hadj => ?_) w)
    hα₀ hq z hz hz0 hzq hzne len (fun i => (hstep i).imp id fun ⟨β, hβ, hlt, w, hw1, hwl⟩ =>
      ⟨β, hβ, let ⟨j, hj1, hj2⟩ := hlt
        ⟨j.1, j.2, j.2, fun k h1 _ hk => hj1 ⟨k, h1⟩ hk, hj2⟩, hwl ▸ hw1, w, hwl⟩)
  rcases (SimpleGraph.sup_adj _ _ _ _).1 hadj with h0' | hsup
  · exact Or.inl h0'
  · simp only [SimpleGraph.iSup_adj] at hsup
    rcases hsup with ⟨β, hβ, ⟨k, hkm, _, hk1, hk2⟩, hg'⟩
    exact Or.inr ⟨β, hβ, ⟨⟨k, hkm⟩, fun i hi => hk1 i.1 i.2 (Nat.lt_trans i.2 hm) hi, hk2⟩, hg'⟩

private theorem randomMatching_holds : RandomMatchingProp := by
  intro Δ₁ Δ₂ A₁ A₂ γ₁ γ₂ ε₁ ε₂ ε h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  simpa only [stepAttachGraph_eq_attachGraph] using
    random_matching_params h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13

private theorem ih_all : ∀ r : ℕ, 3 ≤ r → IH r :=
  ih_all_core ih_three (fun F Δ g hΔ hg hd S => exists_dist_coloring F Δ g hΔ hg hd S)
    towerDichotomy_holds randomMatching_holds
    (fun hr hQ T hd => rawTower_hasPathBound hr hQ T hd)

theorem not_erdos_642_main :
    ¬ ((fun n : ℕ => (Erdos642.maxEdges n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))) :=
  not_erdos_642_core ih_all (fun _ _ hr hb hp _ => chordLight_of_hasPathBound hr hb hp)

end Erdos642Proof

theorem OMA.disproof : ¬ (type_of% @Erdos642.erdos_642) :=
  Erdos642Proof.not_erdos_642_main
