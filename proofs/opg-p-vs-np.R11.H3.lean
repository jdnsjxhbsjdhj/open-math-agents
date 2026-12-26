import OMAReductions.R_opg_p_vs_np_R11

/-!
# Polynomial-size NAND circuits from head-oblivious single-tape Turing machines

We prove `OMA.R_opg_p_vs_np_R11.H3`: every language decided in polynomial time `p(|x|)` by a
head-oblivious deterministic single-tape Turing machine has a polynomial-size family of NAND
circuits (`P/poly`).

For a fixed input length `n`:
1. Fix the reference input `x₀ = List.replicate n false` and record the input-independent head
   schedule `pos t = (step^[t] (0, init x₀, 0)).2.2`.
2. Maintain a monotonically extended gate list `g : List (ℕ × ℕ)` together with wire indices
   `sw : Fin (s + 1) → ℕ` (one-hot state encoding) and `tw : ℤ → Fin (a + 3) → ℕ` (one-hot tape
   cell encoding) valid in `g`.
3. Initialize `tw` with `n` NOT gates on the `n` input wires (plus constant wires `0, 1` for
   all other cells).
4. For each step `t < p.eval n`, compute pairwise conjunction wires `(q, c)` at cell `pos t`
   and OR-reduce them into the updated state wires and updated cell wires at `pos t`, costing
   at most a constant `M` gates per step.
5. Finally OR-reduce the accepting state wires to recover `acc q_T = L x`, with total gate count
   bounded by `n + M * p.eval n + 3 * (s + 1) ≤ n ^ d + d`.
-/

namespace OMA.P_opg_p_vs_np_R11_H3

private def gateStep (w : List Bool) (p : ℕ × ℕ) : List Bool :=
  w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)]

private def evalGates (gates : List (ℕ × ℕ)) (x : List Bool) : List Bool :=
  gates.foldl gateStep (false :: true :: x)

private def wireVal (gates : List (ℕ × ℕ)) (x : List Bool) (i : ℕ) : Bool :=
  (evalGates gates x)[i]?.getD false

private lemma foldl_gateStep_length (gates : List (ℕ × ℕ)) (w : List Bool) :
    (gates.foldl gateStep w).length = w.length + gates.length := by
  induction gates generalizing w with
  | nil => simp
  | cons p gs ih =>
    simp only [List.foldl_cons, ih, gateStep, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma evalGates_length (gates : List (ℕ × ℕ)) (x : List Bool) :
    (evalGates gates x).length = x.length + 2 + gates.length := by
  unfold evalGates
  rw [foldl_gateStep_length]
  simp only [List.length_cons]

private lemma foldl_gateStep_getElem?_of_lt (gates : List (ℕ × ℕ)) (w : List Bool) {i : ℕ}
    (hi : i < w.length) :
    (gates.foldl gateStep w)[i]? = w[i]? := by
  induction gates generalizing w with
  | nil => rfl
  | cons p gs ih =>
    simp only [List.foldl_cons]
    have hi' : i < (gateStep w p).length := by
      simp only [gateStep, List.length_append, List.length_singleton]
      omega
    rw [ih (gateStep w p) hi']
    exact List.getElem?_append_left hi

private def Extends (g g' : List (ℕ × ℕ)) : Prop :=
  ∃ δ : List (ℕ × ℕ), g' = g ++ δ

private lemma extends_refl (g : List (ℕ × ℕ)) : Extends g g :=
  ⟨[], (List.append_nil g).symm⟩

private lemma extends_trans {g₁ g₂ g₃ : List (ℕ × ℕ)} (h₁ : Extends g₁ g₂) (h₂ : Extends g₂ g₃) :
    Extends g₁ g₃ := by
  obtain ⟨δ₁, rfl⟩ := h₁
  obtain ⟨δ₂, rfl⟩ := h₂
  exact ⟨δ₁ ++ δ₂, List.append_assoc g₁ δ₁ δ₂⟩

private lemma extends_length_le {g g' : List (ℕ × ℕ)} (h : Extends g g') :
    g.length ≤ g'.length := by
  obtain ⟨δ, rfl⟩ := h
  simp

private lemma wireVal_eq_of_extends {g g' : List (ℕ × ℕ)} (h : Extends g g')
    {x : List Bool} {n i : ℕ} (hx : x.length = n) (hi : i < n + 2 + g.length) :
    wireVal g' x i = wireVal g x i := by
  obtain ⟨δ, rfl⟩ := h
  unfold wireVal evalGates
  rw [List.foldl_append]
  have hlen : i < (g.foldl gateStep (false :: true :: x)).length := by
    have := evalGates_length g x
    unfold evalGates at this
    omega
  rw [foldl_gateStep_getElem?_of_lt δ _ hlen]

private lemma wireVal_zero (g : List (ℕ × ℕ)) (x : List Bool) :
    wireVal g x 0 = false := by
  have h := wireVal_eq_of_extends (⟨g, (List.nil_append g).symm⟩ : Extends [] g)
    (n := x.length) (i := 0) rfl (by simp)
  rw [h]
  simp [wireVal, evalGates]

private lemma wireVal_one (g : List (ℕ × ℕ)) (x : List Bool) :
    wireVal g x 1 = true := by
  have h := wireVal_eq_of_extends (⟨g, (List.nil_append g).symm⟩ : Extends [] g)
    (n := x.length) (i := 1) rfl (by simp)
  rw [h]
  simp [wireVal, evalGates]

private lemma wireVal_input (g : List (ℕ × ℕ)) (x : List Bool) {k : ℕ} (hk : k < x.length) :
    wireVal g x (2 + k) = x[k] := by
  have h := wireVal_eq_of_extends (⟨g, (List.nil_append g).symm⟩ : Extends [] g)
    (n := x.length) (i := 2 + k) rfl (by simp; omega)
  rw [h]
  unfold wireVal evalGates
  simp only [List.foldl_nil]
  have hget : (false :: true :: x)[2 + k]? = x[k]? := by
    rw [show 2 + k = k + 1 + 1 by omega]
    rfl
  rw [hget, List.getElem?_eq_getElem hk]
  rfl

private def mkNand (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) : List (ℕ × ℕ) × ℕ :=
  (g ++ [(u, v)], n + 2 + g.length)

private lemma mkNand_extends (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) :
    Extends g (mkNand n g u v).1 :=
  ⟨[(u, v)], rfl⟩

private lemma mkNand_length (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) :
    (mkNand n g u v).1.length = g.length + 1 := by
  simp [mkNand]

private lemma mkNand_valid (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) :
    (mkNand n g u v).2 < n + 2 + (mkNand n g u v).1.length := by
  simp only [mkNand, List.length_append, List.length_singleton]
  omega

private lemma mkNand_val (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) {x : List Bool} (hx : x.length = n) :
    wireVal (mkNand n g u v).1 x (mkNand n g u v).2 = !(wireVal g x u && wireVal g x v) := by
  unfold mkNand wireVal evalGates
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, gateStep]
  have hlen : (g.foldl gateStep (false :: true :: x)).length = n + 2 + g.length := by
    have := evalGates_length g x
    unfold evalGates at this
    omega
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

private def mkNot (n : ℕ) (g : List (ℕ × ℕ)) (u : ℕ) : List (ℕ × ℕ) × ℕ :=
  mkNand n g u u

private lemma mkNot_extends (n : ℕ) (g : List (ℕ × ℕ)) (u : ℕ) :
    Extends g (mkNot n g u).1 :=
  mkNand_extends n g u u

private lemma mkNot_length (n : ℕ) (g : List (ℕ × ℕ)) (u : ℕ) :
    (mkNot n g u).1.length = g.length + 1 :=
  mkNand_length n g u u

private lemma mkNot_valid (n : ℕ) (g : List (ℕ × ℕ)) (u : ℕ) :
    (mkNot n g u).2 < n + 2 + (mkNot n g u).1.length :=
  mkNand_valid n g u u

private lemma mkNot_val (n : ℕ) (g : List (ℕ × ℕ)) (u : ℕ) {x : List Bool} (hx : x.length = n) :
    wireVal (mkNot n g u).1 x (mkNot n g u).2 = !wireVal g x u := by
  unfold mkNot
  rw [mkNand_val n g u u hx]
  cases wireVal g x u <;> rfl

private def mkAnd (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) : List (ℕ × ℕ) × ℕ :=
  let r1 := mkNand n g u v
  mkNot n r1.1 r1.2

private lemma mkAnd_extends (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) :
    Extends g (mkAnd n g u v).1 :=
  extends_trans (mkNand_extends n g u v) (mkNot_extends n _ _)

private lemma mkAnd_length (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) :
    (mkAnd n g u v).1.length = g.length + 2 := by
  unfold mkAnd
  rw [mkNot_length, mkNand_length]

private lemma mkAnd_valid (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) :
    (mkAnd n g u v).2 < n + 2 + (mkAnd n g u v).1.length :=
  mkNot_valid n _ _

private lemma mkAnd_val (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) {x : List Bool} (hx : x.length = n) :
    wireVal (mkAnd n g u v).1 x (mkAnd n g u v).2 = (wireVal g x u && wireVal g x v) := by
  unfold mkAnd
  rw [mkNot_val n _ _ hx, mkNand_val n g u v hx]
  cases wireVal g x u <;> cases wireVal g x v <;> rfl

private def mkOr (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) : List (ℕ × ℕ) × ℕ :=
  let r1 := mkNot n g u
  let r2 := mkNot n r1.1 v
  mkNand n r2.1 r1.2 r2.2

private lemma mkOr_extends (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) :
    Extends g (mkOr n g u v).1 :=
  extends_trans (mkNot_extends n g u)
    (extends_trans (mkNot_extends n _ v) (mkNand_extends n _ _ _))

private lemma mkOr_length (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) :
    (mkOr n g u v).1.length = g.length + 3 := by
  unfold mkOr
  rw [mkNand_length, mkNot_length, mkNot_length]

private lemma mkOr_valid (n : ℕ) (g : List (ℕ × ℕ)) (u v : ℕ) :
    (mkOr n g u v).2 < n + 2 + (mkOr n g u v).1.length :=
  mkNand_valid n _ _ _

private lemma mkOr_val (n : ℕ) (g : List (ℕ × ℕ)) {u v : ℕ}
    (hv : v < n + 2 + g.length) {x : List Bool} (hx : x.length = n) :
    wireVal (mkOr n g u v).1 x (mkOr n g u v).2 = (wireVal g x u || wireVal g x v) := by
  unfold mkOr
  rw [mkNand_val n _ _ _ hx]
  have h1 : wireVal (mkNot n (mkNot n g u).1 v).1 x (mkNot n g u).2 = !wireVal g x u := by
    rw [wireVal_eq_of_extends (mkNot_extends n _ v) hx (mkNot_valid n g u), mkNot_val n g u hx]
  have h2 : wireVal (mkNot n (mkNot n g u).1 v).1 x (mkNot n (mkNot n g u).1 v).2 =
      !wireVal g x v := by
    rw [mkNot_val n _ v hx, wireVal_eq_of_extends (mkNot_extends n g u) hx hv]
  rw [h1, h2]
  cases wireVal g x u <;> cases wireVal g x v <;> rfl

private def mkOrList (n : ℕ) : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ) × ℕ
  | g, [] => (g, 0)
  | g, w :: ws =>
    let r := mkOrList n g ws
    mkOr n r.1 w r.2

private lemma mkOrList_extends (n : ℕ) (g : List (ℕ × ℕ)) (ws : List ℕ) :
    Extends g (mkOrList n g ws).1 := by
  induction ws with
  | nil => exact extends_refl g
  | cons w ws ih => exact extends_trans ih (mkOr_extends n _ _ _)

private lemma mkOrList_length (n : ℕ) (g : List (ℕ × ℕ)) (ws : List ℕ) :
    (mkOrList n g ws).1.length = g.length + 3 * ws.length := by
  induction ws with
  | nil => simp [mkOrList]
  | cons w ws ih =>
    simp only [mkOrList, mkOr_length, ih, List.length_cons]
    omega

private lemma mkOrList_valid (n : ℕ) (g : List (ℕ × ℕ)) (ws : List ℕ) :
    (mkOrList n g ws).2 < n + 2 + (mkOrList n g ws).1.length := by
  cases ws with
  | nil => simp [mkOrList]
  | cons w ws => exact mkOr_valid n _ _ _

private lemma mkOrList_val (n : ℕ) (g : List (ℕ × ℕ)) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < n + 2 + g.length) {x : List Bool} (hx : x.length = n) :
    wireVal (mkOrList n g ws).1 x (mkOrList n g ws).2 = ws.any (fun w => wireVal g x w) := by
  induction ws with
  | nil =>
    simp only [mkOrList, List.any_nil]
    exact wireVal_zero g x
  | cons w ws ih =>
    simp only [mkOrList, List.any_cons]
    have hws' : ∀ u ∈ ws, u < n + 2 + g.length := fun u hu => hws u (List.mem_cons_of_mem w hu)
    have hw : w < n + 2 + g.length := hws w (List.mem_cons_self ..)
    have hr := mkOrList_valid n g ws
    rw [mkOr_val n _ hr hx]
    rw [wireVal_eq_of_extends (mkOrList_extends n g ws) hx hw, ih hws']

private def buildMap {α : Type*} [DecidableEq α]
    (step : List (ℕ × ℕ) → α → List (ℕ × ℕ) × ℕ) :
    List (ℕ × ℕ) → List α → List (ℕ × ℕ) × (α → ℕ)
  | g, [] => (g, fun _ => 0)
  | g, a :: as =>
    let r1 := buildMap step g as
    let r2 := step r1.1 a
    (r2.1, Function.update r1.2 a r2.2)

private lemma buildMap_spec {α : Type*} [DecidableEq α]
    (n K : ℕ) (step : List (ℕ × ℕ) → α → List (ℕ × ℕ) × ℕ)
    (g0 : List (ℕ × ℕ)) (l : List α)
    (hext : ∀ g a, Extends g0 g → a ∈ l → Extends g (step g a).1)
    (hlen : ∀ g a, Extends g0 g → a ∈ l → (step g a).1.length ≤ g.length + K)
    (hval_idx : ∀ g a, Extends g0 g → a ∈ l → (step g a).2 < n + 2 + (step g a).1.length)
    (spec : List Bool → α → Bool)
    (hspec : ∀ (g : List (ℕ × ℕ)) (a : α) (x : List Bool),
      Extends g0 g → a ∈ l → x.length = n →
      wireVal (step g a).1 x (step g a).2 = spec x a) :
    let res := buildMap step g0 l
    Extends g0 res.1 ∧
    res.1.length ≤ g0.length + K * l.length ∧
    (∀ a ∈ l, res.2 a < n + 2 + res.1.length) ∧
    (∀ (x : List Bool), x.length = n → ∀ a ∈ l, wireVal res.1 x (res.2 a) = spec x a) := by
  induction l with
  | nil =>
    refine ⟨extends_refl g0, by simp [buildMap], fun _ h => by simp at h,
      fun _ _ _ h => by simp at h⟩
  | cons a as ih =>
    have hmem_tail : ∀ b, b ∈ as → b ∈ a :: as := fun b hb => List.mem_cons_of_mem a hb
    have hmem_head : a ∈ a :: as := List.mem_cons_self ..
    obtain ⟨hext1, hlen1, hidx1, hspec1⟩ := ih
      (fun g b hg hb => hext g b hg (hmem_tail b hb))
      (fun g b hg hb => hlen g b hg (hmem_tail b hb))
      (fun g b hg hb => hval_idx g b hg (hmem_tail b hb))
      (fun g b x hg hb hx => hspec g b x hg (hmem_tail b hb) hx)
    let r1 := buildMap step g0 as
    let r2 := step r1.1 a
    have hext2 : Extends r1.1 r2.1 := hext r1.1 a hext1 hmem_head
    have hlen2 : r2.1.length ≤ r1.1.length + K := hlen r1.1 a hext1 hmem_head
    have hidx2 : r2.2 < n + 2 + r2.1.length := hval_idx r1.1 a hext1 hmem_head
    refine ⟨extends_trans hext1 hext2, ?_, ?_, ?_⟩
    · change r2.1.length ≤ g0.length + K * (as.length + 1)
      have : K * (as.length + 1) = K * as.length + K := by ring
      dsimp only [r1] at hlen2
      omega
    · intro b hb
      change Function.update r1.2 a r2.2 b < n + 2 + r2.1.length
      by_cases hba : b = a
      · subst hba
        rw [Function.update_self]
        exact hidx2
      · rw [Function.update_of_ne hba]
        have hb_as : b ∈ as := (List.mem_cons.mp hb).resolve_left hba
        have h1 := hidx1 b hb_as
        have hle := extends_length_le hext2
        dsimp only [r1] at hle ⊢
        omega
    · intro x hx b hb
      change wireVal r2.1 x (Function.update r1.2 a r2.2 b) = spec x b
      by_cases hba : b = a
      · subst hba
        rw [Function.update_self]
        exact hspec r1.1 b x hext1 hmem_head hx
      · rw [Function.update_of_ne hba]
        have hb_as : b ∈ as := (List.mem_cons.mp hb).resolve_left hba
        rw [wireVal_eq_of_extends hext2 hx (hidx1 b hb_as)]
        exact hspec1 x hx b hb_as

private lemma poly_eval_le_bound (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * n ^ p.natDegree +
      (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) := by
  let C := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  by_cases hn0 : n = 0
  · subst hn0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have h0 : p.coeff 0 ≤ C :=
      Finset.single_le_sum (f := fun i => p.coeff i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos _))
    dsimp only [C] at h0
    omega
  · have hn1 : 1 ≤ n := by omega
    rw [Polynomial.eval_eq_sum_range]
    have hle : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i ≤
        ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ p.natDegree := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hi')
    rw [← Finset.sum_mul] at hle
    exact hle.trans (Nat.le_add_right _ _)

private lemma linear_plus_poly_le_pow (M A : ℕ) (p : Polynomial ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, n + M * p.eval n + A ≤ n ^ d + d := by
  let C := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  let B := 1 + M * C + (M * C + A)
  refine ⟨p.natDegree + B + 2, fun n => ?_⟩
  have hp := poly_eval_le_bound p n
  have hbase : n + M * p.eval n + A ≤ n + (M * C) * n ^ p.natDegree + (M * C + A) := by
    have h1 : M * p.eval n ≤ M * (C * n ^ p.natDegree + C) := Nat.mul_le_mul_left M hp
    have h2 : M * (C * n ^ p.natDegree + C) = (M * C) * n ^ p.natDegree + M * C := by ring
    omega
  by_cases hn0 : n = 0
  · subst hn0
    have hpow0 : (0 : ℕ) ^ p.natDegree ≤ 1 := by
      cases p.natDegree with
      | zero => simp
      | succ k => simp
    have hmc : (M * C) * 0 ^ p.natDegree ≤ M * C := by
      calc (M * C) * 0 ^ p.natDegree ≤ (M * C) * 1 := Nat.mul_le_mul_left _ hpow0
        _ = M * C := mul_one _
    calc 0 + M * p.eval 0 + A
        ≤ 0 + (M * C) * 0 ^ p.natDegree + (M * C + A) := hbase
      _ ≤ 0 + M * C + (M * C + A) := by omega
      _ ≤ p.natDegree + B + 2 := by dsimp only [B]; omega
      _ ≤ 0 ^ (p.natDegree + B + 2) + (p.natDegree + B + 2) := Nat.le_add_left _ _
  · by_cases hn1 : n = 1
    · subst hn1
      simp only [one_pow, mul_one] at hbase ⊢
      omega
    · have hn2 : 2 ≤ n := by omega
      have h1 : 1 ≤ n ^ (p.natDegree + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : n ≤ n ^ (p.natDegree + 1) := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ (p.natDegree + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : n ^ p.natDegree ≤ n ^ (p.natDegree + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hsum_le : n + (M * C) * n ^ p.natDegree + (M * C + A) ≤
          B * n ^ (p.natDegree + 1) := by
        have ha : (M * C) * n ^ p.natDegree ≤ (M * C) * n ^ (p.natDegree + 1) :=
          Nat.mul_le_mul_left _ h3
        have hb : M * C + A ≤ (M * C + A) * n ^ (p.natDegree + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hB : B * n ^ (p.natDegree + 1) =
            n ^ (p.natDegree + 1) + (M * C) * n ^ (p.natDegree + 1) +
            (M * C + A) * n ^ (p.natDegree + 1) := by
          dsimp only [B]; ring
        omega
      have hBn : B ≤ n ^ B :=
        (Nat.lt_two_pow_self (n := B)).le.trans (Nat.pow_le_pow_left hn2 B)
      have hprod : B * n ^ (p.natDegree + 1) ≤ n ^ (p.natDegree + B + 2) := by
        calc B * n ^ (p.natDegree + 1)
            ≤ n ^ B * n ^ (p.natDegree + 1) := Nat.mul_le_mul_right _ hBn
          _ = n ^ (B + (p.natDegree + 1)) := (pow_add n B (p.natDegree + 1)).symm
          _ ≤ n ^ (p.natDegree + B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

end OMA.P_opg_p_vs_np_R11_H3

theorem OMA.solution : OMA.R_opg_p_vs_np_R11.H3 := by
  open OMA.P_opg_p_vs_np_R11_H3 in
  intro L hTM
  obtain ⟨s, a, δ, acc, p, hobliv, hdec⟩ := hTM
  let init (x : List Bool) : ℤ → Fin (a + 3) := fun i =>
    match i with
    | Int.ofNat k => match x[k]? with | some false => 1 | some true => 2 | none => 0
    | Int.negSucc _ => 0
  let step (c : Fin (s + 1) × (ℤ → Fin (a + 3)) × ℤ) :=
    let r := δ c.1 (c.2.1 c.2.2)
    (r.1, Function.update c.2.1 c.2.2 r.2.1, c.2.2 + (r.2.2.val : ℤ) - 1)
  let allPairs : List (Fin (s + 1) × Fin (a + 3)) :=
    (List.finRange (s + 1)).flatMap fun q => (List.finRange (a + 3)).map fun c => (q, c)
  have hallPairs_mem : ∀ qc : Fin (s + 1) × Fin (a + 3), qc ∈ allPairs := fun qc =>
    List.mem_flatMap.mpr ⟨qc.1, List.mem_finRange qc.1,
      List.mem_map.mpr ⟨qc.2, List.mem_finRange qc.2, rfl⟩⟩
  have hallPairs_len : allPairs.length = (s + 1) * (a + 3) := by
    simp [allPairs, List.length_flatMap, List.sum_replicate]
  let M : ℕ := 2 * (s + 1) * (a + 3) + 3 * (s + 1) * (a + 3) * (s + 1) +
    3 * (s + 1) * (a + 3) * (a + 3)
  obtain ⟨d, hd⟩ := linear_plus_poly_le_pow M (3 * (s + 1)) p
  refine ⟨d, fun n => ?_⟩
  let x0 : List Bool := List.replicate n false
  have hx0_len : x0.length = n := List.length_replicate
  let pos (t : ℕ) : ℤ := (step^[t] (0, init x0, 0)).2.2
  have hpos_eq : ∀ (t : ℕ) (x : List Bool), x.length = n →
      (step^[t] (0, init x, 0)).2.2 = pos t := by
    intro t x hx
    exact hobliv t x x0 (hx.trans hx0_len.symm)
  -- Step 1: Build NOT wires for the n input bits
  let notRes := buildMap (fun g (k : Fin n) => mkNot n g (2 + k.val)) [] (List.finRange n)
  have hnotSpec := buildMap_spec n 1 (fun g (k : Fin n) => mkNot n g (2 + k.val))
    [] (List.finRange n)
    (fun g k _ _ => mkNot_extends n g (2 + k.val))
    (fun g k _ _ => (mkNot_length n g (2 + k.val)).le)
    (fun g k _ _ => mkNot_valid n g (2 + k.val))
    (fun x k => !x[k.val]?.getD false)
    (fun g k x hg _ hx => by
      rw [mkNot_val n g (2 + k.val) hx]
      have hk : k.val < x.length := by omega
      rw [wireVal_input g x hk, List.getElem?_eq_getElem hk]
      rfl)
  let g0 : List (ℕ × ℕ) := notRes.1
  let notW : Fin n → ℕ := notRes.2
  have hg0_len : g0.length ≤ n := by
    have h := hnotSpec.2.1
    simp only [List.length_nil, zero_add, one_mul, List.length_finRange] at h
    exact h
  let sw0 : Fin (s + 1) → ℕ := fun q => if q = 0 then 1 else 0
  let tw0 : ℤ → Fin (a + 3) → ℕ := fun i sym =>
    match i with
    | Int.ofNat k =>
      if hk : k < n then
        if sym = 1 then notW ⟨k, hk⟩
        else if sym = 2 then 2 + k
        else 0
      else
        if sym = 0 then 1 else 0
    | Int.negSucc _ =>
      if sym = 0 then 1 else 0
  -- Step 2: Build the TM simulation circuit step by step for t = 0..p.eval n
  have hsim : ∀ t : ℕ, ∃ (g : List (ℕ × ℕ)) (sw : Fin (s + 1) → ℕ) (tw : ℤ → Fin (a + 3) → ℕ),
      g.length ≤ n + M * t ∧
      (∀ q, sw q < n + 2 + g.length) ∧
      (∀ i sym, tw i sym < n + 2 + g.length) ∧
      (∀ x : List Bool, x.length = n →
        (∀ q, wireVal g x (sw q) = decide ((step^[t] (0, init x, 0)).1 = q)) ∧
        (∀ i sym, wireVal g x (tw i sym) = decide ((step^[t] (0, init x, 0)).2.1 i = sym))) := by
    intro t
    induction t with
    | zero =>
      refine ⟨g0, sw0, tw0, by omega, ?_, ?_, ?_⟩
      · intro q
        dsimp only [sw0]
        split_ifs <;> omega
      · intro i sym
        cases i with
        | ofNat k =>
          dsimp only [tw0]
          by_cases hk : k < n
          · simp only [dif_pos hk]
            split_ifs
            · exact hnotSpec.2.2.1 ⟨k, hk⟩ (List.mem_finRange _)
            · omega
            · omega
          · simp only [dif_neg hk]
            split_ifs <;> omega
        | negSucc _ =>
          dsimp only [tw0]
          split_ifs <;> omega
      · intro x hx
        change (∀ q, wireVal g0 x (sw0 q) = decide ((0 : Fin (s + 1)) = q)) ∧
          (∀ i sym, wireVal g0 x (tw0 i sym) = decide (init x i = sym))
        constructor
        · intro q
          dsimp only [sw0]
          by_cases hq : q = 0
          · subst hq
            rw [if_pos rfl, decide_eq_true rfl]
            exact wireVal_one g0 x
          · rw [if_neg hq, decide_eq_false (Ne.symm hq)]
            exact wireVal_zero g0 x
        · intro i sym
          have h12 : (1 : Fin (a + 3)) ≠ 2 := by
            intro h
            have hv : (1 : Fin (a + 3)).val = (2 : Fin (a + 3)).val := congrArg Fin.val h
            change 1 % (a + 3) = 2 % (a + 3) at hv
            rw [Nat.mod_eq_of_lt (by omega : 1 < a + 3), Nat.mod_eq_of_lt (by omega : 2 < a + 3)] at hv
            omega
          cases i with
          | ofNat k =>
            dsimp only [tw0, init]
            by_cases hk : k < n
            · simp only [dif_pos hk]
              have hkx : k < x.length := by omega
              simp only [List.getElem?_eq_getElem hkx]
              cases hxk : x[k]
              · by_cases h1 : sym = 1
                · subst h1
                  rw [if_pos rfl, decide_eq_true rfl]
                  have hnv := hnotSpec.2.2.2 x hx ⟨k, hk⟩ (List.mem_finRange _)
                  rw [List.getElem?_eq_getElem hkx, hxk] at hnv
                  exact hnv
                · by_cases h2 : sym = 2
                  · subst h2
                    rw [if_neg h1, if_pos rfl, decide_eq_false h12]
                    rw [wireVal_input g0 x hkx, hxk]
                  · rw [if_neg h1, if_neg h2, decide_eq_false (Ne.symm h1)]
                    exact wireVal_zero g0 x
              · by_cases h1 : sym = 1
                · subst h1
                  rw [if_pos rfl, decide_eq_false h12.symm]
                  have hnv := hnotSpec.2.2.2 x hx ⟨k, hk⟩ (List.mem_finRange _)
                  rw [List.getElem?_eq_getElem hkx, hxk] at hnv
                  exact hnv
                · by_cases h2 : sym = 2
                  · subst h2
                    rw [if_neg h1, if_pos rfl, decide_eq_true rfl]
                    rw [wireVal_input g0 x hkx, hxk]
                  · rw [if_neg h1, if_neg h2, decide_eq_false (Ne.symm h2)]
                    exact wireVal_zero g0 x
            · simp only [dif_neg hk]
              have hnone : x[k]? = none := List.getElem?_eq_none (by omega)
              simp only [hnone]
              by_cases h0 : sym = 0
              · subst h0
                rw [if_pos rfl, decide_eq_true rfl]
                exact wireVal_one g0 x
              · rw [if_neg h0, decide_eq_false (Ne.symm h0)]
                exact wireVal_zero g0 x
          | negSucc _ =>
            dsimp only [tw0, init]
            by_cases h0 : sym = 0
            · subst h0
              rw [if_pos rfl, decide_eq_true rfl]
              exact wireVal_one g0 x
            · rw [if_neg h0, decide_eq_false (Ne.symm h0)]
              exact wireVal_zero g0 x
    | succ t ih =>
      obtain ⟨gt, swt, twt, hgt_len, hswt_idx, htwt_idx, hspec_t⟩ := ih
      let p_t : ℤ := pos t
      -- Substep A: pair conjunction wires
      let pairStep (g : List (ℕ × ℕ)) (qc : Fin (s + 1) × Fin (a + 3)) :=
        mkAnd n g (swt qc.1) (twt p_t qc.2)
      let pairRes := buildMap pairStep gt allPairs
      have hpairSpec := buildMap_spec n 2 pairStep gt allPairs
        (fun g qc _ _ => mkAnd_extends n g _ _)
        (fun g qc _ _ => (mkAnd_length n g _ _).le)
        (fun g qc _ _ => mkAnd_valid n g _ _)
        (fun x qc => decide ((step^[t] (0, init x, 0)).1 = qc.1) &&
          decide ((step^[t] (0, init x, 0)).2.1 p_t = qc.2))
        (fun g qc x hg _ hx => by
          rw [mkAnd_val n g _ _ hx]
          rw [wireVal_eq_of_extends hg hx (hswt_idx qc.1),
            wireVal_eq_of_extends hg hx (htwt_idx p_t qc.2)]
          rw [(hspec_t x hx).1 qc.1, (hspec_t x hx).2 p_t qc.2])
      let g1 := pairRes.1
      let pairW := pairRes.2
      -- Substep B: new state wires
      let stateList (q' : Fin (s + 1)) : List ℕ :=
        (allPairs.filter fun qc => (δ qc.1 qc.2).1 == q').map pairW
      let stateStep (g : List (ℕ × ℕ)) (q' : Fin (s + 1)) := mkOrList n g (stateList q')
      let stateRes := buildMap stateStep g1 (List.finRange (s + 1))
      have hstateList_len : ∀ q', (stateList q').length ≤ (s + 1) * (a + 3) := fun q' => by
        dsimp only [stateList]
        rw [List.length_map, ← hallPairs_len]
        exact List.length_filter_le _ _
      have hstateList_valid : ∀ q', ∀ w ∈ stateList q', w < n + 2 + g1.length := by
        intro q' w hw
        obtain ⟨qc, hqc, rfl⟩ := List.mem_map.mp hw
        exact hpairSpec.2.2.1 qc (List.mem_filter.mp hqc).1
      have hstateSpec := buildMap_spec n (3 * (s + 1) * (a + 3)) stateStep g1 (List.finRange (s + 1))
        (fun g q' _ _ => mkOrList_extends n g (stateList q'))
        (fun g q' _ _ => by
          dsimp only [stateStep]
          rw [mkOrList_length]
          have hle := hstateList_len q'
          have : 3 * (stateList q').length ≤ 3 * (s + 1) * (a + 3) := by
            calc 3 * (stateList q').length ≤ 3 * ((s + 1) * (a + 3)) := Nat.mul_le_mul_left 3 hle
              _ = 3 * (s + 1) * (a + 3) := by ring
          omega)
        (fun g q' _ _ => mkOrList_valid n g (stateList q'))
        (fun x q' => decide ((δ (step^[t] (0, init x, 0)).1 ((step^[t] (0, init x, 0)).2.1 p_t)).1 = q'))
        (fun g q' x hg _ hx => by
          dsimp only [stateStep]
          have hvalid : ∀ w ∈ stateList q', w < n + 2 + g.length := fun w hw =>
            lt_of_lt_of_le (hstateList_valid q' w hw) (by have := extends_length_le hg; omega)
          rw [mkOrList_val n g (stateList q') hvalid hx]
          apply Bool.eq_iff_iff.mpr
          rw [List.any_eq_true, decide_eq_true_iff]
          constructor
          · rintro ⟨w, hw, hwt⟩
            obtain ⟨qc, hqc, rfl⟩ := List.mem_map.mp hw
            have hqcf := List.mem_filter.mp hqc
            rw [wireVal_eq_of_extends hg hx (hpairSpec.2.2.1 qc hqcf.1),
              hpairSpec.2.2.2 x hx qc hqcf.1] at hwt
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwt
            rw [hwt.1, hwt.2]
            exact eq_of_beq hqcf.2
          · intro heq
            let qc0 : Fin (s + 1) × Fin (a + 3) :=
              ((step^[t] (0, init x, 0)).1, (step^[t] (0, init x, 0)).2.1 p_t)
            have hmem0 : qc0 ∈ allPairs.filter (fun qc => (δ qc.1 qc.2).1 == q') :=
              List.mem_filter.mpr ⟨hallPairs_mem qc0, beq_iff_eq.mpr heq⟩
            refine ⟨pairW qc0, List.mem_map.mpr ⟨qc0, hmem0, rfl⟩, ?_⟩
            rw [wireVal_eq_of_extends hg hx (hpairSpec.2.2.1 qc0 (hallPairs_mem qc0)),
              hpairSpec.2.2.2 x hx qc0 (hallPairs_mem qc0)]
            simp [qc0])
      let g2 := stateRes.1
      let sw' := stateRes.2
      -- Substep C: new cell symbol wires at cell p_t
      let cellList (c' : Fin (a + 3)) : List ℕ :=
        (allPairs.filter fun qc => (δ qc.1 qc.2).2.1 == c').map pairW
      let cellStep (g : List (ℕ × ℕ)) (c' : Fin (a + 3)) := mkOrList n g (cellList c')
      let cellRes := buildMap cellStep g2 (List.finRange (a + 3))
      have hcellList_len : ∀ c', (cellList c').length ≤ (s + 1) * (a + 3) := fun c' => by
        dsimp only [cellList]
        rw [List.length_map, ← hallPairs_len]
        exact List.length_filter_le _ _
      have hcellList_valid : ∀ c', ∀ w ∈ cellList c', w < n + 2 + g1.length := by
        intro c' w hw
        obtain ⟨qc, hqc, rfl⟩ := List.mem_map.mp hw
        exact hpairSpec.2.2.1 qc (List.mem_filter.mp hqc).1
      have hcellSpec := buildMap_spec n (3 * (s + 1) * (a + 3)) cellStep g2 (List.finRange (a + 3))
        (fun g c' _ _ => mkOrList_extends n g (cellList c'))
        (fun g c' _ _ => by
          dsimp only [cellStep]
          rw [mkOrList_length]
          have hle := hcellList_len c'
          have : 3 * (cellList c').length ≤ 3 * (s + 1) * (a + 3) := by
            calc 3 * (cellList c').length ≤ 3 * ((s + 1) * (a + 3)) := Nat.mul_le_mul_left 3 hle
              _ = 3 * (s + 1) * (a + 3) := by ring
          omega)
        (fun g c' _ _ => mkOrList_valid n g (cellList c'))
        (fun x c' => decide ((δ (step^[t] (0, init x, 0)).1 ((step^[t] (0, init x, 0)).2.1 p_t)).2.1 = c'))
        (fun g c' x hg _ hx => by
          dsimp only [cellStep]
          have hg1g : Extends g1 g := extends_trans hstateSpec.1 hg
          have hvalid : ∀ w ∈ cellList c', w < n + 2 + g.length := fun w hw =>
            lt_of_lt_of_le (hcellList_valid c' w hw) (by have := extends_length_le hg1g; omega)
          rw [mkOrList_val n g (cellList c') hvalid hx]
          apply Bool.eq_iff_iff.mpr
          rw [List.any_eq_true, decide_eq_true_iff]
          constructor
          · rintro ⟨w, hw, hwt⟩
            obtain ⟨qc, hqc, rfl⟩ := List.mem_map.mp hw
            have hqcf := List.mem_filter.mp hqc
            rw [wireVal_eq_of_extends hg1g hx (hpairSpec.2.2.1 qc hqcf.1),
              hpairSpec.2.2.2 x hx qc hqcf.1] at hwt
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwt
            rw [hwt.1, hwt.2]
            exact eq_of_beq hqcf.2
          · intro heq
            let qc0 : Fin (s + 1) × Fin (a + 3) :=
              ((step^[t] (0, init x, 0)).1, (step^[t] (0, init x, 0)).2.1 p_t)
            have hmem0 : qc0 ∈ allPairs.filter (fun qc => (δ qc.1 qc.2).2.1 == c') :=
              List.mem_filter.mpr ⟨hallPairs_mem qc0, beq_iff_eq.mpr heq⟩
            refine ⟨pairW qc0, List.mem_map.mpr ⟨qc0, hmem0, rfl⟩, ?_⟩
            rw [wireVal_eq_of_extends hg1g hx (hpairSpec.2.2.1 qc0 (hallPairs_mem qc0)),
              hpairSpec.2.2.2 x hx qc0 (hallPairs_mem qc0)]
            simp [qc0])
      let g3 := cellRes.1
      let cw' := cellRes.2
      let tw' : ℤ → Fin (a + 3) → ℕ := Function.update twt p_t cw'
      have hext_t3 : Extends gt g3 :=
        extends_trans hpairSpec.1 (extends_trans hstateSpec.1 hcellSpec.1)
      have hext_23 : Extends g2 g3 := hcellSpec.1
      refine ⟨g3, sw', tw', ?_, ?_, ?_, ?_⟩
      · have h1 := hpairSpec.2.1
        have h2 := hstateSpec.2.1
        have h3 := hcellSpec.2.1
        rw [hallPairs_len] at h1
        rw [List.length_finRange] at h2 h3
        have hM : M * (t + 1) = M * t + 2 * ((s + 1) * (a + 3)) +
            3 * (s + 1) * (a + 3) * (s + 1) + 3 * (s + 1) * (a + 3) * (a + 3) := by
          dsimp only [M]; ring
        dsimp only [g1, g2, g3, pairRes, stateRes, cellRes] at h1 h2 h3 ⊢
        omega
      · intro q
        have hq := hstateSpec.2.2.1 q (List.mem_finRange q)
        have hle := extends_length_le hext_23
        dsimp only [g2, g3, sw', stateRes, cellRes] at hq hle ⊢
        omega
      · intro i sym
        dsimp only [tw']
        by_cases hip : i = p_t
        · subst hip
          rw [Function.update_self]
          exact hcellSpec.2.2.1 sym (List.mem_finRange sym)
        · rw [Function.update_of_ne hip]
          have hle := extends_length_le hext_t3
          have := htwt_idx i sym
          omega
      · intro x hx
        have hpos_t : (step^[t] (0, init x, 0)).2.2 = p_t := hpos_eq t x hx
        have hstep_succ : step^[t + 1] (0, init x, 0) = step (step^[t] (0, init x, 0)) :=
          Function.iterate_succ_apply' step t (0, init x, 0)
        constructor
        · intro q
          have hq_eq : (step^[t + 1] (0, init x, 0)).1 =
              (δ (step^[t] (0, init x, 0)).1 ((step^[t] (0, init x, 0)).2.1 p_t)).1 := by
            rw [hstep_succ]; dsimp only [step]; rw [hpos_t]
          rw [hq_eq]
          rw [wireVal_eq_of_extends hext_23 hx (hstateSpec.2.2.1 q (List.mem_finRange q))]
          exact hstateSpec.2.2.2 x hx q (List.mem_finRange q)
        · intro i sym
          have htap_eq : (step^[t + 1] (0, init x, 0)).2.1 i =
              Function.update (step^[t] (0, init x, 0)).2.1 p_t
                (δ (step^[t] (0, init x, 0)).1 ((step^[t] (0, init x, 0)).2.1 p_t)).2.1 i := by
            rw [hstep_succ]; dsimp only [step]; rw [hpos_t]
          rw [htap_eq]
          dsimp only [tw']
          by_cases hip : i = p_t
          · subst hip
            rw [Function.update_self, Function.update_self]
            exact hcellSpec.2.2.2 x hx sym (List.mem_finRange sym)
          · rw [Function.update_of_ne hip, Function.update_of_ne hip]
            rw [wireVal_eq_of_extends hext_t3 hx (htwt_idx i sym)]
            exact (hspec_t x hx).2 i sym
  -- Step 3: Instantiate at T = p.eval n and OR-reduce accepting states
  obtain ⟨gT, swT, _, hgT_len, hswT_idx, _, hspecT⟩ := hsim (p.eval n)
  let accWires : List ℕ := ((List.finRange (s + 1)).filter fun q => acc q).map swT
  let finalRes := mkOrList n gT accWires
  have hacc_valid : ∀ w ∈ accWires, w < n + 2 + gT.length := by
    intro w hw
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
    exact hswT_idx q
  refine ⟨finalRes, ?_, ?_⟩
  · dsimp only [finalRes]
    rw [mkOrList_length]
    have hacc_len : accWires.length ≤ s + 1 := by
      dsimp only [accWires]
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
    have htot : gT.length + 3 * accWires.length ≤ n + M * p.eval n + 3 * (s + 1) := by omega
    exact htot.trans (hd n)
  · intro x hx
    change wireVal finalRes.1 x finalRes.2 = L x
    dsimp only [finalRes]
    rw [mkOrList_val n gT accWires hacc_valid hx]
    rw [← hdec x, hx]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨w, hw, hwt⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      have hqf := List.mem_filter.mp hq
      rw [(hspecT x hx).1 q, decide_eq_true_iff] at hwt
      change acc (step^[p.eval n] (0, init x, 0)).1 = true
      rw [hwt]
      exact hqf.2
    · intro hacc_t
      let qT := (step^[p.eval n] (0, init x, 0)).1
      refine ⟨swT qT, List.mem_map.mpr ⟨qT, List.mem_filter.mpr ⟨List.mem_finRange qT, hacc_t⟩, rfl⟩, ?_⟩
      rw [(hspecT x hx).1 qT]
      simp [qT]
