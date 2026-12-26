import OMAReductions.R_ComplexityTheory_P_ne_NP_R15
import Mathlib

-- Credit: @Zauberio

/-!
# Goldwasser–Sipser (1986): `Graph Non-Isomorphism ∉ P` implies `AM ⊄ P`

This reduction formalizes the classic Goldwasser–Sipser (STOC 1986) private-to-public-coin
Arthur–Merlin protocol for Graph Non-Isomorphism (`GNI ∈ AM`), proving directly inside `main`
that `GNI` has an Arthur–Merlin protocol meeting the exact small-error definition of
`OMA.R_ComplexityTheory_P_ne_NP_R15.H4`:

An instance `x : List Bool` encodes a vertex count `n ≥ 2` (in unary) followed by two `n × n`
adjacency bit-matrices `G₀, G₁ : List Bool` of length `n * n` each (`2 * n * n` bits total).
The language `GNI` (`L x = true`) holds iff `x` is valid and `G₀ ≇ G₁` as directed graphs.

## Protocol and Proof of `main`

For a valid instance `(n, G₀, G₁)`, consider the set of orbit-automorphism pairs
`S(G₀, G₁) = {(H, σ) | (H ≅ G₀ ∨ H ≅ G₁) ∧ σ ∈ Aut(H)}`. By double-counting triples
`(H, σ, π)` with `H = π · G` and `σ ∈ Aut(H)` (`card_orb_aut`), each orbit-automorphism set
has cardinality exactly `n!` regardless of `|Aut(G)|`:
* If `G₀ ≅ G₁`, the two sets coincide, so `|S(G₀, G₁)| = n!`.
* If `G₀ ≇ G₁`, the two sets are disjoint, so `|S(G₀, G₁)| = 2 · n!`.

Repeating independently `t = 8 n + 80 = 2 r` times amplifies this factor-of-2 gap to `2^t`:
`|S(G₀, G₁)^t| = (n!)^t` if `G₀ ≅ G₁`, versus `2^t (n!)^t` if `G₀ ≇ G₁`.
Arthur samples a random binary Toeplitz hash function `h_r : {0,1}^D → {0,1}^k` (with
`D = 2 t n²` and `k = r (⌊log₂ (n!²)⌋ + 1) + 2 n + 20`), and Merlin answers with `t` tuples
`(H_c, σ_c, b_c, π_c)` certifying `(H_c, σ_c) ∈ S(G₀, G₁)` whose canonical `D`-bit encoding
hashes to `0^k`.

* Pairwise uniformity of the Toeplitz hash (`toeplitz_uniform_one`, `toeplitz_uniform_two`)
  is proved via a lower-triangular bijection on `Fin k → Bool`.
* **Soundness (`G₀ ≅ G₁`)**: a union bound gives `4 (m + 1) |B| ≤ 2^m`.
* **Completeness (`G₀ ≇ G₁`)**: the second-moment method (`second_moment_zero_bound`) gives
  `|B| · |U| ≤ 2^m · 2^k`, yielding `4 (m + 1) |B| ≤ 2^m`.

* `H1` (provable): the Goldwasser–Sipser verifier `V` is polynomial-time.
* `H2` (open core, `GNI ∉ P`): Graph Non-Isomorphism is not in `P`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R15_H4_R1

open ComplexityTheory BitstringEncoding

/-- The Goldwasser–Sipser `AM` verifier for Graph Non-Isomorphism is polynomial-time. -/
def H1 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let isPerm (n : ℕ) (P : List Bool) : Bool :=
    (List.range n).all (fun i => ((List.range n).any fun j => P[i * n + j]?.getD false) &&
      (List.range n).all fun j1 => (List.range n).all fun j2 =>
        !(P[i * n + j1]?.getD false && P[i * n + j2]?.getD false) || decide (j1 = j2)) &&
    (List.range n).all fun j => (List.range n).all fun i1 => (List.range n).all fun i2 =>
      !(P[i1 * n + j]?.getD false && P[i2 * n + j]?.getD false) || decide (i1 = i2)
  let isIso (n : ℕ) (P A B : List Bool) : Bool :=
    (List.range n).all fun i => (List.range n).all fun j => (List.range n).all fun u => (List.range n).all fun v =>
      !(P[i * n + u]?.getD false && P[j * n + v]?.getD false) || (A[i * n + j]?.getD false == B[u * n + v]?.getD false)
  let V : List Bool × List Bool → Bool := fun zw =>
    match undelimit zw.1 with
    | none => false
    | some (x, r) =>
      match unary x with
      | none => false
      | some (n, bs) =>
        let N := n * n; let t := 8 * n + 80; let bsz := 3 * N + 1; let D := t * (2 * N)
        let k := (4 * n + 40) * (Nat.log 2 (n.factorial * n.factorial) + 1) + (2 * n + 20)
        decide (2 ≤ n) && decide (bs.length = 2 * N) &&
        let G0 := bs.take N; let G1 := bs.drop N
        (List.range t).all (fun c =>
          let blk := zw.2.drop (c * bsz); let H := blk.take N; let S := (blk.drop N).take N
          let b := blk[2 * N]?.getD false; let P := (blk.drop (2 * N + 1)).take N
          isPerm n S && isIso n S H H && isPerm n P && isIso n P H (if b then G1 else G0)) &&
        let z := (List.range t).flatMap fun c => (zw.2.drop (c * bsz)).take (2 * N)
        (List.range k).all fun i =>
          !((List.range D).foldl (fun acc j => xor acc (r[i + j]?.getD false && z[j]?.getD false))
            (r[D + k + i]?.getD false))
  IsPolyTime V

/-- Graph Non-Isomorphism (`GNI`) is not in `P`: no polynomial-time algorithm decides whether
two `n`-vertex directed graphs (given as `n × n` adjacency matrices after unary `n ≥ 2`) are
non-isomorphic. -/
def H2 : Prop :=
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let L : DecisionProblem := fun x =>
    match unary x with
    | none => false
    | some (n, bs) =>
      decide (2 ≤ n ∧ bs.length = 2 * n * n ∧
        ¬ ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n,
          bs[i.1 * n + j.1]? = bs[n * n + (e i).1 * n + (e j).1]?)
  L ∉ P

/- ### Arithmetic and parameter bounds -/

theorem unary_length (x : List Bool) (n : ℕ) (bs : List Bool)
    (h : List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r)) x =
      some (n, bs)) :
    x.length = n + 1 + bs.length := by
  induction x generalizing n bs with
  | nil => simp at h
  | cons b r ih =>
    dsimp only at h
    cases b with
    | false =>
      simp only [cond_false, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp; omega
    | true =>
      simp only [cond_true, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨n', bs'⟩, hr, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have := ih n' bs' hr
      simp; omega

theorem fact_lt_two_pow_sq (n : ℕ) (hn : 2 ≤ n) : n.factorial < 2 ^ (n * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have h1 : k + 1 ≤ 2 ^ (2 * k + 1) := by
      have hlt : 2 * k + 1 < 2 ^ (2 * k + 1) := Nat.lt_two_pow_self
      omega
    calc (k + 1) * k.factorial
        < 2 ^ (2 * k + 1) * 2 ^ (k * k) := Nat.mul_lt_mul_of_le_of_lt h1 ih (by positivity)
      _ = 2 ^ (2 * k + 1 + k * k) := (pow_add 2 _ _).symm
      _ = 2 ^ ((k + 1) * (k + 1)) := by congr 1; ring

theorem log2_factSq_succ_le (n : ℕ) (hn : 2 ≤ n) :
    Nat.log 2 (n.factorial * n.factorial) + 1 ≤ 2 * (n * n) := by
  have hf := fact_lt_two_pow_sq n hn
  have hsq : n.factorial * n.factorial < 2 ^ (2 * (n * n)) := by
    calc n.factorial * n.factorial
        < 2 ^ (n * n) * 2 ^ (n * n) := Nat.mul_lt_mul'' hf hf
      _ = 2 ^ (n * n + n * n) := (pow_add 2 _ _).symm
      _ = 2 ^ (2 * (n * n)) := by congr 1; ring
  have hlt : Nat.log 2 (n.factorial * n.factorial) < 2 * (n * n) :=
    Nat.log_lt_of_lt_pow (by positivity) hsq
  omega

theorem pow4_le_two_mul_four_pow (n : ℕ) : n ^ 4 ≤ 2 * 4 ^ n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hstep : (k + 1) ^ 4 ≤ 4 * k ^ 4 := by
        have h1 : 3 ≤ k := hk
        have h2 : 3 * k ≤ k * k := by nlinarith
        have h3 : 3 * k ^ 2 ≤ k ^ 3 := by nlinarith
        have h4 : 3 * k ^ 3 ≤ k ^ 4 := by nlinarith
        nlinarith
      calc (k + 1) ^ 4 ≤ 4 * k ^ 4 := hstep
        _ ≤ 4 * (2 * 4 ^ k) := Nat.mul_le_mul_left 4 ih
        _ = 2 * 4 ^ (k + 1) := by rw [pow_succ']; ring

theorem margin_bound (n : ℕ) (hn : 2 ≤ n) :
    8 * ((16 * (n + 1 + 2 * (n * n)) ^ 2 + 164 * (n + 1 + 2 * (n * n)) + 40) + 1) ≤
      2 ^ (2 * n + 20) := by
  set L := n + 1 + 2 * (n * n)
  have hsq : n * n = n ^ 2 := (sq n).symm
  have hL : L ≤ 3 * n ^ 2 := by dsimp only [L]; nlinarith [hsq]
  have hpoly : 16 * L ^ 2 + 164 * L + 41 ≤ 270 * n ^ 4 := by
    have hL2 : L ^ 2 ≤ 9 * n ^ 4 := by nlinarith
    have hn2_ge : 4 ≤ n ^ 2 := by nlinarith
    have hn2 : 4 * n ^ 2 ≤ n ^ 4 := by nlinarith
    have h41 : 16 ≤ n ^ 4 := by nlinarith
    nlinarith
  have hpow4 := pow4_le_two_mul_four_pow n
  have hfour : 4 ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  calc 8 * (16 * L ^ 2 + 164 * L + 40 + 1)
      ≤ 8 * (270 * n ^ 4) := by omega
    _ = 2160 * n ^ 4 := by ring
    _ ≤ 2160 * (2 * 4 ^ n) := Nat.mul_le_mul_left 2160 hpow4
    _ = 4320 * 2 ^ (2 * n) := by rw [hfour]; ring
    _ ≤ 2 ^ 20 * 2 ^ (2 * n) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ (2 * n + 20) := by rw [← pow_add, add_comm]

theorem coins_bound (n : ℕ) (hn : 2 ≤ n) :
    (8 * n + 80) * (2 * (n * n)) +
      2 * ((4 * n + 40) * (Nat.log 2 (n.factorial * n.factorial) + 1) + (2 * n + 20)) ≤
      16 * (n + 1 + 2 * (n * n)) ^ 2 + 164 * (n + 1 + 2 * (n * n)) + 40 := by
  have hA := log2_factSq_succ_le n hn
  set L := n + 1 + 2 * (n * n)
  have h1 : 2 * (n * n) ≤ L := by omega
  have h2 : n ≤ L := by omega
  have h3 : n * (2 * (n * n)) ≤ L ^ 2 := by nlinarith
  nlinarith

theorem witness_bound (n : ℕ) (hn : 2 ≤ n) :
    (8 * n + 80) * (3 * (n * n) + 1) ≤
      12 * (n + 1 + 2 * (n * n)) ^ 2 + 128 * (n + 1 + 2 * (n * n)) + 80 := by
  set L := n + 1 + 2 * (n * n)
  have h1 : 2 * (n * n) ≤ L := by omega
  have h2 : n ≤ L := by omega
  have h3 : n * (2 * (n * n)) ≤ L ^ 2 := by nlinarith
  nlinarith

/- ### Orbit-automorphism counting (`|{(H, σ) | H ≅ G ∧ σ ∈ Aut(H)}| = n!`) -/

theorem card_orb_aut (n : ℕ) (G : Fin n × Fin n → Bool) :
    (Finset.univ.filter (fun p : (Fin n × Fin n → Bool) × Equiv.Perm (Fin n) =>
      (∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, p.1 (i, j) = G (π i, π j)) ∧
      (∀ i j : Fin n, p.1 (i, j) = p.1 (p.2 i, p.2 j)))).card = n.factorial := by
  classical
  set U := Finset.univ.filter (fun p : (Fin n × Fin n → Bool) × Equiv.Perm (Fin n) =>
      (∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, p.1 (i, j) = G (π i, π j)) ∧
      (∀ i j : Fin n, p.1 (i, j) = p.1 (p.2 i, p.2 j)))
  set AutG := Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      ∀ i j : Fin n, G (i, j) = G (τ i, τ j))
  set T := Finset.univ.filter (fun q : ((Fin n × Fin n → Bool) × Equiv.Perm (Fin n)) × Equiv.Perm (Fin n) =>
      (∀ i j : Fin n, q.1.1 (i, j) = G (q.2 i, q.2 j)) ∧
      (∀ i j : Fin n, q.1.1 (i, j) = q.1.1 (q.1.2 i, q.1.2 j)))
  have hAutPos : 0 < AutG.card := by
    apply Finset.card_pos.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => rfl⟩⟩
  -- Count 1: `T` is in bijection with `Perm (Fin n) ×ˢ AutG`
  have hT1 : T.card = n.factorial * AutG.card := by
    have hbij : T.card = ((Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ AutG).card := by
      refine Finset.card_nbij'
        (fun q => (q.2, q.2 * q.1.2 * q.2⁻¹))
        (fun p => ((fun ij => G (p.1 ij.1, p.1 ij.2), p.1⁻¹ * p.2 * p.1), p.1))
        ?_ ?_ ?_ ?_
      · intro q hq
        simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
          AutG, Finset.coe_filter, Set.mem_ofPred_eq]
        refine ⟨Finset.mem_univ _, fun i j => ?_⟩
        have hinv : ∀ a : Fin n, q.2 (q.2⁻¹ a) = a := fun a => by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
        have h1 := hq.1 (q.2⁻¹ i) (q.2⁻¹ j)
        have h2 := hq.2 (q.2⁻¹ i) (q.2⁻¹ j)
        have h3 := hq.1 (q.1.2 (q.2⁻¹ i)) (q.1.2 (q.2⁻¹ j))
        simp only [Equiv.Perm.mul_apply, hinv] at h1 h3 ⊢
        rw [← h1, h2, h3]
      · intro p hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
          AutG, Finset.coe_filter, Set.mem_ofPred_eq] at hp
        simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        refine ⟨fun _ _ => trivial, fun i j => ?_⟩
        have hinv : ∀ a : Fin n, p.1 (p.1⁻¹ a) = a := fun a => by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
        simp only [Equiv.Perm.mul_apply, hinv]
        exact hp.2 (p.1 i) (p.1 j)
      · intro q hq
        simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · funext ⟨i, j⟩; exact (hq.1 i j).symm
        · group
      · intro p _
        exact Prod.ext rfl (by group)
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  -- Count 2: fiber over each `(H, σ) ∈ U` has cardinality `AutG.card`
  have hT2 : T.card = U.card * AutG.card := by
    have hpart : T.card = ∑ p ∈ U,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          ∀ i j : Fin n, p.1 (i, j) = G (π i, π j))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_nbij'
        (fun q => ⟨q.1, q.2⟩)
        (fun s => (s.1, s.2))
        ?_ ?_ ?_ ?_
      · intro q hq
        simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, U, Finset.coe_filter, Finset.mem_univ,
          true_and, Set.mem_ofPred_eq]
        exact ⟨⟨⟨q.2, hq.1⟩, hq.2⟩, hq.1⟩
      · intro s hs
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, U, Finset.coe_filter, Finset.mem_univ,
          true_and, Set.mem_ofPred_eq] at hs
        simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨hs.2, hs.1.2⟩
      · intro q _; rfl
      · intro s _; rfl
    rw [hpart]
    have hfib : ∀ p ∈ U,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          ∀ i j : Fin n, p.1 (i, j) = G (π i, π j))).card = AutG.card := by
      intro p hp
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨π₀, hπ₀⟩, _⟩ := hp
      refine Finset.card_nbij' (fun π => π * π₀⁻¹) (fun τ => τ * π₀) ?_ ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, AutG] at hπ ⊢
        intro i j
        have hinv : ∀ a : Fin n, π₀ (π₀⁻¹ a) = a := fun a => by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
        simp only [Equiv.Perm.mul_apply]
        have h1 := hπ₀ (π₀⁻¹ i) (π₀⁻¹ j)
        have h2 := hπ (π₀⁻¹ i) (π₀⁻¹ j)
        rw [hinv, hinv] at h1
        rw [← h1, h2]
      · intro τ hτ
        simp only [AutG, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hτ ⊢
        intro i j
        simp only [Equiv.Perm.mul_apply]
        rw [hπ₀ i j, hτ (π₀ i) (π₀ j)]
      · intro π _; group
      · intro τ _; group
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  exact Nat.eq_of_mul_eq_mul_right hAutPos (hT2.symm.trans hT1)

theorem card_union_orb_aut (n : ℕ) (G0 G1 : Fin n × Fin n → Bool) :
    let U0 := Finset.univ.filter (fun p : (Fin n × Fin n → Bool) × Equiv.Perm (Fin n) =>
      (∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, p.1 (i, j) = G0 (π i, π j)) ∧
      (∀ i j : Fin n, p.1 (i, j) = p.1 (p.2 i, p.2 j)))
    let U1 := Finset.univ.filter (fun p : (Fin n × Fin n → Bool) × Equiv.Perm (Fin n) =>
      (∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, p.1 (i, j) = G1 (π i, π j)) ∧
      (∀ i j : Fin n, p.1 (i, j) = p.1 (p.2 i, p.2 j)))
    ((∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n, G0 (i, j) = G1 (e i, e j)) →
      (U0 ∪ U1).card = n.factorial) ∧
    ((¬ ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n, G0 (i, j) = G1 (e i, e j)) →
      (U0 ∪ U1).card = 2 * n.factorial) := by
  classical
  dsimp only
  set U0 := Finset.univ.filter (fun p : (Fin n × Fin n → Bool) × Equiv.Perm (Fin n) =>
      (∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, p.1 (i, j) = G0 (π i, π j)) ∧
      (∀ i j : Fin n, p.1 (i, j) = p.1 (p.2 i, p.2 j)))
  set U1 := Finset.univ.filter (fun p : (Fin n × Fin n → Bool) × Equiv.Perm (Fin n) =>
      (∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, p.1 (i, j) = G1 (π i, π j)) ∧
      (∀ i j : Fin n, p.1 (i, j) = p.1 (p.2 i, p.2 j)))
  have h0 : U0.card = n.factorial := card_orb_aut n G0
  have h1 : U1.card = n.factorial := card_orb_aut n G1
  constructor
  · rintro ⟨e, he⟩
    have heq : U0 = U1 := by
      ext ⟨H, σ⟩
      simp only [U0, U1, Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
      intro _
      constructor
      · rintro ⟨π, hπ⟩
        refine ⟨e * π, fun i j => ?_⟩
        simp only [Equiv.Perm.mul_apply]
        rw [hπ i j, he (π i) (π j)]
      · rintro ⟨π, hπ⟩
        refine ⟨e⁻¹ * π, fun i j => ?_⟩
        have hinv : ∀ a : Fin n, e (e⁻¹ a) = a := fun a => by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
        simp only [Equiv.Perm.mul_apply]
        rw [hπ i j, he (e⁻¹ (π i)) (e⁻¹ (π j)), hinv, hinv]
    rw [heq, Finset.union_idempotent, h1]
  · intro hne
    have hdisj : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]
      intro ⟨H, σ⟩ hp0 hp1
      simp only [U0, U1, Finset.mem_filter, Finset.mem_univ, true_and] at hp0 hp1
      obtain ⟨⟨π0, hπ0⟩, _⟩ := hp0
      obtain ⟨⟨π1, hπ1⟩, _⟩ := hp1
      apply hne
      refine ⟨π1 * π0⁻¹, fun i j => ?_⟩
      have hinv : ∀ a : Fin n, π0 (π0⁻¹ a) = a := fun a => by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
      simp only [Equiv.Perm.mul_apply]
      have a := hπ0 (π0⁻¹ i) (π0⁻¹ j)
      have b := hπ1 (π0⁻¹ i) (π0⁻¹ j)
      rw [hinv, hinv] at a
      rw [← a, b]
    rw [Finset.card_union_of_disjoint hdisj, h0, h1, two_mul]

/- ### Bit-list `foldl xor` and binary Toeplitz 2-universal hashing -/

theorem foldl_xor_init {α : Type} (f : α → Bool) (init : Bool) (l : List α) :
    l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

theorem foldl_xor_xor {α : Type} (f g : α → Bool) (l : List α) :
    xor (l.foldl (fun acc x => xor acc (f x)) false) (l.foldl (fun acc x => xor acc (g x)) false) =
      l.foldl (fun acc x => xor acc (xor (f x) (g x))) false := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init f (f a), foldl_xor_init g (g a), foldl_xor_init (fun x => xor (f x) (g x)) (xor (f a) (g a)), ← ih]
    cases f a <;> cases g a <;>
      cases xs.foldl (fun acc x => xor acc (f x)) false <;>
      cases xs.foldl (fun acc x => xor acc (g x)) false <;> rfl

theorem foldl_xor_congr {α : Type} {f g : α → Bool} {l : List α} (h : ∀ x ∈ l, f x = g x)
    (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init = l.foldl (fun acc x => xor acc (g x)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rw [h a List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx)) _

theorem foldl_xor_false_of_zero {α : Type} {f : α → Bool} {l : List α} (h : ∀ x ∈ l, f x = false) :
    l.foldl (fun acc x => xor acc (f x)) false = false := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons, h a List.mem_cons_self, Bool.false_xor]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

theorem foldl_xor_range_split (D j0 : ℕ) (hj0 : j0 < D) (f : ℕ → Bool)
    (hhi : ∀ j, j0 < j → j < D → f j = false) :
    (List.range D).foldl (fun acc j => xor acc (f j)) false =
      xor (f j0) ((List.range j0).foldl (fun acc j => xor acc (f j)) false) := by
  have hsplit : List.range D = List.range j0 ++ j0 :: ((List.range (D - (j0 + 1))).map (· + (j0 + 1))) := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      simp only [List.getElem_range]
      by_cases hlt : idx < j0
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        by_cases heq : idx = j0
        · subst heq; simp
        · rw [List.getElem_cons]
          have hne0 : idx - j0 ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte, List.getElem_map, List.getElem_range]
          omega
  rw [hsplit, List.foldl_append, List.foldl_cons, foldl_xor_init f]
  have htail : ((List.range (D - (j0 + 1))).map (· + (j0 + 1))).foldl (fun acc j => xor acc (f j)) false = false := by
    apply foldl_xor_false_of_zero
    intro j hj
    simp only [List.mem_map, List.mem_range] at hj
    rcases hj with ⟨a, ha, rfl⟩
    exact hhi _ (by omega) (by omega)
  rw [htail, Bool.xor_false, Bool.xor_comm]

theorem testBit_ofBits (l : List Bool) (i : ℕ) :
    (l.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0).testBit i = l[i]?.getD false := by
  induction l generalizing i with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldr_cons]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, List.getElem?_cons_zero, Option.getD_some]
      cases b <;> simp [Nat.add_mul_mod_self_left]
    | succ k =>
      simp only [Nat.testBit_succ, List.getElem?_cons_succ]
      have hdiv : (b.toNat + 2 * xs.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0) / 2 =
          xs.foldr (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0 := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, ih]

theorem card_range_two_pow_filter (m : ℕ) (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    ((Finset.range (2 ^ m)).filter fun r => P (fun i => r.testBit i.1)).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_nbij'
    (fun r i => r.testBit i.1)
    (fun f => ((List.range m).map (fun i => if h : i < m then f ⟨i, h⟩ else false)).foldr
      (fun (b : Bool) (acc : ℕ) => b.toNat + 2 * acc) 0)
    ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_range, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    exact hr.2
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_range, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    constructor
    · have hlt := OMA.R_ComplexityTheory_P_ne_NP_R15.ofBits_lt
        ((List.range m).map (fun i => if h : i < m then f ⟨i, h⟩ else false))
      simpa using hlt
    · convert hf using 1
      funext ⟨i, hi⟩
      rw [testBit_ofBits]
      simp [hi]
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr
    dsimp only
    have hcongr : (List.range m).map (fun i => if _ : i < m then r.testBit i else false) =
        (List.range m).map r.testBit := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp [hi]
    rw [hcongr]
    exact OMA.R_ComplexityTheory_P_ne_NP_R15.ofBits_bits m r hr.1
  · intro f _
    funext ⟨i, hi⟩
    dsimp only
    rw [testBit_ofBits]
    simp [hi]

theorem toeplitz_uniform_one (D k m : ℕ) (hDkm : D + 2 * k ≤ m) (z : Fin D → Bool) :
    (Finset.univ.filter (fun r : Fin m → Bool =>
      ∀ i : Fin k, (List.range D).foldl
        (fun acc j => xor acc (if h : j < D then r ⟨i.1 + j, by omega⟩ && z ⟨j, h⟩ else false))
        (r ⟨D + k + i.1, by omega⟩) = false)).card * 2 ^ k = 2 ^ m := by
  classical
  set A := Finset.univ.filter (fun r : Fin m → Bool =>
      ∀ i : Fin k, (List.range D).foldl
        (fun acc j => xor acc (if h : j < D then r ⟨i.1 + j, by omega⟩ && z ⟨j, h⟩ else false))
        (r ⟨D + k + i.1, by omega⟩) = false)
  have hbij : (A ×ˢ (Finset.univ : Finset (Fin k → Bool))).card =
      (Finset.univ : Finset (Fin m → Bool)).card := by
    refine Finset.card_nbij'
      (fun p idx =>
        if h : D + k ≤ idx.1 ∧ idx.1 < D + 2 * k then
          xor (p.1 idx) (p.2 ⟨idx.1 - (D + k), by omega⟩)
        else p.1 idx)
      (fun r =>
        (fun idx =>
          if h : D + k ≤ idx.1 ∧ idx.1 < D + 2 * k then
            (List.range D).foldl
              (fun acc j => xor acc (if hj : j < D then r ⟨(idx.1 - (D + k)) + j, by omega⟩ && z ⟨j, hj⟩ else false))
              false
          else r idx,
         fun i =>
          (List.range D).foldl
            (fun acc j => xor acc (if hj : j < D then r ⟨i.1 + j, by omega⟩ && z ⟨j, hj⟩ else false))
            (r ⟨D + k + i.1, by omega⟩)))
      ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro r _
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, and_true,
        A, Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      have hidx : D + k ≤ D + k + i.1 ∧ D + k + i.1 < D + 2 * k := by omega
      rw [dif_pos hidx]
      simp only [Nat.add_sub_cancel_left]
      rw [foldl_xor_init]
      have hcongr : (List.range D).foldl
          (fun acc j => xor acc (if hj : j < D then
            (if h : D + k ≤ i.1 + j ∧ i.1 + j < D + 2 * k then
              (List.range D).foldl
                (fun acc j' => xor acc (if hj' : j' < D then r ⟨(i.1 + j - (D + k)) + j', by omega⟩ && z ⟨j', hj'⟩ else false))
                false
            else r ⟨i.1 + j, by omega⟩) && z ⟨j, hj⟩ else false)) false =
          (List.range D).foldl
            (fun acc j => xor acc (if hj : j < D then r ⟨i.1 + j, by omega⟩ && z ⟨j, hj⟩ else false)) false := by
        apply foldl_xor_congr
        intro j hj
        rw [List.mem_range] at hj
        have hnot : ¬ (D + k ≤ i.1 + j ∧ i.1 + j < D + 2 * k) := by omega
        simp [hj, hnot]
      rw [hcongr, Bool.xor_self]
    · intro p hp
      simp only [Finset.coe_product, Set.mem_prod, A, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq] at hp
      refine Prod.ext ?_ ?_
      · funext idx
        dsimp only
        by_cases h : D + k ≤ idx.1 ∧ idx.1 < D + 2 * k
        · rw [dif_pos h]
          have hcongr : (List.range D).foldl
              (fun acc j => xor acc (if hj : j < D then
                (if h' : D + k ≤ (idx.1 - (D + k)) + j ∧ (idx.1 - (D + k)) + j < D + 2 * k then
                  xor (p.1 ⟨(idx.1 - (D + k)) + j, by omega⟩) (p.2 ⟨(idx.1 - (D + k)) + j - (D + k), by omega⟩)
                else p.1 ⟨(idx.1 - (D + k)) + j, by omega⟩) && z ⟨j, hj⟩ else false)) false =
              (List.range D).foldl
                (fun acc j => xor acc (if hj : j < D then p.1 ⟨(idx.1 - (D + k)) + j, by omega⟩ && z ⟨j, hj⟩ else false)) false := by
            apply foldl_xor_congr
            intro j hj
            rw [List.mem_range] at hj
            have hnot : ¬ (D + k ≤ (idx.1 - (D + k)) + j ∧ (idx.1 - (D + k)) + j < D + 2 * k) := by omega
            simp [hj, hnot]
          rw [hcongr]
          have hp_i := hp.1 ⟨idx.1 - (D + k), by omega⟩
          rw [foldl_xor_init] at hp_i
          have heqidx : (⟨D + k + (idx.1 - (D + k)), by omega⟩ : Fin m) = idx := by
            ext; dsimp only; omega
          rw [heqidx] at hp_i
          cases h1 : p.1 idx <;> cases h2 : (List.range D).foldl
              (fun acc j => xor acc (if hj : j < D then p.1 ⟨idx.1 - (D + k) + j, by omega⟩ && z ⟨j, hj⟩ else false)) false <;>
            simp_all
        · rw [dif_neg h, dif_neg h]
      · funext i
        dsimp only
        have hidx : D + k ≤ D + k + i.1 ∧ D + k + i.1 < D + 2 * k := by omega
        rw [dif_pos hidx]
        simp only [Nat.add_sub_cancel_left]
        rw [foldl_xor_init]
        have hcongr : (List.range D).foldl
            (fun acc j => xor acc (if hj : j < D then
              (if h' : D + k ≤ i.1 + j ∧ i.1 + j < D + 2 * k then
                xor (p.1 ⟨i.1 + j, by omega⟩) (p.2 ⟨i.1 + j - (D + k), by omega⟩)
              else p.1 ⟨i.1 + j, by omega⟩) && z ⟨j, hj⟩ else false)) false =
            (List.range D).foldl
              (fun acc j => xor acc (if hj : j < D then p.1 ⟨i.1 + j, by omega⟩ && z ⟨j, hj⟩ else false)) false := by
          apply foldl_xor_congr
          intro j hj
          rw [List.mem_range] at hj
          have hnot : ¬ (D + k ≤ i.1 + j ∧ i.1 + j < D + 2 * k) := by omega
          simp [hj, hnot]
        rw [hcongr]
        have hp_i := hp.1 i
        rw [foldl_xor_init] at hp_i
        have hfin : (⟨i.1, by omega⟩ : Fin k) = i := Fin.eta i _
        rw [hfin, Bool.xor_assoc, Bool.xor_comm (p.2 i), ← Bool.xor_assoc, hp_i, Bool.false_xor]
    · intro r _
      funext idx
      dsimp only
      by_cases h : D + k ≤ idx.1 ∧ idx.1 < D + 2 * k
      · rw [dif_pos h, dif_pos h]
        have heqidx : (⟨D + k + (idx.1 - (D + k)), by omega⟩ : Fin m) = idx := by
          ext; dsimp only; omega
        rw [heqidx]
        conv_lhs =>
          arg 2; rw [foldl_xor_init]
        rw [← Bool.xor_assoc, Bool.xor_comm _ (r idx), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dif_neg h, dif_neg h]
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at hbij
  exact hbij

theorem toeplitz_uniform_two (D k m : ℕ) (hDkm : D + 2 * k ≤ m)
    (z1 z2 : Fin D → Bool) (hne : z1 ≠ z2) :
    (Finset.univ.filter (fun r : Fin m → Bool =>
      (∀ i : Fin k, (List.range D).foldl
        (fun acc j => xor acc (if h : j < D then r ⟨i.1 + j, by omega⟩ && z1 ⟨j, h⟩ else false))
        (r ⟨D + k + i.1, by omega⟩) = false) ∧
      (∀ i : Fin k, (List.range D).foldl
        (fun acc j => xor acc (if h : j < D then r ⟨i.1 + j, by omega⟩ && z2 ⟨j, h⟩ else false))
        (r ⟨D + k + i.1, by omega⟩) = false))).card * 2 ^ (2 * k) = 2 ^ m := by
  classical
  have hS : (Finset.univ.filter fun j : Fin D => z1 j ≠ z2 j).Nonempty := by
    by_contra hemp
    apply hne
    funext j
    by_contra hneq
    exact hemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩⟩
  set j0 : Fin D := (Finset.univ.filter fun j : Fin D => z1 j ≠ z2 j).max' hS
  have hj0_ne : z1 j0 ≠ z2 j0 := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
  have hj0_max : ∀ j : Fin D, j0 < j → z1 j = z2 j := by
    intro j hj
    by_contra hneq
    have hmem : j ∈ Finset.univ.filter (fun j : Fin D => z1 j ≠ z2 j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneq⟩
    have hle : j ≤ j0 := Finset.le_max' _ j hmem
    exact not_lt.mpr hle hj
  let H : (Fin m → Bool) → (Fin D → Bool) → Fin k → Bool := fun r z i =>
    (List.range D).foldl
      (fun acc j => xor acc (if h : j < D then r ⟨i.1 + j, by omega⟩ && z ⟨j, h⟩ else false))
      (r ⟨D + k + i.1, by omega⟩)
  let outerPred : Fin m → Prop := fun idx =>
    ¬ ((j0.1 ≤ idx.1 ∧ idx.1 < j0.1 + k) ∨ (D + k ≤ idx.1 ∧ idx.1 < D + 2 * k))
  let Outer := {r : Fin m → Bool // ∀ idx : Fin m, ¬ outerPred idx → r idx = false}
  let maskOuter : (Fin m → Bool) → Outer := fun r =>
    ⟨fun idx => if outerPred idx then r idx else false, fun idx h => by simp [h]⟩
  -- Trivial coordinate-split bijection establishing `|Outer| * 2^(2k) = 2^m`
  let Ψ : (Fin m → Bool) → Outer × (Fin k → Bool) × (Fin k → Bool) := fun r =>
    (maskOuter r, fun i => r ⟨j0.1 + i.1, by omega⟩, fun i => r ⟨D + k + i.1, by omega⟩)
  have hΨ_bij : Function.Bijective Ψ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun t idx =>
      if h1 : j0.1 ≤ idx.1 ∧ idx.1 < j0.1 + k then t.2.1 ⟨idx.1 - j0.1, by omega⟩
      else if h2 : D + k ≤ idx.1 ∧ idx.1 < D + 2 * k then t.2.2 ⟨idx.1 - (D + k), by omega⟩
      else t.1.1 idx, ?_, ?_⟩
    · intro r
      funext idx
      dsimp only [Ψ]
      by_cases h1 : j0.1 ≤ idx.1 ∧ idx.1 < j0.1 + k
      · rw [dif_pos h1]
        exact congrArg r (Fin.ext (by dsimp only; omega))
      · by_cases h2 : D + k ≤ idx.1 ∧ idx.1 < D + 2 * k
        · rw [dif_neg h1, dif_pos h2]
          exact congrArg r (Fin.ext (by dsimp only; omega))
        · have ho : outerPred idx := by simp only [outerPred, not_or]; exact ⟨h1, h2⟩
          rw [dif_neg h1, dif_neg h2]
          simp [maskOuter, ho]
    · rintro ⟨⟨ro, hro⟩, d1, d2⟩
      refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ ?_)
      · funext idx
        by_cases h1 : j0.1 ≤ idx.1 ∧ idx.1 < j0.1 + k
        · have ho : ¬ outerPred idx := by simp [outerPred, h1]
          simp [Ψ, maskOuter, ho, hro idx ho]
        · by_cases h2 : D + k ≤ idx.1 ∧ idx.1 < D + 2 * k
          · have ho : ¬ outerPred idx := by simp [outerPred, h2]
            simp [Ψ, maskOuter, ho, hro idx ho]
          · have ho : outerPred idx := by simp only [outerPred, not_or]; exact ⟨h1, h2⟩
            simp [Ψ, maskOuter, h1, h2, ho]
      · funext i
        have h1 : j0.1 ≤ j0.1 + i.1 ∧ j0.1 + i.1 < j0.1 + k := by omega
        simp [Ψ, h1]
      · funext i
        have h1 : ¬ (j0.1 ≤ D + k + i.1 ∧ D + k + i.1 < j0.1 + k) := by omega
        have h2 : D + k ≤ D + k + i.1 ∧ D + k + i.1 < D + 2 * k := by omega
        simp [Ψ, h1, h2]
  -- Lower-triangular map `Φ`: `(maskOuter r, H r z1, H r z1 ⊕ H r z2)` is injective
  let Φ : (Fin m → Bool) → Outer × (Fin k → Bool) × (Fin k → Bool) := fun r =>
    (maskOuter r, H r z1, fun i => xor (H r z1 i) (H r z2 i))
  have hdiff : ∀ (r : Fin m → Bool) (i : Fin k),
      xor (H r z1 i) (H r z2 i) =
        xor (r ⟨j0.1 + i.1, by omega⟩)
          ((List.range j0.1).foldl (fun acc j => xor acc
            (if h : j < D then r ⟨i.1 + j, by omega⟩ && xor (z1 ⟨j, h⟩) (z2 ⟨j, h⟩) else false)) false) := by
    intro r i
    change xor ((List.range D).foldl _ (r ⟨D + k + i.1, _⟩)) ((List.range D).foldl _ (r ⟨D + k + i.1, _⟩)) = _
    conv_lhs =>
      arg 1; rw [foldl_xor_init]
    conv_lhs =>
      arg 2; rw [foldl_xor_init]
    have hcancel : ∀ a b c : Bool, xor (xor a b) (xor a c) = xor b c := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    rw [hcancel, foldl_xor_xor]
    have hcongr : (List.range D).foldl
        (fun acc j => xor acc (xor (if h : j < D then r ⟨i.1 + j, by omega⟩ && z1 ⟨j, h⟩ else false)
          (if h : j < D then r ⟨i.1 + j, by omega⟩ && z2 ⟨j, h⟩ else false))) false =
        (List.range D).foldl
        (fun acc j => xor acc (if h : j < D then r ⟨i.1 + j, by omega⟩ && xor (z1 ⟨j, h⟩) (z2 ⟨j, h⟩) else false)) false := by
      apply foldl_xor_congr
      intro j hj
      rw [List.mem_range] at hj
      simp only [hj, ↓reduceDIte]
      cases r ⟨i.1 + j, by omega⟩ <;> cases z1 ⟨j, hj⟩ <;> cases z2 ⟨j, hj⟩ <;> rfl
    rw [hcongr]
    rw [foldl_xor_range_split D j0.1 j0.2 _ (fun j hgt hlt => by
      simp only [hlt, ↓reduceDIte]
      have heq := hj0_max ⟨j, hlt⟩ (by exact hgt)
      rw [heq, Bool.xor_self, Bool.and_false])]
    have hxor_j0 : xor (z1 j0) (z2 j0) = true := by
      cases h1 : z1 j0 <;> cases h2 : z2 j0 <;> simp_all
    simp only [j0.2, ↓reduceDIte, Fin.eta, hxor_j0, Bool.and_true]
    have hcomm : (⟨i.1 + j0.1, by omega⟩ : Fin m) = ⟨j0.1 + i.1, by omega⟩ := by
      ext; dsimp only; omega
    rw [hcomm]
  have hΦ_inj : Function.Injective Φ := by
    intro r1 r2 heq
    have hout : ∀ idx : Fin m, outerPred idx → r1 idx = r2 idx := by
      intro idx ho
      have h1 := congrArg (fun t => t.1.1 idx) heq
      simpa [Φ, maskOuter, ho] using h1
    have hH1 : ∀ i : Fin k, H r1 z1 i = H r2 z1 i := fun i => congrFun (congrArg (fun t => t.2.1) heq) i
    have hD : ∀ i : Fin k, xor (H r1 z1 i) (H r1 z2 i) = xor (H r2 z1 i) (H r2 z2 i) :=
      fun i => congrFun (congrArg (fun t => t.2.2) heq) i
    -- Strong induction on `i < k` for the diagonal bits `r[j0 + i]`
    have hd1 : ∀ i : ℕ, (hi : i < k) → r1 ⟨j0.1 + i, by omega⟩ = r2 ⟨j0.1 + i, by omega⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        have hDi := hD ⟨i, hi⟩
        rw [hdiff r1 ⟨i, hi⟩, hdiff r2 ⟨i, hi⟩] at hDi
        have hlow : (List.range j0.1).foldl (fun acc j => xor acc
              (if h : j < D then r1 ⟨i + j, by omega⟩ && xor (z1 ⟨j, h⟩) (z2 ⟨j, h⟩) else false)) false =
            (List.range j0.1).foldl (fun acc j => xor acc
              (if h : j < D then r2 ⟨i + j, by omega⟩ && xor (z1 ⟨j, h⟩) (z2 ⟨j, h⟩) else false)) false := by
          apply foldl_xor_congr
          intro j hj
          rw [List.mem_range] at hj
          have hjD : j < D := by omega
          simp only [hjD, ↓reduceDIte]
          congr 1
          by_cases hge : j0.1 ≤ i + j
          · have hlt : i + j - j0.1 < i := by omega
            have heq_idx : (⟨i + j, by omega⟩ : Fin m) = ⟨j0.1 + (i + j - j0.1), by omega⟩ := by
              ext; dsimp only; omega
            rw [heq_idx]
            exact ih (i + j - j0.1) hlt (by omega)
          · apply hout
            simp only [outerPred]
            omega
        rw [hlow] at hDi
        cases ha : r1 ⟨j0.1 + i, by omega⟩ <;> cases hb : r2 ⟨j0.1 + i, by omega⟩ <;>
          cases hc : (List.range j0.1).foldl (fun acc j => xor acc
            (if h : j < D then r2 ⟨i + j, by omega⟩ && xor (z1 ⟨j, h⟩) (z2 ⟨j, h⟩) else false)) false <;>
          simp_all
    -- All indices `< D + k` agree
    have hlow_all : ∀ idx : Fin m, idx.1 < D + k → r1 idx = r2 idx := by
      intro idx hlt
      by_cases h1 : j0.1 ≤ idx.1 ∧ idx.1 < j0.1 + k
      · have heq_idx : idx = ⟨j0.1 + (idx.1 - j0.1), by omega⟩ := by ext; dsimp only; omega
        rw [heq_idx]
        exact hd1 (idx.1 - j0.1) (by omega)
      · exact hout idx (by simp only [outerPred]; omega)
    -- Now the shift bits `r[D + k + i]` agree
    have hd2 : ∀ i : Fin k, r1 ⟨D + k + i.1, by omega⟩ = r2 ⟨D + k + i.1, by omega⟩ := by
      intro i
      have hi_lt := i.2
      have hi := hH1 i
      change (List.range D).foldl _ (r1 ⟨D + k + i.1, _⟩) = (List.range D).foldl _ (r2 ⟨D + k + i.1, _⟩) at hi
      conv at hi =>
        lhs; rw [foldl_xor_init]
      conv at hi =>
        rhs; rw [foldl_xor_init]
      have hmat : (List.range D).foldl
          (fun acc j => xor acc (if h : j < D then r1 ⟨i.1 + j, by omega⟩ && z1 ⟨j, h⟩ else false)) false =
          (List.range D).foldl
          (fun acc j => xor acc (if h : j < D then r2 ⟨i.1 + j, by omega⟩ && z1 ⟨j, h⟩ else false)) false := by
        apply foldl_xor_congr
        intro j hj
        rw [List.mem_range] at hj
        simp only [hj, ↓reduceDIte]
        rw [hlow_all ⟨i.1 + j, by omega⟩ (by dsimp only; omega)]
      rw [hmat] at hi
      cases ha : r1 ⟨D + k + i.1, by omega⟩ <;> cases hb : r2 ⟨D + k + i.1, by omega⟩ <;>
        cases hc : (List.range D).foldl (fun acc j => xor acc (if h : j < D then r2 ⟨i.1 + j, by omega⟩ && z1 ⟨j, h⟩ else false)) false <;>
        simp_all
    funext idx
    by_cases h1 : idx.1 < D + k
    · exact hlow_all idx h1
    · by_cases h2 : idx.1 < D + 2 * k
      · have heq_idx : idx = ⟨D + k + (idx.1 - (D + k)), by omega⟩ := by ext; dsimp only; omega
        rw [heq_idx]
        exact hd2 ⟨idx.1 - (D + k), by omega⟩
      · exact hout idx (by simp only [outerPred]; omega)
  -- `Φ` is injective between types of equal finite cardinality, hence bijective
  have hcard_eq : Fintype.card (Fin m → Bool) = Fintype.card (Outer × (Fin k → Bool) × (Fin k → Bool)) :=
    Fintype.card_of_bijective hΨ_bij
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_eq⟩
  let eΦ := Equiv.ofBijective Φ hΦ_bij
  have hfilter : (Finset.univ.filter (fun r : Fin m → Bool =>
      (∀ i : Fin k, H r z1 i = false) ∧ (∀ i : Fin k, H r z2 i = false))).card =
      Fintype.card Outer := by
    have hbij2 : (Finset.univ.filter (fun r : Fin m → Bool =>
        (∀ i : Fin k, H r z1 i = false) ∧ (∀ i : Fin k, H r z2 i = false))).card =
        (Finset.univ : Finset Outer).card := by
      refine Finset.card_nbij' (fun r => (eΦ r).1) (fun o => eΦ.symm (o, fun _ => false, fun _ => false))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro o _
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        have hev : Φ (eΦ.symm (o, fun _ => false, fun _ => false)) = (o, fun _ => false, fun _ => false) :=
          eΦ.apply_symm_apply _
        have h1 : ∀ i, H (eΦ.symm (o, fun _ => false, fun _ => false)) z1 i = false :=
          fun i => congrFun (congrArg (fun t => t.2.1) hev) i
        have h2 : ∀ i, xor (H (eΦ.symm (o, fun _ => false, fun _ => false)) z1 i)
            (H (eΦ.symm (o, fun _ => false, fun _ => false)) z2 i) = false :=
          fun i => congrFun (congrArg (fun t => t.2.2) hev) i
        refine ⟨h1, fun i => ?_⟩
        have := h2 i
        rw [h1 i, Bool.false_xor] at this
        exact this
      · intro r hr
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr
        apply eΦ.injective
        rw [eΦ.apply_symm_apply]
        symm
        change (maskOuter r, H r z1, fun i => xor (H r z1 i) (H r z2 i)) = (maskOuter r, fun _ => false, fun _ => false)
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext i; exact hr.1 i
        · funext i; dsimp only; rw [hr.1 i, hr.2 i]; rfl
      · intro o _
        simp
    rw [hbij2, Finset.card_univ]
  rw [hfilter]
  have hmul : Fintype.card (Outer × (Fin k → Bool) × (Fin k → Bool)) =
      Fintype.card Outer * 2 ^ (2 * k) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_add, ← two_mul]
  rw [← hmul, ← hcard_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/- ### Second-moment bound for pairwise-uniform hashing -/

theorem second_moment_zero_bound {ρ υ : Type} [DecidableEq ρ] [DecidableEq υ]
    (R : Finset ρ) (U : Finset υ) (K : ℕ) (hit : ρ → υ → Bool)
    (hU : 0 < U.card)
    (h1 : ∀ u ∈ U, (R.filter fun r => hit r u = true).card * K = R.card)
    (h2 : ∀ u1 ∈ U, ∀ u2 ∈ U, u1 ≠ u2 →
      (R.filter fun r => hit r u1 = true ∧ hit r u2 = true).card * K ^ 2 = R.card) :
    (R.filter fun r => ∀ u ∈ U, hit r u = false).card * U.card ≤ R.card * K := by
  classical
  set Z := R.filter fun r => ∀ u ∈ U, hit r u = false
  let N : ρ → ℕ := fun r => (U.filter fun u => hit r u = true).card
  -- First moment: `K * ∑ N r = U.card * R.card`
  have hsum1 : K * ∑ r ∈ R, N r = U.card * R.card := by
    have hswap : ∑ r ∈ R, N r = ∑ u ∈ U, (R.filter fun r => hit r u = true).card := by
      simp only [N, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ u ∈ U, K * (R.filter fun r => hit r u = true).card = R.card := fun u hu => by
      rw [mul_comm]; exact h1 u hu
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  -- Second moment: `K^2 * ∑ N r ^ 2 ≤ U.card * K * R.card + U.card ^ 2 * R.card`
  have hsum2 : K ^ 2 * ∑ r ∈ R, N r ^ 2 ≤ U.card * K * R.card + U.card ^ 2 * R.card := by
    have hswap : ∑ r ∈ R, N r ^ 2 =
        ∑ u1 ∈ U, ∑ u2 ∈ U, (R.filter fun r => hit r u1 = true ∧ hit r u2 = true).card := by
      have hsq : ∀ r ∈ R, N r ^ 2 = ∑ u1 ∈ U, ∑ u2 ∈ U, if hit r u1 = true ∧ hit r u2 = true then 1 else 0 := by
        intro r _
        simp only [N, sq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u1 _
        apply Finset.sum_congr rfl; intro u2 _
        by_cases a : hit r u1 = true <;> by_cases b : hit r u2 = true <;> simp [a, b]
      rw [Finset.sum_congr rfl hsq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u2 _
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hswap, Finset.mul_sum]
    have hbound : ∀ u1 ∈ U,
        K ^ 2 * ∑ u2 ∈ U, (R.filter fun r => hit r u1 = true ∧ hit r u2 = true).card ≤
          K * R.card + U.card * R.card := by
      intro u1 hu1
      rw [Finset.mul_sum]
      calc ∑ u2 ∈ U, K ^ 2 * (R.filter fun r => hit r u1 = true ∧ hit r u2 = true).card
          ≤ ∑ u2 ∈ U, (if u2 = u1 then K * R.card else R.card) := by
            apply Finset.sum_le_sum
            intro u2 hu2
            by_cases heq : u2 = u1
            · subst heq
              simp only [and_self, ↓reduceIte, sq]
              calc K * K * (R.filter fun r => hit r u2 = true).card
                  = K * ((R.filter fun r => hit r u2 = true).card * K) := by ring
                _ = K * R.card := by rw [h1 u2 hu2]
                _ ≤ K * R.card := le_rfl
            · simp only [heq, ↓reduceIte]
              rw [mul_comm, h2 u1 hu1 u2 hu2 (Ne.symm heq)]
        _ ≤ K * R.card + ∑ _u2 ∈ U, R.card := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
            have hle1 : (U.filter (· = u1)).card ≤ 1 := by
              rw [Finset.filter_eq', if_pos hu1]; simp
            have hle2 : (U.filter fun x => ¬ x = u1).card ≤ U.card := Finset.card_filter_le _ _
            have ha : (U.filter (· = u1)).card * (K * R.card) ≤ 1 * (K * R.card) :=
              Nat.mul_le_mul_right _ hle1
            have hb : (U.filter fun x => ¬ x = u1).card * R.card ≤ U.card * R.card :=
              Nat.mul_le_mul_right _ hle2
            simp only [Finset.sum_const, smul_eq_mul, one_mul] at ha hb ⊢
            omega
        _ = K * R.card + U.card * R.card := by simp
    calc ∑ u1 ∈ U, K ^ 2 * ∑ u2 ∈ U, (R.filter fun r => hit r u1 = true ∧ hit r u2 = true).card
        ≤ ∑ _u1 ∈ U, (K * R.card + U.card * R.card) := Finset.sum_le_sum hbound
      _ = U.card * (K * R.card + U.card * R.card) := by simp
      _ = U.card * K * R.card + U.card ^ 2 * R.card := by ring
  -- Nonnegativity of `∑ r ∈ R, (K * N r - U.card)^2` in `ℤ`
  have hZ_sub : Z ⊆ R := Finset.filter_subset _ _
  have hZ_lower : (Z.card : ℤ) * (U.card : ℤ) ^ 2 ≤
      ∑ r ∈ R, ((K : ℤ) * (N r : ℤ) - (U.card : ℤ)) ^ 2 := by
    calc (Z.card : ℤ) * (U.card : ℤ) ^ 2
        = ∑ _r ∈ Z, (U.card : ℤ) ^ 2 := by simp
      _ = ∑ r ∈ Z, ((K : ℤ) * (N r : ℤ) - (U.card : ℤ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro r hr
          have hzero : N r = 0 := by
            simp only [Z, Finset.mem_filter] at hr
            simp only [N, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu; simp [hr.2 u hu]
          rw [hzero]; ring
      _ ≤ ∑ r ∈ R, ((K : ℤ) * (N r : ℤ) - (U.card : ℤ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hZ_sub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ r ∈ R, ((K : ℤ) * (N r : ℤ) - (U.card : ℤ)) ^ 2 =
      ((K ^ 2 * ∑ r ∈ R, N r ^ 2 : ℕ) : ℤ) - 2 * (U.card : ℤ) * ((K * ∑ r ∈ R, N r : ℕ) : ℤ) +
        (R.card : ℤ) * (U.card : ℤ) ^ 2 := by
    have hterm : ∀ r ∈ R, ((K : ℤ) * (N r : ℤ) - (U.card : ℤ)) ^ 2 =
        (K : ℤ) ^ 2 * (N r : ℤ) ^ 2 - 2 * (U.card : ℤ) * ((K : ℤ) * (N r : ℤ)) + (U.card : ℤ) ^ 2 := by
      intro r _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  have hZ_int : (Z.card : ℤ) * (U.card : ℤ) ^ 2 ≤ (U.card : ℤ) * (K : ℤ) * (R.card : ℤ) := by
    have h1z : ((K * ∑ r ∈ R, N r : ℕ) : ℤ) = (U.card : ℤ) * (R.card : ℤ) := by exact_mod_cast hsum1
    have h2z : ((K ^ 2 * ∑ r ∈ R, N r ^ 2 : ℕ) : ℤ) ≤
        (U.card : ℤ) * (K : ℤ) * (R.card : ℤ) + (U.card : ℤ) ^ 2 * (R.card : ℤ) := by
      exact_mod_cast hsum2
    rw [h1z] at hexpand
    have hzero : (U.card : ℤ) ^ 2 * (R.card : ℤ) - 2 * (U.card : ℤ) * ((U.card : ℤ) * (R.card : ℤ)) +
        (R.card : ℤ) * (U.card : ℤ) ^ 2 = 0 := by ring
    linarith
  have hZ_nat : Z.card * U.card * U.card ≤ R.card * K * U.card := by
    have h1 : ((Z.card * U.card * U.card : ℕ) : ℤ) ≤ ((R.card * K * U.card : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast h1
  exact Nat.le_of_mul_le_mul_right hZ_nat hU

/- ### Permutation matrix and adjacency matrix correspondence -/

theorem isPerm_iff_equiv (n : ℕ) (P : List Bool) :
    ((List.range n).all (fun i => ((List.range n).any fun j => P[i * n + j]?.getD false) &&
      (List.range n).all fun j1 => (List.range n).all fun j2 =>
        !(P[i * n + j1]?.getD false && P[i * n + j2]?.getD false) || decide (j1 = j2)) &&
     (List.range n).all fun j => (List.range n).all fun i1 => (List.range n).all fun i2 =>
       !(P[i1 * n + j]?.getD false && P[i2 * n + j]?.getD false) || decide (i1 = i2)) = true ↔
    ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n, P[i.1 * n + j.1]?.getD false = decide (e i = j) := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hrow, hcol⟩
    have hex : ∀ i : Fin n, ∃ j : Fin n, P[i.1 * n + j.1]?.getD false = true := by
      intro i
      obtain ⟨j, hj, hPj⟩ := (hrow i.1 i.2).1
      exact ⟨⟨j, hj⟩, hPj⟩
    choose f hf using hex
    have huniq_row : ∀ i j : Fin n, P[i.1 * n + j.1]?.getD false = true → j = f i := by
      intro i j hPj
      rcases (hrow i.1 i.2).2 j.1 j.2 (f i).1 (f i).2 with (h | h) | heq
      · exact absurd hPj (by simp [h])
      · exact absurd (hf i) (by simp [h])
      · exact Fin.ext heq
    have hinj : Function.Injective f := by
      intro i1 i2 hfi
      have h1 := hf i1
      have h2 := hf i2
      rw [hfi] at h1
      rcases hcol (f i2).1 (f i2).2 i1.1 i1.2 i2.1 i2.2 with (h | h) | heq
      · exact absurd h1 (by simp [h])
      · exact absurd h2 (by simp [h])
      · exact Fin.ext heq
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun i j => ?_⟩
    simp only [Equiv.ofBijective_apply]
    cases hval : P[i.1 * n + j.1]?.getD false
    · symm; simp only [decide_eq_false_iff_not]
      rintro rfl
      exact absurd (hf i) (by simp [hval])
    · symm; simp only [decide_eq_true_eq]
      exact (huniq_row i j hval).symm
  · rintro ⟨e, he⟩
    refine ⟨fun i hi => ⟨⟨(e ⟨i, hi⟩).1, (e ⟨i, hi⟩).2, ?_⟩, fun j1 hj1 j2 hj2 => ?_⟩,
      fun j hj i1 hi1 i2 hi2 => ?_⟩
    · rw [he ⟨i, hi⟩ (e ⟨i, hi⟩)]; simp
    · rw [he ⟨i, hi⟩ ⟨j1, hj1⟩, he ⟨i, hi⟩ ⟨j2, hj2⟩]
      by_cases h1 : e ⟨i, hi⟩ = ⟨j1, hj1⟩
      · by_cases h2 : e ⟨i, hi⟩ = ⟨j2, hj2⟩
        · right; have := h1.symm.trans h2; exact congrArg Fin.val this
        · left; right; simp [h2]
      · left; left; simp [h1]
    · rw [he ⟨i1, hi1⟩ ⟨j, hj⟩, he ⟨i2, hi2⟩ ⟨j, hj⟩]
      by_cases h1 : e ⟨i1, hi1⟩ = ⟨j, hj⟩
      · by_cases h2 : e ⟨i2, hi2⟩ = ⟨j, hj⟩
        · right; have := e.injective (h1.trans h2.symm); exact congrArg Fin.val this
        · left; right; simp [h2]
      · left; left; simp [h1]

theorem isIso_iff_perm (n : ℕ) (P A B : List Bool) (e : Equiv.Perm (Fin n))
    (he : ∀ i j : Fin n, P[i.1 * n + j.1]?.getD false = decide (e i = j)) :
    ((List.range n).all fun i => (List.range n).all fun j =>
      (List.range n).all fun u => (List.range n).all fun v =>
        !(P[i * n + u]?.getD false && P[j * n + v]?.getD false) ||
        (A[i * n + j]?.getD false == B[u * n + v]?.getD false)) = true ↔
    ∀ i j : Fin n, A[i.1 * n + j.1]?.getD false = B[(e i).1 * n + (e j).1]?.getD false := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_iff_eq]
  constructor
  · intro h i j
    have hij := h i.1 i.2 j.1 j.2 (e i).1 (e i).2 (e j).1 (e j).2
    rw [he i (e i), he j (e j)] at hij
    simpa using hij
  · intro h i hi j hj u hu v hv
    rw [he ⟨i, hi⟩ ⟨u, hu⟩, he ⟨j, hj⟩ ⟨v, hv⟩]
    by_cases h1 : e ⟨i, hi⟩ = ⟨u, hu⟩
    · by_cases h2 : e ⟨j, hj⟩ = ⟨v, hv⟩
      · right
        have := h ⟨i, hi⟩ ⟨j, hj⟩
        rw [h1, h2] at this
        exact this
      · left; right; simp [h2]
    · left; left; simp [h1]

theorem getElem?_getD_flatMap_eq {α : Type} (d : α) (t B : ℕ) (f : ℕ → List α)
    (hlen : ∀ c < t, (f c).length = B) (j : ℕ) (hj : j < t * B) :
    ((List.range t).flatMap f)[j]?.getD d = (f (j / B))[j % B]?.getD d := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with rfl | hpos
    · simp at hj
    · exact hpos
  induction t generalizing j with
  | zero => simp at hj
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpref : ((List.range t).flatMap f).length = t * B := by
      clear hj ih
      induction t with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ihk (fun c hc => hlen c (by omega)), hlen k (by omega)]
        ring
    by_cases hlt : j < t * B
    · rw [List.getElem?_append_left (by omega)]
      exact ih (fun c hc => hlen c (by omega)) j hlt
    · rw [List.getElem?_append_right (by omega), hpref]
      have hq : j / B = t := by
        have h1 : t * B ≤ j := by omega
        have h2 : j < (t + 1) * B := by simpa [Nat.succ_mul] using hj
        have hdm := Nat.div_add_mod j B
        have hml := Nat.mod_lt j hB
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have : j / B + 1 ≤ t := hlt'
          have : (j / B + 1) * B ≤ t * B := Nat.mul_le_mul_right B this
          nlinarith
        · have : t + 1 ≤ j / B := hgt'
          have : (t + 1) * B ≤ (j / B) * B := Nat.mul_le_mul_right B this
          rw [mul_comm B (j / B)] at hdm
          omega
      have hr : j % B = j - t * B := by
        have hdiv := Nat.div_add_mod j B
        rw [hq, mul_comm] at hdiv
        omega
      rw [hq, hr]

theorem length_flatMap_const {α : Type} (t B : ℕ) (f : ℕ → List α) (hlen : ∀ c < t, (f c).length = B) :
    ((List.range t).flatMap f).length = t * B := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun c hc => hlen c (by omega)), hlen k (by omega)]
    ring

/- ### Main reduction: `GNI ∉ P` implies `AM ⊄ P` -/

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R15.H4 := by
  classical
  intro hV hGNI
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let isPerm (n : ℕ) (P : List Bool) : Bool :=
    (List.range n).all (fun i => ((List.range n).any fun j => P[i * n + j]?.getD false) &&
      (List.range n).all fun j1 => (List.range n).all fun j2 =>
        !(P[i * n + j1]?.getD false && P[i * n + j2]?.getD false) || decide (j1 = j2)) &&
    (List.range n).all fun j => (List.range n).all fun i1 => (List.range n).all fun i2 =>
      !(P[i1 * n + j]?.getD false && P[i2 * n + j]?.getD false) || decide (i1 = i2)
  let isIso (n : ℕ) (P A B : List Bool) : Bool :=
    (List.range n).all fun i => (List.range n).all fun j =>
      (List.range n).all fun u => (List.range n).all fun v =>
        !(P[i * n + u]?.getD false && P[j * n + v]?.getD false) ||
        (A[i * n + j]?.getD false == B[u * n + v]?.getD false)
  let V : List Bool × List Bool → Bool := fun zw =>
    match undelimit zw.1 with
    | none => false
    | some (x, r) =>
      match unary x with
      | none => false
      | some (n, bs) =>
        let N := n * n
        let t := 8 * n + 80
        let bsz := 3 * N + 1
        let D := t * (2 * N)
        let k := (4 * n + 40) * (Nat.log 2 (n.factorial * n.factorial) + 1) + (2 * n + 20)
        decide (2 ≤ n) && decide (bs.length = 2 * N) &&
        let G0 := bs.take N
        let G1 := bs.drop N
        (List.range t).all (fun c =>
          let blk := zw.2.drop (c * bsz)
          let H := blk.take N
          let S := (blk.drop N).take N
          let b := blk[2 * N]?.getD false
          let P := (blk.drop (2 * N + 1)).take N
          isPerm n S && isIso n S H H && isPerm n P && isIso n P H (if b then G1 else G0)) &&
        let z := (List.range t).flatMap fun c => (zw.2.drop (c * bsz)).take (2 * N)
        (List.range k).all fun i =>
          !((List.range D).foldl (fun acc j => xor acc (r[i + j]?.getD false && z[j]?.getD false))
            (r[D + k + i]?.getD false))
  let L : DecisionProblem := fun x =>
    match unary x with
    | none => false
    | some (n, bs) =>
      decide (2 ≤ n ∧ bs.length = 2 * n * n ∧
        ¬ ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n,
          bs[i.1 * n + j.1]? = bs[n * n + (e i).1 * n + (e j).1]?)
  let p : Polynomial ℕ := 16 * Polynomial.X ^ 2 + 164 * Polynomial.X + 40
  let q : Polynomial ℕ := 12 * Polynomial.X ^ 2 + 128 * Polynomial.X + 80
  refine ⟨L, ⟨p, q, V, hV, fun x => ?_⟩, hGNI⟩
  set m := p.eval x.length
  set Q := q.eval x.length
  cases hu : unary x with
  | none =>
    refine ⟨∅, by simp, fun r _ _ => ?_⟩
    simp [L, V, hu, undelimit_delimit]
  | some nbs =>
    rcases nbs with ⟨n, bs⟩
    by_cases hvalid : 2 ≤ n ∧ bs.length = 2 * n * n
    · rcases hvalid with ⟨hn, hbs⟩
      set N := n * n
      have hbs' : bs.length = 2 * N := by rw [hbs]; ring
      have hxlen : x.length = n + 1 + 2 * N := by
        have := unary_length x n bs hu
        omega
      set rRep := 4 * n + 40
      set t := 8 * n + 80
      set bsz := 3 * N + 1
      set D := t * (2 * N)
      set A := Nat.log 2 (n.factorial * n.factorial)
      set k := rRep * (A + 1) + (2 * n + 20)
      have hm_eval : m = 16 * (n + 1 + 2 * (n * n)) ^ 2 + 164 * (n + 1 + 2 * (n * n)) + 40 := by
        simp only [m, p, hxlen, N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_ofNat]
      have hQ_eval : Q = 12 * (n + 1 + 2 * (n * n)) ^ 2 + 128 * (n + 1 + 2 * (n * n)) + 80 := by
        simp only [Q, q, hxlen, N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_ofNat]
      have hDkm : D + 2 * k ≤ m := by rw [hm_eval]; exact coins_bound n hn
      have htbsz : t * bsz ≤ Q := by rw [hQ_eval]; exact witness_bound n hn
      have hmargin : 8 * (m + 1) ≤ 2 ^ (2 * n + 20) := by rw [hm_eval]; exact margin_bound n hn
      -- Convert adjacency lists `G0`, `G1` to `Fin n × Fin n → Bool`
      let G0L := bs.take N
      let G1L := bs.drop N
      have hG0L : G0L.length = N := by simp [G0L, hbs']; omega
      have hG1L : G1L.length = N := by simp [G1L, hbs']; omega
      let G0 : Fin n × Fin n → Bool := fun ij => G0L[ij.1.1 * n + ij.2.1]?.getD false
      let G1 : Fin n × Fin n → Bool := fun ij => G1L[ij.1.1 * n + ij.2.1]?.getD false
      have hij_lt : ∀ i j : Fin n, i.1 * n + j.1 < N := by
        intro i j
        have h1 : (i.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.2
        have h2 : i.1 * n + j.1 < (i.1 + 1) * n := by rw [Nat.succ_mul]; omega
        omega
      have hG_iso_iff : (∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n,
            bs[i.1 * n + j.1]? = bs[n * n + (e i).1 * n + (e j).1]?) ↔
          (∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n, G0 (i, j) = G1 (e i, e j)) := by
        constructor <;> rintro ⟨e, he⟩ <;> refine ⟨e, fun i j => ?_⟩
        · have h1 := hij_lt i j
          have h2 := hij_lt (e i) (e j)
          have hb1 : G0L[i.1 * n + j.1]? = bs[i.1 * n + j.1]? := by
            simp [G0L, List.getElem?_take_of_lt h1]
          have hb2 : G1L[(e i).1 * n + (e j).1]? = bs[n * n + (e i).1 * n + (e j).1]? := by
            simp only [G1L, List.getElem?_drop, N]
            congr 1; omega
          simp only [G0, G1, hb1, hb2, he i j]
        · have h1 := hij_lt i j
          have h2 := hij_lt (e i) (e j)
          have hlt1 : i.1 * n + j.1 < bs.length := by omega
          have hlt2 : n * n + (e i).1 * n + (e j).1 < bs.length := by rw [hbs']; change _ < 2 * (n * n); omega
          have hval := he i j
          have hb1 : G0L[i.1 * n + j.1]? = some bs[i.1 * n + j.1] := by
            rw [List.getElem?_take_of_lt h1, List.getElem?_eq_getElem hlt1]
          have hb2 : G1L[(e i).1 * n + (e j).1]? = some bs[n * n + (e i).1 * n + (e j).1] := by
            rw [List.getElem?_drop, show N + ((e i).1 * n + (e j).1) = n * n + (e i).1 * n + (e j).1 by omega,
              List.getElem?_eq_getElem hlt2]
          simp only [G0, G1, hb1, hb2, Option.getD_some] at hval
          rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, hval]
      -- Orbit-automorphism set `U_single` and `t`-fold product `U_fin`
      set U0 := Finset.univ.filter (fun p : (Fin n × Fin n → Bool) × Equiv.Perm (Fin n) =>
          (∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, p.1 (i, j) = G0 (π i, π j)) ∧
          (∀ i j : Fin n, p.1 (i, j) = p.1 (p.2 i, p.2 j)))
      set U1 := Finset.univ.filter (fun p : (Fin n × Fin n → Bool) × Equiv.Perm (Fin n) =>
          (∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, p.1 (i, j) = G1 (π i, π j)) ∧
          (∀ i j : Fin n, p.1 (i, j) = p.1 (p.2 i, p.2 j)))
      set U_single := U0 ∪ U1
      set U_fin : Finset (Fin t → (Fin n × Fin n → Bool) × Equiv.Perm (Fin n)) :=
        Fintype.piFinset (fun _ : Fin t => U_single)
      have hU_fin_card : U_fin.card = U_single.card ^ t := by
        simp [U_fin, Fintype.card_piFinset]
      -- Canonical `D`-bit encoding of a `t`-tuple `u ∈ U_fin`
      have hNpos : 0 < N := by positivity
      let encU : (Fin t → (Fin n × Fin n → Bool) × Equiv.Perm (Fin n)) → (Fin D → Bool) := fun u j =>
        let c : Fin t := ⟨j.1 / (2 * N), by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; exact j.2⟩
        let off := j.1 % (2 * N)
        if hlo : off < N then
          (u c).1 (⟨off / n, by
            rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlo⟩, ⟨off % n, Nat.mod_lt _ (by omega)⟩)
        else
          let idx := off - N
          have hidx : idx < N := by
            have := Nat.mod_lt j.1 (show 0 < 2 * N by omega); omega
          decide ((u c).2 ⟨idx / n, by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hidx⟩ =
            ⟨idx % n, Nat.mod_lt _ (by omega)⟩)
      have hencU_inj : Function.Injective encU := by
        intro u1 u2 heq
        funext c
        refine Prod.ext ?_ ?_
        · funext ⟨i, j⟩
          have hidx : c.1 * (2 * N) + (i.1 * n + j.1) < D := by
            have h1 := hij_lt i j
            have h2 : (c.1 + 1) * (2 * N) ≤ t * (2 * N) := Nat.mul_le_mul_right _ c.2
            rw [Nat.succ_mul] at h2; omega
          have h := congrFun heq ⟨c.1 * (2 * N) + (i.1 * n + j.1), hidx⟩
          have h1 := hij_lt i j
          have hdiv : (c.1 * (2 * N) + (i.1 * n + j.1)) / (2 * N) = c.1 := by
            rw [Nat.mul_comm c.1 (2 * N), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : (c.1 * (2 * N) + (i.1 * n + j.1)) % (2 * N) = i.1 * n + j.1 := by
            rw [Nat.mul_comm c.1 (2 * N), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hdi : (i.1 * n + j.1) / n = i.1 := by
            rw [Nat.mul_comm i.1 n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero]
          have hmi : (i.1 * n + j.1) % n = j.1 := by
            rw [Nat.mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
          simp only [encU] at h
          have hc_eq : (⟨(c.1 * (2 * N) + (i.1 * n + j.1)) / (2 * N), by
              rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hidx⟩ : Fin t) = c := Fin.ext hdiv
          have hi_eq : (⟨(c.1 * (2 * N) + (i.1 * n + j.1)) % (2 * N) / n, by
              rw [Nat.div_lt_iff_lt_mul (by omega), hmod]; exact h1⟩ : Fin n) = i := by
            ext; dsimp only; rw [hmod, hdi]
          have hj_eq : (⟨(c.1 * (2 * N) + (i.1 * n + j.1)) % (2 * N) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := by
            ext; dsimp only; rw [hmod, hmi]
          rw [dif_pos (by omega), dif_pos (by omega)] at h
          rw [hc_eq, hi_eq, hj_eq] at h
          exact h
        · ext i
          have hidx : c.1 * (2 * N) + (N + (i.1 * n + ((u1 c).2 i).1)) < D := by
            have h1 := hij_lt i ((u1 c).2 i)
            have h2 : (c.1 + 1) * (2 * N) ≤ t * (2 * N) := Nat.mul_le_mul_right _ c.2
            rw [Nat.succ_mul] at h2; omega
          have h := congrFun heq ⟨c.1 * (2 * N) + (N + (i.1 * n + ((u1 c).2 i).1)), hidx⟩
          have h1 := hij_lt i ((u1 c).2 i)
          have hdiv : (c.1 * (2 * N) + (N + (i.1 * n + ((u1 c).2 i).1))) / (2 * N) = c.1 := by
            rw [Nat.mul_comm c.1 (2 * N), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : (c.1 * (2 * N) + (N + (i.1 * n + ((u1 c).2 i).1))) % (2 * N) = N + (i.1 * n + ((u1 c).2 i).1) := by
            rw [Nat.mul_comm c.1 (2 * N), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hdi : (i.1 * n + ((u1 c).2 i).1) / n = i.1 := by
            rw [Nat.mul_comm i.1 n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ((u1 c).2 i).2, add_zero]
          have hmi : (i.1 * n + ((u1 c).2 i).1) % n = ((u1 c).2 i).1 := by
            rw [Nat.mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt ((u1 c).2 i).2]
          simp only [encU] at h
          rw [dif_neg (by omega), dif_neg (by omega)] at h
          have hc_eq : (⟨(c.1 * (2 * N) + (N + (i.1 * n + ((u1 c).2 i).1))) / (2 * N), by
              rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hidx⟩ : Fin t) = c := Fin.ext hdiv
          have hi_eq : (⟨((c.1 * (2 * N) + (N + (i.1 * n + ((u1 c).2 i).1))) % (2 * N) - N) / n, by
              rw [Nat.div_lt_iff_lt_mul (by omega), hmod, Nat.add_sub_cancel_left]; exact h1⟩ : Fin n) = i := by
            ext; dsimp only; rw [hmod, Nat.add_sub_cancel_left, hdi]
          have hj_eq : (⟨((c.1 * (2 * N) + (N + (i.1 * n + ((u1 c).2 i).1))) % (2 * N) - N) % n,
              Nat.mod_lt _ (by omega)⟩ : Fin n) = (u1 c).2 i := by
            ext; dsimp only; rw [hmod, Nat.add_sub_cancel_left, hmi]
          simp only [hc_eq, hi_eq, hj_eq, decide_true, true_eq_decide_iff] at h
          exact congrArg Fin.val h.symm
      -- Equivalence between Merlin having an accepted witness and `∃ u ∈ U_fin, toeplitz r (encU u) = 0`
      let hit : (Fin m → Bool) → (Fin t → (Fin n × Fin n → Bool) × Equiv.Perm (Fin n)) → Bool :=
        fun r u => decide (∀ i : Fin k, (List.range D).foldl
          (fun acc j => xor acc (if h : j < D then r ⟨i.1 + j, by omega⟩ && encU u ⟨j, h⟩ else false))
          (r ⟨D + k + i.1, by omega⟩) = false)
      have hmerlin_iff : ∀ r < 2 ^ m,
          (∃ w : List Bool, w.length = Q ∧
            V (delimit x ++ (List.range m).map r.testBit, w) = true) ↔
          ∃ u ∈ U_fin, hit (fun i => r.testBit i.1) u = true := by
        intro r hr
        set rbits := (List.range m).map r.testBit
        have hr_get : ∀ idx < m, rbits[idx]?.getD false = r.testBit idx := by
          intro idx hidx; simp [rbits, hidx]
        constructor
        · rintro ⟨w, hwQ, hVw⟩
          simp only [V, undelimit_delimit, hu, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hVw
          rcases hVw with ⟨⟨_, _⟩, hcopies, hhash⟩
          -- Extract `(H_c, σ_c)` from each block `c < t`
          have hex_c : ∀ c : Fin t, ∃ p : (Fin n × Fin n → Bool) × Equiv.Perm (Fin n),
              p ∈ U_single ∧
              (∀ i j : Fin n, p.1 (i, j) = (w.drop (c.1 * bsz))[i.1 * n + j.1]?.getD false) ∧
              (∀ i j : Fin n, ((w.drop (c.1 * bsz)).drop N)[i.1 * n + j.1]?.getD false = decide (p.2 i = j)) := by
            intro c
            have hc := hcopies c.1 c.2
            rcases hc with ⟨⟨⟨hSperm, hSiso⟩, hPperm⟩, hPiso⟩
            have hcb : c.1 * bsz + bsz ≤ w.length := by
              have h1 : (c.1 + 1) * bsz ≤ t * bsz := Nat.mul_le_mul_right bsz c.2
              rw [Nat.succ_mul] at h1; omega
            set blk := w.drop (c.1 * bsz)
            have hblk_len : bsz ≤ blk.length := by simp [blk]; omega
            set H_L := blk.take N
            set S_L := (blk.drop N).take N
            set b := blk[2 * N]?.getD false
            set P_L := (blk.drop (2 * N + 1)).take N
            obtain ⟨σ, hσ⟩ := (isPerm_iff_equiv n S_L).mp hSperm
            obtain ⟨π, hπ⟩ := (isPerm_iff_equiv n P_L).mp hPperm
            have hSaut := (isIso_iff_perm n S_L H_L H_L σ hσ).mp hSiso
            have hPiso' := (isIso_iff_perm n P_L H_L (if b then G1L else G0L) π hπ).mp hPiso
            let Hfn : Fin n × Fin n → Bool := fun ij => blk[ij.1.1 * n + ij.2.1]?.getD false
            have hHL_get : ∀ i j : Fin n, H_L[i.1 * n + j.1]?.getD false = Hfn (i, j) := by
              intro i j; simp [H_L, Hfn, List.getElem?_take_of_lt (hij_lt i j)]
            have hSL_get : ∀ i j : Fin n, (blk.drop N)[i.1 * n + j.1]?.getD false = decide (σ i = j) := by
              intro i j
              have := hσ i j
              rwa [List.getElem?_take_of_lt (hij_lt i j)] at this
            refine ⟨(Hfn, σ), ?_, fun i j => rfl, hSL_get⟩
            have haut : ∀ i j : Fin n, Hfn (i, j) = Hfn (σ i, σ j) := by
              intro i j
              have := hSaut i j
              rwa [hHL_get i j, hHL_get (σ i) (σ j)] at this
            cases hb : b
            · apply Finset.mem_union_left
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π, fun i j => ?_⟩, haut⟩
              have := hPiso' i j
              simpa [hb, hHL_get, G0] using this
            · apply Finset.mem_union_right
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π, fun i j => ?_⟩, haut⟩
              have := hPiso' i j
              simpa [hb, hHL_get, G1] using this
          choose u hu_mem hu_H hu_S using hex_c
          refine ⟨u, Fintype.mem_piFinset.mpr hu_mem, ?_⟩
          simp only [hit, decide_eq_true_eq]
          intro i
          have hhi := hhash i.1 i.2
          rw [hr_get (D + k + i.1) (by omega)] at hhi
          rw [← hhi]
          apply foldl_xor_congr
          intro j hj
          rw [List.mem_range] at hj
          simp only [hj, ↓reduceDIte]
          rw [hr_get (i.1 + j) (by omega)]
          congr 1
          -- Show `z[j]?.getD false = encU u ⟨j, hj⟩`
          have hchunk_len : ∀ c < t, ((w.drop (c * bsz)).take (2 * N)).length = 2 * N := by
            intro c hc
            have h1 : (c + 1) * bsz ≤ t * bsz := Nat.mul_le_mul_right bsz hc
            rw [Nat.succ_mul] at h1
            simp; omega
          rw [getElem?_getD_flatMap_eq false t (2 * N) (fun c => (w.drop (c * bsz)).take (2 * N)) hchunk_len j hj]
          set cIdx := j / (2 * N)
          have hcIdx : cIdx < t := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj
          set off := j % (2 * N)
          have hoff : off < 2 * N := Nat.mod_lt j (by omega)
          rw [List.getElem?_take_of_lt hoff]
          simp only [encU]
          by_cases hlo : off < N
          · rw [dif_pos hlo, hu_H ⟨cIdx, hcIdx⟩]
            have hdivmod : j % (2 * N) / n * n + j % (2 * N) % n = off := by
              change off / n * n + off % n = off
              rw [mul_comm]; exact Nat.div_add_mod off n
            simp only [hdivmod]
          · rw [dif_neg hlo, ← hu_S ⟨cIdx, hcIdx⟩]
            have hdivmod : (j % (2 * N) - N) / n * n + (j % (2 * N) - N) % n = off - N := by
              change (off - N) / n * n + (off - N) % n = off - N
              rw [mul_comm]; exact Nat.div_add_mod (off - N) n
            simp only [List.getElem?_drop, hdivmod, show N + (off - N) = off by omega]
        · rintro ⟨u, hu_fin, hhit⟩
          simp only [hit, decide_eq_true_eq] at hhit
          have hu_mem := Fintype.mem_piFinset.mp hu_fin
          -- For each `c < t`, pick witness `(b_c, π_c)` certifying `(u c).1 ≅ G_{b_c}`
          have hcert : ∀ c : Fin t, ∃ b : Bool, ∃ π : Equiv.Perm (Fin n),
              ∀ i j : Fin n, (u c).1 (i, j) = (if b then G1 else G0) (π i, π j) := by
            intro c
            rcases Finset.mem_union.mp (hu_mem c) with h0 | h1
            · obtain ⟨⟨π, hπ⟩, _⟩ := (Finset.mem_filter.mp h0).2
              exact ⟨false, π, by simpa using hπ⟩
            · obtain ⟨⟨π, hπ⟩, _⟩ := (Finset.mem_filter.mp h1).2
              exact ⟨true, π, by simpa using hπ⟩
          choose bc πc hπc using hcert
          -- Build witness blocks `mkBlk c` of length `bsz = 3 * N + 1`
          let mkH : (Fin n × Fin n → Bool) → List Bool := fun M =>
            (List.range N).map fun idx => M (
              if h : idx < N then ⟨idx / n, by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h⟩ else ⟨0, by omega⟩,
              ⟨idx % n, Nat.mod_lt _ (by omega)⟩)
          let mkP : Equiv.Perm (Fin n) → List Bool := fun e =>
            (List.range N).map fun idx => decide (e (
              if h : idx < N then ⟨idx / n, by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h⟩ else ⟨0, by omega⟩) =
              ⟨idx % n, Nat.mod_lt _ (by omega)⟩)
          let mkBlk : ℕ → List Bool := fun c =>
            if hc : c < t then
              mkH (u ⟨c, hc⟩).1 ++ mkP (u ⟨c, hc⟩).2 ++ [bc ⟨c, hc⟩] ++ mkP (πc ⟨c, hc⟩)
            else List.replicate bsz false
          have hmkH_len : ∀ M, (mkH M).length = N := fun M => by simp [mkH]
          have hmkP_len : ∀ e, (mkP e).length = N := fun e => by simp [mkP]
          have hmkBlk_len : ∀ c < t, (mkBlk c).length = bsz := by
            intro c hc; simp [mkBlk, hc, hmkH_len, hmkP_len, bsz]; omega
          have hmkH_get : ∀ M (i j : Fin n), (mkH M)[i.1 * n + j.1]?.getD false = M (i, j) := by
            intro M i j
            have hlt := hij_lt i j
            simp only [mkH, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some,
              hlt, ↓reduceDIte]
            have hdi : (i.1 * n + j.1) / n = i.1 := by
              rw [Nat.mul_comm i.1 n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero]
            have hmi : (i.1 * n + j.1) % n = j.1 := by
              rw [Nat.mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
            congr 1; exact Prod.ext (by ext; dsimp only; exact hdi) (by ext; dsimp only; exact hmi)
          have hmkP_get : ∀ e (i j : Fin n), (mkP e)[i.1 * n + j.1]?.getD false = decide (e i = j) := by
            intro e i j
            have hlt := hij_lt i j
            simp only [mkP, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some,
              hlt, ↓reduceDIte]
            have hdi : (i.1 * n + j.1) / n = i.1 := by
              rw [Nat.mul_comm i.1 n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero]
            have hmi : (i.1 * n + j.1) % n = j.1 := by
              rw [Nat.mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
            congr 1
            have hi : (⟨(i.1 * n + j.1) / n, by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlt⟩ : Fin n) = i :=
              Fin.ext hdi
            have hj : (⟨(i.1 * n + j.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j := Fin.ext hmi
            rw [hi, hj]
          let wCore := (List.range t).flatMap mkBlk
          have hwCore_len : wCore.length = t * bsz := length_flatMap_const t bsz mkBlk hmkBlk_len
          let w := wCore ++ List.replicate (Q - t * bsz) false
          have hw_len : w.length = Q := by simp [w, hwCore_len]; omega
          have hw_blk : ∀ c (hc : c < t), (w.drop (c * bsz)).take bsz = mkBlk c := by
            intro c hc
            have h1 : (c + 1) * bsz ≤ t * bsz := Nat.mul_le_mul_right bsz hc
            rw [Nat.succ_mul] at h1
            rw [show w = wCore ++ List.replicate (Q - t * bsz) false from rfl,
              List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp [hwCore_len]; omega)]
            exact OMA.R_ComplexityTheory_P_ne_NP_R15.block bsz mkBlk
              (fun j => by by_cases hj : j < t <;> simp [mkBlk, hj, hmkH_len, hmkP_len, bsz] <;> omega) t c hc
          refine ⟨w, hw_len, ?_⟩
          have hbsN : bs.length = 2 * (n * n) := hbs'
          simp only [V, undelimit_delimit, hu, hn, hbsN, decide_true, Bool.true_and,
            Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
          change (∀ c < t, ((isPerm n (((w.drop (c * bsz)).drop N).take N) = true ∧
              isIso n (((w.drop (c * bsz)).drop N).take N) ((w.drop (c * bsz)).take N) ((w.drop (c * bsz)).take N) = true) ∧
              isPerm n (((w.drop (c * bsz)).drop (2 * N + 1)).take N) = true) ∧
              isIso n (((w.drop (c * bsz)).drop (2 * N + 1)).take N) ((w.drop (c * bsz)).take N)
                (if (w.drop (c * bsz))[2 * N]?.getD false = true then G1L else G0L) = true) ∧
            (∀ i < k, (List.range D).foldl (fun acc j => xor acc (rbits[i + j]?.getD false &&
              ((List.range t).flatMap fun c => (w.drop (c * bsz)).take (2 * N))[j]?.getD false))
              (rbits[D + k + i]?.getD false) = false)
          constructor
          · intro c hc
            have hblk := hw_blk c hc
            have htakeN : ∀ L : List Bool, (L.take bsz).take N = L.take N := by
              intro L; rw [List.take_take, min_eq_left (by omega)]
            have hdropTake : ∀ (L : List Bool) (a b : ℕ), a + b ≤ bsz →
                ((L.take bsz).drop a).take b = (L.drop a).take b := by
              intro L a b hab
              rw [List.drop_take, List.take_take, min_eq_left (by omega)]
            have hH_eq : (w.drop (c * bsz)).take N = mkH (u ⟨c, hc⟩).1 := by
              rw [← htakeN, hblk]
              dsimp only [mkBlk]; rw [dif_pos hc, List.append_assoc, List.append_assoc]
              exact List.take_left' (hmkH_len _)
            have hS_eq : ((w.drop (c * bsz)).drop N).take N = mkP (u ⟨c, hc⟩).2 := by
              rw [← hdropTake _ N N (by omega), hblk]
              dsimp only [mkBlk]; rw [dif_pos hc, List.append_assoc, List.append_assoc]
              rw [List.drop_left' (hmkH_len _), List.take_left' (hmkP_len _)]
            have hb_eq : (w.drop (c * bsz))[2 * N]?.getD false = bc ⟨c, hc⟩ := by
              have hlt : 2 * N < bsz := by omega
              rw [← List.getElem?_take_of_lt hlt, hblk]
              dsimp only [mkBlk]; rw [dif_pos hc, List.append_assoc]
              have h2N : (mkH (u ⟨c, hc⟩).1 ++ mkP (u ⟨c, hc⟩).2).length = 2 * N := by
                simp [hmkH_len, hmkP_len]; omega
              rw [List.getElem?_append_right (by omega), h2N, Nat.sub_self]
              simp
            have hP_eq : ((w.drop (c * bsz)).drop (2 * N + 1)).take N = mkP (πc ⟨c, hc⟩) := by
              rw [← hdropTake _ (2 * N + 1) N (by omega), hblk]
              dsimp only [mkBlk]; rw [dif_pos hc]
              have h2N1 : (mkH (u ⟨c, hc⟩).1 ++ mkP (u ⟨c, hc⟩).2 ++ [bc ⟨c, hc⟩]).length = 2 * N + 1 := by
                simp [hmkH_len, hmkP_len]; omega
              rw [List.drop_left' h2N1, List.take_of_length_le (by rw [hmkP_len])]
            rw [hH_eq, hS_eq, hb_eq, hP_eq]
            have hSperm : isPerm n (mkP (u ⟨c, hc⟩).2) = true :=
              (isPerm_iff_equiv n _).mpr ⟨(u ⟨c, hc⟩).2, hmkP_get _⟩
            have hPperm : isPerm n (mkP (πc ⟨c, hc⟩)) = true :=
              (isPerm_iff_equiv n _).mpr ⟨πc ⟨c, hc⟩, hmkP_get _⟩
            have haut : ∀ i j : Fin n, (u ⟨c, hc⟩).1 (i, j) = (u ⟨c, hc⟩).1 ((u ⟨c, hc⟩).2 i, (u ⟨c, hc⟩).2 j) := by
              rcases Finset.mem_union.mp (hu_mem ⟨c, hc⟩) with h0 | h1
              · exact (Finset.mem_filter.mp h0).2.2
              · exact (Finset.mem_filter.mp h1).2.2
            have hSiso : isIso n (mkP (u ⟨c, hc⟩).2) (mkH (u ⟨c, hc⟩).1) (mkH (u ⟨c, hc⟩).1) = true :=
              (isIso_iff_perm n _ _ _ (u ⟨c, hc⟩).2 (hmkP_get _)).mpr (fun i j => by
                rw [hmkH_get, hmkH_get]; exact haut i j)
            have hPiso : isIso n (mkP (πc ⟨c, hc⟩)) (mkH (u ⟨c, hc⟩).1) (if bc ⟨c, hc⟩ then G1L else G0L) = true :=
              (isIso_iff_perm n _ _ _ (πc ⟨c, hc⟩) (hmkP_get _)).mpr (fun i j => by
                rw [hmkH_get]
                have h := hπc ⟨c, hc⟩ i j
                cases hbc : bc ⟨c, hc⟩ <;> simpa [hbc, G0, G1] using h)
            simp [hSperm, hSiso, hPperm, hPiso]
          · intro i hi
            have hhi := hhit ⟨i, hi⟩
            rw [hr_get (D + k + i) (by omega)]
            refine Eq.trans ?_ hhi
            apply foldl_xor_congr
            intro j hj
            rw [List.mem_range] at hj
            simp only [hj, ↓reduceDIte]
            rw [hr_get (i + j) (by omega)]
            congr 1
            have hchunk_len : ∀ c < t, ((w.drop (c * bsz)).take (2 * N)).length = 2 * N := by
              intro c hc
              have h1 : (c + 1) * bsz ≤ t * bsz := Nat.mul_le_mul_right bsz hc
              rw [Nat.succ_mul] at h1
              simp [hw_len]; omega
            rw [getElem?_getD_flatMap_eq false t (2 * N) (fun c => (w.drop (c * bsz)).take (2 * N)) hchunk_len j hj]
            set cIdx := j / (2 * N)
            have hcIdx : cIdx < t := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hj
            set off := j % (2 * N)
            have hoff : off < 2 * N := Nat.mod_lt j (by omega)
            have h2N : (w.drop (cIdx * bsz)).take (2 * N) = mkH (u ⟨cIdx, hcIdx⟩).1 ++ mkP (u ⟨cIdx, hcIdx⟩).2 := by
              have htake2N : ((w.drop (cIdx * bsz)).take bsz).take (2 * N) = (w.drop (cIdx * bsz)).take (2 * N) := by
                rw [List.take_take, min_eq_left (by omega)]
              rw [← htake2N, hw_blk cIdx hcIdx]
              dsimp only [mkBlk]; rw [dif_pos hcIdx, List.append_assoc]
              exact List.take_left' (by simp [hmkH_len, hmkP_len]; omega)
            rw [h2N]
            simp only [encU]
            by_cases hlo : off < N
            · rw [dif_pos hlo, List.getElem?_append_left (by rw [hmkH_len]; exact hlo)]
              have hdivmod : off / n * n + off % n = off := by
                rw [mul_comm]; exact Nat.div_add_mod off n
              have h := hmkH_get (u ⟨cIdx, hcIdx⟩).1 ⟨off / n, by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlo⟩
                ⟨off % n, Nat.mod_lt _ (by omega)⟩
              simpa [hdivmod] using h
            · rw [dif_neg hlo, List.getElem?_append_right (by rw [hmkH_len]; omega), hmkH_len]
              have hidx : off - N < N := by omega
              have hdivmod : (off - N) / n * n + (off - N) % n = off - N := by
                rw [mul_comm]; exact Nat.div_add_mod (off - N) n
              have h := hmkP_get (u ⟨cIdx, hcIdx⟩).2 ⟨(off - N) / n, by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hidx⟩
                ⟨(off - N) % n, Nat.mod_lt _ (by omega)⟩
              simpa [hdivmod] using h
      -- Now split on whether `G0 ≅ G1` or `G0 ≇ G1`!
      have hcard_cases := card_union_orb_aut n G0 G1
      by_cases hiso : ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n, G0 (i, j) = G1 (e i, e j)
      · -- Soundness (`G0 ≅ G1`, `L x = false`): `|U_fin| = (n!)^t`, union bound on `B`
        have hLx : L x = false := by
          simp only [L, hu, decide_eq_false_iff_not, not_and, not_not]
          intro _ _
          exact hG_iso_iff.mpr hiso
        have hU_single_card : U_single.card = n.factorial := hcard_cases.1 hiso
        have hU_card_le : U_fin.card ≤ 2 ^ (rRep * (A + 1)) := by
          rw [hU_fin_card, hU_single_card, show t = 2 * rRep by omega, pow_mul, sq,
            mul_comm rRep (A + 1), pow_mul]
          have hlt : n.factorial * n.factorial < 2 ^ (A + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) (n.factorial * n.factorial)
          exact Nat.pow_le_pow_left hlt.le rRep
        set B := (Finset.range (2 ^ m)).filter fun r => ∃ u ∈ U_fin, hit (fun i => r.testBit i.1) u = true
        refine ⟨B, ?_, fun r hr hrB => ?_⟩
        · have hB_eq : B.card = (Finset.univ.filter fun rf : Fin m → Bool => ∃ u ∈ U_fin, hit rf u = true).card :=
            card_range_two_pow_filter m (fun rf => ∃ u ∈ U_fin, hit rf u = true)
          have hB_union : (Finset.univ.filter fun rf : Fin m → Bool => ∃ u ∈ U_fin, hit rf u = true).card * 2 ^ k ≤
              U_fin.card * 2 ^ m := by
            have hle : (Finset.univ.filter fun rf : Fin m → Bool => ∃ u ∈ U_fin, hit rf u = true).card ≤
                ∑ u ∈ U_fin, (Finset.univ.filter fun rf : Fin m → Bool => hit rf u = true).card := by
              calc (Finset.univ.filter fun rf : Fin m → Bool => ∃ u ∈ U_fin, hit rf u = true).card
                  ≤ (U_fin.biUnion fun u => Finset.univ.filter fun rf : Fin m → Bool => hit rf u = true).card := by
                    apply Finset.card_le_card
                    intro rf hrf
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hrf ⊢
                    exact hrf
                _ ≤ ∑ u ∈ U_fin, (Finset.univ.filter fun rf : Fin m → Bool => hit rf u = true).card :=
                    Finset.card_biUnion_le
            calc _ ≤ (∑ u ∈ U_fin, (Finset.univ.filter fun rf : Fin m → Bool => hit rf u = true).card) * 2 ^ k :=
                  Nat.mul_le_mul_right _ hle
              _ = ∑ u ∈ U_fin, (Finset.univ.filter fun rf : Fin m → Bool => hit rf u = true).card * 2 ^ k :=
                  Finset.sum_mul _ _ _
              _ = ∑ _u ∈ U_fin, 2 ^ m := by
                  apply Finset.sum_congr rfl
                  intro u _
                  simpa only [hit, decide_eq_true_eq] using toeplitz_uniform_one D k m hDkm (encU u)
              _ = U_fin.card * 2 ^ m := by simp
          have h4U : 4 * (m + 1) * U_fin.card ≤ 2 ^ k := by
            calc 4 * (m + 1) * U_fin.card
                ≤ 2 ^ (2 * n + 20) * 2 ^ (rRep * (A + 1)) := Nat.mul_le_mul (by omega) hU_card_le
              _ = 2 ^ (2 * n + 20 + rRep * (A + 1)) := (pow_add 2 _ _).symm
              _ = 2 ^ k := by congr 1; omega
          have hmul : 4 * (m + 1) * B.card * 2 ^ k ≤ 2 ^ m * 2 ^ k := by
            rw [hB_eq]
            calc 4 * (m + 1) * (Finset.univ.filter fun rf : Fin m → Bool => ∃ u ∈ U_fin, hit rf u = true).card * 2 ^ k
                = 4 * (m + 1) * ((Finset.univ.filter fun rf : Fin m → Bool => ∃ u ∈ U_fin, hit rf u = true).card * 2 ^ k) := by ring
              _ ≤ 4 * (m + 1) * (U_fin.card * 2 ^ m) := Nat.mul_le_mul_left _ hB_union
              _ = (4 * (m + 1) * U_fin.card) * 2 ^ m := by ring
              _ ≤ 2 ^ k * 2 ^ m := Nat.mul_le_mul_right _ h4U
              _ = 2 ^ m * 2 ^ k := mul_comm _ _
          exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos k)
        · rw [hLx, hmerlin_iff r hr]
          simp only [Bool.false_eq_true, false_iff]
          intro hhit
          exact hrB (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hhit⟩)
      · -- Completeness (`G0 ≇ G1`, `L x = true`): `|U_fin| = (2 * n!)^t`, second-moment bound on `B`
        have hLx : L x = true := by
          simp only [L, hu, decide_eq_true_eq]
          exact ⟨hn, hbs, fun h => hiso (hG_iso_iff.mp h)⟩
        have hU_single_card : U_single.card = 2 * n.factorial := hcard_cases.2 hiso
        have hU_card_ge : 4 * (m + 1) * 2 ^ k ≤ U_fin.card := by
          have hpow_le : 2 ^ A ≤ n.factorial * n.factorial := Nat.pow_log_le_self 2 (by positivity)
          have hU_lb : 2 ^ (rRep * A + 2 * rRep) ≤ U_fin.card := by
            rw [hU_fin_card, hU_single_card, mul_pow, show t = 2 * rRep by omega,
              show n.factorial ^ (2 * rRep) = (n.factorial * n.factorial) ^ rRep by
                rw [pow_mul, sq]]
            calc 2 ^ (rRep * A + 2 * rRep)
                = 2 ^ (2 * rRep) * 2 ^ (rRep * A) := by rw [← pow_add, add_comm]
              _ = 2 ^ (2 * rRep) * (2 ^ A) ^ rRep := by rw [← pow_mul, mul_comm rRep A]
              _ ≤ 2 ^ (2 * rRep) * (n.factorial * n.factorial) ^ rRep :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_le rRep)
          have hexp : 2 * n + 20 + k = rRep * A + 2 * rRep := by
            simp only [k, rRep]; ring
          calc 4 * (m + 1) * 2 ^ k
              ≤ 2 ^ (2 * n + 20) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (2 * n + 20 + k) := (pow_add 2 _ _).symm
            _ = 2 ^ (rRep * A + 2 * rRep) := by rw [hexp]
            _ ≤ U_fin.card := hU_lb
        have hU_pos : 0 < U_fin.card := by
          have : 0 < 4 * (m + 1) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
          omega
        set B := (Finset.range (2 ^ m)).filter fun r => ∀ u ∈ U_fin, hit (fun i => r.testBit i.1) u = false
        refine ⟨B, ?_, fun r hr hrB => ?_⟩
        · have hB_eq : B.card = (Finset.univ.filter fun rf : Fin m → Bool => ∀ u ∈ U_fin, hit rf u = false).card :=
            card_range_two_pow_filter m (fun rf => ∀ u ∈ U_fin, hit rf u = false)
          have hRcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          have hhit1 : ∀ u ∈ U_fin,
              ((Finset.univ : Finset (Fin m → Bool)).filter fun rf => hit rf u = true).card * 2 ^ k =
                (Finset.univ : Finset (Fin m → Bool)).card := by
            intro u _
            rw [hRcard]
            have h := toeplitz_uniform_one D k m hDkm (encU u)
            convert h using 3
            ext rf
            simp only [hit, decide_eq_true_eq]
          have hhit2 : ∀ u1 ∈ U_fin, ∀ u2 ∈ U_fin, u1 ≠ u2 →
              ((Finset.univ : Finset (Fin m → Bool)).filter fun rf => hit rf u1 = true ∧ hit rf u2 = true).card *
                (2 ^ k) ^ 2 = (Finset.univ : Finset (Fin m → Bool)).card := by
            intro u1 _ u2 _ hne
            rw [hRcard]
            have h := toeplitz_uniform_two D k m hDkm (encU u1) (encU u2) (fun h => hne (hencU_inj h))
            rw [show 2 ^ (2 * k) = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm]] at h
            convert h using 3
            ext rf
            simp only [hit, decide_eq_true_eq]
          have hsm := @second_moment_zero_bound (Fin m → Bool)
            (Fin t → (Fin n × Fin n → Bool) × Equiv.Perm (Fin n))
            (Classical.decEq _) (Classical.decEq _)
            Finset.univ U_fin (2 ^ k) hit hU_pos hhit1 hhit2
          rw [hRcard, ← hB_eq] at hsm
          have hmul : 4 * (m + 1) * B.card * 2 ^ k ≤ 2 ^ m * 2 ^ k := by
            calc 4 * (m + 1) * B.card * 2 ^ k
                = B.card * (4 * (m + 1) * 2 ^ k) := by ring
              _ ≤ B.card * U_fin.card := Nat.mul_le_mul_left _ hU_card_ge
              _ ≤ 2 ^ m * 2 ^ k := hsm
          exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos k)
        · rw [hLx, hmerlin_iff r hr]
          simp only [true_iff]
          by_contra hno
          apply hrB
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, fun u hu => ?_⟩
          cases hh : hit (fun i => r.testBit i.1) u
          · rfl
          · exact absurd ⟨u, hu, hh⟩ hno
    · -- Malformed input (`¬ (2 ≤ n ∧ bs.length = 2 * n * n)`): `L x = false`, `V = false`, `B = ∅`
      refine ⟨∅, by simp, fun r _ _ => ?_⟩
      have hLx : L x = false := by
        simp only [L, hu, decide_eq_false_iff_not]
        intro h; exact hvalid ⟨h.1, h.2.1⟩
      rw [hLx]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _
      simp only [V, undelimit_delimit, hu, Bool.and_eq_true, decide_eq_true_eq]
      intro h
      exact hvalid ⟨h.1.1, by rw [h.1.2]; ring⟩

end OMA.R_ComplexityTheory_P_ne_NP_R15_H4_R1
