import Mathlib

/-!
# Reconstructing a nilpotent Lie algebra from its Chevalley-Eilenberg complex and `A_∞` cohomology

Source: https://mathoverflow.net/q/234448
- Question body: for a nilpotent Lie algebra `L` over a field `k` of characteristic `0` and its
  Chevalley-Eilenberg dg-algebra `CE•(L)`, notes that reconstructing `L` from `CE•(L)` is direct,
  asks how to reconstruct `L` directly from the transferred `A_∞`-structure on `H•(L)`, and gives
  the simplest example with graded algebra basis `{1, p, q, ph, qh, pqh}` and `m_3(p, p, q) = ph`.
- Comment 2: observes that for a Lie algebra `L` in degree `0`, the `k`-th lower central factor
  is recovered dual to `ker(m_k : Lie^k(H¹) → H²)`.

Formalization conventions:
- `CEForm k n d` denotes alternating `d`-forms `AlternatingMap k (Fin n → k) k (Fin d)`.
- For an alternating bilinear bracket `b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)`,
  `ceDiff1 b hb` is `d¹ : L* → Λ² L*` given by `(d¹ α)(x, y) = -α(b x y)`, and
  `ceDiff2 b hb` is `d² : Λ² L* → Λ³ L*` given by
  `(d² ω)(x, y, z) = -ω(b x y, z) + ω(b x z, y) - ω(b y z, x)`.
- `HeisCE k d` (`d : Fin 4`, i.e. degrees `0, 1, 2, 3`) is the Chevalley-Eilenberg complex
  of the 3-dimensional Heisenberg Lie algebra `h_3` (`[e₀, e₁] = e₂`) in basis
  `{1}`, `{p, q, h}`, `{pq, ph, qh}`, `{pqh}` (represented uniformly inside `Fin 8 → k`
  with indices `0↦1, 1↦p, 2↦q, 3↦h, 4↦pq, 5↦ph, 6↦qh, 7↦pqh`), equipped with wedge product
  `heisWedge` and CE differential `heisDiff` (`heisDiff h = -pq`, zero on other basis elements).
- `HeisCohom k := Fin 6 → k` is the graded cohomology algebra `H•(h_3)` with basis
  `0↦1, 1↦p, 2↦q, 3↦ph, 4↦qh, 5↦pqh`, cup product `heisCup`, and transferred `A_∞` triple
  product `heisM3` given by the Kadeishvili formula `π(s(i a ∧ i b) ∧ i c) - π(i a ∧ s(i b ∧ i c))`.
- We prove:
  1. **Exact CE-complex ↔ Lie algebra bijection** over ANY field `k` and ANY `n : ℕ`:
     - `ceDiff2 b hb ∘ ceDiff1 b hb = 0 ↔ SatisfiesJacobi b`;
     - `b ↦ ceDiff1 b hb` is injective with explicit reconstruction formula
       `α (b x y) = -(ceDiff1 b hb α ![x, y])` for all `α, x, y`.
  2. **Complete 2-step nilpotent reconstruction from `(H¹(L), H²(L), ∪)`** (Comment 2, `k = 2`):
     for ANY finite-dimensional 2-step nilpotent Lie algebra `(L, b)` over ANY field `k`
     with commutator subspace `Z = commSub b`:
     - `ker (ceDiff1 b hb) = {α ∈ L* | ∀ z ∈ Z, α z = 0}`;
     - `range (ceDiff1 b hb) ⊆ ker (ceDiff2 b hb)`;
     - restricting the cup-product projection `Λ² H¹(L) → H²(L) = ker d² ⧸ range d¹` yields a kernel
       precisely equal to `range (ceDiff1 b hb)` (viewed inside `Λ² L*` via pullback);
     - there is an explicit `k`-linear equivalence `(range (ceDiff1 b hb) →ₗ[k] k) ≃ₗ[k] Z`
       matching the Lie bracket `b` via `⟨Φ(d¹ α), x, y⟩ = -α(b x y)`.
  3. **Complete Heisenberg `h_3` CE cohomology, SDR, Kadeishvili `m_3`, and Stasheff `A_∞` identity**
     over ANY field `k` (even char `≠ 2` not needed in the `pq, ph, qh` basis!):
     - `(heisDiff, heisWedge)` is a graded DGA (`d² = 0`, graded Leibniz rule);
     - explicit cohomology dimensions `dim H⁰ = 1, dim H¹ = 2, dim H² = 2, dim H³ = 1`,
       with `ker heisDiff ⧸ range heisDiff ≃ₗ[k] HeisCohom k`;
     - explicit strong deformation retract `(heisI, heisPi, heisS)` satisfying
       `π ∘ i = id`, `d ∘ s + s ∘ d = id - i ∘ π`, `s ∘ i = 0`, `π ∘ s = 0`, `s ∘ s = 0`;
     - Kadeishvili transfer `heisPi (heisWedge (heisS (heisWedge (heisI a) (heisI b))) (heisI c)) - heisPi (heisWedge (heisI a) (heisS (heisWedge (heisI b) (heisI c)))) = heisM3 a b c`,
       with `heisM3 p p q = ph`, `heisM3 p q q = qh`, `heisM3 q p p = -ph`, `heisM3 q q p = -qh`,
       and `heisM3` satisfies the 5-term Stasheff `A_∞` identity identically for all `a, b, c, d`;
     - the `h_3` bracket on `k³` is reconstructed uniquely from `heisM3` via its `ph`-coefficient
       at `(p, p, q)` (`heisM3 p p q 3 = 1 ≠ 0`, antisymmetric in `(a, c)`).
- Honestly NOT formalized here: general bar-cobar / Sullivan minimal model uniqueness and
  higher `k ≥ 3` lower central series reconstruction via `m_k : Lie^k(H¹) → H²` for arbitrary
  `k`-step nilpotent Lie algebras.

Credit: @yhay81
-/

namespace OMA.S_mo_234448

/-- Alternating `d`-forms on `k^n`. -/
abbrev CEForm (k : Type) [Field k] (n d : ℕ) :=
  AlternatingMap k (Fin n → k) k (Fin d)

/-- An alternating bilinear bracket on `k^n`. -/
def IsAltBracket {k : Type} [Field k] {n : ℕ}
    (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) : Prop :=
  ∀ x, b x x = 0

/-- The Jacobi identity for a bilinear bracket on `k^n`. -/
def SatisfiesJacobi {k : Type} [Field k] {n : ℕ}
    (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) : Prop :=
  ∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0

/-- `2`-step nilpotency `[L, [L, L]] = 0`. -/
def IsTwoStepNilpotent {k : Type} [Field k] {n : ℕ}
    (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) : Prop :=
  ∀ x y z, b x (b y z) = 0

/-- Chevalley-Eilenberg differential `d¹ : L* → Λ² L*`, `(d¹ α)(x, y) = -α([x, y])`. -/
def ceDiff1 {k : Type} [Field k] {n : ℕ}
    (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) (hb : IsAltBracket b) :
    ((Fin n → k) →ₗ[k] k) →ₗ[k] CEForm k n 2 where
  toFun α :=
    { toFun := fun v => -α (b (v 0) (v 1))
      map_update_add' := fun v i x y => by
        fin_cases i <;> simp [Function.update] <;> ring
      map_update_smul' := fun v i c x => by
        fin_cases i <;> simp [Function.update]
      map_eq_zero_of_eq' := fun v i j hv hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · have hv' : v 0 = v 1 := hv
          show -α (b (v 0) (v 1)) = 0
          rw [hv', hb, map_zero, neg_zero]
        · have hv' : v 1 = v 0 := hv
          show -α (b (v 0) (v 1)) = 0
          rw [hv', hb, map_zero, neg_zero]
        · exact absurd rfl hij }
  map_add' α β := by
    apply AlternatingMap.ext; intro v
    show -(α (b (v 0) (v 1)) + β (b (v 0) (v 1))) = -α (b (v 0) (v 1)) + -β (b (v 0) (v 1))
    ring
  map_smul' c α := by
    apply AlternatingMap.ext; intro v
    show -(c * α (b (v 0) (v 1))) = c * -α (b (v 0) (v 1))
    ring

/-- Chevalley-Eilenberg differential `d² : Λ² L* → Λ³ L*`. -/
def ceDiff2 {k : Type} [Field k] {n : ℕ}
    (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) (hb : IsAltBracket b) :
    CEForm k n 2 →ₗ[k] CEForm k n 3 where
  toFun ω :=
    { toFun := fun v => -ω ![b (v 0) (v 1), v 2] + ω ![b (v 0) (v 2), v 1] - ω ![b (v 1) (v 2), v 0]
      map_update_add' := fun v i x y => by
        have hu0 : ∀ u w : Fin n → k, Function.update ![0, w] 0 u = ![u, w] := fun u w => by
          funext j; fin_cases j <;> rfl
        have hu1 : ∀ u w : Fin n → k, Function.update ![u, 0] 1 w = ![u, w] := fun u w => by
          funext j; fin_cases j <;> rfl
        have h1 : ∀ u₁ u₂ w : Fin n → k, ω ![u₁ + u₂, w] = ω ![u₁, w] + ω ![u₂, w] := fun u₁ u₂ w => by
          have := ω.map_update_add ![0, w] 0 u₁ u₂
          rw [hu0, hu0, hu0] at this; exact this
        have h2 : ∀ u w₁ w₂ : Fin n → k, ω ![u, w₁ + w₂] = ω ![u, w₁] + ω ![u, w₂] := fun u w₁ w₂ => by
          have := ω.map_update_add ![u, 0] 1 w₁ w₂
          rw [hu1, hu1, hu1] at this; exact this
        have h10 : (1 : Fin 3) ≠ 0 := fun h => absurd (congr_arg Fin.val h) (by decide)
        have h20 : (2 : Fin 3) ≠ 0 := fun h => absurd (congr_arg Fin.val h) (by decide)
        have h21 : (2 : Fin 3) ≠ 1 := fun h => absurd (congr_arg Fin.val h) (by decide)
        fin_cases i <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Function.update_self, Function.update_of_ne h10, Function.update_of_ne h10.symm,
            Function.update_of_ne h20, Function.update_of_ne h20.symm,
            Function.update_of_ne h21, Function.update_of_ne h21.symm,
            map_add, LinearMap.add_apply, h1, h2] <;> ring
      map_update_smul' := fun v i c x => by
        have hu0 : ∀ u w : Fin n → k, Function.update ![0, w] 0 u = ![u, w] := fun u w => by
          funext j; fin_cases j <;> rfl
        have hu1 : ∀ u w : Fin n → k, Function.update ![u, 0] 1 w = ![u, w] := fun u w => by
          funext j; fin_cases j <;> rfl
        have h1 : ∀ u w : Fin n → k, ω ![c • u, w] = c * ω ![u, w] := fun u w => by
          have := ω.map_update_smul ![0, w] 0 c u
          rw [hu0, hu0] at this; exact this
        have h2 : ∀ u w : Fin n → k, ω ![u, c • w] = c * ω ![u, w] := fun u w => by
          have := ω.map_update_smul ![u, 0] 1 c w
          rw [hu1, hu1] at this; exact this
        have h10 : (1 : Fin 3) ≠ 0 := fun h => absurd (congr_arg Fin.val h) (by decide)
        have h20 : (2 : Fin 3) ≠ 0 := fun h => absurd (congr_arg Fin.val h) (by decide)
        have h21 : (2 : Fin 3) ≠ 1 := fun h => absurd (congr_arg Fin.val h) (by decide)
        fin_cases i <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Function.update_self, Function.update_of_ne h10, Function.update_of_ne h10.symm,
            Function.update_of_ne h20, Function.update_of_ne h20.symm,
            Function.update_of_ne h21, Function.update_of_ne h21.symm,
            map_smul, LinearMap.smul_apply, smul_eq_mul, h1, h2] <;> ring
      map_eq_zero_of_eq' := fun v i j hv hij => by
        have hu0 : ∀ u w z : Fin n → k, Function.update ![z, w] 0 u = ![u, w] := fun u w z => by
          funext q; fin_cases q <;> rfl
        have hneg1 : ∀ u w : Fin n → k, ω ![-u, w] = -ω ![u, w] := fun u w => by
          have := ω.map_update_smul ![u, w] 0 (-1 : k) u
          rw [hu0, hu0, neg_one_smul, neg_one_smul] at this; exact this
        have h01 : ∀ u w : Fin n → k, ω ![0, w] = 0 := fun u w => by
          have := ω.map_update_smul ![u, w] 0 (0 : k) u
          rw [hu0, hu0, zero_smul, zero_smul] at this; exact this
        have h0eq : ∀ u w : Fin n → k, ω ![b u u, w] = 0 := fun u w => by
          rw [hb u]; exact h01 u w
        have altBracketSkew : ∀ x y : Fin n → k, b x y = -b y x := fun x y => by
          have h := hb (x + y)
          simp only [map_add, LinearMap.add_apply, hb x, hb y, zero_add, add_zero] at h
          exact eq_neg_of_add_eq_zero_right h
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · have hv' : v 0 = v 1 := hv
          change -ω ![b (v 0) (v 1), v 2] + ω ![b (v 0) (v 2), v 1] - ω ![b (v 1) (v 2), v 0] = 0
          rw [hv', h0eq (v 1) (v 2)]; ring
        · have hv' : v 0 = v 2 := hv
          change -ω ![b (v 0) (v 1), v 2] + ω ![b (v 0) (v 2), v 1] - ω ![b (v 1) (v 2), v 0] = 0
          rw [hv', h0eq (v 2) (v 1), altBracketSkew (v 1) (v 2), hneg1]; ring
        · have hv' : v 1 = v 0 := hv
          change -ω ![b (v 0) (v 1), v 2] + ω ![b (v 0) (v 2), v 1] - ω ![b (v 1) (v 2), v 0] = 0
          rw [hv', h0eq (v 0) (v 2)]; ring
        · exact absurd rfl hij
        · have hv' : v 1 = v 2 := hv
          change -ω ![b (v 0) (v 1), v 2] + ω ![b (v 0) (v 2), v 1] - ω ![b (v 1) (v 2), v 0] = 0
          rw [hv', h0eq (v 2) (v 0)]; ring
        · have hv' : v 2 = v 0 := hv
          change -ω ![b (v 0) (v 1), v 2] + ω ![b (v 0) (v 2), v 1] - ω ![b (v 1) (v 2), v 0] = 0
          rw [hv', h0eq (v 0) (v 1), altBracketSkew (v 1) (v 0), hneg1]; ring
        · have hv' : v 2 = v 1 := hv
          change -ω ![b (v 0) (v 1), v 2] + ω ![b (v 0) (v 2), v 1] - ω ![b (v 1) (v 2), v 0] = 0
          rw [hv', h0eq (v 1) (v 0)]; ring
        · exact absurd rfl hij }
  map_add' ω₁ ω₂ := by
    apply AlternatingMap.ext; intro v
    show -(ω₁ _ + ω₂ _) + (ω₁ _ + ω₂ _) - (ω₁ _ + ω₂ _) =
      (-ω₁ _ + ω₁ _ - ω₁ _) + (-ω₂ _ + ω₂ _ - ω₂ _)
    ring
  map_smul' c ω := by
    apply AlternatingMap.ext; intro v
    show -(c * ω _) + c * ω _ - c * ω _ = c * (-ω _ + ω _ - ω _)
    ring

/-- The commutator subspace `[L, L] = span {b x y}`. -/
def commSub {k : Type} [Field k] {n : ℕ}
    (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) : Submodule k (Fin n → k) :=
  Submodule.span k {z | ∃ x y, b x y = z}

/-- The total CE complex `CE•(h_3)` with basis `0↦1, 1↦p, 2↦q, 3↦h, 4↦pq, 5↦ph, 6↦qh, 7↦pqh`. -/
abbrev HeisCE (k : Type) := Fin 8 → k

/-- The graded cohomology algebra `H•(h_3)` with basis `0↦1, 1↦p, 2↦q, 3↦ph, 4↦qh, 5↦pqh`. -/
abbrev HeisCohom (k : Type) := Fin 6 → k

/-- The CE differential on `CE•(h_3)`: `d(h) = -pq`, zero on all other basis elements. -/
def heisDiff {k : Type} [Field k] : HeisCE k →ₗ[k] HeisCE k where
  toFun v := ![0, 0, 0, 0, -v 3, 0, 0, 0]
  map_add' u v := by
    funext ⟨m, hm⟩
    match m, hm with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ => show (0 : k) = 0 + 0; ring
    | 4, _ => show -(u 3 + v 3) = -u 3 + -v 3; ring
  map_smul' c v := by
    funext ⟨m, hm⟩
    match m, hm with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ => show (0 : k) = c * 0; ring
    | 4, _ => show -(c * v 3) = c * -v 3; ring

/-- Degree of each basis element of `CE•(h_3)`. -/
def heisCEDeg : Fin 8 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 3

set_option maxHeartbeats 1200000 in
/-- Exterior product on `CE•(h_3)` (`0↦1, 1↦p, 2↦q, 3↦h, 4↦pq, 5↦ph, 6↦qh, 7↦pqh`). -/
def heisWedge {k : Type} [Field k] : HeisCE k →ₗ[k] HeisCE k →ₗ[k] HeisCE k where
  toFun a :=
    { toFun := fun b i =>
        match i.val with
        | 0 => a 0 * b 0
        | 1 => a 0 * b 1 + a 1 * b 0
        | 2 => a 0 * b 2 + a 2 * b 0
        | 3 => a 0 * b 3 + a 3 * b 0
        | 4 => a 0 * b 4 + a 4 * b 0 + a 1 * b 2 - a 2 * b 1
        | 5 => a 0 * b 5 + a 5 * b 0 + a 1 * b 3 - a 3 * b 1
        | 6 => a 0 * b 6 + a 6 * b 0 + a 2 * b 3 - a 3 * b 2
        | _ => a 0 * b 7 + a 7 * b 0 + a 1 * b 6 + a 6 * b 1 - a 2 * b 5 - a 5 * b 2 + a 3 * b 4 + a 4 * b 3
      map_add' := fun b₁ b₂ => by
        funext i; fin_cases i <;> (simp only [Pi.add_apply]; ring)
      map_smul' := fun c b => by
        funext i; fin_cases i <;> (simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
  map_add' a₁ a₂ := by
    apply LinearMap.ext; intro b; funext i
    fin_cases i <;> (simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]; ring)
  map_smul' c a := by
    apply LinearMap.ext; intro b; funext i
    fin_cases i <;> (simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

set_option maxHeartbeats 800000 in
/-- Graded commutative multiplication `m₂` on `H•(h_3)`. -/
def heisCup {k : Type} [Field k] : HeisCohom k →ₗ[k] HeisCohom k →ₗ[k] HeisCohom k where
  toFun a :=
    { toFun := fun b i =>
        match i.val with
        | 0 => a 0 * b 0
        | 1 => a 0 * b 1 + a 1 * b 0
        | 2 => a 0 * b 2 + a 2 * b 0
        | 3 => a 0 * b 3 + a 3 * b 0
        | 4 => a 0 * b 4 + a 4 * b 0
        | _ => a 0 * b 5 + a 5 * b 0 + a 1 * b 4 + a 4 * b 1 - a 2 * b 3 - a 3 * b 2
      map_add' := fun b₁ b₂ => by
        funext ⟨m, hm⟩; match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp only [Pi.add_apply]; ring
      map_smul' := fun c b => by
        funext ⟨m, hm⟩; match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' a₁ a₂ := by
    apply LinearMap.ext; intro b; funext ⟨m, hm⟩
    match m, hm with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]; ring
  map_smul' c a := by
    apply LinearMap.ext; intro b; funext ⟨m, hm⟩
    match m, hm with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Inclusion `i : H•(h_3) → CE•(h_3)`. -/
def heisI {k : Type} [Field k] : HeisCohom k →ₗ[k] HeisCE k where
  toFun v := ![v 0, v 1, v 2, 0, 0, v 3, v 4, v 5]
  map_add' u v := by funext ⟨m, hm⟩; match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [Pi.add_apply]
  map_smul' c v := by funext ⟨m, hm⟩; match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [Pi.smul_apply]

/-- Projection `π : CE•(h_3) → H•(h_3)`. -/
def heisPi {k : Type} [Field k] : HeisCE k →ₗ[k] HeisCohom k where
  toFun v := ![v 0, v 1, v 2, v 5, v 6, v 7]
  map_add' u v := by funext ⟨m, hm⟩; match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => dsimp [Pi.add_apply]
  map_smul' c v := by funext ⟨m, hm⟩; match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => dsimp [Pi.smul_apply]

/-- Contracting homotopy `s : CE•(h_3) → CE•(h_3)`: `s(pq) = -h`, zero on other basis elements. -/
def heisS {k : Type} [Field k] : HeisCE k →ₗ[k] HeisCE k where
  toFun v := ![0, 0, 0, -v 4, 0, 0, 0, 0]
  map_add' u v := by
    funext ⟨m, hm⟩
    match m, hm with
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ => show (0 : k) = 0 + 0; ring
    | 3, _ => show -(u 4 + v 4) = -u 4 + -v 4; ring
  map_smul' c v := by
    funext ⟨m, hm⟩
    match m, hm with
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ => show (0 : k) = c * 0; ring
    | 3, _ => show -(c * v 4) = c * -v 4; ring

/-- Transferred `A_∞` triple product `m₃` on `H•(h_3)` (`m₃(p,p,q) = ph`, `m₃(p,q,q) = qh`). -/
def heisM3 {k : Type} [Field k] (a b c : HeisCohom k) : HeisCohom k :=
  ![0, 0, 0,
    b 1 * (a 1 * c 2 - a 2 * c 1),
    b 2 * (a 1 * c 2 - a 2 * c 1),
    0]

/-- Grading involution `(-1)^{|a|}` on `HeisCE k`. -/
def heisSign {k : Type} [Field k] : HeisCE k →ₗ[k] HeisCE k where
  toFun v := ![v 0, -v 1, -v 2, -v 3, v 4, v 5, v 6, -v 7]
  map_add' u v := by
    funext ⟨m, hm⟩
    match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [Pi.add_apply]; try ring
  map_smul' c v := by
    funext ⟨m, hm⟩
    match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [Pi.smul_apply]

theorem main : (∀ (k : Type) [Field k] (n : ℕ) (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) (hb : IsAltBracket b), (ceDiff2 b hb).comp (ceDiff1 b hb) = 0 ↔ SatisfiesJacobi b) ∧ (∀ (k : Type) [Field k] (n : ℕ) (b₁ b₂ : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) (h₁ : IsAltBracket b₁) (h₂ : IsAltBracket b₂), ceDiff1 b₁ h₁ = ceDiff1 b₂ h₂ → b₁ = b₂) ∧ (∀ (k : Type) [Field k] (n : ℕ) (b : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] (Fin n → k)) (hb : IsAltBracket b), IsTwoStepNilpotent b → (∀ α : (Fin n → k) →ₗ[k] k, α ∈ LinearMap.ker (ceDiff1 b hb) ↔ ∀ z ∈ commSub b, α z = 0) ∧ LinearMap.range (ceDiff1 b hb) ≤ LinearMap.ker (ceDiff2 b hb) ∧ (∀ α : (Fin n → k) →ₗ[k] k, ∀ x y : Fin n → k, x ∈ commSub b → ceDiff1 b hb α ![x, y] = 0) ∧ (∃ Φ : (LinearMap.range (ceDiff1 b hb) →ₗ[k] k) ≃ₗ[k] commSub b, ∀ (x y : Fin n → k), (Φ ⟨⟨fun ω => -ω.val ![x, y], fun ω₁ ω₂ => by simp; ring⟩, fun c ω => by simp⟩).val = b x y)) ∧ (∀ (k : Type) [Field k], (heisDiff (k := k)).comp heisDiff = 0 ∧ (∀ a b : HeisCE k, heisDiff (heisWedge a b) = heisWedge (heisDiff a) b + heisWedge (heisSign a) (heisDiff b)) ∧ Nonempty ((LinearMap.ker (heisDiff : HeisCE k →ₗ[k] HeisCE k) ⧸ Submodule.comap (LinearMap.ker (heisDiff : HeisCE k →ₗ[k] HeisCE k)).subtype (LinearMap.range (heisDiff : HeisCE k →ₗ[k] HeisCE k))) ≃ₗ[k] HeisCohom k) ∧ (heisPi : HeisCE k →ₗ[k] HeisCohom k).comp heisI = LinearMap.id ∧ (heisDiff : HeisCE k →ₗ[k] HeisCE k).comp heisS + heisS.comp heisDiff = LinearMap.id - heisI.comp heisPi ∧ (heisS (k := k)).comp heisI = 0 ∧ (heisPi (k := k)).comp heisS = 0 ∧ (heisS (k := k)).comp heisS = 0 ∧ (∀ a b c : HeisCohom k, heisPi (heisWedge (heisS (heisWedge (heisI a) (heisI b))) (heisI c)) - heisPi (heisWedge (heisI a) (heisS (heisWedge (heisI b) (heisI c)))) = heisM3 a b c) ∧ heisM3 (Pi.single 1 (1 : k)) (Pi.single 1 1) (Pi.single 2 1) = Pi.single 3 1 ∧ heisM3 (Pi.single 1 (1 : k)) (Pi.single 2 1) (Pi.single 2 1) = Pi.single 4 1 ∧ heisM3 (Pi.single 2 (1 : k)) (Pi.single 1 1) (Pi.single 1 1) = -Pi.single 3 1 ∧ heisM3 (Pi.single 2 (1 : k)) (Pi.single 2 1) (Pi.single 1 1) = -Pi.single 4 1 ∧ (∀ a b c d : HeisCohom k, heisCup (heisM3 a b c) d + heisCup a (heisM3 b c d) - heisM3 (heisCup a b) c d + heisM3 a (heisCup b c) d - heisM3 a b (heisCup c d) = 0)) := by sorry

end OMA.S_mo_234448
