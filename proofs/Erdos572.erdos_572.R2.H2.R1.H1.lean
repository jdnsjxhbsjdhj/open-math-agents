-- Credit: @longvvy
import OMAReductions.R_Erdos572_erdos_572_R2_H2_R1

/-!
# `ex(n, C_{10}) ≫ n^{6/5}` via the Affine Chart of the Split Cayley Generalized Hexagon

We construct the `q`-regular bipartite open affine sub-hexagon of the split Cayley generalized
hexagon `H(q)` on `𝔽_q^5 ⊕ 𝔽_q^5` (`2 q^5` vertices, `q^6` edges), embed its points into the
7-dimensional pure imaginary Zorn split octonions, and prove `C_{10}`-freeness over any field `F`
via linearized right alternativity and the 2-path octonion product formula.
-/

namespace Erdos572C10Proof

/-- Zorn `2 × 2` vector-matrix split octonions over a commutative ring `F`. -/
structure Oct (F : Type*) where
  a : F
  u0 : F
  u1 : F
  u2 : F
  v0 : F
  v1 : F
  v2 : F
  d : F

namespace Oct

lemma mk_eq {F : Type*} {x y : Oct F}
    (ha : x.a = y.a) (hu0 : x.u0 = y.u0) (hu1 : x.u1 = y.u1) (hu2 : x.u2 = y.u2)
    (hv0 : x.v0 = y.v0) (hv1 : x.v1 = y.v1) (hv2 : x.v2 = y.v2) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y
  simp only [mk.injEq] at *
  exact ⟨ha, hu0, hu1, hu2, hv0, hv1, hv2, hd⟩

section RingOps
variable {F : Type*} [CommRing F]

def zero : Oct F := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def add (x y : Oct F) : Oct F :=
  ⟨x.a + y.a, x.u0 + y.u0, x.u1 + y.u1, x.u2 + y.u2,
   x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2, x.d + y.d⟩

def smul (c : F) (x : Oct F) : Oct F :=
  ⟨c * x.a, c * x.u0, c * x.u1, c * x.u2, c * x.v0, c * x.v1, c * x.v2, c * x.d⟩

/-- Zorn vector-matrix multiplication on `Oct F`. -/
def mul (x y : Oct F) : Oct F :=
  ⟨x.a * y.a + x.u0 * y.v0 + x.u1 * y.v1 + x.u2 * y.v2,
   x.a * y.u0 + y.d * x.u0 - (x.v1 * y.v2 - x.v2 * y.v1),
   x.a * y.u1 + y.d * x.u1 - (x.v2 * y.v0 - x.v0 * y.v2),
   x.a * y.u2 + y.d * x.u2 - (x.v0 * y.v1 - x.v1 * y.v0),
   x.d * y.v0 + y.a * x.v0 + (x.u1 * y.u2 - x.u2 * y.u1),
   x.d * y.v1 + y.a * x.v1 + (x.u2 * y.u0 - x.u0 * y.u2),
   x.d * y.v2 + y.a * x.v2 + (x.u0 * y.u1 - x.u1 * y.u0),
   x.v0 * y.u0 + x.v1 * y.u1 + x.v2 * y.u2 + x.d * y.d⟩

/-- Polarized norm bilinear form `N(x + y) - N(x) - N(y)`. -/
def bform (x y : Oct F) : F :=
  x.a * y.d + x.d * y.a -
    (x.u0 * y.v0 + x.u1 * y.v1 + x.u2 * y.v2) -
    (y.u0 * x.v0 + y.u1 * x.v1 + y.u2 * x.v2)

lemma smul_mul (c : F) (x y : Oct F) : mul (smul c x) y = smul c (mul x y) := by
  apply mk_eq <;> dsimp [mul, smul] <;> ring

lemma mul_smul (c : F) (x y : Oct F) : mul x (smul c y) = smul c (mul x y) := by
  apply mk_eq <;> dsimp [mul, smul] <;> ring

lemma smul_smul (c₁ c₂ : F) (x : Oct F) : smul c₁ (smul c₂ x) = smul (c₁ * c₂) x := by
  apply mk_eq <;> dsimp [smul] <;> ring

@[simp]
lemma smul_zero_left (x : Oct F) : smul (0 : F) x = zero := by
  apply mk_eq <;> dsimp [smul, zero] <;> ring

end RingOps

end Oct

/-- Point coordinates `(v1, v2, a, u2, u1) ∈ F^5` of the open affine chart of `H(F)`. -/
abbrev Pt (F : Type*) := F × F × F × F × F

/-- Line coordinates `(k, l1, l2, l3, l4) ∈ F^5` of the open affine chart of `H(F)`. -/
abbrev Ln (F : Type*) := F × F × F × F × F

section Algebra
variable {F : Type*} [CommRing F]

/-- Point-line incidence equations of the affine split Cayley generalized hexagon. -/
def Inc (p : Pt F) (l : Ln F) : Prop :=
  p.2.1 = l.2.1 + l.1 * p.1 ∧
  p.2.2.1 = -l.2.2.1 + l.2.1 * p.1 ∧
  p.2.2.2.1 = l.2.2.2.1 + l.2.2.1 * p.1 ∧
  p.2.2.2.2 = l.2.2.2.2 - (l.2.1 ^ 2 + l.1 * l.2.2.1) * p.1

/-- Unique point on line `l` with first coordinate `v1`. -/
def ptOnLine (l : Ln F) (v1 : F) : Pt F :=
  (v1,
   l.2.1 + l.1 * v1,
   -l.2.2.1 + l.2.1 * v1,
   l.2.2.2.1 + l.2.2.1 * v1,
   l.2.2.2.2 - (l.2.1 ^ 2 + l.1 * l.2.2.1) * v1)

/-- Unique line through point `p` with slope coordinate `k`. -/
def lineThrough (p : Pt F) (k : F) : Ln F :=
  let l1 := p.2.1 - k * p.1
  let l2 := l1 * p.1 - p.2.2.1
  let l3 := p.2.2.2.1 - l2 * p.1
  let l4 := p.2.2.2.2 + (l1 ^ 2 + k * l2) * p.1
  (k, l1, l2, l3, l4)

lemma inc_lineThrough (p : Pt F) (k : F) : Inc p (lineThrough p k) := by
  rcases p with ⟨v1, v2, a, u2, u1⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [lineThrough] <;> ring

lemma eq_ptOnLine_of_inc {p : Pt F} {l : Ln F} (h : Inc p l) : p = ptOnLine l p.1 := by
  rcases p with ⟨v1, v2, a, u2, u1⟩
  rcases h with ⟨h1, h2, h3, h4⟩
  dsimp at h1 h2 h3 h4
  dsimp [ptOnLine]
  rw [h1, h2, h3, h4]

lemma eq_lineThrough_of_inc {p : Pt F} {l : Ln F} (h : Inc p l) : l = lineThrough p l.1 := by
  rcases p with ⟨v1, v2, a, u2, u1⟩
  rcases l with ⟨k, l1, l2, l3, l4⟩
  rcases h with ⟨h1, h2, h3, h4⟩
  dsimp at h1 h2 h3 h4
  have hl1 : l1 = v2 - k * v1 := by linear_combination -h1
  have hl2 : l2 = l1 * v1 - a := by linear_combination h2
  have hl3 : l3 = u2 - l2 * v1 := by linear_combination -h3
  have hl4 : l4 = u1 + (l1 ^ 2 + k * l2) * v1 := by linear_combination -h4
  dsimp [lineThrough]
  rw [← hl1, ← hl2, ← hl3, ← hl4]

/-- Embedding of affine points into isotropic pure imaginary Zorn split octonions (`u0 = 1`). -/
def pVec (p : Pt F) : Oct F :=
  let v1 := p.1
  let v2 := p.2.1
  let a := p.2.2.1
  let u2 := p.2.2.2.1
  let u1 := p.2.2.2.2
  ⟨a, 1, u1, u2, -a ^ 2 - u1 * v1 - u2 * v2, v1, v2, -a⟩

lemma pVec_injective {p q : Pt F} (h : pVec p = pVec q) : p = q := by
  rcases p with ⟨pv1, pv2, pa, pu2, pu1⟩
  rcases q with ⟨qv1, qv2, qa, qu2, qu1⟩
  have hv1 : pv1 = qv1 := congrArg Oct.v1 h
  have hv2 : pv2 = qv2 := congrArg Oct.v2 h
  have ha : pa = qa := congrArg Oct.a h
  have hu2 : pu2 = qu2 := congrArg Oct.u2 h
  have hu1 : pu1 = qu1 := congrArg Oct.u1 h
  rw [hv1, hv2, ha, hu2, hu1]

/-- Collinear points are orthogonal under the octonion norm bilinear form `bform`. -/
lemma bform_eq_zero_of_inc {p₁ p₂ : Pt F} {l : Ln F} (h1 : Inc p₁ l) (h2 : Inc p₂ l) :
    Oct.bform (pVec p₁) (pVec p₂) = 0 := by
  rw [eq_ptOnLine_of_inc h1, eq_ptOnLine_of_inc h2]
  rcases l with ⟨k, l1, l2, l3, l4⟩
  dsimp [ptOnLine, pVec, Oct.bform]
  ring

/-- Octonion product of the endpoints of a 2-path `p₀ - l₀ - p₁ - l₁ - p₂` is a scalar multiple
of the middle point `pVec p₁`. -/
lemma two_path_mul {p₀ p₁ p₂ : Pt F} {l₀ l₁ : Ln F}
    (h00 : Inc p₀ l₀) (h10 : Inc p₁ l₀) (h11 : Inc p₁ l₁) (h21 : Inc p₂ l₁) :
    Oct.mul (pVec p₀) (pVec p₂) =
      Oct.smul ((p₀.1 - p₁.1) * (p₂.1 - p₁.1) * (l₀.1 - l₁.1)) (pVec p₁) := by
  have hp0 := eq_ptOnLine_of_inc h00
  have hp2 := eq_ptOnLine_of_inc h21
  have hl0 := eq_lineThrough_of_inc h10
  have hl1 := eq_lineThrough_of_inc h11
  rw [hp0, hp2, hl0, hl1]
  rcases p₁ with ⟨v1, v2, a, u2, u1⟩
  apply Oct.mk_eq <;> dsimp [lineThrough, ptOnLine, pVec, Oct.mul, Oct.smul] <;> ring

/-- Linearized right alternativity for pure imaginary point octonions. -/
lemma right_alt_pVec (p₀ p₂ p₃ : Pt F) :
    Oct.add (Oct.mul (Oct.mul (pVec p₀) (pVec p₂)) (pVec p₃))
      (Oct.mul (Oct.mul (pVec p₀) (pVec p₃)) (pVec p₂)) =
      Oct.smul (-Oct.bform (pVec p₂) (pVec p₃)) (pVec p₀) := by
  rcases p₀ with ⟨v10, v20, a0, u20, u10⟩
  rcases p₂ with ⟨v12, v22, a2, u22, u12⟩
  rcases p₃ with ⟨v13, v23, a3, u23, u13⟩
  apply Oct.mk_eq <;> dsimp [pVec, Oct.add, Oct.mul, Oct.smul, Oct.bform] <;> ring

end Algebra

/-- No simple 10-cycle `p₀ - l₀ - p₁ - l₁ - p₂ - l₂ - p₃ - l₃ - p₄ - l₄ - p₀` exists over any field. -/
theorem decagon_false {F : Type*} [Field F]
    (p₀ p₁ p₂ p₃ p₄ : Pt F) (l₀ l₁ l₂ l₃ l₄ : Ln F)
    (hp01 : p₀ ≠ p₁) (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃)
    (hl01 : l₀ ≠ l₁) (hl12 : l₁ ≠ l₂)
    (i00 : Inc p₀ l₀) (i10 : Inc p₁ l₀)
    (i11 : Inc p₁ l₁) (i21 : Inc p₂ l₁)
    (i22 : Inc p₂ l₂) (i32 : Inc p₃ l₂)
    (i33 : Inc p₃ l₃) (i43 : Inc p₄ l₃)
    (i44 : Inc p₄ l₄) (i04 : Inc p₀ l₄) : False := by
  have hv01 : p₀.1 - p₁.1 ≠ 0 := by
    refine sub_ne_zero.mpr fun h => hp01 ?_
    rw [eq_ptOnLine_of_inc i00, eq_ptOnLine_of_inc i10, h]
  have hv21 : p₂.1 - p₁.1 ≠ 0 := by
    refine sub_ne_zero.mpr fun h => hp12 ?_
    rw [eq_ptOnLine_of_inc i11, eq_ptOnLine_of_inc i21, h]
  have hv12 : p₁.1 - p₂.1 ≠ 0 := by
    refine sub_ne_zero.mpr fun h => hp12 ?_
    rw [eq_ptOnLine_of_inc i11, eq_ptOnLine_of_inc i21, h]
  have hv32 : p₃.1 - p₂.1 ≠ 0 := by
    refine sub_ne_zero.mpr fun h => hp23 ?_
    rw [eq_ptOnLine_of_inc i22, eq_ptOnLine_of_inc i32, h]
  have hk01 : l₀.1 - l₁.1 ≠ 0 := by
    refine sub_ne_zero.mpr fun h => hl01 ?_
    rw [eq_lineThrough_of_inc i10, eq_lineThrough_of_inc i11, h]
  have hk12 : l₁.1 - l₂.1 ≠ 0 := by
    refine sub_ne_zero.mpr fun h => hl12 ?_
    rw [eq_lineThrough_of_inc i21, eq_lineThrough_of_inc i22, h]
  let c₁ : F := (p₀.1 - p₁.1) * (p₂.1 - p₁.1) * (l₀.1 - l₁.1)
  let c₂ : F := (p₁.1 - p₂.1) * (p₃.1 - p₂.1) * (l₁.1 - l₂.1)
  let d₄ : F := (p₀.1 - p₄.1) * (p₃.1 - p₄.1) * (l₄.1 - l₃.1)
  let d₃ : F := (p₄.1 - p₃.1) * (p₂.1 - p₃.1) * (l₃.1 - l₂.1)
  have hc₁ : c₁ ≠ 0 := mul_ne_zero (mul_ne_zero hv01 hv21) hk01
  have hc₂ : c₂ ≠ 0 := mul_ne_zero (mul_ne_zero hv12 hv32) hk12
  have hc₁₂ : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁ hc₂
  have hm02 : Oct.mul (pVec p₀) (pVec p₂) = Oct.smul c₁ (pVec p₁) :=
    two_path_mul i00 i10 i11 i21
  have hm13 : Oct.mul (pVec p₁) (pVec p₃) = Oct.smul c₂ (pVec p₂) :=
    two_path_mul i11 i21 i22 i32
  have hm03 : Oct.mul (pVec p₀) (pVec p₃) = Oct.smul d₄ (pVec p₄) :=
    two_path_mul i04 i44 i43 i33
  have hm42 : Oct.mul (pVec p₄) (pVec p₂) = Oct.smul d₃ (pVec p₃) :=
    two_path_mul i43 i33 i32 i22
  have hbf23 : Oct.bform (pVec p₂) (pVec p₃) = 0 :=
    bform_eq_zero_of_inc i22 i32
  have halt := right_alt_pVec p₀ p₂ p₃
  rw [hm02, Oct.smul_mul, hm13, Oct.smul_smul,
      hm03, Oct.smul_mul, hm42, Oct.smul_smul,
      hbf23, neg_zero, Oct.smul_zero_left] at halt
  have hu0 : (c₁ * c₂) * (1 : F) + (d₄ * d₃) * (1 : F) = 0 := by
    have h := congrArg Oct.u0 halt
    simpa [Oct.add, Oct.smul, Oct.zero, pVec] using h
  have hd_eq : d₄ * d₃ = -(c₁ * c₂) := by linear_combination hu0
  rw [hd_eq] at halt
  have hvec_eq : pVec p₂ = pVec p₃ := by
    have eq_of_coord (x y : F) (h : (c₁ * c₂) * x + -(c₁ * c₂) * y = 0) : x = y := by
      have hmul : (c₁ * c₂) * (x - y) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc₁₂)
    apply Oct.mk_eq
    · exact eq_of_coord _ _ (by simpa [Oct.add, Oct.smul, Oct.zero] using congrArg Oct.a halt)
    · exact eq_of_coord _ _ (by simpa [Oct.add, Oct.smul, Oct.zero] using congrArg Oct.u0 halt)
    · exact eq_of_coord _ _ (by simpa [Oct.add, Oct.smul, Oct.zero] using congrArg Oct.u1 halt)
    · exact eq_of_coord _ _ (by simpa [Oct.add, Oct.smul, Oct.zero] using congrArg Oct.u2 halt)
    · exact eq_of_coord _ _ (by simpa [Oct.add, Oct.smul, Oct.zero] using congrArg Oct.v0 halt)
    · exact eq_of_coord _ _ (by simpa [Oct.add, Oct.smul, Oct.zero] using congrArg Oct.v1 halt)
    · exact eq_of_coord _ _ (by simpa [Oct.add, Oct.smul, Oct.zero] using congrArg Oct.v2 halt)
    · exact eq_of_coord _ _ (by simpa [Oct.add, Oct.smul, Oct.zero] using congrArg Oct.d halt)
  exact hp23 (pVec_injective hvec_eq)

/-- Unpack a bipartite 10-cycle starting at a point vertex `Sum.inl p₀`. -/
lemma ten_false_aux {q : ℕ} [Fact q.Prime]
    (G : SimpleGraph (Pt (ZMod q) ⊕ Ln (ZMod q)))
    (hll : ∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p'))
    (hrr : ∀ l l', ¬ G.Adj (Sum.inr l) (Sum.inr l'))
    (hlr : ∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔ Inc p l)
    (w : Fin 10 → Pt (ZMod q) ⊕ Ln (ZMod q))
    (hinj : Function.Injective w)
    (hadj : ∀ i : Fin 10, G.Adj (w i) (w (i + 1)))
    (p₀ : Pt (ZMod q)) (hw0 : w 0 = Sum.inl p₀) : False := by
  have stepL : ∀ {u : Pt (ZMod q) ⊕ Ln (ZMod q)} {p : Pt (ZMod q)},
      G.Adj (Sum.inl p) u → ∃ l : Ln (ZMod q), u = Sum.inr l ∧ Inc p l := by
    intro u p hadj_pu
    rcases u with p' | l
    · exact (hll p p' hadj_pu).elim
    · exact ⟨l, rfl, (hlr p l).mp hadj_pu⟩
  have stepP : ∀ {u : Pt (ZMod q) ⊕ Ln (ZMod q)} {l : Ln (ZMod q)},
      G.Adj (Sum.inr l) u → ∃ p : Pt (ZMod q), u = Sum.inl p ∧ Inc p l := by
    intro u l hadj_lu
    rcases u with p | l'
    · rw [G.adj_comm] at hadj_lu
      exact ⟨p, rfl, (hlr p l).mp hadj_lu⟩
    · exact (hrr l l' hadj_lu).elim
  have a0 : G.Adj (w 0) (w 1) := hadj 0
  have a1 : G.Adj (w 1) (w 2) := hadj 1
  have a2 : G.Adj (w 2) (w 3) := hadj 2
  have a3 : G.Adj (w 3) (w 4) := hadj 3
  have a4 : G.Adj (w 4) (w 5) := hadj 4
  have a5 : G.Adj (w 5) (w 6) := hadj 5
  have a6 : G.Adj (w 6) (w 7) := hadj 6
  have a7 : G.Adj (w 7) (w 8) := hadj 7
  have a8 : G.Adj (w 8) (w 9) := hadj 8
  have a9 : G.Adj (w 9) (w 0) := by simpa using hadj 9
  rw [hw0] at a0 a9
  obtain ⟨l₀, hw1, i00⟩ := stepL a0
  rw [hw1] at a1
  obtain ⟨p₁, hw2, i10⟩ := stepP a1
  rw [hw2] at a2
  obtain ⟨l₁, hw3, i11⟩ := stepL a2
  rw [hw3] at a3
  obtain ⟨p₂, hw4, i21⟩ := stepP a3
  rw [hw4] at a4
  obtain ⟨l₂, hw5, i22⟩ := stepL a4
  rw [hw5] at a5
  obtain ⟨p₃, hw6, i32⟩ := stepP a5
  rw [hw6] at a6
  obtain ⟨l₃, hw7, i33⟩ := stepL a6
  rw [hw7] at a7
  obtain ⟨p₄, hw8, i43⟩ := stepP a7
  rw [hw8] at a8
  obtain ⟨l₄, hw9, i44⟩ := stepL a8
  rw [hw9, G.adj_comm] at a9
  have i04 : Inc p₀ l₄ := (hlr p₀ l₄).mp a9
  have hp01 : p₀ ≠ p₁ := fun h => by
    have : (0 : Fin 10) = 2 := hinj (by rw [hw0, hw2, h])
    omega
  have hp12 : p₁ ≠ p₂ := fun h => by
    have : (2 : Fin 10) = 4 := hinj (by rw [hw2, hw4, h])
    omega
  have hp23 : p₂ ≠ p₃ := fun h => by
    have : (4 : Fin 10) = 6 := hinj (by rw [hw4, hw6, h])
    omega
  have hl01 : l₀ ≠ l₁ := fun h => by
    have : (1 : Fin 10) = 3 := hinj (by rw [hw1, hw3, h])
    omega
  have hl12 : l₁ ≠ l₂ := fun h => by
    have : (3 : Fin 10) = 5 := hinj (by rw [hw3, hw5, h])
    omega
  exact decagon_false p₀ p₁ p₂ p₃ p₄ l₀ l₁ l₂ l₃ l₄
    hp01 hp12 hp23 hl01 hl12 i00 i10 i11 i21 i22 i32 i33 i43 i44 i04

/-- No injective homomorphism from `C_{10}` into the affine split-Cayley hexagon graph exists. -/
theorem ten_false {q : ℕ} [Fact q.Prime]
    (G : SimpleGraph (Pt (ZMod q) ⊕ Ln (ZMod q)))
    (hll : ∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p'))
    (hrr : ∀ l l', ¬ G.Adj (Sum.inr l) (Sum.inr l'))
    (hlr : ∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔ Inc p l)
    (w : Fin 10 → Pt (ZMod q) ⊕ Ln (ZMod q))
    (hinj : Function.Injective w)
    (hadj : ∀ i : Fin 10, G.Adj (w i) (w (i + 1))) : False := by
  rcases hw0 : w 0 with p₀ | l₀
  · exact ten_false_aux G hll hrr hlr w hinj hadj p₀ hw0
  · have a0 : G.Adj (w 0) (w 1) := hadj 0
    rw [hw0] at a0
    rcases hw1 : w 1 with p₁ | l₁
    · let w' : Fin 10 → Pt (ZMod q) ⊕ Ln (ZMod q) := fun i => w (i + 1)
      have hinj' : Function.Injective w' := fun i j h => add_right_cancel (hinj h)
      have hadj' : ∀ i : Fin 10, G.Adj (w' i) (w' (i + 1)) := fun i => by
        simpa [w', add_assoc] using hadj (i + 1)
      have hw'0 : w' 0 = Sum.inl p₁ := by simpa [w'] using hw1
      exact ten_false_aux G hll hrr hlr w' hinj' hadj' p₁ hw'0
    · rw [hw1] at a0
      exact hrr l₀ l₁ a0

/-- Construction of the bipartite incidence `SimpleGraph` on `Pt (ZMod q) ⊕ Ln (ZMod q)`. -/
theorem exists_graph (q : ℕ) [Fact q.Prime] :
    ∃ G : SimpleGraph (Pt (ZMod q) ⊕ Ln (ZMod q)),
      (∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p')) ∧
      (∀ l l', ¬ G.Adj (Sum.inr l) (Sum.inr l')) ∧
      (∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔ Inc p l) := by
  refine ⟨SimpleGraph.fromRel (fun u v => Sum.elim (fun p => Sum.elim (fun _ => False)
    (fun l => Inc p l) v) (fun _ => False) u), ?_, ?_, ?_⟩
  · intro p p'; simp [SimpleGraph.fromRel_adj]
  · intro l l'; simp [SimpleGraph.fromRel_adj]
  · intro p l; simp [SimpleGraph.fromRel_adj]

/-- Lower bound `q^6 ≤ |E(G.map e)|` from the `q^5 × q` distinct point-slope pairs `(p, k)`. -/
theorem edges_ge_map {q : ℕ} [Fact q.Prime] {n : ℕ}
    (G : SimpleGraph (Pt (ZMod q) ⊕ Ln (ZMod q)))
    (hlr : ∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔ Inc p l)
    (e : (Pt (ZMod q) ⊕ Ln (ZMod q)) ↪ Fin n)
    [Fintype (G.map e).edgeSet] :
    q ^ 6 ≤ (G.map e).edgeFinset.card := by
  classical
  have h : (Finset.univ : Finset (Pt (ZMod q) × ZMod q)).card ≤
      (G.map e).edgeFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun t => s(e (Sum.inl t.1), e (Sum.inr (lineThrough t.1 t.2)))) ?_ ?_
    · intro t _
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (SimpleGraph.map_adj _ _ _ _).2 ⟨_, _, (hlr _ _).2 (inc_lineThrough t.1 t.2), rfl, rfl⟩
    · rintro ⟨p, k⟩ _ ⟨p', k'⟩ _ hEq
      simp only [Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · simp only [Sum.inl.injEq, Sum.inr.injEq] at h1 h2
        subst h1
        have hk : k = k' := congrArg Prod.fst h2
        subst hk
        rfl
      · simp at h1
  have hcard : (Finset.univ : Finset (Pt (ZMod q) × ZMod q)).card = q ^ 6 := by
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
    ring
  rwa [hcard] at h

/-- `G.map e` contains no copy of `C_{10}`. -/
theorem free_map {q : ℕ} [Fact q.Prime] {n : ℕ}
    (G : SimpleGraph (Pt (ZMod q) ⊕ Ln (ZMod q)))
    (hll : ∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p'))
    (hrr : ∀ l l', ¬ G.Adj (Sum.inr l) (Sum.inr l'))
    (hlr : ∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔ Inc p l)
    (e : (Pt (ZMod q) ⊕ Ln (ZMod q)) ↪ Fin n) :
    (SimpleGraph.cycleGraph 10).Free (G.map e) := by
  have cyc : ∀ i : Fin 10, (SimpleGraph.cycleGraph 10).Adj i (i + 1) := fun i => by
    rw [SimpleGraph.cycleGraph_adj]; right; exact add_sub_cancel_left _ _
  rintro ⟨c⟩
  have hmem : ∀ i, ∃ u, e u = c.toHom i := by
    intro i
    obtain ⟨u, v, -, hu, -⟩ := (SimpleGraph.map_adj _ _ _ _).1 (c.toHom.map_adj (cyc i))
    exact ⟨u, hu⟩
  choose w hw using hmem
  refine ten_false G hll hrr hlr w ?_ fun i => ?_
  · intro i j hij
    apply c.injective'
    rw [← hw i, ← hw j, hij]
  · obtain ⟨u, v, huv, hu, hv⟩ := (SimpleGraph.map_adj _ _ _ _).1 (c.toHom.map_adj (cyc i))
    have h1 : u = w i := e.injective (by rw [hu, hw])
    have h2 : v = w (i + 1) := e.injective (by rw [hv, hw])
    rwa [h1, h2] at huv

/-- For every prime `q` with `2 q^5 ≤ n`, `ex(n, C_{10}) ≥ q^6`. -/
theorem ext_ge {q : ℕ} [Fact q.Prime] (n : ℕ) (hn : 2 * q ^ 5 ≤ n) :
    q ^ 6 ≤ SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 10) := by
  classical
  obtain ⟨G, hll, hrr, hlr⟩ := exists_graph q
  have hle : Fintype.card (Pt (ZMod q) ⊕ Ln (ZMod q)) ≤ n := by
    have hcard : Fintype.card (Pt (ZMod q) ⊕ Ln (ZMod q)) = 2 * q ^ 5 := by
      simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card]
      ring
    omega
  let e : (Pt (ZMod q) ⊕ Ln (ZMod q)) ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hle)
  have h1 := SimpleGraph.card_edgeFinset_le_extremalNumber (free_map G hll hrr hlr e)
  rw [Fintype.card_fin] at h1
  exact (edges_ge_map G hlr e).trans h1

/-- Transfer `ex(n, C_{10}) ≥ p^6` (`2 p^5 ≤ n`) to all `n ≥ 64` via Bertrand's postulate. -/
theorem prove_H1 : OMA.R_Erdos572_erdos_572_R2_H2_R1.H1 := by
  refine ⟨256, 64, by norm_num, fun n hn => ?_⟩
  show n ^ 6 ≤ 256 ^ 5 * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 10) ^ 5
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.findGreatest (fun m => 2 * m ^ 5 ≤ n) n := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := hm ▸ Nat.le_findGreatest (P := fun m => 2 * m ^ 5 ≤ n) (by omega)
    (by norm_num; omega)
  have hmle : 2 * m ^ 5 ≤ n := hm ▸ Nat.findGreatest_spec (P := fun m => 2 * m ^ 5 ≤ n) (m := 2)
    (by omega) (by norm_num; omega)
  have hm1 : m + 1 ≤ n := by
    have := Nat.le_self_pow (by norm_num : 5 ≠ 0) m
    omega
  have hmax : ¬ 2 * (m + 1) ^ 5 ≤ n :=
    Nat.findGreatest_is_greatest (P := fun m => 2 * m ^ 5 ≤ n) (by omega) hm1
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpm : p ≤ m := by omega
  have hmp : m + 1 ≤ 2 * p := by omega
  have h1 : 2 * p ^ 5 ≤ n := by
    have := Nat.pow_le_pow_left hpm 5
    omega
  have h2 : n < 64 * p ^ 5 := by
    have h3 := Nat.pow_le_pow_left hmp 5
    have hlt : n < 2 * (m + 1) ^ 5 := by omega
    calc
      n < 2 * (m + 1) ^ 5 := hlt
      _ ≤ 2 * (2 * p) ^ 5 := by omega
      _ = 64 * p ^ 5 := by ring
  have hE := ext_ge (q := p) n h1
  calc
    n ^ 6 ≤ (64 * p ^ 5) ^ 6 := Nat.pow_le_pow_left h2.le 6
    _ = 64 ^ 6 * (p ^ 6) ^ 5 := by ring
    _ ≤ 64 ^ 6 * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 10) ^ 5 := by gcongr
    _ ≤ 256 ^ 5 * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 10) ^ 5 :=
      Nat.mul_le_mul_right _ (by norm_num)

end Erdos572C10Proof

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R2_H2_R1.H1 :=
  Erdos572C10Proof.prove_H1
