import OMAReductions.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Harish-Chandra splitting and D_4-Galois descent reduction of the Schwinger-involution
noncommutative Noether problem for U(sp_4, e_min).

Over the Weyl-group cover F = K(l1, l2) of L = K(c, z) defined by
  c = (l1^2 + l2^2 - 5/2) / 2,
  z = l1^2 * l2^2 + (l1^2 + l2^2) / 4 - 19/16,
the Schwinger factor a(N) = (1/4)*N*(N+3) - c/2 + (z-c)/(4*(N+1)*(N+2)) factors exactly as
  a(M - 1) = -h(-M) * h(M + 1),  h(M) = (M - 1/2 - l1) * (M - 1/2 - l2) / (2 * M),
with M = N + 1. The gauge transformation
  X0 = h(M)^-1 * X, Y0 = h(M)^-1 * Y, DX0 = h(M+1) * DX, DY0 = h(M+1) * DY
conjugates the nonlinear Schwinger involution tau to the linear involution
  tau(X0) = -DY0, tau(Y0) = DX0, tau(DX0) = Y0, tau(DY0) = -X0,
which diagonalizes in the Weyl basis
  q1 = X0 - DY0, p1 = (DX0 + Y0)/2, q2 = X0 + DY0, p2 = (DX0 - Y0)/2
as the pure sign involution tau(q1) = q1, tau(p1) = p1, tau(q2) = -q2, tau(p2) = -p2.

We reduce OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 to three modular hypotheses:
1. H1: Harish-Chandra base-change of W2 from L = K(c, z) to F = K(l1, l2) with D_4-Galois
   automorphisms Gamma1, Gamma2, Gamma3 and explicit 8-element spanning basis of F over L.
2. H2: Exact quantum splitting of the Schwinger involution tau over F via h(M), producing
   the diagonalized Weyl basis (q1, p1, q2, p2) and explicit D_4-cocycle formulas.
3. H3: D_4-Galois descent on the split Weyl skew field W2F: existence of two commuting Weyl
   pairs fixed by tauF and Gamma1, Gamma2, Gamma3 generating (W2F)^tauF over F.
-/

open OMA.S_mo_365710

namespace OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1

private lemma weyl_frac_eq_on_gens
    {L W D : Type} [Field L] [DivisionRing W] [Algebra L W] [DivisionRing D]
    {r : ℕ} (g : WeylAlgebra L r →ₐ[L] W) (hg : IsFractionEmbedding g.toRingHom)
    (f1 f2 : W →+* D)
    (hL : ∀ l : L, f1 (algebraMap L W l) = f2 (algebraMap L W l))
    (hx : ∀ i : Fin r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inl i)))))
    (hd : ∀ i : Fin r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i)))) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) (FreeAlgebra.ι L (.inr i))))) :
    ∀ w : W, f1 w = f2 w := by
  have hfree : ∀ a : Operators L r,
      f1 (g (RingCon.mk' (ringConGen (WeylRel L r)) a)) =
      f2 (g (RingCon.mk' (ringConGen (WeylRel L r)) a)) := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 l =>
      change f1 (g (algebraMap L (WeylAlgebra L r) l)) =
        f2 (g (algebraMap L (WeylAlgebra L r) l))
      rw [g.commutes l]
      exact hL l
    | grade1 v =>
      cases v with
      | inl i => exact hx i
      | inr i => exact hd i
    | add x y hx' hy' =>
      simp only [map_add, hx', hy']
    | mul x y hx' hy' =>
      simp only [map_mul, hx', hy']
  have hA : ∀ a : WeylAlgebra L r, f1 (g a) = f2 (g a) := by
    intro a
    induction a using Quotient.inductionOn' with
    | h x => exact hfree x
  intro w
  rcases hg.2 w with ⟨a, b, _, rfl⟩
  change f1 (g a * (g b)⁻¹) = f2 (g a * (g b)⁻¹)
  rw [map_mul, map_inv₀, map_mul, map_inv₀, hA a, hA b]

private lemma subring_span8_inv_closed
    {L F W2 W2F : Type} [Field L] [Field F] [DivisionRing W2] [Algebra L W2]
    [DivisionRing W2F] [Algebra F W2F]
    (hc : L →+* F) (ι : W2 →+* W2F)
    (hιL : ∀ l : L, ι (algebraMap L W2 l) = algebraMap F W2F (hc l))
    (b8 : Fin 8 → F) (hb0 : b8 0 = 1)
    (hspan : ∀ f : F, ∃ cs : Fin 8 → L, f = ∑ i : Fin 8, hc (cs i) * b8 i)
    (S : Subring W2) (hSinv : ∀ x ∈ S, x⁻¹ ∈ S) (hSL : ∀ l : L, algebraMap L W2 l ∈ S) :
    ∃ SF : Subring W2F,
      (∀ x ∈ SF, x⁻¹ ∈ SF) ∧
      (∀ x : W2F, x ∈ SF ↔
        ∃ c : Fin 8 → W2, (∀ i, c i ∈ S) ∧
          x = ∑ i : Fin 8, ι (c i) * algebraMap F W2F (b8 i)) := by
  classical
  let B : Fin 8 → W2F := fun i => algebraMap F W2F (b8 i)
  have hB_comm : ∀ (i : Fin 8) (x : W2F), B i * x = x * B i := fun i x =>
    Algebra.commutes (b8 i) x
  let mulCoef : Fin 8 → Fin 8 → Fin 8 → L := fun i j => (hspan (b8 i * b8 j)).choose
  have hmulCoef : ∀ i j : Fin 8,
      B i * B j = ∑ k : Fin 8, ι (algebraMap L W2 (mulCoef i j k)) * B k := by
    intro i j
    have h1 := (hspan (b8 i * b8 j)).choose_spec
    have h2 : B i * B j = algebraMap F W2F (b8 i * b8 j) := by
      simp only [B, map_mul]
    rw [h2, h1, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, ← hιL]
  let carrier : Set W2F :=
    {x : W2F | ∃ c : Fin 8 → W2, (∀ i, c i ∈ S) ∧ x = ∑ i : Fin 8, ι (c i) * B i}
  have hzero : (0 : W2F) ∈ carrier := by
    refine ⟨fun _ => 0, fun _ => S.zero_mem, ?_⟩
    simp
  have hone : (1 : W2F) ∈ carrier := by
    refine ⟨fun i => if i = 0 then 1 else 0,
      fun i => by dsimp only; split_ifs; exact S.one_mem; exact S.zero_mem, ?_⟩
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [B, hb0]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hadd : ∀ {x y : W2F}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier := by
    rintro x y ⟨cx, hcx, rfl⟩ ⟨cy, hcy, rfl⟩
    refine ⟨fun i => cx i + cy i, fun i => S.add_mem (hcx i) (hcy i), ?_⟩
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add, add_mul]
  have hneg : ∀ {x : W2F}, x ∈ carrier → -x ∈ carrier := by
    rintro x ⟨cx, hcx, rfl⟩
    refine ⟨fun i => -cx i, fun i => S.neg_mem (hcx i), ?_⟩
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_neg, neg_mul]
  have hmul : ∀ {x y : W2F}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier := by
    rintro x y ⟨cx, hcx, rfl⟩ ⟨cy, hcy, rfl⟩
    refine ⟨fun k => ∑ i : Fin 8, ∑ j : Fin 8, cx i * cy j * algebraMap L W2 (mulCoef i j k),
      fun k => S.sum_mem fun i _ => S.sum_mem fun j _ =>
        S.mul_mem (S.mul_mem (hcx i) (hcy j)) (hSL _), ?_⟩
    calc
      (∑ i : Fin 8, ι (cx i) * B i) * (∑ j : Fin 8, ι (cy j) * B j)
          = ∑ i : Fin 8, ∑ j : Fin 8, (ι (cx i) * B i) * (ι (cy j) * B j) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, ι (cx i * cy j) * (B i * B j) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [map_mul, mul_assoc (ι (cx i)), ← mul_assoc (B i), hB_comm i (ι (cy j)),
                mul_assoc (ι (cy j)), ← mul_assoc (ι (cx i))]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
            ι (cx i * cy j * algebraMap L W2 (mulCoef i j k)) * B k := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [hmulCoef i j, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            simp only [map_mul, mul_assoc]
      _ = ∑ i : Fin 8, ∑ k : Fin 8, ∑ j : Fin 8,
            ι (cx i * cy j * algebraMap L W2 (mulCoef i j k)) * B k := by
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
      _ = ∑ k : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8,
            ι (cx i * cy j * algebraMap L W2 (mulCoef i j k)) * B k := Finset.sum_comm
      _ = ∑ k : Fin 8, ι (∑ i : Fin 8, ∑ j : Fin 8,
            cx i * cy j * algebraMap L W2 (mulCoef i j k)) * B k := by
            apply Finset.sum_congr rfl
            intro k _
            rw [map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [map_sum, Finset.sum_mul]
  let SF : Subring W2F :=
    { carrier := carrier
      mul_mem' := hmul
      one_mem' := hone
      add_mem' := hadd
      zero_mem' := hzero
      neg_mem' := hneg }
  have hS_in_SF : ∀ s : S, ι s.1 ∈ SF := by
    intro s
    refine ⟨fun i => if i = 0 then s.1 else 0,
      fun i => by dsimp only; split_ifs; exact s.2; exact S.zero_mem, ?_⟩
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [B, hb0]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  letI instInvS : Inv S := ⟨fun s => ⟨s.1⁻¹, hSinv s.1 s.2⟩⟩
  letI instDivRingS : DivisionRing S :=
    { toRing := S.toRing
      inv := instInvS.inv
      exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      mul_inv_cancel := fun a ha => Subtype.ext (mul_inv_cancel₀ fun h0 => ha (Subtype.ext h0))
      inv_zero := Subtype.ext inv_zero
      nnqsmul := _
      qsmul := _ }
  letI instSMulS : SMul S SF := ⟨fun s x => ⟨ι s.1 * x.1, SF.mul_mem (hS_in_SF s) x.2⟩⟩
  letI instModS : Module S SF :=
    { smul := instSMulS.smul
      one_smul := fun x => Subtype.ext (by change ι 1 * x.1 = x.1; rw [map_one, one_mul])
      mul_smul := fun a b x => Subtype.ext (by
        change ι (a.1 * b.1) * x.1 = ι a.1 * (ι b.1 * x.1)
        rw [map_mul, mul_assoc])
      smul_zero := fun a => Subtype.ext (by change ι a.1 * 0 = 0; rw [mul_zero])
      smul_add := fun a x y => Subtype.ext (by
        change ι a.1 * (x.1 + y.1) = ι a.1 * x.1 + ι a.1 * y.1
        rw [mul_add])
      add_smul := fun a b x => Subtype.ext (by
        change ι (a.1 + b.1) * x.1 = ι a.1 * x.1 + ι b.1 * x.1
        rw [map_add, add_mul])
      zero_smul := fun x => Subtype.ext (by change ι 0 * x.1 = 0; rw [map_zero, zero_mul]) }
  let evalMap : (Fin 8 → S) →ₗ[S] SF :=
    { toFun := fun c => ⟨∑ i : Fin 8, ι (c i).1 * B i, ⟨fun i => (c i).1, fun i => (c i).2, rfl⟩⟩
      map_add' := fun c1 c2 => Subtype.ext (by
        change ∑ i : Fin 8, ι ((c1 i).1 + (c2 i).1) * B i =
          (∑ i : Fin 8, ι (c1 i).1 * B i) + (∑ i : Fin 8, ι (c2 i).1 * B i)
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_add, add_mul])
      map_smul' := fun s c => Subtype.ext (by
        change ∑ i : Fin 8, ι (s.1 * (c i).1) * B i = ι s.1 * ∑ i : Fin 8, ι (c i).1 * B i
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, mul_assoc]) }
  have heval_surj : Function.Surjective evalMap := by
    rintro ⟨x, cx, hcx, rfl⟩
    exact ⟨fun i => ⟨cx i, hcx i⟩, rfl⟩
  haveI : FiniteDimensional S SF := Module.Finite.of_surjective evalMap heval_surj
  have hSF_inv : ∀ x ∈ SF, x⁻¹ ∈ SF := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simpa only [inv_zero] using SF.zero_mem
    · let rmul : SF →ₗ[S] SF :=
        { toFun := fun y => ⟨y.1 * x, SF.mul_mem y.2 hx⟩
          map_add' := fun y1 y2 => Subtype.ext (add_mul y1.1 y2.1 x)
          map_smul' := fun s y => Subtype.ext (by
            change (ι s.1 * y.1) * x = ι s.1 * (y.1 * x)
            rw [mul_assoc]) }
      have hrmul_inj : Function.Injective rmul := by
        intro y1 y2 hy
        apply Subtype.ext
        exact mul_right_cancel₀ hx0 (congrArg Subtype.val hy)
      rcases LinearMap.surjective_of_injective hrmul_inj ⟨1, SF.one_mem⟩ with ⟨y, hy⟩
      have hyx : y.1 * x = 1 := congrArg Subtype.val hy
      have hinv_eq : x⁻¹ = y.1 := by
        calc
          x⁻¹ = 1 * x⁻¹ := (one_mul x⁻¹).symm
          _ = (y.1 * x) * x⁻¹ := by rw [hyx]
          _ = y.1 * (x * x⁻¹) := mul_assoc y.1 x x⁻¹
          _ = y.1 := by rw [mul_inv_cancel₀ hx0, mul_one]
      rw [hinv_eq]
      exact y.2
  exact ⟨SF, hSF_inv, fun x => Iff.rfl⟩

private lemma field_4l_id {F : Type} [Field F] [CharZero F] (x y : F) :
    (4 : F) * (x * x + y * y) = 8 * (2⁻¹ * (x * x + y * y - 5 * 2⁻¹) + 5 * (4 : F)⁻¹) := by
  ring

/-- Harish-Chandra base-change from L = K(c, z) to F = K(l1, l2) with D_4-Galois descent. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  let L := FractionRing (MvPolynomial (Fin 2) K)
  let pL := algebraMap (MvPolynomial (Fin 2) K) L
  let l1 := pL (MvPolynomial.X 0); let l2 := pL (MvPolynomial.X 1)
  let cF : L := 2⁻¹ * (l1 * l1 + l2 * l2 - 5 * 2⁻¹)
  let zF : L := l1 * l1 * l2 * l2 + 4⁻¹ * (l1 * l1 + l2 * l2) - 19 * 16⁻¹
  let b8 : Fin 8 → L := ![1, l1, l2, l1 * l2, l1 * l1, l1 * l1 * l1, l1 * l1 * l2, l1 * l1 * l1 * l2]
  ∀ (W2 : Type) [DivisionRing W2] [Algebra L W2] (g2 : WeylAlgebra L 2 →ₐ[L] W2),
  IsFractionEmbedding g2.toRingHom →
  ∃ (hc : L →+* L) (W2F : Type) (_ : DivisionRing W2F) (_ : Algebra L W2F)
    (g2F : WeylAlgebra L 2 →ₐ[L] W2F) (ι : W2 →+* W2F) (Γ1 Γ2 Γ3 : W2F →+* W2F),
    let A := algebraMap L W2F
    IsFractionEmbedding g2F.toRingHom ∧
    hc l1 = cF ∧ hc l2 = zF ∧
    (∀ l : L, ι (algebraMap L W2 l) = A (hc l)) ∧
    (∀ v, ι (g2 (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))) =
      g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))) ∧
    Γ1 (A l1) = -(A l1) ∧ Γ1 (A l2) = A l2 ∧
    Γ2 (A l1) = A l1 ∧ Γ2 (A l2) = -(A l2) ∧
    Γ3 (A l1) = A l2 ∧ Γ3 (A l2) = A l1 ∧
    (∀ w : W2, Γ1 (ι w) = ι w ∧ Γ2 (ι w) = ι w ∧ Γ3 (ι w) = ι w) ∧
    (∀ y : W2F, Γ1 y = y → Γ2 y = y → Γ3 y = y → ∃ w : W2, ι w = y) ∧
    (∀ f : L, ∃ cs : Fin 8 → L, f = ∑ i : Fin 8, hc (cs i) * b8 i)

/-- Exact quantum splitting of the Schwinger involution tau over F = K(l1, l2). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  let F := FractionRing (MvPolynomial (Fin 2) K)
  let pF := algebraMap (MvPolynomial (Fin 2) K) F
  ∀ (W : Type) [DivisionRing W] [Algebra F W] (g2 : WeylAlgebra F 2 →ₐ[F] W),
  IsFractionEmbedding g2.toRingHom →
  let A := algebraMap F W
  let g := fun v => g2 (RingCon.mk' (ringConGen (WeylRel F 2)) (FreeAlgebra.ι F v))
  let X := g (.inl 0); let Y := g (.inl 1); let DX := g (.inr 0); let DY := g (.inr 1)
  let l1 := A (pF (MvPolynomial.X 0)); let l2 := A (pF (MvPolynomial.X 1))
  let s := l1 * l1 + l2 * l2
  let cW := 2⁻¹ * (s - 5 * 2⁻¹); let zW := l1 * l1 * l2 * l2 + 4⁻¹ * s - 19 * 16⁻¹
  let N := X * DX + Y * DY
  let a := 4⁻¹ * N * (N + 3) - 2⁻¹ * cW + 4⁻¹ * (zW - cW) * (N + 1)⁻¹ * (N + 2)⁻¹
  let b := 4⁻¹ * (N - 1) * (N + 2) - 2⁻¹ * cW + 4⁻¹ * (zW - cW) * N⁻¹ * (N + 1)⁻¹
  ∀ (Γ1 Γ2 Γ3 : W →+* W),
  Γ1 l1 = -l1 → Γ1 l2 = l2 → Γ2 l1 = l1 → Γ2 l2 = -l2 → Γ3 l1 = l2 → Γ3 l2 = l1 →
  (∀ v, Γ1 (g v) = g v ∧ Γ2 (g v) = g v ∧ Γ3 (g v) = g v) →
  ∃ (τ : W →+* W) (q1 p1 q2 p2 : W),
    (∀ f : F, τ (A f) = A f) ∧
    τ X = a * DY ∧ τ Y = -(a * DX) ∧ τ DX = -(b⁻¹ * Y) ∧ τ DY = b⁻¹ * X ∧ (∀ w, τ (τ w) = w) ∧
    q1 * q2 = q2 * q1 ∧ p1 * p2 = p2 * p1 ∧ p1 * q1 = q1 * p1 + 1 ∧
    p2 * q2 = q2 * p2 + 1 ∧ p1 * q2 = q2 * p1 ∧ p2 * q1 = q1 * p2 ∧
    τ q1 = q1 ∧ τ p1 = p1 ∧ τ q2 = -q2 ∧ τ p2 = -p2 ∧
    (let M := q1 * p2 + q2 * p1
     let X0 := 2⁻¹ * (q1 + q2); let DY0 := 2⁻¹ * (q2 - q1); let DX0 := p1 + p2; let Y0 := p1 - p2
     let fm := fun l => (M - 2⁻¹ - l) * (M - 2⁻¹ + l)⁻¹
     let fp := fun l => (M + 2⁻¹ + l) * (M + 2⁻¹ - l)⁻¹
     Γ1 X0 = fm l1 * X0 ∧ Γ1 Y0 = fm l1 * Y0 ∧ Γ1 DX0 = fp l1 * DX0 ∧ Γ1 DY0 = fp l1 * DY0 ∧
     Γ2 X0 = fm l2 * X0 ∧ Γ2 Y0 = fm l2 * Y0 ∧ Γ2 DX0 = fp l2 * DX0 ∧ Γ2 DY0 = fp l2 * DY0 ∧
     Γ3 q1 = q1 ∧ Γ3 p1 = p1 ∧ Γ3 q2 = q2 ∧ Γ3 p2 = p2) ∧
    (∀ S : Subring W, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ f : F, A f ∈ S) →
      q1 ∈ S → p1 ∈ S → q2 ∈ S → p2 ∈ S → ∀ w, w ∈ S)

/-- D_4-Galois descent on the split Weyl skew field W. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  let F := FractionRing (MvPolynomial (Fin 2) K)
  let pF := algebraMap (MvPolynomial (Fin 2) K) F
  ∀ (W : Type) [DivisionRing W] [Algebra F W] (g2 : WeylAlgebra F 2 →ₐ[F] W),
  IsFractionEmbedding g2.toRingHom →
  let A := algebraMap F W
  let l1 := A (pF (MvPolynomial.X 0)); let l2 := A (pF (MvPolynomial.X 1))
  ∀ (q1 p1 q2 p2 : W),
  q1 * q2 = q2 * q1 → p1 * p2 = p2 * p1 → p1 * q1 = q1 * p1 + 1 →
  p2 * q2 = q2 * p2 + 1 → p1 * q2 = q2 * p1 → p2 * q1 = q1 * p2 →
  (∀ S : Subring W, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ f : F, A f ∈ S) →
    q1 ∈ S → p1 ∈ S → q2 ∈ S → p2 ∈ S → ∀ w, w ∈ S) →
  ∀ (τ Γ1 Γ2 Γ3 : W →+* W),
  (∀ f : F, τ (A f) = A f) → τ q1 = q1 → τ p1 = p1 → τ q2 = -q2 → τ p2 = -p2 →
  (∀ w, τ (τ w) = w) →
  Γ1 l1 = -l1 → Γ1 l2 = l2 → Γ2 l1 = l1 → Γ2 l2 = -l2 → Γ3 l1 = l2 → Γ3 l2 = l1 →
  (let M := q1 * p2 + q2 * p1
   let X0 := 2⁻¹ * (q1 + q2); let DY0 := 2⁻¹ * (q2 - q1); let DX0 := p1 + p2; let Y0 := p1 - p2
   let fm := fun l => (M - 2⁻¹ - l) * (M - 2⁻¹ + l)⁻¹
   let fp := fun l => (M + 2⁻¹ + l) * (M + 2⁻¹ - l)⁻¹
   Γ1 X0 = fm l1 * X0 ∧ Γ1 Y0 = fm l1 * Y0 ∧ Γ1 DX0 = fp l1 * DX0 ∧ Γ1 DY0 = fp l1 * DY0 ∧
   Γ2 X0 = fm l2 * X0 ∧ Γ2 Y0 = fm l2 * Y0 ∧ Γ2 DX0 = fp l2 * DX0 ∧ Γ2 DY0 = fp l2 * DY0 ∧
   Γ3 q1 = q1 ∧ Γ3 p1 = p1 ∧ Γ3 q2 = q2 ∧ Γ3 p2 = p2) →
  let fix := fun x : W => τ x = x ∧ Γ1 x = x ∧ Γ2 x = x ∧ Γ3 x = x
  ∃ (X1 D1 X2 D2 : W),
    fix X1 ∧ fix D1 ∧ fix X2 ∧ fix D2 ∧
    X1 * X2 = X2 * X1 ∧ D1 * D2 = D2 * D1 ∧ D1 * X1 = X1 * D1 + 1 ∧
    D2 * X2 = X2 * D2 + 1 ∧ D1 * X2 = X2 * D1 ∧ D2 * X1 = X1 * D2 ∧
    ∀ S : Subring W, (∀ x ∈ S, x⁻¹ ∈ S) → (∀ f : F, A f ∈ S) →
      X1 ∈ S → D1 ∈ S → X2 ∈ S → D2 ∈ S → ∀ w, τ w = w → w ∈ S

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 K _ _ _ L pL W2 _ _ g2 hg2 g X Y DX DY c z N a b hN ha hb τ hτL hτX hτY hτDX hτDY hτ2
  let l1 : L := pL (MvPolynomial.X 0)
  let l2 : L := pL (MvPolynomial.X 1)
  let cF : L := 2⁻¹ * (l1 * l1 + l2 * l2 - 5 * 2⁻¹)
  let zF : L := l1 * l1 * l2 * l2 + 4⁻¹ * (l1 * l1 + l2 * l2) - 19 * 16⁻¹
  let b8 : Fin 8 → L := ![1, l1, l2, l1 * l2, l1 * l1, l1 * l1 * l1, l1 * l1 * l2, l1 * l1 * l1 * l2]
  rcases h1 K W2 g2 hg2 with
    ⟨hc, W2F, instDivF, instAlgF, g2F, ι, Γ1, Γ2, Γ3,
     hg2F, hhcX0, hhcX1, hιL, hιg,
     hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1, hΓ3l2, hΓι, hΓdesc, hspanF⟩
  let _ : DivisionRing W2F := instDivF
  let _ : Algebra L W2F := instAlgF
  have hΓg : ∀ v : Fin 2 ⊕ Fin 2,
      Γ1 (g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))) =
        g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v)) ∧
      Γ2 (g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))) =
        g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v)) ∧
      Γ3 (g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v))) =
        g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L v)) := by
    intro v
    rw [← hιg v]
    exact hΓι _
  rcases h2 K W2F g2F hg2F Γ1 Γ2 Γ3 hΓ1l1 hΓ1l2 hΓ2l1 hΓ2l2 hΓ3l1 hΓ3l2 hΓg with
    ⟨τF, q1, p1, q2, p2,
     hτFL, hτFX, hτFY, hτFDX, hτFDY, hτF2,
     hq12, hp12, hp1q1, hp2q2, hp1q2, hp2q1,
     hτFq1, hτFp1, hτFq2, hτFp2, hcoc, hgen_qp⟩
  -- Prove τF (ι w) = ι (τ w) for all w : W2
  have hι_c : ι c = algebraMap L W2F cF := by
    change ι (algebraMap L W2 (pL (MvPolynomial.X 0))) = _
    rw [hιL, hhcX0]
  have hι_z : ι z = algebraMap L W2F zF := by
    change ι (algebraMap L W2 (pL (MvPolynomial.X 1))) = _
    rw [hιL, hhcX1]
  have hι_cW : ι c = 2⁻¹ * (algebraMap L W2F l1 * algebraMap L W2F l1 +
      algebraMap L W2F l2 * algebraMap L W2F l2 - 5 * 2⁻¹) := by
    rw [hι_c]
    simp only [cF, map_mul, map_sub, map_add, map_inv₀, map_ofNat]
  have hι_zW : ι z = algebraMap L W2F l1 * algebraMap L W2F l1 *
      algebraMap L W2F l2 * algebraMap L W2F l2 +
      4⁻¹ * (algebraMap L W2F l1 * algebraMap L W2F l1 +
        algebraMap L W2F l2 * algebraMap L W2F l2) - 19 * 16⁻¹ := by
    rw [hι_z]
    simp only [zF, map_mul, map_sub, map_add, map_inv₀, map_ofNat]
  have hιX : ι X = g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 0))) := hιg (.inl 0)
  have hιY : ι Y = g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 1))) := hιg (.inl 1)
  have hιDX : ι DX = g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 0))) := hιg (.inr 0)
  have hιDY : ι DY = g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 1))) := hιg (.inr 1)
  have hιN : ι N =
      g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 0))) *
      g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 0))) +
      g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inl 1))) *
      g2F (RingCon.mk' (ringConGen (WeylRel L 2)) (FreeAlgebra.ι L (.inr 1))) := by
    rw [hN, map_add, map_mul, map_mul, hιX, hιDX, hιY, hιDY]
  have hιa : ι a =
      4⁻¹ * (ι N) * (ι N + 3) - 2⁻¹ * (2⁻¹ * (algebraMap L W2F l1 * algebraMap L W2F l1 +
        algebraMap L W2F l2 * algebraMap L W2F l2 - 5 * 2⁻¹)) +
      4⁻¹ * ((algebraMap L W2F l1 * algebraMap L W2F l1 *
        algebraMap L W2F l2 * algebraMap L W2F l2 +
        4⁻¹ * (algebraMap L W2F l1 * algebraMap L W2F l1 +
          algebraMap L W2F l2 * algebraMap L W2F l2) - 19 * 16⁻¹) -
        (2⁻¹ * (algebraMap L W2F l1 * algebraMap L W2F l1 +
          algebraMap L W2F l2 * algebraMap L W2F l2 - 5 * 2⁻¹))) *
        (ι N + 1)⁻¹ * (ι N + 2)⁻¹ := by
    rw [ha]
    simp only [map_add, map_sub, map_mul, map_inv₀, map_one, map_ofNat, hι_cW, hι_zW]
  have hιb : ι b =
      4⁻¹ * (ι N - 1) * (ι N + 2) - 2⁻¹ * (2⁻¹ * (algebraMap L W2F l1 * algebraMap L W2F l1 +
        algebraMap L W2F l2 * algebraMap L W2F l2 - 5 * 2⁻¹)) +
      4⁻¹ * ((algebraMap L W2F l1 * algebraMap L W2F l1 *
        algebraMap L W2F l2 * algebraMap L W2F l2 +
        4⁻¹ * (algebraMap L W2F l1 * algebraMap L W2F l1 +
          algebraMap L W2F l2 * algebraMap L W2F l2) - 19 * 16⁻¹) -
        (2⁻¹ * (algebraMap L W2F l1 * algebraMap L W2F l1 +
          algebraMap L W2F l2 * algebraMap L W2F l2 - 5 * 2⁻¹))) *
        (ι N)⁻¹ * (ι N + 1)⁻¹ := by
    rw [hb]
    simp only [map_add, map_sub, map_mul, map_inv₀, map_one, map_ofNat, hι_cW, hι_zW]
  have hτF_ι : ∀ w : W2, τF (ι w) = ι (τ w) := by
    apply weyl_frac_eq_on_gens g2 hg2 (τF.comp ι) (ι.comp τ)
    · intro l
      change τF (ι (algebraMap L W2 l)) = ι (τ (algebraMap L W2 l))
      rw [hιL, hτFL, hτL, hιL]
    · intro i
      fin_cases i
      · change τF (ι X) = ι (τ X)
        rw [hτX, map_mul, hιX, hτFX, hιa, hιN, hιDY]
      · change τF (ι Y) = ι (τ Y)
        rw [hτY, map_neg, map_mul, hιY, hτFY, hιa, hιN, hιDX]
    · intro i
      fin_cases i
      · change τF (ι DX) = ι (τ DX)
        rw [hτDX, map_neg, map_mul, map_inv₀, hιDX, hτFDX, hιb, hιN, hιY]
      · change τF (ι DY) = ι (τ DY)
        rw [hτDY, map_mul, map_inv₀, hιDY, hτFDY, hιb, hιN, hιX]
  -- Apply H3 to get D_4-invariant, tauF-invariant Weyl pairs in W2F
  rcases h3 K W2F g2F hg2F q1 p1 q2 p2 hq12 hp12 hp1q1 hp2q2 hp1q2 hp2q1 hgen_qp
      τF Γ1 Γ2 Γ3 hτFL hτFq1 hτFp1 hτFq2 hτFp2 hτF2
      hΓ1l1 hΓ1l2 hΓ2l1 hΓ2l2 hΓ3l1 hΓ3l2 hcoc with
    ⟨X1F, D1F, X2F, D2F,
     ⟨hτX1F, hΓ1X1, hΓ2X1, hΓ3X1⟩, ⟨hτD1F, hΓ1D1, hΓ2D1, hΓ3D1⟩,
     ⟨hτX2F, hΓ1X2, hΓ2X2, hΓ3X2⟩, ⟨hτD2F, hΓ1D2, hΓ2D2, hΓ3D2⟩,
     hX12F, hD12F, hDX1F, hDX2F, hD1X2F, hD2X1F, hgenF⟩
  -- Pull back X1F, D1F, X2F, D2F to W2 via Galois descent
  rcases hΓdesc X1F hΓ1X1 hΓ2X1 hΓ3X1 with ⟨X1, hX1⟩
  rcases hΓdesc D1F hΓ1D1 hΓ2D1 hΓ3D1 with ⟨D1, hD1⟩
  rcases hΓdesc X2F hΓ1X2 hΓ2X2 hΓ3X2 with ⟨X2, hX2⟩
  rcases hΓdesc D2F hΓ1D2 hΓ2D2 hΓ3D2 with ⟨D2, hD2⟩
  have hι_inj : Function.Injective ι := ι.injective
  refine ⟨X1, D1, X2, D2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hι_inj; rw [← hτF_ι, hX1, hτX1F]
  · apply hι_inj; rw [← hτF_ι, hD1, hτD1F]
  · apply hι_inj; rw [← hτF_ι, hX2, hτX2F]
  · apply hι_inj; rw [← hτF_ι, hD2, hτD2F]
  · apply hι_inj; rw [map_mul, map_mul, hX1, hX2, hX12F]
  · apply hι_inj; rw [map_mul, map_mul, hD1, hD2, hD12F]
  · apply hι_inj; rw [map_mul, map_add, map_mul, map_one, hD1, hX1, hDX1F]
  · apply hι_inj; rw [map_mul, map_add, map_mul, map_one, hD2, hX2, hDX2F]
  · apply hι_inj; rw [map_mul, map_mul, hD1, hX2, hD1X2F]
  · apply hι_inj; rw [map_mul, map_mul, hD2, hX1, hD2X1F]
  · -- Prove generation of W2^tau via base-change span + D_4 Reynolds averaging
    intro S hSinv hSL hSX1 hSD1 hSX2 hSD2 w hτw
    rcases subring_span8_inv_closed hc ι hιL b8 rfl hspanF S hSinv hSL with
      ⟨SF, hSF_inv, hSF_iff⟩
    have hS_in_SF : ∀ s ∈ S, ι s ∈ SF := by
      intro s hs
      rw [hSF_iff]
      refine ⟨fun i => if i = 0 then s else 0,
        fun i => by dsimp only; split_ifs; exact hs; exact S.zero_mem, ?_⟩
      rw [Finset.sum_eq_single (0 : Fin 8)]
      · simp [b8]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hF_in_SF : ∀ f : L, algebraMap L W2F f ∈ SF := by
      intro f
      rcases hspanF f with ⟨cs, hcs⟩
      rw [hSF_iff]
      refine ⟨fun i => algebraMap L W2 (cs i), fun i => hSL (cs i), ?_⟩
      rw [hcs, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, ← hιL]
    have hX1F_SF : X1F ∈ SF := hX1 ▸ hS_in_SF X1 hSX1
    have hD1F_SF : D1F ∈ SF := hD1 ▸ hS_in_SF D1 hSD1
    have hX2F_SF : X2F ∈ SF := hX2 ▸ hS_in_SF X2 hSX2
    have hD2F_SF : D2F ∈ SF := hD2 ▸ hS_in_SF D2 hSD2
    have hτF_ιw : τF (ι w) = ι w := by rw [hτF_ι, hτw]
    have hιw_SF : ι w ∈ SF := hgenF SF hSF_inv hF_in_SF hX1F_SF hD1F_SF hX2F_SF hD2F_SF (ι w) hτF_ιw
    rw [hSF_iff] at hιw_SF
    rcases hιw_SF with ⟨cs, hcs, hEq⟩
    let G : Fin 8 → (W2F →+* W2F) := fun k =>
      match k with
      | 0 => RingHom.id W2F
      | 1 => Γ1
      | 2 => Γ2
      | 3 => Γ1.comp Γ2
      | 4 => Γ3
      | 5 => Γ1.comp Γ3
      | 6 => Γ2.comp Γ3
      | 7 => Γ1.comp (Γ2.comp Γ3)
    have hG_ι : ∀ (k : Fin 8) (u : W2), G k (ι u) = ι u := by
      intro k u
      rcases hΓι u with ⟨h1u, h2u, h3u⟩
      fin_cases k
      · rfl
      · exact h1u
      · exact h2u
      · change Γ1 (Γ2 (ι u)) = ι u; rw [h2u, h1u]
      · exact h3u
      · change Γ1 (Γ3 (ι u)) = ι u; rw [h3u, h1u]
      · change Γ2 (Γ3 (ι u)) = ι u; rw [h3u, h2u]
      · change Γ1 (Γ2 (Γ3 (ι u))) = ι u; rw [h3u, h2u, h1u]
    set l1W := algebraMap L W2F l1
    set l2W := algebraMap L W2F l2
    have hl12_comm : l2W * l1W = l1W * l2W := by
      simp only [l1W, l2W, ← map_mul, mul_comm]
    have hsum_b : ∀ i : Fin 8,
        (∑ k : Fin 8, G k (algebraMap L W2F (b8 i))) =
        if i = 0 then (8 : W2F)
        else if i = 4 then 4 * (l1W * l1W + l2W * l2W)
        else 0 := by
      intro i
      fin_cases i
      · simp [G, b8]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l2]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1, hΓ3l2, hl12_comm]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1]; noncomm_ring
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1, hΓ3l2]
      · simp [Fin.sum_univ_eight, G, b8, l1W, l2W, hΓ1l1, hΓ1l2, hΓ2l1, hΓ2l2, hΓ3l1, hΓ3l2]
    have h8sum : (8 : W2F) * ι w =
        ι (cs 0) * 8 + ι (cs 4) * (4 * (l1W * l1W + l2W * l2W)) := by
      have hL8 : (8 : W2F) * ι w = ∑ k : Fin 8, G k (ι w) := by
        simp [hG_ι]
      rw [hL8, hEq]
      calc
        ∑ k : Fin 8, G k (∑ i : Fin 8, ι (cs i) * algebraMap L W2F (b8 i))
            = ∑ k : Fin 8, ∑ i : Fin 8, ι (cs i) * G k (algebraMap L W2F (b8 i)) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [map_mul, hG_ι]
        _ = ∑ i : Fin 8, ∑ k : Fin 8, ι (cs i) * G k (algebraMap L W2F (b8 i)) :=
              Finset.sum_comm
        _ = ∑ i : Fin 8, ι (cs i) * ∑ k : Fin 8, G k (algebraMap L W2F (b8 i)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [← Finset.mul_sum]
        _ = ι (cs 0) * 8 + ι (cs 4) * (4 * (l1W * l1W + l2W * l2W)) := by
              simp [Fin.sum_univ_eight, hsum_b]
    have hCharZeroL : CharZero L := by
      have hinj1 : Function.Injective (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) :=
        MvPolynomial.C_injective (Fin 2) K
      have hinj2 : Function.Injective pL := IsFractionRing.injective _ _
      exact ⟨fun m n h => by
        apply Nat.cast_injective (R := K)
        apply hinj2.comp hinj1
        change pL (MvPolynomial.C (m : K)) = pL (MvPolynomial.C (n : K))
        simpa only [map_natCast] using h⟩
    have _ : CharZero W2 := charZero_of_injective_algebraMap (algebraMap L W2).injective
    have _ : CharZero W2F := charZero_of_injective_algebraMap (algebraMap L W2F).injective
    have h4l : (4 : W2F) * (l1W * l1W + l2W * l2W) = 8 * (ι c + 5 * (4 : W2F)⁻¹) := by
      have h4l_L : (4 : L) * (l1 * l1 + l2 * l2) = 8 * (cF + 5 * (4 : L)⁻¹) :=
        field_4l_id l1 l2
      have hmap := congrArg (algebraMap L W2F) h4l_L
      rw [hι_c]
      simpa only [l1W, l2W, map_add, map_mul, map_inv₀, map_ofNat] using hmap
    have h8comm : ∀ u : W2, ι u * (8 : W2F) = 8 * ι u := fun u => by
      simpa only [map_ofNat] using (Algebra.commutes (8 : L) (ι u)).symm
    have h8w : (8 : W2) * w = 8 * (cs 0 + cs 4 * (c + 5 * (4 : W2)⁻¹)) := by
      apply hι_inj
      rw [map_mul, map_ofNat, h8sum, h4l, h8comm (cs 0)]
      have h8c4 : ι (cs 4) * (8 * (ι c + 5 * (4 : W2F)⁻¹)) =
          8 * (ι (cs 4) * (ι c + 5 * (4 : W2F)⁻¹)) := by
        calc
          ι (cs 4) * (8 * (ι c + 5 * (4 : W2F)⁻¹))
              = (ι (cs 4) * 8) * (ι c + 5 * (4 : W2F)⁻¹) := by rw [← mul_assoc]
          _ = (8 * ι (cs 4)) * (ι c + 5 * (4 : W2F)⁻¹) := by rw [h8comm (cs 4)]
          _ = 8 * (ι (cs 4) * (ι c + 5 * (4 : W2F)⁻¹)) := by rw [mul_assoc]
      rw [h8c4, ← mul_add]
      simp only [map_add, map_mul, map_inv₀, map_ofNat]
    have h8ne : (8 : W2) ≠ 0 := by norm_num
    have hw_eq : w = cs 0 + cs 4 * (c + 5 * (4 : W2)⁻¹) := mul_left_cancel₀ h8ne h8w
    rw [hw_eq]
    have hc_S : c ∈ S := hSL (pL (MvPolynomial.X 0))
    have h5_S : (5 : W2) ∈ S := (map_ofNat (algebraMap L W2) 5) ▸ hSL 5
    have h4_S : (4 : W2) ∈ S := (map_ofNat (algebraMap L W2) 4) ▸ hSL 4
    exact S.add_mem (hcs 0) (S.mul_mem (hcs 4) (S.add_mem hc_S (S.mul_mem h5_S (hSinv 4 h4_S))))

end OMA.R_mo_365710_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
