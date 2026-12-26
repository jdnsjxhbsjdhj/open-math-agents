import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1`
(McConnell-Robson Theorem 7.6.18 / Roy 1965):
If a ring `T` admits an exhaustive ascending `ℕ`-filtration `F` whose associated graded ring `G`
has finite left global dimension `≤ d`, then `leftGlobalDim T ≤ d`, and in particular every cyclic
left `T`-module has finite projective dimension.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

/-! ### Part 1: Bridge between `projDim` and `HasProjectiveDimensionLE` -/

lemma hasProjectiveDimensionLE_iff_projDim_le (R : Type) [Ring R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔ projDim R M ≤ (n : ℕ∞) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  constructor
  · intro hM
    unfold projDim
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hlt
    have hk : n + 1 ≤ k := by
      have : ¬ (k ≤ n) := fun h => hlt (Nat.cast_le.mpr h)
      omega
    have hsub : Subsingleton (Ext.{0} M N k) :=
      HasProjectiveDimensionLT.subsingleton M (n + 1) k hk N
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub
  · intro hle
    refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
    by_contra he
    have hnt : Nontrivial (Ext.{0} M Y i) := ⟨⟨e, 0, he⟩⟩
    have hi_le : (i : ℕ∞) ≤ projDim R M :=
      le_iSup_of_le Y (le_iSup_of_le i (le_iSup_of_le hnt le_rfl))
    have : (i : ℕ∞) ≤ (n : ℕ∞) := hi_le.trans hle
    have : i ≤ n := Nat.cast_le.mp this
    omega

lemma hasProjectiveDimensionLE_of_leftGlobalDim_le (R : Type) [Ring R] (d : ℕ)
    (hgd : leftGlobalDim R ≤ (d : ℕ∞)) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d := by
  rw [hasProjectiveDimensionLE_iff_projDim_le]
  exact (le_iSup (projDim R) M).trans hgd

/-! ### Part 2: Filtered ring data and filtered modules -/

structure FiltRingData (T : Type) [Ring T] where
  F : ℕ → AddSubgroup T
  G : Type
  ringG : Ring G
  A : ℕ → AddSubgroup G
  gradedA : GradedRing A
  q : ∀ n, F n →+ A n
  mono : ∀ n, F n ≤ F (n + 1)
  exh : ∀ x : T, ∃ n, x ∈ F n
  surj : ∀ n, Function.Surjective (q n)
  ker0 : ∀ x : F 0, q 0 x = 0 ↔ x.1 = 0
  kerS : ∀ n (x : F (n + 1)), q (n + 1) x = 0 ↔ x.1 ∈ F n
  one_mem : (1 : T) ∈ F 0
  q_one : ((q 0 ⟨1, one_mem⟩ : A 0) : G) = 1
  mul_mem : ∀ {i j : ℕ} {x y : T}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  q_mul : ∀ {i j : ℕ} (x : F i) (y : F j),
    ((q (i + j) ⟨x.1 * y.1, mul_mem x.2 y.2⟩ : A (i + j)) : G) =
      ((q i x : A i) : G) * ((q j y : A j) : G)

namespace FiltRingData

variable {T : Type} [Ring T] (D : FiltRingData T)

instance instRingG : Ring D.G := D.ringG

instance instGradedA : GradedRing D.A := D.gradedA

lemma F_mono : Monotone D.F :=
  monotone_nat_of_le_succ D.mono

def prevF : ℕ → AddSubgroup T
  | 0 => ⊥
  | n + 1 => D.F n

lemma q_eq_zero_iff (n : ℕ) (x : D.F n) : D.q n x = 0 ↔ x.1 ∈ D.prevF n := by
  cases n with
  | zero => exact D.ker0 x
  | succ k => exact D.kerS k x

end FiltRingData

/-- An exhaustive ascending `ℕ`-filtered left `T`-module. -/
structure FiltMod {T : Type} [Ring T] (D : FiltRingData T) where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module T carrier
  layer : ℕ → AddSubgroup carrier
  mono : ∀ n, layer n ≤ layer (n + 1)
  smul_mem : ∀ {i j : ℕ} {r : T} {m : carrier}, r ∈ D.F i → m ∈ layer j → r • m ∈ layer (i + j)
  exh : ∀ m : carrier, ∃ n, m ∈ layer n

namespace FiltMod

variable {T : Type} [Ring T] {D : FiltRingData T} (M : FiltMod D)

instance instAddCommGroup : AddCommGroup M.carrier := M.addCommGroup

instance instModule : Module T M.carrier := M.module

lemma layer_mono : Monotone M.layer :=
  monotone_nat_of_le_succ M.mono

def prevLayer : ℕ → AddSubgroup M.carrier
  | 0 => ⊥
  | n + 1 => M.layer n

lemma prevLayer_le : ∀ n, M.prevLayer n ≤ M.layer n
  | 0 => bot_le
  | n + 1 => M.mono n

lemma smul_prev_left {i j : ℕ} {r : T} {m : M.carrier}
    (hr : r ∈ D.prevF i) (hm : m ∈ M.layer j) :
    r • m ∈ M.prevLayer (i + j) := by
  cases i with
  | zero =>
    have hr0 : r = 0 := hr
    rw [hr0, zero_smul]
    exact zero_mem _
  | succ k =>
    have hsm : r • m ∈ M.layer (k + j) := M.smul_mem hr hm
    have heq : k + 1 + j = (k + j) + 1 := by omega
    rw [heq]
    exact hsm

lemma smul_prev_right {i j : ℕ} {r : T} {m : M.carrier}
    (hr : r ∈ D.F i) (hm : m ∈ M.prevLayer j) :
    r • m ∈ M.prevLayer (i + j) := by
  cases j with
  | zero =>
    have hm0 : m = 0 := hm
    rw [hm0, smul_zero]
    exact zero_mem _
  | succ k =>
    exact M.smul_mem hr hm

def subPrev (n : ℕ) : AddSubgroup (M.layer n) :=
  (M.prevLayer n).comap (M.layer n).subtype

abbrev GrPiece (n : ℕ) : Type :=
  (M.layer n) ⧸ M.subPrev n

def mkGr (n : ℕ) (x : M.layer n) : M.GrPiece n :=
  QuotientAddGroup.mk x

lemma mkGr_eq_mkGr_iff {n : ℕ} {x y : M.layer n} :
    M.mkGr n x = M.mkGr n y ↔ -x.1 + y.1 ∈ M.prevLayer n := by
  change QuotientAddGroup.mk x = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq]
  rfl

lemma mkGr_eq_zero_iff {n : ℕ} {x : M.layer n} :
    M.mkGr n x = 0 ↔ x.1 ∈ M.prevLayer n := by
  change QuotientAddGroup.mk x = (0 : M.GrPiece n) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

lemma mkGr_zero (n : ℕ) : M.mkGr n 0 = 0 := rfl

lemma mkGr_add {n : ℕ} (x y : M.layer n) :
    M.mkGr n (x + y) = M.mkGr n x + M.mkGr n y := rfl

/-- Homogeneous action of `D.A i` on `M.GrPiece j`. -/
noncomputable def gsmul {i j : ℕ} (a : D.A i) (u : M.GrPiece j) : M.GrPiece (i + j) :=
  let r : D.F i := (D.surj i a).choose
  Quotient.liftOn u
    (fun x => M.mkGr (i + j) ⟨r.1 • x.1, M.smul_mem r.2 x.2⟩)
    (fun x₁ x₂ hx => by
      have hx' : -x₁ + x₂ ∈ M.subPrev j := QuotientAddGroup.leftRel_apply.mp hx
      have hx'' : -x₁.1 + x₂.1 ∈ M.prevLayer j := hx'
      rw [mkGr_eq_mkGr_iff]
      have h1 : r.1 • (-x₁.1 + x₂.1) ∈ M.prevLayer (i + j) := M.smul_prev_right r.2 hx''
      have halg : -(r.1 • x₁.1) + r.1 • x₂.1 = r.1 • (-x₁.1 + x₂.1) := by
        rw [smul_add, smul_neg]
      rw [halg]
      exact h1)

lemma gsmul_q {i j : ℕ} (r : D.F i) (x : M.layer j) :
    M.gsmul (D.q i r) (M.mkGr j x) = M.mkGr (i + j) ⟨r.1 • x.1, M.smul_mem r.2 x.2⟩ := by
  unfold gsmul
  set r' : D.F i := (D.surj i (D.q i r)).choose
  have hr' : D.q i r' = D.q i r := (D.surj i (D.q i r)).choose_spec
  change M.mkGr (i + j) ⟨r'.1 • x.1, M.smul_mem r'.2 x.2⟩ =
    M.mkGr (i + j) ⟨r.1 • x.1, M.smul_mem r.2 x.2⟩
  rw [mkGr_eq_mkGr_iff]
  have hq0 : D.q i (-r' + r) = 0 := by
    rw [map_add, map_neg, hr', neg_add_cancel]
  have hprev : -r'.1 + r.1 ∈ D.prevF i := (D.q_eq_zero_iff i (-r' + r)).mp hq0
  have h1 : (-r'.1 + r.1) • x.1 ∈ M.prevLayer (i + j) := M.smul_prev_left hprev x.2
  have halg : -(r'.1 • x.1) + r.1 • x.1 = (-r'.1 + r.1) • x.1 := by
    rw [add_smul, neg_smul]
  rw [halg]
  exact h1

lemma gsmul_zero_right {i j : ℕ} (a : D.A i) : M.gsmul a (0 : M.GrPiece j) = 0 := by
  rcases D.surj i a with ⟨r, rfl⟩
  change M.gsmul (D.q i r) (M.mkGr j 0) = M.mkGr (i + j) 0
  rw [gsmul_q, mkGr_eq_mkGr_iff]
  simp

lemma gsmul_zero_left {i j : ℕ} (u : M.GrPiece j) : M.gsmul (0 : D.A i) u = 0 := by
  refine Quotient.inductionOn u fun x => ?_
  have h0 : (0 : D.A i) = D.q i 0 := (map_zero (D.q i)).symm
  rw [h0]
  change M.gsmul (D.q i 0) (M.mkGr j x) = M.mkGr (i + j) 0
  rw [gsmul_q, mkGr_eq_mkGr_iff]
  simp

lemma gsmul_add_right {i j : ℕ} (a : D.A i) (u v : M.GrPiece j) :
    M.gsmul a (u + v) = M.gsmul a u + M.gsmul a v := by
  rcases D.surj i a with ⟨r, rfl⟩
  refine Quotient.inductionOn₂ u v fun x y => ?_
  change M.gsmul (D.q i r) (M.mkGr j (x + y)) =
    M.gsmul (D.q i r) (M.mkGr j x) + M.gsmul (D.q i r) (M.mkGr j y)
  rw [gsmul_q, gsmul_q, gsmul_q]
  change M.mkGr (i + j) ⟨r.1 • (x.1 + y.1), _⟩ = M.mkGr (i + j) ⟨r.1 • x.1 + r.1 • y.1, _⟩
  rw [mkGr_eq_mkGr_iff]
  simp [smul_add]

lemma gsmul_add_left {i j : ℕ} (a b : D.A i) (u : M.GrPiece j) :
    M.gsmul (a + b) u = M.gsmul a u + M.gsmul b u := by
  rcases D.surj i a with ⟨r, rfl⟩
  rcases D.surj i b with ⟨s, rfl⟩
  refine Quotient.inductionOn u fun x => ?_
  rw [← map_add (D.q i)]
  change M.gsmul (D.q i (r + s)) (M.mkGr j x) =
    M.gsmul (D.q i r) (M.mkGr j x) + M.gsmul (D.q i s) (M.mkGr j x)
  rw [gsmul_q, gsmul_q, gsmul_q]
  change M.mkGr (i + j) ⟨(r.1 + s.1) • x.1, _⟩ = M.mkGr (i + j) ⟨r.1 • x.1 + s.1 • x.1, _⟩
  rw [mkGr_eq_mkGr_iff]
  simp [add_smul]

/-- Associated graded module `gr(M) = ⨁_n M_n / M_{n-1}`. -/
abbrev GrMod : Type :=
  DirectSum ℕ M.GrPiece

noncomputable def gsmulAddHom {i j : ℕ} (a : D.A i) : M.GrPiece j →+ M.GrPiece (i + j) where
  toFun := M.gsmul a
  map_zero' := M.gsmul_zero_right a
  map_add' := M.gsmul_add_right a

noncomputable def smulGrPiece {i : ℕ} (a : D.A i) : M.GrMod →+ M.GrMod :=
  DirectSum.toAddMonoid fun j => (DirectSum.of M.GrPiece (i + j)).comp (M.gsmulAddHom a)

noncomputable def smulGrPieceHom (i : ℕ) : D.A i →+ (M.GrMod →+ M.GrMod) where
  toFun := M.smulGrPiece
  map_zero' := AddMonoidHom.ext fun v => by
    refine DirectSum.induction_on v (by simp) (fun j u => ?_) (fun v₁ v₂ h₁ h₂ => by
      simp only [map_add, AddMonoidHom.zero_apply] at h₁ h₂ ⊢
      rw [h₁, h₂, add_zero])
    rw [AddMonoidHom.zero_apply]
    unfold smulGrPiece
    rw [DirectSum.toAddMonoid_of]
    change DirectSum.of M.GrPiece (i + j) (M.gsmul 0 u) = 0
    rw [M.gsmul_zero_left, map_zero]
  map_add' a b := AddMonoidHom.ext fun v => by
    refine DirectSum.induction_on v (by simp) (fun j u => ?_) (fun v₁ v₂ h₁ h₂ => by
      simp only [map_add, AddMonoidHom.add_apply] at h₁ h₂ ⊢
      rw [h₁, h₂])
    rw [AddMonoidHom.add_apply]
    unfold smulGrPiece
    rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
    change DirectSum.of M.GrPiece (i + j) (M.gsmul (a + b) u) =
      DirectSum.of M.GrPiece (i + j) (M.gsmul a u) + DirectSum.of M.GrPiece (i + j) (M.gsmul b u)
    rw [M.gsmul_add_left, map_add]

noncomputable def smulGrHom : (DirectSum ℕ fun i => D.A i) →+ (M.GrMod →+ M.GrMod) :=
  DirectSum.toAddMonoid fun i => M.smulGrPieceHom i

noncomputable def smulGr (g : D.G) (v : M.GrMod) : M.GrMod :=
  M.smulGrHom (DirectSum.decomposeAddEquiv D.A g) v

lemma smulGr_of_coe {i j : ℕ} (a : D.A i) (u : M.GrPiece j) :
    M.smulGr (a : D.G) (DirectSum.of M.GrPiece j u) =
      DirectSum.of M.GrPiece (i + j) (M.gsmul a u) := by
  unfold smulGr
  change M.smulGrHom (DirectSum.decompose D.A (a : D.G)) (DirectSum.of M.GrPiece j u) = _
  rw [DirectSum.decompose_coe]
  unfold smulGrHom
  rw [DirectSum.toAddMonoid_of]
  change M.smulGrPiece a (DirectSum.of M.GrPiece j u) = _
  unfold smulGrPiece
  rw [DirectSum.toAddMonoid_of]
  rfl

lemma smulGr_zero_left (v : M.GrMod) : M.smulGr 0 v = 0 := by
  unfold smulGr
  rw [map_zero, map_zero, AddMonoidHom.zero_apply]

lemma smulGr_zero_right (g : D.G) : M.smulGr g 0 = 0 := by
  unfold smulGr
  exact map_zero _

lemma smulGr_add_left (g₁ g₂ : D.G) (v : M.GrMod) :
    M.smulGr (g₁ + g₂) v = M.smulGr g₁ v + M.smulGr g₂ v := by
  unfold smulGr
  rw [map_add, map_add, AddMonoidHom.add_apply]

lemma smulGr_add_right (g : D.G) (v₁ v₂ : M.GrMod) :
    M.smulGr g (v₁ + v₂) = M.smulGr g v₁ + M.smulGr g v₂ := by
  unfold smulGr
  exact map_add _ v₁ v₂

lemma smulGr_one (v : M.GrMod) : M.smulGr 1 v = v := by
  induction v using DirectSum.induction_on with
  | zero => exact M.smulGr_zero_right 1
  | of j u =>
    refine Quotient.inductionOn u fun x => ?_
    have h1 : (1 : D.G) = ((D.q 0 ⟨1, D.one_mem⟩ : D.A 0) : D.G) := D.q_one.symm
    rw [h1]
    change M.smulGr ((D.q 0 ⟨1, D.one_mem⟩ : D.A 0) : D.G) (DirectSum.of M.GrPiece j (M.mkGr j x)) =
      DirectSum.of M.GrPiece j (M.mkGr j x)
    rw [M.smulGr_of_coe, M.gsmul_q]
    have hσ : (⟨0 + j, M.mkGr (0 + j) ⟨(1 : T) • x.1, M.smul_mem D.one_mem x.2⟩⟩ :
        Σ n, M.GrPiece n) = ⟨j, M.mkGr j x⟩ := by
      refine Sigma.ext (zero_add j) ?_
      have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (y₁ : M.layer n₁) (y₂ : M.layer n₂),
          y₁.1 = y₂.1 → HEq (M.mkGr n₁ y₁) (M.mkGr n₂ y₂) := by
        intro n₁ n₂ h y₁ y₂ hy
        subst h
        exact heq_of_eq (congrArg (M.mkGr n₁) (Subtype.ext hy))
      exact hcast (0 + j) j (zero_add j) _ x (one_smul T x.1)
    exact DFinsupp.single_eq_of_sigma_eq hσ
  | add v₁ v₂ h₁ h₂ => rw [M.smulGr_add_right, h₁, h₂]

lemma smulGr_mul (g₁ g₂ : D.G) (v : M.GrMod) :
    M.smulGr (g₁ * g₂) v = M.smulGr g₁ (M.smulGr g₂ v) := by
  have hg1 : g₁ = (DirectSum.decomposeAddEquiv D.A).symm (DirectSum.decomposeAddEquiv D.A g₁) := by simp
  have hg2 : g₂ = (DirectSum.decomposeAddEquiv D.A).symm (DirectSum.decomposeAddEquiv D.A g₂) := by simp
  rw [hg1, hg2]
  generalize DirectSum.decomposeAddEquiv D.A g₁ = d₁
  generalize DirectSum.decomposeAddEquiv D.A g₂ = d₂
  induction d₁ using DirectSum.induction_on with
  | zero => simp [M.smulGr_zero_left]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, add_mul, M.smulGr_add_left, M.smulGr_add_left, hx₁, hx₂]
  | of i a =>
    change M.smulGr ((DirectSum.decompose D.A).symm (DirectSum.of _ i a) * _) v =
      M.smulGr ((DirectSum.decompose D.A).symm (DirectSum.of _ i a)) _
    rw [DirectSum.decompose_symm_of]
    induction d₂ using DirectSum.induction_on with
    | zero => simp [M.smulGr_zero_left, M.smulGr_zero_right]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, mul_add, M.smulGr_add_left, M.smulGr_add_left, M.smulGr_add_right, hy₁, hy₂]
    | of j b =>
      change M.smulGr (_ * (DirectSum.decompose D.A).symm (DirectSum.of _ j b)) v =
        M.smulGr _ (M.smulGr ((DirectSum.decompose D.A).symm (DirectSum.of _ j b)) v)
      rw [DirectSum.decompose_symm_of]
      induction v using DirectSum.induction_on with
      | zero => simp [M.smulGr_zero_right]
      | add v₁ v₂ hv₁ hv₂ =>
        rw [M.smulGr_add_right, M.smulGr_add_right, M.smulGr_add_right, hv₁, hv₂]
      | of k u =>
        rcases D.surj i a with ⟨r, rfl⟩
        rcases D.surj j b with ⟨s, rfl⟩
        refine Quotient.inductionOn u fun x => ?_
        change M.smulGr ((D.q i r : D.G) * (D.q j s : D.G))
            (DirectSum.of M.GrPiece k (M.mkGr k x)) =
          M.smulGr (D.q i r : D.G)
            (M.smulGr (D.q j s : D.G) (DirectSum.of M.GrPiece k (M.mkGr k x)))
        rw [← D.q_mul r s]
        rw [M.smulGr_of_coe, M.smulGr_of_coe, M.smulGr_of_coe]
        rw [M.gsmul_q, M.gsmul_q, M.gsmul_q]
        have hσ : (⟨i + j + k, M.mkGr (i + j + k) ⟨(r.1 * s.1) • x.1,
              M.smul_mem (D.mul_mem r.2 s.2) x.2⟩⟩ :
            Σ n, M.GrPiece n) =
            ⟨i + (j + k), M.mkGr (i + (j + k)) ⟨r.1 • (s.1 • x.1),
              M.smul_mem r.2 (M.smul_mem s.2 x.2)⟩⟩ := by
          refine Sigma.ext (add_assoc i j k) ?_
          have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (y₁ : M.layer n₁) (y₂ : M.layer n₂),
              y₁.1 = y₂.1 → HEq (M.mkGr n₁ y₁) (M.mkGr n₂ y₂) := by
            intro n₁ n₂ h y₁ y₂ hy
            subst h
            exact heq_of_eq (congrArg (M.mkGr n₁) (Subtype.ext hy))
          exact hcast (i + j + k) (i + (j + k)) (add_assoc i j k) _ _ (mul_smul r.1 s.1 x.1)
        exact DFinsupp.single_eq_of_sigma_eq hσ

noncomputable instance instModuleGrMod : Module D.G M.GrMod where
  smul := M.smulGr
  one_smul := M.smulGr_one
  mul_smul := M.smulGr_mul
  smul_zero := M.smulGr_zero_right
  smul_add := M.smulGr_add_right
  add_smul := M.smulGr_add_left
  zero_smul := M.smulGr_zero_left

lemma smul_of_coe {i j : ℕ} (a : D.A i) (u : M.GrPiece j) :
    (a : D.G) • DirectSum.of M.GrPiece j u =
      DirectSum.of M.GrPiece (i + j) (M.gsmul a u) :=
  M.smulGr_of_coe a u

/-- Homogeneous degree shift: for `a : D.A i`, the `(i + d)`-th component of `a • w` is
`gsmul a (w d)`. -/
lemma apply_smul_add {i d : ℕ} (a : D.A i) (w : M.GrMod) :
    ((a : D.G) • w) (i + d) = M.gsmul a (w d) := by
  induction w using DirectSum.induction_on with
  | zero => simp [M.gsmul_zero_right]
  | add w₁ w₂ h₁ h₂ =>
    rw [smul_add, DirectSum.add_apply, DirectSum.add_apply, M.gsmul_add_right, h₁, h₂]
  | of m u =>
    rw [M.smul_of_coe]
    by_cases hmd : m = d
    · subst hmd
      simp
    · have hne : i + m ≠ i + d := by omega
      have h1 : (DirectSum.of M.GrPiece (i + m) (M.gsmul a u)) (i + d) = 0 :=
        DFinsupp.single_eq_of_ne hne.symm
      have h2 : (DirectSum.of M.GrPiece m u) d = 0 :=
        DFinsupp.single_eq_of_ne (Ne.symm hmd)
      rw [h1, h2, M.gsmul_zero_right]

/-! ### Part 3: Filtered homomorphisms and associated graded linear maps -/

def grPieceMap {N : FiltMod D} (f : M.carrier →ₗ[T] N.carrier)
    (hf : ∀ k, ∀ x ∈ M.layer k, f x ∈ N.layer k) (k : ℕ) :
    M.GrPiece k →+ N.GrPiece k :=
  QuotientAddGroup.lift (M.subPrev k)
    { toFun := fun x => N.mkGr k ⟨f x.1, hf k x.1 x.2⟩
      map_zero' := by
        change N.mkGr k ⟨f 0, _⟩ = N.mkGr k 0
        rw [N.mkGr_eq_mkGr_iff]
        simp
      map_add' := fun x y => by
        change N.mkGr k ⟨f (x.1 + y.1), _⟩ = N.mkGr k ⟨f x.1 + f y.1, _⟩
        rw [N.mkGr_eq_mkGr_iff]
        simp [map_add] }
    (fun x hx => by
      change x.1 ∈ M.prevLayer k at hx
      change N.mkGr k ⟨f x.1, _⟩ = 0
      rw [N.mkGr_eq_zero_iff]
      cases k with
      | zero =>
        have hx0 : x.1 = 0 := hx
        change f x.1 ∈ N.prevLayer 0
        rw [hx0, map_zero]
        exact zero_mem _
      | succ m =>
        exact hf m x.1 hx)

lemma grPieceMap_mkGr {N : FiltMod D} (f : M.carrier →ₗ[T] N.carrier)
    (hf : ∀ k, ∀ x ∈ M.layer k, f x ∈ N.layer k) (k : ℕ) (x : M.layer k) :
    grPieceMap M f hf k (M.mkGr k x) = N.mkGr k ⟨f x.1, hf k x.1 x.2⟩ := rfl

noncomputable def grMap {N : FiltMod D} (f : M.carrier →ₗ[T] N.carrier)
    (hf : ∀ k, ∀ x ∈ M.layer k, f x ∈ N.layer k) :
    M.GrMod →ₗ[D.G] N.GrMod where
  toFun := DirectSum.map (fun k => grPieceMap M f hf k)
  map_add' x y := map_add _ x y
  map_smul' g v := by
    simp only [RingHom.id_apply]
    have hg : g = (DirectSum.decomposeAddEquiv D.A).symm (DirectSum.decomposeAddEquiv D.A g) := by simp
    rw [hg]
    generalize DirectSum.decomposeAddEquiv D.A g = d
    induction d using DirectSum.induction_on with
    | zero => simp
    | add d₁ d₂ h₁ h₂ => rw [map_add, add_smul, add_smul, map_add, h₁, h₂]
    | of i a =>
      change DirectSum.map (fun k => grPieceMap M f hf k)
          ((DirectSum.decompose D.A).symm (DirectSum.of _ i a) • v) =
        (DirectSum.decompose D.A).symm (DirectSum.of _ i a) •
          DirectSum.map (fun k => grPieceMap M f hf k) v
      rw [DirectSum.decompose_symm_of]
      induction v using DirectSum.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      | of j u =>
        rcases D.surj i a with ⟨r, rfl⟩
        refine Quotient.inductionOn u fun x => ?_
        change DirectSum.map (fun k => grPieceMap M f hf k)
            ((D.q i r : D.G) • DirectSum.of M.GrPiece j (M.mkGr j x)) =
          (D.q i r : D.G) • DirectSum.map (fun k => grPieceMap M f hf k)
            (DirectSum.of M.GrPiece j (M.mkGr j x))
        rw [M.smul_of_coe, M.gsmul_q, DirectSum.map_of, DirectSum.map_of]
        rw [grPieceMap_mkGr, grPieceMap_mkGr, N.smul_of_coe, N.gsmul_q]
        congr 1
        congr 1
        exact Subtype.ext (f.map_smul r.1 x.1)

lemma grMap_apply {N : FiltMod D} (f : M.carrier →ₗ[T] N.carrier)
    (hf : ∀ k, ∀ x ∈ M.layer k, f x ∈ N.layer k) (v : M.GrMod) (k : ℕ) :
    grMap M f hf v k = grPieceMap M f hf k (v k) := rfl

/-! ### Part 4: Filtered free modules and their free associated graded modules -/

def freeLayer (D : FiltRingData T) (ι : Type) (deg : ι → ℕ) (k : ℕ) :
    AddSubgroup (ι →₀ T) where
  carrier := { f : ι →₀ T | ∀ a, (deg a ≤ k → f a ∈ D.F (k - deg a)) ∧ (k < deg a → f a = 0) }
  add_mem' {f g} hf hg a := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Finsupp.coe_add, Pi.add_apply]
      exact add_mem ((hf a).1 h) ((hg a).1 h)
    · simp only [Finsupp.coe_add, Pi.add_apply, (hf a).2 h, (hg a).2 h, add_zero]
  zero_mem' a := by
    refine ⟨fun _ => zero_mem _, fun _ => rfl⟩
  neg_mem' {f} hf a := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Finsupp.coe_neg, Pi.neg_apply]
      exact neg_mem ((hf a).1 h)
    · simp only [Finsupp.coe_neg, Pi.neg_apply, (hf a).2 h, neg_zero]

noncomputable abbrev filtFree (D : FiltRingData T) (ι : Type) (deg : ι → ℕ) : FiltMod D where
  carrier := ι →₀ T
  addCommGroup := inferInstance
  module := inferInstance
  layer := freeLayer D ι deg
  mono k f hf a := by
    refine ⟨fun h => ?_, fun h => (hf a).2 (by omega)⟩
    by_cases hle : deg a ≤ k
    · exact D.F_mono (by omega : k - deg a ≤ k + 1 - deg a) ((hf a).1 hle)
    · rw [(hf a).2 (by omega)]
      exact zero_mem _
  smul_mem {i j r f} hr hf a := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Finsupp.smul_apply, smul_eq_mul]
      by_cases hle : deg a ≤ j
      · have hm : r * f a ∈ D.F (i + (j - deg a)) := D.mul_mem hr ((hf a).1 hle)
        have heq : i + (j - deg a) = i + j - deg a := by omega
        rwa [heq] at hm
      · rw [(hf a).2 (by omega), mul_zero]
        exact zero_mem _
    · simp only [Finsupp.smul_apply, smul_eq_mul, (hf a).2 (by omega), mul_zero]
  exh f := by
    classical
    refine ⟨f.support.sup fun a => deg a + (D.exh (f a)).choose, fun a => ⟨fun _ => ?_, fun hlt => ?_⟩⟩
    · by_cases ha : a ∈ f.support
      · have hle : deg a + (D.exh (f a)).choose ≤
            f.support.sup (fun b => deg b + (D.exh (f b)).choose) :=
          Finset.le_sup (f := fun b => deg b + (D.exh (f b)).choose) ha
        exact D.F_mono (by omega) (D.exh (f a)).choose_spec
      · rw [Finsupp.notMem_support_iff.mp ha]
        exact zero_mem _
    · by_contra hne
      have ha : a ∈ f.support := Finsupp.mem_support_iff.mpr hne
      have hle : deg a + (D.exh (f a)).choose ≤
          f.support.sup (fun b => deg b + (D.exh (f b)).choose) :=
        Finset.le_sup (f := fun b => deg b + (D.exh (f b)).choose) ha
      omega

lemma single_mem_freeLayer (D : FiltRingData T) (ι : Type) (deg : ι → ℕ)
    (a : ι) {d : ℕ} {r : T} (hr : r ∈ D.F d) :
    Finsupp.single a r ∈ (filtFree D ι deg).layer (d + deg a) := by
  intro b
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · by_cases hab : a = b
    · subst hab
      simp only [Finsupp.single_eq_same, show d + deg a - deg a = d by omega]
      exact hr
    · rw [Finsupp.single_eq_of_ne (Ne.symm hab)]
      exact zero_mem _
  · by_cases hab : a = b
    · subst hab; omega
    · exact Finsupp.single_eq_of_ne (Ne.symm hab)

/-- Component map from `GrPiece (filtFree D ι deg) k` to `ι →₀ D.G`. -/
noncomputable def toFreeAux (D : FiltRingData T) (ι : Type) (deg : ι → ℕ) (k : ℕ)
    (f : (filtFree D ι deg).layer k) : ι →₀ D.G := by
  classical
  exact ∑ a ∈ f.1.support,
    if h : deg a ≤ k then
      Finsupp.single a ((D.q (k - deg a) ⟨f.1 a, (f.2 a).1 h⟩ : D.A (k - deg a)) : D.G)
    else 0

lemma toFreeAux_apply (D : FiltRingData T) (ι : Type) (deg : ι → ℕ) (k : ℕ)
    (f : (filtFree D ι deg).layer k) (a : ι) :
    toFreeAux D ι deg k f a =
      if h : deg a ≤ k then
        ((D.q (k - deg a) ⟨f.1 a, (f.2 a).1 h⟩ : D.A (k - deg a)) : D.G)
      else 0 := by
  classical
  unfold toFreeAux
  rw [Finsupp.finsetSum_apply]
  by_cases ha : a ∈ f.1.support
  · rw [Finset.sum_eq_single a]
    · split_ifs with h
      · simp
      · simp
    · intro b _ hba
      split_ifs with hb
      · exact Finsupp.single_eq_of_ne hba.symm
      · simp
    · intro hna; exact absurd ha hna
  · have hfa : f.1 a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [Finset.sum_eq_zero]
    · split_ifs with h
      · have h0 : (⟨f.1 a, (f.2 a).1 h⟩ : D.F (k - deg a)) = 0 := Subtype.ext hfa
        rw [h0, map_zero, ZeroMemClass.coe_zero]
      · rfl
    · intro b hb
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      split_ifs with h
      · exact Finsupp.single_eq_of_ne hba.symm
      · simp

noncomputable def toFreePiece (D : FiltRingData T) (ι : Type) (deg : ι → ℕ) (k : ℕ) :
    (filtFree D ι deg).GrPiece k →+ (ι →₀ D.G) :=
  QuotientAddGroup.lift ((filtFree D ι deg).subPrev k)
    { toFun := toFreeAux D ι deg k
      map_zero' := by
        ext a
        rw [toFreeAux_apply]
        split_ifs with h
        · change ((D.q (k - deg a) 0 : D.A (k - deg a)) : D.G) = 0
          simp
        · rfl
      map_add' := fun f g => by
        ext a
        simp only [Finsupp.coe_add, Pi.add_apply, toFreeAux_apply]
        split_ifs with h
        · have hsub : (⟨(f + g).1 a, ((f + g).2 a).1 h⟩ : D.F (k - deg a)) =
              ⟨f.1 a, (f.2 a).1 h⟩ + ⟨g.1 a, (g.2 a).1 h⟩ := Subtype.ext rfl
          rw [hsub, map_add, AddSubgroup.coe_add]
        · simp }
    (fun f hf => by
      change f.1 ∈ (filtFree D ι deg).prevLayer k at hf
      ext a
      change toFreeAux D ι deg k f a = 0
      rw [toFreeAux_apply]
      split_ifs with h
      · cases k with
        | zero =>
          have hf0 : f.1 = 0 := hf
          have hfa : f.1 a = 0 := by rw [hf0]; rfl
          have hsub : (⟨f.1 a, (f.2 a).1 h⟩ : D.F (0 - deg a)) = 0 :=
            Subtype.ext hfa
          rw [hsub, map_zero, ZeroMemClass.coe_zero]
        | succ m =>
          by_cases hm : deg a ≤ m
          · have hsub_eq : m + 1 - deg a = (m - deg a) + 1 := by omega
            have hmem : f.1 a ∈ D.F (m - deg a) := (hf a).1 hm
            have hq0 : D.q (m + 1 - deg a) ⟨f.1 a, (f.2 a).1 h⟩ = 0 := by
              rw [D.q_eq_zero_iff]
              change f.1 a ∈ D.prevF (m + 1 - deg a)
              rw [hsub_eq]
              exact hmem
            rw [hq0, ZeroMemClass.coe_zero]
          · have hf0 : f.1 a = 0 := (hf a).2 (by omega)
            have hsub : (⟨f.1 a, (f.2 a).1 h⟩ : D.F (m + 1 - deg a)) = 0 := Subtype.ext hf0
            rw [hsub, map_zero, ZeroMemClass.coe_zero]
      · rfl)

noncomputable def toFree (D : FiltRingData T) (ι : Type) (deg : ι → ℕ) :
    (filtFree D ι deg).GrMod →ₗ[D.G] (ι →₀ D.G) where
  toFun := DirectSum.toAddMonoid (fun k => toFreePiece D ι deg k)
  map_add' x y := map_add _ x y
  map_smul' g v := by
    simp only [RingHom.id_apply]
    have hg : g = (DirectSum.decomposeAddEquiv D.A).symm (DirectSum.decomposeAddEquiv D.A g) := by simp
    rw [hg]
    generalize DirectSum.decomposeAddEquiv D.A g = d
    induction d using DirectSum.induction_on with
    | zero => simp
    | add d₁ d₂ h₁ h₂ => rw [map_add, add_smul, add_smul, map_add, h₁, h₂]
    | of i c =>
      change DirectSum.toAddMonoid (fun k => toFreePiece D ι deg k)
          ((DirectSum.decompose D.A).symm (DirectSum.of _ i c) • v) =
        (DirectSum.decompose D.A).symm (DirectSum.of _ i c) •
          DirectSum.toAddMonoid (fun k => toFreePiece D ι deg k) v
      rw [DirectSum.decompose_symm_of]
      induction v using DirectSum.induction_on with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      | of j u =>
        rcases D.surj i c with ⟨r, rfl⟩
        refine Quotient.inductionOn u fun f => ?_
        change DirectSum.toAddMonoid (fun k => toFreePiece D ι deg k)
            ((D.q i r : D.G) • DirectSum.of (filtFree D ι deg).GrPiece j
              ((filtFree D ι deg).mkGr j f)) =
          (D.q i r : D.G) • DirectSum.toAddMonoid (fun k => toFreePiece D ι deg k)
            (DirectSum.of (filtFree D ι deg).GrPiece j ((filtFree D ι deg).mkGr j f))
        rw [(filtFree D ι deg).smul_of_coe, (filtFree D ι deg).gsmul_q]
        rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
        ext a
        change toFreeAux D ι deg (i + j) ⟨r.1 • f.1, _⟩ a =
          (D.q i r : D.G) * toFreeAux D ι deg j f a
        rw [toFreeAux_apply, toFreeAux_apply]
        by_cases hj : deg a ≤ j
        · have hij : deg a ≤ i + j := by omega
          rw [dif_pos hij, dif_pos hj]
          have heq : i + j - deg a = i + (j - deg a) := by omega
          have hmul := D.q_mul r ⟨f.1 a, (f.2 a).1 hj⟩
          rw [← hmul]
          have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (z₁ : D.F n₁) (z₂ : D.F n₂),
              z₁.1 = z₂.1 → ((D.q n₁ z₁ : D.A n₁) : D.G) = ((D.q n₂ z₂ : D.A n₂) : D.G) := by
            intro n₁ n₂ h z₁ z₂ hz
            subst h
            congr 1; congr 1; exact Subtype.ext hz
          exact hcast (i + j - deg a) (i + (j - deg a)) heq _ _ rfl
        · rw [dif_neg hj, mul_zero]
          split_ifs with hij
          · have hfa : f.1 a = 0 := (f.2 a).2 (by omega)
            have h0 : (⟨(r.1 • f.1) a, ((filtFree D ι deg).smul_mem r.2 f.2 a).1 hij⟩ :
                D.F (i + j - deg a)) = 0 := by
              apply Subtype.ext
              simp [Finsupp.smul_apply, smul_eq_mul, hfa]
            rw [h0, map_zero, ZeroMemClass.coe_zero]
          · rfl

lemma toFree_bijective (D : FiltRingData T) (ι : Type) (deg : ι → ℕ) :
    Function.Bijective (toFree D ι deg) := by
  constructor
  · -- Injective
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext k
    change v k = 0
    rcases Quotient.exists_rep (v k) with ⟨f, hfk⟩
    replace hfk : v k = (filtFree D ι deg).mkGr k f := hfk.symm
    rw [hfk, (filtFree D ι deg).mkGr_eq_zero_iff]
    -- Show that for every a and d, the d-th graded part of (toFree v) a comes solely from v (d + deg a)
    have hcomp : ∀ (a : ι) (d : ℕ) (w : (filtFree D ι deg).GrMod),
        ((DirectSum.decompose D.A ((toFree D ι deg w) a) d : D.A d) : D.G) =
          toFreePiece D ι deg (d + deg a) (w (d + deg a)) a := by
      intro a d w
      induction w using DirectSum.induction_on with
      | zero => simp
      | add w₁ w₂ h₁ h₂ =>
        have hadd : DirectSum.decompose D.A ((toFree D ι deg w₁) a + (toFree D ι deg w₂) a) =
            DirectSum.decompose D.A ((toFree D ι deg w₁) a) +
            DirectSum.decompose D.A ((toFree D ι deg w₂) a) :=
          map_add (DirectSum.decomposeAddEquiv D.A) _ _
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, DirectSum.add_apply]
        rw [hadd, DirectSum.add_apply, AddSubgroup.coe_add, h₁, h₂]
      | of m u =>
        refine Quotient.inductionOn u fun g => ?_
        have htf : toFree D ι deg (DirectSum.of (filtFree D ι deg).GrPiece m
            ((filtFree D ι deg).mkGr m g)) = toFreeAux D ι deg m g :=
          DirectSum.toAddMonoid_of (fun k => toFreePiece D ι deg k) m _
        change ((DirectSum.decompose D.A ((toFree D ι deg
            (DirectSum.of (filtFree D ι deg).GrPiece m ((filtFree D ι deg).mkGr m g))) a) d : D.A d) : D.G) = _
        rw [htf, toFreeAux_apply]
        by_cases hmd : m = d + deg a
        · subst hmd
          have hle : deg a ≤ d + deg a := Nat.le_add_left _ _
          rw [dif_pos hle, DirectSum.of_eq_same]
          change ((DirectSum.decompose D.A
              ((D.q (d + deg a - deg a) ⟨g.1 a, (g.2 a).1 hle⟩ : D.A (d + deg a - deg a)) : D.G) d :
                D.A d) : D.G) = toFreeAux D ι deg (d + deg a) g a
          rw [toFreeAux_apply, dif_pos hle]
          have hsub : d + deg a - deg a = d := Nat.add_sub_cancel d (deg a)
          have hmem : ((D.q (d + deg a - deg a) ⟨g.1 a, (g.2 a).1 hle⟩ : D.A (d + deg a - deg a)) : D.G)
              ∈ D.A d :=
            Eq.mp (congrArg (fun n =>
                ((D.q (d + deg a - deg a) ⟨g.1 a, (g.2 a).1 hle⟩ : D.A (d + deg a - deg a)) : D.G) ∈
                  D.A n) hsub)
              (D.q (d + deg a - deg a) ⟨g.1 a, (g.2 a).1 hle⟩).2
          let z : D.A d := ⟨_, hmem⟩
          change ((DirectSum.decompose D.A (z : D.G) d : D.A d) : D.G) = (z : D.G)
          rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
        · have hof0 : (DirectSum.of (filtFree D ι deg).GrPiece m
              (QuotientAddGroup.mk g)) (d + deg a) = 0 :=
            DFinsupp.single_eq_of_ne (Ne.symm hmd)
          rw [hof0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
          split_ifs with hle
          · have hne : m - deg a ≠ d := by omega
            rw [DirectSum.decompose_coe]
            have h0 : (DirectSum.of (fun n => D.A n) (m - deg a)
                (D.q (m - deg a) ⟨g.1 a, (g.2 a).1 hle⟩)) d = 0 :=
              DFinsupp.single_eq_of_ne (Ne.symm hne)
            rw [h0, ZeroMemClass.coe_zero]
          · simp
    have hzero : ∀ (a : ι) (d : ℕ), toFreePiece D ι deg (d + deg a) (v (d + deg a)) a = 0 := by
      intro a d
      rw [← hcomp a d v, hv]
      simp
    cases k with
    | zero =>
      ext a
      by_cases hle : deg a ≤ 0
      · have hdeg0 : deg a = 0 := by omega
        have hz := hzero a 0
        rw [show 0 + deg a = 0 by omega, hfk] at hz
        change toFreeAux D ι deg 0 f a = 0 at hz
        rw [toFreeAux_apply, dif_pos hle] at hz
        have hq0 : D.q (0 - deg a) ⟨f.1 a, (f.2 a).1 hle⟩ = 0 := Subtype.ext hz
        have h0 : 0 - deg a = 0 := by omega
        have hmem : f.1 a ∈ D.prevF (0 - deg a) := (D.q_eq_zero_iff _ _).mp hq0
        rw [h0] at hmem
        exact hmem
      · exact (f.2 a).2 (by omega)
    | succ m =>
      intro a
      refine ⟨fun hm => ?_, fun hlt => ?_⟩
      · have hd : (m - deg a) + 1 + deg a = m + 1 := by omega
        have hz := hzero a ((m - deg a) + 1)
        rw [hd, hfk] at hz
        change toFreeAux D ι deg (m + 1) f a = 0 at hz
        rw [toFreeAux_apply, dif_pos (by omega : deg a ≤ m + 1)] at hz
        have hq0 : D.q (m + 1 - deg a) ⟨f.1 a, (f.2 a).1 (by omega)⟩ = 0 := Subtype.ext hz
        have hmem : f.1 a ∈ D.prevF (m + 1 - deg a) := (D.q_eq_zero_iff _ _).mp hq0
        have heq : m + 1 - deg a = (m - deg a) + 1 := by omega
        rw [heq] at hmem
        exact hmem
      · by_cases hle : deg a ≤ m + 1
        · have hdeg : deg a = m + 1 := by omega
          have hz := hzero a 0
          rw [show 0 + deg a = m + 1 by omega, hfk] at hz
          change toFreeAux D ι deg (m + 1) f a = 0 at hz
          rw [toFreeAux_apply, dif_pos hle] at hz
          have hq0 : D.q (m + 1 - deg a) ⟨f.1 a, (f.2 a).1 hle⟩ = 0 := Subtype.ext hz
          have hmem : f.1 a ∈ D.prevF (m + 1 - deg a) := (D.q_eq_zero_iff _ _).mp hq0
          have heq : m + 1 - deg a = 0 := by omega
          rw [heq] at hmem
          exact hmem
        · exact (f.2 a).2 (by omega)
  · -- Surjective
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add y₁ y₂ h₁ h₂ =>
      rcases h₁ with ⟨v₁, rfl⟩
      rcases h₂ with ⟨v₂, rfl⟩
      exact ⟨v₁ + v₂, map_add _ v₁ v₂⟩
    | single a g =>
      have hg : g = (DirectSum.decomposeAddEquiv D.A).symm (DirectSum.decomposeAddEquiv D.A g) := by simp
      rw [hg]
      generalize DirectSum.decomposeAddEquiv D.A g = d
      induction d using DirectSum.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add d₁ d₂ h₁ h₂ =>
        rcases h₁ with ⟨v₁, hv₁⟩
        rcases h₂ with ⟨v₂, hv₂⟩
        refine ⟨v₁ + v₂, ?_⟩
        rw [map_add, hv₁, hv₂, map_add, Finsupp.single_add]
      | of n c =>
        have hc : (DirectSum.decomposeAddEquiv D.A).symm (DirectSum.of _ n c) = (c : D.G) :=
          DirectSum.decompose_symm_of D.A c
        rw [hc]
        rcases D.surj n c with ⟨r, rfl⟩
        let f : (filtFree D ι deg).layer (n + deg a) :=
          ⟨Finsupp.single a r.1, single_mem_freeLayer D ι deg a r.2⟩
        refine ⟨DirectSum.of (filtFree D ι deg).GrPiece (n + deg a)
          ((filtFree D ι deg).mkGr (n + deg a) f), ?_⟩
        have htf : toFree D ι deg (DirectSum.of (filtFree D ι deg).GrPiece (n + deg a)
            ((filtFree D ι deg).mkGr (n + deg a) f)) = toFreeAux D ι deg (n + deg a) f :=
          DirectSum.toAddMonoid_of (fun k => toFreePiece D ι deg k) (n + deg a) _
        rw [htf]
        ext b
        rw [toFreeAux_apply]
        by_cases hab : a = b
        · subst hab
          have hle : deg a ≤ n + deg a := Nat.le_add_left _ _
          rw [dif_pos hle]
          conv_rhs => rw [Finsupp.single_eq_same]
          have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (z₁ : D.F n₁) (z₂ : D.F n₂),
              z₁.1 = z₂.1 → ((D.q n₁ z₁ : D.A n₁) : D.G) = ((D.q n₂ z₂ : D.A n₂) : D.G) := by
            intro n₁ n₂ h z₁ z₂ hz
            subst h
            congr 1; congr 1; exact Subtype.ext hz
          exact hcast (n + deg a - deg a) n (Nat.add_sub_cancel n (deg a)) _ r (Finsupp.single_eq_same)
        · conv_rhs => rw [Finsupp.single_eq_of_ne (Ne.symm hab)]
          split_ifs with hle
          · have h0 : (⟨f.1 b, (f.2 b).1 hle⟩ : D.F (n + deg a - deg b)) = 0 :=
              Subtype.ext (Finsupp.single_eq_of_ne (Ne.symm hab))
            rw [h0, map_zero, ZeroMemClass.coe_zero]
          · rfl

lemma projective_grMod_filtFree (D : FiltRingData T) (ι : Type) (deg : ι → ℕ) :
    Projective (ModuleCat.of D.G (filtFree D ι deg).GrMod) := by
  let e : (filtFree D ι deg).GrMod ≃ₗ[D.G] (ι →₀ D.G) :=
    LinearEquiv.ofBijective (toFree D ι deg) (toFree_bijective D ι deg)
  have : Module.Projective D.G (filtFree D ι deg).GrMod :=
    Module.Projective.of_equiv e.symm
  exact (IsProjective.iff_projective _).mp inferInstance

/-! ### Part 5: Canonical strict filtered presentation `0 → K → P → M → 0` -/

abbrev presIdx (M : FiltMod D) : Type := Σ k : ℕ, M.layer k

noncomputable abbrev presFree (M : FiltMod D) : FiltMod D :=
  filtFree D (presIdx M) Sigma.fst

noncomputable def presPi (M : FiltMod D) : (presFree M).carrier →ₗ[T] M.carrier :=
  Finsupp.linearCombination T (fun p : presIdx M => p.2.1)

lemma presPi_filtered (M : FiltMod D) (k : ℕ) (f : (presFree M).carrier)
    (hf : f ∈ (presFree M).layer k) :
    presPi M f ∈ M.layer k := by
  change Finsupp.linearCombination T (fun p : presIdx M => p.2.1) f ∈ M.layer k
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun p hp => ?_
  have hne : f p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hle : p.1 ≤ k := by
    by_contra hlt
    exact hne ((hf p).2 (by omega))
  have hsm : f p • p.2.1 ∈ M.layer ((k - p.1) + p.1) := M.smul_mem ((hf p).1 hle) p.2.2
  have heq : k - p.1 + p.1 = k := Nat.sub_add_cancel hle
  rwa [heq] at hsm

lemma presPi_strict (M : FiltMod D) (k : ℕ) (m : M.carrier) (hm : m ∈ M.layer k) :
    ∃ f ∈ (presFree M).layer k, presPi M f = m := by
  let p : presIdx M := ⟨k, ⟨m, hm⟩⟩
  refine ⟨Finsupp.single p (1 : T), ?_, ?_⟩
  · have hmem := single_mem_freeLayer D (presIdx M) Sigma.fst p D.one_mem
    rwa [zero_add] at hmem
  · change Finsupp.linearCombination T (fun q : presIdx M => q.2.1) (Finsupp.single p (1 : T)) = m
    simp [p]

noncomputable abbrev presKer (M : FiltMod D) : FiltMod D where
  carrier := LinearMap.ker (presPi M)
  addCommGroup := inferInstance
  module := inferInstance
  layer k := ((presFree M).layer k).comap (LinearMap.ker (presPi M)).subtype.toAddMonoidHom
  mono k _ hx := (presFree M).mono k hx
  smul_mem hr hx := (presFree M).smul_mem hr hx
  exh x := (presFree M).exh x.1

noncomputable def presIncl (M : FiltMod D) : (presKer M).carrier →ₗ[T] (presFree M).carrier where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma presIncl_filtered (M : FiltMod D) (k : ℕ) (x : (presKer M).carrier)
    (hx : x ∈ (presKer M).layer k) :
    presIncl M x ∈ (presFree M).layer k := hx

noncomputable abbrev presShortComplex (M : FiltMod D) : ShortComplex (ModuleCat.{0} T) :=
  ShortComplex.mk
    (ModuleCat.ofHom (X := ModuleCat.of T (presKer M).carrier)
      (Y := ModuleCat.of T (presFree M).carrier) (presIncl M))
    (ModuleCat.ofHom (X := ModuleCat.of T (presFree M).carrier)
      (Y := ModuleCat.of T M.carrier) (presPi M))
    (by
      ext x
      exact x.2)

lemma pres_shortExact (M : FiltMod D) : (presShortComplex M).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩
  · rw [ModuleCat.mono_iff_injective]
    exact Subtype.val_injective
  · rw [ModuleCat.epi_iff_surjective]
    intro m
    rcases M.exh m with ⟨k, hm⟩
    rcases presPi_strict M k m hm with ⟨f, _, hf⟩
    exact ⟨f, hf⟩

noncomputable abbrev presGrShortComplex (M : FiltMod D) : ShortComplex (ModuleCat.{0} D.G) :=
  ShortComplex.mk
    (ModuleCat.ofHom (X := ModuleCat.of D.G (presKer M).GrMod)
      (Y := ModuleCat.of D.G (presFree M).GrMod)
      (grMap (presKer M) (presIncl M) (presIncl_filtered M)))
    (ModuleCat.ofHom (X := ModuleCat.of D.G (presFree M).GrMod)
      (Y := ModuleCat.of D.G M.GrMod)
      (grMap (presFree M) (presPi M) (presPi_filtered M)))
    (ModuleCat.hom_ext (LinearMap.ext fun v => by
      refine DirectSum.induction_on v (by simp) (fun k u => ?_) (fun v₁ v₂ h₁ h₂ => by
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, map_add, ModuleCat.hom_zero,
          LinearMap.zero_apply] at h₁ h₂ ⊢
        rw [h₁, h₂, add_zero])
      refine Quotient.inductionOn u fun x => ?_
      change DirectSum.map (fun j => grPieceMap (presFree M) (presPi M) (presPi_filtered M) j)
          (DirectSum.map (fun j => grPieceMap (presKer M) (presIncl M) (presIncl_filtered M) j)
            (DirectSum.of (presKer M).GrPiece k ((presKer M).mkGr k x))) = 0
      rw [DirectSum.map_of, DirectSum.map_of, grPieceMap_mkGr, grPieceMap_mkGr]
      have hx0 : presPi M x.1.1 = 0 := x.1.2
      have h0 : M.mkGr k ⟨presPi M (presIncl M x.1),
          presPi_filtered M k (presIncl M x.1) (presIncl_filtered M k x.1 x.2)⟩ = 0 := by
        rw [M.mkGr_eq_zero_iff]
        change presPi M x.1.1 ∈ M.prevLayer k
        rw [hx0]
        exact zero_mem _
      rw [h0, map_zero]))

lemma pres_gr_shortExact (M : FiltMod D) : (presGrShortComplex M).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (v : (presFree M).GrMod) hv
    have hv_k : ∀ k, grPieceMap (presFree M) (presPi M) (presPi_filtered M) k (v k) = 0 := fun k => by
      have h := congrArg (fun w : M.GrMod => w k) hv
      exact h
    have hex_k : ∀ k, ∃ u : (presKer M).GrPiece k,
        grPieceMap (presKer M) (presIncl M) (presIncl_filtered M) k u = v k := by
      intro k
      have hvk := hv_k k
      rcases Quotient.exists_rep (v k) with ⟨f, hfk⟩
      rw [← hfk] at hvk ⊢
      have hmem : presPi M f.1 ∈ M.prevLayer k :=
        (M.mkGr_eq_zero_iff).mp hvk
      cases k with
      | zero =>
        have hf0 : presPi M f.1 = 0 := hmem
        exact ⟨(presKer M).mkGr 0 ⟨⟨f.1, hf0⟩, f.2⟩, rfl⟩
      | succ m =>
        rcases presPi_strict M m (presPi M f.1) hmem with ⟨f', hf'm, hf'eq⟩
        have hker : presPi M (f.1 - f') = 0 := by rw [map_sub, hf'eq, sub_self]
        have hlay : f.1 - f' ∈ (presFree M).layer (m + 1) :=
          sub_mem f.2 ((presFree M).mono m hf'm)
        refine ⟨(presKer M).mkGr (m + 1) ⟨⟨f.1 - f', hker⟩, hlay⟩, ?_⟩
        change (presFree M).mkGr (m + 1) ⟨f.1 - f', hlay⟩ = (presFree M).mkGr (m + 1) f
        rw [(presFree M).mkGr_eq_mkGr_iff]
        have halg : -(f.1 - f') + f.1 = f' := by abel
        change -(f.1 - f') + f.1 ∈ (presFree M).layer m
        rw [halg]
        exact hf'm
    classical
    let w : (presKer M).GrMod :=
      ∑ k ∈ v.support, DirectSum.of (presKer M).GrPiece k (hex_k k).choose
    refine ⟨w, ?_⟩
    change grMap (presKer M) (presIncl M) (presIncl_filtered M) w = v
    ext k
    rw [grMap_apply]
    have hwk : w k = if k ∈ v.support then (hex_k k).choose else 0 := by
      unfold w
      rw [DFinsupp.finsetSum_apply]
      by_cases hk : k ∈ v.support
      · rw [if_pos hk, Finset.sum_eq_single k]
        · exact DirectSum.of_eq_same _ _
        · intro j _ hjk; exact DFinsupp.single_eq_of_ne (Ne.symm hjk)
        · intro hnk; exact absurd hk hnk
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact DFinsupp.single_eq_of_ne (Ne.symm hjk)
    rw [hwk]
    by_cases hk : k ∈ v.support
    · rw [if_pos hk]
      exact (hex_k k).choose_spec
    · rw [if_neg hk, map_zero]
      exact (DFinsupp.notMem_support_iff.mp hk).symm
  · rw [ModuleCat.mono_iff_injective]
    rw [injective_iff_map_eq_zero]
    intro (w : (presKer M).GrMod) hw
    ext k
    have hwk : grPieceMap (presKer M) (presIncl M) (presIncl_filtered M) k (w k) = 0 :=
      congrArg (fun z : (presFree M).GrMod => z k) hw
    rcases Quotient.exists_rep (w k) with ⟨x, hxk⟩
    rw [← hxk] at hwk ⊢
    change (presKer M).mkGr k x = 0
    rw [(presKer M).mkGr_eq_zero_iff]
    have hmem : x.1.1 ∈ (presFree M).prevLayer k := ((presFree M).mkGr_eq_zero_iff).mp hwk
    cases k with
    | zero => exact Subtype.ext hmem
    | succ m => exact hmem
  · rw [ModuleCat.epi_iff_surjective]
    intro (z : M.GrMod)
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add z₁ z₂ h₁ h₂ =>
      rcases h₁ with ⟨v₁, rfl⟩
      rcases h₂ with ⟨v₂, rfl⟩
      exact ⟨v₁ + v₂, map_add _ v₁ v₂⟩
    | of k u =>
      rcases Quotient.exists_rep u with ⟨m, rfl⟩
      rcases presPi_strict M k m.1 m.2 with ⟨f, hfk, hfeq⟩
      refine ⟨DirectSum.of (presFree M).GrPiece k ((presFree M).mkGr k ⟨f, hfk⟩), ?_⟩
      change DirectSum.map (fun j => grPieceMap (presFree M) (presPi M) (presPi_filtered M) j)
          (DirectSum.of (presFree M).GrPiece k ((presFree M).mkGr k ⟨f, hfk⟩)) =
        DirectSum.of M.GrPiece k (M.mkGr k m)
      rw [DirectSum.map_of, grPieceMap_mkGr]
      congr 1; congr 1; exact Subtype.ext hfeq

/-! ### Part 6: Lifting projectivity from `gr(M)` to `M` -/

lemma projective_of_projective_grMod (M : FiltMod D)
    (hP : Projective (ModuleCat.of D.G M.GrMod)) :
    Projective (ModuleCat.of T M.carrier) := by
  let P := presFree M
  let L := presKer M
  let π : P.carrier →ₗ[T] M.carrier := presPi M
  let ι : L.carrier →ₗ[T] P.carrier := presIncl M
  let grπ : P.GrMod →ₗ[D.G] M.GrMod := grMap P π (presPi_filtered M)
  let grι : L.GrMod →ₗ[D.G] P.GrMod := grMap L ι (presIncl_filtered M)
  have hgrSE := pres_gr_shortExact M
  have hgrπ_epi : Epi (ModuleCat.ofHom grπ) := hgrSE.epi_g
  have hgrι_inj : Function.Injective grι := (ModuleCat.mono_iff_injective _).mp hgrSE.mono_f
  have hgr_exact : ∀ v : P.GrMod, grπ v = 0 → ∃ w : L.GrMod, grι w = v :=
    (ShortComplex.moduleCat_exact_iff _).mp hgrSE.exact
  have hgr_comp : ∀ w : L.GrMod, grπ (grι w) = 0 := fun w => by
    have h0 : ModuleCat.ofHom grι ≫ ModuleCat.ofHom grπ = 0 := (presGrShortComplex M).zero
    exact congrArg (fun f : ModuleCat.of D.G L.GrMod ⟶ ModuleCat.of D.G M.GrMod => f.hom w) h0
  -- Split grπ using projectivity of M.GrMod
  let s : ModuleCat.of D.G M.GrMod ⟶ ModuleCat.of D.G P.GrMod :=
    Projective.factorThru (𝟙 (ModuleCat.of D.G M.GrMod)) (ModuleCat.ofHom grπ)
  have hs : ∀ z : M.GrMod, grπ (s.hom z) = z := fun z => by
    have hcomp : s ≫ ModuleCat.ofHom grπ = 𝟙 _ := Projective.factorThru_comp _ _
    exact congrArg (fun f : ModuleCat.of D.G M.GrMod ⟶ ModuleCat.of D.G M.GrMod => f.hom z) hcomp
  -- Construct G-linear retraction ρbar : P.GrMod →ₗ[D.G] L.GrMod of grι
  have hex_ret : ∀ v : P.GrMod, ∃ w : L.GrMod, grι w = v - s.hom (grπ v) := fun v =>
    hgr_exact (v - s.hom (grπ v)) (by rw [map_sub, hs, sub_self])
  let ρbar : P.GrMod →ₗ[D.G] L.GrMod :=
    { toFun := fun v => (hex_ret v).choose
      map_add' := fun v₁ v₂ => by
        apply hgrι_inj
        rw [(hex_ret (v₁ + v₂)).choose_spec, map_add grι, (hex_ret v₁).choose_spec,
          (hex_ret v₂).choose_spec, map_add, map_add]
        abel
      map_smul' := fun g v => by
        apply hgrι_inj
        simp only [RingHom.id_apply]
        rw [(hex_ret (g • v)).choose_spec, map_smul grι, (hex_ret v).choose_spec,
          map_smul, map_smul, smul_sub] }
  have hρbar_spec : ∀ v : P.GrMod, grι (ρbar v) = v - s.hom (grπ v) :=
    fun v => (hex_ret v).choose_spec
  have hρbar_ι : ∀ w : L.GrMod, ρbar (grι w) = w := fun w => by
    apply hgrι_inj
    rw [hρbar_spec, hgr_comp, map_zero, sub_zero]
  -- Basis elements e_a ∈ P.layer a.1
  let eBasis : ∀ a : presIdx M, P.layer a.1 := fun a =>
    ⟨Finsupp.single a (1 : T), by
      have h := single_mem_freeLayer D (presIdx M) Sigma.fst a D.one_mem
      rwa [zero_add] at h⟩
  -- Lift homogeneous degree-0 part of ρbar on each basis element e_a
  have hy_ex : ∀ a : presIdx M, ∃ y : L.layer a.1,
      L.mkGr a.1 y = (ρbar (DirectSum.of P.GrPiece a.1 (P.mkGr a.1 (eBasis a)))) a.1 :=
    fun a => by
      rcases Quotient.exists_rep
        ((ρbar (DirectSum.of P.GrPiece a.1 (P.mkGr a.1 (eBasis a)))) a.1) with ⟨y, hy⟩
      exact ⟨y, hy⟩
  let yLift : ∀ a : presIdx M, L.layer a.1 := fun a => (hy_ex a).choose
  have hyLift_spec : ∀ a : presIdx M,
      L.mkGr a.1 (yLift a) = (ρbar (DirectSum.of P.GrPiece a.1 (P.mkGr a.1 (eBasis a)))) a.1 :=
    fun a => (hy_ex a).choose_spec
  -- Define T-linear map ρ : P →ₗ[T] L
  let ρ : P.carrier →ₗ[T] L.carrier :=
    Finsupp.linearCombination T (fun a : presIdx M => (yLift a).1)
  have hρ_filt : ∀ k, ∀ f ∈ P.layer k, ρ f ∈ L.layer k := by
    intro k f hf
    change Finsupp.linearCombination T (fun a : presIdx M => (yLift a).1) f ∈ L.layer k
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun a ha => ?_
    have hne : f a ≠ 0 := Finsupp.mem_support_iff.mp ha
    have hle : a.1 ≤ k := by
      by_contra hlt
      exact hne ((hf a).2 (by omega))
    have hsm : f a • (yLift a).1 ∈ L.layer ((k - a.1) + a.1) :=
      L.smul_mem ((hf a).1 hle) (yLift a).2
    have heq : k - a.1 + a.1 = k := Nat.sub_add_cancel hle
    rwa [heq] at hsm
  -- Check that gr_k(ρ) matches the degree-k homogeneous part of ρbar
  have hρ_single : ∀ (k : ℕ) (a : presIdx M) (hle : a.1 ≤ k) (r : D.F (k - a.1)),
      let f : P.layer k := ⟨Finsupp.single a r.1, by
        have h := single_mem_freeLayer D (presIdx M) Sigma.fst a r.2
        rwa [Nat.sub_add_cancel hle] at h⟩
      L.mkGr k ⟨ρ f.1, hρ_filt k f.1 f.2⟩ =
        (ρbar (DirectSum.of P.GrPiece k (P.mkGr k f))) k := by
    intro k a hle r f
    have hadd : (k - a.1) + a.1 = k := Nat.sub_add_cancel hle
    have hof : DirectSum.of P.GrPiece k (P.mkGr k f) =
        ((D.q (k - a.1) r : D.A (k - a.1)) : D.G) •
          DirectSum.of P.GrPiece a.1 (P.mkGr a.1 (eBasis a)) := by
      rw [P.smul_of_coe, P.gsmul_q]
      have hσ : (⟨k, P.mkGr k f⟩ : Σ n, P.GrPiece n) =
          ⟨(k - a.1) + a.1, P.mkGr ((k - a.1) + a.1) ⟨r.1 • (eBasis a).1, P.smul_mem r.2 (eBasis a).2⟩⟩ := by
        refine Sigma.ext hadd.symm ?_
        have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (z₁ : P.layer n₁) (z₂ : P.layer n₂),
            z₁.1 = z₂.1 → HEq (P.mkGr n₁ z₁) (P.mkGr n₂ z₂) := by
          intro n₁ n₂ h z₁ z₂ hz
          subst h
          exact heq_of_eq (congrArg (P.mkGr n₁) (Subtype.ext hz))
        exact hcast k ((k - a.1) + a.1) hadd.symm f _ (by
          dsimp only [f, eBasis]
          rw [Finsupp.smul_single, smul_eq_mul, mul_one])
      exact DFinsupp.single_eq_of_sigma_eq hσ
    rw [hof, map_smul]
    have hcomp : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : L.GrMod) (x : L.layer n₁) (y : L.layer n₂),
        x.1 = y.1 → L.mkGr n₂ y = u n₂ → L.mkGr n₁ x = u n₁ := by
      intro n₁ n₂ h u x y hxy hy
      subst h
      rw [← hy]
      exact congrArg (L.mkGr n₁) (Subtype.ext hxy)
    refine hcomp k ((k - a.1) + a.1) hadd.symm _ _ ⟨r.1 • (yLift a).1, L.smul_mem r.2 (yLift a).2⟩ ?_ ?_
    · change Finsupp.linearCombination T (fun b : presIdx M => (yLift b).1) (Finsupp.single a r.1) =
        r.1 • (yLift a).1
      simp [Finsupp.linearCombination_single]
    · rw [L.apply_smul_add, ← hyLift_spec a, L.gsmul_q]
  have hρ_gr : ∀ (k : ℕ) (f : P.layer k),
      L.mkGr k ⟨ρ f.1, hρ_filt k f.1 f.2⟩ =
        (ρbar (DirectSum.of P.GrPiece k (P.mkGr k f))) k := by
    intro k f
    classical
    have hfsum : f = ∑ a ∈ f.1.support,
        (⟨Finsupp.single a (f.1 a), by
          by_cases hle : a.1 ≤ k
          · have h := single_mem_freeLayer D (presIdx M) Sigma.fst a ((f.2 a).1 hle)
            rwa [Nat.sub_add_cancel hle] at h
          · have h0 : f.1 a = 0 := (f.2 a).2 (by omega)
            rw [h0, Finsupp.single_zero]
            exact zero_mem _⟩ : P.layer k) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (Finsupp.sum_single f.1).symm
    have hmk_sum : ∀ (s : Finset (presIdx M)) (g : presIdx M → P.layer k),
        (∀ a ∈ s, L.mkGr k ⟨ρ (g a).1, hρ_filt k (g a).1 (g a).2⟩ =
          (ρbar (DirectSum.of P.GrPiece k (P.mkGr k (g a)))) k) →
        L.mkGr k ⟨ρ (∑ a ∈ s, g a).1, hρ_filt k (∑ a ∈ s, g a).1 (∑ a ∈ s, g a).2⟩ =
          (ρbar (DirectSum.of P.GrPiece k (P.mkGr k (∑ a ∈ s, g a)))) k := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty =>
        have h0 : (⟨ρ (∑ a ∈ (∅ : Finset (presIdx M)), g a).1,
            hρ_filt k (∑ a ∈ ∅, g a).1 (∑ a ∈ ∅, g a).2⟩ : L.layer k) = 0 := by
          apply Subtype.ext
          simp
        rw [h0, L.mkGr_zero]
        simp only [Finset.sum_empty, P.mkGr_zero, map_zero, DFinsupp.zero_apply]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have h1 : (⟨ρ (g a + ∑ b ∈ s, g b).1,
              hρ_filt k (g a + ∑ b ∈ s, g b).1 (g a + ∑ b ∈ s, g b).2⟩ : L.layer k) =
            ⟨ρ (g a).1, hρ_filt k (g a).1 (g a).2⟩ +
            ⟨ρ (∑ b ∈ s, g b).1, hρ_filt k (∑ b ∈ s, g b).1 (∑ b ∈ s, g b).2⟩ := by
          apply Subtype.ext
          exact map_add ρ (g a).1 (∑ b ∈ s, g b).1
        rw [h1, L.mkGr_add, P.mkGr_add, map_add, map_add, DirectSum.add_apply]
        rw [hg a (Finset.mem_insert_self a s), ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]
    rw [hfsum]
    refine hmk_sum f.1.support _ fun a ha => ?_
    have hne : f.1 a ≠ 0 := Finsupp.mem_support_iff.mp ha
    have hle : a.1 ≤ k := by
      by_contra hlt
      exact hne ((f.2 a).2 (by omega))
    exact hρ_single k a hle ⟨f.1 a, (f.2 a).1 hle⟩
  -- Restrict ρ to φ : L →ₗ[T] L and prove φ is an automorphism
  let φ : L.carrier →ₗ[T] L.carrier := ρ.comp ι
  have hφ_filt : ∀ k, ∀ x ∈ L.layer k, φ x ∈ L.layer k := fun k x hx =>
    hρ_filt k (ι x) hx
  have hφ_id_gr : ∀ (k : ℕ) (x : L.layer k), -x.1 + φ x.1 ∈ L.prevLayer k := by
    intro k x
    change -x.1 + (⟨φ x.1, hφ_filt k x.1 x.2⟩ : L.layer k).1 ∈ L.prevLayer k
    rw [← L.mkGr_eq_mkGr_iff]
    have h1 := hρ_gr k ⟨x.1.1, x.2⟩
    have h2 : DirectSum.of P.GrPiece k (P.mkGr k ⟨x.1.1, x.2⟩) =
        grι (DirectSum.of L.GrPiece k (L.mkGr k x)) :=
      (DirectSum.map_of (fun j => grPieceMap L ι (presIncl_filtered M) j) k (L.mkGr k x)).symm
    rw [h2, hρbar_ι, DirectSum.of_eq_same] at h1
    exact h1.symm
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hxne
      classical
      let k : ℕ := Nat.find (L.exh x)
      have hxk : x ∈ L.layer k := Nat.find_spec (L.exh x)
      have hdiff : -x + φ x ∈ L.prevLayer k := hφ_id_gr k ⟨x, hxk⟩
      rw [hx, add_zero] at hdiff
      have hxprev : x ∈ L.prevLayer k := by
        simpa using neg_mem hdiff
      cases hk : k with
      | zero =>
        rw [hk] at hxprev
        exact hxne hxprev
      | succ m =>
        rw [hk] at hxprev
        have hlt : m < k := by omega
        exact Nat.find_min (L.exh x) hlt hxprev
    · intro y
      have hsurj_layer : ∀ k, ∀ z ∈ L.layer k, ∃ x ∈ L.layer k, φ x = z := by
        intro k
        induction k with
        | zero =>
          intro z hz
          have hdiff : -z + φ z ∈ L.prevLayer 0 := hφ_id_gr 0 ⟨z, hz⟩
          have h0 : -z + φ z = 0 := hdiff
          refine ⟨z, hz, ?_⟩
          exact (neg_add_eq_zero.mp h0).symm
        | succ m ih =>
          intro z hz
          have hdiff : -z + φ z ∈ L.layer m := hφ_id_gr (m + 1) ⟨z, hz⟩
          have hrem : z - φ z ∈ L.layer m := by
            have h := neg_mem hdiff
            have halg : -(-z + φ z) = z - φ z := by abel
            rwa [halg] at h
          rcases ih (z - φ z) hrem with ⟨w, hwm, hφw⟩
          refine ⟨z + w, add_mem hz (L.mono m hwm), ?_⟩
          rw [map_add, hφw]
          abel
      rcases L.exh y with ⟨k, hyk⟩
      rcases hsurj_layer k y hyk with ⟨x, _, hφx⟩
      exact ⟨x, hφx⟩
  let φe : L.carrier ≃ₗ[T] L.carrier := LinearEquiv.ofBijective φ hφ_bij
  let ret : P.carrier →ₗ[T] L.carrier := φe.symm.toLinearMap.comp ρ
  have hret_ι : ∀ x : L.carrier, ret (ι x) = x := fun x => by
    change φe.symm (φ x) = x
    exact φe.symm_apply_apply x
  -- Construct a T-linear section of π : P →ₗ[T] M
  have hπ_surj : Function.Surjective π := (ModuleCat.epi_iff_surjective _).mp (pres_shortExact M).epi_g
  have hsec_welldef : ∀ p₁ p₂ : P.carrier, π p₁ = π p₂ →
      p₁ - ι (ret p₁) = p₂ - ι (ret p₂) := by
    intro p₁ p₂ hp
    have hker : p₁ - p₂ ∈ LinearMap.ker π := by
      change π (p₁ - p₂) = 0
      rw [map_sub, hp, sub_self]
    have hret_diff : ι (ret (p₁ - p₂)) = p₁ - p₂ := by
      have := hret_ι ⟨p₁ - p₂, hker⟩
      exact congrArg ι this
    rw [map_sub, map_sub] at hret_diff
    have halg : (p₁ - ι (ret p₁)) - (p₂ - ι (ret p₂)) = (p₁ - p₂) - (ι (ret p₁) - ι (ret p₂)) := by
      abel
    exact sub_eq_zero.mp (by rw [halg, hret_diff, sub_self])
  let sec : M.carrier →ₗ[T] P.carrier :=
    { toFun := fun m => (hπ_surj m).choose - ι (ret (hπ_surj m).choose)
      map_add' := fun m₁ m₂ => by
        set p₁ := (hπ_surj m₁).choose
        set p₂ := (hπ_surj m₂).choose
        have hp12 : π (p₁ + p₂) = m₁ + m₂ := by
          rw [map_add, (hπ_surj m₁).choose_spec, (hπ_surj m₂).choose_spec]
        have heq := hsec_welldef (hπ_surj (m₁ + m₂)).choose (p₁ + p₂)
          ((hπ_surj (m₁ + m₂)).choose_spec.trans hp12.symm)
        rw [heq, map_add, map_add]
        abel
      map_smul' := fun r m => by
        simp only [RingHom.id_apply]
        set p := (hπ_surj m).choose
        have hpm : π (r • p) = r • m := by
          rw [map_smul, (hπ_surj m).choose_spec]
        have heq := hsec_welldef (hπ_surj (r • m)).choose (r • p)
          ((hπ_surj (r • m)).choose_spec.trans hpm.symm)
        rw [heq, map_smul, map_smul, smul_sub] }
  have hπ_sec : ∀ m : M.carrier, π (sec m) = m := fun m => by
    change π ((hπ_surj m).choose - ι (ret (hπ_surj m).choose)) = m
    rw [map_sub, (hπ_surj m).choose_spec]
    have h0 : π (ι (ret (hπ_surj m).choose)) = 0 := (ret (hπ_surj m).choose).2
    rw [h0, sub_zero]
  have hretM : Retract (ModuleCat.of T M.carrier) (ModuleCat.of T P.carrier) :=
    { i := ModuleCat.ofHom sec
      r := ModuleCat.ofHom π
      retract := by
        ext m
        exact hπ_sec m }
  have hP_proj : Projective (ModuleCat.of T P.carrier) :=
    (IsProjective.iff_projective _).mp inferInstance
  exact hretM.projective

/-! ### Part 7: Dimension induction `pd(M) ≤ pd(gr(M))` -/

lemma hasProjectiveDimensionLE_of_grMod (d : ℕ) (M : FiltMod D)
    [HasProjectiveDimensionLE (ModuleCat.of D.G M.GrMod) d] :
    HasProjectiveDimensionLE (ModuleCat.of T M.carrier) d := by
  induction d generalizing M with
  | zero =>
    have hPgr : Projective (ModuleCat.of D.G M.GrMod) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance
    have hP : Projective (ModuleCat.of T M.carrier) :=
      projective_of_projective_grMod M hPgr
    exact projective_iff_hasProjectiveDimensionLT_one.mp hP
  | succ d ih =>
    have hPgr_free : Projective (ModuleCat.of D.G (presFree M).GrMod) :=
      projective_grMod_filtFree D (presIdx M) Sigma.fst
    have hgrSE := pres_gr_shortExact M
    have hKgr : HasProjectiveDimensionLE (ModuleCat.of D.G (presKer M).GrMod) d :=
      (hgrSE.hasProjectiveDimensionLT_X₃_iff d hPgr_free).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of T (presKer M).carrier) d :=
      ih (presKer M)
    have hP_free : Projective (ModuleCat.of T (presFree M).carrier) :=
      (IsProjective.iff_projective _).mp inferInstance
    have hSE := pres_shortExact M
    exact (hSE.hasProjectiveDimensionLT_X₃_iff d hP_free).mpr hK

/-- Trivial exhaustive `ℕ`-filtration on any `T`-module (`layer k = ⊤`). -/
def trivialFiltMod (D : FiltRingData T) (X : Type) [AddCommGroup X] [Module T X] : FiltMod D where
  carrier := X
  addCommGroup := inferInstance
  module := inferInstance
  layer _ := ⊤
  mono _ _ _ := trivial
  smul_mem _ _ := trivial
  exh _ := ⟨0, trivial⟩

/-- Main filtered-to-graded bound for any left `T`-module. -/
lemma projDim_lt_top_of_filt (D : FiltRingData T) (hgd : leftGlobalDim D.G < ⊤)
    (X : Type) [AddCommGroup X] [Module T X] :
    projDim T (ModuleCat.of T X) < ⊤ := by
  rcases (WithTop.ne_top_iff_exists.mp hgd.ne) with ⟨d, hd⟩
  have hgd_le : leftGlobalDim D.G ≤ (d : ℕ∞) := le_of_eq hd.symm
  let M : FiltMod D := trivialFiltMod D X
  have : HasProjectiveDimensionLE (ModuleCat.of D.G M.GrMod) d :=
    hasProjectiveDimensionLE_of_leftGlobalDim_le D.G d hgd_le (ModuleCat.of D.G M.GrMod)
  have hM : HasProjectiveDimensionLE (ModuleCat.of T M.carrier) d :=
    hasProjectiveDimensionLE_of_grMod d M
  have hle : projDim T (ModuleCat.of T X) ≤ (d : ℕ∞) :=
    (hasProjectiveDimensionLE_iff_projDim_le T (ModuleCat.of T X) d).mp hM
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top d)

end FiltMod

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro R _ _ _ hfilt J
  rcases hfilt with ⟨F, G, ringG, A, gradedA, q, _, hmono, hexh, hsurj, hker0, hkerS,
    ⟨h1mem, hq1⟩, hmul, hgd⟩
  let D : OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1.FiltRingData Rᵐᵒᵖ :=
    { F := F
      G := G
      ringG := ringG
      A := A
      gradedA := gradedA
      q := q
      mono := hmono
      exh := hexh
      surj := hsurj
      ker0 := hker0
      kerS := hkerS
      one_mem := h1mem
      q_one := hq1
      mul_mem := fun hx hy => (hmul _ _ ⟨_, hx⟩ ⟨_, hy⟩).choose
      q_mul := fun x y => (hmul _ _ x y).choose_spec }
  exact OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1.FiltMod.projDim_lt_top_of_filt
    D hgd (Rᵐᵒᵖ ⧸ J)
