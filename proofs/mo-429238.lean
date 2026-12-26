import OMAStatements.S_mo_429238
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

namespace MO429238Proof

open OMA.S_mo_429238

lemma exists_apply_ne_zero {ι α : Type*} [Zero α] {f : ι → α} (hf : f ≠ 0) :
    ∃ i : ι, f i ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hf (funext hall)

lemma continuous_mvPoly_eval {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    Continuous (fun v : Fin m → ℂ => MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add R S hR hS =>
    have : (fun v : Fin m → ℂ => MvPolynomial.eval v (R + S)) =
        fun v => MvPolynomial.eval v R + MvPolynomial.eval v S := by funext v; simp
    rw [this]; exact hR.add hS
  | mul_X R i hR =>
    have : (fun v : Fin m → ℂ => MvPolynomial.eval v (R * MvPolynomial.X i)) =
        fun v => MvPolynomial.eval v R * v i := by funext v; simp
    rw [this]; exact hR.mul (continuous_apply i)

lemma c_mul_homog {m d : ℕ} {P Q : MvPolynomial (Fin m) ℂ}
    (hP : P.IsHomogeneous 0) (hQ : Q.IsHomogeneous d) : (P * Q).IsHomogeneous d := by
  simpa using hP.mul hQ

lemma homog_rename_equiv {m d : ℕ} {P : MvPolynomial (Fin m) ℂ}
    (hP : P.IsHomogeneous d) (e : Fin m ≃ Fin m) :
    (MvPolynomial.rename e P).IsHomogeneous d := by
  classical
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a ha => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  have hdeg : (∑ i : Fin m, a i) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
      hP (MvPolynomial.mem_support_iff.mp ha)
  rw [Finsupp.degree_eq_sum, ← Equiv.sum_comp e]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hdeg
  exact Finsupp.mapDomain_apply e.injective a i

lemma eval_bind₁_C {m n : ℕ} (v : Fin m → ℂ)
    (f : Fin n → MvPolynomial (Fin m) ℂ) (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add R S hR hS => simp only [map_add, hR, hS]
  | mul_X R i hR => simp only [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X, hR]

lemma isOpen_proj_of_preimage {n : ℕ} {S : Set (ProjSpace n)}
    (h : IsOpen { u : { v : Fin (n + 1) → ℂ // v ≠ 0 } | Quotient.mk'' u ∈ S }) :
    IsOpen S := h

noncomputable def mkProj {n : ℕ} {K : Type*} [Field K]
    (v : Fin (n + 1) → K) (hv : v ≠ 0) : ProjPoint n K :=
  Quotient.mk'' ⟨v, hv⟩

lemma mkProj_eq_iff {n : ℕ} {K : Type*} [Field K]
    {u w : Fin (n + 1) → K} (hu : u ≠ 0) (hw : w ≠ 0) :
    mkProj u hu = mkProj w hw ↔ ∃ c : Kˣ, (c : K) • u = w :=
  Quotient.eq''

lemma eq_smul_of_quotient_mk_eq {n : ℕ} {K : Type*} [Field K]
    {u w : { v : Fin (n + 1) → K // v ≠ 0 }}
    (h : (Quotient.mk'' u : ProjPoint n K) = Quotient.mk'' w) :
    ∃ c : Kˣ, (c : K) • u.1 = w.1 :=
  Quotient.eq''.mp h

lemma evalAlg_smul_of_isHomogeneous {n d : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous d)
    (c : K) (v : Fin n → K) :
    evalAlg (c • v) P = c ^ d * evalAlg v P := by
  classical
  unfold evalAlg
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (∑ i : Fin n, m i) = d := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,
    hdeg]
  ring

lemma evalAlg_complex {n : ℕ} (v : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    evalAlg v P = MvPolynomial.eval v P := rfl

lemma projVanishes_mkProj_iff {n d : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P.IsHomogeneous d)
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    projVanishes P (mkProj v hv) ↔ evalAlg v P = 0 := by
  constructor
  · intro h
    exact h ⟨v, hv⟩ rfl
  · intro h0 u hu
    obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq hu.symm
    rw [← hc, evalAlg_smul_of_isHomogeneous hP, h0, mul_zero]

lemma projVanishes_quot_iff {n d : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P.IsHomogeneous d)
    (u : { v : Fin (n + 1) → K // v ≠ 0 }) :
    projVanishes P (Quotient.mk'' u) ↔ evalAlg u.1 P = 0 :=
  projVanishes_mkProj_iff hP u.2

lemma isOpen_projNonvanish {n d : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous d) :
    IsOpen { x : ProjSpace n | ¬ projVanishes P x } := by
  refine isOpen_proj_of_preimage ?_
  have hEq : { u : { v : Fin (n + 1) → ℂ // v ≠ 0 } |
      (Quotient.mk'' u : ProjSpace n) ∈ { x : ProjSpace n | ¬ projVanishes P x } } =
      { u : { v : Fin (n + 1) → ℂ // v ≠ 0 } | MvPolynomial.eval u.1 P ≠ 0 } := by
    ext u
    exact not_congr (projVanishes_mkProj_iff hP u.2)
  rw [hEq]
  have hcont : Continuous (fun u : { v : Fin (n + 1) → ℂ // v ≠ 0 } =>
      MvPolynomial.eval u.1 P) :=
    (continuous_mvPoly_eval P).comp continuous_subtype_val
  exact isOpen_ne.preimage hcont

lemma isClosed_of_isProjClosed {n : ℕ} {S : Set (ProjSpace n)} (hS : IsProjClosed S) :
    IsClosed S := by
  obtain ⟨F, hF, rfl⟩ := hS
  have hEq : { x : ProjSpace n | ∀ P ∈ F, projVanishes P x } =
      ⋂ P ∈ (F : Set (MvPolynomial (Fin (n + 1)) ℂ)), { x | projVanishes P x } := by
    ext x
    simp
  rw [hEq]
  refine isClosed_biInter fun P hP => ?_
  obtain ⟨d, hd⟩ := hF P hP
  rw [← isOpen_compl_iff]
  exact isOpen_projNonvanish hd

lemma sum_normSq_pos {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    0 < ∑ l : Fin (n + 1), Complex.normSq (v l) := by
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := exists_apply_ne_zero hv
  exact Finset.sum_pos' (fun l _ => Complex.normSq_nonneg (v l))
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

noncomputable def projRank1Raw {n : ℕ} (u : { v : Fin (n + 1) → ℂ // v ≠ 0 }) :
    Fin (n + 1) → Fin (n + 1) → ℂ :=
  fun i j =>
    u.1 i * star (u.1 j) / ((∑ l : Fin (n + 1), Complex.normSq (u.1 l) : ℝ) : ℂ)

noncomputable def projRank1 {n : ℕ} : ProjSpace n → (Fin (n + 1) → Fin (n + 1) → ℂ) :=
  Quotient.lift projRank1Raw fun u w ⟨c, hc⟩ => by
    funext i j
    simp only [projRank1Raw]
    have hw : ∀ l, w.1 l = (c : ℂ) * u.1 l := fun l => by
      have := congrFun hc l
      simpa [Pi.smul_apply, smul_eq_mul] using this.symm
    simp only [hw, map_mul, ← Finset.mul_sum, Complex.ofReal_mul]
    have hc0 : ((Complex.normSq (c : ℂ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr c.ne_zero).ne'
    have hnum : (c : ℂ) * u.1 i * (star ((c : ℂ) * u.1 j)) =
        ((Complex.normSq (c : ℂ) : ℝ) : ℂ) * (u.1 i * star (u.1 j)) := by
      have hcc : (c : ℂ) * star (c : ℂ) = ((Complex.normSq (c : ℂ) : ℝ) : ℂ) := by
        simpa [Complex.star_def] using (Complex.mul_conj (c : ℂ))
      rw [star_mul]
      calc
        (c : ℂ) * u.1 i * (star (u.1 j) * star (c : ℂ))
            = ((c : ℂ) * star (c : ℂ)) * (u.1 i * star (u.1 j)) := by ring
        _ = ((Complex.normSq (c : ℂ) : ℝ) : ℂ) * (u.1 i * star (u.1 j)) := by rw [hcc]
    rw [hnum, mul_div_mul_left _ _ hc0]

lemma continuous_projRank1 (n : ℕ) : Continuous (projRank1 (n := n)) := by
  refine continuous_coinduced_dom.mpr ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hvi : Continuous (fun u : { v : Fin (n + 1) → ℂ // v ≠ 0 } => u.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hvj : Continuous (fun u : { v : Fin (n + 1) → ℂ // v ≠ 0 } => star (u.1 j)) :=
    continuous_star.comp ((continuous_apply j).comp continuous_subtype_val)
  have hden : Continuous (fun u : { v : Fin (n + 1) → ℂ // v ≠ 0 } =>
      ((∑ l : Fin (n + 1), Complex.normSq (u.1 l) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun l _ =>
        Complex.continuous_normSq.comp ((continuous_apply l).comp continuous_subtype_val))
  exact (hvi.mul hvj).div hden fun u =>
    Complex.ofReal_ne_zero.mpr (sum_normSq_pos u.2).ne'

lemma injective_projRank1 (n : ℕ) : Function.Injective (projRank1 (n := n)) := by
  intro p q hpq
  obtain ⟨u, rfl⟩ := Quotient.exists_rep p
  obtain ⟨w, rfl⟩ := Quotient.exists_rep q
  obtain ⟨j, hwj⟩ : ∃ j, w.1 j ≠ 0 := exists_apply_ne_zero w.2
  have hsu : ((∑ l, Complex.normSq (u.1 l) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sum_normSq_pos u.2).ne'
  have hsw : ((∑ l, Complex.normSq (w.1 l) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sum_normSq_pos w.2).ne'
  have hjj : projRank1Raw u j j = projRank1Raw w j j := congrFun (congrFun hpq j) j
  have hwjj : projRank1Raw w j j ≠ 0 := by
    simp only [projRank1Raw]
    exact div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hsw
  have huj : u.1 j ≠ 0 := by
    intro h0
    apply hwjj
    rw [← hjj]
    simp [projRank1Raw, h0]
  have hsc_ne : (star (u.1 j) / ((∑ l, Complex.normSq (u.1 l) : ℝ) : ℂ)) *
      (((∑ l, Complex.normSq (w.1 l) : ℝ) : ℂ) / star (w.1 j)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (star_ne_zero.mpr huj) hsu)
      (div_ne_zero hsw (star_ne_zero.mpr hwj))
  refine Quotient.sound ⟨Units.mk0 _ hsc_ne, ?_⟩
  funext i
  have hij : projRank1Raw u i j = projRank1Raw w i j := congrFun (congrFun hpq i) j
  simp only [projRank1Raw] at hij
  have hsuj : star (u.1 j) ≠ 0 := star_ne_zero.mpr huj
  have hswj : star (w.1 j) ≠ 0 := star_ne_zero.mpr hwj
  simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  have h1 : u.1 i * star (u.1 j) * ((∑ l, Complex.normSq (w.1 l) : ℝ) : ℂ) =
      w.1 i * star (w.1 j) * ((∑ l, Complex.normSq (u.1 l) : ℝ) : ℂ) :=
    (div_eq_div_iff hsu hsw).mp hij
  field_simp [hsu, hsw, hsuj, hswj]
  linear_combination h1

lemma t2Space_projSpace (n : ℕ) : T2Space (ProjSpace n) :=
  T2Space.of_injective_continuous (injective_projRank1 n) (continuous_projRank1 n)

lemma isCompact_univ_projSpace (n : ℕ) : IsCompact (Set.univ : Set (ProjSpace n)) := by
  let S := Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1
  have hne : ∀ x : S, x.1.ofLp ≠ 0 := by
    intro x h0
    have hx : ‖x.1‖ = 1 := by simp [S]
    have hx0 : x.1 = 0 := by
      ext i
      exact congrFun h0 i
    simp [hx0] at hx
  let f : S → ProjSpace n := fun x => Quotient.mk'' ⟨x.1.ofLp, hne x⟩
  have hf : Continuous f := by
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact (EuclideanSpace.equiv (Fin (n + 1)) ℂ).continuous_toFun.comp continuous_subtype_val
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨u, rfl⟩ := Quotient.exists_rep p
    let y : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 u.1
    have hy : y ≠ 0 := by
      intro h0
      apply u.2
      funext i
      exact congrArg (fun z : EuclideanSpace ℂ (Fin (n + 1)) => z.ofLp i) h0
    have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let z : EuclideanSpace ℂ (Fin (n + 1)) := ((‖y‖ : ℂ)⁻¹) • y
    have hz : z ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, z, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hnorm.le, inv_mul_cancel₀ hnorm.ne']
    refine ⟨⟨z, hz⟩,
      Quotient.sound ⟨Units.mk0 (‖y‖ : ℂ) (Complex.ofReal_ne_zero.mpr hnorm.ne'), ?_⟩⟩
    funext i
    simp [z, y, smul_eq_mul, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hnorm.ne')]
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcomp : IsCompact (Set.range f) := isCompact_range hf
  rwa [hsurj.range_eq] at hcomp

lemma regMor_ext {r N : ℕ} {V : Set (ProjSpace r)} {Y : Set (ProjSpace N)}
    {f₁ f₂ : RegMor V Y} (h : ∀ v : V, f₁.toContinuousMap v = f₂.toContinuousMap v) :
    f₁ = f₂ := by
  cases f₁
  cases f₂
  congr 1
  exact ContinuousMap.ext h

lemma isClosed_singleton_morLiftable {r M N : ℕ} (k : ℕ) (V : Set (ProjSpace r))
    (X : Set (ProjSpace M)) (Y : Set (ProjSpace N)) (q_G : RegMor X Y)
    (f₀ : MorLiftable V X Y q_G) :
    @IsClosed _ (morLiftableTop k V X Y q_G) {f₀} := by
  have : T2Space (ProjSpace N) := t2Space_projSpace N
  let τ : TopologicalSpace (MorLiftable V X Y q_G) := morLiftableTop k V X Y q_G
  rw [← @isOpen_compl_iff _ {f₀} τ]
  refine ⟨{f₀.1}ᶜ, ?_, ?_⟩
  · rw [isOpen_iSup_iff]
    intro D
    let τD : TopologicalSpace { f : RegMor V Y // HasGraphDegreeLE k f D } :=
      TopologicalSpace.induced (fun g => g.1.toContinuousMap) ContinuousMap.compactOpen
    change @IsOpen _ τD { g | g.1 ≠ f₀.1 }
    rw [@isOpen_iff_forall_mem_open _ τD]
    intro g hg
    have hne : ∃ v : V, g.1.toContinuousMap v ≠ f₀.1.toContinuousMap v := by
      by_contra hall
      push Not at hall
      exact hg (regMor_ext hall)
    obtain ⟨v, hv⟩ := hne
    let Uv : Set Y := {f₀.1.toContinuousMap v}ᶜ
    have hopen : IsOpen { h : C(V, Y) | Set.MapsTo h ({v} : Set V) Uv } :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton isOpen_compl_singleton
    refine ⟨{ g' | g'.1.toContinuousMap ∈ { h : C(V, Y) | Set.MapsTo h ({v} : Set V) Uv } },
      ?_, ⟨_, hopen, rfl⟩, ?_⟩
    · intro g' hg' hEq
      have h1 : g'.1.toContinuousMap v ≠ f₀.1.toContinuousMap v := hg' rfl
      exact h1 (by rw [hEq])
    · intro x hx
      rw [hx]
      exact hv
  · ext f
    exact (not_congr Subtype.ext_iff).symm

lemma isClosed_of_finite_morLiftable {r M N : ℕ} (k : ℕ) (V : Set (ProjSpace r))
    (X : Set (ProjSpace M)) (Y : Set (ProjSpace N)) (q_G : RegMor X Y)
    {S : Set (MorLiftable V X Y q_G)} (hS : S.Finite) :
    @IsClosed _ (morLiftableTop k V X Y q_G) S := by
  let : TopologicalSpace (MorLiftable V X Y q_G) := morLiftableTop k V X Y q_G
  have : T1Space (MorLiftable V X Y q_G) :=
    ⟨fun f => isClosed_singleton_morLiftable k V X Y q_G f⟩
  exact hS.isClosed

lemma exists_eval_ne_zero_complex : ∀ {m : ℕ} {P : MvPolynomial (Fin m) ℂ}, P ≠ 0 →
    ∃ v : Fin m → ℂ, MvPolynomial.eval v P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    have hC : ∀ Q : MvPolynomial (Fin 0) ℂ, Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add]; exact congrArg₂ (· + ·) hp hq
      | mul_X _ i _ => exact i.elim0
    replace hC := hC P
    intro h0
    exact hP (by rw [hC, h0, map_zero])
  | m + 1, P, hP => by
    let e := MvPolynomial.finSuccEquiv ℂ m
    have heP : e P ≠ 0 := fun h => hP (e.injective (h.trans (map_zero e).symm))
    let k := (e P).natDegree
    have hck : (e P).coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heP
    obtain ⟨w, hw⟩ := exists_eval_ne_zero_complex hck
    let q : Polynomial ℂ := Polynomial.map (MvPolynomial.eval w) (e P)
    have hq : q ≠ 0 := fun h => hw (by simpa [q] using congrArg (fun r => r.coeff k) h)
    have hnotall : ∃ z : ℂ, q.eval z ≠ 0 := by
      by_contra hall
      push Not at hall
      refine Set.infinite_univ.not_finite (q.roots.toFinset.finite_toSet.subset fun z _ => ?_)
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]
      exact hall z
    obtain ⟨z, hz⟩ := hnotall
    refine ⟨Fin.cons z w, ?_⟩
    simpa [e, q, MvPolynomial.eval_eq_eval_mv_eval'] using hz

lemma exists_nonzero_eval_ne_zero {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} (hP : P ≠ 0) :
    ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ MvPolynomial.eval v P ≠ 0 := by
  have hP' : MvPolynomial.X 0 * P ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero 0) hP
  obtain ⟨v, hv⟩ := exists_eval_ne_zero_complex hP'
  rw [map_mul, MvPolynomial.eval_X] at hv
  refine ⟨v, ?_, right_ne_zero_of_mul hv⟩
  intro h0
  exact left_ne_zero_of_mul hv (by simp [h0])

lemma isProjVariety_of_param {n m : ℕ} {X : Set (ProjSpace n)} (hclosed : IsProjClosed X)
    (param : (Fin (m + 1) → ℂ) → Fin (n + 1) → ℂ)
    (paramPoly : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ)
    (hparam : ∀ (t : Fin (m + 1) → ℂ) (j : Fin (n + 1)),
      param t j = MvPolynomial.eval t (paramPoly j))
    (hne : ∀ {t : Fin (m + 1) → ℂ}, t ≠ 0 → param t ≠ 0)
    (hmem : ∀ (t : Fin (m + 1) → ℂ) (ht : t ≠ 0), mkProj (param t) (hne ht) ∈ X)
    (hsurj : ∀ x ∈ X, ∃ (t : Fin (m + 1) → ℂ) (ht : t ≠ 0), mkProj (param t) (hne ht) = x) :
    IsProjVariety X := by
  have ht0 : (Pi.single 0 (1 : ℂ) : Fin (m + 1) → ℂ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  refine ⟨⟨mkProj (param _) (hne ht0), hmem _ ht0⟩, hclosed, ?_⟩
  intro S₁ S₂ ⟨F₁, hF₁, hS₁⟩ ⟨F₂, hF₂, hS₂⟩ hsub
  subst hS₁; subst hS₂
  by_contra hnot
  rw [not_or, Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨x₁, hx₁, hx₁n⟩, ⟨x₂, hx₂, hx₂n⟩⟩ := hnot
  simp only [Set.mem_ofPred_eq, not_forall] at hx₁n hx₂n
  obtain ⟨P₁, hP₁F, hP₁n⟩ := hx₁n
  obtain ⟨P₂, hP₂F, hP₂n⟩ := hx₂n
  obtain ⟨d₁, hd₁⟩ := hF₁ P₁ hP₁F
  obtain ⟨d₂, hd₂⟩ := hF₂ P₂ hP₂F
  obtain ⟨t₁, ht₁, rfl⟩ := hsurj x₁ hx₁
  obtain ⟨t₂, ht₂, rfl⟩ := hsurj x₂ hx₂
  rw [projVanishes_mkProj_iff hd₁] at hP₁n
  rw [projVanishes_mkProj_iff hd₂] at hP₂n
  let Q₁ : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.bind₁ paramPoly P₁
  let Q₂ : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.bind₁ paramPoly P₂
  have heval : ∀ (P : MvPolynomial (Fin (n + 1)) ℂ) (t : Fin (m + 1) → ℂ),
      MvPolynomial.eval t (MvPolynomial.bind₁ paramPoly P) = MvPolynomial.eval (param t) P := by
    intro P t
    rw [eval_bind₁_C]
    congr 2
    funext j
    exact (hparam t j).symm
  have hQ₁ : Q₁ ≠ 0 := by
    intro h0
    apply hP₁n
    rw [evalAlg_complex, ← heval]
    simp [Q₁, h0]
  have hQ₂ : Q₂ ≠ 0 := by
    intro h0
    apply hP₂n
    rw [evalAlg_complex, ← heval]
    simp [Q₂, h0]
  obtain ⟨t, ht, hQt⟩ := exists_nonzero_eval_ne_zero (mul_ne_zero hQ₁ hQ₂)
  rw [map_mul] at hQt
  have hxt := hsub (hmem t ht)
  rcases hxt with h1 | h2
  · have h0 := (projVanishes_mkProj_iff hd₁ (hne ht)).mp (h1 P₁ hP₁F)
    rw [evalAlg_complex, ← heval] at h0
    exact left_ne_zero_of_mul hQt h0
  · have h0 := (projVanishes_mkProj_iff hd₂ (hne ht)).mp (h2 P₂ hP₂F)
    rw [evalAlg_complex, ← heval] at h0
    exact right_ne_zero_of_mul hQt h0

lemma isProjClosed_univ (n : ℕ) : IsProjClosed (Set.univ : Set (ProjSpace n)) :=
  ⟨∅, by simp, by ext x; simp⟩

lemma isProjClosed_empty (n : ℕ) : IsProjClosed (∅ : Set (ProjSpace n)) := by
  refine ⟨{1}, ?_, ?_⟩
  · intro P hP
    rw [Finset.mem_singleton.mp hP]
    exact ⟨0, MvPolynomial.isHomogeneous_one (Fin (n + 1)) ℂ⟩
  · ext x
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
      false_iff]
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    intro hvan
    have := hvan u rfl
    simp [evalAlg] at this

lemma isProjVariety_univ (n : ℕ) : IsProjVariety (Set.univ : Set (ProjSpace n)) :=
  isProjVariety_of_param (isProjClosed_univ n) id MvPolynomial.X
    (fun t j => by simp) (fun h => h) (fun _ _ => Set.mem_univ _)
    (fun x _ => by obtain ⟨u, rfl⟩ := Quotient.exists_rep x; exact ⟨u.1, u.2, rfl⟩)

def uVar : QuasiProjVar 1 where
  closureSet := Set.univ
  removedSet := ∅
  isVariety := isProjVariety_univ 1
  isClosed_removed := isProjClosed_empty 1
  carrier_nonempty := by
    refine ⟨mkProj ![1, 0] (by intro h; have := congrFun h 0; simp at this), by simp⟩

lemma uVar_carrier : uVar.carrier = Set.univ := Set.sdiff_empty

lemma vec2_ne_zero_left {K : Type*} [Field K] (b : K) : (![(1 : K), b] : Fin 2 → K) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

lemma vec2_ne_zero_right {K : Type*} [Field K] (a : K) : (![a, (1 : K)] : Fin 2 → K) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp at this

lemma isSmoothOfDim_uVar : IsSmoothOfDim 1 uVar.carrier := by
  intro u
  obtain ⟨v, hv⟩ := Quotient.exists_rep u.1
  by_cases hv0 : v.1 0 ≠ 0
  · let a : ℂ := v.1 1 / v.1 0
    let W : Set uVar.carrier :=
      { w | ∀ x : { x : Fin 2 → ℂ // x ≠ 0 }, Quotient.mk'' x = w.1 →
          x.1 0 ≠ 0 ∧ ‖x.1 1 / x.1 0 - a‖ < 1 }
    have hW_iff : ∀ (w : uVar.carrier) (x : { x : Fin 2 → ℂ // x ≠ 0 }),
        Quotient.mk'' x = w.1 → (w ∈ W ↔ x.1 0 ≠ 0 ∧ ‖x.1 1 / x.1 0 - a‖ < 1) := by
      intro w x hx
      refine ⟨fun hw => hw x hx, fun ⟨hx0, hxn⟩ y hy => ?_⟩
      obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (hx.trans hy.symm)
      have hy0 : y.1 0 = (c : ℂ) * x.1 0 := by simpa using (congrFun hc 0).symm
      have hy1 : y.1 1 = (c : ℂ) * x.1 1 := by simpa using (congrFun hc 1).symm
      refine ⟨by rw [hy0]; exact mul_ne_zero c.ne_zero hx0, ?_⟩
      rw [hy0, hy1, mul_div_mul_left _ _ c.ne_zero]
      exact hxn
    have hW_open : IsOpen W := by
      rw [isOpen_induced_iff]
      let W₀ : Set (ProjSpace 1) :=
        { p | ∀ x : { x : Fin 2 → ℂ // x ≠ 0 }, Quotient.mk'' x = p →
            x.1 0 ≠ 0 ∧ ‖x.1 1 / x.1 0 - a‖ < 1 }
      refine ⟨W₀, ?_, rfl⟩
      refine isOpen_proj_of_preimage ?_
      have hEq : { x : { x : Fin 2 → ℂ // x ≠ 0 } | (Quotient.mk'' x : ProjSpace 1) ∈ W₀ } =
          { x | x.1 0 ≠ 0 ∧ ‖x.1 1 / x.1 0 - a‖ < 1 } := by
        ext x
        exact hW_iff ⟨Quotient.mk'' x, by simp [uVar_carrier]⟩ x rfl
      rw [hEq, isOpen_iff_forall_mem_open]
      intro x ⟨hx0, hxn⟩
      have hc0 : Continuous (fun y : { y : Fin 2 → ℂ // y ≠ 0 } => y.1 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      have hc1 : Continuous (fun y : { y : Fin 2 → ℂ // y ≠ 0 } => y.1 1) :=
        (continuous_apply 1).comp continuous_subtype_val
      let U0 : Set { y : Fin 2 → ℂ // y ≠ 0 } := { y | y.1 0 ≠ 0 }
      have hU0 : IsOpen U0 := isOpen_ne.preimage hc0
      have hrat : ContinuousOn (fun y : { y : Fin 2 → ℂ // y ≠ 0 } => ‖y.1 1 / y.1 0 - a‖) U0 :=
        ((hc1.continuousOn.div hc0.continuousOn fun y hy => hy).sub continuousOn_const).norm
      obtain ⟨U1, hU1, hEq1⟩ := continuousOn_iff'.mp hrat (Set.Iio 1) isOpen_Iio
      refine ⟨U1 ∩ U0, fun y hy => ?_, hU1.inter hU0, ?_⟩
      · rw [← hEq1] at hy; exact ⟨hy.2, hy.1⟩
      · rw [← hEq1]; exact ⟨hxn, hx0⟩
    have huW : u ∈ W := (hW_iff u v hv).mpr ⟨hv0, by simp [a]⟩
    let D := { z : Fin 1 → ℂ // ∀ i, ‖z i‖ < 1 }
    let toF : D → W := fun z =>
      ⟨⟨mkProj ![1, a + z.1 0] (vec2_ne_zero_left _), by simp [uVar_carrier]⟩,
        (hW_iff _ ⟨![1, a + z.1 0], vec2_ne_zero_left _⟩ rfl).mpr
          ⟨one_ne_zero, by simpa using z.2 0⟩⟩
    let invRaw : { x : Fin 2 → ℂ // x ≠ 0 } → Fin 1 → ℂ := fun x _ => x.1 1 / x.1 0 - a
    let invLift : ProjSpace 1 → Fin 1 → ℂ := Quotient.lift invRaw fun x y ⟨c, hc⟩ => by
      funext _
      have hy0 : y.1 0 = (c : ℂ) * x.1 0 := by simpa using (congrFun hc 0).symm
      have hy1 : y.1 1 = (c : ℂ) * x.1 1 := by simpa using (congrFun hc 1).symm
      simp only [invRaw, hy0, hy1]
      by_cases hx0 : x.1 0 = 0
      · simp [hx0]
      · rw [mul_div_mul_left _ _ c.ne_zero]
    let invF : W → D := fun w =>
      ⟨invLift w.1.1, fun i => by
        fin_cases i
        obtain ⟨x, hx⟩ := Quotient.exists_rep w.1.1
        have hwx := w.2 x hx
        rw [← hx]
        exact hwx.2⟩
    have hcont_to : Continuous toF := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun j => ?_
      fin_cases j
      · exact continuous_const
      · exact continuous_const.add ((continuous_apply 0).comp continuous_subtype_val)
    have hcont_inv : Continuous invF := by
      refine Continuous.subtype_mk ?_ _
      rw [continuous_iff_continuousAt]
      intro w
      obtain ⟨x, hx⟩ := Quotient.exists_rep w.1.1
      let U0 : Set (ProjSpace 1) := { p | ¬ projVanishes (MvPolynomial.X 0) p }
      have hU0 : IsOpen U0 := isOpen_projNonvanish (MvPolynomial.isHomogeneous_X ℂ 0)
      have hsub : ContinuousOn invLift U0 := by
        rw [continuousOn_open_iff hU0]
        intro T hT
        refine isOpen_proj_of_preimage ?_
        have hcont_raw : ContinuousOn invRaw { y : { y : Fin 2 → ℂ // y ≠ 0 } | y.1 0 ≠ 0 } := by
          refine continuousOn_pi.mpr fun _ => ?_
          exact ((((continuous_apply 1).comp continuous_subtype_val).continuousOn.div
            (((continuous_apply 0).comp continuous_subtype_val).continuousOn)
            fun y hy => hy).sub continuousOn_const)
        obtain ⟨V1, hV1, hEq1⟩ := continuousOn_iff'.mp hcont_raw T hT
        have hpre : { y : { y : Fin 2 → ℂ // y ≠ 0 } |
            (Quotient.mk'' y : ProjSpace 1) ∈ U0 ∩ invLift ⁻¹' T } = V1 ∩ { y | y.1 0 ≠ 0 } := by
          rw [← hEq1]
          ext y
          change (¬ projVanishes (MvPolynomial.X 0) (Quotient.mk'' y) ∧ invRaw y ∈ T) ↔
            (invRaw y ∈ T ∧ y.1 0 ≠ 0)
          rw [and_comm]
          refine and_congr Iff.rfl (not_congr ?_)
          simpa [evalAlg] using projVanishes_quot_iff (MvPolynomial.isHomogeneous_X ℂ 0) y
        rw [hpre]
        exact hV1.inter (isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val))
      have hmem0 : w.1.1 ∈ U0 := fun hvan =>
        (w.2 x hx).1 (by simpa [evalAlg] using hvan x hx)
      have hw_cont : Continuous (fun z : W => z.1.1) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact ContinuousAt.comp (g := invLift) (f := fun z : W => z.1.1)
        (hsub.continuousAt (hU0.mem_nhds hmem0)) hw_cont.continuousAt
    let φ : D ≃ₜ W :=
      { toFun := toF
        invFun := invF
        left_inv := fun z => by
          ext i
          fin_cases i
          change (a + z.1 0) / 1 - a = z.1 0
          ring
        right_inv := fun w => by
          apply Subtype.ext
          apply Subtype.ext
          obtain ⟨x, hx⟩ := Quotient.exists_rep w.1.1
          have hx0 : x.1 0 ≠ 0 := (w.2 x hx).1
          have hinvx : (invF w).1 0 = x.1 1 / x.1 0 - a := by
            change invLift w.1.1 0 = x.1 1 / x.1 0 - a
            rw [← hx]; rfl
          change mkProj ![1, a + (invF w).1 0] _ = w.1.1
          rw [← hx]
          refine Quotient.sound ⟨Units.mk0 (x.1 0) hx0, ?_⟩
          funext j
          fin_cases j
          · simp
          · simp [hinvx, smul_eq_mul, mul_div_cancel₀ _ hx0]
        continuous_toFun := hcont_to
        continuous_invFun := hcont_inv }
    refine ⟨W, φ, hW_open, huW, ?_, ?_⟩
    · intro δ hδ
      refine ⟨fun t => ![1, a + (δ t).1 0], vec2_ne_zero_left _, ?_,
        Filter.Eventually.of_forall fun t => ⟨vec2_ne_zero_left _, rfl⟩⟩
      intro j
      fin_cases j
      · exact differentiableAt_const 1
      · exact (hδ 0).const_add a
    · intro γ ⟨c, hc0, hcd, hcev⟩ i
      fin_cases i
      obtain ⟨hcn0, hγ0⟩ := hcev.self_of_nhds
      have hc00 : c 0 0 ≠ 0 := ((γ 0).2 ⟨c 0, hcn0⟩ hγ0.symm).1
      have hd : DifferentiableAt ℂ (fun t => c t 1 / c t 0 - a) 0 :=
        ((hcd 1).div (hcd 0) hc00).sub_const a
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hcev] with t ⟨hcnt, hγt⟩
      change (invF (γ t)).1 0 = c t 1 / c t 0 - a
      change invLift (γ t).1.1 0 = c t 1 / c t 0 - a
      rw [hγt]
      rfl
  · push Not at hv0
    have hv1 : v.1 1 ≠ 0 := by
      intro hv1
      apply v.2
      funext j
      fin_cases j <;> assumption
    let W : Set uVar.carrier :=
      { w | ∀ x : { x : Fin 2 → ℂ // x ≠ 0 }, Quotient.mk'' x = w.1 →
          x.1 1 ≠ 0 ∧ ‖x.1 0 / x.1 1‖ < 1 }
    have hW_iff : ∀ (w : uVar.carrier) (x : { x : Fin 2 → ℂ // x ≠ 0 }),
        Quotient.mk'' x = w.1 → (w ∈ W ↔ x.1 1 ≠ 0 ∧ ‖x.1 0 / x.1 1‖ < 1) := by
      intro w x hx
      refine ⟨fun hw => hw x hx, fun ⟨hx1, hxn⟩ y hy => ?_⟩
      obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (hx.trans hy.symm)
      have hy0 : y.1 0 = (c : ℂ) * x.1 0 := by simpa using (congrFun hc 0).symm
      have hy1 : y.1 1 = (c : ℂ) * x.1 1 := by simpa using (congrFun hc 1).symm
      refine ⟨by rw [hy1]; exact mul_ne_zero c.ne_zero hx1, ?_⟩
      rw [hy0, hy1, mul_div_mul_left _ _ c.ne_zero]
      exact hxn
    have hW_open : IsOpen W := by
      rw [isOpen_induced_iff]
      let W₀ : Set (ProjSpace 1) :=
        { p | ∀ x : { x : Fin 2 → ℂ // x ≠ 0 }, Quotient.mk'' x = p →
            x.1 1 ≠ 0 ∧ ‖x.1 0 / x.1 1‖ < 1 }
      refine ⟨W₀, ?_, rfl⟩
      refine isOpen_proj_of_preimage ?_
      have hEq : { x : { x : Fin 2 → ℂ // x ≠ 0 } | (Quotient.mk'' x : ProjSpace 1) ∈ W₀ } =
          { x | x.1 1 ≠ 0 ∧ ‖x.1 0 / x.1 1‖ < 1 } := by
        ext x
        exact hW_iff ⟨Quotient.mk'' x, by simp [uVar_carrier]⟩ x rfl
      rw [hEq, isOpen_iff_forall_mem_open]
      intro x ⟨hx1, hxn⟩
      have hc0 : Continuous (fun y : { y : Fin 2 → ℂ // y ≠ 0 } => y.1 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      have hc1 : Continuous (fun y : { y : Fin 2 → ℂ // y ≠ 0 } => y.1 1) :=
        (continuous_apply 1).comp continuous_subtype_val
      let U1 : Set { y : Fin 2 → ℂ // y ≠ 0 } := { y | y.1 1 ≠ 0 }
      have hU1 : IsOpen U1 := isOpen_ne.preimage hc1
      have hrat : ContinuousOn (fun y : { y : Fin 2 → ℂ // y ≠ 0 } => ‖y.1 0 / y.1 1‖) U1 :=
        (hc0.continuousOn.div hc1.continuousOn fun y hy => hy).norm
      obtain ⟨U0, hU0, hEq0⟩ := continuousOn_iff'.mp hrat (Set.Iio 1) isOpen_Iio
      refine ⟨U0 ∩ U1, fun y hy => ?_, hU0.inter hU1, ?_⟩
      · rw [← hEq0] at hy; exact ⟨hy.2, hy.1⟩
      · rw [← hEq0]; exact ⟨hxn, hx1⟩
    have huW : u ∈ W := (hW_iff u v hv).mpr ⟨hv1, by simp [hv0]⟩
    let D := { z : Fin 1 → ℂ // ∀ i, ‖z i‖ < 1 }
    let toF : D → W := fun z =>
      ⟨⟨mkProj ![z.1 0, 1] (vec2_ne_zero_right _), by simp [uVar_carrier]⟩,
        (hW_iff _ ⟨![z.1 0, 1], vec2_ne_zero_right _⟩ rfl).mpr
          ⟨one_ne_zero, by simpa using z.2 0⟩⟩
    let invRaw : { x : Fin 2 → ℂ // x ≠ 0 } → Fin 1 → ℂ := fun x _ => x.1 0 / x.1 1
    let invLift : ProjSpace 1 → Fin 1 → ℂ := Quotient.lift invRaw fun x y ⟨c, hc⟩ => by
      funext _
      have hy0 : y.1 0 = (c : ℂ) * x.1 0 := by simpa using (congrFun hc 0).symm
      have hy1 : y.1 1 = (c : ℂ) * x.1 1 := by simpa using (congrFun hc 1).symm
      simp only [invRaw, hy0, hy1]
      by_cases hx1 : x.1 1 = 0
      · simp [hx1]
      · rw [mul_div_mul_left _ _ c.ne_zero]
    let invF : W → D := fun w =>
      ⟨invLift w.1.1, fun i => by
        fin_cases i
        obtain ⟨x, hx⟩ := Quotient.exists_rep w.1.1
        rw [← hx]
        exact (w.2 x hx).2⟩
    have hcont_to : Continuous toF := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun j => ?_
      fin_cases j
      · exact (continuous_apply (0 : Fin 1)).comp continuous_subtype_val
      · exact continuous_const
    have hcont_inv : Continuous invF := by
      refine Continuous.subtype_mk ?_ _
      rw [continuous_iff_continuousAt]
      intro w
      let U1 : Set (ProjSpace 1) := { p | ¬ projVanishes (MvPolynomial.X 1) p }
      have hU1 : IsOpen U1 := isOpen_projNonvanish (MvPolynomial.isHomogeneous_X ℂ 1)
      have hsub : ContinuousOn invLift U1 := by
        rw [continuousOn_open_iff hU1]
        intro T hT
        refine isOpen_proj_of_preimage ?_
        have hcont_raw : ContinuousOn invRaw { y : { y : Fin 2 → ℂ // y ≠ 0 } | y.1 1 ≠ 0 } := by
          refine continuousOn_pi.mpr fun _ => ?_
          exact (((continuous_apply 0).comp continuous_subtype_val).continuousOn.div
            (((continuous_apply 1).comp continuous_subtype_val).continuousOn) fun y hy => hy)
        obtain ⟨V1, hV1, hEq1⟩ := continuousOn_iff'.mp hcont_raw T hT
        have hpre : { y : { y : Fin 2 → ℂ // y ≠ 0 } |
            (Quotient.mk'' y : ProjSpace 1) ∈ U1 ∩ invLift ⁻¹' T } = V1 ∩ { y | y.1 1 ≠ 0 } := by
          rw [← hEq1]
          ext y
          change (¬ projVanishes (MvPolynomial.X 1) (Quotient.mk'' y) ∧ invRaw y ∈ T) ↔
            (invRaw y ∈ T ∧ y.1 1 ≠ 0)
          rw [and_comm]
          refine and_congr Iff.rfl (not_congr ?_)
          simpa [evalAlg] using projVanishes_quot_iff (MvPolynomial.isHomogeneous_X ℂ 1) y
        rw [hpre]
        exact hV1.inter (isOpen_ne.preimage ((continuous_apply 1).comp continuous_subtype_val))
      have hmem1 : w.1.1 ∈ U1 := by
        intro hvan
        obtain ⟨x, hx⟩ := Quotient.exists_rep w.1.1
        have hx1 := (w.2 x hx).1
        exact hx1 (by simpa [evalAlg] using hvan x hx)
      have hw_cont : Continuous (fun z : W => z.1.1) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact ContinuousAt.comp (g := invLift) (f := fun z : W => z.1.1)
        (hsub.continuousAt (hU1.mem_nhds hmem1)) hw_cont.continuousAt
    let φ : D ≃ₜ W :=
      { toFun := toF
        invFun := invF
        left_inv := fun z => by
          ext i
          fin_cases i
          change z.1 0 / 1 = z.1 0
          ring
        right_inv := fun w => by
          apply Subtype.ext
          apply Subtype.ext
          obtain ⟨x, hx⟩ := Quotient.exists_rep w.1.1
          have hx1 : x.1 1 ≠ 0 := (w.2 x hx).1
          have hinvx : (invF w).1 0 = x.1 0 / x.1 1 := by
            change invLift w.1.1 0 = x.1 0 / x.1 1
            rw [← hx]; rfl
          change mkProj ![(invF w).1 0, 1] _ = w.1.1
          rw [← hx]
          refine Quotient.sound ⟨Units.mk0 (x.1 1) hx1, ?_⟩
          funext j
          fin_cases j
          · simp [hinvx, smul_eq_mul, mul_div_cancel₀ _ hx1]
          · simp
        continuous_toFun := hcont_to
        continuous_invFun := hcont_inv }
    refine ⟨W, φ, hW_open, huW, ?_, ?_⟩
    · intro δ hδ
      refine ⟨fun t => ![(δ t).1 0, 1], vec2_ne_zero_right _, ?_,
        Filter.Eventually.of_forall fun t => ⟨vec2_ne_zero_right _, rfl⟩⟩
      intro j
      fin_cases j
      · exact hδ 0
      · exact differentiableAt_const 1
    · intro γ ⟨c, hc0, hcd, hcev⟩ i
      fin_cases i
      obtain ⟨hcn0, hγ0⟩ := hcev.self_of_nhds
      have hc01 : c 0 1 ≠ 0 := ((γ 0).2 ⟨c 0, hcn0⟩ hγ0.symm).1
      have hd : DifferentiableAt ℂ (fun t => c t 0 / c t 1) 0 := (hcd 0).div (hcd 1) hc01
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hcev] with t ⟨hcnt, hγt⟩
      change invLift (γ t).1.1 0 = c t 0 / c t 1
      rw [hγt]
      rfl

abbrev KField : Type := AlgebraicClosure (RatFunc ℂ)

noncomputable instance instAlgebraCK : Algebra ℂ KField :=
  ((algebraMap (RatFunc ℂ) KField).comp (algebraMap ℂ (RatFunc ℂ))).toAlgebra

lemma algebraMap_CK_apply (c : ℂ) :
    algebraMap ℂ KField c = algebraMap (RatFunc ℂ) KField (algebraMap ℂ (RatFunc ℂ) c) := rfl

noncomputable def xGen : KField :=
  algebraMap (RatFunc ℂ) KField RatFunc.X

noncomputable def etaPt : ProjPoint 1 KField :=
  mkProj ![1, xGen] (vec2_ne_zero_left xGen)

lemma eval_poly_in_xGen_eq_zero {p : Polynomial ℂ}
    (hp : Polynomial.eval₂ (algebraMap ℂ KField) xGen p = 0) : p = 0 := by
  have h1 : ∀ r : Polynomial ℂ, Polynomial.eval₂ (algebraMap ℂ KField) xGen r =
      algebraMap (RatFunc ℂ) KField (algebraMap (Polynomial ℂ) (RatFunc ℂ) r) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.eval₂_add, map_add, ha, hb]
    | monomial n c =>
      simp only [Polynomial.eval₂_monomial, xGen, algebraMap_CK_apply, ← map_pow, ← map_mul]
      congr 1
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X]
      rfl
  rw [h1 p] at hp
  have h2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) p = 0 :=
    (RingHom.injective (algebraMap (RatFunc ℂ) KField)).eq_iff.mp
      (hp.trans (map_zero _).symm)
  exact (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)) (h2.trans (map_zero _).symm)

lemma isGenericPoint_etaPt : IsGenericPoint KField uVar etaPt := by
  intro d P hP
  rw [etaPt, projVanishes_mkProj_iff hP]
  constructor
  · intro h0 v _
    have hP0 : P = 0 := by
      let q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] P
      have hqeval : Polynomial.eval₂ (algebraMap ℂ KField) xGen q = evalAlg ![1, xGen] P := by
        have : ∀ T : MvPolynomial (Fin 2) ℂ,
            Polynomial.eval₂ (algebraMap ℂ KField) xGen
              (MvPolynomial.eval₂ Polynomial.C ![1, Polynomial.X] T) =
              MvPolynomial.eval₂ (algebraMap ℂ KField) ![1, xGen] T := by
          intro T
          induction T using MvPolynomial.induction_on with
          | C c => simp
          | add R S hR hS =>
            simp only [MvPolynomial.eval₂_add, Polynomial.eval₂_add, hR, hS]
          | mul_X R i hR =>
            simp only [MvPolynomial.eval₂_mul, Polynomial.eval₂_mul, hR, MvPolynomial.eval₂_X]
            fin_cases i <;> simp
        exact this P
      have hq0 : q = 0 := eval_poly_in_xGen_eq_zero (hqeval.trans h0)
      by_contra hne
      obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hne
      have hcoeff : q.coeff (m₀ 1) = P.coeff m₀ := by
        classical
        simp only [q, MvPolynomial.eval₂_eq']
        rw [Polynomial.finsetSum_coeff]
        have hterm : ∀ m ∈ P.support,
            (Polynomial.C (P.coeff m) * ∏ i : Fin 2, (![(1 : Polynomial ℂ), Polynomial.X] i) ^ m i)
              = Polynomial.monomial (m 1) (P.coeff m) := by
          intro m _
          rw [Fin.prod_univ_two]
          simp [← Polynomial.C_mul_X_pow_eq_monomial]
        rw [Finset.sum_congr rfl fun m hm => by rw [hterm m hm, Polynomial.coeff_monomial]]
        rw [Finset.sum_eq_single m₀]
        · simp
        · intro m hm hne'
          simp only [ite_eq_right_iff]
          intro heq1
          exfalso
          apply hne'
          have hd1 : m 0 + m 1 = d := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
              hP (MvPolynomial.mem_support_iff.mp hm)
          have hd0 : m₀ 0 + m₀ 1 = d := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
              hP (MvPolynomial.mem_support_iff.mp hm₀)
          have heq0 : m 0 = m₀ 0 := by omega
          ext i
          fin_cases i
          · exact heq0
          · exact heq1
        · intro hnot
          exact absurd hm₀ hnot
      rw [hq0, Polynomial.coeff_zero] at hcoeff
      exact (MvPolynomial.mem_support_iff.mp hm₀) hcoeff.symm
    intro u _
    simp [hP0, evalAlg]
  · intro hall
    have hP0 : P = 0 := by
      by_contra hne
      obtain ⟨v, hv, hPv⟩ := exists_nonzero_eval_ne_zero hne
      have hvan := hall (mkProj v hv) (by simp [uVar_carrier]) ⟨v, hv⟩ rfl
      exact hPv hvan
    simp [hP0, evalAlg]

lemma isAlgClosureOfFuncField_etaPt : IsAlgClosureOfFuncField KField uVar etaPt := by
  refine ⟨isGenericPoint_etaPt, ?_⟩
  let F := funcFieldSubfield KField etaPt
  have hC : ∀ c : ℂ, algebraMap ℂ KField c ∈ F := fun c =>
    Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hX : xGen ∈ F := by
    refine Subfield.subset_closure (Or.inr ?_)
    exact ⟨⟨![1, xGen], vec2_ne_zero_left xGen⟩, 1, 0, rfl, one_ne_zero, by simp⟩
  have hPoly : ∀ p : Polynomial ℂ,
      algebraMap (RatFunc ℂ) KField (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) ∈ F := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add]
      exact F.add_mem hp hq
    | monomial n c =>
      have hCeq : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) =
          algebraMap ℂ (RatFunc ℂ) c := rfl
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        RatFunc.algebraMap_X, hCeq, ← algebraMap_CK_apply]
      exact F.mul_mem (hC c) (F.pow_mem hX n)
  have hRat : ∀ r : RatFunc ℂ, algebraMap (RatFunc ℂ) KField r ∈ F := by
    intro r
    rw [← RatFunc.num_div_denom r, map_div₀]
    exact F.div_mem (hPoly r.num) (hPoly r.denom)
  let φ : RatFunc ℂ →+* F := (algebraMap (RatFunc ℂ) KField).codRestrict F.toSubring hRat
  have hφ_inj : Function.Injective φ := fun a b hab =>
    (RingHom.injective (algebraMap (RatFunc ℂ) KField)) (congrArg Subtype.val hab)
  intro y
  obtain ⟨q, hq_ne, hq_ev⟩ := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc ℂ) y
  refine ⟨q.map φ, Polynomial.map_ne_zero_iff hφ_inj |>.mpr hq_ne, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hq_ev

noncomputable def segrePoly : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

lemma isHomogeneous_segrePoly : segrePoly.IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 3)).sub
    ((MvPolynomial.isHomogeneous_X ℂ 1).mul (MvPolynomial.isHomogeneous_X ℂ 2))

def xSet : Set (ProjSpace 3) := { p | projVanishes segrePoly p }

abbrev ySet : Set (ProjSpace 2) := Set.univ

lemma mkProj_mem_xSet_iff {w : Fin 4 → ℂ} (hw : w ≠ 0) :
    mkProj w hw ∈ xSet ↔ w 0 * w 3 - w 1 * w 2 = 0 := by
  change projVanishes segrePoly (mkProj w hw) ↔ _
  rw [projVanishes_mkProj_iff isHomogeneous_segrePoly, evalAlg_complex]
  simp [segrePoly]

lemma isProjClosed_xSet : IsProjClosed xSet :=
  ⟨{segrePoly}, fun P hP => ⟨2, Finset.mem_singleton.mp hP ▸ isHomogeneous_segrePoly⟩, by
    ext p; simp [xSet]⟩

lemma isProjVariety_xSet : IsProjVariety xSet := by
  have hv00 : (![(1 : ℂ), 0, 0, 0] : Fin 4 → ℂ) ≠ 0 := fun h =>
    one_ne_zero (congrFun h 0)
  refine ⟨⟨mkProj ![1, 0, 0, 0] hv00,
    (mkProj_mem_xSet_iff hv00).mpr (show (1 : ℂ) * 0 - 0 * 0 = 0 by norm_num)⟩,
    isProjClosed_xSet, ?_⟩
  intro S₁ S₂ ⟨F₁, hF₁, hS₁⟩ ⟨F₂, hF₂, hS₂⟩ hsub
  subst hS₁; subst hS₂
  by_contra hnot
  rw [not_or, Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨x₁, hx₁, hx₁n⟩, ⟨x₂, hx₂, hx₂n⟩⟩ := hnot
  simp only [Set.mem_ofPred_eq, not_forall] at hx₁n hx₂n
  obtain ⟨P₁, hP₁F, hP₁n⟩ := hx₁n
  obtain ⟨P₂, hP₂F, hP₂n⟩ := hx₂n
  obtain ⟨d₁, hd₁⟩ := hF₁ P₁ hP₁F
  obtain ⟨d₂, hd₂⟩ := hF₂ P₂ hP₂F
  let seg : (Fin 4 → ℂ) → Fin 4 → ℂ := fun t =>
    ![t 0 * t 2, t 0 * t 3, t 1 * t 2, t 1 * t 3]
  let segP : Fin 4 → MvPolynomial (Fin 4) ℂ :=
    ![MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 0 * MvPolynomial.X 3,
      MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 3]
  have hseg_surj : ∀ x ∈ xSet, ∃ t : Fin 4 → ℂ, seg t ≠ 0 ∧
      ∃ hne : seg t ≠ 0, mkProj (seg t) hne = x := by
    intro x hx
    obtain ⟨w, rfl⟩ := Quotient.exists_rep x
    have hrel : w.1 0 * w.1 3 = w.1 1 * w.1 2 :=
      sub_eq_zero.mp ((mkProj_mem_xSet_iff w.2).mp hx)
    by_cases hw0 : w.1 0 ≠ 0
    · let t : Fin 4 → ℂ := ![w.1 0, w.1 2, 1, w.1 1 / w.1 0]
      have hst : seg t = w.1 := by
        funext j
        fin_cases j
        · simp [seg, t]
        · simp [seg, t, mul_div_cancel₀ _ hw0]
        · simp [seg, t]
        · show w.1 2 * (w.1 1 / w.1 0) = w.1 3
          rw [mul_div_assoc', mul_comm (w.1 2), ← hrel, mul_div_cancel_left₀ _ hw0]
      exact ⟨t, hst.symm ▸ w.2, hst.symm ▸ w.2, by exact congrArg Quotient.mk'' (Subtype.ext hst)⟩
    · push Not at hw0
      rw [hw0, zero_mul] at hrel
      rcases mul_eq_zero.mp hrel.symm with hw1 | hw2
      · let t : Fin 4 → ℂ := ![0, 1, w.1 2, w.1 3]
        have hst : seg t = w.1 := by
          funext j
          fin_cases j <;> simp [seg, t, hw0, hw1]
        exact ⟨t, hst.symm ▸ w.2, hst.symm ▸ w.2, by exact congrArg Quotient.mk'' (Subtype.ext hst)⟩
      · let t : Fin 4 → ℂ := ![w.1 1, w.1 3, 0, 1]
        have hst : seg t = w.1 := by
          funext j
          fin_cases j <;> simp [seg, t, hw0, hw2]
        exact ⟨t, hst.symm ▸ w.2, hst.symm ▸ w.2, by exact congrArg Quotient.mk'' (Subtype.ext hst)⟩
  have hev : ∀ (P : MvPolynomial (Fin 4) ℂ) (t : Fin 4 → ℂ),
      MvPolynomial.eval t (MvPolynomial.bind₁ segP P) = MvPolynomial.eval (seg t) P := by
    intro P t
    rw [eval_bind₁_C]
    congr 2
    funext j
    fin_cases j <;> simp [seg, segP]
  have hQ1 : MvPolynomial.bind₁ segP P₁ ≠ 0 := by
    obtain ⟨t₁, _, hne₁, rfl⟩ := hseg_surj x₁ hx₁
    rw [projVanishes_mkProj_iff hd₁, evalAlg_complex, ← hev] at hP₁n
    intro h0
    simp [h0] at hP₁n
  have hQ2 : MvPolynomial.bind₁ segP P₂ ≠ 0 := by
    obtain ⟨t₂, _, hne₂, rfl⟩ := hseg_surj x₂ hx₂
    rw [projVanishes_mkProj_iff hd₂, evalAlg_complex, ← hev] at hP₂n
    intro h0
    simp [h0] at hP₂n
  have hprod : MvPolynomial.X 0 * MvPolynomial.X 2 *
      MvPolynomial.bind₁ segP P₁ * MvPolynomial.bind₁ segP P₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 2))
      hQ1) hQ2
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_complex hprod
  simp only [map_mul, MvPolynomial.eval_X, hev] at ht
  have ht1 : MvPolynomial.eval (seg t) P₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
  have ht2 : MvPolynomial.eval (seg t) P₂ ≠ 0 := right_ne_zero_of_mul ht
  have ht02 : t 0 * t 2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
  have hst : seg t ≠ 0 := fun h0 => ht02 (by simpa [seg] using congrFun h0 0)
  have hmem : mkProj (seg t) hst ∈ xSet := (mkProj_mem_xSet_iff hst).mpr (by simp [seg]; ring)
  rcases hsub hmem with h1 | h2
  · exact ht1 ((projVanishes_mkProj_iff hd₁ hst).mp (h1 P₁ hP₁F))
  · exact ht2 ((projVanishes_mkProj_iff hd₂ hst).mp (h2 P₂ hP₂F))

lemma mkGlobalRegMor {r N : ℕ} {V : Set (ProjSpace r)} {Y : Set (ProjSpace N)}
    (d : ℕ) (P : Fin (N + 1) → MvPolynomial (Fin (r + 1)) ℂ)
    (hP : ∀ j, (P j).IsHomogeneous d)
    (hne : ∀ (w : V) (u : { u : Fin (r + 1) → ℂ // u ≠ 0 }),
      Quotient.mk'' u = w.1 → (fun j => MvPolynomial.eval u.1 (P j)) ≠ 0)
    (hmem : ∀ (w : V) (u : { u : Fin (r + 1) → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1),
      mkProj (fun j => MvPolynomial.eval u.1 (P j)) (hne w u hu) ∈ Y) :
    ∃ f : RegMor V Y, IsLocalHomogRep f.toContinuousMap d 0 1 P := by
  let Uraw : Set { u : Fin (r + 1) → ℂ // u ≠ 0 } :=
    { u | (fun j => MvPolynomial.eval u.1 (P j)) ≠ 0 }
  have hfun_eq : ∀ (w : V) (u₁ u₂ : { u : Fin (r + 1) → ℂ // u ≠ 0 })
      (h₁ : Quotient.mk'' u₁ = w.1) (h₂ : Quotient.mk'' u₂ = w.1),
      mkProj (fun j => MvPolynomial.eval u₁.1 (P j)) (hne w u₁ h₁) =
        mkProj (fun j => MvPolynomial.eval u₂.1 (P j)) (hne w u₂ h₂) := by
    intro w u₁ u₂ h₁ h₂
    obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (h₁.trans h₂.symm)
    refine Quotient.sound ⟨c ^ d, ?_⟩
    funext j
    have h := evalAlg_smul_of_isHomogeneous (hP j) (c : ℂ) u₁.1
    rw [hc, evalAlg_complex, evalAlg_complex] at h
    simpa [Pi.smul_apply, smul_eq_mul, Units.val_pow_eq_pow_val] using h.symm
  let toF : V → Y := fun w =>
    ⟨mkProj (fun j => MvPolynomial.eval (Quotient.out w.1).1 (P j))
        (hne w _ (Quotient.out_eq' w.1)),
      hmem w _ (Quotient.out_eq' w.1)⟩
  have htoF : ∀ (w : V) (u : { u : Fin (r + 1) → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1),
      (toF w).1 = mkProj (fun j => MvPolynomial.eval u.1 (P j)) (hne w u hu) :=
    fun w u hu => hfun_eq w _ u (Quotient.out_eq' w.1) hu
  have hUopen : IsOpen { p : ProjSpace r |
      ∃ j : Fin (N + 1), ¬ projVanishes (P j) p } := by
    have hEq : { p : ProjSpace r | ∃ j, ¬ projVanishes (P j) p } =
        ⋃ j : Fin (N + 1), { p | ¬ projVanishes (P j) p } := by
      ext p; simp
    rw [hEq]
    exact isOpen_iUnion fun j => isOpen_projNonvanish (hP j)
  have hcont : Continuous toF := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_def]
    intro T hT
    let U0 : Set (ProjSpace r) := { p | ∃ j, ¬ projVanishes (P j) p }
    have hsub : V ⊆ U0 := by
      intro p hp
      obtain ⟨u, hu⟩ := Quotient.exists_rep p
      have hn := hne ⟨p, hp⟩ u hu
      obtain ⟨j, hj⟩ := exists_apply_ne_zero hn
      exact ⟨j, fun hvan => hj (hvan u hu)⟩
    let S0 : Set (ProjSpace r) :=
      { p | p ∈ U0 ∧ ∀ (u : { u : Fin (r + 1) → ℂ // u ≠ 0 })
          (hnu : (fun j => MvPolynomial.eval u.1 (P j)) ≠ 0),
          Quotient.mk'' u = p → mkProj _ hnu ∈ T }
    have hS0 : IsOpen S0 := by
      refine isOpen_proj_of_preimage ?_
      have hcontP : Continuous (fun u : { u : Fin (r + 1) → ℂ // u ≠ 0 } =>
          fun j => MvPolynomial.eval u.1 (P j)) :=
        continuous_pi fun j => (continuous_mvPoly_eval (P j)).comp continuous_subtype_val
      have hopenT :
          IsOpen { v : { v : Fin (N + 1) → ℂ // v ≠ 0 } | (Quotient.mk'' v : ProjSpace N) ∈ T } :=
        hT
      obtain ⟨W1, hW1, hW1eq⟩ := isOpen_induced_iff.mp hopenT
      have hpre : { u : { u : Fin (r + 1) → ℂ // u ≠ 0 } | (Quotient.mk'' u : ProjSpace r) ∈ S0 } =
          Uraw ∩ (fun u : { u : Fin (r + 1) → ℂ // u ≠ 0 } =>
            fun j => MvPolynomial.eval u.1 (P j)) ⁻¹' W1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S0, U0, Uraw]
        constructor
        · intro ⟨⟨j, hj⟩, hall⟩
          have hnu : (fun j => MvPolynomial.eval u.1 (P j)) ≠ 0 := by
            intro h0
            apply hj
            rw [projVanishes_quot_iff (hP j) u]
            exact congrFun h0 j
          have hmemT : (⟨fun j => MvPolynomial.eval u.1 (P j), hnu⟩ :
              { v : Fin (N + 1) → ℂ // v ≠ 0 }) ∈
              { v | Quotient.mk'' v ∈ T } := hall u hnu rfl
          rw [← hW1eq] at hmemT
          exact ⟨hnu, hmemT⟩
        · intro ⟨hnu, hmemW⟩
          obtain ⟨j, hj⟩ := exists_apply_ne_zero hnu
          refine ⟨⟨j, fun hvan => hj (hvan u rfl)⟩, fun u' hnu' hu' => ?_⟩
          have hmemT : (⟨fun j => MvPolynomial.eval u.1 (P j), hnu⟩ :
              { v : Fin (N + 1) → ℂ // v ≠ 0 }) ∈
              { v | Quotient.mk'' v ∈ T } := by
            rw [← hW1eq]
            exact hmemW
          obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq hu'.symm
          have heq : mkProj (fun j => MvPolynomial.eval u'.1 (P j)) hnu' =
              mkProj (fun j => MvPolynomial.eval u.1 (P j)) hnu := by
            refine Quotient.sound ⟨(c ^ d)⁻¹, ?_⟩
            funext l
            have h := evalAlg_smul_of_isHomogeneous (hP l) (c : ℂ) u.1
            rw [hc, evalAlg_complex, evalAlg_complex] at h
            change ((c ^ d)⁻¹ : ℂˣ) * MvPolynomial.eval u'.1 (P l) = MvPolynomial.eval u.1 (P l)
            rw [h, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
              inv_mul_cancel_left₀ (pow_ne_zero d c.ne_zero)]
          rw [heq]
          exact hmemT
      rw [hpre]
      exact (isOpen_ne.preimage hcontP).inter (hW1.preimage hcontP)
    rw [isOpen_induced_iff]
    refine ⟨S0, hS0, ?_⟩
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S0]
    constructor
    · intro ⟨_, hall⟩
      obtain ⟨u, hu⟩ := Quotient.exists_rep w.1
      change (toF w).1 ∈ T
      rw [htoF w u hu]
      exact hall u (hne w u hu) hu
    · intro hwT
      change (toF w).1 ∈ T at hwT
      refine ⟨hsub w.2, fun u hnu hu => ?_⟩
      rw [htoF w u hu] at hwT
      exact hwT
  have hrep : IsLocalHomogRep (⟨toF, hcont⟩ : C(V, Y)) d 0 1 P :=
    ⟨MvPolynomial.isHomogeneous_one _ _, hP, fun w u hu _ => ⟨hne w u hu, htoF w u hu⟩⟩
  refine ⟨⟨⟨toF, hcont⟩, fun v => ⟨d, 0, 1, P, ?_, hrep⟩⟩, hrep⟩
  intro hvan
  obtain ⟨u, hu⟩ := Quotient.exists_rep v.1
  have := hvan u hu
  simp [evalAlg] at this

abbrev GGrp : Type := Multiplicative (ZMod 2)

def swapIdx : Fin 4 ≃ Fin 4 where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

lemma swapIdx_self (i : Fin 4) : swapIdx (swapIdx i) = i := swapIdx.left_inv i

noncomputable def swapPoly : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  fun j => MvPolynomial.X (swapIdx j)

lemma swap_hne (w : xSet) (u : { u : Fin 4 → ℂ // u ≠ 0 }) (_ : Quotient.mk'' u = w.1) :
    (fun j => MvPolynomial.eval u.1 (swapPoly j)) ≠ 0 := by
  intro h0
  apply u.2
  funext j
  have h1 : u.1 (swapIdx (swapIdx j)) = 0 := by simpa [swapPoly] using congrFun h0 (swapIdx j)
  rwa [swapIdx_self] at h1

lemma swap_hmem (w : xSet) (u : { u : Fin 4 → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1) :
    mkProj (fun j => MvPolynomial.eval u.1 (swapPoly j)) (swap_hne w u hu) ∈ xSet := by
  rw [mkProj_mem_xSet_iff]
  have hw : u.1 0 * u.1 3 - u.1 1 * u.1 2 = 0 := by
    have h := w.2
    rw [← hu] at h
    exact (mkProj_mem_xSet_iff u.2).mp h
  simp only [swapPoly, MvPolynomial.eval_X, swapIdx, Equiv.coe_fn_mk, Matrix.cons_val]
  linear_combination hw

noncomputable def swapMor : RegMor xSet xSet :=
  (mkGlobalRegMor 1 swapPoly (fun j => MvPolynomial.isHomogeneous_X ℂ (swapIdx j))
    swap_hne swap_hmem).choose

lemma swapMor_spec (w : xSet) (u : { u : Fin 4 → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1) :
    (swapMor.toContinuousMap w).1 =
      mkProj (fun j => u.1 (swapIdx j)) (by simpa [swapPoly] using swap_hne w u hu) := by
  have hrep := (mkGlobalRegMor 1 swapPoly (fun j => MvPolynomial.isHomogeneous_X ℂ (swapIdx j))
    swap_hne swap_hmem).choose_spec
  obtain ⟨hne', heq⟩ := hrep.2.2 w u hu (by simp)
  exact heq.trans (congrArg Quotient.mk'' (Subtype.ext (funext fun j => by simp [swapPoly])))

lemma swapMor_invol (x : xSet) : swapMor.toContinuousMap (swapMor.toContinuousMap x) = x := by
  apply Subtype.ext
  obtain ⟨u, hu⟩ := Quotient.exists_rep x.1
  have h1 := swapMor_spec x u hu
  have h2 := swapMor_spec (swapMor.toContinuousMap x)
    ⟨fun j => u.1 (swapIdx j), by simpa [swapPoly] using swap_hne x u hu⟩ h1.symm
  rw [h2, ← hu]
  refine congrArg Quotient.mk'' (Subtype.ext ?_)
  funext j
  exact congrArg u.1 (swapIdx_self j)

noncomputable instance instMulActionGX : MulAction GGrp xSet where
  smul g x := if Multiplicative.toAdd g = 0 then x else swapMor.toContinuousMap x
  one_smul x := if_pos rfl
  mul_smul g₁ g₂ x := by
    show (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then x
        else swapMor.toContinuousMap x) =
      (if Multiplicative.toAdd g₁ = 0 then
        (if Multiplicative.toAdd g₂ = 0 then x else swapMor.toContinuousMap x)
       else swapMor.toContinuousMap
        (if Multiplicative.toAdd g₂ = 0 then x else swapMor.toContinuousMap x))
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by
      intro c; fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := CharP.cast_eq_zero (ZMod 2) 2
    have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
    rcases hcases (Multiplicative.toAdd g₁) with h1 | h1 <;>
      rcases hcases (Multiplicative.toAdd g₂) with h2 | h2 <;>
      simp [h1, h2, h10, h11, swapMor_invol]

noncomputable def qGPoly : Fin 3 → MvPolynomial (Fin 4) ℂ :=
  ![MvPolynomial.X 0, -(MvPolynomial.X 1 + MvPolynomial.X 2), MvPolynomial.X 3]

lemma qGPoly_homog (j : Fin 3) : (qGPoly j).IsHomogeneous 1 := by
  fin_cases j
  · exact MvPolynomial.isHomogeneous_X ℂ 0
  · exact ((MvPolynomial.isHomogeneous_X ℂ 1).add (MvPolynomial.isHomogeneous_X ℂ 2)).neg
  · exact MvPolynomial.isHomogeneous_X ℂ 3

lemma qG_vec_ne_zero {u : Fin 4 → ℂ} (hu : u ≠ 0) (hrel : u 0 * u 3 - u 1 * u 2 = 0) :
    (![u 0, -(u 1 + u 2), u 3] : Fin 3 → ℂ) ≠ 0 := by
  intro h0
  have h00 : u 0 = 0 := by simpa using congrFun h0 0
  have h01 : -(u 1 + u 2) = 0 := by simpa using congrFun h0 1
  have h02 : u 3 = 0 := by simpa using congrFun h0 2
  have hu2 : u 2 = -u 1 := by linear_combination -h01
  have hu1sq : u 1 ^ 2 = 0 := by
    rw [h00, h02, hu2] at hrel
    linear_combination hrel
  have hu1 : u 1 = 0 := eq_zero_of_pow_eq_zero hu1sq
  apply hu
  funext j
  fin_cases j <;> simp [h00, hu1, hu2, h02]

lemma qG_hne (w : xSet) (u : { u : Fin 4 → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1) :
    (fun j => MvPolynomial.eval u.1 (qGPoly j)) ≠ 0 := by
  have hrel : u.1 0 * u.1 3 - u.1 1 * u.1 2 = 0 := by
    have h := w.2; rw [← hu] at h; exact (mkProj_mem_xSet_iff u.2).mp h
  have hEq : (fun j => MvPolynomial.eval u.1 (qGPoly j)) = ![u.1 0, -(u.1 1 + u.1 2), u.1 3] := by
    funext j; fin_cases j <;> simp [qGPoly]
  rw [hEq]
  exact qG_vec_ne_zero u.2 hrel

noncomputable def qGMor : RegMor xSet ySet :=
  (mkGlobalRegMor 1 qGPoly qGPoly_homog qG_hne (fun _ _ _ => Set.mem_univ _)).choose

lemma qGMor_spec (w : xSet) (u : { u : Fin 4 → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1) :
    ∃ hne : (![u.1 0, -(u.1 1 + u.1 2), u.1 3] : Fin 3 → ℂ) ≠ 0,
      (qGMor.toContinuousMap w).1 = mkProj ![u.1 0, -(u.1 1 + u.1 2), u.1 3] hne := by
  have hrep := (mkGlobalRegMor 1 qGPoly qGPoly_homog qG_hne
    (fun _ _ _ => Set.mem_univ _)).choose_spec
  obtain ⟨hne', heq⟩ := hrep.2.2 w u hu (by simp)
  have hEq : (fun j => MvPolynomial.eval u.1 (qGPoly j)) = ![u.1 0, -(u.1 1 + u.1 2), u.1 3] := by
    funext j; fin_cases j <;> simp [qGPoly]
  exact ⟨hEq ▸ hne', heq.trans (congrArg Quotient.mk'' (Subtype.ext hEq))⟩

noncomputable def powerSumPoly : ℕ → MvPolynomial (Fin 3) ℂ
  | 0 => MvPolynomial.C 2
  | 1 => -MvPolynomial.X 1
  | m + 2 => -MvPolynomial.X 1 * powerSumPoly (m + 1) -
      MvPolynomial.X 0 * MvPolynomial.X 2 * powerSumPoly m

lemma powerSumPoly_spec : ∀ m : ℕ,
    (powerSumPoly m).IsHomogeneous m ∧
    ∀ w : Fin 4 → ℂ, w 0 * w 3 - w 1 * w 2 = 0 →
      MvPolynomial.eval ![w 0, -(w 1 + w 2), w 3] (powerSumPoly m) = w 1 ^ m + w 2 ^ m
  | 0 => ⟨MvPolynomial.isHomogeneous_C _ _, fun w _ => by simp [powerSumPoly]; norm_num⟩
  | 1 => ⟨(MvPolynomial.isHomogeneous_X ℂ 1).neg, fun w _ => by simp [powerSumPoly]⟩
  | m + 2 => by
    obtain ⟨hh1, he1⟩ := powerSumPoly_spec (m + 1)
    obtain ⟨hh0, he0⟩ := powerSumPoly_spec m
    refine ⟨?_, fun w hw => ?_⟩
    · have h1 : (-MvPolynomial.X 1 * powerSumPoly (m + 1)).IsHomogeneous (m + 2) := by
        simpa [add_comm 1 (m + 1)] using (MvPolynomial.isHomogeneous_X ℂ 1).neg.mul hh1
      have h2 : (MvPolynomial.X 0 * MvPolynomial.X 2 * powerSumPoly m).IsHomogeneous (m + 2) := by
        simpa [add_comm 2 m] using
          ((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 2)).mul hh0
      exact h1.sub h2
    · have hprod : w 0 * w 3 = w 1 * w 2 := sub_eq_zero.mp hw
      simp only [powerSumPoly, map_sub, map_mul, map_neg, MvPolynomial.eval_X, Matrix.cons_val,
        he1 w hw, he0 w hw, hprod]
      ring

lemma symm_homog_descend {d : ℕ} {R : MvPolynomial (Fin 4) ℂ} (hR : R.IsHomogeneous d)
    (hsym : MvPolynomial.rename swapIdx R = R) :
    ∃ Rbar : MvPolynomial (Fin 3) ℂ, Rbar.IsHomogeneous d ∧
      ∀ w : Fin 4 → ℂ, w 0 * w 3 - w 1 * w 2 = 0 →
        MvPolynomial.eval ![w 0, -(w 1 + w 2), w 3] Rbar = MvPolynomial.eval w R := by
  classical
  let termBar : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 3) ℂ := fun m =>
    let q := min (m 1) (m 2)
    let r := max (m 1) (m 2) - q
    MvPolynomial.C (R.coeff m * (2⁻¹ : ℂ)) *
      MvPolynomial.X 0 ^ (m 0 + q) * MvPolynomial.X 2 ^ (m 3 + q) * powerSumPoly r
  refine ⟨∑ m ∈ R.support, termBar m, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
    have hdeg : m 0 + m 1 + m 2 + m 3 = d := by
      have := hR (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, add_assoc] using this
    let q := min (m 1) (m 2)
    let r := max (m 1) (m 2) - q
    have hC : (MvPolynomial.C (R.coeff m * (2⁻¹ : ℂ)) :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
    have h0 : (MvPolynomial.X 0 ^ (m 0 + q) : MvPolynomial (Fin 3) ℂ).IsHomogeneous (m 0 + q) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow (m 0 + q)
    have h2 : (MvPolynomial.X 2 ^ (m 3 + q) : MvPolynomial (Fin 3) ℂ).IsHomogeneous (m 3 + q) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow (m 3 + q)
    have hr : (powerSumPoly r).IsHomogeneous r := (powerSumPoly_spec r).1
    have htot : 0 + (m 0 + q) + (m 3 + q) + r = d := by omega
    rw [← htot]
    exact ((hC.mul h0).mul h2).mul hr
  · intro w hw
    have hprod : w 0 * w 3 = w 1 * w 2 := sub_eq_zero.mp hw
    have h2eval : 2 * MvPolynomial.eval w R =
        MvPolynomial.eval w R + MvPolynomial.eval w (MvPolynomial.rename swapIdx R) := by
      rw [hsym]; ring
    have hev_term : ∀ m : Fin 4 →₀ ℕ,
        MvPolynomial.eval ![w 0, -(w 1 + w 2), w 3] (termBar m) =
          R.coeff m * (2⁻¹ : ℂ) *
            (w 0 ^ m 0 * w 3 ^ m 3 * (w 1 ^ m 1 * w 2 ^ m 2 + w 1 ^ m 2 * w 2 ^ m 1)) := by
      intro m
      let q := min (m 1) (m 2)
      let r := max (m 1) (m 2) - q
      have hpow : w 0 ^ (m 0 + q) * w 3 ^ (m 3 + q) =
          w 0 ^ m 0 * w 3 ^ m 3 * (w 1 * w 2) ^ q := by
        rw [pow_add, pow_add, ← hprod, mul_pow]; ring
      have h12 : (w 1 * w 2) ^ q * (w 1 ^ r + w 2 ^ r) =
          w 1 ^ m 1 * w 2 ^ m 2 + w 1 ^ m 2 * w 2 ^ m 1 := by
        rw [mul_pow]
        rcases le_total (m 1) (m 2) with hle | hle
        · have hq : q = m 1 := min_eq_left hle
          have hr : q + r = m 2 := by omega
          rw [← hr, hq, pow_add (w 2), pow_add (w 1)]; ring
        · have hq : q = m 2 := min_eq_right hle
          have hr : q + r = m 1 := by omega
          rw [← hr, hq, pow_add (w 1), pow_add (w 2)]; ring
      have hev0 : MvPolynomial.eval ![w 0, -(w 1 + w 2), w 3] (termBar m) =
          R.coeff m * 2⁻¹ * (w 0 ^ (m 0 + q) * w 3 ^ (m 3 + q)) * (w 1 ^ r + w 2 ^ r) := by
        have hm0 : (![w 0, -(w 1 + w 2), w 3] : Fin 3 → ℂ) 0 = w 0 := rfl
        have hm2 : (![w 0, -(w 1 + w 2), w 3] : Fin 3 → ℂ) 2 = w 3 := rfl
        simp only [termBar, q, r, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          (powerSumPoly_spec r).2 w hw, hm0, hm2]
        ring
      rw [hev0, hpow]
      calc
        R.coeff m * 2⁻¹ * (w 0 ^ m 0 * w 3 ^ m 3 * (w 1 * w 2) ^ q) * (w 1 ^ r + w 2 ^ r)
            = R.coeff m * 2⁻¹ *
                (w 0 ^ m 0 * w 3 ^ m 3 * ((w 1 * w 2) ^ q * (w 1 ^ r + w 2 ^ r))) := by ring
        _ = _ := by rw [h12]
    rw [map_sum, Finset.sum_congr rfl fun m _ => hev_term m]
    have hR1 : MvPolynomial.eval w R =
        ∑ m ∈ R.support, R.coeff m * (w 0 ^ m 0 * w 1 ^ m 1 * w 2 ^ m 2 * w 3 ^ m 3) := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.prod_univ_four]
    have hR2 : MvPolynomial.eval w (MvPolynomial.rename swapIdx R) =
        ∑ m ∈ R.support, R.coeff m * (w 0 ^ m 0 * w 2 ^ m 1 * w 1 ^ m 2 * w 3 ^ m 3) := by
      rw [MvPolynomial.eval_rename, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.prod_univ_four]
      simp only [Function.comp_apply, swapIdx, Equiv.coe_fn_mk, Matrix.cons_val]
    have hsum : ∑ m ∈ R.support, R.coeff m * 2⁻¹ *
          (w 0 ^ m 0 * w 3 ^ m 3 * (w 1 ^ m 1 * w 2 ^ m 2 + w 1 ^ m 2 * w 2 ^ m 1)) =
        (2⁻¹ : ℂ) * (MvPolynomial.eval w R +
          MvPolynomial.eval w (MvPolynomial.rename swapIdx R)) := by
      rw [hR1, hR2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum, ← h2eval]
    ring

lemma exists_linear_sep {u v : Fin 4 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : mkProj u hu ≠ mkProj v hv) :
    ∃ L : MvPolynomial (Fin 4) ℂ, L.IsHomogeneous 1 ∧
      MvPolynomial.eval u L ≠ 0 ∧ MvPolynomial.eval v L = 0 := by
  obtain ⟨j, hvj⟩ : ∃ j, v j ≠ 0 := exists_apply_ne_zero hv
  have ⟨i, hij⟩ : ∃ i, u i * v j - u j * v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have huj : u j ≠ 0 := by
      intro h0
      obtain ⟨i, hui⟩ := exists_apply_ne_zero hu
      have := hall i
      rw [h0, zero_mul, sub_zero] at this
      exact mul_ne_zero hui hvj this
    refine Quotient.sound ⟨Units.mk0 (v j / u j) (div_ne_zero hvj huj), ?_⟩
    funext i
    simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
    have hi : u i * v j = u j * v i := sub_eq_zero.mp (hall i)
    rw [div_mul_eq_mul_div, mul_comm (v j), hi, mul_div_cancel_left₀ _ huj]
  refine ⟨MvPolynomial.C (v j) * MvPolynomial.X i - MvPolynomial.C (v i) * MvPolynomial.X j,
    (c_mul_homog (MvPolynomial.isHomogeneous_C _ _) (MvPolynomial.isHomogeneous_X ℂ i)).sub
      (c_mul_homog (MvPolynomial.isHomogeneous_C _ _) (MvPolynomial.isHomogeneous_X ℂ j)),
    ?_, ?_⟩
  · simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    intro h0
    exact hij (by linear_combination h0)
  · simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring

lemma isProjGroupQuotient_qGMor : IsProjGroupQuotient GGrp xSet ySet qGMor := by
  have hsurj : Function.Surjective qGMor.toContinuousMap := by
    intro y
    obtain ⟨v, hv⟩ := Quotient.exists_rep y.1
    by_cases hv0 : v.1 0 ≠ 0
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v.1 1 ^ 2 - 4 * v.1 0 * v.1 2)
        (by norm_num : 0 < 2)
      let r₁ : ℂ := (-v.1 1 + s) / (2 * v.1 0)
      let r₂ : ℂ := (-v.1 1 - s) / (2 * v.1 0)
      let w : Fin 4 → ℂ := ![v.1 0, v.1 0 * r₁, v.1 0 * r₂, v.1 2]
      have hw : w ≠ 0 := fun h => hv0 (by simpa [w] using congrFun h 0)
      have hsum : v.1 0 * r₁ + v.1 0 * r₂ = -v.1 1 := by
        simp only [r₁, r₂]
        field_simp [hv0]
        ring
      have hrel : w 0 * w 3 - w 1 * w 2 = 0 := by
        have h2v : 2 * v.1 0 ≠ 0 := mul_ne_zero two_ne_zero hv0
        have hprod : r₁ * r₂ = v.1 2 / v.1 0 := by
          rw [eq_div_iff hv0]
          have h1 : (2 * v.1 0) * r₁ = -v.1 1 + s := mul_div_cancel₀ _ h2v
          have h2 : (2 * v.1 0) * r₂ = -v.1 1 - s := mul_div_cancel₀ _ h2v
          have h3 : 4 * v.1 0 ^ 2 * (r₁ * r₂) = v.1 1 ^ 2 - s ^ 2 := by
            calc
              4 * v.1 0 ^ 2 * (r₁ * r₂) = ((2 * v.1 0) * r₁) * ((2 * v.1 0) * r₂) := by ring
              _ = (-v.1 1 + s) * (-v.1 1 - s) := by rw [h1, h2]
              _ = v.1 1 ^ 2 - s ^ 2 := by ring
          have h4 : (4 * v.1 0) * (r₁ * r₂ * v.1 0 - v.1 2) = 0 := by
            linear_combination h3 - hs
          exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) hv0))
        change v.1 0 * v.1 2 - (v.1 0 * r₁) * (v.1 0 * r₂) = 0
        have h5 : (v.1 0 * r₁) * (v.1 0 * r₂) = v.1 0 ^ 2 * (r₁ * r₂) := by ring
        rw [h5, hprod, sq, mul_assoc, mul_div_cancel₀ _ hv0, sub_self]
      let x : xSet := ⟨mkProj w hw, (mkProj_mem_xSet_iff hw).mpr hrel⟩
      refine ⟨x, Subtype.ext ?_⟩
      obtain ⟨hne', heq⟩ := qGMor_spec x ⟨w, hw⟩ rfl
      rw [heq, ← hv]
      refine congrArg Quotient.mk'' (Subtype.ext ?_)
      funext j
      fin_cases j <;> simp [w, hsum]
    · push Not at hv0
      let w : Fin 4 → ℂ := ![0, -v.1 1, 0, v.1 2]
      have hw : w ≠ 0 := by
        intro h0
        apply v.2
        funext j
        fin_cases j
        · exact hv0
        · have := congrFun h0 1; simp [w] at this; exact this
        · exact congrFun h0 3
      let x : xSet := ⟨mkProj w hw, (mkProj_mem_xSet_iff hw).mpr (by simp [w])⟩
      refine ⟨x, Subtype.ext ?_⟩
      obtain ⟨hne', heq⟩ := qGMor_spec x ⟨w, hw⟩ rfl
      rw [heq, ← hv]
      refine congrArg Quotient.mk'' (Subtype.ext ?_)
      funext j
      fin_cases j <;> simp [w, hv0]
  have hinv : ∀ (g : GGrp) (x : xSet), qGMor.toContinuousMap (g • x) = qGMor.toContinuousMap x := by
    intro g x
    change qGMor.toContinuousMap (if Multiplicative.toAdd g = 0 then x
      else swapMor.toContinuousMap x) = qGMor.toContinuousMap x
    split_ifs with hg
    · rfl
    · apply Subtype.ext
      obtain ⟨u, hu⟩ := Quotient.exists_rep x.1
      have hs := swapMor_spec x u hu
      obtain ⟨hne1, hq1⟩ := qGMor_spec (swapMor.toContinuousMap x)
        ⟨fun j => u.1 (swapIdx j), _⟩ hs.symm
      obtain ⟨hne2, hq2⟩ := qGMor_spec x u hu
      rw [hq1, hq2]
      refine congrArg Quotient.mk'' (Subtype.ext ?_)
      funext j
      fin_cases j <;> simp [swapIdx, add_comm]
  have horbit : ∀ x₁ x₂ : xSet,
      qGMor.toContinuousMap x₁ = qGMor.toContinuousMap x₂ → ∃ g : GGrp, g • x₁ = x₂ := by
    intro x₁ x₂ hq
    obtain ⟨u₁, hu₁⟩ := Quotient.exists_rep x₁.1
    obtain ⟨u₂, hu₂⟩ := Quotient.exists_rep x₂.1
    obtain ⟨hne1, hq1⟩ := qGMor_spec x₁ u₁ hu₁
    obtain ⟨hne2, hq2⟩ := qGMor_spec x₂ u₂ hu₂
    have heq : mkProj _ hne1 = mkProj _ hne2 := by
      rw [← hq1, ← hq2, hq]
    obtain ⟨c, hc⟩ := (mkProj_eq_iff hne1 hne2).mp heq
    let v : Fin 4 → ℂ := (c : ℂ) • u₁.1
    have hv0 : v 0 = u₂.1 0 := by simpa [v] using congrFun hc 0
    have hv12 : v 1 + v 2 = u₂.1 1 + u₂.1 2 := by
      have h1 : (c : ℂ) * -(u₁.1 1 + u₁.1 2) = -(u₂.1 1 + u₂.1 2) := by
        simpa using congrFun hc 1
      change (c : ℂ) * u₁.1 1 + (c : ℂ) * u₁.1 2 = u₂.1 1 + u₂.1 2
      linear_combination -h1
    have hv3 : v 3 = u₂.1 3 := by simpa [v] using congrFun hc 2
    have hr1 : v 0 * v 3 = v 1 * v 2 := by
      have h := x₁.2; rw [← hu₁] at h
      have h' := sub_eq_zero.mp ((mkProj_mem_xSet_iff u₁.2).mp h)
      simp only [v, Pi.smul_apply, smul_eq_mul]
      linear_combination (c : ℂ) ^ 2 * h'
    have hr2 : u₂.1 0 * u₂.1 3 = u₂.1 1 * u₂.1 2 := by
      have h := x₂.2; rw [← hu₂] at h
      exact sub_eq_zero.mp ((mkProj_mem_xSet_iff u₂.2).mp h)
    have hprod : v 1 * v 2 = u₂.1 1 * u₂.1 2 := by rw [← hr1, hv0, hv3, hr2]
    have hfac : (v 1 - u₂.1 1) * (v 1 - u₂.1 2) = 0 := by
      linear_combination v 1 * hv12 - hprod
    rcases mul_eq_zero.mp hfac with h11 | h12
    · refine ⟨1, ?_⟩
      rw [one_smul]
      apply Subtype.ext
      rw [← hu₁, ← hu₂]
      refine Quotient.sound ⟨c, ?_⟩
      have hv1 : v 1 = u₂.1 1 := sub_eq_zero.mp h11
      have hv2 : v 2 = u₂.1 2 := by linear_combination hv12 - hv1
      funext j
      fin_cases j <;> assumption
    · refine ⟨Multiplicative.ofAdd 1, ?_⟩
      have hsm : (Multiplicative.ofAdd (1 : ZMod 2) : GGrp) • x₁ = swapMor.toContinuousMap x₁ :=
        if_neg one_ne_zero
      rw [hsm]
      apply Subtype.ext
      rw [swapMor_spec x₁ u₁ hu₁, ← hu₂]
      refine Quotient.sound ⟨c, ?_⟩
      have hv1 : v 1 = u₂.1 2 := sub_eq_zero.mp h12
      have hv2 : v 2 = u₂.1 1 := by linear_combination hv12 - hv1
      funext j
      fin_cases j <;> simp [swapIdx] <;> assumption
  refine ⟨isProjVariety_xSet, isProjVariety_univ 2, ?_, hsurj, hinv, horbit, ?_⟩
  · intro g
    by_cases hg : Multiplicative.toAdd g = 0
    · refine ⟨⟨ContinuousMap.id xSet, fun v => ?_⟩, fun x => ?_⟩
      · refine ⟨1, 0, 1, MvPolynomial.X, ?_, MvPolynomial.isHomogeneous_one _ _,
          fun j => MvPolynomial.isHomogeneous_X ℂ j, fun w u hu _ => ?_⟩
        · obtain ⟨u, hu⟩ := Quotient.exists_rep v.1
          intro hvan; have := hvan u hu; simp [evalAlg] at this
        · refine ⟨by simpa using u.2, ?_⟩
          simpa using hu.symm
      · change x = if Multiplicative.toAdd g = 0 then x else swapMor.toContinuousMap x
        simp [hg]
    · refine ⟨swapMor, fun x => ?_⟩
      change swapMor.toContinuousMap x =
        if Multiplicative.toAdd g = 0 then x else swapMor.toContinuousMap x
      simp [hg]
  · intro r Z f hf
    have hwd : ∀ x₁ x₂ : xSet,
        qGMor.toContinuousMap x₁ = qGMor.toContinuousMap x₂ →
        f.toContinuousMap x₁ = f.toContinuousMap x₂ := by
      intro x₁ x₂ hq
      obtain ⟨g, rfl⟩ := horbit x₁ x₂ hq
      exact (hf g x₁).symm
    let sec : ySet → xSet := fun y => (hsurj y).choose
    have hsec : ∀ y, qGMor.toContinuousMap (sec y) = y := fun y => (hsurj y).choose_spec
    let fBarFn : ySet → Z := fun y => f.toContinuousMap (sec y)
    have hfBar_eq : ∀ x : xSet, fBarFn (qGMor.toContinuousMap x) = f.toContinuousMap x :=
      fun x => hwd (sec (qGMor.toContinuousMap x)) x (hsec (qGMor.toContinuousMap x))
    have : CompactSpace xSet := isCompact_iff_compactSpace.mp
      ((isCompact_univ_projSpace 3).of_isClosed_subset (isClosed_of_isProjClosed isProjClosed_xSet)
        (Set.subset_univ _))
    have : T2Space (ProjSpace 2) := t2Space_projSpace 2
    have hquot : Topology.IsQuotientMap qGMor.toContinuousMap :=
      qGMor.toContinuousMap.continuous.isClosedMap.isQuotientMap
        qGMor.toContinuousMap.continuous hsurj
    have hcont : Continuous fBarFn :=
      hquot.continuous_iff.mpr (by simpa [Function.comp_def, hfBar_eq] using
        f.toContinuousMap.continuous)
    let fBarCM : C(ySet, Z) := ⟨fBarFn, hcont⟩
    have hreg : ∀ y : ySet, ∃ (d e : ℕ) (Q : MvPolynomial (Fin 3) ℂ)
        (P : Fin (r + 1) → MvPolynomial (Fin 3) ℂ),
        ¬ projVanishes Q y.1 ∧ IsLocalHomogRep fBarCM d e Q P := by
      intro y
      let x : xSet := sec y
      let x' : xSet := swapMor.toContinuousMap x
      have hfswap : ∀ w : xSet, f.toContinuousMap (swapMor.toContinuousMap w) =
          f.toContinuousMap w := fun w => by
        have h1 := hf (Multiplicative.ofAdd (1 : ZMod 2)) w
        have h2 : (Multiplicative.ofAdd (1 : ZMod 2) : GGrp) • w = swapMor.toContinuousMap w :=
          if_neg one_ne_zero
        rwa [h2] at h1
      obtain ⟨u, hu⟩ := Quotient.exists_rep x.1
      let u' : { v : Fin 4 → ℂ // v ≠ 0 } :=
        ⟨fun i => u.1 (swapIdx i), by simpa [swapPoly] using swap_hne x u hu⟩
      have hu' : Quotient.mk'' u' = x'.1 := (swapMor_spec x u hu).symm
      have hsym_exists : ∃ (D : ℕ) (S : Fin (r + 1) → MvPolynomial (Fin 4) ℂ) (j₀ : Fin (r + 1)),
          (∀ j, (S j).IsHomogeneous D) ∧
          MvPolynomial.eval u.1 (S j₀) ≠ 0 ∧
          MvPolynomial.eval u'.1 (S j₀) ≠ 0 ∧
          ∀ (w : xSet) (z : { z : Fin 4 → ℂ // z ≠ 0 }),
            Quotient.mk'' z = w.1 → MvPolynomial.eval z.1 (S j₀) ≠ 0 →
            ∃ hne : (fun j => MvPolynomial.eval z.1 (S j)) ≠ 0,
              (f.toContinuousMap w).1 = mkProj _ hne := by
        obtain ⟨d₁, e₁, Q₁, P₁, hQ₁n, hQ₁h, hP₁h, hrep₁⟩ := f.isRegular x
        have hQ₁u : MvPolynomial.eval u.1 Q₁ ≠ 0 := fun h0 =>
          hQ₁n (hu ▸ (projVanishes_quot_iff hQ₁h u).mpr h0)
        obtain ⟨hne₁, heq₁⟩ := hrep₁ x u hu hQ₁u
        obtain ⟨j₀, hj₀⟩ := exists_apply_ne_zero hne₁
        by_cases hxx' : x = x'
        · have hu'eq : Quotient.mk'' u' = x.1 := hu'.trans (congrArg Subtype.val hxx'.symm)
          have hQ₁u' : MvPolynomial.eval u'.1 Q₁ ≠ 0 := fun h0 =>
            hQ₁n (hu'eq ▸ (projVanishes_quot_iff hQ₁h u').mpr h0)
          obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (hu.trans hu'eq.symm)
          have hj₀' : MvPolynomial.eval u'.1 (P₁ j₀) ≠ 0 := by
            have h := evalAlg_smul_of_isHomogeneous (hP₁h j₀) (c : ℂ) u.1
            rw [hc, evalAlg_complex, evalAlg_complex] at h
            rw [h]
            exact mul_ne_zero (pow_ne_zero d₁ c.ne_zero) hj₀
          refine ⟨e₁ + d₁, fun j => Q₁ * P₁ j, j₀, fun j => hQ₁h.mul (hP₁h j),
            by simp [hQ₁u, hj₀], by simp [hQ₁u', hj₀'], fun w z hz hnz => ?_⟩
          rw [map_mul] at hnz
          have hQz : MvPolynomial.eval z.1 Q₁ ≠ 0 := left_ne_zero_of_mul hnz
          obtain ⟨hnez, heqz⟩ := hrep₁ w z hz hQz
          have hneQP : (fun j => MvPolynomial.eval z.1 (Q₁ * P₁ j)) ≠ 0 :=
            fun h0 => hnz (by simpa [map_mul] using congrFun h0 j₀)
          refine ⟨hneQP, heqz.trans (Quotient.sound ⟨Units.mk0 _ hQz, ?_⟩)⟩
          funext j
          simp [map_mul, smul_eq_mul]
        · have hmk_ne : mkProj u.1 u.2 ≠ mkProj u'.1 u'.2 := fun h =>
            hxx' (Subtype.ext (hu.symm.trans (h.trans hu')))
          obtain ⟨H, hHh, hHu, hHu'⟩ := exists_linear_sep u.2 u'.2 hmk_ne
          let A : Fin (r + 1) → MvPolynomial (Fin 4) ℂ := fun j => H * Q₁ * P₁ j
          let S : Fin (r + 1) → MvPolynomial (Fin 4) ℂ := fun j =>
            A j + MvPolynomial.rename swapIdx (A j)
          have hAh : ∀ j, (A j).IsHomogeneous (1 + e₁ + d₁) := fun j =>
            (hHh.mul hQ₁h).mul (hP₁h j)
          have hSh : ∀ j, (S j).IsHomogeneous (1 + e₁ + d₁) := fun j =>
            (hAh j).add (homog_rename_equiv (hAh j) swapIdx)
          have hAu : MvPolynomial.eval u.1 (A j₀) ≠ 0 := by
            simp only [A, map_mul]
            exact mul_ne_zero (mul_ne_zero hHu hQ₁u) hj₀
          have hAu' : MvPolynomial.eval u'.1 (A j₀) = 0 := by
            simp only [A, map_mul, hHu', zero_mul]
          have hSu : MvPolynomial.eval u.1 (S j₀) ≠ 0 := by
            simp only [S, map_add, MvPolynomial.eval_rename]
            change MvPolynomial.eval u.1 (A j₀) + MvPolynomial.eval u'.1 (A j₀) ≠ 0
            rwa [hAu', add_zero]
          have hSu' : MvPolynomial.eval u'.1 (S j₀) ≠ 0 := by
            simp only [S, map_add, MvPolynomial.eval_rename]
            have hsw : (u'.1 ∘ swapIdx) = u.1 := by funext i; exact congrArg u.1 (swapIdx_self i)
            rw [hsw, hAu', zero_add]
            exact hAu
          have hA_prop : ∀ (w : xSet) (z : { z : Fin 4 → ℂ // z ≠ 0 }),
              Quotient.mk'' z = w.1 →
              ∀ (v : Fin (r + 1) → ℂ) (hv : v ≠ 0),
                (f.toContinuousMap w).1 = mkProj v hv → v j₀ = 1 →
                ∀ j, MvPolynomial.eval z.1 (A j) = MvPolynomial.eval z.1 (A j₀) * v j := by
            intro w z hz v hv hfw hv1 j
            by_cases hHQ : MvPolynomial.eval z.1 H * MvPolynomial.eval z.1 Q₁ = 0
            · simp [A, map_mul, hHQ]
            · have hQz : MvPolynomial.eval z.1 Q₁ ≠ 0 := right_ne_zero_of_mul hHQ
              obtain ⟨hnez, heqz⟩ := hrep₁ w z hz hQz
              obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (hfw.symm.trans heqz)
              have hcj : ∀ l, MvPolynomial.eval z.1 (P₁ l) = (c : ℂ) * v l := fun l => by
                simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hc l).symm
              simp only [A, map_mul, hcj j, hcj j₀, hv1, mul_one]
              ring
          refine ⟨1 + e₁ + d₁, S, j₀, hSh, hSu, hSu', fun w z hz hSz => ?_⟩
          let z' : { z : Fin 4 → ℂ // z ≠ 0 } :=
            ⟨z.1 ∘ swapIdx, by simpa [Function.comp_def, swapPoly] using swap_hne w z hz⟩
          have hz' : Quotient.mk'' z' = (swapMor.toContinuousMap w).1 :=
            (swapMor_spec w z hz).symm
          have hsum : MvPolynomial.eval z.1 (A j₀) + MvPolynomial.eval z'.1 (A j₀) ≠ 0 := by
            simpa [S, z', map_add, MvPolynomial.eval_rename] using hSz
          have hex_v : ∃ (v : Fin (r + 1) → ℂ) (hv : v ≠ 0),
              (f.toContinuousMap w).1 = mkProj v hv ∧ v j₀ = 1 := by
            by_cases hAz : MvPolynomial.eval z.1 (A j₀) ≠ 0
            · simp only [A, map_mul] at hAz
              have hQz : MvPolynomial.eval z.1 Q₁ ≠ 0 :=
                right_ne_zero_of_mul (left_ne_zero_of_mul hAz)
              have hPz : MvPolynomial.eval z.1 (P₁ j₀) ≠ 0 := right_ne_zero_of_mul hAz
              obtain ⟨hnez, heqz⟩ := hrep₁ w z hz hQz
              let v : Fin (r + 1) → ℂ := fun j =>
                MvPolynomial.eval z.1 (P₁ j) / MvPolynomial.eval z.1 (P₁ j₀)
              have hv : v ≠ 0 := fun h0 =>
                one_ne_zero (α := ℂ) (by simpa [v, div_self hPz] using congrFun h0 j₀)
              refine ⟨v, hv, heqz.trans (Quotient.sound ⟨Units.mk0 _ (inv_ne_zero hPz), ?_⟩),
                div_self hPz⟩
              funext j; simp [v, div_eq_inv_mul, smul_eq_mul]
            · push Not at hAz
              rw [hAz, zero_add] at hsum
              simp only [A, map_mul] at hsum
              have hQz' : MvPolynomial.eval z'.1 Q₁ ≠ 0 :=
                right_ne_zero_of_mul (left_ne_zero_of_mul hsum)
              have hPz' : MvPolynomial.eval z'.1 (P₁ j₀) ≠ 0 := right_ne_zero_of_mul hsum
              obtain ⟨hnez', heqz'⟩ := hrep₁ (swapMor.toContinuousMap w) z' hz' hQz'
              let v : Fin (r + 1) → ℂ := fun j =>
                MvPolynomial.eval z'.1 (P₁ j) / MvPolynomial.eval z'.1 (P₁ j₀)
              have hv : v ≠ 0 := fun h0 =>
                one_ne_zero (α := ℂ) (by simpa [v, div_self hPz'] using congrFun h0 j₀)
              have hfw :
                  (f.toContinuousMap w).1 = (f.toContinuousMap (swapMor.toContinuousMap w)).1 :=
                congrArg Subtype.val (hfswap w).symm
              refine ⟨v, hv, (hfw.trans heqz').trans
                (Quotient.sound ⟨Units.mk0 _ (inv_ne_zero hPz'), ?_⟩), div_self hPz'⟩
              funext j; simp [v, div_eq_inv_mul, smul_eq_mul]
          obtain ⟨v, hv, hfw, hv1⟩ := hex_v
          have h1 := hA_prop w z hz v hv hfw hv1
          have h2 := hA_prop (swapMor.toContinuousMap w) z' hz' v hv
            ((congrArg Subtype.val (hfswap w)).trans hfw) hv1
          have hneS : (fun j => MvPolynomial.eval z.1 (S j)) ≠ 0 := fun h0 => hSz (congrFun h0 j₀)
          refine ⟨hneS, hfw.trans (Quotient.sound ⟨Units.mk0 _ hSz, ?_⟩)⟩
          funext j
          have hSj : MvPolynomial.eval z.1 (S j) =
              MvPolynomial.eval z.1 (A j) + MvPolynomial.eval z'.1 (A j) := by
            simp [S, z', map_add, MvPolynomial.eval_rename]
          have hSj0 : MvPolynomial.eval z.1 (S j₀) =
              MvPolynomial.eval z.1 (A j₀) + MvPolynomial.eval z'.1 (A j₀) := by
            simp [S, z', map_add, MvPolynomial.eval_rename]
          change MvPolynomial.eval z.1 (S j₀) * v j = MvPolynomial.eval z.1 (S j)
          rw [hSj, hSj0, h1 j, h2 j, add_mul]
      obtain ⟨D, S, j₀, hSh, hSu, hSu', hSrep⟩ := hsym_exists
      have hswap_inv : ∀ R : MvPolynomial (Fin 4) ℂ,
          MvPolynomial.rename swapIdx (MvPolynomial.rename swapIdx R) = R := fun R => by
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add P Q hP hQ => simp only [map_add, hP, hQ]
        | mul_X P i hP => simp [map_mul, hP, swapIdx_self]
      let Qsym : MvPolynomial (Fin 4) ℂ := S j₀ * MvPolynomial.rename swapIdx (S j₀)
      let Tsym : Fin (r + 1) → MvPolynomial (Fin 4) ℂ := fun j =>
        S j * MvPolynomial.rename swapIdx (S j₀) +
          MvPolynomial.rename swapIdx (S j) * S j₀
      have hQh : Qsym.IsHomogeneous (D + D) :=
        (hSh j₀).mul (homog_rename_equiv (hSh j₀) swapIdx)
      have hTh : ∀ j, (Tsym j).IsHomogeneous (D + D) := fun j =>
        ((hSh j).mul (homog_rename_equiv (hSh j₀) swapIdx)).add
          ((homog_rename_equiv (hSh j) swapIdx).mul (hSh j₀))
      have hQ_inv : MvPolynomial.rename swapIdx Qsym = Qsym := by
        simp only [Qsym, map_mul, hswap_inv, mul_comm]
      have hT_inv : ∀ j, MvPolynomial.rename swapIdx (Tsym j) = Tsym j := fun j => by
        simp only [Tsym, map_add, map_mul, hswap_inv, add_comm]
      obtain ⟨Qbar, hQbarh, hQbarev⟩ := symm_homog_descend hQh hQ_inv
      have hTbar := fun j => symm_homog_descend (hTh j) (hT_inv j)
      let Pbar : Fin (r + 1) → MvPolynomial (Fin 3) ℂ := fun j => (hTbar j).choose
      refine ⟨D + D, D + D, Qbar, Pbar, ?_, hQbarh, fun j => (hTbar j).choose_spec.1, ?_⟩
      · intro hvan
        have hrel : u.1 0 * u.1 3 - u.1 1 * u.1 2 = 0 := by
          have h := x.2; rw [← hu] at h; exact (mkProj_mem_xSet_iff u.2).mp h
        obtain ⟨hne_q, hqx⟩ := qGMor_spec x u hu
        have hy_eq : y.1 = mkProj ![u.1 0, -(u.1 1 + u.1 2), u.1 3] hne_q :=
          (congrArg Subtype.val (hsec y).symm).trans hqx
        have h0 := hvan ⟨_, hne_q⟩ hy_eq.symm
        rw [evalAlg_complex, hQbarev u.1 hrel] at h0
        simp only [Qsym, map_mul, MvPolynomial.eval_rename] at h0
        exact mul_ne_zero hSu hSu' h0
      · intro y₁ v₁ hv₁ hQv₁
        let w : xSet := sec y₁
        obtain ⟨z, hz⟩ := Quotient.exists_rep w.1
        have hrel : z.1 0 * z.1 3 - z.1 1 * z.1 2 = 0 := by
          have h := w.2; rw [← hz] at h; exact (mkProj_mem_xSet_iff z.2).mp h
        obtain ⟨hne_q, hqw⟩ := qGMor_spec w z hz
        have hmk_eq : Quotient.mk'' v₁ = mkProj ![z.1 0, -(z.1 1 + z.1 2), z.1 3] hne_q :=
          hv₁.trans ((congrArg Subtype.val (hsec y₁).symm).trans hqw)
        obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq hmk_eq.symm
        have hQz : MvPolynomial.eval z.1 Qsym ≠ 0 := by
          rw [← hQbarev z.1 hrel]
          intro h0
          apply hQv₁
          have h := evalAlg_smul_of_isHomogeneous hQbarh (c : ℂ)
            ![z.1 0, -(z.1 1 + z.1 2), z.1 3]
          rw [hc, evalAlg_complex, evalAlg_complex, h0, mul_zero] at h
          exact h
        let z' : { z : Fin 4 → ℂ // z ≠ 0 } :=
          ⟨z.1 ∘ swapIdx, by simpa [Function.comp_def, swapPoly] using swap_hne w z hz⟩
        have hz' : Quotient.mk'' z' = (swapMor.toContinuousMap w).1 :=
          (swapMor_spec w z hz).symm
        simp only [Qsym, map_mul, MvPolynomial.eval_rename] at hQz
        have hSz : MvPolynomial.eval z.1 (S j₀) ≠ 0 := left_ne_zero_of_mul hQz
        have hSz' : MvPolynomial.eval z'.1 (S j₀) ≠ 0 := right_ne_zero_of_mul hQz
        obtain ⟨hne1, hrep_z⟩ := hSrep w z hz hSz
        obtain ⟨hne2, hrep_z'⟩ := hSrep (swapMor.toContinuousMap w) z' hz' hSz'
        have heq12 : mkProj _ hne1 = mkProj _ hne2 :=
          hrep_z.symm.trans ((congrArg Subtype.val (hfswap w).symm).trans hrep_z')
        obtain ⟨b, hb⟩ := (mkProj_eq_iff hne1 hne2).mp heq12
        have hbj0 : (b : ℂ) * MvPolynomial.eval z.1 (S j₀) = MvPolynomial.eval z'.1 (S j₀) := by
          simpa using congrFun hb j₀
        have hTev : ∀ j, MvPolynomial.eval z.1 (Tsym j) =
            2 * MvPolynomial.eval z'.1 (S j₀) * MvPolynomial.eval z.1 (S j) := fun j => by
          have hbj : MvPolynomial.eval z'.1 (S j) = (b : ℂ) * MvPolynomial.eval z.1 (S j) := by
            simpa using (congrFun hb j).symm
          simp only [Tsym, map_add, map_mul, MvPolynomial.eval_rename]
          change MvPolynomial.eval z.1 (S j) * MvPolynomial.eval z'.1 (S j₀) +
            MvPolynomial.eval z'.1 (S j) * MvPolynomial.eval z.1 (S j₀) = _
          rw [hbj, ← hbj0]
          ring
        have hPev : ∀ j, MvPolynomial.eval v₁.1 (Pbar j) =
            (c : ℂ) ^ (D + D) * (2 * MvPolynomial.eval z'.1 (S j₀)) *
              MvPolynomial.eval z.1 (S j) := fun j => by
          have h := evalAlg_smul_of_isHomogeneous (hTbar j).choose_spec.1 (c : ℂ)
            ![z.1 0, -(z.1 1 + z.1 2), z.1 3]
          rw [hc, evalAlg_complex, evalAlg_complex, (hTbar j).choose_spec.2 z.1 hrel, hTev j] at h
          rw [h]; ring
        have hsc : (c : ℂ) ^ (D + D) * (2 * MvPolynomial.eval z'.1 (S j₀)) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ c.ne_zero) (mul_ne_zero (by norm_num) hSz')
        have hneP : (fun j => MvPolynomial.eval v₁.1 (Pbar j)) ≠ 0 := fun h0 =>
          mul_ne_zero hsc hSz (by simpa [hPev j₀] using congrFun h0 j₀)
        have hfw : (fBarCM y₁).1 = (f.toContinuousMap w).1 := rfl
        refine ⟨hneP, (hfw.trans hrep_z).trans (Quotient.sound ⟨Units.mk0 _ hsc, ?_⟩)⟩
        funext j
        simp [hPev j, smul_eq_mul]
    refine ⟨⟨fBarCM, hreg⟩, fun x => (hfBar_eq x).symm,
      fun fBar' hf' => ContinuousMap.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    exact (hf' x).symm.trans (hfBar_eq x).symm

lemma evalAlg_bind₁ {m n : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    (v : Fin m → K) (f : Fin n → MvPolynomial (Fin m) ℂ) (P : MvPolynomial (Fin n) ℂ) :
    evalAlg v (MvPolynomial.bind₁ f P) = evalAlg (fun i => evalAlg v (f i)) P := by
  unfold evalAlg
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add R S hR hS => simp [MvPolynomial.eval₂_add, hR, hS]
  | mul_X R i hR => simp [MvPolynomial.eval₂_mul, hR]

lemma isHomogeneous_bind₁ {m n d e : ℕ}
    {f : Fin n → MvPolynomial (Fin m) ℂ} (hf : ∀ i, (f i).IsHomogeneous d)
    {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous e) :
    (MvPolynomial.bind₁ f P).IsHomogeneous (d * e) := by
  classical
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a ha => ?_
  rw [MvPolynomial.bind₁_monomial]
  have hdeg : (∑ i : Fin n, a i) = e := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
      hP (MvPolynomial.mem_support_iff.mp ha)
  have hprod : (∏ i ∈ a.support, f i ^ a i).IsHomogeneous (∑ i ∈ a.support, d * a i) := by
    have : ∀ s : Finset (Fin n),
        (∏ i ∈ s, f i ^ a i).IsHomogeneous (∑ i ∈ s, d * a i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin m) ℂ
      | insert i s his ih =>
        rw [Finset.prod_insert his, Finset.sum_insert his]
        exact ((hf i).pow (a i)).mul ih
    exact this a.support
  have hsum : (∑ i ∈ a.support, d * a i) = d * e := by
    have h1 : (∑ i ∈ a.support, d * a i) = ∑ i : Fin n, d * a i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp hi, mul_zero]
    rw [h1, ← Finset.mul_sum, hdeg]
  rw [hsum] at hprod
  exact c_mul_homog (MvPolynomial.isHomogeneous_C _ _) hprod

lemma localRep_cross_eq {K : Type*} [Field K] {n : ℕ}
    {a b : Fin (n + 1) → K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcross : ∀ i j, a i * b j - a j * b i = 0) :
    mkProj a ha = mkProj b hb := by
  obtain ⟨i₀, hai⟩ := exists_apply_ne_zero ha
  obtain ⟨j₀, hbj⟩ := exists_apply_ne_zero hb
  have hbi : b i₀ ≠ 0 := by
    intro h0
    have := sub_eq_zero.mp (hcross i₀ j₀)
    rw [h0, mul_zero] at this
    exact mul_ne_zero hai hbj this
  refine Quotient.sound ⟨Units.mk0 (b i₀ / a i₀) (div_ne_zero hbi hai), ?_⟩
  funext j
  simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  have hj : a i₀ * b j = a j * b i₀ := sub_eq_zero.mp (hcross i₀ j)
  rw [div_mul_eq_mul_div, mul_comm (b i₀), ← hj, mul_div_cancel_left₀ _ hai]

lemma localRep_evalAlg_ne_zero {r N d e : ℕ} {V : QuasiProjVar r} {Y : Set (ProjSpace N)}
    {f : RegMor V.carrier Y} {η_V : ProjPoint r KField} (hGen : IsGenericPoint KField V η_V)
    {Q : MvPolynomial (Fin (r + 1)) ℂ} {P : Fin (N + 1) → MvPolynomial (Fin (r + 1)) ℂ}
    (hrep : IsLocalHomogRep f.toContinuousMap d e Q P) (hQ : ¬ projVanishes Q η_V)
    {u : { u : Fin (r + 1) → KField // u ≠ 0 }} (hu : Quotient.mk'' u = η_V) :
    (fun j => evalAlg u.1 (P j)) ≠ 0 := by
  intro h0
  apply hQ
  rw [hGen e Q hrep.1]
  intro w hw
  by_contra hQw
  obtain ⟨z, hz⟩ := Quotient.exists_rep w
  have hQz : MvPolynomial.eval z.1 Q ≠ 0 := fun h =>
    hQw (hz ▸ (projVanishes_quot_iff hrep.1 z).mpr h)
  obtain ⟨hnez, _⟩ := hrep.2.2 ⟨w, hw⟩ z hz hQz
  apply hnez
  funext j
  have hPj : projVanishes (P j) η_V := by
    rw [← hu]
    exact (projVanishes_quot_iff (hrep.2.1 j) u).mpr (congrFun h0 j)
  exact ((hGen d (P j) (hrep.2.1 j)).mp hPj w hw) z hz

lemma mapsGenPtTo_of_localRep {r N d₀ e₀ : ℕ} {V : QuasiProjVar r} {Y : Set (ProjSpace N)}
    (f : RegMor V.carrier Y) {η_V : ProjPoint r KField} (hGen : IsGenericPoint KField V η_V)
    {Q₀ : MvPolynomial (Fin (r + 1)) ℂ} {P₀ : Fin (N + 1) → MvPolynomial (Fin (r + 1)) ℂ}
    (hrep₀ : IsLocalHomogRep f.toContinuousMap d₀ e₀ Q₀ P₀) (hQ₀ : ¬ projVanishes Q₀ η_V)
    {u₀ : { u : Fin (r + 1) → KField // u ≠ 0 }} (hu₀ : Quotient.mk'' u₀ = η_V) :
    MapsGenPtTo KField f η_V
      (mkProj (fun j => evalAlg u₀.1 (P₀ j)) (localRep_evalAlg_ne_zero hGen hrep₀ hQ₀ hu₀)) := by
  intro d e Q P hrep hQ u hu
  have hne0 := localRep_evalAlg_ne_zero hGen hrep₀ hQ₀ hu₀
  have hne1 := localRep_evalAlg_ne_zero hGen hrep hQ hu
  refine ⟨hne1, ?_⟩
  obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (hu₀.trans hu.symm)
  have hne0' := localRep_evalAlg_ne_zero hGen hrep₀ hQ₀ hu
  have heq0 : mkProj (fun j => evalAlg u₀.1 (P₀ j)) hne0 =
      mkProj (fun j => evalAlg u.1 (P₀ j)) hne0' := by
    refine Quotient.sound ⟨c ^ d₀, ?_⟩
    funext j
    have h := evalAlg_smul_of_isHomogeneous (hrep₀.2.1 j) (c : KField) u₀.1
    rw [hc] at h
    simpa [Pi.smul_apply, smul_eq_mul] using h.symm
  rw [heq0]
  have hQ0u : evalAlg u.1 Q₀ ≠ 0 := fun h0 =>
    hQ₀ (hu ▸ (projVanishes_quot_iff hrep₀.1 u).mpr h0)
  have hQu : evalAlg u.1 Q ≠ 0 := fun h0 =>
    hQ (hu ▸ (projVanishes_quot_iff hrep.1 u).mpr h0)
  refine localRep_cross_eq hne0' hne1 fun i j => ?_
  let R : MvPolynomial (Fin (r + 1)) ℂ :=
    Q₀ * Q * (P₀ i * P j - P₀ j * P i)
  have hRh : R.IsHomogeneous (e₀ + e + (d₀ + d)) :=
    (hrep₀.1.mul hrep.1).mul
      (((hrep₀.2.1 i).mul (hrep.2.1 j)).sub
        (by simpa [add_comm] using (hrep₀.2.1 j).mul (hrep.2.1 i)))
  have hRvan : projVanishes R η_V := by
    rw [hGen _ R hRh]
    intro w hw z hz
    simp only [R, evalAlg_complex, map_mul, map_sub]
    by_cases h1 : MvPolynomial.eval z.1 Q₀ = 0
    · simp [h1]
    · by_cases h2 : MvPolynomial.eval z.1 Q = 0
      · simp [h2]
      · obtain ⟨hn0, he0⟩ := hrep₀.2.2 ⟨w, hw⟩ z hz h1
        obtain ⟨hn1, he1⟩ := hrep.2.2 ⟨w, hw⟩ z hz h2
        obtain ⟨b, hb⟩ := eq_smul_of_quotient_mk_eq (he0.symm.trans he1)
        have hbi : MvPolynomial.eval z.1 (P i) = (b : ℂ) * MvPolynomial.eval z.1 (P₀ i) := by
          simpa using (congrFun hb i).symm
        have hbj : MvPolynomial.eval z.1 (P j) = (b : ℂ) * MvPolynomial.eval z.1 (P₀ j) := by
          simpa using (congrFun hb j).symm
        rw [hbi, hbj]
        ring
  have hRu := hRvan u hu
  have hRu' : evalAlg u.1 Q₀ * evalAlg u.1 Q *
      (evalAlg u.1 (P₀ i) * evalAlg u.1 (P j) - evalAlg u.1 (P₀ j) * evalAlg u.1 (P i)) = 0 := by
    simpa [R, evalAlg] using hRu
  exact (mul_eq_zero.mp hRu').resolve_left (mul_ne_zero hQ0u hQu)

lemma exists_mapsGenPtTo {r N : ℕ} (V : QuasiProjVar r) {Y : Set (ProjSpace N)}
    (f : RegMor V.carrier Y) {η_V : ProjPoint r KField} (hGen : IsGenericPoint KField V η_V) :
    ∃ η_Y : ProjPoint N KField, MapsGenPtTo KField f η_V η_Y := by
  obtain ⟨v₀, hv₀⟩ := V.carrier_nonempty
  obtain ⟨d₀, e₀, Q₀, P₀, hQ₀v, hrep₀⟩ := f.isRegular ⟨v₀, hv₀⟩
  have hQ₀ : ¬ projVanishes Q₀ η_V := fun h => hQ₀v ((hGen e₀ Q₀ hrep₀.1).mp h v₀ hv₀)
  obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep η_V
  exact ⟨_, mapsGenPtTo_of_localRep f hGen hrep₀ hQ₀ hu₀⟩

noncomputable def genEval {N : ℕ} (E : EtaleNbhd uVar KField etaPt)
    (f : RegMor E.var.carrier (Set.univ : Set (ProjSpace N))) : ProjPoint N KField :=
  (exists_mapsGenPtTo E.var f E.isGen).choose

lemma genEval_spec {N : ℕ} (E : EtaleNbhd uVar KField etaPt)
    (f : RegMor E.var.carrier (Set.univ : Set (ProjSpace N))) :
    MapsGenPtTo KField f E.genPt (genEval E f) :=
  (exists_mapsGenPtTo E.var f E.isGen).choose_spec

lemma genEval_eq_of_mapsGenPtTo {N : ℕ} (E : EtaleNbhd uVar KField etaPt)
    (f : RegMor E.var.carrier (Set.univ : Set (ProjSpace N)))
    {q : ProjPoint N KField} (hq : MapsGenPtTo KField f E.genPt q) :
    genEval E f = q := by
  obtain ⟨v₀, hv₀⟩ := E.var.carrier_nonempty
  obtain ⟨d, e, Q, P, hQv, hrep⟩ := f.isRegular ⟨v₀, hv₀⟩
  have hQ : ¬ projVanishes Q E.genPt := fun h => hQv ((E.isGen e Q hrep.1).mp h v₀ hv₀)
  obtain ⟨u, hu⟩ := Quotient.exists_rep E.genPt
  obtain ⟨_, h1⟩ := genEval_spec E f d e Q P hrep hQ u hu
  obtain ⟨_, h2⟩ := hq d e Q P hrep hQ u hu
  exact h1.trans h2.symm

lemma genEval_injective {N : ℕ} (E : EtaleNbhd uVar KField etaPt) :
    Function.Injective (genEval (N := N) E) := by
  intro f₁ f₂ hEq
  refine regMor_ext fun w => Subtype.ext ?_
  obtain ⟨d₁, e₁, Q₁, P₁, hQ₁w, hrep₁⟩ := f₁.isRegular w
  obtain ⟨d₂, e₂, Q₂, P₂, hQ₂w, hrep₂⟩ := f₂.isRegular w
  have hQ₁ : ¬ projVanishes Q₁ E.genPt := fun h => hQ₁w ((E.isGen e₁ Q₁ hrep₁.1).mp h w.1 w.2)
  have hQ₂ : ¬ projVanishes Q₂ E.genPt := fun h => hQ₂w ((E.isGen e₂ Q₂ hrep₂.1).mp h w.1 w.2)
  obtain ⟨u, hu⟩ := Quotient.exists_rep E.genPt
  obtain ⟨hne₁, he₁⟩ := genEval_spec E f₁ d₁ e₁ Q₁ P₁ hrep₁ hQ₁ u hu
  obtain ⟨hne₂, he₂⟩ := genEval_spec E f₂ d₂ e₂ Q₂ P₂ hrep₂ hQ₂ u hu
  obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (he₁.symm.trans (hEq.trans he₂))
  obtain ⟨z, hz⟩ := Quotient.exists_rep w.1
  have hQ₁z : MvPolynomial.eval z.1 Q₁ ≠ 0 := fun h =>
    hQ₁w (hz ▸ (projVanishes_quot_iff hrep₁.1 z).mpr h)
  have hQ₂z : MvPolynomial.eval z.1 Q₂ ≠ 0 := fun h =>
    hQ₂w (hz ▸ (projVanishes_quot_iff hrep₂.1 z).mpr h)
  obtain ⟨hnz₁, hfz₁⟩ := hrep₁.2.2 w z hz hQ₁z
  obtain ⟨hnz₂, hfz₂⟩ := hrep₂.2.2 w z hz hQ₂z
  rw [hfz₁, hfz₂]
  refine localRep_cross_eq hnz₁ hnz₂ fun i j => ?_
  let R : MvPolynomial (Fin (E.amb + 1)) ℂ := P₁ i * P₂ j - P₁ j * P₂ i
  have hRh : R.IsHomogeneous (d₁ + d₂) :=
    ((hrep₁.2.1 i).mul (hrep₂.2.1 j)).sub
      (by simpa [add_comm] using (hrep₁.2.1 j).mul (hrep₂.2.1 i))
  have hRη : projVanishes R E.genPt := by
    rw [← hu, projVanishes_quot_iff hRh u]
    have hci : evalAlg u.1 (P₂ i) = (c : KField) * evalAlg u.1 (P₁ i) := by
      simpa using (congrFun hc i).symm
    have hcj : evalAlg u.1 (P₂ j) = (c : KField) * evalAlg u.1 (P₁ j) := by
      simpa using (congrFun hc j).symm
    have hRev : evalAlg u.1 R = evalAlg u.1 (P₁ i) * evalAlg u.1 (P₂ j) -
        evalAlg u.1 (P₁ j) * evalAlg u.1 (P₂ i) := by simp [R, evalAlg]
    rw [hRev, hci, hcj]; ring
  simpa [R, evalAlg_complex, map_sub, map_mul] using
    ((E.isGen _ R hRh).mp hRη w.1 w.2) z hz

noncomputable def colimEval : ColimMor uVar KField etaPt ySet → ProjPoint 2 KField :=
  Quot.lift (fun a => genEval a.1 a.2) fun a b ⟨E₃, ρ₁, ρ₂, hEq⟩ => by
    obtain ⟨v₁, hv₁⟩ := a.1.var.carrier_nonempty
    obtain ⟨df₁, ef₁, Qf₁, Pf₁, hQf₁v, hrepf₁⟩ := a.2.isRegular ⟨v₁, hv₁⟩
    have hQf₁ : ¬ projVanishes Qf₁ a.1.genPt :=
      fun h => hQf₁v ((a.1.isGen ef₁ Qf₁ hrepf₁.1).mp h v₁ hv₁)
    obtain ⟨v₂, hv₂⟩ := b.1.var.carrier_nonempty
    obtain ⟨df₂, ef₂, Qf₂, Pf₂, hQf₂v, hrepf₂⟩ := b.2.isRegular ⟨v₂, hv₂⟩
    have hQf₂ : ¬ projVanishes Qf₂ b.1.genPt :=
      fun h => hQf₂v ((b.1.isGen ef₂ Qf₂ hrepf₂.1).mp h v₂ hv₂)
    obtain ⟨v₃, hv₃⟩ := E₃.var.carrier_nonempty
    obtain ⟨dr₁, er₁, Qr₁, Pr₁, hQr₁v, hrepr₁⟩ := ρ₁.hom.isRegular ⟨v₃, hv₃⟩
    have hQr₁ : ¬ projVanishes Qr₁ E₃.genPt :=
      fun h => hQr₁v ((E₃.isGen er₁ Qr₁ hrepr₁.1).mp h v₃ hv₃)
    obtain ⟨dr₂, er₂, Qr₂, Pr₂, hQr₂v, hrepr₂⟩ := ρ₂.hom.isRegular ⟨v₃, hv₃⟩
    have hQr₂ : ¬ projVanishes Qr₂ E₃.genPt :=
      fun h => hQr₂v ((E₃.isGen er₂ Qr₂ hrepr₂.1).mp h v₃ hv₃)
    obtain ⟨u₃, hu₃⟩ := Quotient.exists_rep E₃.genPt
    obtain ⟨hner₁, hη₁⟩ := ρ₁.mapsGen dr₁ er₁ Qr₁ Pr₁ hrepr₁ hQr₁ u₃ hu₃
    obtain ⟨hner₂, hη₂⟩ := ρ₂.mapsGen dr₂ er₂ Qr₂ Pr₂ hrepr₂ hQr₂ u₃ hu₃
    obtain ⟨hnef₁, hgf₁⟩ := genEval_spec a.1 a.2 df₁ ef₁ Qf₁ Pf₁ hrepf₁ hQf₁
      ⟨_, hner₁⟩ hη₁.symm
    obtain ⟨hnef₂, hgf₂⟩ := genEval_spec b.1 b.2 df₂ ef₂ Qf₂ Pf₂ hrepf₂ hQf₂
      ⟨_, hner₂⟩ hη₂.symm
    rw [hgf₁, hgf₂]
    refine localRep_cross_eq hnef₁ hnef₂ fun i j => ?_
    let Qf₁' := MvPolynomial.bind₁ Pr₁ Qf₁
    let Qf₂' := MvPolynomial.bind₁ Pr₂ Qf₂
    let Pf₁' := fun l => MvPolynomial.bind₁ Pr₁ (Pf₁ l)
    let Pf₂' := fun l => MvPolynomial.bind₁ Pr₂ (Pf₂ l)
    let G : MvPolynomial (Fin (E₃.amb + 1)) ℂ := Qr₁ * Qr₂ * Qf₁' * Qf₂'
    let R : MvPolynomial (Fin (E₃.amb + 1)) ℂ :=
      G * (Pf₁' i * Pf₂' j - Pf₁' j * Pf₂' i)
    have hGh : G.IsHomogeneous (er₁ + er₂ + dr₁ * ef₁ + dr₂ * ef₂) :=
      (((hrepr₁.1.mul hrepr₂.1).mul (isHomogeneous_bind₁ hrepr₁.2.1 hrepf₁.1)).mul
        (isHomogeneous_bind₁ hrepr₂.2.1 hrepf₂.1))
    have hRh : R.IsHomogeneous
        ((er₁ + er₂ + dr₁ * ef₁ + dr₂ * ef₂) + (dr₁ * df₁ + dr₂ * df₂)) :=
      hGh.mul (((isHomogeneous_bind₁ hrepr₁.2.1 (hrepf₁.2.1 i)).mul
        (isHomogeneous_bind₁ hrepr₂.2.1 (hrepf₂.2.1 j))).sub
        ((isHomogeneous_bind₁ hrepr₁.2.1 (hrepf₁.2.1 j)).mul
          (isHomogeneous_bind₁ hrepr₂.2.1 (hrepf₂.2.1 i))))
    have hRvan : projVanishes R E₃.genPt := by
      rw [E₃.isGen _ R hRh]
      intro w hw z hz
      simp only [R, evalAlg_complex, map_mul, map_sub]
      by_cases hGz : MvPolynomial.eval z.1 G = 0
      · simp [hGz]
      · simp only [G, map_mul] at hGz
        have hz_r1 : MvPolynomial.eval z.1 Qr₁ ≠ 0 :=
          left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hGz))
        have hz_r2 : MvPolynomial.eval z.1 Qr₂ ≠ 0 :=
          right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hGz))
        have hz_f1 : MvPolynomial.eval z.1 Qf₁' ≠ 0 :=
          right_ne_zero_of_mul (left_ne_zero_of_mul hGz)
        have hz_f2 : MvPolynomial.eval z.1 Qf₂' ≠ 0 := right_ne_zero_of_mul hGz
        rw [eval_bind₁_C] at hz_f1 hz_f2
        obtain ⟨hn1, hr1⟩ := hrepr₁.2.2 ⟨w, hw⟩ z hz hz_r1
        obtain ⟨hn2, hr2⟩ := hrepr₂.2.2 ⟨w, hw⟩ z hz hz_r2
        obtain ⟨hm1, hf1⟩ := hrepf₁.2.2 (ρ₁.hom.toContinuousMap ⟨w, hw⟩)
          ⟨_, hn1⟩ hr1.symm hz_f1
        obtain ⟨hm2, hf2⟩ := hrepf₂.2.2 (ρ₂.hom.toContinuousMap ⟨w, hw⟩)
          ⟨_, hn2⟩ hr2.symm hz_f2
        have h12 : mkProj _ hm1 = mkProj _ hm2 :=
          hf1.symm.trans ((congrArg Subtype.val (hEq ⟨w, hw⟩)).trans hf2)
        obtain ⟨c, hc⟩ := (mkProj_eq_iff hm1 hm2).mp h12
        have hci : MvPolynomial.eval (fun l => MvPolynomial.eval z.1 (Pr₂ l)) (Pf₂ i) =
            (c : ℂ) * MvPolynomial.eval (fun l => MvPolynomial.eval z.1 (Pr₁ l)) (Pf₁ i) := by
          simpa using (congrFun hc i).symm
        have hcj : MvPolynomial.eval (fun l => MvPolynomial.eval z.1 (Pr₂ l)) (Pf₂ j) =
            (c : ℂ) * MvPolynomial.eval (fun l => MvPolynomial.eval z.1 (Pr₁ l)) (Pf₁ j) := by
          simpa using (congrFun hc j).symm
        simp only [Pf₁', Pf₂', eval_bind₁_C, hci, hcj]
        ring
    have hGu : evalAlg u₃.1 G ≠ 0 := by
      have h1 : evalAlg u₃.1 Qr₁ ≠ 0 := fun h =>
        hQr₁ (hu₃ ▸ (projVanishes_quot_iff hrepr₁.1 u₃).mpr h)
      have h2 : evalAlg u₃.1 Qr₂ ≠ 0 := fun h =>
        hQr₂ (hu₃ ▸ (projVanishes_quot_iff hrepr₂.1 u₃).mpr h)
      have h3 : evalAlg u₃.1 Qf₁' ≠ 0 := by
        rw [evalAlg_bind₁]
        exact fun h => hQf₁ (hη₁.symm ▸ (projVanishes_quot_iff hrepf₁.1 ⟨_, hner₁⟩).mpr h)
      have h4 : evalAlg u₃.1 Qf₂' ≠ 0 := by
        rw [evalAlg_bind₁]
        exact fun h => hQf₂ (hη₂.symm ▸ (projVanishes_quot_iff hrepf₂.1 ⟨_, hner₂⟩).mpr h)
      have hGev : evalAlg u₃.1 G =
          evalAlg u₃.1 Qr₁ * evalAlg u₃.1 Qr₂ * evalAlg u₃.1 Qf₁' * evalAlg u₃.1 Qf₂' := by
        simp [G, evalAlg]
      rw [hGev]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
    have hRu := hRvan u₃ hu₃
    have hmul : evalAlg u₃.1 G *
        (evalAlg u₃.1 (Pf₁' i) * evalAlg u₃.1 (Pf₂' j) -
          evalAlg u₃.1 (Pf₁' j) * evalAlg u₃.1 (Pf₂' i)) = 0 := by
      simpa [R, evalAlg, map_mul, map_sub] using hRu
    have hcr := (mul_eq_zero.mp hmul).resolve_left hGu
    simpa [Pf₁', Pf₂', evalAlg_bind₁] using hcr

noncomputable def idRegMor {r : ℕ} (V : Set (ProjSpace r)) : RegMor V V :=
  ⟨ContinuousMap.id V, fun v =>
    ⟨1, 0, 1, MvPolynomial.X,
      fun hvan => by
        obtain ⟨u, hu⟩ := Quotient.exists_rep v.1
        have := hvan u hu; simp [evalAlg] at this,
      MvPolynomial.isHomogeneous_one _ _,
      fun j => MvPolynomial.isHomogeneous_X ℂ j,
      fun _ u hu _ => ⟨by simpa [MvPolynomial.eval_X] using u.2,
        hu.symm.trans (congrArg Quotient.mk''
          (Subtype.ext (funext fun j => (MvPolynomial.eval_X j).symm)))⟩⟩⟩

lemma isEtaleMor_id {r : ℕ} (V : Set (ProjSpace r)) : IsEtaleMor (idRegMor V) := fun v =>
  ⟨Set.univ, Set.univ, Homeomorph.refl _, isOpen_univ, Set.mem_univ v, isOpen_univ,
    Set.mem_univ v, fun _ => rfl, fun _ h => h⟩

lemma idRegMor_mapsGen {r : ℕ} (V : QuasiProjVar r) (η_V : ProjPoint r KField)
    (hGen : IsGenericPoint KField V η_V) :
    MapsGenPtTo KField (idRegMor V.carrier) η_V η_V := by
  have hrep : IsLocalHomogRep (idRegMor V.carrier).toContinuousMap 1 0 1 MvPolynomial.X :=
    ⟨MvPolynomial.isHomogeneous_one _ _, fun j => MvPolynomial.isHomogeneous_X ℂ j,
      fun _ u hu _ => ⟨by simpa [MvPolynomial.eval_X] using u.2,
        hu.symm.trans (congrArg Quotient.mk'' (Subtype.ext (funext fun j =>
          (MvPolynomial.eval_X j).symm)))⟩⟩
  obtain ⟨u, hu⟩ := Quotient.exists_rep η_V
  have hQ : ¬ projVanishes (1 : MvPolynomial (Fin (r + 1)) ℂ) η_V := fun h =>
    one_ne_zero (α := KField) (by simpa [evalAlg] using h u hu)
  have hm := mapsGenPtTo_of_localRep (idRegMor V.carrier) hGen hrep hQ hu
  have heq : mkProj (fun j => evalAlg u.1 (MvPolynomial.X j))
      (localRep_evalAlg_ne_zero hGen hrep hQ hu) = η_V := by
    exact (congrArg Quotient.mk'' (Subtype.ext (funext fun j =>
      MvPolynomial.eval₂_X _ _ j))).trans hu
  rwa [heq] at hm

noncomputable def etaleId : EtaleNbhd uVar KField etaPt where
  amb := 1
  var := uVar
  proj := idRegMor uVar.carrier
  isEtale := isEtaleMor_id uVar.carrier
  genPt := etaPt
  isGen := isGenericPoint_etaPt
  mapsGen := idRegMor_mapsGen uVar etaPt isGenericPoint_etaPt

noncomputable def gPoly (ε : ℂ) : Fin 3 → MvPolynomial (Fin 2) ℂ :=
  ![MvPolynomial.X 0 ^ 2, 0,
    -(MvPolynomial.X 1 ^ 2 - MvPolynomial.C ε * MvPolynomial.X 0 ^ 2)]

lemma gPoly_homog (ε : ℂ) (j : Fin 3) : (gPoly ε j).IsHomogeneous 2 := by
  have h0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 2
  have h1 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 2
  fin_cases j
  · exact h0
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact (h1.sub (c_mul_homog (MvPolynomial.isHomogeneous_C _ _) h0)).neg

lemma gVec_ne_zero (ε : ℂ) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    (![u 0 ^ 2, 0, -(u 1 ^ 2 - ε * u 0 ^ 2)] : Fin 3 → ℂ) ≠ 0 := by
  intro h0
  have hu0 : u 0 = 0 := eq_zero_of_pow_eq_zero (show u 0 ^ 2 = 0 from congrFun h0 0)
  have hu1 : u 1 = 0 := by
    have := congrFun h0 2
    simp only [Matrix.cons_val, hu0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, neg_eq_zero, Pi.zero_apply] at this
    exact eq_zero_of_pow_eq_zero this
  apply hu
  funext i; fin_cases i <;> assumption

lemma gPoly_eval (ε : ℂ) (u : Fin 2 → ℂ) :
    (fun j => MvPolynomial.eval u (gPoly ε j)) = ![u 0 ^ 2, 0, -(u 1 ^ 2 - ε * u 0 ^ 2)] := by
  funext j; fin_cases j <;> simp [gPoly]

noncomputable def gMor (ε : ℂ) : RegMor uVar.carrier ySet :=
  (mkGlobalRegMor 2 (gPoly ε) (gPoly_homog ε)
    (fun _ u _ => by rw [gPoly_eval]; exact gVec_ne_zero ε u.2)
    (fun _ _ _ => Set.mem_univ _)).choose

lemma gMor_rep (ε : ℂ) : IsLocalHomogRep (gMor ε).toContinuousMap 2 0 1 (gPoly ε) :=
  (mkGlobalRegMor 2 (gPoly ε) (gPoly_homog ε)
    (fun _ u _ => by rw [gPoly_eval]; exact gVec_ne_zero ε u.2)
    (fun _ _ _ => Set.mem_univ _)).choose_spec

lemma gMor_spec (ε : ℂ) (w : uVar.carrier) (u : { u : Fin 2 → ℂ // u ≠ 0 })
    (hu : Quotient.mk'' u = w.1) :
    (gMor ε).toContinuousMap w =
      ⟨mkProj ![u.1 0 ^ 2, 0, -(u.1 1 ^ 2 - ε * u.1 0 ^ 2)] (gVec_ne_zero ε u.2),
        Set.mem_univ _⟩ := by
  apply Subtype.ext
  obtain ⟨hne', heq⟩ := (gMor_rep ε).2.2 w u hu (by simp)
  rw [heq]
  unfold mkProj
  refine congrArg Quotient.mk'' (Subtype.ext ?_); exact gPoly_eval ε u.1

lemma vec3_gen_ne_zero (c : KField) : (![(1 : KField), 0, c] : Fin 3 → KField) ≠ 0 := by
  intro h; have := congrFun h 0; simp at this

lemma genEval_gMor (ε : ℂ) :
    genEval etaleId (gMor ε) =
      mkProj ![1, 0, -(xGen ^ 2 - algebraMap ℂ KField ε)]
        (vec3_gen_ne_zero _) := by
  have hQ : ¬ projVanishes (1 : MvPolynomial (Fin 2) ℂ) etaPt := fun h => by
    have := h ⟨![1, xGen], vec2_ne_zero_left xGen⟩ rfl; simp [evalAlg] at this
  refine (genEval_eq_of_mapsGenPtTo etaleId (gMor ε)
    (mapsGenPtTo_of_localRep (gMor ε) isGenericPoint_etaPt (gMor_rep ε) hQ
      (u₀ := ⟨![1, xGen], vec2_ne_zero_left xGen⟩) rfl)).trans ?_
  unfold mkProj
  refine congrArg Quotient.mk'' (Subtype.ext ?_); funext j
  fin_cases j <;> simp [gPoly, evalAlg]

lemma isBihomogClosed_graph_gMor (ε : ℂ) :
    IsBihomogClosed { p : ProjSpace 1 × ProjSpace 2 |
      ∃ v : uVar.carrier, p = (v.1, ((gMor ε).toContinuousMap v).1) } := by
  classical
  let inlP : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) ℂ := fun i =>
    MvPolynomial.rename Sum.inl (gPoly ε i)
  let cross : Fin 3 × Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) ℂ := fun ij =>
    inlP ij.1 * MvPolynomial.X (Sum.inr ij.2) - inlP ij.2 * MvPolynomial.X (Sum.inr ij.1)
  have hbihom : ∀ ij : Fin 3 × Fin 3,
      ∀ m ∈ (cross ij).support,
        (∑ i : Fin 2, m (Sum.inl i)) = 2 ∧ (∑ j : Fin 3, m (Sum.inr j)) = 1 := by
    have hterm : ∀ (a b : Fin 3) (m : (Fin 2 ⊕ Fin 3) →₀ ℕ),
        m ∈ (inlP a * MvPolynomial.X (Sum.inr b)).support →
          (∑ i : Fin 2, m (Sum.inl i)) = 2 ∧ (∑ j : Fin 3, m (Sum.inr j)) = 1 := by
      intro a b m hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have hm₂_eq : m₂ = Finsupp.single (Sum.inr b) 1 := by
        have : (MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin 2 ⊕ Fin 3) ℂ).support =
            {Finsupp.single (Sum.inr b) 1} := MvPolynomial.support_X (R := ℂ)
        rw [this, Finset.mem_singleton] at hm₂
        exact hm₂
      rw [hm₂_eq]
      obtain ⟨k, hk, hk_eq⟩ : ∃ k ∈ (gPoly ε a).support,
          k.mapDomain Sum.inl = m₁ := by
        have hsup : (inlP a).support = (gPoly ε a).support.image (Finsupp.mapDomain Sum.inl) :=
          MvPolynomial.support_rename_of_injective Sum.inl_injective
        exact Finset.mem_image.mp (hsup ▸ hm₁)
      rw [← hk_eq]
      have hdeg : (∑ i : Fin 2, k i) = 2 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
          gPoly_homog ε a (MvPolynomial.mem_support_iff.mp hk)
      constructor
      · simp [Finsupp.mapDomain_apply Sum.inl_injective, hdeg]
      · have h0 : ∀ j : Fin 3, (Finsupp.mapDomain Sum.inl k) (Sum.inr j) = 0 := fun j =>
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)
        simp [h0, Finsupp.single_apply]
    intro ij m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_sub (σ := Fin 2 ⊕ Fin 3) _ _ hm) with h1 | h2
    · exact hterm ij.1 ij.2 m h1
    · exact hterm ij.2 ij.1 m h2
  refine ⟨Finset.univ.image cross, ?_, ?_⟩
  · intro H hH
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hH
    exact ⟨2, 1, hbihom ij⟩
  · ext ⟨p₁, p₂⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · rintro ⟨v, hv⟩ u w hu hw ⟨i, j⟩
      have hp1 : v.1 = p₁ := (congrArg Prod.fst hv).symm
      have hp2 : ((gMor ε).toContinuousMap v).1 = p₂ := (congrArg Prod.snd hv).symm
      have hg := congrArg Subtype.val (gMor_spec ε v u (hu.trans hp1.symm))
      obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq ((hg.symm.trans hp2).trans hw.symm)
      simp only [cross, inlP, map_sub, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X]
      have hsum : (Sum.elim u.1 w.1 ∘ Sum.inl) = u.1 := rfl
      rw [hsum]
      have hwi : Sum.elim u.1 w.1 (Sum.inr i) = (c : ℂ) * MvPolynomial.eval u.1 (gPoly ε i) := by
        change w.1 i = _; rw [congrFun (gPoly_eval ε u.1) i]; exact (congrFun hc i).symm
      have hwj : Sum.elim u.1 w.1 (Sum.inr j) = (c : ℂ) * MvPolynomial.eval u.1 (gPoly ε j) := by
        change w.1 j = _; rw [congrFun (gPoly_eval ε u.1) j]; exact (congrFun hc j).symm
      rw [hwi, hwj]
      ring
    · intro hall
      refine ⟨⟨p₁, by simp [uVar_carrier]⟩, Prod.ext rfl ?_⟩
      obtain ⟨u, hu⟩ := Quotient.exists_rep p₁
      obtain ⟨w, hw⟩ := Quotient.exists_rep p₂
      rw [congrArg Subtype.val (gMor_spec ε ⟨p₁, by simp [uVar_carrier]⟩ u hu), ← hw]
      refine (localRep_cross_eq (gVec_ne_zero ε u.2) w.2 fun i j => ?_).symm
      have h := hall u w hu hw (i, j)
      simp only [cross, inlP, map_sub, map_mul, MvPolynomial.eval_rename,
        MvPolynomial.eval_X] at h
      have hsum : (Sum.elim u.1 w.1 ∘ Sum.inl) = u.1 := rfl
      rw [hsum, congrFun (gPoly_eval ε u.1) i, congrFun (gPoly_eval ε u.1) j] at h
      exact h

lemma hasGraphDegreeLE_gMor (ε : ℂ) : HasGraphDegreeLE 1 (gMor ε) 3 := by
  intro L hfin
  let gr : Set (ProjSpace 1 × ProjSpace 2) :=
    { p | ∃ v : uVar.carrier, p = (v.1, ((gMor ε).toContinuousMap v).1) }
  have hcl_sub : graphZariskiClosure (gMor ε) ⊆ gr :=
    Set.sInter_subset_of_mem ⟨isBihomogClosed_graph_gMor ε, fun v => ⟨v, rfl⟩⟩
  have hgr_sub : gr ⊆ graphZariskiClosure (gMor ε) := by
    rintro _ ⟨v, rfl⟩ T ⟨_, hT⟩
    exact hT v
  let c0 : ℂ := L 0 0 0 + ε * L 0 0 2
  let c1 : ℂ := L 0 1 0 + ε * L 0 1 2
  let c2 : ℂ := -L 0 0 2
  let c3 : ℂ := -L 0 1 2
  let q : Polynomial ℂ := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
    Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3
  have hslice : ∀ (u : Fin 2 → ℂ),
      (∑ i : Fin 2, ∑ j : Fin 3,
        L 0 i j * u i * (![u 0 ^ 2, 0, -(u 1 ^ 2 - ε * u 0 ^ 2)] : Fin 3 → ℂ) j) =
      c0 * u 0 ^ 3 + c1 * u 0 ^ 2 * u 1 + c2 * u 0 * u 1 ^ 2 + c3 * u 1 ^ 3 := by
    intro u
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val, c0, c1, c2, c3]
    ring
  let phi : ℂ → ProjSpace 1 × ProjSpace 2 := fun z =>
    let p : uVar.carrier := ⟨mkProj ![1, z] (vec2_ne_zero_left z), by simp [uVar_carrier]⟩
    (p.1, ((gMor ε).toContinuousMap p).1)
  have hphi_inj : Function.Injective phi := by
    intro z₁ z₂ h
    have h1 : mkProj ![1, z₁] (vec2_ne_zero_left z₁) = mkProj ![1, z₂] (vec2_ne_zero_left z₂) :=
      congrArg Prod.fst h
    obtain ⟨c, hc⟩ := (mkProj_eq_iff _ _).mp h1
    have hc1 : (c : ℂ) = 1 := by simpa using congrFun hc 0
    have := congrFun hc 1
    simpa [hc1] using this
  by_cases hq0 : q = 0
  · exfalso
    refine Set.infinite_univ.not_finite (hfin.subset ?_ |>.of_finite_image hphi_inj.injOn)
    rintro _ ⟨z, _, rfl⟩
    refine ⟨hgr_sub ⟨_, rfl⟩, fun u w hu hw l => ?_⟩
    fin_cases l
    let p : uVar.carrier := ⟨mkProj ![1, z] (vec2_ne_zero_left z), by simp [uVar_carrier]⟩
    obtain ⟨a, ha⟩ := eq_smul_of_quotient_mk_eq (rfl.trans hu.symm :
      Quotient.mk'' ⟨![1, z], vec2_ne_zero_left z⟩ = Quotient.mk'' u)
    have hgp := congrArg Subtype.val (gMor_spec ε p ⟨![1, z], vec2_ne_zero_left z⟩ rfl)
    obtain ⟨b, hb⟩ := eq_smul_of_quotient_mk_eq (hgp.symm.trans hw.symm)
    have hu_eq : ∀ i, u.1 i = (a : ℂ) * (![(1 : ℂ), z] i) := fun i => by
      simpa using (congrFun ha i).symm
    have hw_eq : ∀ j, w.1 j = (b : ℂ) *
        (![(1 : ℂ) ^ 2, 0, -(z ^ 2 - ε * 1 ^ 2)] : Fin 3 → ℂ) j := fun j => by
      simpa using (congrFun hb j).symm
    have hpull : (∑ i : Fin 2, ∑ j : Fin 3, L 0 i j * u.1 i * w.1 j) =
        (a : ℂ) * (b : ℂ) * (∑ i : Fin 2, ∑ j : Fin 3, L 0 i j * (![(1 : ℂ), z] i) *
          (![(1 : ℂ) ^ 2, 0, -(z ^ 2 - ε * 1 ^ 2)] : Fin 3 → ℂ) j) := by
      simp only [hu_eq, hw_eq, Fin.sum_univ_two, Fin.sum_univ_three]; ring
    change (∑ i : Fin 2, ∑ j : Fin 3, L 0 i j * u.1 i * w.1 j) = 0
    have hs1 : (∑ i : Fin 2, ∑ j : Fin 3, L 0 i j * (![(1 : ℂ), z] i) *
        (![(1 : ℂ) ^ 2, 0, -(z ^ 2 - ε * 1 ^ 2)] : Fin 3 → ℂ) j) =
        c0 * 1 ^ 3 + c1 * 1 ^ 2 * z + c2 * 1 * z ^ 2 + c3 * z ^ 3 := hslice ![1, z]
    rw [hpull, hs1]
    have hqz : Polynomial.eval z q = 0 := by simp [hq0]
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at hqz
    have h0 : c0 * 1 ^ 3 + c1 * 1 ^ 2 * z + c2 * 1 * z ^ 2 + c3 * z ^ 3 = 0 := by
      linear_combination hqz
    rw [h0, mul_zero]
  · classical
    let pInf : uVar.carrier := ⟨mkProj ![0, 1] (vec2_ne_zero_right 0), by simp [uVar_carrier]⟩
    let ptInf : ProjSpace 1 × ProjSpace 2 := (pInf.1, ((gMor ε).toContinuousMap pInf).1)
    have hmem_cases : ∀ x ∈ graphZariskiClosure (gMor ε) ∩ segreLinearSlice 1 L,
        (x = ptInf ∧ c3 = 0) ∨ x ∈ phi '' (q.roots.toFinset : Set ℂ) := by
      intro x ⟨hxcl, hxsl⟩
      obtain ⟨v, rfl⟩ := hcl_sub hxcl
      obtain ⟨u, hu⟩ := Quotient.exists_rep v.1
      by_cases hu0 : u.1 0 = 0
      · left
        have hu1 : u.1 1 ≠ 0 := fun h1 => u.2 (by funext i; fin_cases i <;> assumption)
        have hveq : v = pInf := by
          apply Subtype.ext
          rw [← hu]
          refine Quotient.sound ⟨Units.mk0 (u.1 1)⁻¹ (inv_ne_zero hu1), ?_⟩
          funext i; fin_cases i <;> simp [hu0, inv_mul_cancel₀ hu1]
        refine ⟨by rw [hveq], ?_⟩
        have hgp := congrArg Subtype.val (gMor_spec ε pInf ⟨![0, 1], vec2_ne_zero_right 0⟩ rfl)
        have h0 := hxsl ⟨![0, 1], vec2_ne_zero_right 0⟩
          ⟨_, gVec_ne_zero ε (vec2_ne_zero_right 0)⟩
          (by rw [hveq]; rfl) (by rw [hveq, hgp]; rfl) 0
        rw [hslice ![0, 1]] at h0
        simpa using h0
      · right
        let z : ℂ := u.1 1 / u.1 0
        have hveq : v.1 = mkProj ![1, z] (vec2_ne_zero_left z) := by
          rw [← hu]
          refine Quotient.sound ⟨Units.mk0 (u.1 0)⁻¹ (inv_ne_zero hu0), ?_⟩
          funext i; fin_cases i
          · simp [inv_mul_cancel₀ hu0]
          · simp [z, div_eq_inv_mul, smul_eq_mul]
        have hvsub : v = ⟨mkProj ![1, z] (vec2_ne_zero_left z), by simp [uVar_carrier]⟩ :=
          Subtype.ext hveq
        refine ⟨z, ?_, by rw [hvsub]⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot]
        have hgp := congrArg Subtype.val (gMor_spec ε v ⟨![1, z], vec2_ne_zero_left z⟩ hveq.symm)
        have h0 := hxsl ⟨![1, z], vec2_ne_zero_left z⟩
          ⟨_, gVec_ne_zero ε (vec2_ne_zero_left z)⟩ hveq.symm hgp.symm 0
        rw [hslice ![1, z]] at h0
        have h0' : c0 * 1 ^ 3 + c1 * 1 ^ 2 * z + c2 * 1 * z ^ 2 + c3 * z ^ 3 = 0 := h0
        simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination h0'
    by_cases hc3 : c3 = 0
    · have hdeg2 : q.natDegree ≤ 2 := by
        have hqeq : q = (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X ^ 1) +
            Polynomial.C c2 * Polynomial.X ^ 2 := by simp [q, hc3]
        rw [hqeq]
        refine (Polynomial.natDegree_add_le _ _).trans
          (max_le ?_ (Polynomial.natDegree_C_mul_X_pow_le c2 2))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_C c0 ▸ Nat.zero_le 2
        · exact (Polynomial.natDegree_C_mul_X_pow_le c1 1).trans (by norm_num)
      let S : Finset (ProjSpace 1 × ProjSpace 2) :=
        insert ptInf (q.roots.toFinset.image phi)
      have hsub : graphZariskiClosure (gMor ε) ∩ segreLinearSlice 1 L ⊆ (S : Set _) := by
        intro x hx
        rcases hmem_cases x hx with ⟨rfl, _⟩ | hphi
        · simp [S]
        · simp only [S, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff]
          exact Or.inr hphi
      have hcard : S.card ≤ 3 := by
        calc
          S.card ≤ (q.roots.toFinset.image phi).card + 1 := Finset.card_insert_le _ _
          _ ≤ q.roots.toFinset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ q.roots.card + 1 := Nat.add_le_add_right (Multiset.toFinset_card_le _) 1
          _ ≤ q.natDegree + 1 := Nat.add_le_add_right (Polynomial.card_roots' q) 1
          _ ≤ 3 := by omega
      exact (Set.ncard_le_ncard hsub S.finite_toSet).trans (by simpa using hcard)
    · let S : Finset (ProjSpace 1 × ProjSpace 2) := q.roots.toFinset.image phi
      have hdeg3 : q.natDegree ≤ 3 := by
        have hqeq : q = ((Polynomial.C c0 + Polynomial.C c1 * Polynomial.X ^ 1) +
            Polynomial.C c2 * Polynomial.X ^ 2) + Polynomial.C c3 * Polynomial.X ^ 3 := by simp [q]
        rw [hqeq]
        refine (Polynomial.natDegree_add_le _ _).trans
          (max_le ?_ (Polynomial.natDegree_C_mul_X_pow_le c3 3))
        refine (Polynomial.natDegree_add_le _ _).trans
          (max_le ?_ ((Polynomial.natDegree_C_mul_X_pow_le c2 2).trans (by norm_num)))
        refine (Polynomial.natDegree_add_le _ _).trans
          (max_le ?_ ((Polynomial.natDegree_C_mul_X_pow_le c1 1).trans (by norm_num)))
        exact Polynomial.natDegree_C c0 ▸ Nat.zero_le 3
      have hsub : graphZariskiClosure (gMor ε) ∩ segreLinearSlice 1 L ⊆ (S : Set _) := by
        intro x hx
        rcases hmem_cases x hx with ⟨_, h0⟩ | hphi
        · exact absurd h0 hc3
        · simpa [S] using hphi
      have hcard : S.card ≤ 3 := by
        calc
          S.card ≤ q.roots.toFinset.card := Finset.card_image_le
          _ ≤ q.roots.card := Multiset.toFinset_card_le _
          _ ≤ q.natDegree := Polynomial.card_roots' q
          _ ≤ 3 := hdeg3
      exact (Set.ncard_le_ncard hsub S.finite_toSet).trans (by simpa using hcard)

lemma continuous_gMor_uncurry :
    Continuous (fun p : uVar.carrier × ℂ => (gMor p.2).toContinuousMap p.1) := by
  let qMap : { u : Fin 2 → ℂ // u ≠ 0 } → ProjSpace 1 := Quotient.mk''
  have hqopen : IsOpenMap qMap := by
    intro U hU
    refine isOpen_proj_of_preimage ?_
    have hEq : { u : { u : Fin 2 → ℂ // u ≠ 0 } | (Quotient.mk'' u : ProjSpace 1) ∈ qMap '' U } =
        ⋃ c : ℂˣ, (fun u : { u : Fin 2 → ℂ // u ≠ 0 } =>
          (⟨(c : ℂ) • u.1, smul_ne_zero c.ne_zero u.2⟩ : { u : Fin 2 → ℂ // u ≠ 0 })) ⁻¹' U := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Set.mem_iUnion, qMap]
      constructor
      · rintro ⟨w, hw, hwu⟩
        obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq hwu.symm
        refine ⟨c, ?_⟩
        convert hw using 1
        exact Subtype.ext hc
      · rintro ⟨c, hc⟩
        exact ⟨⟨(c : ℂ) • u.1, _⟩, hc, Quotient.sound ⟨c⁻¹, inv_smul_smul c u.1⟩⟩
    rw [hEq]
    refine isOpen_iUnion fun c => hU.preimage ?_
    exact Continuous.subtype_mk ((continuous_const : Continuous fun _ => (c : ℂ)).smul
      continuous_subtype_val) _
  let subEquiv : uVar.carrier ≃ₜ ProjSpace 1 :=
    (Homeomorph.setCongr uVar_carrier).trans (Homeomorph.Set.univ (ProjSpace 1))
  let qU : { u : Fin 2 → ℂ // u ≠ 0 } → uVar.carrier := subEquiv.symm ∘ qMap
  have hqU_open : IsOpenMap qU := subEquiv.symm.isOpenMap.comp hqopen
  have hprod : Topology.IsQuotientMap (Prod.map qU (id : ℂ → ℂ)) :=
    (hqU_open.prodMap IsOpenMap.id).isQuotientMap
      ((subEquiv.symm.continuous.comp continuous_quotient_mk').prodMap continuous_id)
      ((subEquiv.symm.surjective.comp Quotient.mk''_surjective).prodMap Function.surjective_id)
  rw [hprod.continuous_iff]
  have hcomp : ((fun p : uVar.carrier × ℂ => (gMor p.2).toContinuousMap p.1) ∘
      Prod.map qU (id : ℂ → ℂ)) =
      fun x : { u : Fin 2 → ℂ // u ≠ 0 } × ℂ =>
        ⟨mkProj ![x.1.1 0 ^ 2, 0, -(x.1.1 1 ^ 2 - x.2 * x.1.1 0 ^ 2)]
          (gVec_ne_zero x.2 x.1.2), Set.mem_univ _⟩ := by
    funext ⟨u, ε⟩
    exact gMor_spec ε (qU u) u rfl
  rw [hcomp]
  refine Continuous.subtype_mk ?_ _
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  have hu0 : Continuous (fun x : { u : Fin 2 → ℂ // u ≠ 0 } × ℂ => x.1.1 0) :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
  have hu1 : Continuous (fun x : { u : Fin 2 → ℂ // u ≠ 0 } × ℂ => x.1.1 1) :=
    (continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact hu0.pow 2
  · exact continuous_const
  · exact ((hu1.pow 2).sub (continuous_snd.mul (hu0.pow 2))).neg

lemma continuous_of_uncurry_gen {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (G : A → C(B, C)) (hG : Continuous (fun p : B × A => G p.2 p.1)) :
    Continuous G :=
  ContinuousMap.continuous_of_continuous_uncurry G (hG.comp continuous_swap)

lemma continuous_gMor_compactOpen :
    Continuous (fun ε : ℂ => (gMor ε).toContinuousMap) :=
  continuous_of_uncurry_gen (fun ε => (gMor ε).toContinuousMap) continuous_gMor_uncurry

lemma tendsto_gMor_seq :
    Filter.Tendsto
      (fun m : ℕ => (gMor (((m : ℂ)⁻¹) ^ 2)).toContinuousMap)
      Filter.atTop (nhds (gMor 0).toContinuousMap) := by
  have hinv : Filter.Tendsto (fun m : ℕ => ((m : ℂ)⁻¹) ^ 2) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ)⁻¹ : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun m : ℕ => (m : ℂ)⁻¹) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun m : ℕ => (((m : ℝ)⁻¹ : ℝ) : ℂ)) Filter.atTop
          (nhds ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp h1
      simpa using h0
    simpa using h2.pow 2
  exact (continuous_gMor_compactOpen.tendsto 0).comp hinv

abbrev PosIdx : Type := { m : ℕ // 1 ≤ m }

noncomputable def aParam (m : PosIdx) : ℂ := ((m.1 : ℂ)⁻¹)

lemma aParam_ne_zero (m : PosIdx) : aParam m ≠ 0 := by
  have hm : (m.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact inv_ne_zero hm

noncomputable def conicPoly (a : ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 2 + MvPolynomial.C (a ^ 2) * MvPolynomial.X 0 ^ 2

lemma conicPoly_homog (a : ℂ) : (conicPoly a).IsHomogeneous 2 := by
  have h0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow 2
  have h1 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).pow 2
  have h2 : (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow 2
  exact (h2.sub h1).add (c_mul_homog (MvPolynomial.isHomogeneous_C _ _) h0)

noncomputable def remConicPoly : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 2

lemma remConicPoly_homog : remConicPoly.IsHomogeneous 2 :=
  (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 2)

lemma isProjVariety_conic {a : ℂ} (ha : a ≠ 0) :
    IsProjVariety { p : ProjSpace 2 | projVanishes (conicPoly a) p } := by
  have hcl : IsProjClosed { p : ProjSpace 2 | projVanishes (conicPoly a) p } :=
    ⟨{conicPoly a}, fun P hP => ⟨2, Finset.mem_singleton.mp hP ▸ conicPoly_homog a⟩, by
      ext p; simp⟩
  let param : (Fin 2 → ℂ) → Fin 3 → ℂ := fun t =>
    ![2 * t 0 * t 1, t 0 ^ 2 + a ^ 2 * t 1 ^ 2, t 0 ^ 2 - a ^ 2 * t 1 ^ 2]
  let paramP : Fin 3 → MvPolynomial (Fin 2) ℂ :=
    ![MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1,
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C (a ^ 2) * MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 0 ^ 2 - MvPolynomial.C (a ^ 2) * MvPolynomial.X 1 ^ 2]
  have hne : ∀ {t : Fin 2 → ℂ}, t ≠ 0 → param t ≠ 0 := by
    intro t ht h0
    have h00 : 2 * t 0 * t 1 = 0 := by simpa [param] using congrFun h0 0
    have h01 : t 0 ^ 2 + a ^ 2 * t 1 ^ 2 = 0 := by simpa [param] using congrFun h0 1
    rcases mul_eq_zero.mp h00 with h20 | ht1
    · have ht0 : t 0 = 0 := (mul_eq_zero.mp h20).resolve_left (by norm_num)
      rw [ht0, zero_pow two_ne_zero, zero_add] at h01
      have ht1 : t 1 = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h01).resolve_left (pow_ne_zero 2 ha))
      exact ht (by funext i; fin_cases i <;> assumption)
    · rw [ht1, zero_pow two_ne_zero, mul_zero, add_zero] at h01
      have ht0 : t 0 = 0 := eq_zero_of_pow_eq_zero h01
      exact ht (by funext i; fin_cases i <;> assumption)
  refine isProjVariety_of_param hcl param paramP
    (fun t j => by fin_cases j <;> simp [param, paramP]) hne ?_ ?_
  · intro t ht
    rw [Set.mem_ofPred_eq, projVanishes_mkProj_iff (conicPoly_homog a)]
    simp only [conicPoly, evalAlg_complex, map_add, map_sub, map_mul, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C, param, Matrix.cons_val]
    ring
  · intro x hx
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    have hrel : z.1 2 ^ 2 - z.1 1 ^ 2 + a ^ 2 * z.1 0 ^ 2 = 0 := by
      simpa [conicPoly, evalAlg_complex] using
        (projVanishes_mkProj_iff (conicPoly_homog a) z.2).mp hx
    by_cases h12 : z.1 1 + z.1 2 ≠ 0
    · let t : Fin 2 → ℂ := ![z.1 1 + z.1 2, z.1 0]
      have ht : t ≠ 0 := fun h => h12 (by simpa [t] using congrFun h 0)
      have hsc : (2 * (z.1 1 + z.1 2))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) h12)
      refine ⟨t, ht, Quotient.sound ⟨Units.mk0 _ hsc, ?_⟩⟩
      have ha2 : a ^ 2 * z.1 0 ^ 2 = (z.1 1 - z.1 2) * (z.1 1 + z.1 2) := by
        linear_combination hrel
      have h212 : 2 * (z.1 1 + z.1 2) ≠ 0 := mul_ne_zero two_ne_zero h12
      funext j
      fin_cases j
      · change (2 * (z.1 1 + z.1 2))⁻¹ * (2 * (z.1 1 + z.1 2) * z.1 0) = z.1 0
        rw [inv_mul_cancel_left₀ h212]
      · change (2 * (z.1 1 + z.1 2))⁻¹ * ((z.1 1 + z.1 2) ^ 2 + a ^ 2 * z.1 0 ^ 2) = z.1 1
        rw [ha2, inv_mul_eq_div, div_eq_iff h212]; ring
      · change (2 * (z.1 1 + z.1 2))⁻¹ * ((z.1 1 + z.1 2) ^ 2 - a ^ 2 * z.1 0 ^ 2) = z.1 2
        rw [ha2, inv_mul_eq_div, div_eq_iff h212]; ring
    · push Not at h12
      have hz2 : z.1 2 = -z.1 1 := by linear_combination h12
      rw [hz2] at hrel
      have hz0sq : a ^ 2 * z.1 0 ^ 2 = 0 := by linear_combination hrel
      have hz0 : z.1 0 = 0 := eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp hz0sq).resolve_left (pow_ne_zero 2 ha))
      have hz1 : z.1 1 ≠ 0 := fun h1 => z.2 (by funext j; fin_cases j <;> simp [hz0, h1, hz2])
      let t : Fin 2 → ℂ := ![0, 1]
      have ht : t ≠ 0 := vec2_ne_zero_right 0
      refine ⟨t, ht, Quotient.sound ⟨Units.mk0 (z.1 1 / a ^ 2)
        (div_ne_zero hz1 (pow_ne_zero 2 ha)), ?_⟩⟩
      funext j
      fin_cases j
      · simp [param, t, hz0]
      · simp [param, t, smul_eq_mul, div_mul_cancel₀ _ (pow_ne_zero 2 ha)]
      · simp [param, t, hz2, smul_eq_mul, div_mul_cancel₀ _ (pow_ne_zero 2 ha)]

noncomputable def conicVar (m : PosIdx) : QuasiProjVar 2 where
  closureSet := { p | projVanishes (conicPoly (aParam m)) p }
  removedSet := { p | projVanishes remConicPoly p }
  isVariety := isProjVariety_conic (aParam_ne_zero m)
  isClosed_removed :=
    ⟨{remConicPoly}, fun P hP => ⟨2, Finset.mem_singleton.mp hP ▸ remConicPoly_homog⟩, by
      ext p; simp⟩
  carrier_nonempty := by
    let v : Fin 3 → ℂ := ![1, 0, Complex.I * aParam m]
    have hv : v ≠ 0 := fun h => one_ne_zero (α := ℂ) (congrFun h 0)
    refine ⟨mkProj v hv, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, projVanishes_mkProj_iff (conicPoly_homog _)]
      simp [conicPoly, evalAlg_complex, v, mul_pow]
    · rw [Set.mem_ofPred_eq, projVanishes_mkProj_iff remConicPoly_homog]
      simp [remConicPoly, evalAlg_complex, v, Complex.I_ne_zero, aParam_ne_zero m]

lemma conicVar_mem_iff (m : PosIdx) {z : Fin 3 → ℂ} (hz : z ≠ 0) :
    mkProj z hz ∈ (conicVar m).carrier ↔
      z 2 ^ 2 - z 1 ^ 2 + aParam m ^ 2 * z 0 ^ 2 = 0 ∧ z 0 ≠ 0 ∧ z 2 ≠ 0 := by
  change projVanishes (conicPoly (aParam m)) (mkProj z hz) ∧
      ¬ projVanishes remConicPoly (mkProj z hz) ↔ _
  rw [projVanishes_mkProj_iff (conicPoly_homog _), projVanishes_mkProj_iff remConicPoly_homog]
  simp [evalAlg_complex, conicPoly, remConicPoly, mul_eq_zero, not_or]

noncomputable def conicProjPoly : Fin 2 → MvPolynomial (Fin 3) ℂ :=
  ![MvPolynomial.X 0, MvPolynomial.X 1]

lemma conicProj_hne (m : PosIdx) (w : (conicVar m).carrier)
    (u : { u : Fin 3 → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1) :
    (fun j => MvPolynomial.eval u.1 (conicProjPoly j)) ≠ 0 := by
  have hw := w.2; rw [← hu] at hw
  have hu0 := ((conicVar_mem_iff m u.2).mp hw).2.1
  intro h0
  exact hu0 (by simpa [conicProjPoly] using congrFun h0 0)

noncomputable def conicProj (m : PosIdx) : RegMor (conicVar m).carrier uVar.carrier :=
  (mkGlobalRegMor 1 conicProjPoly
    (fun j => by fin_cases j <;> exact MvPolynomial.isHomogeneous_X ℂ _)
    (conicProj_hne m) (fun _ _ _ => by simp [uVar_carrier])).choose

lemma conicProj_rep (m : PosIdx) :
    IsLocalHomogRep (conicProj m).toContinuousMap 1 0 1 conicProjPoly :=
  (mkGlobalRegMor 1 conicProjPoly
    (fun j => by fin_cases j <;> exact MvPolynomial.isHomogeneous_X ℂ _)
    (conicProj_hne m) (fun _ _ _ => by simp [uVar_carrier])).choose_spec

lemma conicProj_spec (m : PosIdx) (w : (conicVar m).carrier)
    (u : { u : Fin 3 → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1) :
    ∃ hne : (![u.1 0, u.1 1] : Fin 2 → ℂ) ≠ 0,
      ((conicProj m).toContinuousMap w).1 = mkProj ![u.1 0, u.1 1] hne := by
  obtain ⟨hne', heq⟩ := (conicProj_rep m).2.2 w u hu (by simp)
  have hEq : (fun j => MvPolynomial.eval u.1 (conicProjPoly j)) = ![u.1 0, u.1 1] := by
    funext j; fin_cases j <;> simp [conicProjPoly]
  exact ⟨hEq ▸ hne',
    heq.trans (by unfold mkProj; exact congrArg Quotient.mk'' (Subtype.ext hEq))⟩

lemma half_exp_log_spec {w : ℂ} (hw : ‖w - 1‖ < 1) :
    let s := Complex.exp (((2 : ℂ)⁻¹) * Complex.log w)
    w ∈ Complex.slitPlane ∧ s ≠ 0 ∧ s ^ 2 = w ∧ 0 < s.re := by
  have hre : 0 < w.re := by
    have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1)
    linarith [abs_lt.mp (lt_of_le_of_lt h1 hw)]
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hslit
  intro s
  refine ⟨hslit, Complex.exp_ne_zero _, ?_, ?_⟩
  · simp only [s, ← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * ((2 : ℂ)⁻¹ * Complex.log w) = Complex.log w := by
      push_cast; ring
    rw [hmul, Complex.exp_log hw0]
  · simp only [s, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have him1 : (Complex.log w).im < Real.pi := by
      have hle : (Complex.log w).im ≤ Real.pi := Complex.log_im w ▸ Complex.arg_le_pi w
      refine lt_of_le_of_ne hle fun heq => ?_
      rw [Complex.log_im] at heq
      linarith [(Complex.arg_eq_pi_iff.mp heq).1]
    have him2 : -Real.pi < (Complex.log w).im := Complex.neg_pi_lt_log_im w
    have him_half : ((2 : ℂ)⁻¹ * Complex.log w).im = (Complex.log w).im / 2 := by
      rw [Complex.mul_im]
      norm_num
      ring
    rw [him_half]
    constructor <;> linarith

lemma isEtaleMor_conicProj (m : PosIdx) : IsEtaleMor (conicProj m) := by
  intro v
  obtain ⟨z₀, hz₀⟩ := Quotient.exists_rep v.1
  have hvmem : z₀.1 2 ^ 2 - z₀.1 1 ^ 2 + aParam m ^ 2 * z₀.1 0 ^ 2 = 0 ∧
      z₀.1 0 ≠ 0 ∧ z₀.1 2 ≠ 0 := by
    have hv2 := v.2; rw [← hz₀] at hv2; exact (conicVar_mem_iff m z₀.2).mp hv2
  let t₀ : ℂ := z₀.1 1 / z₀.1 0
  let y₀ : ℂ := z₀.1 2 / z₀.1 0
  have hy₀ : y₀ ≠ 0 := div_ne_zero hvmem.2.2 hvmem.2.1
  have hy₀_sq : y₀ ^ 2 = t₀ ^ 2 - aParam m ^ 2 := by
    have hz02 : z₀.1 0 ^ 2 ≠ 0 := pow_ne_zero 2 hvmem.2.1
    have h1 : z₀.1 2 ^ 2 = z₀.1 1 ^ 2 - aParam m ^ 2 * z₀.1 0 ^ 2 := by
      linear_combination hvmem.1
    simp only [y₀, t₀, div_pow, h1, sub_div, mul_div_cancel_right₀ _ hz02]
  let wFn : ℂ → ℂ := fun t => (t ^ 2 - aParam m ^ 2) / y₀ ^ 2
  have hwFn_t0 : wFn t₀ = 1 := by simp [wFn, ← hy₀_sq, div_self (pow_ne_zero 2 hy₀)]
  let sFn : ℂ → ℂ := fun t => y₀ * Complex.exp ((2 : ℂ)⁻¹ * Complex.log (wFn t))
  let W : Set uVar.carrier :=
    { u | ∀ x : { x : Fin 2 → ℂ // x ≠ 0 }, Quotient.mk'' x = u.1 →
        x.1 0 ≠ 0 ∧ ‖wFn (x.1 1 / x.1 0) - 1‖ < 1 }
  have hW_iff : ∀ (u : uVar.carrier) (x : { x : Fin 2 → ℂ // x ≠ 0 }),
      Quotient.mk'' x = u.1 → (u ∈ W ↔ x.1 0 ≠ 0 ∧ ‖wFn (x.1 1 / x.1 0) - 1‖ < 1) := by
    intro u x hx
    refine ⟨fun hu => hu x hx, fun ⟨hx0, hxn⟩ x' hx' => ?_⟩
    obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (hx.trans hx'.symm)
    have h0 : x'.1 0 = (c : ℂ) * x.1 0 := by simpa using (congrFun hc 0).symm
    have h1 : x'.1 1 = (c : ℂ) * x.1 1 := by simpa using (congrFun hc 1).symm
    exact ⟨h0 ▸ mul_ne_zero c.ne_zero hx0, by rwa [h0, h1, mul_div_mul_left _ _ c.ne_zero]⟩
  have hW_open : IsOpen W := by
    rw [isOpen_induced_iff]
    let W₀ : Set (ProjSpace 1) :=
      { p | ∀ x : { x : Fin 2 → ℂ // x ≠ 0 }, Quotient.mk'' x = p →
          x.1 0 ≠ 0 ∧ ‖wFn (x.1 1 / x.1 0) - 1‖ < 1 }
    refine ⟨W₀, ?_, rfl⟩
    refine isOpen_proj_of_preimage ?_
    have hEq : { x : { x : Fin 2 → ℂ // x ≠ 0 } | (Quotient.mk'' x : ProjSpace 1) ∈ W₀ } =
        { x | x.1 0 ≠ 0 ∧ ‖wFn (x.1 1 / x.1 0) - 1‖ < 1 } := by
      ext x; exact hW_iff ⟨Quotient.mk'' x, by simp [uVar_carrier]⟩ x rfl
    rw [hEq]
    have hc0 : Continuous (fun x : { x : Fin 2 → ℂ // x ≠ 0 } => x.1 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have hc1 : Continuous (fun x : { x : Fin 2 → ℂ // x ≠ 0 } => x.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hw_cont : Continuous wFn :=
      ((continuous_id.pow 2).sub continuous_const).div_const _
    let U0 : Set { x : Fin 2 → ℂ // x ≠ 0 } := { x | x.1 0 ≠ 0 }
    have hU0 : IsOpen U0 := isOpen_ne.preimage hc0
    have hfn : ContinuousOn
        (fun x : { x : Fin 2 → ℂ // x ≠ 0 } => ‖wFn (x.1 1 / x.1 0) - 1‖) U0 :=
      ((hw_cont.comp_continuousOn (hc1.continuousOn.div hc0.continuousOn fun _ h => h)).sub
        continuousOn_const).norm
    obtain ⟨U1, hU1, hEq1⟩ := continuousOn_iff'.mp hfn (Set.Iio 1) isOpen_Iio
    have hEq2 : { x : { x : Fin 2 → ℂ // x ≠ 0 } | x.1 0 ≠ 0 ∧ ‖wFn (x.1 1 / x.1 0) - 1‖ < 1 } =
        U1 ∩ U0 := by
      ext x
      change (x ∈ U0 ∧ x ∈ (fun y : { x : Fin 2 → ℂ // x ≠ 0 } =>
        ‖wFn (y.1 1 / y.1 0) - 1‖) ⁻¹' Set.Iio 1) ↔ x ∈ U1 ∩ U0
      rw [and_comm, ← Set.mem_inter_iff, hEq1]
    rw [hEq2]
    exact hU1.inter hU0
  let O : Set (conicVar m).carrier :=
    { w | (conicProj m).toContinuousMap w ∈ W ∧
        ∀ z : { z : Fin 3 → ℂ // z ≠ 0 }, Quotient.mk'' z = w.1 →
          0 < ((z.1 2 / z.1 0) / y₀).re }
  have hO_re_iff : ∀ (w : (conicVar m).carrier) (z : { z : Fin 3 → ℂ // z ≠ 0 }),
      Quotient.mk'' z = w.1 →
      ((∀ z' : { z : Fin 3 → ℂ // z ≠ 0 }, Quotient.mk'' z' = w.1 →
        0 < ((z'.1 2 / z'.1 0) / y₀).re) ↔ 0 < ((z.1 2 / z.1 0) / y₀).re) := by
    intro w z hz
    refine ⟨fun h => h z hz, fun h z' hz' => ?_⟩
    obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (hz.trans hz'.symm)
    have h0 : z'.1 0 = (c : ℂ) * z.1 0 := by simpa using (congrFun hc 0).symm
    have h2 : z'.1 2 = (c : ℂ) * z.1 2 := by simpa using (congrFun hc 2).symm
    rwa [h0, h2, mul_div_mul_left _ _ c.ne_zero]
  have hO_open : IsOpen O := by
    refine (hW_open.preimage (conicProj m).toContinuousMap.continuous).inter
      (isOpen_induced_iff.mpr ?_)
    let R₀ : Set (ProjSpace 2) :=
      { p | ∀ z : { z : Fin 3 → ℂ // z ≠ 0 }, Quotient.mk'' z = p →
          z.1 0 ≠ 0 ∧ 0 < ((z.1 2 / z.1 0) / y₀).re }
    refine ⟨R₀, ?_, ?_⟩
    · refine isOpen_proj_of_preimage ?_
      have hEq : { z : { z : Fin 3 → ℂ // z ≠ 0 } | (Quotient.mk'' z : ProjSpace 2) ∈ R₀ } =
          { z | z.1 0 ≠ 0 ∧ 0 < ((z.1 2 / z.1 0) / y₀).re } := by
        ext z
        simp only [Set.mem_ofPred_eq, R₀]
        refine ⟨fun h => h z rfl, fun ⟨hz0, hre⟩ z' hz' => ?_⟩
        obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq hz'.symm
        have h0 : z'.1 0 = (c : ℂ) * z.1 0 := by simpa using (congrFun hc 0).symm
        have h2 : z'.1 2 = (c : ℂ) * z.1 2 := by simpa using (congrFun hc 2).symm
        exact ⟨h0 ▸ mul_ne_zero c.ne_zero hz0, by rwa [h0, h2, mul_div_mul_left _ _ c.ne_zero]⟩
      rw [hEq]
      have hc0 : Continuous (fun z : { z : Fin 3 → ℂ // z ≠ 0 } => z.1 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      have hc2 : Continuous (fun z : { z : Fin 3 → ℂ // z ≠ 0 } => z.1 2) :=
        (continuous_apply 2).comp continuous_subtype_val
      let U0 : Set { z : Fin 3 → ℂ // z ≠ 0 } := { z | z.1 0 ≠ 0 }
      have hfn : ContinuousOn
          (fun z : { z : Fin 3 → ℂ // z ≠ 0 } => ((z.1 2 / z.1 0) / y₀).re) U0 :=
        Complex.continuous_re.comp_continuousOn
          ((hc2.continuousOn.div hc0.continuousOn fun _ h => h).div_const y₀)
      obtain ⟨U1, hU1, hEq1⟩ := continuousOn_iff'.mp hfn (Set.Ioi 0) isOpen_Ioi
      have hEq2 : { z : { z : Fin 3 → ℂ // z ≠ 0 } | z.1 0 ≠ 0 ∧ 0 < ((z.1 2 / z.1 0) / y₀).re } =
          U1 ∩ U0 := by
        ext z
        change (z ∈ U0 ∧ z ∈ (fun w : { z : Fin 3 → ℂ // z ≠ 0 } =>
          ((w.1 2 / w.1 0) / y₀).re) ⁻¹' Set.Ioi 0) ↔ z ∈ U1 ∩ U0
        rw [and_comm, ← Set.mem_inter_iff, hEq1]
      rw [hEq2]
      exact hU1.inter (isOpen_ne.preimage hc0)
    · ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, R₀]
      refine ⟨fun h z hz => (h z hz).2, fun h z hz => ?_⟩
      have hw := w.2; rw [← hz] at hw
      exact ⟨((conicVar_mem_iff m z.2).mp hw).2.1, h z hz⟩
  have hπvW : (conicProj m).toContinuousMap v ∈ W := by
    obtain ⟨hne, heq⟩ := conicProj_spec m v z₀ hz₀
    refine (hW_iff _ ⟨![z₀.1 0, z₀.1 1], hne⟩ heq.symm).mpr ⟨hvmem.2.1, ?_⟩
    change ‖wFn t₀ - 1‖ < 1
    simp [hwFn_t0]
  have hvO : v ∈ O := ⟨hπvW, (hO_re_iff v z₀ hz₀).mpr (by
    change 0 < (y₀ / y₀).re; rw [div_self hy₀]; norm_num)⟩
  let toF : O → W := fun x => ⟨(conicProj m).toContinuousMap x.1, x.2.1⟩
  have hcont_to : Continuous toF :=
    Continuous.subtype_mk ((conicProj m).toContinuousMap.continuous.comp continuous_subtype_val) _
  let tCoord : W → ℂ := fun u =>
    let x := Quotient.out u.1.1
    x.1 1 / x.1 0
  have htCoord_eq : ∀ (u : W) (x : { x : Fin 2 → ℂ // x ≠ 0 }),
      Quotient.mk'' x = u.1.1 → tCoord u = x.1 1 / x.1 0 := by
    intro u x hx
    obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq ((Quotient.out_eq' u.1.1).trans hx.symm)
    have h0 : x.1 0 = (c : ℂ) * (Quotient.out u.1.1).1 0 := by simpa using (congrFun hc 0).symm
    have h1 : x.1 1 = (c : ℂ) * (Quotient.out u.1.1).1 1 := by simpa using (congrFun hc 1).symm
    simp only [tCoord, h0, h1, mul_div_mul_left _ _ c.ne_zero]
  have htCoord_norm : ∀ u : W, ‖wFn (tCoord u) - 1‖ < 1 := fun u =>
    (u.2 _ (Quotient.out_eq' u.1.1)).2
  have htCoord_cont : Continuous tCoord := by
    rw [continuous_def]
    intro T hT
    rw [isOpen_induced_iff]
    let S₁ : Set uVar.carrier :=
      { u | ∀ x : { x : Fin 2 → ℂ // x ≠ 0 }, Quotient.mk'' x = u.1 →
          x.1 0 ≠ 0 ∧ x.1 1 / x.1 0 ∈ T }
    refine ⟨S₁, ?_, ?_⟩
    · rw [isOpen_induced_iff]
      refine ⟨{ p | ∀ x : { x : Fin 2 → ℂ // x ≠ 0 }, Quotient.mk'' x = p →
          x.1 0 ≠ 0 ∧ x.1 1 / x.1 0 ∈ T }, ?_, rfl⟩
      refine isOpen_proj_of_preimage ?_
      have hEq : { x : { x : Fin 2 → ℂ // x ≠ 0 } |
          (Quotient.mk'' x : ProjSpace 1) ∈
            { p | ∀ x : { x : Fin 2 → ℂ // x ≠ 0 }, Quotient.mk'' x = p →
              x.1 0 ≠ 0 ∧ x.1 1 / x.1 0 ∈ T } } =
          { x | x.1 0 ≠ 0 ∧ x.1 1 / x.1 0 ∈ T } := by
        ext x
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun h => h x rfl, fun ⟨hx0, hxT⟩ x' hx' => ?_⟩
        obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq hx'.symm
        have h0 : x'.1 0 = (c : ℂ) * x.1 0 := by simpa using (congrFun hc 0).symm
        have h1 : x'.1 1 = (c : ℂ) * x.1 1 := by simpa using (congrFun hc 1).symm
        exact ⟨h0 ▸ mul_ne_zero c.ne_zero hx0, by rwa [h0, h1, mul_div_mul_left _ _ c.ne_zero]⟩
      rw [hEq]
      have hc0 : Continuous (fun x : { x : Fin 2 → ℂ // x ≠ 0 } => x.1 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      have hc1 : Continuous (fun x : { x : Fin 2 → ℂ // x ≠ 0 } => x.1 1) :=
        (continuous_apply 1).comp continuous_subtype_val
      obtain ⟨U1, hU1, hEq1⟩ := continuousOn_iff'.mp
        (hc1.continuousOn.div hc0.continuousOn fun _ (h : _ ≠ 0) => h) T hT
      have hEq2 : { x : { x : Fin 2 → ℂ // x ≠ 0 } | x.1 0 ≠ 0 ∧ x.1 1 / x.1 0 ∈ T } =
          U1 ∩ { x | x.1 0 ≠ 0 } := by
        ext x
        have hx := Set.ext_iff.mp hEq1 x
        exact and_comm.trans hx
      rw [hEq2]
      exact hU1.inter (isOpen_ne.preimage hc0)
    · ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₁]
      refine ⟨fun h => (h _ (Quotient.out_eq' u.1.1)).2, fun huT x hx => ?_⟩
      exact ⟨(u.2 x hx).1, (htCoord_eq u x hx) ▸ huT⟩
  have hvec3_ne : ∀ (t y : ℂ), (![(1 : ℂ), t, y] : Fin 3 → ℂ) ≠ 0 := by
    intro t y h; have := congrFun h 0; simp at this
  have hsFn_mem : ∀ u : W,
      mkProj ![1, tCoord u, sFn (tCoord u)] (hvec3_ne _ _) ∈ (conicVar m).carrier := by
    intro u
    obtain ⟨_, hs_ne, hs_sq, _⟩ := half_exp_log_spec (htCoord_norm u)
    rw [conicVar_mem_iff]
    refine ⟨?_, one_ne_zero, mul_ne_zero hy₀ hs_ne⟩
    have hsq : sFn (tCoord u) ^ 2 = tCoord u ^ 2 - aParam m ^ 2 := by
      simp only [sFn, mul_pow, hs_sq, wFn, mul_div_cancel₀ _ (pow_ne_zero 2 hy₀)]
    simp only [Matrix.cons_val, hsq]
    ring
  have hinv_proj : ∀ u : W,
      (conicProj m).toContinuousMap ⟨mkProj ![1, tCoord u, sFn (tCoord u)] (hvec3_ne _ _),
        hsFn_mem u⟩ = u.1 := by
    intro u
    apply Subtype.ext
    obtain ⟨hne, heq⟩ := conicProj_spec m ⟨_, hsFn_mem u⟩ ⟨_, hvec3_ne _ _⟩ rfl
    rw [heq]
    let x := Quotient.out u.1.1
    have hx : Quotient.mk'' x = u.1.1 := Quotient.out_eq' u.1.1
    have hx0 : x.1 0 ≠ 0 := (u.2 x hx).1
    rw [← hx]
    refine Quotient.sound ⟨Units.mk0 (x.1 0) hx0, ?_⟩
    funext j; fin_cases j
    · simp
    · simp [tCoord, x, smul_eq_mul, mul_div_cancel₀ _ hx0]
  let invF : W → O := fun u =>
    ⟨⟨mkProj ![1, tCoord u, sFn (tCoord u)] (hvec3_ne _ _), hsFn_mem u⟩,
      by rw [hinv_proj u]; exact u.2,
      (hO_re_iff _ ⟨_, hvec3_ne _ _⟩ rfl).mpr (by
        obtain ⟨_, _, _, hs_re⟩ := half_exp_log_spec (htCoord_norm u)
        simpa [sFn, div_one, mul_div_cancel_left₀ _ hy₀] using hs_re)⟩
  have hcont_inv : Continuous invF := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    have hw_cont : Continuous (fun u : W => wFn (tCoord u)) :=
      (((htCoord_cont.pow 2).sub continuous_const).div_const _)
    have hs_cont : Continuous (fun u : W => sFn (tCoord u)) := by
      rw [continuous_iff_continuousAt]
      intro u
      have hslit := (half_exp_log_spec (htCoord_norm u)).1
      have hlog : ContinuousAt (fun u' : W => Complex.log (wFn (tCoord u'))) u :=
        ContinuousAt.comp (g := Complex.log) (Complex.differentiableAt_log hslit).continuousAt
          hw_cont.continuousAt
      exact continuousAt_const.mul
        (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog))
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const
    · exact htCoord_cont
    · exact hs_cont
  let ψ : O ≃ₜ W :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        obtain ⟨z, hz⟩ := Quotient.exists_rep x.1.1
        have hzmem : z.1 2 ^ 2 - z.1 1 ^ 2 + aParam m ^ 2 * z.1 0 ^ 2 = 0 ∧
            z.1 0 ≠ 0 ∧ z.1 2 ≠ 0 := by
          have hx2 := x.1.2; rw [← hz] at hx2; exact (conicVar_mem_iff m z.2).mp hx2
        obtain ⟨hne, hpx⟩ := conicProj_spec m x.1 z hz
        have ht_eq : tCoord (toF x) = z.1 1 / z.1 0 := htCoord_eq (toF x) ⟨_, hne⟩ hpx.symm
        let y : ℂ := z.1 2 / z.1 0
        have hy_sq : y ^ 2 = (tCoord (toF x)) ^ 2 - aParam m ^ 2 := by
          have hz02 : z.1 0 ^ 2 ≠ 0 := pow_ne_zero 2 hzmem.2.1
          have h1 : z.1 2 ^ 2 = z.1 1 ^ 2 - aParam m ^ 2 * z.1 0 ^ 2 := by
            linear_combination hzmem.1
          rw [ht_eq]; simp only [y, div_pow, h1, sub_div, mul_div_cancel_right₀ _ hz02]
        obtain ⟨_, _, hs_sq, hs_re⟩ := half_exp_log_spec (htCoord_norm (toF x))
        have hsFn_sq : sFn (tCoord (toF x)) ^ 2 = (tCoord (toF x)) ^ 2 - aParam m ^ 2 := by
          simp only [sFn, mul_pow, hs_sq, wFn, mul_div_cancel₀ _ (pow_ne_zero 2 hy₀)]
        have hys : sFn (tCoord (toF x)) = y := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsFn_sq.trans hy_sq.symm) with h | h
          · exact h
          · exfalso
            have hy_re : 0 < (y / y₀).re := x.2.2 z hz
            have hneg : (sFn (tCoord (toF x)) / y₀).re = -(y / y₀).re := by
              rw [h, neg_div, Complex.neg_re]
            have hpos : 0 < (sFn (tCoord (toF x)) / y₀).re := by
              simpa [sFn, mul_div_cancel_left₀ _ hy₀] using hs_re
            linarith
        change mkProj ![1, tCoord (toF x), sFn (tCoord (toF x))] _ = x.1.1
        rw [← hz]
        refine Quotient.sound ⟨Units.mk0 (z.1 0) hzmem.2.1, ?_⟩
        funext j; fin_cases j
        · simp
        · simp [ht_eq, smul_eq_mul, mul_div_cancel₀ _ hzmem.2.1]
        · simp [hys, y, smul_eq_mul, mul_div_cancel₀ _ hzmem.2.1]
      right_inv := fun u => Subtype.ext (hinv_proj u)
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  refine ⟨O, W, ψ, hO_open, hvO, hW_open, hπvW, fun _ => rfl, ?_⟩
  intro γ ⟨c, _, hcd, hcev⟩
  obtain ⟨hcn0, hγ0⟩ := hcev.self_of_nhds
  have hc00 : c 0 0 ≠ 0 := ((γ 0).2 ⟨c 0, hcn0⟩ hγ0.symm).1
  have ht_diff : DifferentiableAt ℂ (fun z => c z 1 / c z 0) 0 := (hcd 1).div (hcd 0) hc00
  have hw_diff : DifferentiableAt ℂ (fun z => wFn (c z 1 / c z 0)) 0 :=
    (((ht_diff.pow 2).sub (differentiableAt_const _)).div_const _)
  have hslit0 : wFn (c 0 1 / c 0 0) ∈ Complex.slitPlane :=
    (half_exp_log_spec ((γ 0).2 ⟨c 0, hcn0⟩ hγ0.symm).2).1
  have hs_diff : DifferentiableAt ℂ (fun z => sFn (c z 1 / c z 0)) 0 :=
    (((Complex.differentiableAt_log hslit0).comp 0 hw_diff).const_mul _).cexp.const_mul y₀
  refine ⟨fun z => ![1, c z 1 / c z 0, sFn (c z 1 / c z 0)], hvec3_ne _ _, ?_, ?_⟩
  · intro j; fin_cases j
    · exact differentiableAt_const 1
    · exact ht_diff
    · exact hs_diff
  · filter_upwards [hcev] with z ⟨hcnz, hγz⟩
    refine ⟨hvec3_ne _ _, ?_⟩
    have htz : tCoord (γ z) = c z 1 / c z 0 := htCoord_eq (γ z) ⟨c z, hcnz⟩ hγz.symm
    change mkProj ![1, tCoord (γ z), sFn (tCoord (γ z))] _ = _
    simp only [htz]
    rfl

noncomputable def alphaGen (m : PosIdx) : KField :=
  (IsAlgClosed.exists_pow_nat_eq
    (xGen ^ 2 - algebraMap ℂ KField (aParam m ^ 2)) (by norm_num : 0 < 2)).choose

lemma alphaGen_sq (m : PosIdx) :
    alphaGen m ^ 2 = xGen ^ 2 - algebraMap ℂ KField (aParam m ^ 2) :=
  (IsAlgClosed.exists_pow_nat_eq
    (xGen ^ 2 - algebraMap ℂ KField (aParam m ^ 2)) (by norm_num : 0 < 2)).choose_spec

lemma conicGenVec_ne (m : PosIdx) :
    (![(1 : KField), xGen, alphaGen m] : Fin 3 → KField) ≠ 0 := by
  intro h; have := congrFun h 0; simp at this

noncomputable def conicGenPt (m : PosIdx) : ProjPoint 2 KField :=
  mkProj ![1, xGen, alphaGen m] (conicGenVec_ne m)

lemma not_isSquare_X_sq_sub {a : ℂ} (ha : a ≠ 0) (A B : Polynomial ℂ)
    (hB : B ≠ 0) :
    A ^ 2 ≠ B ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (a ^ 2)) := by
  intro hEq
  have hfac : Polynomial.X ^ 2 - Polynomial.C (a ^ 2) =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X + Polynomial.C a) := by
    rw [map_pow]; ring
  have hne_fac : (Polynomial.X - Polynomial.C a) * (Polynomial.X + Polynomial.C a) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
      (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-a))
  have hA : A ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, hfac] at hEq
    exact mul_ne_zero (pow_ne_zero 2 hB) hne_fac hEq.symm
  have hmA : Polynomial.rootMultiplicity a (A ^ 2) = 2 * Polynomial.rootMultiplicity a A := by
    rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hA hA)]; omega
  have hm1 : Polynomial.rootMultiplicity a (Polynomial.X - Polynomial.C a) = 1 := by
    simp [Polynomial.rootMultiplicity_X_sub_C]
  have hm2 : Polynomial.rootMultiplicity a (Polynomial.X + Polynomial.C a) = 0 :=
    Polynomial.rootMultiplicity_eq_zero fun hroot => by
      have : a + a = 0 := by simpa [Polynomial.IsRoot] using hroot
      have h2 : (2 : ℂ) * a = 0 := by linear_combination this
      exact mul_ne_zero two_ne_zero ha h2
  have hmR : Polynomial.rootMultiplicity a
      (B ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (a ^ 2))) =
      2 * Polynomial.rootMultiplicity a B + 1 := by
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hB) hne_fac),
      sq B, Polynomial.rootMultiplicity_mul (mul_ne_zero hB hB),
      Polynomial.rootMultiplicity_mul hne_fac, hm1, hm2]
    omega
  have := congrArg (Polynomial.rootMultiplicity a) hEq
  rw [hmA, hmR] at this
  omega

lemma reduce_mod_y_sq (q : Polynomial ℂ) :
    ∀ n : ℕ, ∃ A B : Polynomial ℂ,
      ∀ (K : Type) [Field K] [Algebra ℂ K] (x y : K),
        y ^ 2 = Polynomial.eval₂ (algebraMap ℂ K) x q →
        y ^ n = Polynomial.eval₂ (algebraMap ℂ K) x A +
          y * Polynomial.eval₂ (algebraMap ℂ K) x B
  | 0 => ⟨1, 0, fun _ _ _ _ _ _ => by simp⟩
  | 1 => ⟨0, 1, fun _ _ _ _ _ _ => by simp⟩
  | n + 2 => by
    obtain ⟨A, B, ih⟩ := reduce_mod_y_sq q n
    refine ⟨q * A, q * B, fun K _ _ x y hy => ?_⟩
    rw [pow_add, ih K x y hy, hy]
    simp only [Polynomial.eval₂_mul]
    ring

lemma isGenericPoint_conic (m : PosIdx) :
    IsGenericPoint KField (conicVar m) (conicGenPt m) := by
  intro d P hP
  rw [conicGenPt, projVanishes_mkProj_iff hP]
  let a := aParam m
  let q : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (a ^ 2)
  let redFn : (Fin 3 →₀ ℕ) → Polynomial ℂ × Polynomial ℂ := fun e =>
    let p := reduce_mod_y_sq q (e 2)
    (Polynomial.C (P.coeff e) * Polynomial.X ^ (e 1) * p.choose,
      Polynomial.C (P.coeff e) * Polynomial.X ^ (e 1) * p.choose_spec.choose)
  have hred : ∃ A B : Polynomial ℂ,
      ∀ (K : Type) [Field K] [Algebra ℂ K] (x y : K),
        y ^ 2 = x ^ 2 - algebraMap ℂ K (a ^ 2) →
        evalAlg ![1, x, y] P =
          Polynomial.eval₂ (algebraMap ℂ K) x A +
            y * Polynomial.eval₂ (algebraMap ℂ K) x B := by
    classical
    refine ⟨∑ e ∈ P.support, (redFn e).1, ∑ e ∈ P.support, (redFn e).2,
      fun K _ _ x y hy => ?_⟩
    have hy' : y ^ 2 = Polynomial.eval₂ (algebraMap ℂ K) x q := by
      simpa [q, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C] using hy
    unfold evalAlg
    rw [MvPolynomial.eval₂_eq', Polynomial.eval₂_finsetSum, Polynomial.eval₂_finsetSum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hsp := (reduce_mod_y_sq q (e 2)).choose_spec.choose_spec K x y hy'
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val, one_pow, one_mul, hsp, redFn, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    ring
  obtain ⟨A, B, hAB⟩ := hred
  constructor
  · intro h0 v hv
    have hAB0 : Polynomial.eval₂ (algebraMap ℂ KField) xGen A +
        alphaGen m * Polynomial.eval₂ (algebraMap ℂ KField) xGen B = 0 :=
      (hAB KField xGen (alphaGen m) (alphaGen_sq m)).symm.trans h0
    have hB0 : B = 0 := by
      by_contra hBne
      have hBval : Polynomial.eval₂ (algebraMap ℂ KField) xGen B ≠ 0 :=
        fun h => hBne (eval_poly_in_xGen_eq_zero h)
      have halpha : alphaGen m * Polynomial.eval₂ (algebraMap ℂ KField) xGen B =
          -Polynomial.eval₂ (algebraMap ℂ KField) xGen A := by
        linear_combination hAB0
      have hsq : Polynomial.eval₂ (algebraMap ℂ KField) xGen (A ^ 2 - B ^ 2 * q) = 0 := by
        simp only [q, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        have h1 : (alphaGen m * Polynomial.eval₂ (algebraMap ℂ KField) xGen B) ^ 2 =
            (-Polynomial.eval₂ (algebraMap ℂ KField) xGen A) ^ 2 := by rw [halpha]
        rw [mul_pow, alphaGen_sq m] at h1
        linear_combination -h1
      exact not_isSquare_X_sq_sub (aParam_ne_zero m) A B hBne
        (sub_eq_zero.mp (eval_poly_in_xGen_eq_zero hsq))
    have hA0 : A = 0 := by
      rw [hB0, Polynomial.eval₂_zero, mul_zero, add_zero] at hAB0
      exact eval_poly_in_xGen_eq_zero hAB0
    obtain ⟨z, rfl⟩ := Quotient.exists_rep v
    have hz := (conicVar_mem_iff m z.2).mp hv
    rw [projVanishes_quot_iff hP z]
    let t : ℂ := z.1 1 / z.1 0
    let y : ℂ := z.1 2 / z.1 0
    have hy : y ^ 2 = t ^ 2 - algebraMap ℂ ℂ (a ^ 2) := by
      have hz02 : z.1 0 ^ 2 ≠ 0 := pow_ne_zero 2 hz.2.1
      have h1 : z.1 2 ^ 2 = z.1 1 ^ 2 - a ^ 2 * z.1 0 ^ 2 := by linear_combination hz.1
      change y ^ 2 = t ^ 2 - a ^ 2
      simp only [y, t, div_pow, h1, sub_div, mul_div_cancel_right₀ _ hz02]
    have hsc : z.1 = z.1 0 • ![1, t, y] := by
      funext j; fin_cases j <;> simp [t, y, smul_eq_mul, mul_div_cancel₀ _ hz.2.1]
    rw [hsc, evalAlg_smul_of_isHomogeneous hP, hAB ℂ t y hy, hA0, hB0]
    simp
  · intro hall
    have hA0B0 : A = 0 ∧ B = 0 := by
      have hvan_t : ∀ t : ℂ, t ^ 2 - a ^ 2 ≠ 0 →
          Polynomial.eval t A = 0 ∧ Polynomial.eval t B = 0 := by
        intro t ht
        obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - a ^ 2) (by norm_num : 0 < 2)
        have hy0 : y ≠ 0 := fun h => ht (by rw [← hy, h, zero_pow two_ne_zero])
        have hne1 : (![(1 : ℂ), t, y] : Fin 3 → ℂ) ≠ 0 := fun h =>
          one_ne_zero (α := ℂ) (congrFun h 0)
        have hne2 : (![(1 : ℂ), t, -y] : Fin 3 → ℂ) ≠ 0 := fun h =>
          one_ne_zero (α := ℂ) (congrFun h 0)
        have hm1 : mkProj ![1, t, y] hne1 ∈ (conicVar m).carrier :=
          (conicVar_mem_iff m hne1).mpr ⟨by simp [a, hy], one_ne_zero, hy0⟩
        have hm2 : mkProj ![1, t, -y] hne2 ∈ (conicVar m).carrier :=
          (conicVar_mem_iff m hne2).mpr ⟨by simp [a, hy], one_ne_zero, neg_ne_zero.mpr hy0⟩
        have he1 : Polynomial.eval t A + y * Polynomial.eval t B = 0 :=
          (hAB ℂ t y hy).symm.trans (hall _ hm1 ⟨_, hne1⟩ rfl)
        have hy_neg : (-y) ^ 2 = t ^ 2 - algebraMap ℂ ℂ (a ^ 2) := by rw [neg_sq]; exact hy
        have he2 : Polynomial.eval t A + (-y) * Polynomial.eval t B = 0 :=
          (hAB ℂ t (-y) hy_neg).symm.trans (hall _ hm2 ⟨_, hne2⟩ rfl)
        have hB : Polynomial.eval t B = 0 := by
          have : (2 * y) * Polynomial.eval t B = 0 := by linear_combination he1 - he2
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hy0)
        exact ⟨by rw [hB, mul_zero, add_zero] at he1; exact he1, hB⟩
      have hpoly0 : ∀ R : Polynomial ℂ, (∀ t : ℂ, t ^ 2 - a ^ 2 ≠ 0 → R.eval t = 0) → R = 0 := by
        intro R hR
        have hprod : (R * q).eval = fun _ => 0 := by
          funext t
          rw [Polynomial.eval_mul]
          by_cases ht : t ^ 2 - a ^ 2 = 0
          · simp [q, ht]
          · simp [hR t ht]
        have hRq : R * q = 0 := by
          by_contra hne
          have hfin : { t : ℂ | (R * q).eval t = 0 }.Finite := by
            refine (R * q).roots.toFinset.finite_toSet.subset fun t ht => ?_
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
            exact ht
          refine Set.infinite_univ.not_finite (hfin.subset fun t _ => ?_)
          exact congrFun hprod t
        have hqne : q ≠ 0 := fun h => by
          have h1 : Polynomial.eval (a + 1) q = 0 := by rw [h]; simp
          have h2 : (2 * a + 1) = 0 := by
            simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C] at h1
            linear_combination h1
          have h1' : Polynomial.eval (a - 1) q = 0 := by rw [h]; simp
          have h2' : (-2 * a + 1) = 0 := by
            simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C] at h1'
            linear_combination h1'
          have : (2 : ℂ) = 0 := by linear_combination h2 + h2'
          exact two_ne_zero this
        exact (mul_eq_zero.mp hRq).resolve_right hqne
      exact ⟨hpoly0 A fun t ht => (hvan_t t ht).1, hpoly0 B fun t ht => (hvan_t t ht).2⟩
    rw [hAB KField xGen (alphaGen m) (alphaGen_sq m), hA0B0.1, hA0B0.2]
    simp

lemma mapsGenPtTo_of_global {r N d₀ : ℕ} {V : QuasiProjVar r} {Y : Set (ProjSpace N)}
    (f : RegMor V.carrier Y) {η_V : ProjPoint r KField} (hGen : IsGenericPoint KField V η_V)
    {P₀ : Fin (N + 1) → MvPolynomial (Fin (r + 1)) ℂ}
    (hrep₀ : IsLocalHomogRep f.toContinuousMap d₀ 0 1 P₀)
    (u₀ : { u : Fin (r + 1) → KField // u ≠ 0 }) (hu₀ : Quotient.mk'' u₀ = η_V)
    (w₀ : { w : Fin (N + 1) → KField // w ≠ 0 })
    (hw₀ : ∀ j, evalAlg u₀.1 (P₀ j) = w₀.1 j) :
    MapsGenPtTo KField f η_V (Quotient.mk'' w₀) := by
  have hQ : ¬ projVanishes (1 : MvPolynomial (Fin (r + 1)) ℂ) η_V := fun h => by
    have h0 := h u₀ hu₀
    rw [evalAlg, MvPolynomial.eval₂_one] at h0
    exact one_ne_zero h0
  have hm := mapsGenPtTo_of_localRep f hGen hrep₀ hQ hu₀
  have heq : mkProj (fun j => evalAlg u₀.1 (P₀ j))
      (localRep_evalAlg_ne_zero hGen hrep₀ hQ hu₀) = Quotient.mk'' w₀ :=
    congrArg Quotient.mk'' (Subtype.ext (funext hw₀))
  rwa [heq] at hm

lemma conicProj_mapsGen (m : PosIdx) :
    MapsGenPtTo KField (conicProj m) (conicGenPt m) etaPt :=
  mapsGenPtTo_of_global (conicProj m) (isGenericPoint_conic m) (conicProj_rep m)
    ⟨![1, xGen, alphaGen m], conicGenVec_ne m⟩ rfl
    ⟨![1, xGen], vec2_ne_zero_left xGen⟩
    fun j => by fin_cases j <;> exact MvPolynomial.eval₂_X _ _ _

noncomputable def etaleConic (m : PosIdx) : EtaleNbhd uVar KField etaPt where
  amb := 2
  var := conicVar m
  proj := conicProj m
  isEtale := isEtaleMor_conicProj m
  genPt := conicGenPt m
  isGen := isGenericPoint_conic m
  mapsGen := conicProj_mapsGen m

noncomputable def etaleConicToId (m : PosIdx) : EtaleHom (etaleConic m) etaleId where
  hom := conicProj m
  over := fun _ => rfl
  mapsGen := (etaleConic m).mapsGen

noncomputable def etaleHomId (E : EtaleNbhd uVar KField etaPt) : EtaleHom E E where
  hom := idRegMor E.var.carrier
  over := fun _ => rfl
  mapsGen := idRegMor_mapsGen E.var E.genPt E.isGen

noncomputable def gTildePoly : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![MvPolynomial.X 0 ^ 2, 0, -MvPolynomial.X 2 ^ 2]

lemma gTildePoly_homog (j : Fin 3) : (gTildePoly j).IsHomogeneous 2 := by
  have h0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow 2
  have h2 : (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow 2
  fin_cases j
  · exact h0
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact h2.neg

lemma gTilde_hne (m : PosIdx) (w : (conicVar m).carrier)
    (u : { u : Fin 3 → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1) :
    (fun j => MvPolynomial.eval u.1 (gTildePoly j)) ≠ 0 := by
  have hw := w.2; rw [← hu] at hw
  have hu0 := ((conicVar_mem_iff m u.2).mp hw).2.1
  intro h0
  exact pow_ne_zero 2 hu0 (by simpa [gTildePoly] using congrFun h0 0)

noncomputable def gTildeMor (m : PosIdx) : RegMor (conicVar m).carrier ySet :=
  (mkGlobalRegMor 2 gTildePoly gTildePoly_homog (gTilde_hne m)
    (fun _ _ _ => Set.mem_univ _)).choose

lemma gTildeMor_rep (m : PosIdx) :
    IsLocalHomogRep (gTildeMor m).toContinuousMap 2 0 1 gTildePoly :=
  (mkGlobalRegMor 2 gTildePoly gTildePoly_homog (gTilde_hne m)
    (fun _ _ _ => Set.mem_univ _)).choose_spec

noncomputable def hLiftPoly : Fin 4 → MvPolynomial (Fin 3) ℂ :=
  ![MvPolynomial.X 0 ^ 2, -MvPolynomial.X 0 * MvPolynomial.X 2,
    MvPolynomial.X 0 * MvPolynomial.X 2, -MvPolynomial.X 2 ^ 2]

lemma hLiftPoly_homog (j : Fin 4) : (hLiftPoly j).IsHomogeneous 2 := by
  have h0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow 2
  have h2 : (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow 2
  fin_cases j
  · exact h0
  · exact (MvPolynomial.isHomogeneous_X ℂ 0).neg.mul (MvPolynomial.isHomogeneous_X ℂ 2)
  · exact (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 2)
  · exact h2.neg

lemma hLift_hne (m : PosIdx) (w : (conicVar m).carrier)
    (u : { u : Fin 3 → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1) :
    (fun j => MvPolynomial.eval u.1 (hLiftPoly j)) ≠ 0 := by
  have hw := w.2; rw [← hu] at hw
  have hu0 := ((conicVar_mem_iff m u.2).mp hw).2.1
  intro h0
  exact pow_ne_zero 2 hu0 (by simpa [hLiftPoly] using congrFun h0 0)

lemma hLift_hmem (m : PosIdx) (w : (conicVar m).carrier)
    (u : { u : Fin 3 → ℂ // u ≠ 0 }) (hu : Quotient.mk'' u = w.1) :
    mkProj (fun j => MvPolynomial.eval u.1 (hLiftPoly j)) (hLift_hne m w u hu) ∈ xSet := by
  rw [mkProj_mem_xSet_iff]
  simp only [hLiftPoly, Matrix.cons_val, map_pow, map_mul, map_neg, MvPolynomial.eval_X]
  ring

noncomputable def hLiftMor (m : PosIdx) : RegMor (conicVar m).carrier xSet :=
  (mkGlobalRegMor 2 hLiftPoly hLiftPoly_homog (hLift_hne m) (hLift_hmem m)).choose

lemma hLiftMor_lifts (m : PosIdx) (v : (conicVar m).carrier) :
    qGMor.toContinuousMap ((hLiftMor m).toContinuousMap v) = (gTildeMor m).toContinuousMap v := by
  apply Subtype.ext
  obtain ⟨u, hu⟩ := Quotient.exists_rep v.1
  have hrep_h := (mkGlobalRegMor 2 hLiftPoly hLiftPoly_homog
    (hLift_hne m) (hLift_hmem m)).choose_spec
  obtain ⟨hneh, heqh⟩ := hrep_h.2.2 v u hu (by simp)
  obtain ⟨hneq, heqq⟩ := qGMor_spec ((hLiftMor m).toContinuousMap v) ⟨_, hneh⟩ heqh.symm
  obtain ⟨hneg, heqg⟩ := (gTildeMor_rep m).2.2 v u hu (by simp)
  rw [heqq, heqg]
  unfold mkProj
  refine congrArg Quotient.mk'' (Subtype.ext ?_); funext j
  fin_cases j <;> simp [hLiftPoly, gTildePoly]

lemma gTildeMor_eq_comp (m : PosIdx) (v : (conicVar m).carrier) :
    (gTildeMor m).toContinuousMap v =
      (gMor (aParam m ^ 2)).toContinuousMap ((conicProj m).toContinuousMap v) := by
  apply Subtype.ext
  obtain ⟨u, hu⟩ := Quotient.exists_rep v.1
  have hrel : u.1 2 ^ 2 - u.1 1 ^ 2 + aParam m ^ 2 * u.1 0 ^ 2 = 0 := by
    have hv2 := v.2; rw [← hu] at hv2; exact ((conicVar_mem_iff m u.2).mp hv2).1
  have hz2 : u.1 2 ^ 2 = u.1 1 ^ 2 - aParam m ^ 2 * u.1 0 ^ 2 := by linear_combination hrel
  obtain ⟨hneg, heqg⟩ := (gTildeMor_rep m).2.2 v u hu (by simp)
  obtain ⟨hnep, heqp⟩ := conicProj_spec m v u hu
  have hgm := congrArg Subtype.val
    (gMor_spec (aParam m ^ 2) ((conicProj m).toContinuousMap v) ⟨_, hnep⟩ heqp.symm)
  rw [heqg, hgm]
  unfold mkProj
  refine congrArg Quotient.mk'' (Subtype.ext ?_); funext j
  fin_cases j <;> simp [gTildePoly, hz2]

noncomputable def gTildeLift (m : PosIdx) :
    MorLiftable (etaleConic m).var.carrier xSet ySet qGMor :=
  ⟨gTildeMor m, hLiftMor m, hLiftMor_lifts m⟩

lemma colimNaturalMap_gTilde (m : PosIdx) :
    colimNaturalMap uVar KField etaPt xSet ySet qGMor
      (Quot.mk _ ⟨etaleConic m, gTildeLift m⟩) =
    Quot.mk _ ⟨etaleId, gMor (aParam m ^ 2)⟩ :=
  Quot.sound ⟨etaleConic m, etaleHomId (etaleConic m), etaleConicToId m,
    fun v => gTildeMor_eq_comp m v⟩

lemma genEval_gTilde (m : PosIdx) :
    genEval (etaleConic m) (gTildeMor m) =
      mkProj ![1, 0, -(xGen ^ 2 - algebraMap ℂ KField (aParam m ^ 2))]
        (vec3_gen_ne_zero _) := by
  have h := congrArg colimEval (colimNaturalMap_gTilde m)
  exact h.trans (genEval_gMor (aParam m ^ 2))

lemma aParam_sq_inj : Function.Injective (fun m : PosIdx => aParam m ^ 2) := by
  intro m₁ m₂ h
  apply Subtype.ext
  have h1 : (0 : ℝ) < (m₁.1 : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have h2 : (0 : ℝ) < (m₂.1 : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hr : ((m₁.1 : ℝ)⁻¹) ^ 2 = ((m₂.1 : ℝ)⁻¹) ^ 2 := by
    have : (((((m₁.1 : ℝ)⁻¹) ^ 2 : ℝ) : ℂ)) = (((((m₂.1 : ℝ)⁻¹) ^ 2 : ℝ) : ℂ)) := by
      simpa [aParam] using h
    exact Complex.ofReal_injective this
  have hinv : (m₁.1 : ℝ)⁻¹ = (m₂.1 : ℝ)⁻¹ := by nlinarith
  exact Nat.cast_injective (R := ℝ) (inv_injective hinv)

noncomputable def maxSpecC (t : ℂ) : PrimeSpectrum (Polynomial ℂ) :=
  ⟨Ideal.span {Polynomial.X - Polynomial.C t},
    Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero t) |>.mpr
      (Polynomial.irreducible_X_sub_C t).prime⟩

lemma mem_maxSpecC_iff (t : ℂ) (p : Polynomial ℂ) :
    p ∈ (maxSpecC t).asIdeal ↔ Polynomial.eval t p = 0 := by
  simp only [maxSpecC, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

lemma constructible_poly_finite_or_cofinite {T : Set (PrimeSpectrum (Polynomial ℂ))}
    (hT : Topology.IsConstructible T) :
    (maxSpecC ⁻¹' T).Finite ∨ (maxSpecC ⁻¹' T)ᶜ.Finite := by
  let B : BooleanSubalgebra (Set (PrimeSpectrum (Polynomial ℂ))) :=
    { carrier := { S | (maxSpecC ⁻¹' S).Finite ∨ (maxSpecC ⁻¹' S)ᶜ.Finite }
      supClosed' := fun _ h₁ _ h₂ => by
        rcases h₁ with hf₁ | hc₁
        · rcases h₂ with hf₂ | hc₂
          · exact Or.inl (hf₁.union hf₂)
          · exact Or.inr (hc₂.subset fun _ ht h => ht (Or.inr h))
        · exact Or.inr (hc₁.subset fun _ ht h => ht (Or.inl h))
      infClosed' := fun _ h₁ _ h₂ => by
        rcases h₁ with hf₁ | hc₁
        · exact Or.inl (hf₁.subset fun _ h => h.1)
        · rcases h₂ with hf₂ | hc₂
          · exact Or.inl (hf₂.subset fun _ h => h.2)
          · refine Or.inr ((hc₁.union hc₂).subset fun t ht => ?_)
            by_contra hnot
            rw [Set.mem_union, not_or] at hnot
            exact ht ⟨Set.notMem_compl_iff.mp hnot.1, Set.notMem_compl_iff.mp hnot.2⟩
      bot_mem' := Or.inl (by simp)
      compl_mem' := fun {S} h => by
        rcases h with hf | hc
        · exact Or.inr (by simpa using hf)
        · exact Or.inl (by simpa using hc) }
  have hle : BooleanSubalgebra.closure
      { S : Set (PrimeSpectrum (Polynomial ℂ)) | IsOpen S ∧ IsRetrocompact S } ≤ B := by
    rw [BooleanSubalgebra.closure_le]
    intro S hS
    obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Sᶜ).mp hS.1.isClosed_compl
    by_cases hex : ∃ p ∈ s, p ≠ 0
    · right
      obtain ⟨p, hps, hp0⟩ := hex
      refine p.roots.toFinset.finite_toSet.subset fun t ht => ?_
      have hmt : maxSpecC t ∈ Sᶜ := ht
      rw [hs, PrimeSpectrum.mem_zeroLocus] at hmt
      have hev := (mem_maxSpecC_iff t p).mp (hmt hps)
      rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    · left
      push Not at hex
      have hsub : maxSpecC ⁻¹' S = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro ht
        have hmt : maxSpecC t ∈ Sᶜ := by
          rw [hs, PrimeSpectrum.mem_zeroLocus]
          intro p hps
          rw [hex p hps]
          exact (maxSpecC t).asIdeal.zero_mem
        exact hmt ht
      simp [hsub]
  exact hle hT

lemma affine_rat_image_finite_or_cofinite {r : ℕ}
    (FZ : Finset (MvPolynomial (Fin r) ℂ))
    (B P₀ P₁ : MvPolynomial (Fin r) ℂ) :
    let img : Set ℂ :=
      { t : ℂ | ∃ x : Fin r → ℂ, (∀ H ∈ FZ, MvPolynomial.eval x H = 0) ∧
          MvPolynomial.eval x B ≠ 0 ∧ MvPolynomial.eval x P₀ ≠ 0 ∧
          MvPolynomial.eval x P₁ / MvPolynomial.eval x P₀ = t }
    img.Finite ∨ imgᶜ.Finite := by
  classical
  intro img
  let S := MvPolynomial (Fin r) (Polynomial ℂ)
  let liftC : MvPolynomial (Fin r) ℂ →+* S := MvPolynomial.map Polynomial.C
  let fHom : Polynomial ℂ →+* S := MvPolynomial.C
  have hf_fp : fHom.FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.mvPolynomial (Polynomial ℂ) (Polynomial ℂ) (Fin r))
  let B' : MvPolynomial (Fin r) ℂ := B * P₀
  let rel : S := liftC P₁ - MvPolynomial.C Polynomial.X * liftC P₀
  let gens : Finset S := insert rel (FZ.image liftC)
  let loc : Set (PrimeSpectrum S) :=
    (PrimeSpectrum.basicOpen (liftC B') : Set (PrimeSpectrum S)) ∩
      ⋂ g ∈ gens, ((PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S)))ᶜ
  have hloc_constr : Topology.IsConstructible loc := by
    refine PrimeSpectrum.isConstructible_basicOpen.inter ?_
    have : ∀ G : Finset S,
        Topology.IsConstructible
          (⋂ g ∈ G, ((PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S)))ᶜ) := by
      intro G
      induction G using Finset.induction_on with
      | empty => simp [Topology.IsConstructible.univ]
      | insert g G hg ih =>
        rw [Finset.set_biInter_insert]
        exact PrimeSpectrum.isConstructible_basicOpen.compl.inter ih
    exact this gens
  have himg_constr : Topology.IsConstructible (PrimeSpectrum.comap fHom '' loc) :=
    PrimeSpectrum.isConstructible_comap_image hf_fp hloc_constr
  have hEq : img = maxSpecC ⁻¹' (PrimeSpectrum.comap fHom '' loc) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_image, img]
    constructor
    · rintro ⟨x, hFZ, hB, hP₀, hdiv⟩
      let evS : S →+* ℂ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom t) x
      have hev_C : ∀ p : Polynomial ℂ, evS (MvPolynomial.C p) = Polynomial.eval t p := fun p =>
        MvPolynomial.eval₂_C (Polynomial.evalRingHom t) x p
      have hev_lift : ∀ R : MvPolynomial (Fin r) ℂ, evS (liftC R) = MvPolynomial.eval x R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C c =>
          have h1 : liftC (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) :=
            MvPolynomial.map_C Polynomial.C c
          rw [h1, hev_C, Polynomial.eval_C, MvPolynomial.eval_C]
        | add P Q hP hQ => simp only [map_add, hP, hQ]
        | mul_X P i hP =>
          have h1 : liftC (MvPolynomial.X i) = MvPolynomial.X i :=
            MvPolynomial.map_X Polynomial.C i
          have h2 : evS (MvPolynomial.X i) = x i :=
            MvPolynomial.eval₂_X (Polynomial.evalRingHom t) x i
          rw [map_mul, map_mul, hP, h1, h2, map_mul, MvPolynomial.eval_X]
      have : (RingHom.ker evS).IsPrime :=
        RingHom.ker_isPrime evS
      let pt : PrimeSpectrum S := ⟨RingHom.ker evS, inferInstance⟩
      refine ⟨pt, ⟨?_, ?_⟩, ?_⟩
      · change liftC B' ∉ RingHom.ker evS
        rw [RingHom.mem_ker, hev_lift, map_mul]
        exact mul_ne_zero hB hP₀
      · simp only [Set.mem_iInter, Set.mem_compl_iff]
        intro g hg hmem
        change g ∉ RingHom.ker evS at hmem
        apply hmem
        rw [RingHom.mem_ker]
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · simp only [rel, map_sub, map_mul, hev_lift]
          have hCX : evS (MvPolynomial.C Polynomial.X) = t := by rw [hev_C, Polynomial.eval_X]
          rw [hCX, ← hdiv, div_mul_cancel₀ _ hP₀, sub_self]
        · obtain ⟨H, hHF, rfl⟩ := Finset.mem_image.mp hg'
          rw [hev_lift, hFZ H hHF]
      · ext p
        change evS (MvPolynomial.C p) = 0 ↔ p ∈ (maxSpecC t).asIdeal
        rw [hev_C, mem_maxSpecC_iff]
    · rintro ⟨pt, ⟨hptB, hptG⟩, hcomap⟩
      simp only [Set.mem_iInter, Set.mem_compl_iff] at hptG
      have hmemG : ∀ g ∈ gens, g ∈ pt.asIdeal := fun g hg =>
        by_contra fun h => hptG g hg h
      have hXt : MvPolynomial.C (Polynomial.X - Polynomial.C t) ∈ pt.asIdeal := by
        have : Polynomial.X - Polynomial.C t ∈ (PrimeSpectrum.comap fHom pt).asIdeal := by
          rw [hcomap, mem_maxSpecC_iff]; simp
        exact this
      let toOpt : S →+* MvPolynomial (Option (Fin r)) ℂ :=
        (MvPolynomial.eval₂Hom
          ((Polynomial.aeval (MvPolynomial.X (none : Option (Fin r)))).toRingHom)
          (fun i => MvPolynomial.X (some i)))
      let fromOpt : MvPolynomial (Option (Fin r)) ℂ →+* S :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
          (fun o => Option.casesOn o (MvPolynomial.C Polynomial.X) MvPolynomial.X)
      have hto_C : ∀ p : Polynomial ℂ,
          toOpt (MvPolynomial.C p) = Polynomial.aeval (MvPolynomial.X none) p := fun p =>
        MvPolynomial.eval₂_C _ _ p
      have hto_X : ∀ i : Fin r, toOpt (MvPolynomial.X i) = MvPolynomial.X (some i) := fun i =>
        MvPolynomial.eval₂_X _ _ i
      have hfr_C : ∀ c : ℂ, fromOpt (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) :=
        fun c => MvPolynomial.eval₂_C _ _ c
      have hfr_none : fromOpt (MvPolynomial.X none) = MvPolynomial.C Polynomial.X :=
        MvPolynomial.eval₂_X _ _ none
      have hfr_some : ∀ i : Fin r, fromOpt (MvPolynomial.X (some i)) = MvPolynomial.X i :=
        fun i => MvPolynomial.eval₂_X _ _ (some i)
      have hfrom_to : ∀ s : S, fromOpt (toOpt s) = s := by
        intro s
        induction s using MvPolynomial.induction_on with
        | C p =>
          rw [hto_C]
          induction p using Polynomial.induction_on' with
          | add a b ha hb => simp only [map_add, ha, hb]
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, MvPolynomial.algebraMap_eq, map_mul, map_pow,
              hfr_C, hfr_none, ← map_pow, ← map_mul]
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, map_mul, ha, hto_X, hfr_some]
      have hto_eval : ∀ (y : Option (Fin r) → ℂ) (R : MvPolynomial (Fin r) ℂ),
          MvPolynomial.eval y (toOpt (liftC R)) = MvPolynomial.eval (fun i => y (some i)) R := by
        intro y R
        induction R using MvPolynomial.induction_on with
        | C c =>
          have h1 : liftC (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) :=
            MvPolynomial.map_C Polynomial.C c
          rw [h1, hto_C, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
            MvPolynomial.eval_C, MvPolynomial.eval_C]
        | add R₁ R₂ h1 h2 => simp only [map_add, h1, h2]
        | mul_X R₁ i h1 =>
          have h2 : liftC (MvPolynomial.X i) = MvPolynomial.X i :=
            MvPolynomial.map_X Polynomial.C i
          rw [map_mul, map_mul, map_mul, h1, h2, hto_X, MvPolynomial.eval_X, map_mul,
            MvPolynomial.eval_X]
      let Iopt : Ideal (MvPolynomial (Option (Fin r)) ℂ) :=
        Ideal.span (insert (toOpt (MvPolynomial.C (Polynomial.X - Polynomial.C t)))
          (toOpt '' (gens : Set S)))
      have hB_not_rad : toOpt (liftC B') ∉ Iopt.radical := by
        rintro ⟨n, hn⟩
        have hle : Iopt ≤ Ideal.comap fromOpt pt.asIdeal := by
          rw [Ideal.span_le]
          intro h hh
          rcases Set.mem_insert_iff.mp hh with rfl | ⟨g, hg, rfl⟩
          · change fromOpt (toOpt _) ∈ pt.asIdeal
            rwa [hfrom_to]
          · change fromOpt (toOpt g) ∈ pt.asIdeal
            rw [hfrom_to]
            exact hmemG g hg
        have hpow : fromOpt (toOpt (liftC B') ^ n) ∈ pt.asIdeal := hle hn
        rw [map_pow, hfrom_to] at hpow
        exact hptB (pt.isPrime.mem_of_pow_mem n hpow)
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) Iopt] at hB_not_rad
      have hex_y : ∃ y ∈ MvPolynomial.zeroLocus ℂ Iopt,
          MvPolynomial.eval y (toOpt (liftC B')) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hB_not_rad ((MvPolynomial.mem_vanishingIdeal_iff).mpr fun y hy => hall y hy)
      replace hB_not_rad := hex_y
      obtain ⟨y, hyI, hyB⟩ := hB_not_rad
      have hy_gen : ∀ h ∈ insert (toOpt (MvPolynomial.C (Polynomial.X - Polynomial.C t)))
          (toOpt '' (gens : Set S)), MvPolynomial.eval y h = 0 := fun h hh =>
        (MvPolynomial.mem_zeroLocus_iff.mp hyI) h (Ideal.subset_span hh)
      have hyt : y none = t := by
        have h0 := hy_gen _ (Set.mem_insert _ _)
        rw [hto_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
          map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0
        exact sub_eq_zero.mp h0
      let x : Fin r → ℂ := fun i => y (some i)
      have hyB' : MvPolynomial.eval x B * MvPolynomial.eval x P₀ ≠ 0 := by
        have h1 : toOpt (liftC B') = toOpt (liftC B) * toOpt (liftC P₀) := by
          simp only [B', map_mul]
        rw [h1, map_mul, hto_eval, hto_eval] at hyB
        exact hyB
      replace hyB := hyB'
      have hxB : MvPolynomial.eval x B ≠ 0 := left_ne_zero_of_mul hyB
      have hxP₀ : MvPolynomial.eval x P₀ ≠ 0 := right_ne_zero_of_mul hyB
      refine ⟨x, ?_, hxB, hxP₀, ?_⟩
      · intro H hHF
        have h0 := hy_gen (toOpt (liftC H)) (Set.mem_insert_of_mem _
          ⟨liftC H, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hHF), rfl⟩)
        rwa [hto_eval] at h0
      · have h0 := hy_gen (toOpt rel) (Set.mem_insert_of_mem _
          ⟨rel, Finset.mem_insert_self _ _, rfl⟩)
        have hCX : MvPolynomial.eval y (toOpt (MvPolynomial.C Polynomial.X)) = y none := by
          rw [hto_C, Polynomial.aeval_X, MvPolynomial.eval_X]
        simp only [rel, map_sub, map_mul, hto_eval, hCX, hyt] at h0
        exact (div_eq_iff hxP₀).mpr (sub_eq_zero.mp h0)
  rw [hEq]
  exact constructible_poly_finite_or_cofinite himg_constr

noncomputable def dehomVec {r : ℕ} (i₀ : Fin (r + 1)) (x : Fin r → ℂ) : Fin (r + 1) → ℂ :=
  Fin.insertNth i₀ 1 x

lemma dehomVec_ne_zero {r : ℕ} (i₀ : Fin (r + 1)) (x : Fin r → ℂ) : dehomVec i₀ x ≠ 0 := by
  intro h; have := congrFun h i₀; simp [dehomVec] at this

noncomputable def dehomPoly {r : ℕ} (i₀ : Fin (r + 1))
    (P : MvPolynomial (Fin (r + 1)) ℂ) : MvPolynomial (Fin r) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C (Fin.insertNth i₀ 1 MvPolynomial.X) P

lemma eval_dehomPoly {r : ℕ} (i₀ : Fin (r + 1)) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (x : Fin r → ℂ) :
    MvPolynomial.eval x (dehomPoly i₀ P) = MvPolynomial.eval (dehomVec i₀ x) P := by
  unfold dehomPoly dehomVec
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add R S hR hS => simp [MvPolynomial.eval₂_add, hR, hS]
  | mul_X R j hR =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X, hR]
    congr 1
    refine Fin.succAboveCases i₀ ?_ ?_ j
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, map_one]
    · intro i
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, MvPolynomial.eval_X]

lemma open_uVar_infinite_affine {W : Set uVar.carrier} (hW : IsOpen W) (hne : W.Nonempty) :
    { t : ℂ | (⟨mkProj ![1, t] (vec2_ne_zero_left t), by simp [uVar_carrier]⟩ : uVar.carrier) ∈ W }
      |>.Infinite := by
  let aff : ℂ → uVar.carrier := fun t =>
    ⟨mkProj ![1, t] (vec2_ne_zero_left t), by simp [uVar_carrier]⟩
  have haff_cont : Continuous aff := by
    refine Continuous.subtype_mk (continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)) _
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const
    · exact continuous_id
  have hpre_open : IsOpen (aff ⁻¹' W) := hW.preimage haff_cont
  have hpre_ne : (aff ⁻¹' W).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨u, hu⟩ := Quotient.exists_rep w.1
    by_cases hu0 : u.1 0 ≠ 0
    · refine ⟨u.1 1 / u.1 0, ?_⟩
      have heq : aff (u.1 1 / u.1 0) = w := by
        apply Subtype.ext; rw [← hu]
        refine Quotient.sound ⟨Units.mk0 (u.1 0) hu0, ?_⟩
        funext j; fin_cases j <;> simp [smul_eq_mul, mul_div_cancel₀ _ hu0]
      change aff (u.1 1 / u.1 0) ∈ W
      rwa [heq]
    · push Not at hu0
      have hu1 : u.1 1 ≠ 0 := fun h1 => u.2 (by funext j; fin_cases j <;> assumption)
      have hlim : Filter.Tendsto (fun n : ℕ => aff ((n : ℂ) + 1)) Filter.atTop (nhds w) := by
        have heq_w : w = ⟨mkProj ![0, 1] (vec2_ne_zero_right 0), by simp [uVar_carrier]⟩ := by
          apply Subtype.ext; rw [← hu]
          refine Quotient.sound ⟨Units.mk0 (u.1 1)⁻¹ (inv_ne_zero hu1), ?_⟩
          funext j; fin_cases j <;> simp [hu0, inv_mul_cancel₀ hu1]
        have hfn : ∀ n : ℕ, aff ((n : ℂ) + 1) =
            ⟨mkProj ![((n : ℂ) + 1)⁻¹, 1] (vec2_ne_zero_right _), by simp [uVar_carrier]⟩ := by
          intro n
          have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          apply Subtype.ext
          refine Quotient.sound ⟨Units.mk0 ((n : ℂ) + 1)⁻¹ (inv_ne_zero hn), ?_⟩
          funext j; fin_cases j <;> simp [inv_mul_cancel₀ hn]
        simp_rw [hfn, heq_w]
        have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) Filter.atTop (nhds 0) := by
          have hr : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ))
              Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h0 : Filter.Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
              Filter.atTop (nhds ((0 : ℝ) : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 0).comp hr
          simpa using h0
        have hg : Continuous (fun z : ℂ =>
            (⟨mkProj ![z, 1] (vec2_ne_zero_right z), by simp [uVar_carrier]⟩ : uVar.carrier)) := by
          refine Continuous.subtype_mk
            (continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)) _
          refine continuous_pi fun j => ?_
          fin_cases j
          · exact continuous_id
          · exact continuous_const
        exact (hg.tendsto 0).comp hinv
      obtain ⟨n, hn⟩ := (hlim.eventually (hW.mem_nhds hw)).exists
      exact ⟨(n : ℂ) + 1, hn⟩
  obtain ⟨t₀, ht₀⟩ := hpre_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre_open t₀ ht₀
  have hinf : (Set.range fun n : ℕ => t₀ + ((δ / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)).Infinite := by
    refine Set.infinite_range_of_injective fun n₁ n₂ h => ?_
    have h1 := Complex.ofReal_injective (add_left_cancel h)
    have hpos : (0 : ℝ) < δ / 2 := half_pos hδ
    have hd1 : (n₁ : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (n₂ : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n₁ : ℝ) + 1 = (n₂ : ℝ) + 1 := by
      have := (div_eq_div_iff hd1 hd2).mp h1
      nlinarith
    exact Nat.cast_injective (R := ℝ) (by linarith)
  refine hinf.mono ?_
  rintro _ ⟨n, rfl⟩
  apply hball
  rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    δ / 2 / ((n : ℝ) + 1) ≤ δ / 2 / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hge
    _ < δ := by linarith

lemma etale_proj_cofinite_affine (E : EtaleNbhd uVar KField etaPt) :
    { t : ℂ | (⟨mkProj ![1, t] (vec2_ne_zero_left t), by simp [uVar_carrier]⟩ : uVar.carrier) ∉
        Set.range E.proj.toContinuousMap }.Finite := by
  obtain ⟨v₀, hv₀⟩ := E.var.carrier_nonempty
  obtain ⟨d, e, Q, P, hQv₀, hrep⟩ := E.proj.isRegular ⟨v₀, hv₀⟩
  obtain ⟨FZ, hFZ, hZeq⟩ := E.var.isVariety.2.1
  obtain ⟨FW, hFW, hWeq⟩ := E.var.isClosed_removed
  have hv₀_notW : v₀ ∉ E.var.removedSet := hv₀.2
  rw [hWeq] at hv₀_notW
  simp only [Set.mem_ofPred_eq, not_forall] at hv₀_notW
  obtain ⟨R₀, hR₀F, hR₀v⟩ := hv₀_notW
  obtain ⟨dR, hdR⟩ := hFW R₀ hR₀F
  obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep v₀
  obtain ⟨i₀, hi₀⟩ := exists_apply_ne_zero u₀.2
  have hXi₀ : ¬ projVanishes (MvPolynomial.X i₀) v₀ := fun h =>
    hi₀ (by simpa [evalAlg] using h u₀ hu₀)
  obtain ⟨O, W, ψ, hO, hv₀O, hW, _, hψ, _⟩ := E.isEtale ⟨v₀, hv₀⟩
  let U1 : Set E.var.carrier :=
    { v | ¬ projVanishes Q v.1 ∧ ¬ projVanishes R₀ v.1 ∧ ¬ projVanishes (MvPolynomial.X i₀) v.1 }
  have hU1_open : IsOpen U1 := by
    have h1 : IsOpen { v : E.var.carrier | ¬ projVanishes Q v.1 } :=
      (isOpen_projNonvanish hrep.1).preimage continuous_subtype_val
    have h2 : IsOpen { v : E.var.carrier | ¬ projVanishes R₀ v.1 } :=
      (isOpen_projNonvanish hdR).preimage continuous_subtype_val
    have h3 : IsOpen { v : E.var.carrier | ¬ projVanishes (MvPolynomial.X i₀) v.1 } :=
      (isOpen_projNonvanish (MvPolynomial.isHomogeneous_X ℂ i₀)).preimage continuous_subtype_val
    exact h1.inter (h2.inter h3)
  have hv₀U1 : (⟨v₀, hv₀⟩ : E.var.carrier) ∈ U1 := ⟨hQv₀, hR₀v, hXi₀⟩
  let Osub : Set O := { x : O | x.1 ∈ U1 }
  have hOsub_open : IsOpen Osub := hU1_open.preimage continuous_subtype_val
  have hWsub_open : IsOpen (Subtype.val '' (ψ '' Osub)) :=
    hW.isOpenMap_subtype_val _ (ψ.isOpenMap Osub hOsub_open)
  have hWsub_ne : (Subtype.val '' (ψ '' Osub)).Nonempty :=
    ⟨(ψ ⟨⟨v₀, hv₀⟩, hv₀O⟩).1, ⟨ψ ⟨⟨v₀, hv₀⟩, hv₀O⟩, ⟨⟨⟨v₀, hv₀⟩, hv₀O⟩, hv₀U1, rfl⟩, rfl⟩⟩
  have hinfW := open_uVar_infinite_affine hWsub_open hWsub_ne
  let Bpoly : MvPolynomial (Fin E.amb) ℂ :=
    dehomPoly i₀ Q * dehomPoly i₀ R₀
  let img : Set ℂ :=
    { t : ℂ | ∃ x : Fin E.amb → ℂ,
        (∀ H ∈ FZ.image (dehomPoly i₀), MvPolynomial.eval x H = 0) ∧
        MvPolynomial.eval x Bpoly ≠ 0 ∧
        MvPolynomial.eval x (dehomPoly i₀ (P 0)) ≠ 0 ∧
        MvPolynomial.eval x (dehomPoly i₀ (P 1)) / MvPolynomial.eval x (dehomPoly i₀ (P 0)) = t }
  have hW_to_img : { t : ℂ |
      (⟨mkProj ![1, t] (vec2_ne_zero_left t), by simp [uVar_carrier]⟩ : uVar.carrier) ∈
        Subtype.val '' (ψ '' Osub) } ⊆ img := by
    intro t ht
    rcases ht with ⟨y, ⟨x, hxU, rfl⟩, hy_eq⟩
    rcases hxU with ⟨hxQ, hxR, hxX⟩
    have hpx : E.proj.toContinuousMap x.1 =
        ⟨mkProj ![1, t] (vec2_ne_zero_left t), by simp [uVar_carrier]⟩ := (hψ x).symm.trans hy_eq
    obtain ⟨z, hz⟩ := Quotient.exists_rep x.1.1
    have hzi : z.1 i₀ ≠ 0 := fun h0 =>
      hxX (hz ▸ (projVanishes_quot_iff (MvPolynomial.isHomogeneous_X ℂ i₀) z).mpr
        (by simpa [evalAlg] using h0))
    let xa : Fin E.amb → ℂ := i₀.removeNth (fun j => z.1 j / z.1 i₀)
    have hdeh : dehomVec i₀ xa = (z.1 i₀)⁻¹ • z.1 := by
      funext j
      unfold dehomVec xa
      refine Fin.succAboveCases i₀ ?_ ?_ j
      · rw [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hzi]
      · intro i
        rw [Fin.insertNth_apply_succAbove]
        change z.1 (i₀.succAbove i) / z.1 i₀ = (z.1 i₀)⁻¹ * z.1 (i₀.succAbove i)
        rw [div_eq_inv_mul]
    have hmk : Quotient.mk'' ⟨dehomVec i₀ xa, dehomVec_ne_zero i₀ xa⟩ = x.1.1 := by
      rw [← hz]
      refine Quotient.sound ⟨Units.mk0 (z.1 i₀) hzi, ?_⟩
      change z.1 i₀ • dehomVec i₀ xa = z.1
      rw [hdeh, smul_inv_smul₀ hzi]
    have hQx : MvPolynomial.eval (dehomVec i₀ xa) Q ≠ 0 := fun h0 =>
      hxQ (hmk ▸ (projVanishes_quot_iff hrep.1 ⟨dehomVec i₀ xa, dehomVec_ne_zero i₀ xa⟩).mpr h0)
    have hRx : MvPolynomial.eval (dehomVec i₀ xa) R₀ ≠ 0 := fun h0 =>
      hxR (hmk ▸ (projVanishes_quot_iff hdR ⟨dehomVec i₀ xa, dehomVec_ne_zero i₀ xa⟩).mpr h0)
    obtain ⟨hneP, hPrep⟩ := hrep.2.2 x.1 ⟨dehomVec i₀ xa, dehomVec_ne_zero i₀ xa⟩ hmk hQx
    have hPeq : mkProj (fun j => MvPolynomial.eval (dehomVec i₀ xa) (P j)) hneP =
        mkProj ![1, t] (vec2_ne_zero_left t) :=
      hPrep.symm.trans (congrArg Subtype.val hpx)
    obtain ⟨c, hc⟩ := (mkProj_eq_iff _ _).mp hPeq
    have hc0 : (c : ℂ) * MvPolynomial.eval (dehomVec i₀ xa) (P 0) = 1 := by
      simpa using congrFun hc 0
    have hc1 : (c : ℂ) * MvPolynomial.eval (dehomVec i₀ xa) (P 1) = t := by
      simpa using congrFun hc 1
    have hP0x : MvPolynomial.eval (dehomVec i₀ xa) (P 0) ≠ 0 := right_ne_zero_of_mul_eq_one hc0
    refine ⟨xa, ?_, ?_, by rwa [eval_dehomPoly], ?_⟩
    · intro H hH
      obtain ⟨H₀, hH₀F, rfl⟩ := Finset.mem_image.mp hH
      rw [eval_dehomPoly]
      have hxZ := x.1.2.1; rw [hZeq] at hxZ
      exact hxZ H₀ hH₀F ⟨dehomVec i₀ xa, dehomVec_ne_zero i₀ xa⟩ hmk
    · simp only [Bpoly, map_mul, eval_dehomPoly]
      exact mul_ne_zero hQx hRx
    · simp only [eval_dehomPoly]
      rw [div_eq_iff hP0x]
      have hlin : (c : ℂ) * (MvPolynomial.eval (dehomVec i₀ xa) (P 1) -
          t * MvPolynomial.eval (dehomVec i₀ xa) (P 0)) = 0 := by
        linear_combination hc1 - t * hc0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left c.ne_zero)
  have himg_inf : img.Infinite := hinfW.mono hW_to_img
  have hcofin : imgᶜ.Finite :=
    (affine_rat_image_finite_or_cofinite _ Bpoly (dehomPoly i₀ (P 0))
      (dehomPoly i₀ (P 1))).resolve_left himg_inf.not_finite
  refine hcofin.subset fun t ht himg => ht ?_
  obtain ⟨xa, hFZa, hBa, hP0a, hdiv⟩ := himg
  simp only [Bpoly, map_mul, eval_dehomPoly] at hBa
  rw [eval_dehomPoly] at hP0a
  rw [eval_dehomPoly, eval_dehomPoly] at hdiv
  let p : ProjSpace E.amb := mkProj (dehomVec i₀ xa) (dehomVec_ne_zero i₀ xa)
  have hp_mem : p ∈ E.var.carrier := by
    refine ⟨?_, ?_⟩
    · rw [hZeq]
      intro H hHF
      obtain ⟨dH, hdH⟩ := hFZ H hHF
      rw [projVanishes_mkProj_iff hdH, evalAlg_complex, ← eval_dehomPoly]
      exact hFZa _ (Finset.mem_image_of_mem _ hHF)
    · rw [hWeq]
      intro hall
      exact right_ne_zero_of_mul hBa (hall R₀ hR₀F ⟨dehomVec i₀ xa, dehomVec_ne_zero i₀ xa⟩ rfl)
  refine ⟨⟨p, hp_mem⟩, Subtype.ext ?_⟩
  obtain ⟨hneP, hPrep⟩ := hrep.2.2 ⟨p, hp_mem⟩ ⟨dehomVec i₀ xa, dehomVec_ne_zero i₀ xa⟩
    rfl (left_ne_zero_of_mul hBa)
  rw [hPrep]
  refine Quotient.sound ⟨Units.mk0 (MvPolynomial.eval (dehomVec i₀ xa) (P 0))⁻¹
    (inv_ne_zero hP0a), ?_⟩
  funext j; fin_cases j
  · simp [inv_mul_cancel₀ hP0a]
  · simp [← hdiv, div_eq_inv_mul, smul_eq_mul]

lemma mor_eq_gMor_comp_of_genEval (E : EtaleNbhd uVar KField etaPt)
    (f : RegMor E.var.carrier ySet) (ε : ℂ)
    (hgen : genEval E f =
      mkProj ![1, 0, -(xGen ^ 2 - algebraMap ℂ KField ε)] (vec3_gen_ne_zero _)) :
    ∀ v : E.var.carrier,
      f.toContinuousMap v = (gMor ε).toContinuousMap (E.proj.toContinuousMap v) := by
  intro v
  apply Subtype.ext
  obtain ⟨df, ef, Qf, Pf, hQfv, hrepf⟩ := f.isRegular v
  obtain ⟨dp, ep, Qp, Pp, hQpv, hrepp⟩ := E.proj.isRegular v
  have hQf : ¬ projVanishes Qf E.genPt := fun h => hQfv ((E.isGen ef Qf hrepf.1).mp h v.1 v.2)
  have hQp : ¬ projVanishes Qp E.genPt := fun h => hQpv ((E.isGen ep Qp hrepp.1).mp h v.1 v.2)
  obtain ⟨u, hu⟩ := Quotient.exists_rep E.genPt
  obtain ⟨hnef, heqf⟩ := genEval_spec E f df ef Qf Pf hrepf hQf u hu
  obtain ⟨hnep, heqp⟩ := E.mapsGen dp ep Qp Pp hrepp hQp u hu
  let gComp : Fin 3 → MvPolynomial (Fin (E.amb + 1)) ℂ := fun j =>
    MvPolynomial.bind₁ Pp (gPoly ε j)
  have hgComp_h : ∀ j, (gComp j).IsHomogeneous (dp * 2) := fun j =>
    isHomogeneous_bind₁ hrepp.2.1 (gPoly_homog ε j)
  have hηeq : (Quotient.mk'' ⟨![1, xGen], vec2_ne_zero_left xGen⟩ : ProjPoint 1 KField) =
      etaPt := rfl
  obtain ⟨c, hc⟩ := eq_smul_of_quotient_mk_eq (hηeq.trans heqp)
  have hgComp_u : ∀ j, evalAlg u.1 (gComp j) = (c : KField) ^ 2 *
      (![(1 : KField), 0, -(xGen ^ 2 - algebraMap ℂ KField ε)] : Fin 3 → KField) j := by
    intro j
    rw [evalAlg_bind₁]
    have h := evalAlg_smul_of_isHomogeneous (gPoly_homog ε j) (c : KField) ![1, xGen]
    rw [hc] at h
    rw [h]
    congr 1
    fin_cases j <;> simp [gPoly, evalAlg]
  have hneg : (fun j => evalAlg u.1 (gComp j)) ≠ 0 := fun h0 =>
    pow_ne_zero 2 c.ne_zero (by simpa [hgComp_u 0] using congrFun h0 0)
  have heqg : genEval E f = mkProj (fun j => evalAlg u.1 (gComp j)) hneg := by
    rw [hgen]
    refine Quotient.sound ⟨c ^ 2, ?_⟩
    funext j; simpa [Pi.smul_apply, smul_eq_mul] using (hgComp_u j).symm
  obtain ⟨b, hb⟩ := eq_smul_of_quotient_mk_eq (heqf.symm.trans heqg)
  obtain ⟨z, hz⟩ := Quotient.exists_rep v.1
  have hQfz : MvPolynomial.eval z.1 Qf ≠ 0 := fun h =>
    hQfv (hz ▸ (projVanishes_quot_iff hrepf.1 z).mpr h)
  have hQpz : MvPolynomial.eval z.1 Qp ≠ 0 := fun h =>
    hQpv (hz ▸ (projVanishes_quot_iff hrepp.1 z).mpr h)
  obtain ⟨hnzf, hfz⟩ := hrepf.2.2 v z hz hQfz
  obtain ⟨hnzp, hpz⟩ := hrepp.2.2 v z hz hQpz
  have hgz := congrArg Subtype.val (gMor_spec ε (E.proj.toContinuousMap v) ⟨_, hnzp⟩ hpz.symm)
  have hgComp_z' : (fun j => MvPolynomial.eval z.1 (gComp j)) =
      ![MvPolynomial.eval z.1 (Pp 0) ^ 2, 0,
        -(MvPolynomial.eval z.1 (Pp 1) ^ 2 - ε * MvPolynomial.eval z.1 (Pp 0) ^ 2)] := by
    funext j; simp only [gComp, eval_bind₁_C]; exact congrFun (gPoly_eval ε _) j
  rw [hfz, hgz]
  refine localRep_cross_eq hnzf (gVec_ne_zero ε hnzp) fun i j => ?_
  let R : MvPolynomial (Fin (E.amb + 1)) ℂ := Pf i * gComp j - Pf j * gComp i
  have hRh : R.IsHomogeneous (df + dp * 2) :=
    ((hrepf.2.1 i).mul (hgComp_h j)).sub
      (by simpa [add_comm] using (hrepf.2.1 j).mul (hgComp_h i))
  have hRη : projVanishes R E.genPt := by
    rw [← hu, projVanishes_quot_iff hRh u]
    have hbi : evalAlg u.1 (gComp i) = (b : KField) * evalAlg u.1 (Pf i) := by
      simpa using (congrFun hb i).symm
    have hbj : evalAlg u.1 (gComp j) = (b : KField) * evalAlg u.1 (Pf j) := by
      simpa using (congrFun hb j).symm
    have hRev : evalAlg u.1 R = evalAlg u.1 (Pf i) * evalAlg u.1 (gComp j) -
        evalAlg u.1 (Pf j) * evalAlg u.1 (gComp i) := by simp [R, evalAlg]
    rw [hRev, hbi, hbj]; ring
  have hRz := ((E.isGen _ R hRh).mp hRη v.1 v.2) z hz
  rw [← congrFun hgComp_z' i, ← congrFun hgComp_z' j]
  simpa [R, evalAlg_complex, map_sub, map_mul] using hRz

lemma differentiableAt_mvPoly_comp {n : ℕ} (c : ℂ → Fin n → ℂ)
    (hc : ∀ i, DifferentiableAt ℂ (fun z => c z i) 0) (P : MvPolynomial (Fin n) ℂ) :
    DifferentiableAt ℂ (fun z => MvPolynomial.eval (c z) P) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add R S hR hS =>
    have : (fun z => MvPolynomial.eval (c z) (R + S)) =
        fun z => MvPolynomial.eval (c z) R + MvPolynomial.eval (c z) S := by funext z; simp
    rw [this]; exact hR.add hS
  | mul_X R i hR =>
    have : (fun z => MvPolynomial.eval (c z) (R * MvPolynomial.X i)) =
        fun z => MvPolynomial.eval (c z) R * c z i := by funext z; simp
    rw [this]; exact hR.mul (hc i)

lemma not_liftable_at_branch (E : EtaleNbhd uVar KField etaPt) (m : PosIdx)
    (f : MorLiftable E.var.carrier xSet ySet qGMor)
    (hf : ∀ v : E.var.carrier,
      f.1.toContinuousMap v = (gMor (aParam m ^ 2)).toContinuousMap (E.proj.toContinuousMap v)) :
    (⟨mkProj ![1, aParam m] (vec2_ne_zero_left _), by simp [uVar_carrier]⟩ : uVar.carrier) ∉
      Set.range E.proj.toContinuousMap := by
  rintro ⟨v₀, hv₀⟩
  obtain ⟨h, hh⟩ := f.2
  obtain ⟨O, W, ψ, _, hv₀O, hW, hπv₀W, hψ, hholo⟩ := E.isEtale v₀
  let a := aParam m
  have ha : a ≠ 0 := aParam_ne_zero m
  let γ₀ : ℂ → uVar.carrier := fun z =>
    ⟨mkProj ![1, a + z] (vec2_ne_zero_left _), by simp [uVar_carrier]⟩
  have hγ₀_0 : γ₀ 0 = E.proj.toContinuousMap v₀ := by simp [γ₀, a, hv₀]
  have hγ₀_cont : Continuous γ₀ := by
    refine Continuous.subtype_mk (continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)) _
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const
    · exact continuous_const.add continuous_id
  have hevW : ∀ᶠ z in nhds (0 : ℂ), γ₀ z ∈ W :=
    hγ₀_cont.continuousAt.eventually (hW.mem_nhds (hγ₀_0.symm ▸ hπv₀W))
  classical
  let γ : ℂ → W := fun z =>
    if hz : γ₀ z ∈ W then ⟨γ₀ z, hz⟩ else ⟨E.proj.toContinuousMap v₀, hπv₀W⟩
  have hγ_holo : IsHolomorphicCurveAt (fun z => (γ z).1.1) := by
    refine ⟨fun z => ![1, a + z], vec2_ne_zero_left _, ?_, ?_⟩
    · intro j; fin_cases j
      · exact differentiableAt_const 1
      · exact (differentiableAt_id).const_add a
    · filter_upwards [hevW] with z hz
      exact ⟨vec2_ne_zero_left _, by simp only [γ, dif_pos hz, γ₀]; rfl⟩
  obtain ⟨c, _, hcd, hcev⟩ := hholo γ hγ_holo
  let vCurve : ℂ → E.var.carrier := fun z => (ψ.symm (γ z)).1
  have hvCurve0 : vCurve 0 = v₀ := by
    have hγ0 : γ 0 = ψ ⟨v₀, hv₀O⟩ := by
      apply Subtype.ext
      have h0W : γ₀ 0 ∈ W := hγ₀_0.symm ▸ hπv₀W
      simp only [γ, dif_pos h0W, hγ₀_0]
      exact (hψ ⟨v₀, hv₀O⟩).symm
    change (ψ.symm (γ 0)).1 = v₀
    rw [hγ0, ψ.symm_apply_apply]
  obtain ⟨dh, eh, Qh, Ph, hQhv, hreph⟩ := h.isRegular v₀
  obtain ⟨hcn0, hvc0⟩ := hcev.self_of_nhds
  have hvc0' : Quotient.mk'' ⟨c 0, hcn0⟩ = v₀.1 := hvc0.symm.trans (congrArg Subtype.val hvCurve0)
  have hQh0 : MvPolynomial.eval (c 0) Qh ≠ 0 := fun h0 =>
    hQhv (hvc0' ▸ (projVanishes_quot_iff hreph.1 ⟨c 0, hcn0⟩).mpr h0)
  have hQh_diff : DifferentiableAt ℂ (fun z => MvPolynomial.eval (c z) Qh) 0 :=
    differentiableAt_mvPoly_comp c hcd Qh
  have hevQh : ∀ᶠ z in nhds (0 : ℂ), MvPolynomial.eval (c z) Qh ≠ 0 :=
    hQh_diff.continuousAt.eventually (isOpen_ne.mem_nhds hQh0)
  let w : ℂ → Fin 4 → ℂ := fun z j => MvPolynomial.eval (c z) (Ph j)
  have hw_diff : ∀ j, DifferentiableAt ℂ (fun z => w z j) 0 := fun j =>
    differentiableAt_mvPoly_comp c hcd (Ph j)
  have hev_eq : ∀ᶠ z in nhds (0 : ℂ),
      w z 0 * w z 3 = w z 1 * w z 2 ∧
      w z 1 + w z 2 = 0 ∧
      w z 3 = -(2 * a * z + z ^ 2) * w z 0 ∧
      w z 0 ≠ 0 := by
    filter_upwards [hevW, hcev, hevQh] with z hzW ⟨hcnz, hvcz⟩ hQhz
    obtain ⟨hnew, hhw⟩ := hreph.2.2 (vCurve z) ⟨c z, hcnz⟩ hvcz.symm hQhz
    have hxmem : mkProj (w z) hnew ∈ xSet := by
      have h2 := (h.toContinuousMap (vCurve z)).2; rwa [hhw] at h2
    have hrel : w z 0 * w z 3 = w z 1 * w z 2 :=
      sub_eq_zero.mp ((mkProj_mem_xSet_iff hnew).mp hxmem)
    obtain ⟨hneq, hqw⟩ := qGMor_spec (h.toContinuousMap (vCurve z)) ⟨w z, hnew⟩ hhw.symm
    have hproj_z : E.proj.toContinuousMap (vCurve z) = γ₀ z := by
      have := hψ (ψ.symm (γ z))
      rw [ψ.apply_symm_apply] at this
      exact this.symm.trans (by simp [γ, dif_pos hzW])
    have hgz : (qGMor.toContinuousMap (h.toContinuousMap (vCurve z))).1 =
        mkProj ![1 ^ 2, 0, -((a + z) ^ 2 - a ^ 2 * 1 ^ 2)]
          (gVec_ne_zero (a ^ 2) (vec2_ne_zero_left (a + z))) := by
      rw [hh (vCurve z), hf (vCurve z), hproj_z]
      exact congrArg Subtype.val
        (gMor_spec (a ^ 2) (γ₀ z) ⟨![1, a + z], vec2_ne_zero_left (a + z)⟩ rfl)
    obtain ⟨b, hb⟩ := (mkProj_eq_iff _ _).mp (hgz.symm.trans hqw)
    have hb0 : w z 0 = (b : ℂ) := by simpa using (congrFun hb 0).symm
    have hb1 : -(w z 1 + w z 2) = 0 := by simpa using (congrFun hb 1).symm
    have hb2 : w z 3 = (b : ℂ) * (-((a + z) ^ 2 - a ^ 2)) := by
      simpa using (congrFun hb 2).symm
    refine ⟨hrel, neg_eq_zero.mp hb1, ?_, hb0 ▸ b.ne_zero⟩
    rw [hb2, ← hb0]; ring
  have hw00 : w 0 0 ≠ 0 := hev_eq.self_of_nhds.2.2.2
  let φ : ℂ → ℂ := fun z => w z 1 / w z 0
  have hφ_diff : DifferentiableAt ℂ φ 0 := (hw_diff 1).div (hw_diff 0) hw00
  have hφ_sq : (fun z => φ z ^ 2) =ᶠ[nhds (0 : ℂ)] fun z => 2 * a * z + z ^ 2 := by
    filter_upwards [hev_eq] with z ⟨hrel, h12, h3, hw0⟩
    have hw2 : w z 2 = -w z 1 := by linear_combination h12
    rw [hw2, h3] at hrel
    have hw02 : w z 0 ^ 2 ≠ 0 := pow_ne_zero 2 hw0
    simp only [φ, div_pow]
    rw [div_eq_iff hw02]
    linear_combination hrel
  have hφ0sq : φ 0 ^ 2 = 0 := by simpa using hφ_sq.self_of_nhds
  have hφ0 : φ 0 = 0 := eq_zero_of_pow_eq_zero hφ0sq
  have hd_lhs : HasDerivAt (fun z => φ z ^ 2) 0 0 := by
    have h1 : HasDerivAt (fun z => φ z * φ z)
        (deriv φ 0 * φ 0 + φ 0 * deriv φ 0) 0 := hφ_diff.hasDerivAt.mul hφ_diff.hasDerivAt
    have h0 : deriv φ 0 * φ 0 + φ 0 * deriv φ 0 = 0 := by simp [hφ0]
    rw [h0] at h1
    simpa only [sq] using h1
  have hd_rhs : HasDerivAt (fun z => 2 * a * z + z ^ 2) (2 * a) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => 2 * a * z) (2 * a * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul (2 * a)
    have h2 : HasDerivAt (fun z : ℂ => z * z) ((1 : ℂ) * 0 + 0 * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul (hasDerivAt_id (0 : ℂ))
    have h3 : HasDerivAt (fun z : ℂ => 2 * a * z + z * z)
        (2 * a * 1 + ((1 : ℂ) * 0 + 0 * 1)) 0 := h1.add h2
    have hval : 2 * a * 1 + ((1 : ℂ) * 0 + 0 * 1) = 2 * a := by ring
    rw [hval] at h3
    simpa only [sq] using h3
  have h0eq : (0 : ℂ) = 2 * a := (hd_lhs.congr_of_eventuallyEq hφ_sq.symm).unique hd_rhs
  exact mul_ne_zero two_ne_zero ha h0eq.symm

noncomputable def sTilde :
    Set (ColimMorLiftable uVar KField etaPt xSet ySet qGMor) :=
  Set.range fun m : PosIdx => Quot.mk _ ⟨etaleConic m, gTildeLift m⟩

lemma isClosed_coinduced_mp {α β : Type*} {τ : TopologicalSpace α} {g : α → β} {s : Set β}
    (h : @IsClosed β (TopologicalSpace.coinduced g τ) s) : @IsClosed α τ (g ⁻¹' s) :=
  @isClosed_coinduced α β τ s g |>.mp h

lemma isClosed_coinduced_mpr {α β : Type*} {τ : TopologicalSpace α} {g : α → β} {s : Set β}
    (h : @IsClosed α τ (g ⁻¹' s)) : @IsClosed β (TopologicalSpace.coinduced g τ) s :=
  @isClosed_coinduced α β τ s g |>.mpr h

lemma isClosed_sTilde :
    @IsClosed _ (colimLiftTop 1 uVar KField etaPt xSet ySet qGMor) sTilde := by
  rw [isClosed_iSup_iff]
  intro E
  refine isClosed_coinduced_mpr (isClosed_of_finite_morLiftable 1 E.var.carrier xSet ySet qGMor ?_)
  let preE : Set (MorLiftable E.var.carrier xSet ySet qGMor) :=
    { f | Quot.mk (colimLiftRel uVar KField etaPt xSet ySet qGMor) ⟨E, f⟩ ∈ sTilde }
  let badT : Set ℂ :=
    { t : ℂ | (⟨mkProj ![1, t] (vec2_ne_zero_left t), by simp [uVar_carrier]⟩ : uVar.carrier) ∉
        Set.range E.proj.toContinuousMap }
  have hbad_fin : badT.Finite := etale_proj_cofinite_affine E
  have hex_m : ∀ f : preE, ∃ m : PosIdx,
      genEval E f.1.1 =
        mkProj ![1, 0, -(xGen ^ 2 - algebraMap ℂ KField (aParam m ^ 2))]
          (vec3_gen_ne_zero _) := by
    intro f
    obtain ⟨m, hm⟩ := f.2
    refine ⟨m, ?_⟩
    have hnat := congrArg (colimEval ∘ colimNaturalMap uVar KField etaPt xSet ySet qGMor) hm.symm
    exact hnat.trans (genEval_gTilde m)
  let toBad : preE → badT := fun f =>
    let m := (hex_m f).choose
    ⟨aParam m, not_liftable_at_branch E m f.1
      (mor_eq_gMor_comp_of_genEval E f.1.1 (aParam m ^ 2) (hex_m f).choose_spec)⟩
  have htoBad_inj : Function.Injective toBad := by
    intro f₁ f₂ h
    have ha : aParam (hex_m f₁).choose = aParam (hex_m f₂).choose := congrArg Subtype.val h
    have hgen : genEval E f₁.1.1 = genEval E f₂.1.1 := by
      rw [(hex_m f₁).choose_spec, (hex_m f₂).choose_spec, ha]
    exact Subtype.ext (Subtype.ext (genEval_injective E hgen))
  have : Finite badT := hbad_fin.to_subtype
  have : Finite preE := Finite.of_injective toBad htoBad_inj
  exact Set.toFinite preE

lemma not_isHomeomorph_colimNaturalMap :
    ¬ @IsHomeomorph _ _
        (colimLiftTop 1 uVar KField etaPt xSet ySet qGMor)
        (colimMorTop 1 uVar KField etaPt ySet)
        (colimNaturalMap uVar KField etaPt xSet ySet qGMor) := by
  intro hHomeo
  let sImg : Set (ColimMor uVar KField etaPt ySet) :=
    colimNaturalMap uVar KField etaPt xSet ySet qGMor '' sTilde
  have hsImg : @IsClosed _ (colimMorTop 1 uVar KField etaPt ySet) sImg :=
    @IsHomeomorph.isClosedMap _ _
      (colimLiftTop 1 uVar KField etaPt xSet ySet qGMor)
      (colimMorTop 1 uVar KField etaPt ySet) _ hHomeo sTilde isClosed_sTilde
  rw [isClosed_iSup_iff] at hsImg
  have hsId : @IsClosed _ (morBoundedDegTop 1 uVar.carrier ySet)
      { f : RegMor uVar.carrier ySet |
        Quot.mk (colimMorRel uVar KField etaPt ySet) ⟨etaleId, f⟩ ∈ sImg } :=
    isClosed_coinduced_mp (hsImg etaleId)
  rw [isClosed_iSup_iff] at hsId
  let Sub3 := { f : RegMor uVar.carrier ySet // HasGraphDegreeLE 1 f 3 }
  let topSub3 : TopologicalSpace Sub3 :=
    TopologicalSpace.induced (fun g : Sub3 => g.1.toContinuousMap) ContinuousMap.compactOpen
  have hs3 : @IsClosed Sub3 topSub3
      { g : Sub3 | Quot.mk (colimMorRel uVar KField etaPt ySet) ⟨etaleId, g.1⟩ ∈ sImg } :=
    isClosed_coinduced_mp
      (s := { f : RegMor uVar.carrier ySet |
        Quot.mk (colimMorRel uVar KField etaPt ySet) ⟨etaleId, f⟩ ∈ sImg }) (hsId 3)
  let seq3 : ℕ → Sub3 := fun n =>
    ⟨gMor ((((n + 1 : ℕ) : ℂ)⁻¹) ^ 2), hasGraphDegreeLE_gMor _⟩
  let lim3 : Sub3 := ⟨gMor 0, hasGraphDegreeLE_gMor 0⟩
  have htend : Filter.Tendsto seq3 Filter.atTop (nhds lim3) := by
    rw [nhds_induced, Filter.tendsto_comap_iff]
    exact tendsto_gMor_seq.comp (Filter.tendsto_add_atTop_nat 1)
  have hmem_seq : ∀ n : ℕ,
      Quot.mk (colimMorRel uVar KField etaPt ySet) ⟨etaleId, (seq3 n).1⟩ ∈ sImg := by
    intro n
    let m : PosIdx := ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n)⟩
    exact ⟨Quot.mk _ ⟨etaleConic m, gTildeLift m⟩, ⟨m, rfl⟩, colimNaturalMap_gTilde m⟩
  have hmem_lim : Quot.mk (colimMorRel uVar KField etaPt ySet) ⟨etaleId, lim3.1⟩ ∈ sImg :=
    hs3.mem_of_tendsto htend (Filter.Eventually.of_forall hmem_seq)
  rcases hmem_lim with ⟨_, ⟨m, rfl⟩, hEq⟩
  have hev := congrArg colimEval hEq
  have h1 : colimEval (colimNaturalMap uVar KField etaPt xSet ySet qGMor
      (Quot.mk _ ⟨etaleConic m, gTildeLift m⟩)) =
      mkProj ![1, 0, -(xGen ^ 2 - algebraMap ℂ KField (aParam m ^ 2))] (vec3_gen_ne_zero _) :=
    (congrArg colimEval (colimNaturalMap_gTilde m)).trans (genEval_gMor (aParam m ^ 2))
  have h2 : colimEval (Quot.mk _ ⟨etaleId, lim3.1⟩) =
      mkProj ![1, 0, -(xGen ^ 2 - algebraMap ℂ KField 0)] (vec3_gen_ne_zero _) :=
    genEval_gMor 0
  rw [h1, h2] at hev
  obtain ⟨c, hc⟩ := (mkProj_eq_iff _ _).mp hev
  have hc1 : (c : KField) = 1 := by simpa using congrFun hc 0
  have hc2 := congrFun hc 2
  simp only [Pi.smul_apply, smul_eq_mul, hc1, one_mul, Matrix.cons_val, map_zero,
    sub_zero] at hc2
  have ha0 : algebraMap ℂ KField (aParam m ^ 2) = 0 := by linear_combination hc2
  have ha0' : aParam m ^ 2 = 0 :=
    (RingHom.injective (algebraMap ℂ KField)) (ha0.trans (map_zero _).symm)
  exact pow_ne_zero 2 (aParam_ne_zero m) ha0'

end MO429238Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429238.main) := by
  intro hmain
  exact MO429238Proof.not_isHomeomorph_colimNaturalMap
    (hmain 1 1 MO429238Proof.uVar Nat.one_pos MO429238Proof.isSmoothOfDim_uVar
      MO429238Proof.KField MO429238Proof.etaPt MO429238Proof.isAlgClosureOfFuncField_etaPt
      3 2 MO429238Proof.xSet MO429238Proof.ySet
      MO429238Proof.GGrp MO429238Proof.qGMor MO429238Proof.isProjGroupQuotient_qGMor)
