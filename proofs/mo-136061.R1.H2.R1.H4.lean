import OMAReductions.R_mo_136061_R1_H2_R1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Sequence

/-! The high-degree Fourier comparison, valid for every cutoff from 105 onward.

Credit: @Midvoy
-/

section

namespace MO136061.ContactSystem
def mult (i : ℕ) := 2*i+1
def wt (i : ℕ) : ℚ := 8/(9*(mult i:ℚ)^2-1)
end MO136061.ContactSystem

namespace MO136061.ResidualBudget
def w (j : ℕ) : ℚ := 8/((j:ℚ)^2-1)
end MO136061.ResidualBudget

namespace MO136061.CertifiedDeficit
def top : ℚ := 127324/100000
def bottom : ℚ := 127323/100000

theorem pi_bounds : (bottom:ℝ)≤4/Real.pi ∧ 4/Real.pi≤(top:ℝ) := by
  norm_num [bottom,top]; constructor
  · rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_d6]
  · rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_d6]
end MO136061.CertifiedDeficit

end

section

/-! Degree-controlled spectral factors for nonnegative polynomials. -/

open Polynomial Set

namespace MO136061.SpectralFactor
noncomputable section

def quadratic (z : ℂ) : ℝ[X] := (X-C z.re)^2+C (z.im^2)

private theorem qdeg (z : ℂ) : (quadratic z).natDegree=2 := by
  unfold quadratic
  rw [natDegree_add_eq_left_of_degree_lt]
  · simp [natDegree_pow]
  · apply lt_of_le_of_lt degree_C_le
    simp [degree_pow,degree_X_sub_C]

private theorem qeval (z : ℂ) (x : ℝ) :
    (quadratic z).eval x = ‖(x:ℂ)-z‖^2 := by
  simp only [quadratic,eval_add,eval_sub,eval_pow,eval_X,eval_C,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem root_factor (p : ℝ[X]) (pos : ∀ x, 0 ≤ p.eval x) (deg : 0 < p.natDegree) :
    ∃ z : ℂ, quadratic z ∣ p := by
  by_cases root : ∃ x : ℝ, p.eval x=0
  · obtain ⟨a,ha⟩ := root
    have hm : IsLocalMin (fun x => p.eval x) a := Filter.Eventually.of_forall
      (fun x => by change p.eval a ≤ p.eval x; rw [ha]; exact pos x)
    have hd := hm.hasDerivAt_eq_zero (p.hasDerivAt a)
    obtain ⟨b,hb⟩ := (dvd_iff_isRoot.mpr ha : X-C a ∣ p)
    have hb0 : b.eval a=0 := by
      rw [hb,derivative_mul,derivative_X_sub_C] at hd
      simpa using hd
    obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr hb0 : X-C a ∣ b)
    exact ⟨a,q,by rw [hb,hq]; simp [quadratic,pow_two,mul_assoc]⟩
  · obtain ⟨z,hr⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
      (show p.degree≠0 by intro h; exact deg.ne' (natDegree_eq_of_degree_eq_some (n:=0) h))
    have im : z.im ≠ 0 := by
      intro hz
      apply root
      refine ⟨z.re,?_⟩
      have eq : (z.re:ℂ)=z := Complex.ext (by simp) (by simp [hz])
      rw [←eq] at hr
      have he := aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) z.re p
      exact Complex.ofReal_eq_zero.mp (he.symm.trans hr)
    refine ⟨z,?_⟩
    have eq : quadratic z = X^2-C (2*z.re)*X+C (‖z‖^2) := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [quadratic,map_add,map_mul,map_pow,map_ofNat]
      ring
    rw [eq]
    exact p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hr im

/-- A polynomial nonnegative on the real line is the absolute square of
a complex polynomial on that line. The degree bound includes zero. -/
theorem nonnegative_factor (p : ℝ[X]) (pos : ∀ x, 0 ≤ p.eval x) :
    ∃ P : ℂ[X], 2*P.natDegree ≤ p.natDegree ∧
      ∀ x : ℝ, p.eval x=‖P.eval (x:ℂ)‖^2 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases zero : n=0
    · have e := eq_C_of_natDegree_eq_zero (hn.trans zero)
      have nonneg : 0 ≤ p.coeff 0 := by rw [coeff_zero_eq_eval_zero]; exact pos 0
      refine ⟨C (Real.sqrt (p.coeff 0) : ℂ),by simp,fun x => ?_⟩
      conv_lhs => rw [e,eval_C]
      rw [eval_C,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt nonneg]
    obtain ⟨z,q,eq⟩ := root_factor p pos (by omega)
    have pn : p≠0 := by intro h; rw [h,natDegree_zero] at hn; omega
    have zn : quadratic z ≠ 0 := by
      intro h; have e := qdeg z; rw [h,natDegree_zero] at e; contradiction
    have qn : q≠0 := by intro h; apply pn; simp [eq,h]
    have degrees : 2+q.natDegree=n := by
      simpa only [eq,natDegree_mul zn qn,qdeg] using hn
    have identity (x : ℝ) : p.eval x=‖(x:ℂ)-z‖^2*q.eval x := by rw [eq,eval_mul,qeval]
    have off (x : ℝ) (hx : x ≠ z.re) : 0 ≤ q.eval x := by
      have nz : (x:ℂ)-z ≠ 0 := fun h => hx (congrArg Complex.re (sub_eq_zero.mp h))
      exact nonneg_of_mul_nonneg_right ((identity x) ▸ pos x) (pow_pos (norm_pos_iff.mpr nz) 2)
    have nonnegative (x : ℝ) : 0 ≤ q.eval x := by
      by_cases ne : x ≠ z.re
      · exact off x ne
      · have e := not_ne_iff.mp ne
        apply ge_of_tendsto ((q.hasDerivAt x).continuousAt.continuousWithinAt (s:=Ioi x))
        apply Filter.mem_of_superset self_mem_nhdsWithin
        intro y hy
        exact off y (by rw [←e]; exact (show x<y from hy).ne')
    obtain ⟨Q,hQ,eQ⟩ := ih q.natDegree (by omega) q nonnegative rfl
    refine ⟨(X-C z)*Q,?_,fun x => ?_⟩
    · have h : ((X-C z)*Q).natDegree ≤ (X-C z).natDegree+Q.natDegree := natDegree_mul_le
      rw [natDegree_X_sub_C] at h
      omega
    · rw [identity,eQ,eval_mul,eval_sub,eval_X,eval_C,norm_mul,mul_pow]

end
end MO136061.SpectralFactor

end

section

/-! Monic orthogonal polynomials of a strictly positive interval functional. -/

open Polynomial Set Finset

namespace MO136061.OrthogonalPolynomial
noncomputable section

def Positive (L : ℝ[X] →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : ℝ[X], p≠0 → (∀ x∈Icc (0:ℝ) 1, 0≤p.eval x) → 0<L p

private def series {k : ℕ} (c : Fin k → ℝ) : ℝ[X] :=
  ∑ i : Fin k, c i • X^(i:ℕ)

private theorem coeff_series {k : ℕ} (c : Fin k → ℝ) (i : Fin k) :
    (series c).coeff i=c i := by
  simp only [series,finsetSum_coeff,coeff_smul,coeff_X_pow,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have ne : (i:ℕ)≠j := fun e => h (Fin.ext e.symm)
    simp [ne,ne.symm]
  · simp

private theorem series_deg {k : ℕ} (hk : 0<k) (c : Fin k → ℝ) : (series c).natDegree<k := by
  have h : (series c).natDegree ≤ k-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_smul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
  omega

private theorem moment_sum {k : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (c : Fin k → ℝ) :
    L (p*series c)=∑ i : Fin k, c i*L (p*X^(i:ℕ)) := by
  simp only [series,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]

private def system (k : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun c i := L (X^(i:ℕ)*series c)
  map_add' c d := by
    funext i; simp [moment_sum,add_mul,Finset.sum_add_distrib]
  map_smul' t c := by
    funext i; simp [moment_sum,mul_assoc,Finset.mul_sum]

/-- The positive Gram matrix is nonsingular, so there is a monic polynomial
orthogonal to every polynomial of strictly smaller degree. -/
theorem exists_monic (L : ℝ[X] →ₗ[ℝ] ℝ) (pos : Positive L) (k : ℕ) (hk : 0<k) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree=k ∧ ∀ q : ℝ[X], q.natDegree<k → L (p*q)=0 := by
  have injective : Function.Injective (system k L) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have sq : L (series c*series c)=0 := by
      rw [moment_sum]
      apply Finset.sum_eq_zero
      intro i _
      have e : L (X^(i:ℕ)*series c)=0 := congrFun hc i
      rw [mul_comm (series c),e,mul_zero]
    have eq : series c=0 := by
      by_contra ne
      have gt := pos _ (mul_ne_zero ne ne) (fun x _ => by rw [eval_mul]; exact mul_self_nonneg _)
      linarith only [sq,gt]
    funext i
    have h := congrArg (fun p : ℝ[X] => p.coeff (i:ℕ)) eq
    simpa [coeff_series] using h
  obtain ⟨c,hc⟩ := (system k L).surjective_of_injective injective (fun i : Fin k => L (X^(i:ℕ)*X^k))
  let p : ℝ[X] := X^k-series c
  have sz := series_deg hk c
  have small : (series c).degree < (k:WithBot ℕ) :=
    (degree_le_natDegree).trans_lt (by exact_mod_cast sz)
  have basis (i : Fin k) : L (p*X^(i:ℕ))=0 := by
    have e : L (X^(i:ℕ)*series c)=L (X^(i:ℕ)*X^k) := congrFun hc i
    simp only [p,sub_mul,map_sub,sub_eq_zero]
    rw [mul_comm (X^k),mul_comm (series c),e]
  refine ⟨p,monic_X_pow_sub small,?_,?_⟩
  · change (X^k-series c).natDegree=k
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using sz),natDegree_X_pow]
  · intro q hq
    have eq : q=series (fun i : Fin k => q.coeff i) := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hq]
      simp only [series,smul_eq_C_mul]
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => C (q.coeff i)*X^i) k).symm
    rw [eq,moment_sum]
    simp [basis]

private theorem splits_real (p : ℝ[X]) (real : ∀ z : ℂ, aeval z p=0 → z.im=0) : p.Splits := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases zero : n=0
    · rw [eq_C_of_natDegree_eq_zero (hn.trans zero)]; exact Splits.C _
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
      (show p.degree≠0 by intro h; exact zero (hn.symm.trans (natDegree_eq_of_degree_eq_some (n:=0) h)))
    have ze : (z.re:ℂ)=z := Complex.ext (by simp) (by simp [real z hz])
    have root : p.eval z.re=0 := by
      rw [←ze] at hz
      exact Complex.ofReal_eq_zero.mp ((aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℂ) z.re p).symm.trans hz)
    obtain ⟨q,eq⟩ := (dvd_iff_isRoot.mpr root : X-C z.re ∣ p)
    have nz : q≠0 := by intro e; simp [eq,e] at hn; omega
    have deg : 1+q.natDegree=n := by simpa only [eq,natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C] using hn
    have sq := ih q.natDegree (by omega) q (fun w hw => real w (by rw [eq,map_mul,hw,mul_zero])) rfl
    rw [eq]
    exact (Splits.X_sub_C _).mul sq

private theorem no_factor {L : ℝ[X] →ₗ[ℝ] ℝ} (pos : Positive L) {p : ℝ[X]} (nz : p≠0)
    (orth : ∀ q : ℝ[X], q.natDegree<p.natDegree → L (p*q)=0)
    (g : ℝ[X]) (deg : 0<g.natDegree) (good : ∀ x∈Icc (0:ℝ) 1, 0≤g.eval x) : ¬g∣p := by
  rintro ⟨q,eq⟩
  have gn : g≠0 := by intro h; simp [h] at deg
  have qn : q≠0 := by intro h; exact nz (by simp [eq,h])
  have h := orth q (by rw [eq,natDegree_mul gn qn]; omega)
  have positive := pos (p*q) (mul_ne_zero nz qn) (fun x hx => by
    rw [eq,eval_mul,eval_mul,mul_assoc]; exact mul_nonneg (good x hx) (mul_self_nonneg _))
  linarith only [h,positive]

/-- Every orthogonal polynomial has exactly its degree many distinct roots,
all in the open interval. Non-real, repeated, and exterior roots would give
a lower-degree test polynomial with a strictly positive moment. -/
theorem roots {L : ℝ[X] →ₗ[ℝ] ℝ} (pos : Positive L) {p : ℝ[X]} (nz : p≠0)
    (orth : ∀ q : ℝ[X], q.natDegree<p.natDegree → L (p*q)=0) :
    p.Splits ∧ p.roots.Nodup ∧ ∀ x∈p.roots, x∈Ioo (0:ℝ) 1 := by
  classical
  have exclude := no_factor pos nz orth
  refine ⟨splits_real p ?_,?_,?_⟩
  · intro z hz
    by_contra im
    let g : ℝ[X] := X^2-C (2*z.re)*X+C (‖z‖^2)
    have square : g=(X-C z.re)^2+C (z.im^2) := by
      simp only [g,Complex.sq_norm,Complex.normSq_apply,map_add,map_mul,map_pow,map_ofNat]; ring
    apply exclude g _ _ (p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz im)
    · rw [square,natDegree_add_eq_left_of_degree_lt]
      · simp
      · exact degree_C_le.trans_lt (by simp [degree_pow,degree_X_sub_C])
    · intro x _; rw [square]; simp only [eval_add,eval_pow,eval_sub,eval_X,eval_C]; positivity
  · apply Multiset.nodup_iff_count_le_one.mpr
    intro x
    by_contra! gt
    rw [count_roots] at gt
    have two : 2≤p.rootMultiplicity x := by omega
    apply exclude ((X-C x)^2) (by simp) (fun t _ => by simp; positivity)
    exact (pow_dvd_pow (X-C x) two).trans (p.pow_rootMultiplicity_dvd x)
  · intro x hx
    have div : X-C x∣p := dvd_iff_isRoot.mpr ((mem_roots nz).mp hx)
    constructor
    · by_contra! out
      apply exclude (X-C x) (by simp) _ div
      intro t ht; simp; linarith only [ht.1,out]
    · by_contra! out
      apply exclude (-(X-C x)) (by rw [natDegree_neg,natDegree_X_sub_C]; decide) _ (neg_dvd.mpr div)
      intro t ht; simp; linarith only [ht.2,out]

end
end MO136061.OrthogonalPolynomial

end

section

/-! Positive Gauss and right Gauss–Radau rules with their sharp exactness degrees. -/

open Polynomial Set Finset MO136061.OrthogonalPolynomial

namespace MO136061.GaussianQuadrature
noncomputable section

private theorem rule (L : ℝ[X] →ₗ[ℝ] ℝ) (pos : Positive L) (s : Finset ℝ) (sn : s.Nonempty)
    (p : ℝ[X]) (monic : p.Monic) (size : p.natDegree=s.card) (roots : ∀ x∈s, p.eval x=0)
    (k : ℕ) (hk : 0<k) (orth : ∀ q : ℝ[X], q.natDegree<k → L (p*q)=0)
    (enough : 2*(s.card-1)<s.card+k) :
    ∃ weights : ℝ → ℝ, (∀ x∈s, 0<weights x) ∧ ∀ q : ℝ[X], q.natDegree<s.card+k →
      L q=∑ x ∈ s, weights x*q.eval x := by
  classical
  let basis := Lagrange.basis s id
  let weights := fun x => L (basis x)
  have inj : InjOn (id : ℝ → ℝ) (s:Set ℝ) := Function.injective_id.injOn
  have po : p ≠ 1 := by
    intro h
    rw [h,natDegree_one] at size
    exact (Finset.card_pos.mpr sn).ne' size.symm
  have formula (q : ℝ[X]) (hq : q.natDegree<s.card+k) : L q=∑ x ∈ s, weights x*q.eval x := by
    let r := q %ₘ p
    have qd : (q /ₘ p).natDegree<k := by rw [natDegree_divByMonic _ monic,size]; omega
    have eq := modByMonic_add_div q p
    change r+p*(q /ₘ p)=q at eq
    have lr : L r=L q := by rw [←eq,map_add,orth _ qd,add_zero]
    have rd : r.degree < (s.card:WithBot ℕ) := by
      apply degree_le_natDegree.trans_lt
      rw [←size]
      exact_mod_cast natDegree_modByMonic_lt q monic po
    have vals (x : ℝ) (hx : x∈s) : r.eval x=q.eval x := by
      conv_rhs => rw [←eq,eval_add,eval_mul,roots x hx,zero_mul,add_zero]
    have repr := Lagrange.eq_interpolate_of_eval_eq (fun x => q.eval x) inj rd vals
    rw [←lr,repr,Lagrange.interpolate_apply,map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
  refine ⟨weights,?_,formula⟩
  intro x hx
  have ne : basis x ≠ 0 := Lagrange.basis_ne_zero inj hx
  have lpos := pos ((basis x)^2) (pow_ne_zero _ ne) (fun y _ => by rw [eval_pow]; positivity)
  have pd : ((basis x)^2).natDegree<s.card+k := by
    simp only [basis,natDegree_pow,Lagrange.natDegree_basis inj hx]; exact enough
  rw [formula _ pd,Finset.sum_eq_single_of_mem x hx] at lpos
  · have ex : (basis x).eval x=1 := Lagrange.eval_basis_self inj hx
    simpa only [eval_pow,ex,one_pow,mul_one] using lpos
  · intro y hy hne
    have ey : (basis x).eval y=0 := Lagrange.eval_basis_of_ne (v:=id) hne.symm hy
    simp [eval_pow,ey]

/-- k strictly interior nodes with positive weights integrate every
polynomial of degree at most 2k−1 exactly. -/
theorem gauss (L : ℝ[X] →ₗ[ℝ] ℝ) (pos : Positive L) (k : ℕ) (hk : 0<k) :
    ∃ (s : Finset ℝ) (weights : ℝ → ℝ), s.card=k ∧ (∀ x∈s, x∈Ioo (0:ℝ) 1) ∧
      (∀ x∈s, 0<weights x) ∧ ∀ q : ℝ[X], q.natDegree<2*k → L q=∑ x ∈ s, weights x*q.eval x := by
  classical
  obtain ⟨p,mono,sz,orth⟩ := exists_monic L pos k hk
  obtain ⟨split,nodup,inside⟩ := roots pos mono.ne_zero (fun q hq => orth q (sz ▸ hq))
  let s := p.roots.toFinset
  have card : s.card=k := by
    rw [show s=p.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup nodup,
      ←split.natDegree_eq_card_roots,sz]
  have atnode (x : ℝ) (hx : x∈s) : p.eval x=0 := (mem_roots mono.ne_zero).mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨w,wp,exactness⟩ := rule L pos s (Finset.card_pos.mp (card ▸ hk)) p mono
    (sz.trans card.symm) atnode k hk orth (by omega)
  exact ⟨s,w,card,fun x hx => inside x (Multiset.mem_toFinset.mp hx),wp,fun q hq => exactness q (by omega)⟩

private def reweight (L : ℝ[X] →ₗ[ℝ] ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := L ((1-X)*p)
  map_add' p q := by rw [mul_add,map_add]
  map_smul' c p := by rw [mul_smul_comm,map_smul]; rfl

/-- The right Gauss–Radau rule has k strictly interior nodes and node 1.
Its positive weights integrate polynomials of degree at most 2k exactly. -/
theorem radau (L : ℝ[X] →ₗ[ℝ] ℝ) (pos : Positive L) (k : ℕ) (hk : 0<k) :
    ∃ (s : Finset ℝ) (weights : ℝ → ℝ), s.card=k ∧ (∀ x∈s, x∈Ioo (0:ℝ) 1) ∧
      (∀ x∈insert 1 s, 0<weights x) ∧ ∀ q : ℝ[X], q.natDegree≤2*k →
        L q=∑ x ∈ insert 1 s, weights x*q.eval x := by
  classical
  have positive : Positive (reweight L) := by
    intro p pn pp
    have ne : (1:ℝ[X])-X ≠ 0 := by
      intro e; apply X_sub_C_ne_zero (1:ℝ); rw [map_one,sub_eq_zero]; exact (sub_eq_zero.mp e).symm
    apply pos _ (mul_ne_zero ne pn)
    intro x hx
    rw [eval_mul,eval_sub,eval_one,eval_X]
    exact mul_nonneg (sub_nonneg.mpr hx.2) (pp x hx)
  obtain ⟨p,mono,sz,orth⟩ := exists_monic (reweight L) positive k hk
  obtain ⟨split,nodup,inside⟩ := roots positive mono.ne_zero (fun q hq => orth q (sz ▸ hq))
  let s := p.roots.toFinset
  have card : s.card=k := by
    rw [show s=p.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup nodup,
      ←split.natDegree_eq_card_roots,sz]
  have interior (x : ℝ) (hx : x∈s) := inside x (Multiset.mem_toFinset.mp hx)
  have out : 1∉s := fun h => (lt_irrefl 1) (interior 1 h).2
  let t := insert 1 s
  have tc : t.card=k+1 := by simp [t,out,card]
  let r : ℝ[X] := (X-C 1)*p
  have monic : r.Monic := (monic_X_sub_C _).mul mono
  have degree : r.natDegree=t.card := by
    change ((X-C (1:ℝ))*p).natDegree=_
    rw [natDegree_mul (X_sub_C_ne_zero _) mono.ne_zero,natDegree_X_sub_C,sz,tc,Nat.add_comm]
  have vanish (x : ℝ) (hx : x∈t) : r.eval x=0 := by
    rcases Finset.mem_insert.mp hx with eq|mem
    · simp [r,eq]
    · have e := (mem_roots mono.ne_zero).mp (Multiset.mem_toFinset.mp mem)
      simp [r,IsRoot.def.mp e]
  have orth' (q : ℝ[X]) (hq : q.natDegree<k) : L (r*q)=0 := by
    have e := orth q hq
    change L ((1-X)*(p*q))=0 at e
    rw [show r*q= -((1-X)*(p*q)) by dsimp [r]; simp only [map_one]; ring,map_neg,e,neg_zero]
  obtain ⟨w,wp,E⟩ := rule L pos t (Finset.insert_nonempty _ _) r monic degree vanish k hk orth' (by omega)
  exact ⟨s,w,card,interior,wp,fun q hq => E q (by omega)⟩

end
end MO136061.GaussianQuadrature

end

section

/-! Geometric realization of finite support polynomials for MO 136061. -/

open Set MeasureTheory

namespace MO136061.Geometry

noncomputable section

/-- Projection onto the unit normal at angle `t`. -/
def proj (p : ℝ × ℝ) (t : ℝ) : ℝ := p.1 * Real.cos t + p.2 * Real.sin t

/-- Envelope of the support lines with offsets `h` and derivative `g`. -/
def envelope (h g : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (h t * Real.cos t - g t * Real.sin t, h t * Real.sin t + g t * Real.cos t)

theorem proj_envelope (h g : ℝ → ℝ) (t s : ℝ) :
    proj (envelope h g s) t = h s * Real.cos (t-s) + g s * Real.sin (t-s) := by
  simp only [proj, envelope, Real.cos_sub, Real.sin_sub]
  ring

theorem envelope_fst_deriv {h g r : ℝ → ℝ} (t : ℝ)
    (dh : HasDerivAt h (g t) t) (dg : HasDerivAt g (r t-h t) t) :
    HasDerivAt (fun s => (envelope h g s).1) (-(r t) * Real.sin t) t := by
  convert (dh.mul (Real.hasDerivAt_cos t)).sub (dg.mul (Real.hasDerivAt_sin t)) using 1 <;>
    first | rfl | ring

theorem envelope_snd_deriv {h g r : ℝ → ℝ} (t : ℝ)
    (dh : HasDerivAt h (g t) t) (dg : HasDerivAt g (r t-h t) t) :
    HasDerivAt (fun s => (envelope h g s).2) (r t * Real.cos t) t := by
  convert (dh.mul (Real.hasDerivAt_sin t)).add (dg.mul (Real.hasDerivAt_cos t)) using 1 <;>
    first | rfl | ring

theorem envelope_proj_deriv {h g r : ℝ → ℝ} (s t : ℝ)
    (dh : HasDerivAt h (g s) s) (dg : HasDerivAt g (r s-h s) s) :
    HasDerivAt (fun u => proj (envelope h g u) t) (r s * Real.sin (t-s)) s := by
  convert ((envelope_fst_deriv s dh dg).mul_const (Real.cos t)).add
    ((envelope_snd_deriv s dh dg).mul_const (Real.sin t)) using 1 <;>
    first | rfl | (rw [Real.sin_sub]; ring)

/-- A nonnegative curvature radius places every point of the envelope
in every support half-plane, including at angles of zero curvature. -/
theorem envelope_support_le {h g r : ℝ → ℝ}
    (dh : ∀ t, HasDerivAt h (g t) t) (dg : ∀ t, HasDerivAt g (r t-h t) t)
    (hr : ∀ t, 0 ≤ r t) (ph : Function.Periodic h (2*Real.pi))
    (pg : Function.Periodic g (2*Real.pi)) (s t : ℝ) :
    proj (envelope h g s) t ≤ h t := by
  let f := fun u => proj (envelope h g u) t
  have df (u : ℝ) : HasDerivAt f (r u * Real.sin (t-u)) u :=
    envelope_proj_deriv u t (dh u) (dg u)
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun u => (df u).continuousAt)
  have inc : MonotoneOn f (Icc (t-Real.pi) t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      (fun u _ => (df u).differentiableAt.differentiableWithinAt)
    intro u hu
    have z := interior_subset hu
    rw [(df u).deriv]
    exact mul_nonneg (hr u) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [z.2]) (by linarith [z.1]))
  have dec : AntitoneOn f (Icc t (t+Real.pi)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
      (fun u _ => (df u).differentiableAt.differentiableWithinAt)
    intro u hu
    have z := interior_subset hu
    rw [(df u).deriv, show t-u = -(u-t) by ring, Real.sin_neg]
    exact mul_nonpos_of_nonneg_of_nonpos (hr u) (neg_nonpos.mpr
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [z.1]) (by linarith [z.2])))
  have per : Function.Periodic f (2*Real.pi) := by
    intro u
    simp only [f, proj, envelope, ph u, pg u, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hp : (0 : ℝ) < 2*Real.pi := by positivity
  let u := toIcoMod hp (t-Real.pi) s
  have hu := toIcoMod_mem_Ico hp (t-Real.pi) s
  change t-Real.pi ≤ u ∧ u < t-Real.pi + 2*Real.pi at hu
  have shift : f s = f u := by
    have he := (per.zsmul (toIcoDiv hp (t-Real.pi) s)) u
    rw [show u + toIcoDiv hp (t-Real.pi) s • (2*Real.pi) = s from
      toIcoMod_add_toIcoDiv_zsmul ..] at he
    exact he
  have top : f t = h t := by simp [f, proj_envelope]
  change f s ≤ h t
  rw [shift, ← top]
  rcases le_total u t with le | le
  · exact inc ⟨hu.1, le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ le
  · exact dec ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le, by linarith [hu.2]⟩ le

/-- Intersection of all the half-planes with support values `h`. -/
def supportBody (h : ℝ → ℝ) : Set (ℝ × ℝ) := {p | ∀ t, proj p t ≤ h t}

theorem supportBody_convex (h : ℝ → ℝ) : Convex ℝ (supportBody h) := by
  intro p hp q hq a b ha hb hab t
  change (a*p.1+b*q.1)*Real.cos t + (a*p.2+b*q.2)*Real.sin t ≤ h t
  calc
    _ = a*proj p t + b*proj q t := by unfold proj; ring
    _ ≤ a*h t + b*h t := add_le_add (mul_le_mul_of_nonneg_left (hp t) ha)
      (mul_le_mul_of_nonneg_left (hq t) hb)
    _ = h t := by rw [← add_mul, hab, one_mul]

theorem supportBody_compact (h : ℝ → ℝ) : IsCompact (supportBody h) := by
  have closed : IsClosed (supportBody h) := by
    rw [show supportBody h = ⋂ t : ℝ, {p : ℝ × ℝ | proj p t ≤ h t} by
      ext; simp [supportBody]]
    exact isClosed_iInter fun _ => isClosed_le
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
      continuous_const
  apply (isCompact_Icc (α := ℝ × ℝ)
    (a := (-h Real.pi, -h (-(Real.pi/2)))) (b := (h 0, h (Real.pi/2)))).of_isClosed_subset closed
  intro p hp
  have a := hp Real.pi
  have b := hp (-(Real.pi/2))
  have c := hp 0
  have d := hp (Real.pi/2)
  simp [proj] at a b c d
  exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨c,d⟩⟩

theorem supportBody_support {h g r : ℝ → ℝ}
    (dh : ∀ t, HasDerivAt h (g t) t) (dg : ∀ t, HasDerivAt g (r t-h t) t)
    (hr : ∀ t, 0 ≤ r t) (ph : Function.Periodic h (2*Real.pi))
    (pg : Function.Periodic g (2*Real.pi)) (t : ℝ) :
    OMA.S_mo_136061.supportAt (supportBody h) 0 t = h t := by
  let f := fun p : ℝ × ℝ => proj p t
  have greatest : IsGreatest (f '' supportBody h) (h t) := by
    refine ⟨⟨envelope h g t, envelope_support_le dh dg hr ph pg t, ?_⟩, ?_⟩
    · simp [f, proj_envelope]
    · rintro _ ⟨p,hp,rfl⟩
      exact hp t
  simpa [OMA.S_mo_136061.supportAt, f, proj] using greatest.csSup_eq

private theorem interior_of_chords {h : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (p q : ℝ × ℝ) (hp : p ∈ supportBody h) (hq : q ∈ supportBody h)
    (hleft : (p.1-w, p.2) ∈ supportBody h) (hbot : (q.1, q.2-w) ∈ supportBody h) :
    (interior (supportBody h)).Nonempty := by
  let x := (p.1+q.1)/2
  let y := (p.2+q.2)/2
  let U := Ioo (x-w/2) x ×ˢ Ioo (y-w/2) y
  have sub : U ⊆ supportBody h := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩ u
    change (p.1+q.1)/2-w/2 < s ∧ s < (p.1+q.1)/2 at hs
    change (p.2+q.2)/2-w/2 < t ∧ t < (p.2+q.2)/2 at ht
    have horiz : (2*s-q.1)*Real.cos u + p.2*Real.sin u ≤ h u := by
      rcases le_total 0 (Real.cos u) with hc | hc
      · exact (add_le_add (mul_le_mul_of_nonneg_right (by linarith [hs.2] :
          2*s-q.1 ≤ p.1) hc) (le_refl (p.2*Real.sin u))).trans (hp u)
      · exact (add_le_add (mul_le_mul_of_nonpos_right (by linarith [hs.1] :
          p.1-w ≤ 2*s-q.1) hc) (le_refl (p.2*Real.sin u))).trans (hleft u)
    have vert : q.1*Real.cos u + (2*t-p.2)*Real.sin u ≤ h u := by
      rcases le_total 0 (Real.sin u) with hc | hc
      · exact (add_le_add (le_refl (q.1*Real.cos u)) (mul_le_mul_of_nonneg_right (by linarith [ht.2] :
          2*t-p.2 ≤ q.2) hc)).trans (hq u)
      · exact (add_le_add (le_refl (q.1*Real.cos u)) (mul_le_mul_of_nonpos_right (by linarith [ht.1] :
          q.2-w ≤ 2*t-p.2) hc)).trans (hbot u)
    change s*Real.cos u + t*Real.sin u ≤ h u
    linarith only [horiz, vert]
  have inside : U ⊆ interior (supportBody h) := interior_maximal sub (isOpen_Ioo.prod isOpen_Ioo)
  exact ⟨(x-w/4,y-w/4), inside ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,
    ⟨by dsimp; linarith, by dsimp; linarith⟩⟩⟩

def wave (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), (a j * Real.cos ((j : ℝ)*t) + b j * Real.sin ((j : ℝ)*t))

def slope (N : ℕ) (a b : ℕ → ℝ) : ℝ → ℝ :=
  wave N (fun j => j*b j) (fun j => -(j : ℝ)*a j)

def radius (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), (1-(j : ℝ)^2) *
    (a j * Real.cos ((j : ℝ)*t) + b j * Real.sin ((j : ℝ)*t))

theorem wave_deriv (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (wave N a b) (slope N a b t) t := by
  unfold wave slope
  apply HasDerivAt.fun_sum
  intro j _
  have mult := (hasDerivAt_id t).const_mul (j : ℝ)
  convert (((Real.hasDerivAt_cos _).comp t mult).const_mul (a j)).add
    (((Real.hasDerivAt_sin _).comp t mult).const_mul (b j)) using 1 <;>
    first | rfl | (dsimp; ring)

theorem slope_deriv (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (slope N a b) (radius N a b t - wave N a b t) t := by
  have eq : radius N a b t - wave N a b t =
      slope N (fun j => j*b j) (fun j => -(j : ℝ)*a j) t := by
    simp only [radius, slope, wave, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq]
  exact wave_deriv N _ _ t

theorem wave_width {N : ℕ} {a b : ℕ → ℝ} {w : ℝ} (ha : a 0=w/2)
    (he : ∀ j ≤ N, 0 < j → Even j → a j=0 ∧ b j=0) (t : ℝ) :
    wave N a b t + wave N a b (t+Real.pi) = w := by
  unfold wave
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Finset.range (N+1), if j=0 then w else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_add (j : ℝ) t Real.pi, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
      by_cases h0 : j = 0
      · subst j; simp [ha]
      by_cases hEven : Even j
      · obtain ⟨z,z'⟩ := he j (by simpa using hj) (Nat.pos_of_ne_zero h0) hEven
        simp [z,z',h0]
      · have odd := Nat.not_even_iff_odd.mp hEven
        simp [h0, odd.neg_one_pow]; ring
    _ = w := by simp

/-- Every centered coefficient vector allowed by the curvature constraint
is realized by a compact convex body with interior and the specified width. -/
theorem realize {N : ℕ} {w : ℝ} (hw : 0<w) (a b : ℕ → ℝ) (ha : a 0=w/2)
    (he : ∀ j ≤ N, 0 < j → Even j → a j=0 ∧ b j=0)
    (hr : ∀ t, 0 ≤ radius N a b t) :
    OMA.S_mo_136061.Admissible w N (supportBody (wave N a b)) ∧
    ∀ t, OMA.S_mo_136061.supportAt (supportBody (wave N a b)) 0 t = wave N a b t := by
  let h := wave N a b
  let g := slope N a b
  have width : ∀ t, h t+h (t+Real.pi)=w := wave_width ha he
  have gw : ∀ t, g t+g (t+Real.pi)=0 := by
    apply wave_width (w := 0) (a := fun j => j*b j) (b := fun j => -(j : ℝ)*a j)
    · simp
    · intro j hj pos even
      obtain ⟨z,z'⟩ := he j hj pos even
      simp [z,z']
  have period {f : ℝ → ℝ} {c : ℝ} (hf : ∀ t, f t+f (t+Real.pi)=c) :
      Function.Periodic f (2*Real.pi) := by
    intro t
    rw [show t+2*Real.pi = t+Real.pi+Real.pi by ring]
    linarith only [hf t, hf (t+Real.pi)]
  have mem (t : ℝ) : envelope h g t ∈ supportBody h :=
    envelope_support_le (wave_deriv N a b) (slope_deriv N a b) hr (period width) (period gw) t
  have sup (t : ℝ) := supportBody_support (wave_deriv N a b) (slope_deriv N a b)
    hr (period width) (period gw) t
  have opposite (t : ℝ) : envelope h g (t+Real.pi) =
      ((envelope h g t).1-w*Real.cos t, (envelope h g t).2-w*Real.sin t) := by
    have wh : h (t+Real.pi)=w-h t := by linarith only [width t]
    have wg : g (t+Real.pi)= -g t := by linarith only [gw t]
    ext <;> simp [envelope, Real.cos_add, Real.sin_add, wh, wg] <;> ring
  have left := mem (0+Real.pi)
  have bot := mem (Real.pi/2+Real.pi)
  rw [opposite] at left bot
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_one, mul_zero, sub_zero] at left bot
  exact ⟨⟨supportBody_compact h, supportBody_convex h,
    interior_of_chords hw _ _ (mem 0) (mem (Real.pi/2)) left bot,
    fun t => by rw [sup, sup]; exact width t,
    ⟨a,b,sup⟩⟩,sup⟩

end
end MO136061.Geometry

end

section

/-! Scalar Fejér–Riesz factorization, with the exact Fourier degree bound. -/

open Polynomial Set Complex
open scoped ComplexConjugate

namespace MO136061.FejerRiesz
noncomputable section

private theorem eval_range {K : Type*} [CommSemiring K] (P : K[X]) (n : ℕ)
    (h : P.natDegree ≤ n) (x : K) :
    P.eval x = ∑ j ∈ Finset.range (n+1), P.coeff j * x^j := by
  conv_lhs => rw [P.as_sum_range' (n+1) (by omega)]
  simp only [eval_finsetSum,eval_monomial]

private def homog (n : ℕ) (P U D : ℂ[X]) :=
  ∑ j ∈ Finset.range (n+1), C (P.coeff j) * (U^j * D^(n-j))

private theorem homog_degree (n : ℕ) (P U D : ℂ[X]) (hu : U.natDegree ≤ 1) (hd : D.natDegree ≤ 1) :
    (homog n P U D).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  have deg := natDegree_mul_le_of_le (natDegree_pow_le_of_le j hu) (natDegree_pow_le_of_le (n-j) hd)
  have le : j≤n := by simpa using hj
  simpa only [Nat.mul_one,Nat.add_sub_of_le le] using deg

private theorem homog_eval (n : ℕ) (P U D : ℂ[X]) (hp : P.natDegree ≤ n)
    (x : ℂ) (hd : D.eval x ≠ 0) :
    (homog n P U D).eval x = D.eval x ^ n * P.eval (U.eval x / D.eval x) := by
  rw [eval_range P n hp,Finset.mul_sum]
  simp only [homog,eval_finsetSum,eval_mul,eval_C,eval_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j≤n := by simpa using hj
  have power : D.eval x ^ n=D.eval x ^ (n-j)*D.eval x ^ j := by rw [←pow_add,Nat.sub_add_cancel le]
  rw [power,div_pow]
  field_simp

private def realPart (P : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (P.natDegree+1), monomial j (P.coeff j).re

private theorem realPart_degree (P : ℂ[X]) : (realPart P).natDegree ≤ P.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by simpa using hj)

private theorem realPart_eval (P : ℂ[X]) (x : ℝ) : (realPart P).eval x=(P.eval (x:ℂ)).re := by
  rw [eval_range P P.natDegree le_rfl,Complex.re_sum]
  simp only [realPart,eval_finsetSum,eval_monomial,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private def U : ℂ[X] := 1+C I*X
private def D : ℂ[X] := 1-C I*X
private def V : ℂ[X] := C (1/(2*I))*(X-1)
private def E : ℂ[X] := C (1/2)*(X+1)

private theorem degU : U.natDegree ≤ 1 := by
  exact natDegree_add_le_of_le (m:=1) (n:=1) (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
private theorem degD : D.natDegree ≤ 1 := by
  exact natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
private theorem degV : V.natDegree ≤ 1 := by
  apply (natDegree_C_mul_le _ _).trans
  exact natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) (by simp)
private theorem degE : E.natDegree ≤ 1 := by
  apply (natDegree_C_mul_le _ _).trans
  exact natDegree_add_le_of_le (m:=1) (n:=1) (by simp) (by simp)

private theorem DN (x : ℝ) : D.eval (x:ℂ) ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp [D,Complex.mul_re] at e

private theorem conjugate (x : ℝ) : U.eval (x:ℂ)=conj (D.eval (x:ℂ)) := by
  simp [U,D]

private def circle (x : ℝ) := U.eval (x:ℂ)/D.eval (x:ℂ)

private theorem unit (x : ℝ) : ‖circle x‖=1 := by
  rw [circle,conjugate,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr (DN x))]

private def cleared (P : ℂ[X]) (n : ℕ) := realPart (homog n P U D * U^n)

private theorem cleared_degree (P : ℂ[X]) (n : ℕ) : (cleared P n).natDegree ≤ 2*n := by
  apply (realPart_degree _).trans
  have h := natDegree_mul_le_of_le (homog_degree n P U D degU degD) (natDegree_pow_le_of_le n degU)
  simpa only [Nat.mul_one,two_mul] using h

private theorem cleared_eval (P : ℂ[X]) (n : ℕ) (hp : P.natDegree ≤ n) (x : ℝ) :
    (cleared P n).eval x = ‖D.eval (x:ℂ)‖^(2*n) * (P.eval (circle x)).re := by
  rw [cleared,realPart_eval,eval_mul,homog_eval n _ _ _ hp _ (DN x),eval_pow]
  change ((D.eval (x:ℂ)^n*P.eval (circle x)) * U.eval (x:ℂ)^n).re=_
  rw [mul_right_comm,←mul_pow,conjugate,Complex.mul_conj,←Complex.sq_norm,
    ← Complex.ofReal_pow,←pow_mul,Complex.re_ofReal_mul]

private theorem inverse_eval (x : ℝ) : E.eval (circle x)=1/D.eval (x:ℂ) ∧
    V.eval (circle x)= (x:ℂ)/D.eval (x:ℂ) := by
  have nz := DN x
  simp only [D,eval_sub,eval_one,eval_mul,eval_C,eval_X] at nz
  simp only [E,V,circle,U,D,eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_one]
  constructor <;> field_simp [nz,Complex.I_ne_zero] <;> ring

private theorem surj {z : ℂ} (hz : ‖z‖=1) (hne : z ≠ -1) : ∃ x : ℝ, circle x=z := by
  have ss : z.re^2+z.im^2=1 := by
    have h := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at h
    nlinarith only [h]
  have h : 1+z.re≠0 := by
    intro eq
    have hr : z.re= -1 := by linarith
    have hi : z.im=0 := by rw [hr] at ss; apply sq_eq_zero_iff.mp; linarith
    apply hne
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  let x := z.im/(1+z.re)
  refine ⟨x,(div_eq_iff (DN x)).mpr ?_⟩
  apply Complex.ext
  · simp [U,D,Complex.mul_re,Complex.mul_im]
    dsimp only [x]
    field_simp [h]
    linarith only [ss]
  · simp [U,D,Complex.mul_re,Complex.mul_im]
    dsimp only [x]
    field_simp [h]
    <;> ring

/-- A nonnegative real part on the unit circle has a polynomial spectral
factor of the same degree bound, including when it vanishes on the circle. -/
theorem factor (P : ℂ[X]) (n : ℕ) (hp : P.natDegree≤n)
    (nonnegative : ∀ z : ℂ, ‖z‖=1 → 0≤(P.eval z).re) :
    ∃ Q : ℂ[X], Q.natDegree ≤ n ∧ ∀ z : ℂ, ‖z‖=1 → (P.eval z).re=‖Q.eval z‖^2 := by
  have good (x : ℝ) : 0 ≤ (cleared P n).eval x := by
    rw [cleared_eval P n hp]
    exact mul_nonneg (by positivity) (nonnegative _ (unit x))
  obtain ⟨H,size,Hval⟩ := SpectralFactor.nonnegative_factor (cleared P n) good
  have hdeg : H.natDegree ≤ n := by have := cleared_degree P n; omega
  let Q := homog n H V E
  have equality (x : ℝ) : (P.eval (circle x)).re=‖Q.eval (circle x)‖^2 := by
    obtain ⟨de,nu⟩ := inverse_eval x
    have nz := DN x
    have quotient : V.eval (circle x)/E.eval (circle x)=(x:ℂ) := by
      rw [de,nu]; field_simp
    have val : Q.eval (circle x)=(1/D.eval (x:ℂ))^n * H.eval (x:ℂ) := by
      dsimp only [Q]
      rw [homog_eval n _ _ _ hdeg _ (by rw [de]; exact one_div_ne_zero nz),quotient,de]
    have identity := Hval x
    rw [cleared_eval P n hp] at identity
    rw [val,norm_mul,norm_pow,norm_div,norm_one,mul_pow,one_div,inv_pow,inv_pow,←pow_mul]
    rw [←identity,mul_comm n 2,inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))]
  have off {z : ℂ} (hz : ‖z‖=1) (hne : z≠-1) : (P.eval z).re=‖Q.eval z‖^2 := by
    obtain ⟨x,rfl⟩ := surj hz hne
    exact equality x
  refine ⟨Q,homog_degree n H V E degV degE,fun z hz => ?_⟩
  by_cases ne : z≠-1
  · exact off hz ne
  have he := not_ne_iff.mp ne
  rw [he]
  let g := fun t : ℝ => Complex.exp ((t:ℂ)*I)
  have agree : EqOn (fun t => (P.eval (g t)).re) (fun t => ‖Q.eval (g t)‖^2) (Ioo 0 Real.pi) := by
    intro t ht
    apply off (Complex.norm_exp_ofReal_mul_I t)
    intro eq
    have im := congrArg Complex.im eq
    simp [g,Complex.exp_mul_I] at im
    exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' im
  have cg : Continuous g := by dsimp [g]; fun_prop
  have c := agree.closure (Complex.continuous_re.comp (P.continuous.comp cg))
    ((Q.continuous.comp cg).norm.pow 2)
  have mem : Real.pi ∈ closure (Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]; exact ⟨Real.pi_pos.le,le_rfl⟩
  simpa [g,Complex.exp_pi_mul_I] using c mem

def fourierPolynomial (n : ℕ) (a b : ℕ → ℝ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n+1), monomial j ((a j:ℂ)-(b j:ℂ)*I)

theorem fourier_degree (n : ℕ) (a b : ℕ → ℝ) : (fourierPolynomial n a b).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by simpa using hj)

theorem circle_value (y : ℝ) : Complex.exp ((y:ℂ)*I)=(Real.cos y:ℂ)+(Real.sin y:ℂ)*I := by
  rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem fourier_eval (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    ((fourierPolynomial n a b).eval (Complex.exp ((t:ℂ)*I))).re=Geometry.wave n a b t := by
    simp only [fourierPolynomial,eval_finsetSum,eval_monomial,Complex.re_sum,Geometry.wave]
    apply Finset.sum_congr rfl
    intro j _
    have pw : Complex.exp ((t:ℂ)*I)^j=Complex.exp (((j:ℝ)*t:ℝ)*I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [pw,circle_value]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring

/-- The angular version used on the nonnegative error polynomial in the
comparison of the symmetric and unrestricted Fourier maximizers. -/
theorem trigonometric_factor (n : ℕ) (a b : ℕ → ℝ) (positive : ∀ t, 0 ≤ Geometry.wave n a b t) :
    ∃ Q : ℂ[X], Q.natDegree ≤ n ∧
      ∀ t : ℝ, Geometry.wave n a b t = ‖Q.eval (Complex.exp ((t:ℂ)*I))‖^2 := by
  have pos (z : ℂ) (hz : ‖z‖=1) : 0≤((fourierPolynomial n a b).eval z).re := by
    obtain ⟨t,rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
    rw [fourier_eval]; exact positive t
  obtain ⟨Q,hq,h⟩ := factor _ n (fourier_degree n a b) pos
  exact ⟨Q,hq,fun t => (fourier_eval n a b t).symm.trans (h _ (Complex.norm_exp_ofReal_mul_I t))⟩

end
end MO136061.FejerRiesz

end

section

/-! The area of a compact convex body with a twice differentiable finite support expansion. -/

open Set MeasureTheory
open OMA.S_mo_136061 MO136061.Geometry

namespace MO136061.Area

noncomputable section

private theorem support_max {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hn : K.Nonempty)
    (o : ℝ × ℝ) (t : ℝ) :
    ∃ p ∈ K, proj (p-o) t = supportAt K o t ∧ ∀ q ∈ K, proj (q-o) t ≤ supportAt K o t := by
  let f := fun p : ℝ × ℝ => proj (p-o) t
  have cont : Continuous f := ((continuous_fst.sub continuous_const).mul continuous_const).add
    ((continuous_snd.sub continuous_const).mul continuous_const)
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hn cont.continuousOn
  have hg : IsGreatest (f '' K) (f p) := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact isMaxOn_iff.mp hm q hq
  change ∃ p ∈ K, f p = sSup (f '' K) ∧ ∀ q ∈ K, f q ≤ sSup (f '' K)
  rw [hg.csSup_eq]
  exact ⟨p,hp,rfl,isMaxOn_iff.mp hm⟩

/-- The differentiable support data recover an actual supporting point of K. -/
theorem envelope_mem {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hn : K.Nonempty)
    {h g : ℝ → ℝ} (o : ℝ × ℝ) (repr : ∀ t, supportAt K o t=h t)
    (dh : ∀ t, HasDerivAt h (g t) t) (t : ℝ) : o+envelope h g t ∈ K := by
  obtain ⟨p,hp,ht,_⟩ := support_max hc hn o t
  rw [repr] at ht
  let a := p.1-o.1
  let b := p.2-o.2
  let f := fun s => h s - (a*Real.cos s+b*Real.sin s)
  have hmin : IsLocalMin f t := Filter.Eventually.of_forall fun s => by
    obtain ⟨_,_,_,bound⟩ := support_max hc hn o s
    have le := bound p hp
    rw [repr] at le
    change a*Real.cos s+b*Real.sin s ≤ h s at le
    change a*Real.cos t+b*Real.sin t = h t at ht
    dsimp only [f]
    linarith
  have slope := hmin.hasDerivAt_eq_zero
    ((dh t).sub (((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)))
  change a*Real.cos t+b*Real.sin t=h t at ht
  have dg : a*(-Real.sin t)+b*Real.cos t=g t := by linarith
  have same : o+envelope h g t = p := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, envelope, ←ht, ←dg] <;> dsimp [a,b]
    · linear_combination (p.1-o.1)*(Real.sin_sq_add_cos_sq t)
    · linear_combination (p.2-o.2)*(Real.sin_sq_add_cos_sq t)
  rwa [same]

private def fiber (K : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := Prod.mk x ⁻¹' K

private theorem fiber_compact {K : Set (ℝ × ℝ)} (hc : IsCompact K) (x : ℝ) :
    IsCompact (fiber K x) := by
  have eq : fiber K x = Prod.snd '' (K ∩ {p : ℝ × ℝ | p.1=x}) := by
    ext y
    constructor
    · intro h; exact ⟨(x,y),⟨h,rfl⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨hp,rfl⟩,rfl⟩
      exact hp
  rw [eq]
  exact (hc.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

private theorem fiber_interval {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    {x : ℝ} (hn : (fiber K x).Nonempty) :
    fiber K x = Icc (sInf (fiber K x)) (sSup (fiber K x)) := by
  have compact := fiber_compact hc x
  have cv : Convex ℝ (fiber K x) := by
    intro p hp q hq a b ha hb hab
    have z := hv hp hq ha hb hab
    change (a*x+b*x,a*p+b*q) ∈ K at z
    rwa [← add_mul, hab, one_mul] at z
  exact Set.Subset.antisymm (fun _ hy => ⟨csInf_le compact.bddBelow hy, le_csSup compact.bddAbove hy⟩)
    (cv.ordConnected.out (compact.sInf_mem hn) (compact.sSup_mem hn))

private theorem area_of_sections {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hv : Convex ℝ K) {s : Set ℝ} (hs : MeasurableSet s)
    (nonempty : ∀ x, (fiber K x).Nonempty ↔ x ∈ s)
    (hi : IntegrableOn (fun x => sSup (fiber K x)) s)
    (lo : IntegrableOn (fun x => sInf (fiber K x)) s) :
    volume K = ENNReal.ofReal ((∫ x in s, sSup (fiber K x)) - ∫ x in s, sInf (fiber K x)) := by
  rw [← integral_sub hi lo, ofReal_integral_eq_lintegral_ofReal
    (f := fun x => sSup (fiber K x) - sInf (fiber K x)) (hi.sub lo)
    ((ae_restrict_mem hs).mono fun x hx => sub_nonneg.mpr (csInf_le_csSup
      ((nonempty x).2 hx) (fiber_compact hc x).bddBelow (fiber_compact hc x).bddAbove))]
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hc.measurableSet, ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  change volume (fiber K x) = _
  by_cases hx : x ∈ s
  · rw [fiber_interval hc hv ((nonempty x).2 hx), Real.volume_Icc, indicator_of_mem hx]
  · have empty : fiber K x = ∅ := not_nonempty_iff_eq_empty.mp (fun h => hx ((nonempty x).1 h))
    rw [empty, measure_empty, indicator_of_notMem hx]

/-- Slice K vertically along its two normal-angle arcs. Vanishing horizontal
speed causes no difficulty in the monotone change-of-variables theorem. -/
private theorem area_of_arcs {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hv : Convex ℝ K) (X Y V : ℝ → ℝ) (dX : ∀ t, HasDerivAt X (V t) t)
    (cV : Continuous V) (cY : Continuous Y) (period : X (2*Real.pi) = X 0)
    (dec : AntitoneOn X (Icc 0 Real.pi)) (inc : MonotoneOn X (Icc Real.pi (2*Real.pi)))
    (full : ∀ x, (fiber K x).Nonempty ↔ x ∈ Icc (X Real.pi) (X 0))
    (upper : ∀ t ∈ Icc 0 Real.pi, -V t * sSup (fiber K (X t)) = -V t * Y t)
    (lower : ∀ t ∈ Icc Real.pi (2*Real.pi), V t * sInf (fiber K (X t)) = V t * Y t) :
    volume K = ENNReal.ofReal (-(∫ t in 0..2*Real.pi, V t * Y t)) := by
  let s := Icc (X Real.pi) (X 0)
  have h0 := Real.pi_pos.le
  have h2 : Real.pi ≤ 2*Real.pi := by linarith [Real.pi_pos]
  have cX := continuous_iff_continuousAt.mpr fun t => (dX t).continuousAt
  have img1 : X '' Icc 0 Real.pi = s := cX.continuousOn.image_Icc_of_antitoneOn h0 dec
  have img2 : X '' Icc Real.pi (2*Real.pi) = s := by
    rw [cX.continuousOn.image_Icc_of_monotoneOn h2 inc, period]
  have high : IntegrableOn (fun x => sSup (fiber K x)) s := by
    rw [←img1, integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Icc
      (fun t _ => (dX t).hasDerivWithinAt) dec]
    exact (integrableOn_congr_fun upper measurableSet_Icc).2
      ((cV.neg.mul cY).continuousOn.integrableOn_Icc)
  have low : IntegrableOn (fun x => sInf (fiber K x)) s := by
    rw [←img2, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Icc
      (fun t _ => (dX t).hasDerivWithinAt) inc]
    exact (integrableOn_congr_fun lower measurableSet_Icc).2
      ((cV.mul cY).continuousOn.integrableOn_Icc)
  have itop : (∫ x in s, sSup (fiber K x)) = -(∫ t in 0..Real.pi, V t * Y t) := by
    rw [← img1, integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Icc
      (fun t _ => (dX t).hasDerivWithinAt) dec]
    change (∫ t in Icc 0 Real.pi, -V t * sSup (fiber K (X t))) = _
    rw [setIntegral_congr_fun measurableSet_Icc upper]
    simp only [neg_mul, integral_neg, intervalIntegral.integral_of_le h0, integral_Icc_eq_integral_Ioc]
  have ibot : (∫ x in s, sInf (fiber K x)) = ∫ t in Real.pi..2*Real.pi, V t * Y t := by
    rw [← img2, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc
      (fun t _ => (dX t).hasDerivWithinAt) inc]
    change (∫ t in Icc Real.pi (2*Real.pi), V t * sInf (fiber K (X t))) = _
    rw [setIntegral_congr_fun measurableSet_Icc lower, intervalIntegral.integral_of_le h2,
      integral_Icc_eq_integral_Ioc]
  rw [area_of_sections hc hv measurableSet_Icc full high low, itop, ibot,
    ← intervalIntegral.integral_add_adjacent_intervals (f := fun t => V t*Y t)
      (a := 0) (b := Real.pi) (c := 2*Real.pi) ((cV.mul cY).intervalIntegrable _ _)
      ((cV.mul cY).intervalIntegrable _ _)]
  congr 1
  ring

/-- The ordinary planar Lebesgue area from the support function and the
radius of curvature. No strict curvature hypothesis is needed. -/
theorem volume_support_integral {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    (hn : K.Nonempty) (o : ℝ × ℝ) {h g r : ℝ → ℝ}
    (repr : ∀ t, supportAt K o t=h t) (dh : ∀ t, HasDerivAt h (g t) t)
    (dg : ∀ t, HasDerivAt g (r t-h t) t) (cr : Continuous r) (hr : ∀ t, 0 ≤ r t)
    (ph : h (2*Real.pi)=h 0) (pg : g (2*Real.pi)=g 0) :
    volume K = ENNReal.ofReal ((∫ t in 0..2*Real.pi, h t*r t)/2) := by
  let P := fun t => o + envelope h g t
  let X := fun t => (P t).1
  let Y := fun t => (P t).2
  let V := fun t => -(r t)*Real.sin t
  let W := fun t => r t*Real.cos t
  have dx (t : ℝ) : HasDerivAt X (V t) t := (envelope_fst_deriv t (dh t) (dg t)).const_add o.1
  have dy (t : ℝ) : HasDerivAt Y (W t) t := (envelope_snd_deriv t (dh t) (dg t)).const_add o.2
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have cy : Continuous Y := continuous_iff_continuousAt.mpr fun t => (dy t).continuousAt
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun t => (dh t).continuousAt
  have cv : Continuous V := cr.neg.mul Real.continuous_sin
  have ends : P (2*Real.pi)=P 0 := by simp [P, envelope, ph, pg]
  have px : X (2*Real.pi)=X 0 := congrArg Prod.fst ends
  have py : Y (2*Real.pi)=Y 0 := congrArg Prod.snd ends
  have mem (t : ℝ) : (X t,Y t) ∈ K := envelope_mem hc hn o repr dh t
  have bound (t : ℝ) (p : ℝ × ℝ) (hp : p ∈ K) : proj (p-o) t ≤ h t := by
    obtain ⟨_,_,_,le⟩ := support_max hc hn o t
    rw [← repr]
    exact le p hp
  have hit (t : ℝ) : proj (P t-o) t = h t := by simp [P,proj_envelope]
  have side (t y : ℝ) (hy : y ∈ fiber K (X t)) : (y-Y t)*Real.sin t ≤ 0 := by
    have le := bound t (X t,y) hy
    have eq := hit t
    change (X t-o.1)*Real.cos t+(y-o.2)*Real.sin t ≤ h t at le
    change (X t-o.1)*Real.cos t+(Y t-o.2)*Real.sin t = h t at eq
    linarith only [le,eq]
  have negsin {t : ℝ} (ht : t ∈ Icc Real.pi (2*Real.pi)) : Real.sin t ≤ 0 := by
    rw [← Real.sin_sub_two_pi t]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
  have dec : AntitoneOn X (Icc 0 Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cx.continuousOn
      (fun t _ => (dx t).differentiableAt.differentiableWithinAt)
    intro t ht
    have z := interior_subset ht
    rw [(dx t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr t))
      (Real.sin_nonneg_of_nonneg_of_le_pi z.1 z.2)
  have inc : MonotoneOn X (Icc Real.pi (2*Real.pi)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cx.continuousOn
      (fun t _ => (dx t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(dx t).deriv]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hr t)) (negsin (interior_subset ht))
  have full (x : ℝ) : (fiber K x).Nonempty ↔ x ∈ Icc (X Real.pi) (X 0) := by
    constructor
    · rintro ⟨y,hy⟩
      have l := bound Real.pi (x,y) hy
      have u := bound 0 (x,y) hy
      simp [proj] at l u
      simp only [X,P,envelope,Prod.fst_add,Real.cos_pi,Real.sin_pi,Real.cos_zero,Real.sin_zero,
        mul_neg_one,mul_zero,sub_zero,mul_one,mem_Icc]
      constructor <;> linarith
    · intro hx
      obtain ⟨t,_,rfl⟩ := intermediate_value_Icc' Real.pi_pos.le cx.continuousOn hx
      exact ⟨Y t,mem t⟩
  have high (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
      -V t*sSup (fiber K (X t)) = -V t*Y t := by
    rcases (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2).eq_or_lt with z | pos
    · simp [V,← z]
    · have maxY : IsGreatest (fiber K (X t)) (Y t) := by
        refine ⟨mem t,fun y hy => le_of_not_gt fun hlt => ?_⟩
        exact (not_lt_of_ge (side t y hy)) (mul_pos (sub_pos.mpr hlt) pos)
      rw [maxY.csSup_eq]
  have low (t : ℝ) (ht : t ∈ Icc Real.pi (2*Real.pi)) :
      V t*sInf (fiber K (X t)) = V t*Y t := by
    rcases (negsin ht).eq_or_lt with z | neg
    · simp [V,z]
    · have minY : IsLeast (fiber K (X t)) (Y t) := by
        refine ⟨mem t,fun y hy => le_of_not_gt fun hlt => ?_⟩
        exact (not_lt_of_ge (side t y hy)) (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) neg)
      rw [minY.csInf_eq]
  rw [area_of_arcs hc hv X Y V dx cv cy px dec inc full high low]
  have deriv_prod (t : ℝ) : HasDerivAt (fun s => (X s-o.1)*(Y s+o.2))
      (h t*r t + 2*(V t*Y t)) t := by
    convert ((dx t).sub_const o.1).mul ((dy t).add_const o.2) using 1 <;> first | rfl | skip
    have eq := hit t
    change (X t-o.1)*Real.cos t + (Y t-o.2)*Real.sin t=h t at eq
    dsimp [V,W]
    linear_combination -(r t)*eq
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2*Real.pi) (fun t _ => deriv_prod t)
    (((ch.mul cr).add (continuous_const.mul (cv.mul cy))).intervalIntegrable _ _)
  rw [px,py,sub_self,intervalIntegral.integral_add (f := fun t => h t*r t)
    (g := fun t => 2*(V t*Y t)) ((ch.mul cr).intervalIntegrable _ _)
    ((continuous_const.mul (cv.mul cy)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at J
  congr 1
  linarith

end
end MO136061.Area

end

section

/-! Exact Fourier evaluation of the support-area integral in MO 136061. -/

open Set MeasureTheory
open MO136061.Geometry

namespace MO136061.FourierEnergy
noncomputable section

private def mode (j : ℕ) (a b t : ℝ) := a*Real.cos (j*t)+b*Real.sin (j*t)
private def velocity (j : ℕ) (a b t : ℝ) := (j : ℝ)*(b*Real.cos (j*t)-a*Real.sin (j*t))

private theorem dm (j : ℕ) (a b t : ℝ) :
    HasDerivAt (mode j a b) (velocity j a b t) t := by
  have k := (hasDerivAt_id t).const_mul (j : ℝ)
  convert (((Real.hasDerivAt_cos _).comp t k).const_mul a).add
    (((Real.hasDerivAt_sin _).comp t k).const_mul b) using 1 <;>
    first | rfl | (dsimp [velocity]; ring)

private theorem dv (j : ℕ) (a b t : ℝ) :
    HasDerivAt (velocity j a b) (-((j : ℝ)^2)*mode j a b t) t := by
  have k := (hasDerivAt_id t).const_mul (j : ℝ)
  convert ((((Real.hasDerivAt_cos _).comp t k).const_mul b).sub
    (((Real.hasDerivAt_sin _).comp t k).const_mul a)).const_mul (j : ℝ) using 1 <;>
    first | rfl | (dsimp [mode]; ring)

private theorem sin_end (j : ℕ) : Real.sin (j*(2*Real.pi))=0 := by
  simpa only [zero_add,Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 j

private theorem cm (j : ℕ) (a b : ℝ) : Continuous (mode j a b) :=
  continuous_iff_continuousAt.mpr fun t => (dm j a b t).continuousAt

private theorem orthogonal {i j : ℕ} (ne : i ≠ j) (a b c d : ℝ) :
    (∫ t in 0..2*Real.pi, mode i a b t*mode j c d t)=0 := by
  let k := (i : ℝ)^2-(j : ℝ)^2
  have dk (t : ℝ) : HasDerivAt
      (fun t => mode i a b t*velocity j c d t - velocity i a b t*mode j c d t)
      (k*(mode i a b t*mode j c d t)) t := by
    convert ((dm i a b t).mul (dv j c d t)).sub ((dv i a b t).mul (dm j c d t)) using 1 <;>
      first | rfl | (dsimp only [k]; ring)
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*Real.pi)
    (fun t _ => dk t) ((continuous_const.mul ((cm i a b).mul (cm j c d))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at integ
  have eq : k*(∫ t in 0..2*Real.pi, mode i a b t*mode j c d t)=0 := by
    simpa only [mode,velocity,sin_end,Real.cos_nat_mul_two_pi,mul_zero,Real.cos_zero,
      Real.sin_zero,mul_one,add_zero,sub_zero,sub_self] using integ
  apply (mul_eq_zero.mp eq).resolve_left
  intro zero
  have heq : (i : ℝ)^2=(j : ℝ)^2 := sub_eq_zero.mp zero
  have he := (sq_eq_sq₀ (Nat.cast_nonneg i) (Nat.cast_nonneg j)).mp heq
  exact ne (by exact_mod_cast he)

private theorem squared_mode {j : ℕ} (nz : j ≠ 0) (a b : ℝ) :
    (∫ t in 0..2*Real.pi, mode j a b t*mode j a b t) = Real.pi*(a^2+b^2) := by
  have id' (t : ℝ) : HasDerivAt (fun t => mode j a b t*velocity j a b t)
      ((j : ℝ)^2*((a^2+b^2)-2*(mode j a b t*mode j a b t))) t := by
    convert (dm j a b t).mul (dv j a b t) using 1 <;> first | rfl | skip
    dsimp only [mode,velocity]
    linear_combination -((j : ℝ)^2*(a^2+b^2))*(Real.sin_sq_add_cos_sq ((j : ℝ)*t))
  have cont := (cm j a b).mul (cm j a b)
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*Real.pi)
    (fun t _ => id' t) ((continuous_const.mul (continuous_const.sub
      (continuous_const.mul cont))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (f := fun _ => a^2+b^2) (g := fun t => 2*(mode j a b t*mode j a b t))
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul cont).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at integ
  have eq : (j : ℝ)^2*((2*Real.pi)*(a^2+b^2)-2*(∫ t in 0..2*Real.pi,
      mode j a b t*mode j a b t))=0 := by
    simpa only [mode,velocity,sin_end,Real.cos_nat_mul_two_pi,mul_zero,Real.cos_zero,
      Real.sin_zero,mul_one,add_zero,sub_zero,sub_self,smul_eq_mul] using integ
  have pos : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
  have z := (mul_eq_zero.mp eq).resolve_left (pow_pos pos 2).ne'
  linarith

def energy (N : ℕ) (a b : ℕ → ℝ) := ∑ j ∈ Finset.range (N+1),
  ((j : ℝ)^2-1)*(a j^2+b j^2)

/-- Orthogonality converts the geometric area integral to the energy used in H1. -/
theorem support_integral (N : ℕ) (a b : ℕ → ℝ) (hb : b 0=0) :
    (∫ t in 0..2*Real.pi, wave N a b t * radius N a b t) =
        Real.pi * (a 0^2 - energy N a b) := by
  let m := fun j => mode j (a j) (b j)
  let s := Finset.range (N+1)
  let diag := fun (j : ℕ) => if j=0 then 2*Real.pi*a 0^2 else Real.pi*(a j^2+b j^2)
  have gram (i j : ℕ) : (∫ t in 0..2*Real.pi, m i t*m j t) = if i=j then diag j else 0 := by
    by_cases ij : i=j
    · subst i
      by_cases j0 : j=0
      · subst j; simp [m,mode,diag,intervalIntegral.integral_const,smul_eq_mul]; ring
      · simpa [m,diag,j0] using squared_mode j0 (a j) (b j)
    · simpa [ij,m] using orthogonal ij (a i) (b i) (a j) (b j)
  have column (j : ℕ) (hj : j ∈ s) :
      (∫ t in 0..2*Real.pi, wave N a b t*((1-(j : ℝ)^2)*m j t)) = (1-(j : ℝ)^2)*diag j := by
    calc
      _ = (1-(j : ℝ)^2)*(∫ t in 0..2*Real.pi, ∑ i ∈ s, m i t*m j t) := by
        rw [←intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        change (∑ i ∈ s, m i t)*(_*m j t)=_*(∑ i ∈ s, m i t*m j t)
        rw [←Finset.sum_mul]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (f := fun i t => m i t*m j t) (fun i _ =>
          ((cm i (a i) (b i)).mul (cm j (a j) (b j))).intervalIntegrable _ _)]
        simp [gram,hj]
  have parts : (∫ t in 0..2*Real.pi, wave N a b t * radius N a b t) =
      ∑ j ∈ s, (1-(j : ℝ)^2)*diag j := by
    simp only [radius,Finset.mul_sum]
    change (∫ t in 0..2*Real.pi, ∑ j ∈ s, wave N a b t*((1-(j : ℝ)^2)*m j t)) = _
    rw [intervalIntegral.integral_finsetSum (f := fun (j : ℕ) t => wave N a b t*((1-(j : ℝ)^2)*m j t)) (fun j _ =>
      ((continuous_iff_continuousAt.mpr fun t => (wave_deriv N a b t).continuousAt).mul
        (continuous_const.mul (cm j (a j) (b j)))).intervalIntegrable _ _)]
    exact Finset.sum_congr rfl column
  rw [parts]
  calc
    _ = ∑ j ∈ s, Real.pi*((if j=0 then a 0^2 else 0)-((j : ℝ)^2-1)*(a j^2+b j^2)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=0 <;> simp [diag,h,hb] <;> ring
    _ = _ := by simp [← Finset.mul_sum, Finset.sum_sub_distrib, s,energy]

/-- Parseval's identity for a trigonometric polynomial with zero constant term. -/
theorem parseval (N : ℕ) (a b : ℕ → ℝ) (ha : a 0=0) (hb : b 0=0) :
    (∫ t in 0..2*Real.pi, wave N a b t ^ 2) =
      Real.pi * ∑ j ∈ Finset.range (N+1), (a j^2+b j^2) := by
  let m := fun j => mode j (a j) (b j)
  let s := Finset.range (N+1)
  have gram (i j : ℕ) : (∫ t in 0..2*Real.pi, m i t*m j t) =
      if i=j then Real.pi*(a j^2+b j^2) else 0 := by
    by_cases eq : i=j
    · subst i
      by_cases zero : j=0
      · subst j; simp [m,mode,ha,hb]
      · simpa [m] using squared_mode zero (a j) (b j)
    · simpa [eq,m] using orthogonal eq (a i) (b i) (a j) (b j)
  have column (j : ℕ) (hj : j∈s) :
      (∫ t in 0..2*Real.pi, wave N a b t*m j t)=Real.pi*(a j^2+b j^2) := by
    simp only [wave,Finset.sum_mul]
    change (∫ t in 0..2*Real.pi, ∑ i ∈ s, m i t*m j t)=_
    rw [intervalIntegral.integral_finsetSum (f:=fun i t => m i t*m j t)
      (fun i _ => ((cm i _ _).mul (cm j _ _)).intervalIntegrable _ _)]
    simp [gram,hj]
  have expand (t : ℝ) : wave N a b t ^ 2 = ∑ j ∈ s, wave N a b t*m j t := by
    rw [←Finset.mul_sum,pow_two]; rfl
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (f:=fun (j:ℕ) t => wave N a b t * m j t)
    (fun j _ => ((continuous_iff_continuousAt.mpr fun t => (wave_deriv N a b t).continuousAt).mul
      (cm j _ _)).intervalIntegrable _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl column

end
end MO136061.FourierEnergy

end

section

/-! Discharge the geometric hypothesis of the MO 136061 reduction. -/

open Set MeasureTheory OMA.S_mo_136061
open MO136061.Geometry MO136061.Area MO136061.FourierEnergy

namespace MO136061
noncomputable section

private theorem wave_end (N : ℕ) (a b : ℕ → ℝ) : wave N a b (2*Real.pi)=wave N a b 0 := by
  have last (j : ℕ) : Real.sin (j*(2*Real.pi))=0 := by
    simpa only [zero_add,Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 j
  simp [wave,last,Real.cos_nat_mul_two_pi]

theorem area_energy {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (o : ℝ × ℝ) (N : ℕ) (a b : ℕ → ℝ) (repr : ∀ t, supportAt K o t=wave N a b t)
    (hb : b 0=0) (hr : ∀ t, 0≤radius N a b t) :
    volume K = ENNReal.ofReal (Real.pi/2*(a 0^2-energy N a b)) := by
  have cr : Continuous (radius N a b) := by unfold radius; fun_prop
  rw [volume_support_integral hc hv hn o repr (wave_deriv N a b) (slope_deriv N a b)
    cr hr (wave_end N a b) (wave_end N _ _), support_integral N a b hb]
  congr 1
  ring

theorem geometric_step : OMA.R_mo_136061_R1.H1 := by
  unfold OMA.R_mo_136061_R1.H1
  intro w N
  dsimp only
  intro _ K hw kad min o a b repr ha hb _ _ _ A B fab
  obtain ⟨hA,hB,_,_,evenAB,rAB⟩ := fab
  obtain ⟨feas,sup⟩ := realize hw A B hA evenAB rAB
  have vK := area_energy kad.1 kad.2.1 (kad.2.2.1.mono interior_subset) o N a b repr hb
    (OMA.R_mo_136061_R1.curvature_nonneg kad.1 (kad.2.2.1.mono interior_subset) N o a b repr)
  have vL := area_energy feas.1 feas.2.1 (feas.2.2.1.mono interior_subset) 0 N A B sup hB rAB
  have pos := Measure.measure_pos_of_nonempty_interior volume feas.2.2.1
  have vol := min _ feas
  rw [vK,vL] at vol
  rw [vL,ENNReal.ofReal_pos] at pos
  have le := (ENNReal.ofReal_le_ofReal_iff pos.le).mp vol
  rw [ha,hA] at le
  have base := le_of_mul_le_mul_left le (by positivity : 0 < Real.pi/2)
  change energy N A B ≤ energy N a b
  linarith

end
end MO136061

end

section

/-! Fourier normalization at arbitrary cutoff for MO 136061. -/

open MO136061.Geometry MO136061.FourierEnergy

namespace MO136061.Normalized
noncomputable section

def Centered (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  a 0 = 0 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
    ∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0

def Ball (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  Centered N a b ∧ ∀ t, |wave N a b t| ≤ 1

def Feasible (w : ℝ) (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  a 0 = w/2 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
    (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧ ∀ t, 0 ≤ radius N a b t

def weight (j : ℕ) : ℝ := 8 / ((j : ℝ)^2-1)

def score (N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), weight j*(a j^2+b j^2)

def coeff (w : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j=0 then 0 else 2/w*(1-(j : ℝ)^2)*a j

def recover (w z : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j=0 then z else (w/2)/(1-(j : ℝ)^2)*a j

theorem radius_eq {w : ℝ} (hw : 0 < w) {N : ℕ} {a b : ℕ → ℝ}
    (ha : a 0=w/2) (t : ℝ) :
    radius N a b t = (w/2)*(1+wave N (coeff w a) (coeff w b) t) := by
  unfold radius wave
  rw [mul_add, Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (N+1), ((if j=0 then w/2 else 0) +
        (w/2)*(coeff w a j*Real.cos (j*t)+coeff w b j*Real.sin (j*t))) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=0
      · subst j; simp [coeff,ha]
      · simp only [coeff,h,if_false,zero_add]; field_simp [hw.ne']
    _ = _ := by simp [Finset.sum_add_distrib]

theorem coeff_centered (w : ℝ) {N : ℕ} {a b : ℕ → ℝ}
    (he : ∀ j ≤ N, 0 < j → Even j → a j=0 ∧ b j=0) :
    Centered N (coeff w a) (coeff w b) := by
  refine ⟨by simp [coeff],by simp [coeff],by simp [coeff],by simp [coeff],?_⟩
  intro j hj hp ho
  obtain ⟨x,y⟩ := he j hj hp ho
  simp [coeff,x,y]

theorem normalize {w : ℝ} (hw : 0 < w) {N : ℕ} {a b : ℕ → ℝ}
    (hf : Feasible w N a b) : Ball N (coeff w a) (coeff w b) := by
  obtain ⟨ha,_,_,_,he,hr⟩ := hf
  have hc := coeff_centered w he
  refine ⟨hc, fun t => (abs_le).mpr ?_⟩
  have lower (s : ℝ) : -1 ≤ wave N (coeff w a) (coeff w b) s := by
    have h := hr s
    rw [radius_eq hw ha] at h
    have z := nonneg_of_mul_nonneg_right h (by positivity : 0 < w/2)
    linarith
  have per := wave_width (w:=0) (by simpa using hc.1) hc.2.2.2.2 t
  exact ⟨lower t, by linarith [lower (t+Real.pi)]⟩

private theorem ne_weight {j : ℕ} (hj : 2 ≤ j) : 1-(j : ℝ)^2 ≠ 0 := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  nlinarith [sq_nonneg ((j:ℝ)-1)]

theorem coeff_recover {w : ℝ} (hw : 0 < w) (z : ℝ)
    {a : ℕ → ℝ} (h0 : a 0=0) (h1 : a 1=0) :
    coeff w (recover w z a) = a := by
  funext j
  rcases j with _ | _ | j
  · simp [coeff,h0]
  · simp [coeff,h1]
  · have h := ne_weight (j:=j+2) (by omega)
    simp only [coeff,recover,Nat.add_eq_zero_iff,reduceCtorEq,and_false,if_false]
    field_simp [hw.ne',h]

theorem realize_ball {w : ℝ} (hw : 0<w) {N : ℕ} {a b : ℕ → ℝ}
    (hf : Ball N a b) : Feasible w N (recover w (w/2) a) (recover w 0 b) := by
  obtain ⟨⟨a0,b0,a1,b1,he⟩,bound⟩ := hf
  have c0 : recover w (w/2) a 0=w/2 := by simp [recover]
  refine ⟨c0,by simp [recover],by simp [recover],by simp [recover],?_,?_⟩
  · intro j hj hp hje
    obtain ⟨x,y⟩ := he j hj hp hje
    simp [recover,hp.ne',x,y]
  · intro t
    rw [radius_eq hw c0, coeff_recover hw _ a0 a1,coeff_recover hw _ b0 b1]
    exact mul_nonneg (by positivity) (by linarith [(abs_le.mp (bound t)).1])

theorem energy_score {w : ℝ} (hw : 0<w) {N : ℕ} {a b : ℕ → ℝ}
    (ha : a 0=w/2) (hb : b 0=0) :
    energy N a b = -(w/2)^2 + (w^2/32)*score N (coeff w a) (coeff w b) := by
  unfold energy score
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range (N+1), ((if j=0 then -(w/2)^2 else 0) +
        w^2/32*(weight j*((coeff w a j)^2+(coeff w b j)^2))) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases j with _ | _ | j
      · simp [ha,hb,coeff]
      · simp [coeff,weight]
      · have h := ne_weight (j:=j+2) (by omega)
        have h' : ((j+2:ℕ):ℝ)^2-1 ≠ 0 := by intro e; apply h; linarith
        simp only [weight,coeff,Nat.add_eq_zero_iff,reduceCtorEq,and_false,if_false,zero_add]
        field_simp [hw.ne',h']
        <;> ring
    _ = _ := by simp [Finset.sum_add_distrib]

def Maximal (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  ∀ c d, Ball N c d → score N c d ≤ score N a b

theorem maximal_normalized {w : ℝ} (hw : 0<w) {N : ℕ} {a b : ℕ → ℝ}
    (hf : Feasible w N a b)
    (hm : ∀ A B, Feasible w N A B → energy N A B ≤ energy N a b) :
    Maximal N (coeff w a) (coeff w b) := by
  intro c d hc
  have f := realize_ball hw hc
  have h := hm _ _ f
  rw [energy_score hw f.1 f.2.1,energy_score hw hf.1 hf.2.1,
    coeff_recover hw _ hc.1.1 hc.1.2.2.1,
    coeff_recover hw _ hc.1.2.1 hc.1.2.2.2.1] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) (by positivity : 0<w^2/32)

def Phased (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  ∃ φ : ℝ, ∀ j ∈ Finset.range (N+1), b j*Real.cos (j*φ)=a j*Real.sin (j*φ)

theorem restore_phase {w : ℝ} (hw : 0<w) {N : ℕ} {a b : ℕ → ℝ}
    (hf : Feasible w N a b) (hp : Phased N (coeff w a) (coeff w b)) : Phased N a b := by
  obtain ⟨φ,h⟩ := hp
  refine ⟨φ,fun j hj => ?_⟩
  rcases j with _ | _ | j
  · simp [hf.2.1]
  · simp [hf.2.2.1,hf.2.2.2.1]
  · have e := h (j+2) hj
    have hk := ne_weight (j:=j+2) (by omega)
    simp only [coeff,Nat.add_eq_zero_iff,reduceCtorEq,and_false,if_false,mul_assoc] at e
    exact mul_left_cancel₀ (div_ne_zero (by norm_num) hw.ne') e |> mul_left_cancel₀ hk

theorem phases_suffice (h : ∀ N, 5 ≤ N → ∀ a b, Ball N a b → Maximal N a b → Phased N a b) :
    OMA.R_mo_136061_R1.H2 := by
  intro w N
  dsimp only
  intro hn hw a b hf hm _
  exact restore_phase hw hf (h N hn _ _ (normalize hw hf) (maximal_normalized hw hf hm))

end
end MO136061.Normalized

end

section

/-! Rotations, the Parseval budget, and a lower bound for the optimal energy. -/

open MO136061.Geometry MO136061.FourierEnergy MO136061.Normalized MeasureTheory

namespace MO136061.FourierBall
noncomputable section

theorem budget {N : ℕ} {a b : ℕ → ℝ} (hf : Ball N a b) :
    ∑ j ∈ Finset.range (N+1), (a j^2+b j^2) ≤ 2 := by
  have cw := continuous_iff_continuousAt.mpr (fun t => (wave_deriv N a b t).continuousAt)
  have h := intervalIntegral.integral_mono (a:=0) (b:=2*Real.pi) (μ:=volume)
    (by positivity) ((cw.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (g:=fun _ => (1:ℝ)) (fun t => by
      simpa using (sq_le_sq' (abs_le.mp (hf.2 t)).1 (abs_le.mp (hf.2 t)).2))
  change (∫ t in 0..2*Real.pi, wave N a b t ^ 2) ≤ (∫ _t : ℝ in 0..2*Real.pi, 1) at h
  rw [parseval N a b hf.1.1 hf.1.2.1,intervalIntegral.integral_const] at h
  simp only [sub_zero,smul_eq_mul,mul_one] at h
  rw [mul_comm 2 Real.pi] at h
  exact le_of_mul_le_mul_left h Real.pi_pos

def cosine (φ : ℝ) (a b : ℕ → ℝ) (j : ℕ) :=
  a j * Real.cos (j*φ) + b j * Real.sin (j*φ)

def sine (φ : ℝ) (a b : ℕ → ℝ) (j : ℕ) :=
  b j * Real.cos (j*φ) - a j * Real.sin (j*φ)

theorem rotate_wave (φ : ℝ) (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    wave N (cosine φ a b) (sine φ a b) t = wave N a b (φ+t) := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [cosine,sine,mul_add,Real.cos_add,Real.sin_add]
  ring

theorem rotate_sq (φ : ℝ) (a b : ℕ → ℝ) (j : ℕ) :
    cosine φ a b j^2+sine φ a b j^2=a j^2+b j^2 := by
  unfold cosine sine
  linear_combination ((a j)^2+(b j)^2)*(Real.sin_sq_add_cos_sq (j*φ))

theorem rotated_ball {N : ℕ} {a b : ℕ → ℝ} (hf : Ball N a b) (φ : ℝ) :
    Ball N (cosine φ a b) (sine φ a b) := by
  obtain ⟨⟨a0,b0,a1,b1,he⟩,bound⟩ := hf
  refine ⟨⟨by simp [cosine,a0,b0],by simp [sine,a0,b0],
    by simp [cosine,a1,b1],by simp [sine,a1,b1],?_⟩,?_⟩
  · intro j hj hp ho
    obtain ⟨x,y⟩ := he j hj hp ho
    simp [cosine,sine,x,y]
  · intro t
    rw [rotate_wave]
    exact bound _

theorem rotate_score (φ : ℝ) (N : ℕ) (a b : ℕ → ℝ) :
    score N (cosine φ a b) (sine φ a b)=score N a b := by
  simp only [score,rotate_sq]

theorem orient (a b : ℕ → ℝ) :
    ∃ φ, 0 ≤ cosine φ a b 3 ∧ sine φ a b 3=0 := by
  let z : ℂ := ⟨a 3,b 3⟩
  have hc : ‖z‖*Real.cos z.arg=a 3 := Complex.norm_mul_cos_arg z
  have hs : ‖z‖*Real.sin z.arg=b 3 := Complex.norm_mul_sin_arg z
  refine ⟨z.arg/3,?_,?_⟩
  · have e : cosine (z.arg/3) a b 3=‖z‖ := by
      simp only [cosine,Nat.cast_ofNat,show (3:ℝ)*(z.arg/3)=z.arg by ring]
      rw [←hc,←hs]
      linear_combination ‖z‖*(Real.sin_sq_add_cos_sq z.arg)
    rw [e]; positivity
  · simp only [sine,Nat.cast_ofNat,show (3:ℝ)*(z.arg/3)=z.arg by ring]
    rw [←hc,←hs]; ring

def third (j : ℕ) : ℝ := if j=3 then 1 else 0

theorem third_ball (N : ℕ) (hn : 3≤N) : Ball N third 0 := by
  refine ⟨⟨by simp [third],rfl,by simp [third],rfl,?_⟩,?_⟩
  · intro j _ _ hj
    have ne : j≠3 := by intro eq; subst j; exact (by decide : ¬ Even (3:ℕ)) hj
    simp [third,ne]
  · intro t
    have h3 : 3 ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    have e : wave N third 0 t = Real.cos (3*t) := by
      unfold wave
      rw [Finset.sum_eq_single_of_mem 3 h3]
      · simp [third]
      · intro j _ ne; simp [third,ne]
    rw [e]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩

theorem score_ge_one {N : ℕ} (hn : 3 ≤ N) {a b : ℕ → ℝ} (h : Maximal N a b) :
    1 ≤ score N a b := by
  have e : score N third 0=1 := by
    unfold score
    rw [Finset.sum_eq_single_of_mem 3 (Finset.mem_range.mpr (by omega))]
    · norm_num [third,weight]
    · intro j _ ne; simp [third,ne]
  exact e ▸ h _ _ (third_ball N hn)

end
end MO136061.FourierBall

end

section

/-! Positive discrete sampling on a rotated regular polygon. -/

open Complex Finset
open scoped ComplexConjugate

namespace MO136061.Sampling
noncomputable section

private theorem conj_eq_inv {z : ℂ} (h : ‖z‖=1) : conj z = z⁻¹ := by
  rw [Complex.inv_def,←Complex.sq_norm,h]
  norm_num

private theorem orthogonal {m : ℕ} (hm : 0<m) {ζ α : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (ha : ‖α‖=1) {i j : ℕ} (hi : i<m) (hj : j<m) :
    (∑ k ∈ range m, conj ((α*ζ^k)^i) * (α*ζ^k)^j) =
      if i=j then (m:ℂ) else 0 := by
  have ht : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hα : α ≠ 0 := fun e => by simp [e] at ha
  have un (k : ℕ) : ‖α*ζ^k‖=1 := by simp [norm_mul,norm_pow,ha,hζ.norm'_eq_one hm.ne']
  by_cases e : i=j
  · subst j
    have one (k : ℕ) : conj ((α*ζ^k)^i)*(α*ζ^k)^i=1 := by
      rw [conj_eq_inv (by simp only [norm_pow,un,one_pow]),inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero hα (pow_ne_zero _ ht)))]
    simp only [one,if_true]
    simp
  · let b := ζ^j/ζ^i
    have ne : b ≠ 1 := fun e' => e ((hζ.pow_inj hj hi ((div_eq_one_iff_eq (pow_ne_zero _ ht)).mp e')).symm)
    have bm : b^m=1 := by
      rw [show b=ζ^j/ζ^i from rfl,div_pow,pow_right_comm ζ j m,pow_right_comm ζ i m,hζ.pow_eq_one]
      simp
    have orth : ∑ k ∈ range m, b^k=0 := by
      have k := geom_sum_mul b m
      rw [bm,sub_self] at k
      exact (mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr ne)
    have term (k : ℕ) : conj ((α*ζ^k)^i)*(α*ζ^k)^j=(α^j/α^i)*b^k := by
      rw [conj_eq_inv (by simp only [norm_pow,un,one_pow])]
      dsimp only [b]
      rw [div_pow,mul_pow,mul_pow,pow_right_comm ζ i k,pow_right_comm ζ j k]
      field_simp
    simp only [term,←Finset.mul_sum,orth,mul_zero,if_neg e]

def node (α ζ : ℂ) (k : ℕ) := α*ζ^k

private def kernel (m : ℕ) (z : ℂ) := (∑ i ∈ range m, z^i)/(m:ℂ)

private theorem reproduce {m : ℕ} (hm : 0<m) {ζ α : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (ha : ‖α‖=1) {j : ℕ} (hj : j<m) :
    (∑ k ∈ range m, conj (kernel m (node α ζ k)) * (node α ζ k)^j)=1 := by
  have nz : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [kernel,map_div₀,map_sum,map_natCast,div_mul_eq_mul_div,Finset.sum_mul,
    ←Finset.sum_div]
  rw [Finset.sum_comm]
  have e := Finset.sum_congr (s₁:=range m) rfl (fun i hi => orthogonal hm hζ ha (mem_range.mp hi) hj)
  change (∑ i ∈ range m, ∑ k ∈ range m, conj ((α*ζ^k)^i)*(α*ζ^k)^j)/(m:ℂ)=1
  rw [e]
  simp [hj,nz]

def mass (m : ℕ) (α ζ : ℂ) (k : ℕ) : ℝ := ‖kernel m (node α ζ k)‖^2

private theorem mass_cast (m : ℕ) (α ζ : ℂ) (k : ℕ) :
    (mass m α ζ k:ℂ) = conj (kernel m (node α ζ k)) * kernel m (node α ζ k) := by
  rw [mul_comm,Complex.mul_conj,←Complex.sq_norm]; rfl

theorem moment {m : ℕ} (hm : 0<m) {ζ α : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (ha : ‖α‖=1) {j : ℕ} (hj : j≤m) :
    (∑ k ∈ range m, (mass m α ζ k:ℂ)*(node α ζ k)^j) = 1+(j:ℂ)/(m:ℂ)*(α^m-1) := by
  have nz : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let z := node α ζ
  let H := fun k => kernel m (z k)
  have row {r : ℕ} (hr : r<m) : (∑ k ∈ range m, conj (H k)*(z k)^r)=1 := reproduce hm hζ ha hr
  have base : (∑ k ∈ range m, (mass m α ζ k:ℂ))=1 := by
    simp only [mass_cast]
    change (∑ k ∈ range m, conj (H k)*((∑ r ∈ range m, z k^r)/(m:ℂ)))=1
    simp only [mul_div_assoc',Finset.mul_sum,←Finset.sum_div]
    rw [Finset.sum_comm]
    have e := Finset.sum_congr (s₁:=range m) rfl (fun r hr => row (Finset.mem_range.mp hr))
    rw [e]
    simp [nz]
  have shift (k : ℕ) : H k*(z k-1)=(α^m-1)/(m:ℂ) := by
    change ((∑ r ∈ range m, z k^r)/(m:ℂ))*(z k-1)=_
    rw [div_mul_eq_mul_div,geom_sum_mul]
    simp [z,node,mul_pow,pow_right_comm ζ k m,hζ.pow_eq_one]
  induction j with
  | zero => simpa using base
  | succ r ih =>
    have hr : r<m := by omega
    have step (k : ℕ) :
        (mass m α ζ k:ℂ)*z k^(r+1) =
        (mass m α ζ k:ℂ)*z k^r + ((α^m-1)/(m:ℂ))*(conj (H k)*z k^r) := by
      rw [←shift k,mass_cast,pow_succ]
      change (conj (H k)*H k)*(z k^r*z k)=_*(z k^r)+_*_
      ring
    change (∑ k ∈ range m, (mass m α ζ k:ℂ)*z k^(r+1))=_
    simp_rw [step]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,row hr]
    have prev := ih hr.le
    change (∑ k ∈ range m, (mass m α ζ k:ℂ)*z k^r)=_ at prev
    rw [prev,Nat.cast_succ]
    ring

end
end MO136061.Sampling

end

section

/-! The three-node interpolation and exact quotient in the global contact estimate. -/

open Polynomial Complex Finset
open scoped ComplexConjugate

namespace MO136061.ContactFactor
noncomputable section

def modulus : ℂ[X] := X^3-1

private theorem monic_mod : modulus.Monic := by
  simpa [modulus] using monic_X_pow_sub_C (1:ℂ) (n:=3) (by decide)
private theorem degree_mod : modulus.natDegree=3 := by
  simpa [modulus] using (natDegree_X_pow_sub_C (r:=(1:ℂ)) (n:=3))
private theorem not_one : modulus ≠ 1 := by
  intro e; have h := degree_mod; rw [e,natDegree_one] at h; contradiction

/-- Interpolate on the three cube roots by taking a polynomial remainder.
The quotient retains the precise bandwidth after the three forced zeros. -/
theorem divide {m : ℕ} (F P : ℂ[X]) (hf : F.natDegree≤m) (hp : P.natDegree≤3*m+2)
    (one : F.eval 1=1) :
    ∃ L B : ℂ[X], L.natDegree≤2 ∧ B.natDegree≤3*m-1 ∧
      P = F.comp (X^3)*L+modulus*B ∧
      ∀ z : ℂ, z^3=1 → P.eval z=L.eval z := by
  let L := P %ₘ modulus
  have small : L.natDegree ≤ 2 := by
    have le := natDegree_modByMonic_lt P monic_mod not_one
    rw [degree_mod] at le
    exact Nat.le_of_lt_succ le
  have fd : X-C (1:ℂ) ∣ F-1 := dvd_iff_isRoot.mpr (by simpa using sub_eq_zero.mpr one)
  obtain ⟨G,hg⟩ := fd
  have fdiv := congrArg (fun f : ℂ[X] => f.comp (X^3)) hg
  change (F-1).comp (X^3) = ((X-C 1)*G).comp (X^3) at fdiv
  simp only [sub_comp,mul_comp,one_comp,X_comp,C_comp,map_one] at fdiv
  let B := P /ₘ modulus-G.comp (X^3)*L
  have identity : P=F.comp (X^3)*L+modulus*B := by
    have e := modByMonic_add_div P modulus
    change L+modulus*(P /ₘ modulus)=P at e
    change F.comp (X^3)-1=modulus*G.comp (X^3) at fdiv
    dsimp only [B]
    linear_combination -e - L*fdiv
  have degree : B.natDegree ≤ 3*m-1 := by
    by_cases zero : B=0
    · simp [zero]
    have hmod : modulus ≠ 0 := monic_mod.ne_zero
    have eq : modulus*B=P-F.comp (X^3)*L := by rw [identity]; ring
    have Fdeg : (F.comp (X^3)).natDegree ≤ 3*m :=
      natDegree_comp_le.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 hf)
    have pdeg := (P.natDegree_sub_le (F.comp (X^3)*L)).trans
      (max_le hp (natDegree_mul_le_of_le Fdeg small))
    rw [←eq,natDegree_mul hmod zero,degree_mod] at pdeg
    omega
  refine ⟨L,B,small,degree,identity,?_⟩
  intro z hz
  rw [identity,eval_add,eval_mul,eval_mul,eval_comp,eval_pow,eval_X,hz,one]
  simp [modulus,hz]

private lemma form_of_degree_two (L : ℂ[X]) (h : L.natDegree ≤ 2) (z : ℂ) :
    L.eval z=L.coeff 0+L.coeff 1*z+L.coeff 2*z^2 := by
  conv_lhs => rw [L.as_sum_range' 3 (by omega)]
  simp [eval_finsetSum,Finset.sum_range_succ,eval_monomial]

private theorem unit_product {z : ℂ} (h : ‖z‖=1) : conj z*z=1 := by
  rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,h]; norm_num

private theorem character3 {ζ : ℂ} (h : IsPrimitiveRoot ζ 3) (k : ℕ) :
    (∑ j ∈ range 3, (ζ^j)^k) = if 3 ∣ k then (3:ℂ) else 0 := by
  simp only [pow_right_comm ζ _ k]
  by_cases dvd : 3 ∣ k
  · rw [(h.pow_eq_one_iff_dvd _).mpr dvd]; simp [dvd]
  · have nz := mt (h.pow_eq_one_iff_dvd k).mp dvd
    have u : (ζ^k)^3=1 := by rw [pow_right_comm,h.pow_eq_one,one_pow]
    have gs := geom_sum_mul (ζ^k) 3
    rw [u,sub_self] at gs
    simpa [dvd] using (mul_eq_zero.mp gs).resolve_right (sub_ne_zero.mpr nz)

private theorem at_cubes (p q r w : ℂ) (hw : w^3=1) :
    (‖p+q*w+r*w^2‖^2:ℂ) =
      (‖p‖^2:ℂ)+(‖q‖^2:ℂ)+(‖r‖^2:ℂ) +
      (q*conj p+r*conj q+p*conj r)*w+
      (p*conj q+q*conj r+r*conj p)*w^2 := by
  have un := Complex.norm_eq_one_of_pow_eq_one hw (by decide)
  have cw : conj w=w^2 := by
    apply mul_right_cancel₀ (show w≠0 by intro e; simp [e] at hw)
    rw [unit_product un,←pow_succ,hw]
  have norms (v : ℂ) : (‖v‖^2:ℂ)=v*conj v := by rw [Complex.mul_conj,←Complex.sq_norm,Complex.ofReal_pow]
  simp only [norms,map_add,map_mul,map_pow,cw]
  linear_combination (p*conj r*w+q*conj q+q*conj r*w^2+r*conj q*w+
    r*conj r*w^3+r*conj r)*hw

/-- Discrete Parseval and the off-diagonal correlation at the three nodes. -/
theorem node_coefficients (L : ℂ[X]) (deg : L.natDegree≤2) (M : ℝ)
    (values : ∀ z : ℂ, z^3=1 → ‖L.eval z‖^2=M) :
    ‖L.coeff 0‖^2+‖L.coeff 1‖^2+‖L.coeff 2‖^2=M ∧
    L.coeff 1*conj (L.coeff 0)+L.coeff 2*conj (L.coeff 1)+L.coeff 0*conj (L.coeff 2)=0 := by
  let ζ := Complex.exp (2*Real.pi*I/3)
  have root : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let p := L.coeff 0
  let q := L.coeff 1
  let r := L.coeff 2
  let A : ℂ := (‖p‖^2:ℂ)+(‖q‖^2:ℂ)+(‖r‖^2:ℂ)-(M:ℂ)
  let B := q*conj p+r*conj q+p*conj r
  let C := p*conj q+q*conj r+r*conj p
  have row (k : ℕ) : A+B*ζ^k+C*(ζ^k)^2=0 := by
    have u : (ζ^k)^3=1 := by rw [pow_right_comm,root.pow_eq_one,one_pow]
    have e := values _ u
    rw [form_of_degree_two L deg] at e
    have f := at_cubes p q r (ζ^k) u
    dsimp only [A,B,C]
    change ‖p+q*ζ^k+r*(ζ^k)^2‖^2=M at e
    have he : (‖p+q*ζ^k+r*(ζ^k)^2‖:ℂ)^2=(M:ℂ) := by exact_mod_cast e
    linear_combination he - f
  have sum1 : ∑ j ∈ range 3, ζ^j=0 := by simpa using character3 root 1
  have sum2 : ∑ j ∈ range 3, (ζ^j)^2=0 := by simpa using character3 root 2
  have az : A=0 := by
    have e := Finset.sum_congr (s₁:=range 3) rfl (fun k _ => row k)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum1,sum2] at e
    simpa [three_nsmul] using e
  have bz : B=0 := by
    have rows (k : ℕ) : A*(ζ^k)^2+B+C*ζ^k=0 := by
      have u : (ζ^k)^3=1 := by rw [pow_right_comm,root.pow_eq_one,one_pow]
      linear_combination (ζ^k)^2*row k - (B+C*ζ^k)*u
    have e := Finset.sum_congr (s₁:=range 3) rfl (fun k _ => rows k)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,sum1,sum2] at e
    simpa [three_nsmul] using e
  refine ⟨?_,bz⟩
  apply Complex.ofReal_injective
  push_cast
  exact sub_eq_zero.mp az

/-- The squared modulus of the quadratic interpolant differs from its
common nodal value by sin(3t) times a first harmonic. -/
theorem first_harmonic (L : ℂ[X]) (deg : L.natDegree≤2) (M : ℝ)
    (values : ∀ z : ℂ, z^3=1 → ‖L.eval z‖^2=M) :
    ∃ a b : ℝ, ∀ t : ℝ, ‖L.eval ((Complex.exp ((t:ℂ)*I))^2)‖^2-M =
      Real.sin (3*t)*(a*Real.cos t+b*Real.sin t) := by
  obtain ⟨norms,cor⟩ := node_coefficients L deg M values
  let p := L.coeff 0
  let q := L.coeff 1
  let r := L.coeff 2
  let c := r*conj p
  change ‖p‖^2+‖q‖^2+‖r‖^2=M at norms
  change q*conj p+r*conj q+p*conj r=0 at cor
  have cc := congrArg conj cor
  simp only [map_add,map_mul,Complex.conj_conj,map_zero] at cc
  refine ⟨-4*c.im,-4*c.re,fun t => ?_⟩
  let w := Complex.exp ((t:ℂ)*I)
  have un : ‖w‖=1 := Complex.norm_exp_ofReal_mul_I _
  have nz : w≠0 := Complex.exp_ne_zero _
  have inv : conj w = w⁻¹ := by rw [Complex.inv_def,←Complex.sq_norm,un]; norm_num
  have reduced :
      (p+q*w^2+r*w^4)*(conj p+conj q*(conj w)^2+conj r*(conj w)^4)-
        (p*conj p+q*conj q+r*conj r) -
        (w^3-(conj w)^3)*(c*w-conj c*conj w) =
      w^2*(q*conj p+r*conj q+p*conj r)+(conj w)^2*(conj q*p+conj r*q+conj p*r) := by
    rw [inv]; simp only [c,map_mul,Complex.conj_conj,inv_pow]
    field_simp
    <;> ring
  rw [cor,cc] at reduced
  simp only [mul_zero,add_zero,sub_eq_zero] at reduced
  have normC (v : ℂ) : ((‖v‖^2:ℝ):ℂ)=v*conj v := by rw [Complex.mul_conj,←Complex.sq_norm]
  have imag (v : ℂ) : v-conj v=2*(v.im:ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re] <;> ring
  have cub : w^3=Complex.exp (((3*t:ℝ):ℂ)*I) := by
    dsimp only [w]; rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
  have angle : (w^3).im=Real.sin (3*t) := by
    rw [cub,FejerRiesz.circle_value]; simp only [Complex.add_im,Complex.mul_im,
      Complex.I_im,Complex.I_re,Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,zero_add,add_zero]
  have ci : (c*w).im = c.re*Real.sin t+c.im*Real.cos t := by
    dsimp only [w]; rw [FejerRiesz.circle_value]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero]
  apply Complex.ofReal_injective
  change (((‖L.eval (w^2)‖^2-M:ℝ):ℂ))=_
  rw [form_of_degree_two L deg,←norms,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_add,
    normC,normC,normC,normC]
  change (p+q*w^2+r*(w^2)^2)*conj (p+q*w^2+r*(w^2)^2)-(p*conj p+q*conj q+r*conj r)=_
  rw [←pow_mul]
  norm_num only [Nat.reduceMul]
  simp only [map_add,map_mul,map_pow]
  rw [reduced,←map_pow,imag,←map_mul,imag,angle,ci]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  linear_combination (4*(Real.sin (3*t):ℂ)*(c.re*Real.sin t+c.im*Real.cos t))*Complex.I_sq

end
end MO136061.ContactFactor

end

section

/-! Fejér–Riesz decomposition of the comparison error at arbitrary cutoff. -/

open Polynomial Complex Set MO136061.Geometry MO136061.ContactFactor
open scoped ComplexConjugate

namespace MO136061.GlobalFactor
noncomputable section

def phase (t : ℝ) := Complex.exp ((t:ℂ)*I)
def band (d : ℕ) (P : ℂ[X]) (t : ℝ) := P.eval ((phase t)^2)/(phase t)^d

private theorem phase_norm (t : ℝ) : ‖phase t‖=1 := Complex.norm_exp_ofReal_mul_I _
private theorem phase_ne (t : ℝ) : phase t≠0 := Complex.exp_ne_zero _
private theorem phase_pow (t : ℝ) (n : ℕ) : phase t ^ n=phase (n*t) := by
  unfold phase
  rw [←Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem phase_sine (t : ℝ) :
    (phase t)^6-1=2*I*(Real.sin (3*t):ℂ)*(phase t)^3 := by
  let w := phase t
  have u : conj (w^3)*w^3=1 := by
    rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,norm_pow,phase_norm]; norm_num
  have im : w^3-conj (w^3)=2*I*(Real.sin (3*t):ℂ) := by
    dsimp only [w]
    rw [phase_pow]
    norm_num only [Nat.cast_ofNat]
    rw [phase,FejerRiesz.circle_value]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  change w^6-1=2*I*(Real.sin (3*t):ℂ)*w^3
  rw [←im,sub_mul,u]; ring

private theorem norm_band (d : ℕ) (P : ℂ[X]) (t : ℝ) :
    ‖band d P t‖=‖P.eval (phase t^2)‖ := by simp [band,norm_div,norm_pow,phase_norm]

private theorem band_cont (d : ℕ) (P : ℂ[X]) : Continuous (band d P) := by
  have hc : Continuous phase := by unfold phase; fun_prop
  exact (P.continuous.comp (hc.pow 2)).div (hc.pow d) (fun t => pow_ne_zero _ (phase_ne t))

theorem cancel_sine {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (eq : ∀ t, Real.sin (3*t)*f t=Real.sin (3*t)*g t) : ∀ t, f t=g t := by
  intro t
  by_cases z : Real.sin (3*t)=0
  · have c : Real.cos (3*t)≠0 := by
      intro e; have q := Real.sin_sq_add_cos_sq (3*t); rw [z,e] at q; norm_num at q
    have same : EqOn f g (Ioo t (t+Real.pi/3)) := by
      intro y hy
      apply mul_left_cancel₀ _ (eq y)
      rw [show 3*y=3*t+3*(y-t) by ring,Real.sin_add,z,zero_mul,zero_add]
      exact mul_ne_zero c (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hy.1])
        (by linarith only [hy.2])).ne'
    apply same.closure cf cg
    rw [closure_Ioo (by linarith [Real.pi_pos] : t≠t+Real.pi/3)]
    exact ⟨le_rfl,by linarith [Real.pi_pos]⟩
  · exact mul_left_cancel₀ z (eq t)

/-- If a nonnegative error polynomial is written in the doubled angle,
its difference v has the exact contact decomposition with a quadratic L,
a degree-at-most 3m−1 quotient B, and a real first harmonic. -/
theorem decompose {m : ℕ} (hm : 1≤m) (F : ℂ[X]) (hf : F.natDegree≤m) (one : F.eval 1=1)
    (f v : ℝ → ℝ) (cf : Continuous f) (cv : Continuous v) (M : ℝ) (a b : ℕ → ℝ)
    (frame : ∀ t, (f t:ℂ)=F.eval (phase t^6)/(phase t)^(3*m))
    (fourier : ∀ t, wave (3*m+2) a b (2*t)=Real.sin (3*t)*v t+M*(f t)^2)
    (pos : ∀ t, 0≤Real.sin (3*t)*v t+M*(f t)^2) :
    ∃ (L B : ℂ[X]) (a₁ b₁ : ℝ), L.natDegree≤2 ∧ B.natDegree≤3*m-1 ∧
      ‖L.coeff 0‖^2+‖L.coeff 1‖^2+‖L.coeff 2‖^2=M ∧
      ∀ t : ℝ, v t=Real.sin (3*t)*‖band (3*m-1) B t‖^2+
        2*f t*(conj (band 2 L t)*band (3*m-1) B t).re+
        f t^2*(a₁*Real.cos t+b₁*Real.sin t) := by
  have nonneg (t : ℝ) : 0≤wave (3*m+2) a b t := by
    have h := fourier (t/2); rw [show 2*(t/2)=t by ring] at h
    rw [h]; exact pos _
  obtain ⟨P,hp,pr⟩ := FejerRiesz.trigonometric_factor _ a b nonneg
  have intensity (t : ℝ) : Real.sin (3*t)*v t+M*f t^2=‖band (3*m+2) P t‖^2 := by
    rw [←fourier,pr,norm_band,phase_pow]; rfl
  obtain ⟨L,Q,ld,qd,fac,inter⟩ := divide F P hf hp one
  have nodes (z : ℂ) (hz : z^3=1) : ‖L.eval z‖^2=M := by
    obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff z).mp (Complex.norm_eq_one_of_pow_eq_one hz (by decide))
    let s := t/2
    have grid : phase s ^ 2=z := by rw [phase_pow,show ((2:ℕ):ℝ)*s=t by dsimp [s]; ring]; exact ht
    have vanish : phase s ^ 6=1 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,grid,hz]
    have trig := phase_sine s
    rw [vanish,sub_self] at trig
    have sz : Real.sin (3*s)=0 := by
      have zc := (mul_eq_zero.mp trig.symm).resolve_right (pow_ne_zero _ (phase_ne s))
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp zc).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))
    have fe := congrArg norm (frame s)
    simp only [vanish,one,norm_div,norm_one,norm_pow,phase_norm,one_pow,div_one,Complex.norm_real,
      Real.norm_eq_abs] at fe
    have fs : f s^2=1 := by rw [←sq_abs,fe]; norm_num
    have val := intensity s
    rw [sz,zero_mul,zero_add,fs,mul_one,norm_band,grid,inter z hz] at val
    exact val.symm
  let B := C (2*I)*Q
  have bd : B.natDegree≤3*m-1 := (natDegree_C_mul_le _ _).trans qd
  obtain ⟨a₁,b₁,harm⟩ := first_harmonic L ld M nodes
  have decomposition (t : ℝ) : band (3*m+2) P t=(f t:ℂ)*band 2 L t+
      (Real.sin (3*t):ℂ)*band (3*m-1) B t := by
    let w := phase t
    let d := 3*m-1
    have d3 : 3*m+2=d+3 := by dsimp only [d]; omega
    have d1 : 3*m=d+1 := by dsimp only [d]; omega
    have id := congrArg (Polynomial.eval (w^2)) fac
    simp only [eval_add,eval_mul,eval_comp,eval_pow,eval_X,modulus,eval_sub,eval_one,←pow_mul,
      Nat.reduceMul] at id
    dsimp only [band,B]
    rw [frame,d3,d1,pow_add,pow_add,pow_one]
    change P.eval (w^2)/(w^d*w^3)= F.eval (w^6)/(w^d*w)*(L.eval (w^2)/w^2)+
      (Real.sin (3*t):ℂ)*((C (2*I)*Q).eval (w^2)/w^d)
    rw [id,eval_mul,eval_C,show w^6-1=2*I*(Real.sin (3*t):ℂ)*w^3 from phase_sine t]
    field_simp [show w≠0 from phase_ne t]
    <;> ring
  refine ⟨L,B,a₁,b₁,ld,bd,(node_coefficients L ld M nodes).1,?_⟩
  apply cancel_sine cv
  · have hcL := band_cont 2 L
    have hcB := band_cont (3*m-1) B
    fun_prop
  · intro t
    let X := Real.sin (3*t)
    let l := band 2 L t
    let u := band (3*m-1) B t
    have expansion : ‖(f t:ℂ)*l+(X:ℂ)*u‖^2=(f t)^2*‖l‖^2+
        2*f t*X*(conj l*u).re+X^2*‖u‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.ofReal_re,Complex.ofReal_im]
      ring
    have e := intensity t
    rw [decomposition,expansion] at e
    have rem : ‖l‖^2-M = X*(a₁*Real.cos t+b₁*Real.sin t) := by
      dsimp only [l,X]; rw [norm_band]; exact harm t
    change X*v t=X*(X*‖u‖^2+2*f t*(conj l*u).re+f t^2*(a₁*Real.cos t+b₁*Real.sin t))
    change X*v t+M*f t^2=_ at e
    linear_combination e + (f t)^2*rem

end
end MO136061.GlobalFactor

end

section

/-! The pointwise Bernstein–Szegő inequality for bounded real Fourier polynomials. -/

open Complex Polynomial Finset MO136061.Geometry MO136061.Sampling MO136061.FejerRiesz
open scoped ComplexConjugate

namespace MO136061.Bernstein
noncomputable section

private theorem phase_formula {n : ℕ} (hn : 0<n) (j : ℕ) {β : ℂ} (hb : ‖β‖=1) :
    (1+((n+j:ℕ):ℂ)/((2*n:ℕ):ℂ)*(β^2-1))/β =
      (β.re:ℂ)+((j:ℂ)/n)*β.im*I := by
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have nb : β ≠ 0 := fun e => by simp [e] at hb
  have e : (conj β)*β=1 := by
    rw [mul_comm,Complex.mul_conj,←Complex.sq_norm,hb]; norm_num
  have x : (β.re:ℂ)=(β+conj β)/2 := by rw [Complex.add_conj]; push_cast; ring
  have y : (β.im:ℂ)*I=(β-conj β)/2 := by
    have h := Complex.re_add_im β
    rw [x] at h
    linear_combination h
  push_cast
  rw [x,mul_assoc ((j:ℂ)/n),y]
  field_simp [nz,nb]
  linear_combination (j-n)*e

private theorem projected {n : ℕ} (hn : 0<n) (a b : ℕ → ℝ)
    (bound : ∀ t, |wave n a b t|≤1) (s : ℝ) :
    Real.cos s*(∑ j ∈ range (n+1), a j) +
      Real.sin s*((∑ j ∈ range (n+1), (j:ℝ)*b j)/n) ≤ 1 := by
  let m := 2*n
  let ζ := Complex.exp (2*Real.pi*I/m)
  let α := Complex.exp (((s/n:ℝ):ℂ)*I)
  let β := Complex.exp ((s:ℂ)*I)
  let z := node α ζ
  let w := mass m α ζ
  let c := fun j => (a j:ℂ)-(b j:ℂ)*I
  let P := fourierPolynomial n a b
  have hm : 0<m := by dsimp [m]; omega
  have prim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have ua : ‖α‖=1 := Complex.norm_exp_ofReal_mul_I _
  have ub : ‖β‖=1 := Complex.norm_exp_ofReal_mul_I _
  have nb : β≠0 := Complex.exp_ne_zero _
  have root : α^n=β := by
    dsimp only [α,β]
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [show (n:ℂ)≠0 by exact_mod_cast hn.ne']
  have root2 : α^m=β^2 := by rw [←root,←pow_mul,Nat.mul_comm]
  have un (k : ℕ) : ‖z k‖=1 := by simp [z,node,norm_mul,norm_pow,ua,prim.norm'_eq_one hm.ne']
  have square (k : ℕ) : (z k^n/β)^2=1 := by
    rw [div_pow,←pow_mul,Nat.mul_comm n 2,←root2]
    change (α*ζ^k)^m/α^m=1
    rw [mul_pow,pow_right_comm ζ k m,prim.pow_eq_one,one_pow,mul_one,
      div_self (pow_ne_zero _ (Complex.exp_ne_zero _))]
  have point (k : ℕ) : ((z k^n/β)*P.eval (z k)).re ≤ 1 := by
    obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff _).mp (un k)
    have abs : |(P.eval (z k)).re| ≤ 1 := by rw [←ht,fourier_eval]; exact bound t
    rcases sq_eq_one_iff.mp (square k) with h | h <;> rw [h] <;>
      simp only [one_mul,neg_mul,Complex.neg_re] <;> linarith [(abs_le.mp abs).1,(abs_le.mp abs).2]
  have weights : ∑ k ∈ range m, w k=1 := by
    have e := moment hm prim ua (j:=0) (Nat.zero_le m)
    simpa [w,←Complex.ofReal_sum] using congrArg Complex.re e
  have le : ∑ k ∈ range m, w k*((z k^n/β)*P.eval (z k)).re ≤ 1 := by
    rw [←weights]
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_of_le_one_right (sq_nonneg _) (point k)
  have moment' (j : ℕ) (hj : j≤n) :
      (∑ k ∈ range m, (w k:ℂ)*(z k^(n+j)))/β=(β.re:ℂ)+((j:ℂ)/n)*β.im*I := by
    have h := moment hm prim ua (j:=n+j) (by dsimp [m]; omega)
    rw [root2] at h
    rw [show (∑ k ∈ range m, (w k:ℂ)*z k^(n+j))=_ from h]
    exact phase_formula hn j ub
  have expand (k : ℕ) : (w k:ℂ)*((z k^n/β)*P.eval (z k)) =
      ∑ j ∈ range (n+1), (c j/β)*((w k:ℂ)*z k^(n+j)) := by
    dsimp only [P,fourierPolynomial]
    simp only [eval_finsetSum,eval_monomial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; dsimp only [c]; ring
  have ident : (∑ k ∈ range m, (w k:ℂ)*((z k^n/β)*P.eval (z k))) =
      ∑ j ∈ range (n+1), c j*((β.re:ℂ)+((j:ℂ)/n)*β.im*I) := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←Finset.mul_sum,←moment' j (by simpa using hj)]
    ring
  have realid := congrArg Complex.re ident
  simp only [Complex.re_sum,Complex.re_ofReal_mul] at realid
  have single (j : ℕ) : (c j*((β.re:ℂ)+((j:ℂ)/n)*β.im*I)).re =
      Real.cos s*a j+(Real.sin s/n)*((j:ℝ)*b j) := by
    have divc : (j:ℂ)/n=(((j:ℝ)/(n:ℝ):ℝ):ℂ) := by push_cast; rfl
    dsimp only [c]
    rw [divc]
    rw [show β=(Real.cos s:ℂ)+(Real.sin s:ℂ)*I from circle_value s]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  simp_rw [single] at realid
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at realid
  rw [realid] at le
  convert le using 1 <;> ring

/-- A bounded trigonometric polynomial of degree at most n satisfies the sharp
pointwise estimate, including at points where the polynomial is ±1. -/
theorem pointwise {n : ℕ} (hn : 0<n) (a b : ℕ → ℝ) (h : ∀ t, |wave n a b t|≤1) (t : ℝ) :
    wave n a b t ^ 2 + (slope n a b t/n)^2 ≤ 1 := by
  let A := FourierBall.cosine t a b
  let B := FourierBall.sine t a b
  have rot (s : ℝ) : |wave n A B s|≤1 := by
    rw [show wave n A B s=wave n a b (t+s) from FourierBall.rotate_wave ..]
    exact h _
  have value : ∑ j ∈ range (n+1), A j=wave n a b t := rfl
  have velocity : ∑ j ∈ range (n+1), (j:ℝ)*B j=slope n a b t := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [B,FourierBall.sine]; ring
  let v : ℂ := ⟨wave n a b t,slope n a b t/n⟩
  have le := projected hn A B rot v.arg
  rw [value,velocity] at le
  change Real.cos v.arg*v.re+Real.sin v.arg*v.im≤1 at le
  rw [← Complex.norm_mul_cos_arg v,← Complex.norm_mul_sin_arg v] at le
  have id : Real.cos v.arg*(‖v‖*Real.cos v.arg)+Real.sin v.arg*(‖v‖*Real.sin v.arg)=‖v‖ := by
    linear_combination ‖v‖*(Real.sin_sq_add_cos_sq v.arg)
  rw [id] at le
  have sq : ‖v‖^2≤1 := by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mpr le
  simpa only [Complex.sq_norm,Complex.normSq_apply,v,←pow_two] using sq

end
end MO136061.Bernstein

end

section

/-! Sixfold quadrature for exact Fourier contact bounds. -/

open Complex Finset
open MO136061.Geometry

namespace MO136061.Quadrature
noncomputable section

def shift (k : ℕ) : ℝ := k*(2*Real.pi/6)

def average (s : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ k ∈ range 6, (f (s+shift k)+f (-s+shift k)))/12
  map_add' f g := by
    simp only [Pi.add_apply]
    rw [←add_div,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←mul_add,←Finset.mul_sum]
    ring

theorem average_le {f : ℝ → ℝ} (s : ℝ) (h : ∀ t, f t ≤ 1) : average s f ≤ 1 := by
  have le : ∑ k ∈ range 6, (f (s+shift k)+f (-s+shift k)) ≤ ∑ _k ∈ range 6, (2:ℝ) :=
    Finset.sum_le_sum (fun k _ => by linarith only [h (s+shift k),h (-s+shift k)])
  change (∑ k ∈ range 6, (f (s+shift k)+f (-s+shift k)))/12 ≤ 1
  norm_num at le
  linarith

def cs (j : ℤ) (t : ℝ) := Real.cos (j*t)
def sn (j : ℤ) (t : ℝ) := Real.sin (j*t)
def moment (s : ℝ) (j : ℤ) := if (6:ℤ) ∣ j then Real.cos (j*s) else 0

private theorem character (s : ℝ) (j : ℤ) :
    ((∑ k ∈ range 6, (Complex.exp ((((j:ℝ)*(s+shift k):ℝ):ℂ)*I)+
      Complex.exp ((((j:ℝ)*(-s+shift k):ℝ):ℂ)*I)))/12) = (moment s j:ℂ) := by
  let ζ := Complex.exp (2*Real.pi*I/6)
  have prim : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp _ (by decide)
  have power (v : ℝ) (k : ℕ) :
      Complex.exp ((((j:ℝ)*(v+shift k):ℝ):ℂ)*I) =
        Complex.exp ((((j:ℝ)*v:ℝ):ℂ)*I)*(ζ^j)^k := by
    dsimp only [ζ]
    rw [←Complex.exp_int_mul,←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    simp only [shift,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_div,
      Complex.ofReal_intCast,Complex.ofReal_natCast,Complex.ofReal_ofNat,ζ]
    ring
  simp_rw [power,←add_mul,←Finset.mul_sum]
  have pair : Complex.exp ((((j:ℝ)*s:ℝ):ℂ)*I)+Complex.exp ((((j:ℝ)*(-s):ℝ):ℂ)*I)=
      2*(Real.cos ((j:ℝ)*s):ℂ) := by
    rw [mul_neg,MO136061.FejerRiesz.circle_value,MO136061.FejerRiesz.circle_value,
      Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    ring
  rw [pair]
  by_cases d : (6:ℤ) ∣ j
  · rw [(prim.zpow_eq_one_iff_dvd _).mpr d]; simp [moment,d]; ring
  · have ne : ζ^j ≠ 1 := fun h => d ((prim.zpow_eq_one_iff_dvd _).mp h)
    have eq : (ζ^j)^6=1 := by
      rw [←zpow_natCast ((ζ^j):ℂ) 6,←zpow_mul,mul_comm,zpow_mul, zpow_natCast,prim.pow_eq_one,one_zpow]
    have orth := geom_sum_mul (ζ^j) 6
    rw [eq,sub_self] at orth
    simp only [(mul_eq_zero.mp orth).resolve_right (sub_ne_zero.mpr ne),mul_zero,zero_div,
      moment,if_neg d,Complex.ofReal_zero]

theorem average_cos (s : ℝ) (j : ℤ) : average s (cs j)=moment s j := by
  have e := congrArg Complex.re (character s j)
  change (∑ k ∈ range 6, (cs j (s+shift k)+cs j (-s+shift k)))/12=_
  simpa only [show (12:ℂ)=((12:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.re_sum,
    Complex.add_re,MO136061.FejerRiesz.circle_value,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,cs] using e

theorem average_sin (s : ℝ) (j : ℤ) : average s (sn j)=0 := by
  have e := congrArg Complex.im (character s j)
  change (∑ k ∈ range 6, (sn j (s+shift k)+sn j (-s+shift k)))/12=_
  simpa only [show (12:ℂ)=((12:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.im_sum,
    Complex.add_im,MO136061.FejerRiesz.circle_value,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero,sn] using e

theorem cos_cos (s : ℝ) (i j : ℤ) :
    average s (cs i * cs j)=(moment s (i-j)+moment s (i+j))/2 := by
  have id : cs i*cs j = (1/2:ℝ) • (cs (i-j)+cs (i+j)) := by
    funext t
    simp [cs,sub_mul,add_mul,Real.cos_sub,Real.cos_add]; ring
  rw [id,map_smul,map_add,average_cos,average_cos]; simp; ring

theorem sin_sin (s : ℝ) (i j : ℤ) :
    average s (sn i * sn j)=(moment s (i-j)-moment s (i+j))/2 := by
  have id : sn i*sn j = (1/2:ℝ) • (cs (i-j)-cs (i+j)) := by
    funext t
    simp [sn,cs,sub_mul,add_mul,Real.cos_sub,Real.cos_add]; ring
  rw [id,map_smul,map_sub,average_cos,average_cos]; simp; ring

theorem sin_cos (s : ℝ) (i j : ℤ) : average s (sn i * cs j)=0 := by
  have id : sn i*cs j=(1/2:ℝ) • (sn (i+j)+sn (i-j)) := by
    funext t
    simp [sn,cs,sub_mul,add_mul,Real.sin_sub,Real.sin_add]; ring
  rw [id,map_smul,map_add,average_sin,average_sin]; simp

theorem cos_sin (s : ℝ) (i j : ℤ) : average s (cs i * sn j)=0 := by rw [mul_comm,sin_cos]

end
end MO136061.Quadrature

end

section

/-! The orbit-averaged contact norm is a low-degree polynomial in sin²(3t). -/

open Polynomial Complex Finset Set MO136061.GlobalFactor MO136061.Quadrature
open scoped ComplexConjugate

namespace MO136061.OrbitNorm
noncomputable section

private def filterPoly (k : ℤ) : ℝ[X] :=
  if 3∣k then (Chebyshev.T ℝ (k/3)).comp (1-C 2*X) else 0

private theorem filter_eval (t : ℝ) (k : ℤ) :
    (filterPoly k).eval (Real.sin (3*t)^2) = moment t (2*k) := by
  by_cases dvd : 3∣k
  · obtain ⟨r,hr⟩ := dvd
    have d1 : (3:ℤ)∣k := ⟨r,hr⟩
    have d2 : (6:ℤ)∣2*k := ⟨r,by omega⟩
    have angle : 1-2*(Real.sin (3*t))^2=Real.cos (6*t) := by
      rw [show 6*t=2*(3*t) by ring,Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq (3*t)]
    simp only [filterPoly,if_pos d1,moment,if_pos d2,eval_comp,eval_sub,eval_one,eval_mul,eval_C,
      eval_X,angle,Chebyshev.T_real_cos]
    congr 1
    rw [hr]; simp; ring
  · have no : ¬(6:ℤ)∣2*k := by omega
    simp [filterPoly,moment,dvd,no]

private theorem filter_degree (d i j : ℕ) (hi : i≤d) (hj : j≤d) :
    (filterPoly ((i:ℤ)-j)).natDegree ≤ d/3 := by
  unfold filterPoly
  split_ifs with dvd
  · have h : (1-C (2:ℝ)*X).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1)
      (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    have le := natDegree_comp_le (p:=Chebyshev.T ℝ (((i:ℤ)-j)/3)) (q:=1-C 2*X)
    apply le.trans
    rw [Chebyshev.natDegree_T]
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [Nat.mul_one]
    obtain ⟨r,hr⟩ := dvd
    have dd : ((i:ℤ)-j)/3=r := by omega
    rw [dd]
    cases r with
    | ofNat l =>
      change l≤d/3
      change (i:ℤ)-j=3*(l:ℤ) at hr
      omega
    | negSucc l =>
      change l+1≤d/3
      rw [Int.negSucc_eq] at hr
      push_cast at hr
      omega
  · simp

private theorem orbit (s : ℝ) (k : ℤ) (c : ℂ) :
    average s (fun t => (c*Complex.exp ((((2*k:ℤ):ℝ)*t:ℝ)*I)).re)=
      c.re*moment s (2*k) := by
  have e : (fun t : ℝ => (c*Complex.exp ((((2*k:ℤ):ℝ)*t:ℝ)*I)).re) =
      c.re • cs (2*k) - c.im • sn (2*k) := by
    funext t
    rw [FejerRiesz.circle_value]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,
      sub_zero,zero_add,add_zero,cs,sn]
  rw [e,map_sub,map_smul,map_smul,average_cos,average_sin]; simp

theorem cross (t : ℝ) (i j : ℕ) (a b : ℂ) :
    (a*(phase t ^ 2)^i)*conj (b*(phase t ^ 2)^j) =
    (a*conj b)*Complex.exp ((((2*((i:ℤ)-j):ℤ):ℝ)*t:ℝ)*I) := by
  simp only [phase,map_mul,map_pow,←Complex.exp_conj]
  rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_nat_mul]
  rw [mul_mul_mul_comm,←Complex.exp_add]
  congr 2
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast; ring

/-- In particular d = 3m−1 gives degree ≤ m−1, exactly the degree of
algebraic quadrature needed to integrate the squared contact quotient. -/
theorem polynomial (d : ℕ) (P : ℂ[X]) (hp : P.natDegree≤d) :
    ∃ R : ℝ[X], R.natDegree ≤ d/3 ∧
      ∀ s : ℝ, average s (fun t => ‖band d P t‖^2) = R.eval (Real.sin (3*s)^2) := by
  let a := P.coeff
  let S := range (d+1)
  let R : ℝ[X] := ∑ i ∈ S, ∑ j ∈ S, C (a i*conj (a j)).re * filterPoly ((i:ℤ)-j)
  have deg : R.natDegree≤d/3 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (filter_degree d i j (by simpa [S] using hi) (by simpa [S] using hj))
  have evalP (t : ℝ) : P.eval (phase t^2)=∑ i ∈ S, a i*(phase t^2)^i := by
    conv_lhs => rw [P.as_sum_range' (d+1) (by omega)]
    simp only [eval_finsetSum,eval_monomial,S,a]
  let term := fun (i j : ℕ) (t : ℝ) =>
    ((a i*conj (a j))*Complex.exp ((((2*((i:ℤ)-j):ℤ):ℝ)*t:ℝ)*I)).re
  have series : (fun t => ‖band d P t‖^2) = ∑ i ∈ S, ∑ j ∈ S, term i j := by
    funext t
    have h : ‖band d P t‖=‖P.eval (phase t^2)‖ := by
      simp [band,norm_div,norm_pow,phase,Complex.norm_exp_ofReal_mul_I]
    rw [h,Complex.sq_norm]
    have nrm (v : ℂ) : Complex.normSq v=(v*conj v).re := by rw [Complex.mul_conj,Complex.ofReal_re]
    rw [nrm,evalP,map_sum]
    simp only [Finset.sum_mul,Finset.mul_sum,Complex.re_sum,Finset.sum_apply,term]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [cross]
  refine ⟨R,deg,fun s => ?_⟩
  rw [series]
  simp only [map_sum,R,eval_finsetSum,eval_mul,eval_C,filter_eval,term,orbit]

end
end MO136061.OrbitNorm

end

section

/-! The exact positive quadrature of the contact-quotient norm. -/

open Set Finset Polynomial MeasureTheory MO136061.Quadrature MO136061.GlobalFactor

namespace MO136061.WeightedRule
noncomputable section

def y (t : ℝ) := Real.sin (3*t)^2
def density (τ : ℝ[X]) (t : ℝ) := y t*τ.eval (y t)

theorem cy : Continuous y := by unfold y; fun_prop
private theorem cd (τ : ℝ[X]) : Continuous (density τ) := cy.mul (τ.continuous.comp cy)
theorem yr (t : ℝ) : y t∈Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by simpa [y] using sq_le_sq' (Real.neg_one_le_sin (3*t)) (Real.sin_le_one (3*t))⟩

def functional (τ : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := (∫ t in 0..2*Real.pi, density τ t*p.eval (y t))/Real.pi
  map_add' p q := by
    simp only [eval_add,mul_add]
    rw [intervalIntegral.integral_add (f:=fun t => density τ t*p.eval (y t))
      (g:=fun t => density τ t*q.eval (y t)) (((cd τ).mul (p.continuous.comp cy)).intervalIntegrable _ _)
      (((cd τ).mul (q.continuous.comp cy)).intervalIntegrable _ _),add_div]
  map_smul' c p := by
    simp only [eval_smul,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (density τ _) c]
    rw [intervalIntegral.integral_const_mul]; ring

def liftNode (x : ℝ) := Real.arcsin (Real.sqrt x)/3

theorem lift_eval {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : y (liftNode x)=x := by
  rw [y,liftNode,show 3*(Real.arcsin (Real.sqrt x)/3)=Real.arcsin (Real.sqrt x) by ring,
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) (by simpa using Real.sqrt_le_sqrt hx.2),
    Real.sq_sqrt hx.1]

theorem positive {τ : ℝ[X]} (ht : ∀ x∈Icc (0:ℝ) 1, 0<τ.eval x) :
    OrthogonalPolynomial.Positive (functional τ) := by
  intro p pn pp
  have exists_pos : ∃ x∈Ioo (0:ℝ) 1, 0<p.eval x := by
    by_contra! h
    apply pn
    apply p.eq_zero_of_infinite_isRoot
    apply (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).mono
    intro x hx
    exact le_antisymm (h x hx) (pp x (Ioo_subset_Icc_self hx))
  obtain ⟨x,hx,px⟩ := exists_pos
  have fx : liftNode x∈Icc (0:ℝ) (2*Real.pi) := by
    unfold liftNode
    have pos := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hx.1)
    exact ⟨by linarith,by linarith [Real.arcsin_le_pi_div_two (Real.sqrt x),Real.pi_pos]⟩
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _ => (0:ℝ)) (g:=fun t => density τ t*p.eval (y t)) (by positivity : (0:ℝ)<2*Real.pi)
    continuous_const.continuousOn (((cd τ).mul (p.continuous.comp cy)).continuousOn)
    (fun t _ => mul_nonneg (mul_nonneg (yr t).1 (ht _ (yr t)).le) (pp _ (yr t)))
    ⟨liftNode x,fx,by
      dsimp only [density]
      rw [lift_eval (Ioo_subset_Icc_self hx)]
      exact mul_pos (mul_pos hx.1 (ht _ (Ioo_subset_Icc_self hx))) px⟩
  exact div_pos (by simpa using lt) Real.pi_pos

theorem yd (t : ℝ) (k : ℕ) : y (t+shift k)=y t := by
  have e : 3*(t+shift k)=3*t+k*Real.pi := by unfold shift; ring
  rw [y,y,e,Real.sin_add_nat_mul_pi,mul_pow,←pow_mul,pow_mul' (-1:ℝ),neg_one_sq,one_pow,one_mul]

theorem yneg (t : ℝ) : y (-t)=y t := by simp [y]

theorem integral_average_of_invariant (w f : ℝ → ℝ) (cw : Continuous w) (cf : Continuous f)
    (den : ∀ t k, w (t+shift k)=w t) (neg : ∀ t, w (-t)=w t)
    (per : Function.Periodic f (2*Real.pi)) :
    (∫ t in 0..2*Real.pi, w t*average t f) = ∫ t in 0..2*Real.pi, w t*f t := by
  let g := fun t => w t*f t
  have cg : Continuous g := cw.mul cf
  have gp : Function.Periodic g (2*Real.pi) := by
    intro t
    have h := den t 6
    rw [show shift 6=2*Real.pi by unfold shift; norm_num; ring] at h
    exact congrArg₂ (·*·) h (per t)
  let J := ∫ t in 0..2*Real.pi, g t
  have plus (d : ℝ) : (∫ t in 0..2*Real.pi, g (t+d))=J := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*Real.pi),gp.intervalIntegral_add_eq d 0,zero_add]
  have minus (d : ℝ) : (∫ t in 0..2*Real.pi, g (-t+d))=J := by
    simp only [neg_add_eq_sub,intervalIntegral.integral_comp_sub_left,sub_zero]
    convert gp.intervalIntegral_add_eq (d-2*Real.pi) 0 using 2 <;> ring
  have pair (k : ℕ) :
      (∫ t in 0..2*Real.pi, g (t+shift k)+g (-t+shift k))=J+J := by
    rw [intervalIntegral.integral_add (f:=fun t => g (t+shift k)) (g:=fun t => g (-t+shift k))
      ((cg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      ((cg.comp (continuous_neg.add continuous_const)).intervalIntegrable _ _),plus,minus]
  have each (t : ℝ) : w t*average t f =
      (1/12)*(∑ k ∈ range 6, (g (t+shift k)+g (-t+shift k))) := by
    change w t*((∑ k ∈ range 6, (f (t+shift k)+f (-t+shift k)))/12)=_
    simp only [g,den,neg,←mul_add,←Finset.mul_sum]
    ring
  simp_rw [each]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f:=fun (k:ℕ) t => g (t+shift k)+g (-t+shift k))
      (fun _ _ => ((cg.comp (continuous_id.add continuous_const)).add
        (cg.comp (continuous_neg.add continuous_const))).intervalIntegrable _ _)]
  simp only [pair,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (1/12)*((6:ℝ)*(J+J))=J
  ring

theorem integral_average (τ : ℝ[X]) (f : ℝ → ℝ) (cf : Continuous f) (per : Function.Periodic f (2*Real.pi)) :
    (∫ t in 0..2*Real.pi, density τ t*average t f) =
      ∫ t in 0..2*Real.pi, density τ t*f t :=
  integral_average_of_invariant _ _ (cd τ) cf (by simp only [density,yd,implies_true])
    (by simp only [density,yneg,implies_true]) per

theorem continuous_band (d : ℕ) (P : ℂ[X]) : Continuous (band d P) := by
  have c : Continuous phase := by unfold phase; fun_prop
  exact (P.continuous.comp (c.pow 2)).div (c.pow d) (fun t => pow_ne_zero _ (Complex.exp_ne_zero _))

theorem per_band (d : ℕ) (P : ℂ[X]) : Function.Periodic (band d P) (2*Real.pi) := by
  intro t
  have p : phase (t+2*Real.pi)=phase t := by
    unfold phase; rw [Complex.ofReal_add,add_mul,Complex.exp_add]
    simp [Complex.exp_two_pi_mul_I]
  simp only [band,p]

/-- Any positive quadrature rule exact up to degree m−1 integrates the
weighted squared quotient norm on the full angular orbits. -/
theorem quotient_norm {m : ℕ} (hm : 1≤m) (τ : ℝ[X]) (s : Finset ℝ) (w : ℝ → ℝ)
    (inside : ∀ x∈s, x∈Icc (0:ℝ) 1)
    (rule : ∀ p : ℝ[X], p.natDegree≤m-1 → functional τ p=∑ x ∈ s, w x*p.eval x)
    (B : ℂ[X]) (size : B.natDegree≤3*m-1) :
    (∫ t in 0..2*Real.pi, density τ t*‖band (3*m-1) B t‖^2)/Real.pi =
      ∑ x ∈ s, w x*average (liftNode x) (fun t => ‖band (3*m-1) B t‖^2) := by
  obtain ⟨R,deg,repr⟩ := OrbitNorm.polynomial _ B size
  let f := fun t => ‖band (3*m-1) B t‖^2
  have eq := integral_average τ f ((continuous_band _ _).norm.pow 2)
    (fun t => by dsimp only [f]; rw [per_band])
  rw [←eq]
  simp only [f] at *
  simp_rw [repr]
  change functional τ R=_
  rw [rule R (by omega)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [show Real.sin (3*liftNode x)^2=x from lift_eval (inside x hx)]

/-- The same positive rule integrates all polynomial test functions and
all squared contact quotients at this cutoff. Its nodes avoid zero. -/
theorem exists_rule {m : ℕ} (hm : 2≤m) {τ : ℝ[X]}
    (ht : ∀ x∈Icc (0:ℝ) 1, 0<τ.eval x) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), (∀ x∈s, x∈Ioc (0:ℝ) 1) ∧ (∀ x∈s, 0<w x) ∧
      (∀ p : ℝ[X], p.natDegree≤m-1 → functional τ p=∑ x ∈ s, w x*p.eval x) ∧
      ∀ B : ℂ[X], B.natDegree≤3*m-1 →
        (∫ t in 0..2*Real.pi, density τ t*‖band (3*m-1) B t‖^2)/Real.pi =
          ∑ x ∈ s, w x*average (liftNode x) (fun t => ‖band (3*m-1) B t‖^2) := by
  have k : 0<m/2 := by omega
  have proc (s : Finset ℝ) (w : ℝ → ℝ) (inside : ∀ x∈s, x∈Ioc (0:ℝ) 1) (wp : ∀ x∈s, 0<w x)
      (rule : ∀ p : ℝ[X], p.natDegree≤m-1 → functional τ p=∑ x ∈ s, w x*p.eval x) :=
    And.intro inside (And.intro wp (And.intro rule (quotient_norm (by omega : 1≤m) τ s w
      (fun x hx => Ioc_subset_Icc_self (inside x hx)) rule)))
  by_cases parity : m%2=0
  · obtain ⟨s,w,_,inside,wp,rule⟩ := GaussianQuadrature.gauss _ (positive ht) (m/2) k
    exact ⟨s,w,proc s w (fun x hx => Ioo_subset_Ioc_self (inside x hx)) wp (fun p hp => rule p (by omega))⟩
  · obtain ⟨s,w,_,inside,wp,rule⟩ := GaussianQuadrature.radau _ (positive ht) (m/2) k
    refine ⟨insert 1 s,w,proc _ _ ?_ wp (fun p hp => rule p (by omega))⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact ⟨zero_lt_one,le_rfl⟩
    · exact Ioo_subset_Ioc_self (inside x h)

end
end MO136061.WeightedRule

end

section

/-! Rigidity from three angular contact estimates at cutoffs through eight. -/

open Set

namespace MO136061.ContactEstimate
noncomputable section

def mode (n a b t : ℝ) := a*Real.cos (n*t)+b*Real.sin (n*t)
def perp (n a b t : ℝ) := b*Real.cos (n*t)-a*Real.sin (n*t)

private theorem mode_deriv (n a b t : ℝ) :
    HasDerivAt (mode n a b) (n*perp n a b t) t := by
  have h := (hasDerivAt_id t).const_mul n
  convert (((Real.hasDerivAt_cos _).comp t h).const_mul a).add
    (((Real.hasDerivAt_sin _).comp t h).const_mul b) using 1 <;>
    first | rfl | (dsimp [perp]; ring)

private theorem perp_deriv (n a b t : ℝ) :
    HasDerivAt (perp n a b) (-n*mode n a b t) t := by
  have h := (hasDerivAt_id t).const_mul n
  convert (((Real.hasDerivAt_cos _).comp t h).const_mul b).sub
    (((Real.hasDerivAt_sin _).comp t h).const_mul a) using 1 <;>
    first | rfl | (dsimp [mode]; ring)

private theorem mode_sq (n a b t : ℝ) : (mode n a b t)^2 ≤ a^2+b^2 := by
  have id : (mode n a b t)^2+(perp n a b t)^2=a^2+b^2 := by
    unfold mode perp
    linear_combination (a^2+b^2)*(Real.sin_sq_add_cos_sq (n*t))
  linarith [sq_nonneg (perp n a b t)]

/-- A lower bound on the second derivative controls the loss from a supporting level. -/
theorem slope_budget {f g h : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, HasDerivAt g (h x) x) (lower : ∀ x, -79≤h x) (bound : ∀ x, f x ≤ 1)
    (t : ℝ) : g t^2 ≤ 158*(1-f t) := by
  have inc : Monotone (fun x => g x+79*x) := by
    apply monotone_of_hasDerivAt_nonneg (f:=fun x => g x+79*x) (f':=fun x => h x+79)
    · intro x
      convert (dg x).add ((hasDerivAt_id x).const_mul 79) using 1 <;>
        first | rfl | ring
    · intro x; change 0≤h x+79; linarith [lower x]
  let F := fun x => f x-g t*(x-t)+(79/2)*(x-t)^2
  let G := fun x => (g x+79*x)-(g t+79*t)
  have derivF (x : ℝ) : HasDerivAt F (G x) x := by
    have k := (hasDerivAt_id x).sub_const t
    convert ((df x).sub (k.const_mul (g t))).add ((k.pow 2).const_mul (79/2)) using 1 <;>
      first | rfl | (dsimp [G]; ring)
  have continuousF := continuous_iff_continuousAt.mpr (fun x => (derivF x).continuousAt)
  have minimum (y : ℝ) : F t ≤ F y := by
    rcases le_total t y with le | le
    · have mono : MonotoneOn F (Ici t) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        continuousF.continuousOn (fun x _ => (derivF x).hasDerivWithinAt)
        (fun x hx => sub_nonneg.mpr (inc (show t ≤ x from interior_subset (s:=Ici t) hx)))
      exact mono (by simp) le le
    · have anti : AntitoneOn F (Iic t) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
        continuousF.continuousOn (fun x _ => (derivF x).hasDerivWithinAt)
        (fun x hx => sub_nonpos.mpr (inc (show x ≤ t from interior_subset (s:=Iic t) hx)))
      exact anti le (by simp) le
  have m := minimum (t+g t/79)
  dsimp only [F] at m
  linarith only [m,bound (t+g t/79)]

def poly (A u v r s t : ℝ) := mode 3 A 0 t+mode 5 u v t+mode 7 r s t
def speed (A u v r s t : ℝ) := 3*perp 3 A 0 t+5*perp 5 u v t+7*perp 7 r s t

theorem three_slope (A u v r s : ℝ) (sum : A^2+u^2+v^2+r^2+s^2 ≤ 2)
    (hf : ∀ t, poly A u v r s t ≤ 1) (t : ℝ) :
    (speed A u v r s t)^2 ≤ 158*(1-poly A u v r s t) := by
  apply slope_budget (h:=fun t => -(9*mode 3 A 0 t + 25*mode 5 u v t + 49*mode 7 r s t))
    (fun x => ((mode_deriv 3 A 0 x).add (mode_deriv 5 u v x)).add (mode_deriv 7 r s x)) ?_ ?_ hf t
  · intro x
    convert (((perp_deriv 3 A 0 x).const_mul 3).add ((perp_deriv 5 u v x).const_mul 5)).add
      ((perp_deriv 7 r s x).const_mul 7) using 1 <;> first | rfl | ring
  · intro x
    set p := mode 3 A 0 x
    set q := mode 5 u v x
    set z := mode 7 r s x
    have budget : p^2+q^2+z^2 ≤ 2 := by
      linarith [mode_sq 3 A 0 x,mode_sq 5 u v x,mode_sq 7 r s x]
    have cs : (9*p+25*q+49*z)^2 ≤ 3107*(p^2+q^2+z^2) := by
      nlinarith only [sq_nonneg (25*p-9*q),sq_nonneg (49*p-9*z),sq_nonneg (49*q-25*z)]
    nlinarith only [cs,budget,sq_nonneg (9*p+25*q+49*z-79)]

private theorem three_samples {A c e p q k : ℝ} (hs : k^2=3/4)
    (h0 : A+c≤1) (hp : A-c/2+k*e≤1) (hm : A-c/2-k*e≤1)
    (v0 : p^2≤158*(1-(A+c)))
    (vp : (-p/2+k*q)^2≤158*(1-(A-c/2+k*e)))
    (vm : (-p/2-k*q)^2≤158*(1-(A-c/2-k*e))) :
    0≤1-A ∧ c^2+e^2≤4*(1-A)^2 ∧ p^2+q^2≤316*(1-A) := by
  set x := 1-(A+c)
  set y := 1-(A-c/2+k*e)
  set z := 1-(A-c/2-k*e)
  have xy := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hp)
  have xz := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hm)
  have yz := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm)
  have id1 : 4*(1-A)^2-(c^2+e^2)=4/3*(x*y+x*z+y*z) := by
    dsimp [x,y,z]; linear_combination (4/3*e^2)*hs
  have id2 : p^2+(-p/2+k*q)^2+(-p/2-k*q)^2=3/2*(p^2+q^2) := by
    linear_combination (2*q^2)*hs
  dsimp only [x,y,z] at v0 vp vm
  refine ⟨by linarith only [h0,hp,hm],?_,by linarith only [id2,v0,vp,vm]⟩
  dsimp only [x,y,z] at id1
  linarith only [id1,xy,xz,yz]

private theorem rigidity {A u v r s : ℝ} (apos : 0 ≤ A) (sum : A^2+u^2+v^2+r^2+s^2≤2)
    (maximum : 1 ≤ A^2+(u^2+v^2)/3+(r^2+s^2)/6)
    (dpos : 0≤1-A) (cs : (u+r)^2+(s-v)^2 ≤ 4*(1-A)^2)
    (ds : (5*v+7*s)^2+(5*u-7*r)^2 ≤ 316*(1-A)) :
    u=0 ∧ v=0 ∧ r=0 ∧ s=0 := by
  have large : 7/10 ≤ A := by
    by_contra! lt
    linarith only [sum,maximum,sq_nonneg r,sq_nonneg s,
      mul_pos (sub_pos.mpr lt) (by linarith : 0<7/10+A)]
  let E := (u^2+v^2)/3+(r^2+s^2)/6
  let C := (u+r)^2+(s-v)^2
  let D := (5*v+7*s)^2+(5*u-7*r)^2
  have bound : 288*E ≤ 89*C+(19/16)*D := by
    dsimp only [E,C,D]
    linarith only [sq_nonneg (16*(u+r)-(5*u-7*r)),sq_nonneg (16*(s-v)+(5*v+7*s))]
  have small : 288*E ≤ 356*(1-A)^2+(1501/4)*(1-A) := by
    change C ≤ _ at cs
    change D ≤ _ at ds
    linarith only [bound,cs,ds]
  have loss : 1-A=0 := by
    by_contra ne
    have pos := lt_of_le_of_ne dpos (Ne.symm ne)
    have prod := mul_pos pos (show 0<803/4-644*(1-A) by linarith only [large])
    dsimp only [E] at small
    linarith only [prod,small,maximum]
  rw [loss] at small
  dsimp [E] at small
  have vanish (x : ℝ) (hx : x^2 ≤ 0) : x=0 := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))
  exact ⟨vanish u (by linarith only [small,sq_nonneg v,sq_nonneg r,sq_nonneg s]),
    vanish v (by linarith only [small,sq_nonneg u,sq_nonneg r,sq_nonneg s]),
    vanish r (by linarith only [small,sq_nonneg u,sq_nonneg v,sq_nonneg s]),
    vanish s (by linarith only [small,sq_nonneg u,sq_nonneg v,sq_nonneg r])⟩

/-- At an extremizer of a polynomial with frequencies 3, 5 and 7, only
the third frequency survives. The three contact directions are 0 and ±2π/3. -/
theorem three_frequency_rigidity {A u v r s : ℝ} (ha : 0 ≤ A)
    (sum : A^2+u^2+v^2+r^2+s^2 ≤ 2)
    (maximum : 1 ≤ A^2+(u^2+v^2)/3+(r^2+s^2)/6)
    (hf : ∀ t, poly A u v r s t ≤ 1) : u=0 ∧ v=0 ∧ r=0 ∧ s=0 := by
  let x := 2*Real.pi/3
  let k := Real.sin x
  have c1 : Real.cos x = -1/2 := by
    rw [show x=Real.pi-Real.pi/3 by dsimp [x]; ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    ring
  have hc : Real.cos x ^ 2=1/4 := by rw [c1]; norm_num
  have hs : k^2=3/4 := by dsimp [k]; linarith only [Real.sin_sq_add_cos_sq x,hc]
  have t3 : 3*x=2*Real.pi := by dsimp [x]; ring
  have t5 : 5*x= -x+2*Real.pi+2*Real.pi := by dsimp [x]; ring
  have t7 : 7*x=x+2*Real.pi+2*Real.pi := by dsimp [x]; ring
  have sampling :
      poly A u v r s 0=A+(u+r) ∧
      poly A u v r s x=A-(u+r)/2+k*(s-v) ∧
      poly A u v r s (-x)=A-(u+r)/2-k*(s-v) ∧
      speed A u v r s 0=5*v+7*s ∧
      speed A u v r s x= -(5*v+7*s)/2+k*(5*u-7*r) ∧
      speed A u v r s (-x)= -(5*v+7*s)/2-k*(5*u-7*r) := by
    simp only [poly,speed,mode,perp,mul_zero,Real.sin_zero,Real.cos_zero,mul_neg,Real.sin_neg,
      Real.cos_neg,t3,t5,t7,Real.cos_add_two_pi,Real.sin_add_two_pi,Real.cos_two_pi,
      Real.sin_two_pi,c1,k]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩
  obtain ⟨f0,fp,fm,v0,vp,vm⟩ := sampling
  have a0 := hf 0
  have ap := hf x
  have am := hf (-x)
  have b0 := three_slope A u v r s sum hf 0
  have bp := three_slope A u v r s sum hf x
  have bm := three_slope A u v r s sum hf (-x)
  rw [f0] at a0 b0
  rw [fp] at ap bp
  rw [fm] at am bm
  rw [v0] at b0
  rw [vp] at bp
  rw [vm] at bm
  obtain ⟨d,c,e⟩ := three_samples hs a0 ap am b0 bp bm
  exact rigidity ha sum maximum d c e

end
end MO136061.ContactEstimate

end

section

/-! Unconditional reflection symmetry of every area minimizer through cutoff eight. -/

open MO136061.Geometry MO136061.FourierEnergy MO136061.Normalized
open MO136061.FourierBall MO136061.ContactEstimate OMA.S_mo_136061 MeasureTheory

namespace MO136061.SmallDegrees
noncomputable section

def pad (N : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ := if j≤N then a j else 0

private theorem sum_pad {N M : ℕ} (le : N≤M) (a b : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ) (zero : ∀ j, F j 0 0=0) :
    ∑ j ∈ Finset.range (M+1), F j (pad N a j) (pad N b j) =
      ∑ j ∈ Finset.range (N+1), F j (a j) (b j) := by
  have sub : Finset.range (N+1) ⊆ Finset.range (M+1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset sub (f:=fun j => F j (pad N a j) (pad N b j)) (by
    intro j _ hn
    have h : ¬j≤N := by simpa using hn
    simp [pad,h,zero])]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j≤N := by simpa using hj
  simp [pad,h]

theorem padded_ball {N M : ℕ} (le : N≤M) {a b : ℕ → ℝ} (h : Ball N a b) :
    Ball M (pad N a) (pad N b) := by
  obtain ⟨⟨a0,b0,a1,b1,even⟩,hf⟩ := h
  refine ⟨⟨by simp [pad,a0],by simp [pad,b0],by simp [pad,a1],by simp [pad,b1],?_⟩,?_⟩
  · intro j _ hp he
    by_cases hj : j≤N
    · obtain ⟨ha,hb⟩ := even j hj hp he
      simp [pad,hj,ha,hb]
    · simp [pad,hj]
  · intro t
    have eq := sum_pad le a b (fun j c d => c*Real.cos (j*t)+d*Real.sin (j*t))
      (fun _ => by simp)
    simpa only [wave,eq] using hf t

theorem padded_score {N M : ℕ} (le : N≤M) (a b : ℕ → ℝ) :
    score M (pad N a) (pad N b)=score N a b :=
  sum_pad le a b (fun j c d => weight j*(c^2+d^2)) (fun _ => by simp)

private theorem sin_coeffs_zero {a b : ℕ → ℝ} (h : Ball 8 a b)
    (ha : 0 ≤ a 3) (hb : b 3=0) (hm : 1≤score 8 a b) : ∀ j≤8, b j=0 := by
  have even := h.1.2.2.2.2
  obtain ⟨a2,b2⟩ := even 2 (by decide) (by decide) (by decide)
  obtain ⟨a4,b4⟩ := even 4 (by decide) (by decide) (by decide)
  obtain ⟨a6,b6⟩ := even 6 (by decide) (by decide) (by decide)
  obtain ⟨a8,b8⟩ := even 8 (by decide) (by decide) (by decide)
  have a0 := h.1.1
  have b0 := h.1.2.1
  have a1 := h.1.2.2.1
  have b1 := h.1.2.2.2.1
  have H := budget h
  norm_num [Finset.sum_range_succ,a0,b0,a1,b1,a2,b2,a4,b4,a6,b6,a8,b8,hb] at H
  norm_num [score,weight,Finset.sum_range_succ,a0,b0,a1,b1,a2,b2,a4,b4,a6,b6,a8,b8,hb] at hm
  have bound (t : ℝ) : poly (a 3) (a 5) (b 5) (a 7) (b 7) t ≤ 1 := by
    have z := (abs_le.mp (h.2 t)).2
    simpa [wave,Finset.sum_range_succ,a0,b0,a1,b1,a2,b2,a4,b4,a6,b6,a8,b8,hb,poly,ContactEstimate.mode] using z
  obtain ⟨_,b5,_,b7⟩ := three_frequency_rigidity ha (by linarith only [H])
    (by linarith only [hm]) bound
  intro j hj
  interval_cases j <;> assumption

theorem small_phase {N : ℕ} (hn : 3≤N) (cut : N≤8) {a b : ℕ → ℝ}
    (hf : Ball N a b) (hm : Maximal N a b) : Phased N a b := by
  obtain ⟨φ,ha,hb⟩ := orient a b
  have rot := rotated_ball hf φ
  have p := padded_ball cut rot
  have scoreBound : 1≤score 8 (pad N (cosine φ a b)) (pad N (sine φ a b)) := by
    rw [padded_score cut,rotate_score]
    exact score_ge_one hn hm
  have az : 0≤pad N (cosine φ a b) 3 := by simpa [pad,hn] using ha
  have bz : pad N (sine φ a b) 3=0 := by simpa [pad,hn] using hb
  have van := sin_coeffs_zero p az bz scoreBound
  refine ⟨φ,fun j hj => ?_⟩
  have jle : j≤N := by simpa using hj
  have z := van j (jle.trans cut)
  simpa only [pad,if_pos jle,sine,sub_eq_zero] using z

theorem symmetry_of_phases {N : ℕ} {o : ℝ × ℝ} {K : Set (ℝ × ℝ)} {a b : ℕ → ℝ}
    (hr : ∀ t, supportAt K o t=wave N a b t) (h : Phased N a b) :
    ∃ (φ : ℝ) (c : ℕ → ℝ), ∀ t, supportAt K o (φ+t)=
      ∑ j ∈ Finset.range (N+1), c j*Real.cos (j*t) := by
  obtain ⟨φ,hp⟩ := h
  refine ⟨φ,cosine φ a b,fun t => ?_⟩
  rw [hr,←rotate_wave]
  apply Finset.sum_congr rfl
  intro j hj
  simp [sine,hp j hj]

theorem symmetry_from_normalized {w : ℝ} {N : ℕ}
    (phases : 5≤N → ∀ a b, Ball N a b → Maximal N a b → Phased N a b) {K : Set (ℝ × ℝ)}
    (hw : 0<w) (hK : Admissible w N K) (min : ∀ L, Admissible w N L → volume K ≤ volume L) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ t, supportAt K o (φ+t)=
      ∑ j ∈ Finset.range (N+1), c j*Real.cos (j*t) := by
  by_cases low : N≤4
  · exact OMA.R_mo_136061_R1.symmetry_of_degree_le_four low hK
  have hn : 5≤N := by omega
  obtain ⟨o,a,b,repr,a0,b0,a1,b1,even⟩ := OMA.R_mo_136061_R1.centeredSupport hK
  have curv := OMA.R_mo_136061_R1.curvature_nonneg hK.1
    (hK.2.2.1.mono interior_subset) N o a b repr
  have hf : Feasible w N a b := ⟨a0,b0,a1,b1,even,curv⟩
  have hm := geometric_step w N hn K hw hK min o a b repr a0 b0 a1 b1 even
  exact ⟨o,symmetry_of_phases repr (restore_phase hw hf
    (phases hn _ _ (normalize hw hf) (maximal_normalized hw hf hm)))⟩

/-- Reflection symmetry of every geometric area minimizer at each cutoff N ≤ 8. -/
theorem symmetry_through_eight {w : ℝ} {N : ℕ} (cut : N≤8) {K : Set (ℝ × ℝ)}
    (hw : 0<w) (hK : Admissible w N K) (min : ∀ L, Admissible w N L → volume K ≤ volume L) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ t, supportAt K o (φ+t)=
      ∑ j ∈ Finset.range (N+1), c j*Real.cos (j*t) := by
  exact symmetry_from_normalized (fun hn _ _ hf hm => small_phase (by omega) cut hf hm) hw hK min

end
end MO136061.SmallDegrees

end

section

/-! Symmetric maximizers and the first energy comparison at every Fourier cutoff. -/

open Set Finset MO136061.Geometry MO136061.Normalized MO136061.FourierBall

namespace MO136061.SymmetricOptimizer
noncomputable section

def select (N : ℕ) (b : ℕ → ℝ) (j : ℕ) := if j≤N ∧ 3∣j then b j else 0

private theorem mask (N : ℕ) (b : ℕ → ℝ) : select N (select N b)=select N b := by
  funext j
  by_cases h : j≤N ∧ 3∣j <;> simp [select,h]

private theorem rotation_filter (j : ℕ) :
    1+2*Real.cos ((j:ℝ)*(2*Real.pi/3))=if 3∣j then 3 else 0 := by
  have split : (j:ℝ)*(2*Real.pi/3) =
      ((j%3:ℕ):ℝ)*(2*Real.pi/3)+((j/3:ℕ):ℝ)*(2*Real.pi) := by
    have h : ((j%3:ℕ):ℝ)+3*((j/3:ℕ):ℝ)=(j:ℝ) := by exact_mod_cast Nat.mod_add_div j 3
    linear_combination (2*Real.pi/3)*h.symm
  have cos1 : Real.cos (2*Real.pi/3)= -1/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]; ring
  have cos2 : Real.cos (2*(2*Real.pi/3))= -1/2 := by rw [Real.cos_two_mul,cos1]; norm_num
  rw [split,Real.cos_add_nat_mul_two_pi]
  by_cases dvd : 3∣j
  · simp [dvd,Nat.mod_eq_zero_of_dvd dvd]; norm_num
  · have ne := mt Nat.dvd_of_mod_eq_zero dvd
    have h : j%3=1 ∨ j%3=2 := by omega
    rcases h with h|h <;> norm_num [h,dvd,cos1,cos2]

private theorem projected_wave (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    wave N 0 (select N b) t =
    (wave N a b t+wave N a b (t+2*Real.pi/3)+wave N a b (t-2*Real.pi/3)-
      (wave N a b (-t)+wave N a b (-t+2*Real.pi/3)+wave N a b (-t-2*Real.pi/3)))/6 := by
  unfold wave
  simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j≤N := by simpa using hj
  simp only [Pi.zero_apply,zero_mul,zero_add,select,le,true_and,mul_add,mul_sub,mul_neg,
    Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub,Real.cos_neg,Real.sin_neg]
  have h := rotation_filter j
  by_cases d : 3∣j
  · rw [if_pos d] at h ⊢
    linear_combination -(b j*Real.sin (j*t)/3)*h
  · rw [if_neg d] at h ⊢
    linear_combination -(b j*Real.sin (j*t)/3)*h

theorem project {N : ℕ} {a b : ℕ → ℝ} (ball : Ball N a b) : Ball N 0 (select N b) := by
  obtain ⟨⟨_,b0,_,b1,even⟩,bound⟩ := ball
  refine ⟨⟨rfl,by simp [select,b0],rfl,by simp [select,b1],?_⟩,?_⟩
  · intro j hj hp he
    simp [select,(even j hj hp he).2]
  · intro t
    rw [projected_wave N a b]
    have bounds (x : ℝ) := abs_le.mp (bound x)
    apply abs_le.mpr
    constructor <;> linarith only [(bounds t).1,(bounds t).2,(bounds (t+2*Real.pi/3)).1,
      (bounds (t+2*Real.pi/3)).2,(bounds (t-2*Real.pi/3)).1,(bounds (t-2*Real.pi/3)).2,
      (bounds (-t)).1,(bounds (-t)).2,(bounds (-t+2*Real.pi/3)).1,(bounds (-t+2*Real.pi/3)).2,
      (bounds (-t-2*Real.pi/3)).1,(bounds (-t-2*Real.pi/3)).2]

private theorem coord {N : ℕ} {a b : ℕ → ℝ} (h : Ball N a b) (j : ℕ) :
    |select N b j|≤2 := by
  by_cases H : j≤N ∧ 3∣j
  · rw [select,if_pos H]
    have single := Finset.single_le_sum (f:=fun i => a i^2+b i^2)
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : j<N+1))
    have le := single.trans (budget h)
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mp (by
      rw [sq_abs]; linarith only [le,sq_nonneg (a j)])
  · simp [select,H]

private theorem cont_select (N j : ℕ) : Continuous (fun b : ℕ → ℝ => select N b j) := by
  by_cases h : j≤N ∧ 3∣j <;> simp [select,h,continuous_apply] <;> exact continuous_const

private theorem cont_wave (N : ℕ) (t : ℝ) :
    Continuous (fun b : ℕ → ℝ => wave N 0 (select N b) t) := by
  unfold wave
  apply continuous_finsetSum
  intro j _
  exact continuous_const.add ((cont_select N j).mul continuous_const)

private theorem cont_score (N : ℕ) : Continuous (fun b : ℕ → ℝ => score N 0 (select N b)) := by
  unfold score
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (continuous_const.add ((cont_select N j).pow 2))

/-- A single symmetric optimizer dominates the symmetric projections of
all admissible Fourier vectors, at any cutoff. -/
theorem exists_maximizer (N : ℕ) :
    ∃ u : ℕ → ℝ, select N u=u ∧ Ball N 0 u ∧
      ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u := by
  let box : Set (ℕ → ℝ) := Icc (fun _ => -2) (fun _ => 2)
  let domain : Set (ℕ → ℝ) := box ∩ ⋂ t : ℝ, {b | |wave N 0 (select N b) t|≤1}
  let centered : Set (ℕ → ℝ) := {b | b 0=0} ∩ ⋂ j : ℕ, ⋂ (_ : Even j), {b | b j=0}
  have closed : IsClosed centered := isClosed_eq (continuous_apply _) continuous_const |>.inter
    (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (continuous_apply j) continuous_const)
  have comp : IsCompact (domain∩centered) := (isCompact_Icc.inter_right
    (isClosed_iInter fun t => isClosed_le (cont_wave N t).abs continuous_const)).inter_right closed
  have zero : select N (0:ℕ → ℝ)=0 := by funext j; simp [select]
  have mem0 : (0:ℕ → ℝ)∈domain∩centered := by
    refine ⟨⟨⟨fun i => by norm_num, fun i => by norm_num⟩,mem_iInter.mpr (fun t => ?_)⟩,
      rfl,mem_iInter.mpr (fun j => mem_iInter.mpr (fun _ => rfl))⟩
    change |wave N 0 (select N 0) t| ≤ 1
    simp [zero,wave]
  obtain ⟨b,bmem,max⟩ := comp.exists_isMaxOn ⟨_,mem0⟩ (cont_score N).continuousOn
  have bz : b 0=0 := bmem.2.1
  have actual : Ball N 0 (select N b) := by
    refine ⟨⟨rfl,by simp [select,bz],rfl,by norm_num [select],?_⟩,?_⟩
    · intro j hj _ he
      have e : b j=0 := mem_iInter.mp (mem_iInter.mp bmem.2.2 j) he
      simp [select,e]
    · intro t
      exact mem_iInter.mp bmem.1.2 t
  refine ⟨select N b,mask N b,actual,fun a d h => ?_⟩
  have pd := project h
  have mp : select N d ∈ domain∩centered := by
    refine ⟨⟨⟨fun j => (abs_le.mp (coord h j)).1,fun j => (abs_le.mp (coord h j)).2⟩,
      mem_iInter.mpr (fun t => ?_)⟩,pd.1.2.1,mem_iInter.mpr (fun j => mem_iInter.mpr (fun he => ?_))⟩
    · change |wave N 0 (select N (select N d)) t|≤1
      rw [mask]; exact pd.2 t
    · change select N d j=0
      by_cases le : j≤N
      · by_cases z : j=0
        · subst j; exact pd.1.2.1
        · exact (pd.1.2.2.2.2 j le (Nat.pos_of_ne_zero z) he).2
      · simp [select,le]
  have m := (isMaxOn_iff.mp max) _ mp
  simpa only [mask] using m

def loss (N : ℕ) (u b : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (N+1), weight j*(u j*(u j-b j))

theorem exists_oriented (N : ℕ) :
    ∃ u : ℕ → ℝ, 0≤u 3 ∧ select N u=u ∧ Ball N 0 u ∧
      ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u := by
  obtain ⟨u,sym,fu,max⟩ := exists_maximizer N
  by_cases nonneg : 0≤u 3
  · exact ⟨u,nonneg,sym,fu,max⟩
  have sel : select N (-u) = -u := by
    funext j
    have eq := congrFun sym j
    by_cases p : j≤N ∧ 3∣j <;> simp [select,p] at eq ⊢ <;> simp [eq.symm]
  have wave_neg (t : ℝ) : wave N 0 (-u) t= -wave N 0 u t := by
    simp [wave,Finset.sum_neg_distrib]
  have b : Ball N 0 (-u) :=
    ⟨⟨rfl,by simp [fu.1.2.1],rfl,by simp [fu.1.2.2.2.1],fun j hj hp he =>
      ⟨rfl,by simp [(fu.1.2.2.2.2 j hj hp he).2]⟩⟩,fun t => by rw [wave_neg,abs_neg]; exact fu.2 t⟩
  have seq : score N 0 (-u)=score N 0 u := by simp [score]
  exact ⟨-u,by simpa using (le_of_lt (lt_of_not_ge nonneg)),sel,b,fun a d h => seq ▸ max a d h⟩

theorem nonneg_score {N : ℕ} {a b : ℕ → ℝ} (ha : a 0=0) (hb : b 0=0) :
    0≤score N a b := by
  apply Finset.sum_nonneg
  intro j _
  by_cases z : j=0
  · subst j; simp [ha,hb]
  have le : (1:ℝ)≤j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
  have w : 0≤weight j := div_nonneg (by norm_num) (by nlinarith [sq_nonneg ((j:ℝ)-1)])
  exact mul_nonneg w (by positivity)

theorem polarization (N : ℕ) (u a b : ℕ → ℝ) :
    score N a b+2*loss N u b=score N 0 u+score N a (u-b) := by
  unfold score loss
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.sub_apply,Pi.zero_apply]; ring

private theorem loss_select {N : ℕ} {u : ℕ → ℝ} (hu : select N u=u) (b : ℕ → ℝ) :
    loss N u (select N b)=loss N u b := by
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j≤N ∧ 3∣j
  · simp [select,h]
  · have zero : u j=0 := by simpa [select,h] using (congrFun hu j).symm
    simp [zero]

/-- Energy maximality and symmetric projection give both inequalities
for the contact loss used in the global comparison. -/
theorem compare {N : ℕ} {u a b : ℕ → ℝ} (su : select N u=u) (fu : Ball N 0 u)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (fq : Ball N a b) (mq : Maximal N a b) :
    0≤loss N u b ∧ 2*loss N u b≤score N a (u-b) := by
  have h := polarization N u 0 (select N b)
  rw [loss_select su] at h
  have p := project fq
  have nz : (u-select N b) 0=0 := by simp [fu.1.2.1,p.1.2.1]
  have po := nonneg_score (N:=N) (a:=0) rfl nz
  exact ⟨by linarith only [po,h,mu a b fq],by linarith only [polarization N u a b,mq _ _ fu]⟩

theorem symmetric_phase {N : ℕ} {u : ℕ → ℝ} (s : select N u=u) (fu : Ball N 0 u) :
    Phased N 0 u := by
  refine ⟨Real.pi/6,fun j hj => ?_⟩
  have le : j≤N := by simpa using hj
  by_cases z : j=0
  · subst j; simp [fu.1.2.1]
  by_cases even : Even j
  · simp [(fu.1.2.2.2.2 j le (Nat.pos_of_ne_zero z) even).2]
  by_cases dvd : 3∣j
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, j=6*k+3 := by
      obtain ⟨r,hr⟩ := dvd
      have ho := Nat.not_even_iff_odd.mp even
      obtain ⟨l,hl⟩ := ho
      exact ⟨r/2,by omega⟩
    have angle : (j:ℝ)*(Real.pi/6)=Real.pi/2+(k:ℝ)*Real.pi := by rw [hk]; push_cast; ring
    simp [angle,Real.cos_add_nat_mul_pi]
  · have zero : u j=0 := by simpa [select,dvd] using (congrFun s j).symm
    simp [zero]

end
end MO136061.SymmetricOptimizer

end

section

/-! Angular pairing with the potential and exact contact-norm identity. -/

open Polynomial Set Finset MeasureTheory MO136061.Geometry MO136061.WeightedRule
open MO136061.Quadrature MO136061.GlobalFactor MO136061.Normalized MO136061.SymmetricOptimizer

namespace MO136061.ContactMoment
noncomputable section

private def cosPoly (k : ℕ) : ℝ[X] := (Chebyshev.T ℝ k).comp (1-C 2*X)

private theorem cosPoly_eval (k : ℕ) (s : ℝ) :
    (cosPoly k).eval (Real.sin s^2)=Real.cos ((k:ℝ)*(2*s)) := by
  have angle : 1-2*Real.sin s^2=Real.cos (2*s) := by
    rw [Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq s]
  simp [cosPoly,angle,Chebyshev.T_real_cos]

private theorem cosPoly_degree (k : ℕ) : (cosPoly k).natDegree≤k := by
  have h : (1-C (2:ℝ)*X).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1)
    (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  apply natDegree_comp_le.trans
  rw [Chebyshev.natDegree_T]
  simpa using Nat.mul_le_mul_left k h

def sineQuot : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => sineQuot k+C 2*cosPoly (k+1)

theorem sineQuot_step (k : ℕ) (s : ℝ) :
    (sineQuot (k+1)).eval (Real.sin s^2)=(sineQuot k).eval (Real.sin s^2)+2*Real.cos (((k+1:ℕ):ℝ)*(2*s)) := by
  simp only [sineQuot,eval_add,eval_mul,eval_C,cosPoly_eval]

theorem sineQuot_eval (k : ℕ) (s : ℝ) :
    Real.sin s*(sineQuot k).eval (Real.sin s^2)=Real.sin ((2*(k:ℝ)+1)*s) := by
  induction k with
  | zero => simp [sineQuot]
  | succ k ih =>
    simp only [sineQuot,eval_add,eval_mul,eval_C,cosPoly_eval,mul_add,ih,Nat.cast_succ]
    have plus : (2*(k:ℝ)+2*1+1)*s=((k:ℝ)+1)*(2*s)+s := by ring
    have minus : (2*(k:ℝ)+1)*s=((k:ℝ)+1)*(2*s)-s := by ring
    rw [plus,minus,Real.sin_add,Real.sin_sub]; ring

theorem sineQuot_degree (k : ℕ) : (sineQuot k).natDegree≤k := by
  induction k with
  | zero => simp [sineQuot]
  | succ k ih =>
    simpa only [sineQuot,max_self] using natDegree_add_le_of_le (m:=k+1) (n:=k+1) (Nat.le_succ_of_le ih)
      ((natDegree_C_mul_le (2:ℝ) _).trans (cosPoly_degree (k+1)))

theorem sineQuot_exact_degree (k : ℕ) : (sineQuot k).degree=k := by
  cases k with
  | zero => simp [sineQuot]
  | succ k =>
    have xdeg : (1-C (2:ℝ)*X).natDegree=1 := by
      have h := natDegree_C_mul_X (2:ℝ) (by norm_num)
      rw [natDegree_sub_eq_right_of_natDegree_lt (by simp [h] : (1:ℝ[X]).natDegree<(C (2:ℝ)*X).natDegree),h]
    have deg : (C 2*cosPoly (k+1)).natDegree=k+1 := by
      rw [natDegree_C_mul (by norm_num : (2:ℝ)≠0),cosPoly,natDegree_comp,Chebyshev.natDegree_T,xdeg]
      simp only [Nat.mul_one]; rfl
    have h : (sineQuot (k+1)).natDegree=k+1 := by
      rw [sineQuot,natDegree_add_eq_right_of_natDegree_lt (by rw [deg]; exact Nat.lt_succ_of_le (sineQuot_degree k)),deg]
    have ne : sineQuot (k+1)≠0 := by intro z; rw [z,natDegree_zero] at h; omega
    rw [degree_eq_natDegree ne,h]

theorem sineQuot_bound (k : ℕ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |(sineQuot k).eval x|≤2*(k:ℝ)+1 := by
  have yx : Real.sin (3*liftNode x)^2=x := lift_eval hx
  induction k with
  | zero => simp [sineQuot]
  | succ k ih =>
    rw [sineQuot,eval_add,eval_mul,eval_C]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),←yx,cosPoly_eval,yx]
    have hc := abs_le.mpr ⟨Real.neg_one_le_cos ((↑(k+1:ℕ):ℝ)*(2*(3*liftNode x))),Real.cos_le_one _⟩
    push_cast; push_cast at hc; linarith only [ih,hc]

def modeQuot (j : ℕ) : ℝ[X] := if j%6=3 then sineQuot (j/6) else 0

private theorem mode_average (t : ℝ) (j : ℕ) :
    average t (sn 3*sn (j:ℤ))=y t*(modeQuot j).eval (y t) := by
  rw [sin_sin]
  by_cases h : j%6=3
  · have dm : (6:ℤ)∣3-(j:ℤ) := by omega
    have dp : (6:ℤ)∣3+(j:ℤ) := by omega
    simp only [moment,if_pos dm,if_pos dp,modeQuot,if_pos h,Int.cast_sub,Int.cast_add,
      Int.cast_ofNat,Int.cast_natCast,sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    have idx : j=6*(j/6)+3 := by omega
    have ja : (j:ℝ)*t=(2*((j/6:ℕ):ℝ)+1)*(3*t) := by
      have hh := congrArg (Nat.cast (R:=ℝ)) idx
      push_cast at hh; linear_combination t*hh
    rw [ja,←sineQuot_eval]; unfold y; ring
  · have dm : ¬(6:ℤ)∣3-(j:ℤ) := by omega
    have dp : ¬(6:ℤ)∣3+(j:ℤ) := by omega
    simp [moment,dm,dp,modeQuot,h]

def polynomial (N : ℕ) (b : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (N+1), C (b j)*modeQuot j

theorem degree {N m : ℕ} (cut : N≤6*m+2) (b : ℕ → ℝ) :
    (polynomial N b).natDegree≤m-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have le : j≤N := by simpa using hj
  apply (natDegree_C_mul_le _ _).trans
  by_cases h : j%6=3
  · rw [modeQuot,if_pos h]; exact (sineQuot_degree _).trans (by omega)
  · simp [modeQuot,h]

theorem average_pair (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    average t (sn 3*wave N a b)=y t*(polynomial N b).eval (y t) := by
  have expand : sn 3*wave N a b=∑ j ∈ range (N+1),
      (a j • (sn 3*cs (j:ℤ))+b j • (sn 3*sn (j:ℤ))) := by
    funext s
    simp only [Pi.mul_apply,wave,Finset.mul_sum,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,cs,sn,Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro j _; ring
  rw [expand,map_sum]
  simp only [map_add,map_smul,sin_cos,mode_average,smul_eq_mul,mul_zero,zero_add,polynomial,
    eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _; ring

theorem supported {N : ℕ} {u : ℕ → ℝ} (sym : select N u=u) (hu : Normalized.Ball N 0 u) :
    ∀ j≤N, j%6≠3 → u j=0 := by
  intro j le h
  by_cases dvd : 3∣j
  · by_cases z : j=0
    · subst j; exact hu.1.2.1
    · exact (hu.1.2.2.2.2 j le (Nat.pos_of_ne_zero z) (by rw [Nat.even_iff]; omega)).2
  · simpa [select,dvd] using (congrFun sym j).symm

theorem sine_wave {N : ℕ} {u : ℕ → ℝ} (support : ∀ j≤N, j%6≠3 → u j=0) (t : ℝ) :
    wave N 0 u t=Real.sin (3*t)*(polynomial N u).eval (y t) := by
  simp only [wave,Pi.zero_apply,zero_mul,zero_add,polynomial,eval_finsetSum,eval_mul,eval_C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j≤N := by simpa using hj
  by_cases h : j%6=3
  · have h' : (j:ℝ)*t=(2*((j/6:ℕ):ℝ)+1)*(3*t) := by
      have e : j=6*(j/6)+3 := by omega
      have z := congrArg (Nat.cast (R:=ℝ)) e
      push_cast at z; linear_combination t*z
    rw [modeQuot,if_pos h,h',←sineQuot_eval]; unfold y; ring
  · simp [support j le h,modeQuot,h]

private theorem wave_cont (N : ℕ) (a b : ℕ → ℝ) : Continuous (wave N a b) :=
  continuous_iff_continuousAt.mpr (fun t => (wave_deriv N a b t).continuousAt)

private theorem wave_per (N : ℕ) (a b : ℕ → ℝ) : Function.Periodic (wave N a b) (2*Real.pi) := by
  intro t; simp only [wave,mul_add,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

theorem pairing (N : ℕ) (a b : ℕ → ℝ) (τ : ℝ[X]) :
    (∫ t in 0..2*Real.pi, τ.eval (y t)*(Real.sin (3*t)*wave N a b t))/Real.pi =
      functional τ (polynomial N b) := by
  let f := sn 3*wave N a b
  have scont : Continuous (sn 3) := by unfold sn; fun_prop
  have sper : Function.Periodic (sn 3) (2*Real.pi) := by
    intro t
    change Real.sin (3*(t+2*Real.pi))=Real.sin (3*t)
    rw [mul_add]; exact Real.sin_add_nat_mul_two_pi (3*t) 3
  have e := integral_average_of_invariant (fun t => τ.eval (y t)) f
    (τ.continuous.comp cy) (scont.mul (wave_cont N a b))
    (fun t k => congrArg τ.eval (yd t k)) (fun t => congrArg τ.eval (yneg t)) (sper.mul (wave_per N a b))
  change (∫ t in 0..2*Real.pi, τ.eval (y t)*f t)/Real.pi=_
  rw [←e]
  change (∫ t in 0..2*Real.pi, τ.eval (y t)*average t (sn 3*wave N a b))/Real.pi=_
  simp_rw [average_pair]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _; unfold density; ring

theorem polarized_integral (N : ℕ) (a b c d : ℕ → ℝ)
    (ha : a 0=0) (hb : b 0=0) (hc : c 0=0) (hd : d 0=0) :
    (∫ t in 0..2*Real.pi, wave N a b t*wave N c d t) =
      Real.pi*(∑ j ∈ range (N+1), (a j*c j+b j*d j)) := by
  let f := wave N a b
  let g := wave N c d
  have sum_eq (t : ℝ) : wave N (a+c) (b+d) t=f t+g t := by
    simp only [wave,f,g,Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _; ring
  have h := FourierEnergy.parseval N (a+c) (b+d) (by simp [ha,hc]) (by simp [hb,hd])
  simp_rw [sum_eq,show ∀ t, (f t+g t)^2=f t^2+g t^2+2*(f t*g t) by intro t; ring] at h
  have cf : Continuous f := wave_cont _ _ _
  have cg : Continuous g := wave_cont _ _ _
  rw [intervalIntegral.integral_add (f:=fun t => f t^2+g t^2) (g:=fun t => 2*(f t*g t))
        (((cf.pow 2).add (cg.pow 2)).intervalIntegrable _ _)
        ((continuous_const.mul (cf.mul cg)).intervalIntegrable _ _),
      intervalIntegral.integral_add (f:=fun t => f t^2) (g:=fun t => g t^2)
        ((cf.pow 2).intervalIntegrable _ _) ((cg.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,FourierEnergy.parseval N a b ha hb,FourierEnergy.parseval N c d hc hd] at h
  have sum : (∑ j ∈ range (N+1), ((a+c) j^2+(b+d) j^2)) =
      (∑ j ∈ range (N+1), (a j^2+b j^2))+(∑ j ∈ range (N+1), (c j^2+d j^2))+
      2*(∑ j ∈ range (N+1), (a j*c j+b j*d j)) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _; simp only [Pi.add_apply]; ring
  rw [sum] at h
  change (∫ t in 0..2*Real.pi, f t*g t)=_
  linarith only [h]

def potential (N : ℕ) (u : ℕ → ℝ) := polynomial N (fun j => weight j*u j)

/-- Exact polynomial pairing for the first variation, including competitors
with arbitrary nonsymmetric Fourier coefficients. -/
theorem loss_pair {N : ℕ} {u : ℕ → ℝ} (sym : select N u=u) (fu : Ball N 0 u)
    (a b : ℕ → ℝ) (fz : a 0=0) (sz : b 0=0) :
    loss N u b = functional (potential N u) (polynomial N (u-b)) := by
  let C := fun j => weight j*u j
  have tr : ∀ t, wave N 0 C t=Real.sin (3*t)*(potential N u).eval (y t) :=
    sine_wave (fun j hj hr => by simp [C,supported sym fu j hj hr])
  have h := polarized_integral N 0 C (-a) (u-b) rfl (by simp [C,fu.1.2.1]) (by simp [fz]) (by simp [fu.1.2.1,sz])
  change (∫ t in 0..2*Real.pi, wave N 0 C t*wave N (-a) (u-b) t)=_ at h
  have e : (∑ j ∈ range (N+1), ((0:ℕ → ℝ) j*(-a) j+C j*(u-b) j))=loss N u b := by
    apply Finset.sum_congr rfl
    intro j _; simp [C,mul_assoc]
  rw [e] at h
  rw [←pairing N (-a) (u-b)]
  apply (eq_div_iff Real.pi_ne_zero).mpr
  rw [mul_comm,←h]
  apply intervalIntegral.integral_congr
  intro t _; dsimp only; rw [tr]; ring

/-- Exact identity (4). Orthogonality is only needed for the first
variation. The full, possibly asymmetric polynomial enters the contact
equations at each angle above each node. -/
theorem contact_norm {m N : ℕ} (hm : 1≤m) (cut : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (a b : ℕ → ℝ) (ha : a 0=0) (hb : b 0=0)
    (s : Finset ℝ) (w : ℝ → ℝ) (inside : ∀ x∈s, x∈Ioc (0:ℝ) 1)
    (rule : ∀ p : ℝ[X], p.natDegree≤m-1 →
      functional (potential N u) p=∑ x ∈ s, w x*p.eval x)
    (B : ℂ[X]) (size : B.natDegree≤3*m-1)
    (contacts : ∀ t, y t ∈ s →
      wave N (-a) (u-b) t = Real.sin (3*t)*‖band (3*m-1) B t‖^2) :
    (∫ t in 0..2*Real.pi, density (potential N u) t*‖band (3*m-1) B t‖^2)/Real.pi=loss N u b := by
  rw [quotient_norm hm _ s w (fun x hx => Ioc_subset_Icc_self (inside x hx)) rule B size,
    loss_pair sym fu a b ha hb,rule _ (degree cut _)]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  let t := liftNode x
  let v := wave N (-a) (u-b)
  let h := fun z => ‖band (3*m-1) B z‖^2
  have yt : y t=x := lift_eval (Ioc_subset_Icc_self (inside x hx))
  have local_eq (z : ℝ) (hz : y z=x) : (sn 3*v) z=x*h z := by
    change Real.sin (3*z)*wave N (-a) (u-b) z=x*h z
    rw [contacts z (hz ▸ hx)]
    change Real.sin (3*z)*(Real.sin (3*z)*h z)=x*h z
    rw [←mul_assoc,←pow_two,←hz]; rfl
  have eq : average t (sn 3*v)=x*average t h := by
    change (∑ k ∈ range 6, ((sn 3*v) (t+shift k)+(sn 3*v) (-t+shift k)))/12 =
      x*((∑ k ∈ range 6, (h (t+shift k)+h (-t+shift k)))/12)
    simp only [local_eq _ ((yd _ _).trans yt),local_eq _ ((yd _ _).trans ((yneg t).trans yt)),
      ←mul_add,←Finset.mul_sum]
    ring
  change average t h=_
  apply mul_left_cancel₀ (inside x hx).1.ne'
  rw [←eq,average_pair,yt]

theorem norm_bound {τ : ℝ[X]} {d c : ℝ} (positive : 0<c)
    (lower : ∀ x∈Icc (0:ℝ) 1, c≤τ.eval x) (k : ℕ) (B : ℂ[X])
    (exactness : (∫ t in 0..2*Real.pi, density τ t*‖band k B t‖^2)/Real.pi=d) :
    (∫ t in 0..2*Real.pi, y t*‖band k B t‖^2)/Real.pi ≤ d/c := by
  let h := fun t => ‖band k B t‖^2
  have hc : Continuous h := (continuous_band k B).norm.pow 2
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => c*(y t*h t)) (g:=fun t => density τ t*h t)
    ((continuous_const.mul (cy.mul hc)).intervalIntegrable _ _)
    ((cy.mul (τ.continuous.comp cy) |>.mul hc).intervalIntegrable _ _)
    (fun t _ => by
      dsimp only [density]
      rw [mul_left_comm c,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (lower _ (yr t))
        (show 0≤h t from sq_nonneg _)) (yr t).1)
  rw [intervalIntegral.integral_const_mul] at cmp
  apply (le_div_iff₀ positive).mpr
  rw [←exactness,div_mul_eq_mul_div,mul_comm]
  exact div_le_div_of_nonneg_right cmp Real.pi_pos.le

end
end MO136061.ContactMoment

end

section

/-! Finite Fourier projection estimates for the square-wave deficit. -/

open Set Finset MeasureTheory MO136061.Geometry MO136061.Quadrature MO136061.ContactMoment

namespace MO136061.FourierDeficit
noncomputable section

def mean (f : ℝ → ℝ) := (∫ t in 0..2*Real.pi, f t)/Real.pi
def cosine (f : ℝ → ℝ) (j : ℕ) := mean (fun t => f t*Real.cos (j*t))
def sine (f : ℝ → ℝ) (j : ℕ) := mean (fun t => f t*Real.sin (j*t))
def noConstant (a : ℕ → ℝ) (j : ℕ) := if j=0 then 0 else a j
def square (t : ℝ) : ℝ := if 0≤Real.sin (3*t) then 1 else -1
def deficit (q : ℝ → ℝ) := mean (fun t => |Real.sin (3*t)| * |square t-q t|)

theorem square_abs (t : ℝ) : |square t|=1 := by unfold square; split_ifs <;> norm_num
theorem square_meas : Measurable square := by
  unfold square
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const

theorem bounded_integrable {f : ℝ → ℝ} (fm : Measurable f) {c : ℝ} (bound : ∀ t, |f t|≤c) :
    IntervalIntegrable f volume 0 (2*Real.pi) := by
  rw [intervalIntegrable_iff,uIoc_of_le (by positivity : (0:ℝ)≤2*Real.pi)]
  have ci : IntegrableOn (fun _ : ℝ => c) (Ioc 0 (2*Real.pi)) volume :=
    integrableOn_const (hs:=measure_Ioc_lt_top.ne)
  apply ci.mono' fm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by simpa using bound t)

theorem continuous_wave (N : ℕ) (a b : ℕ → ℝ) : Continuous (wave N a b) :=
  continuous_iff_continuousAt.mpr fun t => (wave_deriv N a b t).continuousAt

theorem difference_bound {q : ℝ → ℝ} (qbound : ∀ t, |q t|≤1) (t : ℝ) : |square t-q t|≤2 := by
  calc
    _ ≤ |square t|+|q t| := abs_sub _ _
    _ ≤ _ := by rw [square_abs]; linarith only [qbound t]

theorem mean_wave (N : ℕ) {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (a b : ℕ → ℝ) : mean (fun t => f t*wave N a b t) =
      ∑ j ∈ range (N+1), (a j*cosine f j+b j*sine f j) := by
  let c := fun (j : ℕ) (t : ℝ) => f t*Real.cos (j*t)
  let s := fun (j : ℕ) (t : ℝ) => f t*Real.sin (j*t)
  have ci (j : ℕ) : IntervalIntegrable (c j) volume 0 (2*Real.pi) := fi.mul_continuousOn (by fun_prop)
  have si (j : ℕ) : IntervalIntegrable (s j) volume 0 (2*Real.pi) := fi.mul_continuousOn (by fun_prop)
  have exp (t : ℝ) : f t*wave N a b t=∑ j ∈ range (N+1), (a j*c j t+b j*s j t) := by
    simp only [wave,Finset.mul_sum,c,s]
    apply Finset.sum_congr rfl; intro j _; ring
  unfold mean
  simp_rw [exp]
  rw [intervalIntegral.integral_finsetSum (f:=fun (j : ℕ) t => a j*c j t+b j*s j t)
    (fun j _ => ((ci j).const_mul _).add ((si j).const_mul _)),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_add (f:=fun t => a j*c j t) (g:=fun t => b j*s j t)
    ((ci j).const_mul _) ((si j).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold cosine sine mean; dsimp only [c,s]; ring

theorem bessel (N : ℕ) {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (fs : IntervalIntegrable (fun t => f t^2) volume 0 (2*Real.pi)) :
    (∑ j ∈ range (N+1), ((noConstant (cosine f) j)^2+(noConstant (sine f) j)^2))≤mean (fun t => f t^2) := by
  let a := noConstant (cosine f)
  let b := noConstant (sine f)
  let g := wave N a b
  let total := ∑ j ∈ range (N+1), (a j^2+b j^2)
  have cc := continuous_wave N a b
  have inner := mean_wave N fi a b
  have same : (∑ j ∈ range (N+1), (a j*cosine f j+b j*sine f j))=total := by
    apply Finset.sum_congr rfl
    intro j _; by_cases z : j=0 <;> simp [a,b,noConstant,z,pow_two]
  rw [same] at inner
  have pg := FourierEnergy.parseval N a b (by simp [a,noConstant]) (by simp [b,noConstant])
  change (∫ t in 0..2*Real.pi, g t^2)=Real.pi*total at pg
  have ig := (div_eq_iff Real.pi_ne_zero).mp inner
  have comp (t : ℝ) : 2*(f t*g t)≤f t^2+g t^2 := by nlinarith only [sq_nonneg (f t-g t)]
  have p := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => 2*(f t*g t)) (g:=fun t => f t^2+g t^2) ((fi.mul_continuousOn cc.continuousOn).const_mul 2)
    (fs.add ((cc.pow 2).intervalIntegrable _ _)) comp
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f:=fun t => f t^2) (g:=fun t => g t^2)
    fs ((cc.pow 2).intervalIntegrable _ _),pg] at p
  change (∫ t in 0..2*Real.pi, f t*g t)=total*Real.pi at ig
  change total≤_/Real.pi
  apply (le_div_iff₀ Real.pi_pos).mpr
  linarith only [ig,p]

theorem square_budget (N : ℕ) {q : ℝ → ℝ} (cq : Continuous q) (bound : ∀ t, |q t|≤1) :
    let f := square-q
    (∑ j ∈ range (N+1), ((noConstant (cosine f) j)^2+(noConstant (sine f) j)^2))≤
      2*mean (fun t => |f t|) := by
  let f := square-q
  have fm : Measurable f := square_meas.sub cq.measurable
  have fb (t : ℝ) : |f t|≤2 := difference_bound bound t
  have fs (t : ℝ) : |f t^2|≤4 := by
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (fb t) 2).trans_eq (by norm_num)
  have i := bounded_integrable (fm.pow_const 2) fs
  have fab : Measurable (fun t => |f t|) := continuous_abs.measurable.comp fm
  have ab := bounded_integrable fab (fun t => (abs_abs _).le.trans (fb t))
  apply (bessel N (bounded_integrable fm fb) i).trans
  have cmp := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi) i (ab.const_mul 2)
    (fun t => by rw [←sq_abs (f t),pow_two]; exact mul_le_mul_of_nonneg_right (fb t) (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul] at cmp
  unfold mean; rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right cmp Real.pi_pos.le

end
end MO136061.FourierDeficit

end

section

/-! The sharp square-root budget for the Fourier error from the square wave. -/

open Set MeasureTheory MO136061.FourierDeficit

namespace MO136061.SquareMass
noncomputable section

theorem fold (g : ℝ → ℝ) (cg : Continuous g) :
    (∫ t in 0..2*Real.pi, g |Real.sin (3*t)|)=4*(∫ t in 0..Real.pi/2, g (Real.sin t)) := by
  let f := fun t => g |Real.sin t|
  have cf : Continuous f := cg.comp Real.continuous_sin.abs
  have per : Function.Periodic f Real.pi := by intro t; simp [f,Real.sin_add_pi]
  have periods := per.intervalIntegral_add_zsmul_eq 6 0 (cf.intervalIntegrable)
  norm_num only [zero_add,zsmul_eq_mul,Int.cast_ofNat] at periods
  have reflect : (∫ t in Real.pi/2..Real.pi, f t)=(∫ t in 0..Real.pi/2, f t) := by
    have eq (t : ℝ) : f (Real.pi-t)=f t := by simp [f]
    have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) f Real.pi
    simp only [sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring,eq] at h
    exact h.symm
  have halves := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 (Real.pi/2))
    (cf.intervalIntegrable (Real.pi/2) Real.pi)
  rw [reflect] at halves
  have first : (∫ t in 0..Real.pi/2, f t)=∫ t in 0..Real.pi/2, g (Real.sin t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    exact congrArg g (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])))
  change (∫ t in 0..2*Real.pi, f (3*t))=_
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (3:ℝ)≠0)]
  simp only [mul_zero,show 3*(2*Real.pi)=6*Real.pi by ring,smul_eq_mul,periods,←halves,first]
  ring

theorem sine_mass : mean (fun t => |Real.sin (3*t)|)=4/Real.pi := by
  have d : (∫ t in 0..Real.pi/2, Real.sin t)=1 := by simp [integral_sin]
  have h := fold (fun x => x) continuous_id
  simp only [d,mul_one] at h
  exact congrArg (·/Real.pi) h

private theorem tent {B T : ℝ} (bp : 0<B) (bt : B≤T) :
    (∫ t in 0..T, max (1-t/B) 0)=B/2 := by
  let f := fun t => max (1-t/B) 0
  have cf : Continuous f := by dsimp [f]; fun_prop
  have left : (∫ t in 0..B, f t)=B/2 := by
    have form : (∫ t in 0..B, f t)=∫ t in 0..B, (1-t/B) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le bp.le] at ht
      exact max_eq_left (sub_nonneg.mpr ((div_le_one bp).mpr ht.2))
    rw [form,intervalIntegral.integral_sub (f:=fun _ => (1:ℝ)) (g:=fun t => t/B)
      (continuous_const.intervalIntegrable _ _) ((continuous_id.div_const B).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_div,integral_id]
    simp only [smul_eq_mul,mul_one,sub_zero,zero_pow (by decide : 2≠0)]
    field_simp; ring
  have right : (∫ t in B..T, f t)=0 := by
    conv_rhs => rw [←intervalIntegral.integral_zero (a:=B) (b:=T) (E:=ℝ) (μ:=volume)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le bt] at ht
    exact max_eq_right (sub_nonpos.mpr ((one_le_div bp).mpr ht.1))
  rw [←intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 B) (cf.intervalIntegrable B T),left,right,add_zero]

theorem sublevel {h : ℝ} (hp : 0<h) (small : h≤1) :
    mean (fun t => max (1-|Real.sin (3*t)|/h) 0)≤h := by
  let B := h*(Real.pi/2)
  have bp : 0<B := mul_pos hp (by positivity)
  have bt : B≤Real.pi/2 := mul_le_of_le_one_left (by positivity) small
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) (by positivity : (0:ℝ)≤Real.pi/2)
    (f:=fun t => max (1-Real.sin t/h) 0) (g:=fun t => max (1-t/B) 0)
    (((continuous_const.sub (Real.continuous_sin.div_const h)).max continuous_const).intervalIntegrable _ _)
    (((continuous_const.sub (continuous_id.div_const B)).max continuous_const).intervalIntegrable _ _)
    (fun t ht => by
      apply max_le_max_right _ (sub_le_sub_left _ _)
      have lo := div_le_div_of_nonneg_right (Real.mul_le_sin ht.1 ht.2) hp.le
      calc
        t/B = (2/Real.pi*t)/h := by dsimp [B]; field_simp
        _ ≤ _ := lo)
  rw [tent bp bt] at cmp
  unfold mean
  rw [fold (fun z => max (1-z/h) 0) ((continuous_const.sub (continuous_id.div_const h)).max continuous_const)]
  apply (div_le_iff₀ Real.pi_pos).mpr
  dsimp only [B] at cmp; linarith only [cmp]

theorem weighted_identity {q : ℝ → ℝ} (bound : ∀ t, |q t|≤1) (t : ℝ) :
    |Real.sin (3*t)| * |square t-q t|=|Real.sin (3*t)|-Real.sin (3*t)*q t := by
  unfold square
  by_cases p : 0≤Real.sin (3*t)
  · rw [if_pos p,abs_of_nonneg p,abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (bound t)).2)]; ring
  · rw [if_neg p,abs_of_neg (lt_of_not_ge p),abs_of_nonpos (by linarith only [(abs_le.mp (bound t)).1] : -1-q t≤0)]
    ring

theorem value {q : ℝ → ℝ} (cq : Continuous q) (bound : ∀ t, |q t|≤1) :
    deficit q=4/Real.pi-sine q 3 := by
  unfold deficit
  simp_rw [weighted_identity bound]
  unfold mean sine
  rw [intervalIntegral.integral_sub (f:=fun t => |Real.sin (3*t)|) (g:=fun t => Real.sin (3*t)*q t)
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.intervalIntegrable _ _)
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul cq).intervalIntegrable _ _),sub_div]
  change mean (fun t => |Real.sin (3*t)|)-(_/Real.pi)=_
  rw [sine_mass]
  congr 2
  apply intervalIntegral.integral_congr
  intro t _; dsimp; ring

theorem square_root {q : ℝ → ℝ} (cq : Continuous q) (bound : ∀ t, |q t|≤1)
    (positive : 0<deficit q) (small : deficit q≤2) :
    mean (fun t => |square t-q t|)≤Real.sqrt (8*deficit q) := by
  let F := fun t => |square t-q t|
  let x := fun t => |Real.sin (3*t)|
  let h := Real.sqrt (deficit q/2)
  have hp : 0<h := Real.sqrt_pos.mpr (by linarith)
  have hs : h^2=deficit q/2 := Real.sq_sqrt (by linarith)
  have h1 : h≤1 := by nlinarith only [hs,small,hp,sq_nonneg (h-1)]
  let g := fun t => max (1-x t/h) 0
  have cx : Continuous x := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs
  have cg : Continuous g := (continuous_const.sub (cx.div_const h)).max continuous_const
  have fm : Measurable F := continuous_abs.measurable.comp (square_meas.sub cq.measurable)
  have fi := bounded_integrable fm (fun t => (abs_abs _).le.trans (difference_bound bound t))
  have fpos (t : ℝ) : 0≤F t := abs_nonneg _
  have each (t : ℝ) : F t≤(1/h)*(x t*F t)+2*g t := by
    have b := difference_bound bound t
    change F t≤2 at b
    let u := 1-x t/h
    have e : F t-(1/h)*(x t*F t) = u*F t := by dsimp [u]; ring
    change F t≤(1/h)*(x t*F t)+2*max u 0
    have m := mul_le_mul (le_max_left u 0) b (fpos t) (le_max_right u 0)
    linarith only [e,m]
  have xfi := fi.continuousOn_mul cx.continuousOn
  have p := intervalIntegral.integral_mono (μ:=volume) (f:=F) (g:=fun t => (1/h)*(x t*F t)+2*g t)
    (by positivity : (0:ℝ)≤2*Real.pi) fi
    ((xfi.const_mul (1/h)).add ((continuous_const.mul cg).intervalIntegrable _ _)) each
  rw [intervalIntegral.integral_add (f:=fun t => (1/h)*(x t*F t)) (g:=fun t => 2*g t)
    (xfi.const_mul (1/h)) ((continuous_const.mul cg).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at p
  have mass : mean F≤(1/h)*deficit q+2*mean g := by
    have v := div_le_div_of_nonneg_right p Real.pi_pos.le
    unfold mean deficit; unfold mean
    simpa only [add_div,mul_div_assoc] using v
  have gh : mean g≤h := sublevel hp h1
  have dh : (1/h)*deficit q=2*h := by field_simp; linarith only [hs]
  have sq : 8*deficit q=(4*h)^2 := by nlinarith only [hs]
  rw [sq,Real.sqrt_sq (by positivity)]
  change mean F≤4*h
  rw [dh] at mass; linarith only [mass,gh]

end
end MO136061.SquareMass

end

section

/-! A polynomial minorant of the inverse square root at positive nodes.
The change of variables v=tan²(t) puts the Stieltjes integral on a compact
interval. Repeated nodes produce the Hermite interpolant. -/

open Set Polynomial MeasureTheory

namespace MO136061.Stieltjes
noncomputable section

def mean (f : ℝ → ℝ) : ℝ := (2/Real.pi)*(∫ t in 0..Real.pi/2, f t)
def den (x t : ℝ) := x*Real.cos t^2+Real.sin t^2
def scale (r t : ℝ) := Real.cos t^2+Real.sin t^2/r
def remainder (f : ℝ → ℝ) (x : ℝ) := mean (fun t => f t/den x t)
def factor (r : ℝ) : ℝ[X] := 1-C (1/r)*X
def nodes : List ℝ → ℝ[X]
  | [] => 1
  | r::rs => factor r*nodes rs
def kernel : List ℝ → ℝ → ℝ
  | [], _ => 1
  | r::rs, t => (Real.cos t^2/scale r t)*kernel rs t
def interpolant : List ℝ → (ℝ → ℝ) → ℝ[X]
  | [], _ => 0
  | r::rs, f => C (mean (fun t => f t/(r*scale r t)))+
      factor r*interpolant rs (fun t => f t*(Real.cos t^2/scale r t))

private theorem den_pos {x : ℝ} (hx : 0<x) (t : ℝ) : 0<den x t := by
  by_cases z : Real.cos t=0
  · have tr := Real.sin_sq_add_cos_sq t
    simp [den,z] at tr ⊢
    rcases tr with h|h <;> norm_num [h]
  · exact add_pos_of_pos_of_nonneg (mul_pos hx (sq_pos_of_ne_zero z)) (sq_nonneg _)

private theorem scale_pos {r : ℝ} (hr : 0<r) (t : ℝ) : 0<scale r t := by
  have e : scale r t=den r t/r := by unfold scale den; field_simp
  rw [e]; exact div_pos (den_pos hr t) hr

private theorem cscale (r : ℝ) : Continuous (scale r) := by unfold scale; fun_prop
private theorem cden (x : ℝ) : Continuous (den x) := by unfold den; fun_prop

theorem kernel_cont (rs : List ℝ) (p : ∀ r∈rs, 0<r) : Continuous (kernel rs) := by
  induction rs with
  | nil => exact continuous_const
  | cons r rs ih =>
    have hr := p r (by simp)
    exact (((Real.continuous_cos.pow 2).div (cscale r) (fun t => (scale_pos hr t).ne')).mul
      (ih (fun x hx => p x (List.mem_cons_of_mem _ hx))))

theorem kernel_bounds (rs : List ℝ) (p : ∀ r∈rs, 0<r) (t : ℝ) :
    0≤kernel rs t ∧ kernel rs t≤1 := by
  induction rs with
  | nil => simp [kernel]
  | cons r rs ih =>
    have hr := p r (by simp)
    have bs := ih (fun x hx => p x (List.mem_cons_of_mem _ hx))
    have lo := div_nonneg (sq_nonneg (Real.cos t)) (scale_pos hr t).le
    have hi : Real.cos t^2/scale r t≤1 := by
      apply (div_le_one (scale_pos hr t)).mpr
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hr.le)
    exact ⟨mul_nonneg lo bs.1,mul_le_one₀ hi bs.1 bs.2⟩

theorem degree (rs : List ℝ) (f : ℝ → ℝ) :
    (interpolant rs f).natDegree≤rs.length-1 := by
  induction rs generalizing f with
  | nil => simp [interpolant]
  | cons r rs ih =>
    cases rs with
    | nil => simp [interpolant]
    | cons a rs =>
      have fd : (factor r).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1)
        (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
      change (C _+factor r*interpolant (a::rs) _).natDegree≤rs.length+1
      apply (natDegree_add_le _ _).trans
      apply max_le (by simp)
      apply (natDegree_mul_le).trans
      have h := ih (fun t => f t*(Real.cos t^2/scale r t))
      simp only [List.length_cons,Nat.add_sub_cancel] at h
      exact (Nat.add_le_add fd h).trans (by omega)

private theorem mean_mono {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (h : ∀ t, f t≤g t) :
    mean f≤mean g := by
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono (by positivity : (0:ℝ)≤Real.pi/2)
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _) h) (by positivity)

private theorem rec_integral (f : ℝ → ℝ) (cf : Continuous f) {r x : ℝ} (hr : 0<r) (hx : 0<x) :
    remainder f x=mean (fun t => f t/(r*scale r t))+
      (factor r).eval x*remainder (fun t => f t*(Real.cos t^2/scale r t)) x := by
  let a := fun t => f t/(r*scale r t)
  let b := fun t => (f t*(Real.cos t^2/scale r t))/den x t
  have ca : Continuous a := cf.div (continuous_const.mul (cscale r)) (fun t => (mul_pos hr (scale_pos hr t)).ne')
  have cb : Continuous b := (cf.mul ((Real.continuous_cos.pow 2).div (cscale r) (fun t =>
    (scale_pos hr t).ne'))).div (cden x) (fun t => (den_pos hx t).ne')
  have eq (t : ℝ) : f t/den x t = a t+(factor r).eval x*b t := by
    dsimp only [a,b]
    simp only [factor,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    field_simp [hr.ne',(scale_pos hr t).ne',(den_pos hx t).ne']
    unfold den scale
    field_simp
    <;> ring
  unfold remainder mean
  simp_rw [eq]
  rw [intervalIntegral.integral_add (f:=a) (g:=fun t => (factor r).eval x*b t)
    (ca.intervalIntegrable _ _) ((continuous_const.mul cb).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  change _=(2/Real.pi)*(∫ t in 0..Real.pi/2, a t)+_*((2/Real.pi)*(∫ t in 0..Real.pi/2, b t))
  ring

theorem representation (rs : List ℝ) (p : ∀ r∈rs, 0<r) (f : ℝ → ℝ) (cf : Continuous f)
    {x : ℝ} (hx : 0<x) : remainder f x=(interpolant rs f).eval x+
      (nodes rs).eval x*remainder (fun t => f t*kernel rs t) x := by
  induction rs generalizing f with
  | nil => simp [interpolant,nodes,kernel]
  | cons r rs ih =>
    have hr := p r (by simp)
    let g := fun t => f t*(Real.cos t^2/scale r t)
    have cg : Continuous g := cf.mul ((Real.continuous_cos.pow 2).div (cscale r) (fun t => (scale_pos hr t).ne'))
    have step := ih (fun y hy => p y (List.mem_cons_of_mem _ hy)) g cg
    have e := rec_integral f cf hr hx
    change remainder f x=_+(factor r).eval x*remainder g x at e
    rw [e,step]
    simp only [interpolant,nodes,kernel,eval_add,eval_C,eval_mul,g,mul_assoc]
    ring

private theorem base_integral {a : ℝ} (ha : 0<a) :
    (∫ t in 0..Real.pi/2, a/den (a^2) t)=Real.pi/2 := by
  let s := Real.sin
  let c := Real.cos
  let F := fun t => Real.arctan ((s t-a*c t)/(s t+a*c t))
  have der (t : ℝ) (ht : t∈uIcc 0 (Real.pi/2)) : HasDerivAt F (a/den (a^2) t) t := by
    rw [uIcc_of_le (by positivity : (0:ℝ)≤Real.pi/2)] at ht
    have ps : 0≤s t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
    have pc : 0≤c t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
    have tr : s t^2+c t^2=1 := Real.sin_sq_add_cos_sq t
    have add : 0<s t+a*c t := by
      by_cases z : c t=0
      · rw [z,mul_zero,add_zero]; rw [z] at tr; nlinarith
      · exact add_pos_of_nonneg_of_pos ps (mul_pos ha (lt_of_le_of_ne pc (Ne.symm z)))
    have ds : HasDerivAt s (c t) t := Real.hasDerivAt_sin _
    have dc : HasDerivAt (fun z => a*c z) (a*(-s t)) t := (Real.hasDerivAt_cos _).const_mul a
    have d := (Real.hasDerivAt_arctan _).comp t (((ds.sub dc).div (ds.add dc) add.ne'))
    have eq : a/den (a^2) t = (1/(1+((s t-a*c t)/(s t+a*c t))^2))*
        (((c t-a*(-s t))*(s t+a*c t)-(s t-a*c t)*(c t+a*(-s t)))/(s t+a*c t)^2) := by
      field_simp [(den_pos (sq_pos_of_pos ha) t).ne',add.ne']
      change a*(_+_)=(a^2*c t^2+s t^2)*_
      linear_combination -2*a*(a^2*c t^2+s t^2)*tr
    rw [eq]; exact d
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    ((continuous_const.div (cden (a^2)) (fun t => (den_pos (sq_pos_of_pos ha) t).ne')).intervalIntegrable _ _)
  simp [F,s,c,ha.ne',Real.arctan_one,Real.arctan_neg] at h
  linarith only [h]

theorem normalized {x : ℝ} (hx : 0<x) :
    Real.sqrt x*remainder (fun _ => 1) x=1 := by
  have ha := Real.sqrt_pos.mpr hx
  have h := base_integral ha
  rw [Real.sq_sqrt hx.le] at h
  simp only [remainder,mean]
  rw [mul_left_comm,←intervalIntegral.integral_const_mul]
  simp_rw [mul_one_div]
  rw [h]; field_simp

/-- The interpolant and its normalized nonnegative remainder, with no
restriction on the number of nodes or their multiplicities. -/
theorem error_formula (rs : List ℝ) (p : ∀ r∈rs, 0<r) {x : ℝ} (hx : 0<x) :
    1-Real.sqrt x*(interpolant rs (fun _ => 1)).eval x =
      (nodes rs).eval x*(Real.sqrt x*remainder (kernel rs) x) ∧
      0≤Real.sqrt x*remainder (kernel rs) x ∧ Real.sqrt x*remainder (kernel rs) x≤1 := by
  have h := representation rs p (fun _ => 1) continuous_const hx
  simp only [one_mul] at h
  have one := normalized hx
  have cg : Continuous (fun t => kernel rs t/den x t) := (kernel_cont rs p).div (cden x) (fun t => (den_pos hx t).ne')
  have c1 : Continuous (fun t => 1/den x t) := continuous_const.div (cden x) (fun t => (den_pos hx t).ne')
  have lo := mean_mono (f:=fun _ => 0) continuous_const cg (fun t => div_nonneg (kernel_bounds rs p t).1 (den_pos hx t).le)
  have hi := mean_mono cg c1 (fun t => div_le_div_of_nonneg_right (kernel_bounds rs p t).2 (den_pos hx t).le)
  have z : mean (fun _ => 0)=0 := by simp [mean]
  rw [z] at lo
  refine ⟨?_,mul_nonneg (Real.sqrt_nonneg _) lo,?_⟩
  · linear_combination Real.sqrt x*h + one.symm
  · rw [←one]; exact mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)

theorem feasible (rs : List ℝ) (p : ∀ r∈rs, 0<r) (bw : ∀ y∈Icc (0:ℝ) 1, (nodes rs).eval y∈Icc (0:ℝ) 2)
    (z : ℝ) (hz : |z|≤1) : |z*(interpolant rs (fun _ => 1)).eval (z^2)|≤1 := by
  by_cases zero : z=0
  · simp [zero]
  have pos := sq_pos_of_ne_zero zero
  obtain ⟨eq',lo,hi⟩ := error_formula rs p pos
  rw [Real.sqrt_sq_eq_abs] at eq' lo hi
  have bound := bw (z^2) ⟨pos.le,by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg z) hz 2⟩
  have low := mul_nonneg bound.1 lo
  have high := mul_le_mul bound.2 hi lo (by norm_num : (0:ℝ)≤2)
  rw [abs_mul,←abs_abs z,←abs_mul]
  exact abs_le.mpr ⟨by linarith only [eq',high],by linarith only [eq',low]⟩

end
end MO136061.Stieltjes

end

section

/-! The reference interpolation nodes and a feasible polynomial saturating their orbits. -/

open Set Polynomial Real MO136061.Stieltjes

namespace MO136061.ReferenceKernel
noncomputable section

def angles (m k : ℕ) : ℝ := ((k:ℝ)+1)*Real.pi/((m:ℝ)+1)
def rs (m : ℕ) : List ℝ := ((Chebyshev.U ℝ m).roots.toList).map (fun c => 1-c^2)
def H (m : ℕ) := interpolant (rs m) (fun _ => 1)

private theorem angles_inside {k m : ℕ} (h : k<m) :
    angles m k∈Ioo (0:ℝ) Real.pi := by
  refine ⟨by unfold angles; positivity,?_⟩
  unfold angles; apply (div_lt_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr
  have le : (k:ℝ)<m := by exact_mod_cast h
  nlinarith only [mul_pos (sub_pos.mpr le) Real.pi_pos]

private theorem members (m : ℕ) {c : ℝ} :
    c∈(Chebyshev.U ℝ m).roots.toList ↔ ∃ k<m, Real.cos (angles m k)=c := by
  simp [Multiset.mem_toList,Chebyshev.roots_U_real,angles]

theorem positive (m : ℕ) : ∀ r∈rs m, 0<r := by
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,rfl⟩ := (members m).mp hc
  have h := angles_inside hk
  have p := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  nlinarith only [sq_pos_of_pos p,Real.sin_sq_add_cos_sq (angles m k)]

private theorem split (m : ℕ) : (Chebyshev.U ℝ m).Splits := by
  apply splits_iff_card_roots.mpr
  rw [Chebyshev.roots_U_real,Chebyshev.natDegree_U_natCast,←Finset.card_def,
    Finset.card_image_of_injOn,Finset.card_range]
  exact (Finset.range m).nodup_map_iff_injOn.mp (Chebyshev.roots_U_real_nodup m)

theorem length (m : ℕ) : (rs m).length=m := by
  simp [rs,←(split m).natDegree_eq_card_roots,Chebyshev.natDegree_U_natCast]

private def prod (roots : List ℝ) (z : ℝ) := (roots.map (fun q => z-q)).prod

private theorem products (roots : List ℝ) (a : ℝ) (hn : ∀ q∈roots, 1-q^2≠0) :
    prod roots 1*prod roots (-1)*(nodes (roots.map (fun q => 1-q^2))).eval (1-a^2)=
      prod roots a*prod roots (-a) := by
  induction roots with
  | nil => simp [prod,nodes]
  | cons q qs ih =>
    have odd := hn q (by simp)
    have ind := ih (fun z hz => hn z (List.mem_cons_of_mem _ hz))
    have single : (1-q)*(-1-q)*(Stieltjes.factor (1-q^2)).eval (1-a^2)=(a-q)*(-a-q) := by
      simp only [Stieltjes.factor,eval_sub,eval_mul,eval_C,eval_X,eval_one]
      field_simp [odd]
      <;> ring
    simp only [List.map_cons,nodes,eval_mul,prod,List.prod_cons]
    dsimp only [prod] at ind
    linear_combination (1-q)*(-1-q)*(Stieltjes.factor (1-q^2)).eval (1-a^2)*ind +
      (qs.map (fun z => a-z)).prod*(qs.map (fun z => -a-z)).prod*single

private theorem eval_prod (m : ℕ) (a : ℝ) :
    (Chebyshev.U ℝ m).eval a=(Chebyshev.U ℝ m).leadingCoeff*prod (Chebyshev.U ℝ m).roots.toList a := by
  rw [(split m).eval_eq_prod_roots]
  congr 1
  conv_lhs => rw [←Multiset.coe_toList (Chebyshev.U ℝ m).roots]
  rfl

theorem nodal_identity (m : ℕ) (a : ℝ) :
    (((m:ℝ)+1)^2)*(nodes (rs m)).eval (1-a^2)=(Chebyshev.U ℝ m).eval a^2 := by
  let U := Chebyshev.U ℝ m
  let c := U.leadingCoeff
  let r := U.roots.toList
  have h := products r a (fun q hq => (positive m _ (List.mem_map.mpr ⟨q,hq,rfl⟩)).ne')
  change prod r 1*prod r (-1)*(nodes (rs m)).eval (1-a^2)=prod r a*prod r (-a) at h
  have eq : U.eval 1*U.eval (-1)*(nodes (rs m)).eval (1-a^2)=U.eval a*U.eval (-a) := by
    change (Chebyshev.U ℝ m).eval 1*(Chebyshev.U ℝ m).eval (-1)*_= (Chebyshev.U ℝ m).eval a*(Chebyshev.U ℝ m).eval (-a)
    simp_rw [eval_prod]
    change c*prod r 1*(c*prod r (-1))*_=c*prod r a*(c*prod r (-a))
    linear_combination c^2*h
  dsimp only [U] at eq
  rw [Chebyshev.U_eval_neg,Chebyshev.U_eval_neg,Chebyshev.U_eval_one,Int.cast_natCast] at eq
  generalize sdef : ((Int.negOnePow (m:ℤ):ℤ):ℝ)=s at eq
  have nz : s≠0 := by rw [←sdef,Int.cast_negOnePow_natCast]; exact pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ nz
  linear_combination eq

private theorem sin_bound (n : ℕ) (t : ℝ) : |Real.sin ((n:ℝ)*t)|≤n*|Real.sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have a := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩)
      (abs_nonneg (Real.sin ((n:ℝ)*t)))
    have b := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos ((n:ℝ)*t),Real.cos_le_one _⟩)
      (abs_nonneg (Real.sin t))
    linarith only [a,b,ih]

private theorem U_bound (m : ℕ) {a : ℝ} (lo : -1≤a) (hi : a≤1) :
    |(Chebyshev.U ℝ m).eval a|≤(m:ℝ)+1 := by
  let t := Real.arccos a
  have eq : Real.cos t=a := Real.cos_arccos lo hi
  have h := Chebyshev.U_real_cos t (m:ℤ)
  rw [eq,Int.cast_natCast] at h
  by_cases nz : Real.sin t=0
  · have tr := Real.sin_sq_add_cos_sq t
    rw [nz,eq] at tr
    have alt : a=1 ∨ a= -1 := by
      have fac : (a-1)*(a+1)=0 := by nlinarith only [tr]
      rcases mul_eq_zero.mp fac with h|h <;> first | exact Or.inl (by linarith only [h]) | exact Or.inr (by linarith only [h])
    rcases alt with rfl|rfl <;> simp [Chebyshev.U_eval_one,Chebyshev.U_eval_neg_one,abs_mul,
      Int.cast_negOnePow_natCast,abs_pow,abs_of_nonneg (by positivity : 0≤(m:ℝ)+1)]
  · have e := sin_bound (m+1) t
    rw [Nat.cast_succ,←h,abs_mul] at e
    exact le_of_mul_le_mul_right e (abs_pos.mpr nz)

theorem nodal_bounds (m : ℕ) {y : ℝ} (hy : y∈Icc (0:ℝ) 1) :
    (nodes (rs m)).eval y∈Icc (0:ℝ) 1 := by
  let a := Real.sqrt (1-y)
  have ha : a^2=1-y := Real.sq_sqrt (sub_nonneg.mpr hy.2)
  have pos : 0<((m:ℝ)+1)^2 := by positivity
  have h := nodal_identity m a
  rw [show 1-a^2=y by linarith only [ha]] at h
  have le := U_bound m (a:=a) (by linarith only [Real.sqrt_nonneg (1-y)]) (by
    have : 0≤a := Real.sqrt_nonneg _
    nlinarith only [ha,hy.1,this,sq_nonneg (a-1)])
  refine ⟨nonneg_of_mul_nonneg_right (h.trans_ge (sq_nonneg _) |>.ge) pos,?_⟩
  apply le_of_mul_le_mul_left (a:=((m:ℝ)+1)^2) _ pos
  rw [h,mul_one,←sq_abs ((Chebyshev.U ℝ m).eval a)]
  exact pow_le_pow_left₀ (abs_nonneg _) le 2

theorem degree_H (m : ℕ) : (H m).natDegree≤m-1 := by
  simpa only [H,length] using Stieltjes.degree (rs m) (fun _ => 1)

theorem feasible (m : ℕ) (z : ℝ) (hz : |z|≤1) : |z*(H m).eval (z^2)|≤1 :=
  Stieltjes.feasible (rs m) (positive m)
    (fun _ hy => ⟨(nodal_bounds m hy).1,(nodal_bounds m hy).2.trans (by norm_num)⟩) z hz

private theorem zero_at (r : List ℝ) (p : ∀ a∈r, 0<a) {x : ℝ} (hx : x∈r) :
    (nodes r).eval x=0 := by
  induction r with
  | nil => contradiction
  | cons a r ih =>
    rcases List.mem_cons.mp hx with h|h
    · subst x; simp [nodes,Stieltjes.factor,ne_of_gt (p a (by simp))]
    · simp only [nodes,eval_mul,ih (fun y hy => p y (List.mem_cons_of_mem _ hy)) h,mul_zero]

theorem contact {m k : ℕ} (hk : k<m) :
    Real.sin (angles m k)*(H m).eval (Real.sin (angles m k)^2)=1 := by
  let t := angles m k
  have tr := Real.sin_sq_add_cos_sq t
  have cm : Real.cos t∈(Chebyshev.U ℝ m).roots.toList := (members m).mpr ⟨k,hk,rfl⟩
  have mem : Real.sin t^2∈rs m := List.mem_map.mpr ⟨_,cm,by linarith only [tr]⟩
  have pos := Real.sin_pos_of_pos_of_lt_pi (angles_inside hk).1 (angles_inside hk).2
  have h := (error_formula (rs m) (positive m) (sq_pos_of_pos pos)).1
  rw [Real.sqrt_sq pos.le,zero_at _ (positive m) mem,zero_mul] at h
  change Real.sin t*(interpolant (rs m) _).eval (Real.sin t^2)=1
  linarith only [h]

end
end MO136061.ReferenceKernel

end

section

/-! Identification of xP(x²) with the exact symmetric Fourier subspace. -/

open Finset Set Polynomial MO136061.Geometry MO136061.Normalized MO136061.ContactMoment

namespace MO136061.SineSpace
noncomputable section

def signal (m : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑ k ∈ range m, c k*Real.sin ((2*(k:ℝ)+1)*t)
def lift (m : ℕ) (c : ℕ → ℝ) (j : ℕ) := if j%6=3 ∧ j/6<m then c (j/6) else 0

theorem indices {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) :
    (range (N+1)).filter (fun j => j%6=3)=(range m).image (fun k => 6*k+3) := by
  ext j; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨h,e⟩; exact ⟨j/6,by omega,by omega⟩
  · rintro ⟨k,h,rfl⟩; exact ⟨by omega,by omega⟩

theorem reduce_sum {R : Type*} [AddCommMonoid R] {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2)
    (f : ℕ → R) (h : ∀ j≤N, j%6≠3 → f j=0) :
    (∑ j ∈ range (N+1), f j)=∑ k ∈ range m, f (6*k+3) := by
  classical
  have restriction : (∑ j ∈ (range (N+1)).filter (fun j => j%6=3), f j) = ∑ j ∈ range (N+1), f j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases z : j%6=3 <;> simp [z,h j (by simpa using hj)]
  rw [←restriction,indices lo hi,Finset.sum_image (by intro a _ b _ e; dsimp at e; omega)]
private def seq : Polynomial.Sequence ℝ := ⟨sineQuot,sineQuot_exact_degree⟩
private def synthesis (m : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun c := ∑ k ∈ range m, c k • sineQuot k
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,smul_smul]

theorem expand {m : ℕ} (p : ℝ[X]) (h : p.natDegree<m) :
    ∃ c : ℕ → ℝ, ∀ t, signal m c t=Real.sin t*p.eval (Real.sin t^2) := by
  have hp : p∈degreeLT ℝ m := mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast h))
  rw [←seq.span_degreeLT (fun _ _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (seq.ne_zero _)))] at hp
  have incl : Submodule.span ℝ (seq '' Set.Iio m)≤LinearMap.range (synthesis m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    refine ⟨fun i => if i=k then 1 else 0,?_⟩
    change (∑ i ∈ range m, (if i=k then (1:ℝ) else 0) • sineQuot i)=sineQuot k
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp
    · intro i _ ni; simp [ni]
  obtain ⟨c,ce⟩ := incl hp
  change (∑ k ∈ range m, c k • sineQuot k)=p at ce
  refine ⟨c,fun t => ?_⟩
  rw [←ce,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_smul,smul_eq_mul,mul_left_comm,sineQuot_eval]

theorem lift_wave {m N : ℕ} (hm : 1≤m) (hn : 6*m-3≤N) (c : ℕ → ℝ) (t : ℝ) :
    wave N 0 (lift m c) t=signal m c (3*t) := by
  let src := (range (N+1)).filter (fun j => j%6=3 ∧ j/6<m)
  have image : src=(range m).image (fun k => 6*k+3) := by
    ext j
    simp only [src,Finset.mem_filter,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨_,h,k⟩; exact ⟨j/6,k,by omega⟩
    · rintro ⟨k,h,rfl⟩; exact ⟨by omega,by omega,by omega⟩
  have eq : wave N 0 (lift m c) t=∑ j ∈ src, c (j/6)*Real.sin (j*t) := by
    simp only [wave,Pi.zero_apply,zero_mul,zero_add,src,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _; by_cases h : j%6=3 ∧ j/6<m <;> simp [lift,h]
  rw [eq,image,Finset.sum_image (by intro a _ b _ e; dsimp at e; omega)]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (6*k+3)/6=k by omega]
  congr 2; push_cast; ring

theorem lift_selected (m N : ℕ) (hn : 6*m-3≤N) (c : ℕ → ℝ) :
    SymmetricOptimizer.select N (lift m c)=lift m c := by
  funext j
  by_cases h : j%6=3 ∧ j/6<m
  · have S : j≤N ∧ 3∣j := ⟨by omega,by omega⟩
    simp [SymmetricOptimizer.select,S]
  · simp [lift,h,SymmetricOptimizer.select]

theorem lift_ball {m N : ℕ} (hm : 1≤m) (hn : 6*m-3≤N) (c : ℕ → ℝ)
    (bounded : ∀ t, |signal m c t|≤1) : Ball N 0 (lift m c) := by
  refine ⟨⟨rfl,by simp [lift],rfl,by simp [lift],?_⟩,?_⟩
  · intro j _ _ even
    have ne : j%6≠3 := by obtain ⟨k,hk⟩ := even; omega
    simp [lift,ne]
  · intro t; rw [lift_wave hm hn]; exact bounded _

/-- A feasible Fourier comparator whose contacts saturate all the
nonzero half-grid angles, for every positive m. -/
theorem reference (m : ℕ) (hm : 1≤m) :
    ∃ c : ℕ → ℝ, (∀ t, |signal m c t|≤1) ∧
      (∀ k<m, signal m c (ReferenceKernel.angles m k)=1) ∧
      ∀ N, 6*m-3≤N → Ball N 0 (lift m c) ∧ SymmetricOptimizer.select N (lift m c)=lift m c := by
  obtain ⟨c,ce⟩ := expand (m:=m) (ReferenceKernel.H m) ((ReferenceKernel.degree_H m).trans_lt (by omega))
  have bounded (t : ℝ) : |signal m c t|≤1 := by
    rw [ce]; exact ReferenceKernel.feasible m _ (abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩)
  exact ⟨c,bounded,fun k hk => (ce _).trans (ReferenceKernel.contact hk),
    fun N hn => ⟨lift_ball hm hn c bounded,lift_selected m N hn c⟩⟩

end
end MO136061.SineSpace

end

section

/-! Exact third coefficient and explicit loss for the reference comparator. -/

open Finset Set MeasureTheory Real MO136061.SineSpace MO136061.ReferenceKernel

namespace MO136061.ReferenceScore
noncomputable section

def grid (m k : ℕ) : ℝ := Real.pi/((m:ℝ)+1)*k
def halfstep (m : ℕ) : ℝ := Real.pi/(2*((m:ℝ)+1))

private theorem cos_moment (m i : ℕ) (hi : i<m+1) :
    (∑ k ∈ range (m+1), Real.cos (2*(i:ℝ)*grid m k))=if i=0 then (m:ℝ)+1 else 0 := by
  by_cases z : i=0
  · simp [z]
  rw [if_neg z]
  let a : ℝ := 2*i*Real.pi/((m:ℝ)+1)
  have den : (m:ℝ)+1≠0 := by positivity
  have ii : (i:ℝ)>0 := by exact_mod_cast Nat.pos_of_ne_zero z
  have lt : (i:ℝ)<(m:ℝ)+1 := by exact_mod_cast hi
  have one : a/2∈Ioo (0:ℝ) Real.pi := by
    dsimp [a]; refine ⟨by positivity,?_⟩
    field_simp; exact lt
  have integ := Real.sin_mul_sum_cos (m+1) a 0
  have arg : ((m+1:ℕ):ℝ)*a/2=i*Real.pi := by dsimp [a]; push_cast; field_simp
  rw [arg,Real.sin_nat_mul_pi,zero_mul] at integ
  have co (k : ℕ) : 2*(i:ℝ)*grid m k=a*k+0 := by unfold grid; dsimp [a]; ring
  simp_rw [co]
  exact (mul_eq_zero.mp integ).resolve_left (Real.sin_pos_of_pos_of_lt_pi one.1 one.2).ne'

private theorem inner (m i : ℕ) (hi : i<m) :
    (∑ k ∈ range (m+1), Real.sin ((2*(i:ℝ)+1)*grid m k)*Real.sin (grid m k))=
      if i=0 then ((m:ℝ)+1)/2 else 0 := by
  have e (t : ℝ) : 2*(Real.sin ((2*(i:ℝ)+1)*t)*Real.sin t)=
      Real.cos (2*(i:ℝ)*t)-Real.cos (2*((i+1:ℕ):ℝ)*t) := by
    rw [show 2*(i:ℝ)*t=(2*(i:ℝ)+1)*t-t by ring,
      show 2*((i+1:ℕ):ℝ)*t=(2*(i:ℝ)+1)*t+t by push_cast; ring,Real.cos_sub,Real.cos_add]
    ring
  have sum := Finset.sum_congr (s₁:=range (m+1)) rfl (fun k _ => e (grid m k))
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,cos_moment m i (by omega),cos_moment m (i+1) (by omega)] at sum
  by_cases z : i=0 <;> simp only [z,if_true,if_false,Nat.add_one_ne_zero,sub_zero] at sum ⊢ <;> linear_combination sum/2

theorem coefficient {m : ℕ} (hm : 1≤m) (c : ℕ → ℝ) :
    (∑ k ∈ range (m+1), signal m c (grid m k)*Real.sin (grid m k))=((m:ℝ)+1)*c 0/2 := by
  simp only [signal,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  have e (i : ℕ) (hi : i∈range m) := inner m i (Finset.mem_range.mp hi)
  rw [Finset.sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · rw [e 0 (mem_range.mpr hm),if_pos rfl]; ring
  · intro i hi ne; simp [e i hi,ne]

private theorem grid_sum (m : ℕ) :
    Real.sin (halfstep m)*(∑ k ∈ range (m+1), Real.sin (grid m k))=Real.cos (halfstep m) := by
  let a := Real.pi/((m:ℝ)+1)
  have h := Real.sin_mul_sum_sin (m+1) a 0
  have den : (m:ℝ)+1≠0 := by positivity
  have arg : ((m+1:ℕ):ℝ)*a/2=Real.pi/2 := by dsimp [a]; push_cast; field_simp
  have arg' : (((m+1:ℕ):ℝ)-1)*a/2+0=Real.pi/2-halfstep m := by dsimp [a,halfstep]; push_cast; field_simp; ring
  rw [arg,arg',Real.sin_pi_div_two,one_mul,Real.sin_pi_div_two_sub] at h
  simpa only [halfstep,a,grid,add_zero,div_div,mul_comm ((m:ℝ)+1) 2] using h

theorem sharp_comparator (m : ℕ) (hm : 1≤m) :
    ∃ c : ℕ → ℝ, (∀ t, |signal m c t|≤1) ∧
      (∀ N, 6*m-3≤N → Normalized.Ball N 0 (lift m c) ∧ SymmetricOptimizer.select N (lift m c)=lift m c) ∧
      ((m:ℝ)+1)*c 0*Real.sin (halfstep m)=2*Real.cos (halfstep m) := by
  obtain ⟨c,hc,nodes,admissible⟩ := reference m hm
  refine ⟨c,hc,admissible,?_⟩
  have pair (k : ℕ) (hk : k∈range (m+1)) :
      signal m c (grid m k)*Real.sin (grid m k)=Real.sin (grid m k) := by
    cases k with
    | zero => simp [grid]
    | succ k =>
      have eq : grid m (k+1)=angles m k := by unfold grid angles; push_cast; ring
      rw [eq,nodes k (by have := mem_range.mp hk; omega),one_mul]
  have h := coefficient hm c
  rw [Finset.sum_congr rfl pair] at h
  have z := grid_sum m
  rw [h] at z
  linarith only [z]

private theorem sine_minus {h : ℝ} (hh : 0≤h) :
    Real.sin h-h*Real.cos h≤h^3/3 := by
  let f := fun t : ℝ => Real.sin t-t*Real.cos t
  have deriv (t : ℝ) : HasDerivAt f (t*Real.sin t) t := by
    convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)) using 1 <;>
      first | rfl | (dsimp; ring)
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=h) (fun t _ => deriv t)
    ((continuous_id.mul Real.continuous_sin).intervalIntegrable _ _)
  have upper := intervalIntegral.integral_mono_on (μ:=volume) hh
    (f:=fun t => t*Real.sin t) (g:=fun t => t^2) ((continuous_id.mul Real.continuous_sin).intervalIntegrable _ _)
    ((continuous_id.pow 2).intervalIntegrable _ _) (fun t ht => by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (Real.sin_le ht.1) ht.1)
  rw [d] at upper
  have power : (∫ t in 0..h, t^2)=h^3/3 := by
    have dt (t : ℝ) : HasDerivAt (fun x : ℝ => x^3/3) (t^2) t := by
      simpa only [Nat.cast_ofNat,show (3-1:ℕ)=2 from rfl,
        show ∀ v : ℝ, 3*v/3=v by intro v; ring] using (hasDerivAt_pow 3 t).div_const 3
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=h) (fun t _ => dt t)
      ((continuous_id.pow 2).intervalIntegrable _ _)
  simpa [f,power] using upper

/-- For L=m+1≥19, the reference signal's deficit from 4/π is less than
1.05/L². The proof uses the exact finite grid, with no asymptotic limit. -/
theorem deficit {m : ℕ} (large : 19≤m+1) {A : ℝ}
    (exact_value : ((m:ℝ)+1)*A*Real.sin (halfstep m)=2*Real.cos (halfstep m)) :
    4/Real.pi-A<(105/100:ℝ)/((m:ℝ)+1)^2 := by
  let L := (m:ℝ)+1
  let h := halfstep m
  have L19 : (19:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have lp : 0<L := by linarith
  have hp : 0<h := by dsimp [h,halfstep]; positivity
  have eq : (2*L)*h=Real.pi := by dsimp [h,halfstep,L]; field_simp
  have hsmall : h<1/12 := by nlinarith only [eq,Real.pi_lt_d4,mul_nonneg (sub_nonneg.mpr L19) hp.le]
  have hb := Real.sin_ge_sub_cube hp.le
  have nz := sine_minus hp.le
  have rat : (719/720:ℝ)*h<Real.sin h := by
    nlinarith only [hp,hb,mul_pos hp (mul_pos (sub_pos.mpr hsmall) (show 0<1/12+h by linarith))]
  have hs : 0<Real.sin h := lt_trans (mul_pos (by norm_num) hp) rat
  have num : (4/Real.pi-A)*Real.sin h=(4/Real.pi)*(Real.sin h-h*Real.cos h) := by
    have q : A*Real.sin h=(2/L)*Real.cos h := by
      change L*A*Real.sin h=2*Real.cos h at exact_value
      field_simp [lp.ne']; linarith only [exact_value]
    rw [sub_mul,q,show (2:ℝ)/L=(4/Real.pi)*h by field_simp [lp.ne',Real.pi_ne_zero]; linarith only [eq]]
    ring
  have up : (4/Real.pi-A)*Real.sin h≤(4/Real.pi)*(h^3/3) := num.trans_le
    (mul_le_mul_of_nonneg_left nz (by positivity))
  have scalar : (4/Real.pi)*(h^3/3)<((105/100:ℝ)/L^2)*Real.sin h := by
    have aux : (4/Real.pi)*(h^3/3)=(Real.pi/(3*L^2))*h := by
      field_simp [Real.pi_ne_zero,lp.ne']; rw [←eq]; ring
    rw [aux]
    have q : Real.pi/3 < (105/100:ℝ)*(719/720) := by linarith only [Real.pi_lt_d4]
    have e : Real.pi/3*h<(105/100:ℝ)*Real.sin h := by
      linarith only [mul_lt_mul_of_pos_right q hp,mul_lt_mul_of_pos_left rat (by norm_num : (0:ℝ)<105/100)]
    have zd := div_lt_div_of_pos_right e (sq_pos_of_pos lp)
    calc
      _ = (Real.pi/3*h)/L^2 := by ring
      _ < ((105/100:ℝ)*Real.sin h)/L^2 := zd
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right (up.trans_lt scalar) hs.le

end
end MO136061.ReferenceScore

end

section

/-! Uniform positive potential and condition-number estimates at large cutoffs. -/

open Set Finset Polynomial MO136061.Normalized MO136061.SymmetricOptimizer MO136061.ContactMoment
open MO136061.FourierBall MO136061.SineSpace

namespace MO136061.PotentialBounds
noncomputable section

private theorem weight_at (k : ℕ) : weight (6*k+3)=8/(9*(2*(k:ℝ)+1)^2-1) := by
  unfold weight; push_cast; ring

private theorem tail_weight (k : ℕ) : 0≤weight (6*(k+1)+3) ∧ weight (6*(k+1)+3)≤1/10 ∧
    weight (6*(k+1)+3)*(2*((k:ℝ)+1)+1) ≤ (9/10)/(2*((k:ℝ)+1)+1) := by
  rw [weight_at]; push_cast
  let a := 2*((k:ℝ)+1)+1
  have h : 3≤a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h2 : 9≤a^2 := by nlinarith only [h,sq_nonneg (a-3)]
  have p : 0<9*a^2-1 := by linarith only [h2]
  have az : 0<a := by linarith
  change 0≤8/(9*a^2-1) ∧ 8/(9*a^2-1)≤1/10 ∧ 8/(9*a^2-1)*a≤9/10/a
  refine ⟨by positivity,(div_le_iff₀ p).mpr (by linarith only [h2]),?_⟩
  field_simp; linarith only [h2]

private theorem sum_inv (n : ℕ) :
    (∑ k ∈ range n, (1/(2*((k:ℝ)+1)+1))^2)≤17/72 := by
  have sharp (v : ℕ) : (∑ k ∈ range (v+1), (1/(2*((k:ℝ)+1)+1))^2) ≤
      17/72-1/(4*((v:ℝ)+2)) := by
    induction v with
    | zero => norm_num
    | succ v ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have vk : 0≤(v:ℝ) := Nat.cast_nonneg _
      have tel : (1/(2*((v:ℝ)+1+1)+1))^2 ≤ 1/(4*((v:ℝ)+2))-1/(4*((v:ℝ)+1+2)) := by
        field_simp
        <;> nlinarith only [vk,sq_nonneg (v:ℝ)]
      linarith only [ih,tel]
  cases n with
  | zero => norm_num
  | succ v => exact (sharp v).trans (sub_le_self _ (by positivity))

theorem amplitude {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u)
    (mu : ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u) :
    5/4≤|u 3| := by
  have hm : 1≤m := by omega
  obtain ⟨c,_,pr,value⟩ := ReferenceScore.sharp_comparator m hm
  obtain ⟨cb,sel⟩ := pr N lo
  have opt := mu _ _ cb
  rw [sel] at opt
  have delta := ReferenceScore.deficit large value
  have L : (19:ℝ)≤(m:ℝ)+1 := by exact_mod_cast large
  have DS : ((105/100:ℝ)/((m:ℝ)+1)^2)<3/1000 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [L,sq_nonneg ((m:ℝ)+1-19)]
  have inv : (1273/1000:ℝ)<4/Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_d4])
  have a : (127/100:ℝ)<c 0 := by linarith only [DS,inv,delta]
  have nonneg (j : ℕ) : 0≤weight j*((0:ℕ → ℝ) j^2+lift m c j^2) := by
    by_cases z : j=0
    · subst j; simp [lift]
    have le : 1≤(j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith [sq_nonneg ((j:ℝ)-1)])) (by positivity)
  have limb := Finset.single_le_sum (f:=fun j => weight j*((0:ℕ → ℝ) j^2+lift m c j^2))
    (fun j _ => nonneg j) (Finset.mem_range.mpr (by omega : 3<N+1))
  have bound : (c 0)^2≤score N 0 u := by
    apply le_trans _ opt
    change weight 3*((0:ℕ → ℝ) 3^2+lift m c 3^2)≤score N 0 (lift m c) at limb
    simpa only [show weight 3=1 by norm_num [weight],show lift m c 3=c 0 by simp [lift,show m≠0 by omega],
      Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add,one_mul] using limb
  have bd := budget fu
  simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add] at bd
  have spec := supported sym fu
  rw [reduce_sum lo hi _ (fun j hj hj' => by simp [spec j hj hj'])] at bd
  have se : score N 0 u=∑ k ∈ range m, weight (6*k+3)*u (6*k+3)^2 := by
    simp only [score,Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add]
    exact reduce_sum lo hi _ (fun j hj hj' => by simp [spec j hj hj'])
  rw [se] at bound
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [Finset.sum_range_succ'] at bd bound
  norm_num only [Nat.mul_zero,Nat.zero_add,weight] at bound
  norm_num only [Nat.mul_zero,Nat.zero_add] at bd
  have sum : (∑ k ∈ range n, weight (6*(k+1)+3)*u (6*(k+1)+3)^2)≤
      (1/10)*(∑ k ∈ range n, u (6*(k+1)+3)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (tail_weight k).2.1 (sq_nonneg _))
  by_contra! e
  have small := (sq_lt_sq₀ (abs_nonneg (u 3)) (by norm_num : (0:ℝ)≤5/4)).mpr e
  rw [sq_abs] at small
  have big := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤127/100) (by linarith only [a] : 0≤c 0)).mpr a
  change _+(1:ℝ)*u 3^2 ≥ c 0^2 at bound
  change c 0^2≤(∑ k ∈ range n, weight (6*(k+1)+3)*u (6*(k+1)+3)^2)+1*u 3^2 at bound
  linarith only [bd,bound,sum,small,big]

theorem potential_sum {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) (u : ℕ → ℝ) (x : ℝ) :
    (potential N u).eval x=∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*(sineQuot k).eval x := by
  simp only [potential,polynomial,eval_finsetSum,eval_mul,eval_C]
  rw [reduce_sum lo hi _ (fun j _ ne => by simp [modeQuot,ne])]
  apply Finset.sum_congr rfl
  intro k _; simp only [modeQuot,show (6*k+3)%6=3 by omega,if_true,show (6*k+3)/6=k by omega]

theorem tail_sum {n N : ℕ} (lo : 6*(n+1)-3≤N) (hi : N≤6*(n+1)+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (big : 5/4≤|u 3|) :
    (∑ k ∈ range n, |weight (6*(k+1)+3)*u (6*(k+1)+3)| * (2*((k:ℝ)+1)+1))<29/100 := by
  have bd := budget fu
  simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add] at bd
  rw [reduce_sum lo hi _ (fun j hj ne => by simp [supported sym fu j hj ne])] at bd
  rw [Finset.sum_range_succ'] at bd
  simp only [Nat.mul_zero,Nat.zero_add] at bd
  let v := fun k : ℕ => u (6*(k+1)+3)
  let t := fun k : ℕ => 1/(2*((k:ℝ)+1)+1)
  have sb : (∑ k ∈ range n, |v k|^2)≤7/16 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/4) big 2
    simp only [sq_abs] at hs ⊢
    change (∑ k ∈ range n, v k^2)+u 3^2≤2 at bd
    linarith only [hs,bd]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (range n) t (fun k => |v k|)
  have ss := mul_le_mul (sum_inv n) sb (Finset.sum_nonneg (fun k _ => sq_nonneg |v k|))
    (by norm_num : (0:ℝ)≤17/72)
  have last : (9/10:ℝ)*(∑ k ∈ range n, t k*|v k|)<29/100 := by
    change (∑ k ∈ range n, t k^2)*(∑ k ∈ range n, |v k|^2)≤_ at ss
    by_contra! H
    nlinarith only [cs,ss,H,sq_nonneg ((∑ k ∈ range n, t k*|v k|)-29/90)]
  apply lt_of_le_of_lt _ last
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have u0 := tail_weight k
  rw [abs_mul,abs_of_nonneg u0.1]
  dsimp only [t,v]
  calc
    _ = (weight (6*(k+1)+3)*(2*((k:ℝ)+1)+1))*|u (6*(k+1)+3)| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right u0.2.2 (abs_nonneg (u (6*(k+1)+3)))
    _ = _ := by ring

/-- The scalar potential deviates by less than 0.29 from its leading
coefficient, uniformly on the whole contact interval. -/
theorem oscillation {m N : ℕ} (hm : 1≤m) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (big : 5/4≤|u 3|) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |(potential N u).eval x-u 3|<29/100 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [potential_sum lo hi,Finset.sum_range_succ']
  simp only [Nat.mul_zero,Nat.zero_add,show sineQuot 0=1 from rfl,eval_one,
    show weight 3=1 by norm_num [weight],mul_one,one_mul,add_sub_cancel_right]
  apply lt_of_le_of_lt _ (tail_sum lo hi sym fu big)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_succ] using sineQuot_bound (k+1) hx) (abs_nonneg _)

theorem bounds {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (orient : 0≤u 3)
    (mu : ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u) :
    (∀ x∈Icc (0:ℝ) 1, 96/100<(potential N u).eval x) ∧
      ∀ x∈Icc (0:ℝ) 1, ∀ y∈Icc (0:ℝ) 1, (potential N u).eval x < (161/100)*(potential N u).eval y := by
  have big := amplitude large lo hi sym fu mu
  have osc := fun x hx => abs_lt.mp (oscillation (by omega : 1≤m) lo hi sym fu big (x:=x) hx)
  rw [abs_of_nonneg orient] at big
  exact ⟨fun x hx => by linarith only [(osc x hx).1,big],
    fun x hx y hy => by linarith only [(osc x hx).2,(osc y hy).1,big]⟩

/-- Every high cutoff has an oriented symmetric optimizer with a strictly
positive potential and a single positive quadrature rule exact on both
polynomial tests and the full nonsymmetric contact quotient. -/
theorem optimizer_rule {N : ℕ} (high : 105≤N) :
    ∃ (u : ℕ → ℝ) (s : Finset ℝ) (w : ℝ → ℝ),
      select N u=u ∧ Ball N 0 u ∧
      (∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u) ∧
      (∀ x∈Icc (0:ℝ) 1, 96/100<(potential N u).eval x) ∧
      (∀ x∈s, x∈Ioc (0:ℝ) 1) ∧ (∀ x∈s, 0<w x) ∧
      (∀ p : ℝ[X], p.natDegree≤(N+3)/6-1 → WeightedRule.functional (potential N u) p=∑ x ∈ s, w x*p.eval x) ∧
      ∀ B : ℂ[X], B.natDegree≤3*((N+3)/6)-1 →
        (∫ t in 0..2*Real.pi, WeightedRule.density (potential N u) t*‖GlobalFactor.band (3*((N+3)/6)-1) B t‖^2)/Real.pi=
          ∑ x ∈ s, w x*Quadrature.average (WeightedRule.liftNode x) (fun t => ‖GlobalFactor.band (3*((N+3)/6)-1) B t‖^2) := by
  let m := (N+3)/6
  have large : 19≤m+1 := by dsimp [m]; omega
  obtain ⟨u,orient,sym,fu,mu⟩ := exists_oriented N
  have pos := (bounds large (by dsimp [m]; omega) (by dsimp [m]; omega) sym fu orient mu).1
  obtain ⟨s,w,inside,wp,rule,norm⟩ := WeightedRule.exists_rule (m:=m) (by omega)
    (τ:=potential N u) (fun x hx => lt_trans (by norm_num) (pos x hx))
  exact ⟨u,s,w,sym,fu,mu,pos,inside,wp,rule,norm⟩

end
end MO136061.PotentialBounds

end

section

/-! Exact coefficients and finite potentials of the square wave. -/

open Set Finset MeasureTheory MO136061.FourierDeficit MO136061.ContactMoment

namespace MO136061.SquareSpectrum
noncomputable section

def amplitude (k : ℕ) : ℝ := 4 / (Real.pi*(2*(k:ℝ)+1))
def coefficients (j : ℕ) : ℝ := if j%6=3 then amplitude (j/6) else 0

private theorem per : Function.Periodic square (2*Real.pi) := by
  intro t
  simp only [square,mul_add,show 3*(2*Real.pi)=(3:ℕ)*(2*Real.pi) by norm_num,
    Real.sin_add_nat_mul_two_pi]

private theorem shift (t : ℝ) : square (t+2*Real.pi/3)=square t := by
  simp only [square,mul_add,show 3*(2*Real.pi/3)=2*Real.pi by ring,Real.sin_add_two_pi]

private theorem reflect (t : ℝ) : square (Real.pi/3-t)=square t := by
  simp only [square,mul_sub,show 3*(Real.pi/3)=Real.pi by ring,Real.sin_pi_sub]

private theorem rotated (f : ℝ → ℝ) (hf : Function.Periodic f (2*Real.pi)) :
    mean (fun t => f (t+2*Real.pi/3))=mean f := by
  unfold mean
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*Real.pi),hf.intervalIntegral_add_eq _ 0,zero_add]

private theorem reflected (f : ℝ → ℝ) (hf : Function.Periodic f (2*Real.pi)) :
    mean (fun t => f (Real.pi/3-t))=mean f := by
  unfold mean
  rw [intervalIntegral.integral_comp_sub_left,sub_zero]
  congr 1
  convert hf.intervalIntegral_add_eq (Real.pi/3-2*Real.pi) 0 using 2 <;> ring

private theorem per_c (j : ℕ) : Function.Periodic (fun t => square t*Real.cos (j*t)) (2*Real.pi) := by
  intro t; simp only [per t,mul_add,Real.cos_add_nat_mul_two_pi]

private theorem per_s (j : ℕ) : Function.Periodic (fun t => square t*Real.sin (j*t)) (2*Real.pi) := by
  intro t; simp only [per t,mul_add,Real.sin_add_nat_mul_two_pi]

private theorem integ_c (j : ℕ) :
    IntervalIntegrable (fun t => square t*Real.cos (j*t)) volume 0 (2*Real.pi) :=
  (bounded_integrable square_meas (fun t => (square_abs t).le)).mul_continuousOn (by fun_prop)

private theorem integ_s (j : ℕ) :
    IntervalIntegrable (fun t => square t*Real.sin (j*t)) volume 0 (2*Real.pi) :=
  (bounded_integrable square_meas (fun t => (square_abs t).le)).mul_continuousOn (by fun_prop)

theorem linear {f g : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (gi : IntervalIntegrable g volume 0 (2*Real.pi)) (a b : ℝ) :
    mean (fun t => a*f t+b*g t)=a*mean f+b*mean g := by
  unfold mean
  rw [intervalIntegral.integral_add (f:=fun t => a*f t) (g:=fun t => b*g t) (fi.const_mul _) (gi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

theorem off_three {j : ℕ} (nd : ¬3∣j) : cosine square j=0 ∧ sine square j=0 := by
  let d := (j:ℝ)*(2*Real.pi/3)
  let A := cosine square j
  let B := sine square j
  let c := Real.cos d
  let s := Real.sin d
  have C := rotated _ (per_c j)
  have S := rotated _ (per_s j)
  have ce (t : ℝ) : square (t+2*Real.pi/3)*Real.cos (j*(t+2*Real.pi/3))=
      c*(square t*Real.cos (j*t))+(-s)*(square t*Real.sin (j*t)) := by
    rw [shift,mul_add,Real.cos_add]; dsimp [c,s,d]; ring
  have se (t : ℝ) : square (t+2*Real.pi/3)*Real.sin (j*(t+2*Real.pi/3))=
      s*(square t*Real.cos (j*t))+c*(square t*Real.sin (j*t)) := by
    rw [shift,mul_add,Real.sin_add]; dsimp [c,s,d]; ring
  simp only [ce,linear (integ_c j) (integ_s j)] at C
  simp only [se,linear (integ_c j) (integ_s j)] at S
  change c*A+ -s*B=A at C; change s*A+c*B=B at S
  have split : d=((j%3:ℕ):ℝ)*(2*Real.pi/3)+((j/3:ℕ):ℝ)*(2*Real.pi) := by
    have h : ((j%3:ℕ):ℝ)+3*((j/3:ℕ):ℝ)=(j:ℝ) := by exact_mod_cast Nat.mod_add_div j 3
    dsimp [d]; linear_combination (2*Real.pi/3)*h.symm
  have c1 : Real.cos (2*Real.pi/3)= -(1/2) := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  have c2 : Real.cos (2*(2*Real.pi/3))= -(1/2) := by rw [Real.cos_two_mul,c1]; norm_num
  have eq : c= -(1/2) := by
    have nz := mt Nat.dvd_of_mod_eq_zero nd
    have cases : j%3=1 ∨ j%3=2 := by omega
    dsimp [c]; rw [split,Real.cos_add_nat_mul_two_pi]
    rcases cases with h|h <;> simp [h,c1,c2]
  have unit : s^2+c^2=1 := Real.sin_sq_add_cos_sq d
  have eqA : ((c-1)^2+s^2)*A=0 := by linear_combination (c-1)*C+s*S
  have eqB : ((c-1)^2+s^2)*B=0 := by linear_combination -s*C+(c-1)*S
  have pos : 0<(c-1)^2+s^2 := by rw [eq]; nlinarith only [sq_nonneg s]
  exact ⟨(mul_eq_zero.mp eqA).resolve_left pos.ne',(mul_eq_zero.mp eqB).resolve_left pos.ne'⟩

theorem cosine_odd (k : ℕ) : cosine square (6*k+3)=0 := by
  let j := 6*k+3
  have h := reflected _ (per_c j)
  have e (t : ℝ) : square (Real.pi/3-t)*Real.cos (j*(Real.pi/3-t))= -(square t*Real.cos (j*t)) := by
    rw [reflect,show (j:ℝ)*(Real.pi/3-t)=(Real.pi-(j:ℝ)*t)+(k:ℝ)*(2*Real.pi) by dsimp [j]; push_cast; ring,
      Real.cos_add_nat_mul_two_pi,Real.cos_pi_sub]; ring
  simp only [e] at h
  unfold mean at h; rw [intervalIntegral.integral_neg,neg_div] at h
  change -(cosine square j)=cosine square j at h
  change cosine square j=0; linarith only [h]

theorem sine_odd (k : ℕ) : sine square (6*k+3)=amplitude k := by
  let p := sineQuot k
  let g := fun z : ℝ => z*p.eval (z^2)
  have cg : Continuous g := continuous_id.mul (p.continuous.comp (continuous_id.pow 2))
  have ab (t : ℝ) : square t*Real.sin (3*t)=|Real.sin (3*t)| := by
    unfold square
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have eq (t : ℝ) : square t*Real.sin ((6*k+3:ℕ)*t)=g |Real.sin (3*t)| := by
    rw [show ((6*k+3:ℕ):ℝ)*t=(2*(k:ℝ)+1)*(3*t) by push_cast; ring,←sineQuot_eval,
      ←mul_assoc,ab]; simp [g,p]
  have form (t : ℝ) : g (Real.sin t)=Real.sin ((2*(k:ℝ)+1)*t) := sineQuot_eval k t
  let d := 2*(k:ℝ)+1
  have dp : 0<d := by dsimp [d]; positivity
  have ep : Real.cos (d*(Real.pi/2))=0 := by
    rw [show d*(Real.pi/2)=Real.pi/2+(k:ℝ)*Real.pi by dsimp [d]; ring,Real.cos_add_nat_mul_pi,Real.cos_pi_div_two,mul_zero]
  unfold sine mean
  simp_rw [eq]
  rw [SquareMass.fold g cg]
  simp_rw [form]
  change (4*(∫ t in 0..Real.pi/2, Real.sin (d*t)))/Real.pi=_
  rw [intervalIntegral.integral_comp_mul_left Real.sin dp.ne',mul_zero,integral_sin,Real.cos_zero,ep,sub_zero]
  simp only [smul_eq_mul,mul_one,amplitude]
  dsimp only [d]; rw [div_mul_eq_div_div]; ring

end
end MO136061.SquareSpectrum

end

section

/-! Sharp mode-by-mode caps for oriented Fourier errors. -/

open Finset MeasureTheory MO136061.Geometry MO136061.FourierDeficit MO136061.SquareSpectrum
open MO136061.Normalized

namespace MO136061.DeficitModes
noncomputable section

def cap (j : ℕ) : ℝ := ((j+1)/3 : ℕ)
def mass (f : ℝ → ℝ) := mean (fun t => |Real.sin (3*t)| * |f t|)

theorem square_coeff {j : ℕ} (odd : Odd j) :
    cosine square j=0 ∧ sine square j=coefficients j := by
  by_cases h : 3∣j
  · have mode : j%6=3 := by obtain ⟨l,hl⟩ := odd; omega
    have e : 6*(j/6)+3=j := by omega
    exact ⟨e ▸ cosine_odd (j/6),by rw [coefficients,if_pos mode,←sine_odd,e]⟩
  · have ne : j%6≠3 := by omega
    simpa only [coefficients,if_neg ne] using off_three h

def atom (j i : ℕ) : ℝ := if i=j then 1 else 0

theorem wave_coeff {N j : ℕ} (h : j≤N) (jp : 0<j) {a b : ℕ → ℝ} (a0 : a 0=0) (b0 : b 0=0) :
    cosine (wave N a b) j=a j ∧ sine (wave N a b) j=b j := by
  have az : atom j 0=0 := by simp [atom,jp.ne]
  have cj := ContactMoment.polarized_integral N a b (atom j) 0 a0 b0 az rfl
  have sj := ContactMoment.polarized_integral N a b 0 (atom j) a0 b0 rfl az
  have hj : j∈range (N+1) := mem_range.mpr (by omega)
  have cs (t : ℝ) : wave N (atom j) 0 t=Real.cos (j*t) := by classical simp [wave,atom,ite_mul,hj]
  have sn (t : ℝ) : wave N 0 (atom j) t=Real.sin (j*t) := by classical simp [wave,atom,ite_mul,hj]
  classical
  simp [cs,atom,mul_ite,hj] at cj
  simp [sn,atom,mul_ite,hj] at sj
  unfold cosine sine mean
  constructor <;> apply (div_eq_iff Real.pi_ne_zero).mpr <;> linarith only [cj,sj]

theorem difference {N j : ℕ} (hj : j≤N) (odd : Odd j) {a b : ℕ → ℝ} (ball : Ball N a b) :
    let f := square-wave N a b
    cosine f j= -a j ∧ sine f j=coefficients j-b j := by
  obtain ⟨c,s⟩ := square_coeff odd
  have jp : 0<j := by obtain ⟨k,hk⟩ := odd; omega
  obtain ⟨c',s'⟩ := wave_coeff hj jp ball.1.1 ball.1.2.1
  have qi := (continuous_wave N a b).intervalIntegrable (μ:=volume) 0 (2*Real.pi)
  have si := bounded_integrable square_meas (fun t => (square_abs t).le)
  have eq (g : ℝ → ℝ) (cg : Continuous g) :
      mean (fun t => (square t-wave N a b t)*g t)=mean (fun t => square t*g t)-mean (fun t => wave N a b t*g t) := by
    unfold mean; simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (f:=fun t => square t*g t) (g:=fun t => wave N a b t*g t)
      (si.mul_continuousOn cg.continuousOn) (qi.mul_continuousOn cg.continuousOn),sub_div]
  change mean (fun t => (square t-wave N a b t)*Real.cos (j*t)) = _ ∧
    mean (fun t => (square t-wave N a b t)*Real.sin (j*t)) = _
  rw [eq _ (by fun_prop),eq _ (by fun_prop)]
  change cosine square j-cosine (wave N a b) j=_ ∧ sine square j-sine (wave N a b) j=_
  simp [c,s,c',s']

private theorem drift (k : ℕ) (t p : ℝ) :
    |Real.cos (p+6*(k:ℝ)*t)-Real.cos p|≤2*k*|Real.sin (3*t)| := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v := p+6*(k:ℝ)*t
    have step : |Real.cos (v+6*t)-Real.cos v|≤2*|Real.sin (3*t)| := by
      rw [Real.cos_sub_cos,show (v+6*t-v)/2=3*t by ring]
      simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have l := abs_le.mpr ⟨Real.neg_one_le_sin ((v+6*t+v)/2),Real.sin_le_one _⟩
      nlinarith only [mul_le_mul_of_nonneg_right l (abs_nonneg (Real.sin (3*t)))]
    have tri := abs_sub_le (Real.cos (v+6*t)) (Real.cos v) (Real.cos p)
    rw [show p+6*((k+1:ℕ):ℝ)*t=v+6*t by dsimp [v]; push_cast; ring,Nat.cast_succ]
    change |Real.cos v-Real.cos p|≤_ at ih
    linarith only [tri,step,ih]

private theorem linear_phase {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (j : ℕ) (p : ℝ) :
    mean (fun t => f t*Real.cos ((j:ℝ)*t-p))=Real.cos p*cosine f j+Real.sin p*sine f j := by
  have eq (t : ℝ) : f t*Real.cos ((j:ℝ)*t-p)=Real.cos p*(f t*Real.cos (j*t))+Real.sin p*(f t*Real.sin (j*t)) := by
    rw [Real.cos_sub]; ring
  simp_rw [eq]
  exact linear (fi.mul_continuousOn (by fun_prop)) (fi.mul_continuousOn (by fun_prop)) _ _

private theorem dominate {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (fai : IntervalIntegrable (fun t => |f t|) volume 0 (2*Real.pi))
    (g r : ℝ → ℝ) (cg : Continuous g) (cr : Continuous r) (c : ℝ)
    (zero : mean (fun t => f t*r t)=0) (bound : ∀ t, |g t-r t|≤c*|Real.sin (3*t)|) :
    mean (fun t => f t*g t)≤c*mass f := by
  let x := fun t : ℝ => |Real.sin (3*t)|
  have cx : Continuous x := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs
  have xi := fai.continuousOn_mul cx.continuousOn
  have gi := fi.mul_continuousOn cg.continuousOn
  have ri := fi.mul_continuousOn cr.continuousOn
  have cmp (t : ℝ) : f t*g t-f t*r t≤c*(x t*|f t|) := by
    rw [←mul_sub]
    calc
      _ ≤ |f t*(g t-r t)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (bound t) (abs_nonneg _)).trans_eq (by dsimp [x]; ring)
  have e := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => f t*g t-f t*r t) (g:=fun t => c*(x t*|f t|)) (gi.sub ri) (xi.const_mul c) cmp
  rw [intervalIntegral.integral_sub (f:=fun t => f t*g t) (g:=fun t => f t*r t) gi ri,
    intervalIntegral.integral_const_mul] at e
  have v := div_le_div_of_nonneg_right e Real.pi_pos.le
  rw [sub_div,mul_div_assoc] at v
  change mean (fun t => f t*g t)-mean (fun t => f t*r t)≤c*mass f at v
  simpa only [zero,sub_zero] using v

theorem coordinate_cap {f : ℝ → ℝ} (fi : IntervalIntegrable f volume 0 (2*Real.pi))
    (fai : IntervalIntegrable (fun t => |f t|) volume 0 (2*Real.pi))
    (z1 : cosine f 1=0) (z2 : sine f 1=0) (z3 : cosine f 3=0) (j : ℕ) (odd : Odd j) :
    cosine f j^2+sine f j^2≤(cap j*mass f)^2 := by
  let z : ℂ := ⟨cosine f j,sine f j⟩
  let p := z.arg
  have a : ‖z‖*Real.cos p=cosine f j := Complex.norm_mul_cos_arg z
  have b : ‖z‖*Real.sin p=sine f j := Complex.norm_mul_sin_arg z
  have select := linear_phase fi j p
  have val : mean (fun t => f t*Real.cos ((j:ℝ)*t-p))=‖z‖ := by
    rw [select,←a,←b]
    linear_combination ‖z‖*(Real.sin_sq_add_cos_sq p)
  let g := fun t : ℝ => Real.cos ((j:ℝ)*t-p)
  have cg : Continuous g := by dsimp [g]; fun_prop
  have est : mean (fun t => f t*g t)≤cap j*mass f := by
    obtain ⟨k,hk⟩ := odd
    by_cases mode : j%6=3
    · let l := j/6
      have jv : j=6*l+3 := by dsimp [l]; omega
      have cv : cap j=2*(l:ℝ)+1 := by unfold cap; exact_mod_cast (show (j+1)/3=2*l+1 by omega)
      let r := fun t : ℝ => Real.cos p*Real.cos (3*t)
      apply dominate fi fai g r cg (by dsimp [r]; fun_prop)
      · have line (t : ℝ) : f t*r t=Real.cos p*(f t*Real.cos (3*t)) := by dsimp [r]; ring
        simp_rw [line]; unfold mean
        rw [intervalIntegral.integral_const_mul,mul_div_assoc]; change Real.cos p*cosine f 3=0; rw [z3,mul_zero]
      · intro t
        have eq : (j:ℝ)*t-p=(3*t-p)+6*(l:ℝ)*t := by rw [jv]; push_cast; ring
        have step := drift l t (3*t-p)
        have init : |Real.cos (3*t-p)-r t|≤|Real.sin (3*t)| := by
          rw [Real.cos_sub,show Real.cos (3*t)*Real.cos p+Real.sin (3*t)*Real.sin p-r t=Real.sin (3*t)*Real.sin p by dsimp [r]; ring,abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin p,Real.sin_le_one p⟩)
        have tri := abs_sub_le (Real.cos ((3*t-p)+6*(l:ℝ)*t)) (Real.cos (3*t-p)) (r t)
        dsimp only [g]; rw [eq,cv]; linarith only [step,init,tri]
    · let l := (j+1)/6
      have rep : j=6*l+1 ∨ j+1=6*l := by dsimp [l]; omega
      have cv : cap j=2*(l:ℝ) := by unfold cap; exact_mod_cast (show (j+1)/3=2*l by omega)
      let r0 : ℝ := if j=6*l+1 then 1 else -1
      have jm : (j:ℝ)=6*l+r0 := by
        rcases rep with h|h
        · rw [show r0=1 by simp [r0,h]]
          exact_mod_cast h
        · rw [show r0= -1 by simp [r0,show j≠6*l+1 by omega]]
          exact_mod_cast (show (j:ℤ)=6*(l:ℤ)+ -1 by omega)
      let r := fun t : ℝ => Real.cos (r0*t-p)
      apply dominate fi fai g r cg (by dsimp [r]; fun_prop)
      · have base (v : ℝ) : mean (fun t => f t*Real.cos (t-v))=0 := by
          simpa [z1,z2] using linear_phase fi 1 v
        by_cases test : j=6*l+1
        · simpa [r,r0,test] using base p
        · have rr (t : ℝ) : r t=Real.cos (t- -p) := by
            rw [show r t=Real.cos (-(t- -p)) by dsimp [r,r0]; rw [if_neg test]; congr 1; ring,Real.cos_neg]
          simp_rw [rr]; exact base (-p)
      · intro t
        have eq : (j:ℝ)*t-p=(r0*t-p)+6*(l:ℝ)*t := by rw [jm]; ring
        simpa only [g,r,eq,cv] using drift l t (r0*t-p)
  change mean (fun t => f t*Real.cos ((j:ℝ)*t-p))≤_ at est
  rw [val] at est
  have sq := pow_le_pow_left₀ (norm_nonneg z) est 2
  rw [Complex.sq_norm,Complex.normSq_apply] at sq
  simpa only [z,pow_two] using sq

end
end MO136061.DeficitModes

end

section

/-! Uniform bounds on the *finite* potential of the square wave.
This avoids a convergence or a truncation assumption at the cutoff. -/

open Finset Set Polynomial MO136061.SquareSpectrum MO136061.Normalized
open MO136061.ContactMoment MO136061.WeightedRule MO136061.Geometry

namespace MO136061.SquarePotential
noncomputable section

def term (k : ℕ) (y : ℝ) := weight (6*k+3)*(sineQuot k).eval y/(2*(k:ℝ)+1)
def ratio (m : ℕ) (y : ℝ) := (4/Real.pi)*∑ k ∈ range m, term k y

theorem wave_eq {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) (t : ℝ) :
    wave N 0 (fun j => weight j*coefficients j) t=Real.sin (3*t)*ratio m (y t) := by
  unfold wave
  simp only [Pi.zero_apply,zero_mul,zero_add]
  rw [SineSpace.reduce_sum lo hi _ (fun j _ h => by simp [coefficients,h])]
  unfold ratio
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [coefficients,show (6*k+3)%6=3 by omega,if_true,show (6*k+3)/6=k by omega,
    show ((6*k+3:ℕ):ℝ)*t=(2*(k:ℝ)+1)*(3*t) by push_cast; ring,←sineQuot_eval,amplitude,div_mul_eq_div_div,term,y]
  ring

private theorem angle {v : ℝ} (h : v∈Ioc (0:ℝ) 1) :
    ∃ t, 0<t ∧ t≤Real.pi/2 ∧ Real.sin t^2=v := by
  refine ⟨Real.arcsin (Real.sqrt v),Real.arcsin_pos.mpr (Real.sqrt_pos.mpr h.1),
    Real.arcsin_le_pi_div_two _,?_⟩
  rw [Real.sin_arcsin (by linarith only [Real.sqrt_nonneg v]) (by simpa using Real.sqrt_le_sqrt h.2),Real.sq_sqrt h.1.le]

private theorem lower_quot (k : ℕ) {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    -(2*(k:ℝ)+1)/2≤(sineQuot k).eval v := by
  obtain ⟨t,tp,th,rfl⟩ := angle hv
  let d := 2*(k:ℝ)+1
  have dp : 0<d := by dsimp [d]; positivity
  have sp := Real.sin_pos_of_pos_of_lt_pi tp (by linarith only [th,Real.pi_pos])
  have e := sineQuot_eval k t
  change Real.sin t*_ = Real.sin (d*t) at e
  apply le_of_mul_le_mul_left (a:=Real.sin t) _ sp
  rw [e]
  by_cases h : d*t≤Real.pi
  · exact (mul_nonpos_of_nonneg_of_nonpos sp.le (by dsimp [d] at dp; linarith only [dp])).trans
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos dp tp).le h)
  · have line := mul_le_mul_of_nonneg_left (Real.mul_le_sin tp.le th) dp.le
    have two : 2≤d*((2/Real.pi)*t) := by
      rw [show d*(2/Real.pi*t)=2*(d*t)/Real.pi by ring]
      exact (le_div_iff₀ Real.pi_pos).mpr (by linarith only [lt_of_not_ge h])
    have h2 := two.trans line
    change Real.sin t*(-d/2)≤_
    nlinarith only [h2,Real.neg_one_le_sin (d*t)]

private theorem third_quot {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) : -1≤(sineQuot 1).eval v := by
  obtain ⟨t,tp,th,e⟩ := angle hv
  have sp := Real.sin_pos_of_pos_of_lt_pi tp (by linarith only [th,Real.pi_pos])
  have h := sineQuot_eval 1 t
  norm_num only [Nat.cast_one,show (2*(1:ℝ)+1)=3 by norm_num,Real.sin_three_mul,e] at h
  apply le_of_mul_le_mul_left (a:=Real.sin t) _ sp
  rw [h]
  nlinarith only [mul_nonneg sp.le (sub_nonneg.mpr (show Real.sin t^2≤1 by rw [e]; exact hv.2))]

private theorem tail_weight (k : ℕ) :
    0≤weight (6*(k+2)+3) ∧ weight (6*(k+2)+3) ≤
      (9/40)*(1/((k:ℝ)+2)-1/((k:ℝ)+3)) := by
  have hk := Nat.cast_nonneg (α:=ℝ) k
  unfold weight; push_cast
  have p : 0<(6*((k:ℝ)+2)+3)^2-1 := by nlinarith only [hk,sq_nonneg (k:ℝ)]
  refine ⟨div_nonneg (by norm_num) p.le,?_⟩
  field_simp
  <;> nlinarith only [hk,sq_nonneg (k:ℝ)]

private theorem weight_sum (n : ℕ) : (∑ k ∈ range n, weight (6*(k+2)+3))≤9/80 := by
  have aux (n : ℕ) : (∑ k ∈ range n, weight (6*(k+2)+3))≤(9/40)*(1/2-1/((n:ℝ)+2)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have e : (n:ℝ)+1+2=n+3 := by ring
      rw [e]; linarith only [ih,(tail_weight n).2]
  linarith only [aux n,show 0≤1/((n:ℝ)+2) by positivity]

theorem bounds {m : ℕ} (hm : 2≤m) {v : ℝ} (hv : v∈Ioc (0:ℝ) 1) :
    115/100≤ratio m v ∧ ratio m v≤155/100 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  unfold ratio
  have de : (∑ k ∈ range (n+2), term k v)=(∑ k ∈ range n, term (k+2) v)+term 1 v+term 0 v := by
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
  rw [de]
  have t0 : term 0 v=1 := by norm_num [term,weight,sineQuot]
  have t1 : term 1 v=(sineQuot 1).eval v/30 := by norm_num [term,weight]; ring
  rw [t0,t1]
  have tail (k : ℕ) : -(weight (6*(k+2)+3))/2≤term (k+2) v ∧ term (k+2) v≤weight (6*(k+2)+3) := by
    let d := 2*((k+2:ℕ):ℝ)+1
    let w := weight (6*(k+2)+3)
    have dp : 0<d := by dsimp [d]; positivity
    have wn : 0≤w := (tail_weight k).1
    have l := mul_le_mul_of_nonneg_left (lower_quot (k+2) hv) wn
    have u := mul_le_mul_of_nonneg_left (le_of_abs_le (sineQuot_bound (k+2) ⟨hv.1.le,hv.2⟩)) wn
    exact ⟨(le_div_iff₀ dp).mpr (by change -w/2*d≤w*_; linarith only [l]),
      (div_le_iff₀ dp).mpr u⟩
  have l := Finset.sum_le_sum (s:=range n) (fun k _ => (tail k).1)
  have u := Finset.sum_le_sum (s:=range n) (fun k _ => (tail k).2)
  rw [←Finset.sum_div,Finset.sum_neg_distrib] at l
  have u1 := le_of_abs_le (sineQuot_bound 1 ⟨hv.1.le,hv.2⟩)
  norm_num only [Nat.cast_one] at u1
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos,div_le_iff₀ Real.pi_pos]
  constructor <;> linarith only [l,u,weight_sum n,u1,third_quot hv,Real.pi_gt_d4,Real.pi_lt_d4]

end
end MO136061.SquarePotential

end

section

/-! Quantitative energy of the error, uniformly over all Fourier cutoffs. -/

open Finset MeasureTheory MO136061.Geometry MO136061.FourierDeficit
open MO136061.Normalized MO136061.SquareSpectrum MO136061.DeficitModes

namespace MO136061.DeficitEnergy
noncomputable section

def modes (N : ℕ) := (range (N+1)).filter (fun j => 3≤j ∧ Odd j)
def power (a b : ℕ → ℝ) (j : ℕ) := a j^2+(coefficients j-b j)^2

theorem full {N : ℕ} {a b : ℕ → ℝ} (ball : Ball N a b) :
    score N (-a) (coefficients-b) = ∑ j ∈ modes N, weight j*power a b j := by
  classical
  unfold score modes
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Pi.neg_apply,Pi.sub_apply,even_two.neg_pow,power]
  by_cases ok : 3≤j ∧ Odd j
  · rw [if_pos ok]
  rw [if_neg ok]
  have zero : a j=0 ∧ b j=0 ∧ coefficients j=0 := by
    by_cases jp : j=0
    · subst j; exact ⟨ball.1.1,ball.1.2.1,by norm_num [coefficients]⟩
    by_cases one : j=1
    · subst j; exact ⟨ball.1.2.2.1,ball.1.2.2.2.1,by norm_num [coefficients]⟩
    have e : Even j := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ok; omega
    obtain ⟨A,B⟩ := ball.1.2.2.2.2 j (by simpa using hj) (by omega) e
    refine ⟨A,B,?_⟩
    have nd : j%6≠3 := by rw [Nat.even_iff] at e; omega
    simp [coefficients,nd]
  simp [zero.1,zero.2.1,zero.2.2]

theorem estimates {N : ℕ} (hn : 3≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (orient : a 3=0)
    (small : deficit (wave N a b)≤2) :
    let δ := deficit (wave N a b)
    (∀ j∈modes N, power a b j≤(cap j*δ)^2) ∧
    (∑ j ∈ modes N, power a b j)≤2*Real.sqrt (8*δ) := by
  let q := wave N a b
  let f := square-q
  let δ := deficit q
  have cq := continuous_wave N a b
  have fm : Measurable f := square_meas.sub cq.measurable
  have fb (t : ℝ) : |f t|≤2 := difference_bound ball.2 t
  have fa := continuous_abs.measurable.comp fm
  have fi := bounded_integrable fm fb
  have fai := bounded_integrable fa (fun t => (abs_abs _).le.trans (fb t))
  have z1 := difference (show 1≤N by omega) (by decide : Odd 1) ball
  have z3 := difference hn (by decide : Odd 3) ball
  have A : cosine f 1=0 := by simpa [ball.1.2.2.1] using z1.1
  have B : sine f 1=0 := by simpa [coefficients,ball.1.2.2.2.1] using z1.2
  have C : cosine f 3=0 := by simpa [orient] using z3.1
  have mf : DeficitModes.mass f=δ := rfl
  have caps (j : ℕ) (hj : j∈modes N) : power a b j≤(cap j*δ)^2 := by
    obtain ⟨mem,_,odd⟩ := mem_filter.mp hj
    obtain ⟨ac,bc⟩ := difference (by simpa using mem) odd ball
    have c := coordinate_cap fi fai A B C j odd
    change cosine f j= _ at ac; change sine f j= _ at bc
    simpa only [ac,bc,even_two.neg_pow,power,mf] using c
  refine ⟨caps,?_⟩
  have pos : 0≤δ := div_nonneg (intervalIntegral.integral_nonneg (by positivity)
    (fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  by_cases zd : δ=0
  · have s := Finset.sum_le_sum (s:=modes N) (fun j hj => caps j hj)
    change (∑ j ∈ modes N, power a b j)≤2*Real.sqrt (8*δ)
    simpa only [zd,mul_zero,zero_pow (by decide : 2≠0),sum_const_zero,Real.sqrt_zero] using s
  have part : (∑ j ∈ modes N, power a b j)≤
      ∑ j ∈ range (N+1), (noConstant (cosine f) j^2+noConstant (sine f) j^2) := by
    have same (j : ℕ) (hj : j∈modes N) : power a b j=noConstant (cosine f) j^2+noConstant (sine f) j^2 := by
      obtain ⟨mem,le,odd⟩ := mem_filter.mp hj
      obtain ⟨ac,bc⟩ := difference (by simpa using mem) odd ball
      change cosine f j= _ at ac; change sine f j= _ at bc
      simp [power,noConstant,show j≠0 by omega,ac,bc]
    rw [Finset.sum_congr rfl same]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  exact part.trans ((square_budget N cq ball.2).trans
    (mul_le_mul_of_nonneg_left (SquareMass.square_root cq ball.2 (lt_of_le_of_ne pos (Ne.symm zd)) small) (by norm_num)))

private theorem weights {j : ℕ} (h : 3≤j) : 0≤weight j ∧ weight j*cap j^2≤16/9 := by
  have hj : 3≤(j:ℝ) := by exact_mod_cast h
  have h2 : 9≤(j:ℝ)^2 := by nlinarith only [hj,sq_nonneg ((j:ℝ)-3)]
  have p : 0<(j:ℝ)^2-1 := by linarith only [h2]
  have c : 3*cap j≤(j:ℝ)+1 := by unfold cap; exact_mod_cast (show 3*((j+1)/3)≤j+1 by omega)
  have c0 : 0≤3*cap j := by unfold cap; positivity
  have sq := pow_le_pow_left₀ c0 c 2
  refine ⟨div_nonneg (by norm_num) p.le,?_⟩
  unfold weight; rw [div_mul_eq_mul_div,div_le_iff₀ p]
  nlinarith only [sq,mul_nonneg (sub_nonneg.mpr hj) (by linarith only [hj] : 0≤(j:ℝ)+1)]

private theorem low_count {N : ℕ} {x : ℝ} (p : 0<x) :
    (((modes N).filter (fun j : ℕ => (j:ℝ)≤5/x)).card:ℝ)≤5/(2*x) := by
  classical
  let T := 5/(2*x)
  have pos : 0≤T := by dsimp [T]; positivity
  have subset : (modes N).filter (fun j : ℕ => (j:ℝ)≤5/x) ⊆ (range ⌊T⌋₊).image (fun k => 2*k+3) := by
    intro j hj
    obtain ⟨M,cut⟩ := mem_filter.mp hj
    obtain ⟨_,le,odd⟩ := mem_filter.mp M
    obtain ⟨k,hk⟩ := odd
    have kv : 2*(k-1)+3=j := by omega
    refine mem_image.mpr ⟨k-1,mem_range.mpr ?_,kv⟩
    have cl : (j:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast hk
    have leT : (k:ℝ)≤T := by dsimp [T]; rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ p,cl] at cut; nlinarith only [cut,p]
    have nk := (Nat.le_floor_iff pos).mpr leT
    omega
  have card := (Finset.card_le_card subset).trans Finset.card_image_le
  rw [Finset.card_range] at card
  exact (show (((modes N).filter (fun j : ℕ => (j:ℝ)≤5/x)).card:ℝ)≤(⌊T⌋₊:ℝ) by exact_mod_cast card).trans (Nat.floor_le pos)

theorem bound {N : ℕ} (hn : 3≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (orient : a 3=0)
    (small : deficit (wave N a b)≤85/1000) :
    score N (-a) (coefficients-b)≤(63/10)*deficit (wave N a b)*Real.sqrt (deficit (wave N a b)) := by
  classical
  let δ := deficit (wave N a b)
  have sm : δ≤85/1000 := small
  have pos : 0≤δ := div_nonneg (intervalIntegral.integral_nonneg (by positivity)
    (fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  obtain ⟨caps,budget⟩ := estimates hn ball orient (by linarith only [small])
  rw [full ball]
  by_cases zd : δ=0
  · have zz : deficit (wave N a b)=0 := zd
    rw [zz]; simp only [mul_zero,Real.sqrt_zero]
    apply Finset.sum_nonpos
    intro j hj
    have c := caps j hj; rw [zz,mul_zero,zero_pow (by decide : 2≠0)] at c
    exact mul_nonpos_of_nonneg_of_nonpos (weights (mem_filter.mp hj).2.1).1 c
  let x := Real.sqrt δ
  have xp : 0<x := Real.sqrt_pos.mpr (lt_of_le_of_ne pos (Ne.symm zd))
  have sq : x^2=δ := Real.sq_sqrt pos
  let S := modes N
  let lower := S.filter (fun j : ℕ => (j:ℝ)≤5/x)
  let upper := S.filter (fun j : ℕ => ¬(j:ℝ)≤5/x)
  let f := fun j => weight j*power a b j
  have partition : (∑ j ∈ lower, f j)+(∑ j ∈ upper, f j)=∑ j ∈ S, f j := Finset.sum_filter_add_sum_filter_not _ _ _
  have low (j : ℕ) (hj : j∈lower) : f j≤(16/9)*δ^2 := by
    have M := (mem_filter.mp hj).1
    obtain ⟨wp,wc⟩ := weights (mem_filter.mp M).2.1
    have c := mul_le_mul_of_nonneg_left (caps j M) wp
    exact c.trans (by rw [mul_pow,←mul_assoc]; exact mul_le_mul_of_nonneg_right wc (sq_nonneg _))
  have ls := Finset.sum_le_sum low
  rw [Finset.sum_const,nsmul_eq_mul] at ls
  have cnt := mul_le_mul_of_nonneg_right (low_count (N:=N) xp) (by positivity : 0≤(16/9:ℝ)*δ^2)
  have l : (∑ j ∈ lower, f j)≤(40/9)*δ*x := by
    apply (ls.trans cnt).trans_eq
    rw [←sq]; field_simp; ring
  let K := (8:ℝ)*δ/(25-δ)
  have kp : 0≤K := div_nonneg (by positivity) (by linarith only [sm])
  have high (j : ℕ) (hj : j∈upper) : f j≤K*power a b j := by
    obtain ⟨M,out⟩ := mem_filter.mp hj
    have le : 3≤j := (mem_filter.mp M).2.1
    have jj : 3≤(j:ℝ) := by exact_mod_cast le
    have strict := (div_lt_iff₀ xp).mp (lt_of_not_ge out)
    have sq' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5) strict.le 2
    rw [mul_pow,sq] at sq'
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    change 8/((j:ℝ)^2-1)≤8*δ/(25-δ)
    rw [div_le_div_iff₀ (by nlinarith only [jj,sq_nonneg ((j:ℝ)-3)]) (by linarith only [sm])]
    linarith only [sq']
  have us := Finset.sum_le_sum high
  rw [←Finset.mul_sum] at us
  have part : (∑ j ∈ upper, power a b j)≤∑ j ∈ modes N, power a b j :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have u := us.trans (mul_le_mul_of_nonneg_left (part.trans budget) kp)
  have root : Real.sqrt (8*δ)≤(283/100)*x := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤8)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) xp.le
  have scalar : K≤(322/1000)*δ := by
    change 8*δ/(25-δ)≤_
    apply (div_le_iff₀ (by linarith only [sm])).mpr
    nlinarith only [mul_nonneg pos (sub_nonneg.mpr sm)]
  have fin := mul_le_mul scalar (mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ)≤2))
    (by positivity : 0≤2*Real.sqrt (8*δ)) (by positivity : 0≤(322/1000)*δ)
  change (∑ j ∈ S, f j)≤(63/10)*δ*x
  rw [←partition]
  nlinarith only [l,u,fin,mul_nonneg pos xp.le]

end
end MO136061.DeficitEnergy

end

section

/-! Quantitative distance of every competitive oriented polynomial from the square wave. -/

open Set Finset MeasureTheory MO136061.Geometry MO136061.FourierDeficit
open MO136061.Normalized MO136061.SquareSpectrum MO136061.SymmetricOptimizer

namespace MO136061.SquareCloseness
noncomputable section

private theorem point (q : ℝ → ℝ) (h : ∀ t, |q t|≤1) (t : ℝ) :
    Real.sin (3*t)*(square t-q t)=|Real.sin (3*t)| * |square t-q t| := by
  rw [SquareMass.weighted_identity h, mul_sub]
  unfold square; split_ifs with s
  · rw [abs_of_nonneg s,mul_one]
  · rw [abs_of_neg (lt_of_not_ge s),mul_neg_one]

theorem pairing {m N : ℕ} (hm : 2≤m) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {a b : ℕ → ℝ} (ball : Ball N a b) :
    (115/100)*deficit (wave N a b)≤loss N coefficients b ∧
    loss N coefficients b≤(155/100)*deficit (wave N a b) := by
  let q := wave N a b
  let f := square-q
  let G := wave N 0 (fun j => weight j*coefficients j)
  let d := fun t : ℝ => |Real.sin (3*t)| * |f t|
  have cq := continuous_wave N a b
  have fm : Measurable f := square_meas.sub cq.measurable
  have fb (t : ℝ) : |f t|≤2 := difference_bound ball.2 t
  have fi := bounded_integrable fm fb
  have ai := bounded_integrable (continuous_abs.measurable.comp fm) (fun t => (abs_abs _).le.trans (fb t))
  have si : Continuous (fun t : ℝ => |Real.sin (3*t)|) := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs
  have di : IntervalIntegrable d volume 0 (2*Real.pi) := ai.continuousOn_mul si.continuousOn
  have prod := fi.mul_continuousOn (continuous_wave N 0 (fun j => weight j*coefficients j)).continuousOn
  have eq : mean (fun t => f t*G t)=loss N coefficients b := by
    rw [mean_wave N fi]; unfold loss
    apply Finset.sum_congr rfl
    intro j hj; simp only [Pi.zero_apply,zero_mul,zero_add]
    by_cases mode : j%6=3
    · have odd : Odd j := by rw [Nat.odd_iff]; omega
      have s := (DeficitModes.difference (by simpa using hj) odd ball).2
      change sine f j= _ at s
      rw [s]; ring
    · simp [coefficients,mode]
  have bounds (t : ℝ) : 115/100*d t≤f t*G t ∧ f t*G t≤155/100*d t := by
    have eq' : f t*G t=SquarePotential.ratio m (WeightedRule.y t)*d t := by
      dsimp only [G]; rw [SquarePotential.wave_eq lo hi]
      calc
        _ = SquarePotential.ratio m (WeightedRule.y t)*(Real.sin (3*t)*(square t-q t)) := by dsimp only [f,Pi.sub_apply]; ring
        _ = _ := by rw [point q ball.2]; rfl
    rw [eq']
    by_cases z : Real.sin (3*t)=0
    · simp [d,z]
    have yp : 0<WeightedRule.y t := sq_pos_of_ne_zero z
    obtain ⟨l,u⟩ := SquarePotential.bounds hm ⟨yp,(WeightedRule.yr t).2⟩
    have dn : 0≤d t := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    exact ⟨mul_le_mul_of_nonneg_right l dn,mul_le_mul_of_nonneg_right u dn⟩
  have l := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => (115/100)*d t) (g:=fun t => f t*G t) (di.const_mul _) prod (fun t => (bounds t).1)
  have u := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => f t*G t) (g:=fun t => (155/100)*d t) prod (di.const_mul _) (fun t => (bounds t).2)
  rw [intervalIntegral.integral_const_mul] at l u
  have left := div_le_div_of_nonneg_right l Real.pi_pos.le
  have right := div_le_div_of_nonneg_right u Real.pi_pos.le
  rw [mul_div_assoc] at left right
  rw [←eq]; exact ⟨left,right⟩

theorem score_bound {N : ℕ} (hn : 3≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (orient : a 3=0) :
    3*score N a b≤2+2*b 3^2 := by
  let p := fun j => a j^2+b j^2
  have each (j : ℕ) (hj : j∈range (N+1)) :
      3*(weight j*p j)≤p j+(if j=3 then 2*b 3^2 else 0) := by
    by_cases three : j=3
    · subst j; norm_num [weight,p,orient]; linarith
    rw [if_neg three,add_zero]
    by_cases small : j<5
    · have zero : a j=0 ∧ b j=0 := by
        by_cases z : j=0
        · subst j; exact ⟨ball.1.1,ball.1.2.1⟩
        by_cases u : j=1
        · subst j; exact ⟨ball.1.2.2.1,ball.1.2.2.2.1⟩
        exact ball.1.2.2.2.2 j (by simpa using hj) (by omega) (by rw [Nat.even_iff]; omega)
      simp [p,zero.1,zero.2]
    have H : 5≤(j:ℝ) := by exact_mod_cast Nat.le_of_not_gt small
    have sq : 25≤(j:ℝ)^2 := by nlinarith only [H,sq_nonneg ((j:ℝ)-5)]
    have w : 3*weight j≤1 := by unfold weight; rw [←mul_div_assoc,div_le_iff₀ (by linarith only [sq])]; linarith only [sq]
    rw [←mul_assoc]
    exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) w
  have s := Finset.sum_le_sum each
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (mem_range.mpr (by omega : 3<N+1))] at s
  exact s.trans (add_le_add_left (FourierBall.budget ball) _)

private theorem bootstrap {δ L : ℝ} (dp : 0≤δ) (large : 19≤L) (small : δ≤85/1000)
    (ineq : (23/10-(63/10)*Real.sqrt δ)*δ ≤ (3255/1000)/L^2) : δ≤(185/100)/L^2 := by
  have lp : 0<L^2 := sq_pos_of_pos (by linarith only [large])
  have root := Real.sq_sqrt dp
  have rp := Real.sqrt_nonneg δ
  let D := δ*L^2
  have dp' : 0≤D := mul_nonneg dp lp.le
  have re := (le_div_iff₀ lp).mp ineq
  have re' : (23/10-(63/10)*Real.sqrt δ)*D≤3255/1000 := by dsimp only [D]; linarith only [re]
  have step (B r c : ℝ) (bh : δ≤B) (br : B≤r^2) (r0 : 0≤r) (c0 : 0<c)
      (num : 3255/1000≤c*(23/10-(63/10)*r)) (den : 0<23/10-(63/10)*r) : D≤c := by
    have x := (sq_le_sq₀ rp r0).mp (root.trans_le (bh.trans br))
    have mult := mul_le_mul_of_nonneg_right (show 23/10-(63/10)*r≤23/10-(63/10)*Real.sqrt δ by linarith only [x]) dp'
    exact le_of_mul_le_mul_left (by linarith only [mult,re',num] : (23/10-(63/10)*r)*D≤(23/10-(63/10)*r)*c) den
  have lift (c : ℝ) (hc : D≤c) : δ≤c/361 := by
    have sq : 361≤L^2 := by nlinarith only [large,sq_nonneg (L-19)]
    dsimp [D] at hc
    linarith only [hc,mul_le_mul_of_nonneg_left sq dp]
  have first := step _ (292/1000) (71/10) small (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have second := step _ (141/1000) (232/100) (lift _ first) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have third := step _ (81/1000) (185/100) (lift _ second) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (le_div_iff₀ lp).mpr third

/-- Every oriented polynomial at least as competitive as the reference
profile lies within the same explicit deficit at every cutoff N ≥ 105. -/
theorem competitive {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {a b : ℕ → ℝ} (ball : Ball N a b) (orient : a 3=0) (nonneg : 0≤b 3)
    {c : ℕ → ℝ} (reference : Ball N 0 (SineSpace.lift m c))
    (value : ((m:ℝ)+1)*c 0*Real.sin (ReferenceScore.halfstep m)=2*Real.cos (ReferenceScore.halfstep m))
    (comp : score N 0 (SineSpace.lift m c)≤score N a b) :
    deficit (wave N a b)≤(185/100)/((m:ℝ)+1)^2 := by
  let C := SineSpace.lift m c
  let L := (m:ℝ)+1
  let δ := deficit (wave N a b)
  have d0 : 0≤δ := div_nonneg (intervalIntegral.integral_nonneg (by positivity)
    (fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  have hm : 2≤m := by omega
  have hn : 3≤N := by omega
  have L19 : (19:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have lp : 0<L^2 := sq_pos_of_pos (by linarith only [L19])
  have c3 : C 3=c 0 := by simp [C,SineSpace.lift,show 0<m by omega]
  have dc := ReferenceScore.deficit large value
  change 4/Real.pi-c 0<(105/100)/L^2 at dc
  have dref : deficit (wave N 0 C)=4/Real.pi-c 0 := by
    rw [SquareMass.value (continuous_wave _ _ _) reference.2,(DeficitModes.wave_coeff hn (by decide) reference.1.1 reference.1.2.1).2]
    change 4/Real.pi-C 3=_; rw [c3]
  have dw : δ=4/Real.pi-b 3 := by
    rw [show δ=4/Real.pi-sine (wave N a b) 3 from SquareMass.value (continuous_wave _ _ _) ball.2,
      (DeficitModes.wave_coeff hn (by decide) ball.1.1 ball.1.2.1).2]
  have dlim : (105/100)/L^2<(3/1000:ℝ) := by
    rw [div_lt_iff₀ lp]; nlinarith only [L19,sq_nonneg (L-19)]
  have cl : 127/100<c 0 := by
    have pi : (1273/1000:ℝ)<4/Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_d4])
    linarith only [pi,dc,dlim]
  have bound : c 0^2≤score N a b := by
    have nonneg' (j : ℕ) : 0≤weight j*((0:ℕ → ℝ) j^2+C j^2) := by
      by_cases z : j=0
      · subst j; simp [C,SineSpace.lift]
      have le : 1≤(j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
      exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith only [le,sq_nonneg ((j:ℝ)-1)])) (by positivity)
    have h := Finset.single_le_sum (f:=fun j => weight j*((0:ℕ → ℝ) j^2+C j^2))
      (fun j _ => nonneg' j) (mem_range.mpr (by omega : 3<N+1))
    change weight 3*((0:ℕ → ℝ) 3^2+C 3^2)≤score N 0 C at h
    simpa only [Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add,c3,show weight 3=1 by norm_num [weight],one_mul] using h.trans comp
  have sb := score_bound hn ball orient
  have small : δ≤85/1000 := by
    have pi : 4/Real.pi<(1274/1000:ℝ) := (div_lt_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_d4])
    have bc : (119/100:ℝ)≤b 3 := by
      have cr := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤127/100) cl.le 2
      apply (sq_le_sq₀ (by norm_num) nonneg).mp; linarith only [cr,sb,bound]
    linarith only [dw,bc,pi]
  have err := DeficitEnergy.bound hn ball orient small
  have p := pairing hm lo hi ball
  have r := pairing hm lo hi reference
  have e := polarization N coefficients a b
  have ref := polarization N coefficients 0 C
  have eq : score N (-a) (coefficients-b)=score N a (coefficients-b) := by simp [score]
  rw [eq] at err
  have ref_nonneg := nonneg_score (N:=N) (a:=(0:ℕ → ℝ)) (b:=coefficients-C) rfl
    (by simp [coefficients,C,SineSpace.lift])
  rw [dref] at r
  apply bootstrap d0 L19 small
  change (23/10-63/10*Real.sqrt δ)*δ≤3255/1000/L^2
  have rr : (155/100)*(4/Real.pi-c 0)≤(155/100)*((105/100)/L^2) := mul_le_mul_of_nonneg_left dc.le (by norm_num)
  have low : (115/100)*δ≤loss N coefficients b := p.1
  change _≤63/10*δ*Real.sqrt δ at err
  change score N 0 C≤_ at comp
  have cross : 2*loss N coefficients b-score N a (coefficients-b)≤2*loss N coefficients C := by
    linarith only [e,ref,ref_nonneg,comp]
  have r' : loss N coefficients C≤(155/100)*((105/100)/L^2) := r.2.trans rr
  calc
    _ ≤ 2*loss N coefficients b-score N a (coefficients-b) := by linarith only [low,err]
    _ ≤ 2*loss N coefficients C := cross
    _ ≤ 2*((155/100)*((105/100)/L^2)) := by linarith only [r']
    _ = _ := by ring

end
end MO136061.SquareCloseness

end

section

/-! Parseval and the evaluation bound for the parity-constrained angular bands. -/

open Polynomial Finset Complex MeasureTheory MO136061.GlobalFactor
open scoped ComplexConjugate

namespace MO136061.BandNorm
noncomputable section

def mass (f : ℝ → ℝ) := (∫ t in 0..2*Real.pi, f t)/(2*Real.pi)

private theorem norm_repr (k : ℕ) (P : ℂ[X]) (t : ℝ) :
    ‖band k P t‖=‖P.eval (phase t^2)‖ := by simp [band,norm_div,norm_pow,phase,Complex.norm_exp_ofReal_mul_I]

private theorem eval_repr (k : ℕ) (P : ℂ[X]) (hp : P.natDegree≤k) (z : ℂ) :
    P.eval z=∑ i ∈ range (k+1), P.coeff i*z^i := by
  conv_lhs => rw [P.as_sum_range' (k+1) (by omega)]
  simp only [eval_finsetSum,eval_monomial]

private def trig (q : ℤ) (b : ℂ) (t : ℝ) :=
  b.re*Real.cos (q*t)-b.im*Real.sin (q*t)

private theorem trig_cont (q : ℤ) (b : ℂ) : Continuous (trig q b) := by unfold trig; fun_prop

private theorem integrate (q : ℤ) (b : ℂ) :
    (∫ t in 0..2*Real.pi, trig q b t)=if q=0 then 2*Real.pi*b.re else 0 := by
  by_cases z : q=0
  · simp [z,trig,intervalIntegral.integral_const,smul_eq_mul]
  rw [if_neg z]
  let f := fun t : ℝ => b.re*Real.sin (q*t)+b.im*Real.cos (q*t)
  have der (t : ℝ) : HasDerivAt f ((q:ℝ)*trig q b t) t := by
    have dt := (hasDerivAt_id t).const_mul (q:ℝ)
    convert (((Real.hasDerivAt_sin _).comp t dt).const_mul b.re).add
      (((Real.hasDerivAt_cos _).comp t dt).const_mul b.im) using 1 <;>
      first | rfl | (dsimp [trig]; ring)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*Real.pi) (fun t _ => der t)
    ((continuous_const.mul (trig_cont q b)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at e
  have s : Real.sin (q*(2*Real.pi))=0 := by simpa using Real.sin_add_int_mul_two_pi 0 q
  have c : Real.cos (q*(2*Real.pi))=1 := by simpa using Real.cos_add_int_mul_two_pi 0 q
  simp only [f,s,c,mul_zero,Real.sin_zero,Real.cos_zero,mul_one,zero_add,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (Int.cast_ne_zero.mpr z)

theorem parseval (d : ℕ) (P : ℂ[X]) (hp : P.natDegree≤d) :
    mass (fun t => ‖band d P (3*t)‖^2)=∑ j ∈ range (d+1), ‖P.coeff j‖^2 := by
  let S := range (d+1)
  let a := P.coeff
  let v := fun (i j : ℕ) => (6:ℤ)*((i:ℤ)-j)
  let b := fun i j : ℕ => a i*conj (a j)
  have eq (t : ℝ) : ‖band d P (3*t)‖^2=∑ i ∈ S, ∑ j ∈ S, trig (v i j) (b i j) t := by
    rw [norm_repr,Complex.sq_norm]
    have nrm (z : ℂ) : Complex.normSq z=(z*conj z).re := by rw [Complex.mul_conj,Complex.ofReal_re]
    rw [nrm,eval_repr d P hp,map_sum]
    simp only [Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [OrbitNorm.cross,FejerRiesz.circle_value]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
      Complex.mul_im,I_re,I_im,mul_zero,zero_mul,sub_zero,mul_one,add_zero,zero_add]
    have angle : ((2*((i:ℤ)-j):ℤ):ℝ)*(3*t)=((v i j:ℤ):ℝ)*t := by dsimp [v]; push_cast; ring
    rw [angle]; rfl
  have hcont (i : ℕ) : Continuous (fun t => ∑ j ∈ S, trig (v i j) (b i j) t) :=
    continuous_finsetSum _ (fun j _ => trig_cont _ _)
  have row (i : ℕ) (hi : i∈S) :
      (∑ j ∈ S, (if v i j=0 then 2*Real.pi*(b i j).re else 0))=2*Real.pi*‖a i‖^2 := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [v,b,Complex.mul_conj,Complex.sq_norm]
    · intro j _ ne; rw [if_neg]; dsimp [v]; omega
  unfold mass
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (f:=fun i t => ∑ j ∈ S, trig (v i j) (b i j) t)
    (fun i _ => (hcont i).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (f:=fun j t => trig (v _ j) (b _ j) t)
    (fun _ _ => (trig_cont _ _).intervalIntegrable _ _),integrate]
  rw [Finset.sum_congr rfl row,←Finset.mul_sum,mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*Real.pi≠0)]

theorem evaluation (d : ℕ) (P : ℂ[X]) (hp : P.natDegree≤d) (s : ℝ) :
    ‖band d P s‖^2≤((d:ℝ)+1)*mass (fun t => ‖band d P (3*t)‖^2) := by
  rw [parseval d P hp,norm_repr,eval_repr d P hp]
  have bound := norm_sum_le (range (d+1)) (fun j => P.coeff j*(phase s^2)^j)
  simp only [norm_mul,norm_pow,phase,Complex.norm_exp_ofReal_mul_I,one_pow,mul_one] at bound
  apply (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
  have c := Finset.sum_mul_sq_le_sq_mul_sq (range (d+1)) (fun _ => (1:ℝ)) (fun j => ‖P.coeff j‖)
  simpa using c

def uniform (m : ℕ) : ℂ[X] := ∑ j ∈ range (m+1), monomial j (1/((m:ℂ)+1))

theorem uniform_degree (m : ℕ) : (uniform m).natDegree≤m := by
  apply natDegree_sum_le_of_forall_le
  intro j hj; exact (natDegree_monomial_le _).trans (by simpa using hj)

theorem uniform_mass (m : ℕ) : mass (fun t => ‖band m (uniform m) (3*t)‖^2)=1/((m:ℝ)+1) := by
  rw [parseval _ _ (uniform_degree m)]
  have den : ‖(m:ℂ)+1‖=(m:ℝ)+1 := by
    rw [show (m:ℂ)+1=(((m:ℝ)+1:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simp only [uniform,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
  have same (j : ℕ) (hj : j∈range (m+1)) :
      ‖if j<m+1 then 1/((m:ℂ)+1) else 0‖^2=(1/((m:ℝ)+1))^2 := by
    rw [if_pos (mem_range.mp hj),norm_div,norm_one,den]
  rw [Finset.sum_congr rfl same,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
  field_simp

end
end MO136061.BandNorm

end

section

/-! Real and complex polynomial descriptions of the adaptive contact kernel. -/

open Polynomial Complex Set Finset MeasureTheory MO136061.GlobalFactor MO136061.WeightedRule MO136061.BandNorm
open scoped ComplexConjugate

namespace MO136061.AdaptiveFrame
noncomputable section

def atom (r : ℝ) : ℂ[X] := X+C (1/(4*(r:ℂ)))*(X-1)^2
def linear : ℂ[X] := C (1/2)*(X+1)
def product : List ℝ → ℂ[X]
  | [] => 1
  | r::rs => atom r*product rs
def polynomial (rs : List ℝ) (e : ℕ) : ℂ[X] := product rs*linear^e
def envelope (rs : List ℝ) (e : ℕ) (s : ℝ) : ℝ :=
  Real.cos s^e*(Stieltjes.nodes rs).eval (Real.sin s^2)

theorem nodes_degree (rs : List ℝ) : (Stieltjes.nodes rs).natDegree≤rs.length := by
  induction rs with
  | nil => simp [Stieltjes.nodes]
  | cons r rs ih =>
    have h : (Stieltjes.factor r).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1) (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp))
    exact natDegree_mul_le.trans ((Nat.add_le_add h ih).trans (by simp; omega))

theorem node_origin (rs : List ℝ) : (Stieltjes.nodes rs).eval 0=1 := by
  induction rs with | nil => simp [Stieltjes.nodes] | cons r rs ih => simp [Stieltjes.nodes,Stieltjes.factor,ih]

private theorem atom_degree (r : ℝ) : (atom r).natDegree≤2 := by
  have sub : (X-1:ℂ[X]).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) (by simp)
  have d : ((X-1:ℂ[X])^2).natDegree≤2 := by rw [natDegree_pow]; omega
  unfold atom
  apply (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans d))

theorem size (rs : List ℝ) (e : ℕ) : (polynomial rs e).natDegree≤2*rs.length+e := by
  have prod : (product rs).natDegree≤2*rs.length := by
    induction rs with
    | nil => simp [product]
    | cons r rs ih => exact natDegree_mul_le.trans ((Nat.add_le_add (atom_degree _) ih).trans (by simp; omega))
  have lm : linear.natDegree≤1 := (natDegree_C_mul_le (1/2:ℂ) (X+1)).trans
    (natDegree_add_le_of_le (m:=1) (n:=1) (by simp) (by simp))
  apply natDegree_mul_le.trans (Nat.add_le_add prod ?_)
  rw [natDegree_pow]; simpa using Nat.mul_le_mul_left e lm

theorem origin (rs : List ℝ) (e : ℕ) : (polynomial rs e).eval 1=1 := by
  have prod : (product rs).eval 1=1 := by
    induction rs with | nil => simp [product] | cons r rs ih => simp [product,atom,ih]
  norm_num [polynomial,prod,linear]

theorem frame_cont (rs : List ℝ) (e : ℕ) : Continuous (envelope rs e) :=
  (Real.continuous_cos.pow e).mul ((Stieltjes.nodes rs).continuous.comp (Real.continuous_sin.pow 2))

private theorem values (s : ℝ) :
    (phase s)^2-1=2*I*(Real.sin s:ℂ)*phase s ∧ (phase s)^2+1=2*(Real.cos s:ℂ)*phase s := by
  rw [phase,FejerRiesz.circle_value]
  have tr : (Real.sin s:ℂ)^2+(Real.cos s:ℂ)^2=1 := by exact_mod_cast Real.sin_sq_add_cos_sq s
  constructor
  · ring_nf; rw [Complex.I_sq]; linear_combination tr
  · ring_nf; rw [Complex.I_sq]; linear_combination -tr

theorem represented (rs : List ℝ) (e : ℕ) (s : ℝ) (p : ∀ r∈rs, 0<r) :
    (envelope rs e s:ℂ)=band (2*rs.length+e) (polynomial rs e) s := by
  let z := phase s
  have zn : z≠0 := Complex.exp_ne_zero _
  have vals := values s
  have aa (r : ℝ) (hr : 0<r) : (atom r).eval (z^2)=(z^2)*((Stieltjes.factor r).eval (Real.sin s^2):ℝ) := by
    simp only [atom,Stieltjes.factor,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_pow,eval_one,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
    rw [show z^2-1=2*I*(Real.sin s:ℂ)*z from vals.1]
    field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']; ring_nf; rw [Complex.I_sq]; ring
  have P : (product rs).eval (z^2)=z^(2*rs.length)*((Stieltjes.nodes rs).eval (Real.sin s^2):ℝ) := by
    induction rs with
    | nil => simp [product,Stieltjes.nodes]
    | cons r rs ih =>
      rw [product,eval_mul,aa _ (p _ (by simp)),ih (fun x hx => p x (List.mem_cons_of_mem _ hx))]
      simp only [Stieltjes.nodes,eval_mul,List.length_cons,Nat.mul_add,Nat.mul_one,pow_add,Complex.ofReal_mul]
      ring
  have L : linear.eval (z^2)=(Real.cos s:ℂ)*z := by
    simp only [linear,eval_mul,eval_C,eval_add,eval_X,eval_one]
    rw [show z^2+1=2*(Real.cos s:ℂ)*z from vals.2]; ring
  change (envelope rs e s:ℂ)=(polynomial rs e).eval (z^2)/z^(2*rs.length+e)
  rw [eq_div_iff (pow_ne_zero _ zn)]
  simp only [envelope,polynomial,eval_mul,eval_pow,Complex.ofReal_mul,Complex.ofReal_pow,P,L,pow_add,mul_pow]
  ring

def fullNodes (rs : List ℝ) (endpoint : Bool) : List ℝ := rs++rs++(if endpoint then [1] else [])
def parity (endpoint : Bool) : ℕ := if endpoint then 1 else 0

theorem full_length (rs : List ℝ) (e : Bool) : (fullNodes rs e).length=2*rs.length+parity e := by
  cases e <;> simp [fullNodes,parity] <;> omega

private theorem nodes_append (r s : List ℝ) : Stieltjes.nodes (r++s)=Stieltjes.nodes r*Stieltjes.nodes s := by
  induction r with
  | nil => simp [Stieltjes.nodes]
  | cons a r ih => simp [Stieltjes.nodes,ih,mul_assoc]

theorem real_square (rs : List ℝ) (e : Bool) (s : ℝ) :
    envelope rs (parity e) s^2=(Stieltjes.nodes (fullNodes rs e)).eval (Real.sin s^2) := by
  have h := Real.sin_sq_add_cos_sq s
  cases e
  · simp [envelope,parity,fullNodes,nodes_append,pow_two]
  · simp [envelope,parity,fullNodes,nodes_append,Stieltjes.nodes,Stieltjes.factor]
    linear_combination ((Stieltjes.nodes rs).eval (Real.sin s^2))^2*h

theorem zero_node (rs : List ℝ) (p : ∀ r∈rs, 0<r) {x : ℝ} (mem : x∈rs) :
    (Stieltjes.nodes rs).eval x=0 := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rcases List.mem_cons.mp mem with rfl|hr
    · simp [Stieltjes.nodes,Stieltjes.factor,(p x (by simp)).ne']
    · simp [Stieltjes.nodes,ih (fun t ht => p t (List.mem_cons_of_mem _ ht)) hr]

end
end MO136061.AdaptiveFrame

end

section

/-! The equally weighted Fourier vector is a normalized test function for
both parities of the contact rule. -/

open Finset Set Complex Polynomial MO136061.GlobalFactor MO136061.BandNorm
open MO136061.ContactMoment MO136061.AdaptiveFrame

namespace MO136061.UniformFrame
noncomputable section

private theorem unit_sum (m : ℕ) (s : ℝ) :
    (((Chebyshev.U ℝ m).eval (Real.cos s):ℝ):ℂ)*(phase s)^m=
      ∑ j ∈ range (m+1), ((phase s)^2)^j := by
  let z := phase s
  have nz : z≠0 := Complex.exp_ne_zero _
  have unit : 2*(Real.cos s:ℂ)*z=z^2+1 := by
    dsimp [z,phase]; rw [FejerRiesz.circle_value]
    have tr : (Real.sin s:ℂ)^2+(Real.cos s:ℂ)^2=1 := by exact_mod_cast Real.sin_sq_add_cos_sq s
    ring_nf; rw [Complex.I_sq]; linear_combination tr
  change (((Chebyshev.U ℝ m).eval (Real.cos s):ℝ):ℂ)*z^m=_
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [Chebyshev.U_one,Finset.sum_range_succ,add_comm] using unit
  | more k a b =>
    have recur : Chebyshev.U ℝ (↑(k+2:ℕ):ℤ)=2*X*Chebyshev.U ℝ (↑(k+1:ℕ):ℤ)-Chebyshev.U ℝ k := by
      simpa using Chebyshev.U_add_two ℝ (k:ℤ)
    rw [recur,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    change (2*(Real.cos s:ℂ)*_ - _)*z^(k+2)=∑ j ∈ range (k+2+1), (z^2)^j
    have step : (∑ j ∈ range (k+2+1), (z^2)^j)=
        (z^2+1)*(∑ j ∈ range (k+1+1), (z^2)^j)-z^2*(∑ j ∈ range (k+1), (z^2)^j) := by
      simp only [Finset.sum_range_succ,pow_succ]
      ring
    rw [step,←a,←b,←unit,pow_succ,pow_succ]
    ring

theorem band_value (m : ℕ) (s : ℝ) :
    band m (uniform m) s=(((Chebyshev.U ℝ m).eval (Real.cos s)/((m:ℝ)+1):ℝ):ℂ) := by
  have zn : phase s≠0 := Complex.exp_ne_zero _
  rw [band,div_eq_iff (pow_ne_zero _ zn)]
  simp only [uniform,eval_finsetSum,eval_monomial,←Finset.mul_sum,←unit_sum,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  ring

private def tpoly (k : ℕ) : ℝ[X] := (Chebyshev.U ℝ k).comp (1-C 2*X)

def comparator (k : ℕ) (e : Bool) : ℝ[X] :=
  if e then C (2/((2*k+2:ℕ):ℝ))*tpoly k else C (1/((2*k+1:ℕ):ℝ))*sineQuot k

theorem degree (k : ℕ) (e : Bool) : (comparator k e).natDegree≤k := by
  cases e
  · exact (natDegree_C_mul_le _ _).trans (sineQuot_degree _)
  · apply (natDegree_C_mul_le _ _).trans
    have h : (1-C (2:ℝ)*X).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1)
      (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
    apply natDegree_comp_le.trans
    rw [Chebyshev.natDegree_U_natCast]
    simpa using Nat.mul_le_mul_left k h

theorem real_value (k : ℕ) (e : Bool) (s : ℝ) :
    Real.cos s^(parity e)*(comparator k e).eval (Real.sin s^2)=
      (Chebyshev.U ℝ (2*k+parity e)).eval (Real.cos s)/((2*k+parity e:ℕ)+1:ℝ) := by
  let f := fun t => Real.cos (3*t)^(parity e)*(comparator k e).eval (Real.sin (3*t)^2)
  let g := fun t => (Chebyshev.U ℝ (2*k+parity e)).eval (Real.cos (3*t))/((2*k+parity e:ℕ)+1:ℝ)
  have cf : Continuous f := by dsimp [f]; fun_prop
  have cg : Continuous g := by dsimp [g]; fun_prop
  have eq (t : ℝ) : Real.sin (3*t)*f t=Real.sin (3*t)*g t := by
    let u := 3*t
    have sine := Chebyshev.U_real_cos u (↑(2*k+parity e:ℕ):ℤ)
    have angle : Real.cos (2*u)=1-2*Real.sin u^2 := by
      rw [Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq u]
    have extra := Chebyshev.U_real_cos (2*u) (k:ℤ)
    rw [angle,Real.sin_two_mul] at extra
    dsimp only [f,g]; change Real.sin u*(Real.cos u^(parity e)*(comparator k e).eval (Real.sin u^2))=
      Real.sin u*((Chebyshev.U ℝ (2*k+parity e)).eval (Real.cos u)/((2*k+parity e:ℕ)+1:ℝ))
    cases e
    · simp only [parity,comparator,Bool.false_eq_true,if_false,Nat.add_zero,pow_zero,one_mul,eval_mul,eval_C] at sine ⊢
      simp only [Int.cast_natCast] at sine
      have arg : (((2*k:ℕ):ℝ)+1)*u=(2*(k:ℝ)+1)*u := by push_cast; ring
      rw [arg] at sine
      rw [show ((2*k+1:ℕ):ℝ)=((2*k:ℕ):ℝ)+1 by push_cast; rfl]
      have comp := (sineQuot_eval k u).trans sine.symm
      calc
        _ = (Real.sin u*(sineQuot k).eval (Real.sin u^2))/(((2*k:ℕ):ℝ)+1) := by ring
        _ = _ := by rw [comp]; push_cast; ring
    · simp only [parity,comparator,if_true,pow_one,eval_mul,eval_C,tpoly,eval_comp,eval_sub,eval_one,eval_X] at sine ⊢
      simp only [Int.cast_natCast] at extra sine
      have arg : (((2*k+1:ℕ):ℝ)+1)*u=((k:ℝ)+1)*(2*u) := by push_cast; ring
      rw [arg] at sine
      rw [show ((2*k+2:ℕ):ℝ)=((2*k+1:ℕ):ℝ)+1 by push_cast; ring]
      have comp := extra.trans sine.symm
      calc
        _ = ((Chebyshev.U ℝ k).eval (1-2*Real.sin u^2)*(2*Real.sin u*Real.cos u))/(((2*k+1:ℕ):ℝ)+1) := by ring
        _ = _ := by rw [comp]; push_cast; ring
  have out := GlobalFactor.cancel_sine cf cg eq (s/3)
  simpa only [f,g,show 3*(s/3)=s by ring] using out

theorem at_zero (k : ℕ) (e : Bool) : (comparator k e).eval 0=1 := by
  have h := real_value k e 0
  simp only [Real.cos_zero,Real.sin_zero,zero_pow (by decide : 2≠0),one_pow,one_mul,Chebyshev.U_eval_one,Int.cast_natCast] at h
  push_cast at h
  rwa [div_self (by positivity)] at h

end
end MO136061.UniformFrame

end

section

/-! Minimum norm of the adaptive nodal product and its uniform pointwise bound. -/

open Set Finset Polynomial MeasureTheory MO136061.AdaptiveFrame MO136061.WeightedRule MO136061.BandNorm
namespace MO136061.KernelMinimum
noncomputable section

def sample (r : List ℝ) (e : Bool) : Finset ℝ := if e then insert 1 r.toFinset else r.toFinset

theorem inside (r : List ℝ) (e : Bool) (p : ∀ x∈r, x∈Ioo (0:ℝ) 1) :
    ∀ x∈sample r e, x∈Ioc (0:ℝ) 1 := by
  intro x hx
  cases e
  · exact Ioo_subset_Ioc_self (p x (List.mem_toFinset.mp hx))
  · rcases Finset.mem_insert.mp hx with rfl|h
    · exact ⟨zero_lt_one,le_rfl⟩
    · exact Ioo_subset_Ioc_self (p x (List.mem_toFinset.mp h))

private def base (r : List ℝ) (e : Bool) (D : ℝ[X]) :=
  (1-X)^parity e*Stieltjes.nodes r*(Stieltjes.nodes r-D)

private theorem quotient (r : List ℝ) (e : Bool) (p : ∀ x∈r, x∈Ioo (0:ℝ) 1)
    {D : ℝ[X]} (degree : D.natDegree≤r.length) (one : D.eval 0=1) :
    ∃ Q : ℝ[X], Q.natDegree≤2*r.length+parity e-1 ∧ base r e D=X*Q ∧ ∀ x∈sample r e, Q.eval x=0 := by
  have zero : (base r e D).eval 0=0 := by simp [base,node_origin,one]
  have dvd : X∣base r e D := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  obtain ⟨Q,eq⟩ := dvd
  have bound : (base r e D).natDegree≤2*r.length+parity e := by
    have b : (1-X:ℝ[X]).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) (by simp)
    have be : ((1-X:ℝ[X])^parity e).natDegree≤parity e := by
      rw [natDegree_pow]; simpa using Nat.mul_le_mul_left (parity e) b
    have diff := natDegree_sub_le_of_le (nodes_degree r) degree
    have dr := nodes_degree r
    rw [max_self] at diff
    have bound1 := natDegree_mul_le (p:=(1-X:ℝ[X])^parity e) (q:=Stieltjes.nodes r)
    have bound2 := natDegree_mul_le (p:=(1-X:ℝ[X])^parity e*Stieltjes.nodes r) (q:=Stieltjes.nodes r-D)
    change _≤2*r.length+parity e
    dsimp only [base]; omega
  refine ⟨Q,?_,eq,?_⟩
  · by_cases z : Q=0
    · simp [z]
    · rw [eq,natDegree_X_mul z] at bound; omega
  · intro x hx
    have h0 : x≠0 := (inside r e p x hx).1.ne'
    have v := congrArg (Polynomial.eval x) eq
    simp only [eval_mul,eval_X] at v
    have vanish : (base r e D).eval x=0 := by
      cases e
      · have mem := List.mem_toFinset.mp hx
        simp [base,zero_node r (fun z hz => (p z hz).1) mem]
      · rcases Finset.mem_insert.mp hx with rfl|hx
        · simp [base,parity]
        · simp [base,zero_node r (fun z hz => (p z hz).1) (List.mem_toFinset.mp hx)]
    rw [vanish] at v; exact (mul_eq_zero.mp v.symm).resolve_left h0

theorem orthogonal (r : List ℝ) (e : Bool) (τ : ℝ[X]) (w : ℝ → ℝ)
    (p : ∀ x∈r, x∈Ioo (0:ℝ) 1)
    (rule : ∀ Q : ℝ[X], Q.natDegree≤2*r.length+parity e-1 →
      functional τ Q=∑ x ∈ sample r e, w x*Q.eval x)
    (D : ℝ[X]) (polydeg : D.natDegree≤r.length) (one : D.eval 0=1) :
    (∫ t in 0..2*Real.pi, τ.eval (y t)*envelope r (parity e) (3*t)*
      (envelope r (parity e) (3*t)-Real.cos (3*t)^(parity e)*D.eval (y t)))=0 := by
  obtain ⟨Q,deg,fac,van⟩ := quotient r e p polydeg one
  have h := rule Q deg
  rw [Finset.sum_eq_zero (fun x hx => by rw [van x hx,mul_zero])] at h
  have z : (∫ t in 0..2*Real.pi, density τ t*Q.eval (y t))=0 :=
    (div_eq_zero_iff.mp h).resolve_right Real.pi_ne_zero
  conv_rhs => rw [←z]
  apply intervalIntegral.integral_congr
  intro t _
  have v := congrArg (Polynomial.eval (y t)) fac
  simp only [base,eval_pow,eval_mul,eval_sub,eval_one,eval_X] at v
  have e' : (Real.cos (3*t)^(parity e))^2=(1-y t)^(parity e) := by
    rw [pow_right_comm]; congr 1
    unfold y; linarith only [Real.sin_sq_add_cos_sq (3*t)]
  change τ.eval (y t)*(Real.cos (3*t)^(parity e)*(Stieltjes.nodes r).eval (y t))*
    (Real.cos (3*t)^(parity e)*(Stieltjes.nodes r).eval (y t)-Real.cos (3*t)^(parity e)*D.eval (y t))=
    y t*τ.eval (y t)*Q.eval (y t)
  linear_combination τ.eval (y t)*v+
    τ.eval (y t)*(Stieltjes.nodes r).eval (y t)*((Stieltjes.nodes r).eval (y t)-D.eval (y t))*e'

theorem uniform_bound (r : List ℝ) (e : Bool) (τ : ℝ[X]) (w : ℝ → ℝ)
    (p : ∀ x∈r, x∈Ioo (0:ℝ) 1)
    (rule : ∀ Q : ℝ[X], Q.natDegree≤2*r.length+parity e-1 →
      functional τ Q=∑ x ∈ sample r e, w x*Q.eval x)
    {a b : ℝ} (apos : 0<a) (weights : ∀ x∈Icc (0:ℝ) 1, a≤τ.eval x ∧ τ.eval x≤b) (s : ℝ) :
    envelope r (parity e) s^2 ≤ b/a := by
  let m := 2*r.length+parity e
  let D := UniformFrame.comparator r.length e
  let f := fun t => envelope r (parity e) (3*t)
  let g := fun t => Real.cos (3*t)^(parity e)*D.eval (y t)
  let h := fun t => τ.eval (y t)
  have cf : Continuous f := (frame_cont r _).comp (continuous_const.mul continuous_id)
  have cg : Continuous g := ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow _).mul (D.continuous.comp cy)
  have ch : Continuous h := τ.continuous.comp cy
  have orth := orthogonal r e τ w p rule D (UniformFrame.degree _ _) (UniformFrame.at_zero _ _)
  change (∫ t in 0..2*Real.pi, h t*f t*(f t-g t))=0 at orth
  have estim (t : ℝ) : a*f t^2≤b*g t^2+2*(h t*f t*(f t-g t)) := by
    have lo := (weights (y t) (yr t)).1
    have hi := (weights (y t) (yr t)).2
    change a≤h t at lo; change h t≤b at hi
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg (f t)),
      mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (g t)),mul_nonneg (apos.le.trans lo) (sq_nonneg (f t-g t))]
  have c1 : Continuous (fun t => b*g t^2) := continuous_const.mul (cg.pow 2)
  have c2 : Continuous (fun t => 2*(h t*f t*(f t-g t))) := continuous_const.mul ((ch.mul cf).mul (cf.sub cg))
  have integ := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (f:=fun t => a*f t^2) (g:=fun t => b*g t^2+2*(h t*f t*(f t-g t)))
    ((continuous_const.mul (cf.pow 2)).intervalIntegrable _ _) ((c1.add c2).intervalIntegrable _ _) estim
  rw [intervalIntegral.integral_add (f:=fun t => b*g t^2) (g:=fun t => 2*(h t*f t*(f t-g t)))
    (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,orth,mul_zero,add_zero] at integ
  have EQ (t : ℝ) : g t^2=‖GlobalFactor.band m (uniform m) (3*t)‖^2 := by
    rw [UniformFrame.band_value]
    change (Real.cos (3*t)^parity e*(UniformFrame.comparator r.length e).eval (Real.sin (3*t)^2))^2=_
    rw [UniformFrame.real_value,Complex.norm_real,Real.norm_eq_abs,sq_abs]; rfl
  have gm : mass (fun t => g t^2)=1/((m:ℝ)+1) := by simp_rw [EQ]; exact uniform_mass m
  have mass_est : a*mass (fun t => f t^2)≤b*mass (fun t => g t^2) := by
    unfold mass; rw [←mul_div_assoc,←mul_div_assoc]
    exact div_le_div_of_nonneg_right integ (by positivity)
  rw [gm] at mass_est
  have fval (s : ℝ) : ‖GlobalFactor.band m (polynomial r (parity e)) s‖^2=(envelope r (parity e) s)^2 := by
    rw [←represented r (parity e) s (fun x hx => (p x hx).1),Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have eval := evaluation m (polynomial r (parity e)) (size r (parity e)) s
  simp only [fval] at eval
  change envelope r (parity e) s^2≤((m:ℝ)+1)*mass (fun t => f t^2) at eval
  apply eval.trans
  apply (le_div_iff₀ apos).mpr
  have h := mul_le_mul_of_nonneg_right mass_est (by positivity : 0≤(m:ℝ)+1)
  field_simp at h
  linarith only [h]

end
end MO136061.KernelMinimum

end

section

/-! Every oriented symmetric optimizer has the quadrature contact profile. -/

open Set Finset Polynomial MO136061.Geometry MO136061.Normalized MO136061.SymmetricOptimizer
open MO136061.ContactMoment MO136061.WeightedRule MO136061.AdaptiveFrame MO136061.SineSpace

namespace MO136061.AdaptiveContacts
noncomputable section

private theorem score_zero {N : ℕ} (v : ℕ → ℝ) (z0 : v 0=0) (z1 : v 1=0) (hs : score N 0 v≤0) :
    ∀ j≤N, v j=0 := by
  intro j le
  by_cases z : j=0
  · simpa [z] using z0
  by_cases o : j=1
  · simpa [o] using z1
  have wpos {k : ℕ} (hk : 2≤k) : 0<weight k := by
    have h : 2≤(k:ℝ) := by exact_mod_cast hk
    exact div_pos (by norm_num) (by nlinarith only [h,sq_nonneg ((k:ℝ)-2)])
  have pn (k : ℕ) : 0≤weight k*v k^2 := by
    by_cases h : 2≤k
    · exact mul_nonneg (wpos h).le (sq_nonneg _)
    · have p : k=0 ∨ k=1 := by omega
      rcases p with rfl|rfl <;> simp [z0,z1]
  simp only [score,Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add] at hs
  have term := (Finset.single_le_sum (f:=fun k => weight k*v k^2) (fun k _ => pn k)
    (mem_range.mpr (by omega : j<N+1))).trans hs
  have zero := (mul_eq_zero.mp (le_antisymm term (pn j))).resolve_left (wpos (by omega : 2≤j)).ne'
  exact (pow_eq_zero_iff (by decide : 2≠0)).mp zero

theorem contact_data {m : ℕ} (hm : 2≤m) (τ : ℝ[X]) (pos : ∀ x∈Icc (0:ℝ) 1, 0<τ.eval x) :
    ∃ (r : List ℝ) (e : Bool) (w : ℝ → ℝ), 2*r.length+parity e=m ∧
      (∀ x∈r, x∈Ioo (0:ℝ) 1) ∧ (∀ x∈KernelMinimum.sample r e, 0<w x) ∧
      ∀ Q : ℝ[X], Q.natDegree≤m-1 → functional τ Q=∑ x ∈ KernelMinimum.sample r e, w x*Q.eval x := by
  classical
  have k : 0<m/2 := by omega
  by_cases even : m%2=0
  · obtain ⟨s,w,card,intr,wp,rule⟩ := GaussianQuadrature.gauss _ (WeightedRule.positive pos) (m/2) k
    refine ⟨s.toList,false,w,by simp [parity,card]; omega,fun x hx => intr x (by simpa using hx),?_,?_⟩
    · simpa [KernelMinimum.sample] using wp
    · intro Q h; simpa [KernelMinimum.sample] using rule Q (by omega)
  · obtain ⟨s,w,card,intr,wp,rule⟩ := GaussianQuadrature.radau _ (WeightedRule.positive pos) (m/2) k
    refine ⟨s.toList,true,w,by simp [parity,card]; omega,fun x hx => intr x (by simpa using hx),?_,?_⟩
    · simpa [KernelMinimum.sample] using wp
    · intro Q h; simpa [KernelMinimum.sample] using rule Q (by omega)

private theorem full_positive (r : List ℝ) (e : Bool) (p : ∀ x∈r, x∈Ioo (0:ℝ) 1) :
    ∀ x∈fullNodes r e, 0<x := by
  cases e <;> simp [fullNodes] <;> grind

private theorem contact_at (r : List ℝ) (e : Bool) (p : ∀ x∈r, x∈Ioo (0:ℝ) 1)
    {x : ℝ} (hx : x∈KernelMinimum.sample r e) :
    Real.sqrt x*(Stieltjes.interpolant (fullNodes r e) (fun _ => 1)).eval x=1 := by
  have mem : x∈fullNodes r e := by
    cases e <;> simp [KernelMinimum.sample] at hx <;> simp [fullNodes,hx] <;> tauto
  have q := full_positive r e p
  have eq := (Stieltjes.error_formula _ q (q x mem)).1
  rw [zero_node _ q mem,zero_mul] at eq
  linarith only [eq]

private theorem sine_lift {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    Real.sin (3*liftNode x)=Real.sqrt x := by
  unfold liftNode
  rw [show 3*(Real.arcsin (Real.sqrt x)/3)=Real.arcsin (Real.sqrt x) by ring]
  exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) (by simpa using Real.sqrt_le_sqrt hx.2)

theorem profile {m N : ℕ} (hm : 1≤m) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (mu : ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u)
    (r : List ℝ) (e : Bool) (w : ℝ → ℝ) (sz : 2*r.length+parity e=m)
    (p : ∀ x∈r, x∈Ioo (0:ℝ) 1) (wp : ∀ x∈KernelMinimum.sample r e, 0<w x)
    (rule : ∀ Q : ℝ[X], Q.natDegree≤m-1 →
      functional (potential N u) Q=∑ x ∈ KernelMinimum.sample r e, w x*Q.eval x)
    (bounded : ∀ s, envelope r (parity e) s^2≤2) :
    ∀ t, wave N 0 u t=Real.sin (3*t)*(Stieltjes.interpolant (fullNodes r e) (fun _ => 1)).eval (y t) := by
  let H := Stieltjes.interpolant (fullNodes r e) (fun _ => 1)
  have hdeg : H.natDegree<m := (Stieltjes.degree _ _).trans_lt (by rw [full_length,sz]; omega)
  have interval (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : (Stieltjes.nodes (fullNodes r e)).eval x∈Icc (0:ℝ) 2 := by
    have eq := real_square r e (3*liftNode x)
    rw [show Real.sin (3*liftNode x)^2=x from lift_eval hx] at eq
    rw [←eq]; exact ⟨sq_nonneg _,bounded _⟩
  have feasible (t : ℝ) : |Real.sin t*H.eval (Real.sin t^2)|≤1 :=
    Stieltjes.feasible _ (full_positive r e p) interval _ (abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩)
  obtain ⟨c,coeff⟩ := expand H hdeg
  let b := lift m c
  have fb : Ball N 0 b := lift_ball hm lo c (fun t => (coeff t) ▸ feasible t)
  have sb : select N b=b := lift_selected m N lo c
  have support (j : ℕ) (hj : j≤N) (ne : j%6≠3) : (u-b) j=0 := by
    simp [supported sym fu j hj ne,supported sb fb j hj ne]
  have diff (t : ℝ) : wave N 0 (u-b) t=wave N 0 u t-wave N 0 b t := by
    simp only [wave,Pi.zero_apply,zero_mul,zero_add,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have nonpos : loss N u b≤0 := by
    rw [loss_pair sym fu 0 b rfl fb.1.2.1,rule _ (ContactMoment.degree hi _)]
    apply Finset.sum_nonpos
    intro x hx
    have inside := KernelMinimum.inside r e p x hx
    let t := liftNode x
    have eq := sine_wave support t
    rw [diff,lift_wave hm lo c,coeff] at eq
    have yt : y t=x := lift_eval (Ioc_subset_Icc_self inside)
    have st : Real.sin (3*t)=Real.sqrt x := sine_lift (Ioc_subset_Icc_self inside)
    rw [yt,show Real.sin (3*t)^2=x from yt,st,show Real.sqrt x*H.eval x=1 from contact_at r e p hx] at eq
    have pr : Real.sqrt x* (ContactMoment.polynomial N (u-b)).eval x≤0 := by
      rw [←eq]; linarith only [(abs_le.mp (fu.2 t)).2]
    exact mul_nonpos_of_nonneg_of_nonpos (wp x hx).le (nonpos_of_mul_nonpos_right pr (Real.sqrt_pos.mpr inside.1))
  have h := polarization N u 0 b
  have bmax := mu 0 b fb
  rw [sb] at bmax
  have zero := score_zero (N:=N) (u-b) (by simp [fu.1.2.1,fb.1.2.1])
    (by simp [fu.1.2.2.2.1,fb.1.2.2.2.1]) (by linarith only [h,bmax,nonpos])
  intro t
  have wu : wave N 0 u t=wave N 0 b t := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show u j=b j from sub_eq_zero.mp (zero j (by simpa using hj))]
  rw [wu,lift_wave hm lo c,coeff]; rfl

/-- Unconditional contact description of each oriented symmetric energy
maximizer throughout the high-degree range. -/
theorem high_profile {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (orient : 0≤u 3)
    (mu : ∀ a b, Ball N a b → score N 0 (select N b)≤score N 0 u) :
    ∃ (r : List ℝ) (e : Bool) (w : ℝ → ℝ), 2*r.length+parity e=m ∧
      (∀ x∈r, x∈Ioo (0:ℝ) 1) ∧ (∀ x∈KernelMinimum.sample r e, 0<w x) ∧
      (∀ Q : ℝ[X], Q.natDegree≤m-1 → functional (potential N u) Q=∑ x ∈ KernelMinimum.sample r e, w x*Q.eval x) ∧
      (∀ s, envelope r (parity e) s^2≤161/100) ∧
      ∀ t, wave N 0 u t=Real.sin (3*t)*(Stieltjes.interpolant (fullNodes r e) (fun _ => 1)).eval (y t) := by
  have big := PotentialBounds.amplitude large lo hi sym fu mu
  have osc := fun x hx => abs_lt.mp (PotentialBounds.oscillation (by omega : 1≤m) lo hi sym fu big (x:=x) hx)
  rw [abs_of_nonneg orient] at big
  let a := u 3-29/100
  let b := u 3+29/100
  have apos : 0<a := by dsimp [a]; linarith only [big]
  have weights (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : a≤(potential N u).eval x ∧ (potential N u).eval x≤b :=
    ⟨by dsimp [a]; linarith only [(osc x hx).1],by dsimp [b]; linarith only [(osc x hx).2]⟩
  obtain ⟨r,e,w,sz,p,wp,rule⟩ := contact_data (by omega : 2≤m) (potential N u) (fun x hx => apos.trans_le (weights x hx).1)
  have bound (s : ℝ) : envelope r (parity e) s^2≤161/100 := by
    apply (KernelMinimum.uniform_bound r e (potential N u) w p (fun Q hQ => rule Q (sz ▸ hQ)) apos weights s).trans
    apply (div_le_iff₀ apos).mpr
    dsimp [a,b]; linarith only [big]
  exact ⟨r,e,w,sz,p,wp,rule,bound,profile (by omega) lo hi sym fu mu r e w sz p wp rule
    (fun s => (bound s).trans (by norm_num))⟩

end
end MO136061.AdaptiveContacts

end

section

/-! Fourier representation of the contact error in the doubled angle. -/

open Polynomial Set Finset MO136061.Geometry MO136061.Normalized MO136061.WeightedRule

namespace MO136061.DoubledWave
noncomputable section

private def synth (n : ℕ) : ((ℕ → ℝ) × (ℕ → ℝ)) →ₗ[ℝ] (ℝ → ℝ) where
  toFun q := fun t => wave n q.1 q.2 (2*t)
  map_add' q p := by
    funext t
    simp only [wave,Prod.fst_add,Prod.snd_add,Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  map_smul' c q := by
    funext t
    simp only [wave,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring

def space (n : ℕ) := LinearMap.range (synth n)

private theorem trig_mem {n k : ℕ} (le : k≤n) (a b : ℝ) :
    (fun t : ℝ => a*Real.cos (k*(2*t))+b*Real.sin (k*(2*t)))∈space n := by
  let c := fun (v : ℝ) (j : ℕ) => if j=k then v else 0
  refine ⟨(c a,c b),?_⟩
  funext t
  change (∑ j ∈ range (n+1), (c a j*Real.cos (j*(2*t))+c b j*Real.sin (j*(2*t))))=_
  rw [Finset.sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · simp [c]
  · intro i _ ne; simp [c,ne]

private theorem times_sine {m N : ℕ} (hi : N≤6*m+2) (a b : ℕ → ℝ) (center : Centered N a b) :
    (fun t => Real.sin (3*t)*wave N a b t)∈space (3*m+2) := by
  let n := 3*m+2
  let term := fun j (t : ℝ) => Real.sin (3*t)*(a j*Real.cos (j*t)+b j*Real.sin (j*t))
  have each (j : ℕ) (hj : j∈range (N+1)) : term j∈space n := by
    have le : j≤N := by simpa using hj
    by_cases zero : a j=0 ∧ b j=0
    · have eq : term j=0 := by funext t; simp [term,zero]
      rw [eq]; exact (space n).zero_mem
    have lj : 3≤j := by
      by_contra! h
      interval_cases j
      · exact zero ⟨center.1,center.2.1⟩
      · exact zero ⟨center.2.2.1,center.2.2.2.1⟩
      · exact zero (center.2.2.2.2 2 le (by decide) (by decide))
    have od : ¬Even j := fun he => zero (center.2.2.2.2 j le (by omega) he)
    rw [Nat.even_iff] at od
    let k := (j+3)/2
    let i := (j-3)/2
    have ke : k*2=j+3 := by dsimp [k]; omega
    have ie : i*2+3=j := by dsimp [i]; omega
    let top := fun t : ℝ => (-b j/2)*Real.cos (k*(2*t))+(a j/2)*Real.sin (k*(2*t))
    let low := fun t : ℝ => (b j/2)*Real.cos (i*(2*t))+(-a j/2)*Real.sin (i*(2*t))
    have eq : term j=top+low := by
      funext t
      have kp : (k:ℝ)*(2*t)=j*t+3*t := by
        have he := congrArg (Nat.cast (R:=ℝ)) ke; push_cast at he; linear_combination t*he
      have ip : (i:ℝ)*(2*t)=j*t-3*t := by
        have he := congrArg (Nat.cast (R:=ℝ)) ie; push_cast at he; linear_combination t*he
      simp only [term,top,low,Pi.add_apply,kp,ip,Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub]; ring
    rw [eq]
    exact (space n).add_mem (trig_mem (show k≤n by dsimp [n,k]; omega) _ _)
      (trig_mem (show i≤n by dsimp [n,i]; omega) _ _)
  have eq : (fun t => Real.sin (3*t)*wave N a b t)=∑ j ∈ range (N+1), term j := by
    funext t; simp [wave,term,Finset.mul_sum]
  rw [eq]; exact (space n).sum_mem each

private def cheb : Polynomial.Sequence ℝ where
  elems' k := Chebyshev.T ℝ k
  degree_eq' k := by rw [degree_eq_natDegree (Chebyshev.T_ne_zero ℝ _),Chebyshev.natDegree_T]; simp

private def evalCos : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) where
  toFun P := fun t => P.eval (Real.cos (6*t))
  map_add' P Q := by funext t; simp
  map_smul' c P := by funext t; simp

private theorem nodal {m : ℕ} (P : ℝ[X]) (hp : P.natDegree≤m) : (fun t => P.eval (y t))∈space (3*m+2) := by
  let Q := P.comp (C (1/2)*(1-X))
  have id (t : ℝ) : Q.eval (Real.cos (6*t))=P.eval (y t) := by
    simp only [Q,eval_comp,eval_mul,eval_C,eval_sub,eval_one,eval_X]
    congr 1
    rw [show 6*t=2*(3*t) by ring,Real.cos_two_mul]
    unfold y; linarith only [Real.sin_sq_add_cos_sq (3*t)]
  have d : (C (1/2:ℝ)*(1-X)).natDegree≤1 := (natDegree_C_mul_le _ _).trans
    (natDegree_sub_le_of_le (m:=1) (n:=1) (by simp) (by simp))
  have deg : Q.natDegree≤m := natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hp d)
  have incl : Submodule.span ℝ (cheb '' Set.Iic m)≤(space (3*m+2)).comap evalCos := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    change (fun t => (Chebyshev.T ℝ k).eval (Real.cos (6*t)))∈space (3*m+2)
    have eq : (fun t => (Chebyshev.T ℝ k).eval (Real.cos (6*t)))=
        (fun t : ℝ => (1:ℝ)*Real.cos ((↑(3*k:ℕ):ℝ)*(2*t))+(0:ℝ)*Real.sin ((↑(3*k:ℕ):ℝ)*(2*t))) := by
      funext t; simp only [Chebyshev.T_real_cos,Int.cast_natCast,one_mul,zero_mul,add_zero]; congr 1; push_cast; ring
    rw [eq]; exact trig_mem (show 3*k≤3*m+2 by change k≤m at hk; omega) 1 0
  have mem : Q∈Submodule.span ℝ (cheb '' Set.Iic m) := by
    rw [cheb.span_degreeLE (fun _ _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (cheb.ne_zero _))),mem_degreeLE]
    exact degree_le_natDegree.trans (by exact_mod_cast deg)
  have x := incl mem
  change (fun t => Q.eval (Real.cos (6*t)))∈space (3*m+2) at x
  simpa only [id] using x

theorem error {m N : ℕ} (hi : N≤6*m+2) (a b : ℕ → ℝ) (hc : Centered N a b)
    (P : ℝ[X]) (hp : P.natDegree≤m) (M : ℝ) :
    ∃ A B : ℕ → ℝ, ∀ t, wave (3*m+2) A B (2*t)=Real.sin (3*t)*wave N a b t+M*P.eval (y t) := by
  have e := (space (3*m+2)).add_mem (times_sine hi a b hc) ((space _).smul_mem M (nodal P hp))
  obtain ⟨⟨A,B⟩,he⟩ := e
  exact ⟨A,B,fun t => congrFun he t⟩

end
end MO136061.DoubledWave

end

section

/-! Zero loss forces equality with the symmetric maximizer in the oriented slice. -/

open Set Finset MeasureTheory Polynomial Complex MO136061.Geometry MO136061.WeightedRule
open MO136061.GlobalFactor MO136061.Normalized MO136061.SymmetricOptimizer MO136061.ContactMoment
open scoped ComplexConjugate

namespace MO136061.ContactEquality
noncomputable section

private theorem zero_on_period {f : ℝ → ℝ} (cf : Continuous f) (pn : ∀ t, 0≤f t)
    (integ : (∫ t in 0..2*Real.pi, f t)=0) {t : ℝ} (ht : t∈Icc 0 (2*Real.pi)) : f t=0 := by
  by_contra n
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _ => (0:ℝ)) (g:=f) (by positivity : (0:ℝ)<2*Real.pi)
    continuous_const.continuousOn cf.continuousOn (fun z _ => pn z)
    ⟨t,ht,lt_of_le_of_ne (pn t) (Ne.symm n)⟩
  simp only [intervalIntegral.integral_zero,integ,lt_self_iff_false] at h

theorem band_zero {τ : ℝ[X]} (positive : ∀ x∈Icc (0:ℝ) 1, 0<τ.eval x)
    (k : ℕ) (B : ℂ[X])
    (zero : (∫ t in 0..2*Real.pi, density τ t*‖band k B t‖^2)/Real.pi=0) :
    ∀ t, band k B t=0 := by
  let f := fun t => density τ t*‖band k B t‖^2
  have z : (∫ t in 0..2*Real.pi, f t)=0 := (div_eq_zero_iff.mp zero).resolve_right Real.pi_ne_zero
  have cf : Continuous f := (cy.mul (τ.continuous.comp cy)).mul ((continuous_band k B).norm.pow 2)
  have nonneg (t : ℝ) : 0≤f t := mul_nonneg (mul_nonneg (yr t).1 (positive _ (yr t)).le) (sq_nonneg _)
  have per : Function.Periodic f (2*Real.pi) := by
    intro t
    have yper := yd t 6
    rw [show Quadrature.shift 6=2*Real.pi by unfold Quadrature.shift; norm_num; ring] at yper
    simp only [f,density,yper,per_band k B t]
  have allzero (t : ℝ) : f t=0 := by
    have p : 0<2*Real.pi := by positivity
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico p t 0
    rw [←per.sub_zsmul_eq n]
    exact zero_on_period cf nonneg z (by simpa using Ico_subset_Icc_self hn)
  have cancel : ∀ t, Real.sin (3*t)*‖band k B t‖=Real.sin (3*t)*0 := by
    intro t
    have eq := allzero t
    change (Real.sin (3*t)^2*τ.eval (y t))*‖band k B t‖^2=0 at eq
    have pp := (positive (y t) (yr t)).ne'
    rcases mul_eq_zero.mp eq with h|h
    · have s := (mul_eq_zero.mp h).resolve_right pp
      simp [pow_eq_zero_iff (by decide : 2≠0) |>.mp s]
    · simp [pow_eq_zero_iff (by decide : 2≠0) |>.mp h]
  intro t
  exact norm_eq_zero.mp (cancel_sine (f:=fun z => ‖band k B z‖) (g:=fun _ => 0)
    (continuous_band _ _).norm continuous_const cancel t)

private def first (a : ℝ) (j : ℕ) := if j=1 then a else 0

private theorem first_wave {N : ℕ} (h : 1≤N) (a b t : ℝ) :
    wave N (first a) (first b) t=a*Real.cos t+b*Real.sin t := by
  unfold wave
  rw [Finset.sum_eq_single_of_mem 1 (by simp; omega)]
  · simp [first]
  · intro k _ ne; simp [first,ne]

/-- A signal with missing first harmonics cannot equal F² times a first
harmonic unless every Fourier coefficient in its support is zero. -/
theorem vanishing {N : ℕ} (hn : 1≤N) {a b : ℕ → ℝ}
    (ha : a 0=0) (hb : b 0=0) (a1 : a 1=0) (b1 : b 1=0)
    (F : ℝ → ℝ) (cf : Continuous F) (c e : ℝ)
    (eq : ∀ t, wave N a b t=F t^2*(c*Real.cos t+e*Real.sin t)) :
    ∀ j≤N, a j=0 ∧ b j=0 := by
  let g := fun t => c*Real.cos t+e*Real.sin t
  have cg : Continuous g := (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have orth := polarized_integral N a b (first c) (first e) ha hb (by simp [first]) (by simp [first])
  have ss : (∑ j ∈ range (N+1), (a j*first c j+b j*first e j))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j=1 <;> simp [first,h,a1,b1]
  simp only [ss,mul_zero,first_wave hn] at orth
  let p := fun t => F t^2*g t^2
  have point (t : ℝ) : wave N a b t*(c*Real.cos t+e*Real.sin t)=p t := by rw [eq]; dsimp only [p,g]; ring
  simp_rw [point] at orth
  have zs (t : ℝ) (ht : t∈Icc 0 (2*Real.pi)) : wave N a b t=0 := by
    have z := zero_on_period ((cf.pow 2).mul (cg.pow 2)) (fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)) orth ht
    rw [eq]
    change F t^2*g t^2=0 at z
    rcases mul_eq_zero.mp z with ff|gg
    · rw [ff,zero_mul]
    · change F t^2*g t=0
      rw [pow_eq_zero_iff (by decide : 2≠0) |>.mp gg,mul_zero]
  have z := FourierEnergy.parseval N a b ha hb
  have integ : (∫ t in 0..2*Real.pi, wave N a b t^2)=0 := by
    conv_rhs => rw [←intervalIntegral.integral_zero (a:=0) (b:=2*Real.pi) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by positivity : (0:ℝ)≤2*Real.pi)] at ht
    simp [zs t ht]
  rw [integ] at z
  have sum0 := (mul_eq_zero.mp z.symm).resolve_left Real.pi_ne_zero
  intro j hj
  have h := Finset.single_le_sum (f:=fun k => a k^2+b k^2) (fun k _ => by positivity)
    (Finset.mem_range.mpr (by omega : j<N+1))
  rw [sum0] at h
  exact ⟨by nlinarith [sq_nonneg (a j),sq_nonneg (b j)],by nlinarith [sq_nonneg (a j),sq_nonneg (b j)]⟩

/-- The zero-loss case of the global comparison, for every cutoff. -/
theorem phase_of_zero {m N : ℕ} (hn : 1≤N) {u a b : ℕ → ℝ}
    (sym : select N u=u) (fu : Ball N 0 u) (fq : Ball N a b)
    (positive : ∀ x∈Icc (0:ℝ) 1, 0<(potential N u).eval x)
    (f : ℝ → ℝ) (cf : Continuous f) (L B : ℂ[X]) (c e : ℝ)
    (decomp : ∀ t, wave N (-a) (u-b) t=Real.sin (3*t)*‖band (3*m-1) B t‖^2+
      2*f t*(conj (band 2 L t)*band (3*m-1) B t).re+f t^2*(c*Real.cos t+e*Real.sin t))
    (norm_eq : (∫ t in 0..2*Real.pi, density (potential N u) t*‖band (3*m-1) B t‖^2)/Real.pi=loss N u b)
    (hz : loss N u b=0) : Phased N a b := by
  have bz := band_zero positive (3*m-1) B (norm_eq.trans hz)
  have simplify (t : ℝ) := decomp t
  simp only [bz,norm_zero,zero_pow (by decide : 2≠0),mul_zero,Complex.zero_re,zero_add] at simplify
  have same := vanishing hn (a:=-a) (b:=u-b) (by simp [fq.1.1])
    (by simp [fu.1.2.1,fq.1.2.1]) (by simp [fq.1.2.2.1]) (by simp [fu.1.2.2.2.1,fq.1.2.2.2.1])
    f cf c e simplify
  obtain ⟨t,ht⟩ := symmetric_phase sym fu
  refine ⟨t,fun j hj => ?_⟩
  obtain ⟨az,bz'⟩ := same j (by simpa using hj)
  have az' : a j=0 := neg_eq_zero.mp az
  have be : b j=u j := (sub_eq_zero.mp bz').symm
  simpa [az',be] using ht j hj

end
end MO136061.ContactEquality

end

section

/-! A contact decomposition for every feasible competitor, including equality at zero loss. -/

open Set Finset Polynomial MeasureTheory Complex MO136061.Geometry MO136061.Normalized
open MO136061.WeightedRule MO136061.SymmetricOptimizer MO136061.AdaptiveFrame MO136061.GlobalFactor
open MO136061.ContactMoment
open scoped ComplexConjugate

namespace MO136061.GlobalComparison
noncomputable section

private theorem difference {N : ℕ} {a b u : ℕ → ℝ} (fq : Ball N a b) (fu : Ball N 0 u) :
    Centered N (-a) (u-b) := by
  refine ⟨by simp [fq.1.1],by simp [fu.1.2.1,fq.1.2.1],by simp [fq.1.2.2.1],
    by simp [fu.1.2.2.2.1,fq.1.2.2.2.1],?_⟩
  intro j hj hp he
  simp [(fq.1.2.2.2.2 j hj hp he).1,(fq.1.2.2.2.2 j hj hp he).2,(fu.1.2.2.2.2 j hj hp he).2]

private theorem wave_diff (N : ℕ) (a b u : ℕ → ℝ) (t : ℝ) :
    wave N (-a) (u-b) t=wave N 0 u t-wave N a b t := by
  simp only [wave,Pi.neg_apply,Pi.sub_apply,Pi.zero_apply,zero_mul,zero_add,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro _ _; ring

private theorem rep_frame (r : List ℝ) (e : Bool) (p : ∀ x∈r, 0<x) {m : ℕ} (sz : 2*r.length+parity e=m) (t : ℝ) :
    ((envelope r (parity e) (3*t)):ℂ)=(AdaptiveFrame.polynomial r (parity e)).eval (phase t^6)/(phase t)^(3*m) := by
  have h : phase (3*t)=phase t^3 := by unfold phase; rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [represented _ _ _ p,band,sz,h,←pow_mul,←pow_mul]

/-- The exact decomposition and norm identity for a feasible competitor
under an upper bound on the scalar Stieltjes remainder. -/
theorem split {m N : ℕ} (hm : 1≤m) (hi : N≤6*m+2) {a b u : ℕ → ℝ}
    (fu : Ball N 0 u) (sym : select N u=u) (fq : Ball N a b)
    (r : List ℝ) (e : Bool) (w : ℝ → ℝ) (sz : 2*r.length+parity e=m)
    (inside : ∀ x∈r, x∈Ioo (0:ℝ) 1)
    (rule : ∀ Q : ℝ[X], Q.natDegree≤m-1 →
      functional (potential N u) Q=∑ x ∈ KernelMinimum.sample r e, w x*Q.eval x)
    (profile : ∀ t, wave N 0 u t=Real.sin (3*t)*(Stieltjes.interpolant (fullNodes r e) (fun _ => 1)).eval (y t))
    (M : ℝ) (posM : 0≤M) (upper : ∀ x∈Ioc (0:ℝ) 1, x*Stieltjes.remainder (Stieltjes.kernel (fullNodes r e)) x≤M) :
    ∃ (L B : ℂ[X]) (c d : ℝ), L.natDegree≤2 ∧ B.natDegree≤3*m-1 ∧
      ‖L.coeff 0‖^2+‖L.coeff 1‖^2+‖L.coeff 2‖^2=M ∧
      (∀ t, wave N (-a) (u-b) t=Real.sin (3*t)*‖band (3*m-1) B t‖^2+
       2*envelope r (parity e) (3*t)*(conj (band 2 L t)*band (3*m-1) B t).re+
       envelope r (parity e) (3*t)^2*(c*Real.cos t+d*Real.sin t)) ∧
      (∫ t in 0..2*Real.pi, density (potential N u) t*‖band (3*m-1) B t‖^2)/Real.pi=loss N u b := by
  let W := Stieltjes.nodes (fullNodes r e)
  let H := Stieltjes.interpolant (fullNodes r e) (fun _ => 1)
  let F := fun t => envelope r (parity e) (3*t)
  let v := wave N (-a) (u-b)
  have cf : Continuous F := (frame_cont _ _).comp (continuous_const.mul continuous_id)
  have cv : Continuous v := continuous_iff_continuousAt.mpr (fun t => (wave_deriv _ _ _ t).continuousAt)
  have square (t : ℝ) : F t^2=W.eval (y t) := real_square r e (3*t)
  have fullpos : ∀ x∈fullNodes r e, 0<x := by cases e <;> simp [fullNodes] <;> grind
  have positive (t : ℝ) : 0≤Real.sin (3*t)*v t+M*F t^2 := by
    let x := Real.sin (3*t)
    let q := wave N a b t
    have dv : v t=x*H.eval (y t)-q := (wave_diff N a b u t).trans (by rw [profile])
    change 0≤x*v t+M*F t^2
    by_cases xt : x=0
    · rw [xt,zero_mul,zero_add]; exact mul_nonneg posM (sq_nonneg _)
    have yp : 0<y t := sq_pos_of_ne_zero xt
    have err := (Stieltjes.error_formula (fullNodes r e) fullpos yp).1
    have root : Real.sqrt (y t)=|x| := Real.sqrt_sq_eq_abs x
    let I := Stieltjes.remainder (Stieltjes.kernel (fullNodes r e)) (y t)
    change 1-Real.sqrt (y t)*H.eval (y t)=W.eval (y t)*(Real.sqrt (y t)*I) at err
    rw [root,←square] at err
    have limit := upper (y t) ⟨yp,(yr t).2⟩
    change x^2*I≤M at limit
    have qle : x*q≤|x| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) (fq.2 t))
    have e1 : |x|-x^2*H.eval (y t)=F t^2*(x^2*I) := by
      rw [←sq_abs x]; linear_combination |x| * err
    rw [dv]
    nlinarith only [qle,e1,mul_nonneg (sq_nonneg (F t)) (sub_nonneg.mpr limit)]
  have wd := nodes_degree (fullNodes r e)
  rw [full_length,sz] at wd
  obtain ⟨A,C,ac⟩ := DoubledWave.error hi (-a) (u-b) (difference fq fu) W wd M
  obtain ⟨L,B,c,d,ld,bd,norm,eq⟩ := decompose hm (AdaptiveFrame.polynomial r (parity e))
    (sz ▸ size r (parity e)) (origin _ _) F v cf cv M A C
    (rep_frame r e (fun x hx => (inside x hx).1) sz) (fun t => by rw [ac,square]) positive
  refine ⟨L,B,c,d,ld,bd,norm,eq,contact_norm hm hi sym fu a b fq.1.1 fq.1.2.1
    _ w (KernelMinimum.inside r e inside) rule B bd ?_⟩
  intro t node
  have in_full : y t∈fullNodes r e := by
    cases e <;> simp [KernelMinimum.sample] at node <;> simp [fullNodes,node] <;> tauto
  have fzero : F t=0 := by
    have hz := square t
    rw [show W.eval (y t)=0 from zero_node _ fullpos in_full] at hz
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp hz
  simpa only [fzero,mul_zero,zero_mul,zero_pow (by decide : 2≠0),add_zero] using eq t

/-- No contact, quadrature or norm assumption is needed for this
implication at any cutoff at least 105. -/
theorem phase_of_zero {N : ℕ} (hn : 105≤N) {a b u : ℕ → ℝ}
    (fu : Ball N 0 u) (sym : select N u=u) (orient : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (fq : Ball N a b) (hz : loss N u b=0) : Phased N a b := by
  let m := (N+3)/6
  have large : 19≤m+1 := by dsimp [m]; omega
  have lo : 6*m-3≤N := by dsimp [m]; omega
  have hi : N≤6*m+2 := by dsimp [m]; omega
  obtain ⟨r,e,w,sz,p,_,rule,_,prof⟩ := AdaptiveContacts.high_profile large lo hi sym fu orient mu
  have positive := (PotentialBounds.bounds large lo hi sym fu orient mu).1
  have fullpos : ∀ x∈fullNodes r e, 0<x := by cases e <;> simp [fullNodes] <;> grind
  have upper (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) :
      x*Stieltjes.remainder (Stieltjes.kernel (fullNodes r e)) x≤1 := by
    have eq := (Stieltjes.error_formula (fullNodes r e) fullpos hx.1).2.2
    have u := mul_le_mul_of_nonneg_left eq (Real.sqrt_nonneg x)
    rw [←mul_assoc,Real.mul_self_sqrt hx.1.le,mul_one] at u
    exact u.trans (by simpa using Real.sqrt_le_sqrt hx.2)
  obtain ⟨L,B,c,d,_,_,_,decomp,norm⟩ := split (by omega : 1≤m) hi fu sym fq r e w sz p rule prof 1 zero_le_one upper
  exact ContactEquality.phase_of_zero (by omega) sym fu fq (fun x hx => lt_trans (by norm_num) (positive x hx))
    _ ((frame_cont r (parity e)).comp (continuous_const.mul continuous_id)) L B c d decomp norm hz

end
end MO136061.GlobalComparison

end

section

/-! Uniform contact loss and coordinate estimates for arbitrary maximizers. -/

open Finset MO136061.Geometry MO136061.Normalized MO136061.SymmetricOptimizer
open MO136061.SquareSpectrum MO136061.FourierDeficit MO136061.DeficitModes

namespace MO136061.GlobalDeficit
noncomputable section

theorem orientation {N : ℕ} {a b : ℕ → ℝ} (ball : Ball N a b) (maximal : Maximal N a b) :
    ∃ φ, let A := FourierBall.cosine φ a b; let B := FourierBall.sine φ a b
      A 3=0 ∧ 0≤B 3 ∧ Ball N A B ∧ Maximal N A B := by
  obtain ⟨φ,p,z⟩ := FourierBall.orient b (-a)
  refine ⟨φ,?_,?_,FourierBall.rotated_ball ball φ,?_⟩
  · simp only [FourierBall.sine,Pi.neg_apply] at z; unfold FourierBall.cosine
    linarith only [z]
  · simpa [FourierBall.cosine,FourierBall.sine,sub_eq_add_neg] using p
  · intro A B h; rw [FourierBall.rotate_score]; exact maximal _ _ h

theorem sharp {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {u a b : ℕ → ℝ} (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (fq : Ball N a b) (mq : Maximal N a b) (oa : a 3=0) (ob : 0≤b 3) :
    let D := (185/100:ℝ)/((m:ℝ)+1)^2
    deficit (wave N 0 u)≤D ∧ deficit (wave N a b)≤D ∧
    ∀ j∈DeficitEnergy.modes N, a j^2+(u j-b j)^2≤(2*cap j*D)^2 := by
  let L := (m:ℝ)+1
  let D := (185/100:ℝ)/L^2
  let δu := deficit (wave N 0 u)
  let δq := deficit (wave N a b)
  have hn : 3≤N := by omega
  obtain ⟨c,_,feas,value⟩ := ReferenceScore.sharp_comparator m (by omega)
  obtain ⟨ball,sym⟩ := feas N lo
  have ucmp := mu _ _ ball
  rw [sym] at ucmp
  have du : δu≤D := SquareCloseness.competitive large lo hi fu rfl ou ball value ucmp
  have dq : δq≤D := SquareCloseness.competitive large lo hi fq oa ob ball value (mq _ _ ball)
  have big : (19:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have d2 : D≤2 := by
    apply (div_le_iff₀ (sq_pos_of_pos (show 0<L by linarith))).mpr
    nlinarith only [big,sq_nonneg (L-19)]
  have dpos : 0≤D := by dsimp [D]; positivity
  have uq := (DeficitEnergy.estimates hn fu rfl (du.trans d2)).1
  have qq := (DeficitEnergy.estimates hn fq oa (dq.trans d2)).1
  refine ⟨du,dq,?_⟩
  intro j hj
  have cp : 0≤cap j := Nat.cast_nonneg _
  have u0 : 0≤δu := div_nonneg (intervalIntegral.integral_nonneg (by positivity)
    (fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  have q0 : 0≤δq := div_nonneg (intervalIntegral.integral_nonneg (by positivity)
    (fun t _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  have u' := (uq j hj).trans (pow_le_pow_left₀ (mul_nonneg cp u0) (mul_le_mul_of_nonneg_left du cp) 2)
  have q' := (qq j hj).trans (pow_le_pow_left₀ (mul_nonneg cp q0) (mul_le_mul_of_nonneg_left dq cp) 2)
  simp only [DeficitEnergy.power,Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add] at u' q'
  change a j^2+(u j-b j)^2≤(2*cap j*D)^2
  nlinarith only [u',q',sq_nonneg (a j),sq_nonneg (2*coefficients j-u j-b j)]

private theorem block (k : ℕ) :
    let c := fun j => weight j*cap j^2
    c (6*k+3)+c (6*k+5)+c (6*k+7)≤3 := by
  have h := Nat.cast_nonneg (α:=ℝ) k
  have C₀ : cap (6*k+3)=2*(k:ℝ)+1 := by unfold cap; exact_mod_cast (show (6*k+3+1)/3=2*k+1 by omega)
  have C₁ : cap (6*k+5)=2*((k:ℝ)+1) := by unfold cap; exact_mod_cast (show (6*k+5+1)/3=2*(k+1) by omega)
  have C₂ : cap (6*k+7)=2*((k:ℝ)+1) := by unfold cap; exact_mod_cast (show (6*k+7+1)/3=2*(k+1) by omega)
  dsimp only; rw [C₀,C₁,C₂]
  unfold weight; push_cast
  have first : 8/((6*(k:ℝ)+3)^2-1)*(2*(k:ℝ)+1)^2≤1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by nlinarith only [h,sq_nonneg (k:ℝ)])]
    nlinarith only [h,sq_nonneg (k:ℝ)]
  have rest : 8/((6*(k:ℝ)+5)^2-1)*(2*((k:ℝ)+1))^2+
      8/((6*(k:ℝ)+7)^2-1)*(2*((k:ℝ)+1))^2≤2 := by
    have p : 0<(6*(k:ℝ)+5)^2-1 := by nlinarith only [h,sq_nonneg (k:ℝ)]
    have q : 0<(6*(k:ℝ)+7)^2-1 := by nlinarith only [h,sq_nonneg (k:ℝ)]
    field_simp
    <;> nlinarith only [h,sq_nonneg (k:ℝ),pow_nonneg h 3,pow_nonneg h 4]
  linarith only [first,rest]

theorem total {m N : ℕ} (hi : N≤6*m+2) :
    (∑ j ∈ DeficitEnergy.modes N, weight j*cap j^2)≤3*(m:ℝ) := by
  classical
  let f := fun j => weight j*cap j^2
  let S := fun m => DeficitEnergy.modes (6*m+2)
  have de (m : ℕ) : S (m+1)=insert (6*m+3) (insert (6*m+5) (insert (6*m+7) (S m))) := by
    ext j; simp only [S,DeficitEnergy.modes,mem_filter,mem_range,Nat.odd_iff,mem_insert]
    omega
  have T (m : ℕ) : (∑ j ∈ S m, f j)≤3*(m:ℝ) := by
    induction m with
    | zero =>
      have e : S 0=∅ := by ext j; simp [S,DeficitEnergy.modes]; omega
      simp [e]
    | succ m ih =>
      have m3 : 6*m+3∉S m := by simp [S,DeficitEnergy.modes]
      have m5 : 6*m+5∉S m := by simp [S,DeficitEnergy.modes]
      have m7 : 6*m+7∉S m := by simp [S,DeficitEnergy.modes]
      rw [de,Finset.sum_insert (by simp [m3]),Finset.sum_insert (by simp [m5]),Finset.sum_insert m7]
      have h : f (6*m+3)+f (6*m+5)+f (6*m+7)≤3 := block m
      push_cast; linarith only [ih,h]
  apply le_trans _ (T m)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (Finset.range_mono (by omega))
  · intro j hj _
    have le := (mem_filter.mp hj).2.1
    have jr : 3≤(j:ℝ) := by exact_mod_cast le
    exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith only [jr,sq_nonneg ((j:ℝ)-3)])) (sq_nonneg _)

/-- A uniform upper bound on the loss of any oriented maximizer. -/
theorem loss_bound {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {u a b : ℕ → ℝ} (su : select N u=u) (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (fq : Ball N a b) (mq : Maximal N a b) (oa : a 3=0) (ob : 0≤b 3) :
    0≤loss N u b ∧ loss N u b*((m:ℝ)+1)^3≤6*(185/100:ℝ)^2 := by
  classical
  let L := (m:ℝ)+1
  let D := (185/100:ℝ)/L^2
  have l := compare su fu mu fq mq
  have p := (sharp large lo hi fu ou mu fq mq oa ob).2.2
  have eq : score N a (u-b) = ∑ j ∈ DeficitEnergy.modes N, weight j*(a j^2+(u j-b j)^2) := by
    unfold score DeficitEnergy.modes
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj; by_cases ok : 3≤j ∧ Odd j
    · simp [ok]
    rw [if_neg ok]
    by_cases z : j=0
    · subst j; simp [fq.1.1,fq.1.2.1,fu.1.2.1]
    by_cases one : j=1
    · subst j; simp [fq.1.2.2.1,fq.1.2.2.2.1,fu.1.2.2.2.1]
    have ev : Even j := by rw [Nat.odd_iff] at ok; rw [Nat.even_iff]; omega
    have x := fq.1.2.2.2.2 j (by simpa using hj) (by omega) ev
    have y := fu.1.2.2.2.2 j (by simpa using hj) (by omega) ev
    simp [x.1,x.2,y.2]
  have each (j : ℕ) (hj : j∈DeficitEnergy.modes N) :
      weight j*(a j^2+(u j-b j)^2)≤(4*D^2)*(weight j*cap j^2) := by
    have jr : 3≤(j:ℝ) := by exact_mod_cast (mem_filter.mp hj).2.1
    have w : 0≤weight j := div_nonneg (by norm_num) (by nlinarith only [jr,sq_nonneg ((j:ℝ)-3)])
    exact (mul_le_mul_of_nonneg_left (p j hj) w).trans_eq (by dsimp only [D,L]; ring)
  have s := Finset.sum_le_sum each
  rw [←Finset.mul_sum,←eq] at s
  have ct : (∑ j ∈ DeficitEnergy.modes N, weight j*cap j^2)≤3*L := (total hi).trans (by dsimp [L]; linarith)
  have cmp := s.trans (mul_le_mul_of_nonneg_left ct (by positivity))
  have big : 0<L := by dsimp [L]; positivity
  have simpl : (4*D^2)*(3*L)=12*(185/100:ℝ)^2/L^3 := by dsimp [D]; field_simp; ring
  rw [simpl] at cmp
  have end' := (le_div_iff₀ (pow_pos big 3)).mp (l.2.trans cmp)
  exact ⟨l.1,by change loss N u b*L^3≤_; linarith only [end']⟩

end
end MO136061.GlobalDeficit

end

section

/-! A first-moment bound for the Stieltjes remainder of the doubled contact nodes. -/

open Set MeasureTheory MO136061.Stieltjes MO136061.AdaptiveFrame

namespace MO136061.RemainderBound
noncomputable section

def reciprocal : List ℝ → ℝ
  | [] => 0
  | r::rs => 1/r+reciprocal rs

private def D (S t : ℝ) := Real.cos t^2+S*Real.sin t^2

private theorem continuous_D (S : ℝ) : Continuous (D S) := by unfold D; fun_prop

private theorem pos_D {S : ℝ} (p : 0<S) (t : ℝ) : 0<D S t := by
  by_cases z : Real.sin t=0
  · have e := Real.sin_sq_add_cos_sq t; simp only [z,zero_pow (by decide : 2≠0),zero_add] at e
    simp [D,z,e]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos p (sq_pos_of_ne_zero z))

theorem mass {S : ℝ} (p : 0<S) :
    mean (fun t => Real.cos t^2/(D S t)^2)=1/(2*Real.sqrt S) := by
  let s := Real.sin
  let c := Real.cos
  let F := fun t => s t*c t/D S t
  let g := fun t => c t^2/(D S t)^2
  let h := fun t => 1/D S t
  have cg : Continuous g := (Real.continuous_cos.pow 2).div ((continuous_D S).pow 2) (fun t => (pow_pos (pos_D p t) 2).ne')
  have ch : Continuous h := continuous_const.div (continuous_D S) (fun t => (pos_D p t).ne')
  have der (t : ℝ) : HasDerivAt F (2*g t-h t) t := by
    have sin' := Real.hasDerivAt_sin t
    have cos' := Real.hasDerivAt_cos t
    have den' := (cos'.pow 2).add ((sin'.pow 2).const_mul S)
    have d := ((sin'.mul cos').div den' (pos_D p t).ne')
    convert d using 1 <;> first | rfl | skip
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.add_apply,Pi.pow_apply,Pi.mul_apply]
    change 2*(c t^2/D S t^2)-1/D S t=
      ((c t*c t+s t*(-s t))*D S t-s t*c t*(2*c t*(-s t)+S*(2*s t*c t)))/D S t^2
    field_simp [(pos_D p t).ne']
    dsimp only [D,c,s]
    linear_combination -(Real.cos t^2-S*Real.sin t^2)*(Real.sin_sq_add_cos_sq t)
  have primitive := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=Real.pi/2) (fun t _ => der t)
    (((continuous_const.mul cg).sub ch).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (f:=fun t => 2*g t) (g:=h)
    ((continuous_const.mul cg).intervalIntegrable _ _) (ch.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at primitive
  simp only [F,s,c,Real.sin_zero,Real.cos_zero,Real.sin_pi_div_two,Real.cos_pi_div_two,mul_zero,zero_mul,zero_div,sub_zero] at primitive
  have relation : 2*mean g=mean h := by
    unfold mean; linear_combination (2/Real.pi)*primitive
  have normalization := Stieltjes.normalized (one_div_pos.mpr p)
  have eq (t : ℝ) : 1/den (1/S) t=S*h t := by
    dsimp [h,den,D]
    field_simp [p.ne']
  unfold remainder at normalization; simp_rw [eq] at normalization
  have scal : mean (fun t => S*h t)=S*mean h := by unfold mean; rw [intervalIntegral.integral_const_mul]; ring
  rw [scal,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one] at normalization
  have sp := Real.sqrt_pos.mpr p
  have eq' : (1/Real.sqrt S)*S=Real.sqrt S := by field_simp; linarith only [Real.sq_sqrt p.le]
  rw [←mul_assoc,eq'] at normalization
  apply (eq_div_iff (mul_pos (by norm_num) sp).ne').mpr
  change mean g*(2*Real.sqrt S)=1
  linear_combination Real.sqrt S*relation+normalization

private theorem append (r s : List ℝ) (t : ℝ) : kernel (r++s) t=kernel r t*kernel s t := by
  induction r with
  | nil => simp [kernel]
  | cons a r ih => simp [kernel,ih,mul_assoc]

private theorem collapse (r : List ℝ) (p : ∀ u∈r, 0<u) (t : ℝ) :
    kernel r t*D (reciprocal r) t≤Real.cos t^2 := by
  induction r with
  | nil => simp [kernel,D,reciprocal]
  | cons a rs ih =>
    have ap := p a (by simp)
    have ps : ∀ u∈rs, 0<u := fun u hu => p u (by simp [hu])
    have z := ih ps
    have k := (kernel_bounds rs ps t).2
    have sc := pos_D (one_div_pos.mpr ap) t
    have sc' : scale a t=D (1/a) t := by unfold D scale; ring
    change (Real.cos t^2/scale a t*kernel rs t)*D (1/a+reciprocal rs) t≤_
    rw [sc',show Real.cos t^2/D (1/a) t*kernel rs t*D (1/a+reciprocal rs) t=
      (Real.cos t^2*(kernel rs t*D (1/a+reciprocal rs) t))/D (1/a) t by ring,div_le_iff₀ sc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    dsimp only [D] at z ⊢
    linarith only [z,mul_le_mul_of_nonneg_right k (mul_nonneg (one_div_nonneg.mpr ap.le) (sq_nonneg (Real.sin t)))]

theorem bound {r : List ℝ} {e : Bool} (p : ∀ u∈r, 0<u) {S : ℝ} (sp : 0<S) (moment : S≤reciprocal r)
    {x : ℝ} (hx : x∈Ioc (0:ℝ) 1) :
    x*remainder (kernel (fullNodes r e)) x≤1/(2*Real.sqrt S) := by
  let K := kernel (fullNodes r e)
  have nodes : ∀ a∈fullNodes r e, 0<a := by cases e <;> simp [fullNodes] <;> grind
  have ck : Continuous K := kernel_cont _ nodes
  have ds (t : ℝ) : 0<den x t := by
    by_cases z : Real.cos t=0
    · have h := Real.sin_sq_add_cos_sq t; simp only [z,zero_pow (by decide : 2≠0),add_zero] at h
      simp [den,z,h]
    · exact add_pos_of_pos_of_nonneg (mul_pos hx.1 (sq_pos_of_ne_zero z)) (sq_nonneg _)
  have cd : Continuous (den x) := by unfold den; fun_prop
  have cg := ck.div cd (fun t => (ds t).ne')
  have ch := (Real.continuous_cos.pow 2).div ((continuous_D S).pow 2) (fun t => (pow_pos (pos_D sp t) 2).ne')
  have each (t : ℝ) : x*(K t/den x t)≤Real.cos t^2/D S t^2 := by
    have pk := kernel_bounds (fullNodes r e) nodes t
    have cap : x≤den x t := by
      unfold den; nlinarith only [Real.sin_sq_add_cos_sq t,mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (Real.sin t)),
        congrArg (x*·) (Real.sin_sq_add_cos_sq t)]
    have h1 : x*(K t/den x t)≤K t := by
      rw [←mul_div_assoc,div_le_iff₀ (ds t)]; linarith only [mul_le_mul_of_nonneg_right cap pk.1]
    have kr := kernel_bounds r p t
    have d := pos_D sp t
    have c := collapse r p t
    have small : kernel r t*D S t≤Real.cos t^2 :=
      (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right moment (sq_nonneg (Real.sin t))) (Real.cos t^2)) kr.1).trans c
    have v := pow_le_pow_left₀ (mul_nonneg kr.1 d.le) small 2
    have f : K t≤(kernel r t)^2 := by
      cases e
      · simp [K,fullNodes,append,pow_two]
      · have endpts := (kernel_bounds [1] (by simp) t).2
        simpa only [K,fullNodes,if_true,append,pow_two] using mul_le_of_le_one_right
          (mul_nonneg kr.1 kr.1) endpts
    have cos2 : Real.cos t^2≤1 := by simpa using sq_le_sq' (Real.neg_one_le_cos t) (Real.cos_le_one t)
    apply (h1.trans f).trans
    rw [le_div_iff₀ (pow_pos d 2),←mul_pow]
    exact v.trans (by rw [pow_two (Real.cos t^2)]; exact mul_le_of_le_one_right (sq_nonneg _) cos2)
  have cmp := intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤Real.pi/2)
    (f:=fun t => x*(K t/den x t)) (g:=fun t => Real.cos t^2/D S t^2)
    ((continuous_const.mul cg).intervalIntegrable _ _) (ch.intervalIntegrable _ _) each
  rw [intervalIntegral.integral_const_mul] at cmp
  rw [←mass sp]
  unfold remainder mean
  calc
    _ = (2/Real.pi)*(x*(∫ t in 0..Real.pi/2, K t/den x t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cmp (by positivity)

theorem quantitative {m : ℕ} {r : List ℝ} {e : Bool} (p : ∀ u∈r, 0<u)
    (moment : (7/80)*((m:ℝ)+1)^2≤reciprocal r) {x : ℝ} (hx : x∈Ioc (0:ℝ) 1) :
    x*remainder (kernel (fullNodes r e)) x≤(172/100)/((m:ℝ)+1) := by
  let L := (m:ℝ)+1
  have lp : 0<L := by dsimp [L]; positivity
  have b := bound (e:=e) p (show 0<(7/80:ℝ)*L^2 by positivity) moment hx
  apply b.trans
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤7/80),Real.sqrt_sq lp.le,
    div_le_div_iff₀ (by positivity) lp]
  have num : 1≤(172/100)*(2*Real.sqrt (7/80)) := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤7/80)
    have n := Real.sqrt_nonneg (7/80)
    have g := (sq_le_sq₀ (by norm_num : (0:ℝ)≤295/1000) n).mp (by rw [h]; norm_num)
    linarith only [g]
  linarith only [mul_le_mul_of_nonneg_right num lp.le]

end
end MO136061.RemainderBound

end

section

/-! Symmetric Fourier vectors for the real nodal kernel. -/

open Complex Polynomial Finset MeasureTheory MO136061.GlobalFactor MO136061.AdaptiveFrame

namespace MO136061.RealBand
noncomputable section

def freq (m i : ℕ) : ℤ := 2*(i:ℤ)-m
def ch (k : ℤ) (t : ℝ) := phase ((k:ℝ)*t)
def synthesis (m : ℕ) (b : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range (m+1), b i*Real.cos ((freq m i:ℝ)*t)
def symmetric (m : ℕ) (b : ℕ → ℝ) := ∀ i≤m, b (m-i)=b i

theorem reversed {m i : ℕ} (h : i≤m) : freq m (m-i)= -freq m i := by dsimp [freq]; omega

theorem reflect {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∑ j ∈ range (m+1), f (m-j))=∑ j ∈ range (m+1), f j := by
  simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (m+1)

theorem ch_mul (a b : ℤ) (t : ℝ) : ch a t*ch b t=ch (a+b) t := by
  unfold ch phase; rw [←Complex.exp_add]; congr 1; push_cast; ring

theorem expansion {m : ℕ} (P : ℂ[X]) (hp : P.natDegree≤m) (t : ℝ) :
    band m P t=∑ i ∈ range (m+1), P.coeff i*ch (freq m i) t := by
  have rep (z : ℂ) : P.eval z=∑ i ∈ range (m+1), P.coeff i*z^i := by
    conv_lhs => rw [P.as_sum_range' (m+1) (by omega)]
    simp only [eval_finsetSum,eval_monomial]
  rw [band,rep,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_div_assoc]
  congr 1
  unfold phase ch freq
  rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_sub]
  congr 1; push_cast; ring

private theorem cos_rev {m i : ℕ} (hi : i≤m) (t : ℝ) :
    Real.cos ((freq m (m-i):ℝ)*t)=Real.cos ((freq m i:ℝ)*t) := by rw [reversed hi,Int.cast_neg,neg_mul,Real.cos_neg]

theorem frame (r : List ℝ) (e : Bool) (p : ∀ u∈r, 0<u) :
    let m := 2*r.length+parity e
    ∃ b : ℕ → ℝ, symmetric m b ∧ (∑ i ∈ range (m+1), b i)=1 ∧
      ∀ t, envelope r (parity e) t=synthesis m b t := by
  let m := 2*r.length+parity e
  let P := polynomial r (parity e)
  let a := fun i => (P.coeff i).re
  let b := fun i => (a i+a (m-i))/2
  have sym : symmetric m b := by
    intro i hi; dsimp [b]; rw [show m-(m-i)=i by omega]; ring
  have complex_form (t : ℝ) : (envelope r (parity e) t:ℂ)=∑ i ∈ range (m+1), P.coeff i*ch (freq m i) t :=
    (represented r _ t p).trans (expansion P (size _ _) t)
  have real_form (t : ℝ) : envelope r (parity e) t=synthesis m a t := by
    have add := congrArg Complex.re (congrArg₂ (·+·) (complex_form t) (complex_form (-t)))
    have even : envelope r (parity e) (-t)=envelope r (parity e) t := by simp [envelope]
    rw [even,←Finset.sum_add_distrib,Complex.add_re,Complex.re_sum] at add
    simp only [Complex.ofReal_re] at add
    have each (i : ℕ) : (P.coeff i*ch (freq m i) t+P.coeff i*ch (freq m i) (-t)).re=
        2*(a i*Real.cos ((freq m i:ℝ)*t)) := by
      simp only [ch,phase,FejerRiesz.circle_value,mul_neg,Real.cos_neg,Real.sin_neg,Complex.add_re,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,Complex.mul_im,I_re,I_im,
        zero_mul,mul_zero,add_zero,zero_add,mul_one,sub_zero,a]
      ring
    simp_rw [each] at add; rw [←Finset.mul_sum] at add
    unfold synthesis; linarith only [add]
  have repr (t : ℝ) : envelope r (parity e) t=synthesis m b t := by
    let c := fun i : ℕ => Real.cos ((freq m i:ℝ)*t)
    have rf := reflect m (fun i => a i*c i)
    have same (i : ℕ) (hi : i∈range (m+1)) : a (m-i)*c (m-i)=a (m-i)*c i :=
      congrArg (a (m-i)*·) (cos_rev (by simpa using hi) t)
    rw [Finset.sum_congr rfl same] at rf
    have expand (i : ℕ) : b i*c i=(a i*c i+a (m-i)*c i)/2 := by dsimp [b]; ring
    rw [real_form]
    change (∑ i ∈ range (m+1), a i*c i)=∑ i ∈ range (m+1), b i*c i
    simp_rw [expand]; rw [←Finset.sum_div,Finset.sum_add_distrib,rf]; ring
  have origin := repr 0
  simp only [envelope,Real.cos_zero,one_pow,Real.sin_zero,zero_pow (by decide : 2≠0),node_origin,one_mul,
    synthesis,mul_zero,Real.cos_zero,mul_one] at origin
  exact ⟨b,sym,origin.symm,repr⟩

theorem complex_synthesis {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (t : ℝ) :
    (synthesis m b t:ℂ)=∑ j ∈ range (m+1), (b j:ℂ)*ch (freq m j) t := by
  let v := fun i => b i*Real.sin ((freq m i:ℝ)*t)
  have rf := reflect m v
  have e (i : ℕ) (hi : i∈range (m+1)) : v (m-i)= -v i := by
    have le : i≤m := by simpa using hi
    simp [v,sym i le,reversed le]
  rw [Finset.sum_congr rfl e,Finset.sum_neg_distrib] at rf
  have z : (∑ i ∈ range (m+1), v i)=0 := by linarith only [rf]
  apply Complex.ext
  · simp only [synthesis,Complex.ofReal_re,Complex.re_sum,ch,phase,FejerRiesz.circle_value,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
  · simpa only [Complex.ofReal_im,Complex.im_sum,ch,phase,FejerRiesz.circle_value,
      Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,mul_one,mul_zero,zero_mul,zero_add,add_zero] using z.symm

end
end MO136061.RealBand

end

section

/-! The Toeplitz equations of the adaptive contact kernel. -/

open Set Finset Polynomial MeasureTheory MO136061.RealBand MO136061.AdaptiveFrame MO136061.WeightedRule
open MO136061.BandNorm MO136061.ContactMoment MO136061.Normalized

namespace MO136061.KernelRows
noncomputable section

private def test (e : Bool) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1-C (if e then 4 else 2)*X
  | n+2 => C 2*(1-C 2*X)*test e (n+1)-test e n

private theorem test_degree (e : Bool) (k : ℕ) : (test e k).natDegree≤k := by
  have base (a : ℝ) : (1-C a*X).natDegree≤1 := natDegree_sub_le_of_le (m:=1) (n:=1)
    (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  induction k using Nat.twoStepInduction with
  | zero => simp [test]
  | one => exact base _
  | more k a b =>
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans (base _)) b).trans (by omega)))
      (a.trans (by omega))

private theorem test_value (k : ℕ) (e : Bool) (t : ℝ) :
    Real.cos t^(parity e)*(test e k).eval (Real.sin t^2)=Real.cos ((2*(k:ℝ)+(parity e:ℝ))*t) := by
  have ang : 1-2*Real.sin t^2=Real.cos (2*t) := by
    rw [Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq t]
  induction k using Nat.twoStepInduction with
  | zero => cases e <;> simp [parity,test]
  | one =>
    cases e
    · simpa [test,parity] using ang
    · simp only [test,parity,if_true,pow_one,eval_sub,eval_one,eval_mul,eval_C,eval_X,Nat.cast_one]
      norm_num only
      rw [Real.cos_three_mul]
      linear_combination -4*Real.cos t*(Real.sin_sq_add_cos_sq t)
  | more k a b =>
    simp only [test,eval_sub,eval_mul,eval_C,eval_one,eval_X,ang]
    let s := (2*((k:ℝ)+1)+(parity e:ℝ))*t
    have x : (2*(k:ℝ)+(parity e:ℝ))*t=s-2*t := by dsimp [s]; ring
    have y : (2*((k+2:ℕ):ℝ)+(parity e:ℝ))*t=s+2*t := by dsimp [s]; push_cast; ring
    rw [y]
    rw [Nat.cast_succ] at b
    have mm : Real.cos (s+2*t)+Real.cos (s-2*t)=2*Real.cos (2*t)*Real.cos s := by
      rw [Real.cos_add,Real.cos_sub]; ring
    rw [x] at a
    change _=Real.cos s at b
    linear_combination 2*Real.cos (2*t)*b-a-mm

theorem row {m : ℕ} {r : List ℝ} {e : Bool} (sz : 2*r.length+parity e=m)
    (p : ∀ x∈r, x∈Ioo (0:ℝ) 1) (τ : ℝ[X]) (w : ℝ → ℝ)
    (rule : ∀ Q : ℝ[X], Q.natDegree≤m-1 → functional τ Q=∑ x ∈ KernelMinimum.sample r e, w x*Q.eval x)
    (i : ℕ) (hi : i≤m) :
    let f := fun t => envelope r (parity e) (3*t)
    mass (fun t => τ.eval (y t)*f t*Real.cos ((freq m i:ℝ)*(3*t)))=
    mass (fun t => τ.eval (y t)*f t*f t) := by
  let f := fun t => envelope r (parity e) (3*t)
  let q := fun t => τ.eval (y t)*f t
  have cf : Continuous f := (frame_cont r (parity e)).comp (continuous_const.mul continuous_id)
  have cq : Continuous q := (τ.continuous.comp cy).mul cf
  have ep : parity e≤1 := by cases e <;> simp [parity]
  obtain ⟨k,le,angle⟩ : ∃ k≤r.length, ∀ t : ℝ, Real.cos ((freq m i:ℝ)*t)=Real.cos ((2*(k:ℝ)+(parity e:ℝ))*t) := by
    by_cases h : i≤r.length
    · refine ⟨r.length-i,by omega,fun t => ?_⟩
      have z : freq m i= -(2*((r.length-i:ℕ):ℤ)+parity e) := by dsimp [freq]; omega
      rw [z]; push_cast; rw [neg_mul,Real.cos_neg]
    · refine ⟨i-r.length-parity e,by omega,fun t => ?_⟩
      have z : freq m i=2*((i-r.length-parity e:ℕ):ℤ)+parity e := by dsimp [freq]; omega
      rw [z]; push_cast; rfl
  have one := test_value k e 0
  simp only [Real.cos_zero,one_pow,Real.sin_zero,zero_pow (by decide : 2≠0),one_mul,mul_zero,Real.cos_zero] at one
  have orth := KernelMinimum.orthogonal r e τ w p (by simpa only [sz] using rule) (test e k) ((test_degree _ _).trans le) one
  change (∫ t in 0..2*Real.pi, q t*(f t-Real.cos (3*t)^parity e*(test e k).eval (Real.sin (3*t)^2)))=0 at orth
  simp_rw [test_value,←angle,mul_sub] at orth
  rw [intervalIntegral.integral_sub (f:=fun t => q t*f t) (g:=fun t => q t*Real.cos ((freq m i:ℝ)*(3*t)))
    ((cq.mul cf).intervalIntegrable _ _) ((cq.mul (by fun_prop)).intervalIntegrable _ _)] at orth
  exact congrArg (·/(2*Real.pi)) (sub_eq_zero.mp orth).symm

def atFreq (m : ℕ) (b : ℕ → ℝ) (v : ℤ) := ∑ i ∈ range (m+1), if freq m i=v then b i else 0
def cs (v : ℤ) (t : ℝ) := Real.cos ((v:ℝ)*(3*t))
theorem cc (v : ℤ) : Continuous (cs v) := by unfold cs; fun_prop

theorem at_index {m : ℕ} (b : ℕ → ℝ) (i : ℕ) (hi : i≤m) : atFreq m b (freq m i)=b i := by
  classical
  have inj (j : ℕ) : freq m j=freq m i ↔ j=i := by dsimp [freq]; omega
  simp [atFreq,inj,show i<m+1 by omega]

theorem at_bound {m : ℕ} {b : ℕ → ℝ} {M : ℝ} (mp : 0≤M) (mx : ∀ i≤m, |b i|≤M) (v : ℤ) :
    |atFreq m b v|≤M := by
  by_cases h : ∃ i≤m, freq m i=v
  · obtain ⟨i,hi,rfl⟩ := h; rw [at_index _ _ hi]; exact mx _ hi
  · have zero : ∀ i∈range (m+1), (if freq m i=v then b i else 0)=0 := by
      intro i hi; rw [if_neg (fun e => h ⟨i,by simpa using hi,e⟩)]
    simpa only [atFreq,Finset.sum_eq_zero zero,abs_zero] using mp

private theorem trig_mean (a : ℤ) : mass (cs a)=if a=0 then 1 else 0 := by
  by_cases z : a=0
  · subst a; simp [mass,cs,intervalIntegral.integral_const,smul_eq_mul,Real.pi_ne_zero]
  rw [if_neg z]
  let k := (3*a:ℤ)
  have nz : (k:ℝ)≠0 := Int.cast_ne_zero.mpr (by dsimp [k]; omega)
  have eq (t : ℝ) : cs a t=Real.cos ((k:ℝ)*t) := by unfold cs; congr 1; dsimp [k]; push_cast; ring
  unfold mass; simp_rw [eq]
  rw [intervalIntegral.integral_comp_mul_left Real.cos nz,mul_zero,integral_cos]
  have s : Real.sin ((k:ℝ)*(2*Real.pi))=0 := by simpa using Real.sin_add_int_mul_two_pi 0 k
  simp [s]

theorem mass_sum {I : Finset ℕ} (f : ℕ → ℝ → ℝ) (cf : ∀ i∈I, Continuous (f i)) :
    mass (fun t => ∑ i ∈ I, f i t)=∑ i ∈ I, mass (f i) := by
  unfold mass; rw [intervalIntegral.integral_finsetSum (f:=f) (fun i hi => (cf i hi).intervalIntegrable _ _),Finset.sum_div]

theorem mass_linear (a b : ℝ) (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) :
    mass (fun t => a*f t+b*g t)=a*mass f+b*mass g := by
  unfold mass
  rw [intervalIntegral.integral_add (f:=fun t => a*f t) (g:=fun t => b*g t)
    ((continuous_const.mul cf).intervalIntegrable _ _) ((continuous_const.mul cg).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]; ring

theorem product (u v : ℤ) (t : ℝ) : cs u t*cs v t=(1/2)*cs (u-v) t+(1/2)*cs (u+v) t := by
  simp only [cs,Int.cast_sub,Int.cast_add,sub_mul,add_mul,Real.cos_sub,Real.cos_add]; ring

theorem pick {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (v : ℤ) :
    mass (fun t => synthesis m b (3*t)*cs v t)=atFreq m b v := by
  classical
  have a (i : ℕ) : mass (fun t => (b i*cs (freq m i) t)*cs v t)=
      ((if freq m i=v then b i else 0)+(if freq m i= -v then b i else 0))/2 := by
    have eq (t : ℝ) : (b i*cs (freq m i) t)*cs v t=
        (b i/2)*cs (freq m i-v) t+(b i/2)*cs (freq m i+v) t := by rw [mul_assoc,product]; ring
    simp_rw [eq]; rw [mass_linear _ _ _ _ (cc _) (cc _),trig_mean,trig_mean]
    simp only [sub_eq_zero,show freq m i+v=0 ↔ freq m i= -v by omega]
    split_ifs <;> ring
  have rev := reflect m (fun i => if freq m i= -v then b i else 0)
  have each (i : ℕ) (hi : i∈range (m+1)) :
      (if freq m (m-i)= -v then b (m-i) else 0)=(if freq m i=v then b i else 0) := by
    have le : i≤m := by simpa using hi
    simp [reversed le,sym i le]
  rw [Finset.sum_congr rfl each] at rev
  change mass (fun t => (∑ i ∈ range (m+1), b i*cs (freq m i) t)*cs v t)=_
  simp_rw [Finset.sum_mul]
  rw [mass_sum (fun i t => b i*cs (freq m i) t*cs v t) (fun i _ => (continuous_const.mul (cc _)).mul (cc _))]
  simp_rw [a]; rw [←Finset.sum_div,Finset.sum_add_distrib,←rev]; unfold atFreq; ring

end
end MO136061.KernelRows

end

section

/-! The finite convolution of the potential with the nodal Fourier coefficients. -/

open Set Finset Polynomial MeasureTheory MO136061.RealBand MO136061.AdaptiveFrame
open MO136061.KernelRows MO136061.WeightedRule MO136061.BandNorm MO136061.ContactMoment MO136061.Normalized

namespace MO136061.ToeplitzRows
noncomputable section

def window (m : ℕ) (b : ℕ → ℝ) (v : ℤ) : ℕ → ℝ
  | 0 => atFreq m b v
  | k+1 => window m b v k+atFreq m b (v-2*(k+1:ℕ))+atFreq m b (v+2*(k+1:ℕ))

theorem window_bound {m : ℕ} {b : ℕ → ℝ} {M : ℝ} (mp : 0≤M) (mx : ∀ i≤m, |b i|≤M) (v : ℤ) (k : ℕ) :
    |window m b v k|≤(2*(k:ℝ)+1)*M := by
  induction k with
  | zero => simpa [window] using at_bound mp mx v
  | succ k ih =>
    unfold window
    have l := (abs_add_le (window m b v k) (atFreq m b (v-2*(k+1:ℕ)))).trans (add_le_add ih (at_bound mp mx _))
    have h := (abs_add_le (window m b v k+atFreq m b (v-2*(k+1:ℕ))) (atFreq m b (v+2*(k+1:ℕ)))).trans (add_le_add l (at_bound mp mx _))
    exact h.trans_eq (by push_cast; ring)

private theorem syn_cont (m : ℕ) (b : ℕ → ℝ) : Continuous (fun t => synthesis m b (3*t)) := by
  unfold synthesis; apply continuous_finsetSum; intro i _; fun_prop

private theorem mass_add {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) :
    mass (fun t => f t+g t)=mass f+mass g := by simpa using mass_linear 1 1 f g cf cg

private theorem mass_const (c : ℝ) (f : ℝ → ℝ) : mass (fun t => c*f t)=c*mass f := by
  unfold mass; rw [intervalIntegral.integral_const_mul]; ring

theorem convolve {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (v : ℤ) (k : ℕ) :
    mass (fun t => (sineQuot k).eval (y t)*synthesis m b (3*t)*cs v t)=window m b v k := by
  let f := fun t => synthesis m b (3*t)
  have cf : Continuous f := syn_cont _ _
  induction k with
  | zero => simpa only [sineQuot,eval_one,one_mul,window] using pick sym v
  | succ k ih =>
    let z := (2:ℤ)*(k+1:ℕ)
    let g := fun t => (sineQuot k).eval (y t)*f t*cs v t
    let h := fun (u : ℤ) t => f t*cs u t
    have cg : Continuous g := (((sineQuot k).continuous.comp cy).mul cf).mul (cc _)
    have ch (u : ℤ) : Continuous (h u) := cf.mul (cc _)
    have each (t : ℝ) : (sineQuot (k+1)).eval (y t)*synthesis m b (3*t)*cs v t=g t+h (v-z) t+h (v+z) t := by
      have eq : (sineQuot (k+1)).eval (y t)=(sineQuot k).eval (y t)+2*cs z t := by
        rw [y,sineQuot_step]; congr 2; dsimp [cs,z]; congr 1; push_cast; ring
      rw [eq]; dsimp only [g,h,f]
      linear_combination 2*synthesis m b (3*t)*(KernelRows.product v z t)
    simp_rw [each]
    rw [mass_add (f:=fun t => g t+h (v-z) t) (g:=h (v+z)) (cg.add (ch _)) (ch _),
      mass_add (f:=g) (g:=h (v-z)) cg (ch _)]
    change mass (fun t => (sineQuot k).eval (y t)*synthesis m b (3*t)*cs v t)+
      mass (fun t => synthesis m b (3*t)*cs (v-z) t)+mass (fun t => synthesis m b (3*t)*cs (v+z) t)=_
    rw [ih,pick sym,pick sym]; rfl

theorem equations {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {r : List ℝ} {e : Bool} (sz : 2*r.length+parity e=m) (p : ∀ x∈r, x∈Ioo (0:ℝ) 1)
    (u : ℕ → ℝ) (w : ℝ → ℝ) (rule : ∀ Q : ℝ[X], Q.natDegree≤m-1 →
      functional (potential N u) Q=∑ x ∈ KernelMinimum.sample r e, w x*Q.eval x)
    {b : ℕ → ℝ} (sym : symmetric m b) (repr : ∀ t, envelope r (parity e) t=synthesis m b t)
    (i : ℕ) (le : i≤m) :
    (∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*window m b (freq m i) k)=
      mass (fun t => (potential N u).eval (y t)*synthesis m b (3*t)*synthesis m b (3*t)) := by
  let v := freq m i
  let a := fun k => weight (6*k+3)*u (6*k+3)
  let f := fun t => synthesis m b (3*t)
  let g := fun (k : ℕ) (t : ℝ) => (sineQuot k).eval (y t)*f t*cs v t
  have cg (k : ℕ) : Continuous (g k) := (((sineQuot k).continuous.comp cy).mul (syn_cont _ _)).mul (cc _)
  have rw' := row sz p (potential N u) w rule i le
  dsimp only at rw'; simp only [repr] at rw'
  have each (t : ℝ) : (potential N u).eval (y t)*f t*cs v t=∑ k ∈ range m, a k*g k t := by
    rw [PotentialBounds.potential_sum lo hi,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _; dsimp [a,g]; ring
  change mass (fun t => (potential N u).eval (y t)*f t*cs v t)=_ at rw'
  rw [←rw']; simp_rw [each]
  rw [mass_sum (fun k t => a k*g k t) (fun k _ => continuous_const.mul (cg k))]
  simp only [mass_const]
  apply Finset.sum_congr rfl
  intro k _; rw [show mass (g k)=window m b v k from convolve sym v k]

/-- The leading coefficient separates from every finite Toeplitz row with
an absolute row sum bounded by 0.29. -/
theorem near {m N : ℕ} (hm : 1≤m) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {u b : ℕ → ℝ} (su : SymmetricOptimizer.select N u=u) (fu : Ball N 0 u) (amp : 5/4≤|u 3|)
    {M lam : ℝ} (mp : 0≤M) (mx : ∀ i≤m, |b i|≤M)
    (rows : ∀ i≤m, (∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*window m b (freq m i) k)=lam) (i : ℕ) (le : i≤m) :
    |lam-u 3*b i|≤(29/100)*M := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have eq := rows i le
  rw [Finset.sum_range_succ'] at eq
  simp only [Nat.mul_zero,Nat.zero_add,show weight 3=1 by norm_num [weight],one_mul,window,at_index b i le] at eq
  rw [←eq,add_sub_cancel_right]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bound (k : ℕ) : |weight (6*(k+1)+3)*u (6*(k+1)+3)*window (n+1) b (freq (n+1) i) (k+1)|≤
      (|weight (6*(k+1)+3)*u (6*(k+1)+3)| * (2*((k:ℝ)+1)+1))*M := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_succ] using window_bound mp mx (freq (n+1) i) (k+1)) (abs_nonneg _)
  have upper := Finset.sum_le_sum (s:=range n) (fun k _ => bound k)
  rw [←Finset.sum_mul] at upper
  exact upper.trans (mul_le_mul_of_nonneg_right (PotentialBounds.tail_sum lo hi su fu amp).le mp)

end
end MO136061.ToeplitzRows

end

section

/-! Positive upper and lower envelopes for every adaptive Fourier coefficient. -/

open Set Finset Polynomial MeasureTheory MO136061.RealBand MO136061.WeightedRule
open MO136061.KernelRows MO136061.BandNorm MO136061.ContactMoment MO136061.Normalized MO136061.SymmetricOptimizer

namespace MO136061.KernelCoefficients
noncomputable section

def F (m : ℕ) (b : ℕ → ℝ) (t : ℝ) := synthesis m b (3*t)
private theorem cF (m : ℕ) (b : ℕ → ℝ) : Continuous (F m b) := by
  unfold F synthesis; apply continuous_finsetSum; intro i _; fun_prop

private theorem mass_const (c : ℝ) (f : ℝ → ℝ) : mass (fun t => c*f t)=c*mass f := by
  unfold mass; rw [intervalIntegral.integral_const_mul]; ring

private theorem mass_mono {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (h : ∀ t, f t≤g t) : mass f≤mass g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _) h) (by positivity)

theorem pairing (m : ℕ) (b : ℕ → ℝ) (q : ℝ → ℝ) (cq : Continuous q) :
    mass (fun t => q t*F m b t)=∑ i ∈ range (m+1), b i*mass (fun t => q t*cs (freq m i) t) := by
  have eq (t : ℝ) : q t*F m b t=∑ i ∈ range (m+1), b i*(q t*cs (freq m i) t) := by
    change q t*(∑ i ∈ range (m+1), b i*cs (freq m i) t)=_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [eq]
  rw [mass_sum (fun i t => b i*(q t*cs (freq m i) t)) (fun i _ => continuous_const.mul (cq.mul (cc _)))]
  simp only [mass_const]

theorem parseval {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) :
    mass (fun t => F m b t*F m b t)=∑ i ∈ range (m+1), b i^2 := by
  rw [pairing m b _ (cF _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show mass (fun t => F m b t*cs (freq m i) t)=b i from (pick sym _).trans (at_index _ _ (by simpa using hi)),pow_two]

theorem variance {m : ℕ} {b : ℕ → ℝ} {t : ℝ → ℝ} (ct : Continuous t) {a r : ℝ} (pos : 0≤a-r)
    (weights : ∀ s, a-r≤t s ∧ t s≤a+r) (sym : symmetric m b) (one : ∑ i ∈ range (m+1), b i=1)
    {lam : ℝ} (value : mass (fun s => t s*F m b s*F m b s)=lam)
    (rows : ∀ i≤m, mass (fun s => t s*F m b s*cs (freq m i) s)=lam) :
    a-r≤lam*((m:ℝ)+1) ∧ lam*((m:ℝ)+1)≤a+r := by
  let L := (m:ℝ)+1
  have lp : 0<L := by dsimp [L]; positivity
  let f := F m b
  let c := fun _ : ℕ => 1/L
  let g := F m c
  have cf : Continuous f := cF _ _
  have cg : Continuous g := cF _ _
  have mF := parseval sym
  change mass (fun s => f s*f s)=_ at mF
  have mG : mass (fun s => g s*g s)=1/L := by
    rw [show mass (fun s => g s*g s)=_ from parseval (m:=m) (b:=c) (fun _ _ => rfl)]
    simp only [c,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    change L*(1/L)^2=1/L; field_simp
  have bound := Finset.sum_mul_sq_le_sq_mul_sq (range (m+1)) (fun _ => (1:ℝ)) b
  simp only [one_mul,one,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,mul_one] at bound
  have low := mass_mono (continuous_const.mul (cf.mul cf)) ((ct.mul cf).mul cf) (fun s =>
    show (a-r)*(f s*f s)≤t s*f s*f s by
      rw [mul_assoc (t s)]
      exact mul_le_mul_of_nonneg_right (weights s).1 (mul_self_nonneg _))
  change mass (fun s => (a-r)*(f s*f s))≤mass (fun s => t s*F m b s*F m b s) at low
  rw [mass_const,mF,value] at low
  have lo := mul_le_mul_of_nonneg_right low lp.le
  have mixed := pairing m c (fun s => t s*f s) (ct.mul cf)
  have eq (i : ℕ) (hi : i∈range (m+1)) : c i*mass (fun s => t s*f s*cs (freq m i) s)=1/L*lam := by
    rw [rows i (by simpa using hi)]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at mixed
  change mass (fun s => t s*f s*g s)=L*(1/L*lam) at mixed
  rw [show L*(1/L*lam)=lam by field_simp] at mixed
  have q (s : ℝ) : 2*(t s*f s*g s)≤t s*f s*f s+(a+r)*(g s*g s) := by
    nlinarith only [mul_nonneg (pos.trans (weights s).1) (sq_nonneg (f s-g s)),
      mul_nonneg (sub_nonneg.mpr (weights s).2) (sq_nonneg (g s))]
  have hi := mass_mono (continuous_const.mul ((ct.mul cf).mul cg)) (((ct.mul cf).mul cf).add (continuous_const.mul (cg.mul cg))) q
  change mass (fun s => 2*(t s*f s*g s))≤mass (fun s => t s*f s*f s+(a+r)*(g s*g s)) at hi
  rw [mass_const,mixed] at hi
  have add := mass_linear 1 (a+r) (fun s => t s*f s*f s) (fun s => g s*g s) ((ct.mul cf).mul cf) (cg.mul cg)
  simp only [one_mul] at add
  rw [add,value,mG] at hi
  have up : lam≤(a+r)/L := by
    rw [show (a+r)/L=(a+r)*(1/L) by ring]; linarith only [hi]
  change a-r≤lam*L ∧ lam*L≤a+r
  exact ⟨by dsimp only [L] at lo ⊢; linarith only [lo,mul_le_mul_of_nonneg_left bound pos],(le_div_iff₀ lp).mp up⟩

theorem estimates {m : ℕ} {b : ℕ → ℝ} {a lam : ℝ} (amp : 5/4≤a)
    (vp : a-29/100≤lam*((m:ℝ)+1)) (vq : lam*((m:ℝ)+1)≤a+29/100)
    (near : ∀ M, 0≤M → (∀ i≤m, |b i|≤M) → ∀ i≤m, |lam-a*b i|≤(29/100)*M) :
    ∀ i≤m, 67/125≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤161/100 := by
  let L := (m:ℝ)+1
  have lp : 0<L := by dsimp [L]; positivity
  have ap : 0<a := by linarith only [amp]
  have rp : 0<a-29/100 := by linarith only [amp]
  obtain ⟨k,hk,big⟩ := Finset.exists_max_image (range (m+1)) (fun i => |b i|) ⟨0,by simp⟩
  let M := |b k|
  have mx (i : ℕ) (hi : i≤m) : |b i|≤M := big i (by simpa using hi)
  have lm : 0<lam := pos_of_mul_pos_left (lt_of_lt_of_le rp vp) lp.le
  have ub : (a-29/100)*M≤lam := by
    have er := near M (abs_nonneg _) mx k (by simpa using hk)
    have tr := abs_sub_le (a*b k) lam 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_pos ap,abs_sub_comm,abs_of_pos lm] at tr
    dsimp only [M] at er ⊢
    linarith only [er,tr]
  intro i hi
  have err := (abs_le.mp (near M (abs_nonneg _) mx i hi)).2
  have e : (a-2*(29/100))*lam≤(a-29/100)*(a*b i) := by
    nlinarith only [mul_le_mul_of_nonneg_left err rp.le,mul_le_mul_of_nonneg_left ub (by norm_num : (0:ℝ)≤29/100)]
  have es := mul_le_mul_of_nonneg_right e lp.le
  have lo := mul_le_mul_of_nonneg_left vp (show 0≤a-2*(29/100) by linarith only [amp])
  have z : (a-29/100)*(a-2*(29/100))≤(a-29/100)*(a*(b i*L)) := by dsimp only [L] at *; linarith only [lo,es]
  have z' := le_of_mul_le_mul_left z rp
  have upper := mul_le_mul_of_nonneg_right ub lp.le
  have cmp : (a-29/100)*(M*L)≤a+29/100 := by dsimp only [L] at *; linarith only [upper,vq]
  have final : M*L≤161/100 := le_of_mul_le_mul_left (cmp.trans (by linarith only [amp])) rp
  exact ⟨le_of_mul_le_mul_left (by linarith only [z',amp] : a*(67/125)≤a*(b i*L)) ap,
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (mx i hi)) lp.le).trans final⟩

end
end MO136061.KernelCoefficients

end

section

/-! The second Fourier moment of the nodal kernel controls the reciprocal roots. -/

open Finset Polynomial MO136061.RealBand MO136061.AdaptiveFrame MO136061.RemainderBound

namespace MO136061.KernelMoment
noncomputable section

private def flat (f : ℝ → ℝ) (v a : ℝ) :=
  f 0=v ∧ ∃ g : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) ∧ g 0=0 ∧ HasDerivAt g a 0

private theorem unique {f : ℝ → ℝ} {v w a b : ℝ} (h : flat f v a) (h' : flat f w b) : a=b := by
  obtain ⟨_,g,hg,_,dg⟩ := h
  obtain ⟨_,k,hk,_,dk⟩ := h'
  have eq : g=k := funext (fun t => (hg t).unique (hk t))
  rw [eq] at dg; exact dg.unique dk

private theorem constant (c : ℝ) : flat (fun _ => c) c 0 :=
  ⟨rfl,fun _ => 0,fun t => hasDerivAt_const t c,rfl,hasDerivAt_const 0 0⟩

private theorem scale {f : ℝ → ℝ} {v a : ℝ} (c : ℝ) (h : flat f v a) :
    flat (fun t => c*f t) (c*v) (c*a) := by
  obtain ⟨v0,g,d,g0,dg⟩ := h
  exact ⟨by simp [v0],fun t => c*g t,fun t => (d t).const_mul _,by simp [g0],dg.const_mul _⟩

private theorem add {f h : ℝ → ℝ} {v w a b : ℝ} (x : flat f v a) (y : flat h w b) :
    flat (fun t => f t+h t) (v+w) (a+b) := by
  obtain ⟨f0,g,d,g0,dg⟩ := x; obtain ⟨h0,k,e,k0,dk⟩ := y
  exact ⟨by simp [f0,h0],fun t => g t+k t,fun t => (d t).add (e t),by simp [g0,k0],dg.add dk⟩

private theorem mul {f h : ℝ → ℝ} {v w a b : ℝ} (x : flat f v a) (y' : flat h w b) :
    flat (fun t => f t*h t) (v*w) (a*w+v*b) := by
  obtain ⟨f0,g,d,g0,dg⟩ := x; obtain ⟨h0,k,e,k0,dk⟩ := y'
  refine ⟨by simp [f0,h0],fun t => g t*h t+f t*k t,fun t => (d t).mul (e t),by simp [g0,k0],?_⟩
  convert (dg.mul (e 0)).add ((d 0).mul dk) using 1 <;> first | rfl | simp [f0,h0,g0,k0]

private theorem cosine (k : ℝ) : flat (fun t => Real.cos (k*t)) 1 (-k^2) := by
  let g := fun t => -Real.sin (k*t)*k
  have dg (t : ℝ) : HasDerivAt (fun t => Real.cos (k*t)) (g t) t := by
    convert (Real.hasDerivAt_cos (k*t)).comp t ((hasDerivAt_id t).const_mul k) using 1 <;> first | rfl | (dsimp [g]; ring)
  refine ⟨by simp,g,dg,by simp [g],?_⟩
  have ds := (((Real.hasDerivAt_sin (k*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul k)).neg).mul_const k
  simpa [g,pow_two] using ds

private theorem sum (n : ℕ) (f : ℕ → ℝ → ℝ) (v a : ℕ → ℝ) (jets : ∀ i, flat (f i) (v i) (a i)) :
    flat (fun t => ∑ i ∈ range n, f i t) (∑ i ∈ range n, v i) (∑ i ∈ range n, a i) := by
  induction n with
  | zero => simpa using constant 0
  | succ n ih => simpa only [Finset.sum_range_succ] using add ih (jets n)

private theorem node (r : List ℝ) :
    flat (fun t => (Stieltjes.nodes r).eval (Real.sin t^2)) 1 (-2*reciprocal r) := by
  induction r with
  | nil => simpa [Stieltjes.nodes,reciprocal] using constant 1
  | cons a r ih =>
    have form (t : ℝ) : (Stieltjes.factor a).eval (Real.sin t^2)=1-1/(2*a)+(1/(2*a))*Real.cos (2*t) := by
      simp only [Stieltjes.factor,eval_sub,eval_one,eval_mul,eval_X,eval_C,Real.cos_two_mul]
      rw [div_mul_eq_div_div]
      linear_combination -(1/a)*(Real.sin_sq_add_cos_sq t)
    have factor : flat (fun t => (Stieltjes.factor a).eval (Real.sin t^2)) 1 (-2*(1/a)) := by
      simp_rw [form]
      have c := add (constant (1-1/(2*a))) (scale (1/(2*a)) (cosine 2))
      convert c using 1 <;> first | rfl | (simp only [div_mul_eq_div_div]; ring)
    have h := mul factor ih
    simpa [Stieltjes.nodes,reciprocal,mul_add] using h

theorem identity {m : ℕ} {r : List ℝ} {e : Bool} {b : ℕ → ℝ}
    (repr : ∀ t, envelope r (parity e) t=synthesis m b t) :
    2*reciprocal r+(parity e:ℝ)=∑ i ∈ range (m+1), b i*(freq m i:ℝ)^2 := by
  have jetF : flat (envelope r (parity e)) 1 (-(2*reciprocal r+(parity e:ℝ))) := by
    cases e
    · have z : envelope r (parity false)=(fun t => (Stieltjes.nodes r).eval (Real.sin t^2)) := by funext t; simp [envelope,parity]
      rw [z]; simpa [parity] using node r
    · have h := mul (cosine 1) (node r)
      convert h using 1 <;> first | (funext t; simp [envelope,parity]) | (simp [parity] <;> ring)
  have jetb (i : ℕ) := scale (b i) (cosine (freq m i:ℝ))
  have jets := sum (m+1) _ _ _ jetb
  have eq : envelope r (parity e)=synthesis m b := funext repr
  rw [eq] at jetF
  have d := unique jetF jets
  simp only [mul_neg,Finset.sum_neg_distrib] at d
  linarith only [d]

theorem sum_freq (m : ℕ) :
    3*(∑ i ∈ range (m+1), (freq m i:ℝ)^2)=((m:ℝ)+1)*(((m:ℝ)+1)^2-1) := by
  have sums (n : ℕ) : 2*(∑ i ∈ range (n+1), (i:ℝ))=(n:ℝ)*((n:ℝ)+1) ∧
      6*(∑ i ∈ range (n+1), (i:ℝ)^2)=(n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ (n:=n+1),Finset.sum_range_succ (f:=fun i : ℕ => (i:ℝ)^2) (n:=n+1)]
      push_cast; constructor <;> linarith only [ih.1,ih.2]
  have expand (i : ℕ) : (freq m i:ℝ)^2=4*(i:ℝ)^2-(4*(m:ℝ))*(i:ℝ)+(m:ℝ)^2 := by dsimp [freq]; push_cast; ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
  linear_combination 2*(sums m).2-6*(m:ℝ)*(sums m).1

theorem lower {m : ℕ} (large : 19≤m+1) {r : List ℝ} {e : Bool} {b : ℕ → ℝ}
    (repr : ∀ t, envelope r (parity e) t=synthesis m b t)
    (low : ∀ i≤m, 67/125≤b i*((m:ℝ)+1)) :
    (7/80)*((m:ℝ)+1)^2≤reciprocal r := by
  let L := (m:ℝ)+1
  have big : (19:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have lp : 0<L := by linarith only [big]
  have q (i : ℕ) (hi : i∈range (m+1)) : (67/125)*(freq m i:ℝ)^2≤L*(b i*(freq m i:ℝ)^2) := by
    have h := mul_le_mul_of_nonneg_right (low i (by simpa using hi)) (sq_nonneg (freq m i:ℝ))
    dsimp [L]; linarith only [h]
  have h := Finset.sum_le_sum q
  rw [←Finset.mul_sum,←Finset.mul_sum,←identity repr] at h
  have s := sum_freq m
  change 3*_ =L*(L^2-1) at s
  have c : (67/125)*(L^2-1)≤3*(2*reciprocal r+(parity e:ℝ)) := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    linarith only [h,s]
  have ep : (parity e:ℝ)≤1 := by cases e <;> norm_num [parity]
  change (7/80)*L^2≤_
  nlinarith only [c,ep,big,sq_nonneg (L-19)]

end
end MO136061.KernelMoment

end

section

/-! The quantitative contact decomposition at every large cutoff. -/

open Set Finset Polynomial MeasureTheory Complex MO136061.RealBand MO136061.Geometry MO136061.AdaptiveFrame
open MO136061.WeightedRule MO136061.BandNorm MO136061.ContactMoment MO136061.Normalized MO136061.SymmetricOptimizer
open scoped ComplexConjugate

namespace MO136061.SharpKernel
noncomputable section

theorem coefficients {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {u : ℕ → ℝ} (su : select N u=u) (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    {r : List ℝ} {e : Bool} (sz : 2*r.length+parity e=m) (p : ∀ x∈r, x∈Ioo (0:ℝ) 1)
    (w : ℝ → ℝ) (rule : ∀ Q : ℝ[X], Q.natDegree≤m-1 →
      functional (potential N u) Q=∑ x ∈ KernelMinimum.sample r e, w x*Q.eval x) :
    ∃ (b : ℕ → ℝ) (lam : ℝ), symmetric m b ∧ (∑ i ∈ range (m+1), b i)=1 ∧
      (∀ t, envelope r (parity e) t=synthesis m b t) ∧
      (∀ i≤m, 67/125≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤161/100) ∧
      ∀ i≤m, (∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*ToeplitzRows.window m b (freq m i) k)=lam := by
  have H := RealBand.frame r e (fun x hx => (p x hx).1)
  dsimp only at H; rw [sz] at H
  obtain ⟨b,sym,one,repr⟩ := H
  let f := KernelCoefficients.F m b
  let τ := potential N u
  let lam := mass (fun t => τ.eval (y t)*f t*f t)
  have amp := PotentialBounds.amplitude large lo hi su fu mu
  have a : 5/4≤u 3 := by simpa [abs_of_nonneg ou] using amp
  have weights (s : ℝ) : u 3-29/100≤τ.eval (y s) ∧ τ.eval (y s)≤u 3+29/100 := by
    have h := abs_lt.mp (PotentialBounds.oscillation (by omega : 1≤m) lo hi su fu amp (yr s))
    change u 3-29/100≤(potential N u).eval _ ∧ (potential N u).eval _≤u 3+29/100
    constructor <;> linarith only [h.1,h.2]
  have rows (i : ℕ) (le : i≤m) : mass (fun s => τ.eval (y s)*f s*KernelRows.cs (freq m i) s)=lam := by
    have h := KernelRows.row sz p τ w rule i le
    dsimp only at h; simp only [repr] at h; exact h
  have vp := KernelCoefficients.variance (τ.continuous.comp cy) (by linarith only [a] : 0≤u 3-29/100)
    weights sym one (lam:=lam) rfl rows
  have conv (i : ℕ) (le : i≤m) : (∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*ToeplitzRows.window m b (freq m i) k)=lam :=
    ToeplitzRows.equations lo hi sz p u w rule sym repr i le
  exact ⟨b,lam,sym,one,repr,KernelCoefficients.estimates a vp.1 vp.2 (fun _ mp mx => ToeplitzRows.near
    (by omega : 1≤m) lo hi su fu amp mp mx conv),conv⟩

/-- The quantitative decomposition used for positive loss, for arbitrary
feasible competitors. All size and norm constants come from the optimizer. -/
theorem decompose {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {u a b : ℕ → ℝ} (su : select N u=u) (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u) (fq : Ball N a b) :
    let M := (172/100:ℝ)/((m:ℝ)+1)
    ∃ (β : ℕ → ℝ) (lam : ℝ) (P B : ℂ[X]) (c d : ℝ),
      symmetric m β ∧ (∑ i ∈ range (m+1), β i)=1 ∧
      (∀ i≤m, 67/125≤β i*((m:ℝ)+1) ∧ β i*((m:ℝ)+1)≤161/100) ∧
      (∀ i≤m, (∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*ToeplitzRows.window m β (freq m i) k)=lam) ∧
      P.natDegree≤2 ∧ B.natDegree≤3*m-1 ∧ ‖P.coeff 0‖^2+‖P.coeff 1‖^2+‖P.coeff 2‖^2=M ∧
      (∀ t, let f := synthesis m β (3*t)
        wave N (-a) (u-b) t=Real.sin (3*t)*‖GlobalFactor.band (3*m-1) B t‖^2+
          2*f*(conj (GlobalFactor.band 2 P t)*GlobalFactor.band (3*m-1) B t).re+
          f^2*(c*Real.cos t+d*Real.sin t)) ∧
      (∫ t in 0..2*Real.pi, y t*‖GlobalFactor.band (3*m-1) B t‖^2)/Real.pi≤loss N u b/(96/100) := by
  obtain ⟨r,e,w,sz,p,_,rule,_,prof⟩ := AdaptiveContacts.high_profile large lo hi su fu ou mu
  obtain ⟨β,lam,sym,one,repr,bound,rows⟩ := coefficients large lo hi su fu ou mu sz p w rule
  have moment := KernelMoment.lower large repr (fun i le => (bound i le).1)
  obtain ⟨P,B,c,d,pd,bd,norm,split,exactness⟩ := GlobalComparison.split (by omega : 1≤m) hi fu su fq
    r e w sz p rule prof ((172/100)/((m:ℝ)+1)) (by positivity)
    (fun x hx => RemainderBound.quantitative (fun z hz => (p z hz).1) moment hx)
  have lower := (PotentialBounds.bounds large lo hi su fu ou mu).1
  exact ⟨β,lam,P,B,c,d,sym,one,bound,rows,pd,bd,norm,by simpa only [repr] using split,
    norm_bound (by norm_num : (0:ℝ)<96/100) (fun x hx => (lower x hx).le) _ B exactness⟩

end
end MO136061.SharpKernel

end

section

/-! Truncating the constant Fourier row and bounding the remaining Toeplitz entries. -/

open Finset MO136061.RealBand MO136061.KernelRows MO136061.ToeplitzRows
namespace MO136061.WindowBounds
noncomputable section

theorem at_left {m i : ℕ} (hi : i≤m) (k : ℕ) : atFreq m (fun _ => 1) (freq m i-2*(k:ℕ))=if k ≤ i then 1 else 0 := by
  by_cases h : k ≤ i
  · rw [if_pos h,show freq m i-2*(k:ℕ)=freq m (i-k) by unfold freq; omega,at_index _ _ (by omega)]
  · simp only [if_neg h,atFreq]
    exact Finset.sum_eq_zero (fun j _ => if_neg (by unfold freq; omega))

theorem at_right {m i : ℕ} (hi : i≤m) (k : ℕ) : atFreq m (fun _ => 1) (freq m i+2*(k:ℕ))=if i+k≤m then 1 else 0 := by
  by_cases h : i+k≤m
  · rw [if_pos h,show freq m i+2*(k:ℕ)=freq m (i+k) by unfold freq; omega,at_index _ _ h]
  · simp only [if_neg h,atFreq]
    apply Finset.sum_eq_zero; intro j hj
    have le := mem_range.mp hj
    exact if_neg (by unfold freq; omega)

theorem count {m i : ℕ} (hi : i≤m) (k : ℕ) :
    window m (fun _ => 1) (freq m i) k=(1+min k i+min k (m-i):ℕ) := by
  induction k with
  | zero => simp [window,at_index _ _ hi]
  | succ k ih =>
    rw [window,ih,at_left hi,at_right hi]
    split_ifs <;> norm_cast <;> omega

def miss (m i k : ℕ) : ℝ := (2*(k:ℝ)+1)-window m (fun _ => 1) (freq m i) k
theorem missing {m i k : ℕ} (hi : i≤m) (hk : k≤m) : 0≤miss m i k ∧ miss m i k≤k := by
  unfold miss; rw [count hi]
  have a : 1+min k i+min k (m-i)≤2*k+1 := by omega
  have b : k+1≤1+min k i+min k (m-i) := by omega
  have A : ((1+min k i+min k (m-i):ℕ):ℝ)≤2*(k:ℝ)+1 := by exact_mod_cast a
  have B : (k:ℝ)+1≤((1+min k i+min k (m-i):ℕ):ℝ) := by exact_mod_cast b
  constructor <;> linarith only [A,B]

theorem off {m : ℕ} {b : ℕ → ℝ} {M : ℝ} (mp : 0≤M) (mx : ∀ i≤m,|b i|≤M) {i : ℕ} (hi : i≤m) (k : ℕ) :
    |window m b (freq m i) k-b i|≤2*(k:ℝ)*M := by
  induction k with
  | zero => simp [window,at_index _ _ hi]
  | succ k ih =>
    let u := atFreq m b (freq m i-2*((k+1:ℕ):ℤ))
    let v := atFreq m b (freq m i+2*((k+1:ℕ):ℤ))
    have id : window m b (freq m i) (k+1)-b i=window m b (freq m i) k-b i+u+v := by rw [window]; dsimp only [u,v]; ring
    rw [id]
    have t := (abs_add_le (window m b (freq m i) k-b i+u) v)
    have a := abs_add_le (window m b (freq m i) k-b i) u
    have x : |u|≤M := at_bound mp mx _
    have y : |v|≤M := at_bound mp mx _
    push_cast; linarith only [ih,t,a,x,y]

theorem at_scale (m : ℕ) (b : ℕ → ℝ) (c : ℝ) (v : ℤ) :
    atFreq m (fun i => c*b i-1) v=c*atFreq m b v-atFreq m (fun _ => 1) v := by
  unfold atFreq; rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring

theorem linear (m : ℕ) (b : ℕ → ℝ) (c : ℝ) (v : ℤ) (k : ℕ) :
    window m (fun i => c*b i-1) v k=c*window m b v k-window m (fun _ => 1) v k := by
  induction k with
  | zero => exact at_scale m b c v
  | succ k ih => simp only [window,ih,at_scale]; ring

def diagonal (m : ℕ) (a : ℕ → ℝ) := ∑ k ∈ range m,a k
def radius (m : ℕ) (a : ℕ → ℝ) := ∑ k ∈ range m, 2*(k:ℝ)*|a k|
def total (m : ℕ) (a : ℕ → ℝ) := ∑ k ∈ range m,(2*(k:ℝ)+1)*a k
def exterior (m : ℕ) (a : ℕ → ℝ) (i : ℕ) := ∑ k ∈ range m,a k*miss m i k
def action (m : ℕ) (a b : ℕ → ℝ) (i : ℕ) := ∑ k ∈ range m,a k*window m b (freq m i) k

theorem near {m : ℕ} (a b : ℕ → ℝ) {i : ℕ} (hi : i≤m) {M : ℝ} (mp : 0≤M) (mx : ∀ i≤m,|b i|≤M) :
    |action m a b i-diagonal m a*b i|≤radius m a*M := by
  unfold action diagonal radius; rw [Finset.sum_mul,←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro k _
  rw [←mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (off mp mx hi k) (abs_nonneg _)).trans_eq (by ring)

theorem response {m : ℕ} (a b : ℕ → ℝ) {lam : ℝ} (nz : lam≠0)
    (row : ∀ i≤m, action m a b i=lam) {i : ℕ} (hi : i≤m) :
    action m a (fun j => total m a/lam*b j-1) i=exterior m a i := by
  let c := total m a/lam
  have e : action m a (fun j => c*b j-1) i=c*action m a b i-action m a (fun _ => 1) i := by
    unfold action; rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; rw [linear]; ring
  rw [e,row i hi,show c*lam=total m a from div_mul_cancel₀ _ nz]
  unfold total action exterior miss; rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

end
end MO136061.WindowBounds

end

section

/-! One row refinement turns uniform estimates of the exterior into two-sided coefficient bounds. -/

open Finset MO136061.WindowBounds
namespace MO136061.BridgeKernel
noncomputable section

theorem bounds {m : ℕ} (a b : ℕ → ℝ) (one : ∑ i ∈ range (m+1),b i=1) {lam : ℝ}
    (rows : ∀ i≤m,action m a b i=lam) (di : 132/100≤diagonal m a)
    (ra : radius m a≤263/1000) (ex : ∀ i≤m, -(126/10000)≤exterior m a i ∧ exterior m a i≤132/1000) :
    ∀ i≤m,85/100≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤117/100 := by
  let L := (m:ℝ)+1
  have lp : 0<L := by dsimp [L]; positivity
  have nz : lam≠0 := by
    intro zero
    obtain ⟨k,mem,mx⟩ := Finset.exists_max_image (range (m+1)) (fun i => |b i|) ⟨0,by simp⟩
    have kk : k≤m := by simpa using mem
    have z := near a b kk (abs_nonneg (b k)) (fun j hj => mx j (by simpa using hj))
    rw [rows k kk,zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (by linarith only [di] : 0≤diagonal m a)] at z
    have h : |b k|=0 := by
      have r := mul_le_mul_of_nonneg_right ra (abs_nonneg (b k))
      have d := mul_le_mul_of_nonneg_right di (abs_nonneg (b k))
      linarith only [z,d,r,abs_nonneg (b k)]
    have all (j : ℕ) (hj : j∈range (m+1)) : b j=0 := abs_eq_zero.mp (le_antisymm ((mx j hj).trans_eq h) (abs_nonneg _))
    have c := Finset.sum_eq_zero all; linarith only [c,one]
  let K := total m a/lam
  let e := fun i => K*b i-1
  have eq (i : ℕ) (hi : i≤m) : action m a e i=exterior m a i := response a b nz rows hi
  obtain ⟨j,hj,jmax⟩ := Finset.exists_max_image (range (m+1)) (fun i => |e i|) ⟨0,by simp⟩
  let M := |e j|
  have mp : 0≤M := abs_nonneg _
  have mx (i : ℕ) (h : i≤m) : |e i|≤M := jmax i (by simpa using h)
  have err (i : ℕ) (hi : i≤m) : |exterior m a i-diagonal m a*e i|≤263/1000*M := by
    have h := near a e hi mp mx
    rw [eq i hi] at h; exact h.trans (mul_le_mul_of_nonneg_right ra mp)
  have tight : M≤126/1000 := by
    have le : j≤m := by simpa using hj
    have mag : |exterior m a j|≤132/1000 := abs_le.mpr ⟨(by linarith only [(ex j le).1]),(ex j le).2⟩
    have tr := abs_sub_le (diagonal m a*e j) (exterior m a j) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (by linarith only [di] : 0≤diagonal m a),abs_sub_comm (diagonal m a*e j) (exterior m a j)] at tr
    have d := mul_le_mul_of_nonneg_right di mp
    change diagonal m a*M≤_ at tr
    linarith only [tr,err j le,mag,d]
  have eb (i : ℕ) (hi : i≤m) : 964/1000≤K*b i ∧ K*b i≤1126/1000 := by
    obtain ⟨l,u⟩ := abs_le.mp (err i hi)
    have c₁ : -(46/1000)≤diagonal m a*e i := by linarith only [u,(ex i hi).1,tight]
    have c₂ : diagonal m a*e i≤166/1000 := by linarith only [l,(ex i hi).2,tight]
    have dd : 0<diagonal m a := by linarith only [di]
    have lo : -(36/1000)≤e i := le_of_mul_le_mul_left (show diagonal m a*(-(36/1000))≤diagonal m a*e i by linarith only [c₁,di]) dd
    have up : e i≤126/1000 := le_of_mul_le_mul_left (show diagonal m a*e i≤diagonal m a*(126/1000) by linarith only [c₂,di]) dd
    change _≤K*b i-1 at lo; change K*b i-1≤_ at up; constructor <;> linarith only [lo,up]
  have total : ∑ i ∈ range (m+1),K*b i=K := by rw [←Finset.mul_sum,one,mul_one]
  have la := Finset.sum_le_sum (s:=range (m+1)) (fun i hi => (eb i (by simpa using hi)).1)
  have ua := Finset.sum_le_sum (s:=range (m+1)) (fun i hi => (eb i (by simpa using hi)).2)
  simp only [total,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at la ua
  change L*(964/1000)≤K at la; change K≤L*(1126/1000) at ua
  have kp : 0<K := (mul_pos lp (by norm_num : (0:ℝ)<964/1000)).trans_le la
  intro i hi
  obtain ⟨low,high⟩ := eb i hi
  constructor
  · apply le_of_mul_le_mul_left (a:=K) _ kp
    have q := mul_le_mul_of_nonneg_right low lp.le
    change K*(85/100)≤K*(b i*L)
    linarith only [q,ua,lp]
  · apply le_of_mul_le_mul_left (a:=K) _ kp
    have q := mul_le_mul_of_nonneg_right high lp.le
    change K*(b i*L)≤K*(117/100)
    linarith only [q,la,lp]

end
end MO136061.BridgeKernel

end

section

/-! Certified diagonal, exterior and potential bounds for the remaining finite Fourier rows. -/

open Finset Set MO136061.WindowBounds MO136061.CertifiedDeficit MO136061.ContactSystem MO136061.Normalized
open MO136061.Geometry MO136061.FourierDeficit MO136061.SquareSpectrum MO136061.DeficitModes MO136061.DeficitEnergy
open MO136061.ContactMoment MO136061.WeightedRule
namespace MO136061.BridgeWeights
noncomputable section

def D (m : ℕ) : ℚ := (185/100)/((m:ℚ)+1)^2
def lower (m k : ℕ) : ℚ := wt k*(bottom/(mult k:ℚ)-(mult k:ℚ)*D m)
def upper (m k : ℕ) : ℚ := wt k*(top/(mult k:ℚ)+(mult k:ℚ)*D m)
def mag (m k : ℕ) := max (-(lower m k)) (upper m k)
def coef (u : ℕ → ℝ) (k : ℕ) := weight (6*k+3)*u (6*k+3)
def Good (m : ℕ) := (132/100:ℚ)≤∑ k ∈ range m,lower m k ∧
  (∑ k ∈ range m,2*(k:ℚ)*mag m k)≤263/1000 ∧
  -(126/10000:ℚ)≤∑ k ∈ range m,(k:ℚ)*min 0 (lower m k) ∧
  (∑ k ∈ range m,(k:ℚ)*max 0 (upper m k))≤132/1000 ∧
  D m*(∑ k ∈ range m,wt k*(mult k:ℚ)^2)≤84/1000
instance (m : ℕ) : Decidable (Good m) := by unfold Good; infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checks (m : ℕ) (a : 18≤m) (b : m≤40) : Good m := by interval_cases m <;> decide +kernel

theorem wt_real (k : ℕ) : (wt k:ℝ)=weight (6*k+3) := by unfold wt weight mult; push_cast; ring
theorem wt_pos (k : ℕ) : 0≤weight (6*k+3) := by
  have h : (3:ℝ)≤((6*k+3:ℕ):ℝ) := by exact_mod_cast (show 3≤6*k+3 by omega)
  exact div_nonneg (by norm_num) (by nlinarith only [h,sq_nonneg (((6*k+3:ℕ):ℝ)-3)])

theorem closeness {m N : ℕ} (le : 18≤m) (lo : 6*m-3≤N) {u : ℕ → ℝ} (ball : Ball N 0 u)
    (small : deficit (wave N 0 u)≤(D m:ℝ)) {k : ℕ} (hk : k<m) :
    |u (6*k+3)-(4/Real.pi)/(mult k:ℝ)|≤(mult k:ℝ)*(D m:ℝ) := by
  let δ := deficit (wave N 0 u)
  have d0 : 0≤δ := div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) Real.pi_pos.le
  have dp : (D m:ℝ)≤2 := by
    unfold D; push_cast
    rw [div_le_iff₀ (by positivity)]
    have lm : (18:ℝ)≤m := by exact_mod_cast le
    nlinarith only [lm,sq_nonneg (m:ℝ)]
  have h := (estimates (by omega : 3≤N) ball rfl (small.trans dp)).1 (6*k+3)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,⟨3*k+1,by omega⟩⟩)
  have id : coefficients (6*k+3)=(4/Real.pi)/(mult k:ℝ) := by
    simp [coefficients,amplitude,mult,show (6*k+3)/6=k by omega,show (6*k+3)%6=3 by omega]; rw [div_mul_eq_div_div]
  have c : cap (6*k+3)=(mult k:ℝ) := by unfold cap mult; exact_mod_cast (show (6*k+3+1)/3=2*k+1 by omega)
  simp only [power,Pi.zero_apply,zero_pow (by decide : 2≠0),zero_add,id,c] at h
  rw [abs_sub_comm]
  apply ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) d0)).mp ?_).trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))
  rw [sq_abs]; exact h

theorem interval {m k : ℕ} (u : ℕ → ℝ) (h : |u (6*k+3)-(4/Real.pi)/(mult k:ℝ)|≤(mult k:ℝ)*(D m:ℝ)) :
    (lower m k:ℝ)≤coef u k ∧ coef u k≤(upper m k:ℝ) := by
  obtain ⟨l,r⟩ := abs_le.mp h
  have q : (0:ℝ)≤mult k := Nat.cast_nonneg _
  have lt := div_le_div_of_nonneg_right pi_bounds.1 q
  have ut := div_le_div_of_nonneg_right pi_bounds.2 q
  simp only [lower,upper,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_natCast,wt_real,coef]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [l,lt]) (wt_pos k),mul_le_mul_of_nonneg_left (by linarith only [r,ut]) (wt_pos k)⟩

theorem row_bounds {m : ℕ} (good : Good m) (u : ℕ → ℝ) (h : ∀ k<m,(lower m k:ℝ)≤coef u k ∧ coef u k≤(upper m k:ℝ)) :
    132/100≤diagonal m (coef u) ∧ WindowBounds.radius m (coef u)≤263/1000 ∧
      ∀ i≤m, -(126/10000)≤exterior m (coef u) i ∧ exterior m (coef u) i≤132/1000 := by
  obtain ⟨d,r,el,eu,_⟩ := good
  have magb (k : ℕ) (hk : k∈range m) : |coef u k|≤(mag m k:ℝ) := by
    obtain ⟨l,r⟩ := h k (mem_range.mp hk)
    simp only [mag,Rat.cast_max,Rat.cast_neg]
    exact abs_le.mpr ⟨by have p := le_max_left (-(lower m k:ℝ)) (upper m k:ℝ); linarith only [l,p],r.trans (le_max_right ..)⟩
  have a : ((132/100:ℚ):ℝ)≤((∑ k ∈ range m,lower m k:ℚ):ℝ) := Rat.cast_le.mpr d
  have b : ((∑ k ∈ range m,2*(k:ℚ)*mag m k:ℚ):ℝ)≤((263/1000:ℚ):ℝ) := Rat.cast_le.mpr r
  have c : ((-(126/10000):ℚ):ℝ)≤((∑ k ∈ range m,(k:ℚ)*min 0 (lower m k):ℚ):ℝ) := Rat.cast_le.mpr el
  have d' : ((∑ k ∈ range m,(k:ℚ)*max 0 (upper m k):ℚ):ℝ)≤((132/1000:ℚ):ℝ) := Rat.cast_le.mpr eu
  push_cast at a b c d'
  refine ⟨a.trans (Finset.sum_le_sum (fun k hk => (h k (mem_range.mp hk)).1)),?_,?_⟩
  · exact (Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (magb k hk) (by positivity : 0≤2*(k:ℝ)))).trans b
  intro i hi
  have each (k : ℕ) (hk : k∈range m) :
      (k:ℝ)*min 0 (lower m k:ℝ)≤coef u k*miss m i k ∧ coef u k*miss m i k≤(k:ℝ)*max 0 (upper m k:ℝ) := by
    obtain ⟨p,q⟩ := h k (mem_range.mp hk)
    obtain ⟨n,v⟩ := missing hi (Nat.le_of_lt (mem_range.mp hk))
    have lx := mul_le_mul_of_nonpos_right v (min_le_left 0 (lower m k:ℝ))
    have lb := mul_le_mul_of_nonneg_right ((min_le_right 0 (lower m k:ℝ)).trans p) n
    have ux := mul_le_mul_of_nonneg_right v (le_max_left 0 (upper m k:ℝ))
    have ub := mul_le_mul_of_nonneg_right (q.trans (le_max_right 0 (upper m k:ℝ))) n
    constructor <;> linarith only [lx,lb,ux,ub]
  exact ⟨c.trans (Finset.sum_le_sum (fun k hk => (each k hk).1)),(Finset.sum_le_sum (fun k hk => (each k hk).2)).trans d'⟩

theorem potential {m N : ℕ} (lo : 6*m-3≤N) (hi : N≤6*m+2) (big : 18≤m) (good : Good m) {u : ℕ → ℝ}
    (hh : ∀ k<m,|u (6*k+3)-(4/Real.pi)/(mult k:ℝ)|≤(mult k:ℝ)*(D m:ℝ)) {x : ℝ} (hx : x∈Ioc (0:ℝ) 1) :
    1066/1000≤(ContactMoment.potential N u).eval x := by
  have sq := (SquarePotential.bounds (by omega : 2≤m) hx).1
  have e : SquarePotential.ratio m x-(ContactMoment.potential N u).eval x≤(D m:ℝ)*(∑ k ∈ range m,(wt k:ℝ)*(mult k:ℝ)^2) := by
    rw [SquarePotential.ratio,PotentialBounds.potential_sum lo hi,Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum; intro k hk
    have z := hh k (mem_range.mp hk)
    rw [abs_sub_comm] at z
    have t := sineQuot_bound k ⟨hx.1.le,hx.2⟩
    change |(sineQuot k).eval x|≤2*(k:ℝ)+1 at t
    have d : (mult k:ℝ)=2*(k:ℝ)+1 := by unfold mult; push_cast; ring
    rw [←d] at t
    have norm := mul_le_mul z t (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by unfold D; positivity))
    rw [←abs_mul] at norm
    have s := mul_le_mul_of_nonneg_left ((le_abs_self _).trans norm) (wt_pos k)
    rw [wt_real]
    simp only [SquarePotential.term,←d,div_eq_mul_inv] at s ⊢
    linarith only [s]
  have t : ((D m*(∑ k ∈ range m,wt k*(mult k:ℚ)^2):ℚ):ℝ)≤((84/1000:ℚ):ℝ) := Rat.cast_le.mpr good.2.2.2.2
  push_cast at t
  linarith only [sq,e,t]

end
end MO136061.BridgeWeights

end

section

/-! A smaller interpolation remainder and a sharper potential bound in the finite bridge. -/

open Set Finset Polynomial MeasureTheory Complex MO136061.RealBand MO136061.Geometry MO136061.AdaptiveFrame
open MO136061.WeightedRule MO136061.BandNorm MO136061.ContactMoment MO136061.Normalized MO136061.SymmetricOptimizer
open scoped ComplexConjugate

namespace MO136061.BridgeSplit
noncomputable section

theorem moment {m : ℕ} (large : 19≤m+1) {r : List ℝ} {e : Bool} {b : ℕ → ℝ}
    (repr : ∀ t,envelope r (parity e) t=synthesis m b t) (low : ∀ i≤m,85/100≤b i*((m:ℝ)+1)) :
    ((3733/10000)*((m:ℝ)+1))^2≤RemainderBound.reciprocal r := by
  let L := (m:ℝ)+1
  have big : (19:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have lp : 0<L := by linarith only [big]
  have q (i : ℕ) (hi : i∈range (m+1)) : (85/100)*(freq m i:ℝ)^2≤L*(b i*(freq m i:ℝ)^2) := by
    have h := mul_le_mul_of_nonneg_right (low i (by simpa using hi)) (sq_nonneg (freq m i:ℝ))
    dsimp [L]; linarith only [h]
  have h := Finset.sum_le_sum q
  rw [←Finset.mul_sum,←Finset.mul_sum,←KernelMoment.identity repr] at h
  have s := KernelMoment.sum_freq m
  change 3*_ =L*(L^2-1) at s
  have c : (85/100)*(L^2-1)≤3*(2*RemainderBound.reciprocal r+(parity e:ℝ)) := by
    apply le_of_mul_le_mul_left (a:=L) _ lp
    linarith only [h,s]
  have ep : (parity e:ℝ)≤1 := by cases e <;> norm_num [parity]
  change ((3733/10000)*L)^2≤_
  nlinarith only [c,ep,big,sq_nonneg (L-19)]

theorem decompose {m N : ℕ} (large : 19≤m+1) (limit : m≤40) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {u a b : ℕ → ℝ} (su : select N u=u) (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u) (fq : Ball N a b) (small : FourierDeficit.deficit (wave N 0 u)≤(BridgeWeights.D m:ℝ)) :
    let M := (134/100:ℝ)/((m:ℝ)+1)
    ∃ (β : ℕ → ℝ) (lam : ℝ) (P B : ℂ[X]) (c d : ℝ),
      symmetric m β ∧ (∑ i ∈ range (m+1), β i)=1 ∧
      (∀ i≤m, 85/100≤β i*((m:ℝ)+1) ∧ β i*((m:ℝ)+1)≤117/100) ∧
      (∀ i≤m, (∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*ToeplitzRows.window m β (freq m i) k)=lam) ∧
      P.natDegree≤2 ∧ B.natDegree≤3*m-1 ∧ ‖P.coeff 0‖^2+‖P.coeff 1‖^2+‖P.coeff 2‖^2=M ∧
      (∀ t, let f := synthesis m β (3*t)
        wave N (-a) (u-b) t=Real.sin (3*t)*‖GlobalFactor.band (3*m-1) B t‖^2+
          2*f*(conj (GlobalFactor.band 2 P t)*GlobalFactor.band (3*m-1) B t).re+
          f^2*(c*Real.cos t+d*Real.sin t)) ∧
      (∫ t in 0..2*Real.pi, y t*‖GlobalFactor.band (3*m-1) B t‖^2)/Real.pi≤loss N u b/(1066/1000) := by
  obtain ⟨r,e,w,sz,p,_,rule,_,prof⟩ := AdaptiveContacts.high_profile large lo hi su fu ou mu
  obtain ⟨β,lam,sym,one,repr,_,rows⟩ := SharpKernel.coefficients large lo hi su fu ou mu sz p w rule
  have good := BridgeWeights.checks m (by omega) limit
  have delta {k : ℕ} (hk : k<m) := BridgeWeights.closeness (by omega : 18≤m) lo fu small hk
  obtain ⟨diag,rad,ext⟩ := BridgeWeights.row_bounds good u (fun k hk => BridgeWeights.interval u (delta hk))
  have bound := BridgeKernel.bounds (BridgeWeights.coef u) β one rows diag rad ext
  let L := (m:ℝ)+1
  have lp : 0<L := by dsimp [L]; positivity
  have rem (x : ℝ) (hx : x∈Ioc (0:ℝ) 1) :
      x*Stieltjes.remainder (Stieltjes.kernel (fullNodes r e)) x≤(134/100)/L := by
    have mm := moment large repr (fun i hi => (bound i hi).1)
    have a := RemainderBound.bound (e:=e) (fun z hz => (p z hz).1) (show 0<((3733/10000:ℝ)*L)^2 by positivity) mm hx
    apply a.trans
    rw [Real.sqrt_sq (by positivity : 0≤(3733/10000:ℝ)*L),div_le_div_iff₀ (by positivity) lp]
    linarith only [lp]
  obtain ⟨P,B,c,d,pd,bd,norm,split,exactness⟩ := GlobalComparison.split (by omega : 1≤m) hi fu su fq
    r e w sz p rule prof ((134/100)/L) (by positivity) rem
  have tau {x : ℝ} (hx : x∈Ioc (0:ℝ) 1) := BridgeWeights.potential lo hi (by omega : 18≤m) good (fun _ h => delta h) hx
  have closed : Icc (0:ℝ) 1⊆{x | 1066/1000≤(ContactMoment.potential N u).eval x} := by
    rw [←closure_Ioc (by norm_num : (0:ℝ)≠1)]
    exact closure_minimal (fun x hx => tau hx) (isClosed_le continuous_const (ContactMoment.potential N u).continuous)
  exact ⟨β,lam,P,B,c,d,sym,one,bound,rows,pd,bd,norm,by simpa only [repr] using split,
    norm_bound (by norm_num : (0:ℝ)<1066/1000) (fun x hx => closed hx) _ B exactness⟩

end
end MO136061.BridgeSplit

end

section

/-! Translation estimates for the zero extension of the nodal Fourier vector. -/

open Finset MO136061.RealBand MO136061.KernelRows MO136061.ToeplitzRows MO136061.Normalized

namespace MO136061.KernelVariation
noncomputable section

def ext (m : ℕ) (b : ℕ → ℝ) (i : ℤ) := atFreq m b (2*i-m)
def jump (m : ℕ) (b : ℕ → ℝ) (i : ℤ) := ext m b i-ext m b (i-1)
def variation (m : ℕ) (b : ℕ → ℝ) := ∑ i ∈ range (m+2), |jump m b i|
def shifted (m : ℕ) (b : ℕ → ℝ) (i : ℤ) (k : ℕ) := window m b (2*i-m) k

theorem in_range {m j : ℕ} (le : j≤m) (b : ℕ → ℝ) : ext m b j=b j := at_index b j le

theorem outside {m : ℕ} {j : ℤ} (h : j<0 ∨ (m:ℤ)<j) (b : ℕ → ℝ) : ext m b j=0 := by
  unfold ext atFreq; apply Finset.sum_eq_zero; intro i hi
  have le : i≤m := by simpa using hi
  rw [if_neg]; dsimp [freq]; omega

theorem offset_sum {f : ℤ → ℝ} {m : ℕ} (pos : ∀ i, 0≤f i) (off : ∀ (i : ℤ), (i < 0 ∨ (m:ℤ) < i) → f i=0)
    (n : ℕ) (h : ℤ) : (∑ i ∈ range n, f (i+h))≤∑ i ∈ range (m+1), f i := by
  classical
  let S := (range n).image (fun i : ℕ => (i:ℤ)+h)
  let T := (range (m+1)).image (fun i : ℕ => (i:ℤ))
  have a : (∑ i ∈ S, f i)=∑ i ∈ range n, f (i+h) := by
    exact Finset.sum_image (by intro i _ j _ eq; dsimp at eq; omega)
  have b : (∑ i ∈ T, f i)=∑ i ∈ range (m+1), f i := by
    exact Finset.sum_image (by intro i _ j _ eq; dsimp at eq; omega)
  have c : (∑ i ∈ S∩T, f i)=∑ i ∈ S, f i := by
    apply Finset.sum_subset (inter_subset_left)
    intro i hi no
    apply off
    by_contra! inside
    apply no
    exact mem_inter.mpr ⟨hi,mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by omega⟩⟩
  rw [←a,←b,←c]
  exact Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => pos i)

private theorem shifted_add (m : ℕ) (b : ℕ → ℝ) (i : ℤ) (k : ℕ) :
    shifted m b i (k+1)=shifted m b i k+ext m b (i-(k+1:ℕ))+ext m b (i+(k+1:ℕ)) := by
  simp only [shifted,window,ext]
  rw [show 2*i-(m:ℤ)-2*(k+1:ℕ)=2*(i-(k+1:ℕ))-(m:ℤ) by ring,
    show 2*i-(m:ℤ)+2*(k+1:ℕ)=2*(i+(k+1:ℕ))-(m:ℤ) by ring]

private theorem shifted_jumps (m : ℕ) (b : ℕ → ℝ) (n : ℕ) (h : ℤ) :
    (∑ i ∈ range n, |jump m b (i+h)|)≤variation m b := by
  apply offset_sum (m:=m+1) (fun i => abs_nonneg _)
  intro i out
  simp only [jump,outside (m:=m) (j:=i) (by omega) b,outside (m:=m) (j:=i-1) (by omega) b,sub_self,abs_zero]

theorem window_jumps (m : ℕ) (b : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range m, |shifted m b (i+1) k-shifted m b i k|)≤(2*(k:ℝ)+1)*variation m b := by
  induction k with
  | zero =>
    simpa only [shifted,window,jump,ext,add_sub_cancel_right,Nat.cast_zero,mul_zero,zero_add,one_mul] using shifted_jumps m b m 1
  | succ k ih =>
    let K : ℤ := k+1
    let A := fun i : ℕ => shifted m b (i+1) k-shifted m b i k
    have each (i : ℕ) : |shifted m b (i+1) (k+1)-shifted m b i (k+1)|≤
        |A i|+|jump m b (i+(1-K))|+|jump m b (i+(1+K))| := by
      have eq : shifted m b (i+1) (k+1)-shifted m b i (k+1)=A i+jump m b (i+(1-K))+jump m b (i+(1+K)) := by
        rw [shifted_add,shifted_add]; dsimp only [A,jump,K,Int.natCast_succ]
        simp only [show (i:ℤ)+1-((k:ℤ)+1)=i+(1-((k:ℤ)+1)) by omega,
          show (i:ℤ)+1+((k:ℤ)+1)=i+(1+((k:ℤ)+1)) by omega,
          show (i:ℤ)+(1-((k:ℤ)+1))-1=i-((k:ℤ)+1) by omega,
          show (i:ℤ)+(1+((k:ℤ)+1))-1=i+((k:ℤ)+1) by omega]
        ring
      rw [eq]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have s := Finset.sum_le_sum (s:=range m) (fun i _ => each i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at s
    change (∑ i ∈ range m, |A i|)≤_ at ih
    push_cast; linarith only [s,ih,shifted_jumps m b m (1-K),shifted_jumps m b m (1+K)]

theorem bound {n : ℕ} {u b : ℕ → ℝ} {a lam M : ℝ} (amp : 5/4≤a) (lead : u 3=a)
    (nonnegative : ∀ i≤n+1, 0≤b i) (mx : ∀ i≤n+1, b i≤M)
    (tail : (∑ k ∈ range n, |weight (6*(k+1)+3)*u (6*(k+1)+3)| * (2*((k:ℝ)+1)+1))≤29/100)
    (rows : ∀ i≤n+1, (∑ k ∈ range (n+1), weight (6*k+3)*u (6*k+3)*window (n+1) b (freq (n+1) i) k)=lam) :
    (a-29/100)*variation (n+1) b ≤ 2*a*M := by
  let m := n+1
  let T := variation m b
  let C := fun k => weight (6*(k+1)+3)*u (6*(k+1)+3)
  let z := fun (k i : ℕ) => shifted m b (i+1) (k+1)-shifted m b i (k+1)
  have tvpos : 0≤T := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have row' (i : ℕ) (hi : i≤m) : (∑ k ∈ range n, C k*shifted m b i (k+1))+a*b i=lam := by
    have e := rows i hi
    rw [Finset.sum_range_succ'] at e
    have atidx : window (n+1) b (freq (n+1) i) 0=b i := at_index b i hi
    simp only [Nat.mul_zero,Nat.zero_add,atidx,lead,show weight 3=1 by norm_num [weight],one_mul] at e
    simpa only [C,shifted,freq,m] using e
  have each (i : ℕ) (hi : i∈range m) : a*|b (i+1)-b i|≤∑ k ∈ range n, |C k| * |z k i| := by
    have le := mem_range.mp hi
    have eq : (∑ k ∈ range n, C k*z k i)= -(a*(b (i+1)-b i)) := by
      have e (k : ℕ) : C k*z k i=C k*shifted m b (↑(i+1:ℕ)) (k+1)-C k*shifted m b i (k+1) := by dsimp [z]; push_cast; ring
      simp_rw [e]; rw [Finset.sum_sub_distrib]
      linarith only [row' (i+1) (by omega),row' i (by omega)]
    have h := Finset.abs_sum_le_sum_abs (fun k => C k*z k i) (range n)
    rw [eq,abs_neg,abs_mul,abs_of_nonneg (by linarith only [amp] : 0≤a)] at h
    simpa only [abs_mul] using h
  have s := Finset.sum_le_sum each
  rw [←Finset.mul_sum,Finset.sum_comm] at s
  simp_rw [←Finset.mul_sum] at s
  have rowsum (k : ℕ) : |C k| * (∑ i ∈ range m, |z k i|)≤(|C k| * (2*((k:ℝ)+1)+1))*T := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_succ] using window_jumps m b (k+1)) (abs_nonneg _)
  have v := s.trans (Finset.sum_le_sum (s:=range n) (fun k _ => rowsum k))
  rw [←Finset.sum_mul] at v
  have middle := v.trans (mul_le_mul_of_nonneg_right tail tvpos)
  have ends : T=(∑ i ∈ range m, |b (i+1)-b i|)+b 0+b m := by
    change (∑ i ∈ range (m+2), |jump m b i|)=_
    rw [Finset.sum_range_succ,Finset.sum_range_succ' (n:=m)]
    have mid (i : ℕ) (hi : i∈range m) : |jump m b (i+1:ℕ)|=|b (i+1)-b i| := by
      rw [jump,in_range (by have := mem_range.mp hi; omega),Int.natCast_succ,add_sub_cancel_right,in_range (by have := mem_range.mp hi; omega)]
    rw [Finset.sum_congr rfl mid]
    simp only [jump,Nat.cast_zero,zero_sub,Int.natCast_succ,add_sub_cancel_right,
      outside (m:=m) (j:= -1) (by omega) b,outside (m:=m) (j:=(m:ℤ)+1) (by omega) b,
      in_range (m:=m) (j:=m) le_rfl,show ext m b 0=b 0 from in_range (Nat.zero_le m) b,
      sub_zero,zero_sub,abs_neg,abs_of_nonneg (nonnegative 0 (by omega)),abs_of_nonneg (nonnegative m (by omega))]
  change (a-29/100)*T≤_
  have eq : a*T=a*((∑ i ∈ range m, |b (i+1)-b i|)+b 0+b m) := congrArg (a*·) ends
  nlinarith only [middle,eq,mul_le_mul_of_nonneg_left (mx 0 (by omega)) (show 0≤a by linarith only [amp]),
    mul_le_mul_of_nonneg_left (mx m (by omega)) (show 0≤a by linarith only [amp])]

theorem translates (m : ℕ) (b : ℕ → ℝ) (n k : ℕ) (h : ℤ) :
    (∑ i ∈ range n, |ext m b (i+h+k)-ext m b (i+h)|)≤(k:ℝ)*variation m b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have each (i : ℕ) : |ext m b (i+h+(k+1:ℕ))-ext m b (i+h)|≤
        |jump m b (i+(h+k+1))|+|ext m b (i+h+k)-ext m b (i+h)| := by
      have q := abs_sub_le (ext m b (i+h+(k+1:ℕ))) (ext m b (i+h+k)) (ext m b (i+h))
      simpa only [jump,show (i:ℤ)+(h+k+1)=i+h+(k+1:ℕ) by omega,
        show (i:ℤ)+h+(k+1:ℕ)-1=i+h+k by omega] using q
    have s := Finset.sum_le_sum (s:=range n) (fun i _ => each i)
    rw [Finset.sum_add_distrib] at s
    exact (s.trans (add_le_add (shifted_jumps m b n (h+k+1)) ih)).trans_eq (by push_cast; ring)

end
end MO136061.KernelVariation

end

section

/-! Normalized correlations and their sharp variation bound. -/

open Finset MO136061.KernelVariation MO136061.Normalized MO136061.SymmetricOptimizer

namespace MO136061.Correlation
noncomputable section

def norm2 (m : ℕ) (b : ℕ → ℝ) := ∑ i ∈ range (m+1), b i^2
def corr (m : ℕ) (b : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (m+1), b i*ext m b (i+k:ℤ)
def alpha (m : ℕ) (b : ℕ → ℝ) (k : ℕ) := corr m b k/norm2 m b
def delta (m : ℕ) (b : ℕ → ℝ) (k : ℕ) := 1-alpha m b k

theorem budget {m : ℕ} {b : ℕ → ℝ} (one : (∑ i ∈ range (m+1), b i)=1) :
    1≤((m:ℝ)+1)*norm2 m b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (range (m+1)) (fun _ => (1:ℝ)) b
  simpa only [one_mul,one,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,mul_one,norm2] using h

theorem squared (m : ℕ) (b : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range (m+k+1), (ext m b i-ext m b ((i:ℤ)-k))^2)=2*(norm2 m b-corr m b k) := by
  let E := ext m b
  have base (i : ℕ) (hi : i∈range (m+1)) : E i^2=b i^2 := by rw [show E i=b i from in_range (by simpa using hi) b]
  have base' : (∑ i ∈ range (m+1), E i^2)=norm2 m b := Finset.sum_congr rfl base
  have first : (∑ i ∈ range (m+k+1), E i^2)=norm2 m b := by
    rw [show m+k+1=(m+1)+k by omega,Finset.sum_range_add,base',Finset.sum_eq_zero,add_zero]
    intro i _; rw [show E (m+1+i:ℕ)=0 from outside (by omega) b]; norm_num
  have second : (∑ i ∈ range (m+k+1), E ((i:ℤ)-k)^2)=norm2 m b := by
    rw [show m+k+1=k+(m+1) by omega,Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s:=range k) (fun i hi => by
      rw [show E ((i:ℤ)-k)=0 from outside (by have := mem_range.mp hi; omega) b]; norm_num),zero_add]
    simpa only [Nat.cast_add,add_sub_cancel_left] using base'
  have cross : (∑ i ∈ range (m+k+1), E i*E ((i:ℤ)-k))=corr m b k := by
    rw [show m+k+1=k+(m+1) by omega,Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s:=range k) (fun i hi => by
      rw [show E ((i:ℤ)-k)=0 from outside (by have := mem_range.mp hi; omega) b,mul_zero]),zero_add]
    apply Finset.sum_congr rfl
    intro i hi; rw [Nat.cast_add,add_sub_cancel_left,add_comm (k:ℤ),show E i=b i from in_range (by simpa using hi) b]
    ring
  have expand (i : ℕ) : (E i-E ((i:ℤ)-k))^2=E i^2+E ((i:ℤ)-k)^2-2*(E i*E ((i:ℤ)-k)) := by ring
  change (∑ i ∈ range (m+k+1), (E i-E ((i:ℤ)-k))^2)=_
  simp_rw [expand]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,first,second,cross]; ring

theorem quantitative {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u b : ℕ → ℝ}
    (su : select N u=u) (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (one : (∑ i ∈ range (m+1), b i)=1)
    (bounds : ∀ i≤m, 67/125≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤161/100) {lam : ℝ}
    (rows : ∀ i≤m, (∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*ToeplitzRows.window m b (RealBand.freq m i) k)=lam) (k : ℕ) :
    0≤alpha m b k ∧ 0≤delta m b k ∧ delta m b k*((m:ℝ)+1)≤(34/10)*k := by
  let L := (m:ℝ)+1
  let B := (161/100:ℝ)/L
  have lp : 0<L := by dsimp [L]; positivity
  have bp : 0≤B := by dsimp [B]; positivity
  have amp := PotentialBounds.amplitude large lo hi su fu mu
  have a : 5/4≤u 3 := by simpa only [abs_of_nonneg ou] using amp
  have non (i : ℕ) (hi : i≤m) : 0≤b i := nonneg_of_mul_nonneg_left
    (le_trans (by norm_num : (0:ℝ)≤67/125) (bounds i hi).1) lp
  have maxb (i : ℕ) (le : i≤m) : b i≤B := (le_div_iff₀ lp).mpr (bounds i le).2
  have ext_bound (i : ℤ) : 0≤ext m b i ∧ ext m b i≤B := by
    by_cases h : i < 0 ∨ (m:ℤ) < i
    · simp only [outside h b]; exact ⟨le_rfl,bp⟩
    have n : i.toNat≤m := by omega
    have ip : (0:ℤ) ≤ i := by omega
    have eq : ext m b i=b i.toNat := by simpa only [Int.toNat_of_nonneg ip] using in_range n b
    rw [eq]; exact ⟨non _ n,maxb _ n⟩
  have tv : (u 3-29/100)*variation m b≤2*u 3*B := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    exact KernelVariation.bound a rfl non maxb (PotentialBounds.tail_sum lo hi su fu amp).le rows
  have tv' : variation m b≤(125/48)*B := by
    have p : 0<u 3-29/100 := by linarith only [a]
    apply le_of_mul_le_mul_left (a:=u 3-29/100) _ p
    apply tv.trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) bp]
  have pp := budget one
  have np : 0<norm2 m b := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one pp) lp.le
  have cp : 0≤corr m b k := Finset.sum_nonneg (fun i h => mul_nonneg (non i (by simpa using h)) (ext_bound _).1)
  have sq := squared m b k
  have z := Finset.sum_nonneg (s:=range (m+k+1)) (fun i _ => sq_nonneg (ext m b i-ext m b ((i:ℤ)-k)))
  rw [sq] at z
  have small : corr m b k≤norm2 m b := by linarith only [z]
  have dn : 0≤delta m b k := sub_nonneg.mpr ((div_le_one np).mpr small)
  refine ⟨div_nonneg cp np.le,dn,?_⟩
  have each (i : ℕ) : (ext m b i-ext m b ((i:ℤ)-k))^2≤B*|ext m b i-ext m b ((i:ℤ)-k)| := by
    have v := ext_bound (i:ℤ)
    have w := ext_bound ((i:ℤ)-k)
    have h : |ext m b i-ext m b ((i:ℤ)-k)|≤B := abs_le.mpr ⟨by linarith only [v.1,w.2],by linarith only [v.2,w.1]⟩
    rw [←sq_abs,pow_two]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have l := Finset.sum_le_sum (s:=range (m+k+1)) (fun i _ => each i)
  rw [←Finset.mul_sum,sq] at l
  have shift := translates m b (m+k+1) k (-(k:ℤ))
  simp only [←sub_eq_add_neg,sub_add_cancel] at shift
  have cmp : 2*(norm2 m b-corr m b k)≤(k:ℝ)*((125/48)*B^2) := by
    apply (l.trans (mul_le_mul_of_nonneg_left shift bp)).trans
    nlinarith only [mul_le_mul_of_nonneg_left tv' (mul_nonneg bp (Nat.cast_nonneg (α:=ℝ) k))]
  have mul : delta m b k*norm2 m b=norm2 m b-corr m b k := by unfold delta alpha; field_simp
  rw [←mul] at cmp
  have q := mul_le_mul_of_nonneg_left pp (mul_nonneg dn lp.le)
  change 1≤L*norm2 m b at pp
  have scaled := mul_le_mul_of_nonneg_right cmp (sq_nonneg L)
  have r : ((125/48)*B^2)*L^2≤2*(34/10:ℝ) := by dsimp only [B]; field_simp; norm_num
  have num := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) k)
  change delta m b k*L≤_
  change _≤delta m b k*L*(L*norm2 m b) at q
  linarith only [q,scaled,num]

end
end MO136061.Correlation

end

section

/-! Variation and endpoint lower bounds for the normalized Fourier lag. -/

open Finset MO136061.KernelVariation MO136061.Normalized MO136061.SymmetricOptimizer MO136061.Correlation
namespace MO136061.BridgeLag
noncomputable section

theorem quantitative {m N : ℕ} (large : 19≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2) {u b : ℕ → ℝ}
    (su : select N u=u) (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (one : (∑ i ∈ range (m+1), b i)=1)
    (bounds : ∀ i≤m, 85/100≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤117/100) {lam : ℝ}
    (rows : ∀ i≤m, (∑ k ∈ range m, weight (6*k+3)*u (6*k+3)*ToeplitzRows.window m b (RealBand.freq m i) k)=lam) (k : ℕ) :
    0≤alpha m b k ∧ 0≤delta m b k ∧ delta m b k*((m:ℝ)+1)≤(179/100)*k := by
  let L := (m:ℝ)+1
  let B := (117/100:ℝ)/L
  have lp : 0<L := by dsimp [L]; positivity
  have bp : 0≤B := by dsimp [B]; positivity
  have amp := PotentialBounds.amplitude large lo hi su fu mu
  have a : 5/4≤u 3 := by simpa only [abs_of_nonneg ou] using amp
  have non (i : ℕ) (hi : i≤m) : 0≤b i := nonneg_of_mul_nonneg_left
    (le_trans (by norm_num : (0:ℝ)≤85/100) (bounds i hi).1) lp
  have maxb (i : ℕ) (le : i≤m) : b i≤B := (le_div_iff₀ lp).mpr (bounds i le).2
  have ext_bound (i : ℤ) : 0≤ext m b i ∧ ext m b i≤B := by
    by_cases h : i < 0 ∨ (m:ℤ) < i
    · simp only [outside h b]; exact ⟨le_rfl,bp⟩
    have n : i.toNat≤m := by omega
    have ip : (0:ℤ) ≤ i := by omega
    have eq : ext m b i=b i.toNat := by simpa only [Int.toNat_of_nonneg ip] using in_range n b
    rw [eq]; exact ⟨non _ n,maxb _ n⟩
  have tv : (u 3-29/100)*variation m b≤2*u 3*B := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    exact KernelVariation.bound a rfl non maxb (PotentialBounds.tail_sum lo hi su fu amp).le rows
  have tv' : variation m b≤(125/48)*B := by
    have p : 0<u 3-29/100 := by linarith only [a]
    apply le_of_mul_le_mul_left (a:=u 3-29/100) _ p
    apply tv.trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) bp]
  have pp := budget one
  have np : 0<norm2 m b := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one pp) lp.le
  have cp : 0≤corr m b k := Finset.sum_nonneg (fun i h => mul_nonneg (non i (by simpa using h)) (ext_bound _).1)
  have sq := squared m b k
  have z := Finset.sum_nonneg (s:=range (m+k+1)) (fun i _ => sq_nonneg (ext m b i-ext m b ((i:ℤ)-k)))
  rw [sq] at z
  have small : corr m b k≤norm2 m b := by linarith only [z]
  have dn : 0≤delta m b k := sub_nonneg.mpr ((div_le_one np).mpr small)
  refine ⟨div_nonneg cp np.le,dn,?_⟩
  have each (i : ℕ) : (ext m b i-ext m b ((i:ℤ)-k))^2≤B*|ext m b i-ext m b ((i:ℤ)-k)| := by
    have v := ext_bound (i:ℤ)
    have w := ext_bound ((i:ℤ)-k)
    have h : |ext m b i-ext m b ((i:ℤ)-k)|≤B := abs_le.mpr ⟨by linarith only [v.1,w.2],by linarith only [v.2,w.1]⟩
    rw [←sq_abs,pow_two]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have l := Finset.sum_le_sum (s:=range (m+k+1)) (fun i _ => each i)
  rw [←Finset.mul_sum,sq] at l
  have shift := translates m b (m+k+1) k (-(k:ℤ))
  simp only [←sub_eq_add_neg,sub_add_cancel] at shift
  have cmp : 2*(norm2 m b-corr m b k)≤(k:ℝ)*((125/48)*B^2) := by
    apply (l.trans (mul_le_mul_of_nonneg_left shift bp)).trans
    nlinarith only [mul_le_mul_of_nonneg_left tv' (mul_nonneg bp (Nat.cast_nonneg (α:=ℝ) k))]
  have mul : delta m b k*norm2 m b=norm2 m b-corr m b k := by unfold delta alpha; field_simp
  rw [←mul] at cmp
  have q := mul_le_mul_of_nonneg_left pp (mul_nonneg dn lp.le)
  change 1≤L*norm2 m b at pp
  have scaled := mul_le_mul_of_nonneg_right cmp (sq_nonneg L)
  have r : ((125/48)*B^2)*L^2≤2*(179/100:ℝ) := by dsimp only [B]; field_simp; norm_num
  have num := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) k)
  change delta m b k*L≤_
  change _≤delta m b k*L*(L*norm2 m b) at q
  linarith only [q,scaled,num]


theorem weight_budget {m : ℕ} {b : ℕ → ℝ} (one : ∑ i ∈ range (m+1),b i=1)
    (bounds : ∀ i≤m,85/100≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤117/100) :
    norm2 m b*((m:ℝ)+1)≤1026/1000 := by
  let L := (m:ℝ)+1
  have lp : 0<L := by dsimp [L]; positivity
  have each (i : ℕ) (hi : i∈range (m+1)) :
      b i^2*L^2≤(85/100+117/100)*(b i*L)-(85/100)*(117/100) := by
    obtain ⟨lo,up⟩ := bounds i (by simpa using hi)
    have e := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr up)
    dsimp [L]; nlinarith only [e]
  have h := Finset.sum_le_sum each
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,one,one_mul,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at h
  apply le_of_mul_le_mul_right (a:=L) _ lp
  change (∑ i ∈ range (m+1),b i^2)*L*L≤_
  change _≤(85/100+117/100)*L-L*((85/100)*(117/100)) at h
  nlinarith only [h,lp]

theorem edge {m k : ℕ} {b : ℕ → ℝ} (one : ∑ i ∈ range (m+1),b i=1)
    (bounds : ∀ i≤m,85/100≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤117/100) (dk : 0≤delta m b k) (half : k≤m+1) :
    (7/10)*(k:ℝ)≤delta m b k*((m:ℝ)+1) := by
  let L := (m:ℝ)+1
  let V := fun i : ℕ => (ext m b i-ext m b ((i:ℤ)-k))^2
  have lp : 0<L := by dsimp [L]; positivity
  have point (i : ℕ) (hi : i≤m) : (85/100)^2≤b i^2*L^2 := by
    rw [←mul_pow]; exact pow_le_pow_left₀ (by norm_num) (bounds i hi).1 2
  have first (i : ℕ) (hi : i∈range k) : (85/100)^2≤V i*L^2 := by
    have il := mem_range.mp hi
    simp only [V,in_range (by omega : i≤m) b,outside (by omega : (i:ℤ)-k<0 ∨ (m:ℤ)<(i:ℤ)-k) b,sub_zero]
    exact point i (by omega)
  have last (i : ℕ) (hi : i∈range k) : (85/100)^2≤V (m+1+i)*L^2 := by
    have il := mem_range.mp hi
    have eq : (((m+1+i:ℕ):ℤ)-k)=((m+1+i-k:ℕ):ℤ) := by omega
    simp only [V,eq,outside (by omega : ((m+1+i:ℕ):ℤ)<0 ∨ (m:ℤ)<((m+1+i:ℕ):ℤ)) b,
      in_range (by omega : m+1+i-k≤m) b,zero_sub,even_two.neg_pow]
    exact point _ (by omega)
  have both := add_le_add (Finset.sum_le_sum first) (Finset.sum_le_sum last)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.sum_mul] at both
  have part : ∑ i ∈ range k,V i≤∑ i ∈ range (m+1),V i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono half)
    intro i _ _; exact sq_nonneg _
  have sum := squared m b k
  change ∑ i ∈ range (m+k+1),V i=_ at sum
  rw [show m+k+1=m+1+k by omega,Finset.sum_range_add] at sum
  have nn := budget one
  have np : 0<norm2 m b := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one nn) lp.le
  have eq : delta m b k*norm2 m b=norm2 m b-corr m b k := by unfold delta alpha; field_simp
  have q := mul_le_mul_of_nonneg_right part (sq_nonneg L)
  have h : 2*(k:ℝ)*(85/100)^2≤(2*(norm2 m b-corr m b k))*L^2 := by
    rw [←sum]; linarith only [both,q]
  rw [←eq] at h
  have up := mul_le_mul_of_nonneg_left (weight_budget one bounds) (mul_nonneg dk lp.le)
  change delta m b k*L*(norm2 m b*L)≤_ at up
  nlinarith only [h,up,Nat.cast_nonneg (α:=ℝ) k]

end
end MO136061.BridgeLag

end

section

/-! Sharp discrete Dirichlet inequality and the range bound for the
summation-by-parts term in the comparison of arbitrary Fourier modes. -/

open Finset Complex

namespace MO136061.DiscreteComparison
noncomputable section

def differences (z : ℕ → ℂ) (m : ℕ) := ∑ i ∈ range (m+1), ‖z i-z (i+1)‖^2
def lag (z : ℕ → ℂ) (g : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ range m, z (i+1)*((g (i+1)-g i:ℝ):ℂ)

private theorem parts (z : ℕ → ℂ) (g : ℕ → ℝ) (m : ℕ) (l h : ℝ) (left : z 0=0) (right : z (m+1)=0) :
    lag z g m=∑ i ∈ range (m+1), (z i-z (i+1))*((g i-(l+h)/2:ℝ):ℂ) := by
  let a := fun i => ((g i-(l+h)/2:ℝ):ℂ)
  have point (i : ℕ) : z (i+1)*((g (i+1)-g i:ℝ):ℂ) =
      z (i+1)*a (i+1)-z i*a i+(z i-z (i+1))*a i := by
    dsimp only [a]; push_cast; ring
  unfold lag; simp_rw [point]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun i => z i*a i),Finset.sum_range_succ, left,zero_mul,sub_zero,right,sub_zero]
  ring

theorem lag_bound (z : ℕ → ℂ) (g : ℕ → ℝ) (m : ℕ) {l h : ℝ}
    (left : z 0=0) (right : z (m+1)=0) (bounds : ∀ i≤m, l≤g i ∧ g i≤h) :
    ‖lag z g m‖^2≤((m:ℝ)+1)*(h-l)^2*(differences z m/4) := by
  rw [parts z g m l h left right]
  let s := range (m+1)
  let d := fun i => ‖z i-z (i+1)‖
  let c := fun i => |g i-(l+h)/2|
  have n := norm_sum_le s (fun i => (z i-z (i+1))*((g i-(l+h)/2:ℝ):ℂ))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at n
  have big : (∑ i ∈ s, c i^2)≤((m:ℝ)+1)*((h-l)/2)^2 := by
    have target (i : ℕ) (hi : i∈s) : c i≤(h-l)/2 := by
      have ob := bounds i (by simpa [s] using hi)
      exact abs_le.mpr ⟨by linarith only [ob.1],by linarith only [ob.2]⟩
    calc
      _ ≤ ∑ _i ∈ s, ((h-l)/2)^2 := Finset.sum_le_sum (fun i hi =>
        pow_le_pow_left₀ (abs_nonneg _) (target i hi) 2)
      _ = _ := by simp [s]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s d c
  have p : 0≤∑ i ∈ s, d i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have center := mul_le_mul_of_nonneg_left big p
  apply (pow_le_pow_left₀ (norm_nonneg _) n 2).trans
  apply cs.trans (center.trans ?_)
  change _≤((m:ℝ)+1)*(h-l)^2*((∑ i ∈ s, d i^2)/4)
  exact le_of_eq (by ring)

private theorem pair {a b : ℝ} (ha : 0<a) (hb : 0<b) (z w : ℂ) :
    (1-b/a)*‖z‖^2+(1-a/b)*‖w‖^2≤‖z-w‖^2 := by
  have sub := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le z w) 2
  rw [sq_abs] at sub
  apply le_trans _ sub
  field_simp
  nlinarith only [sq_nonneg (b*‖z‖-a*‖w‖)]

private def angle (m : ℕ) := Real.pi/((m:ℝ)+1)
private def sine (m i : ℕ) := Real.sin ((i:ℝ)*angle m)

private theorem positive {m i : ℕ} (h0 : 0 < i) (hm : i ≤ m) : 0 < sine m i := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (by exact_mod_cast h0) (div_pos Real.pi_pos (by positivity))
  · unfold angle
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    have le : (i:ℝ)<(m:ℝ)+1 := by exact_mod_cast Nat.lt_succ_of_le hm
    nlinarith only [mul_pos (sub_pos.mpr le) Real.pi_pos]

private theorem endpoints (m : ℕ) : sine m 0=0 ∧ sine m (m+1)=0 := by
  simp only [sine,angle,Nat.cast_zero,zero_mul,Real.sin_zero,true_and,Nat.cast_succ]
  rw [show ((m:ℝ)+1)*(Real.pi/((m:ℝ)+1))=Real.pi by field_simp,Real.sin_pi]

private theorem recur (m k : ℕ) : sine m k+sine m (k+2)=2*Real.cos (angle m)*sine m (k+1) := by
  let t := angle m
  have a : (k:ℝ)*t=((k:ℝ)+1)*t-t := by ring
  have b : ((k+2:ℕ):ℝ)*t=((k:ℝ)+1)*t+t := by push_cast; ring
  change Real.sin ((k:ℝ)*t)+Real.sin (↑(k+2:ℕ)*t)=2*Real.cos t*Real.sin (↑(k+1:ℕ)*t)
  rw [a,b,Real.sin_sub,Real.sin_add,Nat.cast_succ]; ring

/-- The least Dirichlet eigenvalue of this quadratic form is attained
by the discrete sine vector. The inequality applies to complex data. -/
theorem poincare (m : ℕ) (z : ℕ → ℂ) (left : z 0=0) (right : z (m+1)=0) :
    4*Real.sin (ReferenceScore.halfstep m)^2*(∑ i ∈ range m, ‖z (i+1)‖^2)≤differences z m := by
  let v := sine m
  let a := fun i => (1-v (i+1)/v i)*‖z i‖^2
  let b := fun i => (1-v i/v (i+1))*‖z (i+1)‖^2
  have ends := endpoints m
  have each (i : ℕ) (hi : i∈range (m+1)) : a i+b i≤‖z i-z (i+1)‖^2 := by
    by_cases l : i=0
    · subst i; simp [a,b,v,ends.1,left]
    by_cases r : i=m
    · subst i; simp [a,b,v,ends.2,right]
    have le := mem_range.mp hi
    exact pair (positive (m:=m) (i:=i) (Nat.pos_of_ne_zero l) (by omega))
      (positive (m:=m) (i:=i+1) (by omega) (by omega)) _ _
  have add (i : ℕ) (hi : i∈range m) :
      a (i+1)+b i=(2-2*Real.cos (angle m))*‖z (i+1)‖^2 := by
    have non := (positive (m:=m) (i:=i+1) (Nat.succ_pos i) (mem_range.mp hi)).ne'
    have id : (v i+v (i+2))/v (i+1)=2*Real.cos (angle m) := by
      rw [div_eq_iff non]; exact recur m i
    dsimp only [a,b]
    rw [←id]; ring
  have chain := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_range_succ' a,Finset.sum_range_succ b,
    show a 0=0 by simp [a,left],show b m=0 by simp [b,right],add_zero,add_zero,
    ←Finset.sum_add_distrib,Finset.sum_congr rfl add,←Finset.mul_sum] at chain
  have angle_id : angle m=2*ReferenceScore.halfstep m := by unfold angle ReferenceScore.halfstep; field_simp
  have factor : 2-2*Real.cos (angle m)=4*Real.sin (ReferenceScore.halfstep m)^2 := by
    rw [angle_id,Real.cos_two_mul]
    linear_combination -4*(Real.sin_sq_add_cos_sq (ReferenceScore.halfstep m))
  rw [factor] at chain; exact chain

theorem sine_lower {m : ℕ} (large : 19≤m+1) : (156/100:ℝ)/((m:ℝ)+1)<Real.sin (ReferenceScore.halfstep m) := by
  let L := (m:ℝ)+1
  let h := ReferenceScore.halfstep m
  have hl : 19≤L := by dsimp [L]; exact_mod_cast large
  have hp : 0<h := by dsimp [h,ReferenceScore.halfstep]; positivity
  have eq : h*L=Real.pi/2 := by dsimp [h,L,ReferenceScore.halfstep]; field_simp
  have small : h<1/12 := by nlinarith only [eq,Real.pi_lt_d4,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  have near : (999/1000:ℝ)*h-h/5000 < Real.sin h := by
    nlinarith only [Real.sin_ge_sub_cube hp.le,hp,mul_pos hp (mul_pos (sub_pos.mpr small) (by linarith : 0<1/12+h))]
  change (156/100:ℝ)/L<Real.sin h
  apply (div_lt_iff₀ (by linarith : 0<L)).mpr
  have z := mul_lt_mul_of_pos_right near (by linarith : 0<L)
  nlinarith only [z,eq,Real.pi_gt_d2]

end
end MO136061.DiscreteComparison

end

section

/-! The three Dirichlet chains in the spectral factor of a competitor. -/

open Set Finset Complex Polynomial MeasureTheory MO136061.GlobalFactor MO136061.BandNorm MO136061.WeightedRule

namespace MO136061.BandDifferences
noncomputable section

theorem triples {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∑ i ∈ range (3*m), f i)=∑ j ∈ range 3, ∑ k ∈ range m, f (3*k+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp only [Finset.sum_range_succ (n:=m),Finset.sum_add_distrib]

theorem unscaled (n : ℕ) (P : ℂ[X]) (h : P.natDegree≤n) :
    mass (fun t => ‖band n P t‖^2)=∑ i ∈ range (n+1), ‖P.coeff i‖^2 := by
  let f := fun t => ‖band n P t‖^2
  have phaseper : Function.Periodic phase (2*Real.pi) := by
    intro t; simp only [phase,FejerRiesz.circle_value,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have per : Function.Periodic f (2*Real.pi) := by intro t; dsimp [f,band]; rw [phaseper t]
  have cf : Continuous f := (continuous_band n P).norm.pow 2
  have e := per.intervalIntegral_add_zsmul_eq 3 0 cf.intervalIntegrable
  norm_num only [zero_add,zsmul_eq_mul,Int.cast_ofNat] at e
  have q : (∫ t in 0..2*Real.pi, f (3*t))=∫ t in 0..2*Real.pi, f t := by
    rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (3:ℝ)≠0),mul_zero,e]
    simp only [smul_eq_mul]; ring
  have m := BandNorm.parseval n P h
  change (∫ t in 0..2*Real.pi, f (3*t))/(2*Real.pi)=_ at m
  rw [q] at m; exact m

def diff (B : ℂ[X]) := (X^3-1)*B
def chain (B : ℂ[X]) (r : ℕ) : ℕ → ℂ
  | 0 => 0
  | i+1 => B.coeff (3*i+r)

theorem right {m : ℕ} (hm : 1≤m) {B : ℂ[X]} (deg : B.natDegree≤3*m-1) (r : ℕ) : chain B r (m+1)=0 :=
  coeff_eq_zero_of_natDegree_lt (by omega)

private theorem diff_coeff {r : ℕ} (hr : r<3) (B : ℂ[X]) (k : ℕ) :
    (diff B).coeff (3*k+r)=chain B r k-chain B r (k+1) := by
  simp only [diff,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul']
  cases k with
  | zero => simp [chain,show ¬3≤r by omega]
  | succ k =>
    have hs : 3≤3*(k+1)+r := by omega
    simp [chain,hs,show 3*(k+1)+r-3=3*k+r by omega]

private theorem mul_norm (d : ℕ) (B : ℂ[X]) (t : ℝ) :
    ‖band (d+3) (diff B) t‖^2=4*(y t*‖band d B t‖^2) := by
  have norm (k : ℕ) (P : ℂ[X]) : ‖band k P t‖=‖P.eval (phase t^2)‖ := by
    simp [band,norm_div,norm_pow,phase,Complex.norm_exp_ofReal_mul_I]
  rw [norm,norm]; simp only [diff,eval_mul,eval_sub,eval_pow,eval_X,eval_one,←pow_mul]
  rw [phase_sine]
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,norm_pow,
    show ‖phase t‖=1 from Complex.norm_exp_ofReal_mul_I _,one_pow,mul_one,mul_pow,sq_abs,y]
  ring

theorem chains {m : ℕ} (hm : 1≤m) {B : ℂ[X]} (deg : B.natDegree≤3*m-1) :
    mass (fun t => ‖band (3*m-1) B t‖^2)=∑ r ∈ range 3, ∑ k ∈ range m, ‖chain B r (k+1)‖^2 ∧
    4*mass (fun t => y t*‖band (3*m-1) B t‖^2)=∑ r ∈ range 3, DiscreteComparison.differences (chain B r) m := by
  have k : 3*m-1+1=3*m := by omega
  have hd : (diff B).natDegree≤3*m-1+3 := by
    have d : ((X:ℂ[X])^3-1).natDegree≤3 := natDegree_sub_le_of_le (m:=3) (n:=3) (by simp) (by simp)
    exact natDegree_mul_le.trans ((Nat.add_le_add d deg).trans (by omega))
  constructor
  · rw [unscaled _ _ deg,k,triples]; rfl
  have eq := unscaled (3*m-1+3) (diff B) hd
  have end' : 3*m-1+3+1=3*(m+1) := by omega
  rw [end',triples] at eq
  simp_rw [mul_norm] at eq
  have c : mass (fun t => 4*(y t*‖band (3*m-1) B t‖^2))=4*mass (fun t => y t*‖band (3*m-1) B t‖^2) := by
    unfold mass; rw [intervalIntegral.integral_const_mul]; ring
  rw [←c,eq]
  apply Finset.sum_congr rfl
  intro r hr; unfold DiscreteComparison.differences
  apply Finset.sum_congr rfl
  intro j _; rw [diff_coeff (mem_range.mp hr)]

theorem poincare {m : ℕ} (hm : 1≤m) {B : ℂ[X]} (degree : B.natDegree≤3*m-1) :
    Real.sin (ReferenceScore.halfstep m)^2*mass (fun t => ‖band (3*m-1) B t‖^2)≤
      mass (fun t => y t*‖band (3*m-1) B t‖^2) := by
  obtain ⟨s,e⟩ := chains hm degree
  have h := Finset.sum_le_sum (s:=range 3) (fun r _ => DiscreteComparison.poincare m (chain B r) rfl (right hm degree r))
  rw [←Finset.mul_sum,←s,←e] at h; linarith only [h]

end
end MO136061.BandDifferences

end

section

/-! Normalized complex Fourier coefficients on the angular circle. -/

open Complex Set Finset MeasureTheory MO136061.RealBand MO136061.GlobalFactor MO136061.BandNorm
open scoped ComplexConjugate

namespace MO136061.CircleFourier
noncomputable section

def avg (f : ℝ → ℂ) := (∫ t in 0..2*Real.pi, f t)/((2*Real.pi:ℝ):ℂ)
def coef (f : ℝ → ℂ) (k : ℤ) := avg (fun t => f t*ch (-k) t)
def real (f : ℝ → ℝ) (t : ℝ) : ℂ := f t

theorem char_cont (k : ℤ) : Continuous (ch k) := by unfold ch phase; fun_prop

theorem char_conj (k : ℤ) (t : ℝ) : conj (ch k t)=ch (-k) t := by
  simp [ch,phase,←Complex.exp_conj]

theorem char_value (k : ℤ) (t : ℝ) :
    ch k t=(Real.cos ((k:ℝ)*t):ℂ)+(Real.sin ((k:ℝ)*t):ℂ)*I := FejerRiesz.circle_value _

theorem ofReal_avg (f : ℝ → ℝ) : avg (real f)=(mass f:ℂ) := by
  simp only [avg,mass,real,intervalIntegral.integral_ofReal,Complex.ofReal_div]

theorem avg_const (c : ℂ) (f : ℝ → ℂ) : avg (fun t => c*f t)=c*avg f := by
  unfold avg; rw [intervalIntegral.integral_const_mul]; ring

theorem avg_add (f g : ℝ → ℂ) (cf : Continuous f) (cg : Continuous g) :
    avg (fun t => f t+g t)=avg f+avg g := by
  unfold avg; rw [intervalIntegral.integral_add (f:=f) (g:=g) (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),add_div]

theorem avg_sub (f g : ℝ → ℂ) (cf : Continuous f) (cg : Continuous g) :
    avg (fun t => f t-g t)=avg f-avg g := by
  unfold avg; rw [intervalIntegral.integral_sub (f:=f) (g:=g) (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),sub_div]

theorem avg_sum (S : Finset ℕ) (f : ℕ → ℝ → ℂ) (cf : ∀ i∈S, Continuous (f i)) :
    avg (fun t => ∑ i ∈ S, f i t)=∑ i ∈ S, avg (f i) := by
  unfold avg; rw [intervalIntegral.integral_finsetSum (f:=f) (fun i hi => (cf i hi).intervalIntegrable _ _),Finset.sum_div]

theorem avg_norm (f : ℝ → ℂ) : ‖avg f‖≤mass (fun t => ‖f t‖) := by
  unfold avg mass
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_integral_norm (by positivity)) (by positivity)

theorem orthogonal (k : ℤ) : avg (ch k)=if k=0 then 1 else 0 := by
  by_cases z : k=0
  · subst k
    simp [avg,ch,phase,intervalIntegral.integral_const,Real.pi_ne_zero]
  rw [if_neg z]
  have nz : (k:ℝ)≠0 := Int.cast_ne_zero.mpr z
  let c := fun t : ℝ => Real.cos ((k:ℝ)*t)
  let s := fun t : ℝ => Real.sin ((k:ℝ)*t)
  have cf : Continuous (real c) := Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have sf : Continuous (real s) := Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have ce : mass c=0 := by
    unfold mass c
    rw [intervalIntegral.integral_comp_mul_left Real.cos nz,mul_zero,integral_cos]
    have h : Real.sin ((k:ℝ)*(2*Real.pi))=0 := by simpa using Real.sin_add_int_mul_two_pi 0 k
    simp [h]
  have se : mass s=0 := by
    unfold mass s
    rw [intervalIntegral.integral_comp_mul_left Real.sin nz,mul_zero,integral_sin]
    have h : Real.cos ((k:ℝ)*(2*Real.pi))=1 := by simpa using Real.cos_add_int_mul_two_pi 0 k
    simp [h]
  have rep : ch k=fun t => real c t+I*real s t := by funext t; rw [char_value]; dsimp [real,c,s]; ring
  rw [rep,avg_add _ (fun t => I*real s t) cf (continuous_const.mul sf),avg_const,ofReal_avg,ofReal_avg,ce,se]; simp

theorem wave {N j : ℕ} (hj : j≤N) (p : 0<j) {a b : ℕ → ℝ} (a0 : a 0=0) (b0 : b 0=0) :
    2*coef (real (Geometry.wave N a b)) j=(a j:ℂ)-(b j:ℂ)*I := by
  let f := Geometry.wave N a b
  let c := fun t : ℝ => f t*Real.cos (j*t)
  let s := fun t : ℝ => f t*Real.sin (j*t)
  have cf := FourierDeficit.continuous_wave N a b
  have cc : Continuous (real c) := Complex.continuous_ofReal.comp (cf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have cs : Continuous (real s) := Complex.continuous_ofReal.comp (cf.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have eq (t : ℝ) : real f t*ch (-(j:ℤ)) t=real c t-I*real s t := by
    rw [char_value]; simp only [real,c,s,Int.cast_neg,Int.cast_natCast,neg_mul,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.ofReal_mul]; ring
  change 2*avg (fun t => real f t*ch (-(j:ℤ)) t)=_
  simp_rw [eq]; rw [avg_sub _ (fun t => I*real s t) cc (continuous_const.mul cs),avg_const,ofReal_avg,ofReal_avg]
  obtain ⟨ac,bc⟩ := DeficitModes.wave_coeff hj p a0 b0
  have A : 2*mass c=a j := by
    change (∫ t in 0..2*Real.pi, c t)/Real.pi=a j at ac
    unfold mass; field_simp [Real.pi_ne_zero] at ac ⊢; linarith only [ac]
  have B : 2*mass s=b j := by
    change (∫ t in 0..2*Real.pi, s t)/Real.pi=b j at bc
    unfold mass; field_simp [Real.pi_ne_zero] at bc ⊢; linarith only [bc]
  rw [←A,←B]; push_cast; ring

theorem squared {N j : ℕ} (hj : j≤N) (p : 0<j) {a b : ℕ → ℝ} (a0 : a 0=0) (b0 : b 0=0) :
    ‖2*coef (real (Geometry.wave N a b)) j‖^2=a j^2+b j^2 := by
  rw [wave hj p a0 b0,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    I_re,I_im,mul_zero,zero_mul,mul_one,sub_zero,sub_self,zero_sub,add_zero]
  ring

end
end MO136061.CircleFourier

end

section

/-! Angular autocorrelation and cancellation of the free first harmonic. -/

open Complex Finset MO136061.RealBand MO136061.CircleFourier MO136061.Correlation MO136061.KernelVariation
open scoped ComplexConjugate

namespace MO136061.KernelFourier
noncomputable section

def F (m : ℕ) (b : ℕ → ℝ) t := synthesis m b (3*t)
def H (m : ℕ) (b : ℕ → ℝ) (c d t : ℝ) := F m b t^2*(c*Real.cos t+d*Real.sin t)
def auto (m : ℕ) (b : ℕ → ℝ) (q : ℤ) := ∑ i ∈ range (m+1), b i*ext m b (i+q)
def moment (m : ℕ) (b : ℕ → ℝ) (v : ℤ) := if 6∣v then auto m b (v/6) else 0

theorem zero (m : ℕ) (b : ℕ → ℝ) : moment m b 0=norm2 m b := by
  simp only [moment,dvd_zero,if_true,Int.zero_ediv,auto,add_zero,norm2]
  exact Finset.sum_congr rfl (fun i hi => by rw [in_range (by simpa using hi),pow_two])

theorem shifted (m : ℕ) (b : ℕ → ℝ) (k : ℕ) : moment m b (6*(k:ℤ))=corr m b k := by
  simp [moment,auto,corr]

private theorem trig (m : ℕ) (b : ℕ → ℝ) (sym : symmetric m b) (t : ℝ) :
    (F m b t:ℂ)=∑ i ∈ range (m+1), (b i:ℂ)*ch (3*freq m i) t := by
  have h := complex_synthesis sym (3*t)
  change (synthesis m b (3*t):ℂ)=_
  rw [h]
  apply Finset.sum_congr rfl
  intro i _; congr 1; unfold ch; congr 1; push_cast; ring

theorem autocorrelation {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (v : ℤ) :
    coef (real (fun t => F m b t^2)) v=(moment m b v:ℂ) := by
  let S := range (m+1)
  let z := fun (l i : ℕ) => 6*((i:ℤ)-l)-v
  let f := fun (l i : ℕ) t => (b l*b i:ℂ)*ch (z l i) t
  have e (t : ℝ) : real (fun t => F m b t^2) t*ch (-v) t=∑ l ∈ S, ∑ i ∈ S, f l i t := by
    have h := trig m b sym t
    have h' := congrArg conj h
    simp only [Complex.conj_ofReal,map_sum,map_mul,char_conj] at h'
    change ((F m b t^2:ℝ):ℂ)*ch (-v) t=_
    rw [Complex.ofReal_pow,pow_two]; conv_lhs => enter [1,1]; rw [h']
    rw [h,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    calc
      _ = (b l*b i:ℂ)*(ch (-(3*freq m l)) t*ch (3*freq m i) t*ch (-v) t) := by ring
      _ = _ := by rw [ch_mul,ch_mul]; dsimp only [f]; congr 2; dsimp [z,freq]; ring
  unfold coef; simp_rw [e]
  have cf (l i : ℕ) : Continuous (f l i) := continuous_const.mul (char_cont _)
  rw [avg_sum S _ (fun l _ => continuous_finsetSum _ (fun i _ => cf l i))]
  simp_rw [avg_sum S _ (fun i _ => cf _ i)]
  have single (l i : ℕ) : avg (f l i)=(b l:ℂ)*(if 6*((i:ℤ)-l)=v then (b i:ℂ) else 0) := by
    rw [show avg (f l i)=_ from avg_const ((b l:ℂ)*b i) (ch (z l i)),orthogonal]
    simp only [z,sub_eq_zero]
    split_ifs <;> ring
  simp_rw [single,←Finset.mul_sum]
  by_cases h : (6:ℤ)∣v
  · obtain ⟨q,rfl⟩ := h
    simp only [moment,dvd_mul_right,if_true,Int.mul_ediv_cancel_left _ (by decide : (6:ℤ)≠0),auto,Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl; intro l _
    congr 1
    change _=(((∑ i ∈ S, (if freq m i=2*((l:ℤ)+q)-m then b i else 0)):ℝ):ℂ)
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro i _
    have eq : (6:ℤ)*(i-l)=6*q ↔ freq m i=2*((l:ℤ)+q)-m := by dsimp [freq]; omega
    simp only [eq]; split_ifs <;> simp
  · simp only [moment,if_neg h,Complex.ofReal_zero]
    apply Finset.sum_eq_zero; intro l _
    apply mul_eq_zero_of_right; apply Finset.sum_eq_zero; intro i _
    exact if_neg (fun e => h ⟨(i:ℤ)-l,e.symm⟩)

theorem harmonic {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (c d : ℝ) (j : ℤ) :
    coef (real (H m b c d)) j=
      (((c:ℂ)-d*I)/2)*(moment m b (j-1):ℂ)+(((c:ℂ)+d*I)/2)*(moment m b (j+1):ℂ) := by
  let A := ((c:ℂ)-d*I)/2
  let B := ((c:ℂ)+d*I)/2
  let Z := real (fun t => F m b t^2)
  have cont : Continuous Z := by
    apply Complex.continuous_ofReal.comp
    change Continuous (fun t => (∑ i ∈ range (m+1), b i*Real.cos ((freq m i:ℝ)*(3*t)))^2)
    fun_prop
  have hz (t : ℝ) : ((c*Real.cos t+d*Real.sin t:ℝ):ℂ)=A*ch 1 t+B*ch (-1) t := by
    simp only [char_value,Int.cast_one,Int.cast_neg,one_mul,neg_one_mul,Real.cos_neg,Real.sin_neg,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,A,B]
    ring_nf; rw [Complex.I_sq]; ring
  have eq (t : ℝ) : real (H m b c d) t*ch (-j) t=A*(Z t*ch (-(j-1)) t)+B*(Z t*ch (-(j+1)) t) := by
    change ((F m b t^2*(c*Real.cos t+d*Real.sin t):ℝ):ℂ)*_=_
    rw [Complex.ofReal_mul,hz]
    dsimp only [Z,real]
    rw [show -(j-1)=1+ -j by omega,show -(j+1)= -1+ -j by omega,←ch_mul,←ch_mul]
    ring
  unfold coef; simp_rw [eq]
  rw [avg_add (fun t => A*(Z t*ch (-(j-1)) t)) (fun t => B*(Z t*ch (-(j+1)) t))
    (continuous_const.mul (cont.mul (char_cont _))) (continuous_const.mul (cont.mul (char_cont _))),avg_const,avg_const]
  change A*coef Z (j-1)+B*coef Z (j+1)=_
  rw [show coef Z (j-1)=_ from autocorrelation sym _,show coef Z (j+1)=_ from autocorrelation sym _]

theorem cancel_first {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (one : (∑ i ∈ range (m+1), b i)=1)
    (c d : ℝ) (k : ℕ) (r : ℤ) (hr : r=1 ∨ r= -1) :
    coef (real (H m b c d)) (6*k+r)=(alpha m b k:ℂ)*coef (real (H m b c d)) r := by
  have n := budget one
  have np : 0<norm2 m b := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one n) (by positivity : 0≤(m:ℝ)+1)
  have mul : (alpha m b k:ℂ)*(norm2 m b:ℂ)=corr m b k := by
    exact_mod_cast (div_mul_cancel₀ (corr m b k) np.ne')
  rcases hr with rfl|rfl
  · rw [harmonic sym,harmonic sym,add_sub_cancel_right,sub_self,zero,shifted]
    have z : moment m b (6*(k:ℤ)+1+1)=0 := if_neg (by omega)
    have z' : moment m b (1+1)=0 := if_neg (by decide)
    rw [z,z']; push_cast; linear_combination -(((c:ℂ)-d*I)/2)*mul
  · rw [harmonic sym,harmonic sym,show 6*(k:ℤ)+ -1+1=6*k by omega,show (-1:ℤ)+1=0 by decide,zero,shifted]
    have z : moment m b (6*(k:ℤ)+ -1-1)=0 := if_neg (by omega)
    have z' : moment m b (-1-1)=0 := if_neg (by decide)
    rw [z,z']; push_cast; linear_combination -(((c:ℂ)+d*I)/2)*mul

theorem absent {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (c d : ℝ) (v : ℤ) (h : v%6=3) :
    coef (real (H m b c d)) v=0 := by
  rw [harmonic sym,show moment m b (v-1)=0 from if_neg (by omega),show moment m b (v+1)=0 from if_neg (by omega)]
  simp

end
end MO136061.KernelFourier

end

section

/-! Residual test characters remove the uncontrolled first harmonic. -/

open Complex Finset MeasureTheory MO136061.RealBand MO136061.GlobalFactor MO136061.CircleFourier
open MO136061.KernelFourier MO136061.Correlation
open scoped ComplexConjugate

namespace MO136061.FourierResidual
noncomputable section

def test (f : ℝ → ℝ) (R : ℝ → ℂ) := avg (fun t => (f t:ℂ)*R t)
def pair (r : ℤ) (k : ℕ) (a : ℝ) (t : ℝ) := ch (-(6*k+r)) t-(a:ℂ)*ch (-r) t
def third (k : ℕ) (t : ℝ) := ch (-(6*k+3)) t-(Real.cos (3*t):ℂ)

theorem continuous_pair (r : ℤ) (k : ℕ) (a : ℝ) : Continuous (pair r k a) :=
  (char_cont _).sub (continuous_const.mul (char_cont _))
theorem continuous_third (k : ℕ) : Continuous (third k) :=
  (char_cont _).sub (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

private theorem norm_ch (j : ℤ) (t : ℝ) : ‖ch j t‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem drift (k : ℕ) (t : ℝ) : ‖ch (-(6*k)) t-1‖≤2*k*|Real.sin (3*t)| := by
  have norm6 : ‖ch (-6) t-1‖=2*|Real.sin (3*t)| := by
    have six : ch 6 t=(phase t)^6 := by
      unfold ch phase; rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
    have eq : ch (-6) t-1=conj (ch 6 t-1) := by rw [map_sub,char_conj,map_one]
    rw [eq,Complex.norm_conj,six,phase_sine]
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      norm_pow,phase,Complex.norm_exp_ofReal_mul_I,one_pow,mul_one]
  induction k with
  | zero => simp [ch,phase]
  | succ k ih =>
    have split : (-(6*((k+1:ℕ):ℤ)))= -(6*(k:ℤ))+ -6 := by omega
    rw [split,←ch_mul]
    have eq : ch (-(6*(k:ℤ))) t*ch (-6) t-1=ch (-(6*(k:ℤ))) t*(ch (-6) t-1)+(ch (-(6*(k:ℤ))) t-1) := by ring
    rw [eq]
    have q := norm_add_le (ch (-(6*(k:ℤ))) t*(ch (-6) t-1)) (ch (-(6*(k:ℤ))) t-1)
    rw [norm_mul,norm_ch,one_mul,norm6] at q
    rw [Nat.cast_succ]; linarith only [ih,q]

theorem pair_bound (r : ℤ) (k : ℕ) (a : ℝ) (le : a≤1) (t : ℝ) :
    ‖pair r k a t‖≤2*k*|Real.sin (3*t)|+(1-a) := by
  have eq : pair r k a t=(ch (-(6*(k:ℤ))) t-1)*ch (-r) t+((1-a:ℝ):ℂ)*ch (-r) t := by
    unfold pair; rw [neg_add,←ch_mul]; push_cast; ring
  rw [eq]; apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_ch,mul_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr le)]
  exact add_le_add_left (drift k t) _

theorem third_bound (k : ℕ) (t : ℝ) : ‖third k t‖≤(2*(k:ℝ)+1)*|Real.sin (3*t)| := by
  have e : third k t=(ch (-(6*(k:ℤ))) t-1)*ch (-3) t+(ch (-3) t-(Real.cos (3*t):ℂ)) := by
    unfold third; rw [neg_add,←ch_mul]; ring
  have n : ‖ch (-3) t-(Real.cos (3*t):ℂ)‖=|Real.sin (3*t)| := by
    rw [char_value]; simp only [Int.cast_neg,Int.cast_ofNat,neg_mul,Real.cos_neg,Real.sin_neg,
      add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  rw [e]; apply (norm_add_le _ _).trans
  rw [norm_mul,norm_ch,mul_one,n]; linarith only [drift k t]

theorem pair_test (f : ℝ → ℝ) (cf : Continuous f) (r : ℤ) (k : ℕ) (a : ℝ) :
    test f (pair r k a)=coef (real f) (6*k+r)-(a:ℂ)*coef (real f) r := by
  let g := fun j t => (f t:ℂ)*ch (-j) t
  have cg (j : ℤ) : Continuous (g j) := (Complex.continuous_ofReal.comp cf).mul (char_cont _)
  have eq (t : ℝ) : (f t:ℂ)*pair r k a t=g (6*k+r) t-(a:ℂ)*g r t := by dsimp [pair,g]; ring
  unfold test; simp_rw [eq]
  rw [avg_sub _ (fun t => (a:ℂ)*g r t) (cg _) (continuous_const.mul (cg _)),avg_const]; rfl

theorem third_test (f : ℝ → ℝ) (cf : Continuous f) (k : ℕ) :
    test f (third k)=coef (real f) (6*k+3)-(coef (real f) 3+coef (real f) (-3))/2 := by
  let g := fun j t => (f t:ℂ)*ch (-j) t
  have cg (j : ℤ) : Continuous (g j) := (Complex.continuous_ofReal.comp cf).mul (char_cont _)
  have v (t : ℝ) : ch (-3) t+ch 3 t=2*(Real.cos (3*t):ℂ) := by
    simp only [char_value,Int.cast_neg,Int.cast_ofNat,neg_mul,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]; ring
  have eq (t : ℝ) : (f t:ℂ)*third k t=g (6*k+3) t-(1/2:ℂ)*(g 3 t+g (-3) t) := by
    dsimp only [third,g]; simp only [neg_neg]
    linear_combination (f t:ℂ)/2*(v t)
  unfold test; simp_rw [eq]
  rw [avg_sub _ (fun t => (1/2:ℂ)*(g 3 t+g (-3) t)) (cg _) (continuous_const.mul ((cg _).add (cg _))),avg_const,
    avg_add (g 3) (g (-3)) (cg _) (cg _)]
  change coef (real f) (6*k+3)-(1/2:ℂ)*(coef (real f) 3+coef (real f) (-3))=_
  ring

private theorem H_cont (m : ℕ) (b : ℕ → ℝ) (c d : ℝ) : Continuous (H m b c d) := by
  unfold H KernelFourier.F synthesis; fun_prop

theorem kill_pair {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (one : (∑ i ∈ range (m+1), b i)=1)
    (c d : ℝ) (k : ℕ) (r : ℤ) (hr : r=1 ∨ r= -1) :
    test (H m b c d) (pair r k (alpha m b k))=0 := by
  rw [pair_test _ (H_cont _ _ _ _),cancel_first sym one c d k r hr,sub_self]

theorem kill_third {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (c d : ℝ) (k : ℕ) :
    test (H m b c d) (third k)=0 := by
  rw [third_test _ (H_cont _ _ _ _),absent sym c d _ (by omega),absent sym c d 3 (by decide),absent sym c d (-3) (by decide)]
  norm_num

theorem conjugate (f : ℝ → ℝ) (j : ℤ) : coef (real f) (-j)=conj (coef (real f) j) := by
  have e (t : ℝ) : real f t*ch j t=conj (real f t*ch (-j) t) := by
    simp only [map_mul,real,Complex.conj_ofReal,char_conj,neg_neg]
  unfold coef avg; simp only [neg_neg,map_div₀,Complex.conj_ofReal]; simp_rw [e]
  simp only [intervalIntegral,integral_conj,map_sub]

theorem recover_pair {N : ℕ} (hn : 1≤N) {a b : ℕ → ℝ} (center : Normalized.Centered N a b)
    (r : ℤ) (hr : r=1 ∨ r= -1) (k : ℕ) (A : ℝ) :
    test (Geometry.wave N a b) (pair r k A)=coef (real (Geometry.wave N a b)) (6*k+r) := by
  have z := wave hn (by decide) center.1 center.2.1
  simp only [center.2.2.1,center.2.2.2.1,Complex.ofReal_zero,zero_mul,sub_zero,Nat.cast_one] at z
  have pos := (mul_eq_zero.mp z).resolve_left (by norm_num : (2:ℂ)≠0)
  rw [pair_test _ (FourierDeficit.continuous_wave _ _ _)]
  rcases hr with rfl|rfl
  · simp [pos]
  · rw [conjugate,pos]; simp

theorem recover_third {N : ℕ} (hn : 3≤N) {a b : ℕ → ℝ} (center : Normalized.Centered N a b) (no : a 3=0)
    (k : ℕ) : test (Geometry.wave N a b) (third k)=coef (real (Geometry.wave N a b)) (6*k+3) := by
  have v := wave hn (by decide) center.1 center.2.1
  simp only [no,Complex.ofReal_zero,zero_sub,Nat.cast_ofNat] at v
  have vc := congrArg conj v
  simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,map_ofNat] at vc
  rw [third_test _ (FourierDeficit.continuous_wave _ _ _),conjugate]
  linear_combination -(v+vc)/4

end
end MO136061.FourierResidual

end

section

/-! Integral estimates for the arbitrary-competitor terms. -/

open Set Finset Complex Polynomial MeasureTheory MO136061.RealBand MO136061.CircleFourier
open MO136061.FourierResidual MO136061.BandNorm MO136061.GlobalFactor MO136061.WeightedRule
open scoped ComplexConjugate

namespace MO136061.PositiveComparison
noncomputable section

theorem monotone {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (h : ∀ t, f t≤g t) :
    mass f≤mass g := div_le_div_of_nonneg_right (intervalIntegral.integral_mono (μ:=volume) (by positivity : (0:ℝ)≤2*Real.pi)
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _) h) (by positivity)

theorem constant (c : ℝ) (f : ℝ → ℝ) : mass (fun t => c*f t)=c*mass f := by
  unfold mass; rw [intervalIntegral.integral_const_mul]; ring

theorem plus (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) :
    mass (fun t => f t+g t)=mass f+mass g := by simpa using KernelRows.mass_linear 1 1 f g cf cg

theorem cauchy (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) {A B : ℝ} (ap : 0<A) (bp : 0<B)
    (bs : mass (fun t => f t^2)≤A^2) (cs : mass (fun t => g t^2)≤B^2) :
    mass (fun t => f t*g t)≤A*B := by
  have bound (t : ℝ) : (2*A*B)*(f t*g t)≤B^2*f t^2+A^2*g t^2 := by nlinarith only [sq_nonneg (B*f t-A*g t)]
  have h := monotone (continuous_const.mul (cf.mul cg)) ((continuous_const.mul (cf.pow 2)).add (continuous_const.mul (cg.pow 2))) bound
  change mass (fun t => 2*A*B*(f t*g t))≤mass (fun t => B^2*f t^2+A^2*g t^2) at h
  rw [constant,KernelRows.mass_linear _ _ (fun t => f t^2) (fun t => g t^2) (cf.pow 2) (cg.pow 2)] at h
  apply le_of_mul_le_mul_left (a:=2*A*B) _ (by positivity)
  nlinarith only [h,mul_le_mul_of_nonneg_left bs (sq_nonneg B),mul_le_mul_of_nonneg_left cs (sq_nonneg A)]

theorem interpolation {P : ℂ[X]} (pd : P.natDegree≤2) {M : ℝ} (norm : ‖P.coeff 0‖^2+‖P.coeff 1‖^2+‖P.coeff 2‖^2=M)
    (t : ℝ) : ‖band 2 P t‖^2≤3*M := by
  rw [RealBand.expansion P pd]
  have tri := norm_sum_le (range 3) (fun i => P.coeff i*ch (freq 2 i) t)
  have pt (i : ℕ) : ‖P.coeff i*ch (freq 2 i) t‖=‖P.coeff i‖ := by
    rw [norm_mul,show ‖ch (freq 2 i) t‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
  simp only [pt] at tri
  apply (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (range 3) (fun _ => (1:ℝ)) (fun i => ‖P.coeff i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at cs
  have e : (∑ j ∈ range 3, ‖P.coeff j‖^2)=M := by simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using norm
  rwa [e] at cs

theorem frame_budget {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (one : (∑ i ∈ range (m+1), b i)=1)
    (bounds : ∀ i≤m, 67/125≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤161/100)
    {P : ℂ[X]} (pd : P.natDegree≤2) (norm : ‖P.coeff 0‖^2+‖P.coeff 1‖^2+‖P.coeff 2‖^2=(172/100)/((m:ℝ)+1)) :
    mass (fun t => (|KernelFourier.F m b t| * ‖band 2 P t‖)^2)≤(3/((m:ℝ)+1))^2 := by
  let L := (m:ℝ)+1
  have lp : 0<L := by dsimp [L]; positivity
  let f := KernelFourier.F m b
  have cf : Continuous f := by change Continuous (fun t => ∑ i ∈ Finset.range (m+1), b i*Real.cos ((freq m i:ℝ)*(3*t))); fun_prop
  let C := 3*((172/100)/L)
  have cp : 0≤C := by dsimp [C]; positivity
  have sum := KernelCoefficients.parseval sym
  change mass (fun t => f t*f t)=_ at sum
  have each (i : ℕ) (hi : i∈range (m+1)) : b i^2≤((161/100)/L)*b i := by
    obtain ⟨p,q⟩ := bounds i (by simpa using hi)
    have np := nonneg_of_mul_nonneg_left ((by norm_num : (0:ℝ)≤67/125).trans p) lp
    rw [pow_two]; exact mul_le_mul_of_nonneg_right ((le_div_iff₀ lp).mpr q) np
  have u := Finset.sum_le_sum each
  rw [←Finset.mul_sum,one,mul_one,←sum] at u
  have bf (t : ℝ) : (|f t| * ‖band 2 P t‖)^2≤C*(f t*f t) := by
    rw [mul_pow,sq_abs,←pow_two]
    exact (mul_le_mul_of_nonneg_left (interpolation pd norm t) (sq_nonneg (f t))).trans_eq (by ring)
  have e := monotone (f:=fun t => (|f t| * ‖band 2 P t‖)^2) (g:=fun t => C*(f t*f t))
    ((cf.abs.mul (continuous_band 2 P).norm).pow 2) (continuous_const.mul (cf.mul cf)) bf
  rw [constant] at e
  apply (e.trans (mul_le_mul_of_nonneg_left u cp)).trans
  change 3*((172/100)/L)*((161/100)/L)≤(3/L)^2
  field_simp; norm_num

theorem residual_budget {m : ℕ} {B : ℂ[X]} (R : ℝ → ℂ) (cr : Continuous R)
    {c v d L : ℝ} (cp : 0≤c) (vp : 0≤v) (dp : 0≤d) (lp : 0<L)
    (range : ∀ t, ‖R t‖≤c*|Real.sin (3*t)|+v) (small : v*L≤(17/10)*c)
    (mass_x : mass (fun t => y t*‖band (3*m-1) B t‖^2)≤(25/48)*d)
    (mass_p : mass (fun t => ‖band (3*m-1) B t‖^2)≤((25/39)*L)^2*((25/48)*d)) :
    mass (fun t => (‖band (3*m-1) B t‖*‖R t‖)^2)≤((31/20)*c*Real.sqrt d)^2 := by
  let g := fun t => ‖band (3*m-1) B t‖
  have cg : Continuous g := (continuous_band _ _).norm
  have each (t : ℝ) : (g t*‖R t‖)^2≤(2*c^2)*(y t*g t^2)+(2*v^2)*g t^2 := by
    have le := pow_le_pow_left₀ (norm_nonneg _) (range t) 2
    have max : ‖R t‖^2≤2*c^2*y t+2*v^2 := by
      unfold y; nlinarith only [le,sq_nonneg (c*|Real.sin (3*t)|-v),sq_abs (Real.sin (3*t)),
        congrArg (c^2*·) (sq_abs (Real.sin (3*t)))]
    rw [mul_pow]; nlinarith only [mul_le_mul_of_nonneg_left max (sq_nonneg (g t))]
  have e := monotone (f:=fun t => (g t*‖R t‖)^2) (g:=fun t => 2*c^2*(y t*g t^2)+2*v^2*g t^2)
    ((cg.mul cr.norm).pow 2) ((continuous_const.mul (cy.mul (cg.pow 2))).add (continuous_const.mul (cg.pow 2))) each
  rw [KernelRows.mass_linear _ _ (fun t => y t*g t^2) (fun t => g t^2) (cy.mul (cg.pow 2)) (cg.pow 2)] at e
  change mass (fun t => y t*g t^2)≤(25/48)*d at mass_x
  change mass (fun t => g t^2)≤((25/39)*L)^2*((25/48)*d) at mass_p
  have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg vp lp.le) small 2) dp
  have final := e.trans (add_le_add (mul_le_mul_of_nonneg_left mass_x (by positivity)) (mul_le_mul_of_nonneg_left mass_p (by positivity)))
  rw [mul_pow,Real.sq_sqrt dp]
  apply final.trans
  nlinarith only [l,mul_nonneg (sq_nonneg c) dp]

theorem contribution (v h f x : ℝ → ℝ) (p b R : ℝ → ℂ)
    (cv : Continuous v) (ch : Continuous h) (cf : Continuous f) (cx : Continuous x)
    (cp : Continuous p) (cb : Continuous b) (cr : Continuous R)
    (repr : ∀ t, v t=x t*‖b t‖^2+2*f t*(conj (p t)*b t).re+h t)
    (kill : test h R=0) {U Z Y : ℝ} (up : 0<U) (zp : 0<Z) (yp : 0<Y)
    (ub : mass (fun t => (|x t| * ‖b t‖)^2)≤U^2)
    (zb : mass (fun t => (|f t| * ‖p t‖)^2)≤Z^2)
    (yb : mass (fun t => (‖b t‖*‖R t‖)^2)≤Y^2) :
    ‖test v R‖≤(U+2*Z)*Y := by
  let g := fun t => x t*‖b t‖^2+2*f t*(conj (p t)*b t).re
  have cg : Continuous g := by dsimp [g]; fun_prop
  have eq (t : ℝ) : (v t:ℂ)*R t=(g t:ℂ)*R t+(h t:ℂ)*R t := by rw [repr,Complex.ofReal_add]; dsimp [g]; ring
  have a : test v R=test g R := by
    unfold test at kill ⊢; simp_rw [eq]
    rw [avg_add (fun t => (g t:ℂ)*R t) (fun t => (h t:ℂ)*R t) ((Complex.continuous_ofReal.comp cg).mul cr)
      ((Complex.continuous_ofReal.comp ch).mul cr),kill,add_zero]
  let X := fun t => |x t| * ‖b t‖
  let F := fun t => |f t| * ‖p t‖
  let G := fun t => ‖b t‖*‖R t‖
  have cX : Continuous X := cx.abs.mul cb.norm
  have cF : Continuous F := cf.abs.mul cp.norm
  have cG : Continuous G := cb.norm.mul cr.norm
  have e (t : ℝ) : ‖(g t:ℂ)*R t‖≤X t*G t+2*(F t*G t) := by
    have r := Complex.abs_re_le_norm (conj (p t)*b t)
    rw [norm_mul,Complex.norm_conj] at r
    have z := abs_add_le (x t*‖b t‖^2) (2*f t*(conj (p t)*b t).re)
    simp only [abs_mul,abs_of_nonneg (sq_nonneg ‖b t‖),abs_of_pos (by norm_num : (0:ℝ)<2)] at z
    change |g t|≤_ at z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    dsimp only [X,F,G]
    have w := mul_le_mul_of_nonneg_left r (show 0≤2*|f t| by positivity)
    have lim := mul_le_mul_of_nonneg_right (z.trans (add_le_add_right w _)) (norm_nonneg (R t))
    linarith only [lim]
  rw [a]
  apply (avg_norm _).trans
  have bound := monotone (f:=fun t => ‖(g t:ℂ)*R t‖) (g:=fun t => X t*G t+2*(F t*G t))
    (((Complex.continuous_ofReal.comp cg).mul cr).norm) ((cX.mul cG).add (continuous_const.mul (cF.mul cG))) e
  have linear := KernelRows.mass_linear 1 2 (fun t => X t*G t) (fun t => F t*G t) (cX.mul cG) (cF.mul cG)
  simp only [one_mul] at linear
  rw [linear] at bound
  linarith only [bound,cauchy X G cX cG up yp ub yb,cauchy F G cF cG zp yp zb yb]

end
end MO136061.PositiveComparison

end

section

/-! The three interpolation frequencies are mutually orthogonal after multiplication by the kernel. -/

open Finset Polynomial Complex MeasureTheory MO136061.RealBand MO136061.CircleFourier MO136061.GlobalFactor
open MO136061.KernelFourier MO136061.Correlation MO136061.BandNorm MO136061.WeightedRule
open scoped ComplexConjugate

namespace MO136061.SeparatedNorm
noncomputable section

theorem product {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) {P : ℂ[X]} (pd : P.natDegree≤2) :
    mass (fun t => (|F m b t| * ‖band 2 P t‖)^2)=norm2 m b*(‖P.coeff 0‖^2+‖P.coeff 1‖^2+‖P.coeff 2‖^2) := by
  let f := F m b
  let z := real (fun t => f t^2)
  have cf : Continuous f := by change Continuous (fun t => ∑ i ∈ range (m+1), b i*Real.cos ((freq m i:ℝ)*(3*t))); fun_prop
  have cz : Continuous z := Complex.continuous_ofReal.comp (cf.pow 2)
  let a := fun (i j : ℕ) => P.coeff i*conj (P.coeff j)
  let h := fun (i j : ℕ) t => a i j*(z t*ch (freq 2 i-freq 2 j) t)
  have cc (i j : ℕ) : Continuous (h i j) := continuous_const.mul (cz.mul (char_cont _))
  have eq (t : ℝ) : real (fun s => (|f s| * ‖band 2 P s‖)^2) t=∑ i ∈ range 3, ∑ j ∈ range 3, h i j t := by
    have n : ((‖band 2 P t‖^2:ℝ):ℂ)=band 2 P t*conj (band 2 P t) := by rw [Complex.sq_norm,Complex.mul_conj]
    change (((|f t| * ‖band 2 P t‖)^2:ℝ):ℂ)=_
    rw [mul_pow,sq_abs,Complex.ofReal_mul,n,RealBand.expansion P pd,map_sum]
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_mul,char_conj]; dsimp only [h,a,z,real]
    rw [sub_eq_add_neg,←ch_mul]; ring
  have term (i j : ℕ) (ip : i∈range 3) (jp : j∈range 3) :
      avg (h i j)=if j=i then ((norm2 m b*‖P.coeff i‖^2:ℝ):ℂ) else 0 := by
    have e : avg (h i j)=a i j*coef z (freq 2 j-freq 2 i) := by
      dsimp only [h,coef]; rw [avg_const,neg_sub]
    have c := autocorrelation sym (freq 2 j-freq 2 i)
    change coef z (freq 2 j-freq 2 i)=_ at c
    rw [e,c]
    by_cases same : j=i
    · subst j; simp [a,KernelFourier.zero,Complex.mul_conj,Complex.sq_norm,mul_comm]
    · rw [if_neg same,show moment m b (freq 2 j-freq 2 i)=0 from if_neg (by
        have i3 := mem_range.mp ip; have j3 := mem_range.mp jp; dsimp [freq]; omega)]
      simp
  apply Complex.ofReal_injective
  rw [←ofReal_avg]
  change avg (real (fun t => (|f t| * ‖band 2 P t‖)^2))=_
  rw [show real (fun t => (|f t| * ‖band 2 P t‖)^2)=_ from funext eq,
    avg_sum _ _ (fun i _ => continuous_finsetSum _ (fun j _ => cc i j))]
  simp_rw [avg_sum _ _ (fun j _ => cc _ j)]
  have inner (i : ℕ) (hi : i∈range 3) : (∑ j ∈ range 3, avg (h i j))=((norm2 m b*‖P.coeff i‖^2:ℝ):ℂ) := by
    rw [Finset.sum_congr rfl (fun j hj => term i j hi hj),Finset.sum_ite_eq',if_pos hi]
  rw [Finset.sum_congr rfl inner]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Complex.ofReal_mul,Complex.ofReal_add,mul_add]

theorem bound {m : ℕ} {b : ℕ → ℝ} (sym : symmetric m b) (one : (∑ i ∈ range (m+1), b i)=1)
    (bounds : ∀ i≤m, 67/125≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤161/100)
    {P : ℂ[X]} (pd : P.natDegree≤2) (norm : ‖P.coeff 0‖^2+‖P.coeff 1‖^2+‖P.coeff 2‖^2=(172/100)/((m:ℝ)+1)) :
    mass (fun t => (|F m b t| * ‖band 2 P t‖)^2)≤((5/3)/((m:ℝ)+1))^2 := by
  let L := (m:ℝ)+1
  have lp : 0<L := by dsimp [L]; positivity
  have each (i : ℕ) (hi : i∈range (m+1)) : b i^2≤((161/100)/L)*b i := by
    obtain ⟨p,q⟩ := bounds i (by simpa using hi)
    rw [pow_two]; exact mul_le_mul_of_nonneg_right ((le_div_iff₀ lp).mpr q)
      (nonneg_of_mul_nonneg_left ((by norm_num : (0:ℝ)≤67/125).trans p) lp)
  have n := Finset.sum_le_sum each
  rw [←Finset.mul_sum,one,mul_one] at n
  rw [product sym pd,norm]
  change norm2 m b*((172/100)/L)≤((5/3)/L)^2
  apply (mul_le_mul_of_nonneg_right n (by positivity)).trans
  field_simp; norm_num

end
end MO136061.SeparatedNorm

end

section

/-! Unconditional reflection symmetry in every block with L ≥ 192. -/

open Set Finset Polynomial Complex MeasureTheory MO136061.Geometry MO136061.RealBand MO136061.GlobalFactor
open MO136061.Normalized MO136061.SymmetricOptimizer MO136061.BandNorm MO136061.WeightedRule
open MO136061.CircleFourier MO136061.FourierResidual MO136061.Correlation
open MO136061.DeficitModes (cap)
open OMA.S_mo_136061
open scoped ComplexConjugate

namespace MO136061.LargeDegree
noncomputable section

theorem difference {N : ℕ} {a b u : ℕ → ℝ} (fq : Ball N a b) (fu : Ball N 0 u) :
    Centered N (-a) (u-b) :=
  ⟨by simp [fq.1.1],by simp [fu.1.2.1,fq.1.2.1],by simp [fq.1.2.2.1],
    by simp [fu.1.2.2.2.1,fq.1.2.2.2.1],fun j hj hp he => by
      simp [(fq.1.2.2.2.2 j hj hp he).1,(fq.1.2.2.2.2 j hj hp he).2,(fu.1.2.2.2.2 j hj hp he).2]⟩

theorem score_modes {N : ℕ} {A B : ℕ → ℝ} (h : Centered N A B) :
    score N A B=∑ j ∈ DeficitEnergy.modes N, weight j*(A j^2+B j^2) := by
  classical
  unfold score DeficitEnergy.modes; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro j hj
  by_cases ok : 3≤j ∧ Odd j
  · simp [ok]
  rw [if_neg ok]
  by_cases z : j=0
  · subst j; simp [h.1,h.2.1]
  by_cases one : j=1
  · subst j; simp [h.2.2.1,h.2.2.2.1]
  have ev : Even j := by rw [Nat.odd_iff] at ok; rw [Nat.even_iff]; omega
  obtain ⟨x,y⟩ := h.2.2.2.2 j (by simpa using hj) (by omega) ev
  simp [x,y]

theorem residual {m N j : ℕ} (hn : 3≤N) (odd : Odd j) {A B β : ℕ → ℝ} (center : Centered N A B) (orient : A 3=0)
    (sym : symmetric m β) (one : (∑ i ∈ range (m+1), β i)=1)
    (est : ∀ k, 0≤delta m β k ∧ delta m β k*((m:ℝ)+1)≤(34/10)*k) (c d : ℝ) :
    ∃ (R : ℝ → ℂ) (v : ℝ), Continuous R ∧ 0≤v ∧ v*((m:ℝ)+1)≤(17/10)*cap j ∧
      (∀ t, ‖R t‖≤cap j*|Real.sin (3*t)|+v) ∧
      test (KernelFourier.H m β c d) R=0 ∧
      test (Geometry.wave N A B) R=coef (real (Geometry.wave N A B)) j := by
  obtain ⟨_,odd⟩ := odd
  by_cases h : j%6=3
  · let k := j/6
    have idx : j=6*k+3 := by dsimp [k]; omega
    have cap' : cap j=2*(k:ℝ)+1 := by unfold cap; exact_mod_cast (show (j+1)/3=2*k+1 by omega)
    have pos : 0≤cap j := Nat.cast_nonneg _
    refine ⟨third k,0,continuous_third _,le_rfl,by simp; positivity,?_,kill_third sym c d k,?_⟩
    · intro t; rw [cap',add_zero]; exact third_bound _ _
    · have v := recover_third hn center orient k
      simpa only [idx,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using v
  · let k := (j+1)/6
    have rep : j=6*k+1 ∨ j+1=6*k := by dsimp [k]; omega
    let r : ℤ := if j=6*k+1 then 1 else -1
    have hr : r=1 ∨ r= -1 := by dsimp [r]; split_ifs <;> simp
    have idx : (j:ℤ)=6*k+r := by dsimp [r]; split_ifs <;> omega
    have cap' : cap j=2*(k:ℝ) := by unfold cap; exact_mod_cast (show (j+1)/3=2*k by omega)
    obtain ⟨l,u⟩ := est k
    refine ⟨pair r k (alpha m β k),delta m β k,continuous_pair ..,l,?_,?_,kill_pair sym one c d k r hr,?_⟩
    · rw [cap']; linarith only [u]
    · intro t; rw [cap']; exact pair_bound _ _ _ (sub_nonneg.mp l) t
    · rw [idx]; exact recover_pair (by omega) center r hr k _

theorem zero_loss {m N : ℕ} (large : 192≤m+1) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {u a b : ℕ → ℝ} (su : select N u=u) (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (fq : Ball N a b) (mq : Maximal N a b) (oa : a 3=0) (ob : 0≤b 3) : loss N u b=0 := by
  let L := (m:ℝ)+1
  let d := loss N u b
  let v := Geometry.wave N (-a) (u-b)
  have L192 : (192:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have lp : 0<L := by linarith only [L192]
  have big : 19≤m+1 := by omega
  have hm : 1≤m := by omega
  have hn : 3≤N := by omega
  have c0 := difference fq fu
  have loss := GlobalDeficit.loss_bound big lo hi su fu ou mu fq mq oa ob
  have dp' : 0≤d := loss.1
  by_contra z
  have dp : 0<d := lt_of_le_of_ne dp' (Ne.symm z)
  obtain ⟨β,lam,P,B,c,h,sym,one,bounds,rows,pd,bd,norm,split,weighted⟩ := SharpKernel.decompose big lo hi su fu ou mu fq
  let f := KernelFourier.F m β
  let g := band (3*m-1) B
  let p := band 2 P
  let x := fun t : ℝ => Real.sin (3*t)
  have cx : Continuous x := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have cf : Continuous f := by change Continuous (fun t => ∑ i ∈ range (m+1), β i*Real.cos ((freq m i:ℝ)*(3*t))); fun_prop
  have cg : Continuous g := continuous_band _ _
  have cp : Continuous p := continuous_band _ _
  let U := mass (fun t => y t*‖g t‖^2)
  let T := mass (fun t => ‖g t‖^2)
  have upper : U≤(25/48)*d := by
    have e : 2*U=(∫ t in 0..2*Real.pi, y t*‖band (3*m-1) B t‖^2)/Real.pi := by dsimp [U,mass,g]; ring
    change _≤d/(96/100) at weighted
    linarith only [e,weighted]
  have un : 0≤T := div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)) (by positivity)
  have Tbound : T≤((25/39)*L)^2*((25/48)*d) := by
    have pin := BandDifferences.poincare hm bd
    change Real.sin (ReferenceScore.halfstep m)^2*T≤U at pin
    have sl := (DiscreteComparison.sine_lower big).le
    change (156/100)/L≤_ at sl
    have zp : 0≤(156/100)/L := by positivity
    have lim := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zp sl 2) un).trans (pin.trans upper)
    apply le_of_mul_le_mul_left (a:=((156/100)/L)^2) _ (sq_pos_of_pos (by positivity))
    apply lim.trans_eq
    field_simp; ring
  have tight : U≤(1/(4*L))^2 := by
    have bounded : d*L^3≤6*(185/100:ℝ)^2 := loss.2
    have u := mul_le_mul_of_nonneg_left L192 (mul_nonneg dp.le (sq_nonneg L))
    have sd : ((25/48)*d)*(4*L)^2≤1 := by linarith only [u,bounded]
    apply upper.trans; rw [div_pow,one_pow,le_div_iff₀ (by positivity)]; exact sd
  have xnorm : mass (fun t => (|x t| * ‖g t‖)^2)≤(1/(4*L))^2 := by
    simp only [mul_pow,sq_abs]; exact tight
  have znorm := SeparatedNorm.bound sym one bounds pd norm
  have cor (k : ℕ) := (Correlation.quantitative big lo hi su fu ou mu one bounds rows k).2
  have cH : Continuous (KernelFourier.H m β c h) := by
    change Continuous (fun t => f t^2*(c*Real.cos t+h*Real.sin t))
    exact (cf.pow 2).mul ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin))
  have bound (j : ℕ) (hj : j∈DeficitEnergy.modes N) :
      (-a) j^2+(u-b) j^2≤((45/4)*cap j*Real.sqrt d/L)^2 := by
    obtain ⟨mem,j3,odd⟩ := mem_filter.mp hj
    have cap0 : 0<cap j := by unfold cap; exact_mod_cast (show 0<(j+1)/3 by omega)
    obtain ⟨R,δ,cr,dn,ds,rb,kill,keep⟩ := residual hn odd c0 (by simp [oa]) sym one cor c h
    have en := PositiveComparison.residual_budget R cr cap0.le dn dp.le lp rb ds upper Tbound
    have rootp := Real.sqrt_pos.mpr dp
    have ev := PositiveComparison.contribution v (KernelFourier.H m β c h) f x p g R (FourierDeficit.continuous_wave _ _ _)
      cH cf cx cp cg cr split kill (by positivity : (0:ℝ)<1/(4*L)) (by positivity : (0:ℝ)<(5/3)/L)
      (by positivity : (0:ℝ)<(31/20)*cap j*Real.sqrt d) xnorm znorm en
    change test v R=_ at keep; rw [keep] at ev
    have coef_bound : ‖2*coef (real v) j‖≤(45/4)*cap j*Real.sqrt d/L := by
      rw [norm_mul,Complex.norm_ofNat]
      apply (mul_le_mul_of_nonneg_left ev (by norm_num : (0:ℝ)≤2)).trans
      have simp' : 2*(1/(4*L)+2*((5/3)/L))*((31/20)*cap j*Real.sqrt d)=
          ((1333/120)*cap j*Real.sqrt d)/L := by field_simp; ring
      rw [←mul_assoc,simp']
      apply div_le_div_of_nonneg_right _ lp.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (1333/120:ℝ)≤45/4) cap0.le) rootp.le
    have s := pow_le_pow_left₀ (norm_nonneg _) coef_bound 2
    rw [show ‖2*coef (real v) j‖^2=(-a) j^2+(u-b) j^2 from CircleFourier.squared (by simpa using mem) (by omega) c0.1 c0.2.1] at s
    exact s
  let K := (45/4:ℝ)^2*d/L^2
  have kp : 0≤K := by dsimp [K]; positivity
  have each (j : ℕ) (hj : j∈DeficitEnergy.modes N) :
      weight j*((-a) j^2+(u-b) j^2)≤K*(weight j*cap j^2) := by
    have jr : 3≤(j:ℝ) := by exact_mod_cast (mem_filter.mp hj).2.1
    have w : 0≤weight j := div_nonneg (by norm_num) (by nlinarith only [jr,sq_nonneg ((j:ℝ)-3)])
    apply (mul_le_mul_of_nonneg_left (bound j hj) w).trans_eq
    dsimp only [K]; rw [div_pow,mul_pow,Real.sq_sqrt dp.le]; ring
  have s := Finset.sum_le_sum each
  rw [←score_modes c0,←Finset.mul_sum] at s
  have ct : (∑ j ∈ DeficitEnergy.modes N, weight j*cap j^2)≤3*L := (GlobalDeficit.total hi).trans (by dsimp [L]; linarith)
  have max := (SymmetricOptimizer.compare su fu mu fq mq).2
  have ene : score N (-a) (u-b)=score N a (u-b) := by simp [score]
  rw [←ene] at max
  have end' : 2*d≤K*(3*L) := max.trans (s.trans (mul_le_mul_of_nonneg_left ct kp))
  have e : K*(3*L)=3*(45/4:ℝ)^2*d/L := by dsimp [K]; field_simp
  rw [e,le_div_iff₀ lp] at end'
  nlinarith only [end',mul_le_mul_of_nonneg_left L192 dp.le,dp]

theorem phase {N : ℕ} (high : 1143≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (max : Maximal N a b) : Phased N a b := by
  let m := (N+3)/6
  have large : 192≤m+1 := by dsimp [m]; omega
  have lo : 6*m-3≤N := by dsimp [m]; omega
  have hi : N≤6*m+2 := by dsimp [m]; omega
  obtain ⟨u,ou,su,fu,mu⟩ := exists_oriented N
  obtain ⟨φ,oa,ob,fq,mq⟩ := GlobalDeficit.orientation ball max
  have z := zero_loss large lo hi su fu ou mu fq mq oa ob
  obtain ⟨ψ,eq⟩ := GlobalComparison.phase_of_zero (by omega : 105≤N) fu su ou mu fq z
  refine ⟨φ+ψ,fun j hj => ?_⟩
  have h := eq j hj
  simp only [FourierBall.sine,FourierBall.cosine] at h
  rw [mul_add,Real.cos_add,Real.sin_add]; linarith only [h]

/-- Every area-minimizing body in the original problem has reflection
symmetry at each Fourier cutoff 1143 and above. -/
theorem symmetry {N : ℕ} (high : 1143≤N) {w : ℝ} {K : Set (ℝ × ℝ)} (hw : 0<w)
    (hK : Admissible w N K) (min : ∀ L, Admissible w N L → volume K≤volume L) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ t, supportAt K o (φ+t)=
      ∑ j ∈ range (N+1), c j*Real.cos (j*t) :=
  SmallDegrees.symmetry_from_normalized (fun _ _ _ hf hm => phase high hf hm) hw hK min

end
end MO136061.LargeDegree

end

section

/-! Squared Fourier residual estimates, retaining the orthogonality in a pair of unit characters. -/

open Finset Complex Polynomial MO136061.RealBand MO136061.CircleFourier MO136061.FourierResidual
open MO136061.Correlation MO136061.GlobalFactor MO136061.WeightedRule MO136061.BandNorm
open MO136061.Normalized MO136061.DeficitModes
namespace MO136061.ResidualSquares
noncomputable section

theorem character_unit (j : ℤ) (t : ℝ) : ‖ch j t‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem unit_pair (z w : ℂ) (a : ℝ) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ‖z-(a:ℂ)*w‖^2=a*‖z-w‖^2+(1-a)^2 := by
  have z1 := congrArg (fun x : ℝ => x^2) hz
  have w1 := congrArg (fun x : ℝ => x^2) hw
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero,one_pow] at z1 w1 ⊢
  linear_combination (1-a)*z1+(a^2-a)*w1

theorem pair_square (r : ℤ) (k : ℕ) {a : ℝ} (non : 0≤a) (le : a≤1) (t : ℝ) :
    ‖pair r k a t‖^2≤(2*(k:ℝ))^2*y t+(1-a)^2 ∧ ‖pair r k a t‖≤1+a := by
  let z := ch (-(6*(k:ℤ)+r)) t
  let w := ch (-r) t
  have eq : z-w=(ch (-(6*(k:ℤ))) t-1)*w := by dsimp [z,w]; rw [neg_add,←ch_mul]; ring
  have near := pow_le_pow_left₀ (norm_nonneg _) (drift k t) 2
  have nd : ‖z-w‖^2≤(2*(k:ℝ))^2*y t := by simpa [eq,norm_mul,w,character_unit,mul_pow,sq_abs,y] using near
  change ‖z-(a:ℂ)*w‖^2≤_ ∧ ‖z-(a:ℂ)*w‖≤_
  constructor
  · rw [unit_pair _ _ _ (character_unit ..) (character_unit ..)]
    exact add_le_add ((mul_le_of_le_one_left (sq_nonneg _) le).trans nd) le_rfl
  · apply (norm_sub_le ..).trans
    simp [z,w,character_unit,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg non]

theorem third_short (k : ℕ) (t : ℝ) : ‖third k t‖≤2 := by
  apply (norm_sub_le ..).trans
  rw [character_unit,Complex.norm_real,Real.norm_eq_abs]; linarith only [abs_le.mpr ⟨Real.neg_one_le_cos (3*t),Real.cos_le_one (3*t)⟩]

theorem kernel_budget {m : ℕ} {b : ℕ → ℝ} (one : (∑ i ∈ range (m+1),b i)=1)
    (bounds : ∀ i≤m,67/125≤b i*((m:ℝ)+1) ∧ b i*((m:ℝ)+1)≤161/100) :
    norm2 m b*((m:ℝ)+1) ≤ 129/100 := by
  let L := (m:ℝ)+1
  have lp : 0<L := by dsimp [L]; positivity
  have each (i : ℕ) (hi : i∈range (m+1)) :
      (b i*L)^2≤(67/125+161/100)*(b i*L)-(67/125)*(161/100) := by
    obtain ⟨low,high⟩ := bounds i (by simpa using hi)
    change 67/125≤b i*L at low; change b i*L≤161/100 at high
    nlinarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]
  have sum := Finset.sum_le_sum each
  simp only [mul_pow,←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum,one,one_mul,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at sum
  change norm2 m b*L≤129/100
  apply le_of_mul_le_mul_right (a:=L) _ lp
  change (∑ i ∈ range (m+1),b i^2)*L*L≤_
  change _≤(67/125+161/100)*L-L*(67/125)*(161/100) at sum
  nlinarith only [sum,lp]

def corrCap (L j : ℕ) : ℚ := if j%6=3 then 0 else min 1 ((34/10)*((j+1)/6:ℕ)/(L:ℚ))
def amount (L j : ℕ) : ℚ := min (((((j+1)/3:ℕ):ℚ))^2+(corrCap L j*(L:ℚ)/(156/100))^2)
    (4*((L:ℚ)/(156/100))^2)

theorem select_test {m N j : ℕ} (hn : 3≤N) (odd : Odd j) {A B b : ℕ → ℝ} (ctr : Centered N A B) (ori : A 3=0)
    (sym : symmetric m b) (one : (∑ i ∈ range (m+1), b i)=1)
    (est : ∀ k,0≤alpha m b k ∧ 0≤delta m b k ∧ delta m b k*((m:ℝ)+1)≤(34/10)*k) (c d : ℝ) :
    ∃ R : ℝ → ℂ,Continuous R ∧
      (∀ t,‖R t‖^2≤cap j^2*y t+(corrCap (m+1) j:ℝ)^2 ∧ ‖R t‖≤2) ∧
      test (KernelFourier.H m b c d) R=0 ∧
      test (Geometry.wave N A B) R=coef (real (Geometry.wave N A B)) j := by
  obtain ⟨_,ofodd⟩ := odd
  by_cases h : j%6=3
  · let k := j/6
    have idx : j=6*k+3 := by dsimp [k]; omega
    have cap' : cap j=2*(k:ℝ)+1 := by unfold cap; exact_mod_cast (show (j+1)/3=2*k+1 by omega)
    refine ⟨third k,continuous_third _,?_,kill_third sym c d k,?_⟩
    · intro t; refine ⟨?_,third_short k t⟩
      simpa [cap',corrCap,h,y,mul_pow,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (third_bound k t) 2
    · simpa only [idx,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using recover_third hn ctr ori k
  · let k := (j+1)/6
    let r : ℤ := if j=6*k+1 then 1 else -1
    have rep : j=6*k+1 ∨ j+1=6*k := by dsimp [k]; omega
    have hr : r=1 ∨ r= -1 := by dsimp [r]; split_ifs <;> simp
    have idx : (j:ℤ)=6*k+r := by dsimp [r]; split_ifs <;> omega
    have cap' : cap j=2*(k:ℝ) := by unfold cap; exact_mod_cast (show (j+1)/3=2*k by omega)
    obtain ⟨ap,dp,tv⟩ := est k
    have al : alpha m b k≤1 := sub_nonneg.mp dp
    have bound : delta m b k≤(corrCap (m+1) j:ℝ) := by
      simp [corrCap,h]; exact ⟨by unfold delta; linarith only [ap],(le_div_iff₀ (by positivity)).mpr tv⟩
    refine ⟨pair r k (alpha m b k),continuous_pair ..,?_,kill_pair sym one c d k r hr,?_⟩
    · intro t; obtain ⟨e,l⟩ := pair_square r k ap al t
      exact ⟨by rw [cap']; exact e.trans (add_le_add le_rfl (pow_le_pow_left₀ dp bound 2)),by linarith only [l,al]⟩
    · rw [idx]; exact recover_pair (by omega) ctr r hr k _

end
end MO136061.ResidualSquares

end

section

/-! Squared Fourier tests retaining the lower and upper estimates of the shift loss. -/

open Finset Complex MO136061.RealBand MO136061.CircleFourier MO136061.FourierResidual
open MO136061.Correlation MO136061.GlobalFactor MO136061.WeightedRule MO136061.BandNorm
open MO136061.Normalized MO136061.DeficitModes MO136061.ResidualSquares
namespace MO136061.BridgeSquares
noncomputable section

def lower (L j : ℕ) : ℚ := if j%6=3 then 0 else (7/10)*((j+1)/6:ℕ)/(L:ℚ)
def upper (L j : ℕ) : ℚ := if j%6=3 then 0 else min 1 ((179/100)*((j+1)/6:ℕ)/(L:ℚ))
def amount (L j : ℕ) : ℚ := min ((1-lower L j)*((((j+1)/3:ℕ):ℚ))^2+(upper L j*((L:ℚ)/(156/100)))^2)
  (((2-lower L j)*((L:ℚ)/(156/100)))^2)

theorem square (r : ℤ) (k : ℕ) {a : ℝ} (positive : 0≤a) (t : ℝ) :
    ‖pair r k a t‖^2≤a*(2*(k:ℝ))^2*y t+(1-a)^2 := by
  let z := ch (-(6*(k:ℤ)+r)) t
  let w := ch (-r) t
  have eq : z-w=(ch (-(6*(k:ℤ))) t-1)*w := by dsimp [z,w]; rw [neg_add,←ch_mul]; ring
  have n := pow_le_pow_left₀ (norm_nonneg _) (drift k t) 2
  have nd : ‖z-w‖^2≤(2*(k:ℝ))^2*y t := by simpa [eq,norm_mul,w,character_unit,mul_pow,sq_abs,y] using n
  change ‖z-(a:ℂ)*w‖^2≤_
  rw [unit_pair _ _ _ (character_unit ..) (character_unit ..)]
  exact add_le_add ((mul_le_mul_of_nonneg_left nd positive).trans_eq (mul_assoc ..).symm) le_rfl

theorem select_test {m N j : ℕ} (hn : 3≤N) (lim : j≤6*m+2) (odd : Odd j) {A B b : ℕ → ℝ} (ctr : Centered N A B) (ori : A 3=0)
    (sym : symmetric m b) (one : (∑ i ∈ range (m+1), b i)=1)
    (est : ∀ k,0≤alpha m b k ∧ 0≤delta m b k ∧ delta m b k*((m:ℝ)+1)≤(179/100)*k)
    (edge : ∀ k≤m+1,(7/10)*(k:ℝ)≤delta m b k*((m:ℝ)+1)) (c d : ℝ) :
    ∃ R : ℝ → ℂ,Continuous R ∧
      (∀ t,‖R t‖^2≤(1-(lower (m+1) j:ℝ))*cap j^2*y t+(upper (m+1) j:ℝ)^2 ∧ ‖R t‖≤2-(lower (m+1) j:ℝ)) ∧
      test (KernelFourier.H m b c d) R=0 ∧
      test (Geometry.wave N A B) R=coef (real (Geometry.wave N A B)) j := by
  obtain ⟨_,ofodd⟩ := odd
  by_cases h : j%6=3
  · let k := j/6
    have idx : j=6*k+3 := by dsimp [k]; omega
    have cap' : cap j=2*(k:ℝ)+1 := by unfold cap; exact_mod_cast (show (j+1)/3=2*k+1 by omega)
    refine ⟨third k,continuous_third _,?_,kill_third sym c d k,?_⟩
    · intro t; refine ⟨?_,by simpa [lower,h] using third_short k t⟩
      simpa [cap',lower,upper,h,y,mul_pow,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (third_bound k t) 2
    · simpa only [idx,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using recover_third hn ctr ori k
  · let k := (j+1)/6
    let r : ℤ := if j=6*k+1 then 1 else -1
    have rep : j=6*k+1 ∨ j+1=6*k := by dsimp [k]; omega
    have hr : r=1 ∨ r= -1 := by dsimp [r]; split_ifs <;> simp
    have idx : (j:ℤ)=6*k+r := by dsimp [r]; split_ifs <;> omega
    have cap' : cap j=2*(k:ℝ) := by unfold cap; exact_mod_cast (show (j+1)/3=2*k by omega)
    obtain ⟨ap,dp,tv⟩ := est k
    have al : alpha m b k≤1 := sub_nonneg.mp dp
    have bound : delta m b k≤(upper (m+1) j:ℝ) := by
      simp [upper,h]; exact ⟨by unfold delta; linarith only [ap],(le_div_iff₀ (by positivity)).mpr tv⟩
    have low : (lower (m+1) j:ℝ)≤delta m b k := by
      simp only [lower,if_neg h,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Nat.cast_succ]
      push_cast
      exact (div_le_iff₀ (by positivity)).mpr (edge k (by dsimp [k]; omega))
    have alow : alpha m b k≤1-(lower (m+1) j:ℝ) := by unfold delta at low; linarith only [low]
    refine ⟨pair r k (alpha m b k),continuous_pair ..,?_,kill_pair sym one c d k r hr,?_⟩
    · intro t
      obtain ⟨_,short⟩ := ResidualSquares.pair_square r k ap al t
      have a := square r k ap t
      have c := mul_le_mul_of_nonneg_right alow (mul_nonneg (sq_nonneg (2*(k:ℝ))) (sq_nonneg (Real.sin (3*t))))
      rw [cap']; refine ⟨a.trans (add_le_add (by dsimp [y] at *; linarith only [c]) (pow_le_pow_left₀ dp bound 2)),?_⟩
      linarith only [short,alow]
    · rw [idx]; exact recover_pair (by omega) ctr r hr k _

end
end MO136061.BridgeSquares

end

section

/-! The finite sums for the squared character comparison, with upward rational rounding. -/

open Finset MO136061.ResidualSquares MO136061.Normalized MO136061.DeficitModes
namespace MO136061.ResidualBudget
noncomputable section

def shift (L j : ℕ) : ℚ := if j%6=3 then 0 else min (L:ℚ) ((34/10)*((j+1)/6:ℕ))
def squareBound (L j : ℕ) : ℚ := min (((((j+1)/3:ℕ):ℚ))^2+(shift L j/(156/100))^2)
    (4*((L:ℚ)/(156/100))^2)
def sumBound (L : ℕ) : ℚ := ∑ j ∈ DeficitEnergy.modes (6*(L-1)+2),w j*squareBound L j

theorem shift_eq {L : ℕ} (pos : 0<L) (j : ℕ) : corrCap L j*(L:ℚ)=shift L j := by
  have lp : (0:ℚ)<L := by exact_mod_cast pos
  by_cases e : j%6=3
  · simp [corrCap,shift,e]
  · simp only [corrCap,shift,if_neg e]
    rw [min_mul_of_nonneg _ _ lp.le,one_mul,div_mul_cancel₀ _ lp.ne']

theorem equal {L : ℕ} (pos : 0<L) (j : ℕ) : amount L j=squareBound L j := by simp only [amount,squareBound,shift_eq pos]

theorem positive {L j : ℕ} (lp : 0<L) (j3 : 3≤j) : 0<squareBound L j := by
  have h : 0<((j+1)/3:ℕ) := by omega
  unfold squareBound; apply lt_min <;> positivity

theorem monotone {L K : ℕ} (h : L≤K) (j : ℕ) : squareBound L j≤squareBound K j := by
  have le : (L:ℚ)≤K := by exact_mod_cast h
  have a : 0≤shift L j := by unfold shift; split_ifs <;> positivity
  have b : shift L j≤shift K j := by unfold shift; split_ifs <;> first | exact le_rfl | exact min_le_min le le_rfl
  unfold squareBound
  apply min_le_min
  · exact add_le_add le_rfl (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right b (by norm_num)) 2)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right le (by norm_num)) 2) (by norm_num)

theorem grow {L K N : ℕ} (h : L≤K) (lo : 0<L) (hn : N≤6*(L-1)+2) :
    (∑ j ∈ DeficitEnergy.modes N,weight j*(squareBound L j:ℝ)) ≤ (sumBound K:ℝ) := by
  have wp (j : ℕ) (j3 : 3≤j) : 0≤weight j := by
    have t : 3≤(j:ℝ) := by exact_mod_cast j3
    unfold weight; exact div_nonneg (by norm_num) (by nlinarith only [t,sq_nonneg ((j:ℝ)-3)])
  have sub : DeficitEnergy.modes N ⊆ DeficitEnergy.modes (6*(K-1)+2) := by
    intro j hj; obtain ⟨mem,l,o⟩ := mem_filter.mp hj; have := mem_range.mp mem
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),l,o⟩
  have cast (j : ℕ) : (w j:ℝ)=weight j := by simp [w,weight]
  simp only [sumBound,Rat.cast_sum,Rat.cast_mul,cast]
  refine (Finset.sum_le_sum (s:=DeficitEnergy.modes N) (fun j hj =>
    mul_le_mul_of_nonneg_left (show (squareBound L j:ℝ)≤(squareBound K j:ℝ) by exact_mod_cast monotone h j)
      (wp j (mem_filter.mp hj).2.1))).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg sub; intro j hj _
  have j3 := (mem_filter.mp hj).2.1
  exact mul_nonneg (wp j j3) (by exact_mod_cast (positive (by omega : 0<K) j3).le)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem checks :
  49*(25/48)*sumBound 42<2*(42:ℚ)^2 ∧
  49*(25/48)*sumBound 44<2*(43:ℚ)^2 ∧
  49*(25/48)*sumBound 49<2*(45:ℚ)^2 ∧
  49*(25/48)*sumBound 60<2*(50:ℚ)^2 ∧
  49*(25/48)*sumBound 89<2*(61:ℚ)^2 ∧
  49*(25/48)*sumBound 191<2*(90:ℚ)^2 := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem total {m N : ℕ} (low : 42≤m+1) (high : m+1≤191) (hn : N≤6*m+2) :
    49*(25/48)*(∑ j ∈ DeficitEnergy.modes N,weight j*(squareBound (m+1) j:ℝ))<2*((m:ℝ)+1)^2 := by
  obtain ⟨a,b,c,d,e,f⟩ := checks
  have interval (i k : ℕ) (il : i≤m+1) (kl : m+1≤k) (check : 49*(25/48)*sumBound k<2*(i:ℚ)^2) :
      49*(25/48)*(∑ j ∈ DeficitEnergy.modes N,weight j*(squareBound (m+1) j:ℝ))<2*((m:ℝ)+1)^2 := by
    have cast : ((49*(25/48)*sumBound k:ℚ):ℝ)<((2*(i:ℚ)^2:ℚ):ℝ) := Rat.cast_lt.mpr check
    push_cast at cast
    have h : (i:ℝ)≤(m:ℝ)+1 := by exact_mod_cast il
    exact (mul_le_mul_of_nonneg_left (grow kl (Nat.zero_lt_succ _) (by simpa using hn)) (by norm_num : (0:ℝ)≤49*(25/48))).trans_lt
      (cast.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) (by norm_num)))
  by_cases le42 : m+1≤42
  · exact interval 42 42 (by omega) le42 a
  by_cases le44 : m+1≤44
  · exact interval 43 44 (by omega) le44 b
  by_cases le49 : m+1≤49
  · exact interval 45 49 (by omega) le49 c
  by_cases le60 : m+1≤60
  · exact interval 50 60 (by omega) le60 d
  by_cases le89 : m+1≤89
  · exact interval 61 89 (by omega) le89 e
  exact interval 90 191 (by omega) high f

end
end MO136061.ResidualBudget

end

section

/-! Exact finite energy budgets using the two-sided lag estimates. -/

open Finset MO136061.BridgeSquares MO136061.Normalized MO136061.DeficitModes
namespace MO136061.BridgeBudget
noncomputable section

theorem lower_range {m j : ℕ} (hj : j≤6*m+2) :
    0≤lower (m+1) j ∧ lower (m+1) j≤7/10 := by
  unfold lower; split_ifs with h
  · norm_num
  · have lp : (0:ℚ)<((m+1:ℕ):ℚ) := by positivity
    have k : ((j+1)/6:ℕ)≤m+1 := by omega
    constructor
    · positivity
    · rw [div_le_iff₀ lp]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast k) (by norm_num)

theorem positive {m j : ℕ} (hj : j≤6*m+2) (h3 : 3≤j) : 0<amount (m+1) j := by
  have l := (lower_range hj).2
  have c : 0<((j+1)/3:ℕ) := by omega
  unfold amount
  apply lt_min
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [l]) (sq_pos_of_pos (by exact_mod_cast c))) (sq_nonneg _)
  · exact sq_pos_of_pos (mul_pos (by linarith only [l]) (by positivity))

def sumBound (m : ℕ) := ∑ j ∈ DeficitEnergy.modes (6*m+2),ResidualBudget.w j*amount (m+1) j
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem check (m : ℕ) (low : 18≤m) (high : m≤40) :
    (612/100)^2*(250/533)*sumBound m<2*((m:ℚ)+1)^2 := by interval_cases m <;> decide +kernel

theorem total {m N : ℕ} (low : 18≤m) (high : m≤40) (hn : N≤6*m+2) :
    (612/100)^2*(250/533)*(∑ j ∈ DeficitEnergy.modes N,weight j*(amount (m+1) j:ℝ))<2*((m:ℝ)+1)^2 := by
  have a := check m low high
  have c : (((612/100)^2*(250/533)*sumBound m:ℚ):ℝ)<((2*((m:ℚ)+1)^2:ℚ):ℝ) := Rat.cast_lt.mpr a
  push_cast at c
  apply lt_of_le_of_lt _ c
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have w (j : ℕ) : (ResidualBudget.w j:ℝ)=weight j := by simp [ResidualBudget.w,weight]
  simp only [sumBound,Rat.cast_sum,Rat.cast_mul,w]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  · intro j hj _
    obtain ⟨mem,j3,_⟩ := mem_filter.mp hj
    have jle := mem_range.mp mem
    have jr : 3≤(j:ℝ) := by exact_mod_cast j3
    apply mul_nonneg (div_nonneg (by norm_num) (by nlinarith only [jr,sq_nonneg ((j:ℝ)-3)]))
    exact_mod_cast (positive (by omega : j≤6*m+2) j3).le

end
end MO136061.BridgeBudget

end

section

/-! Unconditional geometric reflection symmetry from the forty-second contact block onward. -/

open Set Finset Complex Polynomial MeasureTheory MO136061.Geometry MO136061.Normalized MO136061.RealBand
open MO136061.GlobalFactor MO136061.SymmetricOptimizer MO136061.BandNorm MO136061.WeightedRule
open MO136061.CircleFourier MO136061.FourierResidual MO136061.Correlation MO136061.ResidualSquares MO136061.ResidualBudget
open MO136061.DeficitModes (cap)
open OMA.S_mo_136061
namespace MO136061.TrimmedDegree
noncomputable section

theorem residual_integral {L j : ℕ} (lp : 0<L) (g R : ℝ → ℂ) (cg : Continuous g) (cr : Continuous R)
    (pt : ∀ t,‖R t‖^2≤cap j^2*y t+(corrCap L j:ℝ)^2 ∧ ‖R t‖≤2)
    {V : ℝ} (vp : 0≤V) (xu : mass (fun t => y t*‖g t‖^2)≤V)
    (gu : mass (fun t => ‖g t‖^2)≤((L:ℝ)/(156/100))^2*V) :
    mass (fun t => (‖g t‖*‖R t‖)^2)≤(squareBound L j:ℝ)*V := by
  let X := fun t => ‖g t‖^2
  let δ := (corrCap L j:ℝ)
  let ell := (L:ℝ)/(156/100)
  let T := mass (fun t => (‖g t‖*‖R t‖)^2)
  have cx : Continuous X := cg.norm.pow 2
  have cy' : Continuous y := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  have ce := (cg.norm.mul cr.norm).pow 2
  have first : T≤(cap j^2+(δ*ell)^2)*V := by
    have e (t : ℝ) : (‖g t‖*‖R t‖)^2≤cap j^2*(y t*X t)+δ^2*X t := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (pt t).1 (sq_nonneg ‖g t‖)).trans_eq (by dsimp [X,δ]; ring)
    have a := PositiveComparison.monotone (g:=fun t => cap j^2*(y t*X t)+δ^2*X t) ce ((continuous_const.mul (cy'.mul cx)).add (continuous_const.mul cx)) e
    rw [KernelRows.mass_linear _ _ (fun t => y t*X t) X (cy'.mul cx) cx] at a
    change mass (fun t => y t*X t)≤V at xu
    change mass X≤ell^2*V at gu
    exact (a.trans (add_le_add (mul_le_mul_of_nonneg_left xu (sq_nonneg _)) (mul_le_mul_of_nonneg_left gu (sq_nonneg _)))).trans_eq (by ring)
  have upper : T≤4*ell^2*V := by
    have e (t : ℝ) : (‖g t‖*‖R t‖)^2≤4*X t := by
      rw [mul_pow]; have u := pow_le_pow_left₀ (norm_nonneg _) (pt t).2 2
      nlinarith only [mul_le_mul_of_nonneg_left u (sq_nonneg ‖g t‖)]
    have a := PositiveComparison.monotone (g:=fun t => 4*X t) ce (continuous_const.mul cx) e
    rw [PositiveComparison.constant 4 X] at a
    exact (a.trans (mul_le_mul_of_nonneg_left gu (by norm_num))).trans_eq (by dsimp [ell]; ring)
  rw [←equal lp j,amount]
  push_cast
  rw [min_mul_of_nonneg _ _ vp]
  apply le_min _ upper
  have id : δ*ell=(corrCap L j:ℝ)*(L:ℝ)/(156/100) := by dsimp only [δ,ell]; ring
  rw [id] at first; exact first

theorem zero_loss {m N : ℕ} (large : 42≤m+1) (limit : m+1≤191) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {u a b : ℕ → ℝ} (su : select N u=u) (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (fq : Ball N a b) (mq : Maximal N a b) (oa : a 3=0) (ob : 0≤b 3) : loss N u b=0 := by
  let L := (m:ℝ)+1
  let d := loss N u b
  let v := Geometry.wave N (-a) (u-b)
  have L42 : (42:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have lp : 0<L := by linarith only [L42]
  have big : 19≤m+1 := by omega
  have hm : 1≤m := by omega
  have hn : 3≤N := by omega
  have center := LargeDegree.difference fq fu
  have loss := GlobalDeficit.loss_bound big lo hi su fu ou mu fq mq oa ob
  by_contra z
  have dp : 0<d := lt_of_le_of_ne loss.1 (Ne.symm z)
  obtain ⟨β,lam,P,B,c,h,sym,one,bounds,rows,pd,bd,norm,split,weighted⟩ := SharpKernel.decompose big lo hi su fu ou mu fq
  let f := KernelFourier.F m β
  let g := band (3*m-1) B
  let p := band 2 P
  let x := fun t : ℝ => Real.sin (3*t)
  have cx : Continuous x := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have cf : Continuous f := by change Continuous (fun t => ∑ i ∈ range (m+1), β i*Real.cos ((freq m i:ℝ)*(3*t))); fun_prop
  have cg : Continuous g := continuous_band _ _
  have cp : Continuous p := continuous_band _ _
  let U := mass (fun t => y t*‖g t‖^2)
  let T := mass (fun t => ‖g t‖^2)
  let V := (25/48:ℝ)*d
  have vp : 0<V := mul_pos (by norm_num) dp
  have upper : U≤V := by
    have e : 2*U=(∫ t in 0..2*Real.pi,y t*‖band (3*m-1) B t‖^2)/Real.pi := by dsimp [U,mass,g]; ring
    change _≤d/(96/100) at weighted; dsimp [V]; linarith only [e,weighted]
  have un : 0≤T := div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)) (by positivity)
  have bound_T : T≤(((m+1:ℕ):ℝ)/(156/100))^2*V := by
    have pin := BandDifferences.poincare hm bd
    change Real.sin (ReferenceScore.halfstep m)^2*T≤U at pin
    have sl := (DiscreteComparison.sine_lower big).le
    change (156/100)/L≤_ at sl
    have zp : 0≤(156/100)/L := by positivity
    have q := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zp sl 2) un).trans (pin.trans upper)
    apply le_of_mul_le_mul_left (a:=((156/100)/L)^2) _ (sq_pos_of_pos (by positivity))
    apply q.trans_eq; change V=_; dsimp [L]; push_cast; field_simp
  have tight : U≤((51/100)/L)^2 := by
    have bounded : d*L^3≤6*(185/100:ℝ)^2 := loss.2
    have cmp := mul_le_mul_of_nonneg_right L42 (mul_nonneg dp.le (sq_nonneg L))
    apply upper.trans; rw [div_pow,le_div_iff₀ (sq_pos_of_pos lp)]; dsimp [V]
    nlinarith only [bounded,cmp]
  have xnorm : mass (fun t => (|x t| * ‖g t‖)^2)≤((51/100)/L)^2 := by simp only [mul_pow,sq_abs]; exact tight
  have znorm : mass (fun t => (|f t| * ‖p t‖)^2)≤((149/100)/L)^2 := by
    rw [SeparatedNorm.product sym pd,norm]
    have k : norm2 m β*L≤129/100 := kernel_budget one bounds
    change norm2 m β*((172/100)/L)≤_
    apply le_of_mul_le_mul_right (a:=L^2) _ (sq_pos_of_pos lp)
    have ea : norm2 m β*((172/100)/L)*L^2=(172/100)*(norm2 m β*L) := by field_simp
    have eb : ((149/100)/L)^2*L^2=(149/100)^2 := by field_simp
    rw [ea,eb]; linarith only [k]
  have cH : Continuous (KernelFourier.H m β c h) := by
    change Continuous (fun t => f t^2*(c*Real.cos t+h*Real.sin t))
    exact (cf.pow 2).mul ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin))
  have coeff (j : ℕ) (hj : j∈DeficitEnergy.modes N) :
      (-a) j^2+(u-b) j^2≤(7/L)^2*((squareBound (m+1) j:ℝ)*V) := by
    obtain ⟨mem,j3,odd⟩ := mem_filter.mp hj
    obtain ⟨R,cr,pt,kill,keep⟩ := select_test hn odd center (by simp [oa]) sym one
      (Correlation.quantitative big lo hi su fu ou mu one bounds rows) c h
    have weightp : 0<(squareBound (m+1) j:ℝ) := by exact_mod_cast ResidualBudget.positive (Nat.zero_lt_succ _) j3
    let Y := Real.sqrt ((squareBound (m+1) j:ℝ)*V)
    have yp : 0<Y := Real.sqrt_pos.mpr (mul_pos weightp vp)
    have sq : Y^2=(squareBound (m+1) j:ℝ)*V := Real.sq_sqrt (mul_nonneg weightp.le vp.le)
    have yb := residual_integral (Nat.zero_lt_succ m) g R cg cr pt vp.le upper bound_T
    rw [←sq] at yb
    have q := PositiveComparison.contribution v (KernelFourier.H m β c h) f x p g R (FourierDeficit.continuous_wave _ _ _)
      cH cf cx cp cg cr split kill (by positivity : 0<(51/100)/L) (by positivity : 0<(149/100)/L) yp xnorm znorm yb
    change test v R=_ at keep
    rw [keep] at q
    have adjusted : ‖2*coef (real v) j‖≤(7/L)*Y := by
      rw [norm_mul,Complex.norm_ofNat]
      apply (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ)≤2)).trans
      have id : 2*(((51/100)/L+2*((149/100)/L))*Y)=((349/50)/L)*Y := by field_simp; ring
      rw [id]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num : (349/50:ℝ)≤7) lp.le) yp.le
    have s := pow_le_pow_left₀ (norm_nonneg _) adjusted 2
    rw [show ‖2*coef (real v) j‖^2=(-a) j^2+(u-b) j^2 from CircleFourier.squared (by simpa using mem) (by omega) center.1 center.2.1,mul_pow,sq] at s
    exact s
  let K := (7/L)^2*V
  have kp : 0≤K := mul_nonneg (sq_nonneg _) vp.le
  have each (j : ℕ) (hj : j∈DeficitEnergy.modes N) :
      weight j*((-a) j^2+(u-b) j^2)≤K*(weight j*(squareBound (m+1) j:ℝ)) := by
    have jr : 3≤(j:ℝ) := by exact_mod_cast (mem_filter.mp hj).2.1
    have w : 0≤weight j := div_nonneg (by norm_num) (by nlinarith only [jr,sq_nonneg ((j:ℝ)-3)])
    exact (mul_le_mul_of_nonneg_left (coeff j hj) w).trans_eq (by dsimp [K]; ring)
  have s := Finset.sum_le_sum each
  rw [←LargeDegree.score_modes center,←Finset.mul_sum] at s
  have max := (SymmetricOptimizer.compare su fu mu fq mq).2
  rw [←show score N (-a) (u-b)=score N a (u-b) by simp [score]] at max
  let S := ∑ j ∈ DeficitEnergy.modes N,weight j*(squareBound (m+1) j:ℝ)
  have le : 2*d≤K*S := max.trans s
  have e : K*S*L^2=d*((49*(25/48))*S) := by dsimp only [K,V]; field_simp; ring
  have u := mul_le_mul_of_nonneg_right le (sq_nonneg L)
  rw [e] at u
  have q : 49*(25/48)*S<2*L^2 := ResidualBudget.total large limit hi
  nlinarith only [u,mul_lt_mul_of_pos_left q dp]

theorem phase {N : ℕ} (high : 243≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (max : Maximal N a b) : Phased N a b := by
  by_cases big : 1143≤N
  · exact LargeDegree.phase big ball max
  let m := (N+3)/6
  have large : 42≤m+1 := by dsimp [m]; omega
  have limit : m+1≤191 := by dsimp [m]; omega
  have lo : 6*m-3≤N := by dsimp [m]; omega
  have hi : N≤6*m+2 := by dsimp [m]; omega
  obtain ⟨u,ou,su,fu,mu⟩ := exists_oriented N
  obtain ⟨φ,oa,ob,fq,mq⟩ := GlobalDeficit.orientation ball max
  have z := zero_loss large limit lo hi su fu ou mu fq mq oa ob
  obtain ⟨ψ,eq⟩ := GlobalComparison.phase_of_zero (by omega : 105≤N) fu su ou mu fq z
  refine ⟨φ+ψ,fun j hj => ?_⟩
  have h := eq j hj; simp only [FourierBall.sine,FourierBall.cosine] at h
  rw [mul_add,Real.cos_add,Real.sin_add]; linarith only [h]

/-- Exact symmetry of every area minimizer from degree 243 onward. -/
theorem symmetry {N : ℕ} (high : 243≤N) {w : ℝ} {K : Set (ℝ × ℝ)} (hw : 0<w)
    (hK : Admissible w N K) (min : ∀ L, Admissible w N L → volume K≤volume L) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ t,supportAt K o (φ+t)=
      ∑ j ∈ range (N+1),c j*Real.cos (j*t) :=
  SmallDegrees.symmetry_from_normalized (fun _ _ _ hf hm => phase high hf hm) hw hK min

end
end MO136061.TrimmedDegree

end

section

/-! The remaining large cutoffs, using certified potential and Fourier coefficient estimates. -/

open Set Finset Complex Polynomial MeasureTheory MO136061.Geometry MO136061.Normalized MO136061.RealBand
open MO136061.GlobalFactor MO136061.SymmetricOptimizer MO136061.BandNorm MO136061.WeightedRule
open MO136061.CircleFourier MO136061.FourierResidual MO136061.Correlation MO136061.BridgeSquares
open MO136061.DeficitModes (cap)
open OMA.S_mo_136061
namespace MO136061.BridgeDegree
noncomputable section

theorem residual_integral {m j : ℕ} (jl : j≤6*m+2) (g R : ℝ → ℂ) (cg : Continuous g) (cr : Continuous R)
    (pt : ∀ t,‖R t‖^2≤(1-(lower (m+1) j:ℝ))*cap j^2*y t+(upper (m+1) j:ℝ)^2 ∧ ‖R t‖≤2-(lower (m+1) j:ℝ))
    {V : ℝ} (vp : 0≤V) (xu : mass (fun t => y t*‖g t‖^2)≤V)
    (gu : mass (fun t => ‖g t‖^2)≤(((m+1:ℕ):ℝ)/(156/100))^2*V) :
    mass (fun t => (‖g t‖*‖R t‖)^2)≤(amount (m+1) j:ℝ)*V := by
  let X := fun t => ‖g t‖^2
  let ell := ((m+1:ℕ):ℝ)/(156/100)
  let u := (upper (m+1) j:ℝ)
  let l := (lower (m+1) j:ℝ)
  let A := (1-l)*cap j^2
  let T := mass (fun t => (‖g t‖*‖R t‖)^2)
  have cx : Continuous X := cg.norm.pow 2
  have cy' : Continuous y := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  have ce := (cg.norm.mul cr.norm).pow 2
  have llim : l≤7/10 := by
    have c : (lower (m+1) j:ℝ)≤((7/10:ℚ):ℝ) := Rat.cast_le.mpr (BridgeBudget.lower_range jl).2
    simpa only [l,Rat.cast_div,Rat.cast_ofNat] using c
  have ap : 0≤A := mul_nonneg (by linarith only [llim]) (sq_nonneg _)
  have first : T≤(A+(u*ell)^2)*V := by
    have e (t : ℝ) : (‖g t‖*‖R t‖)^2≤A*(y t*X t)+u^2*X t := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (pt t).1 (sq_nonneg ‖g t‖)).trans_eq (by dsimp [X,A,l,u]; ring)
    have h := PositiveComparison.monotone (g:=fun t => A*(y t*X t)+u^2*X t) ce ((continuous_const.mul (cy'.mul cx)).add (continuous_const.mul cx)) e
    rw [KernelRows.mass_linear _ _ (fun t => y t*X t) X (cy'.mul cx) cx] at h
    change mass (fun t => y t*X t)≤V at xu
    change mass X≤ell^2*V at gu
    exact (h.trans (add_le_add (mul_le_mul_of_nonneg_left xu ap) (mul_le_mul_of_nonneg_left gu (sq_nonneg _)))).trans_eq (by ring)
  have short : T≤((2-l)*ell)^2*V := by
    have e (t : ℝ) : (‖g t‖*‖R t‖)^2≤(2-l)^2*X t := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (pt t).2 2) (sq_nonneg _)).trans_eq (by dsimp [X,l]; ring)
    have h := PositiveComparison.monotone (g:=fun t => (2-l)^2*X t) ce (continuous_const.mul cx) e
    rw [PositiveComparison.constant ((2-l)^2) X] at h
    change mass X≤ell^2*V at gu
    exact (h.trans (mul_le_mul_of_nonneg_left gu (sq_nonneg _))).trans_eq (by ring)
  simp only [amount,Rat.cast_min,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,min_mul_of_nonneg _ _ vp]
  exact le_min first short

theorem zero_loss {m N : ℕ} (large : 19≤m+1) (limit : m≤40) (lo : 6*m-3≤N) (hi : N≤6*m+2)
    {u a b : ℕ → ℝ} (su : select N u=u) (fu : Ball N 0 u) (ou : 0≤u 3)
    (mu : ∀ A B, Ball N A B → score N 0 (select N B)≤score N 0 u)
    (fq : Ball N a b) (mq : Maximal N a b) (oa : a 3=0) (ob : 0≤b 3) : loss N u b=0 := by
  let L := (m:ℝ)+1
  let d := loss N u b
  let v := Geometry.wave N (-a) (u-b)
  have L19 : (19:ℝ)≤L := by dsimp [L]; exact_mod_cast large
  have lp : 0<L := by linarith only [L19]
  have big : 19≤m+1 := by omega
  have hm : 1≤m := by omega
  have hn : 3≤N := by omega
  have center := LargeDegree.difference fq fu
  have loss := GlobalDeficit.loss_bound big lo hi su fu ou mu fq mq oa ob
  by_contra z
  have dp : 0<d := lt_of_le_of_ne loss.1 (Ne.symm z)
  obtain ⟨β,lam,P,B,c,h,sym,one,bounds,rows,pd,bd,norm,split,weighted⟩ := BridgeSplit.decompose big limit lo hi su fu ou mu fq
    (by simpa [BridgeWeights.D] using (GlobalDeficit.sharp big lo hi fu ou mu fq mq oa ob).1)
  let f := KernelFourier.F m β
  let g := band (3*m-1) B
  let p := band 2 P
  let x := fun t : ℝ => Real.sin (3*t)
  have cx : Continuous x := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have cf : Continuous f := by change Continuous (fun t => ∑ i ∈ range (m+1), β i*Real.cos ((freq m i:ℝ)*(3*t))); fun_prop
  have cg : Continuous g := continuous_band _ _
  have cp : Continuous p := continuous_band _ _
  let U := mass (fun t => y t*‖g t‖^2)
  let T := mass (fun t => ‖g t‖^2)
  let V := (250/533:ℝ)*d
  have vp : 0<V := mul_pos (by norm_num) dp
  have upper : U≤V := by
    have e : 2*U=(∫ t in 0..2*Real.pi,y t*‖band (3*m-1) B t‖^2)/Real.pi := by dsimp [U,mass,g]; ring
    change _≤d/(1066/1000) at weighted; dsimp [V]; linarith only [e,weighted]
  have un : 0≤T := div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)) (by positivity)
  have bound_T : T≤(((m+1:ℕ):ℝ)/(156/100))^2*V := by
    have pin := BandDifferences.poincare hm bd
    change Real.sin (ReferenceScore.halfstep m)^2*T≤U at pin
    have sl := (DiscreteComparison.sine_lower big).le
    change (156/100)/L≤_ at sl
    have zp : 0≤(156/100)/L := by positivity
    have q := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zp sl 2) un).trans (pin.trans upper)
    apply le_of_mul_le_mul_left (a:=((156/100)/L)^2) _ (sq_pos_of_pos (by positivity))
    apply q.trans_eq; change V=_; dsimp [L]; push_cast; field_simp
  have tight : U≤((713/1000)/L)^2 := by
    have bounded : d*L^3≤6*(185/100:ℝ)^2 := loss.2
    have cmp := mul_le_mul_of_nonneg_right L19 (mul_nonneg dp.le (sq_nonneg L))
    apply upper.trans; rw [div_pow,le_div_iff₀ (sq_pos_of_pos lp)]; dsimp [V]
    nlinarith only [bounded,cmp]
  have xnorm : mass (fun t => (|x t| * ‖g t‖)^2)≤((713/1000)/L)^2 := by simp only [mul_pow,sq_abs]; exact tight
  have znorm : mass (fun t => (|f t| * ‖p t‖)^2)≤((1173/1000)/L)^2 := by
    rw [SeparatedNorm.product sym pd,norm]
    have k : norm2 m β*L≤1026/1000 := BridgeLag.weight_budget one bounds
    change norm2 m β*((134/100)/L)≤_
    apply le_of_mul_le_mul_right (a:=L^2) _ (sq_pos_of_pos lp)
    have ea : norm2 m β*((134/100)/L)*L^2=(134/100)*(norm2 m β*L) := by field_simp
    have eb : ((1173/1000)/L)^2*L^2=(1173/1000)^2 := by field_simp
    rw [ea,eb]; linarith only [k]
  have cH : Continuous (KernelFourier.H m β c h) := by
    change Continuous (fun t => f t^2*(c*Real.cos t+h*Real.sin t))
    exact (cf.pow 2).mul ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin))
  have coeff (j : ℕ) (hj : j∈DeficitEnergy.modes N) :
      (-a) j^2+(u-b) j^2≤((612/100)/L)^2*((amount (m+1) j:ℝ)*V) := by
    obtain ⟨mem,j3,odd⟩ := mem_filter.mp hj
    have jlim : j≤6*m+2 := by have h := mem_range.mp mem; omega
    have est := BridgeLag.quantitative big lo hi su fu ou mu one bounds rows
    obtain ⟨R,cr,pt,kill,keep⟩ := BridgeSquares.select_test hn jlim odd center (by simp [oa]) sym one
      est (fun k ref => BridgeLag.edge one bounds (est k).2.1 ref) c h
    have weightp : 0<(amount (m+1) j:ℝ) := by exact_mod_cast BridgeBudget.positive (by have h := mem_range.mp mem; omega : j≤6*m+2) j3
    let Y := Real.sqrt ((amount (m+1) j:ℝ)*V)
    have yp : 0<Y := Real.sqrt_pos.mpr (mul_pos weightp vp)
    have sq : Y^2=(amount (m+1) j:ℝ)*V := Real.sq_sqrt (mul_nonneg weightp.le vp.le)
    have yb := residual_integral (by have h := mem_range.mp mem; omega : j≤6*m+2) g R cg cr pt vp.le upper bound_T
    rw [←sq] at yb
    have q := PositiveComparison.contribution v (KernelFourier.H m β c h) f x p g R (FourierDeficit.continuous_wave _ _ _)
      cH cf cx cp cg cr split kill (by positivity : 0<(713/1000)/L) (by positivity : 0<(1173/1000)/L) yp xnorm znorm yb
    change test v R=_ at keep
    rw [keep] at q
    have adjusted : ‖2*coef (real v) j‖≤((612/100)/L)*Y := by
      rw [norm_mul,Complex.norm_ofNat]
      apply (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ)≤2)).trans
      have id : 2*(((713/1000)/L+2*((1173/1000)/L))*Y)=((6118/1000)/L)*Y := by field_simp; ring
      rw [id]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num : (6118/1000:ℝ)≤612/100) lp.le) yp.le
    have s := pow_le_pow_left₀ (norm_nonneg _) adjusted 2
    rw [show ‖2*coef (real v) j‖^2=(-a) j^2+(u-b) j^2 from CircleFourier.squared (by simpa using mem) (by omega) center.1 center.2.1,mul_pow,sq] at s
    exact s
  let K := ((612/100)/L)^2*V
  have kp : 0≤K := mul_nonneg (sq_nonneg _) vp.le
  have each (j : ℕ) (hj : j∈DeficitEnergy.modes N) :
      weight j*((-a) j^2+(u-b) j^2)≤K*(weight j*(amount (m+1) j:ℝ)) := by
    have jr : 3≤(j:ℝ) := by exact_mod_cast (mem_filter.mp hj).2.1
    have w : 0≤weight j := div_nonneg (by norm_num) (by nlinarith only [jr,sq_nonneg ((j:ℝ)-3)])
    exact (mul_le_mul_of_nonneg_left (coeff j hj) w).trans_eq (by dsimp [K]; ring)
  have s := Finset.sum_le_sum each
  rw [←LargeDegree.score_modes center,←Finset.mul_sum] at s
  have max := (SymmetricOptimizer.compare su fu mu fq mq).2
  rw [←show score N (-a) (u-b)=score N a (u-b) by simp [score]] at max
  let S := ∑ j ∈ DeficitEnergy.modes N,weight j*(amount (m+1) j:ℝ)
  have le : 2*d≤K*S := max.trans s
  have e : K*S*L^2=d*(((612/100)^2*(250/533))*S) := by dsimp only [K,V]; field_simp <;> ring
  have u := mul_le_mul_of_nonneg_right le (sq_nonneg L)
  rw [e] at u
  have q : (612/100)^2*(250/533)*S<2*L^2 := BridgeBudget.total (by omega) limit hi
  nlinarith only [u,mul_lt_mul_of_pos_left q dp]

theorem phase {N : ℕ} (high : 105≤N) {a b : ℕ → ℝ} (ball : Ball N a b) (max : Maximal N a b) : Phased N a b := by
  by_cases big : 243≤N
  · exact TrimmedDegree.phase big ball max
  let m := (N+3)/6
  have large : 19≤m+1 := by dsimp [m]; omega
  have limit : m≤40 := by dsimp [m]; omega
  have lo : 6*m-3≤N := by dsimp [m]; omega
  have hi : N≤6*m+2 := by dsimp [m]; omega
  obtain ⟨u,ou,su,fu,mu⟩ := exists_oriented N
  obtain ⟨φ,oa,ob,fq,mq⟩ := GlobalDeficit.orientation ball max
  have z := zero_loss large limit lo hi su fu ou mu fq mq oa ob
  obtain ⟨ψ,eq⟩ := GlobalComparison.phase_of_zero (by omega : 105≤N) fu su ou mu fq z
  refine ⟨φ+ψ,fun j hj => ?_⟩
  have h := eq j hj; simp only [FourierBall.sine,FourierBall.cosine] at h
  rw [mul_add,Real.cos_add,Real.sin_add]; linarith only [h]

/-- Exact symmetry of every area minimizer from degree 105 onward. -/
theorem symmetry {N : ℕ} (high : 105≤N) {w : ℝ} {K : Set (ℝ × ℝ)} (hw : 0<w)
    (hK : Admissible w N K) (min : ∀ L, Admissible w N L → volume K≤volume L) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ t,supportAt K o (φ+t)=
      ∑ j ∈ range (N+1),c j*Real.cos (j*t) :=
  SmallDegrees.symmetry_from_normalized (fun _ _ _ hf hm => phase high hf hm) hw hK min

end
end MO136061.BridgeDegree

end

theorem OMA.solution : OMA.R_mo_136061_R1_H2_R1.H4 := by
  intro N hi
  dsimp only
  intro a b ball best
  exact MO136061.BridgeDegree.phase hi ball best
