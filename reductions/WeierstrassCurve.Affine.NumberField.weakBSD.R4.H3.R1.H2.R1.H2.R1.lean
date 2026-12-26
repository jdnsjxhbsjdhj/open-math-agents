import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2.R1.H2
-- Credit: @winsid96

/-!
# Biquadratic transfer for the lower rank bound

For a Klein four extension M/K, let A, B, C denote the quadratic
intermediate fields. The Artin relation compares the three middle
L-functions with the product of the top one and two copies at the base.
See T. and V. Dokchitser, On the Birch-Swinnerton-Dyer quotients modulo
squares, Annals of Mathematics 172 (2010), §§1–2.1, for the general framework.

We prove the arithmetic comparison directly. Map (X,Y,Z) in
E(M) × E(K) × E(K) to the three traces of X, adding Y to the first
component and Z to the second. Its kernel is killed by four. Thus

    rank M + 2 rank K ≤ rank A + rank B + rank C.

The lower bound for quadratic base changes now suffices together with
the reverse bound up to one unit for biquadratic base changes. If the
middle orders dominate their ranks then

    rank M + 2 rank K ≤ ord M + 2 ord K ≤ rank M + 1 + 2 ord K.

The extra unit disappears by integrality. No equality of ranks or
finiteness of the Tate-Shafarevich group is presumed.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Topology

universe u

/-- A single biquadratic diagram and its Artin relation on the open
half-plane of convergence. The two finite Dirichlet polynomials permit
omitting finitely many local factors. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (E : Affine K) [E.IsElliptic],
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M)
    (A B C : IntermediateField K M) (σ τ : M ≃ₐ[K] M),
    Module.finrank K M = 4 ∧ Module.finrank K A = 2 ∧
    Module.finrank K B = 2 ∧ Module.finrank K C = 2 ∧
    σ ≠ 1 ∧ τ ≠ 1 ∧ σ ≠ τ ∧
    (∀ x, σ (σ x) = x) ∧ (∀ x, τ (τ x) = x) ∧ (∀ x, σ (τ x) = τ (σ x)) ∧
    (∀ x, σ x = x ↔ x ∈ A) ∧ (∀ x, τ x = x ↔ x ∈ B) ∧ (∀ x, σ (τ x) = x ↔ x ∈ C) ∧
    ∃ (S T : Finset ℕ) (p q : ℕ → ℤ),
    let P := fun z : ℂ => ∑ n ∈ S, (p n : ℂ) * Complex.exp (-z * (Real.log ((n : ℝ)+1) : ℂ))
    let Q := fun z : ℂ => ∑ n ∈ T, (q n : ℂ) * Complex.exp (-z * (Real.log ((n : ℝ)+1) : ℂ))
    P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧ ∀ z : ℂ, 3/2 < z.re →
      P z * ((E⁄A).LSeries z * ((E⁄B).LSeries z * (E⁄C).LSeries z)) =
      Q z * ((E⁄M).LSeries z * (E.LSeries z * E.LSeries z))

/-- Ascent of meromorphic continuation through a quadratic extension. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [Algebra K F] (E : Affine K) [E.IsElliptic],
    Module.finrank K F = 2 → (∃ L, HasseWeil.HasMeromorphicContinuation E L) →
    ∃ L, HasseWeil.HasMeromorphicContinuation (E⁄F) L

/-- The lower bound only for quadratic base changes. The cardinal rank
avoids requiring a separate Mordell-Weil theorem in the transfer. -/
def H3 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), Module.finrank K F = 2 →
    HasseWeil.HasMeromorphicContinuation (E⁄F) L →
    ∃ n : ℕ, Module.rank ℤ (E⁄F).Point ≤ (n : Cardinal) ∧
      ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- Only the reverse inequality upstairs, with one extra unit allowed. -/
def H4 : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field M] [NumberField M] [DecidableEq M] [Algebra K M]
    (E : Affine K) [E.IsElliptic] (σ τ : M ≃ₐ[K] M) (L : ℂ → ℂ),
    Module.finrank K M = 4 → σ ≠ 1 → τ ≠ 1 → σ ≠ τ →
    (∀ x, σ (σ x) = x) → (∀ x, τ (τ x) = x) → (∀ x, σ (τ x) = τ (σ x)) →
    HasseWeil.HasMeromorphicContinuation (E⁄M) L →
    meromorphicOrderAt L 1 ≤ ((↑(Module.finrank ℤ (E⁄M).Point) + 1 : ℤ) : WithTop ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H1.lean (via LTS Wiki)
-- Adapt the two-torsion kernel lemma to four-torsion and use the same rank formula.
lemma rank_four {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (Φ : M →ₗ[ℤ] N) (hker : ∀ x : M, Φ x = 0 → (4 : ℤ) • x = 0) :
    Module.rank ℤ M ≤ Module.rank ℤ N := by
  rw [Module.rank_def]
  refine ciSup_le fun ⟨s, hs⟩ => ?_
  have hs' : LinearIndependent ℤ (fun x : s => (x : M)) := hs
  have hli : LinearIndependent ℤ (fun x : s => Φ (x : M)) := by
    rw [linearIndependent_iff'] at hs' ⊢
    intro t g hg i hi
    have hΦ0 : Φ (∑ j ∈ t, g j • (j : M)) = 0 := by
      rw [map_sum]
      simpa only [map_smul] using hg
    have h2 : (4 : ℤ) • (∑ j ∈ t, g j • (j : M)) = 0 := hker _ hΦ0
    have h2' : ∑ j ∈ t, ((4 : ℤ) * g j) • (j : M) = 0 := by
      rw [Finset.smul_sum] at h2
      simpa only [smul_smul] using h2
    have hgi : (4 : ℤ) * g i = 0 := hs' t (fun j => 4 * g j) h2' i hi
    omega
  exact hli.cardinal_le_rank

lemma product_rank {M N : Type u} [AddCommGroup M] [AddCommGroup N] :
    Module.rank ℤ (M × N) = Module.rank ℤ M + Module.rank ℤ N := by
  let K : Submodule ℤ (M × N) := LinearMap.ker (LinearMap.fst ℤ M N)
  have hq : Module.rank ℤ ((M × N) ⧸ K) = Module.rank ℤ M :=
    (LinearMap.quotKerEquivOfSurjective (LinearMap.fst ℤ M N) Prod.fst_surjective).rank_eq
  have hk : Module.rank ℤ K = Module.rank ℤ N := by
    let e : K ≃ₗ[ℤ] N := {
      toFun := fun x => x.1.2
      invFun := fun y => ⟨(0, y), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ => by
        have hx : x = 0 := h
        subst hx
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    exact e.rank_eq
  rw [← hq, ← hk]
  exact (rank_quotient_add_rank_of_isDomain K).symm

/-- Combine the three traces. The first two coordinates may include
arbitrary base points. If all three components vanish, the three inputs
are killed by four. -/
lemma trace_kernel {U V : Type} [AddCommGroup U] [AddCommGroup V]
    (i : U →+ V) (inj : Function.Injective i) (s t : V →+ V)
    (hs : ∀ x, s (s x) = x) (hc : ∀ x, s (t x) = t (s x))
    (fixed : ∀ y, s (t (i y)) = i y)
    (x : V) (y z : U) (a : x + s x + i y = 0) (b : x + t x + i z = 0)
    (c : x + s (t x) = 0) :
    (4 : ℤ) • (x, y, z) = 0 := by
  have annihilate (f : V →+ V) (w : U) (h : x + f x + i w = 0)
      (comm : s (t (f x)) = f (s (t x))) :
      (x + f x) + (x + f x) = 0 ∧ w + w = 0 := by
    have neg : x + f x = -i w := eq_neg_of_add_eq_zero_left h
    have fix : s (t (x + f x)) = x + f x := by
      rw [neg, map_neg, map_neg, fixed]
    have cancel : (x + f x) + (x + f x) = 0 := by
      calc
        _ = (x + f x) + s (t (x + f x)) := by rw [fix]
        _ = (x + s (t x)) + f (x + s (t x)) := by
          rw [map_add t, map_add s, comm, map_add f]
          abel
        _ = 0 := by rw [c, map_zero, add_zero]
    refine ⟨cancel, inj ?_⟩
    rw [map_add, map_zero]
    rw [neg, ← neg_add, neg_eq_zero] at cancel
    exact cancel
  obtain ⟨aa, yy⟩ := annihilate s y a (by rw [← hc])
  obtain ⟨bb, zz⟩ := annihilate t z b (hc (t x))
  have st : s x + t x = 0 := by
    simpa only [map_add, hs, map_zero] using congrArg s c
  have xx : x + x = (x + s x) + (x + t x) := by
    calc
      _ = (x + x) + (s x + t x) := by rw [st, add_zero]
      _ = _ := by abel
  have xxxx : (x + x) + (x + x) = 0 := by
    rw [xx]
    calc
      _ = ((x + s x) + (x + s x)) + ((x + t x) + (x + t x)) := by abel
      _ = 0 := by rw [aa, bb, add_zero]
  rw [show (4 : ℤ) = 2 + 2 by decide, add_zsmul, two_zsmul]
  exact Prod.ext xxxx (Prod.ext (show (y + y) + (y + y) = 0 by rw [yy, add_zero])
    (show (z + z) + (z + z) = 0 by rw [zz, add_zero]))

/-- Factor a homomorphism through an embedding when its values lift. -/
lemma factor {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : V →+ W) (j : U →+ W) (inj : Function.Injective j)
    (h : ∀ x, ∃ y, j y = f x) : ∃ g : V →+ U, ∀ x, j (g x) = f x := by
  choose g hg using h
  exact ⟨{ toFun := g
           map_zero' := inj (by rw [hg, map_zero, map_zero])
           map_add' := fun x y => inj (by rw [hg, map_add j, hg, hg, map_add]) }, hg⟩

/-- A rank inequality for an elementary abelian action. It uses only
the stated descent of fixed points, with no finite generation assumption. -/
lemma three_traces {U V A B C : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : U →+ V) (inj : Function.Injective i)
    (s t : V →+ V) (hs : ∀ x, s (s x) = x) (ht : ∀ x, t (t x) = x)
    (hc : ∀ x, s (t x) = t (s x))
    (si : ∀ y, s (i y) = i y) (ti : ∀ y, t (i y) = i y)
    (a : A →+ V) (b : B →+ V) (c : C →+ V)
    (ia : Function.Injective a) (ib : Function.Injective b) (ic : Function.Injective c)
    (da : ∀ x, s x = x → ∃ y, a y = x)
    (db : ∀ x, t x = x → ∃ y, b y = x)
    (dc : ∀ x, s (t x) = x → ∃ y, c y = x) :
    Module.rank ℤ V + (Module.rank ℤ U + Module.rank ℤ U) ≤
      Module.rank ℤ A + (Module.rank ℤ B + Module.rank ℤ C) := by
  let fst : V × U × U →+ V := AddMonoidHom.fst _ _
  let tail : V × U × U →+ U × U := AddMonoidHom.snd _ _
  let snd : V × U × U →+ U := (AddMonoidHom.fst _ _).comp tail
  let thd : V × U × U →+ U := (AddMonoidHom.snd _ _).comp tail
  obtain ⟨p, hp⟩ := factor (fst + s.comp fst + i.comp snd) a ia (fun x =>
    da _ (by
      change s (fst x + s (fst x) + i (snd x)) = fst x + s (fst x) + i (snd x)
      rw [map_add, map_add, hs, si, add_comm (s (fst x))]))
  obtain ⟨q, hq⟩ := factor (fst + t.comp fst + i.comp thd) b ib (fun x =>
    db _ (by
      change t (fst x + t (fst x) + i (thd x)) = fst x + t (fst x) + i (thd x)
      rw [map_add, map_add, ht, ti, add_comm (t (fst x))]))
  obtain ⟨r, hr⟩ := factor (fst + (s.comp t).comp fst) c ic (fun x =>
    dc _ (by
      change s (t (fst x + s (t (fst x)))) = fst x + s (t (fst x))
      rw [map_add t, map_add s, ← hc (t (fst x)), ht, hs, add_comm]))
  let f := (p.prod (q.prod r)).toIntLinearMap
  rw [← product_rank (M := U), ← product_rank (M := V),
      ← product_rank (M := B), ← product_rank (M := A)]
  apply rank_four f
  rintro ⟨x, y, z⟩ h
  have h₁ : p (x,y,z) = 0 := congrArg Prod.fst h
  have h₂ : q (x,y,z) = 0 := congrArg (fun u => u.2.1) h
  have h₃ : r (x,y,z) = 0 := congrArg (fun u => u.2.2) h
  apply trace_kernel i inj s t hs hc (fun y => by rw [ti, si])
  · exact (hp _).symm.trans ((congrArg a h₁).trans (map_zero a))
  · exact (hq _).symm.trans ((congrArg b h₂).trans (map_zero b))
  · exact (hr _).symm.trans ((congrArg c h₃).trans (map_zero c))

section Points

variable {K M : Type} [Field K] [DecidableEq K] [Field M] [DecidableEq M]
    [Algebra K M]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H1.lean (via LTS Wiki)
-- Descend a fixed point by descending its coordinates to the intermediate field.
omit [DecidableEq K] in
lemma fixed_point (E : Affine K) (F : IntermediateField K M) [DecidableEq F]
    (s : M ≃ₐ[K] M) (fixed : ∀ x, s x = x → x ∈ F)
    (P : (E⁄M).Point) (hp : Point.map s.toAlgHom P = P) :
    ∃ Q : (E⁄F).Point, Point.baseChange F M Q = P := by
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    have hxy : s x = x ∧ s y = y := by
      simpa only [Point.map_some, AlgEquiv.coe_toAlgHom, Point.some.injEq] using hp
    let a : F := ⟨x, fixed x hxy.1⟩
    let b : F := ⟨y, fixed y hxy.2⟩
    have hn : (E⁄F).Nonsingular a b :=
      (E.baseChange_nonsingular (Algebra.ofId F M).injective a b).mp h
    exact ⟨Point.some a b hn, rfl⟩

/-- Trace into all three fixed fields at once. -/
lemma points (E : Affine K) (A B C : IntermediateField K M)
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (σ τ : M ≃ₐ[K] M) (hs : ∀ x, σ (σ x) = x) (ht : ∀ x, τ (τ x) = x)
    (hc : ∀ x, σ (τ x) = τ (σ x))
    (ha : ∀ x, σ x = x → x ∈ A)
    (hb : ∀ x, τ x = x → x ∈ B)
    (hd : ∀ x, σ (τ x) = x → x ∈ C) :
    Module.rank ℤ (E⁄M).Point + (Module.rank ℤ E.Point + Module.rank ℤ E.Point) ≤
      Module.rank ℤ (E⁄A).Point + (Module.rank ℤ (E⁄B).Point + Module.rank ℤ (E⁄C).Point) := by
  have same : Module.rank ℤ (E⁄K).Point = Module.rank ℤ E.Point := by
    have he : (E⁄K) = E := E.map_id
    rw [he]
  rw [← same]
  let s : (E⁄M).Point →+ (E⁄M).Point := Point.map σ.toAlgHom
  let t : (E⁄M).Point →+ (E⁄M).Point := Point.map τ.toAlgHom
  let i : (E⁄K).Point →+ (E⁄M).Point := Point.baseChange K M
  have inv (f : M ≃ₐ[K] M) (h : ∀ x, f (f x) = x) (P : (E⁄M).Point) :
      Point.map f.toAlgHom (Point.map f.toAlgHom P) = P := by
    cases P with
    | zero => rfl
    | some x y hxy => simp only [Point.map_some, AlgEquiv.coe_toAlgHom, h]
  have onbase (f : M ≃ₐ[K] M) (P : (E⁄K).Point) : Point.map f.toAlgHom (i P) = i P :=
    Point.map_baseChange f.toAlgHom P
  have commute (P : (E⁄M).Point) : s (t P) = t (s P) := by
    cases P with
    | zero => rfl
    | some x y hxy => simp only [s, t, Point.map_some, AlgEquiv.coe_toAlgHom, hc]
  apply three_traces i (Point.map_injective (Algebra.ofId K M)) s t
    (inv σ hs) (inv τ ht) commute (onbase σ) (onbase τ)
    (Point.baseChange A M) (Point.baseChange B M) (Point.baseChange C M)
    (Point.map_injective (Algebra.ofId A M)) (Point.map_injective (Algebra.ofId B M))
    (Point.map_injective (Algebra.ofId C M)) (fixed_point E A σ ha) (fixed_point E B τ hb)
  intro P hP
  apply fixed_point E C (τ.trans σ) hd
  change Point.map (σ.toAlgHom.comp τ.toAlgHom) P = P
  rw [← Point.map_map]
  exact hP

end Points

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.lean (via LTS Wiki)
-- As in the quadratic descent, finite factors are harmless at the center.
private theorem polynomial_analytic (S : Finset ℕ) (p : ℕ → ℤ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => ∑ n ∈ S, (p n : ℂ) * Complex.exp (-w * (Real.log ((n:ℝ)+1) : ℂ))) z := by
  refine Finset.analyticAt_fun_sum _ fun n hn => ?_
  fun_prop

/-- The meromorphic identity theorem in the form needed for clearing the
finite correction factors, following HasseWeil.HasMeromorphicContinuation.unique. -/
private theorem halfplane_germ {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (agree : ∀ z : ℂ, 3/2 < z.re → f z = g z) :
    f =ᶠ[𝓝[≠] (1:ℂ)] g := by
  have htwo : meromorphicOrderAt (f-g) 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3/2)).mem_nhds
      (by norm_num)) fun z hz ↦ sub_eq_zero.2 (agree z hz)
  have hone : meromorphicOrderAt (f-g) 1 = ⊤ := not_not.1 fun h ↦
    (hf.sub hg).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨1,h⟩ 2 htwo
  exact (meromorphicOrderAt_eq_top_iff.1 hone).mono fun z hz ↦ sub_eq_zero.1 hz

/-- Artin formalism for orders with correction factors. -/
lemma orders {P Q a b c m l : ℂ → ℂ}
    (pa : ∀ z, AnalyticAt ℂ P z) (qa : ∀ z, AnalyticAt ℂ Q z)
    (pn : P 1 ≠ 0) (qn : Q 1 ≠ 0)
    (ha : Meromorphic a) (hb : Meromorphic b) (hc : Meromorphic c)
    (hm : Meromorphic m) (hl : Meromorphic l)
    (h : ∀ z : ℂ, 3/2 < z.re →
      P z * (a z * (b z * c z)) = Q z * (m z * (l z * l z))) :
    meromorphicOrderAt a 1 + (meromorphicOrderAt b 1 + meromorphicOrderAt c 1) =
      meromorphicOrderAt m 1 + (meromorphicOrderAt l 1 + meromorphicOrderAt l 1) := by
  have pm : Meromorphic P := fun z => (pa z).meromorphicAt
  have qm : Meromorphic Q := fun z => (qa z).meromorphicAt
  have germ := halfplane_germ (pm.mul (ha.mul (hb.mul hc))) (qm.mul (hm.mul (hl.mul hl))) h
  have eq := meromorphicOrderAt_congr germ
  rw [meromorphicOrderAt_mul_of_ne_zero (pa 1) pn, meromorphicOrderAt_mul_of_ne_zero (qa 1) qn,
      meromorphicOrderAt_mul (ha 1) ((hb.mul hc) 1), meromorphicOrderAt_mul (hb 1) (hc 1),
      meromorphicOrderAt_mul (hm 1) ((hl.mul hl) 1), meromorphicOrderAt_mul (hl 1) (hl 1)] at eq
  exact eq

/-- Integer rounding after comparing cardinal ranks with the three finite
lower bounds. Poles are allowed in this calculation. -/
lemma compare_orders (r m a b c : Cardinal.{0}) (x y z w : WithTop ℤ) (d : ℤ)
    (tr : m + (r + r) ≤ a + (b + c))
    (brauer : x + (y + z) = w + ((d : WithTop ℤ) + d))
    (ha : ∃ n : ℕ, a ≤ (n : Cardinal) ∧ ((n : ℤ) : WithTop ℤ) ≤ x)
    (hb : ∃ n : ℕ, b ≤ (n : Cardinal) ∧ ((n : ℤ) : WithTop ℤ) ≤ y)
    (hc : ∃ n : ℕ, c ≤ (n : Cardinal) ∧ ((n : ℤ) : WithTop ℤ) ≤ z)
    (hw : w ≤ ((↑m.toNat + 1 : ℤ) : WithTop ℤ)) :
    (r.toNat : ℤ) ≤ d := by
  obtain ⟨i, ai, ix⟩ := ha
  obtain ⟨j, bj, jy⟩ := hb
  obtain ⟨k, ck, kz⟩ := hc
  have lower : m.toNat + (r.toNat + r.toNat) ≤ i + (j + k) := by
    have h := (add_le_add (Cardinal.natCast_toNat_le m)
      (add_le_add (Cardinal.natCast_toNat_le r) (Cardinal.natCast_toNat_le r))).trans
        (tr.trans (add_le_add ai (add_le_add bj ck)))
    exact_mod_cast h
  have upper : (i : ℤ) + (j + k : ℤ) ≤ (m.toNat + 1 : ℤ) + (d + d) := by
    have h := (add_le_add ix (add_le_add jy kz)).trans
      (brauer.trans_le (add_le_add hw le_rfl))
    exact_mod_cast h
  omega

/-- Ascend twice. The intermediate field is arbitrary. -/
lemma continuation (up : H2) {K M : Type}
    [Field K] [NumberField K] [DecidableEq K] [Field M] [NumberField M] [Algebra K M]
    (E : Affine K) [E.IsElliptic] (A : IntermediateField K M)
    (dm : Module.finrank K M = 4) (da : Module.finrank K A = 2)
    (ha : ∃ L, HasseWeil.HasMeromorphicContinuation (E⁄A) L) :
    ∃ L, HasseWeil.HasMeromorphicContinuation (E⁄M) L := by
  have hdeg : Module.finrank A M = 2 := by
    have h := Module.finrank_mul_finrank K A M
    rw [dm, da] at h
    omega
  have elliptic : (E⁄A).IsElliptic := by
    change (E.map (algebraMap K A)).IsElliptic
    infer_instance
  have h := up A M (E⁄A) hdeg ha
  have he : ((E⁄A)⁄M) = (E⁄M) := by
    exact congrArg (WeierstrassCurve.map E) (IsScalarTower.algebraMap_eq K A M).symm
  rwa [he] at h

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1.H2 := by
  intro diagram up low high K _ _ _ E _ L d hl ord
  obtain ⟨M, f, n, alg, A, B, C, σ, τ, dm, da, db, dc, ns, nt, ne, hs, ht, comm,
    fa, fb, fc, S, T, p, q, pn, qn, fac⟩ := diagram K E
  obtain ⟨a, ha⟩ := up K A E da ⟨L, hl⟩
  obtain ⟨b, hb⟩ := up K B E db ⟨L, hl⟩
  obtain ⟨c, hc⟩ := up K C E dc ⟨L, hl⟩
  obtain ⟨m, hm⟩ := continuation (M := M) up E A dm da ⟨a, ha⟩
  have tr := points E A B C σ τ hs ht comm (fun x => (fa x).mp)
    (fun x => (fb x).mp) (fun x => (fc x).mp)
  have relation := orders (polynomial_analytic S p) (polynomial_analytic T q) pn qn
    ha.1 hb.1 hc.1 hm.1 hl.1 (by
      intro z hz
      rw [ha.2 z hz, hb.2 z hz, hc.2 z hz, hm.2 z hz, hl.2 z hz]
      exact fac z hz)
  rw [ord] at relation
  exact compare_orders _ _ _ _ _ _ _ _ _ d tr relation
    (low K A E a da ha) (low K B E b db hb) (low K C E c dc hc)
    (high K M E σ τ m dm ns nt ne hs ht comm hm)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H2_R1
