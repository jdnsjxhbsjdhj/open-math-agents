import OMAStatements.S_mo_371360
import Mathlib

open OMA.S_mo_371360

namespace OMA.P371360

open ContinuousMap unitInterval

section Basic

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma fu {ξ η : Bdl X} (a : BIso ξ η) (x : X) : η.e x * a.u x = a.u x := by
  rw [← a.uv, Matrix.mul_assoc, a.vu, a.ue]

lemma ev {ξ η : Bdl X} (a : BIso ξ η) (x : X) : ξ.e x * a.v x = a.v x := by
  rw [← a.vu, Matrix.mul_assoc, a.uv, a.ve]

lemma biso_ext' {ξ η : Bdl X} {a b : BIso ξ η} (h : a.u = b.u) (h' : a.v = b.v) : a = b := by
  cases a; cases b; cases h; cases h'; rfl

lemma biso_ext {ξ η : Bdl X} {a b : BIso ξ η} (h : ∀ x, a.u x = b.u x) : a = b := by
  refine biso_ext' (funext h) (funext fun x => ?_)
  rw [← ev a, ← b.vu, Matrix.mul_assoc, ← h, a.uv, b.ve]

def refl (ξ : Bdl X) : BIso ξ ξ := ⟨ξ.e, ξ.e, ξ.cont, ξ.cont, ξ.idem, ξ.idem, ξ.idem, ξ.idem⟩

def symm {ξ η : Bdl X} (a : BIso ξ η) : BIso η ξ := ⟨a.v, a.u, a.cv, a.cu, a.uv, a.vu, a.ve, a.ue⟩

lemma trans_assoc {ξ η ζ ω : Bdl X} (a : BIso ξ η) (b : BIso η ζ) (c : BIso ζ ω) :
    (a.trans b).trans c = a.trans (b.trans c) :=
  biso_ext fun x => (Matrix.mul_assoc _ _ _).symm

lemma trans_symm {ξ η : Bdl X} (a : BIso ξ η) : a.trans (symm a) = refl ξ := biso_ext a.vu
lemma symm_trans {ξ η : Bdl X} (a : BIso ξ η) : (symm a).trans a = refl η := biso_ext a.uv
lemma refl_trans {ξ η : Bdl X} (a : BIso ξ η) : (refl ξ).trans a = a := biso_ext a.ue
lemma trans_refl {ξ η : Bdl X} (a : BIso ξ η) : a.trans (refl η) = a := biso_ext (fu a)

lemma pull_trans {ξ η ζ : Bdl Y} (a : BIso ξ η) (b : BIso η ζ) (f : C(X, Y)) :
    (a.trans b).pull f = (a.pull f).trans (b.pull f) := rfl

lemma hrefl {ξ η : Bdl X} (a : BIso ξ η) : a.Homotopic a :=
  ⟨fun _ => a, a.cu.comp continuous_snd, a.cv.comp continuous_snd, rfl, rfl⟩

lemma hsymm {ξ η : Bdl X} {a b : BIso ξ η} (h : a.Homotopic b) : b.Homotopic a := by
  obtain ⟨h, c1, c2, h0, h1⟩ := h
  refine ⟨fun t => h (σ t), ?_, ?_, by simpa using h1, by simpa using h0⟩
  · exact c1.comp (f := fun q : I × X => (σ q.1, q.2)) (by fun_prop)
  · exact c2.comp (f := fun q : I × X => (σ q.1, q.2)) (by fun_prop)

lemma htrans {ξ η : Bdl X} {a b c : BIso ξ η} (h : a.Homotopic b) (h' : b.Homotopic c) :
    a.Homotopic c := by
  obtain ⟨h, c1, c2, h0, h1⟩ := h
  obtain ⟨k, d1, d2, k0, k1⟩ := h'
  let P : ℝ → I := Set.projIcc 0 1 zero_le_one
  have cP : Continuous P := continuous_projIcc
  have P0 : ∀ r ≤ 0, P r = 0 := fun r hr => Set.projIcc_of_le_left _ hr
  have P1 : ∀ r, 1 ≤ r → P r = 1 := fun r hr => Set.projIcc_of_right_le _ hr
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then h (P (2 * t)) else k (P (2 * t - 1)), ?_, ?_, ?_, ?_⟩
  · have : (fun q : I × X => (if (q.1 : ℝ) ≤ 1 / 2 then h (P (2 * q.1)) else k (P (2 * q.1 - 1))).u q.2) =
        fun q : I × X => if (q.1 : ℝ) ≤ 1 / 2 then (h (P (2 * q.1))).u q.2
          else (k (P (2 * q.1 - 1))).u q.2 := by
      funext q; split_ifs <;> rfl
    rw [this]
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
    · exact c1.comp (f := fun q : I × X => (P (2 * q.1), q.2)) (by fun_prop)
    · exact d1.comp (f := fun q : I × X => (P (2 * q.1 - 1), q.2)) (by fun_prop)
    · intro q hq
      rw [hq, P1 _ (by norm_num), P0 _ (by norm_num), h1, k0]
  · have : (fun q : I × X => (if (q.1 : ℝ) ≤ 1 / 2 then h (P (2 * q.1)) else k (P (2 * q.1 - 1))).v q.2) =
        fun q : I × X => if (q.1 : ℝ) ≤ 1 / 2 then (h (P (2 * q.1))).v q.2
          else (k (P (2 * q.1 - 1))).v q.2 := by
      funext q; split_ifs <;> rfl
    rw [this]
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
    · exact c2.comp (f := fun q : I × X => (P (2 * q.1), q.2)) (by fun_prop)
    · exact d2.comp (f := fun q : I × X => (P (2 * q.1 - 1), q.2)) (by fun_prop)
    · intro q hq
      rw [hq, P1 _ (by norm_num), P0 _ (by norm_num), h1, k0]
  · dsimp only
    rw [if_pos (by simp), P0 _ (by simp), h0]
  · dsimp only
    rw [if_neg (by norm_num), P1 _ (by norm_num), k1]

lemma hcomp {ξ η ζ ω : Bdl X} (a : BIso ξ η) {b b' : BIso η ζ} (h : b.Homotopic b') (c : BIso ζ ω) :
    ((a.trans b).trans c).Homotopic ((a.trans b').trans c) := by
  obtain ⟨h, c1, c2, h0, h1⟩ := h
  refine ⟨fun t => (a.trans (h t)).trans c, ?_, ?_, by beta_reduce; rw [h0], by beta_reduce; rw [h1]⟩
  · exact (c.cu.comp continuous_snd).matrix_mul (c1.matrix_mul (a.cu.comp continuous_snd))
  · exact ((a.cv.comp continuous_snd).matrix_mul c2).matrix_mul (c.cv.comp continuous_snd)

lemma hcompr {ξ η ζ : Bdl X} {b b' : BIso ξ η} (h : b.Homotopic b') (c : BIso η ζ) :
    (b.trans c).Homotopic (b'.trans c) := by
  have := hcomp (refl ξ) h c
  rwa [refl_trans, refl_trans] at this

lemma hcompl {ξ η ζ : Bdl X} (a : BIso ξ η) {b b' : BIso η ζ} (h : b.Homotopic b') :
    (a.trans b).Homotopic (a.trans b') := by
  have := hcomp a h (refl ζ)
  rwa [trans_refl, trans_refl] at this

lemma hpull {ξ η : Bdl Y} {a b : BIso ξ η} (h : a.Homotopic b) (f : C(X, Y)) :
    (a.pull f).Homotopic (b.pull f) := by
  obtain ⟨h, c1, c2, h0, h1⟩ := h
  refine ⟨fun t => (h t).pull f, ?_, ?_, by beta_reduce; rw [h0], by beta_reduce; rw [h1]⟩
  · exact c1.comp (f := fun q : I × X => (q.1, f q.2)) (by fun_prop)
  · exact c2.comp (f := fun q : I × X => (q.1, f q.2)) (by fun_prop)

end Basic

section Homotopy

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- nearby idempotents are conjugate -/
lemma close [CompactSpace X] {n : ℕ} (e : I × X → Matrix (Fin n) (Fin n) ℝ) (he : Continuous e)
    (hi : ∀ q, e q * e q = e q) (s : I) :
    ∀ᶠ t in nhds s, Nonempty (BIso (X := X)
      ⟨n, fun x => e (s, x), he.comp (by fun_prop), fun x => hi _⟩
      ⟨n, fun x => e (t, x), he.comp (by fun_prop), fun x => hi _⟩) := by
  let w : I × X → Matrix (Fin n) (Fin n) ℝ := fun q =>
    e q * e (s, q.2) + (1 - e q) * (1 - e (s, q.2))
  have h1 : Continuous fun q : I × X => e (s, q.2) := he.comp (by fun_prop)
  have cw : Continuous w :=
    (he.matrix_mul h1).add ((continuous_const.sub he).matrix_mul (continuous_const.sub h1))
  have hw0 : ∀ x, w (s, x) = 1 := by
    intro x
    have := hi (s, x)
    simp only [w, sub_mul, mul_sub, this, one_mul, mul_one]
    abel
  have hev : ∀ᶠ t in nhds s, ∀ x ∈ (Set.univ : Set X), (w (t, x)).det ≠ 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have : ContinuousAt (fun q => (w q).det) (s, x) := cw.matrix_det.continuousAt
    exact this.eventually_ne (by rw [hw0]; simp)
  filter_upwards [hev] with t ht
  have ht : ∀ x, (w (t, x)).det ≠ 0 := fun x => ht x trivial
  have cwt : Continuous fun x => w (t, x) := cw.comp (by fun_prop)
  have ces : Continuous fun x => e (s, x) := he.comp (by fun_prop)
  have cet : Continuous fun x => e (t, x) := he.comp (by fun_prop)
  let J : X → Matrix (Fin n) (Fin n) ℝ := fun x => ((w (t, x)).det)⁻¹ • (w (t, x)).adjugate
  have cJ : Continuous J := (cwt.matrix_det.inv₀ ht).smul cwt.matrix_adjugate
  have wJ : ∀ x, w (t, x) * J x = 1 := by
    intro x
    simp only [J]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (ht x), one_smul]
  have Jw : ∀ x, J x * w (t, x) = 1 := by
    intro x
    simp only [J]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (ht x), one_smul]
  have comm : ∀ x, w (t, x) * e (s, x) = e (t, x) * w (t, x) := by
    intro x
    have a := hi (s, x)
    have b := hi (t, x)
    simp only [w, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc, a]
    simp only [← Matrix.mul_assoc, b]
    abel
  have commJ : ∀ x, e (s, x) * J x = J x * e (t, x) := by
    intro x
    calc e (s, x) * J x = (J x * w (t, x)) * (e (s, x) * J x) := by rw [Jw, one_mul]
      _ = J x * ((w (t, x) * e (s, x)) * J x) := by simp only [Matrix.mul_assoc]
      _ = J x * e (t, x) * (w (t, x) * J x) := by rw [comm]; simp only [Matrix.mul_assoc]
      _ = J x * e (t, x) := by rw [wJ, mul_one]
  refine ⟨⟨fun x => w (t, x) * e (s, x), fun x => e (s, x) * J x, cwt.matrix_mul ces,
    ces.matrix_mul cJ, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · change e (s, x) * J x * (w (t, x) * e (s, x)) = e (s, x)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (J x), Jw, one_mul, hi]
  · change w (t, x) * e (s, x) * (e (s, x) * J x) = e (t, x)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e (s, x)), hi, ← Matrix.mul_assoc, comm, Matrix.mul_assoc,
      wJ, mul_one]
  · change w (t, x) * e (s, x) * e (s, x) = w (t, x) * e (s, x)
    rw [Matrix.mul_assoc, hi]
  · change e (s, x) * J x * e (t, x) = e (s, x) * J x
    rw [commJ, Matrix.mul_assoc, hi]

/-- homotopy invariance of bundles over a compact space -/
lemma ends [CompactSpace X] {n : ℕ} (e : I × X → Matrix (Fin n) (Fin n) ℝ) (he : Continuous e)
    (hi : ∀ q, e q * e q = e q) (s t : I) : Nonempty (BIso (X := X)
      ⟨n, fun x => e (s, x), he.comp (by fun_prop), fun x => hi _⟩
      ⟨n, fun x => e (t, x), he.comp (by fun_prop), fun x => hi _⟩) := by
  refine isPreconnected_univ.induction₂ (fun s t : I => Nonempty (BIso (X := X)
      ⟨n, fun x => e (s, x), he.comp (by fun_prop), fun x => hi _⟩
      ⟨n, fun x => e (t, x), he.comp (by fun_prop), fun x => hi _⟩))
    (fun s _ => ?_) (fun s t r _ _ _ ⟨a⟩ ⟨b⟩ => ⟨a.trans b⟩) (fun s t _ _ ⟨a⟩ => ⟨symm a⟩)
    (Set.mem_univ s) (Set.mem_univ t)
  rw [nhdsWithin_univ]
  exact close e he hi s

/-- transport along a homotopy, with its naturality -/
lemma transport [CompactSpace X] {f g : C(X, Y)} (H : f.Homotopy g) (ξ : Bdl Y) :
    ∃ (u v : I × X → Matrix (Fin ξ.n) (Fin ξ.n) ℝ), Continuous u ∧ Continuous v ∧
      (∀ q, v q * u q = ξ.e (f q.2)) ∧ (∀ q, u q * v q = ξ.e (H q)) ∧
      (∀ q, u q * ξ.e (f q.2) = u q) ∧ (∀ q, v q * ξ.e (H q) = v q) ∧
      (∀ x, u (0, x) = ξ.e (f x)) := by
  let E : I × (I × X) → Matrix (Fin ξ.n) (Fin ξ.n) ℝ := fun q => ξ.e (H (q.1 * q.2.1, q.2.2))
  have cE : Continuous E := ξ.cont.comp (H.continuous.comp (by fun_prop))
  obtain ⟨Q⟩ := ends E cE (fun q => ξ.idem _) 0 1
  have e0 : ∀ q : I × X, E (0, q) = ξ.e (f q.2) := by
    intro q
    simp only [E, zero_mul]
    rw [H.apply_zero]
  have e1 : ∀ q : I × X, E (1, q) = ξ.e (H q) := by
    intro q
    simp only [E, one_mul]
  have h1 : ∀ q, Q.v q * Q.u q = ξ.e (f q.2) := fun q => (Q.vu q).trans (e0 q)
  have h2 : ∀ q, Q.u q * Q.v q = ξ.e (H q) := fun q => (Q.uv q).trans (e1 q)
  have h3 : ∀ q, Q.u q * ξ.e (f q.2) = Q.u q := fun q => by rw [← e0 q]; exact Q.ue q
  have h4 : ∀ q, Q.v q * ξ.e (H q) = Q.v q := fun q => by rw [← e1 q]; exact Q.ve q
  have h5 : ∀ x, ξ.e (H (0, x)) = ξ.e (f x) := fun x => by rw [H.apply_zero]
  have h6 : ∀ q, ξ.e (f q.2) * Q.v q = Q.v q := fun q => by
    rw [← h1, Matrix.mul_assoc, h2, h4]
  have c0 : Continuous fun q : I × X => ((0 : I), q.2) := by fun_prop
  refine ⟨fun q => Q.u q * Q.v (0, q.2), fun q => Q.u (0, q.2) * Q.v q,
    Q.cu.matrix_mul (Q.cv.comp c0), (Q.cu.comp c0).matrix_mul Q.cv, fun q => ?_, fun q => ?_,
    fun q => ?_, fun q => ?_, fun x => ?_⟩
  · dsimp only
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.v q), h1, h6 (0, q.2), h2, h5]
  · dsimp only
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.v (0, q.2)), h1, h6 q, h2]
  · dsimp only
    rw [Matrix.mul_assoc, ← h5, h4]
  · dsimp only
    rw [Matrix.mul_assoc, h4]
  · dsimp only
    rw [h2, h5]

lemma natural [CompactSpace X] {f g : C(X, Y)} (H : f.Homotopic g) :
    ∃ T : ∀ ξ : Bdl Y, BIso (ξ.pull f) (ξ.pull g), ∀ (ξ ξ' : Bdl Y) (φ : BIso ξ ξ'),
      (φ.pull f).Homotopic (((T ξ).trans (φ.pull g)).trans (symm (T ξ'))) := by
  obtain ⟨H⟩ := H
  choose u v cu cv vu uv ue ve u0 using fun ξ : Bdl Y => transport H ξ
  have H1 : ∀ x, H (1, x) = g x := H.apply_one
  have H0 : ∀ x, H (0, x) = f x := H.apply_zero
  have c1 : Continuous fun x : X => ((1 : I), x) := by fun_prop
  let T : ∀ ξ : Bdl Y, BIso (ξ.pull f) (ξ.pull g) := fun ξ =>
    ⟨fun x => u ξ (1, x), fun x => v ξ (1, x), (cu ξ).comp c1, (cv ξ).comp c1, fun x => vu ξ (1, x),
      fun x => (uv ξ (1, x)).trans (by rw [H1]; rfl), fun x => ue ξ (1, x),
      fun x => by have := ve ξ (1, x); rw [H1] at this; exact this⟩
  refine ⟨T, fun ξ ξ' φ => ?_⟩
  -- the bundle isomorphism over the level `t`
  let P : ∀ (ξ : Bdl Y) (t : I), BIso (ξ.pull f) (ξ.pull (H.toContinuousMap.comp
      ((ContinuousMap.const X t).prodMk (ContinuousMap.id X)))) := fun ξ t =>
    ⟨fun x => u ξ (t, x), fun x => v ξ (t, x), (cu ξ).comp (by fun_prop), (cv ξ).comp (by fun_prop),
      fun x => vu ξ (t, x), fun x => uv ξ (t, x), fun x => ue ξ (t, x), fun x => ve ξ (t, x)⟩
  have cH : Continuous fun q : I × X => H q := H.continuous
  refine ⟨fun t => ((P ξ t).trans (φ.pull _)).trans (symm (P ξ' t)), ?_, ?_, ?_, ?_⟩
  · exact (cv ξ').matrix_mul ((φ.cu.comp cH).matrix_mul (cu ξ))
  · exact ((cv ξ).matrix_mul (φ.cv.comp cH)).matrix_mul (cu ξ')
  · refine biso_ext fun x => ?_
    change v ξ' (0, x) * (φ.u (H (0, x)) * u ξ (0, x)) = φ.u (f x)
    have : v ξ' (0, x) = ξ'.e (f x) := by
      have h1 := vu ξ' (0, x)
      have h2 := ve ξ' (0, x)
      rw [u0, ← H0, h2] at h1
      rw [h1, H0]
    rw [this, u0, H0, φ.ue, fu]
  · refine biso_ext fun x => ?_
    change v ξ' (1, x) * (φ.u (H (1, x)) * u ξ (1, x)) = v ξ' (1, x) * (φ.u (g x) * u ξ (1, x))
    rw [H1]

/-- pulling back along a homotopy equivalence is full, up to homotopy -/
lemma full [CompactSpace X] [CompactSpace Y] {f : C(X, Y)} (hf : IsHEquiv f) (ξ ξ' : Bdl Y)
    (θ : BIso (ξ.pull f) (ξ'.pull f)) : ∃ φ : BIso ξ ξ', (φ.pull f).Homotopic θ := by
  obtain ⟨E, rfl⟩ := hf
  let f := E.toFun
  let g := E.invFun
  obtain ⟨A, hA⟩ := natural E.right_inv
  obtain ⟨B, hB⟩ := natural E.left_inv
  let a : BIso ((ξ.pull f).pull g) ξ := A ξ
  let a' : BIso ((ξ'.pull f).pull g) ξ' := A ξ'
  let φ : BIso ξ ξ' := ((symm a).trans (θ.pull g)).trans a'
  have h1 : ((φ.pull f).pull g).Homotopic (θ.pull g) := by
    have h := hA ξ ξ' φ
    have e : ((A ξ).trans (φ.pull (ContinuousMap.id Y))).trans (symm (A ξ')) = θ.pull g := by
      change (a.trans φ).trans (symm a') = θ.pull g
      simp only [φ]
      rw [trans_assoc, trans_assoc, trans_symm, trans_refl, ← trans_assoc, trans_symm, refl_trans]
    rw [e] at h
    exact h
  refine ⟨φ, ?_⟩
  let b : BIso (((ξ.pull f).pull g).pull f) (ξ.pull f) := B (ξ.pull f)
  let b' : BIso (((ξ'.pull f).pull g).pull f) (ξ'.pull f) := B (ξ'.pull f)
  have h2 : ∀ ψ : BIso (ξ.pull f) (ξ'.pull f), ψ.Homotopic (((symm b).trans ((ψ.pull g).pull f)).trans b') := by
    intro ψ
    have h : ((ψ.pull g).pull f).Homotopic ((b.trans ψ).trans (symm b')) := hB _ _ ψ
    have h' := hcomp (symm b) h b'
    have e : ((symm b).trans ((b.trans ψ).trans (symm b'))).trans b' = ψ := by
      rw [trans_assoc, trans_assoc, symm_trans, trans_refl, ← trans_assoc, symm_trans, refl_trans]
    rw [e] at h'
    exact hsymm h'
  exact htrans (h2 _) (htrans (hcomp _ (hpull h1 f) _) (hsymm (h2 _)))

lemma essSurj [CompactSpace X] {f : C(X, Y)} (hf : IsHEquiv f) (ν : Bdl X) :
    ∃ ξ : Bdl Y, Nonempty (BIso (ξ.pull f) ν) := by
  obtain ⟨E, rfl⟩ := hf
  obtain ⟨B, -⟩ := natural (X := X) E.left_inv
  exact ⟨ν.pull E.invFun, ⟨B ν⟩⟩

lemma unique_data [CompactSpace X] [CompactSpace Y] {f : C(X, Y)} (hf : IsHEquiv f) {ν : Bdl X}
    (ξ ξ' : Bdl Y) (b : BIso (ξ.pull f) ν) (b' : BIso (ξ'.pull f) ν) :
    ∃ φ : BIso ξ ξ', BIso.Homotopic ((φ.pull f).trans b') b := by
  obtain ⟨φ, hφ⟩ := full hf ξ ξ' (b.trans (symm b'))
  refine ⟨φ, ?_⟩
  have := hcompr hφ b'
  rwa [trans_assoc, symm_trans, trans_refl] at this

lemma two_of_three {Z : Type} [TopologicalSpace Z] {i : C(X, Z)} {p : C(Z, Y)} (hi : IsHEquiv i)
    (h : IsHEquiv (p.comp i)) : IsHEquiv p := by
  obtain ⟨E, rfl⟩ := hi
  obtain ⟨F, hF⟩ := h
  have r := F.right_inv
  have l := F.left_inv
  rw [hF] at r l
  refine ⟨⟨p, E.toFun.comp F.invFun, ?_, r⟩, rfl⟩
  have h1 : (E.toFun.comp ((F.invFun.comp (p.comp E.toFun)).comp E.invFun)).Homotopic
      (E.toFun.comp ((ContinuousMap.id X).comp E.invFun)) :=
    (Homotopic.refl _).comp (l.comp (Homotopic.refl _))
  have h2 : (((E.toFun.comp F.invFun).comp p).comp (E.toFun.comp E.invFun)).Homotopic
      (((E.toFun.comp F.invFun).comp p).comp (ContinuousMap.id Z)) :=
    (Homotopic.refl _).comp E.right_inv
  exact (h2.symm.trans h1).trans E.right_inv

lemma cyl_equiv (N : Mfd) : IsHEquiv (cylinder N).i ∧ IsHEquiv (cylinder N).i' := by
  have key : ∀ t : I, IsHEquiv ((ContinuousMap.id N.X).prodMk (ContinuousMap.const N.X t)) := by
    intro t
    let H : I × I → I := fun q => ⟨(1 - (q.1 : ℝ)) * t + q.1 * q.2, by
      have h1 := q.1.2.1
      have h2 := q.1.2.2
      have h3 := t.2.1
      have h4 := t.2.2
      have h5 := q.2.2.1
      have h6 := q.2.2.2
      constructor
      · have := mul_nonneg (sub_nonneg.mpr h2) h3
        have := mul_nonneg h1 h5
        linarith
      · have := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h2)
        have := mul_le_mul_of_nonneg_left h6 h1
        linarith⟩
    have cH : Continuous H := by
      apply Continuous.subtype_mk
      fun_prop
    have hr : (((ContinuousMap.id N.X).prodMk (ContinuousMap.const N.X t)).comp
        (ContinuousMap.fst : C(N.X × I, N.X))).Homotopic (ContinuousMap.id (N.X × I)) := by
      refine ⟨⟨⟨fun q : I × (N.X × I) => (q.2.1, H (q.1, q.2.2)), ?_⟩, ?_, ?_⟩⟩
      · exact (by fun_prop : Continuous fun q : I × (N.X × I) => q.2.1).prodMk
          (cH.comp (by fun_prop))
      · intro q
        refine Prod.ext rfl (Subtype.ext ?_)
        simp [H]
      · intro q
        refine Prod.ext rfl (Subtype.ext ?_)
        simp [H]
    refine ⟨⟨_, ContinuousMap.fst, ?_, hr⟩, rfl⟩
    · exact Homotopic.refl _
  exact ⟨key 0, key 1⟩

/-- h-cobordant homotopy equivalences are normally cobordant, for all choices of bundle data -/
lemma hcob_ncob (𝒞 : ∀ N N' : Mfd, Cob N N' → Prop) (M : Type) [TopologicalSpace M] [CompactSpace M]
    {s s' : Str M} (h : HCob 𝒞 M s s') (ξ ξ' : Bdl M) (b : BIso (ξ.pull s.f) s.N.ν)
    (b' : BIso (ξ'.pull s'.f) s'.N.ν) : NCob 𝒞 M ⟨s.N, s.f, ξ, b⟩ ⟨s'.N, s'.f, ξ', b'⟩ := by
  obtain ⟨c, hc, hi, -, F, hF, hF'⟩ := h
  let p : C(c.W.X, M) := ContinuousMap.fst.comp F
  have p0 : ∀ x, p (c.i x) = s.f x := fun x => by
    change (F (c.i x)).1 = _; rw [hF]; rfl
  have p1 : ∀ x, p (c.i' x) = s'.f x := fun x => by
    change (F (c.i' x)).1 = _; rw [hF']; rfl
  have hp : IsHEquiv p := by
    refine two_of_three hi ?_
    have : p.comp c.i = s.f := ContinuousMap.ext p0
    rw [this]; exact s.equiv
  obtain ⟨ζ, ⟨B⟩⟩ := essSurj hp c.W.ν
  let Ξ : Bdl (M × I) := ζ.pull ContinuousMap.fst
  have key : ∀ (s : Str M) (i : C(s.N.X, c.W.X)) (res : BIso (c.W.ν.pull i) s.N.ν) (t : I)
      (hF : ∀ x, F (i x) = level M t (s.f x)) (ξ : Bdl M) (b : BIso (ξ.pull s.f) s.N.ν),
      ∃ φ : BIso ζ ξ, BIso.Homotopic (BIso.trans (BIso.pull (X := s.N.X) (ξ := Ξ.pull F) B i) res)
        (((BIso.ofEq Ξ (F.comp i) ((level M t).comp s.f) hF).trans
          (BIso.pull (ξ := Ξ.pull (level M t)) φ s.f)).trans b) := by
    intro s i res t hF ξ b
    let j : BIso (Ξ.pull (F.comp i)) (Ξ.pull ((level M t).comp s.f)) :=
      BIso.ofEq Ξ (F.comp i) ((level M t).comp s.f) hF
    let β : BIso (Ξ.pull (F.comp i)) s.N.ν := BIso.trans (BIso.pull (ξ := Ξ.pull F) B i) res
    obtain ⟨φ, hφ⟩ := unique_data s.equiv ζ ξ (BIso.trans (ξ := ζ.pull s.f) (symm j) β) b
    refine ⟨φ, hsymm ?_⟩
    have := hcompl j hφ
    have e : j.trans (BIso.trans (ξ := ζ.pull s.f) (symm j) β) = β := by
      have e1 : j.trans ((symm j).trans β) = β := by
        rw [← trans_assoc, trans_symm, refl_trans]
      exact e1
    rw [e] at this
    let ψ : BIso (Ξ.pull ((level M t).comp s.f)) (ξ.pull s.f) := φ.pull s.f
    have a : (j.trans ψ).trans b = j.trans (ψ.trans b) := trans_assoc _ _ _
    have h' : ((j.trans ψ).trans b).Homotopic β := by rw [a]; exact this
    exact h'
  obtain ⟨φ, hφ⟩ := key s c.i c.res 0 hF ξ b
  obtain ⟨φ', hφ'⟩ := key s' c.i' c.res' 1 hF' ξ' b'
  exact ⟨c, hc, F, hF, hF', Ξ, B, φ, φ', hφ, hφ'⟩

lemma hcob_refl (𝒞 : ∀ N N' : Mfd, Cob N N' → Prop) (h𝒞 : ∀ N, 𝒞 N N (cylinder N)) (M : Type)
    [TopologicalSpace M] (s : Str M) : HCob 𝒞 M s s :=
  ⟨cylinder s.N, h𝒞 _, (cyl_equiv s.N).1, (cyl_equiv s.N).2,
    s.f.prodMap (ContinuousMap.id I), fun _ => rfl, fun _ => rfl⟩

end Homotopy

end OMA.P371360

open OMA.P371360 in
theorem OMA.solution : type_of% @OMA.S_mo_371360.main := by
  constructor
  · intro N M _ _ _ _ _ _ f ν hf
    exact ⟨essSurj hf ν, fun ξ ξ' b b' => unique_data hf ξ ξ' b b'⟩
  · intro 𝒞 h𝒞 M _ _ _
    choose ξ b using fun s : Str M => essSurj s.equiv s.N.ν
    have hT : ∀ s s' : Str M, HCob 𝒞 M s s' →
        (Quot.mk (NCob 𝒞 M) ⟨s.N, s.f, ξ s, (b s).some⟩ : Quot (NCob 𝒞 M)) =
          Quot.mk _ ⟨s'.N, s'.f, ξ s', (b s').some⟩ := fun s s' h =>
      Quot.sound (hcob_ncob 𝒞 M h _ _ _ _)
    refine ⟨Quot.lift (fun s => Quot.mk _ ⟨s.N, s.f, ξ s, (b s).some⟩) hT, ?_, ?_⟩
    · intro s ξ' b'
      exact Quot.sound (hcob_ncob 𝒞 M (hcob_refl 𝒞 h𝒞 M s) _ _ _ _)
    · intro T hT'
      funext q
      obtain ⟨s, rfl⟩ := Quot.exists_rep q
      exact hT' s _ _
